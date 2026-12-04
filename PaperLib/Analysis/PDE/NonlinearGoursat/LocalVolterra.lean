/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.NonlinearGoursat.LinearVolterra

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Compactness.Normed

/-!
# Local Volterra Fixed Point and `C^0 → C^1` Differentiation for Nonlinear Goursat

This module provides the Banach-contraction fixed-point solver for the planar nonlinear Goursat
Volterra integral system on a closed rectangle `[r₀ - δ, r₀ + δ] ×ˢ [l₀ - δ, l₀ + δ]` and the
Grönwall-based `C^0 → C^1` horizontal differentiation lemma for nonlinear Volterra integral
equations.

## Main declarations

* `TauCeti.PDE.exists_nonlinear_volterra_fixedPoint_on_rect`: existence of a continuous fixed point
  `(u, v, w)` of the planar nonlinear Goursat Volterra operator on `[r₀ - δ, r₀ + δ] ×ˢ
  [l₀ - δ, l₀ + δ]` staying in the closed `η`-ball around `(φ r₀, deriv φ r₀, deriv ψ l₀)`.
* `TauCeti.PDE.hasDerivAt_nonlinear_volterra_fst`: horizontal differentiability (`HasDerivAt`) of a
  continuous solution `v` of the nonlinear vertical Volterra equation when the linearized
  Volterra equation admits a continuous solution `Vx`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

section LocalVolterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma sliceIntervalIntegral_norm_sub_le_banach {K₁ K₂ : Set ℝ} {k₀ δ C : ℝ}
    (hk₀ : k₀ ∈ K₂) (hKlen : ∀ y ∈ K₂, |y - k₀| ≤ δ) (hKc : Convex ℝ K₂) (hC : 0 ≤ C)
    {W₁ W₂ : ℝ × ℝ → E} (hW₁ : ContinuousOn W₁ (K₁ ×ˢ K₂)) (hW₂ : ContinuousOn W₂ (K₁ ×ˢ K₂))
    (hWdiff : ∀ p ∈ K₁ ×ˢ K₂, ‖W₁ p - W₂ p‖ ≤ C) (p : ℝ × ℝ) (hp : p ∈ K₁ ×ˢ K₂) :
    ‖(∫ s in k₀..p.2, W₁ (p.1, s)) - ∫ s in k₀..p.2, W₂ (p.1, s)‖ ≤ C * δ := by
  have hint : ∀ {W : ℝ × ℝ → E}, ContinuousOn W (K₁ ×ˢ K₂) →
      IntervalIntegrable (fun s ↦ W (p.1, s)) volume k₀ p.2 := fun hW ↦
    (hW.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦
      ⟨hp.1, hKc.ordConnected.uIcc_subset hk₀ hp.2 hs⟩).intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_sub (hint hW₁) (hint hW₂)]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s ↦ W₁ (p.1, s) - W₂ (p.1, s)) (a := k₀) (b := p.2) (C := C) fun s hs ↦
      hWdiff (p.1, s) ⟨hp.1, hKc.ordConnected.uIcc_subset hk₀ hp.2 (Set.uIoc_subset_uIcc hs)⟩
  exact hnorm.trans (mul_le_mul_of_nonneg_left (hKlen p.2 hp.2) hC)

/-- Banach contraction fixed point for the planar nonlinear Goursat Volterra system on a
closed rectangle `[r₀ - δ, r₀ + δ] ×ˢ [l₀ - δ, l₀ + δ]` inside the closed `η`-ball around
`(φ r₀, deriv φ r₀, deriv ψ l₀)`. -/
theorem exists_nonlinear_volterra_fixedPoint_on_rect [CompleteSpace E] {r₀ l₀ δ η M_H L_H : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hM : 0 ≤ M_H) (hL : 0 ≤ L_H)
    {I J : Set ℝ} (hI_eq : I = Icc (r₀ - δ) (r₀ + δ)) (hJ_eq : J = Icc (l₀ - δ) (l₀ + δ))
    {H : ℝ × ℝ → E → E → E → E} {φ ψ : ℝ → E}
    (hφ : ContinuousOn φ I) (hφ' : ContinuousOn (deriv φ) I) (hψ' : ContinuousOn (deriv ψ) J)
    (hφ_bd : ∀ r ∈ I, ‖φ r - φ r₀‖ ≤ η / 4)
    (hφ'_bd : ∀ r ∈ I, ‖deriv φ r - deriv φ r₀‖ ≤ η / 4)
    (hψ'_bd : ∀ l ∈ J, ‖deriv ψ l - deriv ψ l₀‖ ≤ η / 4)
    (hH_cont : ContinuousOn (fun z : (ℝ × ℝ) × E × E × E ↦ H z.1 z.2.1 z.2.2.1 z.2.2.2)
      ((I ×ˢ J) ×ˢ (Metric.closedBall (φ r₀) η ×ˢ
        (Metric.closedBall (deriv φ r₀) η ×ˢ Metric.closedBall (deriv ψ l₀) η))))
    (hH_bd : ∀ p ∈ I ×ˢ J, ∀ u ∈ Metric.closedBall (φ r₀) η,
      ∀ v ∈ Metric.closedBall (deriv φ r₀) η, ∀ w ∈ Metric.closedBall (deriv ψ l₀) η,
        ‖H p u v w‖ ≤ M_H)
    (hH_lip : ∀ p ∈ I ×ˢ J,
      ∀ u₁ ∈ Metric.closedBall (φ r₀) η, ∀ u₂ ∈ Metric.closedBall (φ r₀) η,
      ∀ v₁ ∈ Metric.closedBall (deriv φ r₀) η, ∀ v₂ ∈ Metric.closedBall (deriv φ r₀) η,
      ∀ w₁ ∈ Metric.closedBall (deriv ψ l₀) η, ∀ w₂ ∈ Metric.closedBall (deriv ψ l₀) η,
        ‖H p u₁ v₁ w₁ - H p u₂ v₂ w₂‖ ≤ L_H * (‖u₁ - u₂‖ + ‖v₁ - v₂‖ + ‖w₁ - w₂‖))
    (hstep_u : (‖deriv ψ l₀‖ + η / 4 + M_H * δ) * δ ≤ η / 2)
    (hstep_H : M_H * δ ≤ η / 2)
    (hcontr_bd : 3 * L_H * δ * (1 + δ) ≤ 1 / 2) :
    ∃ (u v w : ℝ × ℝ → E),
      ContinuousOn u (I ×ˢ J) ∧ ContinuousOn v (I ×ˢ J) ∧ ContinuousOn w (I ×ˢ J) ∧
      (∀ p ∈ I ×ˢ J,
        u p ∈ Metric.closedBall (φ r₀) η ∧
        v p ∈ Metric.closedBall (deriv φ r₀) η ∧
        w p ∈ Metric.closedBall (deriv ψ l₀) η) ∧
      ∀ p ∈ I ×ˢ J,
        v p = deriv φ p.1 + ∫ s in l₀..p.2, H (p.1, s) (u (p.1, s)) (v (p.1, s)) (w (p.1, s)) ∧
        w p = deriv ψ p.2 + ∫ t in r₀..p.1, H (t, p.2) (u (t, p.2)) (v (t, p.2)) (w (t, p.2)) ∧
        u p = φ p.1 + ∫ s in l₀..p.2, w (p.1, s) := by
  classical
  subst hI_eq hJ_eq
  let R : Set (ℝ × ℝ) := Icc (r₀ - δ) (r₀ + δ) ×ˢ Icc (l₀ - δ) (l₀ + δ)
  let B₀ : Set (E × E × E) :=
    Metric.closedBall (φ r₀) η ×ˢ
      (Metric.closedBall (deriv φ r₀) η ×ˢ Metric.closedBall (deriv ψ l₀) η)
  let X_base : E × E × E := (φ r₀, deriv φ r₀, deriv ψ l₀)
  have hr₀I : r₀ ∈ Icc (r₀ - δ) (r₀ + δ) := ⟨by linarith, by linarith⟩
  have hl₀J : l₀ ∈ Icc (l₀ - δ) (l₀ + δ) := ⟨by linarith, by linarith⟩
  have hB₀_closed : IsClosed B₀ :=
    Metric.isClosed_closedBall.prod (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)
  let SpaceR := C(R, E × E × E)
  let BallS : Set SpaceR := {X : SpaceR | ∀ q : R, X q ∈ B₀}
  have hBallS_closed : IsClosed BallS := by
    have hEq : BallS = ⋂ q : R, {X : SpaceR | X q ∈ B₀} := by ext X; simp [BallS]
    rw [hEq]
    exact isClosed_iInter fun q ↦ hB₀_closed.preimage (continuous_eval_const q)
  have hBallS_complete : IsComplete BallS := hBallS_closed.isComplete
  have hXbase_mem : X_base ∈ B₀ :=
    ⟨Metric.mem_closedBall_self hη.le, Metric.mem_closedBall_self hη.le,
      Metric.mem_closedBall_self hη.le⟩
  let X₀ : BallS := ⟨ContinuousMap.const R X_base, fun _ ↦ hXbase_mem⟩
  have : Nonempty BallS := ⟨X₀⟩
  have : CompleteSpace BallS := hBallS_complete.completeSpace_coe
  have : CompactSpace R := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let extR (X : BallS) (p : ℝ × ℝ) : E × E × E :=
    if hp : p ∈ R then X.1 ⟨p, hp⟩ else X_base
  have hext_cont : ∀ X : BallS, ContinuousOn (extR X) R := fun X ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : R.domRestrict (extR X) = fun q : R ↦ X.1 q := by funext q; simp [extR, q.2]
    rw [heq]; exact X.1.continuous
  have hext_mem : ∀ X : BallS, ∀ p ∈ R, extR X p ∈ B₀ := fun X p hp ↦ by
    simp only [extR, hp, ↓reduceDIte]; exact X.2 ⟨p, hp⟩
  let G (X : BallS) (p : ℝ × ℝ) : E :=
    H p (extR X p).1 (extR X p).2.1 (extR X p).2.2
  have hG_cont : ∀ X : BallS, ContinuousOn (G X) R := fun X ↦ by
    have hmap : ContinuousOn (fun p ↦ (p, extR X p)) R :=
      continuous_id.continuousOn.prodMk (hext_cont X)
    exact hH_cont.comp hmap fun p hp ↦ ⟨hp, hext_mem X p hp⟩
  let Tv (X : BallS) (p : ℝ × ℝ) : E := deriv φ p.1 + ∫ s in l₀..p.2, G X (p.1, s)
  let Tw (X : BallS) (p : ℝ × ℝ) : E := deriv ψ p.2 + ∫ t in r₀..p.1, G X (t, p.2)
  let Tu (X : BallS) (p : ℝ × ℝ) : E := φ p.1 + ∫ s in l₀..p.2, Tw X (p.1, s)
  have hTv_cont : ∀ X : BallS, ContinuousOn (Tv X) R := fun X ↦
    (hφ'.comp (continuous_fst.continuousOn (s := R)) (fun _ hp ↦ hp.1)).add
      (continuousOn_verticalIntegral_rect_banach hl₀J (hG_cont X))
  have hTw_cont : ∀ X : BallS, ContinuousOn (Tw X) R := fun X ↦
    (hψ'.comp (continuous_snd.continuousOn (s := R)) (fun _ hp ↦ hp.2)).add
      (continuousOn_horizontalIntegral_rect_banach hr₀I (hG_cont X))
  have hTu_cont : ∀ X : BallS, ContinuousOn (Tu X) R := fun X ↦
    (hφ.comp (continuous_fst.continuousOn (s := R)) (fun _ hp ↦ hp.1)).add
      (continuousOn_verticalIntegral_rect_banach hl₀J (hTw_cont X))
  have hG_bd : ∀ X : BallS, ∀ p ∈ R, ‖G X p‖ ≤ M_H := fun X p hp ↦ by
    have hmem := hext_mem X p hp
    exact hH_bd p hp _ hmem.1 _ hmem.2.1 _ hmem.2.2
  have hJlen : ∀ y ∈ Icc (l₀ - δ) (l₀ + δ), |y - l₀| ≤ δ := fun _ hy ↦
    abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hIlen : ∀ x ∈ Icc (r₀ - δ) (r₀ + δ), |x - r₀| ≤ δ := fun _ hx ↦
    abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint_G_v : ∀ X : BallS, ∀ p ∈ R, ‖∫ s in l₀..p.2, G X (p.1, s)‖ ≤ M_H * δ := fun X p hp ↦ by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := l₀) (b := p.2) (C := M_H)
      fun s hs ↦ hG_bd X (p.1, s)
        ⟨hp.1, (convex_Icc _ _).ordConnected.uIcc_subset hl₀J hp.2 (Set.uIoc_subset_uIcc hs)⟩
    exact hle.trans (mul_le_mul_of_nonneg_left (hJlen p.2 hp.2) hM)
  have hint_G_w : ∀ X : BallS, ∀ p ∈ R, ‖∫ t in r₀..p.1, G X (t, p.2)‖ ≤ M_H * δ := fun X p hp ↦ by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := r₀) (b := p.1) (C := M_H)
      fun t ht ↦ hG_bd X (t, p.2)
        ⟨(convex_Icc _ _).ordConnected.uIcc_subset hr₀I hp.1 (Set.uIoc_subset_uIcc ht), hp.2⟩
    exact hle.trans (mul_le_mul_of_nonneg_left (hIlen p.1 hp.1) hM)
  have hTw_norm_bd : ∀ X : BallS, ∀ p ∈ R, ‖Tw X p‖ ≤ ‖deriv ψ l₀‖ + η / 4 + M_H * δ := by
    intro X p hp
    have h1 : ‖deriv ψ p.2‖ ≤ ‖deriv ψ l₀‖ + η / 4 := by
      have := norm_sub_norm_le (deriv ψ p.2) (deriv ψ l₀)
      linarith [hψ'_bd p.2 hp.2]
    exact ((norm_add_le _ _).trans (add_le_add h1 (hint_G_w X p hp))).trans_eq (by ring)
  have hT_mem : ∀ X : BallS, ∀ q : R, (Tu X q.1, Tv X q.1, Tw X q.1) ∈ B₀ := by
    intro X q
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 : Tu X q.1 - φ r₀ = (φ q.1.1 - φ r₀) + ∫ s in l₀..q.1.2, Tw X (q.1.1, s) := by
        dsimp only [Tu]; abel
      have h2 : ‖∫ s in l₀..q.1.2, Tw X (q.1.1, s)‖ ≤ (‖deriv ψ l₀‖ + η / 4 + M_H * δ) * δ := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := l₀) (b := q.1.2) (C := ‖deriv ψ l₀‖ + η / 4 + M_H * δ) fun s hs ↦
          hTw_norm_bd X (q.1.1, s)
            ⟨q.2.1, (convex_Icc _ _).ordConnected.uIcc_subset hl₀J q.2.2
              (Set.uIoc_subset_uIcc hs)⟩
        exact hle.trans (mul_le_mul_of_nonneg_left (hJlen q.1.2 q.2.2) (by positivity))
      rw [h1]
      exact (norm_add_le _ _).trans (by linarith [hφ_bd q.1.1 q.2.1])
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 : Tv X q.1 - deriv φ r₀ =
          (deriv φ q.1.1 - deriv φ r₀) + ∫ s in l₀..q.1.2, G X (q.1.1, s) := by
        dsimp only [Tv]; abel
      rw [h1]
      exact (norm_add_le _ _).trans (by linarith [hφ'_bd q.1.1 q.2.1, hint_G_v X q.1 q.2])
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 : Tw X q.1 - deriv ψ l₀ =
          (deriv ψ q.1.2 - deriv ψ l₀) + ∫ t in r₀..q.1.1, G X (t, q.1.2) := by
        dsimp only [Tw]; abel
      rw [h1]
      exact (norm_add_le _ _).trans (by linarith [hψ'_bd q.1.2 q.2.2, hint_G_w X q.1 q.2])
  let T : BallS → BallS := fun X ↦
    ⟨⟨fun q ↦ (Tu X q.1, Tv X q.1, Tw X q.1),
      ((hTu_cont X).comp_continuous continuous_subtype_val fun q ↦ q.2).prodMk
        (((hTv_cont X).comp_continuous continuous_subtype_val fun q ↦ q.2).prodMk
          ((hTw_cont X).comp_continuous continuous_subtype_val fun q ↦ q.2))⟩,
      hT_mem X⟩
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun X Y ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Subtype.dist_eq,
      ContinuousMap.dist_le (by positivity)]
    intro q
    have hG_diff : ∀ p ∈ R, ‖G X p - G Y p‖ ≤ 3 * L_H * dist X Y := fun p hp ↦ by
      have hX_le : dist (X.1 ⟨p, hp⟩) (Y.1 ⟨p, hp⟩) ≤ dist X Y :=
        ContinuousMap.dist_apply_le_dist (f := X.1) (g := Y.1) ⟨p, hp⟩
      have hexX : extR X p = X.1 ⟨p, hp⟩ := by simp [extR, hp]
      have hexY : extR Y p = Y.1 ⟨p, hp⟩ := by simp [extR, hp]
      have hu_d : ‖(extR X p).1 - (extR Y p).1‖ ≤ dist X Y := by
        rw [hexX, hexY, ← dist_eq_norm]
        have h1 : dist (X.1 ⟨p, hp⟩).1 (Y.1 ⟨p, hp⟩).1 ≤
            dist (X.1 ⟨p, hp⟩) (Y.1 ⟨p, hp⟩) := by rw [Prod.dist_eq]; exact le_max_left _ _
        exact h1.trans hX_le
      have hv_d : ‖(extR X p).2.1 - (extR Y p).2.1‖ ≤ dist X Y := by
        rw [hexX, hexY, ← dist_eq_norm]
        have h1 : dist (X.1 ⟨p, hp⟩).2.1 (Y.1 ⟨p, hp⟩).2.1 ≤
            dist (X.1 ⟨p, hp⟩).2 (Y.1 ⟨p, hp⟩).2 := by rw [Prod.dist_eq]; exact le_max_left _ _
        have h2 : dist (X.1 ⟨p, hp⟩).2 (Y.1 ⟨p, hp⟩).2 ≤
            dist (X.1 ⟨p, hp⟩) (Y.1 ⟨p, hp⟩) := by rw [Prod.dist_eq]; exact le_max_right _ _
        exact (h1.trans h2).trans hX_le
      have hw_d : ‖(extR X p).2.2 - (extR Y p).2.2‖ ≤ dist X Y := by
        rw [hexX, hexY, ← dist_eq_norm]
        have h1 : dist (X.1 ⟨p, hp⟩).2.2 (Y.1 ⟨p, hp⟩).2.2 ≤
            dist (X.1 ⟨p, hp⟩).2 (Y.1 ⟨p, hp⟩).2 := by rw [Prod.dist_eq]; exact le_max_right _ _
        have h2 : dist (X.1 ⟨p, hp⟩).2 (Y.1 ⟨p, hp⟩).2 ≤
            dist (X.1 ⟨p, hp⟩) (Y.1 ⟨p, hp⟩) := by rw [Prod.dist_eq]; exact le_max_right _ _
        exact (h1.trans h2).trans hX_le
      have hmX := hext_mem X p hp
      have hmY := hext_mem Y p hp
      have hlip := hH_lip p hp _ hmX.1 _ hmY.1 _ hmX.2.1 _ hmY.2.1 _ hmX.2.2 _ hmY.2.2
      exact hlip.trans (by
        calc L_H * (‖(extR X p).1 - (extR Y p).1‖ + ‖(extR X p).2.1 - (extR Y p).2.1‖ +
              ‖(extR X p).2.2 - (extR Y p).2.2‖)
            ≤ L_H * (dist X Y + dist X Y + dist X Y) := by gcongr
          _ = 3 * L_H * dist X Y := by ring)
    have hTv_d : ∀ p ∈ R, ‖Tv X p - Tv Y p‖ ≤ 3 * L_H * δ * dist X Y := fun p hp ↦ by
      have hle := sliceIntervalIntegral_norm_sub_le_banach hl₀J hJlen (convex_Icc _ _)
        (mul_nonneg (by positivity) dist_nonneg) (hG_cont X) (hG_cont Y) hG_diff p hp
      simpa only [Tv, add_sub_add_left_eq_sub, mul_right_comm, mul_assoc] using
        hle.trans_eq (by ring)
    have hTw_d : ∀ p ∈ R, ‖Tw X p - Tw Y p‖ ≤ 3 * L_H * δ * dist X Y := fun p hp ↦ by
      have hle := sliceIntervalIntegral_norm_sub_le_banach hr₀I hIlen (convex_Icc _ _)
        (mul_nonneg (by positivity) dist_nonneg)
        ((hG_cont X).comp continuous_swap.continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩)
        ((hG_cont Y).comp continuous_swap.continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩)
        (fun z hz ↦ hG_diff (z.2, z.1) ⟨hz.2, hz.1⟩) (p.2, p.1) ⟨hp.2, hp.1⟩
      simpa only [Tw, Function.comp_apply, Prod.swap_prod_mk, add_sub_add_left_eq_sub] using
        hle.trans_eq (by ring)
    have hTu_d : ∀ p ∈ R, ‖Tu X p - Tu Y p‖ ≤ 3 * L_H * δ * δ * dist X Y := fun p hp ↦ by
      have hle := sliceIntervalIntegral_norm_sub_le_banach hl₀J hJlen (convex_Icc _ _)
        (mul_nonneg (mul_nonneg (by positivity) hδ.le) dist_nonneg)
        (hTw_cont X) (hTw_cont Y) hTw_d p hp
      simpa only [Tu, add_sub_add_left_eq_sub] using hle.trans_eq (by ring)
    have hLδ_le : 3 * L_H * δ ≤ 1 / 2 := by nlinarith [hL, hδ, hcontr_bd]
    have hLδ2_le : 3 * L_H * δ * δ ≤ 1 / 2 := by nlinarith [hL, hδ, hcontr_bd]
    refine max_le ?_ (max_le ?_ ?_) <;> rw [dist_eq_norm]
    · exact (hTu_d q.1 q.2).trans (mul_le_mul_of_nonneg_right hLδ2_le dist_nonneg)
    · exact (hTv_d q.1 q.2).trans (mul_le_mul_of_nonneg_right hLδ_le dist_nonneg)
    · exact (hTw_d q.1 q.2).trans (mul_le_mul_of_nonneg_right hLδ_le dist_nonneg)
  let Xstar : BallS := ContractingWith.fixedPoint T hcontr
  have hfix : T Xstar = Xstar := ContractingWith.fixedPoint_isFixedPt hcontr
  let u : ℝ × ℝ → E := fun p ↦ (extR Xstar p).1
  let v : ℝ × ℝ → E := fun p ↦ (extR Xstar p).2.1
  let w : ℝ × ℝ → E := fun p ↦ (extR Xstar p).2.2
  refine ⟨u, v, w, continuous_fst.comp_continuousOn (hext_cont Xstar),
    (continuous_fst.comp continuous_snd).comp_continuousOn (hext_cont Xstar),
    (continuous_snd.comp continuous_snd).comp_continuousOn (hext_cont Xstar),
    fun p hp ↦ hext_mem Xstar p hp, fun p hp ↦ ?_⟩
  have hpt : ∀ z (hz : z ∈ R),
      (Tu Xstar z, Tv Xstar z, Tw Xstar z) = Xstar.1 ⟨z, hz⟩ ∧
        extR Xstar z = Xstar.1 ⟨z, hz⟩ := fun z hz ↦
    ⟨DFunLike.congr_fun (congrArg Subtype.val hfix) ⟨z, hz⟩, by simp [extR, hz]⟩
  have h1 : Tu Xstar p = u p := by
    simpa [u, (hpt p hp).2] using congrArg Prod.fst (hpt p hp).1
  have h2 : Tv Xstar p = v p := by
    simpa [v, (hpt p hp).2] using congrArg (fun z : E × E × E ↦ z.2.1) (hpt p hp).1
  have h3 : Tw Xstar p = w p := by
    simpa [w, (hpt p hp).2] using congrArg (fun z : E × E × E ↦ z.2.2) (hpt p hp).1
  have hTw_eq_w : ∀ s ∈ Set.uIcc l₀ p.2, Tw Xstar (p.1, s) = w (p.1, s) := fun s hs ↦ by
    have hp' : (p.1, s) ∈ R := ⟨hp.1, (convex_Icc _ _).ordConnected.uIcc_subset hl₀J hp.2 hs⟩
    simpa [w, (hpt (p.1, s) hp').2] using
      congrArg (fun z : E × E × E ↦ z.2.2) (hpt (p.1, s) hp').1
  refine ⟨?_, ?_, ?_⟩
  · rw [← h2]
  · rw [← h3]
  · rw [← h1]; dsimp only [Tu]; rw [intervalIntegral.integral_congr hTw_eq_w]

private lemma continuousOn_nonlinear_volterra_rem_integrand {U : Set ℝ} {h : ℝ}
    {Z_rh Z_r : ℝ → (ℝ × ℝ) × E × E × E}
    {DF : ℝ → ((ℝ × ℝ) × E × E × E) →L[ℝ] E}
    {H_pack : (ℝ × ℝ) × E × E × E → E}
    (hDF : ContinuousOn DF U)
    (hH_rh : ContinuousOn (fun τ ↦ H_pack (Z_rh τ)) U)
    (hH_r : ContinuousOn (fun τ ↦ H_pack (Z_r τ)) U)
    {v_r : ℝ → E} (hvr : ContinuousOn v_r U)
    {Vx_r G_r : ℝ → E} (hVxr : ContinuousOn Vx_r U) (hGr : ContinuousOn G_r U)
    (embX : (ℝ × ℝ) × E × E × E)
    (embU embV embW : E →L[ℝ] ((ℝ × ℝ) × E × E × E)) :
    ContinuousOn (fun τ ↦
      ‖H_pack (Z_rh τ) - H_pack (Z_r τ) - h •
        (DF τ embX + DF τ (embU (v_r τ)) + DF τ (embV (Vx_r τ)) + DF τ (embW (G_r τ)))‖) U := by
  have hc1 := hH_rh.sub hH_r
  have h1 : ContinuousOn (fun τ ↦ DF τ embX) U := hDF.clm_apply continuousOn_const
  have h2 : ContinuousOn (fun τ ↦ DF τ (embU (v_r τ))) U :=
    hDF.clm_apply (embU.continuous.continuousOn.comp hvr fun _ _ ↦ mem_univ _)
  have h3 : ContinuousOn (fun τ ↦ DF τ (embV (Vx_r τ))) U :=
    hDF.clm_apply (embV.continuous.continuousOn.comp hVxr fun _ _ ↦ mem_univ _)
  have h4 : ContinuousOn (fun τ ↦ DF τ (embW (G_r τ))) U :=
    hDF.clm_apply (embW.continuous.continuousOn.comp hGr fun _ _ ↦ mem_univ _)
  exact (hc1.sub ((continuousOn_const (c := h)).smul (((h1.add h2).add h3).add h4))).norm

/-- Horizontal differentiability (`HasDerivAt`) of a continuous solution `v` of the nonlinear
vertical Volterra integral equation on `I ×ˢ J` when the corresponding linearized Volterra
equation admits a continuous solution `Vx`. -/
theorem hasDerivAt_nonlinear_volterra_fst {l₀ : ℝ} {I J : Set ℝ}
    (hI : IsOpen I) (hJ : IsOpen J) (hJc : Convex ℝ J) (hl₀ : l₀ ∈ J)
    {D : Set (E × E × E)} (hD : IsOpen D)
    {H : ℝ × ℝ → E → E → E → E}
    (hH1 : ContDiffOn ℝ 1 (fun z : (ℝ × ℝ) × E × E × E ↦ H z.1 z.2.1 z.2.2.1 z.2.2.2)
      ((I ×ˢ J) ×ˢ D))
    {φ' φ'' : ℝ → E}
    (hφ'' : ContinuousOn φ'' I)
    (hφ'_diff : ∀ r ∈ I, HasDerivAt φ' (φ'' r) r)
    {u v w Vx : ℝ × ℝ → E}
    (hu_cont : ContinuousOn u (I ×ˢ J)) (hv_cont : ContinuousOn v (I ×ˢ J))
    (hw_cont : ContinuousOn w (I ×ˢ J)) (hVx_cont : ContinuousOn Vx (I ×ˢ J))
    (hmem : ∀ p ∈ I ×ˢ J, (u p, v p, w p) ∈ D)
    (hu_fst_deriv : ∀ p ∈ I ×ˢ J, HasDerivAt (fun x ↦ u (x, p.2)) (v p) p.1)
    (hw_fst_deriv : ∀ p ∈ I ×ˢ J,
      HasDerivAt (fun x ↦ w (x, p.2)) (H p (u p) (v p) (w p)) p.1)
    (hv_eq : ∀ p ∈ I ×ˢ J,
      v p = φ' p.1 + ∫ s in l₀..p.2, H (p.1, s) (u (p.1, s)) (v (p.1, s)) (w (p.1, s)))
    (hVx_eq : ∀ p ∈ I ×ˢ J,
      Vx p = φ'' p.1 + ∫ s in l₀..p.2,
        fderiv ℝ (fun z : (ℝ × ℝ) × E × E × E ↦ H z.1 z.2.1 z.2.2.1 z.2.2.2)
          ((p.1, s), u (p.1, s), v (p.1, s), w (p.1, s))
          (((1 : ℝ), (0 : ℝ)), v (p.1, s), Vx (p.1, s),
            H (p.1, s) (u (p.1, s)) (v (p.1, s)) (w (p.1, s)))) :
    ∀ p ∈ I ×ˢ J, HasDerivAt (fun x ↦ v (x, p.2)) (Vx p) p.1 := by
  classical
  rintro ⟨r, l⟩ ⟨hr, hl⟩
  dsimp only at hr hl ⊢
  let U : Set (ℝ × ℝ) := I ×ˢ J
  have hU : IsOpen U := hI.prod hJ
  have hU_prod : IsOpen (U ×ˢ D) := hU.prod hD
  let H_pack : (ℝ × ℝ) × E × E × E → E := fun z ↦ H z.1 z.2.1 z.2.2.1 z.2.2.2
  let Z : ℝ × ℝ → (ℝ × ℝ) × E × E × E := fun p ↦ (p, u p, v p, w p)
  have hZ_cont : ContinuousOn Z U :=
    continuous_id.continuousOn.prodMk (hu_cont.prodMk (hv_cont.prodMk hw_cont))
  have hZ_mem : ∀ p ∈ U, Z p ∈ U ×ˢ D := fun p hp ↦ ⟨hp, hmem p hp⟩
  let DF_pack : (ℝ × ℝ) × E × E × E → (((ℝ × ℝ) × E × E × E) →L[ℝ] E) := fderiv ℝ H_pack
  have hDF_pack_cont : ContinuousOn DF_pack (U ×ˢ D) :=
    hH1.continuousOn_fderiv_of_isOpen hU_prod le_rfl
  let DF : ℝ × ℝ → (((ℝ × ℝ) × E × E × E) →L[ℝ] E) := fun p ↦ DF_pack (Z p)
  have hDF_cont : ContinuousOn DF U := hDF_pack_cont.comp hZ_cont hZ_mem
  let G : ℝ × ℝ → E := fun p ↦ H_pack (Z p)
  have hG_cont : ContinuousOn G U := hH1.continuousOn.comp hZ_cont hZ_mem
  obtain ⟨δ₀, hδ₀, hballI⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds hr)
  let δ₁ := δ₀ / 2
  have hδ₁ : 0 < δ₁ := half_pos hδ₀
  let K_I₀ := Icc (r - δ₁) (r + δ₁)
  let K_J := Icc (min l₀ l) (max l₀ l)
  have hr_KI₀ : r ∈ K_I₀ := ⟨by linarith, by linarith⟩
  have hl₀_KJ : l₀ ∈ K_J := ⟨min_le_left _ _, le_max_left _ _⟩
  have hKI₀_sub : K_I₀ ⊆ I := fun x hx ↦ hballI (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [K_I₀, δ₁] at hx
    constructor <;> linarith [hx.1, hx.2, hδ₀])
  have hKJ_sub : K_J ⊆ J :=
    hJc.ordConnected.out (min_rec' (· ∈ J) hl₀ hl) (max_rec' (· ∈ J) hl₀ hl)
  have hK₀_sub : K_I₀ ×ˢ K_J ⊆ U := Set.prod_mono hKI₀_sub hKJ_sub
  have hK₀_comp : IsCompact (K_I₀ ×ˢ K_J) := isCompact_Icc.prod isCompact_Icc
  have hZK_comp : IsCompact (Z '' (K_I₀ ×ˢ K_J)) :=
    hK₀_comp.image_of_continuousOn (hZ_cont.mono hK₀_sub)
  have hZK_sub : Z '' (K_I₀ ×ˢ K_J) ⊆ U ×ˢ D := by
    rintro _ ⟨p, hp, rfl⟩; exact hZ_mem p (hK₀_sub hp)
  have hDF_loc : ∀ ε' : ℝ, 0 < ε' → ∃ ρ > 0, ∀ z₀ ∈ Z '' (K_I₀ ×ˢ K_J),
      ∀ z : (ℝ × ℝ) × E × E × E, dist z z₀ < ρ →
        z ∈ U ×ˢ D ∧ ‖DF_pack z - DF_pack z₀‖ ≤ ε' := by
    intro ε' hε'
    let Q : ((ℝ × ℝ) × E × E × E) → ((ℝ × ℝ) × E × E × E) → Prop :=
      fun d z₀ ↦ (z₀ + d) ∈ U ×ˢ D ∧ ‖DF_pack (z₀ + d) - DF_pack z₀‖ ≤ ε'
    have hQ : ∀ z₀ ∈ Z '' (K_I₀ ×ˢ K_J),
        ∀ᶠ p : ((ℝ × ℝ) × E × E × E) × ((ℝ × ℝ) × E × E × E) in 𝓝 (0, z₀), Q p.1 p.2 := by
      intro z₀ hz₀
      have hz₀_mem : z₀ ∈ U ×ˢ D := hZK_sub hz₀
      have hcont_at : ContinuousAt DF_pack z₀ :=
        hDF_pack_cont.continuousAt (hU_prod.mem_nhds hz₀_mem)
      have hadd_cont : ContinuousAt (fun p : ((ℝ × ℝ) × E × E × E) × ((ℝ × ℝ) × E × E × E) ↦
          p.2 + p.1) (0, z₀) := continuous_snd.continuousAt.add continuous_fst.continuousAt
      have hmem_ev : ∀ᶠ p : ((ℝ × ℝ) × E × E × E) × ((ℝ × ℝ) × E × E × E) in 𝓝 (0, z₀),
          (p.2 + p.1) ∈ U ×ˢ D :=
        hadd_cont.preimage_mem_nhds (by simpa only [add_zero] using hU_prod.mem_nhds hz₀_mem)
      have hdiff_ev : ∀ᶠ p : ((ℝ × ℝ) × E × E × E) × ((ℝ × ℝ) × E × E × E) in 𝓝 (0, z₀),
          ‖DF_pack (p.2 + p.1) - DF_pack p.2‖ < ε' := by
        have hcomp1 : ContinuousAt (fun p : ((ℝ × ℝ) × E × E × E) × ((ℝ × ℝ) × E × E × E) ↦
            DF_pack (p.2 + p.1)) (0, z₀) :=
          ContinuousAt.comp (by simpa only [add_zero] using hcont_at) hadd_cont
        have hcomp2 : ContinuousAt (fun p : ((ℝ × ℝ) × E × E × E) × ((ℝ × ℝ) × E × E × E) ↦
            DF_pack p.2) (0, z₀) := hcont_at.comp continuous_snd.continuousAt
        have hlt : ‖DF_pack ((0, z₀).2 + (0, z₀).1) - DF_pack (0, z₀).2‖ < ε' := by
          simpa using hε'
        exact ((hcomp1.sub hcomp2).norm).eventually_lt_const hlt
      filter_upwards [hmem_ev, hdiff_ev] with p hp1 hp2
      exact ⟨hp1, hp2.le⟩
    obtain ⟨ρ, hρ, hball⟩ := hZK_comp.exists_pos_forall_norm_lt (Q := Q) hQ
    refine ⟨ρ, hρ, fun z₀ hz₀ z hz ↦ ?_⟩
    have hnorm : ‖z - z₀‖ < ρ := by rwa [← dist_eq_norm]
    simpa only [Q, add_sub_cancel] using hball hnorm z₀ hz₀
  obtain ⟨M_DF₀, hM_DF₀⟩ := hZK_comp.exists_bound_of_continuousOn (hDF_pack_cont.mono hZK_sub)
  obtain ⟨ρ₁, hρ₁, hDF_ball₁⟩ := hDF_loc 1 zero_lt_one
  let M_DF : ℝ := max M_DF₀ 0 + 2
  have hMDF_pos : 0 < M_DF := by dsimp [M_DF]; positivity
  have hDF_bound_ball : ∀ z₀ ∈ Z '' (K_I₀ ×ˢ K_J), ∀ z, dist z z₀ < ρ₁ →
      z ∈ U ×ˢ D ∧ ‖DF_pack z‖ ≤ M_DF := fun z₀ hz₀ z hz ↦ by
    obtain ⟨hzU, hdiff⟩ := hDF_ball₁ z₀ hz₀ z hz
    refine ⟨hzU, ?_⟩
    have h1 : ‖DF_pack z‖ ≤ ‖DF_pack z - DF_pack z₀‖ + ‖DF_pack z₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (DF_pack z - DF_pack z₀) (DF_pack z₀)
    have h2 : ‖DF_pack z₀‖ ≤ M_DF₀ := hM_DF₀ z₀ hz₀
    dsimp [M_DF]; linarith [le_max_left M_DF₀ 0]
  have hH_ball_lip : ∀ z₀ ∈ Z '' (K_I₀ ×ˢ K_J), ∀ z, dist z z₀ < ρ₁ →
      ‖H_pack z - H_pack z₀‖ ≤ M_DF * ‖z - z₀‖ := fun z₀ hz₀ z hz ↦ by
    have hconv : Convex ℝ (Metric.ball z₀ ρ₁) := convex_ball z₀ ρ₁
    have hdiff : ∀ y ∈ Metric.ball z₀ ρ₁,
        HasFDerivWithinAt H_pack (DF_pack y) (Metric.ball z₀ ρ₁) y := fun y hy ↦
      ((hH1.contDiffAt (hU_prod.mem_nhds
        (hDF_bound_ball z₀ hz₀ y hy).1)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff
      (fun y hy ↦ (hDF_bound_ball z₀ hz₀ y hy).2) (Metric.mem_ball_self hρ₁) hz
  have hH_ball_taylor : ∀ ε' : ℝ, 0 < ε' → ∃ ρ > 0, ∀ z₀ ∈ Z '' (K_I₀ ×ˢ K_J),
      ∀ z, dist z z₀ < ρ →
        ‖H_pack z - H_pack z₀ - DF_pack z₀ (z - z₀)‖ ≤ ε' * ‖z - z₀‖ := by
    intro ε' hε'
    obtain ⟨ρ, hρ, hDF_ε⟩ := hDF_loc ε' hε'
    refine ⟨ρ, hρ, fun z₀ hz₀ z hz ↦ ?_⟩
    have hconv : Convex ℝ (Metric.ball z₀ ρ) := convex_ball z₀ ρ
    have hdiff : ∀ y ∈ Metric.ball z₀ ρ,
        HasFDerivWithinAt (fun y' ↦ H_pack y' - DF_pack z₀ y')
          (DF_pack y - DF_pack z₀) (Metric.ball z₀ ρ) y := fun y hy ↦
      (((hH1.contDiffAt (hU_prod.mem_nhds (hDF_ε z₀ hz₀ y hy).1)).differentiableAt
        one_ne_zero).hasFDerivAt.sub (DF_pack z₀).hasFDerivAt).hasFDerivWithinAt
    have hmvt := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff
      (fun y hy ↦ (hDF_ε z₀ hz₀ y hy).2) (Metric.mem_ball_self hρ) hz
    refine hmvt.trans_eq' ?_
    congr 1; rw [map_sub]; abel
  have hZ_uc := Metric.uniformContinuousOn_iff.mp
    (hK₀_comp.uniformContinuousOn_of_continuous (hZ_cont.mono hK₀_sub))
  obtain ⟨η_unif, hη_unif, hZ_unif⟩ := hZ_uc (ρ₁ / 2) (half_pos hρ₁)
  let δ := min δ₁ (η_unif / 2)
  have hδ : 0 < δ := lt_min hδ₁ (half_pos hη_unif)
  let K_I := Icc (r - δ) (r + δ)
  have hr_KI : r ∈ K_I := ⟨by linarith, by linarith⟩
  have hKI_KI₀ : K_I ⊆ K_I₀ := Icc_subset_Icc (by linarith [min_le_left δ₁ (η_unif / 2)])
    (by linarith [min_le_left δ₁ (η_unif / 2)])
  have hKI_sub : K_I ⊆ I := hKI_KI₀.trans hKI₀_sub
  have hK_sub : K_I ×ˢ K_J ⊆ U := Set.prod_mono hKI_sub hKJ_sub
  have hK_comp : IsCompact (K_I ×ˢ K_J) := isCompact_Icc.prod isCompact_Icc
  have hZ_dist_bd : ∀ q ∈ K_I ×ˢ K_J, dist (Z q) (Z (r, q.2)) < ρ₁ := fun q hq ↦ by
    have hd : dist q (r, q.2) < η_unif := by
      rw [Prod.dist_eq]
      refine max_lt ?_ (by simpa using hη_unif)
      rw [Real.dist_eq, abs_lt]
      dsimp [K_I] at hq
      constructor <;> linarith [hq.1.1, hq.1.2, min_le_right δ₁ (η_unif / 2)]
    exact (hZ_unif q ⟨hKI_KI₀ hq.1, hq.2⟩ (r, q.2) ⟨hr_KI₀, hq.2⟩ hd).trans (half_lt_self hρ₁)
  obtain ⟨M_v, hM_v⟩ := hK_comp.exists_bound_of_continuousOn (hv_cont.mono hK_sub)
  obtain ⟨M_G, hM_G⟩ := hK_comp.exists_bound_of_continuousOn (hG_cont.mono hK_sub)
  let Mv0 : ℝ := max M_v 0
  let MG0 : ℝ := max M_G 0
  have hMv_lip : ∀ q ∈ K_I ×ˢ K_J, ‖u q - u (r, q.2)‖ ≤ Mv0 * |q.1 - r| := fun q hq ↦ by
    have hmvt := (convex_Icc (r - δ) (r + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ u (t, q.2)) (f' := fun t ↦ v (t, q.2)) (C := Mv0)
      (fun t ht ↦ (hu_fst_deriv (t, q.2) ⟨hKI_sub ht, hKJ_sub hq.2⟩).hasDerivWithinAt)
      (fun t ht ↦ (hM_v (t, q.2) ⟨ht, hq.2⟩).trans (le_max_left _ _)) hr_KI hq.1
    simpa [Real.norm_eq_abs] using hmvt
  have hMw_lip : ∀ q ∈ K_I ×ˢ K_J, ‖w q - w (r, q.2)‖ ≤ MG0 * |q.1 - r| := fun q hq ↦ by
    have hmvt := (convex_Icc (r - δ) (r + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ w (t, q.2)) (f' := fun t ↦ G (t, q.2)) (C := MG0)
      (fun t ht ↦ (hw_fst_deriv (t, q.2) ⟨hKI_sub ht, hKJ_sub hq.2⟩).hasDerivWithinAt)
      (fun t ht ↦ (hM_G (t, q.2) ⟨ht, hq.2⟩).trans (le_max_left _ _)) hr_KI hq.1
    simpa [Real.norm_eq_abs] using hmvt
  obtain ⟨C_φ', hCφ'0, hCφ'⟩ :
      ∃ C_φ' : ℝ, 0 ≤ C_φ' ∧ ∀ x ∈ K_I, ‖φ' x - φ' r‖ ≤ C_φ' * |x - r| := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ''.mono hKI_sub)
    refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
    have hmvt := (convex_Icc (r - δ) (r + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hφ'_diff t (hKI_sub ht)).hasDerivWithinAt)
      (fun t ht ↦ (hC t ht).trans (le_max_left C 0)) hr_KI hx
    simpa [Real.norm_eq_abs] using hmvt
  let M_len : ℝ := max l₀ l - min l₀ l
  have hMlen0 : 0 ≤ M_len := by dsimp [M_len]; linarith [min_le_max (a := l₀) (b := l)]
  have hv_lip : ∃ C_v : ℝ, 0 ≤ C_v ∧ ∀ q ∈ K_I ×ˢ K_J, ‖v q - v (r, q.2)‖ ≤ C_v * |q.1 - r| := by
    let c₀ : ℝ := C_φ' + M_len * M_DF * (1 + Mv0 + MG0)
    have hc₀0 : 0 ≤ c₀ := by dsimp [c₀, Mv0, MG0]; positivity
    refine ⟨c₀ * Real.exp (M_DF * M_len), by positivity, fun q hq ↦ ?_⟩
    let φ_lip : ℝ → ℝ := fun s ↦ ‖v (q.1, s) - v (r, s)‖
    have hφ_c : ContinuousOn φ_lip K_J :=
      ((hv_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hKI_sub hq.1, hKJ_sub hs⟩).sub
        (hv_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨hr, hKJ_sub hs⟩)).norm
    have hint_diff : ∀ s ∈ K_J,
        v (q.1, s) - v (r, s) = (φ' q.1 - φ' r) + ∫ τ in l₀..s,
          (H_pack (Z (q.1, τ)) - H_pack (Z (r, τ))) := fun s hs ↦ by
      have hsub_uIcc : uIcc l₀ s ⊆ K_J := (convex_Icc _ _).ordConnected.uIcc_subset hl₀_KJ hs
      have hi1 : IntervalIntegrable (fun τ ↦ H_pack (Z (q.1, τ))) volume l₀ s :=
        ((hG_cont.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
          fun τ hτ ↦ ⟨hq.1, hsub_uIcc hτ⟩).intervalIntegrable (μ := volume)
      have hi2 : IntervalIntegrable (fun τ ↦ H_pack (Z (r, τ))) volume l₀ s :=
        ((hG_cont.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
          fun τ hτ ↦ ⟨hr_KI, hsub_uIcc hτ⟩).intervalIntegrable (μ := volume)
      rw [hv_eq (q.1, s) ⟨hKI_sub hq.1, hKJ_sub hs⟩, hv_eq (r, s) ⟨hr, hKJ_sub hs⟩,
        add_sub_add_comm, ← intervalIntegral.integral_sub hi1 hi2]
    have hstep_bd : ∀ τ ∈ K_J,
        ‖H_pack (Z (q.1, τ)) - H_pack (Z (r, τ))‖ ≤
          M_DF * (1 + Mv0 + MG0) * |q.1 - r| + M_DF * φ_lip τ := fun τ hτ ↦ by
      have hbd := hH_ball_lip (Z (r, τ)) ⟨(r, τ), ⟨hr_KI₀, hτ⟩, rfl⟩ (Z (q.1, τ))
        (hZ_dist_bd (q.1, τ) ⟨hq.1, hτ⟩)
      have hnormZ : ‖Z (q.1, τ) - Z (r, τ)‖ ≤ (1 + Mv0 + MG0) * |q.1 - r| + φ_lip τ := by
        have h1 : ‖(q.1, τ) - (r, τ)‖ = |q.1 - r| := by
          simp [Prod.norm_def, Real.norm_eq_abs]
        have h2 : ‖u (q.1, τ) - u (r, τ)‖ ≤ Mv0 * |q.1 - r| := hMv_lip (q.1, τ) ⟨hq.1, hτ⟩
        have h3 : ‖w (q.1, τ) - w (r, τ)‖ ≤ MG0 * |q.1 - r| := hMw_lip (q.1, τ) ⟨hq.1, hτ⟩
        have hmax : ‖Z (q.1, τ) - Z (r, τ)‖ ≤
            |q.1 - r| + Mv0 * |q.1 - r| + φ_lip τ + MG0 * |q.1 - r| := by
          refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
          · rw [show ((Z (q.1, τ) - Z (r, τ)).1) = (q.1, τ) - (r, τ) from rfl, h1]
            have : 0 ≤ Mv0 * |q.1 - r| := by dsimp [Mv0]; positivity
            have : 0 ≤ MG0 * |q.1 - r| := by dsimp [MG0]; positivity
            linarith [norm_nonneg (v (q.1, τ) - v (r, τ))]
          · change ‖u (q.1, τ) - u (r, τ)‖ ≤ _
            have : 0 ≤ MG0 * |q.1 - r| := by dsimp [MG0]; positivity
            linarith [abs_nonneg (q.1 - r), norm_nonneg (v (q.1, τ) - v (r, τ))]
          · change φ_lip τ ≤ _
            have : 0 ≤ Mv0 * |q.1 - r| := by dsimp [Mv0]; positivity
            have : 0 ≤ MG0 * |q.1 - r| := by dsimp [MG0]; positivity
            linarith [abs_nonneg (q.1 - r)]
          · change ‖w (q.1, τ) - w (r, τ)‖ ≤ _
            have : 0 ≤ Mv0 * |q.1 - r| := by dsimp [Mv0]; positivity
            linarith [abs_nonneg (q.1 - r), norm_nonneg (v (q.1, τ) - v (r, τ))]
        linarith
      exact hbd.trans ((mul_le_mul_of_nonneg_left hnormZ hMDF_pos.le).trans_eq (by ring))
    have hint_c : ∀ a₁ b₁ : ℝ, a₁ ≤ b₁ → Icc a₁ b₁ ⊆ K_J →
        ‖∫ τ in a₁..b₁, (H_pack (Z (q.1, τ)) - H_pack (Z (r, τ)))‖ ≤
          M_DF * (1 + Mv0 + MG0) * |q.1 - r| * (b₁ - a₁) + M_DF * ∫ τ in a₁..b₁, φ_lip τ := by
      intro a₁ b₁ hab₁ hsub₁
      have hu1 : uIcc a₁ b₁ ⊆ K_J := (uIcc_of_le hab₁).symm ▸ hsub₁
      have hic : IntervalIntegrable (fun τ ↦ ‖H_pack (Z (q.1, τ)) - H_pack (Z (r, τ))‖)
          volume a₁ b₁ :=
        (((hG_cont.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
          fun τ hτ ↦ ⟨hq.1, hu1 hτ⟩).sub
          ((hG_cont.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
          fun τ hτ ↦ ⟨hr_KI, hu1 hτ⟩)).norm.intervalIntegrable (μ := volume)
      have hir : IntervalIntegrable (fun τ ↦
          M_DF * (1 + Mv0 + MG0) * |q.1 - r| + M_DF * φ_lip τ) volume a₁ b₁ :=
        intervalIntegrable_const.add
          (((hφ_c.mono hu1).intervalIntegrable (μ := volume)).const_mul M_DF)
      calc ‖∫ τ in a₁..b₁, (H_pack (Z (q.1, τ)) - H_pack (Z (r, τ)))‖
          ≤ ∫ τ in a₁..b₁, ‖H_pack (Z (q.1, τ)) - H_pack (Z (r, τ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hab₁
        _ ≤ ∫ τ in a₁..b₁, (M_DF * (1 + Mv0 + MG0) * |q.1 - r| + M_DF * φ_lip τ) :=
            intervalIntegral.integral_mono_on (μ := volume) hab₁ hic hir
              fun τ hτ ↦ hstep_bd τ (hsub₁ hτ)
        _ = M_DF * (1 + Mv0 + MG0) * |q.1 - r| * (b₁ - a₁) + M_DF * ∫ τ in a₁..b₁, φ_lip τ := by
            rw [intervalIntegral.integral_add intervalIntegrable_const
              (((hφ_c.mono hu1).intervalIntegrable (μ := volume)).const_mul M_DF),
              intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
            ring
    have hgr := linear_volterra_gronwall_signed hl₀_KJ hMDF_pos.le hφ_c
      (C₀ := c₀ * |q.1 - r|)
      (fun s hs ↦ by
        have hsK : s ∈ K_J := ⟨(min_le_left _ _).trans hs.1, hs.2⟩
        have hmain := (norm_add_le _ _).trans
          (add_le_add (hCφ' q.1 hq.1) (hint_c l₀ s hs.1 (Icc_subset_Icc (min_le_left _ _) hs.2)))
        rw [← hint_diff s hsK] at hmain
        have : M_DF * (1 + Mv0 + MG0) * |q.1 - r| * (s - l₀) ≤
            M_DF * (1 + Mv0 + MG0) * |q.1 - r| * M_len := by
          refine mul_le_mul_of_nonneg_left ?_ (by dsimp [Mv0, MG0]; positivity)
          dsimp [M_len]; linarith [hs.2, min_le_left l₀ l]
        dsimp [φ_lip, c₀] at hmain ⊢; linarith)
      (fun s hs ↦ by
        have hsK : s ∈ K_J := ⟨hs.1, hs.2.trans (le_max_left _ _)⟩
        have hnorm_eq : ‖v (q.1, s) - v (r, s)‖ =
            ‖(φ' q.1 - φ' r) - ∫ τ in s..l₀, (H_pack (Z (q.1, τ)) - H_pack (Z (r, τ)))‖ := by
          rw [hint_diff s hsK, intervalIntegral.integral_symm l₀ s, sub_neg_eq_add]
        have hmain_sub := (norm_sub_le _ _).trans
          (add_le_add (hCφ' q.1 hq.1) (hint_c s l₀ hs.2 (Icc_subset_Icc hs.1 (le_max_left _ _))))
        rw [← hnorm_eq] at hmain_sub
        have : M_DF * (1 + Mv0 + MG0) * |q.1 - r| * (l₀ - s) ≤
            M_DF * (1 + Mv0 + MG0) * |q.1 - r| * M_len := by
          refine mul_le_mul_of_nonneg_left ?_ (by dsimp [Mv0, MG0]; positivity)
          dsimp [M_len]; linarith [hs.1, le_max_left l₀ l]
        dsimp [φ_lip, c₀] at hmain_sub ⊢; linarith)
    have h1 := hgr q.2 hq.2
    have hexp : Real.exp (M_DF * |q.2 - l₀|) ≤ Real.exp (M_DF * M_len) := by
      gcongr
      rw [abs_le]; dsimp [M_len]
      constructor <;> linarith [hq.2.1, hq.2.2, min_le_left l₀ l, le_max_left l₀ l]
    exact h1.trans (by
      calc c₀ * |q.1 - r| * Real.exp (M_DF * |q.2 - l₀|)
          ≤ c₀ * |q.1 - r| * Real.exp (M_DF * M_len) := by gcongr
        _ = c₀ * Real.exp (M_DF * M_len) * |q.1 - r| := by ring)
  obtain ⟨C_v, hCv0, hCv⟩ := hv_lip
  let C_lipZ : ℝ := 1 + Mv0 + C_v + MG0
  have hClipZ_pos : 0 < C_lipZ := by dsimp [C_lipZ, Mv0, MG0]; positivity
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let ε₀ : ℝ := ε / (Real.exp (M_DF * M_len) * (1 + M_len) + 1)
  have hε₀ : 0 < ε₀ := div_pos hε (by positivity)
  let ε₁ : ℝ := ε₀ / (4 * C_lipZ)
  have hε₁ : 0 < ε₁ := div_pos hε₀ (by positivity)
  let ε₂ : ℝ := ε₀ / (4 * (M_DF + 1))
  have hε₂ : 0 < ε₂ := div_pos hε₀ (by positivity)
  obtain ⟨ρ_t, hρ_t, hH_taylor⟩ := hH_ball_taylor ε₁ hε₁
  have hφ'_ev : ∀ᶠ h in 𝓝 (0 : ℝ), ‖φ' (r + h) - φ' r - h • φ'' r‖ ≤ ε₀ * |h| := by
    have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp (hφ'_diff r hr)).bound hε₀
    filter_upwards [ho] with h hh
    simpa [Real.norm_eq_abs] using hh
  obtain ⟨η_φ, hη_φ, hball_φ⟩ := Metric.mem_nhds_iff.mp hφ'_ev
  have hK_v_uc := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous (hv_cont.mono hK_sub))
  have hK_G_uc := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous (hG_cont.mono hK_sub))
  have hZ_uc' := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous (hZ_cont.mono hK_sub))
  obtain ⟨η_v, hη_v, huc_v⟩ := hK_v_uc ε₂ hε₂
  obtain ⟨η_G, hη_G, huc_G⟩ := hK_G_uc ε₂ hε₂
  obtain ⟨η_Z, hη_Z, huc_Z⟩ := hZ_uc' ρ_t hρ_t
  let η := min δ (min η_φ (min η_v (min η_G η_Z)))
  have hη : 0 < η := lt_min hδ (lt_min hη_φ (lt_min hη_v (lt_min hη_G hη_Z)))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with h hh_ball
  have hh_abs : |h| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hh_ball
  have hrh_KI : r + h ∈ K_I := ⟨by linarith [abs_lt.mp (hh_abs.trans_le (min_le_left _ _))],
    by linarith [abs_lt.mp (hh_abs.trans_le (min_le_left _ _))]⟩
  have hKI_uIcc : uIcc r (r + h) ⊆ K_I := (convex_Icc _ _).ordConnected.uIcc_subset hr_KI hrh_KI
  have hmvt_uIcc_E : ∀ (g g' : ℝ → E) (d₀ : E) (c₀ : ℝ),
      (∀ t ∈ uIcc r (r + h), HasDerivAt g (g' t) t) →
      (∀ t ∈ uIcc r (r + h), ‖g' t - d₀‖ ≤ c₀) →
      ‖g (r + h) - g r - h • d₀‖ ≤ c₀ * |h| := fun g g' d₀ c₀ hg hd ↦ by
    have hle := (convex_uIcc r (r + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ g t - t • d₀) (f' := fun t ↦ g' t - d₀) (C := c₀)
      (fun t ht ↦ ((hg t ht).sub (by simpa using (hasDerivAt_id t).smul_const d₀)).hasDerivWithinAt)
      hd Set.left_mem_uIcc Set.right_mem_uIcc
    have heq : (g (r + h) - (r + h) • d₀) - (g r - r • d₀) = g (r + h) - g r - h • d₀ := by
      rw [add_smul]; abel
    rwa [heq, (show ‖r + h - r‖ = |h| by simp [Real.norm_eq_abs])] at hle
  have ht_r_le : ∀ t ∈ uIcc r (r + h), |t - r| ≤ |h| := fun t ht ↦ by
    rcases le_total r (r + h) with hle | hle
    · rw [uIcc_of_le hle] at ht
      rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith)]; linarith [ht.2]
    · rw [uIcc_of_ge hle] at ht
      rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith)]; linarith [ht.1]
  have hu_mvt : ∀ τ ∈ K_J, ‖u (r + h, τ) - u (r, τ) - h • v (r, τ)‖ ≤ ε₂ * |h| := fun τ hτ ↦
    hmvt_uIcc_E (fun t ↦ u (t, τ)) (fun t ↦ v (t, τ)) (v (r, τ)) ε₂
      (fun t ht ↦ hu_fst_deriv (t, τ) ⟨hKI_sub (hKI_uIcc ht), hKJ_sub hτ⟩) fun t ht ↦ by
        have hd : dist (t, τ) (r, τ) < η_v := by
          rw [Prod.dist_eq]; refine max_lt ?_ (by simpa using hη_v)
          simpa [Real.dist_eq] using (ht_r_le t ht).trans_lt (hh_abs.trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        have hlt := huc_v (t, τ) ⟨hKI_uIcc ht, hτ⟩ (r, τ) ⟨hr_KI, hτ⟩ hd
        rw [dist_eq_norm] at hlt; exact hlt.le
  have hw_mvt : ∀ τ ∈ K_J, ‖w (r + h, τ) - w (r, τ) - h • G (r, τ)‖ ≤ ε₂ * |h| := fun τ hτ ↦
    hmvt_uIcc_E (fun t ↦ w (t, τ)) (fun t ↦ G (t, τ)) (G (r, τ)) ε₂
      (fun t ht ↦ hw_fst_deriv (t, τ) ⟨hKI_sub (hKI_uIcc ht), hKJ_sub hτ⟩) fun t ht ↦ by
        have hd : dist (t, τ) (r, τ) < η_G := by
          rw [Prod.dist_eq]; refine max_lt ?_ (by simpa using hη_G)
          simpa [Real.dist_eq] using (ht_r_le t ht).trans_lt (hh_abs.trans_le
            ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_left _ _)))))
        have hlt := huc_G (t, τ) ⟨hKI_uIcc ht, hτ⟩ (r, τ) ⟨hr_KI, hτ⟩ hd
        rw [dist_eq_norm] at hlt; exact hlt.le
  have hφ'_bd : ‖φ' (r + h) - φ' r - h • φ'' r‖ ≤ ε₀ * |h| :=
    hball_φ (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using
      hh_abs.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  let embX : (ℝ × ℝ) × E × E × E := ((1, 0), 0, 0, 0)
  let embU : E →L[ℝ] ((ℝ × ℝ) × E × E × E) :=
    (0 : E →L[ℝ] (ℝ × ℝ)).prod
      ((ContinuousLinearMap.id ℝ E).prod ((0 : E →L[ℝ] E).prod (0 : E →L[ℝ] E)))
  let embV : E →L[ℝ] ((ℝ × ℝ) × E × E × E) :=
    (0 : E →L[ℝ] (ℝ × ℝ)).prod
      ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E)))
  let embW : E →L[ℝ] ((ℝ × ℝ) × E × E × E) :=
    (0 : E →L[ℝ] (ℝ × ℝ)).prod
      ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)))
  let g : ℝ → ℝ := fun s ↦ ‖v (r + h, s) - v (r, s) - h • Vx (r, s)‖
  have hg_c : ContinuousOn g K_J :=
    (((hv_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs ↦ ⟨hKI_sub hrh_KI, hKJ_sub hs⟩).sub
      (hv_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hr, hKJ_sub hs⟩)).sub
      ((continuousOn_const (c := h)).smul
        (hVx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨hr, hKJ_sub hs⟩))).norm
  have hstep_bd : ∀ τ ∈ K_J,
      ‖H_pack (Z (r + h, τ)) - H_pack (Z (r, τ)) - h •
        (DF (r, τ) embX + DF (r, τ) (embU (v (r, τ))) + DF (r, τ) (embV (Vx (r, τ))) +
          DF (r, τ) (embW (G (r, τ))))‖ ≤ ε₀ * |h| + M_DF * g τ := by
    intro τ hτ
    have hd_Z_t : dist (Z (r + h, τ)) (Z (r, τ)) < ρ_t := by
      have hd : dist (r + h, τ) (r, τ) < η_Z := by
        rw [Prod.dist_eq]; refine max_lt ?_ (by simpa using hη_Z)
        simpa [Real.dist_eq] using hh_abs.trans_le
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _))))
      exact huc_Z (r + h, τ) ⟨hrh_KI, hτ⟩ (r, τ) ⟨hr_KI, hτ⟩ hd
    have htaylor := hH_taylor (Z (r, τ)) ⟨(r, τ), ⟨hr_KI₀, hτ⟩, rfl⟩ (Z (r + h, τ)) hd_Z_t
    have hnormZ : ‖Z (r + h, τ) - Z (r, τ)‖ ≤ C_lipZ * |h| := by
      have h1 : ‖(r + h, τ) - (r, τ)‖ = |h| := by
        simp [Prod.norm_def, Real.norm_eq_abs]
      have h2 : ‖u (r + h, τ) - u (r, τ)‖ ≤ Mv0 * |h| := by
        simpa using hMv_lip (r + h, τ) ⟨hrh_KI, hτ⟩
      have h3 : ‖v (r + h, τ) - v (r, τ)‖ ≤ C_v * |h| := by
        simpa using hCv (r + h, τ) ⟨hrh_KI, hτ⟩
      have h4 : ‖w (r + h, τ) - w (r, τ)‖ ≤ MG0 * |h| := by
        simpa using hMw_lip (r + h, τ) ⟨hrh_KI, hτ⟩
      refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
      · rw [show ((Z (r + h, τ) - Z (r, τ)).1) = (r + h, τ) - (r, τ) from rfl, h1]
        dsimp [C_lipZ, Mv0, MG0]
        nlinarith [abs_nonneg h, hCv0, le_max_right M_v 0, le_max_right M_G 0]
      · change ‖u (r + h, τ) - u (r, τ)‖ ≤ C_lipZ * |h|
        refine h2.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        dsimp [C_lipZ, MG0]; linarith [hCv0, le_max_right M_G 0]
      · change ‖v (r + h, τ) - v (r, τ)‖ ≤ C_lipZ * |h|
        refine h3.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        dsimp [C_lipZ, Mv0, MG0]; linarith [le_max_right M_v 0, le_max_right M_G 0]
      · change ‖w (r + h, τ) - w (r, τ)‖ ≤ C_lipZ * |h|
        refine h4.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        dsimp [C_lipZ, Mv0]; linarith [hCv0, le_max_right M_v 0]
    have ht1 : ‖H_pack (Z (r + h, τ)) - H_pack (Z (r, τ)) -
        DF (r, τ) (Z (r + h, τ) - Z (r, τ))‖ ≤ (ε₀ / 4) * |h| := by
      calc ‖H_pack (Z (r + h, τ)) - H_pack (Z (r, τ)) - DF (r, τ) (Z (r + h, τ) - Z (r, τ))‖
          ≤ ε₁ * ‖Z (r + h, τ) - Z (r, τ)‖ := htaylor
        _ ≤ ε₁ * (C_lipZ * |h|) := mul_le_mul_of_nonneg_left hnormZ hε₁.le
        _ = (ε₀ / 4) * |h| := by dsimp [ε₁]; field_simp [hClipZ_pos.ne']
    let remZ : (ℝ × ℝ) × E × E × E :=
      ((0, 0), u (r + h, τ) - u (r, τ) - h • v (r, τ),
        v (r + h, τ) - v (r, τ) - h • Vx (r, τ),
        w (r + h, τ) - w (r, τ) - h • G (r, τ))
    let d_lin : (ℝ × ℝ) × E × E × E :=
      embX + embU (v (r, τ)) + embV (Vx (r, τ)) + embW (G (r, τ))
    have hsplitZ : Z (r + h, τ) - Z (r, τ) - h • d_lin = remZ := by
      ext <;> simp [Z, embX, embU, embV, embW, remZ, d_lin]
    have hnorm_remZ : ‖remZ‖ ≤ max (ε₂ * |h|) (g τ) := by
      refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
      · rw [show remZ.1 = (0 : ℝ × ℝ) from rfl, norm_zero]
        exact le_max_of_le_right (norm_nonneg _)
      · exact le_max_of_le_left (hu_mvt τ hτ)
      · exact le_max_of_le_right le_rfl
      · exact le_max_of_le_left (hw_mvt τ hτ)
    have hDF_rt : ‖DF (r, τ)‖ ≤ M_DF :=
      (hDF_bound_ball (Z (r, τ)) ⟨(r, τ), ⟨hr_KI₀, hτ⟩, rfl⟩ (Z (r, τ))
        (Metric.mem_ball_self hρ₁)).2
    have hDF_rem : ‖DF (r, τ) remZ‖ ≤ (ε₀ / 2) * |h| + M_DF * g τ := by
      have h1 : ‖DF (r, τ) remZ‖ ≤ M_DF * ‖remZ‖ :=
        ((DF (r, τ)).le_opNorm remZ).trans
          (mul_le_mul_of_nonneg_right hDF_rt (norm_nonneg _))
      have h2 : M_DF * ‖remZ‖ ≤ M_DF * (ε₂ * |h| + g τ) :=
        mul_le_mul_of_nonneg_left
          (hnorm_remZ.trans (max_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_left (mul_nonneg hε₂.le (abs_nonneg _)))))
          hMDF_pos.le
      have h3 : M_DF * ε₂ ≤ ε₀ / 2 := by
        have hM_le : M_DF ≤ 2 * (M_DF + 1) := by linarith
        dsimp [ε₂]
        calc M_DF * (ε₀ / (4 * (M_DF + 1)))
            ≤ (2 * (M_DF + 1)) * (ε₀ / (4 * (M_DF + 1))) :=
              mul_le_mul_of_nonneg_right hM_le (div_nonneg hε₀.le (by positivity))
          _ = ε₀ / 2 := by
              rw [mul_div_assoc', mul_comm (2 * (M_DF + 1)) ε₀, mul_div_assoc,
                show 4 * (M_DF + 1) = (2 * (M_DF + 1)) * 2 by ring,
                div_mul_eq_div_div, div_self (by positivity)]; ring
      calc ‖DF (r, τ) remZ‖
          ≤ M_DF * (ε₂ * |h| + g τ) := h1.trans h2
        _ = (M_DF * ε₂) * |h| + M_DF * g τ := by ring
        _ ≤ (ε₀ / 2) * |h| + M_DF * g τ :=
            add_le_add (mul_le_mul_of_nonneg_right h3 (abs_nonneg h)) le_rfl
    have hlin_sum : DF (r, τ) embX + DF (r, τ) (embU (v (r, τ))) +
        DF (r, τ) (embV (Vx (r, τ))) + DF (r, τ) (embW (G (r, τ))) =
        DF (r, τ) d_lin := by
      simp only [d_lin, map_add]
    have hDF_split : DF (r, τ) (Z (r + h, τ) - Z (r, τ)) - h • DF (r, τ) d_lin =
        DF (r, τ) remZ := by
      rw [← hsplitZ, map_sub, map_sub, map_smul, map_sub]
    have hfull : H_pack (Z (r + h, τ)) - H_pack (Z (r, τ)) - h •
        (DF (r, τ) embX + DF (r, τ) (embU (v (r, τ))) + DF (r, τ) (embV (Vx (r, τ))) +
          DF (r, τ) (embW (G (r, τ)))) =
        (H_pack (Z (r + h, τ)) - H_pack (Z (r, τ)) - DF (r, τ) (Z (r + h, τ) - Z (r, τ))) +
          DF (r, τ) remZ := by
      rw [hlin_sum, ← hDF_split]; abel
    rw [hfull]
    have h34 : (ε₀ / 4) * |h| + (ε₀ / 2) * |h| ≤ ε₀ * |h| := by
      calc (ε₀ / 4) * |h| + (ε₀ / 2) * |h|
          = (3 / 4 * ε₀) * |h| := by ring
        _ ≤ ε₀ * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    calc ‖(H_pack (Z (r + h, τ)) - H_pack (Z (r, τ)) - DF (r, τ) (Z (r + h, τ) - Z (r, τ))) +
          DF (r, τ) remZ‖
        ≤ ‖H_pack (Z (r + h, τ)) - H_pack (Z (r, τ)) - DF (r, τ) (Z (r + h, τ) - Z (r, τ))‖ +
          ‖DF (r, τ) remZ‖ := norm_add_le _ _
      _ ≤ (ε₀ / 4) * |h| + ((ε₀ / 2) * |h| + M_DF * g τ) := add_le_add ht1 hDF_rem
      _ ≤ ε₀ * |h| + M_DF * g τ := by linarith [h34]
  have hint_split : ∀ s ∈ K_J, v (r + h, s) - v (r, s) - h • Vx (r, s) =
      (φ' (r + h) - φ' r - h • φ'' r) + ∫ τ in l₀..s,
        (H_pack (Z (r + h, τ)) - H_pack (Z (r, τ)) - h •
          (DF (r, τ) embX + DF (r, τ) (embU (v (r, τ))) + DF (r, τ) (embV (Vx (r, τ))) +
            DF (r, τ) (embW (G (r, τ))))) := fun s hs ↦ by
    have hu : uIcc l₀ s ⊆ K_J := (convex_Icc _ _).ordConnected.uIcc_subset hl₀_KJ hs
    have h1 := hv_eq (r + h, s) ⟨hKI_sub hrh_KI, hKJ_sub hs⟩
    have h2 := hv_eq (r, s) ⟨hr, hKJ_sub hs⟩
    have h3 := hVx_eq (r, s) ⟨hr, hKJ_sub hs⟩
    dsimp only at h1 h2 h3
    have hi1 : IntervalIntegrable (fun τ ↦ H_pack (Z (r + h, τ))) volume l₀ s :=
      ((hG_cont.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hrh_KI, hu hτ⟩).intervalIntegrable (μ := volume)
    have hi2 : IntervalIntegrable (fun τ ↦ H_pack (Z (r, τ))) volume l₀ s :=
      ((hG_cont.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hr_KI, hu hτ⟩).intervalIntegrable (μ := volume)
    have hDF_slice : ContinuousOn (fun τ ↦ DF (r, τ)) (uIcc l₀ s) :=
      (hDF_cont.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hr_KI, hu hτ⟩
    have harg_slice : ContinuousOn (fun τ ↦
        (((1 : ℝ), (0 : ℝ)), v (r, τ), Vx (r, τ), G (r, τ))) (uIcc l₀ s) :=
      continuousOn_const.prodMk
        (((hv_cont.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
          fun τ hτ ↦ ⟨hr_KI, hu hτ⟩).prodMk
          (((hVx_cont.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
            fun τ hτ ↦ ⟨hr_KI, hu hτ⟩).prodMk
            ((hG_cont.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
              fun τ hτ ↦ ⟨hr_KI, hu hτ⟩)))
    have hi3 : IntervalIntegrable (fun τ ↦ h •
        DF (r, τ) (((1 : ℝ), (0 : ℝ)), v (r, τ), Vx (r, τ), G (r, τ))) volume l₀ s :=
      (continuousOn_const.smul (hDF_slice.clm_apply harg_slice)).intervalIntegrable (μ := volume)
    rw [h1, h2, h3, smul_add, ← intervalIntegral.integral_smul,
      show (φ' (r + h) + ∫ τ in l₀..s, H_pack (Z (r + h, τ))) -
        (φ' r + ∫ τ in l₀..s, H_pack (Z (r, τ))) -
        (h • φ'' r + ∫ τ in l₀..s, h •
          DF (r, τ) (((1 : ℝ), (0 : ℝ)), v (r, τ), Vx (r, τ), G (r, τ))) =
        (φ' (r + h) - φ' r - h • φ'' r) +
        ((∫ τ in l₀..s, H_pack (Z (r + h, τ))) - (∫ τ in l₀..s, H_pack (Z (r, τ))) -
          ∫ τ in l₀..s, h • DF (r, τ) (((1 : ℝ), (0 : ℝ)), v (r, τ), Vx (r, τ), G (r, τ))) by abel]
    congr 1
    rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_sub (hi1.sub hi2) hi3]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hsplit_arg : (((1 : ℝ), (0 : ℝ)), v (r, τ), Vx (r, τ), G (r, τ)) =
        embX + embU (v (r, τ)) + embV (Vx (r, τ)) + embW (G (r, τ)) := by
      ext <;> simp [embX, embU, embV, embW]
    rw [hsplit_arg, map_add, map_add, map_add]
  have hint_c : ∀ a₁ b₁ : ℝ, a₁ ≤ b₁ → Icc a₁ b₁ ⊆ K_J →
      ‖∫ τ in a₁..b₁, (H_pack (Z (r + h, τ)) - H_pack (Z (r, τ)) - h •
        (DF (r, τ) embX + DF (r, τ) (embU (v (r, τ))) + DF (r, τ) (embV (Vx (r, τ))) +
          DF (r, τ) (embW (G (r, τ)))))‖ ≤ ε₀ * |h| * (b₁ - a₁) + M_DF * ∫ τ in a₁..b₁, g τ := by
    intro a₁ b₁ hab₁ hsub₁
    have hu1 : uIcc a₁ b₁ ⊆ K_J := (uIcc_of_le hab₁).symm ▸ hsub₁
    have hDF_r : ContinuousOn (fun τ ↦ DF (r, τ)) (uIcc a₁ b₁) :=
      (hDF_cont.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hr_KI, hu1 hτ⟩
    have hH_rh : ContinuousOn (fun τ ↦ H_pack (Z (r + h, τ))) (uIcc a₁ b₁) :=
      (hG_cont.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hrh_KI, hu1 hτ⟩
    have hH_r : ContinuousOn (fun τ ↦ H_pack (Z (r, τ))) (uIcc a₁ b₁) :=
      (hG_cont.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hr_KI, hu1 hτ⟩
    have hvr : ContinuousOn (fun τ ↦ v (r, τ)) (uIcc a₁ b₁) :=
      (hv_cont.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hr_KI, hu1 hτ⟩
    have hVxr : ContinuousOn (fun τ ↦ Vx (r, τ)) (uIcc a₁ b₁) :=
      (hVx_cont.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hr_KI, hu1 hτ⟩
    have hGr : ContinuousOn (fun τ ↦ G (r, τ)) (uIcc a₁ b₁) :=
      (hG_cont.mono hK_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hr_KI, hu1 hτ⟩
    have hic : IntervalIntegrable (fun τ ↦
        ‖H_pack (Z (r + h, τ)) - H_pack (Z (r, τ)) - h •
          (DF (r, τ) embX + DF (r, τ) (embU (v (r, τ))) + DF (r, τ) (embV (Vx (r, τ))) +
            DF (r, τ) (embW (G (r, τ))))‖) volume a₁ b₁ :=
      (continuousOn_nonlinear_volterra_rem_integrand hDF_r hH_rh hH_r
        hvr hVxr hGr embX embU embV embW).intervalIntegrable (μ := volume)
    have hir : IntervalIntegrable (fun τ ↦ ε₀ * |h| + M_DF * g τ) volume a₁ b₁ :=
      intervalIntegrable_const.add
        (((hg_c.mono hu1).intervalIntegrable (μ := volume)).const_mul M_DF)
    calc ‖∫ τ in a₁..b₁, (H_pack (Z (r + h, τ)) - H_pack (Z (r, τ)) - h •
            (DF (r, τ) embX + DF (r, τ) (embU (v (r, τ))) + DF (r, τ) (embV (Vx (r, τ))) +
              DF (r, τ) (embW (G (r, τ)))))‖
        ≤ ∫ τ in a₁..b₁, ‖H_pack (Z (r + h, τ)) - H_pack (Z (r, τ)) - h •
            (DF (r, τ) embX + DF (r, τ) (embU (v (r, τ))) + DF (r, τ) (embV (Vx (r, τ))) +
              DF (r, τ) (embW (G (r, τ))))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab₁
      _ ≤ ∫ τ in a₁..b₁, (ε₀ * |h| + M_DF * g τ) :=
          intervalIntegral.integral_mono_on (μ := volume) hab₁ hic hir
            fun τ hτ ↦ hstep_bd τ (hsub₁ hτ)
      _ = ε₀ * |h| * (b₁ - a₁) + M_DF * ∫ τ in a₁..b₁, g τ := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            (((hg_c.mono hu1).intervalIntegrable (μ := volume)).const_mul M_DF),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
          ring
  have hrem := linear_volterra_gronwall_signed hl₀_KJ hMDF_pos.le hg_c
    (C₀ := ε₀ * (1 + M_len) * |h|)
    (fun s hs ↦ by
      have hsK : s ∈ K_J := ⟨(min_le_left _ _).trans hs.1, hs.2⟩
      have hlen_s : s - l₀ ≤ M_len := by dsimp [M_len]; linarith [hs.2, min_le_left l₀ l]
      have hmain := (norm_add_le _ _).trans
        (add_le_add hφ'_bd (hint_c l₀ s hs.1 (Icc_subset_Icc (min_le_left _ _) hs.2)))
      rw [← hint_split s hsK] at hmain
      have : ε₀ * |h| * (s - l₀) ≤ ε₀ * |h| * M_len := by gcongr
      dsimp [g] at hmain ⊢; linarith)
    (fun s hs ↦ by
      have hsK : s ∈ K_J := ⟨hs.1, hs.2.trans (le_max_left _ _)⟩
      have hlen_s : l₀ - s ≤ M_len := by dsimp [M_len]; linarith [hs.1, le_max_left l₀ l]
      have hmain := (norm_sub_le _ _).trans
        (add_le_add hφ'_bd (hint_c s l₀ hs.2 (Icc_subset_Icc hs.1 (le_max_left _ _))))
      rw [intervalIntegral.integral_symm l₀ s, sub_neg_eq_add, ← hint_split s hsK] at hmain
      have : ε₀ * |h| * (l₀ - s) ≤ ε₀ * |h| * M_len := by gcongr
      dsimp [g] at hmain ⊢; linarith)
  have hl_bd : g l ≤ (ε₀ * (1 + M_len) * Real.exp (M_DF * M_len)) * |h| := by
    have h1 := hrem l ⟨min_le_right _ _, le_max_right _ _⟩
    have hexp : Real.exp (M_DF * |l - l₀|) ≤ Real.exp (M_DF * M_len) := by
      gcongr
      rw [abs_le]; dsimp [M_len]
      constructor <;> linarith [min_le_left l₀ l, min_le_right l₀ l,
        le_max_left l₀ l, le_max_right l₀ l]
    exact h1.trans (by
      calc ε₀ * (1 + M_len) * |h| * Real.exp (M_DF * |l - l₀|)
          ≤ ε₀ * (1 + M_len) * |h| * Real.exp (M_DF * M_len) := by gcongr
        _ = ε₀ * (1 + M_len) * Real.exp (M_DF * M_len) * |h| := by ring)
  have hε₀_le : ε₀ * (1 + M_len) * Real.exp (M_DF * M_len) ≤ ε := by
    dsimp [ε₀]
    rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : (1 + M_len) * Real.exp (M_DF * M_len) ≤
        Real.exp (M_DF * M_len) * (1 + M_len) + 1 := by linarith
    nlinarith [hε.le]
  simpa [Real.norm_eq_abs, g] using hl_bd.trans (mul_le_mul_of_nonneg_right hε₀_le (abs_nonneg _))


end LocalVolterra

end TauCeti.PDE

end
