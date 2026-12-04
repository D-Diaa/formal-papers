/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.NonlocalTransport.Characteristics
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.PDE.NonlocalTransport.LiouvilleJacobian
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Parametric Regularity for Interval Integrals, Liouville Jacobians, and Flow Integrals

Joint $C^1$ regularity theorems for variable-limit parameter-dependent interval integrals, the
spatial Liouville Jacobian $(t, \eta, r) \mapsto \partial_r r_0(t, \eta, r)$ along backward
characteristics, and nonlocal kernel integrals evaluated along characteristic flows under standard
Lean axioms.

## Main results

* `PaperLib.KineticTransport.contDiffOn_intervalIntegral_param`: joint $C^1$ regularity of
  $q \mapsto \int_0^{\tau(q)} H(s, q)\, ds$ on closed convex sets with unique derivatives.
* `PaperLib.KineticTransport.contDiffOn_of_hasDerivWithinAt_hasFDerivAt`: joint $C^1$ regularity on
  $[0, T] \times U$ from continuous partial time derivatives and spatial Fréchet derivatives.
* `PaperLib.KineticTransport.contDiffOn_deriv_backwardChar`: joint $C^1$ regularity of the
  Liouville Jacobian $(t, \eta, r) \mapsto \partial_r r_0(t, \eta, r)$ on
  $[0, T] \times P \times \mathbb{R}$.
* `PaperLib.KineticTransport.contDiffOn_kernel_flow_integral`: joint $C^1$ regularity of
  parametric kernel flow integrals
  $(t, \eta, r) \mapsto \int M((\eta, r), (\eta', \Phi(t, \eta', r_0')))\, f_0(\eta', r_0')\,
  d\eta'\, dr_0'$.
* `PaperLib.KineticTransport.continuousOn_fderiv_space_of_contDiffOn` and
  `PaperLib.KineticTransport.continuousOn_forwardFlow`: joint continuity of spatial Fréchet
  derivatives and forward characteristic flows on $[0, T] \times P \times \mathbb{R}$.

## References

* R. J. DiPerna and P.-L. Lions, *Ordinary differential equations, transport theory and Sobolev
  spaces*, Invent. Math. 98 (1989), 511–547, DOI: 10.1007/bf01393835.
* G. Crippa and M. Lécureux-Mercier, *Existence and uniqueness of measure solutions for a system
  of continuity equations with non-local flow*, Nonlinear Differ. Equ. Appl. 20 (2012), 523–537,
  DOI: 10.1007/s00030-012-0164-3.
* P. Hartman, *Ordinary Differential Equations*, SIAM, 2002, DOI: 10.1137/1.9780898719222.
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS, 2012,
  DOI: 10.1090/gsm/140.
-/

public section

open Filter Function intervalIntegral KineticTransport MeasureTheory Metric Set Topology
open scoped ContDiff

namespace PaperLib.KineticTransport

section ParametricRegularity

/-- Joint $C^1$ regularity of a variable-limit parametric interval integral
$q \mapsto \int_0^{\tau(q)} H(s, q)\, ds$ on a closed convex set $S$ with unique derivatives when
$H$ and its parameter Fréchet derivative $D_q H$ are jointly continuous on $[0, T] \times S$. -/
theorem contDiffOn_intervalIntegral_param {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {S : Set E} (hS_conv : Convex ℝ S)
    (hS_closed : IsClosed S) (hS_uniq : UniqueDiffOn ℝ S) {T : ℝ} (hT : 0 < T)
    {H : ℝ → E → ℝ} {DH : ℝ → E → (E →L[ℝ] ℝ)}
    (hH_cont : ContinuousOn (fun p : ℝ × E ↦ H p.1 p.2) (Icc 0 T ×ˢ S))
    (hDH_cont : ContinuousOn (fun p : ℝ × E ↦ DH p.1 p.2) (Icc 0 T ×ˢ S))
    (hH_fderiv : ∀ s ∈ Icc 0 T, ∀ q ∈ S, HasFDerivWithinAt (H s) (DH s q) S q)
    {τ : E → ℝ} (hτ_cd : ContDiffOn ℝ 1 τ S) (hτ_mem : ∀ q ∈ S, τ q ∈ Icc 0 T) :
    ContDiffOn ℝ 1 (fun q : E ↦ ∫ s in (0 : ℝ)..τ q, H s q) S := by
  classical
  let F : E → ℝ := fun q ↦ ∫ s in (0 : ℝ)..τ q, H s q
  let Dτ : E → E →L[ℝ] ℝ := fderivWithin ℝ τ S
  have hDτ_cont : ContinuousOn Dτ S := hτ_cd.continuousOn_fderivWithin hS_uniq le_rfl
  have hτ_diff : ∀ q ∈ S, HasFDerivWithinAt τ (Dτ q) S q := fun q hq ↦
    ((hτ_cd.differentiableOn one_ne_zero q hq).hasFDerivWithinAt)
  have hH_slice_int {q : E} (hq : q ∈ S) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
      IntervalIntegrable (fun s ↦ H s q) volume a b :=
    ((hH_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs ↦ ⟨hs, hq⟩).mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hDHv_cont (v : E) : ContinuousOn (fun p : ℝ × E ↦ DH p.1 p.2 v) (Icc 0 T ×ˢ S) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hDH_cont)
  have hDHv_int {q : E} (hq : q ∈ S) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (v : E) :
      IntervalIntegrable (fun s ↦ DH s q v) volume a b :=
    (((hDHv_cont v).comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs ↦ ⟨hs, hq⟩).mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hDF_bound (q : E) (hq : q ∈ S) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : E, |H (τ q) q * Dτ q v + ∫ s in (0 : ℝ)..τ q, DH s q v| ≤ C * ‖v‖ := by
    obtain ⟨C_D, hCD⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hDH_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hq⟩)
    let C : ℝ := |H (τ q) q| * ‖Dτ q‖ + max C_D 0 * T
    refine ⟨C, by positivity, fun v ↦ ?_⟩
    have hint_v : |∫ s in (0 : ℝ)..τ q, DH s q v| ≤ (max C_D 0 * ‖v‖) * |τ q - 0| := by
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const (C := max C_D 0 * ‖v‖)
        (a := (0 : ℝ)) (b := τ q) fun s hs ↦ by
          have hs_mem : s ∈ Icc 0 T :=
            uIcc_subset_Icc ⟨le_rfl, hT.le⟩ (hτ_mem q hq) (uIoc_subset_uIcc hs)
          rw [Real.norm_eq_abs]
          exact ((DH s q).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right ((hCD s hs_mem).trans (le_max_left _ _)) (norm_nonneg v))
    have hτ_le : |τ q - 0| ≤ T := by
      rw [sub_zero, abs_of_nonneg (hτ_mem q hq).1]; exact (hτ_mem q hq).2
    calc |H (τ q) q * Dτ q v + ∫ s in (0 : ℝ)..τ q, DH s q v|
      _ ≤ |H (τ q) q * Dτ q v| + |∫ s in (0 : ℝ)..τ q, DH s q v| := abs_add_le _ _
      _ ≤ |H (τ q) q| * (‖Dτ q‖ * ‖v‖) + (max C_D 0 * ‖v‖) * T := by
          rw [abs_mul]
          gcongr
          · exact (Dτ q).le_opNorm v
          · exact hint_v.trans (mul_le_mul_of_nonneg_left hτ_le (by positivity))
      _ = C * ‖v‖ := by dsimp [C]; ring
  let DF : E → E →L[ℝ] ℝ := fun q ↦
    if hq : q ∈ S then
      LinearMap.mkContinuous
        { toFun := fun v ↦ H (τ q) q * Dτ q v + ∫ s in (0 : ℝ)..τ q, DH s q v
          map_add' := fun u v ↦ by
            have hu := hDHv_int hq ⟨le_rfl, hT.le⟩ (hτ_mem q hq) u
            have hv := hDHv_int hq ⟨le_rfl, hT.le⟩ (hτ_mem q hq) v
            simp only [map_add]
            rw [intervalIntegral.integral_add hu hv]; ring
          map_smul' := fun c v ↦ by
            simp only [map_smul, smul_eq_mul, RingHom.id_apply]
            rw [intervalIntegral.integral_const_mul]; ring }
        (Classical.choose (hDF_bound q hq))
        (Classical.choose_spec (hDF_bound q hq)).2
    else 0
  have hDF_apply {q : E} (hq : q ∈ S) (v : E) :
      DF q v = H (τ q) q * Dτ q v + ∫ s in (0 : ℝ)..τ q, DH s q v := by
    simp [DF, hq]
  have hDF_cont : ContinuousOn DF S := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.mpr fun q₀ ↦ ?_
    rw [Metric.continuousAt_iff]; intro ε hε
    let B₁ : Set E := S ∩ closedBall q₀.1 1
    have hB₁_comp : IsCompact B₁ := (isCompact_closedBall q₀.1 1).inter_left hS_closed
    let K_box : Set (ℝ × E) := Icc 0 T ×ˢ B₁
    have hK_comp : IsCompact K_box := isCompact_Icc.prod hB₁_comp
    obtain ⟨C_DH, hCDH⟩ := hK_comp.exists_bound_of_continuousOn
      (hDH_cont.mono (prod_mono le_rfl inter_subset_left))
    let M_DH : ℝ := max C_DH 0 + 1
    have hMDH_pos : 0 < M_DH := by positivity
    have hDH_unif : UniformContinuousOn (fun p : ℝ × E ↦ DH p.1 p.2) K_box :=
      hK_comp.uniformContinuousOn_of_continuous (hDH_cont.mono (prod_mono le_rfl inter_subset_left))
    obtain ⟨δ₁, hδ₁, hDH_near⟩ := Metric.uniformContinuousOn_iff.mp hDH_unif
      (ε / (4 * (T + 1))) (div_pos hε (by positivity))
    have hHτ_cont : ContinuousOn (fun q : E ↦ H (τ q) q) S :=
      hH_cont.comp (hτ_cd.continuousOn.prodMk continuousOn_id) fun q hq ↦ ⟨hτ_mem q hq, hq⟩
    have hprod_cont :
        ContinuousOn (fun q : E ↦ ContinuousLinearMap.smulRight (Dτ q) (H (τ q) q)) S :=
      ((ContinuousLinearMap.smulRightL ℝ E ℝ).continuous.comp_continuousOn hDτ_cont).clm_apply
        hHτ_cont
    obtain ⟨δ₂, hδ₂, hprod_near⟩ := Metric.continuousWithinAt_iff.mp
      (hprod_cont q₀.1 q₀.2) (ε / 4) (by positivity)
    obtain ⟨δ₃, hδ₃, hτ_near⟩ := Metric.continuousWithinAt_iff.mp
      (hτ_cd.continuousOn q₀.1 q₀.2) (ε / (4 * M_DH)) (div_pos hε (by positivity))
    refine ⟨min 1 (min δ₁ (min δ₂ δ₃)), lt_min one_pos (lt_min hδ₁ (lt_min hδ₂ hδ₃)),
      fun q hq ↦ ?_⟩
    rw [Subtype.dist_eq] at hq
    have hq_1 : dist q.1 q₀.1 ≤ 1 := (hq.trans_le (min_le_left _ _)).le
    have hq_B₁ : q.1 ∈ B₁ := ⟨q.2, Metric.mem_closedBall.mpr hq_1⟩
    have hq₀_B₁ : q₀.1 ∈ B₁ := ⟨q₀.2, Metric.mem_closedBall_self zero_le_one⟩
    have hq_δ₁ : dist q.1 q₀.1 < δ₁ :=
      (hq.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hq_δ₂ : dist q.1 q₀.1 < δ₂ :=
      (hq.trans_le (min_le_right _ _)).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hq_δ₃ : dist q.1 q₀.1 < δ₃ :=
      (hq.trans_le (min_le_right _ _)).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
      (by linarith : (ε / 4 + ε / 4 + ε / 4) * 1 < ε)
    change |DF q.1 v - DF q₀.1 v| ≤ (ε / 4 + ε / 4 + ε / 4) * 1 * ‖v‖
    simp only [hDF_apply q.2, hDF_apply q₀.2]
    have hsplit : (H (τ q.1) q.1 * Dτ q.1 v + ∫ s in (0 : ℝ)..τ q.1, DH s q.1 v) -
        (H (τ q₀.1) q₀.1 * Dτ q₀.1 v + ∫ s in (0 : ℝ)..τ q₀.1, DH s q₀.1 v) =
        (ContinuousLinearMap.smulRight (Dτ q.1) (H (τ q.1) q.1) -
          ContinuousLinearMap.smulRight (Dτ q₀.1) (H (τ q₀.1) q₀.1)) v +
        (∫ s in τ q₀.1..τ q.1, DH s q.1 v) +
        (∫ s in (0 : ℝ)..τ q₀.1, (DH s q.1 v - DH s q₀.1 v)) := by
      have ha1 := hDHv_int q.2 ⟨le_rfl, hT.le⟩ (hτ_mem q₀.1 q₀.2) v
      have ha2 := hDHv_int q.2 (hτ_mem q₀.1 q₀.2) (hτ_mem q.1 q.2) v
      have hb1 := hDHv_int q₀.2 ⟨le_rfl, hT.le⟩ (hτ_mem q₀.1 q₀.2) v
      have h_adj : ∫ s in (0 : ℝ)..τ q.1, DH s q.1 v =
          (∫ s in (0 : ℝ)..τ q₀.1, DH s q.1 v) + (∫ s in τ q₀.1..τ q.1, DH s q.1 v) :=
        (intervalIntegral.integral_add_adjacent_intervals ha1 ha2).symm
      have h_sub : ∫ s in (0 : ℝ)..τ q₀.1, (DH s q.1 v - DH s q₀.1 v) =
          (∫ s in (0 : ℝ)..τ q₀.1, DH s q.1 v) - (∫ s in (0 : ℝ)..τ q₀.1, DH s q₀.1 v) :=
        intervalIntegral.integral_sub ha1 hb1
      have h_smul : (ContinuousLinearMap.smulRight (Dτ q.1) (H (τ q.1) q.1) -
          ContinuousLinearMap.smulRight (Dτ q₀.1) (H (τ q₀.1) q₀.1)) v =
          H (τ q.1) q.1 * Dτ q.1 v - H (τ q₀.1) q₀.1 * Dτ q₀.1 v := by
        simp only [sub_apply, ContinuousLinearMap.smulRight_apply]; ring
      linarith
    rw [hsplit]
    have ht1 : |(ContinuousLinearMap.smulRight (Dτ q.1) (H (τ q.1) q.1) -
        ContinuousLinearMap.smulRight (Dτ q₀.1) (H (τ q₀.1) q₀.1)) v| ≤ (ε / 4) * ‖v‖ := by
      rw [← Real.norm_eq_abs]
      exact ((ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (hprod_near q.2 hq_δ₂).le)
          (norm_nonneg v)))
    have ht2 : |∫ s in τ q₀.1..τ q.1, DH s q.1 v| ≤ (ε / 4) * ‖v‖ := by
      have hint_le : |∫ s in τ q₀.1..τ q.1, DH s q.1 v| ≤ (M_DH * ‖v‖) * |τ q.1 - τ q₀.1| := by
        rw [← Real.norm_eq_abs]
        exact intervalIntegral.norm_integral_le_of_norm_le_const (C := M_DH * ‖v‖)
          (a := τ q₀.1) (b := τ q.1) fun s hs ↦ by
            have hs_mem : s ∈ Icc 0 T :=
              uIcc_subset_Icc (hτ_mem q₀.1 q₀.2) (hτ_mem q.1 q.2) (uIoc_subset_uIcc hs)
            rw [Real.norm_eq_abs]
            exact ((DH s q.1).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right
                ((hCDH (s, q.1) ⟨hs_mem, hq_B₁⟩).trans ((le_max_left _ _).trans (by linarith)))
                (norm_nonneg v))
      have hτ_lt : |τ q.1 - τ q₀.1| ≤ ε / (4 * M_DH) := by
        simpa [Real.dist_eq] using (hτ_near q.2 hq_δ₃).le
      calc |∫ s in τ q₀.1..τ q.1, DH s q.1 v|
        _ ≤ (M_DH * ‖v‖) * |τ q.1 - τ q₀.1| := hint_le
        _ ≤ (M_DH * ‖v‖) * (ε / (4 * M_DH)) := by gcongr
        _ = (ε / 4) * ‖v‖ := by field_simp
    have ht3 : |∫ s in (0 : ℝ)..τ q₀.1, (DH s q.1 v - DH s q₀.1 v)| ≤ (ε / 4) * ‖v‖ := by
      have hint_le : |∫ s in (0 : ℝ)..τ q₀.1, (DH s q.1 v - DH s q₀.1 v)| ≤
          ((ε / (4 * (T + 1))) * ‖v‖) * |τ q₀.1 - 0| := by
        rw [← Real.norm_eq_abs]
        exact intervalIntegral.norm_integral_le_of_norm_le_const
          (C := (ε / (4 * (T + 1))) * ‖v‖) (a := (0 : ℝ)) (b := τ q₀.1) fun s hs ↦ by
            have hs_mem : s ∈ Icc 0 T :=
              uIcc_subset_Icc ⟨le_rfl, hT.le⟩ (hτ_mem q₀.1 q₀.2) (uIoc_subset_uIcc hs)
            have hpair : dist (s, q.1) (s, q₀.1) < δ₁ := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hq_δ₁
            have hd := (hDH_near (s, q.1) ⟨hs_mem, hq_B₁⟩ (s, q₀.1) ⟨hs_mem, hq₀_B₁⟩ hpair).le
            rw [dist_eq_norm] at hd
            rw [Real.norm_eq_abs, ← sub_apply]
            exact ((DH s q.1 - DH s q₀.1).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right hd (norm_nonneg v))
      have hτ₀_le : |τ q₀.1 - 0| ≤ T + 1 := by
        rw [sub_zero, abs_of_nonneg (hτ_mem q₀.1 q₀.2).1]; linarith [(hτ_mem q₀.1 q₀.2).2]
      calc |∫ s in (0 : ℝ)..τ q₀.1, (DH s q.1 v - DH s q₀.1 v)|
        _ ≤ ((ε / (4 * (T + 1))) * ‖v‖) * |τ q₀.1 - 0| := hint_le
        _ ≤ ((ε / (4 * (T + 1))) * ‖v‖) * (T + 1) := by gcongr
        _ = (ε / 4) * ‖v‖ := by field_simp
    have htri : ∀ a b d : ℝ, |a + b + d| ≤ |a| + |b| + |d| := fun a b d ↦
      (abs_add_le (a + b) d).trans (add_le_add (abs_add_le a b) le_rfl)
    exact (htri _ _ _).trans ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring))
  have hF_deriv : ∀ q₀ ∈ S, HasFDerivWithinAt F (DF q₀) S q₀ := by
    intro q₀ hq₀
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    let B₁ : Set E := S ∩ closedBall q₀ 1
    have hB₁_comp : IsCompact B₁ := (isCompact_closedBall q₀ 1).inter_left hS_closed
    let K_box : Set (ℝ × E) := Icc 0 T ×ˢ B₁
    have hK_comp : IsCompact K_box := isCompact_Icc.prod hB₁_comp
    obtain ⟨C_H, hCH⟩ := hK_comp.exists_bound_of_continuousOn
      (hH_cont.mono (prod_mono le_rfl inter_subset_left))
    let M_H : ℝ := max C_H 0 + 1
    have hMH_pos : 0 < M_H := by positivity
    have hH_unif : UniformContinuousOn (fun p : ℝ × E ↦ H p.1 p.2) K_box :=
      hK_comp.uniformContinuousOn_of_continuous (hH_cont.mono (prod_mono le_rfl inter_subset_left))
    obtain ⟨δ₁, hδ₁, hH_near⟩ := Metric.uniformContinuousOn_iff.mp hH_unif
      (c / (3 * (‖Dτ q₀‖ + 1))) (div_pos hc (by positivity))
    have hDH_unif : UniformContinuousOn (fun p : ℝ × E ↦ DH p.1 p.2) K_box :=
      hK_comp.uniformContinuousOn_of_continuous (hDH_cont.mono (prod_mono le_rfl inter_subset_left))
    obtain ⟨δ₂, hδ₂, hDH_near⟩ := Metric.uniformContinuousOn_iff.mp hDH_unif
      (c / (3 * (T + 1))) (div_pos hc (by positivity))
    have hτ_o := (Asymptotics.isLittleO_iff.mp (hasFDerivWithinAt_iff_isLittleO.mp
      (hτ_diff q₀ hq₀))) (c := min (c / (3 * M_H)) 1) (lt_min (div_pos hc (by positivity)) one_pos)
    obtain ⟨δ₃, hδ₃, hτ_lip⟩ := Metric.continuousWithinAt_iff.mp
      (hτ_cd.continuousOn q₀ hq₀) δ₁ hδ₁
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds q₀ (lt_min one_pos (lt_min hδ₁ (lt_min hδ₂ hδ₃)))),
      hτ_o] with q hq hq_ball hτ_small
    rw [Metric.mem_ball, dist_eq_norm] at hq_ball
    have hq_1 : ‖q - q₀‖ ≤ 1 := (hq_ball.trans_le (min_le_left _ _)).le
    have hq_B₁ : q ∈ B₁ := ⟨hq, Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hq_1)⟩
    have hq₀_B₁ : q₀ ∈ B₁ := ⟨hq₀, Metric.mem_closedBall_self zero_le_one⟩
    have hq_δ₁ : dist q q₀ < δ₁ := by
      rw [dist_eq_norm]; exact (hq_ball.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hq_δ₂ : dist q q₀ < δ₂ := by
      rw [dist_eq_norm]
      exact (hq_ball.trans_le (min_le_right _ _)).trans_le
        ((min_le_right _ _).trans (min_le_left _ _))
    have hq_δ₃ : dist q q₀ < δ₃ := by
      rw [dist_eq_norm]
      exact (hq_ball.trans_le (min_le_right _ _)).trans_le
        ((min_le_right _ _).trans (min_le_right _ _))
    rw [Real.norm_eq_abs, hDF_apply hq₀]
    have hsplit :
        F q - F q₀ - (H (τ q₀) q₀ * Dτ q₀ (q - q₀) + ∫ s in (0 : ℝ)..τ q₀, DH s q₀ (q - q₀)) =
        (∫ s in τ q₀..τ q, (H s q - H (τ q₀) q₀)) +
        H (τ q₀) q₀ * (τ q - τ q₀ - Dτ q₀ (q - q₀)) +
        (∫ s in (0 : ℝ)..τ q₀, (H s q - H s q₀ - DH s q₀ (q - q₀))) := by
      have ha1 := hH_slice_int hq ⟨le_rfl, hT.le⟩ (hτ_mem q₀ hq₀)
      have ha2 := hH_slice_int hq (hτ_mem q₀ hq₀) (hτ_mem q hq)
      have hb1 := hH_slice_int hq₀ ⟨le_rfl, hT.le⟩ (hτ_mem q₀ hq₀)
      have hD1 := hDHv_int hq₀ ⟨le_rfl, hT.le⟩ (hτ_mem q₀ hq₀) (q - q₀)
      have h_adj : F q = (∫ s in (0 : ℝ)..τ q₀, H s q) + (∫ s in τ q₀..τ q, H s q) :=
        (intervalIntegral.integral_add_adjacent_intervals ha1 ha2).symm
      have h_i1 : ∫ s in τ q₀..τ q, (H s q - H (τ q₀) q₀) =
          (∫ s in τ q₀..τ q, H s q) - H (τ q₀) q₀ * (τ q - τ q₀) := by
        rw [intervalIntegral.integral_sub ha2 continuousOn_const.intervalIntegrable,
          intervalIntegral.integral_const, smul_eq_mul]; ring
      have h_i2 : ∫ s in (0 : ℝ)..τ q₀, (H s q - H s q₀ - DH s q₀ (q - q₀)) =
          ((∫ s in (0 : ℝ)..τ q₀, H s q) - F q₀) -
            (∫ s in (0 : ℝ)..τ q₀, DH s q₀ (q - q₀)) := by
        dsimp only [F]
        rw [intervalIntegral.integral_sub (ha1.sub hb1) hD1, intervalIntegral.integral_sub ha1 hb1]
      linarith
    rw [hsplit]
    have hτ_err : |τ q - τ q₀ - Dτ q₀ (q - q₀)| ≤ min (c / (3 * M_H)) 1 * ‖q - q₀‖ := by
      simpa [Real.norm_eq_abs] using hτ_small
    have ht1 : |∫ s in τ q₀..τ q, (H s q - H (τ q₀) q₀)| ≤ (c / 3) * ‖q - q₀‖ := by
      have hint_le : |∫ s in τ q₀..τ q, (H s q - H (τ q₀) q₀)| ≤
          (c / (3 * (‖Dτ q₀‖ + 1))) * |τ q - τ q₀| := by
        rw [← Real.norm_eq_abs]
        exact intervalIntegral.norm_integral_le_of_norm_le_const
          (C := c / (3 * (‖Dτ q₀‖ + 1))) (a := τ q₀) (b := τ q) fun s hs ↦ by
            have hs_mem : s ∈ Icc 0 T :=
              uIcc_subset_Icc (hτ_mem q₀ hq₀) (hτ_mem q hq) (uIoc_subset_uIcc hs)
            have hs_dist : dist s (τ q₀) < δ₁ := by
              have hle : |s - τ q₀| ≤ |τ q - τ q₀| := by
                have hs' := uIoc_subset_uIcc hs; rw [mem_uIcc] at hs'
                rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                  exact by rw [abs_le]; constructor <;>
                    linarith [le_abs_self (τ q - τ q₀), neg_le_abs (τ q - τ q₀)]
              rw [Real.dist_eq]
              exact hle.trans_lt (by simpa [Real.dist_eq] using hτ_lip hq hq_δ₃)
            have hpair : dist (s, q) (τ q₀, q₀) < δ₁ := by
              rw [Prod.dist_eq]; exact max_lt hs_dist hq_δ₁
            have hd := (hH_near (s, q) ⟨hs_mem, hq_B₁⟩ (τ q₀, q₀) ⟨hτ_mem q₀ hq₀, hq₀_B₁⟩ hpair).le
            rw [Real.dist_eq] at hd
            simpa only [Real.norm_eq_abs] using hd
      have hτ_bound : |τ q - τ q₀| ≤ (‖Dτ q₀‖ + 1) * ‖q - q₀‖ := by
        have h1 : |τ q - τ q₀ - Dτ q₀ (q - q₀)| ≤ 1 * ‖q - q₀‖ :=
          hτ_err.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
        have h2 : |Dτ q₀ (q - q₀)| ≤ ‖Dτ q₀‖ * ‖q - q₀‖ := by
          rw [← Real.norm_eq_abs]; exact (Dτ q₀).le_opNorm _
        have h3 : |τ q - τ q₀| ≤ |τ q - τ q₀ - Dτ q₀ (q - q₀)| + |Dτ q₀ (q - q₀)| := by
          simpa [sub_add_cancel] using abs_add_le (τ q - τ q₀ - Dτ q₀ (q - q₀)) (Dτ q₀ (q - q₀))
        linarith
      calc |∫ s in τ q₀..τ q, (H s q - H (τ q₀) q₀)|
        _ ≤ (c / (3 * (‖Dτ q₀‖ + 1))) * |τ q - τ q₀| := hint_le
        _ ≤ (c / (3 * (‖Dτ q₀‖ + 1))) * ((‖Dτ q₀‖ + 1) * ‖q - q₀‖) := by gcongr
        _ = (c / 3) * ‖q - q₀‖ := by field_simp
    have ht2 : |H (τ q₀) q₀ * (τ q - τ q₀ - Dτ q₀ (q - q₀))| ≤ (c / 3) * ‖q - q₀‖ := by
      have hH0_le : |H (τ q₀) q₀| ≤ M_H :=
        (hCH (τ q₀, q₀) ⟨hτ_mem q₀ hq₀, hq₀_B₁⟩).trans ((le_max_left _ _).trans (by linarith))
      rw [abs_mul]
      calc |H (τ q₀) q₀| * |τ q - τ q₀ - Dτ q₀ (q - q₀)|
        _ ≤ M_H * (c / (3 * M_H) * ‖q - q₀‖) :=
            mul_le_mul hH0_le (hτ_err.trans
              (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)))
              (abs_nonneg _) (by positivity)
        _ = (c / 3) * ‖q - q₀‖ := by field_simp
    have ht3 :
        |∫ s in (0 : ℝ)..τ q₀, (H s q - H s q₀ - DH s q₀ (q - q₀))| ≤ (c / 3) * ‖q - q₀‖ := by
      have hrad_pos : 0 < min 1 δ₂ := lt_min one_pos hδ₂
      let S_ball : Set E := S ∩ Metric.ball q₀ (min 1 δ₂)
      have hSδ₂_conv : Convex ℝ S_ball := hS_conv.inter (convex_ball q₀ (min 1 δ₂))
      have hq_Sδ₂ : q ∈ S_ball := ⟨hq, Metric.mem_ball.mpr
        (lt_min (by simpa [dist_eq_norm] using hq_ball.trans_le (min_le_left _ _)) hq_δ₂)⟩
      have hq₀_Sδ₂ : q₀ ∈ S_ball := ⟨hq₀, Metric.mem_ball_self hrad_pos⟩
      have hint_le : |∫ s in (0 : ℝ)..τ q₀, (H s q - H s q₀ - DH s q₀ (q - q₀))| ≤
          ((c / (3 * (T + 1))) * ‖q - q₀‖) * |τ q₀ - 0| := by
        rw [← Real.norm_eq_abs]
        exact intervalIntegral.norm_integral_le_of_norm_le_const
          (C := (c / (3 * (T + 1))) * ‖q - q₀‖) (a := (0 : ℝ)) (b := τ q₀) fun s hs ↦ by
            have hs_mem : s ∈ Icc 0 T :=
              uIcc_subset_Icc ⟨le_rfl, hT.le⟩ (hτ_mem q₀ hq₀) (uIoc_subset_uIcc hs)
            let g_s : E → ℝ := fun z ↦ H s z - DH s q₀ z
            let Dg_s : E → E →L[ℝ] ℝ := fun z ↦ DH s z - DH s q₀
            have hg_fd : ∀ z ∈ S_ball, HasFDerivWithinAt g_s (Dg_s z) S_ball z := fun z hz ↦
              ((hH_fderiv s hs_mem z hz.1).sub
                ((DH s q₀).hasFDerivAt.hasFDerivWithinAt)).mono inter_subset_left
            have hg_bd : ∀ z ∈ S_ball, ‖Dg_s z‖ ≤ c / (3 * (T + 1)) := fun z hz ↦ by
              have hz_rad : dist z q₀ < min 1 δ₂ := Metric.mem_ball.mp hz.2
              have hz_B₁ : z ∈ B₁ :=
                ⟨hz.1, Metric.mem_closedBall.mpr (hz_rad.le.trans (min_le_left _ _))⟩
              have hpair : dist (s, z) (s, q₀) < δ₂ := by
                rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
                exact hz_rad.trans_le (min_le_right _ _)
              have hd := (hDH_near (s, z) ⟨hs_mem, hz_B₁⟩ (s, q₀) ⟨hs_mem, hq₀_B₁⟩ hpair).le
              rwa [dist_eq_norm] at hd
            have hmvt := hSδ₂_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
              hg_fd hg_bd hq₀_Sδ₂ hq_Sδ₂
            simpa only [g_s, Real.norm_eq_abs, map_sub, sub_self, sub_zero,
              sub_sub_sub_comm] using hmvt
      have hτ₀_le : |τ q₀ - 0| ≤ T + 1 := by
        rw [sub_zero, abs_of_nonneg (hτ_mem q₀ hq₀).1]; linarith [(hτ_mem q₀ hq₀).2]
      calc |∫ s in (0 : ℝ)..τ q₀, (H s q - H s q₀ - DH s q₀ (q - q₀))|
        _ ≤ ((c / (3 * (T + 1))) * ‖q - q₀‖) * |τ q₀ - 0| := hint_le
        _ ≤ ((c / (3 * (T + 1))) * ‖q - q₀‖) * (T + 1) := by gcongr
        _ = (c / 3) * ‖q - q₀‖ := by field_simp
    have htri : ∀ a b d : ℝ, |a + b + d| ≤ |a| + |b| + |d| := fun a b d ↦
      (abs_add_le (a + b) d).trans (add_le_add (abs_add_le a b) le_rfl)
    exact (htri _ _ _).trans ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring))
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) + 1 : WithTop ℕ∞) by rfl,
    contDiffOn_succ_iff_fderivWithin hS_uniq]
  refine ⟨fun q hq ↦ (hF_deriv q hq).differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
  exact (contDiffOn_zero.mpr hDF_cont).congr fun q hq ↦ (hF_deriv q hq).fderivWithin (hS_uniq q hq)

/-- A real-valued function on `[0, T] × E` whose partial time derivative within `[0, T]` and
partial spatial Fréchet derivative exist everywhere and are jointly continuous is jointly `C¹`. -/
theorem contDiffOn_of_hasDerivWithinAt_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {T : ℝ} (hT : 0 < T)
    {G : ℝ × E → ℝ} {G_t : ℝ × E → ℝ} {G_x : ℝ × E → (E →L[ℝ] ℝ)}
    (hGt_cont : ContinuousOn G_t (Icc 0 T ×ˢ univ))
    (hGx_cont : ContinuousOn G_x (Icc 0 T ×ˢ univ))
    (hGt_diff : ∀ t ∈ Icc 0 T, ∀ x : E,
      HasDerivWithinAt (fun s : ℝ ↦ G (s, x)) (G_t (t, x)) (Icc 0 T) t)
    (hGx_diff : ∀ t ∈ Icc 0 T, ∀ x : E,
      HasFDerivAt (fun y : E ↦ G (t, y)) (G_x (t, x)) x) :
    ContDiffOn ℝ 1 G (Icc 0 T ×ˢ univ) := by
  let S : Set (ℝ × E) := Icc 0 T ×ˢ univ
  have hS_uniq : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  let DG : ℝ × E → (ℝ × E →L[ℝ] ℝ) := fun q ↦
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (G_t q)).comp
      (ContinuousLinearMap.fst ℝ ℝ E) +
    (G_x q).comp (ContinuousLinearMap.snd ℝ ℝ E)
  have hDG_cont : ContinuousOn DG S := by
    have h1 : ContinuousOn (fun q : ℝ × E ↦
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (G_t q)).comp
          (ContinuousLinearMap.fst ℝ ℝ E)) S :=
      (((ContinuousLinearMap.compL ℝ (ℝ × E) ℝ ℝ).flip
          (ContinuousLinearMap.fst ℝ ℝ E)).continuous.comp
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ
          (1 : ℝ →L[ℝ] ℝ)).continuous).comp_continuousOn hGt_cont
    have h2 : ContinuousOn (fun q : ℝ × E ↦ (G_x q).comp (ContinuousLinearMap.snd ℝ ℝ E)) S :=
      (((ContinuousLinearMap.compL ℝ (ℝ × E) E ℝ).flip
        (ContinuousLinearMap.snd ℝ ℝ E)).continuous).comp_continuousOn hGx_cont
    exact h1.add h2
  have hG_fd : ∀ q₀ ∈ S, HasFDerivWithinAt G (DG q₀) S q₀ := by
    intro q₀ hq₀
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    let K_box : Set (ℝ × E) := Icc 0 T ×ˢ closedBall q₀.2 1
    have hK_comp : IsCompact K_box := isCompact_Icc.prod (isCompact_closedBall q₀.2 1)
    have hGt_unif : UniformContinuousOn G_t K_box :=
      hK_comp.uniformContinuousOn_of_continuous (hGt_cont.mono (prod_mono le_rfl (subset_univ _)))
    obtain ⟨δ₁, hδ₁, hGt_near⟩ := Metric.uniformContinuousOn_iff.mp hGt_unif (c / 2) (half_pos hc)
    have hx_o := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp
      (hGx_diff q₀.1 hq₀.1 q₀.2))) (c := c / 2) (half_pos hc)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds q₀ (lt_min one_pos hδ₁)),
      nhdsWithin_le_nhds (continuousAt_snd.preimage_mem_nhds hx_o)] with q hq hq_ball hq_x
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hq_ball
    have ht_lt : ‖q.1 - q₀.1‖ < min 1 δ₁ := (le_max_left _ _).trans_lt hq_ball
    have hx_lt : ‖q.2 - q₀.2‖ < min 1 δ₁ := (le_max_right _ _).trans_lt hq_ball
    have hq_K : q ∈ K_box := ⟨hq.1, Metric.mem_closedBall.mpr
      (by rw [dist_eq_norm]; exact hx_lt.le.trans (min_le_left _ _))⟩
    have ht1 : |G (q.1, q.2) - G (q₀.1, q.2) - G_t q₀ * (q.1 - q₀.1)| ≤ (c / 2) * ‖q - q₀‖ := by
      have hmvt := (convex_uIcc q₀.1 q.1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s ↦ G (s, q.2) - s * G_t q₀)
        (f' := fun s ↦ G_t (s, q.2) - G_t q₀)
        (fun s hs ↦ by
          simpa only [id_eq, one_mul] using
            ((hGt_diff s (uIcc_subset_Icc hq₀.1 hq.1 hs) q.2).fun_sub
              ((hasDerivWithinAt_id s (Icc 0 T)).mul_const (G_t q₀))).mono
              (uIcc_subset_Icc hq₀.1 hq.1))
        (fun s hs ↦ by
          have hs_mem : s ∈ Icc 0 T := uIcc_subset_Icc hq₀.1 hq.1 hs
          have hs_dist : dist (s, q.2) q₀ < δ₁ := by
            rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
            have h1 : ‖s - q₀.1‖ ≤ ‖q.1 - q₀.1‖ := by
              have hs' := mem_uIcc.mp hs
              rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
              rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                exact ⟨by linarith [le_abs_self (q.1 - q₀.1), neg_le_abs (q.1 - q₀.1)],
                  by linarith [le_abs_self (q.1 - q₀.1), neg_le_abs (q.1 - q₀.1)]⟩
            exact max_lt (h1.trans_lt (ht_lt.trans_le (min_le_right _ _)))
              (hx_lt.trans_le (min_le_right _ _))
          have hd := (hGt_near (s, q.2) ⟨hs_mem, hq_K.2⟩ q₀
            ⟨hq₀.1, Metric.mem_closedBall_self zero_le_one⟩ hs_dist).le
          rwa [Real.dist_eq] at hd)
        left_mem_uIcc right_mem_uIcc
      have hrew : G (q.1, q.2) - G (q₀.1, q.2) - G_t q₀ * (q.1 - q₀.1) =
          (G (q.1, q.2) - q.1 * G_t q₀) - (G (q₀.1, q.2) - q₀.1 * G_t q₀) := by ring
      rw [hrew, ← Real.norm_eq_abs]
      exact hmvt.trans (mul_le_mul_of_nonneg_left
        ((le_max_left _ _ : ‖q.1 - q₀.1‖ ≤ ‖q - q₀‖)) (by positivity))
    have ht2 : |G (q₀.1, q.2) - G (q₀.1, q₀.2) - G_x q₀ (q.2 - q₀.2)| ≤ (c / 2) * ‖q - q₀‖ := by
      rw [← Real.norm_eq_abs]
      exact hq_x.trans (mul_le_mul_of_nonneg_left (le_max_right _ _ : ‖q.2 - q₀.2‖ ≤ ‖q - q₀‖)
        (by positivity))
    have hsplit : G q - G q₀ - DG q₀ (q - q₀) =
        (G (q.1, q.2) - G (q₀.1, q.2) - G_t q₀ * (q.1 - q₀.1)) +
        (G (q₀.1, q.2) - G (q₀.1, q₀.2) - G_x q₀ (q.2 - q₀.2)) := by
      simp only [DG, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    rw [Real.norm_eq_abs, hsplit]
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) + 1 : WithTop ℕ∞) by rfl,
    contDiffOn_succ_iff_fderivWithin hS_uniq]
  refine ⟨fun q hq ↦ (hG_fd q hq).differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
  exact (contDiffOn_zero.mpr hDG_cont).congr fun q hq ↦ (hG_fd q hq).fderivWithin (hS_uniq q hq)

/-- Joint `C¹` regularity of the spatial Jacobian `(t, η, r) ↦ ∂_r r_0(t, η, r)` on
`[0, T] × P × ℝ` when both `V` and `∂_r V` are jointly `C¹` on `[0, T] × P × ℝ` and `V` is
globally Lipschitz in `r`. -/
theorem contDiffOn_deriv_backwardChar {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [ProperSpace P] {V : ℝ → P → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hV_cont : ContinuousOn (fun q : ℝ × P × ℝ ↦ V q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ))
    (hV_cd : ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ V q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ))
    (hV_deriv_cd : ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ deriv (fun y : ℝ ↦ V q.1 q.2.1 y) q.2.2)
      (Icc 0 T ×ˢ univ))
    (hV_supp : ∃ S_V : Set (P × ℝ), IsCompact S_V ∧
      ∀ t ∈ Icc 0 T, ∀ η r, (η, r) ∉ S_V → V t η r = 0) :
    ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ deriv (fun y : ℝ ↦ backwardChar V T q.1 q.2.1 y) q.2.2)
      (Icc 0 T ×ˢ univ) := by
  obtain ⟨S_V, hSV_comp, hSV_zero⟩ := hV_supp
  let S : Set (ℝ × P × ℝ) := Icc 0 T ×ˢ univ
  have hS_conv : Convex ℝ S := (convex_Icc 0 T).prod convex_univ
  have hS_closed : IsClosed S := isClosed_Icc.prod isClosed_univ
  have hS_uniq : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hV_slice_cont (η : P) : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 η p.2) (Icc 0 T ×ˢ univ) :=
    hV_cont.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
      fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hV_slice_smooth (η : P) (τ : ℝ) (hτ : τ ∈ Icc 0 T) : ContDiff ℝ 1 (V τ η) := by
    have h1 := hV_cd.comp (s := univ) (t := Icc 0 T ×ˢ univ)
      ((contDiff_const (c := τ)).prodMk ((contDiff_const (c := η)).prodMk contDiff_id)).contDiffOn
      fun _ _ ↦ ⟨hτ, mem_univ _⟩
    exact contDiffOn_univ.mp h1
  have hV_slice_deriv_cont (η : P) :
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (V p.1 η) p.2) (Icc 0 T ×ˢ univ) :=
    hV_deriv_cd.continuousOn.comp
      (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
      fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hV_unc_smooth (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiff ℝ 1 (Function.uncurry (V t)) :=
    contDiffOn_univ.mp (hV_cd.comp (s := univ) (t := Icc 0 T ×ˢ univ)
      ((contDiff_const (c := t)).prodMk contDiff_id).contDiffOn
      fun _ _ ↦ ⟨ht, mem_univ _⟩)
  have hfd_V : ContinuousOn (fun w : ℝ × P × ℝ ↦
      fderivWithin ℝ (fun p : P × ℝ ↦ V w.1 p.1 p.2) univ (w.2.1, w.2.2)) S := by
    have hcomp := (hV_cd.continuousOn_fderivWithin hS_uniq le_rfl).comp
      (continuousOn_id : ContinuousOn (fun w : ℝ × P × ℝ ↦ w) S) fun _ hw ↦ hw
    refine (((ContinuousLinearMap.compL ℝ (P × ℝ) (ℝ × P × ℝ) ℝ).flip
      (ContinuousLinearMap.inr ℝ ℝ (P × ℝ))).continuous.comp_continuousOn hcomp).congr
      fun w hw ↦ ?_
    have h1 : HasFDerivWithinAt (fun p : P × ℝ ↦ V w.1 p.1 p.2)
        ((fderivWithin ℝ (fun z : ℝ × P × ℝ ↦ V z.1 z.2.1 z.2.2) S w).comp
          (ContinuousLinearMap.inr ℝ ℝ (P × ℝ))) univ (w.2.1, w.2.2) :=
      ((hV_cd.differentiableOn one_ne_zero w hw).hasFDerivWithinAt.comp
        (f := fun p : P × ℝ ↦ (w.1, p)) (w.2.1, w.2.2)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 (w.2.1, w.2.2)).hasFDerivWithinAt
        (fun _ _ ↦ ⟨hw.1, mem_univ _⟩))
    exact h1.fderivWithin uniqueDiffWithinAt_univ
  have hV_fderiv_cont : ContinuousOn
      (fun q : ℝ × P × ℝ ↦ fderiv ℝ (Function.uncurry (V q.1)) (q.2.1, q.2.2))
      (Icc 0 T ×ˢ univ) :=
    hfd_V.congr fun w _ ↦ by dsimp only; rw [fderivWithin_univ]; rfl
  have hr₀_cd : ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ backwardChar V T q.1 q.2.1 q.2.2) S :=
    contDiffOn_backwardChar hT hV_cont hV_unc_smooth hV_fderiv_cont ⟨S_V, hSV_comp, hSV_zero⟩
  obtain ⟨R_V, hRV⟩ := hSV_comp.isBounded.subset_closedBall (0 : P × ℝ)
  let K_V : Set (ℝ × P × ℝ) := Icc 0 T ×ˢ closedBall (0 : P × ℝ) (max R_V 0 + 1)
  have hKV_comp : IsCompact K_V := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C_V, hCV⟩ := hKV_comp.exists_bound_of_continuousOn
    (hV_fderiv_cont.norm.mono (prod_mono le_rfl (subset_univ _)))
  let L_V : ℝ := max C_V 0
  have hLV_nn : 0 ≤ L_V := le_max_right _ _
  have hV_joint_lip : ∀ τ ∈ Icc 0 T, ∀ p₁ p₂ : P × ℝ,
      |V τ p₁.1 p₁.2 - V τ p₂.1 p₂.2| ≤ L_V * ‖p₁ - p₂‖ := by
    intro τ hτ p₁ p₂
    have hbound : ∀ p ∈ (univ : Set (P × ℝ)), ‖fderiv ℝ (Function.uncurry (V τ)) p‖ ≤ L_V := by
      intro p _
      by_cases hp : p ∈ closedBall (0 : P × ℝ) (max R_V 0 + 1)
      · have hle := hCV (τ, p) ⟨hτ, hp⟩
        rw [norm_norm] at hle
        exact hle.trans (le_max_left _ _)
      · have hp_out : p ∉ S_V := fun hpS ↦ hp (Metric.closedBall_subset_closedBall
          (by linarith [le_max_left R_V 0]) (hRV hpS))
        have hev : Function.uncurry (V τ) =ᶠ[𝓝 p] 0 := by
          filter_upwards [(hSV_comp.isClosed.isOpen_compl).mem_nhds hp_out] with y hy
          exact hSV_zero τ hτ y.1 y.2 hy
        simp [hev.fderiv_eq, hLV_nn]
    have hmvt := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun p _ ↦ ((hV_unc_smooth τ hτ).differentiable one_ne_zero p).hasFDerivAt.hasFDerivWithinAt)
      hbound (mem_univ p₂) (mem_univ p₁)
    rw [Real.norm_eq_abs, Function.uncurry_apply_pair, Function.uncurry_apply_pair] at hmvt
    exact hmvt
  have hV_lip : ∀ τ ∈ Icc 0 T, ∀ η : P, ∀ r₁ r₂ : ℝ, |V τ η r₁ - V τ η r₂| ≤ L_V * |r₁ - r₂| := by
    intro τ hτ η r₁ r₂
    have h := hV_joint_lip τ hτ (η, r₁) (η, r₂)
    simpa only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, Real.norm_eq_abs,
      max_eq_right (abs_nonneg (r₁ - r₂))] using h
  let Vlift : ℝ → P × ℝ → P × ℝ := fun τ p ↦ ((0 : P), V (projIcc 0 T hT.le τ) p.1 p.2)
  have hVlift_cont : Continuous (Function.uncurry Vlift) := by
    have hp : Continuous (fun q : ℝ × (P × ℝ) ↦ ((projIcc 0 T hT.le q.1 : ℝ), q.2.1, q.2.2)) :=
      ((continuous_subtype_val.comp ((continuous_projIcc (h := hT.le)).comp continuous_fst))).prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
    exact continuous_const.prodMk
      ((continuousOn_iff_continuous_domRestrict.mp hV_cont).comp
        (hp.subtype_mk fun q ↦ ⟨(projIcc 0 T hT.le q.1).2, mem_univ _⟩))
  have hVlift_smooth : ∀ τ : ℝ, ContDiff ℝ 1 (Vlift τ) := fun τ ↦
    contDiff_const.prodMk (contDiffOn_univ.mp (hV_cd.comp
      ((contDiff_const (c := (projIcc 0 T hT.le τ : ℝ))).prodMk contDiff_id).contDiffOn
      fun _ _ ↦ ⟨(projIcc 0 T hT.le τ).2, mem_univ _⟩))
  have hVlift_fd_cont : Continuous (fun q : ℝ × (P × ℝ) ↦ fderiv ℝ (Vlift q.1) q.2) := by
    have hfd_eq : ∀ q : ℝ × (P × ℝ), fderiv ℝ (Vlift q.1) q.2 =
        (ContinuousLinearMap.inr ℝ P ℝ).comp
          (fderivWithin ℝ
            (fun p : P × ℝ ↦ V (projIcc 0 T hT.le q.1) p.1 p.2) univ q.2) := fun q ↦ by
      have h1 : HasFDerivAt (fun p : P × ℝ ↦ V (projIcc 0 T hT.le q.1) p.1 p.2)
          (fderivWithin ℝ (fun p : P × ℝ ↦ V (projIcc 0 T hT.le q.1) p.1 p.2) univ q.2) q.2 :=
        hasFDerivWithinAt_univ.mp (((hV_cd.comp (s := univ)
          ((contDiff_const (c := (projIcc 0 T hT.le q.1 : ℝ))).prodMk contDiff_id).contDiffOn
          fun _ _ ↦ ⟨(projIcc 0 T hT.le q.1).2, mem_univ _⟩).differentiableOn one_ne_zero q.2
            (mem_univ _)).hasFDerivWithinAt)
      refine (HasFDerivAt.prodMk (hasFDerivAt_const (0 : P) q.2) h1).fderiv.trans ?_
      exact ContinuousLinearMap.ext fun p ↦ Prod.ext (by simp) (by simp [ContinuousLinearMap.inr])
    rw [funext hfd_eq]
    have hp : Continuous (fun q : ℝ × (P × ℝ) ↦ ((projIcc 0 T hT.le q.1 : ℝ), q.2.1, q.2.2)) :=
      ((continuous_subtype_val.comp ((continuous_projIcc (h := hT.le)).comp continuous_fst))).prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
    exact ((ContinuousLinearMap.compL ℝ (P × ℝ) ℝ (P × ℝ)
      (ContinuousLinearMap.inr ℝ P ℝ)).continuous).comp
      ((continuousOn_iff_continuous_domRestrict.mp hfd_V).comp
        (hp.subtype_mk fun q ↦ ⟨(projIcc 0 T hT.le q.1).2, mem_univ _⟩))
  have hVlift_lip : ∀ τ : ℝ, ∀ p₁ p₂ : P × ℝ, ‖Vlift τ p₁ - Vlift τ p₂‖ ≤ L_V * ‖p₁ - p₂‖ := by
    intro τ p₁ p₂
    have h := hV_joint_lip (projIcc 0 T hT.le τ) (projIcc 0 T hT.le τ).2 p₁ p₂
    have hnorm : ‖Vlift τ p₁ - Vlift τ p₂‖ = |V (projIcc 0 T hT.le τ) p₁.1 p₁.2 -
        V (projIcc 0 T hT.le τ) p₂.1 p₂.2| := by
      simp [Vlift, Prod.norm_def, Real.norm_eq_abs]
    rw [hnorm]; exact h
  have hiter_lift : ∀ k : ℕ, (k : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn (fun q : ℝ × (P × ℝ) ↦ iteratedFDeriv ℝ k (Vlift q.1) q.2)
        (Icc 0 T ×ˢ univ) := by
    intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by exact_mod_cast hk) with rfl | rfl
    · have hfun : (fun q : ℝ × (P × ℝ) ↦ iteratedFDeriv ℝ 0 (Vlift q.1) q.2) =
          (continuousMultilinearCurryFin0 ℝ (P × ℝ) (P × ℝ)).symm ∘ Function.uncurry Vlift := by
        ext q x <;> simp [iteratedFDeriv_zero_eq_comp, uncurry]
      rw [hfun]
      exact ((continuousMultilinearCurryFin0 ℝ (P × ℝ) (P × ℝ)).symm.continuous.comp
        hVlift_cont).continuousOn
    · have hfun : (fun q : ℝ × (P × ℝ) ↦ iteratedFDeriv ℝ 1 (Vlift q.1) q.2) =
          (continuousMultilinearCurryFin1 ℝ (P × ℝ) (P × ℝ)).symm ∘
            (fun q : ℝ × (P × ℝ) ↦ fderiv ℝ (Vlift q.1) q.2) := by
        ext q x <;> simp
      rw [hfun]
      exact ((continuousMultilinearCurryFin1 ℝ (P × ℝ) (P × ℝ)).symm.continuous.comp
        hVlift_fd_cont).continuousOn
  let Φ₀ : (P × ℝ) → C(Icc 0 T, P × ℝ) := fun p ↦
    ⟨fun s : Icc 0 T ↦ ODE.nonautFlow Vlift 0 T 0 p s,
      (ODE.continuousOn_nonautFlow ⟨le_rfl, hT.le⟩ hVlift_cont.continuousOn
        (fun τ _ ↦ hVlift_lip τ) p).comp_continuous continuous_subtype_val fun s ↦ s.2⟩
  have hΦ₀_cd1 : ContDiff ℝ 1 Φ₀ := by
    simpa using ODE.contDiff_nonautFlow_path (n := (0 : ℕ∞)) ⟨le_rfl, hT.le⟩
      hVlift_cont.continuousOn (fun τ _ ↦ by simpa using hVlift_smooth τ) hiter_lift
      (fun τ _ ↦ hVlift_lip τ)
  have hflow_lift {t₀ s : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (η : P) (r : ℝ) :
      (ODE.nonautFlow Vlift 0 T t₀ (η, r) s).2 =
        ODE.nonautFlow (fun τ y ↦ V τ η y) 0 T t₀ r s := by
    have hV_l (τ : ℝ) (hτ : τ ∈ Icc 0 T) (r₁ r₂ : ℝ) :
        ‖V τ η r₁ - V τ η r₂‖ ≤ L_V * ‖r₁ - r₂‖ := by
      simpa only [Real.norm_eq_abs] using hV_lip τ hτ η r₁ r₂
    exact ODE.eq_nonautFlow_of_hasDerivAt (x₀ := r) ht₀ (hV_slice_cont η) hV_l
      (continuous_snd.comp_continuousOn (ODE.continuousOn_nonautFlow ht₀ hVlift_cont.continuousOn
        (fun τ _ ↦ hVlift_lip τ) (η, r)))
      (by simp [ODE.nonautFlow_init _ ht₀ (η, r)])
      (fun τ hτ ↦ by
        have hτ' : τ ∈ Icc 0 T := Ioo_subset_Icc_self hτ
        have hd := (ContinuousLinearMap.snd ℝ P ℝ).hasFDerivAt.comp_hasDerivWithinAt τ
          ((ODE.hasDerivWithinAt_nonautFlow ht₀ hVlift_cont.continuousOn
            (fun u _ ↦ hVlift_lip u) (η, r) hτ').mono Ioo_subset_Icc_self)
        have hfst_const : (ODE.nonautFlow Vlift 0 T t₀ (η, r) τ).1 = η := by
          have hf0 := ODE.eq_nonautFlow_of_hasDerivAt (F := fun (_ : ℝ) (_ : P) ↦ (0 : P))
            (K := 0) (x₀ := η) ht₀ continuousOn_const (fun _ _ _ _ ↦ by simp)
            (continuous_fst.comp_continuousOn (ODE.continuousOn_nonautFlow ht₀
              hVlift_cont.continuousOn (fun u _ ↦ hVlift_lip u) (η, r)))
            (by simp [ODE.nonautFlow_init _ ht₀ (η, r)])
            (fun u hu ↦ by
              have hu' : u ∈ Icc 0 T := Ioo_subset_Icc_self hu
              exact (((ContinuousLinearMap.fst ℝ P ℝ).hasFDerivAt.comp_hasDerivWithinAt u
                ((ODE.hasDerivWithinAt_nonautFlow ht₀ hVlift_cont.continuousOn
                  (fun w _ ↦ hVlift_lip w) (η, r) hu').mono Ioo_subset_Icc_self)).hasDerivAt
                (Ioo_mem_nhds hu.1 hu.2))) hτ'
          have hf1 := ODE.eq_nonautFlow_of_hasDerivAt (F := fun (_ : ℝ) (_ : P) ↦ (0 : P))
            (K := 0) (x₀ := η) ht₀ continuousOn_const (fun _ _ _ _ ↦ by simp)
            continuousOn_const (by simp)
            (fun u _ ↦ hasDerivAt_const u η) hτ'
          exact hf0.trans hf1.symm
        simpa [Vlift, projIcc_of_mem hT.le hτ', hfst_const] using
          (hd.hasDerivAt (Ioo_mem_nhds hτ.1 hτ.2))) hs
  let H : ℝ → (ℝ × P × ℝ) → ℝ := fun s q ↦
    deriv (fun y : ℝ ↦ V s q.2.1 y) (ODE.nonautFlow (fun τ y ↦ V τ q.2.1 y) 0 T q.1 q.2.2 s)
  let DH_flow : ℝ → (ℝ × P × ℝ) → ((ℝ × P × ℝ) →L[ℝ] ℝ) := fun s q ↦
    if hs : s ∈ Icc 0 T then
      ((ContinuousLinearMap.snd ℝ P ℝ).comp
        ((ContinuousMap.evalCLM ℝ (⟨s, hs⟩ : Icc 0 T)).comp
          (fderiv ℝ Φ₀ (q.2.1, backwardChar V T q.1 q.2.1 q.2.2)))).comp
        (((ContinuousLinearMap.fst ℝ P ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (P × ℝ)))).prod
          (fderivWithin ℝ (fun z : ℝ × P × ℝ ↦ backwardChar V T z.1 z.2.1 z.2.2) S q))
    else 0
  let DH : ℝ → (ℝ × P × ℝ) → ((ℝ × P × ℝ) →L[ℝ] ℝ) := fun s q ↦
    (fderivWithin ℝ (fun w : ℝ × P × ℝ ↦ deriv (fun y : ℝ ↦ V w.1 w.2.1 y) w.2.2) S
      (s, q.2.1, ODE.nonautFlow (fun τ y ↦ V τ q.2.1 y) 0 T q.1 q.2.2 s)).comp
      ((0 : (ℝ × P × ℝ) →L[ℝ] ℝ).prod
        (((ContinuousLinearMap.fst ℝ P ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (P × ℝ))).prod
          (DH_flow s q)))
  have hflow_eq_Φ₀ {s : ℝ} (hs : s ∈ Icc 0 T) {q : ℝ × P × ℝ} (hq : q ∈ S) :
      ODE.nonautFlow (fun τ y ↦ V τ q.2.1 y) 0 T q.1 q.2.2 s =
        (Φ₀ (q.2.1, backwardChar V T q.1 q.2.1 q.2.2) ⟨s, hs⟩).2 := by
    have hV_l (τ : ℝ) (hτ : τ ∈ Icc 0 T) (r₁ r₂ : ℝ) :
        ‖V τ q.2.1 r₁ - V τ q.2.1 r₂‖ ≤ L_V * ‖r₁ - r₂‖ := by
      simpa only [Real.norm_eq_abs] using hV_lip τ hτ q.2.1 r₁ r₂
    have hc := ODE.nonautFlow_comp ⟨le_rfl, hT.le⟩ hq.1 hs (hV_slice_cont q.2.1) hV_l
      (backwardChar V T q.1 q.2.1 q.2.2)
    rw [nonautFlow_zero_backwardChar hq.1 (hV_slice_cont q.2.1)
      (fun τ hτ r₁ r₂ ↦ hV_lip τ hτ q.2.1 r₁ r₂) q.2.2] at hc
    exact hc.trans (hflow_lift ⟨le_rfl, hT.le⟩ hs q.2.1 (backwardChar V T q.1 q.2.1 q.2.2)).symm
  have hflow_fd {s : ℝ} (hs : s ∈ Icc 0 T) {q : ℝ × P × ℝ} (hq : q ∈ S) :
      HasFDerivWithinAt (fun z : ℝ × P × ℝ ↦
        ODE.nonautFlow (fun τ y ↦ V τ z.2.1 y) 0 T z.1 z.2.2 s) (DH_flow s q) S q := by
    let g_in : (ℝ × P × ℝ) → (P × ℝ) := fun z ↦ (z.2.1, backwardChar V T z.1 z.2.1 z.2.2)
    let Dg_in : (ℝ × P × ℝ) →L[ℝ] (P × ℝ) :=
      ((ContinuousLinearMap.fst ℝ P ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (P × ℝ))).prod
        (fderivWithin ℝ (fun z : ℝ × P × ℝ ↦ backwardChar V T z.1 z.2.1 z.2.2) S q)
    have hgin_fd : HasFDerivWithinAt g_in Dg_in S q :=
      ((ContinuousLinearMap.fst ℝ P ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (P × ℝ))).hasFDerivAt.hasFDerivWithinAt.prodMk
        ((hr₀_cd.differentiableOn one_ne_zero q hq).hasFDerivWithinAt)
    have hev1 : HasFDerivAt (fun p : P × ℝ ↦ (Φ₀ p) ⟨s, hs⟩)
        ((ContinuousMap.evalCLM ℝ (⟨s, hs⟩ : Icc 0 T)).comp
          (fderiv ℝ Φ₀ (g_in q))) (g_in q) := by
      exact ((ContinuousMap.evalCLM ℝ (⟨s, hs⟩ : Icc 0 T)).hasFDerivAt
        (x := Φ₀ (g_in q))).comp (g_in q)
        ((hΦ₀_cd1.differentiable one_ne_zero (g_in q)).hasFDerivAt)
    have hev_fd : HasFDerivAt (fun p : P × ℝ ↦ (Φ₀ p ⟨s, hs⟩).2)
        ((ContinuousLinearMap.snd ℝ P ℝ).comp
          ((ContinuousMap.evalCLM ℝ (⟨s, hs⟩ : Icc 0 T)).comp
            (fderiv ℝ Φ₀ (g_in q)))) (g_in q) :=
      (ContinuousLinearMap.snd ℝ P ℝ).hasFDerivAt.comp (g_in q) hev1
    have hcomp := hev_fd.comp_hasFDerivWithinAt q hgin_fd
    refine hcomp.congr_fderiv (by simp only [DH_flow, hs, ↓reduceDIte, g_in, Dg_in]) |>.congr
      (fun z hz ↦ hflow_eq_Φ₀ hs hz) (hflow_eq_Φ₀ hs hq)
  have hDH_flow_cont : ContinuousOn (fun p : ℝ × (ℝ × P × ℝ) ↦ DH_flow p.1 p.2) (Icc 0 T ×ˢ S) := by
    let L_in : (ℝ × P × ℝ) → (ℝ × P × ℝ) →L[ℝ] (P × ℝ) := fun q ↦
      ((ContinuousLinearMap.fst ℝ P ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (P × ℝ))).prod
        (fderivWithin ℝ (fun z : ℝ × P × ℝ ↦ backwardChar V T z.1 z.2.1 z.2.2) S q)
    have hLin_cont : ContinuousOn L_in S :=
      continuousOn_iff_continuous_domRestrict.mpr
        ((ContinuousLinearMap.prodL ℝ).continuous.comp (continuous_const.prodMk
          (continuousOn_iff_continuous_domRestrict.mp
            (hr₀_cd.continuousOn_fderivWithin hS_uniq le_rfl))))
    let g_in : (ℝ × P × ℝ) → (P × ℝ) := fun z ↦ (z.2.1, backwardChar V T z.1 z.2.1 z.2.2)
    have hgin_cont : ContinuousOn g_in S :=
      (continuous_fst.comp continuous_snd).continuousOn.prodMk hr₀_cd.continuousOn
    let A_op : (Icc 0 T ×ˢ S) → (P × ℝ) →L[ℝ] ℝ := fun p ↦
      (ContinuousLinearMap.snd ℝ P ℝ).comp
        ((ContinuousMap.evalCLM (R := ℝ) (⟨p.1.1, p.2.1⟩ : Icc 0 T)).comp
          (fderiv ℝ Φ₀ (g_in p.1.2)))
    have hA_cont : Continuous A_op := by
      rw [continuous_iff_continuousAt]; intro p₀
      rw [Metric.continuousAt_iff]; intro ε hε
      let B_u : Set (P × ℝ) := closedBall 0 1
      have hBu_comp : IsCompact B_u := isCompact_closedBall 0 1
      let ev₀ : Icc 0 T × (P × ℝ) → ℝ := fun w ↦ (fderiv ℝ Φ₀ (g_in p₀.1.2) w.2 w.1).2
      have hev₀_cont : Continuous ev₀ :=
        continuous_snd.comp (continuous_eval.comp
          (((fderiv ℝ Φ₀ (g_in p₀.1.2)).continuous.comp continuous_snd).prodMk continuous_fst))
      obtain ⟨δ₁, hδ₁, hev₀_unif⟩ := Metric.uniformContinuousOn_iff.mp
        ((isCompact_univ.prod hBu_comp).uniformContinuousOn_of_continuous hev₀_cont.continuousOn)
        (ε / 3) (by positivity)
      obtain ⟨δ₂, hδ₂, hfd_near⟩ := Metric.continuousWithinAt_iff.mp
        (((hΦ₀_cd1.continuous_fderiv one_ne_zero).comp_continuousOn hgin_cont) p₀.1.2 p₀.2.2)
        (ε / 3) (by positivity)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp ↦ ?_⟩
      rw [Subtype.dist_eq, Prod.dist_eq] at hp
      have hp_s : dist (⟨p.1.1, p.2.1⟩ : Icc 0 T) ⟨p₀.1.1, p₀.2.1⟩ < δ₁ := by
        rw [Subtype.dist_eq]; exact (le_max_left _ _).trans_lt (hp.trans_le (min_le_left _ _))
      have hp_q : dist p.1.2 p₀.1.2 < δ₂ :=
        (le_max_right _ _).trans_lt (hp.trans_le (min_le_right _ _))
      rw [dist_eq_norm]
      refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_)
        (by linarith : (ε / 3 + ε / 3) * 1 < ε)
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        let v : P × ℝ := ‖u‖⁻¹ • u
        have hv_mem : v ∈ B_u := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hunorm), inv_mul_cancel₀ hunorm.ne']
        have hu_eq : u = ‖u‖ • v := by
          rw [smul_smul, mul_inv_cancel₀ hunorm.ne', one_smul]
        conv_lhs =>
          rw [hu_eq, map_smul, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_pos hunorm, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ hunorm.le
        have hdiff : (A_op p - A_op p₀) v =
            ((fderiv ℝ Φ₀ (g_in p.1.2) v ⟨p.1.1, p.2.1⟩).2 -
              (fderiv ℝ Φ₀ (g_in p₀.1.2) v ⟨p.1.1, p.2.1⟩).2) +
            ((fderiv ℝ Φ₀ (g_in p₀.1.2) v ⟨p.1.1, p.2.1⟩).2 -
              (fderiv ℝ Φ₀ (g_in p₀.1.2) v ⟨p₀.1.1, p₀.2.1⟩).2) := by
          simp [A_op]
        rw [hdiff]
        have ht1 : |(fderiv ℝ Φ₀ (g_in p.1.2) v ⟨p.1.1, p.2.1⟩).2 -
            (fderiv ℝ Φ₀ (g_in p₀.1.2) v ⟨p.1.1, p.2.1⟩).2| ≤ ε / 3 := by
          have h1 : ‖(fderiv ℝ Φ₀ (g_in p.1.2) - fderiv ℝ Φ₀ (g_in p₀.1.2)) v ⟨p.1.1, p.2.1⟩‖ ≤
              ‖fderiv ℝ Φ₀ (g_in p.1.2) - fderiv ℝ Φ₀ (g_in p₀.1.2)‖ * ‖v‖ :=
            (ContinuousMap.norm_coe_le_norm _ _).trans
              ((fderiv ℝ Φ₀ (g_in p.1.2) - fderiv ℝ Φ₀ (g_in p₀.1.2)).le_opNorm v)
          have h2 : |(fderiv ℝ Φ₀ (g_in p.1.2) v ⟨p.1.1, p.2.1⟩).2 -
              (fderiv ℝ Φ₀ (g_in p₀.1.2) v ⟨p.1.1, p.2.1⟩).2| ≤
              ‖(fderiv ℝ Φ₀ (g_in p.1.2) - fderiv ℝ Φ₀ (g_in p₀.1.2)) v ⟨p.1.1, p.2.1⟩‖ := by
            rw [← Real.norm_eq_abs]
            exact norm_snd_le
              ((fderiv ℝ Φ₀ (g_in p.1.2) - fderiv ℝ Φ₀ (g_in p₀.1.2)) v ⟨p.1.1, p.2.1⟩)
          have hv1 : ‖v‖ ≤ 1 := by simpa [B_u] using hv_mem
          have hfd := (hfd_near p.2.2 hp_q).le; rw [dist_eq_norm] at hfd
          exact h2.trans (h1.trans ((mul_le_mul_of_nonneg_right hfd (norm_nonneg v)).trans
            ((mul_le_mul_of_nonneg_left hv1 (by positivity)).trans_eq (mul_one _))))
        have ht2 : |(fderiv ℝ Φ₀ (g_in p₀.1.2) v ⟨p.1.1, p.2.1⟩).2 -
            (fderiv ℝ Φ₀ (g_in p₀.1.2) v ⟨p₀.1.1, p₀.2.1⟩).2| ≤ ε / 3 := by
          have hpair : dist ((⟨p.1.1, p.2.1⟩ : Icc 0 T), v) (⟨p₀.1.1, p₀.2.1⟩, v) < δ₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hp_s
          have hd := (hev₀_unif (⟨p.1.1, p.2.1⟩, v) ⟨mem_univ _, hv_mem⟩
            (⟨p₀.1.1, p₀.2.1⟩, v) ⟨mem_univ _, hv_mem⟩ hpair).le
          rwa [Real.dist_eq] at hd
        exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
    have hB_cont : Continuous (fun p : (Icc 0 T ×ˢ S) ↦ L_in p.1.2) :=
      (continuousOn_iff_continuous_domRestrict.mp hLin_cont).comp
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) fun p ↦ p.2.2)
    have hcomp_cont : Continuous (fun p : (Icc 0 T ×ˢ S) ↦ (A_op p).comp (L_in p.1.2)) :=
      ((ContinuousLinearMap.compL ℝ (ℝ × P × ℝ) (P × ℝ) ℝ).continuous₂).comp
        (hA_cont.prodMk hB_cont)
    exact continuousOn_iff_continuous_domRestrict.mpr (hcomp_cont.congr fun p ↦ by
      simp only [Set.domRestrict_apply, DH_flow, A_op, L_in, g_in, p.2.1, ↓reduceDIte])
  have hX_cont : ContinuousOn (fun p : ℝ × (ℝ × P × ℝ) ↦
      ODE.nonautFlow (fun τ y ↦ V τ p.2.2.1 y) 0 T p.2.1 p.2.2.2 p.1) (Icc 0 T ×ˢ S) := by
    have hev : Continuous (fun w : C(Icc 0 T, P × ℝ) × Icc 0 T ↦ (w.1 w.2).2) :=
      continuous_snd.comp continuous_eval
    let g_in : (ℝ × P × ℝ) → (P × ℝ) := fun z ↦ (z.2.1, backwardChar V T z.1 z.2.1 z.2.2)
    have hgin_cont : ContinuousOn g_in S :=
      (continuous_fst.comp continuous_snd).continuousOn.prodMk hr₀_cd.continuousOn
    exact (hev.comp_continuousOn
      (((hΦ₀_cd1.continuous.comp_continuousOn hgin_cont).comp (s := Icc 0 T ×ˢ S) continuousOn_snd
        fun _ hp ↦ hp.2).prodMk
      ((continuous_projIcc (h := hT.le)).comp continuous_fst).continuousOn)).congr
      fun p hp ↦ by
        simp [Φ₀, projIcc_of_mem hT.le hp.1, hflow_eq_Φ₀ hp.1 hp.2, g_in]
  have hH_cont : ContinuousOn (fun p : ℝ × (ℝ × P × ℝ) ↦ H p.1 p.2) (Icc 0 T ×ˢ S) :=
    hV_deriv_cd.continuousOn.comp
      (continuousOn_fst.prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn.prodMk hX_cont))
      fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hDH_cont : ContinuousOn (fun p : ℝ × (ℝ × P × ℝ) ↦ DH p.1 p.2) (Icc 0 T ×ˢ S) := by
    have hVder_fd : ContinuousOn (fun w : ℝ × P × ℝ ↦
        fderivWithin ℝ (fun z : ℝ × P × ℝ ↦ deriv (fun y : ℝ ↦ V z.1 z.2.1 y) z.2.2) S w) S :=
      hV_deriv_cd.continuousOn_fderivWithin hS_uniq le_rfl
    have harg_cont : ContinuousOn (fun p : ℝ × (ℝ × P × ℝ) ↦
        (p.1, p.2.2.1, ODE.nonautFlow (fun τ y ↦ V τ p.2.2.1 y) 0 T p.2.1 p.2.2.2 p.1))
        (Icc 0 T ×ˢ S) :=
      continuousOn_fst.prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn.prodMk hX_cont)
    have h1 : ContinuousOn (fun p : ℝ × (ℝ × P × ℝ) ↦
        fderivWithin ℝ (fun z : ℝ × P × ℝ ↦ deriv (fun y : ℝ ↦ V z.1 z.2.1 y) z.2.2) S
          (p.1, p.2.2.1, ODE.nonautFlow (fun τ y ↦ V τ p.2.2.1 y) 0 T p.2.1 p.2.2.2 p.1))
        (Icc 0 T ×ˢ S) :=
      hVder_fd.comp harg_cont fun p hp ↦ ⟨hp.1, mem_univ _⟩
    have h2 : ContinuousOn (fun p : ℝ × (ℝ × P × ℝ) ↦
        (0 : (ℝ × P × ℝ) →L[ℝ] ℝ).prod
          (((ContinuousLinearMap.fst ℝ P ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (P × ℝ))).prod
            (DH_flow p.1 p.2))) (Icc 0 T ×ˢ S) :=
      continuousOn_iff_continuous_domRestrict.mpr
        ((ContinuousLinearMap.prodL ℝ).continuous.comp (continuous_const.prodMk
          ((ContinuousLinearMap.prodL ℝ).continuous.comp (continuous_const.prodMk
            (continuousOn_iff_continuous_domRestrict.mp hDH_flow_cont)))))
    exact ((ContinuousLinearMap.compL ℝ (ℝ × P × ℝ) (ℝ × P × ℝ) ℝ).continuous₂).comp_continuousOn
      (h1.prodMk h2)
  have hH_fderiv : ∀ s ∈ Icc 0 T, ∀ q ∈ S, HasFDerivWithinAt (H s) (DH s q) S q := by
    intro s hs q hq
    let φ : (ℝ × P × ℝ) → (ℝ × P × ℝ) := fun z ↦
      (s, z.2.1, ODE.nonautFlow (fun τ y ↦ V τ z.2.1 y) 0 T z.1 z.2.2 s)
    let Dφ : (ℝ × P × ℝ) →L[ℝ] (ℝ × P × ℝ) :=
      (0 : (ℝ × P × ℝ) →L[ℝ] ℝ).prod
        (((ContinuousLinearMap.fst ℝ P ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (P × ℝ))).prod
          (DH_flow s q))
    have hφ_fd : HasFDerivWithinAt φ Dφ S q :=
      (hasFDerivAt_const s q).hasFDerivWithinAt.prodMk
        (((ContinuousLinearMap.fst ℝ P ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (P × ℝ))).hasFDerivAt.hasFDerivWithinAt.prodMk
          (hflow_fd hs hq))
    have hVder_fd :=
      (hV_deriv_cd.differentiableOn one_ne_zero (φ q) ⟨hs, mem_univ _⟩).hasFDerivWithinAt
    exact HasFDerivWithinAt.comp q hVder_fd hφ_fd fun _ _ ↦ ⟨hs, mem_univ _⟩
  have hint_cd : ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ ∫ s in (0 : ℝ)..q.1, H s q) S :=
    contDiffOn_intervalIntegral_param hS_conv hS_closed hS_uniq hT hH_cont hDH_cont hH_fderiv
      contDiff_fst.contDiffOn (fun _ hq ↦ hq.1)
  exact (hint_cd.neg.exp).congr fun q hq ↦
    PaperLib.KineticTransport.deriv_backwardChar_eq_exp hq.1 (hV_slice_cont q.2.1)
      (hV_slice_smooth q.2.1) (hV_slice_deriv_cont q.2.1)
      (fun τ hτ r₁ r₂ ↦ hV_lip τ hτ q.2.1 r₁ r₂) q.2.2

/-- Joint `C¹` regularity on `[0, T] × P × ℝ` of a kernel integral
`(t, η, r) ↦ ∫ M((η, r), (η', Φ(t, η', r₀'))) f₀(η', r₀') dη' dr₀'` when `M` is `C¹` and `Φ` is
jointly continuous and `t`-differentiable along `S₀ = K_P × [-R₀, R₀]`. -/
theorem contDiffOn_kernel_flow_integral {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasureSpace P] [BorelSpace P]
    [IsFiniteMeasureOnCompacts (volume : Measure P)]
    {T : ℝ} (hT : 0 < T) {K_P : Set P} (hK_P : IsCompact K_P) {R₀ : ℝ}
    {f₀ : P → ℝ → ℝ} (hf₀_cont : Continuous (Function.uncurry f₀))
    (hf₀_supp : ∀ η r, ¬(η ∈ K_P ∧ |r| ≤ R₀) → f₀ η r = 0)
    {Φ : ℝ → P → ℝ → ℝ}
    (hΦ_cont :
      ContinuousOn (fun q : ℝ × P × ℝ ↦ Φ q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ (K_P ×ˢ Icc (-R₀) R₀)))
    {V_vel : ℝ → P → ℝ → ℝ}
    (hV_cont : ContinuousOn (fun q : ℝ × P × ℝ ↦ V_vel q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ))
    (hΦ_deriv : ∀ t ∈ Icc 0 T, ∀ η ∈ K_P, ∀ r₀ ∈ Icc (-R₀) R₀,
      HasDerivWithinAt (fun s : ℝ ↦ Φ s η r₀) (V_vel t η (Φ t η r₀)) (Icc 0 T) t)
    {M : (P × ℝ) × (P × ℝ) → ℝ} (hM : ContDiff ℝ 1 M) :
    ContDiffOn ℝ 1
      (fun q : ℝ × P × ℝ ↦ ∫ p : P × ℝ, M ((q.2.1, q.2.2), (p.1, Φ q.1 p.1 p.2)) * f₀ p.1 p.2)
      (Icc 0 T ×ˢ univ) := by
  let S₀ : Set (P × ℝ) := K_P ×ˢ Icc (-R₀) R₀
  have hS₀_comp : IsCompact S₀ := hK_P.prod isCompact_Icc
  have hS₀_meas : MeasurableSet S₀ := hS₀_comp.measurableSet
  have : CompactSpace S₀ := isCompact_iff_compactSpace.mp hS₀_comp
  let μ₀ : Measure S₀ := (volume : Measure (P × ℝ)).comap Subtype.val
  have hf₀_int : Integrable (fun p : P × ℝ ↦ f₀ p.1 p.2) volume :=
    hf₀_cont.integrable_of_hasCompactSupport (HasCompactSupport.intro hS₀_comp fun p hp ↦
      hf₀_supp p.1 p.2 fun ⟨h1, h2⟩ ↦ hp ⟨h1, abs_le.mp h2⟩)
  let g : S₀ → ℝ := fun y ↦ f₀ y.1.1 y.1.2
  have hg_int : Integrable g μ₀ :=
    (integrableOn_iff_comap_subtypeVal hS₀_meas).mp hf₀_int.integrableOn
  have hΦ_sub : Continuous (fun w : Icc 0 T × S₀ ↦ Φ w.1.1 w.2.1.1 w.2.1.2) :=
    (continuousOn_iff_continuous_domRestrict.mp hΦ_cont).comp
      (Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
        fun w ↦ ⟨w.1.2, w.2.2⟩)
  let ι : ℝ → S₀ → P × ℝ := fun t y ↦ (y.1.1, Φ t y.1.1 y.1.2)
  have hι_cont (t : ℝ) (ht : t ∈ Icc 0 T) : Continuous (ι t) :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      (hΦ_sub.comp ((continuous_const (y := (⟨t, ht⟩ : Icc 0 T))).prodMk continuous_id))
  have hint_sub (t : ℝ) (x : P × ℝ) :
      (∫ p : P × ℝ, M (x, (p.1, Φ t p.1 p.2)) * f₀ p.1 p.2) =
        ∫ y : S₀, g y • M (x, ι t y) ∂μ₀ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S₀) fun p hp ↦ by
      rw [hf₀_supp p.1 p.2 fun ⟨h1, h2⟩ ↦ hp ⟨h1, abs_le.mp h2⟩, mul_zero]]
    rw [← integral_subtype hS₀_meas]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [g, ι]; rw [smul_eq_mul, mul_comm]
  let G_x : ℝ × (P × ℝ) → ((P × ℝ) →L[ℝ] ℝ) := fun q ↦
    ∫ y : S₀, g y • fderiv ℝ (fun z : P × ℝ ↦ M (z, ι q.1 y)) q.2 ∂μ₀
  have hGx_diff : ∀ t ∈ Icc 0 T, ∀ x : P × ℝ,
      HasFDerivAt (fun z : P × ℝ ↦ ∫ p : P × ℝ, M (z, (p.1, Φ t p.1 p.2)) * f₀ p.1 p.2)
        (G_x (t, x)) x := fun t ht x ↦ by
    have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hg_int (hι_cont t ht) isOpen_univ
      hM.contDiffOn (fun _ ↦ mem_univ _) (x₀ := x)
    exact hfd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ hint_sub t z)
  have hGx_cont : ContinuousOn G_x (Icc 0 T ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.mpr fun q₀ ↦ ?_
    let D_int : (Icc 0 T ×ˢ (univ : Set (P × ℝ))) → S₀ → ((P × ℝ) →L[ℝ] ℝ) := fun q y ↦
      g y • fderiv ℝ (fun z : P × ℝ ↦ M (z, ι q.1.1 y)) q.1.2
    obtain ⟨R_Φ, hRΦ⟩ := (isCompact_univ.image hΦ_sub).isBounded.subset_closedBall (0 : ℝ)
    let K_box : Set ((P × ℝ) × (P × ℝ)) :=
      closedBall q₀.1.2 1 ×ˢ (K_P ×ˢ closedBall (0 : ℝ) (max R_Φ 0 + 1))
    have hKbox_comp : IsCompact K_box :=
      (isCompact_closedBall _ 1).prod (hK_P.prod (isCompact_closedBall _ _))
    have hfdM_cont : Continuous (fun w : (P × ℝ) × (P × ℝ) ↦
        (fderiv ℝ M w).comp (ContinuousLinearMap.inl ℝ (P × ℝ) (P × ℝ))) :=
      ((ContinuousLinearMap.compL ℝ (P × ℝ) ((P × ℝ) × (P × ℝ)) ℝ).flip
        (ContinuousLinearMap.inl ℝ (P × ℝ) (P × ℝ))).continuous.comp
        (hM.continuous_fderiv one_ne_zero)
    obtain ⟨C_D, hCD⟩ := hKbox_comp.exists_bound_of_continuousOn hfdM_cont.continuousOn
    have hD_eq : ∀ (q : Icc 0 T ×ˢ (univ : Set (P × ℝ))) (y : S₀),
        D_int q y = g y • ((fderiv ℝ M (q.1.2, ι q.1.1 y)).comp
          (ContinuousLinearMap.inl ℝ (P × ℝ) (P × ℝ))) := fun q y ↦ by
      dsimp only [D_int]; congr 1
      exact ((hM.differentiable one_ne_zero (q.1.2, ι q.1.1 y)).hasFDerivAt.comp q.1.2
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1.2 (ι q.1.1 y))).fderiv
    refine continuousAt_of_dominated (F := D_int) (bound := fun y : S₀ ↦ ‖g y‖ * max C_D 0)
      (Eventually.of_forall fun q ↦ ?_) ?_
      (hg_int.norm.mul_const _) (ae_of_all _ fun y ↦ ?_)
    · refine ((hg_int.aestronglyMeasurable).smul
        ((hfdM_cont.comp ((continuous_const (y := q.1.2)).prodMk
          ((continuous_fst.comp continuous_subtype_val).prodMk
            (hΦ_sub.comp ((continuous_const (y := (⟨q.1.1, q.2.1⟩ : Icc 0 T))).prodMk
              continuous_id))))).aestronglyMeasurable)).congr
        (ae_of_all _ fun y ↦ (hD_eq q y).symm)
    · filter_upwards [Metric.closedBall_mem_nhds q₀ zero_lt_one] with q hq
      refine ae_of_all _ fun y ↦ ?_
      rw [hD_eq q y, norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hq_dist : dist q.1.2 q₀.1.2 ≤ 1 := by
        rw [Metric.mem_closedBall, Subtype.dist_eq, Prod.dist_eq] at hq
        exact (le_max_right _ _).trans hq
      have hΦ_mem : Φ q.1.1 y.1.1 y.1.2 ∈ closedBall (0 : ℝ) (max R_Φ 0 + 1) :=
        Metric.closedBall_subset_closedBall (by linarith [le_max_left R_Φ 0])
          (hRΦ ⟨(⟨q.1.1, q.2.1⟩, y), mem_univ _, rfl⟩)
      exact (hCD (q.1.2, ι q.1.1 y) ⟨Metric.mem_closedBall.mpr hq_dist, ⟨y.2.1, hΦ_mem⟩⟩).trans
        (le_max_left _ _)
    · rw [funext fun q ↦ hD_eq q y]
      refine (continuousAt_const (y := g y)).smul (hfdM_cont.continuousAt.comp ?_)
      exact ((continuous_snd.comp continuous_subtype_val).prodMk
        ((continuous_const.prodMk (hΦ_sub.comp
          ((Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
            fun q ↦ q.2.1).prodMk continuous_const))))).continuousAt
  let dM_dt : ℝ → (P × ℝ) → S₀ → ℝ := fun t x y ↦
    fderiv ℝ M (x, ι t y) ((0, 0), (0, V_vel t y.1.1 (Φ t y.1.1 y.1.2)))
  let G_t : ℝ × (P × ℝ) → ℝ := fun q ↦ ∫ y : S₀, g y • dM_dt q.1 q.2 y ∂μ₀
  have hdM_cont : Continuous (fun w : (Icc 0 T × (P × ℝ)) × S₀ ↦
      dM_dt w.1.1.1 w.1.2 w.2) := by
    have hV_w : Continuous (fun w : (Icc 0 T × (P × ℝ)) × S₀ ↦
        V_vel w.1.1.1 w.2.1.1 (Φ w.1.1.1 w.2.1.1 w.2.1.2)) :=
      hV_cont.comp_continuous
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
          ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
            (hΦ_sub.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))))
        fun w ↦ ⟨(w.1.1).2, mem_univ _⟩
    dsimp only [dM_dt, ι]
    exact Continuous.clm_apply
      (f := fun w : (Icc 0 T × (P × ℝ)) × S₀ ↦
        fderiv ℝ M (w.1.2, (w.2.1.1, Φ w.1.1.1 w.2.1.1 w.2.1.2)))
      (g := fun w : (Icc 0 T × (P × ℝ)) × S₀ ↦
        (((0, 0), (0, V_vel w.1.1.1 w.2.1.1 (Φ w.1.1.1 w.2.1.1 w.2.1.2))) : (P × ℝ) × (P × ℝ)))
      ((hM.continuous_fderiv one_ne_zero).comp
        ((continuous_snd.comp continuous_fst).prodMk
          ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
            (hΦ_sub.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))))
      (continuous_const.prodMk (continuous_const.prodMk hV_w))
  have hGt_cont : ContinuousOn G_t (Icc 0 T ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.mpr fun q₀ ↦ ?_
    obtain ⟨C_t, hCt⟩ := (((isCompact_univ.prod (isCompact_closedBall q₀.1.2 1)).prod
      isCompact_univ).exists_bound_of_continuousOn hdM_cont.continuousOn)
    refine continuousAt_of_dominated
      (F := fun (q : Icc 0 T ×ˢ (univ : Set (P × ℝ))) (y : S₀) ↦ g y • dM_dt q.1.1 q.1.2 y)
      (bound := fun y : S₀ ↦ ‖g y‖ * max C_t 0)
      (Eventually.of_forall fun q ↦
        (hg_int.aestronglyMeasurable).smul
          (hdM_cont.comp
            ((continuous_const (y := ((⟨q.1.1, q.2.1⟩, q.1.2) : Icc 0 T × (P × ℝ)))).prodMk
              continuous_id)).aestronglyMeasurable)
      ?_ (hg_int.norm.mul_const _)
      (ae_of_all _ fun y ↦ ?_)
    · filter_upwards [Metric.closedBall_mem_nhds q₀ zero_lt_one] with q hq
      refine ae_of_all _ fun y ↦ ?_
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hq_dist : dist q.1.2 q₀.1.2 ≤ 1 := by
        rw [Metric.mem_closedBall, Subtype.dist_eq, Prod.dist_eq] at hq
        exact (le_max_right _ _).trans hq
      exact (hCt (((⟨q.1.1, q.2.1⟩, q.1.2), y))
        ⟨⟨mem_univ _, Metric.mem_closedBall.mpr hq_dist⟩, mem_univ _⟩).trans (le_max_left _ _)
    · refine (continuousAt_const (y := g y)).smul ?_
      exact (hdM_cont.comp
        (((Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
          fun q ↦ q.2.1).prodMk (continuous_snd.comp continuous_subtype_val)).prodMk
          continuous_const)).continuousAt
  have hGt_diff : ∀ t ∈ Icc 0 T, ∀ x : P × ℝ,
      HasDerivWithinAt
        (fun s : ℝ ↦ ∫ p : P × ℝ, M ((s, x).2, (p.1, Φ (s, x).1 p.1 p.2)) * f₀ p.1 p.2)
        (G_t (t, x)) (Icc 0 T) t := by
    intro t ht x
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    let M_g : ℝ := (∫ y : S₀, ‖g y‖ ∂μ₀) + 1
    have hMg_pos : 0 < M_g := by
      have : 0 ≤ ∫ y : S₀, ‖g y‖ ∂μ₀ := integral_nonneg fun _ ↦ norm_nonneg _
      linarith
    let f_dM : Icc 0 T × S₀ → ℝ := fun w ↦ dM_dt w.1.1 x w.2
    have hfdM_c : Continuous f_dM :=
      hdM_cont.comp (((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
    have hfdM_unif : UniformContinuous f_dM :=
      CompactSpace.uniformContinuous_of_continuous hfdM_c
    obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuous_iff.mp hfdM_unif
      (c / M_g) (div_pos hc hMg_pos)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ)] with s hs hs_ball
    rw [Metric.mem_ball, Real.dist_eq] at hs_ball
    rw [hint_sub s x, hint_sub t x]
    have hMs_int : Integrable (fun y : S₀ ↦ g y • M (x, ι s y)) μ₀ :=
      TauCeti.integrable_smul_of_continuousOn hg_int (hι_cont s hs) hM.continuous.continuousOn
        (fun _ ↦ mem_univ _)
    have hMt_int : Integrable (fun y : S₀ ↦ g y • M (x, ι t y)) μ₀ :=
      TauCeti.integrable_smul_of_continuousOn hg_int (hι_cont t ht) hM.continuous.continuousOn
        (fun _ ↦ mem_univ _)
    have hdM_int : Integrable (fun y : S₀ ↦ g y • dM_dt t x y) μ₀ :=
      TauCeti.integrable_smul_of_continuousOn (x := ((⟨t, ht⟩, x) : Icc 0 T × (P × ℝ)))
        hg_int continuous_id hdM_cont.continuousOn (fun _ ↦ mem_univ _)
    have h_rew : (∫ y : S₀, g y • M (x, ι s y) ∂μ₀) - (∫ y : S₀, g y • M (x, ι t y) ∂μ₀) -
        (s - t) • G_t (t, x) =
        ∫ y : S₀, g y • (M (x, ι s y) - M (x, ι t y) - (s - t) * dM_dt t x y) ∂μ₀ := by
      have h1 : (∫ y : S₀, g y • M (x, ι s y) ∂μ₀) - (∫ y : S₀, g y • M (x, ι t y) ∂μ₀) =
          ∫ y : S₀, (g y • M (x, ι s y) - g y • M (x, ι t y)) ∂μ₀ :=
        (integral_sub hMs_int hMt_int).symm
      have h2 : (s - t) • G_t (t, x) = ∫ y : S₀, (s - t) • (g y • dM_dt t x y) ∂μ₀ :=
        (MeasureTheory.integral_smul (s - t) _).symm
      rw [h1, h2, ← integral_sub
        (f := fun y : S₀ ↦ g y • M (x, ι s y) - g y • M (x, ι t y))
        (g := fun y : S₀ ↦ (s - t) • (g y • dM_dt t x y))
        (hMs_int.sub hMt_int) (hdM_int.smul (s - t))]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [smul_eq_mul]; ring
    rw [h_rew]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ y : S₀,
        ‖g y • (M (x, ι s y) - M (x, ι t y) - (s - t) * dM_dt t x y)‖ ≤
          ((c / M_g) * |s - t|) * ‖g y‖ := by
      intro y
      rw [norm_smul, Real.norm_eq_abs, mul_comm |g y|]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hmvt := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun τ : ℝ ↦ M (x, ι τ y) - τ * dM_dt t x y)
        (f' := fun τ : ℝ ↦ dM_dt τ x y - dM_dt t x y)
        (fun τ hτ ↦ by
          have hτ' : τ ∈ Icc 0 T := uIcc_subset_Icc ht hs hτ
          have hι_d : HasDerivWithinAt (fun u : ℝ ↦ (x, ι u y))
              ((0, 0), (0, V_vel τ y.1.1 (Φ τ y.1.1 y.1.2))) (Icc 0 T) τ :=
            (hasDerivWithinAt_const τ (Icc 0 T) x).prodMk
              ((hasDerivWithinAt_const τ (Icc 0 T) y.1.1).prodMk
                (hΦ_deriv τ hτ' y.1.1 y.2.1 y.1.2 y.2.2))
          dsimp only [dM_dt, ι]
          simpa only [Function.comp_apply, id_eq, one_mul] using
            ((((hM.differentiable one_ne_zero (x, ι τ y)).hasFDerivAt.comp_hasDerivWithinAt
              τ hι_d).fun_sub ((hasDerivWithinAt_id τ (Icc 0 T)).mul_const (dM_dt t x y))).mono
              (uIcc_subset_Icc ht hs)))
        (fun τ hτ ↦ by
          have hτ' : τ ∈ Icc 0 T := uIcc_subset_Icc ht hs hτ
          have hdist : dist ((⟨τ, hτ'⟩ : Icc 0 T), y) (⟨t, ht⟩, y) < δ := by
            rw [Prod.dist_eq, Subtype.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
            have hle : |τ - t| ≤ |s - t| := by
              have hτ_mem := mem_uIcc.mp hτ
              rw [abs_le]
              rcases hτ_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                exact ⟨by linarith [le_abs_self (s - t), neg_le_abs (s - t)],
                  by linarith [le_abs_self (s - t), neg_le_abs (s - t)]⟩
            exact hle.trans_lt hs_ball
          have hd := (hnear hdist).le
          rwa [Real.dist_eq] at hd)
        left_mem_uIcc right_mem_uIcc
      have hrew : M (x, ι s y) - M (x, ι t y) - (s - t) * dM_dt t x y =
          (M (x, ι s y) - s * dM_dt t x y) - (M (x, ι t y) - t * dM_dt t x y) := by ring
      rw [hrew, ← Real.norm_eq_abs]
      exact hmvt
    have h_lhs_int : Integrable
        (fun y : S₀ ↦ ‖g y • (M (x, ι s y) - M (x, ι t y) - (s - t) * dM_dt t x y)‖) μ₀ :=
      (((hMs_int.sub hMt_int).sub (hdM_int.smul (s - t))).norm).congr
        (ae_of_all _ fun y ↦ by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring_nf)
    calc ∫ y : S₀, ‖g y • (M (x, ι s y) - M (x, ι t y) - (s - t) * dM_dt t x y)‖ ∂μ₀
      _ ≤ ∫ y : S₀, ((c / M_g) * |s - t|) * ‖g y‖ ∂μ₀ :=
          MeasureTheory.integral_mono h_lhs_int (hg_int.norm.const_mul _) hpt
      _ = ((c / M_g) * |s - t|) * ∫ y : S₀, ‖g y‖ ∂μ₀ := integral_const_mul _ _
      _ ≤ ((c / M_g) * |s - t|) * M_g := by gcongr; linarith
      _ = c * ‖s - t‖ := by rw [Real.norm_eq_abs]; field_simp
  exact contDiffOn_of_hasDerivWithinAt_hasFDerivAt hT hGt_cont hGx_cont hGt_diff hGx_diff

/-- Extract joint continuity of the spatial Fréchet derivative of $V(t, \cdot, \cdot)$ on
$[0, T] \times P \times \mathbb{R}$ from joint $C^1$ regularity of $(t, \eta, r) \mapsto
V(t, \eta, r)$. -/
theorem continuousOn_fderiv_space_of_contDiffOn {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {V : ℝ → P → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hV_cd : ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ V q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ)) :
    ContinuousOn
      (fun q : ℝ × P × ℝ ↦ fderiv ℝ (Function.uncurry (V q.1)) (q.2.1, q.2.2))
      (Icc 0 T ×ˢ univ) := by
  let S_all : Set (ℝ × P × ℝ) := Icc 0 T ×ˢ univ
  have hSall_uniq : UniqueDiffOn ℝ S_all := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  refine (((ContinuousLinearMap.compL ℝ (P × ℝ) (ℝ × P × ℝ) ℝ).flip
    (ContinuousLinearMap.inr ℝ ℝ (P × ℝ))).continuous.comp_continuousOn
    (hV_cd.continuousOn_fderivWithin hSall_uniq le_rfl)).congr fun w hw ↦ ?_
  have h1 : HasFDerivWithinAt (fun p : P × ℝ ↦ V w.1 p.1 p.2)
      ((fderivWithin ℝ (fun z : ℝ × P × ℝ ↦ V z.1 z.2.1 z.2.2) S_all w).comp
        (ContinuousLinearMap.inr ℝ ℝ (P × ℝ))) univ (w.2.1, w.2.2) :=
    ((hV_cd.differentiableOn one_ne_zero w hw).hasFDerivWithinAt.comp
      (f := fun p : P × ℝ ↦ (w.1, p)) (w.2.1, w.2.2)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 (w.2.1, w.2.2)).hasFDerivWithinAt
      (fun _ _ ↦ ⟨hw.1, mem_univ _⟩))
  rw [← fderivWithin_univ]
  exact h1.fderivWithin uniqueDiffWithinAt_univ

/-- Joint continuity of the forward characteristic flow
$(t, \eta, r_0) \mapsto \mathrm{nonautFlow}(\tau \mapsto V(\tau, \eta, \cdot), 0, T, 0, r_0, t)$
on $[0, T] \times P \times \mathbb{R}$ for a compactly supported $C^1$ velocity field $V$. -/
theorem continuousOn_forwardFlow {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {V : ℝ → P → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hV_cd : ContDiffOn ℝ 1 (fun q : ℝ × P × ℝ ↦ V q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ))
    (hV_supp : ∃ S_V : Set (P × ℝ), IsCompact S_V ∧
      ∀ t ∈ Icc 0 T, ∀ η r, (η, r) ∉ S_V → V t η r = 0) :
    ContinuousOn
      (fun q : ℝ × P × ℝ ↦ ODE.nonautFlow (fun τ y ↦ V τ q.2.1 y) 0 T 0 q.2.2 q.1)
      (Icc 0 T ×ˢ univ) := by
  obtain ⟨S_V, hSV_comp, hSV_zero⟩ := hV_supp
  have hV_fd := continuousOn_fderiv_space_of_contDiffOn hT hV_cd
  have hV_unc_smooth (τ : ℝ) (hτ : τ ∈ Icc 0 T) : ContDiff ℝ 1 (Function.uncurry (V τ)) :=
    contDiffOn_univ.mp (hV_cd.comp (s := univ) (t := Icc 0 T ×ˢ univ)
      ((contDiff_const (c := τ)).prodMk contDiff_id).contDiffOn fun _ _ ↦ ⟨hτ, mem_univ _⟩)
  obtain ⟨R_V, hRV⟩ := hSV_comp.isBounded.subset_closedBall (0 : P × ℝ)
  obtain ⟨C_V, hCV⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
      (isCompact_closedBall (0 : P × ℝ) (max R_V 0 + 1))).exists_bound_of_continuousOn
      (hV_fd.norm.mono (prod_mono le_rfl (subset_univ _)))
  let L_V : ℝ := max C_V 0
  have hV_lip : ∀ τ ∈ Icc 0 T, ∀ p₁ p₂ : P × ℝ, |V τ p₁.1 p₁.2 - V τ p₂.1 p₂.2| ≤ L_V * ‖p₁ - p₂‖ :=
    fun τ hτ p₁ p₂ ↦ by
      have hbound : ∀ p ∈ (univ : Set (P × ℝ)), ‖fderiv ℝ (Function.uncurry (V τ)) p‖ ≤ L_V := by
        intro p _
        by_cases hp : p ∈ closedBall (0 : P × ℝ) (max R_V 0 + 1)
        · have hb := hCV (τ, p) ⟨hτ, hp⟩
          rw [norm_norm] at hb
          exact hb.trans (le_max_left _ _)
        · have hp_out : p ∉ S_V := fun hpS ↦ hp (Metric.closedBall_subset_closedBall
            (by linarith [le_max_left R_V 0]) (hRV hpS))
          have hev : Function.uncurry (V τ) =ᶠ[𝓝 p] 0 := by
            filter_upwards [(hSV_comp.isClosed.isOpen_compl).mem_nhds hp_out] with y hy
            exact hSV_zero τ hτ y.1 y.2 hy
          simp [hev.fderiv_eq, L_V]
      have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun p (_ : p ∈ (univ : Set (P × ℝ))) ↦
          (hV_unc_smooth τ hτ).differentiable one_ne_zero p)
        hbound (mem_univ p₂) (mem_univ p₁)
      dsimp only [Function.uncurry] at hmvt
      exact hmvt
  have hVc : ∀ η : P, ContinuousOn (uncurry (fun τ y ↦ V τ η y)) (Icc 0 T ×ˢ univ) := fun η ↦
    hV_cd.continuousOn.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
      fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hVl : ∀ η : P, ∀ τ ∈ Icc 0 T, ∀ r₁ r₂ : ℝ, ‖V τ η r₁ - V τ η r₂‖ ≤ L_V * ‖r₁ - r₂‖ :=
    fun η τ hτ r₁ r₂ ↦ by
      simpa only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, Real.norm_eq_abs,
        max_eq_right (abs_nonneg (r₁ - r₂))] using hV_lip τ hτ (η, r₁) (η, r₂)
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨⟨t₀, η₀, r₀⟩, ht₀, _⟩ ↦ ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto
      (fun q : Icc 0 T ×ˢ (univ : Set (P × ℝ)) ↦
        gronwallBound (dist q.1.2.2 r₀) L_V (L_V * ‖q.1.2.1 - η₀‖) |q.1.1 - 0|)
      (nhds ⟨(t₀, η₀, r₀), ht₀, mem_univ _⟩) (nhds 0) := by
    have hgb : Continuous fun p : ℝ × ℝ × ℝ ↦ gronwallBound p.1 L_V p.2.1 p.2.2 := by
      dsimp [gronwallBound]; split_ifs <;> fun_prop
    have harg : Continuous fun q : Icc 0 T ×ˢ (univ : Set (P × ℝ)) ↦
        (dist q.1.2.2 r₀, L_V * ‖q.1.2.1 - η₀‖, |q.1.1 - 0|) := by
      have _hq : Continuous fun q : Icc 0 T ×ˢ (univ : Set (P × ℝ)) ↦ q.1 := continuous_subtype_val
      fun_prop
    simpa [gronwallBound, Function.comp_def] using
      ((hgb.comp harg).continuousAt (x := ⟨(t₀, η₀, r₀), ht₀, mem_univ _⟩)).tendsto
  have h2 : Tendsto
      (fun q : Icc 0 T ×ˢ (univ : Set (P × ℝ)) ↦
        dist (ODE.nonautFlow (fun τ y ↦ V τ η₀ y) 0 T 0 r₀ q.1.1)
          (ODE.nonautFlow (fun τ y ↦ V τ η₀ y) 0 T 0 r₀ t₀))
      (nhds ⟨(t₀, η₀, r₀), ht₀, mem_univ _⟩) (nhds 0) := by
    have ht_cont : Continuous (fun s : Icc 0 T ↦
        ODE.nonautFlow (fun τ y ↦ V τ η₀ y) 0 T 0 r₀ s.1) :=
      continuousOn_iff_continuous_domRestrict.mp
        (ODE.continuousOn_nonautFlow ⟨le_rfl, hT.le⟩ (hVc η₀) (hVl η₀) r₀)
    have hproj : Continuous fun q : Icc 0 T ×ˢ (univ : Set (P × ℝ)) ↦ (⟨q.1.1, q.2.1⟩ : Icc 0 T) :=
      Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
    simpa using
      (((ht_cont.comp hproj).continuousAt (x := ⟨(t₀, η₀, r₀), ht₀, mem_univ _⟩)).tendsto).dist
        (tendsto_const_nhds (x := ODE.nonautFlow (fun τ y ↦ V τ η₀ y) 0 T 0 r₀ t₀))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using h1.add h2)
    (Filter.Eventually.of_forall fun _ ↦ dist_nonneg)
    (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only [Set.domRestrict_apply]
  refine (dist_triangle _ (ODE.nonautFlow (fun τ y ↦ V τ η₀ y) 0 T 0 r₀ q.1.1) _).trans
    (add_le_add_left ?_ _)
  refine ODE.dist_nonautFlow_le ⟨le_rfl, hT.le⟩ q.2.1 (hVc q.1.2.1) (hVl q.1.2.1)
    (hVc η₀) (hVl η₀) (fun τ hτ y ↦ ?_) q.1.2.2 r₀
  simpa only [Real.norm_eq_abs, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero,
    max_eq_left (norm_nonneg (q.1.2.1 - η₀))] using hV_lip τ hτ (q.1.2.1, y) (η₀, y)

end ParametricRegularity

end PaperLib.KineticTransport
