/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.CamassaHolm.MollifierCommutator
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Characteristic Flows and Quasilinear Lagrangian Transport

This module constructs the global one-dimensional Lagrangian characteristic flow `charFlow T₀ v`
and spatial inverse `charFlowInv T₀ v` associated with a continuous, spatially Lipschitz velocity
field `v : ℝ → ℝ → ℝ` on `[0, T₀] × ℝ`, and establishes smoothed Lagrangian transport identities
along characteristics for one-dimensional quasilinear balance laws `u_t + ψ(u) u_x + F = 0` and
their spatial derivatives without assuming classical second derivatives `u_{xx}` or `u_{xt}`,
under standard Lean axioms.

## Main declarations

* `CamassaHolm.charFlow`, `CamassaHolm.charFlow_zero`, `CamassaHolm.charFlow_neg`,
  `CamassaHolm.charFlow_continuous`, `CamassaHolm.charFlow_continuousOn`:
  characteristic trajectories constructed via Bielecki-weighted Banach contraction on `C([0, T₀])`.
* `CamassaHolm.charFlow_eq_add_integral`, `CamassaHolm.charFlow_unique_on_Icc`,
  `CamassaHolm.charFlow_hasDerivWithinAt`, `CamassaHolm.charFlow_abs_sub_le`:
  integral equation, uniqueness, ODE derivative within `[0, T₀]`, and drift bound `|X - ξ| ≤ B t`.
* `CamassaHolm.charFlow_abs_sub_charFlow_le`, `CamassaHolm.charFlow_exp_neg_mul_le_abs_sub`,
  `CamassaHolm.charFlow_strictMono`, `CamassaHolm.charFlow_bijective`:
  two-sided Gronwall spatial Lipschitz bounds `e^{-Lt}|ξ₁ - ξ₂| ≤ |X(t, ξ₁) - X(t, ξ₂)| ≤
  e^{Lt}|ξ₁ - ξ₂|`, strict monotonicity, and global spatial bijectivity.
* `CamassaHolm.charFlowInv`, `CamassaHolm.charFlow_charFlowInv`, `CamassaHolm.charFlowInv_charFlow`,
  `CamassaHolm.charFlowInv_strictMono`, `CamassaHolm.charFlowInv_abs_sub_charFlowInv_le`,
  `CamassaHolm.charFlowInv_continuous`, `CamassaHolm.charFlowInv_abs_sub_le`:
  inverse characteristic map and its monotonicity, Lipschitz continuity, and drift bound.
* `CamassaHolm.lagrangianChainRule_Icc`, `CamassaHolm.lagrangianTransport_u_sub`,
  `CamassaHolm.lagrangianTransport_ux_sub`:
  chain rule on `[0, T₀]` and Lagrangian transport identities for `u` and `u_x` along
  `charFlow T₀ (fun s x ↦ ψ (u s x))` via Friedrichs mollifier commutators.
-/

public section

noncomputable section

namespace CamassaHolm

open Asymptotics Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

section CharacteristicFlow

private def IsCharCurve {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (v : ℝ → ℝ → ℝ) (ξ : ℝ)
    (γ : C(Icc 0 T₀, ℝ)) : Prop :=
  ∀ s : Icc 0 T₀, γ s = ξ + ∫ τ in (0 : ℝ)..s.1, v τ (Set.IccExtend hT₀ γ τ)

/-- Global 1D characteristic flow solving `∂_t X(t, ξ) = v(t, X(t, ξ))`, `X(0, ξ) = ξ` for
`t ∈ [0, T₀]` (extended outside `[0, T₀]` via `Set.IccExtend`, and equal to `ξ` when `T₀ < 0` or
no continuous integral trajectory exists). -/
def charFlow (T₀ : ℝ) (v : ℝ → ℝ → ℝ) (t ξ : ℝ) : ℝ := by
  classical
  exact if hT₀ : 0 ≤ T₀ then
    if h : ∃ γ : C(Icc 0 T₀, ℝ), IsCharCurve hT₀ v ξ γ then
      Set.IccExtend hT₀ h.choose t
    else ξ
  else ξ

/-- Initial condition `charFlow T₀ v 0 ξ = ξ` at `t = 0`. -/
@[simp] theorem charFlow_zero (T₀ : ℝ) (v : ℝ → ℝ → ℝ) (ξ : ℝ) :
    charFlow T₀ v 0 ξ = ξ := by
  classical
  rw [charFlow]
  split_ifs with hT₀ h
  · rw [Set.IccExtend_left, h.choose_spec ⟨0, left_mem_Icc.mpr hT₀⟩,
      intervalIntegral.integral_same, add_zero]
  · rfl
  · rfl

/-- Evaluation of `charFlow` for negative horizon `T₀ < 0`. -/
theorem charFlow_neg {T₀ : ℝ} (hT₀ : T₀ < 0) (v : ℝ → ℝ → ℝ) (t ξ : ℝ) :
    charFlow T₀ v t ξ = ξ := by
  classical
  rw [charFlow, dite_eq_right_iff.mpr fun h ↦ (not_le.mpr hT₀ h).elim]

/-- Continuity in time of `t ↦ charFlow T₀ v t ξ` on `ℝ`. -/
theorem charFlow_continuous (T₀ : ℝ) (v : ℝ → ℝ → ℝ) (ξ : ℝ) :
    Continuous (fun t ↦ charFlow T₀ v t ξ) := by
  classical
  have hfn : (fun t ↦ charFlow T₀ v t ξ) =
      if hT₀ : 0 ≤ T₀ then
        if h : ∃ γ : C(Icc 0 T₀, ℝ), IsCharCurve hT₀ v ξ γ then
          Set.IccExtend hT₀ h.choose
        else fun _ ↦ ξ
      else fun _ ↦ ξ := by
    ext t; rw [charFlow]; split_ifs <;> rfl
  rw [hfn]
  split_ifs with hT₀ h
  · exact ContinuousMap.continuous (ContinuousMap.IccExtend hT₀ h.choose)
  · exact continuous_const
  · exact continuous_const

/-- Continuity of `t ↦ charFlow T₀ v t ξ` on `[0, T₀]`. -/
theorem charFlow_continuousOn (T₀ : ℝ) (v : ℝ → ℝ → ℝ) (ξ : ℝ) :
    ContinuousOn (fun t ↦ charFlow T₀ v t ξ) (Icc 0 T₀) :=
  (charFlow_continuous T₀ v ξ).continuousOn

private lemma continuousOn_primitive_Icc {T₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T₀)) :
    ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, f τ) (Icc 0 T₀) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let B : ℝ := max M 0
  have hB1 : (B + 1) ≠ 0 := by positivity
  refine Metric.continuousOn_iff.mpr fun s₁ hs₁ ε hε ↦
    ⟨ε / (B + 1), by positivity, fun s₂ hs₂ hd ↦ ?_⟩
  have hint_01 : IntervalIntegrable f volume 0 s₁ :=
    (hf.mono (Icc_subset_Icc_right hs₁.2)).intervalIntegrable_of_Icc hs₁.1
  have hint_02 : IntervalIntegrable f volume 0 s₂ :=
    (hf.mono (Icc_subset_Icc_right hs₂.2)).intervalIntegrable_of_Icc hs₂.1
  have huIcc : uIcc s₂ s₁ ⊆ Icc 0 T₀ :=
    uIcc_subset_Icc ⟨hs₂.1, hs₂.2⟩ ⟨hs₁.1, hs₁.2⟩
  have hint_21 : IntervalIntegrable f volume s₂ s₁ :=
    (hf.mono huIcc).intervalIntegrable
  have hsub : (∫ τ in (0 : ℝ)..s₂, f τ) - ∫ τ in (0 : ℝ)..s₁, f τ = -∫ τ in s₂..s₁, f τ := by
    linarith [intervalIntegral.integral_add_adjacent_intervals hint_02 hint_21]
  have hbd : ‖∫ τ in s₂..s₁, f τ‖ ≤ B * |s₁ - s₂| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦
      (hM τ (huIcc (Ioc_subset_Icc_self hτ))).trans (le_max_left M 0)
  rw [Real.dist_eq, ← Real.norm_eq_abs, hsub, norm_neg]
  rw [Real.dist_eq, abs_sub_comm] at hd
  calc ‖∫ τ in s₂..s₁, f τ‖
      ≤ (B + 1) * |s₁ - s₂| :=
        hbd.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_left hd (by positivity)
    _ = ε := mul_div_cancel₀ ε hB1

private lemma exists_isCharCurve {T₀ L : ℝ} (hT₀ : 0 ≤ T₀) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T₀ ×ˢ univ))
    (hv_lip : ∀ t ∈ Icc 0 T₀, ∀ x y : ℝ, |v t x - v t y| ≤ L * |x - y|) (ξ : ℝ) :
    ∃ γ : C(Icc 0 T₀, ℝ), IsCharCurve hT₀ v ξ γ := by
  have hL0 : 0 ≤ L := by
    simpa using (abs_nonneg (v 0 0 - v 0 1)).trans (hv_lip 0 (left_mem_Icc.mpr hT₀) 0 1)
  have _ : Nonempty (Icc 0 T₀) := ⟨⟨0, left_mem_Icc.mpr hT₀⟩⟩
  have _ : CompleteSpace C(Icc 0 T₀, ℝ) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Icc 0 T₀) ℝ).completeSpace
  let κ : ℝ := 2 * (L + 1)
  have hκ : 0 < κ := by positivity
  let curveOf : C(Icc 0 T₀, ℝ) → C(Icc 0 T₀, ℝ) := fun η ↦
    ⟨fun s ↦ ξ + Real.exp (κ * s.1) * η s,
      continuous_const.add ((Real.continuous_exp.comp
        (continuous_const.mul continuous_subtype_val)).mul η.continuous)⟩
  have hcurveOf : ∀ (η : C(Icc 0 T₀, ℝ)) (s : Icc 0 T₀),
      curveOf η s = ξ + Real.exp (κ * s.1) * η s := fun _ _ ↦ rfl
  have hv_eta : ∀ η : C(Icc 0 T₀, ℝ),
      ContinuousOn (fun τ ↦ v τ (Set.IccExtend hT₀ (curveOf η) τ)) (Icc 0 T₀) := fun η ↦
    hv_cont.comp
      (continuous_id.prodMk (ContinuousMap.IccExtend hT₀ (curveOf η)).continuous).continuousOn
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  let Φ : C(Icc 0 T₀, ℝ) → C(Icc 0 T₀, ℝ) := fun η ↦
    ⟨fun s ↦ Real.exp (-κ * s.1) * ∫ τ in (0 : ℝ)..s.1, v τ (Set.IccExtend hT₀ (curveOf η) τ),
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul <|
        (continuousOn_primitive_Icc (hv_eta η)).domRestrict⟩
  have hΦ : ∀ (η : C(Icc 0 T₀, ℝ)) (s : Icc 0 T₀),
      Φ η s = Real.exp (-κ * s.1) * ∫ τ in (0 : ℝ)..s.1, v τ (Set.IccExtend hT₀ (curveOf η) τ) :=
    fun _ _ ↦ rfl
  have hcon : ContractingWith (1 / 2) Φ := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun η₁ η₂ ↦ ?_⟩
    refine (ContinuousMap.dist_le (by positivity)).mpr fun s ↦ ?_
    have hs : s.1 ∈ Icc 0 T₀ := s.2
    have hi₁ : IntervalIntegrable (fun τ ↦ v τ (Set.IccExtend hT₀ (curveOf η₁) τ)) volume 0 s.1 :=
      ((hv_eta η₁).mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    have hi₂ : IntervalIntegrable (fun τ ↦ v τ (Set.IccExtend hT₀ (curveOf η₂) τ)) volume 0 s.1 :=
      ((hv_eta η₂).mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    have hexp_int : ∫ τ in (0 : ℝ)..s.1, Real.exp (κ * τ) = (Real.exp (κ * s.1) - 1) / κ := by
      have hd : ∀ τ ∈ uIcc 0 s.1,
          HasDerivAt (fun r ↦ Real.exp (κ * r) / κ) (Real.exp (κ * τ)) τ := fun τ _ ↦ by
        simpa [mul_comm κ, mul_div_cancel_right₀ _ hκ.ne'] using
          (((hasDerivAt_id τ).const_mul κ).exp).div_const κ
      simpa [sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)) 0 s.1)
    have hint_exp : IntervalIntegrable (fun τ ↦ L * dist η₁ η₂ * Real.exp (κ * τ)) volume 0 s.1 :=
      Continuous.intervalIntegrable
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
          (L * dist η₁ η₂)) 0 s.1
    have hdiff_le : |∫ τ in (0 : ℝ)..s.1,
        (v τ (Set.IccExtend hT₀ (curveOf η₁) τ) - v τ (Set.IccExtend hT₀ (curveOf η₂) τ))| ≤
        L * dist η₁ η₂ * ((Real.exp (κ * s.1) - 1) / κ) := by
      rw [← Real.norm_eq_abs, ← hexp_int, ← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans
        (intervalIntegral.integral_mono_on hs.1 (hi₁.sub hi₂).norm hint_exp fun τ hτ ↦ ?_)
      have hτT : τ ∈ Icc 0 T₀ := ⟨hτ.1, hτ.2.trans hs.2⟩
      rw [Real.norm_eq_abs]
      calc |v τ (Set.IccExtend hT₀ (curveOf η₁) τ) - v τ (Set.IccExtend hT₀ (curveOf η₂) τ)|
          ≤ L * |Set.IccExtend hT₀ (curveOf η₁) τ - Set.IccExtend hT₀ (curveOf η₂) τ| :=
            hv_lip τ hτT _ _
        _ = L * (Real.exp (κ * τ) * dist (η₁ ⟨τ, hτT⟩) (η₂ ⟨τ, hτT⟩)) := by
            rw [Set.IccExtend_of_mem _ _ hτT, Set.IccExtend_of_mem _ _ hτT,
              hcurveOf η₁ ⟨τ, hτT⟩, hcurveOf η₂ ⟨τ, hτT⟩]
            rw [show ξ + Real.exp (κ * τ) * η₁ ⟨τ, hτT⟩ -
              (ξ + Real.exp (κ * τ) * η₂ ⟨τ, hτT⟩) =
              Real.exp (κ * τ) * (η₁ ⟨τ, hτT⟩ - η₂ ⟨τ, hτT⟩) by ring,
              abs_mul, abs_of_pos (Real.exp_pos _), ← Real.dist_eq]
        _ ≤ L * (Real.exp (κ * τ) * dist η₁ η₂) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (Real.exp_pos _).le)
              hL0
        _ = L * dist η₁ η₂ * Real.exp (κ * τ) := by ring
    rw [Real.dist_eq, hΦ η₁ s, hΦ η₂ s, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _),
      ← intervalIntegral.integral_sub hi₁ hi₂]
    have hprod_le : Real.exp (-κ * s.1) * ((Real.exp (κ * s.1) - 1) / κ) ≤ 1 / κ := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hκ.le
      rw [mul_sub, ← Real.exp_add, show -κ * s.1 + κ * s.1 = 0 by ring, Real.exp_zero, mul_one]
      linarith [Real.exp_pos (-κ * s.1)]
    calc Real.exp (-κ * s.1) * |∫ τ in (0 : ℝ)..s.1,
          (v τ (Set.IccExtend hT₀ (curveOf η₁) τ) - v τ (Set.IccExtend hT₀ (curveOf η₂) τ))|
        ≤ Real.exp (-κ * s.1) * (L * dist η₁ η₂ * ((Real.exp (κ * s.1) - 1) / κ)) :=
          mul_le_mul_of_nonneg_left hdiff_le (Real.exp_pos _).le
      _ = L * dist η₁ η₂ * (Real.exp (-κ * s.1) * ((Real.exp (κ * s.1) - 1) / κ)) := by ring
      _ ≤ L * dist η₁ η₂ * (1 / κ) :=
          mul_le_mul_of_nonneg_left hprod_le (mul_nonneg hL0 dist_nonneg)
      _ = (L / κ) * dist η₁ η₂ := by ring
      _ ≤ ↑(1 / 2 : ℝ≥0) * dist η₁ η₂ := by
          refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
          push_cast
          rw [div_le_div_iff₀ hκ two_pos]
          dsimp only [κ]; linarith
  let η₀ := hcon.fixedPoint Φ
  have hfix : Φ η₀ = η₀ := hcon.fixedPoint_isFixedPt
  refine ⟨curveOf η₀, fun s ↦ ?_⟩
  have hs := congr_arg (fun f : C(Icc 0 T₀, ℝ) ↦ f s) hfix
  rw [hΦ η₀ s] at hs
  rw [hcurveOf η₀ s, ← hs, ← mul_assoc, ← Real.exp_add, show κ * s.1 + -κ * s.1 = 0 by ring,
    Real.exp_zero, one_mul]

/-- Duhamel integral equation for `charFlow` on `[0, T₀]`. -/
theorem charFlow_eq_add_integral {T₀ L : ℝ} (hT₀ : 0 ≤ T₀) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T₀ ×ˢ univ))
    (hv_lip : ∀ t ∈ Icc 0 T₀, ∀ x y : ℝ, |v t x - v t y| ≤ L * |x - y|)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) (ξ : ℝ) :
    charFlow T₀ v t ξ = ξ + ∫ τ in (0 : ℝ)..t, v τ (charFlow T₀ v τ ξ) := by
  classical
  have hex := exists_isCharCurve hT₀ hv_cont hv_lip ξ
  have heq : ∀ s, charFlow T₀ v s ξ = Set.IccExtend hT₀ hex.choose s := fun s ↦ by
    rw [charFlow]
    split_ifs
    rfl
  have hsp := hex.choose_spec ⟨t, ht⟩
  rw [heq t, Set.IccExtend_of_mem _ _ ht, hsp]
  congr 1
  exact intervalIntegral.integral_congr fun τ _ ↦ by rw [heq τ]

private lemma hasDerivWithinAt_of_integral_Icc {T₀ : ℝ} {γ g : ℝ → ℝ} {ξ : ℝ}
    (hg_cont : ContinuousOn g (Icc 0 T₀))
    (hγ : ∀ s ∈ Icc 0 T₀, γ s = ξ + ∫ τ in (0 : ℝ)..s, g τ)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    HasDerivWithinAt γ (g t) (Icc 0 T₀) t := by
  have _ : Fact (t ∈ Icc 0 T₀) := ⟨ht⟩
  have hg_int : IntervalIntegrable g volume 0 t :=
    (hg_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hd : HasDerivWithinAt (fun τ ↦ ∫ r in (0 : ℝ)..τ, g r) (g t) (Icc 0 T₀) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hg_int
      (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hg_cont.continuousWithinAt ht)
  exact (hd.const_add ξ).congr hγ (hγ t ht)

/-- Right-within-interval ODE derivative of `τ ↦ charFlow T₀ v τ ξ` on `[0, T₀]`. -/
theorem charFlow_hasDerivWithinAt {T₀ L : ℝ} (hT₀ : 0 ≤ T₀) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T₀ ×ˢ univ))
    (hv_lip : ∀ t ∈ Icc 0 T₀, ∀ x y : ℝ, |v t x - v t y| ≤ L * |x - y|)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) (ξ : ℝ) :
    HasDerivWithinAt (fun τ ↦ charFlow T₀ v τ ξ) (v t (charFlow T₀ v t ξ)) (Icc 0 T₀) t := by
  have hvc : ContinuousOn (fun τ ↦ v τ (charFlow T₀ v τ ξ)) (Icc 0 T₀) :=
    hv_cont.comp (continuous_id.prodMk (charFlow_continuous T₀ v ξ)).continuousOn
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  exact hasDerivWithinAt_of_integral_Icc hvc
    (fun _ hs ↦ charFlow_eq_add_integral hT₀ hv_cont hv_lip hs ξ) ht

private lemma hasDerivWithinAt_Ici_of_Icc {a b τ f' : ℝ} {f : ℝ → ℝ} (hτ : τ ∈ Ico a b)
    (hd : HasDerivWithinAt f f' (Icc a b) τ) :
    HasDerivWithinAt f f' (Ici τ) τ :=
  hd.mono_of_mem_nhdsWithin <| mem_nhdsWithin.mpr
    ⟨Iio b, isOpen_Iio, hτ.2, fun _ hr ↦ ⟨hτ.1.trans hr.2, hr.1.le⟩⟩

private lemma lipschitzOnWith_univ_of_abs_le {L : ℝ≥0} {g : ℝ → ℝ}
    (hg : ∀ x y : ℝ, |g x - g y| ≤ (L : ℝ) * |x - y|) :
    LipschitzOnWith L g univ :=
  lipschitzOnWith_iff_dist_le_mul.mpr fun x _ y _ ↦ by
    simpa only [Real.dist_eq] using hg x y

/-- Uniqueness of continuous integral trajectories on `[0, T₀]` for `∂_t X = v(t, X)`. -/
theorem charFlow_unique_on_Icc {T₀ L : ℝ} (hT₀ : 0 ≤ T₀) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T₀ ×ˢ univ))
    (hv_lip : ∀ t ∈ Icc 0 T₀, ∀ x y : ℝ, |v t x - v t y| ≤ L * |x - y|)
    {γ : ℝ → ℝ} {ξ : ℝ} (hγ_cont : ContinuousOn γ (Icc 0 T₀))
    (hγ_eq : ∀ s ∈ Icc 0 T₀, γ s = ξ + ∫ τ in (0 : ℝ)..s, v τ (γ τ)) :
    ∀ t ∈ Icc 0 T₀, γ t = charFlow T₀ v t ξ := by
  have hL0 : 0 ≤ L := by
    simpa using (abs_nonneg (v 0 0 - v 0 1)).trans (hv_lip 0 (left_mem_Icc.mpr hT₀) 0 1)
  let K : ℝ≥0 := ⟨L, hL0⟩
  have hvc_γ : ContinuousOn (fun τ ↦ v τ (γ τ)) (Icc 0 T₀) :=
    hv_cont.comp (continuousOn_id.prodMk hγ_cont) fun _ hτ ↦ ⟨hτ, mem_univ _⟩
  have hγ_deriv : ∀ τ ∈ Ico 0 T₀, HasDerivWithinAt γ (v τ (γ τ)) (Ici τ) τ := fun τ hτ ↦
    hasDerivWithinAt_Ici_of_Icc hτ
      (hasDerivWithinAt_of_integral_Icc hvc_γ hγ_eq ⟨hτ.1, hτ.2.le⟩)
  have hX_deriv : ∀ τ ∈ Ico 0 T₀,
      HasDerivWithinAt (fun s ↦ charFlow T₀ v s ξ) (v τ (charFlow T₀ v τ ξ)) (Ici τ) τ :=
    fun τ hτ ↦ hasDerivWithinAt_Ici_of_Icc hτ
      (charFlow_hasDerivWithinAt hT₀ hv_cont hv_lip ⟨hτ.1, hτ.2.le⟩ ξ)
  have h0 : dist (γ 0) (charFlow T₀ v 0 ξ) ≤ 0 := by
    rw [hγ_eq 0 (left_mem_Icc.mpr hT₀), intervalIntegral.integral_same, add_zero, charFlow_zero,
      dist_self]
  intro t ht
  have hbd := dist_le_of_trajectories_ODE_of_mem (s := fun _ ↦ univ) (K := K)
    (fun τ hτ ↦ lipschitzOnWith_univ_of_abs_le (L := K) (hv_lip τ ⟨hτ.1, hτ.2.le⟩))
    hγ_cont hγ_deriv (fun _ _ ↦ mem_univ _)
    (charFlow_continuousOn T₀ v ξ) hX_deriv (fun _ _ ↦ mem_univ _) h0 t ht
  simpa using hbd

/-- Uniform drift bound `|charFlow T₀ v t ξ - ξ| ≤ B * t` for bounded velocity `|v| ≤ B`. -/
theorem charFlow_abs_sub_le {T₀ L B : ℝ} (hT₀ : 0 ≤ T₀) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T₀ ×ˢ univ))
    (hv_lip : ∀ t ∈ Icc 0 T₀, ∀ x y : ℝ, |v t x - v t y| ≤ L * |x - y|)
    (hv_bdd : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, |v t x| ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) (ξ : ℝ) :
    |charFlow T₀ v t ξ - ξ| ≤ B * t := by
  rw [charFlow_eq_add_integral hT₀ hv_cont hv_lip ht ξ, add_sub_cancel_left, ← Real.norm_eq_abs]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (f := fun τ ↦ v τ (charFlow T₀ v τ ξ)) (C := B) fun τ hτ ↦ by
      rw [uIoc_of_le ht.1] at hτ
      rw [Real.norm_eq_abs]
      exact hv_bdd τ ⟨hτ.1.le, hτ.2.trans ht.2⟩ _
  simpa [sub_zero, abs_of_nonneg ht.1] using hbd

/-- Upper Gronwall spatial Lipschitz estimate `|X(t, ξ₁) - X(t, ξ₂)| ≤ exp (L * t) * |ξ₁ - ξ₂|`. -/
theorem charFlow_abs_sub_charFlow_le {T₀ L : ℝ} (hT₀ : 0 ≤ T₀) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T₀ ×ˢ univ))
    (hv_lip : ∀ t ∈ Icc 0 T₀, ∀ x y : ℝ, |v t x - v t y| ≤ L * |x - y|)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) (ξ₁ ξ₂ : ℝ) :
    |charFlow T₀ v t ξ₁ - charFlow T₀ v t ξ₂| ≤ Real.exp (L * t) * |ξ₁ - ξ₂| := by
  have hL0 : 0 ≤ L := by
    simpa using (abs_nonneg (v 0 0 - v 0 1)).trans (hv_lip 0 (left_mem_Icc.mpr hT₀) 0 1)
  let K : ℝ≥0 := ⟨L, hL0⟩
  have hbd := dist_le_of_trajectories_ODE_of_mem (a := 0) (b := T₀) (s := fun _ ↦ univ)
    (K := K) (δ := |ξ₁ - ξ₂|)
    (fun τ hτ ↦ lipschitzOnWith_univ_of_abs_le (L := K) (hv_lip τ ⟨hτ.1, hτ.2.le⟩))
    (charFlow_continuousOn T₀ v ξ₁)
    (fun τ hτ ↦ hasDerivWithinAt_Ici_of_Icc hτ
      (charFlow_hasDerivWithinAt hT₀ hv_cont hv_lip ⟨hτ.1, hτ.2.le⟩ ξ₁))
    (fun _ _ ↦ mem_univ _)
    (charFlow_continuousOn T₀ v ξ₂)
    (fun τ hτ ↦ hasDerivWithinAt_Ici_of_Icc hτ
      (charFlow_hasDerivWithinAt hT₀ hv_cont hv_lip ⟨hτ.1, hτ.2.le⟩ ξ₂))
    (fun _ _ ↦ mem_univ _)
    (by simp [Real.dist_eq]) t ht
  rw [Real.dist_eq, sub_zero] at hbd
  exact hbd.trans_eq (mul_comm _ _)

/-- Continuity of the spatial map `ξ ↦ charFlow T₀ v t ξ` for each `t ∈ [0, T₀]`. -/
theorem charFlow_continuous_space {T₀ L : ℝ} (hT₀ : 0 ≤ T₀) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T₀ ×ˢ univ))
    (hv_lip : ∀ t ∈ Icc 0 T₀, ∀ x y : ℝ, |v t x - v t y| ≤ L * |x - y|)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    Continuous (charFlow T₀ v t) := by
  let K : ℝ≥0 := ⟨Real.exp (L * t), (Real.exp_pos _).le⟩
  have hK : LipschitzWith K (charFlow T₀ v t) :=
    lipschitzWith_iff_dist_le_mul.mpr fun ξ₁ ξ₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      exact charFlow_abs_sub_charFlow_le hT₀ hv_cont hv_lip ht ξ₁ ξ₂
  exact hK.continuous

/-- Lower Gronwall spatial stability bound `exp (-L * t) * |ξ₁ - ξ₂| ≤ |X(t, ξ₁) - X(t, ξ₂)|`. -/
theorem charFlow_exp_neg_mul_le_abs_sub {T₀ L : ℝ} (hT₀ : 0 ≤ T₀) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T₀ ×ˢ univ))
    (hv_lip : ∀ t ∈ Icc 0 T₀, ∀ x y : ℝ, |v t x - v t y| ≤ L * |x - y|)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) (ξ₁ ξ₂ : ℝ) :
    Real.exp (-L * t) * |ξ₁ - ξ₂| ≤ |charFlow T₀ v t ξ₁ - charFlow T₀ v t ξ₂| := by
  have hL0 : 0 ≤ L := by
    simpa using (abs_nonneg (v 0 0 - v 0 1)).trans (hv_lip 0 (left_mem_Icc.mpr hT₀) 0 1)
  let K : ℝ≥0 := ⟨L, hL0⟩
  let w : ℝ → ℝ → ℝ := fun s x ↦ -v (t - s) x
  let fb : ℝ → ℝ := fun s ↦ charFlow T₀ v (t - s) ξ₁
  let gb : ℝ → ℝ := fun s ↦ charFlow T₀ v (t - s) ξ₂
  have hmap : MapsTo (fun s ↦ t - s) (Icc 0 t) (Icc 0 T₀) :=
    fun s hs ↦ ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans ht.2⟩
  have hback_deriv : ∀ ξ : ℝ, ∀ s ∈ Ico 0 t,
      HasDerivWithinAt (fun r ↦ charFlow T₀ v (t - r) ξ)
        (w s (charFlow T₀ v (t - s) ξ)) (Ici s) s := fun ξ s hs ↦ by
    have hts : t - s ∈ Icc 0 T₀ := hmap ⟨hs.1, hs.2.le⟩
    have hd_out := charFlow_hasDerivWithinAt hT₀ hv_cont hv_lip hts ξ
    have hd_in : HasDerivWithinAt (fun r ↦ t - r) (-1) (Icc 0 t) s :=
      ((hasDerivWithinAt_const s (Icc 0 t) t).sub (hasDerivWithinAt_id s (Icc 0 t))).congr_deriv
        (by ring)
    exact hasDerivWithinAt_Ici_of_Icc hs
      ((hd_out.comp s hd_in hmap).congr_deriv (by simp [w]))
  have hbd := dist_le_of_trajectories_ODE_of_mem (a := 0) (b := t) (s := fun _ ↦ univ)
    (K := K) (v := w) (f := fb) (g := gb)
    (δ := |charFlow T₀ v t ξ₁ - charFlow T₀ v t ξ₂|)
    (fun s hs ↦ lipschitzOnWith_univ_of_abs_le (L := K) fun x y ↦ by
      have hv := hv_lip (t - s) (hmap ⟨hs.1, hs.2.le⟩) x y
      rwa [show w s x - w s y = -(v (t - s) x - v (t - s) y) from by dsimp only [w]; ring,
        abs_neg])
    ((charFlow_continuous T₀ v ξ₁).comp (continuous_const.sub continuous_id)).continuousOn
    (hback_deriv ξ₁) (fun _ _ ↦ mem_univ _)
    ((charFlow_continuous T₀ v ξ₂).comp (continuous_const.sub continuous_id)).continuousOn
    (hback_deriv ξ₂) (fun _ _ ↦ mem_univ _)
    (by simp [fb, gb, Real.dist_eq]) t ⟨ht.1, le_rfl⟩
  simp only [fb, gb, sub_self, charFlow_zero, Real.dist_eq, sub_zero] at hbd
  calc Real.exp (-L * t) * |ξ₁ - ξ₂|
      ≤ Real.exp (-L * t) * (|charFlow T₀ v t ξ₁ - charFlow T₀ v t ξ₂| * Real.exp (L * t)) :=
        mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
    _ = |charFlow T₀ v t ξ₁ - charFlow T₀ v t ξ₂| * (Real.exp (-L * t) * Real.exp (L * t)) := by
        ring
    _ = |charFlow T₀ v t ξ₁ - charFlow T₀ v t ξ₂| := by
        rw [← Real.exp_add, show -L * t + L * t = 0 by ring, Real.exp_zero, mul_one]

/-- Strict spatial monotonicity of `ξ ↦ charFlow T₀ v t ξ` for each `t ∈ [0, T₀]`. -/
theorem charFlow_strictMono {T₀ L : ℝ} (hT₀ : 0 ≤ T₀) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T₀ ×ˢ univ))
    (hv_lip : ∀ t ∈ Icc 0 T₀, ∀ x y : ℝ, |v t x - v t y| ≤ L * |x - y|)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    StrictMono (charFlow T₀ v t) := by
  intro ξ₁ ξ₂ hlt
  let d : ℝ → ℝ := fun τ ↦ charFlow T₀ v τ ξ₂ - charFlow T₀ v τ ξ₁
  have hd_cont : ContinuousOn d (Icc 0 t) :=
    ((charFlow_continuous T₀ v ξ₂).sub (charFlow_continuous T₀ v ξ₁)).continuousOn
  have hd0 : 0 < d 0 := by simp [d, hlt]
  have hd_ne : ∀ τ ∈ Icc 0 t, d τ ≠ 0 := fun τ hτ h0 ↦ by
    have hlo := charFlow_exp_neg_mul_le_abs_sub hT₀ hv_cont hv_lip ⟨hτ.1, hτ.2.trans ht.2⟩ ξ₂ ξ₁
    have hpos : 0 < Real.exp (-L * τ) * |ξ₂ - ξ₁| :=
      mul_pos (Real.exp_pos _) (abs_pos.mpr (sub_ne_zero.mpr hlt.ne'))
    rw [show charFlow T₀ v τ ξ₂ - charFlow T₀ v τ ξ₁ = d τ from rfl, h0, abs_zero] at hlo
    exact not_le_of_gt hpos hlo
  by_contra hnot
  have hdt_lt : d t < 0 :=
    lt_of_le_of_ne (sub_nonpos.mpr (not_lt.mp hnot)) (hd_ne t ⟨ht.1, le_rfl⟩)
  obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc' ht.1 hd_cont ⟨hdt_lt.le, hd0.le⟩
  exact hd_ne τ hτ hτ0

/-- Global spatial bijectivity of `charFlow T₀ v t : ℝ → ℝ` for bounded Lipschitz velocity. -/
theorem charFlow_bijective {T₀ L B : ℝ} (hT₀ : 0 ≤ T₀) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T₀ ×ˢ univ))
    (hv_lip : ∀ t ∈ Icc 0 T₀, ∀ x y : ℝ, |v t x - v t y| ≤ L * |x - y|)
    (hv_bdd : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, |v t x| ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    Function.Bijective (charFlow T₀ v t) := by
  refine ⟨(charFlow_strictMono hT₀ hv_cont hv_lip ht).injective, fun c ↦ ?_⟩
  refine mem_range_of_exists_le_of_exists_ge (charFlow_continuous_space hT₀ hv_cont hv_lip ht)
    ⟨c - B * t, ?_⟩ ⟨c + B * t, ?_⟩
  · linarith [(abs_le.mp (charFlow_abs_sub_le hT₀ hv_cont hv_lip hv_bdd ht (c - B * t))).2]
  · linarith [(abs_le.mp (charFlow_abs_sub_le hT₀ hv_cont hv_lip hv_bdd ht (c + B * t))).1]

/-- Inverse characteristic map `(charFlow T₀ v t)⁻¹ : ℝ → ℝ` (defined via `Function.surjInv` when
`charFlow T₀ v t` is surjective, and the identity otherwise). -/
def charFlowInv (T₀ : ℝ) (v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := by
  classical
  exact if h : Function.Surjective (charFlow T₀ v t) then Function.surjInv h x else x

/-- Evaluation of `charFlowInv` at `t = 0`. -/
@[simp] theorem charFlowInv_zero (T₀ : ℝ) (v : ℝ → ℝ → ℝ) (x : ℝ) :
    charFlowInv T₀ v 0 x = x := by
  classical
  have hsurj : Function.Surjective (charFlow T₀ v 0) := fun y ↦ ⟨y, charFlow_zero T₀ v y⟩
  rw [charFlowInv]
  split_ifs
  have he := Function.surjInv_eq hsurj x
  rwa [charFlow_zero] at he

/-- Right-inverse identity `charFlow T₀ v t (charFlowInv T₀ v t x) = x`. -/
theorem charFlow_charFlowInv {T₀ L B : ℝ} (hT₀ : 0 ≤ T₀) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T₀ ×ˢ univ))
    (hv_lip : ∀ t ∈ Icc 0 T₀, ∀ x y : ℝ, |v t x - v t y| ≤ L * |x - y|)
    (hv_bdd : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, |v t x| ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) (x : ℝ) :
    charFlow T₀ v t (charFlowInv T₀ v t x) = x := by
  classical
  have hsurj := (charFlow_bijective hT₀ hv_cont hv_lip hv_bdd ht).2
  rw [charFlowInv]
  split_ifs
  exact Function.surjInv_eq hsurj x

/-- Left-inverse identity `charFlowInv T₀ v t (charFlow T₀ v t ξ) = ξ`. -/
theorem charFlowInv_charFlow {T₀ L B : ℝ} (hT₀ : 0 ≤ T₀) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T₀ ×ˢ univ))
    (hv_lip : ∀ t ∈ Icc 0 T₀, ∀ x y : ℝ, |v t x - v t y| ≤ L * |x - y|)
    (hv_bdd : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, |v t x| ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) (ξ : ℝ) :
    charFlowInv T₀ v t (charFlow T₀ v t ξ) = ξ :=
  (charFlow_bijective hT₀ hv_cont hv_lip hv_bdd ht).1
    (charFlow_charFlowInv hT₀ hv_cont hv_lip hv_bdd ht (charFlow T₀ v t ξ))

/-- Strict spatial monotonicity of `charFlowInv T₀ v t`. -/
theorem charFlowInv_strictMono {T₀ L B : ℝ} (hT₀ : 0 ≤ T₀) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T₀ ×ˢ univ))
    (hv_lip : ∀ t ∈ Icc 0 T₀, ∀ x y : ℝ, |v t x - v t y| ≤ L * |x - y|)
    (hv_bdd : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, |v t x| ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    StrictMono (charFlowInv T₀ v t) := fun x₁ x₂ hlt ↦ by
  by_contra hnot
  have hle := (charFlow_strictMono hT₀ hv_cont hv_lip ht).monotone (not_lt.mp hnot)
  rw [charFlow_charFlowInv hT₀ hv_cont hv_lip hv_bdd ht,
    charFlow_charFlowInv hT₀ hv_cont hv_lip hv_bdd ht] at hle
  exact not_lt_of_ge hle hlt

/-- Spatial Lipschitz bound `|charFlowInv T₀ v t x₁ - charFlowInv T₀ v t x₂| ≤ exp (L * t) *
|x₁ - x₂|`. -/
theorem charFlowInv_abs_sub_charFlowInv_le {T₀ L B : ℝ} (hT₀ : 0 ≤ T₀) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T₀ ×ˢ univ))
    (hv_lip : ∀ t ∈ Icc 0 T₀, ∀ x y : ℝ, |v t x - v t y| ≤ L * |x - y|)
    (hv_bdd : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, |v t x| ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) (x₁ x₂ : ℝ) :
    |charFlowInv T₀ v t x₁ - charFlowInv T₀ v t x₂| ≤ Real.exp (L * t) * |x₁ - x₂| := by
  have hlo := charFlow_exp_neg_mul_le_abs_sub hT₀ hv_cont hv_lip ht
    (charFlowInv T₀ v t x₁) (charFlowInv T₀ v t x₂)
  rw [charFlow_charFlowInv hT₀ hv_cont hv_lip hv_bdd ht,
    charFlow_charFlowInv hT₀ hv_cont hv_lip hv_bdd ht] at hlo
  calc |charFlowInv T₀ v t x₁ - charFlowInv T₀ v t x₂|
      = Real.exp (L * t) *
          (Real.exp (-L * t) * |charFlowInv T₀ v t x₁ - charFlowInv T₀ v t x₂|) := by
        rw [← mul_assoc, ← Real.exp_add, show L * t + -L * t = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp (L * t) * |x₁ - x₂| := mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le

/-- Continuity of `x ↦ charFlowInv T₀ v t x`. -/
theorem charFlowInv_continuous {T₀ L B : ℝ} (hT₀ : 0 ≤ T₀) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T₀ ×ˢ univ))
    (hv_lip : ∀ t ∈ Icc 0 T₀, ∀ x y : ℝ, |v t x - v t y| ≤ L * |x - y|)
    (hv_bdd : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, |v t x| ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    Continuous (charFlowInv T₀ v t) := by
  let K : ℝ≥0 := ⟨Real.exp (L * t), (Real.exp_pos _).le⟩
  have hK : LipschitzWith K (charFlowInv T₀ v t) :=
    lipschitzWith_iff_dist_le_mul.mpr fun x₁ x₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      exact charFlowInv_abs_sub_charFlowInv_le hT₀ hv_cont hv_lip hv_bdd ht x₁ x₂
  exact hK.continuous

/-- Uniform drift bound `|charFlowInv T₀ v t x - x| ≤ B * t` for the inverse characteristic map. -/
theorem charFlowInv_abs_sub_le {T₀ L B : ℝ} (hT₀ : 0 ≤ T₀) {v : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T₀ ×ˢ univ))
    (hv_lip : ∀ t ∈ Icc 0 T₀, ∀ x y : ℝ, |v t x - v t y| ≤ L * |x - y|)
    (hv_bdd : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, |v t x| ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) (x : ℝ) :
    |charFlowInv T₀ v t x - x| ≤ B * t := by
  have h := charFlow_abs_sub_le hT₀ hv_cont hv_lip hv_bdd ht (charFlowInv T₀ v t x)
  rwa [charFlow_charFlowInv hT₀ hv_cont hv_lip hv_bdd ht, abs_sub_comm] at h

end CharacteristicFlow

section LagrangianTransport

/-- Two-variable chain rule along a trajectory `γ` on `[0, T₀]` for a function `g(t, x)` with
continuous spatial derivative `gx`. -/
theorem lagrangianChainRule_Icc {T₀ : ℝ} {g gx gt : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {t₀ γ' : ℝ}
    (hgx_cont : ContinuousOn (Function.uncurry gx) (Icc 0 T₀ ×ˢ univ))
    (hg_x : ∀ τ ∈ Icc 0 T₀, ∀ x : ℝ, HasDerivAt (g τ) (gx τ x) x)
    (hg_t : ∀ x : ℝ, ∀ t ∈ Icc 0 T₀, HasDerivWithinAt (fun τ ↦ g τ x) (gt t x) (Icc 0 T₀) t)
    (ht₀ : t₀ ∈ Icc 0 T₀)
    (hγ : HasDerivWithinAt γ γ' (Icc 0 T₀) t₀) :
    HasDerivWithinAt (fun τ ↦ g τ (γ τ)) (gt t₀ (γ t₀) + gx t₀ (γ t₀) * γ') (Icc 0 T₀) t₀ := by
  let R : ℝ → ℝ := fun τ ↦ g τ (γ τ) - g τ (γ t₀) - gx t₀ (γ t₀) * (γ τ - γ t₀)
  have hR : HasDerivWithinAt R 0 (Icc 0 T₀) t₀ := by
    rw [hasDerivWithinAt_iff_isLittleO]
    simp only [R, sub_self, mul_zero, smul_zero, sub_zero]
    rw [isLittleO_iff]
    intro c hc
    let K : ℝ := |γ'| + 1
    have hK : 0 < K := by positivity
    have hK_ne : K ≠ 0 := hK.ne'
    have hgx_at : ContinuousWithinAt (Function.uncurry gx) (Icc 0 T₀ ×ˢ univ) (t₀, γ t₀) :=
      hgx_cont.continuousWithinAt ⟨ht₀, mem_univ _⟩
    obtain ⟨δ, hδ, hgx_δ⟩ := Metric.continuousWithinAt_iff.mp hgx_at (c / K) (by positivity)
    have hγ_lip : ∀ᶠ τ in 𝓝[Icc 0 T₀] t₀, |γ τ - γ t₀| ≤ K * |τ - t₀| := by
      have ho := isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp hγ) one_pos
      refine ho.mono fun τ hτ ↦ ?_
      simp only [smul_eq_mul, Real.norm_eq_abs, one_mul] at hτ
      calc |γ τ - γ t₀|
          = |(γ τ - γ t₀ - (τ - t₀) * γ') + (τ - t₀) * γ'| := by ring_nf
        _ ≤ |γ τ - γ t₀ - (τ - t₀) * γ'| + |(τ - t₀) * γ'| := abs_add_le _ _
        _ ≤ |τ - t₀| + |τ - t₀| * |γ'| := by rw [abs_mul]; linarith
        _ = K * |τ - t₀| := by dsimp only [K]; ring
    have hγ_near : ∀ᶠ τ in 𝓝[Icc 0 T₀] t₀, |γ τ - γ t₀| < δ := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hγ.continuousWithinAt.tendsto δ hδ
    have ht_near : ∀ᶠ τ in 𝓝[Icc 0 T₀] t₀, |τ - t₀| < δ :=
      nhdsWithin_le_nhds (by simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds t₀ hδ)
    filter_upwards [self_mem_nhdsWithin, ht_near, hγ_near, hγ_lip] with τ hτ htδ hγδ hlip
    let hfun : ℝ → ℝ := fun y ↦ g τ y - gx t₀ (γ t₀) * y
    have hmvt := (convex_uIcc (γ t₀) (γ τ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := hfun) (f' := fun y ↦ gx τ y - gx t₀ (γ t₀))
      (fun y _ ↦ ((hg_x τ hτ y).sub ((hasDerivAt_id y).const_mul (gx t₀ (γ t₀)))).congr_deriv
        (by ring) |>.hasDerivWithinAt)
      (fun y hy ↦ by
        have hyδ : |y - γ t₀| < δ := by
          rcases le_total (γ t₀) (γ τ) with hle | hle
          · rw [uIcc_of_le hle] at hy
            rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
            rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hγδ
            linarith [hy.2]
          · rw [uIcc_of_ge hle] at hy
            rw [abs_of_nonpos (sub_nonpos.mpr hy.2)]
            rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hγδ
            linarith [hy.1]
        have hd_pair : dist (τ, y) (t₀, γ t₀) < δ := by
          rw [Prod.dist_eq]; exact max_lt htδ hyδ
        have hδ' := hgx_δ ⟨hτ, mem_univ y⟩ hd_pair
        simpa only [Function.uncurry_apply_pair, Real.dist_eq, Real.norm_eq_abs] using hδ'.le)
      left_mem_uIcc right_mem_uIcc
    have heq : ‖hfun (γ τ) - hfun (γ t₀)‖ =
        |g τ (γ τ) - g τ (γ t₀) - gx t₀ (γ t₀) * (γ τ - γ t₀)| := by
      dsimp only [hfun]; rw [Real.norm_eq_abs]; congr 1; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← heq]
    calc ‖hfun (γ τ) - hfun (γ t₀)‖
        ≤ (c / K) * ‖γ τ - γ t₀‖ := hmvt
      _ = (c / K) * |γ τ - γ t₀| := by rw [Real.norm_eq_abs]
      _ ≤ (c / K) * (K * |τ - t₀|) := mul_le_mul_of_nonneg_left hlip (by positivity)
      _ = c * |τ - t₀| := by rw [← mul_assoc, div_mul_cancel₀ c hK_ne]
  have hmain : HasDerivWithinAt
      (fun τ ↦ g τ (γ t₀) + (gx t₀ (γ t₀) * (γ τ - γ t₀) + R τ))
      (gt t₀ (γ t₀) + gx t₀ (γ t₀) * γ') (Icc 0 T₀) t₀ := by
    refine ((hg_t (γ t₀) t₀ ht₀).add
      (((hγ.sub_const (γ t₀)).const_mul (gx t₀ (γ t₀))).add hR)).congr_deriv ?_
    ring
  exact hmain.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by dsimp only [R]; ring)
    (by dsimp only [R]; ring)

private lemma integral_sub_of_hasDerivWithinAt_Icc {T₀ : ℝ} {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T₀)) (hf' : ContinuousOn f' (Icc 0 T₀))
    (hd : ∀ τ ∈ Icc 0 T₀, HasDerivWithinAt f (f' τ) (Icc 0 T₀) τ)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    f t - f 0 = ∫ τ in (0 : ℝ)..t, f' τ := by
  have hf_sub : ContinuousOn f (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]; exact hf.mono (Icc_subset_Icc_right ht.2)
  have hf'_int : IntervalIntegrable f' volume 0 t :=
    (hf'.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right hf_sub (fun τ hτ ↦ ?_) hf'_int).symm
  rw [min_eq_left ht.1, max_eq_right ht.1] at hτ
  exact ((hd τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩).hasDerivAt
    (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))).hasDerivWithinAt

private lemma exists_vel_bounds_of_comp {T₀ Mu Mux : ℝ} (hT₀ : 0 ≤ T₀) {u ux : ℝ → ℝ → ℝ}
    {ψ ψ' : ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T₀ ×ˢ univ))
    (hu_bdd : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, |u t x| ≤ Mu)
    (hux_bdd : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, |ux t x| ≤ Mux)
    (hu_x : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, HasDerivAt (u t) (ux t x) x)
    (hψ : ∀ y : ℝ, HasDerivAt ψ (ψ' y) y) (hψ'_cont : Continuous ψ') :
    ContinuousOn (Function.uncurry fun t x ↦ ψ (u t x)) (Icc 0 T₀ ×ˢ univ) ∧
      ∃ L B : ℝ,
        (∀ t ∈ Icc 0 T₀, ∀ x y : ℝ, |ψ (u t x) - ψ (u t y)| ≤ L * |x - y|) ∧
          (∀ t ∈ Icc 0 T₀, ∀ x : ℝ, |ψ (u t x)| ≤ B) := by
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun y ↦ (hψ y).continuousAt
  refine ⟨hψ_cont.comp_continuousOn hu_cont, ?_⟩
  obtain ⟨Mψ', hMψ'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-Mu) Mu) hψ'_cont.continuousOn
  obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-Mu) Mu) hψ_cont.continuousOn
  have hMux0 : 0 ≤ Mux := (abs_nonneg _).trans (hux_bdd 0 (left_mem_Icc.mpr hT₀) 0)
  let Kψ' : ℝ := max Mψ' 0
  refine ⟨Kψ' * Mux, max Mψ 0, fun t ht x y ↦ ?_, fun t ht x ↦ ?_⟩
  · have hder : ∀ z : ℝ, HasDerivWithinAt (fun r ↦ ψ (u t r))
        (ψ' (u t z) * ux t z) univ z := fun z ↦
      ((hψ (u t z)).comp z (hu_x t ht z)).hasDerivWithinAt
    have hbd : ∀ z ∈ (univ : Set ℝ), ‖ψ' (u t z) * ux t z‖ ≤ Kψ' * Mux := fun z _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hMψ' (u t z) (abs_le.mp (hu_bdd t ht z))).trans (le_max_left _ _))
        (hux_bdd t ht z) (abs_nonneg _) (le_max_right _ _)
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ hder z) hbd (mem_univ y) (mem_univ x)
  · exact (hMψ (u t x) (abs_le.mp (hu_bdd t ht x))).trans (le_max_left _ _)

/-- Exact Lagrangian transport formula for `u` along `charFlow T₀ (fun s x ↦ ψ (u s x))` for a 1D
quasilinear balance law `ut + ψ(u) * ux + F = 0`. -/
theorem lagrangianTransport_u_sub {T₀ Mu Mux : ℝ} {u ux ut F : ℝ → ℝ → ℝ} {ψ ψ' : ℝ → ℝ}
    (hT₀ : 0 ≤ T₀)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T₀ ×ˢ univ))
    (hux_cont : ContinuousOn (Function.uncurry ux) (Icc 0 T₀ ×ˢ univ))
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 T₀ ×ˢ univ))
    (hu_bdd : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, |u t x| ≤ Mu)
    (hux_bdd : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, |ux t x| ≤ Mux)
    (hu_x : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, HasDerivAt (u t) (ux t x) x)
    (hu_t : ∀ x : ℝ, ∀ t ∈ Icc 0 T₀, HasDerivWithinAt (fun τ ↦ u τ x) (ut t x) (Icc 0 T₀) t)
    (hψ : ∀ y : ℝ, HasDerivAt ψ (ψ' y) y) (hψ'_cont : Continuous ψ')
    (hpde : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, ut t x + ψ (u t x) * ux t x + F t x = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) (ξ : ℝ) :
    u t (charFlow T₀ (fun s x ↦ ψ (u s x)) t ξ) - u 0 ξ =
      -∫ τ in (0 : ℝ)..t, F τ (charFlow T₀ (fun s x ↦ ψ (u s x)) τ ξ) := by
  let v : ℝ → ℝ → ℝ := fun s x ↦ ψ (u s x)
  obtain ⟨hv_cont, L, _, hv_lip, _⟩ :=
    exists_vel_bounds_of_comp hT₀ hu_cont hu_bdd hux_bdd hu_x hψ hψ'_cont
  let X : ℝ → ℝ := fun τ ↦ charFlow T₀ v τ ξ
  have hX_cont : Continuous X := charFlow_continuous T₀ v ξ
  have hF_X : ContinuousOn (fun τ ↦ F τ (X τ)) (Icc 0 T₀) :=
    hF_cont.comp (continuous_id.prodMk hX_cont).continuousOn fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  have hu_X : ContinuousOn (fun τ ↦ u τ (X τ)) (Icc 0 T₀) :=
    hu_cont.comp (continuous_id.prodMk hX_cont).continuousOn fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  have hder : ∀ τ ∈ Icc 0 T₀,
      HasDerivWithinAt (fun s ↦ u s (X s)) (-F τ (X τ)) (Icc 0 T₀) τ := fun τ hτ ↦ by
    have hc := lagrangianChainRule_Icc hux_cont hu_x hu_t hτ
      (charFlow_hasDerivWithinAt hT₀ hv_cont hv_lip hτ ξ)
    exact hc.congr_deriv (by dsimp only [v, X]; linarith [hpde τ hτ (X τ)])
  have hint := integral_sub_of_hasDerivWithinAt_Icc hu_X hF_X.neg hder ht
  have h0_eq : charFlow T₀ v 0 ξ = ξ := charFlow_zero T₀ v ξ
  simpa only [X, Pi.neg_apply, h0_eq, intervalIntegral.integral_neg] using hint

private lemma continuousOn_conv_deriv_kernel {T₀ ε : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 T₀ ×ˢ univ)) :
    ContinuousOn
      (Function.uncurry fun τ x ↦ ∫ y : ℝ, deriv (mollifyKernel1D ε) (x - y) * g τ y)
      (Icc 0 T₀ ×ˢ univ) := by
  let R : ℝ := |ε| + 1
  have hR_supp : ∀ x y : ℝ, y ∉ Icc (x - R) (x + R) → deriv (mollifyKernel1D ε) (x - y) = 0 := by
    intro x y hy
    by_cases hε : 0 < ε
    · rw [mem_Icc, not_and_or, not_le, not_le] at hy
      have habs : ε < |x - y| := by
        rcases hy with h | h
        · have : R < x - y := by linarith
          linarith [le_abs_self ε, le_abs_self (x - y)]
        · have : R < y - x := by linarith
          rw [abs_sub_comm]; linarith [le_abs_self ε, le_abs_self (y - x)]
      exact HasDerivAt.deriv <| (hasDerivAt_const (x - y) (0 : ℝ)).congr_of_eventuallyEq <| by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds habs] with z hz
        exact mollifyKernel1D_eq_zero_of_le_abs hε.le z hz.le
    · rw [show mollifyKernel1D ε = 0 from funext (mollifyKernel1D_nonpos (not_lt.mp hε)),
        deriv_zero]; rfl
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨⟨τ₀, x₀⟩, hp₀⟩ ↦ ?_
  let a : ℝ := x₀ - 1 - R
  let b : ℝ := x₀ + 1 + R
  have hg_K : ContinuousOn (Function.uncurry g) (Icc 0 T₀ ×ˢ Icc a b) :=
    hg.mono (prod_mono_right (subset_univ _))
  obtain ⟨Mg, hMg⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg_K
  have hk_cont : Continuous (deriv (mollifyKernel1D ε)) :=
    (mollifyKernel1D_contDiff ε).continuous_deriv (by simp)
  obtain ⟨Mk, hMk⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (x₀ - 1 - b) (x₀ + 1 - a)) hk_cont.continuousOn
  let B : ℝ := max Mk 0 * max Mg 0
  have heq_loc : (fun p : ↥(Icc 0 T₀ ×ˢ (univ : Set ℝ)) ↦
      ∫ y : ℝ, deriv (mollifyKernel1D ε) (p.1.2 - y) * g p.1.1 y) =ᶠ[𝓝 ⟨(τ₀, x₀), hp₀⟩]
      fun p ↦ ∫ y in Icc a b, deriv (mollifyKernel1D ε) (p.1.2 - y) * g p.1.1 y := by
    have hopen : IsOpen {p : ↥(Icc 0 T₀ ×ˢ (univ : Set ℝ)) | |p.1.2 - x₀| < 1} :=
      isOpen_lt ((continuous_snd.comp continuous_subtype_val).sub continuous_const).abs
        continuous_const
    filter_upwards [hopen.mem_nhds (by simp : |x₀ - x₀| < 1)] with p hp
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
    have hy' : y ∉ Icc (p.1.2 - R) (p.1.2 + R) := fun h ↦
      hy ⟨by linarith [(abs_lt.mp hp).1, h.1], by linarith [(abs_lt.mp hp).2, h.2]⟩
    rw [hR_supp p.1.2 y hy', zero_mul]
  refine ContinuousAt.congr ?_ heq_loc.symm
  refine continuousAt_of_dominated (μ := volume.restrict (Icc a b)) (bound := fun _ ↦ B)
    ?_ ?_ (integrableOn_const (hs := by simp)) ?_
  · exact Eventually.of_forall fun p ↦
      ((hk_cont.comp (continuous_const.sub continuous_id)).mul
        (hg.comp_continuous (Continuous.prodMk_right p.1.1) fun y ↦
          ⟨p.2.1, mem_univ y⟩)).aestronglyMeasurable.mono_measure Measure.restrict_le_self
  · have hopen : IsOpen {p : ↥(Icc 0 T₀ ×ˢ (univ : Set ℝ)) | |p.1.2 - x₀| < 1} :=
      isOpen_lt ((continuous_snd.comp continuous_subtype_val).sub continuous_const).abs
        continuous_const
    filter_upwards [hopen.mem_nhds (by simp : |x₀ - x₀| < 1)] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    have hxy : p.1.2 - y ∈ Icc (x₀ - 1 - b) (x₀ + 1 - a) :=
      ⟨by linarith [(abs_lt.mp hp).1, hy.2], by linarith [(abs_lt.mp hp).2, hy.1]⟩
    exact mul_le_mul ((hMk _ hxy).trans (le_max_left _ _))
      ((hMg (p.1.1, y) ⟨p.2.1, hy⟩).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y _
    exact ((hk_cont.comp ((continuous_snd.comp continuous_subtype_val).sub
      continuous_const)).continuousAt).mul
      (hg.comp_continuous ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const)
        fun p ↦ ⟨p.2.1, mem_univ y⟩).continuousAt

private lemma hasDerivWithinAt_mollify1D_ux_time {T₀ ε : ℝ} (hε : 0 < ε) {u ux ut : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T₀ ×ˢ univ))
    (hux_cont : ContinuousOn (Function.uncurry ux) (Icc 0 T₀ ×ˢ univ))
    (hut_cont : ContinuousOn (Function.uncurry ut) (Icc 0 T₀ ×ˢ univ))
    (hu_x : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, HasDerivAt (u t) (ux t x) x)
    (hu_t : ∀ x : ℝ, ∀ t ∈ Icc 0 T₀, HasDerivWithinAt (fun τ ↦ u τ x) (ut t x) (Icc 0 T₀) t)
    (x : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    HasDerivWithinAt (fun τ ↦ mollify1D ε (ux τ) x)
      (deriv (mollify1D ε (ut t)) x) (Icc 0 T₀) t := by
  let R : ℝ := ε + 1
  have hk_cont : Continuous (deriv (mollifyKernel1D ε)) :=
    (mollifyKernel1D_contDiff ε).continuous_deriv (by simp)
  have hsupp : ∀ y ∉ Icc (x - R) (x + R), deriv (mollifyKernel1D ε) (x - y) = 0 := fun y hy ↦ by
    rw [mem_Icc, not_and_or, not_le, not_le] at hy
    have habs : ε < |x - y| := by
      rcases hy with h | h
      · linarith [le_abs_self (x - y)]
      · rw [abs_sub_comm]; linarith [le_abs_self (y - x)]
    exact HasDerivAt.deriv <| (hasDerivAt_const (x - y) (0 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds habs] with z hz
      exact mollifyKernel1D_eq_zero_of_le_abs hε.le z hz.le
  have heq_u : ∀ s ∈ Icc 0 T₀,
      mollify1D ε (ux s) x =
        ∫ y in Icc (x - R) (x + R), deriv (mollifyKernel1D ε) (x - y) * u s y :=
    fun s hs ↦ by
      have hus : LocallyIntegrable (u s) volume :=
        (hu_cont.comp_continuous (Continuous.prodMk_right s)
          fun y ↦ ⟨hs, mem_univ y⟩).locallyIntegrable
      have huxs : LocallyIntegrable (ux s) volume :=
        (hux_cont.comp_continuous (Continuous.prodMk_right s)
          fun y ↦ ⟨hs, mem_univ y⟩).locallyIntegrable
      have hd1 := (mollify1D_hasDerivAt_of_hasDerivAt (ε := ε) (hu_x s hs) huxs x).deriv
      have hd2 := (mollify1D_hasDerivAt ε hus x).deriv
      rw [← hd1, hd2]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        rw [hsupp y hy, zero_mul]).symm
  have hg_cont : ContinuousOn (fun τ ↦ deriv (mollify1D ε (ut τ)) x) (Icc 0 T₀) := by
    have hc := (continuousOn_conv_deriv_kernel (ε := ε) hut_cont).comp
      (continuous_id.prodMk continuous_const).continuousOn fun τ hτ ↦ ⟨hτ, mem_univ x⟩
    refine hc.congr fun τ hτ ↦ ?_
    have hut_loc : LocallyIntegrable (ut τ) volume :=
      (hut_cont.comp_continuous (Continuous.prodMk_right τ)
        fun y ↦ ⟨hτ, mem_univ y⟩).locallyIntegrable
    exact (mollify1D_hasDerivAt ε hut_loc x).deriv
  have hftc : ∀ s ∈ Icc 0 T₀, mollify1D ε (ux s) x - mollify1D ε (ux 0) x =
      ∫ τ in (0 : ℝ)..s, deriv (mollify1D ε (ut τ)) x := fun s hs ↦ by
    have h0 : (0 : ℝ) ∈ Icc 0 T₀ := ⟨le_rfl, hs.1.trans hs.2⟩
    rw [heq_u s hs, heq_u 0 h0]
    have hi_s : IntegrableOn (fun y ↦ deriv (mollifyKernel1D ε) (x - y) * u s y)
        (Icc (x - R) (x + R)) :=
      ((hk_cont.comp (continuous_const.sub continuous_id)).continuousOn.mul
        ((hu_cont.comp_continuous (Continuous.prodMk_right s)
          fun y ↦ ⟨hs, mem_univ y⟩).continuousOn)).integrableOn_compact isCompact_Icc
    have hi_0 : IntegrableOn (fun y ↦ deriv (mollifyKernel1D ε) (x - y) * u 0 y)
        (Icc (x - R) (x + R)) :=
      ((hk_cont.comp (continuous_const.sub continuous_id)).continuousOn.mul
        ((hu_cont.comp_continuous (Continuous.prodMk_right 0)
          fun y ↦ ⟨h0, mem_univ y⟩).continuousOn)).integrableOn_compact isCompact_Icc
    have hprod_cont : ContinuousOn
        (Function.uncurry fun y τ ↦ deriv (mollifyKernel1D ε) (x - y) * ut τ y)
        (Icc (x - R) (x + R) ×ˢ Icc 0 s) :=
      ((hk_cont.comp (continuous_const.sub continuous_fst)).continuousOn).mul
        (hut_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn fun p hp ↦
          ⟨⟨hp.2.1, hp.2.2.trans hs.2⟩, mem_univ p.1⟩)
    have hint_prod : Integrable
        (Function.uncurry fun y τ ↦ deriv (mollifyKernel1D ε) (x - y) * ut τ y)
        ((volume.restrict (Icc (x - R) (x + R))).prod (volume.restrict (Icc 0 s))) := by
      rw [Measure.prod_restrict]
      exact hprod_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hlhs : (∫ y in Icc (x - R) (x + R), deriv (mollifyKernel1D ε) (x - y) * u s y) -
        (∫ y in Icc (x - R) (x + R), deriv (mollifyKernel1D ε) (x - y) * u 0 y) =
        ∫ y in Icc (x - R) (x + R), ∫ τ in Icc 0 s, deriv (mollifyKernel1D ε) (x - y) * ut τ y := by
      rw [← integral_sub hi_s hi_0]
      refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      have hu_y := integral_sub_of_hasDerivWithinAt_Icc
        (hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun τ hτ ↦ ⟨hτ, mem_univ y⟩)
        (hut_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun τ hτ ↦ ⟨hτ, mem_univ y⟩)
        (hu_t y) hs
      simp only [Function.comp_apply, Function.uncurry_apply_pair, id_eq] at hu_y
      rw [← mul_sub, hu_y, intervalIntegral.integral_of_le hs.1,
        Measure.restrict_congr_set Ioc_ae_eq_Icc, integral_const_mul]
    rw [hlhs, MeasureTheory.integral_integral_swap hint_prod,
      intervalIntegral.integral_of_le hs.1, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun τ hτ ↦ ?_
    have hut_loc : LocallyIntegrable (ut τ) volume :=
      (hut_cont.comp_continuous (Continuous.prodMk_right τ)
        fun y ↦ ⟨⟨hτ.1, hτ.2.trans hs.2⟩, mem_univ y⟩).locallyIntegrable
    rw [(mollify1D_hasDerivAt ε hut_loc x).deriv]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by rw [hsupp y hy, zero_mul]
  exact hasDerivWithinAt_of_integral_Icc (ξ := mollify1D ε (ux 0) x) hg_cont
    (fun s hs ↦ by linarith [hftc s hs]) ht

private lemma tendsto_mollify1D_along_curve {T₀ : ℝ} (hT₀ : 0 ≤ T₀) {g : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 T₀ ×ˢ univ))
    (hγ : Continuous γ) :
    ∀ η > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ τ ∈ Icc 0 T₀, |mollify1D ε (g τ) (γ τ) - g τ (γ τ)| < η := by
  intro η hη
  have _ : Nonempty (Icc 0 T₀) := ⟨⟨0, left_mem_Icc.mpr hT₀⟩⟩
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ.continuousOn
  let R : ℝ := max R₀ 0
  have hg_unif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (hg.mono (prod_mono_right (subset_univ _)) : ContinuousOn (Function.uncurry g)
      (Icc 0 T₀ ×ˢ Icc (-(R + 1)) (R + 1)))
  obtain ⟨δ, hδ, hg_δ⟩ := Metric.uniformContinuousOn_iff.mp hg_unif (η / 2) (by positivity)
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (lt_min hδ one_pos)), self_mem_nhdsWithin]
    with ε (hεδ : ε < min δ 1) (hε : 0 < ε) τ hτ
  have hg_cont_τ : Continuous (g τ) :=
    hg.comp_continuous (Continuous.prodMk_right τ) fun y ↦ ⟨hτ, mem_univ y⟩
  have hsub_eq : mollify1D ε (g τ) (γ τ) - g τ (γ τ) =
      ∫ z : ℝ, mollifyKernel1D ε z * (g τ (γ τ - z) - g τ (γ τ)) := by
    have hi1 : Integrable (fun z ↦ mollifyKernel1D ε z * g τ (γ τ - z)) :=
      ((mollifyKernel1D_contDiff ε).continuous.mul
        (hg_cont_τ.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (mollifyKernel1D_hasCompactSupport ε).mul_right
    have hi2 : Integrable (fun z ↦ mollifyKernel1D ε z * g τ (γ τ)) :=
      (mollifyKernel1D_integrable ε).mul_const _
    calc mollify1D ε (g τ) (γ τ) - g τ (γ τ)
        = (∫ z : ℝ, mollifyKernel1D ε z * g τ (γ τ - z)) -
            ∫ z : ℝ, mollifyKernel1D ε z * g τ (γ τ) := by
          rw [mollify1D_eq_integral_sub, integral_mul_const, mollifyKernel1D_integral hε, one_mul]
      _ = ∫ z : ℝ, mollifyKernel1D ε z * (g τ (γ τ - z) - g τ (γ τ)) := by
          rw [← integral_sub hi1 hi2]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
  rw [hsub_eq, ← Real.norm_eq_abs]
  have hi_diff : Integrable (fun z ↦ mollifyKernel1D ε z * (g τ (γ τ - z) - g τ (γ τ))) :=
    ((mollifyKernel1D_contDiff ε).continuous.mul
      ((hg_cont_τ.comp (continuous_const.sub continuous_id)).sub
        continuous_const)).integrable_of_hasCompactSupport
      (mollifyKernel1D_hasCompactSupport ε).mul_right
  have hle : ‖∫ z : ℝ, mollifyKernel1D ε z * (g τ (γ τ - z) - g τ (γ τ))‖ ≤ η / 2 := by
    refine ((norm_integral_le_integral_norm _).trans (integral_mono hi_diff.norm
      ((mollifyKernel1D_integrable ε).const_mul (η / 2)) fun z ↦ ?_)).trans_eq
      (by rw [integral_const_mul, mollifyKernel1D_integral hε, mul_one])
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifyKernel1D_nonneg ε z)]
    by_cases hz : |z| < ε
    · have hγ_bd : |γ τ| ≤ R := (hR₀ τ hτ).trans (le_max_left _ _)
      have hz1 : |z| ≤ 1 := hz.le.trans (hεδ.le.trans (min_le_right _ _))
      have hzδ : |z| < δ := hz.trans (hεδ.trans_le (min_le_left _ _))
      have hmem1 : γ τ - z ∈ Icc (-(R + 1)) (R + 1) :=
        ⟨by linarith [(abs_le.mp hγ_bd).1, (abs_le.mp hz1).2],
         by linarith [(abs_le.mp hγ_bd).2, (abs_le.mp hz1).1]⟩
      have hmem2 : γ τ ∈ Icc (-(R + 1)) (R + 1) :=
        ⟨by linarith [(abs_le.mp hγ_bd).1], by linarith [(abs_le.mp hγ_bd).2]⟩
      have hdist : dist (τ, γ τ - z) (τ, γ τ) < δ := by
        simpa [Prod.dist_eq, Real.dist_eq] using hzδ
      have hval := (hg_δ (τ, γ τ - z) ⟨hτ, hmem1⟩ (τ, γ τ) ⟨hτ, hmem2⟩ hdist).le
      rw [Real.dist_eq] at hval
      exact (mul_le_mul_of_nonneg_left hval (mollifyKernel1D_nonneg ε z)).trans_eq (mul_comm _ _)
    · rw [mollifyKernel1D_eq_zero_of_le_abs hε.le z (not_lt.mp hz), zero_mul, mul_zero]
  exact hle.trans_lt (half_lt_self hη)

/-- Smoothed Lagrangian Riccati-type transport formula for `ux` along
`charFlow T₀ (fun s x ↦ ψ (u s x))` for a 1D quasilinear balance law `ut + ψ(u) * ux + F = 0`,
proved without assuming classical second spatial or mixed derivatives of `u`. -/
theorem lagrangianTransport_ux_sub {T₀ Mu Mux : ℝ} {u ux ut F Fx : ℝ → ℝ → ℝ} {ψ ψ' : ℝ → ℝ}
    (hT₀ : 0 ≤ T₀)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T₀ ×ˢ univ))
    (hux_cont : ContinuousOn (Function.uncurry ux) (Icc 0 T₀ ×ˢ univ))
    (hut_cont : ContinuousOn (Function.uncurry ut) (Icc 0 T₀ ×ˢ univ))
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 T₀ ×ˢ univ))
    (hFx_cont : ContinuousOn (Function.uncurry Fx) (Icc 0 T₀ ×ˢ univ))
    (hu_bdd : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, |u t x| ≤ Mu)
    (hux_bdd : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, |ux t x| ≤ Mux)
    (hu_x : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, HasDerivAt (u t) (ux t x) x)
    (hu_t : ∀ x : ℝ, ∀ t ∈ Icc 0 T₀, HasDerivWithinAt (fun τ ↦ u τ x) (ut t x) (Icc 0 T₀) t)
    (hF_x : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, HasDerivAt (F t) (Fx t x) x)
    (hψ : ∀ y : ℝ, HasDerivAt ψ (ψ' y) y) (hψ'_cont : Continuous ψ')
    (hpde : ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, ut t x + ψ (u t x) * ux t x + F t x = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) (ξ : ℝ) :
    ux t (charFlow T₀ (fun s x ↦ ψ (u s x)) t ξ) - ux 0 ξ =
      -∫ τ in (0 : ℝ)..t,
        (ψ' (u τ (charFlow T₀ (fun s x ↦ ψ (u s x)) τ ξ)) *
          (ux τ (charFlow T₀ (fun s x ↦ ψ (u s x)) τ ξ)) ^ 2 +
          Fx τ (charFlow T₀ (fun s x ↦ ψ (u s x)) τ ξ)) := by
  let b : ℝ → ℝ → ℝ := fun s x ↦ ψ (u s x)
  let bx : ℝ → ℝ → ℝ := fun s x ↦ ψ' (u s x) * ux s x
  obtain ⟨hb_cont, L, _, hb_lip, _⟩ :=
    exists_vel_bounds_of_comp hT₀ hu_cont hu_bdd hux_bdd hu_x hψ hψ'_cont
  let X : ℝ → ℝ := fun τ ↦ charFlow T₀ b τ ξ
  have hX_cont : Continuous X := charFlow_continuous T₀ b ξ
  have hb_deriv : ∀ τ ∈ Icc 0 T₀, ∀ x : ℝ, HasDerivAt (b τ) (bx τ x) x :=
    fun τ hτ x ↦ (hψ (u τ x)).comp x (hu_x τ hτ x)
  have hbx_cont : ContinuousOn (Function.uncurry bx) (Icc 0 T₀ ×ˢ univ) :=
    (hψ'_cont.comp_continuousOn hu_cont).mul hux_cont
  have hux_loc : ∀ τ ∈ Icc 0 T₀, LocallyIntegrable (ux τ) volume := fun τ hτ ↦
    (hux_cont.comp_continuous (Continuous.prodMk_right τ)
      fun y ↦ ⟨hτ, mem_univ y⟩).locallyIntegrable
  have hF_loc : ∀ τ ∈ Icc 0 T₀, LocallyIntegrable (F τ) volume := fun τ hτ ↦
    (hF_cont.comp_continuous (Continuous.prodMk_right τ)
      fun y ↦ ⟨hτ, mem_univ y⟩).locallyIntegrable
  have hFx_loc : ∀ τ ∈ Icc 0 T₀, LocallyIntegrable (Fx τ) volume := fun τ hτ ↦
    (hFx_cont.comp_continuous (Continuous.prodMk_right τ)
      fun y ↦ ⟨hτ, mem_univ y⟩).locallyIntegrable
  have h_moll_u_cont : ∀ ε : ℝ, ContinuousOn (Function.uncurry fun τ x ↦ mollify1D ε (ux τ) x)
      (Icc 0 T₀ ×ˢ univ) := fun ε ↦
    (continuousOn_conv_deriv_kernel (ε := ε) hu_cont).congr fun p hp ↦ by
      have hl : LocallyIntegrable (u p.1) volume :=
        (hu_cont.comp_continuous (Continuous.prodMk_right p.1)
          fun y ↦ ⟨hp.1, mem_univ y⟩).locallyIntegrable
      dsimp only [Function.uncurry]
      rw [← (mollify1D_hasDerivAt ε hl p.2).deriv]
      exact (mollify1D_hasDerivAt_of_hasDerivAt (ε := ε)
        (hu_x p.1 hp.1) (hux_loc p.1 hp.1) p.2).deriv.symm
  have h_moll_Fx_cont : ∀ ε : ℝ, ContinuousOn (Function.uncurry fun τ x ↦ mollify1D ε (Fx τ) x)
      (Icc 0 T₀ ×ˢ univ) := fun ε ↦
    (continuousOn_conv_deriv_kernel (ε := ε) hF_cont).congr fun p hp ↦ by
      dsimp only [Function.uncurry]
      rw [← (mollify1D_hasDerivAt ε (hF_loc p.1 hp.1) p.2).deriv]
      exact (mollify1D_hasDerivAt_of_hasDerivAt (ε := ε)
        (hF_x p.1 hp.1) (hFx_loc p.1 hp.1) p.2).deriv.symm
  have h_moll_ut_cont : ∀ ε : ℝ,
      ContinuousOn (Function.uncurry fun τ x ↦ deriv (mollify1D ε (ut τ)) x)
        (Icc 0 T₀ ×ˢ univ) := fun ε ↦
    (continuousOn_conv_deriv_kernel (ε := ε) hut_cont).congr fun p hp ↦ by
      have hl : LocallyIntegrable (ut p.1) volume :=
        (hut_cont.comp_continuous (Continuous.prodMk_right p.1)
          fun y ↦ ⟨hp.1, mem_univ y⟩).locallyIntegrable
      exact (mollify1D_hasDerivAt ε hl p.2).deriv
  have h_moll_ux_cont : ∀ ε : ℝ,
      ContinuousOn (Function.uncurry fun τ x ↦ deriv (mollify1D ε (ux τ)) x)
        (Icc 0 T₀ ×ˢ univ) := fun ε ↦
    (continuousOn_conv_deriv_kernel (ε := ε) hux_cont).congr fun p hp ↦
      (mollify1D_hasDerivAt ε (hux_loc p.1 hp.1) p.2).deriv
  have hpde_moll : ∀ (ε : ℝ) (τ : ℝ) (hτ : τ ∈ Icc 0 T₀) (x : ℝ),
      deriv (mollify1D ε (ut τ)) x = -bx τ x * mollify1D ε (ux τ) x -
        b τ x * deriv (mollify1D ε (ux τ)) x +
        deriv (friedrichsComm1D ε (b τ) (ux τ)) x - mollify1D ε (Fx τ) x := fun ε τ hτ x ↦ by
    have hb_τ : Continuous (b τ) :=
      hb_cont.comp_continuous (Continuous.prodMk_right τ) fun y ↦ ⟨hτ, mem_univ y⟩
    have hut_eq : mollify1D ε (ut τ) =
        fun y ↦ -(b τ y * mollify1D ε (ux τ) y) + friedrichsComm1D ε (b τ) (ux τ) y -
          mollify1D ε (F τ) y := by
      ext y
      have h_ut_fn : ut τ = fun z ↦ -(b τ z * ux τ z + F τ z) :=
        funext fun z ↦ by dsimp only [b]; linarith [hpde τ hτ z]
      rw [h_ut_fn, mollify1D_neg, mollify1D_add ((hux_loc τ hτ).continuous_mul hb_τ) (hF_loc τ hτ),
        friedrichsComm1D_apply]
      ring
    have hd_ux : HasDerivAt (mollify1D ε (ux τ)) (deriv (mollify1D ε (ux τ)) x) x :=
      ((mollify1D_contDiff (ε := ε) (hux_loc τ hτ)).differentiable
        (by simp)).differentiableAt.hasDerivAt
    have hd_prod : HasDerivAt (fun y ↦ -(b τ y * mollify1D ε (ux τ) y))
        (-(bx τ x * mollify1D ε (ux τ) x + b τ x * deriv (mollify1D ε (ux τ)) x)) x :=
      ((hb_deriv τ hτ x).mul hd_ux).neg
    have hd_comm : HasDerivAt (friedrichsComm1D ε (b τ) (ux τ))
        (deriv (friedrichsComm1D ε (b τ) (ux τ)) x) x := by
      have hcomm := friedrichsComm1D_hasDerivAt (ε := ε) (hb_deriv τ hτ) (hux_loc τ hτ) x
      rwa [← hcomm.deriv] at hcomm
    have hd_F := mollify1D_hasDerivAt_of_hasDerivAt (ε := ε) (hF_x τ hτ) (hFx_loc τ hτ) x
    have hd_all : HasDerivAt (fun y ↦ -(b τ y * mollify1D ε (ux τ) y) +
        friedrichsComm1D ε (b τ) (ux τ) y - mollify1D ε (F τ) y)
        (-(bx τ x * mollify1D ε (ux τ) x + b τ x * deriv (mollify1D ε (ux τ)) x) +
          deriv (friedrichsComm1D ε (b τ) (ux τ)) x - mollify1D ε (Fx τ) x) x :=
      (hd_prod.add hd_comm).sub hd_F
    rw [hut_eq, hd_all.deriv]; ring
  have hcomm_cont : ∀ ε : ℝ,
      ContinuousOn (fun τ ↦ deriv (friedrichsComm1D ε (b τ) (ux τ)) (X τ)) (Icc 0 T₀) :=
    fun ε ↦ by
      have hm_ut := (h_moll_ut_cont ε).comp (continuous_id.prodMk hX_cont).continuousOn
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩
      have hm_Fx := (h_moll_Fx_cont ε).comp (continuous_id.prodMk hX_cont).continuousOn
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩
      have hm_bx := (hbx_cont.comp (continuous_id.prodMk hX_cont).continuousOn
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mul
        ((h_moll_u_cont ε).comp (continuous_id.prodMk hX_cont).continuousOn
          fun τ hτ ↦ ⟨hτ, mem_univ _⟩)
      have hm_bw := (hb_cont.comp (continuous_id.prodMk hX_cont).continuousOn
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mul
        ((h_moll_ux_cont ε).comp (continuous_id.prodMk hX_cont).continuousOn
          fun τ hτ ↦ ⟨hτ, mem_univ _⟩)
      exact (((hm_ut.add hm_bx).add hm_bw).add hm_Fx).congr fun τ hτ ↦ by
        simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, Function.uncurry_apply_pair,
          id_eq]
        rw [hpde_moll ε τ hτ (X τ)]; ring
  -- Step 1: exact mollified transport identity at every scale ε > 0.
  have hmoll_id : ∀ {ε : ℝ}, 0 < ε →
      mollify1D ε (ux t) (X t) - mollify1D ε (ux 0) ξ =
        ∫ τ in (0 : ℝ)..t,
          (-bx τ (X τ) * mollify1D ε (ux τ) (X τ) +
            deriv (friedrichsComm1D ε (b τ) (ux τ)) (X τ) -
            mollify1D ε (Fx τ) (X τ)) := by
    intro ε hε
    let wε : ℝ → ℝ → ℝ := fun τ x ↦ mollify1D ε (ux τ) x
    let wεx : ℝ → ℝ → ℝ := fun τ x ↦ deriv (mollify1D ε (ux τ)) x
    let wεt : ℝ → ℝ → ℝ := fun τ x ↦ deriv (mollify1D ε (ut τ)) x
    have hwε_x : ∀ τ ∈ Icc 0 T₀, ∀ x : ℝ, HasDerivAt (wε τ) (wεx τ x) x := fun τ hτ x ↦
      ((mollify1D_contDiff (ε := ε) (hux_loc τ hτ)).differentiable
        (by simp)).differentiableAt.hasDerivAt
    have hwε_t : ∀ x : ℝ, ∀ τ ∈ Icc 0 T₀,
        HasDerivWithinAt (fun s ↦ wε s x) (wεt τ x) (Icc 0 T₀) τ :=
      fun x _ hτ ↦ hasDerivWithinAt_mollify1D_ux_time hε hu_cont hux_cont hut_cont hu_x hu_t x hτ
    have hrhs_cont : ContinuousOn (fun τ ↦
        -bx τ (X τ) * wε τ (X τ) + deriv (friedrichsComm1D ε (b τ) (ux τ)) (X τ) -
          mollify1D ε (Fx τ) (X τ)) (Icc 0 T₀) :=
      (((hbx_cont.comp (continuous_id.prodMk hX_cont).continuousOn
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩).neg.mul
        ((h_moll_u_cont ε).comp (continuous_id.prodMk hX_cont).continuousOn
          fun τ hτ ↦ ⟨hτ, mem_univ _⟩)).add (hcomm_cont ε)).sub
        ((h_moll_Fx_cont ε).comp (continuous_id.prodMk hX_cont).continuousOn
          fun τ hτ ↦ ⟨hτ, mem_univ _⟩)
    have hder_wX : ∀ τ ∈ Icc 0 T₀, HasDerivWithinAt (fun s ↦ wε s (X s))
        (-bx τ (X τ) * wε τ (X τ) + deriv (friedrichsComm1D ε (b τ) (ux τ)) (X τ) -
          mollify1D ε (Fx τ) (X τ)) (Icc 0 T₀) τ := fun τ hτ ↦ by
      have hc := lagrangianChainRule_Icc (h_moll_ux_cont ε) hwε_x hwε_t hτ
        (charFlow_hasDerivWithinAt hT₀ hb_cont hb_lip hτ ξ)
      exact hc.congr_deriv (by dsimp only [wεt, wεx, wε]; rw [hpde_moll ε τ hτ (X τ)]; ring)
    have hint := integral_sub_of_hasDerivWithinAt_Icc
      ((h_moll_u_cont ε).comp (continuous_id.prodMk hX_cont).continuousOn
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩)
      hrhs_cont hder_wX ht
    have h0_eq : X 0 = ξ := charFlow_zero T₀ b ξ
    simpa only [Function.comp_apply, Function.uncurry_apply_pair, id_eq, wε, h0_eq] using hint
  -- Step 2: pass ε → 0⁺ via uniform convergence along the compact trajectory τ ↦ X τ.
  have ht_ux := tendsto_mollify1D_along_curve hT₀ hux_cont hX_cont
  have ht_Fx := tendsto_mollify1D_along_curve hT₀ hFx_cont hX_cont
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hX_cont.continuousOn
  let R : ℝ := max R₀ 0
  let Krect : Set (ℝ × ℝ) := Icc 0 T₀ ×ˢ Icc (-(R + 1)) (R + 1)
  have hK_comp : IsCompact Krect := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B₁₀, hB₁₀⟩ := hK_comp.exists_bound_of_continuousOn
    (hbx_cont.mono (prod_mono_right (subset_univ _)))
  let B₁ : ℝ := max B₁₀ 0
  let M : ℝ := max Mux 0
  let C₁ : ℝ := ∫ u : ℝ, |u| * |deriv (mollifyKernel1D 1) u|
  have hC₁ : 0 ≤ C₁ := integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hbx_unif := hK_comp.uniformContinuousOn_of_continuous
    (hbx_cont.mono (prod_mono_right (subset_univ _)))
  have hux_unif := hK_comp.uniformContinuousOn_of_continuous
    (hux_cont.mono (prod_mono_right (subset_univ _)))
  have ht_comm : ∀ η > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ τ ∈ Icc 0 T₀,
      |deriv (friedrichsComm1D ε (b τ) (ux τ)) (X τ)| < η := by
    intro η hη
    let D : ℝ := B₁ * (1 + C₁) + M * C₁ + 1
    have hD : 0 < D := by positivity
    let δv : ℝ := η / (2 * D)
    obtain ⟨r₁, hr₁, hbx_r⟩ := Metric.uniformContinuousOn_iff.mp hbx_unif δv (by positivity)
    obtain ⟨r₂, hr₂, hux_r⟩ := Metric.uniformContinuousOn_iff.mp hux_unif δv (by positivity)
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (lt_min (lt_min hr₁ hr₂) one_pos)),
      self_mem_nhdsWithin] with ε hεr (hε : 0 < ε) τ hτ
    have hε1 : ε < 1 := hεr.trans_le (min_le_right _ _)
    have hεr₁ : ε < r₁ := hεr.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hεr₂ : ε < r₂ := hεr.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hX_bd : |X τ| ≤ R := (hR₀ τ hτ).trans (le_max_left _ _)
    have hX_in : (τ, X τ) ∈ Krect :=
      ⟨hτ, by linarith [(abs_le.mp hX_bd).1], by linarith [(abs_le.mp hX_bd).2]⟩
    have hy_in : ∀ {y : ℝ}, |X τ - y| ≤ ε → (τ, y) ∈ Krect := fun {y} hy ↦ by
      have hy1 : |X τ - y| ≤ 1 := hy.trans hε1.le
      exact ⟨hτ, by linarith [(abs_le.mp hX_bd).1, (abs_le.mp hy1).2],
        by linarith [(abs_le.mp hX_bd).2, (abs_le.mp hy1).1]⟩
    have hbd := friedrichsComm1D_abs_deriv_le (B₁ := B₁) (M := M) (δb := δv) (δw := δv)
      hε (hb_deriv τ hτ) (hux_loc τ hτ)
      ((hB₁₀ (τ, X τ) hX_in).trans (le_max_left _ _))
      (fun y ↦ (hux_bdd τ hτ y).trans (le_max_left _ _))
      (fun y hy ↦ (hbx_r (τ, X τ) hX_in (τ, y) (hy_in hy)
        (by simpa [Prod.dist_eq, Real.dist_eq] using hy.trans_lt hεr₁)).le)
      (fun y hy ↦ (hux_r (τ, X τ) hX_in (τ, y) (hy_in hy)
        (by simpa [Prod.dist_eq, Real.dist_eq] using hy.trans_lt hεr₂)).le)
    have hle : B₁ * δv * (1 + C₁) + δv * M * C₁ ≤ η / 2 := by
      rw [show B₁ * δv * (1 + C₁) + δv * M * C₁ = δv * (B₁ * (1 + C₁) + M * C₁) by ring,
        show δv = η / (2 * D) from rfl, div_mul_eq_mul_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hle1 : B₁ * (1 + C₁) + M * C₁ ≤ D := by simp [D]
      nlinarith
    exact hbd.trans_lt (hle.trans_lt (half_lt_self hη))
  -- Conclude equality of real numbers by showing |LHS - RHS| < η for every η > 0.
  by_contra hne
  let diff : ℝ :=
    (ux t (X t) - ux 0 ξ) -
      (-∫ τ in (0 : ℝ)..t, (ψ' (u τ (X τ)) * (ux τ (X τ)) ^ 2 + Fx τ (X τ)))
  have hdiff_pos : 0 < |diff| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let η : ℝ := |diff| / (4 * (T₀ + 1) * (B₁ + 2))
  have hη : 0 < η := by positivity
  have h0_mem : (0 : ℝ) ∈ Icc 0 T₀ := left_mem_Icc.mpr hT₀
  have hev := ((ht_ux η hη).and ((ht_Fx η hη).and (ht_comm η hη))).and self_mem_nhdsWithin
  obtain ⟨ε, ⟨⟨h_ux, h_Fx, h_comm⟩, hε⟩⟩ := (hev.frequently).exists
  have hid := hmoll_id hε
  have hX0 : X 0 = ξ := charFlow_zero T₀ b ξ
  have hlhs_err : |(mollify1D ε (ux t) (X t) - mollify1D ε (ux 0) ξ) - (ux t (X t) - ux 0 ξ)| <
      2 * η := by
    have h1 := h_ux t ht
    have h2 := h_ux 0 h0_mem
    rw [hX0] at h2
    rw [abs_lt]; exact ⟨by linarith [abs_lt.mp h1, abs_lt.mp h2],
      by linarith [abs_lt.mp h1, abs_lt.mp h2]⟩
  let gε : ℝ → ℝ := fun τ ↦
    -bx τ (X τ) * mollify1D ε (ux τ) (X τ) + deriv (friedrichsComm1D ε (b τ) (ux τ)) (X τ) -
      mollify1D ε (Fx τ) (X τ)
  let g0 : ℝ → ℝ := fun τ ↦ -(ψ' (u τ (X τ)) * (ux τ (X τ)) ^ 2 + Fx τ (X τ))
  have hg0_cont : ContinuousOn g0 (Icc 0 T₀) :=
    (((hψ'_cont.comp_continuousOn
      (hu_cont.comp (continuous_id.prodMk hX_cont).continuousOn
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩)).mul
      ((hux_cont.comp (continuous_id.prodMk hX_cont).continuousOn
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩).pow 2)).add
      (hFx_cont.comp (continuous_id.prodMk hX_cont).continuousOn
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩)).neg
  have hgε_int : IntervalIntegrable gε volume 0 t := by
    have hcont : ContinuousOn gε (Icc 0 T₀) :=
      (((hbx_cont.comp (continuous_id.prodMk hX_cont).continuousOn
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩).neg.mul
        ((h_moll_u_cont ε).comp (continuous_id.prodMk hX_cont).continuousOn
          fun τ hτ ↦ ⟨hτ, mem_univ _⟩)).add (hcomm_cont ε)).sub
        ((h_moll_Fx_cont ε).comp (continuous_id.prodMk hX_cont).continuousOn
          fun τ hτ ↦ ⟨hτ, mem_univ _⟩)
    exact (hcont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hrhs_err : |(∫ τ in (0 : ℝ)..t, gε τ) - ∫ τ in (0 : ℝ)..t, g0 τ| ≤
      ((B₁ + 2) * η) * T₀ := by
    rw [← intervalIntegral.integral_sub hgε_int
      ((hg0_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1),
      ← Real.norm_eq_abs]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (f := fun τ ↦ gε τ - g0 τ) (C := (B₁ + 2) * η) fun τ hτ ↦ by
        rw [uIoc_of_le ht.1] at hτ
        have hτT : τ ∈ Icc 0 T₀ := ⟨hτ.1.le, hτ.2.trans ht.2⟩
        have hX_in : (τ, X τ) ∈ Krect := by
          have hX_bd : |X τ| ≤ R := (hR₀ τ hτT).trans (le_max_left _ _)
          exact ⟨hτT, by linarith [(abs_le.mp hX_bd).1], by linarith [(abs_le.mp hX_bd).2]⟩
        have hbx_bd : |bx τ (X τ)| ≤ B₁ := (hB₁₀ (τ, X τ) hX_in).trans (le_max_left _ _)
        have h1 := (h_ux τ hτT).le
        have h2 := (h_Fx τ hτT).le
        have h3 := (h_comm τ hτT).le
        have heq_g : gε τ - g0 τ =
            -bx τ (X τ) * (mollify1D ε (ux τ) (X τ) - ux τ (X τ)) +
              deriv (friedrichsComm1D ε (b τ) (ux τ)) (X τ) -
              (mollify1D ε (Fx τ) (X τ) - Fx τ (X τ)) := by
          dsimp only [gε, g0, bx]; ring
        rw [Real.norm_eq_abs, heq_g]
        have hm : |-bx τ (X τ) * (mollify1D ε (ux τ) (X τ) - ux τ (X τ))| ≤ B₁ * η := by
          rw [abs_mul, abs_neg]
          exact mul_le_mul hbx_bd h1 (abs_nonneg _) (le_max_right _ _)
        calc |-bx τ (X τ) * (mollify1D ε (ux τ) (X τ) - ux τ (X τ)) +
              deriv (friedrichsComm1D ε (b τ) (ux τ)) (X τ) -
              (mollify1D ε (Fx τ) (X τ) - Fx τ (X τ))|
            ≤ |-bx τ (X τ) * (mollify1D ε (ux τ) (X τ) - ux τ (X τ)) +
                deriv (friedrichsComm1D ε (b τ) (ux τ)) (X τ)| +
              |mollify1D ε (Fx τ) (X τ) - Fx τ (X τ)| := by
                simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le
                  (-bx τ (X τ) * (mollify1D ε (ux τ) (X τ) - ux τ (X τ)) +
                    deriv (friedrichsComm1D ε (b τ) (ux τ)) (X τ)) 0
                  (mollify1D ε (Fx τ) (X τ) - Fx τ (X τ))
          _ ≤ (|-bx τ (X τ) * (mollify1D ε (ux τ) (X τ) - ux τ (X τ))| +
                |deriv (friedrichsComm1D ε (b τ) (ux τ)) (X τ)|) +
              |mollify1D ε (Fx τ) (X τ) - Fx τ (X τ)| := by
                linarith [abs_add_le (-bx τ (X τ) * (mollify1D ε (ux τ) (X τ) - ux τ (X τ)))
                  (deriv (friedrichsComm1D ε (b τ) (ux τ)) (X τ))]
          _ ≤ (B₁ * η + η) + η := by linarith
          _ = (B₁ + 2) * η := by ring
    rw [sub_zero, abs_of_nonneg ht.1] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have hdiff_eq : diff = ((ux t (X t) - ux 0 ξ) -
      (mollify1D ε (ux t) (X t) - mollify1D ε (ux 0) ξ)) +
      ((∫ τ in (0 : ℝ)..t, gε τ) - ∫ τ in (0 : ℝ)..t, g0 τ) := by
    dsimp only [diff, g0]
    rw [intervalIntegral.integral_neg, hid]; ring
  have htot : |diff| < 2 * η + ((B₁ + 2) * η) * T₀ := by
    rw [hdiff_eq]
    have h1 : |(ux t (X t) - ux 0 ξ) - (mollify1D ε (ux t) (X t) - mollify1D ε (ux 0) ξ)| <
        2 * η := by rwa [abs_sub_comm]
    linarith [abs_add_le
      ((ux t (X t) - ux 0 ξ) - (mollify1D ε (ux t) (X t) - mollify1D ε (ux 0) ξ))
      ((∫ τ in (0 : ℝ)..t, gε τ) - ∫ τ in (0 : ℝ)..t, g0 τ)]
  have hB1 : 0 ≤ B₁ := le_max_right _ _
  have hbound : 2 * η + ((B₁ + 2) * η) * T₀ ≤ 2 * (T₀ + 1) * (B₁ + 2) * η := by
    nlinarith
  have hval : 2 * (T₀ + 1) * (B₁ + 2) * η = |diff| / 2 := by
    dsimp only [η]; field_simp; ring
  linarith

end LagrangianTransport

end CamassaHolm
