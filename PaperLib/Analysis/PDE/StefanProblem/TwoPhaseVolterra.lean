/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.StefanProblem.Conservation
public import PaperLib.Analysis.PDE.StefanProblem.Defs
public import PaperLib.Analysis.PDE.StefanProblem.PhaseLayerPotentials
public import PaperLib.Analysis.PDE.StefanProblem.TwoPhaseBarriers
public import PaperLib.Analysis.PDE.StefanProblem.TwoPhaseContraction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.UniformConvergence
import PaperLib.Analysis.PDE.OnePhaseStefan.SingleLayerPotential

/-!
# Finite-Horizon Two-Phase Stefan Volterra Bridge, Uniqueness, and Existence

Finite-horizon Volterra-to-classical bridge, subhorizon restriction, causal horizon invariance of
`phaseLayerTemp`, finite-horizon Volterra uniqueness, and finite-horizon Volterra existence on any
`[0, T]` by uniform step continuation reset at every step by the self-closing a priori barriers of
`TwoPhaseBarriers`, all proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.StefanProblem.phaseLayerTemp_congr_horizon`: causal horizon invariance of
  `phaseLayerTemp` for bounded `Ioc`-continuous densities.
* `PaperLib.StefanProblem.IsTwoPhaseVolterraPair.restrict`: restriction of a two-phase Volterra
  pair to any positive subhorizon `[0, T₁]`.
* `PaperLib.StefanProblem.IsTwoPhaseVolterraPair.toHorizonSol`: construction of a finite-horizon
  classical solution `IsTwoPhaseHorizonSol` from a two-phase Volterra pair.
* `PaperLib.StefanProblem.twoPhaseVolterraPair_unique`: finite-horizon uniqueness of two-phase
  Volterra pairs on `(0, T]` and `[0, T]`.
* `PaperLib.StefanProblem.exists_twoPhaseVolterraPair_horizon`: finite-horizon existence and
  uniqueness of a two-phase Volterra pair on `[0, T]` under Cannon–Primicerio hypotheses.

## References

* J. R. Cannon and M. Primicerio, *A two phase Stefan problem with flux boundary conditions*,
  Ann. Mat. Pura Appl. (4) **88** (1971), 193–205.
* J. R. Cannon, *The One-Dimensional Heat Equation*, Addison-Wesley, 1984.
* A. Fasano and M. Primicerio, *General free-boundary problems for the heat equation, I*,
  J. Math. Anal. Appl. **57** (1977), 694–723.
-/

public section

open Filter MeasureTheory Set Topology
open PaperLib.PDE

namespace PaperLib.StefanProblem

/-! ### 1. Causal Horizon Invariance, Subhorizon Restriction, and Classical Bridge -/

section VolterraBridge

private noncomputable def zeroAtZeroV (f : ℝ → ℝ) (τ : ℝ) : ℝ := if τ = 0 then 0 else f τ

private theorem curvePotential_zeroAtZeroV {T : ℝ} (hT : 0 ≤ T) (γ μ : ℝ → ℝ) (x t : ℝ) :
    curvePotential T γ (zeroAtZeroV μ) x t = curvePotential T γ μ x t := by
  rw [curvePotential_def, curvePotential_def, intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_of_le hT]
  exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by
    simp only [zeroAtZeroV, hτ.1.ne', ↓reduceIte]

/-- Causal horizon invariance of `phaseLayerTemp`: if `0 < α`, `0 < T₁ ≤ T₂`, `q` is continuous on
`[0, T₂]`, `r₁` and `r₂` are continuous and agree on `[0, T₁]`, and `v₁`, `v₂` are continuous and
bounded on `(0, T₁]`, `(0, T₂]` and agree on `(0, T₁]`, then `phaseLayerTemp` agrees at all
`t ∈ [0, T₁]`. -/
theorem phaseLayerTemp_congr_horizon {α T₁ T₂ r₀ Mv : ℝ} {u₀ q r₁ r₂ v₁ v₂ : ℝ → ℝ}
    (hα : 0 < α) (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂) (hMv : 0 ≤ Mv)
    (hq : ContinuousOn q (Set.Icc 0 T₂))
    (hr₁ : ContinuousOn r₁ (Set.Icc 0 T₁)) (hr₂ : ContinuousOn r₂ (Set.Icc 0 T₂))
    (hv₁_c : ContinuousOn v₁ (Set.Ioc 0 T₁)) (hv₂_c : ContinuousOn v₂ (Set.Ioc 0 T₂))
    (hv₁_b : ∀ τ ∈ Set.Ioc 0 T₁, |v₁ τ| ≤ Mv) (hv₂_b : ∀ τ ∈ Set.Ioc 0 T₂, |v₂ τ| ≤ Mv)
    (hr_eq : Set.EqOn r₁ r₂ (Set.Icc 0 T₁)) (hv_eq : Set.EqOn v₁ v₂ (Set.Ioc 0 T₁))
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T₁) :
    phaseLayerTemp α T₁ r₀ u₀ q r₁ v₁ x t = phaseLayerTemp α T₂ r₀ u₀ q r₂ v₂ x t := by
  have hT₂ : 0 < T₂ := hT₁.trans_le hT₁₂
  have hcomp : ∀ f : ℝ → ℝ, (fun σ ↦ zeroAtZeroV f (σ / α)) = zeroAtZeroV (fun σ ↦ f (σ / α)) :=
    fun f ↦ funext fun σ ↦ by simp only [zeroAtZeroV, div_eq_zero_iff, hα.ne', or_false]
  have hIcc₁ : MapsTo (fun σ : ℝ ↦ σ / α) (Set.Icc 0 (α * T₁)) (Set.Icc 0 T₁) := fun σ hσ ↦
    ⟨div_nonneg hσ.1 hα.le, (div_le_iff₀ hα).mpr (by linarith [hσ.2])⟩
  have hIcc₂ : MapsTo (fun σ : ℝ ↦ σ / α) (Set.Icc 0 (α * T₂)) (Set.Icc 0 T₂) := fun σ hσ ↦
    ⟨div_nonneg hσ.1 hα.le, (div_le_iff₀ hα).mpr (by linarith [hσ.2])⟩
  have hIoc₁ : MapsTo (fun σ : ℝ ↦ σ / α) (Set.Ioc 0 (α * T₁)) (Set.Ioc 0 T₁) := fun σ hσ ↦
    ⟨div_pos hσ.1 hα, (div_le_iff₀ hα).mpr (by linarith [hσ.2])⟩
  have hIoc₂ : MapsTo (fun σ : ℝ ↦ σ / α) (Set.Ioc 0 (α * T₂)) (Set.Ioc 0 T₂) := fun σ hσ ↦
    ⟨div_pos hσ.1 hα, (div_le_iff₀ hα).mpr (by linarith [hσ.2])⟩
  obtain ⟨τq, _, hmax_q⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT₂.le⟩
    (continuous_abs.comp_continuousOn hq)
  have hq_b : ∀ σ ∈ Set.Icc 0 (α * T₂), |q (σ / α)| ≤ |q τq| :=
    fun σ hσ ↦ isMaxOn_iff.mp hmax_q (σ / α) (hIcc₂ hσ)
  have hq_m₂ : AEStronglyMeasurable (fun σ ↦ q (σ / α)) (volume.restrict (Set.Ioc 0 (α * T₂))) :=
    ((hq.comp (continuous_id.div_const α).continuousOn hIcc₂).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hq_m₁ : AEStronglyMeasurable (fun σ ↦ q (σ / α)) (volume.restrict (Set.Ioc 0 (α * T₁))) :=
    hq_m₂.mono_set (Set.Ioc_subset_Ioc_right (mul_le_mul_of_nonneg_left hT₁₂ hα.le))
  have hv₁_m : AEStronglyMeasurable (fun σ ↦ zeroAtZeroV v₁ (σ / α))
      (volume.restrict (Set.Ioc 0 (α * T₁))) :=
    ((hv₁_c.congr (g := zeroAtZeroV v₁) fun τ hτ ↦ by
      simp only [zeroAtZeroV, hτ.1.ne', ↓reduceIte]).comp
      (continuous_id.div_const α).continuousOn hIoc₁).aestronglyMeasurable measurableSet_Ioc
  have hv₂_m : AEStronglyMeasurable (fun σ ↦ zeroAtZeroV v₂ (σ / α))
      (volume.restrict (Set.Ioc 0 (α * T₂))) :=
    ((hv₂_c.congr (g := zeroAtZeroV v₂) fun τ hτ ↦ by
      simp only [zeroAtZeroV, hτ.1.ne', ↓reduceIte]).comp
      (continuous_id.div_const α).continuousOn hIoc₂).aestronglyMeasurable measurableSet_Ioc
  have hv₁_b' : ∀ σ ∈ Set.Icc 0 (α * T₁), |zeroAtZeroV v₁ (σ / α)| ≤ Mv := fun σ hσ ↦ by
    rcases eq_or_lt_of_le hσ.1 with rfl | hpos
    · simp [zeroAtZeroV, hMv]
    · simp only [zeroAtZeroV, (div_pos hpos hα).ne', ↓reduceIte]
      exact hv₁_b (σ / α) (hIoc₁ ⟨hpos, hσ.2⟩)
  have hv₂_b' : ∀ σ ∈ Set.Icc 0 (α * T₂), |zeroAtZeroV v₂ (σ / α)| ≤ Mv := fun σ hσ ↦ by
    rcases eq_or_lt_of_le hσ.1 with rfl | hpos
    · simp [zeroAtZeroV, hMv]
    · simp only [zeroAtZeroV, (div_pos hpos hα).ne', ↓reduceIte]
      exact hv₂_b (σ / α) (hIoc₂ ⟨hpos, hσ.2⟩)
  have hzv_eq : Set.EqOn (fun σ ↦ zeroAtZeroV v₁ (σ / α)) (fun σ ↦ zeroAtZeroV v₂ (σ / α))
      (Set.Icc 0 (α * T₁)) := fun σ hσ ↦ by
    rcases eq_or_lt_of_le hσ.1 with rfl | hpos
    · simp [zeroAtZeroV]
    · simp only [zeroAtZeroV, (div_pos hpos hα).ne', ↓reduceIte]
      exact hv_eq (hIoc₁ ⟨hpos, hσ.2⟩)
  have hr₁_c' : ContinuousOn (fun σ ↦ r₁ (σ / α)) (Set.Icc 0 (α * T₁)) :=
    hr₁.comp (continuous_id.div_const α).continuousOn hIcc₁
  have hr₂_c' : ContinuousOn (fun σ ↦ r₂ (σ / α)) (Set.Icc 0 (α * T₂)) :=
    hr₂.comp (continuous_id.div_const α).continuousOn hIcc₂
  have hr_eq' : Set.EqOn (fun σ ↦ r₁ (σ / α)) (fun σ ↦ r₂ (σ / α)) (Set.Icc 0 (α * T₁)) :=
    fun σ hσ ↦ hr_eq (hIcc₁ hσ)
  have hαt : α * t ∈ Set.Icc 0 (α * T₁) :=
    ⟨mul_nonneg hα.le ht.1, mul_le_mul_of_nonneg_left ht.2 hα.le⟩
  have hαT₁₂ : α * T₁ ≤ α * T₂ := mul_le_mul_of_nonneg_left hT₁₂ hα.le
  rw [phaseLayerTemp_eq_stefanLayerTemp, phaseLayerTemp_eq_stefanLayerTemp,
    stefanLayerTemp_def, stefanLayerTemp_def,
    ← curvePotential_zeroAtZeroV (mul_nonneg hα.le hT₁.le) (fun σ ↦ r₁ (σ / α)),
    ← curvePotential_zeroAtZeroV (mul_nonneg hα.le hT₁.le) (fun σ ↦ -r₁ (σ / α)),
    ← curvePotential_zeroAtZeroV (mul_nonneg hα.le hT₂.le) (fun σ ↦ r₂ (σ / α)),
    ← curvePotential_zeroAtZeroV (mul_nonneg hα.le hT₂.le) (fun σ ↦ -r₂ (σ / α)),
    ← hcomp v₁, ← hcomp v₂]
  rw [curvePotential_congr_horizon (γ₁ := fun _ ↦ 0) (γ₂ := fun _ ↦ 0) hαT₁₂
      continuousOn_const continuousOn_const hq_m₁ hq_m₂
      (fun σ hσ ↦ hq_b σ ⟨hσ.1, hσ.2.trans hαT₁₂⟩) hq_b (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) x hαt,
    curvePotential_congr_horizon hαT₁₂ hr₁_c' hr₂_c' hv₁_m hv₂_m hv₁_b' hv₂_b' hr_eq' hzv_eq x hαt,
    curvePotential_congr_horizon (γ₁ := fun σ ↦ -r₁ (σ / α)) (γ₂ := fun σ ↦ -r₂ (σ / α)) hαT₁₂
      hr₁_c'.neg hr₂_c'.neg hv₁_m hv₂_m hv₁_b' hv₂_b'
      (fun σ hσ ↦ congrArg Neg.neg (hr_eq' hσ)) hzv_eq x hαt]

namespace IsTwoPhaseVolterraPair

/-- Restriction of a two-phase Volterra pair on `[0, T₂]` to any positive subhorizon `[0, T₁]`
(`0 < T₁ ≤ T₂`). -/
theorem restrict {T₁ T₂ : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f vl vs s : ℝ → ℝ} (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂)
    (hqc_cont : ContinuousOn q_c (Set.Icc 0 T₂)) (hqf_cont : ContinuousOn q_f (Set.Icc 0 T₂))
    (hp : IsTwoPhaseVolterraPair T₂ M s₀ Tl₀ Ts₀ q_c q_f vl vs s) :
    IsTwoPhaseVolterraPair T₁ M s₀ Tl₀ Ts₀ q_c q_f vl vs s := by
  obtain ⟨Mv, hMv, hvb⟩ := hp.densities_bdd
  have hs_lip2 : ∀ a ∈ Set.Icc 0 T₂, ∀ b ∈ Set.Icc 0 T₂,
      |s a - s b| ≤ ((M.liquidConductivity + M.solidConductivity) / M.latentHeatVol * Mv) *
        |a - b| := fun a ha b hb ↦ by
    rw [hp.curve_eq a ha, hp.curve_eq b hb]
    exact twoPhaseCurve_lip hp.vl_continuousOn hp.vs_continuousOn hvb a ha b hb
  have hsub_oc : Set.Ioc 0 T₁ ⊆ Set.Ioc 0 T₂ := Set.Ioc_subset_Ioc_right hT₁₂
  have hsub_cc : Set.Icc 0 T₁ ⊆ Set.Icc 0 T₂ := Set.Icc_subset_Icc_right hT₁₂
  refine ⟨hT₁, hp.vl_continuousOn.mono hsub_oc, hp.vs_continuousOn.mono hsub_oc,
    ⟨Mv, hMv, fun τ hτ ↦ hvb τ (hsub_oc hτ)⟩, fun t ht ↦ hp.curve_eq t (hsub_cc ht),
    fun t ht ↦ hp.interface_mem_Ioo t (hsub_cc ht), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hp.vl_volterra t (hsub_oc ht)]
    congr 1
    exact (phaseLayerTempX_congr_horizon M.liquidDiffusivity_pos hT₁ hT₁₂ hMv
      (hqc_cont.div_const _) (fun a ha b hb ↦ hs_lip2 a (hsub_cc ha) b (hsub_cc hb)) hs_lip2
      (hp.vl_continuousOn.mono hsub_oc) hp.vl_continuousOn
      (fun τ hτ ↦ (hvb τ (hsub_oc hτ)).1) (fun τ hτ ↦ (hvb τ hτ).1)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (s t) ⟨ht.1.le, ht.2⟩).symm
  · rw [hp.vs_volterra t (hsub_oc ht)]
    congr 1
    have hr_lip2 : ∀ a ∈ Set.Icc 0 T₂, ∀ b ∈ Set.Icc 0 T₂,
        |(M.domainLength - s a) - (M.domainLength - s b)| ≤
          ((M.liquidConductivity + M.solidConductivity) / M.latentHeatVol * Mv) * |a - b| :=
      fun a ha b hb ↦ by
        rw [show M.domainLength - s a - (M.domainLength - s b) = -(s a - s b) by ring, abs_neg]
        exact hs_lip2 a ha b hb
    exact (phaseLayerTempX_congr_horizon M.solidDiffusivity_pos hT₁ hT₁₂ hMv
      (hqf_cont.div_const _) (fun a ha b hb ↦ hr_lip2 a (hsub_cc ha) b (hsub_cc hb)) hr_lip2
      (hp.vs_continuousOn.mono hsub_oc) hp.vs_continuousOn
      (fun τ hτ ↦ (hvb τ (hsub_oc hτ)).2) (fun τ hτ ↦ (hvb τ hτ).2)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (M.domainLength - s t) ⟨ht.1.le, ht.2⟩).symm

/-- Bridge from a finite-horizon two-phase Volterra pair `(vl, vs, s)` to a finite-horizon
classical solution `IsTwoPhaseHorizonSol` given explicitly by the liquid and reflected-solid
layer potentials, together with exact interface normal-derivative identities `vl` and `vs`. -/
theorem toHorizonSol {T : ℝ} {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f vl vs s : ℝ → ℝ}
    (hp : IsTwoPhaseVolterraPair T M s₀ Tl₀ Ts₀ q_c q_f vl vs s)
    (hTl₀_cont : ContinuousOn Tl₀ (Set.Icc 0 s₀)) (hTl₀_s₀ : Tl₀ s₀ = M.meltingTemp)
    (hTs₀_cont : ContinuousOn Ts₀ (Set.Icc s₀ M.domainLength)) (hTs₀_s₀ : Ts₀ s₀ = M.meltingTemp)
    (hqc_cont : ContinuousOn q_c (Set.Icc 0 T)) (hqf_cont : ContinuousOn q_f (Set.Icc 0 T)) :
    let ul := phaseLayerTemp M.liquidDiffusivity T s₀ (fun x ↦ Tl₀ x - M.meltingTemp)
      (fun τ ↦ q_c τ / M.liquidConductivity) s vl
    let us := phaseLayerTemp M.solidDiffusivity T (M.domainLength - s₀)
      (fun y ↦ M.meltingTemp - Ts₀ (M.domainLength - y))
      (fun τ ↦ q_f τ / M.solidConductivity) (fun τ ↦ M.domainLength - s τ) vs
    let Tl : ℝ → ℝ → ℝ := fun x t ↦ M.meltingTemp + ul x t
    let Ts : ℝ → ℝ → ℝ := fun x t ↦ M.meltingTemp - us (M.domainLength - x) t
    IsTwoPhaseHorizonSol T M s₀ Tl₀ Ts₀ q_c q_f Tl Ts s ∧
      (∀ t ∈ Set.Ioc 0 T, derivWithin (fun y ↦ Tl y t) (Set.Icc 0 (s t)) (s t) = vl t) ∧
      (∀ t ∈ Set.Ioc 0 T,
        derivWithin (fun y ↦ Ts y t) (Set.Icc (s t) M.domainLength) (s t) = vs t) := by
  dsimp only
  obtain ⟨Mv, hMv, hvb⟩ := hp.densities_bdd
  have hT := hp.T_pos
  have hs0 : s 0 = s₀ := by rw [hp.curve_eq 0 ⟨le_rfl, hT.le⟩, twoPhaseCurve_zero]
  have hs₀_Ioo : s₀ ∈ Set.Ioo 0 M.domainLength := hs0 ▸ hp.interface_mem_Ioo 0 ⟨le_rfl, hT.le⟩
  set Ls : ℝ := (M.liquidConductivity + M.solidConductivity) / M.latentHeatVol * Mv
  have hLs_nn : 0 ≤ Ls := by
    have := M.liquidConductivity_pos; have := M.solidConductivity_pos
    have := M.latentHeatVol_pos; positivity
  have hs_lip : ∀ a ∈ Set.Icc 0 T, ∀ b ∈ Set.Icc 0 T, |s a - s b| ≤ Ls * |a - b| := by
    intro a ha b hb; rw [hp.curve_eq a ha, hp.curve_eq b hb]
    exact twoPhaseCurve_lip hp.vl_continuousOn hp.vs_continuousOn hvb a ha b hb
  have hr_lip : ∀ a ∈ Set.Icc 0 T, ∀ b ∈ Set.Icc 0 T,
      |(M.domainLength - s a) - (M.domainLength - s b)| ≤ Ls * |a - b| := fun a ha b hb ↦ by
    rw [show M.domainLength - s a - (M.domainLength - s b) = -(s a - s b) by ring, abs_neg]
    exact hs_lip a ha b hb
  set Mv' : ℝ := max Mv (max |vl 0| |vs 0|)
  have hvl_b' : ∀ τ ∈ Set.Icc 0 T, |vl τ| ≤ Mv' := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.1 with rfl | hpos
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (hvb τ ⟨hpos, hτ.2⟩).1.trans (le_max_left _ _)
  have hvs_b' : ∀ τ ∈ Set.Icc 0 T, |vs τ| ≤ Mv' := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.1 with rfl | hpos
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact (hvb τ ⟨hpos, hτ.2⟩).2.trans (le_max_left _ _)
  have hul0_c : ContinuousOn (fun x ↦ Tl₀ x - M.meltingTemp) (Set.Icc 0 s₀) :=
    hTl₀_cont.sub continuousOn_const
  have hus0_c : ContinuousOn (fun y ↦ M.meltingTemp - Ts₀ (M.domainLength - y))
      (Set.Icc 0 (M.domainLength - s₀)) :=
    continuousOn_const.sub (hTs₀_cont.comp
      (by fun_prop : ContinuousOn (fun y : ℝ ↦ M.domainLength - y) _)
      fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  have hl_tr := phaseLayerTemp_boundary_traces M.liquidDiffusivity_pos hT hs₀_Ioo.1 hul0_c
    (by simp [hTl₀_s₀]) (hqc_cont.div_const _) hs_lip (fun t ht ↦ (hp.interface_mem_Ioo t ht).1)
    hp.vl_continuousOn hvl_b' hp.vl_volterra
  have hl_ext := phaseLayerTemp_eq_zero_of_ge M.liquidDiffusivity_pos hT hs₀_Ioo.1 hul0_c
    (by simp [hTl₀_s₀]) (hqc_cont.div_const _) hs_lip hs0
    (fun t ht ↦ (hp.interface_mem_Ioo t ht).1) hp.vl_continuousOn hvl_b' hp.vl_volterra
  have hs_tr := phaseLayerTemp_boundary_traces M.solidDiffusivity_pos hT
    (sub_pos.mpr hs₀_Ioo.2) hus0_c (by simp [hTs₀_s₀]) (hqf_cont.div_const _) hr_lip
    (fun t ht ↦ sub_pos.mpr (hp.interface_mem_Ioo t ht).2) hp.vs_continuousOn hvs_b' hp.vs_volterra
  have hs_ext := phaseLayerTemp_eq_zero_of_ge M.solidDiffusivity_pos hT
    (sub_pos.mpr hs₀_Ioo.2) hus0_c (by simp [hTs₀_s₀]) (hqf_cont.div_const _) hr_lip
    (by rw [hs0]) (fun t ht ↦ sub_pos.mpr (hp.interface_mem_Ioo t ht).2)
    hp.vs_continuousOn hvs_b' hp.vs_volterra
  set ul := phaseLayerTemp M.liquidDiffusivity T s₀ (fun x ↦ Tl₀ x - M.meltingTemp)
    (fun τ ↦ q_c τ / M.liquidConductivity) s vl
  set ulX := phaseLayerTempX M.liquidDiffusivity T s₀ (fun x ↦ Tl₀ x - M.meltingTemp)
    (fun τ ↦ q_c τ / M.liquidConductivity) s vl
  set ulXX := phaseLayerTempXX M.liquidDiffusivity T s₀ (fun x ↦ Tl₀ x - M.meltingTemp)
    (fun τ ↦ q_c τ / M.liquidConductivity) s vl
  set us := phaseLayerTemp M.solidDiffusivity T (M.domainLength - s₀)
    (fun y ↦ M.meltingTemp - Ts₀ (M.domainLength - y))
    (fun τ ↦ q_f τ / M.solidConductivity) (fun τ ↦ M.domainLength - s τ) vs
  set usX := phaseLayerTempX M.solidDiffusivity T (M.domainLength - s₀)
    (fun y ↦ M.meltingTemp - Ts₀ (M.domainLength - y))
    (fun τ ↦ q_f τ / M.solidConductivity) (fun τ ↦ M.domainLength - s τ) vs
  set usXX := phaseLayerTempXX M.solidDiffusivity T (M.domainLength - s₀)
    (fun y ↦ M.meltingTemp - Ts₀ (M.domainLength - y))
    (fun τ ↦ q_f τ / M.solidConductivity) (fun τ ↦ M.domainLength - s τ) vs
  let Tl : ℝ → ℝ → ℝ := fun x t ↦ M.meltingTemp + ul x t
  let Ts : ℝ → ℝ → ℝ := fun x t ↦ M.meltingTemp - us (M.domainLength - x) t
  have hTl_dw : ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Set.Icc 0 (s t),
      HasDerivWithinAt (fun y ↦ Tl y t)
        (derivWithin (fun y ↦ ul y t) (Set.Icc 0 (s t)) x) (Set.Icc 0 (s t)) x := fun t ht x hx ↦
    (hl_tr.2.2.2.2.2.1 t ht x hx).hasDerivWithinAt.const_add M.meltingTemp
  have hTl_dw_eq : ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Set.Icc 0 (s t),
      derivWithin (fun y ↦ Tl y t) (Set.Icc 0 (s t)) x =
        derivWithin (fun y ↦ ul y t) (Set.Icc 0 (s t)) x := fun t ht x hx ↦
    (hTl_dw t ht x hx).derivWithin
      (uniqueDiffOn_Icc (hp.interface_mem_Ioo t ⟨ht.1.le, ht.2⟩).1 x hx)
  have hrefl : ∀ x : ℝ, HasDerivAt (fun y ↦ M.domainLength - y) (-1) x := fun x ↦
    ((hasDerivAt_const x M.domainLength).sub (hasDerivAt_id' x)).congr_deriv (zero_sub 1)
  have hTs_dw : ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Set.Icc (s t) M.domainLength,
      HasDerivWithinAt (fun y ↦ Ts y t)
        (derivWithin (fun z ↦ us z t) (Set.Icc 0 (M.domainLength - s t)) (M.domainLength - x))
        (Set.Icc (s t) M.domainLength) x := fun t ht x hx ↦
    ((hasDerivWithinAt_const x (Set.Icc (s t) M.domainLength) M.meltingTemp).sub
      ((hs_tr.2.2.2.2.2.1 t ht (M.domainLength - x)
        ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩).hasDerivWithinAt.comp x
        (hrefl x).hasDerivWithinAt fun _ hz ↦ ⟨by linarith [hz.2], by linarith [hz.1]⟩)).congr_deriv
      (by ring)
  have hTs_dw_eq : ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Set.Icc (s t) M.domainLength,
      derivWithin (fun y ↦ Ts y t) (Set.Icc (s t) M.domainLength) x =
        derivWithin (fun z ↦ us z t) (Set.Icc 0 (M.domainLength - s t)) (M.domainLength - x) :=
    fun t ht x hx ↦
      (hTs_dw t ht x hx).derivWithin
        (uniqueDiffOn_Icc (hp.interface_mem_Ioo t ⟨ht.1.le, ht.2⟩).2 x hx)
  have hvl_eq : ∀ t ∈ Set.Ioc 0 T, derivWithin (fun y ↦ Tl y t) (Set.Icc 0 (s t)) (s t) = vl t :=
    fun t ht ↦ by
      rw [hTl_dw_eq t ht (s t) (right_mem_Icc.mpr (hp.interface_mem_Ioo t ⟨ht.1.le, ht.2⟩).1.le),
        hl_tr.2.2.2.2.2.2.2.2 t ht]
  have hvs_eq : ∀ t ∈ Set.Ioc 0 T,
      derivWithin (fun y ↦ Ts y t) (Set.Icc (s t) M.domainLength) (s t) = vs t := fun t ht ↦ by
    rw [hTs_dw_eq t ht (s t) (left_mem_Icc.mpr (hp.interface_mem_Ioo t ⟨ht.1.le, ht.2⟩).2.le),
      hs_tr.2.2.2.2.2.2.2.2 t ht]
  have hTl_dx : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 (s t),
      HasDerivAt (fun y ↦ Tl y t) (ulX x t) x := fun t ht x hx ↦
    (hl_tr.2.2.2.2.1 t ⟨ht.1, ht.2.le⟩ x hx).1.const_add M.meltingTemp
  have hTl_dxx : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 (s t),
      HasDerivAt (deriv (fun y ↦ Tl y t)) (ulXX x t) x := fun t ht x hx ↦
    (hl_tr.2.2.2.2.1 t ⟨ht.1, ht.2.le⟩ x hx).2.1.congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact (hTl_dx t ht y hy).deriv
  have hTl_dt : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 (s t),
      HasDerivAt (fun τ ↦ Tl x τ) (M.liquidDiffusivity * ulXX x t) t := fun t ht x hx ↦
    (hl_tr.2.2.2.2.1 t ⟨ht.1, ht.2.le⟩ x hx).2.2.const_add M.meltingTemp
  have hTs_dx : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo (s t) M.domainLength,
      HasDerivAt (fun y ↦ Ts y t) (usX (M.domainLength - x) t) x := fun t ht x hx ↦
    ((hasDerivAt_const x M.meltingTemp).sub ((hs_tr.2.2.2.2.1 t ⟨ht.1, ht.2.le⟩ (M.domainLength - x)
      ⟨sub_pos.mpr hx.2, by linarith [hx.1]⟩).1.comp x (hrefl x))).congr_deriv (by ring)
  have hTs_dxx : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo (s t) M.domainLength,
      HasDerivAt (deriv (fun y ↦ Ts y t)) (-usXX (M.domainLength - x) t) x := fun t ht x hx ↦
    (((hs_tr.2.2.2.2.1 t ⟨ht.1, ht.2.le⟩ (M.domainLength - x)
      ⟨sub_pos.mpr hx.2, by linarith [hx.1]⟩).2.1.comp x (hrefl x)).congr_deriv
      (by ring)).congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact (hTs_dx t ht y hy).deriv
  have hTs_dt : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo (s t) M.domainLength,
      HasDerivAt (fun τ ↦ Ts x τ) (-(M.solidDiffusivity * usXX (M.domainLength - x) t)) t :=
    fun t ht x hx ↦
      ((hasDerivAt_const t M.meltingTemp).sub (hs_tr.2.2.2.2.1 t ⟨ht.1, ht.2.le⟩
        (M.domainLength - x) ⟨sub_pos.mpr hx.2, by linarith [hx.1]⟩).2.2).congr_deriv (zero_sub _)
  have hrefl_c : Continuous fun p : ℝ × ℝ ↦ (M.domainLength - p.1, p.2) := by fun_prop
  have hsol : IsTwoPhaseHorizonSol T M s₀ Tl₀ Ts₀ q_c q_f Tl Ts s := {
    T_pos := hT
    interface_init := hs0
    interface_mem_Ioo := hp.interface_mem_Ioo
    interface_continuousOn := continuousOn_of_lipschitz_Icc hs_lip
    interface_locally_lipschitz := fun a b ha _ hb ↦
      ⟨⟨Ls, hLs_nn⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
        rw [Real.dist_eq, Real.dist_eq]
        exact hs_lip x ⟨ha.le.trans hx.1, hx.2.trans hb⟩ y ⟨ha.le.trans hy.1, hy.2.trans hb⟩⟩
    interface_hasDerivWithinAt := fun t ht ↦ by
      rw [hvl_eq t ht, hvs_eq t ht]
      exact (twoPhaseCurve_hasDerivWithinAt hp.vl_continuousOn hp.vs_continuousOn hvb ht).congr
        hp.curve_eq (hp.curve_eq t ⟨ht.1.le, ht.2⟩)
    liquid_continuousOn := by
      refine (continuousOn_const.add (hl_tr.1.mono ?_)).congr fun _ _ ↦ rfl
      exact fun p hp ↦ ⟨trivial, hp.1⟩
    liquid_init := fun x hx ↦ by change M.meltingTemp + ul x 0 = Tl₀ x; rw [hl_tr.2.1 x hx]; ring
    liquid_interface := fun t ht ↦ by
      change M.meltingTemp + ul (s t) t = M.meltingTemp
      rw [hl_ext t ⟨ht.1.le, ht.2⟩ (s t) le_rfl, add_zero]
    liquid_diff_space_interior := fun t ht x hx ↦ (hTl_dx t ht x hx).differentiableAt
    liquid_diff2_space_interior := fun t ht x hx ↦ (hTl_dxx t ht x hx).differentiableAt
    liquid_diff_time_interior := fun t ht x hx ↦ (hTl_dt t ht x hx).differentiableAt
    liquid_deriv_space_continuousOn_interior := by
      refine (hl_tr.2.2.1.mono ?_).congr fun p hp ↦ (hTl_dx p.2 hp.1 p.1 hp.2).deriv
      exact fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.le⟩, hp.2⟩
    liquid_deriv2_space_continuousOn_interior := by
      refine (hl_tr.2.2.2.1.mono ?_).congr fun p hp ↦ (hTl_dxx p.2 hp.1 p.1 hp.2).deriv
      exact fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.le⟩, hp.2⟩
    liquid_deriv_time_continuousOn_interior := by
      refine (continuousOn_const.mul (hl_tr.2.2.2.1.mono ?_)).congr fun p hp ↦
        (hTl_dt p.2 hp.1 p.1 hp.2).deriv
      exact fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.le⟩, hp.2⟩
    liquid_heat_eq := fun t ht x hx ↦ by
      rw [(hTl_dt t ht x hx).deriv, (hTl_dxx t ht x hx).deriv]
    liquid_diffOn_space := fun t ht x hx ↦ (hTl_dw t ht x hx).differentiableWithinAt
    liquid_derivWithin_space_continuousOn := hl_tr.2.2.2.2.2.2.1.congr fun p hp ↦
      hTl_dw_eq p.2 hp.1 p.1 hp.2
    liquid_left_neumann := fun t ht ↦ by
      rw [hTl_dw_eq t ht 0 (left_mem_Icc.mpr (hp.interface_mem_Ioo t ⟨ht.1.le, ht.2⟩).1.le),
        hl_tr.2.2.2.2.2.2.2.1 t ht, neg_div]
    solid_continuousOn := by
      refine (continuousOn_const.sub (hs_tr.1.comp hrefl_c.continuousOn ?_)).congr fun _ _ ↦ rfl
      exact fun p hp ↦ ⟨trivial, hp.1⟩
    solid_init := fun x hx ↦ by
      change M.meltingTemp - us (M.domainLength - x) 0 = Ts₀ x
      rw [hs_tr.2.1 (M.domainLength - x) ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩,
        sub_sub_cancel, sub_sub_cancel]
    solid_interface := fun t ht ↦ by
      change M.meltingTemp - us (M.domainLength - s t) t = M.meltingTemp
      rw [hs_ext t ⟨ht.1.le, ht.2⟩ (M.domainLength - s t) le_rfl, sub_zero]
    solid_diff_space_interior := fun t ht x hx ↦ (hTs_dx t ht x hx).differentiableAt
    solid_diff2_space_interior := fun t ht x hx ↦ (hTs_dxx t ht x hx).differentiableAt
    solid_diff_time_interior := fun t ht x hx ↦ (hTs_dt t ht x hx).differentiableAt
    solid_deriv_space_continuousOn_interior := by
      refine (hs_tr.2.2.1.comp hrefl_c.continuousOn ?_).congr fun p hp ↦
        (hTs_dx p.2 hp.1 p.1 hp.2).deriv
      exact fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.le⟩, sub_pos.mpr hp.2.2, by linarith [hp.2.1]⟩
    solid_deriv2_space_continuousOn_interior := by
      refine ((hs_tr.2.2.2.1.comp hrefl_c.continuousOn ?_).neg).congr fun p hp ↦
        (hTs_dxx p.2 hp.1 p.1 hp.2).deriv
      exact fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.le⟩, sub_pos.mpr hp.2.2, by linarith [hp.2.1]⟩
    solid_deriv_time_continuousOn_interior := by
      refine ((continuousOn_const.mul (hs_tr.2.2.2.1.comp hrefl_c.continuousOn ?_)).neg).congr
        fun p hp ↦ (hTs_dt p.2 hp.1 p.1 hp.2).deriv
      exact fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.le⟩, sub_pos.mpr hp.2.2, by linarith [hp.2.1]⟩
    solid_heat_eq := fun t ht x hx ↦ by
      rw [(hTs_dt t ht x hx).deriv, (hTs_dxx t ht x hx).deriv]; ring
    solid_diffOn_space := fun t ht x hx ↦ (hTs_dw t ht x hx).differentiableWithinAt
    solid_derivWithin_space_continuousOn := by
      refine (hs_tr.2.2.2.2.2.2.1.comp hrefl_c.continuousOn ?_).congr fun p hp ↦
        hTs_dw_eq p.2 hp.1 p.1 hp.2
      exact fun p hp ↦ ⟨hp.1, sub_nonneg.mpr hp.2.2, by linarith [hp.2.1]⟩
    solid_right_neumann := fun t ht ↦ by
      rw [hTs_dw_eq t ht M.domainLength
        (right_mem_Icc.mpr (hp.interface_mem_Ioo t ⟨ht.1.le, ht.2⟩).2.le),
        sub_self, hs_tr.2.2.2.2.2.2.2.1 t ht, neg_div]
  }
  exact ⟨hsol, hvl_eq, hvs_eq⟩

end IsTwoPhaseVolterraPair

end VolterraBridge

/-! ### 2. Finite-Horizon Uniqueness of Two-Phase Volterra Pairs -/

section VolterraUniqueness

/-- Finite-horizon uniqueness of two-phase Volterra pairs: any two `IsTwoPhaseVolterraPair`
triples `(vl₁, vs₁, s₁)` and `(vl₂, vs₂, s₂)` on `[0, T]` for linearly bounded continuous initial
data and continuous boundary fluxes agree on `(0, T]` and `[0, T]`. -/
theorem twoPhaseVolterraPair_unique {T M₀ C₀ : ℝ}
    {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f vl₁ vs₁ s₁ vl₂ vs₂ s₂ : ℝ → ℝ}
    (hs₀ : s₀ ∈ Set.Ioo 0 M.domainLength) (hM₀ : 0 ≤ M₀) (hC₀ : 0 ≤ C₀)
    (hTl₀_cont : ContinuousOn Tl₀ (Set.Icc 0 s₀))
    (hTl₀_bdd : ∀ x ∈ Set.Icc 0 s₀,
      0 ≤ Tl₀ x - M.meltingTemp ∧ Tl₀ x - M.meltingTemp ≤ M₀ ∧
        Tl₀ x - M.meltingTemp ≤ C₀ * (s₀ - x))
    (hTs₀_cont : ContinuousOn Ts₀ (Set.Icc s₀ M.domainLength))
    (hTs₀_bdd : ∀ y ∈ Set.Icc 0 (M.domainLength - s₀),
      0 ≤ M.meltingTemp - Ts₀ (M.domainLength - y) ∧
        M.meltingTemp - Ts₀ (M.domainLength - y) ≤ M₀ ∧
        M.meltingTemp - Ts₀ (M.domainLength - y) ≤ C₀ * (M.domainLength - s₀ - y))
    (hqc_cont : ContinuousOn q_c (Set.Icc 0 T)) (hqf_cont : ContinuousOn q_f (Set.Icc 0 T))
    (hp₁ : IsTwoPhaseVolterraPair T M s₀ Tl₀ Ts₀ q_c q_f vl₁ vs₁ s₁)
    (hp₂ : IsTwoPhaseVolterraPair T M s₀ Tl₀ Ts₀ q_c q_f vl₂ vs₂ s₂) :
    Set.EqOn vl₁ vl₂ (Set.Ioc 0 T) ∧ Set.EqOn vs₁ vs₂ (Set.Ioc 0 T) ∧
      Set.EqOn s₁ s₂ (Set.Icc 0 T) := by
  have hT := hp₁.T_pos
  obtain ⟨Mv₁, hMv₁, hvb₁⟩ := hp₁.densities_bdd
  obtain ⟨Mv₂, _, hvb₂⟩ := hp₂.densities_bdd
  set Mb := max Mv₁ Mv₂
  have hMb : 0 ≤ Mb := hMv₁.trans (le_max_left _ _)
  have hvb₁' : ∀ τ ∈ Set.Ioc 0 T, |vl₁ τ| ≤ Mb ∧ |vs₁ τ| ≤ Mb := fun τ hτ ↦
    ⟨(hvb₁ τ hτ).1.trans (le_max_left _ _), (hvb₁ τ hτ).2.trans (le_max_left _ _)⟩
  have hvb₂' : ∀ τ ∈ Set.Ioc 0 T, |vl₂ τ| ≤ Mb ∧ |vs₂ τ| ≤ Mb := fun τ hτ ↦
    ⟨(hvb₂ τ hτ).1.trans (le_max_right _ _), (hvb₂ τ hτ).2.trans (le_max_right _ _)⟩
  obtain ⟨τc, _, hmax_c⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩
    (continuous_abs.comp_continuousOn hqc_cont)
  obtain ⟨τf, _, hmax_f⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩
    (continuous_abs.comp_continuousOn hqf_cont)
  set Mq := max |q_c τc| |q_f τf|
  have hMq : 0 ≤ Mq := (abs_nonneg _).trans (le_max_left _ _)
  have hs₁_c : ContinuousOn s₁ (Set.Icc 0 T) :=
    (continuousOn_of_lipschitz_Icc (twoPhaseCurve_lip (M := M) (s₀ := s₀)
      hp₁.vl_continuousOn hp₁.vs_continuousOn hvb₁')).congr hp₁.curve_eq
  have hs₂_c : ContinuousOn s₂ (Set.Icc 0 T) :=
    (continuousOn_of_lipschitz_Icc (twoPhaseCurve_lip (M := M) (s₀ := s₀)
      hp₂.vl_continuousOn hp₂.vs_continuousOn hvb₂')).congr hp₂.curve_eq
  obtain ⟨t1, ht1, hmin1⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT.le⟩ hs₁_c
  obtain ⟨t2, ht2, hmax1⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩ hs₁_c
  obtain ⟨t3, ht3, hmin2⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT.le⟩ hs₂_c
  obtain ⟨t4, ht4, hmax2⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩ hs₂_c
  set σ₀ := min (min (s₁ t1) (M.domainLength - s₁ t2)) (min (s₂ t3) (M.domainLength - s₂ t4))
  have hσ₀ : 0 < σ₀ := lt_min
    (lt_min (hp₁.interface_mem_Ioo t1 ht1).1 (sub_pos.mpr (hp₁.interface_mem_Ioo t2 ht2).2))
    (lt_min (hp₂.interface_mem_Ioo t3 ht3).1 (sub_pos.mpr (hp₂.interface_mem_Ioo t4 ht4).2))
  obtain ⟨C_lip, hC_pos, hC_lip⟩ := abs_twoPhaseVolterraStepOp_sub_le hT hs₀ hM₀ hC₀ hMq hMb hσ₀
    hTl₀_cont hTl₀_bdd hTs₀_cont hTs₀_bdd hqc_cont hqf_cont
    (fun τ hτ ↦ (isMaxOn_iff.mp hmax_c τ hτ).trans (le_max_left _ _))
    (fun τ hτ ↦ (isMaxOn_iff.mp hmax_f τ hτ).trans (le_max_right _ _))
  set Δ := min 1 ((1 / (2 * C_lip)) ^ 2)
  have hΔ_pos : 0 < Δ := lt_min one_pos (by positivity)
  have hstep : ∀ t₀ : ℝ, 0 ≤ t₀ → t₀ ≤ T →
      (∀ τ ∈ Set.Ioc 0 t₀, vl₁ τ = vl₂ τ ∧ vs₁ τ = vs₂ τ) →
      ∀ τ ∈ Set.Ioc 0 (min T (t₀ + Δ)), vl₁ τ = vl₂ τ ∧ vs₁ τ = vs₂ τ := by
    intro t₀ ht₀ _ hprev
    set t₁ := min T (t₀ + Δ)
    rcases le_or_gt t₁ t₀ with hle | hlt
    · exact fun τ hτ ↦ hprev τ ⟨hτ.1, hτ.2.trans hle⟩
    · have ht₁_pos : 0 < t₁ := ht₀.trans_lt hlt
      have ht₁T : t₁ ≤ T := min_le_left _ _
      have hδ1 : t₁ - t₀ ≤ 1 := by
        have := min_le_right T (t₀ + Δ); have := min_le_left (1 : ℝ) ((1 / (2 * C_lip)) ^ 2)
        linarith
      have hsq : C_lip * Real.sqrt (t₁ - t₀) ≤ 1 / 2 := by
        have h1 : t₁ - t₀ ≤ (1 / (2 * C_lip)) ^ 2 := by
          have := min_le_right T (t₀ + Δ); have := min_le_right (1 : ℝ) ((1 / (2 * C_lip)) ^ 2)
          linarith
        have h2 : Real.sqrt (t₁ - t₀) ≤ 1 / (2 * C_lip) :=
          (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
        calc C_lip * Real.sqrt (t₁ - t₀) ≤ C_lip * (1 / (2 * C_lip)) :=
              mul_le_mul_of_nonneg_left h2 hC_pos.le
          _ = 1 / 2 := by field_simp [hC_pos.ne']
      let S := (fun τ ↦ max |vl₁ τ - vl₂ τ| |vs₁ τ - vs₂ τ|) '' Set.Ioc t₀ t₁
      have hS_ne : S.Nonempty := ⟨_, t₁, ⟨hlt, le_rfl⟩, rfl⟩
      have hS_bdd : BddAbove S := ⟨2 * Mb, by
        rintro _ ⟨τ, hτ, rfl⟩
        have hτT : τ ∈ Set.Ioc 0 T := ⟨ht₀.trans_lt hτ.1, hτ.2.trans ht₁T⟩
        exact max_le ((abs_sub _ _).trans (by linarith [(hvb₁' τ hτT).1, (hvb₂' τ hτT).1]))
          ((abs_sub _ _).trans (by linarith [(hvb₁' τ hτT).2, (hvb₂' τ hτT).2]))⟩
      set D := sSup S
      have hD_nn : 0 ≤ D := le_trans (le_max_of_le_left (abs_nonneg _))
        (le_csSup hS_bdd ⟨t₁, ⟨hlt, le_rfl⟩, rfl⟩)
      have hD_tail : ∀ τ ∈ Set.Ioc t₀ t₁, |vl₁ τ - vl₂ τ| ≤ D ∧ |vs₁ τ - vs₂ τ| ≤ D := fun τ hτ ↦
        max_le_iff.mp (le_csSup hS_bdd ⟨τ, hτ, rfl⟩)
      have hp₁_r := hp₁.restrict ht₁_pos ht₁T hqc_cont hqf_cont
      have hp₂_r := hp₂.restrict ht₁_pos ht₁T hqc_cont hqf_cont
      have heq_op : ∀ t ∈ Set.Ioc t₀ t₁,
          let F₁ := twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f vl₁ vs₁
          let F₂ := twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f vl₂ vs₂
          F₁.1 t = vl₁ t ∧ F₁.2 t = vs₁ t ∧ F₂.1 t = vl₂ t ∧ F₂.2 t = vs₂ t := fun t ht ↦ by
        dsimp only
        rw [twoPhaseVolterraStepOp_fst, twoPhaseVolterraStepOp_snd,
          twoPhaseVolterraStepOp_fst, twoPhaseVolterraStepOp_snd]
        have ht_oc : t ∈ Set.Ioc 0 t₁ := ⟨ht₀.trans_lt ht.1, ht.2⟩
        have ht_cc : t ∈ Set.Icc 0 t₁ := ⟨ht_oc.1.le, ht_oc.2⟩
        have hqc₁ := (hqc_cont.mono (Set.Icc_subset_Icc_right ht₁T)).div_const M.liquidConductivity
        have hqf₁ := (hqf_cont.mono (Set.Icc_subset_Icc_right ht₁T)).div_const M.solidConductivity
        have hlip1 := twoPhaseCurve_lip (M := M) (s₀ := s₀) hp₁_r.vl_continuousOn
          hp₁_r.vs_continuousOn (fun τ hτ ↦ hvb₁' τ ⟨hτ.1, hτ.2.trans ht₁T⟩)
        have hlip2 := twoPhaseCurve_lip (M := M) (s₀ := s₀) hp₂_r.vl_continuousOn
          hp₂_r.vs_continuousOn (fun τ hτ ↦ hvb₂' τ ⟨hτ.1, hτ.2.trans ht₁T⟩)
        have h1l := phaseLayerTempX_congr_horizon (r₀ := s₀) (u₀ := fun x ↦ Tl₀ x - M.meltingTemp)
          M.liquidDiffusivity_pos ht₁_pos le_rfl hMb hqc₁ hlip1
          (fun a ha b hb ↦ by rw [hp₁_r.curve_eq a ha, hp₁_r.curve_eq b hb]; exact hlip1 a ha b hb)
          hp₁_r.vl_continuousOn hp₁_r.vl_continuousOn
          (fun τ hτ ↦ (hvb₁' τ ⟨hτ.1, hτ.2.trans ht₁T⟩).1)
          (fun τ hτ ↦ (hvb₁' τ ⟨hτ.1, hτ.2.trans ht₁T⟩).1)
          (fun τ hτ ↦ (hp₁_r.curve_eq τ hτ).symm) (fun _ _ ↦ rfl) (s₁ t) ht_cc
        have h1s := phaseLayerTempX_congr_horizon (r₀ := M.domainLength - s₀)
          (u₀ := fun y ↦ M.meltingTemp - Ts₀ (M.domainLength - y))
          (r₁ := fun τ ↦ M.domainLength - twoPhaseCurve M s₀ vl₁ vs₁ τ)
          (r₂ := fun τ ↦ M.domainLength - s₁ τ)
          M.solidDiffusivity_pos ht₁_pos le_rfl hMb hqf₁
          (fun a ha b hb ↦ by
            rw [show M.domainLength - twoPhaseCurve M s₀ vl₁ vs₁ a -
              (M.domainLength - twoPhaseCurve M s₀ vl₁ vs₁ b) =
              -(twoPhaseCurve M s₀ vl₁ vs₁ a - twoPhaseCurve M s₀ vl₁ vs₁ b) by ring, abs_neg]
            exact hlip1 a ha b hb)
          (fun a ha b hb ↦ by
            rw [hp₁_r.curve_eq a ha, hp₁_r.curve_eq b hb,
              show M.domainLength - twoPhaseCurve M s₀ vl₁ vs₁ a -
              (M.domainLength - twoPhaseCurve M s₀ vl₁ vs₁ b) =
              -(twoPhaseCurve M s₀ vl₁ vs₁ a - twoPhaseCurve M s₀ vl₁ vs₁ b) by ring, abs_neg]
            exact hlip1 a ha b hb)
          hp₁_r.vs_continuousOn hp₁_r.vs_continuousOn
          (fun τ hτ ↦ (hvb₁' τ ⟨hτ.1, hτ.2.trans ht₁T⟩).2)
          (fun τ hτ ↦ (hvb₁' τ ⟨hτ.1, hτ.2.trans ht₁T⟩).2)
          (fun τ hτ ↦ by dsimp only; rw [hp₁_r.curve_eq τ hτ]) (fun _ _ ↦ rfl)
          (M.domainLength - s₁ t) ht_cc
        have h2l := phaseLayerTempX_congr_horizon (r₀ := s₀) (u₀ := fun x ↦ Tl₀ x - M.meltingTemp)
          M.liquidDiffusivity_pos ht₁_pos le_rfl hMb hqc₁ hlip2
          (fun a ha b hb ↦ by rw [hp₂_r.curve_eq a ha, hp₂_r.curve_eq b hb]; exact hlip2 a ha b hb)
          hp₂_r.vl_continuousOn hp₂_r.vl_continuousOn
          (fun τ hτ ↦ (hvb₂' τ ⟨hτ.1, hτ.2.trans ht₁T⟩).1)
          (fun τ hτ ↦ (hvb₂' τ ⟨hτ.1, hτ.2.trans ht₁T⟩).1)
          (fun τ hτ ↦ (hp₂_r.curve_eq τ hτ).symm) (fun _ _ ↦ rfl) (s₂ t) ht_cc
        have h2s := phaseLayerTempX_congr_horizon (r₀ := M.domainLength - s₀)
          (u₀ := fun y ↦ M.meltingTemp - Ts₀ (M.domainLength - y))
          (r₁ := fun τ ↦ M.domainLength - twoPhaseCurve M s₀ vl₂ vs₂ τ)
          (r₂ := fun τ ↦ M.domainLength - s₂ τ)
          M.solidDiffusivity_pos ht₁_pos le_rfl hMb hqf₁
          (fun a ha b hb ↦ by
            rw [show M.domainLength - twoPhaseCurve M s₀ vl₂ vs₂ a -
              (M.domainLength - twoPhaseCurve M s₀ vl₂ vs₂ b) =
              -(twoPhaseCurve M s₀ vl₂ vs₂ a - twoPhaseCurve M s₀ vl₂ vs₂ b) by ring, abs_neg]
            exact hlip2 a ha b hb)
          (fun a ha b hb ↦ by
            rw [hp₂_r.curve_eq a ha, hp₂_r.curve_eq b hb,
              show M.domainLength - twoPhaseCurve M s₀ vl₂ vs₂ a -
              (M.domainLength - twoPhaseCurve M s₀ vl₂ vs₂ b) =
              -(twoPhaseCurve M s₀ vl₂ vs₂ a - twoPhaseCurve M s₀ vl₂ vs₂ b) by ring, abs_neg]
            exact hlip2 a ha b hb)
          hp₂_r.vs_continuousOn hp₂_r.vs_continuousOn
          (fun τ hτ ↦ (hvb₂' τ ⟨hτ.1, hτ.2.trans ht₁T⟩).2)
          (fun τ hτ ↦ (hvb₂' τ ⟨hτ.1, hτ.2.trans ht₁T⟩).2)
          (fun τ hτ ↦ by dsimp only; rw [hp₂_r.curve_eq τ hτ]) (fun _ _ ↦ rfl)
          (M.domainLength - s₂ t) ht_cc
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [← hp₁_r.curve_eq t ht_cc, h1l, ← hp₁_r.vl_volterra t ht_oc]
        · rw [← hp₁_r.curve_eq t ht_cc, h1s, ← hp₁_r.vs_volterra t ht_oc]
        · rw [← hp₂_r.curve_eq t ht_cc, h2l, ← hp₂_r.vl_volterra t ht_oc]
        · rw [← hp₂_r.curve_eq t ht_cc, h2s, ← hp₂_r.vs_volterra t ht_oc]
      have hσ₁_lo : σ₀ ≤ s₁ t1 := (min_le_left _ _).trans (min_le_left _ _)
      have hσ₁_hi : σ₀ ≤ M.domainLength - s₁ t2 := (min_le_left _ _).trans (min_le_right _ _)
      have hσ₂_lo : σ₀ ≤ s₂ t3 := (min_le_right _ _).trans (min_le_left _ _)
      have hσ₂_hi : σ₀ ≤ M.domainLength - s₂ t4 := (min_le_right _ _).trans (min_le_right _ _)
      have hD_half : D ≤ (1 / 2) * D := by
        refine csSup_le hS_ne ?_
        rintro _ ⟨t, ht, rfl⟩
        have hcontr := hC_lip ht₀ hlt ht₁T hδ1 hD_nn
          hp₁_r.vl_continuousOn hp₁_r.vs_continuousOn hp₂_r.vl_continuousOn hp₂_r.vs_continuousOn
          (fun τ hτ ↦ hvb₁' τ ⟨hτ.1, hτ.2.trans ht₁T⟩)
          (fun τ hτ ↦ hvb₂' τ ⟨hτ.1, hτ.2.trans ht₁T⟩) hprev hD_tail
          (fun τ hτ ↦ by
            rw [← hp₁.curve_eq τ ⟨hτ.1, hτ.2.trans ht₁T⟩]
            exact ⟨hσ₁_lo.trans (isMinOn_iff.mp hmin1 τ ⟨hτ.1, hτ.2.trans ht₁T⟩),
              by linarith [hσ₁_hi, isMaxOn_iff.mp hmax1 τ ⟨hτ.1, hτ.2.trans ht₁T⟩]⟩)
          (fun τ hτ ↦ by
            rw [← hp₂.curve_eq τ ⟨hτ.1, hτ.2.trans ht₁T⟩]
            exact ⟨hσ₂_lo.trans (isMinOn_iff.mp hmin2 τ ⟨hτ.1, hτ.2.trans ht₁T⟩),
              by linarith [hσ₂_hi, isMaxOn_iff.mp hmax2 τ ⟨hτ.1, hτ.2.trans ht₁T⟩]⟩) t ht
        obtain ⟨h1, h2, h3, h4⟩ := heq_op t ht
        dsimp only at hcontr
        rw [h1, h2, h3, h4] at hcontr
        exact hcontr.trans (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [ht.2])) hC_pos.le).trans
            hsq) hD_nn)
      have hD0 : D = 0 := by linarith
      intro τ hτ
      rcases le_or_gt τ t₀ with hle | hgt
      · exact hprev τ ⟨hτ.1, hle⟩
      · have h := hD_tail τ ⟨hgt, hτ.2⟩; rw [hD0] at h
        exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp h.1), sub_eq_zero.mp (abs_nonpos_iff.mp h.2)⟩
  have hind : ∀ n : ℕ, ∀ τ ∈ Set.Ioc 0 (min T ((n : ℝ) * Δ)), vl₁ τ = vl₂ τ ∧ vs₁ τ = vs₂ τ := by
    intro n; induction n with
    | zero =>
      intro τ hτ; simp only [Nat.cast_zero, zero_mul, min_eq_right hT.le] at hτ
      exact (lt_irrefl (0 : ℝ) (hτ.1.trans_le hτ.2)).elim
    | succ n ih =>
      have hmin_eq : min T (((n + 1 : ℕ) : ℝ) * Δ) = min T (min T ((n : ℝ) * Δ) + Δ) := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        rcases le_total T ((n : ℝ) * Δ) with hle | hge
        · rw [min_eq_left (by linarith), min_eq_left hle, min_eq_left (by linarith)]
        · rw [min_eq_right hge]
      rw [hmin_eq]
      exact hstep (min T ((n : ℝ) * Δ)) (le_min hT.le (by positivity)) (min_le_left _ _) ih
  obtain ⟨N, hN⟩ := exists_nat_gt (T / Δ)
  have hTN : T ≤ (N : ℝ) * Δ := ((div_lt_iff₀ hΔ_pos).mp hN).le
  have hv_eq : ∀ τ ∈ Set.Ioc 0 T, vl₁ τ = vl₂ τ ∧ vs₁ τ = vs₂ τ := fun τ hτ ↦
    hind N τ (by rwa [min_eq_left hTN])
  refine ⟨fun τ hτ ↦ (hv_eq τ hτ).1, fun τ hτ ↦ (hv_eq τ hτ).2, fun t ht ↦ ?_⟩
  rw [hp₁.curve_eq t ht, hp₂.curve_eq t ht]
  exact twoPhaseCurve_eq_on_past hv_eq ht

end VolterraUniqueness

/-! ### 3. Two-Component Contraction and Finite-Horizon Existence by Step Continuation -/

section StepContinuation

private theorem exists_fixed_pair_of_half_contraction {t₀ t₁ Mb : ℝ}
    {w0l w0s : ℝ → ℝ} {ℱ : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) × (ℝ → ℝ)}
    (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (hMb : 0 ≤ Mb)
    (hw0_c : ContinuousOn w0l (Set.Ioc 0 t₁) ∧ ContinuousOn w0s (Set.Ioc 0 t₁))
    (hw0_b : ∀ t ∈ Set.Ioc 0 t₁, |w0l t| ≤ Mb ∧ |w0s t| ≤ Mb)
    (hself : ∀ wl ws : ℝ → ℝ,
      ContinuousOn wl (Set.Ioc 0 t₁) → ContinuousOn ws (Set.Ioc 0 t₁) →
      (∀ t ∈ Set.Ioc 0 t₀, wl t = w0l t ∧ ws t = w0s t) →
      (∀ t ∈ Set.Ioc 0 t₁, |wl t| ≤ Mb ∧ |ws t| ≤ Mb) →
      ContinuousOn (ℱ wl ws).1 (Set.Ioc 0 t₁) ∧ ContinuousOn (ℱ wl ws).2 (Set.Ioc 0 t₁) ∧
      (∀ t ∈ Set.Ioc 0 t₀, (ℱ wl ws).1 t = w0l t ∧ (ℱ wl ws).2 t = w0s t) ∧
      ∀ t ∈ Set.Ioc 0 t₁, |(ℱ wl ws).1 t| ≤ Mb ∧ |(ℱ wl ws).2 t| ≤ Mb)
    (hcontr : ∀ wl₁ vs₁ wl₂ vs₂ : ℝ → ℝ, ∀ D : ℝ, 0 ≤ D →
      ContinuousOn wl₁ (Set.Ioc 0 t₁) → ContinuousOn vs₁ (Set.Ioc 0 t₁) →
      ContinuousOn wl₂ (Set.Ioc 0 t₁) → ContinuousOn vs₂ (Set.Ioc 0 t₁) →
      (∀ t ∈ Set.Ioc 0 t₀, wl₁ t = w0l t ∧ vs₁ t = w0s t) →
      (∀ t ∈ Set.Ioc 0 t₀, wl₂ t = w0l t ∧ vs₂ t = w0s t) →
      (∀ t ∈ Set.Ioc 0 t₁, |wl₁ t| ≤ Mb ∧ |vs₁ t| ≤ Mb) →
      (∀ t ∈ Set.Ioc 0 t₁, |wl₂ t| ≤ Mb ∧ |vs₂ t| ≤ Mb) →
      (∀ t ∈ Set.Ioc t₀ t₁, |wl₁ t - wl₂ t| ≤ D ∧ |vs₁ t - vs₂ t| ≤ D) →
      ∀ t ∈ Set.Ioc 0 t₁,
        max |(ℱ wl₁ vs₁).1 t - (ℱ wl₂ vs₂).1 t| |(ℱ wl₁ vs₁).2 t - (ℱ wl₂ vs₂).2 t| ≤
          (1 / 2) * D) :
    ∃ wl ws : ℝ → ℝ,
      ContinuousOn wl (Set.Ioc 0 t₁) ∧ ContinuousOn ws (Set.Ioc 0 t₁) ∧
      (∀ t ∈ Set.Ioc 0 t₀, wl t = w0l t ∧ ws t = w0s t) ∧
      (∀ t ∈ Set.Ioc 0 t₁, |wl t| ≤ Mb ∧ |ws t| ≤ Mb) ∧
      ∀ t ∈ Set.Ioc 0 t₁, (ℱ wl ws).1 t = wl t ∧ (ℱ wl ws).2 t = ws t := by
  let seq : ℕ → (ℝ → ℝ) × (ℝ → ℝ) := fun n ↦ Nat.rec (w0l, w0s) (fun _ p ↦ ℱ p.1 p.2) n
  have hseq_mem : ∀ n : ℕ, ContinuousOn (seq n).1 (Set.Ioc 0 t₁) ∧
      ContinuousOn (seq n).2 (Set.Ioc 0 t₁) ∧
      (∀ t ∈ Set.Ioc 0 t₀, (seq n).1 t = w0l t ∧ (seq n).2 t = w0s t) ∧
      ∀ t ∈ Set.Ioc 0 t₁, |(seq n).1 t| ≤ Mb ∧ |(seq n).2 t| ≤ Mb := by
    intro n; induction n with
    | zero => exact ⟨hw0_c.1, hw0_c.2, fun _ _ ↦ ⟨rfl, rfl⟩, hw0_b⟩
    | succ n ih => exact hself (seq n).1 (seq n).2 ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
  set D₀ : ℝ := 2 * Mb
  have : 0 ≤ D₀ := by positivity
  have hstep_geom : ∀ n : ℕ, ∀ t ∈ Set.Ioc 0 t₁,
      max |(seq (n + 1)).1 t - (seq n).1 t| |(seq (n + 1)).2 t - (seq n).2 t| ≤
        D₀ * (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero =>
      intro t ht; rw [Nat.zero_add, pow_zero, mul_one]
      have h1 := (hseq_mem 1).2.2.2 t ht; have h0 := (hseq_mem 0).2.2.2 t ht
      exact max_le ((abs_sub _ _).trans (by dsimp [D₀]; linarith))
        ((abs_sub _ _).trans (by dsimp [D₀]; linarith))
    | succ n ih =>
      intro t ht
      have hc := hcontr (seq (n + 1)).1 (seq (n + 1)).2 (seq n).1 (seq n).2
        (D₀ * (1 / 2 : ℝ) ^ n) (by positivity)
        (hseq_mem (n + 1)).1 (hseq_mem (n + 1)).2.1 (hseq_mem n).1 (hseq_mem n).2.1
        (hseq_mem (n + 1)).2.2.1 (hseq_mem n).2.2.1 (hseq_mem (n + 1)).2.2.2 (hseq_mem n).2.2.2
        (fun τ hτ ↦ max_le_iff.mp (ih τ ⟨ht₀.trans_lt hτ.1, hτ.2⟩)) t ht
      exact hc.trans_eq (by rw [pow_succ]; ring)
  have htail_geom : ∀ (n k : ℕ) {t : ℝ}, t ∈ Set.Ioc 0 t₁ →
      max |(seq (n + k)).1 t - (seq n).1 t| |(seq (n + k)).2 t - (seq n).2 t| ≤
        2 * D₀ * (1 / 2 : ℝ) ^ n - 2 * D₀ * (1 / 2 : ℝ) ^ (n + k) := by
    intro n k; induction k with
    | zero => intro t _; simp
    | succ k ih =>
      intro t ht; rw [← Nat.add_assoc]
      have h1 := max_le_iff.mp (hstep_geom (n + k) t ht)
      have h2 := max_le_iff.mp (ih ht)
      have hpow : 2 * D₀ * (1 / 2 : ℝ) ^ (n + k + 1) = D₀ * (1 / 2 : ℝ) ^ (n + k) := by
        rw [pow_succ]; ring
      exact max_le
        ((abs_sub_le ((seq (n + k + 1)).1 t) ((seq (n + k)).1 t) ((seq n).1 t)).trans
          (by linarith))
        ((abs_sub_le ((seq (n + k + 1)).2 t) ((seq (n + k)).2 t) ((seq n).2 t)).trans
          (by linarith))
  have hpow_zero : Tendsto (fun n : ℕ ↦ 2 * D₀ * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * D₀)
  have hpow_anti : ∀ ⦃m n : ℕ⦄, m ≤ n → (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ m := fun m n hmn ↦
    pow_le_pow_of_le_one (by positivity) (by norm_num) hmn
  have hcauchy : ∀ (i : Bool) (t : ℝ), t ∈ Set.Ioc 0 t₁ →
      ∃ L : ℝ, Tendsto (fun n ↦ if i then (seq n).1 t else (seq n).2 t) atTop (𝓝 L) := by
    intro i t ht
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow_zero) ε hε
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    rw [Real.dist_eq]
    have hN_lt : 2 * D₀ * (1 / 2 : ℝ) ^ N < ε := by
      have h := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hbd : ∀ m k : ℕ, N ≤ m →
        |(if i then (seq (m + k)).1 t else (seq (m + k)).2 t) -
          (if i then (seq m).1 t else (seq m).2 t)| < ε := fun m k hm ↦ by
      have h1 := max_le_iff.mp (htail_geom m k ht)
      have h2 : (if i then |(seq (m + k)).1 t - (seq m).1 t|
          else |(seq (m + k)).2 t - (seq m).2 t|) ≤ 2 * D₀ * (1 / 2 : ℝ) ^ m := by
        cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          linarith [show 0 ≤ 2 * D₀ * (1 / 2 : ℝ) ^ (m + k) by positivity]
      have h3 : 2 * D₀ * (1 / 2 : ℝ) ^ m ≤ 2 * D₀ * (1 / 2 : ℝ) ^ N :=
        mul_le_mul_of_nonneg_left (hpow_anti hm) (by positivity)
      cases i <;> exact (h2.trans h3).trans_lt hN_lt
    rcases le_total a b with hab | hba
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab; rw [abs_sub_comm]; exact hbd a k ha
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hba; exact hbd b k hb
  classical
  let wl : ℝ → ℝ :=
    fun t ↦ if ht : t ∈ Set.Ioc 0 t₁ then Classical.choose (hcauchy true t ht) else 0
  let ws : ℝ → ℝ := fun t ↦
    if ht : t ∈ Set.Ioc 0 t₁ then Classical.choose (hcauchy false t ht) else 0
  have hwl_t : ∀ t ∈ Set.Ioc 0 t₁, Tendsto (fun n ↦ (seq n).1 t) atTop (𝓝 (wl t)) := fun t ht ↦ by
    simp only [wl, ht, ↓reduceDIte]
    simpa only [↓reduceIte] using Classical.choose_spec (hcauchy true t ht)
  have hws_t : ∀ t ∈ Set.Ioc 0 t₁, Tendsto (fun n ↦ (seq n).2 t) atTop (𝓝 (ws t)) := fun t ht ↦ by
    simp only [ws, ht, ↓reduceDIte]
    simpa only [Bool.false_eq_true, ↓reduceIte] using Classical.choose_spec (hcauchy false t ht)
  have herr : ∀ (n : ℕ) {t : ℝ}, t ∈ Set.Ioc 0 t₁ →
      |wl t - (seq n).1 t| ≤ 2 * D₀ * (1 / 2 : ℝ) ^ n ∧
      |ws t - (seq n).2 t| ≤ 2 * D₀ * (1 / 2 : ℝ) ^ n := fun n t ht ↦ by
    constructor
    · refine le_of_tendsto
        ((((hwl_t t ht).comp (tendsto_add_atTop_nat n)).sub_const ((seq n).1 t)).abs)
        (Eventually.of_forall fun k ↦ ?_)
      dsimp only [Function.comp_apply]; rw [Nat.add_comm k n]
      have h1 := (max_le_iff.mp (htail_geom n k ht)).1
      linarith [show 0 ≤ 2 * D₀ * (1 / 2 : ℝ) ^ (n + k) by positivity]
    · refine le_of_tendsto
        ((((hws_t t ht).comp (tendsto_add_atTop_nat n)).sub_const ((seq n).2 t)).abs)
        (Eventually.of_forall fun k ↦ ?_)
      dsimp only [Function.comp_apply]; rw [Nat.add_comm k n]
      have h1 := (max_le_iff.mp (htail_geom n k ht)).2
      linarith [show 0 ≤ 2 * D₀ * (1 / 2 : ℝ) ^ (n + k) by positivity]
  have hunif_l : TendstoUniformlyOn (fun n ↦ (seq n).1) wl atTop (Set.Ioc 0 t₁) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow_zero) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
    rw [Real.dist_eq]
    have h := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact (herr n ht).1.trans_lt h
  have hunif_s : TendstoUniformlyOn (fun n ↦ (seq n).2) ws atTop (Set.Ioc 0 t₁) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow_zero) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
    rw [Real.dist_eq]
    have h := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact (herr n ht).2.trans_lt h
  have hwl_c : ContinuousOn wl (Set.Ioc 0 t₁) :=
    hunif_l.continuousOn (Eventually.of_forall fun n ↦ (hseq_mem n).1).frequently
  have hws_c : ContinuousOn ws (Set.Ioc 0 t₁) :=
    hunif_s.continuousOn (Eventually.of_forall fun n ↦ (hseq_mem n).2.1).frequently
  have hw_past : ∀ t ∈ Set.Ioc 0 t₀, wl t = w0l t ∧ ws t = w0s t := fun t ht ↦
    ⟨tendsto_nhds_unique (hwl_t t ⟨ht.1, ht.2.trans hlt.le⟩)
        (tendsto_const_nhds.congr fun n ↦ ((hseq_mem n).2.2.1 t ht).1.symm),
     tendsto_nhds_unique (hws_t t ⟨ht.1, ht.2.trans hlt.le⟩)
        (tendsto_const_nhds.congr fun n ↦ ((hseq_mem n).2.2.1 t ht).2.symm)⟩
  have hw_b : ∀ t ∈ Set.Ioc 0 t₁, |wl t| ≤ Mb ∧ |ws t| ≤ Mb := fun t ht ↦
    ⟨le_of_tendsto (hwl_t t ht).abs (Eventually.of_forall fun n ↦ ((hseq_mem n).2.2.2 t ht).1),
     le_of_tendsto (hws_t t ht).abs (Eventually.of_forall fun n ↦ ((hseq_mem n).2.2.2 t ht).2)⟩
  refine ⟨wl, ws, hwl_c, hws_c, hw_past, hw_b, fun t ht ↦ ?_⟩
  have hℱ_t : Tendsto (fun n ↦ (seq (n + 1)).1 t) atTop (𝓝 ((ℱ wl ws).1 t)) ∧
      Tendsto (fun n ↦ (seq (n + 1)).2 t) atTop (𝓝 ((ℱ wl ws).2 t)) := by
    have h1 : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        |(seq (n + 1)).1 t - (ℱ wl ws).1 t| < ε ∧ |(seq (n + 1)).2 t - (ℱ wl ws).2 t| < ε := by
      intro ε hε; obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow_zero) ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hnn : 0 ≤ 2 * D₀ * (1 / 2 : ℝ) ^ n := by positivity
      have hc := hcontr wl ws (seq n).1 (seq n).2 (2 * D₀ * (1 / 2 : ℝ) ^ n) hnn
        hwl_c hws_c (hseq_mem n).1 (hseq_mem n).2.1 hw_past (hseq_mem n).2.2.1
        hw_b (hseq_mem n).2.2.2 (fun τ hτ ↦ herr n ⟨ht₀.trans_lt hτ.1, hτ.2⟩) t ht
      have h := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
      have hle := max_le_iff.mp (hc.trans
        (show (1 / 2 : ℝ) * (2 * D₀ * (1 / 2 : ℝ) ^ n) ≤ 2 * D₀ * (1 / 2 : ℝ) ^ n by linarith))
      rw [abs_sub_comm ((seq (n + 1)).1 t), abs_sub_comm ((seq (n + 1)).2 t)]
      exact ⟨hle.1.trans_lt h, hle.2.trans_lt h⟩
    exact ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ let ⟨N, hN⟩ := h1 ε hε;
        ⟨N, fun n hn ↦ by rw [Real.dist_eq]; exact (hN n hn).1⟩,
      Metric.tendsto_atTop.mpr fun ε hε ↦ let ⟨N, hN⟩ := h1 ε hε;
        ⟨N, fun n hn ↦ by rw [Real.dist_eq]; exact (hN n hn).2⟩⟩
  exact ⟨tendsto_nhds_unique hℱ_t.1 ((hwl_t t ht).comp (tendsto_add_atTop_nat 1)),
    tendsto_nhds_unique hℱ_t.2 ((hws_t t ht).comp (tendsto_add_atTop_nat 1))⟩

private theorem initial_enthalpy_margin {M : _root_.StefanProblem.TwoPhaseMaterial}
    {s₀ TlBar TsBar ηl ηs qcBar qfBar : ℝ} {Tl₀ Ts₀ : ℝ → ℝ}
    (hs₀ : s₀ ∈ Set.Ioo 0 M.domainLength)
    (hTl₀_cont : ContinuousOn Tl₀ (Set.Icc 0 s₀))
    (hTs₀_cont : ContinuousOn Ts₀ (Set.Icc s₀ M.domainLength))
    (hTlBar : 0 < TlBar) (hTsBar : 0 < TsBar) (hηl : 0 < ηl) (hηs : 0 < ηs)
    (hTl₀_barrier : ∀ x ∈ Set.Icc 0 s₀,
      Tl₀ x - M.meltingTemp ∈ Set.Icc 0
        (TlBar * (1 - Real.exp (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀)))))
    (hTs₀_barrier : ∀ x ∈ Set.Icc s₀ M.domainLength,
      Ts₀ x - M.meltingTemp ∈ Set.Icc
        (-TsBar * (1 - Real.exp (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (x - s₀)))) 0)
    (hsmall :
      let εl := max TlBar (qcBar * M.domainLength * M.liquidConductivity⁻¹)
      let εs := max TsBar (qfBar * M.domainLength * M.solidConductivity⁻¹)
      max ((M.liquidConductivity * εl / M.liquidDiffusivity) *
            (1 + M.liquidDiffusivity / (M.domainLength ^ 2 * ηl)))
          ((M.solidConductivity * εs / M.solidDiffusivity) *
            (1 + M.solidDiffusivity / (M.domainLength ^ 2 * ηs))) <
        M.latentHeatVol / 4)
    (hE0 : M.latentHeatVol * _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ ∈
      Set.Ioo 0 (M.latentHeatVol * M.domainLength)) :
    let E0 := M.latentHeatVol * _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀
    2 * E0 / (3 * M.latentHeatVol) < s₀ ∧
      s₀ < M.domainLength -
        2 * (M.latentHeatVol * M.domainLength - E0) / (3 * M.latentHeatVol) := by
  dsimp only
  set E0 := M.latentHeatVol * _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀
  have hkl := M.liquidConductivity_pos; have hαl := M.liquidDiffusivity_pos
  have hks := M.solidConductivity_pos; have hαs := M.solidDiffusivity_pos
  have hγ := M.latentHeatVol_pos; have hL := M.domainLength_pos
  have hE0_eq : E0 = (M.liquidConductivity / M.liquidDiffusivity) *
      (∫ x in (0 : ℝ)..s₀, (Tl₀ x - M.meltingTemp)) +
      (M.solidConductivity / M.solidDiffusivity) *
      (∫ x in s₀..M.domainLength, (Ts₀ x - M.meltingTemp)) + M.latentHeatVol * s₀ := by
    dsimp only [E0, _root_.StefanProblem.twoPhaseAsymptoticInterface]
    field_simp [hγ.ne', hαl.ne', hαs.ne']; ring
  have hl_nn : 0 ≤ ∫ x in (0 : ℝ)..s₀, (Tl₀ x - M.meltingTemp) :=
    intervalIntegral.integral_nonneg hs₀.1.le fun x hx ↦ (hTl₀_barrier x hx).1
  have hl_hi : (∫ x in (0 : ℝ)..s₀, (Tl₀ x - M.meltingTemp)) ≤ TlBar * s₀ := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] using
      intervalIntegral.integral_mono_on (μ := volume) (f := fun x ↦ Tl₀ x - M.meltingTemp) hs₀.1.le
        ((hTl₀_cont.sub continuousOn_const).mono
          (Set.uIcc_of_le hs₀.1.le ▸ Subset.rfl)).intervalIntegrable
        (intervalIntegrable_const (c := TlBar)) fun x hx ↦ by
          have := Real.exp_pos (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀))
          nlinarith [(hTl₀_barrier x hx).2]
  have hs_np : (∫ x in s₀..M.domainLength, (Ts₀ x - M.meltingTemp)) ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hs₀.2.le fun x hx ↦ by linarith [(hTs₀_barrier x hx).2]
  have hs_lo : -TsBar * (M.domainLength - s₀) ≤
      ∫ x in s₀..M.domainLength, (Ts₀ x - M.meltingTemp) := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      intervalIntegral.integral_mono_on (μ := volume) (g := fun x ↦ Ts₀ x - M.meltingTemp) hs₀.2.le
        (intervalIntegrable_const (c := -TsBar))
        ((hTs₀_cont.sub continuousOn_const).mono
          (Set.uIcc_of_le hs₀.2.le ▸ Subset.rfl)).intervalIntegrable
        fun x hx ↦ by
          have := Real.exp_pos (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (x - s₀))
          nlinarith [(hTs₀_barrier x hx).1]
  have hDl_lt : M.latentHeatVol + (M.liquidConductivity / M.liquidDiffusivity) * TlBar <
      (3 / 2 : ℝ) * M.latentHeatVol := by
    have hsm := (le_max_left _ _).trans_lt hsmall
    have h1 : M.liquidConductivity * max TlBar (qcBar * M.domainLength * M.liquidConductivity⁻¹) /
        M.liquidDiffusivity < M.latentHeatVol / 4 :=
      (le_mul_of_one_le_right (by positivity)
        (by linarith [div_pos hαl (mul_pos (sq_pos_of_pos hL) hηl)])).trans_lt hsm
    have h2 : (M.liquidConductivity / M.liquidDiffusivity) * TlBar ≤
        M.liquidConductivity * max TlBar (qcBar * M.domainLength * M.liquidConductivity⁻¹) /
          M.liquidDiffusivity := by
      rw [show M.liquidConductivity / M.liquidDiffusivity * TlBar =
        M.liquidConductivity * TlBar / M.liquidDiffusivity by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hkl.le) hαl.le
    linarith
  have hDs_lt : M.latentHeatVol + (M.solidConductivity / M.solidDiffusivity) * TsBar <
      (3 / 2 : ℝ) * M.latentHeatVol := by
    have hsm := (le_max_right _ _).trans_lt hsmall
    have h1 : M.solidConductivity * max TsBar (qfBar * M.domainLength * M.solidConductivity⁻¹) /
        M.solidDiffusivity < M.latentHeatVol / 4 :=
      (le_mul_of_one_le_right (by positivity)
        (by linarith [div_pos hαs (mul_pos (sq_pos_of_pos hL) hηs)])).trans_lt hsm
    have h2 : (M.solidConductivity / M.solidDiffusivity) * TsBar ≤
        M.solidConductivity * max TsBar (qfBar * M.domainLength * M.solidConductivity⁻¹) /
          M.solidDiffusivity := by
      rw [show M.solidConductivity / M.solidDiffusivity * TsBar =
        M.solidConductivity * TsBar / M.solidDiffusivity by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hks.le) hαs.le
    linarith
  have hDl_pos : 0 < M.latentHeatVol + (M.liquidConductivity / M.liquidDiffusivity) * TlBar := by
    positivity
  have hDs_pos : 0 < M.latentHeatVol + (M.solidConductivity / M.solidDiffusivity) * TsBar := by
    positivity
  have hlo : E0 / (M.latentHeatVol + (M.liquidConductivity / M.liquidDiffusivity) * TlBar) ≤ s₀ :=
    (div_le_iff₀ hDl_pos).mpr <| by
      have hm1 := mul_le_mul_of_nonneg_left hl_hi (div_pos hkl hαl).le
      have hm2 := mul_nonpos_of_nonneg_of_nonpos (div_pos hks hαs).le hs_np
      nlinarith
  have hhi : (M.latentHeatVol * M.domainLength - E0) /
      (M.latentHeatVol + (M.solidConductivity / M.solidDiffusivity) * TsBar) ≤
      M.domainLength - s₀ :=
    (div_le_iff₀ hDs_pos).mpr <| by
      have hm1 := mul_nonneg (div_pos hkl hαl).le hl_nn
      have hm2 := mul_le_mul_of_nonneg_left hs_lo (div_pos hks hαs).le
      nlinarith
  refine ⟨?_, ?_⟩
  · rw [show 2 * E0 / (3 * M.latentHeatVol) = E0 / ((3 / 2 : ℝ) * M.latentHeatVol) by
      field_simp [hγ.ne']]
    exact (div_lt_div_of_pos_left hE0.1 hDl_pos hDl_lt).trans_le hlo
  · have hdiv := div_lt_div_of_pos_left (sub_pos.mpr hE0.2) hDs_pos hDs_lt
    have heq : 2 * (M.latentHeatVol * M.domainLength - E0) / (3 * M.latentHeatVol) =
        (M.latentHeatVol * M.domainLength - E0) / ((3 / 2 : ℝ) * M.latentHeatVol) := by
      field_simp [hγ.ne']
    linarith

private theorem exists_twoPhaseVolterraPair_step_ext
    {T t₀ t₁ δ_T M₁ R₀ Mb C_lip : ℝ}
    {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ TlBar TsBar ηl ηs qcBar qfBar : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (ht₁T : t₁ ≤ T) (hδ1 : t₁ - t₀ ≤ 1)
    (hs₀ : s₀ ∈ Set.Ioo 0 M.domainLength)
    (hTl₀_cont : ContinuousOn Tl₀ (Set.Icc 0 s₀)) (hTl₀_s₀ : Tl₀ s₀ = M.meltingTemp)
    (hTs₀_cont : ContinuousOn Ts₀ (Set.Icc s₀ M.domainLength)) (hTs₀_s₀ : Ts₀ s₀ = M.meltingTemp)
    (hTlBar : 0 < TlBar) (hTsBar : 0 < TsBar) (hηl : 0 < ηl) (hηs : 0 < ηs)
    (hqcBar : 0 < qcBar) (hqfBar : 0 < qfBar)
    (hTl₀_barrier : ∀ x ∈ Set.Icc 0 s₀,
      Tl₀ x - M.meltingTemp ∈ Set.Icc 0
        (TlBar * (1 - Real.exp (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀)))))
    (hTs₀_barrier : ∀ x ∈ Set.Icc s₀ M.domainLength,
      Ts₀ x - M.meltingTemp ∈ Set.Icc
        (-TsBar * (1 - Real.exp (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (x - s₀)))) 0)
    (hqc_cont : ContinuousOn q_c (Set.Icc 0 T)) (hqf_cont : ContinuousOn q_f (Set.Icc 0 T))
    (hqc_bounds : ∀ t ∈ Set.Icc 0 T, q_c t ∈ Set.Icc 0 qcBar)
    (hqf_bounds : ∀ t ∈ Set.Icc 0 T, q_f t ∈ Set.Icc 0 qfBar)
    (hsmall :
      let εl := max TlBar (qcBar * M.domainLength * M.liquidConductivity⁻¹)
      let εs := max TsBar (qfBar * M.domainLength * M.solidConductivity⁻¹)
      max ((M.liquidConductivity * εl / M.liquidDiffusivity) *
            (1 + M.liquidDiffusivity / (M.domainLength ^ 2 * ηl)))
          ((M.solidConductivity * εs / M.solidDiffusivity) *
            (1 + M.solidDiffusivity / (M.domainLength ^ 2 * ηs))) <
        M.latentHeatVol / 4)
    (hE_open : ∀ t ∈ Set.Icc 0 T,
      M.latentHeatVol * _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ +
        ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ) ∈ Set.Ioo 0 (M.latentHeatVol * M.domainLength))
    (hδ_T : 0 < δ_T)
    (hδ_E : ∀ t ∈ Set.Icc 0 T,
      let E := M.latentHeatVol * _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ +
        ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ)
      δ_T ≤ 2 * E / (3 * M.latentHeatVol) ∧
        δ_T ≤ 2 * (M.latentHeatVol * M.domainLength - E) / (3 * M.latentHeatVol))
    (hs₀_margin : δ_T < s₀ ∧ s₀ < M.domainLength - δ_T)
    (hM₁_def : M₁ = max
      ((3 * M.latentHeatVol / (4 * M.liquidConductivity)) *
        max (max (M.domainLength * ηl) (M.domainLength * ηs))
          (max (M.liquidDiffusivity / δ_T * Real.log 3) (M.solidDiffusivity / δ_T * Real.log 3)))
      ((3 * M.latentHeatVol / (4 * M.solidConductivity)) *
        max (max (M.domainLength * ηl) (M.domainLength * ηs))
          (max (M.liquidDiffusivity / δ_T * Real.log 3) (M.solidDiffusivity / δ_T * Real.log 3))))
    (hR₀_pos : 0 < R₀) (hMb_def : Mb = 2 * R₀ + M₁ + 1) (hC_pos : 0 < C_lip)
    (hsep : (t₁ - t₀) * ((M.liquidConductivity + M.solidConductivity) / M.latentHeatVol * Mb) ≤
      δ_T / 2)
    (hsq_half : C_lip * Real.sqrt (t₁ - t₀) ≤ 1 / 2)
    (hR₀_op : ∀ ⦃wl vs : ℝ → ℝ⦄,
      ContinuousOn wl (Set.Ioc 0 t₁) → ContinuousOn vs (Set.Ioc 0 t₁) →
      (∀ τ ∈ Set.Ioc 0 t₁, |wl τ| ≤ M₁ ∧ |vs τ| ≤ M₁) →
      (∀ τ ∈ Set.Icc 0 t₁,
        twoPhaseCurve M s₀ wl vs τ ∈ Set.Icc (δ_T / 2) (M.domainLength - δ_T / 2)) →
      ∀ t ∈ Set.Ioc 0 t₁,
        |(twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f wl vs).1 t| ≤ R₀ ∧
        |(twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f wl vs).2 t| ≤ R₀)
    (hC_lip : ∀ ⦃D : ℝ⦄ ⦃wl₁ vs₁ wl₂ vs₂ : ℝ → ℝ⦄, 0 ≤ D →
      ContinuousOn wl₁ (Set.Ioc 0 t₁) → ContinuousOn vs₁ (Set.Ioc 0 t₁) →
      ContinuousOn wl₂ (Set.Ioc 0 t₁) → ContinuousOn vs₂ (Set.Ioc 0 t₁) →
      (∀ τ ∈ Set.Ioc 0 t₁, |wl₁ τ| ≤ Mb ∧ |vs₁ τ| ≤ Mb) →
      (∀ τ ∈ Set.Ioc 0 t₁, |wl₂ τ| ≤ Mb ∧ |vs₂ τ| ≤ Mb) →
      (∀ τ ∈ Set.Ioc 0 t₀, wl₁ τ = wl₂ τ ∧ vs₁ τ = vs₂ τ) →
      (∀ τ ∈ Set.Ioc t₀ t₁, |wl₁ τ - wl₂ τ| ≤ D ∧ |vs₁ τ - vs₂ τ| ≤ D) →
      (∀ τ ∈ Set.Icc 0 t₁,
        twoPhaseCurve M s₀ wl₁ vs₁ τ ∈ Set.Icc (δ_T / 2) (M.domainLength - δ_T / 2)) →
      (∀ τ ∈ Set.Icc 0 t₁,
        twoPhaseCurve M s₀ wl₂ vs₂ τ ∈ Set.Icc (δ_T / 2) (M.domainLength - δ_T / 2)) →
      ∀ t ∈ Set.Ioc t₀ t₁,
        let F₁ := twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f wl₁ vs₁
        let F₂ := twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f wl₂ vs₂
        max |F₁.1 t - F₂.1 t| |F₁.2 t - F₂.2 t| ≤ C_lip * Real.sqrt (t - t₀) * D)
    (hseed : t₀ = 0 ∨ ∃ vl vs : ℝ → ℝ,
      IsTwoPhaseVolterraPair t₀ M s₀ Tl₀ Ts₀ q_c q_f vl vs (twoPhaseCurve M s₀ vl vs)) :
    ∃ vl₁ vs₁ : ℝ → ℝ,
      IsTwoPhaseVolterraPair t₁ M s₀ Tl₀ Ts₀ q_c q_f vl₁ vs₁ (twoPhaseCurve M s₀ vl₁ vs₁) := by
  have ht₁_pos : 0 < t₁ := ht₀.trans_lt hlt
  have hkl := M.liquidConductivity_pos; have hks := M.solidConductivity_pos
  have hγ := M.latentHeatVol_pos; have hL := M.domainLength_pos
  have hσ₀ : 0 < δ_T / 2 := half_pos hδ_T
  have : 0 < max (max (M.domainLength * ηl) (M.domainLength * ηs))
      (max (M.liquidDiffusivity / δ_T * Real.log 3) (M.solidDiffusivity / δ_T * Real.log 3)) :=
    (mul_pos hL hηl).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hM₁_pos : 0 < M₁ := by rw [hM₁_def]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hMb_pos : 0 < Mb := by linarith
  have hex_w0 : ∃ w0l w0s : ℝ → ℝ,
      ContinuousOn w0l (Set.Ioc 0 t₁) ∧ ContinuousOn w0s (Set.Ioc 0 t₁) ∧
      (∀ τ ∈ Set.Ioc 0 t₁, |w0l τ| ≤ M₁ ∧ |w0s τ| ≤ M₁) ∧
      (∀ τ ∈ Set.Icc 0 t₀,
        δ_T < twoPhaseCurve M s₀ w0l w0s τ ∧
          twoPhaseCurve M s₀ w0l w0s τ < M.domainLength - δ_T) ∧
      (∀ τ ∈ Set.Ioc 0 t₀,
        (twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f w0l w0s).1 τ = w0l τ ∧
        (twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f w0l w0s).2 τ = w0s τ) := by
    rcases hseed with rfl | ⟨vpl, vps, hvp⟩
    · refine ⟨fun _ ↦ 0, fun _ ↦ 0, continuousOn_const, continuousOn_const,
        fun _ _ ↦ ⟨by simp [hM₁_pos.le], by simp [hM₁_pos.le]⟩,
        fun τ hτ ↦ by have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1; rwa [hτ0, twoPhaseCurve_zero],
        fun τ hτ ↦ (lt_irrefl (0 : ℝ) (hτ.1.trans_le hτ.2)).elim⟩
    · have ht₀_pos := hvp.T_pos
      have ht₀T : t₀ ≤ T := hlt.le.trans ht₁T
      obtain ⟨hsol, hvl_dw, hvs_dw⟩ := hvp.toHorizonSol hTl₀_cont hTl₀_s₀ hTs₀_cont hTs₀_s₀
        (hqc_cont.mono (Set.Icc_subset_Icc_right ht₀T))
        (hqf_cont.mono (Set.Icc_subset_Icc_right ht₀T))
      have hbm := twoPhaseHorizonSol_box_and_margin ht₀T hsol hTlBar hTsBar hηl hηs hqcBar hqfBar
        hTl₀_barrier hTs₀_barrier hqc_cont hqf_cont hqc_bounds hqf_bounds hsmall hE_open
      have hmargin : ∀ t ∈ Set.Icc 0 t₀,
          δ_T < twoPhaseCurve M s₀ vpl vps t ∧
            twoPhaseCurve M s₀ vpl vps t < M.domainLength - δ_T := fun t ht ↦ by
        have hm := hbm.2.2 t ht; have hd := hδ_E t ⟨ht.1, ht.2.trans ht₀T⟩
        exact ⟨hd.1.trans_lt hm.1, by linarith [hm.2, hd.2]⟩
      obtain ⟨Mv_p, _, hvb_p⟩ := hvp.densities_bdd
      have hvel_bdd : ∃ Λ_b : ℝ, ∀ t ∈ Set.Ioc 0 t₀,
          |(-M.liquidConductivity * derivWithin (fun y ↦ (M.meltingTemp +
              phaseLayerTemp M.liquidDiffusivity t₀ s₀ (fun x ↦ Tl₀ x - M.meltingTemp)
                (fun τ ↦ q_c τ / M.liquidConductivity) (twoPhaseCurve M s₀ vpl vps) vpl y t))
              (Set.Icc 0 (twoPhaseCurve M s₀ vpl vps t)) (twoPhaseCurve M s₀ vpl vps t) +
            M.solidConductivity * derivWithin (fun y ↦ (M.meltingTemp -
              phaseLayerTemp M.solidDiffusivity t₀ (M.domainLength - s₀)
                (fun z ↦ M.meltingTemp - Ts₀ (M.domainLength - z))
                (fun τ ↦ q_f τ / M.solidConductivity)
                (fun τ ↦ M.domainLength - twoPhaseCurve M s₀ vpl vps τ) vps
                (M.domainLength - y) t))
              (Set.Icc (twoPhaseCurve M s₀ vpl vps t) M.domainLength)
              (twoPhaseCurve M s₀ vpl vps t)) / M.latentHeatVol| ≤ Λ_b :=
        ⟨(M.liquidConductivity + M.solidConductivity) / M.latentHeatVol * Mv_p, fun t ht ↦ by
          rw [hvl_dw t ht, hvs_dw t ht, abs_div, abs_of_pos hγ]
          have htri := abs_add_le (-M.liquidConductivity * vpl t) (M.solidConductivity * vps t)
          rw [abs_mul, abs_neg, abs_of_pos hkl, abs_mul, abs_of_pos hks] at htri
          have hnum : |-M.liquidConductivity * vpl t + M.solidConductivity * vps t| ≤
              (M.liquidConductivity + M.solidConductivity) * Mv_p := by
            nlinarith [(hvb_p t ht).1, (hvb_p t ht).2]
          exact (div_le_div_of_nonneg_right hnum hγ.le).trans_eq (by ring)⟩
      have hap := twoPhaseHorizonSol_apriori_velocity ht₀T hsol hTlBar hTsBar hηl hηs hqcBar
        hqfBar hδ_T hTl₀_barrier hTs₀_barrier hqc_bounds hqf_bounds hsmall hmargin hvel_bdd
      have hvp_M₁ : ∀ t ∈ Set.Ioc 0 t₀, |vpl t| ≤ M₁ ∧ |vps t| ≤ M₁ := fun t ht ↦ by
        have ha := hap t ht; rw [hvl_dw t ht, hvs_dw t ht] at ha; rw [hM₁_def]
        exact ⟨(abs_le.mpr ⟨by linarith [ha.1.2], by linarith [ha.1.1]⟩).trans (le_max_left _ _),
          (abs_le.mpr ⟨by linarith [ha.2.1.2], by linarith [ha.2.1.1]⟩).trans (le_max_right _ _)⟩
      let w0l : ℝ → ℝ := fun t ↦ vpl (min t₀ t)
      let w0s : ℝ → ℝ := fun t ↦ vps (min t₀ t)
      have hmap : MapsTo (fun t : ℝ ↦ min t₀ t) (Set.Ioc 0 t₁) (Set.Ioc 0 t₀) := fun t ht ↦
        ⟨lt_min ht₀_pos ht.1, min_le_left _ _⟩
      have hw0l_c : ContinuousOn w0l (Set.Ioc 0 t₁) :=
        hvp.vl_continuousOn.comp (continuous_const.min continuous_id).continuousOn hmap
      have hw0s_c : ContinuousOn w0s (Set.Ioc 0 t₁) :=
        hvp.vs_continuousOn.comp (continuous_const.min continuous_id).continuousOn hmap
      have hw0_past : ∀ τ ∈ Set.Ioc 0 t₀, w0l τ = vpl τ ∧ w0s τ = vps τ := fun τ hτ ↦ by
        simp only [w0l, w0s, min_eq_right hτ.2, and_self]
      have hw0_M₁ : ∀ τ ∈ Set.Ioc 0 t₁, |w0l τ| ≤ M₁ ∧ |w0s τ| ≤ M₁ := fun τ hτ ↦
        hvp_M₁ (min t₀ τ) (hmap hτ)
      have hsc_eq : Set.EqOn (twoPhaseCurve M s₀ w0l w0s) (twoPhaseCurve M s₀ vpl vps)
          (Set.Icc 0 t₀) := fun τ hτ ↦ twoPhaseCurve_eq_on_past hw0_past hτ
      refine ⟨w0l, w0s, hw0l_c, hw0s_c, hw0_M₁, fun τ hτ ↦ hsc_eq hτ ▸ hmargin τ hτ,
        fun τ hτ ↦ ?_⟩
      have hvp_l := hvp.vl_volterra τ hτ; have hvp_s := hvp.vs_volterra τ hτ
      have hlip_w0 := twoPhaseCurve_lip (M := M) (s₀ := s₀) hw0l_c hw0s_c hw0_M₁
      have hlip_vp := twoPhaseCurve_lip (M := M) (s₀ := s₀) hvp.vl_continuousOn
        hvp.vs_continuousOn hvp_M₁
      have hqc₁ := (hqc_cont.mono (Set.Icc_subset_Icc_right ht₁T)).div_const M.liquidConductivity
      have hqf₁ := (hqf_cont.mono (Set.Icc_subset_Icc_right ht₁T)).div_const M.solidConductivity
      rw [twoPhaseVolterraStepOp_fst, twoPhaseVolterraStepOp_snd,
        (hw0_past τ hτ).1, (hw0_past τ hτ).2, hsc_eq ⟨hτ.1.le, hτ.2⟩, hvp_l, hvp_s]
      refine ⟨congrArg (2 * ·) (phaseLayerTempX_congr_horizon (r₀ := s₀)
          (u₀ := fun x ↦ Tl₀ x - M.meltingTemp) M.liquidDiffusivity_pos ht₀_pos hlt.le hM₁_pos.le
          hqc₁ hlip_vp hlip_w0 hvp.vl_continuousOn hw0l_c
          (fun r hr ↦ (hvp_M₁ r hr).1) (fun r hr ↦ (hw0_M₁ r hr).1)
          (fun r hr ↦ (hsc_eq hr).symm) (fun r hr ↦ (hw0_past r hr).1.symm)
          (twoPhaseCurve M s₀ vpl vps τ) ⟨hτ.1.le, hτ.2⟩).symm,
        congrArg (2 * ·) (phaseLayerTempX_congr_horizon (r₀ := M.domainLength - s₀)
          (u₀ := fun y ↦ M.meltingTemp - Ts₀ (M.domainLength - y)) M.solidDiffusivity_pos ht₀_pos
          hlt.le hM₁_pos.le hqf₁
          (fun a ha b hb ↦ by
            rw [show M.domainLength - twoPhaseCurve M s₀ vpl vps a -
              (M.domainLength - twoPhaseCurve M s₀ vpl vps b) =
              -(twoPhaseCurve M s₀ vpl vps a - twoPhaseCurve M s₀ vpl vps b) by ring, abs_neg]
            exact hlip_vp a ha b hb)
          (fun a ha b hb ↦ by
            rw [show M.domainLength - twoPhaseCurve M s₀ w0l w0s a -
              (M.domainLength - twoPhaseCurve M s₀ w0l w0s b) =
              -(twoPhaseCurve M s₀ w0l w0s a - twoPhaseCurve M s₀ w0l w0s b) by ring, abs_neg]
            exact hlip_w0 a ha b hb)
          hvp.vs_continuousOn hw0s_c
          (fun r hr ↦ (hvp_M₁ r hr).2) (fun r hr ↦ (hw0_M₁ r hr).2)
          (fun r hr ↦ by rw [hsc_eq hr])
          (fun r hr ↦ (hw0_past r hr).2.symm)
          (M.domainLength - twoPhaseCurve M s₀ vpl vps τ) ⟨hτ.1.le, hτ.2⟩).symm⟩
  obtain ⟨w0l, w0s, hw0l_c, hw0s_c, hw0_M₁, hs0_m, hw0_past_op⟩ := hex_w0
  have hs_ball_m : ∀ wl ws : ℝ → ℝ,
      ContinuousOn wl (Set.Ioc 0 t₁) → ContinuousOn ws (Set.Ioc 0 t₁) →
      (∀ τ ∈ Set.Ioc 0 t₀, wl τ = w0l τ ∧ ws τ = w0s τ) →
      (∀ τ ∈ Set.Ioc 0 t₁, |wl τ| ≤ Mb ∧ |ws τ| ≤ Mb) →
      ∀ τ ∈ Set.Icc 0 t₁,
        twoPhaseCurve M s₀ wl ws τ ∈ Set.Icc (δ_T / 2) (M.domainLength - δ_T / 2) := by
    intro wl ws hwl_c hws_c hp hwb τ hτ
    rcases le_or_gt τ t₀ with hle | hgt
    · rw [twoPhaseCurve_eq_on_past hp ⟨hτ.1, hle⟩]
      have hm := hs0_m τ ⟨hτ.1, hle⟩
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · have hlip := twoPhaseCurve_lip (M := M) (s₀ := s₀) hwl_c hws_c hwb
      have hd := hlip τ hτ t₀ ⟨ht₀, hlt.le⟩
      rw [abs_of_pos (sub_pos.mpr hgt), twoPhaseCurve_eq_on_past hp ⟨ht₀, le_rfl⟩] at hd
      have hlam_nn : 0 ≤ (M.liquidConductivity + M.solidConductivity) / M.latentHeatVol * Mb := by
        positivity
      have hd2 : ((M.liquidConductivity + M.solidConductivity) / M.latentHeatVol * Mb) *
          (τ - t₀) ≤ δ_T / 2 := by
        calc _ = (τ - t₀) * ((M.liquidConductivity + M.solidConductivity) / M.latentHeatVol * Mb) :=
              mul_comm _ _
          _ ≤ (t₁ - t₀) * ((M.liquidConductivity + M.solidConductivity) / M.latentHeatVol * Mb) :=
              mul_le_mul_of_nonneg_right (by linarith [hτ.2]) hlam_nn
          _ ≤ δ_T / 2 := hsep
      have hm := hs0_m t₀ ⟨ht₀, le_rfl⟩
      have hbd := abs_le.mp (hd.trans hd2)
      exact ⟨by linarith [hm.1, hbd.1], by linarith [hm.2, hbd.2]⟩
  have hw0_b : ∀ τ ∈ Set.Ioc 0 t₁, |w0l τ| ≤ Mb ∧ |w0s τ| ≤ Mb := fun τ hτ ↦
    ⟨(hw0_M₁ τ hτ).1.trans (by linarith), (hw0_M₁ τ hτ).2.trans (by linarith)⟩
  have hw0_op_R₀ : ∀ t ∈ Set.Ioc 0 t₁,
      |(twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f w0l w0s).1 t| ≤ R₀ ∧
      |(twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f w0l w0s).2 t| ≤ R₀ :=
    hR₀_op hw0l_c hw0s_c hw0_M₁ (hs_ball_m w0l w0s hw0l_c hw0s_c (fun _ _ ↦ ⟨rfl, rfl⟩) hw0_b)
  have hcontr_step : ∀ wl₁ vs₁ wl₂ vs₂ : ℝ → ℝ, ∀ D : ℝ, 0 ≤ D →
      ContinuousOn wl₁ (Set.Ioc 0 t₁) → ContinuousOn vs₁ (Set.Ioc 0 t₁) →
      ContinuousOn wl₂ (Set.Ioc 0 t₁) → ContinuousOn vs₂ (Set.Ioc 0 t₁) →
      (∀ t ∈ Set.Ioc 0 t₀, wl₁ t = w0l t ∧ vs₁ t = w0s t) →
      (∀ t ∈ Set.Ioc 0 t₀, wl₂ t = w0l t ∧ vs₂ t = w0s t) →
      (∀ t ∈ Set.Ioc 0 t₁, |wl₁ t| ≤ Mb ∧ |vs₁ t| ≤ Mb) →
      (∀ t ∈ Set.Ioc 0 t₁, |wl₂ t| ≤ Mb ∧ |vs₂ t| ≤ Mb) →
      (∀ t ∈ Set.Ioc t₀ t₁, |wl₁ t - wl₂ t| ≤ D ∧ |vs₁ t - vs₂ t| ≤ D) →
      ∀ t ∈ Set.Ioc 0 t₁,
        max |(twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f wl₁ vs₁).1 t -
              (twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f wl₂ vs₂).1 t|
            |(twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f wl₁ vs₁).2 t -
              (twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f wl₂ vs₂).2 t| ≤ (1 / 2) * D := by
    intro wl₁ vs₁ wl₂ vs₂ D hD hwl₁_c hvs₁_c hwl₂_c hvs₂_c hp₁ hp₂ hwb₁ hwb₂ htail t ht
    rcases le_or_gt t t₀ with hle | hgt
    · have h1 := (continuousOn_twoPhaseVolterraStepOp ht₀ hlt ht₁T hMb_pos.le hs₀ hTl₀_cont hTl₀_s₀
        hTs₀_cont hTs₀_s₀ hqc_cont hqf_cont hwl₁_c hvs₁_c hwl₂_c hvs₂_c hwb₁ hwb₂
        (fun τ hτ ↦ ⟨(hp₁ τ hτ).1.trans (hp₂ τ hτ).1.symm, (hp₁ τ hτ).2.trans (hp₂ τ hτ).2.symm⟩)
        (fun τ hτ ↦ ⟨hσ₀.trans_le (hs_ball_m wl₁ vs₁ hwl₁_c hvs₁_c hp₁ hwb₁ τ hτ).1,
          by linarith [(hs_ball_m wl₁ vs₁ hwl₁_c hvs₁_c hp₁ hwb₁ τ hτ).2]⟩)).2.2 t ⟨ht.1, hle⟩
      rw [h1.1, h1.2, sub_self, sub_self, abs_zero, max_self]; positivity
    · have hc := hC_lip hD hwl₁_c hvs₁_c hwl₂_c hvs₂_c hwb₁ hwb₂
        (fun τ hτ ↦ ⟨(hp₁ τ hτ).1.trans (hp₂ τ hτ).1.symm, (hp₁ τ hτ).2.trans (hp₂ τ hτ).2.symm⟩)
        htail (hs_ball_m wl₁ vs₁ hwl₁_c hvs₁_c hp₁ hwb₁)
        (hs_ball_m wl₂ vs₂ hwl₂_c hvs₂_c hp₂ hwb₂) t ⟨hgt, ht.2⟩
      exact hc.trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [ht.2])) hC_pos.le).trans
          hsq_half) hD)
  obtain ⟨wl, ws, hwl_c, hws_c, hwp, hwb, hfix⟩ := exists_fixed_pair_of_half_contraction
    (ℱ := twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f) ht₀ hlt hMb_pos.le ⟨hw0l_c, hw0s_c⟩ hw0_b
    (fun wl ws hwl_c hws_c hp hwb ↦ by
      have hc := continuousOn_twoPhaseVolterraStepOp ht₀ hlt ht₁T hMb_pos.le hs₀ hTl₀_cont hTl₀_s₀
        hTs₀_cont hTs₀_s₀ hqc_cont hqf_cont hwl_c hws_c hw0l_c hw0s_c hwb hw0_b hp
        (fun τ hτ ↦ ⟨hσ₀.trans_le (hs_ball_m wl ws hwl_c hws_c hp hwb τ hτ).1,
          by linarith [(hs_ball_m wl ws hwl_c hws_c hp hwb τ hτ).2]⟩)
      refine ⟨hc.1, hc.2.1, fun t ht ↦ ⟨(hc.2.2 t ht).1.trans (hw0_past_op t ht).1,
        (hc.2.2 t ht).2.trans (hw0_past_op t ht).2⟩, fun t ht ↦ ?_⟩
      have hdiff := max_le_iff.mp (hcontr_step wl ws w0l w0s (Mb + M₁) (by positivity)
        hwl_c hws_c hw0l_c hw0s_c hp (fun _ _ ↦ ⟨rfl, rfl⟩) hwb hw0_b
        (fun τ hτ ↦ ⟨(abs_sub _ _).trans (by linarith [(hwb τ ⟨ht₀.trans_lt hτ.1, hτ.2⟩).1,
            (hw0_M₁ τ ⟨ht₀.trans_lt hτ.1, hτ.2⟩).1]),
          (abs_sub _ _).trans (by linarith [(hwb τ ⟨ht₀.trans_lt hτ.1, hτ.2⟩).2,
            (hw0_M₁ τ ⟨ht₀.trans_lt hτ.1, hτ.2⟩).2])⟩) t ht)
      have h0 := hw0_op_R₀ t ht
      have hl1 := abs_add_le
        ((twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f wl ws).1 t -
          (twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f w0l w0s).1 t)
        ((twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f w0l w0s).1 t)
      have hs1 := abs_add_le
        ((twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f wl ws).2 t -
          (twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f w0l w0s).2 t)
        ((twoPhaseVolterraStepOp t₁ M s₀ Tl₀ Ts₀ q_c q_f w0l w0s).2 t)
      rw [sub_add_cancel] at hl1 hs1
      exact ⟨by linarith, by linarith⟩)
    hcontr_step
  exact ⟨wl, ws, {
    T_pos := ht₁_pos
    vl_continuousOn := hwl_c
    vs_continuousOn := hws_c
    densities_bdd := ⟨Mb, hMb_pos.le, hwb⟩
    curve_eq := fun _ _ ↦ rfl
    interface_mem_Ioo := fun τ hτ ↦
      ⟨hσ₀.trans_le (hs_ball_m wl ws hwl_c hws_c hwp hwb τ hτ).1,
       by linarith [(hs_ball_m wl ws hwl_c hws_c hwp hwb τ hτ).2]⟩
    vl_volterra := fun t ht ↦ (hfix t ht).1.symm
    vs_volterra := fun t ht ↦ (hfix t ht).2.symm
  }⟩

/-- **Finite-horizon two-phase Volterra existence and uniqueness**: under the Cannon–Primicerio
hypotheses on `[0, T]` (`T > 0`), there exists a unique two-phase Volterra pair `(vl, vs, s)` on
`[0, T]`, constructed by uniform step continuation reset at every step by the a priori barriers of
`TwoPhaseBarriers`. -/
theorem exists_twoPhaseVolterraPair_horizon {T : ℝ}
    {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ TlBar TsBar ηl ηs qcBar qfBar : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ}
    (hT : 0 < T) (hs₀ : s₀ ∈ Set.Ioo 0 M.domainLength)
    (hTl₀_cont : ContinuousOn Tl₀ (Set.Icc 0 s₀))
    (hTs₀_cont : ContinuousOn Ts₀ (Set.Icc s₀ M.domainLength))
    (hTlBar : 0 < TlBar) (hTsBar : 0 < TsBar) (hηl : 0 < ηl) (hηs : 0 < ηs)
    (hqcBar : 0 < qcBar) (hqfBar : 0 < qfBar)
    (hTl₀_barrier : ∀ x ∈ Set.Icc 0 s₀,
      Tl₀ x - M.meltingTemp ∈ Set.Icc 0
        (TlBar * (1 - Real.exp (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀)))))
    (hTs₀_barrier : ∀ x ∈ Set.Icc s₀ M.domainLength,
      Ts₀ x - M.meltingTemp ∈ Set.Icc
        (-TsBar * (1 - Real.exp (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (x - s₀)))) 0)
    (hqc_cont : ContinuousOn q_c (Set.Icc 0 T)) (hqf_cont : ContinuousOn q_f (Set.Icc 0 T))
    (hqc_bounds : ∀ t ∈ Set.Icc 0 T, q_c t ∈ Set.Icc 0 qcBar)
    (hqf_bounds : ∀ t ∈ Set.Icc 0 T, q_f t ∈ Set.Icc 0 qfBar)
    (hsmall :
      let εl := max TlBar (qcBar * M.domainLength * M.liquidConductivity⁻¹)
      let εs := max TsBar (qfBar * M.domainLength * M.solidConductivity⁻¹)
      max ((M.liquidConductivity * εl / M.liquidDiffusivity) *
            (1 + M.liquidDiffusivity / (M.domainLength ^ 2 * ηl)))
          ((M.solidConductivity * εs / M.solidDiffusivity) *
            (1 + M.solidDiffusivity / (M.domainLength ^ 2 * ηs))) <
        M.latentHeatVol / 4)
    (hE_open : ∀ t ∈ Set.Icc 0 T,
      M.latentHeatVol * _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ +
        ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ) ∈ Set.Ioo 0 (M.latentHeatVol * M.domainLength)) :
    ∃ vl vs s : ℝ → ℝ, IsTwoPhaseVolterraPair T M s₀ Tl₀ Ts₀ q_c q_f vl vs s ∧
      ∀ vl' vs' s' : ℝ → ℝ, IsTwoPhaseVolterraPair T M s₀ Tl₀ Ts₀ q_c q_f vl' vs' s' →
        Set.EqOn vl' vl (Set.Ioc 0 T) ∧ Set.EqOn vs' vs (Set.Ioc 0 T) ∧
        Set.EqOn s' s (Set.Icc 0 T) := by
  have hTl₀_s₀ : Tl₀ s₀ = M.meltingTemp := by
    have h := hTl₀_barrier s₀ ⟨hs₀.1.le, le_rfl⟩; simp at h; linarith
  have hTs₀_s₀ : Ts₀ s₀ = M.meltingTemp := by
    have h := hTs₀_barrier s₀ ⟨le_rfl, hs₀.2.le⟩; simp at h; linarith
  have hkl := M.liquidConductivity_pos; have hαl := M.liquidDiffusivity_pos
  have hks := M.solidConductivity_pos
  have hγ := M.latentHeatVol_pos; have hL := M.domainLength_pos
  set M₀ := max TlBar TsBar
  set C₀ := max (TlBar * M.domainLength * ηl * M.liquidDiffusivity⁻¹)
    (TsBar * M.domainLength * ηs * M.solidDiffusivity⁻¹)
  have hM₀ : 0 ≤ M₀ := hTlBar.le.trans (le_max_left _ _)
  have hC₀ : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
  have hTl₀_bdd : ∀ x ∈ Set.Icc 0 s₀,
      0 ≤ Tl₀ x - M.meltingTemp ∧ Tl₀ x - M.meltingTemp ≤ M₀ ∧
        Tl₀ x - M.meltingTemp ≤ C₀ * (s₀ - x) := fun x hx ↦ by
    have hb := hTl₀_barrier x hx
    have ha := Real.add_one_le_exp (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀))
    have hexp := Real.exp_pos (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀))
    have h1 : Tl₀ x - M.meltingTemp ≤ TlBar := by nlinarith [hb.2]
    have h2 : Tl₀ x - M.meltingTemp ≤
        (TlBar * M.domainLength * ηl * M.liquidDiffusivity⁻¹) * (s₀ - x) := by
      have : 1 - Real.exp (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀)) ≤
          M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (s₀ - x) := by linarith
      nlinarith [hb.2]
    exact ⟨hb.1, h1.trans (le_max_left _ _),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hx.2))⟩
  have hTs₀_bdd : ∀ y ∈ Set.Icc 0 (M.domainLength - s₀),
      0 ≤ M.meltingTemp - Ts₀ (M.domainLength - y) ∧
        M.meltingTemp - Ts₀ (M.domainLength - y) ≤ M₀ ∧
        M.meltingTemp - Ts₀ (M.domainLength - y) ≤ C₀ * (M.domainLength - s₀ - y) := fun y hy ↦ by
    have hLy : M.domainLength - y ∈ Set.Icc s₀ M.domainLength :=
      ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hb := hTs₀_barrier (M.domainLength - y) hLy
    have ha := Real.add_one_le_exp
      (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (M.domainLength - y - s₀))
    have hexp := Real.exp_pos
      (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (M.domainLength - y - s₀))
    have h1 : M.meltingTemp - Ts₀ (M.domainLength - y) ≤ TsBar := by nlinarith [hb.1]
    have h2 : M.meltingTemp - Ts₀ (M.domainLength - y) ≤
        (TsBar * M.domainLength * ηs * M.solidDiffusivity⁻¹) * (M.domainLength - s₀ - y) := by
      have : 1 - Real.exp (-M.domainLength * ηs * M.solidDiffusivity⁻¹ *
          (M.domainLength - y - s₀)) ≤
          M.domainLength * ηs * M.solidDiffusivity⁻¹ * (M.domainLength - s₀ - y) := by linarith
      nlinarith [hb.1]
    exact ⟨by linarith [hb.2], h1.trans (le_max_right _ _),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [hy.2]))⟩
  set Mq := max qcBar qfBar
  have hMq : 0 ≤ Mq := hqcBar.le.trans (le_max_left _ _)
  have hqc_bdd : ∀ τ ∈ Set.Icc 0 T, |q_c τ| ≤ Mq := fun τ hτ ↦ by
    rw [abs_of_nonneg (hqc_bounds τ hτ).1]; exact (hqc_bounds τ hτ).2.trans (le_max_left _ _)
  have hqf_bdd : ∀ τ ∈ Set.Icc 0 T, |q_f τ| ≤ Mq := fun τ hτ ↦ by
    rw [abs_of_nonneg (hqf_bounds τ hτ).1]; exact (hqf_bounds τ hτ).2.trans (le_max_right _ _)
  let E : ℝ → ℝ := fun t ↦
    M.latentHeatVol * _root_.StefanProblem.twoPhaseAsymptoticInterface M s₀ Tl₀ Ts₀ +
      ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ)
  have hE_cont : ContinuousOn E (Set.Icc 0 T) := by
    have hsub_c : ContinuousOn (fun r ↦ q_c r - q_f r) (Set.Icc 0 T) := hqc_cont.sub hqf_cont
    refine continuousOn_const.add
      (LipschitzOnWith.of_dist_le_mul (K := ⟨qcBar + qfBar, by positivity⟩)
        fun x hx y hy ↦ ?_).continuousOn
    have hsub_i : (∫ r in (0 : ℝ)..x, (q_c r - q_f r)) - ∫ r in (0 : ℝ)..y, (q_c r - q_f r) =
        ∫ r in y..x, (q_c r - q_f r) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hsub_c.mono (Set.uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hy)).intervalIntegrable)
        ((hsub_c.mono (Set.uIcc_subset_Icc hy hx)).intervalIntegrable)]; ring
    rw [Real.dist_eq, hsub_i, Real.dist_eq]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
      (C := qcBar + qfBar) (f := fun r ↦ q_c r - q_f r) fun r hr ↦ by
        have hrm := Set.uIcc_subset_Icc hy hx (Set.uIoc_subset_uIcc hr)
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hqc_bounds r hrm).1,
          abs_of_nonneg (hqf_bounds r hrm).1]; linarith [(hqc_bounds r hrm).2,
            (hqf_bounds r hrm).2])
    rwa [Real.norm_eq_abs] at hle
  obtain ⟨t_lo, ht_lo, hE_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT.le⟩ hE_cont
  obtain ⟨t_hi, ht_hi, hE_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩ hE_cont
  set m_E := min (E t_lo) (M.latentHeatVol * M.domainLength - E t_hi)
  have hm_E : 0 < m_E := lt_min (hE_open t_lo ht_lo).1 (sub_pos.mpr (hE_open t_hi ht_hi).2)
  set δ_T := 2 * m_E / (3 * M.latentHeatVol)
  have hδ_T : 0 < δ_T := by positivity
  have hδ_E : ∀ t ∈ Set.Icc 0 T,
      δ_T ≤ 2 * E t / (3 * M.latentHeatVol) ∧
      δ_T ≤ 2 * (M.latentHeatVol * M.domainLength - E t) / (3 * M.latentHeatVol) := fun t ht ↦
    ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((min_le_left _ _).trans (isMinOn_iff.mp hE_min t ht)) zero_le_two) (by positivity),
     div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans (sub_le_sub_left (isMaxOn_iff.mp hE_max t ht) _)) zero_le_two)
        (by positivity)⟩
  have hs₀_margin : δ_T < s₀ ∧ s₀ < M.domainLength - δ_T := by
    have hE0_open := hE_open 0 ⟨le_rfl, hT.le⟩
    simp only [intervalIntegral.integral_same, add_zero] at hE0_open
    have hm := initial_enthalpy_margin hs₀ hTl₀_cont hTs₀_cont hTlBar hTsBar hηl hηs
      hTl₀_barrier hTs₀_barrier hsmall hE0_open
    have h0 := hδ_E 0 ⟨le_rfl, hT.le⟩
    simp only [E, intervalIntegral.integral_same, add_zero] at h0
    exact ⟨h0.1.trans_lt hm.1, by linarith [hm.2, h0.2]⟩
  set Λ_T := max (max (M.domainLength * ηl) (M.domainLength * ηs))
    (max (M.liquidDiffusivity / δ_T * Real.log 3) (M.solidDiffusivity / δ_T * Real.log 3))
  have : 0 < Λ_T :=
    (mul_pos hL hηl).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  set M₁ := max ((3 * M.latentHeatVol / (4 * M.liquidConductivity)) * Λ_T)
    ((3 * M.latentHeatVol / (4 * M.solidConductivity)) * Λ_T)
  have hM₁ : 0 < M₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨R₀, hR₀_pos, hR₀_op⟩ := abs_twoPhaseVolterraStepOp_le hT hs₀ hM₀ hC₀ hMq hM₁.le
    (half_pos hδ_T) hTl₀_cont hTl₀_bdd hTs₀_cont hTs₀_bdd hqc_cont hqf_cont hqc_bdd hqf_bdd
  set Mb := 2 * R₀ + M₁ + 1
  have hMb_pos : 0 < Mb := by linarith
  obtain ⟨C_lip, hC_pos, hC_lip⟩ := abs_twoPhaseVolterraStepOp_sub_le hT hs₀ hM₀ hC₀ hMq hMb_pos.le
    (half_pos hδ_T) hTl₀_cont hTl₀_bdd hTs₀_cont hTs₀_bdd hqc_cont hqf_cont hqc_bdd hqf_bdd
  set cγ := (M.liquidConductivity + M.solidConductivity) / M.latentHeatVol
  have : 0 < cγ := by positivity
  set η_step := min 1 (min ((δ_T / 2) / (cγ * Mb + 1)) ((1 / (2 * C_lip)) ^ 2))
  have hη_pos : 0 < η_step := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hind : ∀ n : ℕ, 0 < min T ((n : ℝ) * η_step) →
      ∃ vl vs : ℝ → ℝ, IsTwoPhaseVolterraPair (min T ((n : ℝ) * η_step)) M s₀ Tl₀ Ts₀ q_c q_f
        vl vs (twoPhaseCurve M s₀ vl vs) := by
    intro n; induction n with
    | zero => intro hpos; simp [min_eq_right hT.le] at hpos
    | succ n ih =>
      intro _
      set t₀ := min T ((n : ℝ) * η_step)
      set t₁ := min T (((n + 1 : ℕ) : ℝ) * η_step)
      rcases eq_or_lt_of_le (show t₀ ≤ t₁ by apply min_le_min le_rfl; push_cast; nlinarith) with
        heq | hlt
      · rw [← heq]; exact ih (by rw [heq]; exact lt_min hT (by positivity))
      · have hδ_η : t₁ - t₀ ≤ η_step := by
          have h1 : t₁ ≤ ((n + 1 : ℕ) : ℝ) * η_step := min_le_right _ _
          have h2 : t₀ = (n : ℝ) * η_step := by
            rcases le_or_gt T ((n : ℝ) * η_step) with hle | hgt
            · exfalso
              have : t₀ = T := min_eq_left hle
              have : t₁ = T := min_eq_left (by push_cast; linarith)
              linarith
            · exact min_eq_right hgt.le
          push_cast at h1; linarith
        have hsep : (t₁ - t₀) * (cγ * Mb) ≤ δ_T / 2 := by
          have h1 : t₁ - t₀ ≤ (δ_T / 2) / (cγ * Mb + 1) :=
            hδ_η.trans ((min_le_right _ _).trans (min_le_left _ _))
          calc (t₁ - t₀) * (cγ * Mb) ≤ ((δ_T / 2) / (cγ * Mb + 1)) * (cγ * Mb + 1) :=
                mul_le_mul h1 (by linarith) (by positivity) (by positivity)
            _ = δ_T / 2 := div_mul_cancel₀ _ (by positivity)
        have hsq_half : C_lip * Real.sqrt (t₁ - t₀) ≤ 1 / 2 := by
          have h1 : t₁ - t₀ ≤ (1 / (2 * C_lip)) ^ 2 :=
            hδ_η.trans ((min_le_right _ _).trans (min_le_right _ _))
          have h2 : Real.sqrt (t₁ - t₀) ≤ 1 / (2 * C_lip) :=
            (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
          calc C_lip * Real.sqrt (t₁ - t₀) ≤ C_lip * (1 / (2 * C_lip)) :=
                mul_le_mul_of_nonneg_left h2 hC_pos.le
            _ = 1 / 2 := by field_simp [hC_pos.ne']
        have ht₀_nn : 0 ≤ t₀ := le_min hT.le (by positivity)
        have ht₁T : t₁ ≤ T := min_le_left _ _
        refine exists_twoPhaseVolterraPair_step_ext ht₀_nn hlt ht₁T (hδ_η.trans (min_le_left _ _))
          hs₀ hTl₀_cont hTl₀_s₀ hTs₀_cont hTs₀_s₀ hTlBar hTsBar hηl hηs hqcBar hqfBar
          hTl₀_barrier hTs₀_barrier hqc_cont hqf_cont hqc_bounds hqf_bounds hsmall hE_open
          hδ_T hδ_E hs₀_margin rfl hR₀_pos rfl hC_pos hsep hsq_half
          (fun wl vs ↦ hR₀_op (ht₀_nn.trans_lt hlt) ht₁T)
          (fun D wl₁ vs₁ wl₂ vs₂ hD ↦ hC_lip ht₀_nn hlt ht₁T (hδ_η.trans (min_le_left _ _)) hD) ?_
        rcases eq_or_lt_of_le ht₀_nn with h0 | hpos
        · exact Or.inl h0.symm
        · exact Or.inr (ih hpos)
  obtain ⟨N, hN⟩ := exists_nat_gt (T / η_step)
  have hTN : T ≤ (N : ℝ) * η_step := ((div_lt_iff₀ hη_pos).mp hN).le
  have hmin_eq : min T ((N : ℝ) * η_step) = T := min_eq_left hTN
  obtain ⟨vl, vs, hp⟩ := hind N (by rwa [hmin_eq])
  rw [hmin_eq] at hp
  exact ⟨vl, vs, twoPhaseCurve M s₀ vl vs, hp, fun vl' vs' s' hp' ↦
    twoPhaseVolterraPair_unique hs₀ hM₀ hC₀ hTl₀_cont hTl₀_bdd hTs₀_cont hTs₀_bdd
      hqc_cont hqf_cont hp' hp⟩

end StepContinuation

end PaperLib.StefanProblem
