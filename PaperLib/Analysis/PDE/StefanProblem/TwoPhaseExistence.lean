/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.StefanProblem.Defs
public import PaperLib.Analysis.PDE.StefanProblem.TwoPhaseBarriers

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import PaperLib.Analysis.PDE.OnePhaseStefan.HeatKernelBounds
import PaperLib.Analysis.PDE.OnePhaseStefan.InitialPotential
import PaperLib.Analysis.PDE.OnePhaseStefan.SingleLayerPotential
import PaperLib.Analysis.PDE.OnePhaseStefan.LayerRepresentation
import PaperLib.Analysis.PDE.StefanProblem.PhaseLayerPotentials
import PaperLib.Analysis.PDE.StefanProblem.SmoothFluxRegularity
import PaperLib.Analysis.PDE.StefanProblem.TwoPhaseVolterra
import PaperLib.Analysis.PDE.StefanProblem.TwoPhaseContraction
import PaperLib.Analysis.PDE.StefanProblem.VolterraForcingRegularity
import PaperLib.Analysis.PDE.StefanProblem.VolterraRegularity

/-!
# Finite-Horizon and Global Classical Existence for the Two-Phase Stefan Problem

Assembles the finite-horizon two-phase Volterra existence and uniqueness theory
(`TwoPhaseVolterra`), the interior `C^1` front-density regularity theorem (`VolterraRegularity`,
`VolterraForcingRegularity`), and the up-to-the-boundary `C^{2,1}` smooth-flux regularity theorem
(`SmoothFluxRegularity`) to prove both finite-horizon classical existence on `[0, T]` and global
classical existence on `[0, ∞)` (with empty jump set `J = ∅` and liquid smooth-flux regularity) for
the Cannon–Primicerio 1D two-phase Stefan problem under standard Lean axioms.

## Main results

* `PaperLib.StefanProblem.exists_twoPhaseHorizonSol_cannonPrimicerio`: finite-horizon classical
  two-phase Stefan existence on `[0, T]` under Cannon–Primicerio hypotheses.
* `PaperLib.StefanProblem.exists_twoPhaseClassicalSol_cannonPrimicerio_proof`: global classical
  two-phase Stefan existence on `[0, ∞)` with `J = ∅` and up-to-the-boundary `C^{2,1}` liquid
  regularity on smooth-flux intervals.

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

/-! ### 1. Finite-Horizon Classical Existence -/

section FiniteHorizonExistence

/-- **Finite-horizon classical existence for the two-phase Stefan problem** under Cannon–Primicerio
hypotheses on `[0, T]` (`T > 0`). -/
theorem exists_twoPhaseHorizonSol_cannonPrimicerio {T : ℝ}
    {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ TlBar TsBar ηl ηs qcBar qfBar : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ}
    (hT : 0 < T) (hs₀ : s₀ ∈ Set.Ioo 0 M.domainLength)
    (hTl₀_cont : ContinuousOn Tl₀ (Set.Icc 0 s₀))
    (hTs₀_cont : ContinuousOn Ts₀ (Set.Icc s₀ M.domainLength))
    (hTl₀_s₀ : Tl₀ s₀ = M.meltingTemp) (hTs₀_s₀ : Ts₀ s₀ = M.meltingTemp)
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
    ∃ (Tl Ts : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsTwoPhaseHorizonSol T M s₀ Tl₀ Ts₀ q_c q_f Tl Ts s := by
  obtain ⟨vl, vs, s, hp, -⟩ := exists_twoPhaseVolterraPair_horizon hT hs₀ hTl₀_cont hTs₀_cont
    hTlBar hTsBar hηl hηs hqcBar hqfBar hTl₀_barrier hTs₀_barrier hqc_cont hqf_cont
    hqc_bounds hqf_bounds hsmall hE_open
  obtain ⟨hhor, -, -⟩ := hp.toHorizonSol hTl₀_cont hTl₀_s₀ hTs₀_cont hTs₀_s₀ hqc_cont hqf_cont
  exact ⟨_, _, s, hhor⟩

end FiniteHorizonExistence

/-! ### 2. Scaled Volterra Decomposition and Liquid Smooth-Flux Regularity -/

section SmoothFluxHelper

private theorem scaled_curvePotentialX_eq_integral_t {α T L Mμ : ℝ} {γ μ : ℝ → ℝ}
    (hα : 0 < α)
    (hγ_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |γ t₁ - γ t₂| ≤ L * |t₁ - t₂|)
    (hμ_cont : ContinuousOn μ (Set.Ioc 0 T))
    (hμ_bdd : ∀ τ ∈ Set.Icc 0 T, |μ τ| ≤ Mμ)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    curvePotentialX (α * T) (fun σ ↦ γ (σ / α)) (fun σ ↦ μ (σ / α)) x (α * t) =
      ∫ τ in (0 : ℝ)..t, causalHeatKernelX (x - γ τ) (α * (t - τ)) * (α * μ τ) := by
  have hdiv_Icc : ∀ {σ : ℝ}, σ ∈ Set.Icc 0 (α * T) → σ / α ∈ Set.Icc 0 T := fun {σ} hσ ↦
    ⟨div_nonneg hσ.1 hα.le, (div_le_iff₀ hα).mpr (by linarith [hσ.2])⟩
  have hdiv_Ioc : MapsTo (fun σ : ℝ ↦ σ / α) (Set.Ioc 0 (α * T)) (Set.Ioc 0 T) := fun σ hσ ↦
    ⟨div_pos hσ.1 hα, (div_le_iff₀ hα).mpr (by linarith [hσ.2])⟩
  have hγ_lip' : ∀ σ₁ ∈ Set.Icc 0 (α * T), ∀ σ₂ ∈ Set.Icc 0 (α * T),
      |γ (σ₁ / α) - γ (σ₂ / α)| ≤ (L / α) * |σ₁ - σ₂| := fun σ₁ h₁ σ₂ h₂ ↦ by
    have h := hγ_lip (σ₁ / α) (hdiv_Icc h₁) (σ₂ / α) (hdiv_Icc h₂)
    rw [← sub_div, abs_div, abs_of_pos hα] at h
    calc |γ (σ₁ / α) - γ (σ₂ / α)| ≤ L * (|σ₁ - σ₂| / α) := h
      _ = (L / α) * |σ₁ - σ₂| := by ring
  have hμ_meas' : AEStronglyMeasurable (fun σ ↦ μ (σ / α))
      (volume.restrict (Set.Ioc 0 (α * T))) :=
    (hμ_cont.comp (continuous_id.div_const α).continuousOn hdiv_Ioc).aestronglyMeasurable
      measurableSet_Ioc
  have hμ_bdd' : ∀ σ ∈ Set.Icc 0 (α * T), |μ (σ / α)| ≤ Mμ :=
    fun σ hσ ↦ hμ_bdd (σ / α) (hdiv_Icc hσ)
  have hαt : α * t ∈ Set.Icc 0 (α * T) :=
    ⟨mul_nonneg hα.le ht.1, mul_le_mul_of_nonneg_left ht.2 hα.le⟩
  rw [curvePotentialX_eq_integral_t hγ_lip' hμ_meas' hμ_bdd' x hαt]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun σ ↦ causalHeatKernelX (x - γ (σ / α)) (α * t - σ) * μ (σ / α)) hα.ne' (a := (0 : ℝ))
    (b := t)
  simp only [mul_zero] at hcomp
  have hcomp' : (∫ σ in (0 : ℝ)..(α * t),
      causalHeatKernelX (x - γ (σ / α)) (α * t - σ) * μ (σ / α)) =
      α * ∫ τ in (0 : ℝ)..t,
        causalHeatKernelX (x - γ (α * τ / α)) (α * t - α * τ) * μ (α * τ / α) := by
    rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
  rw [hcomp', ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [mul_div_cancel_left₀ τ hα.ne', show α * t - α * τ = α * (t - τ) by ring]
  ring

private theorem phaseLayerTempX_eq_forcing_add_diag {α T r₀ L Mq Mv : ℝ} {u₀ q r v : ℝ → ℝ}
    (hα : 0 < α)
    (hq_cont : ContinuousOn q (Set.Ioc 0 T))
    (hq_bdd : ∀ τ ∈ Set.Icc 0 T, |q τ| ≤ Mq)
    (hr_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |r t₁ - r t₂| ≤ L * |t₁ - t₂|)
    (hv_cont : ContinuousOn v (Set.Ioc 0 T))
    (hv_bdd : ∀ τ ∈ Set.Icc 0 T, |v τ| ≤ Mv)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    2 * phaseLayerTempX α T r₀ u₀ q r v (r t) t =
      (2 * initPotentialX r₀ u₀ (r t) (α * t) +
        4 * (∫ τ in (0 : ℝ)..t, causalHeatKernelX (r t) (α * (t - τ)) * (α * q τ)) +
        2 * (∫ τ in (0 : ℝ)..t, causalHeatKernelX (r t + r τ) (α * (t - τ)) * (α * v τ))) +
      2 * (∫ τ in (0 : ℝ)..t, causalHeatKernelX (r t - r τ) (α * (t - τ)) * (α * v τ)) := by
  have h0_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      |(0 : ℝ) - 0| ≤ (0 : ℝ) * |t₁ - t₂| := fun _ _ _ _ ↦ by simp
  have hneg_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      |(-r t₁) - (-r t₂)| ≤ L * |t₁ - t₂| := fun t₁ h₁ t₂ h₂ ↦ by
    rw [show -r t₁ - -r t₂ = -(r t₁ - r t₂) by ring, abs_neg]; exact hr_lip t₁ h₁ t₂ h₂
  rw [phaseLayerTempX_eq_stefanLayerTempX, stefanLayerTempX_def]
  have h1 := scaled_curvePotentialX_eq_integral_t (γ := fun _ ↦ (0 : ℝ)) hα h0_lip
    hq_cont hq_bdd (r t) ht
  have h2 := scaled_curvePotentialX_eq_integral_t hα hr_lip hv_cont hv_bdd (r t) ht
  have h3 := scaled_curvePotentialX_eq_integral_t (γ := fun τ ↦ -r τ) hα hneg_lip
    hv_cont hv_bdd (r t) ht
  simp only [sub_zero, sub_neg_eq_add] at h1 h3
  rw [h1, h2, h3]; ring

private theorem horizon_volterra_vl_c1 {T a b δ Mv Mv' Ls Mql Mqf : ℝ}
    {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f vl vs s : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hbT : b < T) (hδ : 0 < δ)
    (hs₀ : s₀ ∈ Set.Ioo 0 M.domainLength)
    (hTl₀_cont : ContinuousOn Tl₀ (Set.Icc 0 s₀)) (hTl₀_s₀ : Tl₀ s₀ = M.meltingTemp)
    (hTs₀_cont : ContinuousOn Ts₀ (Set.Icc s₀ M.domainLength)) (hTs₀_s₀ : Ts₀ s₀ = M.meltingTemp)
    (hqc_cont : ContinuousOn q_c (Set.Icc 0 T)) (hqf_cont : ContinuousOn q_f (Set.Icc 0 T))
    (hp : IsTwoPhaseVolterraPair T M s₀ Tl₀ Ts₀ q_c q_f vl vs s)
    (hvb : ∀ τ ∈ Set.Ioc 0 T, |vl τ| ≤ Mv ∧ |vs τ| ≤ Mv)
    (hvl_b' : ∀ τ ∈ Set.Icc 0 T, |vl τ| ≤ Mv') (hvs_b' : ∀ τ ∈ Set.Icc 0 T, |vs τ| ≤ Mv')
    (hql_bdd : ∀ τ ∈ Set.Icc 0 T, |q_c τ / M.liquidConductivity| ≤ Mql)
    (hqf_bdd : ∀ τ ∈ Set.Icc 0 T, |q_f τ / M.solidConductivity| ≤ Mqf)
    (hs_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |s t₁ - s t₂| ≤ Ls * |t₁ - t₂|)
    (hs_lo : ∀ τ ∈ Set.Icc 0 T, δ ≤ s τ)
    (hr_lo : ∀ τ ∈ Set.Icc 0 T, δ ≤ M.domainLength - s τ) :
    ∀ t₀ ∈ Set.Ioo a b, HasDerivAt vl (deriv vl t₀) t₀ ∧ ContinuousAt (deriv vl) t₀ := by
  have hT : 0 < T := hp.T_pos
  have hαl := M.liquidDiffusivity_pos; have hαs := M.solidDiffusivity_pos
  have hr_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      |(M.domainLength - s t₁) - (M.domainLength - s t₂)| ≤ Ls * |t₁ - t₂| :=
    fun t₁ h₁ t₂ h₂ ↦ by
      rw [show M.domainLength - s t₁ - (M.domainLength - s t₂) = -(s t₁ - s t₂) by ring, abs_neg]
      exact hs_lip t₁ h₁ t₂ h₂
  have hs_cont : ContinuousOn s (Set.Icc 0 T) := continuousOn_of_lipschitz_Icc hs_lip
  let ql : ℝ → ℝ := fun τ ↦ q_c τ / M.liquidConductivity
  let qf : ℝ → ℝ := fun τ ↦ q_f τ / M.solidConductivity
  have hql_ioc : ContinuousOn ql (Set.Ioc 0 T) :=
    (hqc_cont.div_const _).mono Set.Ioc_subset_Icc_self
  have hqf_ioc : ContinuousOn qf (Set.Ioc 0 T) :=
    (hqf_cont.div_const _).mono Set.Ioc_subset_Icc_self
  have hql_meas : AEStronglyMeasurable ql (volume.restrict (Set.Ioc 0 T)) :=
    hql_ioc.aestronglyMeasurable measurableSet_Ioc
  have hqf_meas : AEStronglyMeasurable qf (volume.restrict (Set.Ioc 0 T)) :=
    hqf_ioc.aestronglyMeasurable measurableSet_Ioc
  have hvl_meas : AEStronglyMeasurable vl (volume.restrict (Set.Ioc 0 T)) :=
    hp.vl_continuousOn.aestronglyMeasurable measurableSet_Ioc
  have hvs_meas : AEStronglyMeasurable vs (volume.restrict (Set.Ioc 0 T)) :=
    hp.vs_continuousOn.aestronglyMeasurable measurableSet_Ioc
  let s' : ℝ → ℝ := fun τ ↦ (-M.liquidConductivity * vl τ + M.solidConductivity * vs τ) /
    M.latentHeatVol
  have hs'_cont_ioc : ContinuousOn s' (Set.Ioc 0 T) :=
    ((continuousOn_const.mul hp.vl_continuousOn).add
      (continuousOn_const.mul hp.vs_continuousOn)).div_const _
  have hs_deriv_ioo : ∀ τ ∈ Set.Ioo 0 T, HasDerivAt s (s' τ) τ := fun τ hτ ↦ by
    have hd := (twoPhaseCurve_hasDerivWithinAt (M := M) (s₀ := s₀) hp.vl_continuousOn
      hp.vs_continuousOn hvb ⟨hτ.1, hτ.2.le⟩).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with r hr
    exact hp.curve_eq r ⟨hr.1.le, hr.2.le⟩
  have hs_eq_c : ∀ t ∈ Set.Icc 0 T, s t = s 0 + ∫ τ in (0 : ℝ)..t,
      ((-M.liquidConductivity / M.latentHeatVol) * vl τ +
        (M.solidConductivity / M.latentHeatVol) * vs τ) := fun t ht ↦ by
    rw [hp.curve_eq 0 ⟨le_rfl, hT.le⟩, twoPhaseCurve_zero, hp.curve_eq t ht,
      twoPhaseCurve_eq_add_div, ← intervalIntegral.integral_div]
    congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_; ring
  have hul0_c : ContinuousOn (fun x ↦ Tl₀ x - M.meltingTemp) (Set.Icc 0 s₀) :=
    hTl₀_cont.sub continuousOn_const
  have hus0_c : ContinuousOn (fun y ↦ M.meltingTemp - Ts₀ (M.domainLength - y))
      (Set.Icc 0 (M.domainLength - s₀)) :=
    continuousOn_const.sub (hTs₀_cont.comp
      (by fun_prop : ContinuousOn (fun y : ℝ ↦ M.domainLength - y) _)
      fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  intro t₀ ht₀
  set a₀ : ℝ := (a + t₀) / 2
  set b₀ : ℝ := (t₀ + b) / 2
  have ha₀ : 0 < a₀ := by dsimp [a₀]; linarith [ht₀.1]
  have hab₀ : a₀ < b₀ := by dsimp [a₀, b₀]; linarith [ht₀.1, ht₀.2]
  have hb₀T : b₀ ≤ T := by dsimp [b₀]; linarith [ht₀.2]
  have ht₀_mem : t₀ ∈ Set.Ioo a₀ b₀ :=
    ⟨by dsimp [a₀]; linarith [ht₀.1], by dsimp [b₀]; linarith [ht₀.2]⟩
  have hsub_ioc : Set.Icc a₀ b₀ ⊆ Set.Ioc 0 T := fun r hr ↦ ⟨by linarith [hr.1], hr.2.trans hb₀T⟩
  obtain ⟨f₁', hf₁'_cont, hf₁_deriv⟩ := phase_volterra_forcing_c1 ha₀ hab₀ hb₀T hαl hs₀.1 hδ
    hul0_c (by simp [hTl₀_s₀]) hql_meas hql_bdd hvl_meas hvl_b' hs_lip hs_lo
    (hs'_cont_ioc.mono hsub_ioc)
    (fun t ht ↦ hs_deriv_ioo t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨f₂', hf₂'_cont, hf₂_deriv⟩ := phase_volterra_forcing_c1
    (s := fun τ ↦ M.domainLength - s τ) (s' := fun τ ↦ -s' τ) ha₀ hab₀ hb₀T hαs
    (sub_pos.mpr hs₀.2) hδ hus0_c (by simp [hTs₀_s₀]) hqf_meas hqf_bdd hvs_meas hvs_b'
    hr_lip hr_lo (hs'_cont_ioc.mono hsub_ioc).neg
    (fun t ht ↦ ((hasDerivAt_const t M.domainLength).sub
      (hs_deriv_ioo t ⟨by linarith [ht.1], by linarith [ht.2]⟩)).congr_deriv (zero_sub _))
  let f₁ : ℝ → ℝ := fun r ↦
    2 * initPotentialX s₀ (fun x ↦ Tl₀ x - M.meltingTemp) (s r) (M.liquidDiffusivity * r) +
    4 * (∫ τ in (0 : ℝ)..r,
      causalHeatKernelX (s r) (M.liquidDiffusivity * (r - τ)) * (M.liquidDiffusivity * ql τ)) +
    2 * (∫ τ in (0 : ℝ)..r,
      causalHeatKernelX (s r + s τ) (M.liquidDiffusivity * (r - τ)) *
        (M.liquidDiffusivity * vl τ))
  let f₂ : ℝ → ℝ := fun r ↦
    2 * initPotentialX (M.domainLength - s₀)
      (fun y ↦ M.meltingTemp - Ts₀ (M.domainLength - y))
      (M.domainLength - s r) (M.solidDiffusivity * r) +
    4 * (∫ τ in (0 : ℝ)..r,
      causalHeatKernelX (M.domainLength - s r) (M.solidDiffusivity * (r - τ)) *
        (M.solidDiffusivity * qf τ)) +
    2 * (∫ τ in (0 : ℝ)..r,
      causalHeatKernelX ((M.domainLength - s r) + (M.domainLength - s τ))
        (M.solidDiffusivity * (r - τ)) * (M.solidDiffusivity * vs τ))
  have hvolt₁ : ∀ t ∈ Set.Icc a₀ b₀, vl t = f₁ t + 2 * ∫ τ in (0 : ℝ)..t,
      causalHeatKernelX (1 * (s t - s τ)) (M.liquidDiffusivity * (t - τ)) *
        (M.liquidDiffusivity * vl τ) := fun t ht ↦ by
    have ht_ioc := hsub_ioc ht
    rw [hp.vl_volterra t ht_ioc, phaseLayerTempX_eq_forcing_add_diag hαl hql_ioc hql_bdd
      hs_lip hp.vl_continuousOn hvl_b' ⟨ht_ioc.1.le, ht_ioc.2⟩]
    congr 1; congr 1
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [one_mul]
  have hvolt₂ : ∀ t ∈ Set.Icc a₀ b₀, vs t = f₂ t + 2 * ∫ τ in (0 : ℝ)..t,
      causalHeatKernelX ((-1) * (s t - s τ)) (M.solidDiffusivity * (t - τ)) *
        (M.solidDiffusivity * vs τ) := fun t ht ↦ by
    have ht_ioc := hsub_ioc ht
    rw [hp.vs_volterra t ht_ioc, phaseLayerTempX_eq_forcing_add_diag hαs hqf_ioc hqf_bdd
      hr_lip hp.vs_continuousOn hvs_b' ⟨ht_ioc.1.le, ht_ioc.2⟩]
    congr 1; congr 1
    exact intervalIntegral.integral_congr fun τ _ ↦ by
      rw [show (M.domainLength - s t) - (M.domainLength - s τ) = (-1) * (s t - s τ) by ring]
  obtain ⟨vl', _, hvl'_cont, _, hvl_deriv, _⟩ := coupled_volterra_front_densities_c1
    (ε₁ := 1) (ε₂ := -1) (c₁ := -M.liquidConductivity / M.latentHeatVol)
    (c₂ := M.solidConductivity / M.latentHeatVol) (M := Mv)
    ha₀ hab₀ hb₀T hαl hαs (by norm_num) (by norm_num)
    hp.vl_continuousOn hp.vs_continuousOn (fun τ hτ ↦ (hvb τ hτ).1) (fun τ hτ ↦ (hvb τ hτ).2)
    hs_cont hs_eq_c hf₁'_cont hf₂'_cont hf₁_deriv hf₂_deriv hvolt₁ hvolt₂
  have hdv_eq : deriv vl =ᶠ[𝓝 t₀] vl' := by
    filter_upwards [Ioo_mem_nhds ht₀_mem.1 ht₀_mem.2] with t ht
    exact (hvl_deriv t ht).deriv
  exact ⟨(hvl_deriv t₀ ht₀_mem).deriv ▸ hvl_deriv t₀ ht₀_mem,
    ((hvl'_cont t₀ ht₀_mem).continuousAt (Ioo_mem_nhds ht₀_mem.1 ht₀_mem.2)).congr hdv_eq.symm⟩

private theorem horizon_volterra_liquid_smooth_flux_regularity {T a b : ℝ}
    {M : _root_.StefanProblem.TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f vl vs s : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hbT : b < T)
    (hs₀ : s₀ ∈ Set.Ioo 0 M.domainLength)
    (hTl₀_cont : ContinuousOn Tl₀ (Set.Icc 0 s₀)) (hTl₀_s₀ : Tl₀ s₀ = M.meltingTemp)
    (hTs₀_cont : ContinuousOn Ts₀ (Set.Icc s₀ M.domainLength)) (hTs₀_s₀ : Ts₀ s₀ = M.meltingTemp)
    (hqc_cont : ContinuousOn q_c (Set.Icc 0 T)) (hqf_cont : ContinuousOn q_f (Set.Icc 0 T))
    (hqc_c1 : ContDiffOn ℝ 1 q_c (Set.Ioo a b))
    (hp : IsTwoPhaseVolterraPair T M s₀ Tl₀ Ts₀ q_c q_f vl vs s) :
    let Tl : ℝ → ℝ → ℝ := fun x t ↦ M.meltingTemp +
      phaseLayerTemp M.liquidDiffusivity T s₀ (fun x ↦ Tl₀ x - M.meltingTemp)
        (fun τ ↦ q_c τ / M.liquidConductivity) s vl x t
    ∃ Tlxx Tlt : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry Tlxx)
        {p : ℝ × ℝ | p.2 ∈ Set.Ioo a b ∧ p.1 ∈ Set.Icc 0 (s p.2)} ∧
      ContinuousOn (Function.uncurry Tlt)
        {p : ℝ × ℝ | p.2 ∈ Set.Ioo a b ∧ p.1 ∈ Set.Icc 0 (s p.2)} ∧
      (∀ t ∈ Set.Ioo a b, ∀ x ∈ Set.Icc 0 (s t),
        HasDerivWithinAt (derivWithin (fun y ↦ Tl y t) (Set.Icc 0 (s t)))
          (Tlxx x t) (Set.Icc 0 (s t)) x) ∧
      (∀ t ∈ Set.Ioo a b, ∀ x ∈ Set.Ico 0 (s t), HasDerivAt (fun τ ↦ Tl x τ) (Tlt x t) t) ∧
      (∀ t ∈ Set.Ioo a b, ∀ x ∈ Set.Icc 0 (s t), Tlt x t = M.liquidDiffusivity * Tlxx x t) := by
  dsimp only
  have hT : 0 < T := hp.T_pos
  have hαl := M.liquidDiffusivity_pos
  obtain ⟨Mv, _, hvb⟩ := hp.densities_bdd
  set Mv' : ℝ := max Mv (max |vl 0| |vs 0|)
  have hvl_b' : ∀ τ ∈ Set.Icc 0 T, |vl τ| ≤ Mv' := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.1 with rfl | hpos
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (hvb τ ⟨hpos, hτ.2⟩).1.trans (le_max_left _ _)
  have hvs_b' : ∀ τ ∈ Set.Icc 0 T, |vs τ| ≤ Mv' := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.1 with rfl | hpos
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact (hvb τ ⟨hpos, hτ.2⟩).2.trans (le_max_left _ _)
  set Ls : ℝ := (M.liquidConductivity + M.solidConductivity) / M.latentHeatVol * Mv
  have hs_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |s t₁ - s t₂| ≤ Ls * |t₁ - t₂| :=
    fun t₁ h₁ t₂ h₂ ↦ by
      rw [hp.curve_eq t₁ h₁, hp.curve_eq t₂ h₂]
      exact twoPhaseCurve_lip hp.vl_continuousOn hp.vs_continuousOn hvb t₁ h₁ t₂ h₂
  have hs_cont : ContinuousOn s (Set.Icc 0 T) := continuousOn_of_lipschitz_Icc hs_lip
  obtain ⟨τ₁, hτ₁, hs_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT.le⟩ hs_cont
  obtain ⟨τ₂, hτ₂, hr_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT.le⟩
    (continuousOn_const.sub hs_cont)
  set δ : ℝ := min (s τ₁) (M.domainLength - s τ₂)
  have hδ : 0 < δ := lt_min (hp.interface_mem_Ioo τ₁ hτ₁).1
    (sub_pos.mpr (hp.interface_mem_Ioo τ₂ hτ₂).2)
  have hs_lo : ∀ τ ∈ Set.Icc 0 T, δ ≤ s τ := fun τ hτ ↦ (min_le_left _ _).trans (hs_min hτ)
  have hr_lo : ∀ τ ∈ Set.Icc 0 T, δ ≤ M.domainLength - s τ :=
    fun τ hτ ↦ (min_le_right _ _).trans (hr_min hτ)
  let ql : ℝ → ℝ := fun τ ↦ q_c τ / M.liquidConductivity
  let qf : ℝ → ℝ := fun τ ↦ q_f τ / M.solidConductivity
  have hql_cont : ContinuousOn ql (Set.Icc 0 T) := hqc_cont.div_const _
  have hqf_cont' : ContinuousOn qf (Set.Icc 0 T) := hqf_cont.div_const _
  obtain ⟨τql, _, hmax_ql⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩
    (continuous_abs.comp_continuousOn hql_cont)
  obtain ⟨τqf, _, hmax_qf⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩
    (continuous_abs.comp_continuousOn hqf_cont')
  have hql_bdd : ∀ τ ∈ Set.Icc 0 T, |ql τ| ≤ |ql τql| :=
    fun τ hτ ↦ isMaxOn_iff.mp hmax_ql τ hτ
  have hqf_bdd : ∀ τ ∈ Set.Icc 0 T, |qf τ| ≤ |qf τqf| :=
    fun τ hτ ↦ isMaxOn_iff.mp hmax_qf τ hτ
  have hql_meas : AEStronglyMeasurable ql (volume.restrict (Set.Ioc 0 T)) :=
    (hql_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hvl_meas : AEStronglyMeasurable vl (volume.restrict (Set.Ioc 0 T)) :=
    hp.vl_continuousOn.aestronglyMeasurable measurableSet_Ioc
  let s' : ℝ → ℝ := fun τ ↦ (-M.liquidConductivity * vl τ + M.solidConductivity * vs τ) /
    M.latentHeatVol
  have hs'_cont_ioc : ContinuousOn s' (Set.Ioc 0 T) :=
    ((continuousOn_const.mul hp.vl_continuousOn).add
      (continuousOn_const.mul hp.vs_continuousOn)).div_const _
  have hs_deriv_ioo : ∀ τ ∈ Set.Ioo 0 T, HasDerivAt s (s' τ) τ := fun τ hτ ↦ by
    have hd := (twoPhaseCurve_hasDerivWithinAt (M := M) (s₀ := s₀) hp.vl_continuousOn
      hp.vs_continuousOn hvb ⟨hτ.1, hτ.2.le⟩).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with r hr
    exact hp.curve_eq r ⟨hr.1.le, hr.2.le⟩
  have hvl_c1_loc := horizon_volterra_vl_c1 ha hab hbT hδ hs₀ hTl₀_cont hTl₀_s₀ hTs₀_cont hTs₀_s₀
    hqc_cont hqf_cont hp hvb hvl_b' hvs_b' hql_bdd hqf_bdd hs_lip hs_lo hr_lo
  obtain ⟨hhor, -, -⟩ := hp.toHorizonSol hTl₀_cont hTl₀_s₀ hTs₀_cont hTs₀_s₀ hqc_cont hqf_cont
  have hlayer_eq : ∀ x t : ℝ,
      phaseLayerTemp M.liquidDiffusivity T s₀ (fun y ↦ Tl₀ y - M.meltingTemp) ql s vl x t =
      stefanLayerTemp (M.liquidDiffusivity * T) s₀ (fun y ↦ Tl₀ y - M.meltingTemp)
        (fun σ ↦ ql (σ / M.liquidDiffusivity)) (fun σ ↦ s (σ / M.liquidDiffusivity))
        (fun σ ↦ vl (σ / M.liquidDiffusivity)) x (M.liquidDiffusivity * t) := fun x t ↦
    phaseLayerTemp_eq_stefanLayerTemp M.liquidDiffusivity T s₀ _ ql s vl x t
  have hux_cont : ∀ t ∈ Set.Ioo a b, ContinuousOn
      (derivWithin (fun y ↦ M.meltingTemp +
        stefanLayerTemp (M.liquidDiffusivity * T) s₀ (fun x ↦ Tl₀ x - M.meltingTemp)
          (fun σ ↦ ql (σ / M.liquidDiffusivity)) (fun σ ↦ s (σ / M.liquidDiffusivity))
          (fun σ ↦ vl (σ / M.liquidDiffusivity)) y (M.liquidDiffusivity * t)) (Set.Icc 0 (s t)))
      (Set.Icc 0 (s t)) := fun t ht ↦ by
    have hc := hhor.liquid_derivWithin_space_continuousOn.comp
      ((continuousOn_id (s := Set.Icc 0 (s t))).prodMk continuousOn_const)
      fun y hy ↦ ⟨⟨ha.trans ht.1, ht.2.le.trans hbT.le⟩, hy⟩
    exact hc.congr fun y _ ↦ derivWithin_congr (fun z _ ↦ by rw [hlayer_eq]) (by rw [hlayer_eq])
  obtain ⟨Tlxx, Tlt, hxx_c, ht_c, hsp, htm, hrel⟩ :=
    scaled_stefanLayerTemp_smooth_flux_regularity (u₀ := fun y ↦ Tl₀ y - M.meltingTemp)
      M.meltingTemp hαl ha hab hbT hs₀.1
      (hTl₀_cont.sub continuousOn_const) (by simp [hTl₀_s₀]) hql_meas hql_bdd (hqc_c1.div_const _)
      hδ hs_lip hs_lo (hs'_cont_ioc.mono fun τ hτ ↦ ⟨ha.trans hτ.1, hτ.2.le.trans hbT.le⟩)
      (fun τ hτ ↦ hs_deriv_ioo τ ⟨ha.trans hτ.1, hτ.2.trans hbT⟩)
      hvl_meas hvl_b' (fun t ht ↦ (hvl_c1_loc t ht).2.continuousWithinAt)
      (fun t ht ↦ (hvl_c1_loc t ht).1) hux_cont
  refine ⟨Tlxx, Tlt, hxx_c, ht_c, ?_, ?_, hrel⟩
  · intro t ht x hx
    exact (hsp t ht x hx).congr
      (fun y _ ↦ derivWithin_congr (fun z _ ↦ by rw [hlayer_eq]) (by rw [hlayer_eq]))
      (derivWithin_congr (fun z _ ↦ by rw [hlayer_eq]) (by rw [hlayer_eq]))
  · intro t ht x hx
    exact (htm t ht x hx).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ congrArg (M.meltingTemp + ·) (hlayer_eq x τ))

end SmoothFluxHelper

/-! ### 3. Global Classical Existence by Coherent Horizon Gluing -/

section GlobalExistence

/-- **Global classical existence with liquid smooth-flux regularity for the two-phase Stefan
problem**: under all global Cannon–Primicerio hypotheses on `[0, ∞)`, there exists a global
classical two-phase Stefan solution `(Tl, Ts, s)` with empty jump set `J = ∅`, obtained by coherent
gluing of finite-horizon Volterra layer-potential solutions across horizons `T_N = N + 1`. -/
theorem exists_twoPhaseClassicalSol_cannonPrimicerio_proof
    (M : _root_.StefanProblem.TwoPhaseMaterial) {s₀ TlBar TsBar ηl ηs qcBar qfBar : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ}
    (hs₀ : s₀ ∈ Set.Ioo 0 M.domainLength)
    (hTl₀_cont : ContinuousOn Tl₀ (Set.Icc 0 s₀))
    (hTs₀_cont : ContinuousOn Ts₀ (Set.Icc s₀ M.domainLength))
    (hTl₀_s₀ : Tl₀ s₀ = M.meltingTemp) (hTs₀_s₀ : Ts₀ s₀ = M.meltingTemp)
    (hTlBar : 0 < TlBar) (hTsBar : 0 < TsBar) (hηl : 0 < ηl) (hηs : 0 < ηs)
    (hTl₀_barrier : ∀ x ∈ Set.Icc 0 s₀,
      Tl₀ x - M.meltingTemp ∈ Set.Icc 0
        (TlBar * (1 - Real.exp (M.domainLength * ηl * M.liquidDiffusivity⁻¹ * (x - s₀)))))
    (hTs₀_barrier : ∀ x ∈ Set.Icc s₀ M.domainLength,
      Ts₀ x - M.meltingTemp ∈ Set.Icc
        (-TsBar * (1 - Real.exp (-M.domainLength * ηs * M.solidDiffusivity⁻¹ * (x - s₀)))) 0)
    (hqc_cont : ContinuousOn q_c (Set.Ici 0)) (hqf_cont : ContinuousOn q_f (Set.Ici 0))
    (hqcBar : 0 < qcBar) (hqfBar : 0 < qfBar)
    (hqc_bounds : ∀ t ≥ 0, q_c t ∈ Set.Icc 0 qcBar)
    (hqf_bounds : ∀ t ≥ 0, q_f t ∈ Set.Icc 0 qfBar)
    (hsmall :
      let εl := max TlBar (qcBar * M.domainLength * M.liquidConductivity⁻¹)
      let εs := max TsBar (qfBar * M.domainLength * M.solidConductivity⁻¹)
      max ((M.liquidConductivity * εl / M.liquidDiffusivity) *
            (1 + M.liquidDiffusivity / (M.domainLength ^ 2 * ηl)))
          ((M.solidConductivity * εs / M.solidDiffusivity) *
            (1 + M.solidDiffusivity / (M.domainLength ^ 2 * ηs))) <
        M.latentHeatVol / 4)
    (henthalpy :
      let s_inf := s₀ +
        (M.liquidConductivity / (M.liquidDiffusivity * M.latentHeatVol)) *
          (∫ x in (0 : ℝ)..s₀, (Tl₀ x - M.meltingTemp)) +
        (M.solidConductivity / (M.solidDiffusivity * M.latentHeatVol)) *
          (∫ x in s₀..M.domainLength, (Ts₀ x - M.meltingTemp))
      ∀ t ≥ 0,
        M.latentHeatVol * s_inf + ∫ τ in (0 : ℝ)..t, (q_c τ - q_f τ) ∈
          Set.Ioo 0 (M.latentHeatVol * M.domainLength)) :
    ∃ (Tl Ts : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      _root_.StefanProblem.IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f ∅ Tl Ts s := by
  have hex : ∀ N : ℕ, ∃ vl vs s : ℝ → ℝ,
      IsTwoPhaseVolterraPair ((N : ℝ) + 1) M s₀ Tl₀ Ts₀ q_c q_f vl vs s ∧
      ∀ vl' vs' s' : ℝ → ℝ,
        IsTwoPhaseVolterraPair ((N : ℝ) + 1) M s₀ Tl₀ Ts₀ q_c q_f vl' vs' s' →
        Set.EqOn vl' vl (Set.Ioc 0 ((N : ℝ) + 1)) ∧
        Set.EqOn vs' vs (Set.Ioc 0 ((N : ℝ) + 1)) ∧
        Set.EqOn s' s (Set.Icc 0 ((N : ℝ) + 1)) := fun N ↦
    exists_twoPhaseVolterraPair_horizon (by positivity : (0 : ℝ) < (N : ℝ) + 1) hs₀ hTl₀_cont
      hTs₀_cont hTlBar hTsBar hηl hηs hqcBar hqfBar hTl₀_barrier hTs₀_barrier
      (hqc_cont.mono fun _ h ↦ h.1) (hqf_cont.mono fun _ h ↦ h.1)
      (fun τ hτ ↦ hqc_bounds τ hτ.1) (fun τ hτ ↦ hqf_bounds τ hτ.1) hsmall
      (fun τ hτ ↦ henthalpy τ hτ.1)
  choose vlN vsN sN hpN huniqN using hex
  let TlN : ℕ → ℝ → ℝ → ℝ := fun N x t ↦ M.meltingTemp +
    phaseLayerTemp M.liquidDiffusivity ((N : ℝ) + 1) s₀ (fun y ↦ Tl₀ y - M.meltingTemp)
      (fun τ ↦ q_c τ / M.liquidConductivity) (sN N) (vlN N) x t
  let TsN : ℕ → ℝ → ℝ → ℝ := fun N x t ↦ M.meltingTemp -
    phaseLayerTemp M.solidDiffusivity ((N : ℝ) + 1) (M.domainLength - s₀)
      (fun y ↦ M.meltingTemp - Ts₀ (M.domainLength - y))
      (fun τ ↦ q_f τ / M.solidConductivity) (fun τ ↦ M.domainLength - sN N τ) (vsN N)
      (M.domainLength - x) t
  have hhorN : ∀ N : ℕ, IsTwoPhaseHorizonSol ((N : ℝ) + 1) M s₀ Tl₀ Ts₀ q_c q_f
      (TlN N) (TsN N) (sN N) := fun N ↦
    ((hpN N).toHorizonSol hTl₀_cont hTl₀_s₀ hTs₀_cont hTs₀_s₀
      (hqc_cont.mono fun _ h ↦ h.1) (hqf_cont.mono fun _ h ↦ h.1)).1
  have hcoh_le : ∀ {K N : ℕ}, K ≤ N →
      Set.EqOn (vlN N) (vlN K) (Set.Ioc 0 ((K : ℝ) + 1)) ∧
      Set.EqOn (vsN N) (vsN K) (Set.Ioc 0 ((K : ℝ) + 1)) ∧
      Set.EqOn (sN N) (sN K) (Set.Icc 0 ((K : ℝ) + 1)) := fun {K N} hKN ↦ by
    have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hKN_r : (K : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hKN 1
    exact huniqN K (vlN N) (vsN N) (sN N)
      ((hpN N).restrict hK_pos hKN_r (hqc_cont.mono fun _ h ↦ h.1) (hqf_cont.mono fun _ h ↦ h.1))
  have hcoh_T_le : ∀ {K N : ℕ}, K ≤ N → ∀ {t : ℝ}, t ∈ Set.Icc 0 ((K : ℝ) + 1) →
      sN K t = sN N t ∧ (∀ x : ℝ, TlN K x t = TlN N x t) ∧ (∀ x : ℝ, TsN K x t = TsN N x t) := by
    intro K N hKN t ht
    obtain ⟨hvl_eq, hvs_eq, hs_eq⟩ := hcoh_le hKN
    obtain ⟨MvK, hMvK, hvbK⟩ := (hpN K).densities_bdd
    obtain ⟨MvN, _, hvbN⟩ := (hpN N).densities_bdd
    set Mv := max MvK MvN
    have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hKN_r : (K : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hKN 1
    refine ⟨(hs_eq ht).symm, fun x ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [TlN]; congr 1
      exact phaseLayerTemp_congr_horizon M.liquidDiffusivity_pos hK_pos hKN_r
        (hMvK.trans (le_max_left _ _))
        ((hqc_cont.mono (t := Set.Icc 0 ((N : ℝ) + 1)) fun _ h ↦ h.1).div_const _)
        (hhorN K).interface_continuousOn (hhorN N).interface_continuousOn
        (hpN K).vl_continuousOn (hpN N).vl_continuousOn
        (fun τ hτ ↦ (hvbK τ hτ).1.trans (le_max_left _ _))
        (fun τ hτ ↦ (hvbN τ hτ).1.trans (le_max_right _ _))
        (fun τ hτ ↦ (hs_eq hτ).symm) (fun τ hτ ↦ (hvl_eq hτ).symm) x ht
    · dsimp only [TsN]; congr 1
      exact phaseLayerTemp_congr_horizon M.solidDiffusivity_pos hK_pos hKN_r
        (hMvK.trans (le_max_left _ _))
        ((hqf_cont.mono (t := Set.Icc 0 ((N : ℝ) + 1)) fun _ h ↦ h.1).div_const _)
        (continuousOn_const.sub (hhorN K).interface_continuousOn)
        (continuousOn_const.sub (hhorN N).interface_continuousOn)
        (hpN K).vs_continuousOn (hpN N).vs_continuousOn
        (fun τ hτ ↦ (hvbK τ hτ).2.trans (le_max_left _ _))
        (fun τ hτ ↦ (hvbN τ hτ).2.trans (le_max_right _ _))
        (fun τ hτ ↦ congrArg (M.domainLength - ·) (hs_eq hτ).symm)
        (fun τ hτ ↦ (hvs_eq hτ).symm) (M.domainLength - x) ht
  let idx : ℝ → ℕ := fun t ↦ Nat.floor (max t 0)
  let s : ℝ → ℝ := fun t ↦ sN (idx t) t
  let Tl : ℝ → ℝ → ℝ := fun x t ↦ TlN (idx t) x t
  let Ts : ℝ → ℝ → ℝ := fun x t ↦ TsN (idx t) x t
  have hagree : ∀ (N : ℕ) {t : ℝ}, t ∈ Set.Icc 0 ((N : ℝ) + 1) →
      s t = sN N t ∧ (∀ x : ℝ, Tl x t = TlN N x t) ∧ (∀ x : ℝ, Ts x t = TsN N x t) := by
    intro N t ht
    set K := idx t
    set P := max K N
    have ht_K : t ∈ Set.Icc 0 ((K : ℝ) + 1) :=
      ⟨ht.1, (le_max_left t 0).trans (Nat.lt_floor_add_one (max t 0)).le⟩
    have hKP := hcoh_T_le (le_max_left K N) ht_K
    have hNP := hcoh_T_le (le_max_right K N) ht
    exact ⟨hKP.1.trans hNP.1.symm, fun x ↦ (hKP.2.1 x).trans (hNP.2.1 x).symm,
      fun x ↦ (hKP.2.2 x).trans (hNP.2.2 x).symm⟩
  have hlt_idx : ∀ t : ℝ, t < ((idx t : ℝ) + 1) := fun t ↦
    (le_max_left t 0).trans_lt (Nat.lt_floor_add_one (max t 0))
  have hderiv_s_eq : ∀ (N : ℕ) {t : ℝ}, t ∈ Set.Ioo 0 ((N : ℝ) + 1) →
      HasDerivAt s
        ((-M.liquidConductivity * derivWithin (fun y ↦ Tl y t) (Set.Icc 0 (s t)) (s t) +
          M.solidConductivity *
            derivWithin (fun y ↦ Ts y t) (Set.Icc (s t) M.domainLength) (s t)) /
          M.latentHeatVol) t := by
    intro N t ht
    have hmem : t ∈ Set.Icc 0 ((N : ℝ) + 1) := ⟨ht.1.le, ht.2.le⟩
    have ha_t := hagree N hmem
    have hdN := ((hhorN N).interface_hasDerivWithinAt t ⟨ht.1, ht.2.le⟩).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    have hdw_l : derivWithin (fun y ↦ Tl y t) (Set.Icc 0 (s t)) (s t) =
        derivWithin (fun y ↦ TlN N y t) (Set.Icc 0 (sN N t)) (sN N t) := by
      rw [ha_t.1]; exact derivWithin_congr (fun y _ ↦ ha_t.2.1 y) (ha_t.2.1 _)
    have hdw_s : derivWithin (fun y ↦ Ts y t) (Set.Icc (s t) M.domainLength) (s t) =
        derivWithin (fun y ↦ TsN N y t) (Set.Icc (sN N t) M.domainLength) (sN N t) := by
      rw [ha_t.1]; exact derivWithin_congr (fun y _ ↦ ha_t.2.2 y) (ha_t.2.2 _)
    rw [hdw_l, hdw_s]
    refine hdN.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    exact (hagree N ⟨hτ.1.le, hτ.2.le⟩).1
  refine ⟨Tl, Ts, s, ?_⟩
  refine
    { interface_init := by rw [(hagree 0 ⟨le_rfl, by norm_num⟩).1, (hhorN 0).interface_init]
      interface_mem_Ioo := fun t ht ↦ by
        rw [(hagree (idx t) ⟨ht, (hlt_idx t).le⟩).1]
        exact (hhorN (idx t)).interface_mem_Ioo t ⟨ht, (hlt_idx t).le⟩
      interface_continuousOn := fun t₀ ht₀ ↦ by
        set N := idx t₀
        have hcN := (hhorN N).interface_continuousOn t₀ ⟨ht₀, (hlt_idx t₀).le⟩
        have hnhds : Set.Icc 0 ((N : ℝ) + 1) ∈ 𝓝[Set.Ici 0] t₀ :=
          mem_nhdsWithin.mpr ⟨Set.Iio ((N : ℝ) + 1), isOpen_Iio, hlt_idx t₀,
            fun τ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩
        exact (hcN.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhds fun τ hτ ↦ (hagree N hτ).1)
          (hagree N ⟨ht₀, (hlt_idx t₀).le⟩).1
      interface_locally_lipschitz := fun a b ha hab ↦ by
        set N := idx b
        have hbN : b ≤ (N : ℝ) + 1 := (hlt_idx b).le
        obtain ⟨K, hK⟩ := (hhorN N).interface_locally_lipschitz a b ha hab hbN
        exact ⟨K, fun x hx y hy ↦ by
          rw [(hagree N ⟨ha.le.trans hx.1, hx.2.trans hbN⟩).1,
            (hagree N ⟨ha.le.trans hy.1, hy.2.trans hbN⟩).1]
          exact hK hx hy⟩
      interface_differentiable_compl := fun t ht ↦
        (hderiv_s_eq (idx t) ⟨ht.1, hlt_idx t⟩).differentiableAt
      interface_deriv_continuousOn := fun t₀ ht₀ ↦ by
        set N := idx t₀
        have ht₀_pos : 0 < t₀ := ht₀.1
        have hlt : t₀ < (N : ℝ) + 1 := hlt_idx t₀
        have hopen : Set.Ioo 0 ((N : ℝ) + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds ht₀_pos hlt
        have hsub : Set.Icc (t₀ / 2) ((t₀ + ((N : ℝ) + 1)) / 2) ⊆ Set.Icc 0 ((N : ℝ) + 1) :=
          fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have hsub_oo : Set.Icc (t₀ / 2) ((t₀ + ((N : ℝ) + 1)) / 2) ⊆ Set.Ioo 0 ((N : ℝ) + 1) :=
          fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have hl := (hhorN N).liquid_derivWithin_space_continuousOn.comp
          (((hhorN N).interface_continuousOn.mono hsub).prodMk continuousOn_id)
          fun τ hτ ↦ ⟨⟨(hsub_oo hτ).1, (hsub_oo hτ).2.le⟩,
            ((hhorN N).interface_mem_Ioo τ (hsub hτ)).1.le, le_rfl⟩
        have hs' := (hhorN N).solid_derivWithin_space_continuousOn.comp
          (((hhorN N).interface_continuousOn.mono hsub).prodMk continuousOn_id)
          fun τ hτ ↦ ⟨⟨(hsub_oo hτ).1, (hsub_oo hτ).2.le⟩, le_rfl,
            ((hhorN N).interface_mem_Ioo τ (hsub hτ)).2.le⟩
        have hcont_cc : ContinuousOn (deriv (sN N))
            (Set.Icc (t₀ / 2) ((t₀ + ((N : ℝ) + 1)) / 2)) :=
          (((continuousOn_const.mul hl).add (continuousOn_const.mul hs')).div_const _).congr
            fun τ hτ ↦ (((hhorN N).interface_hasDerivWithinAt τ
              ⟨(hsub_oo hτ).1, (hsub_oo hτ).2.le⟩).hasDerivAt
              (Icc_mem_nhds (hsub_oo hτ).1 (hsub_oo hτ).2)).deriv
        have hcaN : ContinuousAt (deriv (sN N)) t₀ :=
          hcont_cc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
        have hev : deriv s =ᶠ[𝓝 t₀] deriv (sN N) := by
          filter_upwards [hopen] with τ hτ
          exact Filter.EventuallyEq.deriv_eq (by
            filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with r hr
            exact (hagree N ⟨hr.1.le, hr.2.le⟩).1)
        exact (hcaN.congr hev.symm).continuousWithinAt
      liquid_continuousOn := fun p₀ hp₀ ↦ by
        set N := idx p₀.2
        have hcN := (hhorN N).liquid_continuousOn p₀
          ⟨⟨hp₀.1, (hlt_idx p₀.2).le⟩, (hagree N ⟨hp₀.1, (hlt_idx p₀.2).le⟩).1 ▸ hp₀.2⟩
        have hU : IsOpen {p : ℝ × ℝ | p.2 < (N : ℝ) + 1} :=
          isOpen_lt continuous_snd continuous_const
        have hnhds : {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 ((N : ℝ) + 1) ∧ p.1 ∈ Set.Icc 0 (sN N p.2)} ∈
            𝓝[_root_.StefanProblem.closedLiquidDomain s] p₀ :=
          mem_nhdsWithin.mpr ⟨{p | p.2 < (N : ℝ) + 1}, hU, hlt_idx p₀.2, fun p ⟨h1, h2⟩ ↦
            ⟨⟨h2.1, h1.le⟩, (hagree N ⟨h2.1, h1.le⟩).1 ▸ h2.2⟩⟩
        exact (hcN.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhds fun p hp ↦ (hagree N hp.1).2.1 p.1)
          ((hagree N ⟨hp₀.1, (hlt_idx p₀.2).le⟩).2.1 p₀.1)
      liquid_init := fun x hx ↦ by
        rw [(hagree 0 ⟨le_rfl, by norm_num⟩).2.1 x, (hhorN 0).liquid_init x hx]
      liquid_interface := fun t ht ↦ by
        have ha := hagree (idx t) ⟨ht.le, (hlt_idx t).le⟩
        rw [ha.1, ha.2.1, (hhorN (idx t)).liquid_interface t ⟨ht, (hlt_idx t).le⟩]
      liquid_diff_space_interior := fun t ht x hx ↦ by
        have ha := hagree (idx t) ⟨ht.le, (hlt_idx t).le⟩
        have hfun : (fun y ↦ Tl y t) = fun y ↦ TlN (idx t) y t := funext ha.2.1
        rw [hfun]
        exact (hhorN (idx t)).liquid_diff_space_interior t ⟨ht, hlt_idx t⟩ x (ha.1 ▸ hx)
      liquid_diff2_space_interior := fun t ht x hx ↦ by
        have ha := hagree (idx t) ⟨ht.le, (hlt_idx t).le⟩
        have hfun : (fun y ↦ Tl y t) = fun y ↦ TlN (idx t) y t := funext ha.2.1
        rw [hfun]
        exact (hhorN (idx t)).liquid_diff2_space_interior t ⟨ht, hlt_idx t⟩ x (ha.1 ▸ hx)
      liquid_diff_time_interior := fun t ht x hx ↦ by
        set N := idx t
        have ha := hagree N ⟨ht.le, (hlt_idx t).le⟩
        have hd := (hhorN N).liquid_diff_time_interior t ⟨ht, hlt_idx t⟩ x (ha.1 ▸ hx)
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht (hlt_idx t)] with τ hτ
        exact (hagree N ⟨hτ.1.le, hτ.2.le⟩).2.1 x
      liquid_deriv_space_continuousOn_interior := fun p₀ hp₀ ↦ by
        set N := idx p₀.2
        have ha₀ := hagree N ⟨hp₀.1.le, (hlt_idx p₀.2).le⟩
        have hcN := (hhorN N).liquid_deriv_space_continuousOn_interior p₀
          ⟨⟨hp₀.1, hlt_idx p₀.2⟩, ha₀.1 ▸ hp₀.2⟩
        have hU : IsOpen {p : ℝ × ℝ | p.2 < (N : ℝ) + 1} :=
          isOpen_lt continuous_snd continuous_const
        have hnhds : {p : ℝ × ℝ | p.2 ∈ Set.Ioo 0 ((N : ℝ) + 1) ∧ p.1 ∈ Set.Ioo 0 (sN N p.2)} ∈
            𝓝[_root_.StefanProblem.openLiquidDomain s] p₀ :=
          mem_nhdsWithin.mpr ⟨{p | p.2 < (N : ℝ) + 1}, hU, hlt_idx p₀.2, fun p ⟨h1, h2⟩ ↦
            ⟨⟨h2.1, h1⟩, (hagree N ⟨h2.1.le, h1.le⟩).1 ▸ h2.2⟩⟩
        exact (hcN.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhds fun p hp ↦ by
            dsimp only; congr 1; exact funext (hagree N ⟨hp.1.1.le, hp.1.2.le⟩).2.1)
          rfl
      liquid_deriv2_space_continuousOn_interior := fun p₀ hp₀ ↦ by
        set N := idx p₀.2
        have ha₀ := hagree N ⟨hp₀.1.le, (hlt_idx p₀.2).le⟩
        have hcN := (hhorN N).liquid_deriv2_space_continuousOn_interior p₀
          ⟨⟨hp₀.1, hlt_idx p₀.2⟩, ha₀.1 ▸ hp₀.2⟩
        have hU : IsOpen {p : ℝ × ℝ | p.2 < (N : ℝ) + 1} :=
          isOpen_lt continuous_snd continuous_const
        have hnhds : {p : ℝ × ℝ | p.2 ∈ Set.Ioo 0 ((N : ℝ) + 1) ∧ p.1 ∈ Set.Ioo 0 (sN N p.2)} ∈
            𝓝[_root_.StefanProblem.openLiquidDomain s] p₀ :=
          mem_nhdsWithin.mpr ⟨{p | p.2 < (N : ℝ) + 1}, hU, hlt_idx p₀.2, fun p ⟨h1, h2⟩ ↦
            ⟨⟨h2.1, h1⟩, (hagree N ⟨h2.1.le, h1.le⟩).1 ▸ h2.2⟩⟩
        exact (hcN.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhds fun p hp ↦ by
            dsimp only; rw [show (fun y ↦ Tl y p.2) = fun y ↦ TlN N y p.2 from
              funext (hagree N ⟨hp.1.1.le, hp.1.2.le⟩).2.1])
          rfl
      liquid_deriv_time_continuousOn_interior := fun p₀ hp₀ ↦ by
        set N := idx p₀.2
        have ha₀ := hagree N ⟨hp₀.1.le, (hlt_idx p₀.2).le⟩
        have hcN := (hhorN N).liquid_deriv_time_continuousOn_interior p₀
          ⟨⟨hp₀.1, hlt_idx p₀.2⟩, ha₀.1 ▸ hp₀.2⟩
        have hU : IsOpen {p : ℝ × ℝ | p.2 < (N : ℝ) + 1} :=
          isOpen_lt continuous_snd continuous_const
        have hnhds : {p : ℝ × ℝ | p.2 ∈ Set.Ioo 0 ((N : ℝ) + 1) ∧ p.1 ∈ Set.Ioo 0 (sN N p.2)} ∈
            𝓝[_root_.StefanProblem.openLiquidDomain s] p₀ :=
          mem_nhdsWithin.mpr ⟨{p | p.2 < (N : ℝ) + 1}, hU, hlt_idx p₀.2, fun p ⟨h1, h2⟩ ↦
            ⟨⟨h2.1, h1⟩, (hagree N ⟨h2.1.le, h1.le⟩).1 ▸ h2.2⟩⟩
        exact (hcN.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhds fun p hp ↦ Filter.EventuallyEq.deriv_eq (by
            filter_upwards [Ioo_mem_nhds hp.1.1 hp.1.2] with τ hτ
            exact (hagree N ⟨hτ.1.le, hτ.2.le⟩).2.1 p.1))
          (Filter.EventuallyEq.deriv_eq (by
            filter_upwards [Ioo_mem_nhds hp₀.1 (hlt_idx p₀.2)] with τ hτ
            exact (hagree N ⟨hτ.1.le, hτ.2.le⟩).2.1 p₀.1))
      liquid_heat_eq := fun t ht x hx ↦ by
        set N := idx t
        have ha := hagree N ⟨ht.le, (hlt_idx t).le⟩
        have hdt : deriv (fun τ ↦ Tl x τ) t = deriv (fun τ ↦ TlN N x τ) t :=
          Filter.EventuallyEq.deriv_eq (by
            filter_upwards [Ioo_mem_nhds ht (hlt_idx t)] with τ hτ
            exact (hagree N ⟨hτ.1.le, hτ.2.le⟩).2.1 x)
        rw [hdt, show (fun y ↦ Tl y t) = fun y ↦ TlN N y t from funext ha.2.1]
        exact (hhorN N).liquid_heat_eq t ⟨ht, hlt_idx t⟩ x (ha.1 ▸ hx)
      liquid_diffOn_space_compl := fun t ht ↦ by
        set N := idx t
        have ha := hagree N ⟨ht.1.le, (hlt_idx t).le⟩
        rw [ha.1, show (fun y ↦ Tl y t) = fun y ↦ TlN N y t from funext ha.2.1]
        exact (hhorN N).liquid_diffOn_space t ⟨ht.1, (hlt_idx t).le⟩
      liquid_derivWithin_space_continuousOn := fun p₀ hp₀ ↦ by
        set N := idx p₀.2
        have ha₀ := hagree N ⟨hp₀.1.1.le, (hlt_idx p₀.2).le⟩
        have hcN := (hhorN N).liquid_derivWithin_space_continuousOn p₀
          ⟨⟨hp₀.1.1, (hlt_idx p₀.2).le⟩, ha₀.1 ▸ hp₀.2⟩
        have hU : IsOpen {p : ℝ × ℝ | p.2 < (N : ℝ) + 1} :=
          isOpen_lt continuous_snd continuous_const
        have hnhds : {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 ((N : ℝ) + 1) ∧ p.1 ∈ Set.Icc 0 (sN N p.2)} ∈
            𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Ioi 0 \ ∅ ∧ p.1 ∈ Set.Icc 0 (s p.2)}] p₀ :=
          mem_nhdsWithin.mpr ⟨{p | p.2 < (N : ℝ) + 1}, hU, hlt_idx p₀.2, fun p ⟨h1, h2⟩ ↦
            ⟨⟨h2.1.1, h1.le⟩, (hagree N ⟨h2.1.1.le, h1.le⟩).1 ▸ h2.2⟩⟩
        exact (hcN.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhds fun p hp ↦ by
            have ha := hagree N ⟨hp.1.1.le, hp.1.2⟩
            dsimp only; rw [ha.1, show (fun y ↦ Tl y p.2) = fun y ↦ TlN N y p.2 from funext ha.2.1])
          rfl
      liquid_left_neumann := fun t ht ↦ by
        set N := idx t
        have ha := hagree N ⟨ht.1.le, (hlt_idx t).le⟩
        rw [ha.1, show (fun y ↦ Tl y t) = fun y ↦ TlN N y t from funext ha.2.1]
        exact (hhorN N).liquid_left_neumann t ⟨ht.1, (hlt_idx t).le⟩
      solid_continuousOn := fun p₀ hp₀ ↦ by
        set N := idx p₀.2
        have hcN := (hhorN N).solid_continuousOn p₀
          ⟨⟨hp₀.1, (hlt_idx p₀.2).le⟩, (hagree N ⟨hp₀.1, (hlt_idx p₀.2).le⟩).1 ▸ hp₀.2⟩
        have hU : IsOpen {p : ℝ × ℝ | p.2 < (N : ℝ) + 1} :=
          isOpen_lt continuous_snd continuous_const
        have hnhds : {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 ((N : ℝ) + 1) ∧
              p.1 ∈ Set.Icc (sN N p.2) M.domainLength} ∈
            𝓝[_root_.StefanProblem.closedSolidDomain M.domainLength s] p₀ :=
          mem_nhdsWithin.mpr ⟨{p | p.2 < (N : ℝ) + 1}, hU, hlt_idx p₀.2, fun p ⟨h1, h2⟩ ↦
            ⟨⟨h2.1, h1.le⟩, (hagree N ⟨h2.1, h1.le⟩).1 ▸ h2.2⟩⟩
        exact (hcN.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhds fun p hp ↦ (hagree N hp.1).2.2 p.1)
          ((hagree N ⟨hp₀.1, (hlt_idx p₀.2).le⟩).2.2 p₀.1)
      solid_init := fun x hx ↦ by
        rw [(hagree 0 ⟨le_rfl, by norm_num⟩).2.2 x, (hhorN 0).solid_init x hx]
      solid_interface := fun t ht ↦ by
        have ha := hagree (idx t) ⟨ht.le, (hlt_idx t).le⟩
        rw [ha.1, ha.2.2, (hhorN (idx t)).solid_interface t ⟨ht, (hlt_idx t).le⟩]
      solid_diff_space_interior := fun t ht x hx ↦ by
        have ha := hagree (idx t) ⟨ht.le, (hlt_idx t).le⟩
        rw [show (fun y ↦ Ts y t) = fun y ↦ TsN (idx t) y t from funext ha.2.2]
        exact (hhorN (idx t)).solid_diff_space_interior t ⟨ht, hlt_idx t⟩ x (ha.1 ▸ hx)
      solid_diff2_space_interior := fun t ht x hx ↦ by
        have ha := hagree (idx t) ⟨ht.le, (hlt_idx t).le⟩
        rw [show (fun y ↦ Ts y t) = fun y ↦ TsN (idx t) y t from funext ha.2.2]
        exact (hhorN (idx t)).solid_diff2_space_interior t ⟨ht, hlt_idx t⟩ x (ha.1 ▸ hx)
      solid_diff_time_interior := fun t ht x hx ↦ by
        set N := idx t
        have ha := hagree N ⟨ht.le, (hlt_idx t).le⟩
        have hd := (hhorN N).solid_diff_time_interior t ⟨ht, hlt_idx t⟩ x (ha.1 ▸ hx)
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht (hlt_idx t)] with τ hτ
        exact (hagree N ⟨hτ.1.le, hτ.2.le⟩).2.2 x
      solid_deriv_space_continuousOn_interior := fun p₀ hp₀ ↦ by
        set N := idx p₀.2
        have ha₀ := hagree N ⟨hp₀.1.le, (hlt_idx p₀.2).le⟩
        have hcN := (hhorN N).solid_deriv_space_continuousOn_interior p₀
          ⟨⟨hp₀.1, hlt_idx p₀.2⟩, ha₀.1 ▸ hp₀.2⟩
        have hU : IsOpen {p : ℝ × ℝ | p.2 < (N : ℝ) + 1} :=
          isOpen_lt continuous_snd continuous_const
        have hnhds : {p : ℝ × ℝ | p.2 ∈ Set.Ioo 0 ((N : ℝ) + 1) ∧
              p.1 ∈ Set.Ioo (sN N p.2) M.domainLength} ∈
            𝓝[_root_.StefanProblem.openSolidDomain M.domainLength s] p₀ :=
          mem_nhdsWithin.mpr ⟨{p | p.2 < (N : ℝ) + 1}, hU, hlt_idx p₀.2, fun p ⟨h1, h2⟩ ↦
            ⟨⟨h2.1, h1⟩, (hagree N ⟨h2.1.le, h1.le⟩).1 ▸ h2.2⟩⟩
        exact (hcN.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhds fun p hp ↦ by
            dsimp only; congr 1; exact funext (hagree N ⟨hp.1.1.le, hp.1.2.le⟩).2.2)
          rfl
      solid_deriv2_space_continuousOn_interior := fun p₀ hp₀ ↦ by
        set N := idx p₀.2
        have ha₀ := hagree N ⟨hp₀.1.le, (hlt_idx p₀.2).le⟩
        have hcN := (hhorN N).solid_deriv2_space_continuousOn_interior p₀
          ⟨⟨hp₀.1, hlt_idx p₀.2⟩, ha₀.1 ▸ hp₀.2⟩
        have hU : IsOpen {p : ℝ × ℝ | p.2 < (N : ℝ) + 1} :=
          isOpen_lt continuous_snd continuous_const
        have hnhds : {p : ℝ × ℝ | p.2 ∈ Set.Ioo 0 ((N : ℝ) + 1) ∧
              p.1 ∈ Set.Ioo (sN N p.2) M.domainLength} ∈
            𝓝[_root_.StefanProblem.openSolidDomain M.domainLength s] p₀ :=
          mem_nhdsWithin.mpr ⟨{p | p.2 < (N : ℝ) + 1}, hU, hlt_idx p₀.2, fun p ⟨h1, h2⟩ ↦
            ⟨⟨h2.1, h1⟩, (hagree N ⟨h2.1.le, h1.le⟩).1 ▸ h2.2⟩⟩
        exact (hcN.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhds fun p hp ↦ by
            dsimp only; rw [show (fun y ↦ Ts y p.2) = fun y ↦ TsN N y p.2 from
              funext (hagree N ⟨hp.1.1.le, hp.1.2.le⟩).2.2])
          rfl
      solid_deriv_time_continuousOn_interior := fun p₀ hp₀ ↦ by
        set N := idx p₀.2
        have ha₀ := hagree N ⟨hp₀.1.le, (hlt_idx p₀.2).le⟩
        have hcN := (hhorN N).solid_deriv_time_continuousOn_interior p₀
          ⟨⟨hp₀.1, hlt_idx p₀.2⟩, ha₀.1 ▸ hp₀.2⟩
        have hU : IsOpen {p : ℝ × ℝ | p.2 < (N : ℝ) + 1} :=
          isOpen_lt continuous_snd continuous_const
        have hnhds : {p : ℝ × ℝ | p.2 ∈ Set.Ioo 0 ((N : ℝ) + 1) ∧
              p.1 ∈ Set.Ioo (sN N p.2) M.domainLength} ∈
            𝓝[_root_.StefanProblem.openSolidDomain M.domainLength s] p₀ :=
          mem_nhdsWithin.mpr ⟨{p | p.2 < (N : ℝ) + 1}, hU, hlt_idx p₀.2, fun p ⟨h1, h2⟩ ↦
            ⟨⟨h2.1, h1⟩, (hagree N ⟨h2.1.le, h1.le⟩).1 ▸ h2.2⟩⟩
        exact (hcN.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhds fun p hp ↦ Filter.EventuallyEq.deriv_eq (by
            filter_upwards [Ioo_mem_nhds hp.1.1 hp.1.2] with τ hτ
            exact (hagree N ⟨hτ.1.le, hτ.2.le⟩).2.2 p.1))
          (Filter.EventuallyEq.deriv_eq (by
            filter_upwards [Ioo_mem_nhds hp₀.1 (hlt_idx p₀.2)] with τ hτ
            exact (hagree N ⟨hτ.1.le, hτ.2.le⟩).2.2 p₀.1))
      solid_heat_eq := fun t ht x hx ↦ by
        set N := idx t
        have ha := hagree N ⟨ht.le, (hlt_idx t).le⟩
        have hdt : deriv (fun τ ↦ Ts x τ) t = deriv (fun τ ↦ TsN N x τ) t :=
          Filter.EventuallyEq.deriv_eq (by
            filter_upwards [Ioo_mem_nhds ht (hlt_idx t)] with τ hτ
            exact (hagree N ⟨hτ.1.le, hτ.2.le⟩).2.2 x)
        rw [hdt, show (fun y ↦ Ts y t) = fun y ↦ TsN N y t from funext ha.2.2]
        exact (hhorN N).solid_heat_eq t ⟨ht, hlt_idx t⟩ x (ha.1 ▸ hx)
      solid_diffOn_space_compl := fun t ht ↦ by
        set N := idx t
        have ha := hagree N ⟨ht.1.le, (hlt_idx t).le⟩
        rw [ha.1, show (fun y ↦ Ts y t) = fun y ↦ TsN N y t from funext ha.2.2]
        exact (hhorN N).solid_diffOn_space t ⟨ht.1, (hlt_idx t).le⟩
      solid_derivWithin_space_continuousOn := fun p₀ hp₀ ↦ by
        set N := idx p₀.2
        have ha₀ := hagree N ⟨hp₀.1.1.le, (hlt_idx p₀.2).le⟩
        have hcN := (hhorN N).solid_derivWithin_space_continuousOn p₀
          ⟨⟨hp₀.1.1, (hlt_idx p₀.2).le⟩, ha₀.1 ▸ hp₀.2⟩
        have hU : IsOpen {p : ℝ × ℝ | p.2 < (N : ℝ) + 1} :=
          isOpen_lt continuous_snd continuous_const
        have hnhds : {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 ((N : ℝ) + 1) ∧
              p.1 ∈ Set.Icc (sN N p.2) M.domainLength} ∈
            𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Ioi 0 \ ∅ ∧ p.1 ∈ Set.Icc (s p.2) M.domainLength}] p₀ :=
          mem_nhdsWithin.mpr ⟨{p | p.2 < (N : ℝ) + 1}, hU, hlt_idx p₀.2, fun p ⟨h1, h2⟩ ↦
            ⟨⟨h2.1.1, h1.le⟩, (hagree N ⟨h2.1.1.le, h1.le⟩).1 ▸ h2.2⟩⟩
        exact (hcN.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhds fun p hp ↦ by
            have ha := hagree N ⟨hp.1.1.le, hp.1.2⟩
            dsimp only; rw [ha.1, show (fun y ↦ Ts y p.2) = fun y ↦ TsN N y p.2 from funext ha.2.2])
          rfl
      solid_right_neumann := fun t ht ↦ by
        set N := idx t
        have ha := hagree N ⟨ht.1.le, (hlt_idx t).le⟩
        rw [ha.1, show (fun y ↦ Ts y t) = fun y ↦ TsN N y t from funext ha.2.2]
        exact (hhorN N).solid_right_neumann t ⟨ht.1, (hlt_idx t).le⟩
      stefan_cond := fun t ht ↦ hderiv_s_eq (idx t) ⟨ht.1, hlt_idx t⟩
      liquid_smooth_flux_regularity := fun a b ha hab _ hqc_c1 ↦ by
        set N := idx b
        have hbN : b < (N : ℝ) + 1 := hlt_idx b
        obtain ⟨Tlxx, Tlt, hxx_c, ht_c, hsp, htm, hrel⟩ :=
          horizon_volterra_liquid_smooth_flux_regularity ha hab hbN hs₀ hTl₀_cont hTl₀_s₀
            hTs₀_cont hTs₀_s₀ (hqc_cont.mono fun _ h ↦ h.1) (hqf_cont.mono fun _ h ↦ h.1)
            hqc_c1 (hpN N)
        have hdom_eq : {p : ℝ × ℝ | p.2 ∈ Set.Ioo a b ∧ p.1 ∈ Set.Icc 0 (s p.2)} =
            {p : ℝ × ℝ | p.2 ∈ Set.Ioo a b ∧ p.1 ∈ Set.Icc 0 (sN N p.2)} := by
          ext p; refine and_congr_right fun hp ↦ ?_
          rw [(hagree N ⟨(ha.trans hp.1).le, (hp.2.trans hbN).le⟩).1]
        rw [← hdom_eq] at hxx_c ht_c
        refine ⟨Tlxx, Tlt, hxx_c, ht_c, ?_, ?_, ?_⟩
        · intro t ht x hx
          have ha_t := hagree N ⟨(ha.trans ht.1).le, (ht.2.trans hbN).le⟩
          rw [ha_t.1, show (fun y ↦ Tl y t) = fun y ↦ TlN N y t from funext ha_t.2.1]
          exact hsp t ht x (ha_t.1 ▸ hx)
        · intro t ht x hx
          have ha_t := hagree N ⟨(ha.trans ht.1).le, (ht.2.trans hbN).le⟩
          refine (htm t ht x (ha_t.1 ▸ hx)).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
          exact (hagree N ⟨(ha.trans hτ.1).le, (hτ.2.trans hbN).le⟩).2.1 x
        · intro t ht x hx
          have ha_t := hagree N ⟨(ha.trans ht.1).le, (ht.2.trans hbN).le⟩
          exact hrel t ht x (ha_t.1 ▸ hx) }

end GlobalExistence

end PaperLib.StefanProblem
