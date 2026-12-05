/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.DiskRegularFlow

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.UniformSpace.Ascoli
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Unified Continuous Extremal Flow Near Hyperbolic Disk-Control Singularities

This module combines the full-neighborhood separatrix stratification
(`PaperLib.Optimization.Control.DiskControlStratification`), unconditional incoming and
outgoing uniqueness across `Σ_-` (`PaperLib.Optimization.Control.DiskControlFlow`),
directional switching-monotonicity / at-most-one-switch
(`PaperLib.Optimization.Control.DiskControlSingularity`), and off-singular continuation /
regularity (`PaperLib.Optimization.Control.DiskRegularFlow`) to construct a single
unified extremal flow on `[0, T₀] × O` around any hyperbolic singular point `z̄ ∈ Σ_-`:

- `O` is a genuine open neighborhood of `z̄` (`z̄ ∈ O`) stratified into `S_0 = O \ (S^s ∪ Σ)`,
  `S^s ∩ O`, and `Σ ∩ O` (with `S^s` and `S^u` embedded codimension-1 `C^(n+1)` submanifolds
  accumulating at `z̄`).
- Every trajectory starting in `O` stays in a fixed hyperbolic ball `B` for `t ∈ [0, T₀]`,
  is uniquely determined by its initial state `z₀ ∈ O`, is bang-bang off `Σ`, and meets `Σ` at
  most once.
- On `S_0`, `flow · z₀` stays outside `Σ` for all `t ∈ [0, T₀]`, solves `ż = X_{H^{max}}(z)` on
  `[0, T₀]`, and `(t, z₀) ↦ flow t z₀` is jointly `C^(n+1)` on `[0, T₀] × S_0`.
- On `S^s ∩ O`, `flow · z₀` hits `Σ_-` once at `tBar z₀ ∈ (0, T₀)` with contact point
  `zContact z₀ ∈ Σ_-`, solves `ż = X_{H^{max}}(z)` on `[0, T₀] \ {tBar z₀}`, is jointly `C^(n+1)`
  on `{p ∈ [0, T₀] × (S^s ∩ O) | p.1 ≠ tBar p.2}`, enters `S^u` after `tBar z₀`, and has explicit
  left/right velocity limits at `tBar z₀`.
- On `Σ ∩ O`, `flow t z₀ = Φ_out(z₀, t)` exits immediately into `S^u` and solves
  `ż = X_{H^{max}}(z)` for `t ∈ (0, T₀]`.
- The unified flow `(t, z₀) ↦ flow t z₀` is jointly continuous on all of `[0, T₀] × O` (including
  across `S^s` and at `z̄`), proved via equicontinuity, Arzelà–Ascoli compactness, and unconditional
  uniqueness across `Σ_-`.

## Main declarations

- `Dynamics.exists_unifiedDiskExtremalFlow_of_diskControlNondeg`: full-neighborhood unified
  continuous extremal flow, stratification, uniqueness, and at-most-one-switch theorem near
  `z̄ ∈ Σ_-`.
-/

@[expose] public section

open Filter Metric Set TauCeti
open scoped ContDiff NNReal Topology

noncomputable section

namespace Dynamics

section UnifiedFlow

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev Z4 := E4 × StrongDual ℝ E4

/-- Uniqueness of continuous curves on `[0, T₁]` staying in a hyperbolic open ball `B`, meeting
`Σ` at most once, and solving `γ' = X_{H^{max}}(γ)` off `Σ`. -/
private theorem eqOn_of_atMostOneSwitch_diskMaxHamiltonian
    {F₀ F₁ F₂ : E4 → E4} {p0 T₁ : ℝ} {U_E : Set E4} {B : Set Z4}
    (hU_E : IsOpen U_E) (hF₀_2 : ContDiffOn ℝ 2 F₀ U_E)
    (hF₁_2 : ContDiffOn ℝ 2 F₁ U_E) (hF₂_2 : ContDiffOn ℝ 2 F₂ U_E)
    (hT₁_pos : 0 < T₁)
    (hB_U : ∀ z ∈ B, z.1 ∈ U_E)
    (hB_hyp : ∀ z ∈ B, z ∈ diskSingularLocus F₁ F₂ → z ∈ diskHyperbolicLocus F₀ F₁ F₂)
    {γ₁ γ₂ : ℝ → Z4}
    (hc₁ : ContinuousOn γ₁ (Icc 0 T₁)) (hc₂ : ContinuousOn γ₂ (Icc 0 T₁))
    (h0 : γ₁ 0 = γ₂ 0)
    (hB₁ : ∀ t ∈ Icc 0 T₁, γ₁ t ∈ B)
    (h1sw₁ : ∀ t₁ ∈ Icc 0 T₁, ∀ t₂ ∈ Icc 0 T₁,
      γ₁ t₁ ∈ diskSingularLocus F₁ F₂ → γ₁ t₂ ∈ diskSingularLocus F₁ F₂ → t₁ = t₂)
    (h1sw₂ : ∀ t₁ ∈ Icc 0 T₁, ∀ t₂ ∈ Icc 0 T₁,
      γ₂ t₁ ∈ diskSingularLocus F₁ F₂ → γ₂ t₂ ∈ diskSingularLocus F₁ F₂ → t₁ = t₂)
    (hode₁ : ∀ t ∈ Ioo 0 T₁, γ₁ t ∉ diskSingularLocus F₁ F₂ →
      HasDerivAt γ₁ (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ₁ t)) t)
    (hode₂ : ∀ t ∈ Ioo 0 T₁, γ₂ t ∉ diskSingularLocus F₁ F₂ →
      HasDerivAt γ₂ (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ₂ t)) t) :
    EqOn γ₁ γ₂ (Icc 0 T₁) := by
  let X : Z4 → Z4 := fun z ↦
    strongDualCotangentSymplecticForm.hamiltonianVectorField
      (diskMaxHamiltonian F₀ F₁ F₂ p0) z
  by_cases h0Sig : γ₁ 0 ∈ diskSingularLocus F₁ F₂
  · have hzStar : γ₁ 0 ∈ diskHyperbolicLocus F₀ F₁ F₂ :=
      hB_hyp _ (hB₁ 0 (left_mem_Icc.mpr hT₁_pos.le)) h0Sig
    have heq := eqOn_of_hasDerivAt_diskMaxHamiltonian_hyperbolic (s := -1) (t₁ := T₁)
      (by norm_num) (by linarith) hzStar hU_E
      (hB_U _ (hB₁ 0 (left_mem_Icc.mpr hT₁_pos.le)))
      hF₀_2 hF₁_2 hF₂_2 (by rwa [uIcc_of_le hT₁_pos.le]) (by rwa [uIcc_of_le hT₁_pos.le])
      rfl h0.symm
      (fun t ht ↦ hB_U _ (hB₁ t (Ioo_subset_Icc_self (uIoo_of_le hT₁_pos.le ▸ ht))))
      (fun t ht hsig ↦ by
        rw [uIoo_of_le hT₁_pos.le] at ht
        exact ht.1.ne' (h1sw₁ t (Ioo_subset_Icc_self ht) 0 (left_mem_Icc.mpr hT₁_pos.le)
          hsig h0Sig))
      (fun t ht hsig ↦ by
        rw [uIoo_of_le hT₁_pos.le] at ht
        exact ht.1.ne' (h1sw₂ t (Ioo_subset_Icc_self ht) 0 (left_mem_Icc.mpr hT₁_pos.le)
          hsig (h0 ▸ h0Sig)))
      (fun t ht ↦ by
        rw [uIoo_of_le hT₁_pos.le] at ht
        exact hode₁ t ht fun hsig ↦
          ht.1.ne' (h1sw₁ t (Ioo_subset_Icc_self ht) 0 (left_mem_Icc.mpr hT₁_pos.le) hsig h0Sig))
      (fun t ht ↦ by
        rw [uIoo_of_le hT₁_pos.le] at ht
        exact hode₂ t ht fun hsig ↦
          ht.1.ne' (h1sw₂ t (Ioo_subset_Icc_self ht) 0 (left_mem_Icc.mpr hT₁_pos.le)
            hsig (h0 ▸ h0Sig)))
    rwa [uIcc_of_le hT₁_pos.le] at heq
  · have huniq_avoid : ∀ b ∈ Ioc 0 T₁,
        (∀ t ∈ Ico 0 b, γ₁ t ∉ diskSingularLocus F₁ F₂) →
        (∀ t ∈ Ico 0 b, γ₂ t ∉ diskSingularLocus F₁ F₂) → EqOn γ₁ γ₂ (Icc 0 b) := by
      intro b hb hoff1 hoff2
      have hXcd0 : ContDiffAt ℝ 1 X (γ₁ 0) := contDiffAt_diskMaxField hU_E hF₀_2 hF₁_2 hF₂_2
        (hB_U _ (hB₁ 0 (left_mem_Icc.mpr hT₁_pos.le))) h0Sig
      obtain ⟨K, sL, hsL, hKL⟩ := hXcd0.exists_lipschitzOnWith
      obtain ⟨rL, hrL_pos, hrL⟩ := Metric.mem_nhds_iff.mp hsL
      have hc1_0 := hc₁.continuousWithinAt (left_mem_Icc.mpr hT₁_pos.le)
      have hc2_0 := hc₂.continuousWithinAt (left_mem_Icc.mpr hT₁_pos.le)
      obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.tendsto_nhdsWithin_nhds.mp hc1_0 rL hrL_pos
      obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.tendsto_nhdsWithin_nhds.mp hc2_0 rL hrL_pos
      set δ : ℝ := min (min (δ1 / 2) (δ2 / 2)) (b / 2)
      have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ1_pos) (half_pos hδ2_pos)) (half_pos hb.1)
      have hδ_lt_b : δ < b := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hb.1)
      have hδ_lt_1 : δ < δ1 :=
        lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ1_pos)
      have hδ_lt_2 : δ < δ2 :=
        lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hδ2_pos)
      have hagree_δ : EqOn γ₁ γ₂ (Icc 0 δ) := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · exact h0
        have hgron : ∀ a ∈ Ioo 0 t,
            dist (γ₁ t) (γ₂ t) ≤ dist (γ₁ a) (γ₂ a) * Real.exp ((K : ℝ) * (t - a)) := by
          intro a ha
          have hat_Icc : Icc a t ⊆ Icc 0 T₁ := fun r hr ↦
            ⟨ha.1.le.trans hr.1, hr.2.trans (ht.2.trans (hδ_lt_b.le.trans hb.2))⟩
          have hat_Ioo : Ico a t ⊆ Ioo 0 T₁ := fun r hr ↦
            ⟨ha.1.trans_le hr.1, lt_of_lt_of_le hr.2 (ht.2.trans (hδ_lt_b.le.trans hb.2))⟩
          have hat_Ico_b : Ico a t ⊆ Ico 0 b := fun r hr ↦
            ⟨ha.1.le.trans hr.1, lt_of_lt_of_le hr.2 (ht.2.trans hδ_lt_b.le)⟩
          exact dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ X) (K := K) (s := fun _ ↦ sL)
            (fun _ _ ↦ hKL) (hc₁.mono hat_Icc)
            (fun r hr ↦ (hode₁ r (hat_Ioo hr) (hoff1 r (hat_Ico_b hr))).hasDerivWithinAt)
            (fun r hr ↦ hrL (hδ1 (hat_Icc (Ico_subset_Icc_self hr)) (by
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha.1.le.trans hr.1)]
              linarith [hr.2, ht.2, hδ_lt_1])))
            (hc₂.mono hat_Icc)
            (fun r hr ↦ (hode₂ r (hat_Ioo hr) (hoff2 r (hat_Ico_b hr))).hasDerivWithinAt)
            (fun r hr ↦ hrL (by
              rw [h0]
              exact hδ2 (hat_Icc (Ico_subset_Icc_self hr)) (by
                rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha.1.le.trans hr.1)]
                linarith [hr.2, ht.2, hδ_lt_2])))
            le_rfl t (right_mem_Icc.mpr ha.2.le)
        have hle_filt : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T₁] 0 := nhdsWithin_le_iff.mpr
          (Filter.mem_of_superset (Ioo_mem_nhdsGT hT₁_pos) fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)
        have hlim_rhs : Tendsto (fun a ↦ dist (γ₁ a) (γ₂ a) * Real.exp ((K : ℝ) * (t - a)))
            (𝓝[>] 0) (𝓝 0) := by
          have hd := (hc1_0.tendsto.mono_left hle_filt).dist (hc2_0.tendsto.mono_left hle_filt)
          have he : Tendsto (fun a ↦ Real.exp ((K : ℝ) * (t - a))) (𝓝[>] 0)
              (𝓝 (Real.exp ((K : ℝ) * (t - 0)))) := ((Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).continuousAt.tendsto
            ).mono_left nhdsWithin_le_nhds
          simpa [h0, dist_self] using hd.mul he
        exact dist_le_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs
          (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht_pos) hgron))
      have hagree_open : ∀ c ∈ Ioo δ b, EqOn γ₁ γ₂ (Icc 0 c) := by
        intro c hc t ht
        rcases le_or_gt t δ with hle | hgt
        · exact hagree_δ ⟨ht.1, hle⟩
        · have hδc : Icc δ c ⊆ Ioo 0 T₁ := fun r hr ↦
            ⟨hδ_pos.trans_le hr.1, hr.2.trans_lt (hc.2.trans_le hb.2)⟩
          have hδc_b : Icc δ c ⊆ Ico 0 b := fun r hr ↦ ⟨hδ_pos.le.trans hr.1, hr.2.trans_lt hc.2⟩
          exact eqOn_diskMaxHamiltonian_of_notMem_Icc hU_E hF₀_2 hF₁_2 hF₂_2
            (left_mem_Icc.mpr hc.1.le) (hagree_δ (right_mem_Icc.mpr hδ_pos.le))
            (hc₁.mono (hδc.trans Ioo_subset_Icc_self))
            (hc₂.mono (hδc.trans Ioo_subset_Icc_self))
            (fun r hr ↦ hB_U _ (hB₁ r (Ioo_subset_Icc_self (hδc hr))))
            (fun r hr ↦ hoff1 r (hδc_b hr))
            (fun r hr ↦ hode₁ r (hδc hr) (hoff1 r (hδc_b hr)))
            (fun r hr ↦ hode₂ r (hδc hr) (hoff2 r (hδc_b hr))) ⟨hgt.le, ht.2⟩
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have hlim1 : Tendsto γ₁ (𝓝[<] t) (𝓝 (γ₁ t)) :=
          ((hc₁.mono (Icc_subset_Icc_right hb.2)).continuousWithinAt
            (right_mem_Icc.mpr hb.1.le)).tendsto.mono_left (nhdsWithin_le_iff.mpr
              (Filter.mem_of_superset (Ioo_mem_nhdsLT hb.1) fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩))
        have hlim2 : Tendsto γ₂ (𝓝[<] t) (𝓝 (γ₂ t)) :=
          ((hc₂.mono (Icc_subset_Icc_right hb.2)).continuousWithinAt
            (right_mem_Icc.mpr hb.1.le)).tendsto.mono_left (nhdsWithin_le_iff.mpr
              (Filter.mem_of_superset (Ioo_mem_nhdsLT hb.1) fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩))
        have hev : γ₁ =ᶠ[𝓝[<] t] γ₂ :=
          Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hδ_lt_b) fun r hr ↦
            hagree_open ((r + t) / 2) ⟨by linarith [hr.1, hr.2], by linarith [hr.2]⟩
              ⟨hδ_pos.le.trans hr.1.le, by linarith [hr.2]⟩
        exact tendsto_nhds_unique hlim1 (hlim2.congr' hev.symm)
      · rcases le_or_gt t δ with hle | hgt
        · exact hagree_δ ⟨ht.1, hle⟩
        · exact hagree_open ((t + b) / 2) ⟨by linarith [hgt, hlt], by linarith [hlt]⟩
            ⟨ht.1, by linarith [hlt]⟩
    classical
    let t1 : ℝ := if h : ∃ t ∈ Icc 0 T₁, γ₁ t ∈ diskSingularLocus F₁ F₂ then h.choose else T₁
    let t2 : ℝ := if h : ∃ t ∈ Icc 0 T₁, γ₂ t ∈ diskSingularLocus F₁ F₂ then h.choose else T₁
    have ht1_pos : 0 < t1 := by
      dsimp only [t1]; split_ifs with h
      · exact lt_of_le_of_ne h.choose_spec.1.1 fun heq ↦ h0Sig (heq ▸ h.choose_spec.2)
      · exact hT₁_pos
    have ht2_pos : 0 < t2 := by
      dsimp only [t2]; split_ifs with h
      · exact lt_of_le_of_ne h.choose_spec.1.1 fun heq ↦
          h0Sig (by rw [h0, heq]; exact h.choose_spec.2)
      · exact hT₁_pos
    have ht1_le : t1 ≤ T₁ := by dsimp only [t1]; split_ifs with h <;> [exact h.choose_spec.1.2; rfl]
    have ht2_le : t2 ≤ T₁ := by dsimp only [t2]; split_ifs with h <;> [exact h.choose_spec.1.2; rfl]
    have hoff1_t1 : ∀ t ∈ Ico 0 t1, γ₁ t ∉ diskSingularLocus F₁ F₂ := fun t ht hsig ↦ by
      dsimp only [t1] at ht; split_ifs at ht with h
      · exact ht.2.ne (h1sw₁ t ⟨ht.1, ht.2.le.trans h.choose_spec.1.2⟩ h.choose
          h.choose_spec.1 hsig h.choose_spec.2)
      · exact h ⟨t, ⟨ht.1, ht.2.le⟩, hsig⟩
    have hoff2_t2 : ∀ t ∈ Ico 0 t2, γ₂ t ∉ diskSingularLocus F₁ F₂ := fun t ht hsig ↦ by
      dsimp only [t2] at ht; split_ifs at ht with h
      · exact ht.2.ne (h1sw₂ t ⟨ht.1, ht.2.le.trans h.choose_spec.1.2⟩ h.choose
          h.choose_spec.1 hsig h.choose_spec.2)
      · exact h ⟨t, ⟨ht.1, ht.2.le⟩, hsig⟩
    set t_min : ℝ := min t1 t2
    have htmin_Ioc : t_min ∈ Ioc 0 T₁ := ⟨lt_min ht1_pos ht2_pos, (min_le_left _ _).trans ht1_le⟩
    have heq_left : EqOn γ₁ γ₂ (Icc 0 t_min) := huniq_avoid t_min htmin_Ioc
      (fun t ht ↦ hoff1_t1 t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
      (fun t ht ↦ hoff2_t2 t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩)
    rcases eq_or_lt_of_le htmin_Ioc.2 with hminT | hmin_lt
    · rwa [hminT] at heq_left
    · have hsig_min : γ₁ t_min ∈ diskSingularLocus F₁ F₂ := by
        rcases min_cases t1 t2 with ⟨hmin1, _⟩ | ⟨hmin2, _⟩
        · have h1lt : t1 < T₁ := hmin1 ▸ hmin_lt
          have hex1 : ∃ t ∈ Icc 0 T₁, γ₁ t ∈ diskSingularLocus F₁ F₂ := by
            by_contra hno; dsimp only [t1] at h1lt; simp only [hno, ↓reduceDIte] at h1lt
            exact lt_irrefl _ h1lt
          rw [show t_min = t1 from hmin1]; dsimp only [t1]
          simp only [hex1, ↓reduceDIte]; exact hex1.choose_spec.2
        · have h2lt : t2 < T₁ := hmin2 ▸ hmin_lt
          have hex2 : ∃ t ∈ Icc 0 T₁, γ₂ t ∈ diskSingularLocus F₁ F₂ := by
            by_contra hno; dsimp only [t2] at h2lt; simp only [hno, ↓reduceDIte] at h2lt
            exact lt_irrefl _ h2lt
          rw [heq_left (right_mem_Icc.mpr htmin_Ioc.1.le), show t_min = t2 from hmin2]
          dsimp only [t2]; simp only [hex2, ↓reduceDIte]; exact hex2.choose_spec.2
      have hmin_eq : γ₁ t_min = γ₂ t_min := heq_left (right_mem_Icc.mpr htmin_Ioc.1.le)
      have hzStar : γ₁ t_min ∈ diskHyperbolicLocus F₀ F₁ F₂ :=
        hB_hyp _ (hB₁ t_min ⟨htmin_Ioc.1.le, htmin_Ioc.2⟩) hsig_min
      have hlen_pos : 0 < T₁ - t_min := sub_pos.mpr hmin_lt
      have heq_shift := eqOn_of_hasDerivAt_diskMaxHamiltonian_hyperbolic (s := -1)
        (t₁ := T₁ - t_min) (γ₁ := fun r ↦ γ₁ (t_min + r)) (γ₂ := fun r ↦ γ₂ (t_min + r))
        (by norm_num) (by linarith) hzStar hU_E
        (hB_U _ (hB₁ t_min ⟨htmin_Ioc.1.le, htmin_Ioc.2⟩))
        hF₀_2 hF₁_2 hF₂_2
        (by
          rw [uIcc_of_le hlen_pos.le]
          exact hc₁.comp (continuous_const.add continuous_id).continuousOn
            fun r hr ↦ ⟨by linarith [htmin_Ioc.1, hr.1], by linarith [hr.2]⟩)
        (by
          rw [uIcc_of_le hlen_pos.le]
          exact hc₂.comp (continuous_const.add continuous_id).continuousOn
            fun r hr ↦ ⟨by linarith [htmin_Ioc.1, hr.1], by linarith [hr.2]⟩)
        (by simp) (by simpa using hmin_eq.symm)
        (fun r hr ↦ by
          rw [uIoo_of_le hlen_pos.le] at hr
          exact hB_U _ (hB₁ (t_min + r)
            ⟨by linarith [htmin_Ioc.1, hr.1], by linarith [hr.2]⟩))
        (fun r hr hsig ↦ by
          rw [uIoo_of_le hlen_pos.le] at hr
          have := h1sw₁ (t_min + r) ⟨by linarith [htmin_Ioc.1, hr.1], by linarith [hr.2]⟩
            t_min ⟨htmin_Ioc.1.le, htmin_Ioc.2⟩ hsig hsig_min
          linarith [hr.1])
        (fun r hr hsig ↦ by
          rw [uIoo_of_le hlen_pos.le] at hr
          have := h1sw₂ (t_min + r) ⟨by linarith [htmin_Ioc.1, hr.1], by linarith [hr.2]⟩
            t_min ⟨htmin_Ioc.1.le, htmin_Ioc.2⟩ hsig (hmin_eq ▸ hsig_min)
          linarith [hr.1])
        (fun r hr ↦ by
          rw [uIoo_of_le hlen_pos.le] at hr
          have hnot : γ₁ (t_min + r) ∉ diskSingularLocus F₁ F₂ := fun hsig ↦ by
            have := h1sw₁ (t_min + r) ⟨by linarith [htmin_Ioc.1, hr.1], by linarith [hr.2]⟩
              t_min ⟨htmin_Ioc.1.le, htmin_Ioc.2⟩ hsig hsig_min
            linarith [hr.1]
          exact (hode₁ (t_min + r) ⟨by linarith [htmin_Ioc.1, hr.1], by linarith [hr.2]⟩
            hnot).comp_const_add t_min r)
        (fun r hr ↦ by
          rw [uIoo_of_le hlen_pos.le] at hr
          have hnot : γ₂ (t_min + r) ∉ diskSingularLocus F₁ F₂ := fun hsig ↦ by
            have := h1sw₂ (t_min + r) ⟨by linarith [htmin_Ioc.1, hr.1], by linarith [hr.2]⟩
              t_min ⟨htmin_Ioc.1.le, htmin_Ioc.2⟩ hsig (hmin_eq ▸ hsig_min)
            linarith [hr.1]
          exact (hode₂ (t_min + r) ⟨by linarith [htmin_Ioc.1, hr.1], by linarith [hr.2]⟩
            hnot).comp_const_add t_min r)
      rw [uIcc_of_le hlen_pos.le] at heq_shift
      intro t ht
      rcases le_or_gt t t_min with hle | hgt
      · exact heq_left ⟨ht.1, hle⟩
      · have h := heq_shift ⟨sub_nonneg.mpr hgt.le, sub_le_sub_right ht.2 t_min⟩
        simpa [add_sub_cancel] using h

private lemma eq_of_Lm_mono {F₁ F₂ : E4 → E4} {L_m : Z4 → ℝ} {c_m a b : ℝ} {γ : ℝ → Z4}
    (hcm_pos : 0 < c_m) (hLm_zero : ∀ z ∈ diskSingularLocus F₁ F₂, L_m z = 0)
    (hmono : ∀ r₁ ∈ Icc a b, ∀ r₂ ∈ Icc a b, r₁ ≤ r₂ →
      L_m (γ r₂) - L_m (γ r₁) ≤ -c_m * (r₂ - r₁)) :
    ∀ r₁ ∈ Icc a b, ∀ r₂ ∈ Icc a b,
      γ r₁ ∈ diskSingularLocus F₁ F₂ → γ r₂ ∈ diskSingularLocus F₁ F₂ → r₁ = r₂ := by
  rintro r₁ hr₁ r₂ hr₂ h1 h2
  rcases le_total r₁ r₂ with hle | hle
  · have hd := hmono r₁ hr₁ r₂ hr₂ hle
    rw [hLm_zero _ h1, hLm_zero _ h2, sub_self] at hd; nlinarith
  · have hd := hmono r₂ hr₂ r₁ hr₁ hle
    rw [hLm_zero _ h1, hLm_zero _ h2, sub_self] at hd; nlinarith

/-- Joint continuity of a unified extremal flow on `[0, T₁] × O` from uniform Lipschitz bounds,
compactness, strict `L_m`-monotonicity, and `eqOn_of_atMostOneSwitch_diskMaxHamiltonian`. -/
private theorem continuousOn_diskUnifiedFlow_of_equicontinuous
    {F₀ F₁ F₂ : E4 → E4} {p0 T₁ M_X R c_m : ℝ} {zBar : Z4} {U_E : Set E4}
    {O O_m : Set Z4} {L_m : Z4 → ℝ} {flow : ℝ → Z4 → Z4}
    (hU_E : IsOpen U_E) (hF₀_2 : ContDiffOn ℝ 2 F₀ U_E)
    (hF₁_2 : ContDiffOn ℝ 2 F₁ U_E) (hF₂_2 : ContDiffOn ℝ 2 F₂ U_E)
    (hT₁_pos : 0 < T₁) (hR_pos : 0 < R) (hcm_pos : 0 < c_m)
    (hB_U : ∀ z ∈ closedBall zBar R, z.1 ∈ U_E)
    (hB_Om : ∀ z ∈ closedBall zBar R, z ∈ O_m)
    (hB_hyp : ∀ z ∈ closedBall zBar R, z ∈ diskSingularLocus F₁ F₂ →
      z ∈ diskHyperbolicLocus F₀ F₁ F₂)
    (hLm_zero : ∀ z ∈ diskSingularLocus F₁ F₂, L_m z = 0)
    (hLm_diff : ∀ z ∈ O_m, DifferentiableAt ℝ L_m z)
    (hflow_lip : ∀ z₀ ∈ O, ContinuousOn (fun t ↦ flow t z₀) (Icc 0 T₁) ∧ flow 0 z₀ = z₀ ∧
      (∀ t₁ ∈ Icc 0 T₁, ∀ t₂ ∈ Icc 0 T₁, dist (flow t₁ z₀) (flow t₂ z₀) ≤ M_X * |t₁ - t₂|) ∧
      (∀ t ∈ Icc 0 T₁, flow t z₀ ∈ closedBall zBar (R / 2)) ∧
      (∀ t ∈ Ioo 0 T₁, flow t z₀ ∉ diskSingularLocus F₁ F₂ →
        HasDerivAt (fun r ↦ flow r z₀)
          (strongDualCotangentSymplecticForm.hamiltonianVectorField
            (diskMaxHamiltonian F₀ F₁ F₂ p0) (flow t z₀)) t) ∧
      (∀ t₁ ∈ Icc 0 T₁, ∀ t₂ ∈ Icc 0 T₁, t₁ ≤ t₂ →
        L_m (flow t₂ z₀) - L_m (flow t₁ z₀) ≤ -c_m * (t₂ - t₁))) :
    ContinuousOn (fun p : ℝ × Z4 ↦ flow p.1 p.2) (Icc 0 T₁ ×ˢ O) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t, z₀⟩ ⟨ht, hzO⟩ ε hε
  by_contra hnot
  push Not at hnot
  have hex_seq : ∀ k : ℕ, ∃ p : ℝ × Z4, p ∈ Icc 0 T₁ ×ˢ O ∧
      dist p (t, z₀) < 1 / ((k : ℝ) + 1) ∧ ε ≤ dist (flow p.1 p.2) (flow t z₀) :=
    fun k ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
  choose p hp_mem hp_dist hp_far using hex_seq
  have hp_lim : Tendsto p atTop (𝓝 (t, z₀)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun k hk ↦ (hp_dist k).trans ?_⟩
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hpos]
    have h1 : 1 / δ < (k : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk)
    have := (div_lt_iff₀ hδ).mp h1
    linarith
  have ht_lim : Tendsto (fun k ↦ (p k).1) atTop (𝓝 t) :=
    continuous_fst.continuousAt.tendsto.comp hp_lim
  have hz_lim : Tendsto (fun k ↦ (p k).2) atTop (𝓝 z₀) :=
    continuous_snd.continuousAt.tendsto.comp hp_lim
  let G : ℕ → C(Icc 0 T₁, Z4) := fun k ↦
    ⟨fun r ↦ flow r.1 (p k).2,
      continuousOn_iff_continuous_domRestrict.mp (hflow_lip _ (hp_mem k).2).1⟩
  have hG_eq : Equicontinuous fun k ↦ ⇑(G k) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun d ↦ M_X * d)
      (by simpa [mul_zero] using (tendsto_const_nhds (x := M_X)).mul (tendsto_id (x := 𝓝 (0 : ℝ))))
      _ ?_
    intro r₁ r₂ k
    change dist (flow r₁.1 (p k).2) (flow r₂.1 (p k).2) ≤ M_X * dist r₁ r₂
    simpa only [Subtype.dist_eq, Real.dist_eq] using
      (hflow_lip _ (hp_mem k).2).2.2.1 r₁.1 r₁.2 r₂.1 r₂.2
  obtain ⟨g, -, ψ, hψ, hg_lim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hG_eq fun r ↦
      ⟨closedBall zBar (R / 2), isCompact_closedBall _ _,
        fun k ↦ (hflow_lip _ (hp_mem k).2).2.2.2.1 r.1 r.2⟩).tendsto_subseq
      (fun k ↦ subset_closure (mem_range_self k))
  have hunif_sub : TendstoUniformly (fun k ↦ ⇑(G (ψ k))) ⇑g atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mp hg_lim
  let γ : ℝ → Z4 := fun r ↦ g (Set.projIcc 0 T₁ hT₁_pos.le r)
  have hunif_Icc : TendstoUniformlyOn (fun k r ↦ flow r (p (ψ k)).2) γ atTop (Icc 0 T₁) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [Metric.tendstoUniformly_iff.mp hunif_sub δ hδ] with k hk r hr
    have hproj : Set.projIcc 0 T₁ hT₁_pos.le r = ⟨r, hr⟩ := Set.projIcc_of_mem hT₁_pos.le hr
    have hval : dist (g ⟨r, hr⟩) (flow r (p (ψ k)).2) < δ := hk ⟨r, hr⟩
    simpa only [γ, hproj] using hval
  have hγ_cont : ContinuousOn γ (Icc 0 T₁) :=
    (g.continuous.comp continuous_projIcc).continuousOn
  have hγ_0 : γ 0 = z₀ := by
    have h1 : Tendsto (fun k ↦ flow 0 (p (ψ k)).2) atTop (𝓝 (γ 0)) :=
      hunif_Icc.tendsto_at (left_mem_Icc.mpr hT₁_pos.le)
    have h2 : Tendsto (fun k ↦ flow 0 (p (ψ k)).2) atTop (𝓝 z₀) :=
      (hz_lim.comp hψ.tendsto_atTop).congr fun k ↦ ((hflow_lip _ (hp_mem (ψ k)).2).2.1).symm
    exact tendsto_nhds_unique h1 h2
  have hγ_cb : ∀ r ∈ Icc 0 T₁, γ r ∈ closedBall zBar (R / 2) := fun r hr ↦
    isClosed_closedBall.mem_of_tendsto (hunif_Icc.tendsto_at hr)
      (Filter.Eventually.of_forall fun k ↦ (hflow_lip _ (hp_mem (ψ k)).2).2.2.2.1 r hr)
  have hγ_B : ∀ r ∈ Icc 0 T₁, γ r ∈ ball zBar R := fun r hr ↦ by
    have h := Metric.mem_closedBall.mp (hγ_cb r hr)
    rw [Metric.mem_ball]; linarith [hR_pos]
  have hγ_Lm : ∀ r₁ ∈ Icc 0 T₁, ∀ r₂ ∈ Icc 0 T₁, r₁ ≤ r₂ →
      L_m (γ r₂) - L_m (γ r₁) ≤ -c_m * (r₂ - r₁) := by
    intro r₁ hr₁ r₂ hr₂ hle
    have hlim1 : Tendsto (fun k ↦ L_m (flow r₁ (p (ψ k)).2)) atTop (𝓝 (L_m (γ r₁))) :=
      (hLm_diff _ (hB_Om _ (ball_subset_closedBall (hγ_B r₁ hr₁)))).continuousAt.tendsto.comp
        (hunif_Icc.tendsto_at hr₁)
    have hlim2 : Tendsto (fun k ↦ L_m (flow r₂ (p (ψ k)).2)) atTop (𝓝 (L_m (γ r₂))) :=
      (hLm_diff _ (hB_Om _ (ball_subset_closedBall (hγ_B r₂ hr₂)))).continuousAt.tendsto.comp
        (hunif_Icc.tendsto_at hr₂)
    exact le_of_tendsto (hlim2.sub hlim1)
      (Filter.Eventually.of_forall fun k ↦
        (hflow_lip _ (hp_mem (ψ k)).2).2.2.2.2.2 r₁ hr₁ r₂ hr₂ hle)
  have hγ_1sw := eq_of_Lm_mono hcm_pos hLm_zero hγ_Lm
  have hγ_ode : ∀ r ∈ Ioo 0 T₁, γ r ∉ diskSingularLocus F₁ F₂ →
      HasDerivAt γ (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ r)) r :=
    fun r hr hoff ↦ hasDerivAt_of_tendstoUniformly_diskMaxHamiltonian hU_E hF₀_2 hF₁_2 hF₂_2
      hunif_Icc (fun k ↦ (hflow_lip _ (hp_mem (ψ k)).2).1)
      (fun k ↦ (hflow_lip _ (hp_mem (ψ k)).2).2.2.2.2.1)
      hr (hB_U _ (ball_subset_closedBall (hγ_B r (Ioo_subset_Icc_self hr)))) hoff
  have hflow_1sw := eq_of_Lm_mono hcm_pos hLm_zero (hflow_lip z₀ hzO).2.2.2.2.2
  have hγ_eq : EqOn γ (fun r ↦ flow r z₀) (Icc 0 T₁) :=
    eqOn_of_atMostOneSwitch_diskMaxHamiltonian hU_E hF₀_2 hF₁_2 hF₂_2 hT₁_pos
      (fun z hz ↦ hB_U z (ball_subset_closedBall hz))
      (fun z hz hsig ↦ hB_hyp z (ball_subset_closedBall hz) hsig)
      hγ_cont (hflow_lip z₀ hzO).1 (hγ_0.trans (hflow_lip z₀ hzO).2.1.symm)
      hγ_B hγ_1sw hflow_1sw hγ_ode (hflow_lip z₀ hzO).2.2.2.2.1
  have hlim_val : Tendsto (fun k ↦ flow (p (ψ k)).1 (p (ψ k)).2) atTop (𝓝 (flow t z₀)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hcont_t : ContinuousWithinAt (fun r ↦ flow r z₀) (Icc 0 T₁) t :=
      (hflow_lip z₀ hzO).1.continuousWithinAt ht
    obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcont_t (δ / 2) (half_pos hδ)
    have hev1 := Metric.tendstoUniformlyOn_iff.mp hunif_Icc (δ / 2) (half_pos hδ)
    have hev2 := (Metric.tendsto_atTop.mp (ht_lim.comp hψ.tendsto_atTop)) η hη_pos
    obtain ⟨N1, hN1⟩ := eventually_atTop.mp hev1
    obtain ⟨N2, hN2⟩ := hev2
    refine ⟨max N1 N2, fun k hk ↦ ?_⟩
    have h1 : dist (flow (p (ψ k)).1 (p (ψ k)).2) (γ (p (ψ k)).1) < δ / 2 := by
      rw [dist_comm]; exact hN1 k (le_of_max_le_left hk) _ (hp_mem (ψ k)).1
    have h2 : dist (γ (p (ψ k)).1) (flow t z₀) < δ / 2 := by
      rw [hγ_eq (hp_mem (ψ k)).1]
      exact hη (hp_mem (ψ k)).1 (hN2 k (le_of_max_le_right hk))
    calc dist (flow (p (ψ k)).1 (p (ψ k)).2) (flow t z₀)
        ≤ dist (flow (p (ψ k)).1 (p (ψ k)).2) (γ (p (ψ k)).1) +
          dist (γ (p (ψ k)).1) (flow t z₀) := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := add_halves δ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_val ε hε
  exact not_lt_of_ge (hp_far (ψ N)) (hN N le_rfl)

/-- Helper deriving uniform Lipschitz continuity, ball confinement `closedBall zBar (R / 2)`, and
strict `L_m`-monotonicity on `[0, T₁]` for a trajectory solving `γ' = X(γ)` off at most one
switching instant `tStar`. -/
private theorem diskFlow_lip_and_monotone_of_compl_singleton
    {F₀ F₁ F₂ : E4 → E4} {p0 T₁ M_X R c_m tStar : ℝ} {zBar z₀ : Z4} {U_E : Set E4}
    {O_m : Set Z4} {L_m : Z4 → ℝ} {γ : ℝ → Z4}
    (hU_E : IsOpen U_E) (hF₀_2 : ContDiffOn ℝ 2 F₀ U_E)
    (hF₁_2 : ContDiffOn ℝ 2 F₁ U_E) (hF₂_2 : ContDiffOn ℝ 2 F₂ U_E)
    (hT₁_pos : 0 < T₁) (hMX_pos : 0 < M_X)
    (hMX_T₁ : M_X * T₁ ≤ R / 4) (hz0_R4 : dist z₀ zBar < R / 4)
    (hB_U : ∀ z ∈ closedBall zBar R, z.1 ∈ U_E)
    (hB_Om : ∀ z ∈ closedBall zBar R, z ∈ O_m)
    (hX_bd : ∀ z ∈ closedBall zBar R, z ∉ diskSingularLocus F₁ F₂ →
      ‖strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) z‖ ≤ M_X)
    (hLm_diff : ∀ z ∈ O_m, DifferentiableAt ℝ L_m z)
    (hLm_mono : ∀ {a b : ℝ} {η : ℝ → Z4} {u : ℝ → ℝ × ℝ}, a ≤ b →
      (∀ t ∈ Icc a b, η t ∈ O_m) → (∀ t ∈ Icc a b, u t ∈ unitDisk2D) →
      (∀ t ∈ Icc a b, HasDerivAt η (diskExtremalField F₀ F₁ F₂ (η t) (u t)) t) →
      L_m (η b) - L_m (η a) ≤ -c_m * (b - a))
    (hcont : ContinuousOn γ (Icc 0 T₁)) (h0 : γ 0 = z₀)
    (hB : ∀ t ∈ Icc 0 T₁, γ t ∈ ball zBar R)
    (hode_ex : ∀ t ∈ Ioo 0 T₁, t ≠ tStar →
      γ t ∉ diskSingularLocus F₁ F₂ ∧
      HasDerivAt γ (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ t)) t)
    (hode_all : ∀ t ∈ Ioo 0 T₁, γ t ∉ diskSingularLocus F₁ F₂ →
      HasDerivAt γ (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ t)) t) :
    ContinuousOn γ (Icc 0 T₁) ∧ γ 0 = z₀ ∧
    (∀ t₁ ∈ Icc 0 T₁, ∀ t₂ ∈ Icc 0 T₁, dist (γ t₁) (γ t₂) ≤ M_X * |t₁ - t₂|) ∧
    (∀ t ∈ Icc 0 T₁, γ t ∈ closedBall zBar (R / 2)) ∧
    (∀ t ∈ Ioo 0 T₁, γ t ∉ diskSingularLocus F₁ F₂ →
      HasDerivAt γ (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ t)) t) ∧
    (∀ t₁ ∈ Icc 0 T₁, ∀ t₂ ∈ Icc 0 T₁, t₁ ≤ t₂ →
      L_m (γ t₂) - L_m (γ t₁) ≤ -c_m * (t₂ - t₁)) := by
  have hLm_seg : ∀ {a b : ℝ}, a ≤ b → ContinuousOn γ (Icc a b) →
      (∀ t ∈ Icc a b, γ t ∈ ball zBar R) →
      (∀ t ∈ Ioo a b, γ t ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt γ (strongDualCotangentSymplecticForm.hamiltonianVectorField
          (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ t)) t) →
      L_m (γ b) - L_m (γ a) ≤ -c_m * (b - a) := by
    intro a b hab hc hB' hode
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    have hinner : ∀ c d, a < c → c ≤ d → d < b → L_m (γ d) - L_m (γ c) ≤ -c_m * (d - c) := by
      intro c d hac hcd hdb
      refine hLm_mono (u := fun t ↦
          diskMaximizer (linearHamiltonian F₁ (γ t)) (linearHamiltonian F₂ (γ t)))
        hcd
        (fun t ht ↦ hB_Om _ (ball_subset_closedBall (hB' t ⟨hac.le.trans ht.1, ht.2.trans hdb.le⟩)))
        (fun t _ ↦ diskMaximizer_mem_unitDisk2D _ _)
        (fun t ht ↦ ?_)
      have ht_Ioo : t ∈ Ioo a b := ⟨hac.trans_le ht.1, ht.2.trans_lt hdb⟩
      have hU := hB_U _ (ball_subset_closedBall (hB' t (Ioo_subset_Icc_self ht_Ioo)))
      have heq := hamiltonianVectorField_diskMaxHamiltonian_of_notMem (p0 := p0) (hode t ht_Ioo).1
        (((hF₀_2.contDiffAt (hU_E.mem_nhds hU)).of_le one_le_two).differentiableAt one_ne_zero)
        (((hF₁_2.contDiffAt (hU_E.mem_nhds hU)).of_le one_le_two).differentiableAt one_ne_zero)
        (((hF₂_2.contDiffAt (hU_E.mem_nhds hU)).of_le one_le_two).differentiableAt one_ne_zero)
      exact heq ▸ (hode t ht_Ioo).2
    have hLm_cont : ContinuousOn (fun t ↦ L_m (γ t)) (Icc a b) := fun t ht ↦ by
      have hd := (hLm_diff _ (hB_Om _ (ball_subset_closedBall (hB' t ht)))).continuousAt
      exact hd.comp_continuousWithinAt (hc.continuousWithinAt ht)
    have hlim_b : ∀ c ∈ Ioo a b, L_m (γ b) - L_m (γ c) ≤ -c_m * (b - c) := fun c hc' ↦ by
      have hL : Tendsto (fun x ↦ L_m (γ x) - L_m (γ c)) (𝓝[<] b) (𝓝 (L_m (γ b) - L_m (γ c))) :=
        ((hLm_cont.continuousWithinAt (right_mem_Icc.mpr hlt.le)).tendsto.mono_left
          (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hlt)
            fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩))).sub tendsto_const_nhds
      have hR : Tendsto (fun x ↦ -c_m * (x - c)) (𝓝[<] b) (𝓝 (-c_m * (b - c))) :=
        ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto hL hR
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT hc'.2) fun x hx ↦ hinner c x hc'.1 hx.1.le hx.2)
    have hL : Tendsto (fun x ↦ L_m (γ b) - L_m (γ x)) (𝓝[>] a) (𝓝 (L_m (γ b) - L_m (γ a))) :=
      tendsto_const_nhds.sub
        ((hLm_cont.continuousWithinAt (left_mem_Icc.mpr hlt.le)).tendsto.mono_left
          (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hlt)
            fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)))
    have hR : Tendsto (fun x ↦ -c_m * (b - x)) (𝓝[>] a) (𝓝 (-c_m * (b - a))) :=
      ((continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hL hR
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hlt) fun x hx ↦ hlim_b x hx)
  have hlip : ∀ t₁ ∈ Icc 0 T₁, ∀ t₂ ∈ Icc 0 T₁, dist (γ t₁) (γ t₂) ≤ M_X * |t₁ - t₂| :=
    dist_le_mul_of_hasDerivAt_compl_singleton hcont (tStar := tStar) fun t ht hne ↦
      ⟨_, (hode_ex t ht hne).2,
        hX_bd _ (ball_subset_closedBall (hB t (Ioo_subset_Icc_self ht))) (hode_ex t ht hne).1⟩
  have hcb : ∀ t ∈ Icc 0 T₁, γ t ∈ closedBall zBar (R / 2) := fun t ht ↦ by
    rw [Metric.mem_closedBall]
    have h1 := hlip t ht 0 (left_mem_Icc.mpr hT₁_pos.le)
    rw [h0, sub_zero, abs_of_nonneg ht.1] at h1
    have h3 : M_X * t ≤ M_X * T₁ := mul_le_mul_of_nonneg_left ht.2 hMX_pos.le
    have htri := dist_triangle (γ t) z₀ zBar
    linarith
  have hLm : ∀ t₁ ∈ Icc 0 T₁, ∀ t₂ ∈ Icc 0 T₁, t₁ ≤ t₂ →
      L_m (γ t₂) - L_m (γ t₁) ≤ -c_m * (t₂ - t₁) := by
    intro t₁ ht₁ t₂ ht₂ hle
    by_cases hmem : tStar ∈ Ioo t₁ t₂
    · have h1 := hLm_seg hmem.1.le (hcont.mono (Icc_subset_Icc ht₁.1 (hmem.2.le.trans ht₂.2)))
        (fun t ht ↦ hB t ⟨ht₁.1.trans ht.1, ht.2.trans (hmem.2.le.trans ht₂.2)⟩)
        (fun t ht ↦ hode_ex t ⟨ht₁.1.trans_lt ht.1, ht.2.trans_le (hmem.2.le.trans ht₂.2)⟩ ht.2.ne)
      have h2 := hLm_seg hmem.2.le (hcont.mono (Icc_subset_Icc (ht₁.1.trans hmem.1.le) ht₂.2))
        (fun t ht ↦ hB t ⟨(ht₁.1.trans hmem.1.le).trans ht.1, ht.2.trans ht₂.2⟩)
        (fun t ht ↦ hode_ex t ⟨(ht₁.1.trans hmem.1.le).trans_lt ht.1, ht.2.trans_le ht₂.2⟩
          ht.1.ne')
      linarith
    · exact hLm_seg hle (hcont.mono (Icc_subset_Icc ht₁.1 ht₂.2))
        (fun t ht ↦ hB t ⟨ht₁.1.trans ht.1, ht.2.trans ht₂.2⟩)
        (fun t ht ↦ hode_ex t ⟨ht₁.1.trans_lt ht.1, ht.2.trans_le ht₂.2⟩
          fun heq ↦ hmem (heq ▸ ht))
  exact ⟨hcont, h0, hlip, hcb, hode_all, hLm⟩

private lemma diskUnifiedFlow_Ss_contDiff_of_piecewise {n : ℕ∞}
    {Φ_in Φ_out : Z4 × ℝ → Z4} {U : Set Z4} {ε T₁ : ℝ}
    {chart_s : OpenPartialHomeomorph Z4 Z4} {L_s : Submodule ℝ Z4}
    {S_s O : Set Z4} {tBar : Z4 → ℝ} {zContact : Z4 → Z4} {flow : ℝ → Z4 → Z4}
    (hU_open : IsOpen U) (hO_open : IsOpen O)
    (hΦin_cd : ContDiffOn ℝ (n + 1 : ℕ∞ω) Φ_in (U ×ˢ Ioo (-ε) ε))
    (hΦout_cd : ContDiffOn ℝ (n + 1 : ℕ∞ω) Φ_out (U ×ˢ Ioo (-ε) ε))
    (hcs_symm_cd : ∀ w ∈ chart_s.target, ContDiffAt ℝ (n + 1 : ℕ∞ω) chart_s.symm w)
    (hSlice_s : IsSliceChart chart_s (L_s : Set Z4) S_s)
    (hSs_sub : ∀ z ∈ S_s, z ∈ chart_s.source)
    (htBar_cd : ∀ z₀ ∈ S_s ∩ O, ContDiffAt ℝ (n + 1 : ℕ∞ω) tBar z₀)
    (hzC_cd : ∀ z₀ ∈ S_s ∩ O, ContDiffAt ℝ (n + 1 : ℕ∞ω) zContact z₀)
    (hdt_in : ∀ z₀ ∈ S_s ∩ O, ∀ t ∈ Icc 0 T₁, (zContact z₀, t - tBar z₀) ∈ U ×ˢ Ioo (-ε) ε)
    (hflow_Ss_eq : ∀ t : ℝ, ∀ z₀ ∈ S_s, flow t z₀ =
      if t ≤ tBar z₀ then Φ_in (zContact z₀, t - tBar z₀)
      else Φ_out (zContact z₀, t - tBar z₀)) :
    ContDiffOn ℝ (n + 1 : ℕ∞ω) (fun p : ℝ × Z4 ↦ flow p.1 p.2)
      {p ∈ Icc 0 T₁ ×ˢ (S_s ∩ O) | p.1 ≠ tBar p.2} ∧
    (∀ z₀ ∈ S_s ∩ O, ∀ w : L_s, (w : Z4) = chart_s z₀ → ∀ t ∈ Icc 0 T₁, t ≠ tBar z₀ →
      ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun p : ℝ × L_s ↦ flow p.1 (chart_s.symm (p.2 : Z4)))
        (t, w)) := by
  constructor
  · rintro ⟨t₀, z₀⟩ ⟨⟨ht₀, hzSs, hzO⟩, hne⟩
    have ht_snd : ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun p : ℝ × Z4 ↦ tBar p.2) (t₀, z₀) :=
      ContDiffAt.comp (t₀, z₀) (htBar_cd z₀ ⟨hzSs, hzO⟩) contDiffAt_snd
    have hzC_snd : ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun p : ℝ × Z4 ↦ zContact p.2) (t₀, z₀) :=
      ContDiffAt.comp (t₀, z₀) (hzC_cd z₀ ⟨hzSs, hzO⟩) contDiffAt_snd
    have harg_cd : ContDiffAt ℝ (n + 1 : ℕ∞ω)
        (fun p : ℝ × Z4 ↦ (zContact p.2, p.1 - tBar p.2)) (t₀, z₀) :=
      hzC_snd.prodMk (contDiffAt_fst.sub ht_snd)
    have hdt_mem := hdt_in z₀ ⟨hzSs, hzO⟩ t₀ ht₀
    have hdiff_cont : ContinuousAt (fun p : ℝ × Z4 ↦ p.1 - tBar p.2) (t₀, z₀) :=
      continuousAt_fst.sub ht_snd.continuousAt
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcomp : ContDiffAt ℝ (n + 1 : ℕ∞ω)
          (fun p : ℝ × Z4 ↦ Φ_in (zContact p.2, p.1 - tBar p.2)) (t₀, z₀) :=
        (hΦin_cd.contDiffAt ((hU_open.prod isOpen_Ioo).mem_nhds hdt_mem)).comp (t₀, z₀) harg_cd
      refine hcomp.contDiffWithinAt.congr_of_eventuallyEq ?_ (by
        rw [hflow_Ss_eq t₀ z₀ hzSs, ite_eq_left hlt.le])
      have hev : ∀ᶠ p : ℝ × Z4 in 𝓝 (t₀, z₀), p.1 - tBar p.2 < 0 :=
        hdiff_cont.eventually (Iio_mem_nhds (sub_neg.mpr hlt))
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with p hp hpM
      rw [hflow_Ss_eq p.1 p.2 hpM.1.2.1, ite_eq_left (sub_neg.mp hp).le]
    · have hcomp : ContDiffAt ℝ (n + 1 : ℕ∞ω)
          (fun p : ℝ × Z4 ↦ Φ_out (zContact p.2, p.1 - tBar p.2)) (t₀, z₀) :=
        (hΦout_cd.contDiffAt ((hU_open.prod isOpen_Ioo).mem_nhds hdt_mem)).comp (t₀, z₀) harg_cd
      refine hcomp.contDiffWithinAt.congr_of_eventuallyEq ?_ (by
        rw [hflow_Ss_eq t₀ z₀ hzSs, ite_eq_right (not_le.mpr hgt)])
      have hev : ∀ᶠ p : ℝ × Z4 in 𝓝 (t₀, z₀), 0 < p.1 - tBar p.2 :=
        hdiff_cont.eventually (Ioi_mem_nhds (sub_pos.mpr hgt))
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with p hp hpM
      rw [hflow_Ss_eq p.1 p.2 hpM.1.2.1, ite_eq_right (not_le.mpr (sub_pos.mp hp))]
  · intro z₀ ⟨hzSs, hzO⟩ w hw t₀ ht₀ hne
    have hz_src : z₀ ∈ chart_s.source := hSs_sub z₀ hzSs
    have hw_tgt : (w : Z4) ∈ chart_s.target := hw ▸ chart_s.map_source hz_src
    let ψ : L_s → Z4 := fun v ↦ chart_s.symm (v : Z4)
    have hψ_w : ψ w = z₀ := by dsimp only [ψ]; rw [hw, chart_s.left_inv hz_src]
    have hψ_cd : ContDiffAt ℝ (n + 1 : ℕ∞ω) ψ w :=
      (hcs_symm_cd (w : Z4) hw_tgt).comp w
        (IsBoundedLinearMap.contDiff
          (IsLinearMap.with_bound ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ 1 fun _ ↦ by simp)).contDiffAt
    have hψ_in_SsO : ∀ᶠ v : L_s in 𝓝 w, ψ v ∈ S_s ∩ O := by
      have hv_tgt : ∀ᶠ v : L_s in 𝓝 w, (v : Z4) ∈ chart_s.target :=
        L_s.subtypeL.continuous.continuousAt.eventually (chart_s.open_target.mem_nhds hw_tgt)
      have hv_O : ∀ᶠ v : L_s in 𝓝 w, ψ v ∈ O :=
        hψ_cd.continuousAt.eventually (hO_open.mem_nhds (hψ_w.symm ▸ hzO))
      filter_upwards [hv_tgt, hv_O] with v hvt hvO
      refine ⟨?_, hvO⟩
      have hsrc : ψ v ∈ chart_s.source := chart_s.map_target hvt
      exact (hSlice_s.mem_iff hsrc).mpr (by
        change chart_s (chart_s.symm (v : Z4)) ∈ (L_s : Set Z4)
        rw [chart_s.right_inv hvt]; exact v.2)
    have ht_ψ_at : ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun v : L_s ↦ tBar (ψ v)) w :=
      (hψ_w.symm ▸ htBar_cd z₀ ⟨hzSs, hzO⟩).comp w hψ_cd
    have hzC_ψ_at : ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun v : L_s ↦ zContact (ψ v)) w :=
      (hψ_w.symm ▸ hzC_cd z₀ ⟨hzSs, hzO⟩).comp w hψ_cd
    have ht_ψ : ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun p : ℝ × L_s ↦ tBar (ψ p.2)) (t₀, w) :=
      ContDiffAt.comp (g := fun v : L_s ↦ tBar (ψ v)) (f := Prod.snd) (t₀, w) ht_ψ_at
        contDiffAt_snd
    have hzC_ψ : ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun p : ℝ × L_s ↦ zContact (ψ p.2)) (t₀, w) :=
      ContDiffAt.comp (g := fun v : L_s ↦ zContact (ψ v)) (f := Prod.snd) (t₀, w) hzC_ψ_at
        contDiffAt_snd
    have harg_cd : ContDiffAt ℝ (n + 1 : ℕ∞ω)
        (fun p : ℝ × L_s ↦ (zContact (ψ p.2), p.1 - tBar (ψ p.2))) (t₀, w) :=
      hzC_ψ.prodMk (contDiffAt_fst.sub ht_ψ)
    have hdt_mem : (zContact (ψ w), t₀ - tBar (ψ w)) ∈ U ×ˢ Ioo (-ε) ε := by
      rw [hψ_w]; exact hdt_in z₀ ⟨hzSs, hzO⟩ t₀ ht₀
    have hdiff_cont : ContinuousAt (fun p : ℝ × L_s ↦ p.1 - tBar (ψ p.2)) (t₀, w) :=
      continuousAt_fst.sub ht_ψ.continuousAt
    have hevS : ∀ᶠ p : ℝ × L_s in 𝓝 (t₀, w), ψ p.2 ∈ S_s ∩ O :=
      (continuousAt_snd (p := (t₀, w))).eventually hψ_in_SsO
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcomp : ContDiffAt ℝ (n + 1 : ℕ∞ω)
          (fun p : ℝ × L_s ↦ Φ_in (zContact (ψ p.2), p.1 - tBar (ψ p.2))) (t₀, w) :=
        (hΦin_cd.contDiffAt ((hU_open.prod isOpen_Ioo).mem_nhds hdt_mem)).comp (t₀, w) harg_cd
      refine hcomp.congr_of_eventuallyEq ?_
      have hev : ∀ᶠ p : ℝ × L_s in 𝓝 (t₀, w), p.1 - tBar (ψ p.2) < 0 :=
        hdiff_cont.eventually (Iio_mem_nhds (by dsimp only; rw [hψ_w]; exact sub_neg.mpr hlt))
      filter_upwards [hev, hevS] with p hp hps
      rw [hflow_Ss_eq p.1 (ψ p.2) hps.1, ite_eq_left (sub_neg.mp hp).le]
    · have hcomp : ContDiffAt ℝ (n + 1 : ℕ∞ω)
          (fun p : ℝ × L_s ↦ Φ_out (zContact (ψ p.2), p.1 - tBar (ψ p.2))) (t₀, w) :=
        (hΦout_cd.contDiffAt ((hU_open.prod isOpen_Ioo).mem_nhds hdt_mem)).comp (t₀, w) harg_cd
      refine hcomp.congr_of_eventuallyEq ?_
      have hev : ∀ᶠ p : ℝ × L_s in 𝓝 (t₀, w), 0 < p.1 - tBar (ψ p.2) :=
        hdiff_cont.eventually (Ioi_mem_nhds (by dsimp only; rw [hψ_w]; exact sub_pos.mpr hgt))
      filter_upwards [hev, hevS] with p hp hps
      rw [hflow_Ss_eq p.1 (ψ p.2) hps.1, ite_eq_right (not_le.mpr (sub_pos.mp hp))]

private theorem diskUnifiedFlow_compact_bound
    {F₀ F₁ F₂ : E4 → E4} {p0 : ℝ} {zBar : Z4} {U_E : Set E4}
    {U W_sig O_m : Set Z4} {Θ_s : OpenPartialHomeomorph Z4 Z4}
    (hzBar : zBar ∈ diskHyperbolicLocus F₀ F₁ F₂) (hU_E : IsOpen U_E) (hzBar_E : zBar.1 ∈ U_E)
    (hF₀_2 : ContDiffOn ℝ 2 F₀ U_E) (hF₁_2 : ContDiffOn ℝ 2 F₁ U_E)
    (hF₂_2 : ContDiffOn ℝ 2 F₂ U_E) (hU_open : IsOpen U) (hzBar_U : zBar ∈ U)
    (hzBar_Θs : zBar ∈ Θ_s.target) (hWsig_open : IsOpen W_sig) (hzBar_Wsig : zBar ∈ W_sig)
    (hOm_open : IsOpen O_m) (hzBar_Om : zBar ∈ O_m) :
    ∃ R M_X : ℝ, 0 < R ∧ 0 < M_X ∧
      (∀ z ∈ closedBall zBar R, z ∈ Θ_s.target ∧ z ∈ U ∧ z ∈ W_sig) ∧
      (∀ z ∈ closedBall zBar R, z.1 ∈ U_E) ∧ (∀ z ∈ closedBall zBar R, z ∈ O_m) ∧
      (∀ z ∈ closedBall zBar R, z ∈ diskSingularLocus F₁ F₂ →
        z ∈ diskHyperbolicLocus F₀ F₁ F₂) ∧
      (∀ z ∈ closedBall zBar R, ∀ u ∈ unitDisk2D, ‖diskExtremalField F₀ F₁ F₂ z u‖ ≤ M_X) ∧
      (∀ z ∈ closedBall zBar R, z ∉ diskSingularLocus F₁ F₂ →
        ‖strongDualCotangentSymplecticForm.hamiltonianVectorField
          (diskMaxHamiltonian F₀ F₁ F₂ p0) z‖ ≤ M_X) := by
  let gHyp : Z4 → ℝ := fun z ↦
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₁) z) ^ 2 +
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₀) (linearHamiltonian F₂) z) ^ 2 -
    (strongDualCotangentSymplecticForm.poissonBracket
      (linearHamiltonian F₁) (linearHamiltonian F₂) z) ^ 2
  have hg_cont : ContinuousOn gHyp (Prod.fst ⁻¹' U_E) := fun z hz ↦ by
    have h0 := (hF₀_2.contDiffAt (hU_E.mem_nhds hz)).of_le one_le_two
    have h1 := (hF₁_2.contDiffAt (hU_E.mem_nhds hz)).of_le one_le_two
    have h2 := (hF₂_2.contDiffAt (hU_E.mem_nhds hz)).of_le one_le_two
    exact ((((contDiffAt_poissonBracket_linearHamiltonian (n := 0) h0 h1).continuousAt.pow 2).add
      ((contDiffAt_poissonBracket_linearHamiltonian (n := 0) h0 h2).continuousAt.pow 2)).sub
      ((contDiffAt_poissonBracket_linearHamiltonian
        (n := 0) h1 h2).continuousAt.pow 2)).continuousWithinAt
  have hHyp_open : IsOpen ((Prod.fst ⁻¹' U_E) ∩ gHyp ⁻¹' Ioi 0) :=
    hg_cont.isOpen_inter_preimage (hU_E.preimage continuous_fst) isOpen_Ioi
  let W_big : Set Z4 :=
    Θ_s.target ∩ U ∩ W_sig ∩ O_m ∩ ((Prod.fst ⁻¹' U_E) ∩ gHyp ⁻¹' Ioi 0)
  have hWbig_open : IsOpen W_big :=
    (((Θ_s.open_target.inter hU_open).inter hWsig_open).inter hOm_open).inter hHyp_open
  obtain ⟨R, hR_pos, hB_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hWbig_open.mem_nhds
    ⟨⟨⟨⟨hzBar_Θs, hzBar_U⟩, hzBar_Wsig⟩, hzBar_Om⟩, hzBar_E, sub_pos.mpr hzBar.2⟩)
  have hB_U : ∀ z ∈ closedBall zBar R, z.1 ∈ U_E := fun z hz ↦ (hB_sub hz).2.1
  have hXi_cont (F : E4 → E4) (hF : ContDiffOn ℝ 2 F U_E) : ContinuousOn (fun z : Z4 ↦
      strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F) z)
      (closedBall zBar R) := fun z hz ↦
    (contDiffAt_linearField_disk
      (hF.contDiffAt (hU_E.mem_nhds (hB_U z hz)))).continuousAt.continuousWithinAt
  have hnorm_sum_cont : ContinuousOn (fun z : Z4 ↦
      ‖strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₀) z‖ +
      ‖strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₁) z‖ +
      ‖strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₂) z‖)
      (closedBall zBar R) :=
    ((continuous_norm.comp_continuousOn (hXi_cont F₀ hF₀_2)).add
      (continuous_norm.comp_continuousOn (hXi_cont F₁ hF₁_2))).add
      (continuous_norm.comp_continuousOn (hXi_cont F₂ hF₂_2))
  obtain ⟨zM, -, hzM_max⟩ := (isCompact_closedBall zBar R).exists_isMaxOn
    ⟨zBar, Metric.mem_closedBall_self hR_pos.le⟩ hnorm_sum_cont
  set M_X : ℝ :=
    ‖strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₀) zM‖ +
    ‖strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₁) zM‖ +
    ‖strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₂) zM‖ + 1
  have hB_bd : ∀ z ∈ closedBall zBar R, ∀ u ∈ unitDisk2D,
      ‖diskExtremalField F₀ F₁ F₂ z u‖ ≤ M_X := fun z hz u hu ↦ by
    rw [diskExtremalField_def]
    have h1 := norm_add_le
      (strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₀) z +
        u.1 • strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₁) z)
      (u.2 • strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₂) z)
    have h2 := norm_add_le
      (strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₀) z)
      (u.1 • strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₁) z)
    rw [norm_smul, Real.norm_eq_abs] at h1 h2
    have hm1 := (mul_le_mul_of_nonneg_right (abs_fst_le_one_of_mem_unitDisk2D hu)
      (norm_nonneg (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (linearHamiltonian F₁) z))).trans_eq (one_mul _)
    have hm2 := (mul_le_mul_of_nonneg_right (abs_snd_le_one_of_mem_unitDisk2D hu)
      (norm_nonneg (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (linearHamiltonian F₂) z))).trans_eq (one_mul _)
    have hle := hzM_max hz
    calc ‖strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₀) z +
            u.1 • strongDualCotangentSymplecticForm.hamiltonianVectorField
              (linearHamiltonian F₁) z +
            u.2 • strongDualCotangentSymplecticForm.hamiltonianVectorField
              (linearHamiltonian F₂) z‖
        ≤ ‖strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₀) z‖ +
          ‖strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₁) z‖ +
          ‖strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₂) z‖ := by
          linarith
      _ ≤ ‖strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₀) zM‖ +
          ‖strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₁) zM‖ +
          ‖strongDualCotangentSymplecticForm.hamiltonianVectorField (linearHamiltonian F₂) zM‖ :=
          hle
      _ ≤ M_X := by simp [M_X]
  have hX_bd : ∀ z ∈ closedBall zBar R, z ∉ diskSingularLocus F₁ F₂ →
      ‖strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) z‖ ≤ M_X := fun z hz hnot ↦ by
    have hU := hB_U z hz
    rw [hamiltonianVectorField_diskMaxHamiltonian_of_notMem (p0 := p0) hnot
      (((hF₀_2.contDiffAt (hU_E.mem_nhds hU)).of_le one_le_two).differentiableAt one_ne_zero)
      (((hF₁_2.contDiffAt (hU_E.mem_nhds hU)).of_le one_le_two).differentiableAt one_ne_zero)
      (((hF₂_2.contDiffAt (hU_E.mem_nhds hU)).of_le one_le_two).differentiableAt one_ne_zero)]
    exact hB_bd z hz _ (diskMaximizer_mem_unitDisk2D _ _)
  exact ⟨R, M_X, hR_pos, by positivity,
    fun z hz ↦ ⟨(hB_sub hz).1.1.1.1, (hB_sub hz).1.1.1.2, (hB_sub hz).1.1.2⟩,
    hB_U, fun z hz ↦ (hB_sub hz).1.2,
    fun z hz hsig ↦ ⟨hsig, sub_pos.mp (hB_sub hz).2.2⟩, hB_bd, hX_bd⟩

private theorem diskUnifiedFlow_S0_exist {n : ℕ∞}
    {F₀ F₁ F₂ : E4 → E4} {p0 T₁ M_X R ε δ_sig : ℝ} {zBar : Z4} {U_E : Set E4}
    {U W_sig O S_s S_0 : Set Z4} {Φ_in : Z4 × ℝ → Z4}
    (hU_E : IsOpen U_E) (hF₀ : ContDiffOn ℝ (n + 2) F₀ U_E)
    (hF₁ : ContDiffOn ℝ (n + 2) F₁ U_E) (hF₂ : ContDiffOn ℝ (n + 2) F₂ U_E)
    (hF₀_2 : ContDiffOn ℝ 2 F₀ U_E) (hF₁_2 : ContDiffOn ℝ 2 F₁ U_E)
    (hF₂_2 : ContDiffOn ℝ 2 F₂ U_E)
    (hMX_pos : 0 < M_X) (hT₁_pos : 0 < T₁) (_hε_pos : 0 < ε) (hR_pos : 0 < R)
    (hMX_T₁ : M_X * T₁ ≤ R / 4) (hT₁_lt_ε : T₁ < ε) (hT₁_lt_δsig : T₁ < δ_sig)
    (hO_sub_R4 : ∀ z ∈ O, dist z zBar < R / 4)
    (hB_V : ∀ z ∈ closedBall zBar R, z ∈ U ∧ z ∈ W_sig)
    (hB_U : ∀ z ∈ closedBall zBar R, z.1 ∈ U_E)
    (hB_hyp : ∀ z ∈ closedBall zBar R, z ∈ diskSingularLocus F₁ F₂ →
      z ∈ diskHyperbolicLocus F₀ F₁ F₂)
    (hB_bd : ∀ z ∈ closedBall zBar R, ∀ u ∈ unitDisk2D,
      ‖diskExtremalField F₀ F₁ F₂ z u‖ ≤ M_X)
    (hΦin_cd : ContDiffOn ℝ (n + 1 : ℕ∞ω) Φ_in (U ×ˢ Ioo (-ε) ε))
    (hΦ0_in : ∀ z₀ ∈ U, Φ_in (z₀, 0) = z₀)
    (hΦin_ode : ∀ z₀ ∈ U ∩ diskSingularLocus F₁ F₂, ∀ t ∈ Ioo (-ε) ε, t < 0 →
      Φ_in (z₀, t) ∉ diskSingularLocus F₁ F₂ ∧
      HasDerivAt (fun r ↦ Φ_in (z₀, r))
        (strongDualCotangentSymplecticForm.hamiltonianVectorField
          (diskMaxHamiltonian F₀ F₁ F₂ p0) (Φ_in (z₀, t))) t)
    (hWsig : ∀ z ∈ W_sig ∩ diskSingularLocus F₁ F₂, ∀ r ∈ Ioo 0 δ_sig,
      Φ_in (z, -r) ∈ S_s)
    (hS0_def : S_0 = O \ (S_s ∪ diskSingularLocus F₁ F₂)) :
    ∀ z₀ ∈ S_0, ∃ γ : ℝ → Z4, ContinuousOn γ (Icc 0 T₁) ∧ γ 0 = z₀ ∧
      ∀ t ∈ Icc 0 T₁, γ t ∈ ball zBar R ∧ γ t ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt γ (strongDualCotangentSymplecticForm.hamiltonianVectorField
          (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ t)) t := by
  intro z₀ hz₀
  have hz₀' : z₀ ∈ O \ (S_s ∪ diskSingularLocus F₁ F₂) := hS0_def ▸ hz₀
  refine exists_offSingular_solution_on_Icc (n := n) (p0 := p0) hU_E hF₀ hF₁ hF₂
    hMX_pos hT₁_pos hB_U hB_bd (by linarith [hO_sub_R4 z₀ hz₀'.1, hMX_T₁, hR_pos])
    (fun h ↦ hz₀'.2 (Or.inr h)) ?_
  intro tStar γ htStar hc h0 hcb hoff hode hhit
  have hzStar_V := hB_V (γ tStar) (hcb tStar (right_mem_Icc.mpr htStar.1.le))
  have hzStar_U : γ tStar ∈ U := hzStar_V.1
  have hzStar_Wsig : γ tStar ∈ W_sig := hzStar_V.2
  have hzStar_hyp : γ tStar ∈ diskHyperbolicLocus F₀ F₁ F₂ :=
    hB_hyp _ (hcb tStar (right_mem_Icc.mpr htStar.1.le)) hhit
  have hshift_eq := eqOn_of_hasDerivAt_diskMaxHamiltonian_hyperbolic (s := 1) (t₁ := -tStar)
    (γ₁ := fun r ↦ γ (tStar + r)) (γ₂ := fun r ↦ Φ_in (γ tStar, r))
    (by norm_num) (by linarith [htStar.1]) hzStar_hyp hU_E
    (hB_U _ (hcb tStar (right_mem_Icc.mpr htStar.1.le))) hF₀_2 hF₁_2 hF₂_2
    (by
      rw [uIcc_of_ge (neg_nonpos.mpr htStar.1.le)]
      exact hc.comp (continuous_const.add continuous_id).continuousOn
        fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (by
      rw [uIcc_of_ge (neg_nonpos.mpr htStar.1.le)]
      exact (hΦin_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun r hr ↦ ⟨hzStar_U, by linarith [hr.1, htStar.2, hT₁_lt_ε],
          by linarith [hr.2, _hε_pos]⟩))
    (by simp) (hΦ0_in _ hzStar_U)
    (fun r hr ↦ by
      rw [uIoo_of_ge (neg_nonpos.mpr htStar.1.le)] at hr
      exact hB_U _ (hcb (tStar + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩))
    (fun r hr ↦ by
      rw [uIoo_of_ge (neg_nonpos.mpr htStar.1.le)] at hr
      exact hoff (tStar + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (fun r hr ↦ by
      rw [uIoo_of_ge (neg_nonpos.mpr htStar.1.le)] at hr
      exact (hΦin_ode _ ⟨hzStar_U, hhit⟩ r
        ⟨by linarith [hr.1, htStar.2, hT₁_lt_ε], by linarith [hr.2, _hε_pos]⟩ hr.2).1)
    (fun r hr ↦ by
      rw [uIoo_of_ge (neg_nonpos.mpr htStar.1.le)] at hr
      exact (hode (tStar + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩).comp_const_add tStar r)
    (fun r hr ↦ by
      rw [uIoo_of_ge (neg_nonpos.mpr htStar.1.le)] at hr
      exact (hΦin_ode _ ⟨hzStar_U, hhit⟩ r
        ⟨by linarith [hr.1, htStar.2, hT₁_lt_ε], by linarith [hr.2, _hε_pos]⟩ hr.2).2)
  rw [uIcc_of_ge (neg_nonpos.mpr htStar.1.le)] at hshift_eq
  have hz0_eq : z₀ = Φ_in (γ tStar, -tStar) := by
    have h := hshift_eq (left_mem_Icc.mpr (neg_nonpos.mpr htStar.1.le))
    simpa [add_neg_cancel, h0] using h
  have hz0_Ss : z₀ ∈ S_s :=
    hz0_eq ▸ hWsig _ ⟨hzStar_Wsig, hhit⟩ tStar ⟨htStar.1, htStar.2.trans_lt hT₁_lt_δsig⟩
  exact hz₀'.2 (Or.inl hz0_Ss)

private theorem diskUnifiedFlow_Ss_props
    {F₀ F₁ F₂ : E4 → E4} {p0 T₁ ε δΦ : ℝ}
    {U B O S_0 S_s S_u : Set Z4} {Θ_s : OpenPartialHomeomorph Z4 Z4}
    {τL_s βL_s : Z4 →L[ℝ] ℝ} {Φ_in Φ_out : Z4 × ℝ → Z4}
    {zContact : Z4 → Z4} {flow : ℝ → Z4 → Z4}
    (hT₁_lt_ε : T₁ < ε) (hT₁_lt_δΦ : T₁ < δΦ)
    (hO_sub_Θ : O ⊆ Θ_s.target)
    (hO_tBar : ∀ z ∈ O, |τL_s (Θ_s.symm z)| < T₁ / 2)
    (hSs_iff : ∀ z ∈ Θ_s.target, z ∈ S_s ↔ βL_s (Θ_s.symm z) = 0 ∧ 0 < τL_s (Θ_s.symm z))
    (hzC_Θ : ∀ z ∈ Θ_s.target,
      zContact z ∈ U ∧ zContact z ∈ diskSingularLocus F₁ F₂)
    (hΦ0 : ∀ z₀ ∈ U, Φ_in (z₀, 0) = z₀ ∧ Φ_out (z₀, 0) = z₀)
    (hΦ_d : ∀ z₀ ∈ U,
      HasDerivAt (fun t ↦ Φ_in (z₀, t))
        (diskExtremalField F₀ F₁ F₂ z₀ (diskIncomingControl F₀ F₁ F₂ z₀)) 0 ∧
      HasDerivAt (fun t ↦ Φ_out (z₀, t))
        (diskExtremalField F₀ F₁ F₂ z₀ (diskOutgoingControl F₀ F₁ F₂ z₀)) 0)
    (hSs_Φ : ∀ z ∈ Θ_s.target, z ∈ S_s → Φ_in (zContact z, -τL_s (Θ_s.symm z)) = z)
    (hΦin_ode : ∀ z₀ ∈ U ∩ diskSingularLocus F₁ F₂, ∀ t ∈ Ioo (-ε) ε, t < 0 →
      Φ_in (z₀, t) ∉ diskSingularLocus F₁ F₂ ∧
      HasDerivAt (fun r ↦ Φ_in (z₀, r))
        (strongDualCotangentSymplecticForm.hamiltonianVectorField
          (diskMaxHamiltonian F₀ F₁ F₂ p0) (Φ_in (z₀, t))) t)
    (hΦout_ode : ∀ z₀ ∈ U ∩ diskSingularLocus F₁ F₂, ∀ t ∈ Ioo (-ε) ε, 0 < t →
      Φ_out (z₀, t) ∉ diskSingularLocus F₁ F₂ ∧
      HasDerivAt (fun r ↦ Φ_out (z₀, r))
        (strongDualCotangentSymplecticForm.hamiltonianVectorField
          (diskMaxHamiltonian F₀ F₁ F₂ p0) (Φ_out (z₀, t))) t)
    (hSu_after : ∀ z₀ ∈ S_s, ∃ δ > 0, ∀ t ∈ Ioo (τL_s (Θ_s.symm z₀)) (τL_s (Θ_s.symm z₀) + δ),
      Φ_out (zContact z₀, t - τL_s (Θ_s.symm z₀)) ∈ S_u)
    (hO_zC_B : ∀ z₀ ∈ O, ∀ dt ∈ ball (0 : ℝ) δΦ,
      Φ_in (zContact z₀, dt) ∈ B ∧ Φ_out (zContact z₀, dt) ∈ B)
    (hS0_sub : S_0 = O \ (S_s ∪ diskSingularLocus F₁ F₂))
    (hflow_Ss_eq : ∀ t : ℝ, ∀ z₀ ∈ S_s, z₀ ∉ S_0 → flow t z₀ =
      if t ≤ τL_s (Θ_s.symm z₀) then Φ_in (zContact z₀, t - τL_s (Θ_s.symm z₀))
      else Φ_out (zContact z₀, t - τL_s (Θ_s.symm z₀))) :
    ∀ z₀ ∈ S_s ∩ O,
      0 < τL_s (Θ_s.symm z₀) ∧ τL_s (Θ_s.symm z₀) < T₁ ∧
      flow 0 z₀ = z₀ ∧ flow (τL_s (Θ_s.symm z₀)) z₀ = zContact z₀ ∧
      ContinuousOn (fun t ↦ flow t z₀) (Icc 0 T₁) ∧
      (∀ t ∈ Icc 0 T₁, flow t z₀ ∈ B) ∧
      (∀ t ∈ Icc 0 T₁, t ≠ τL_s (Θ_s.symm z₀) →
        flow t z₀ ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt (fun r ↦ flow r z₀) (strongDualCotangentSymplecticForm.hamiltonianVectorField
          (diskMaxHamiltonian F₀ F₁ F₂ p0) (flow t z₀)) t) ∧
      HasDerivWithinAt (fun r ↦ flow r z₀)
        (diskExtremalField F₀ F₁ F₂ (zContact z₀)
          (diskIncomingControl F₀ F₁ F₂ (zContact z₀)))
        (Iic (τL_s (Θ_s.symm z₀))) (τL_s (Θ_s.symm z₀)) ∧
      HasDerivWithinAt (fun r ↦ flow r z₀)
        (diskExtremalField F₀ F₁ F₂ (zContact z₀)
          (diskOutgoingControl F₀ F₁ F₂ (zContact z₀)))
        (Ici (τL_s (Θ_s.symm z₀))) (τL_s (Θ_s.symm z₀)) ∧
      (∃ δ > 0, ∀ t ∈ Ioo (τL_s (Θ_s.symm z₀)) (τL_s (Θ_s.symm z₀) + δ),
        flow t z₀ ∈ S_u) := by
  intro z₀ ⟨hzSs, hzO⟩
  have hzNot0 : z₀ ∉ S_0 := fun h ↦ (hS0_sub ▸ h).2 (Or.inl hzSs)
  have hzΘ : z₀ ∈ Θ_s.target := hO_sub_Θ hzO
  have ht_pos : 0 < τL_s (Θ_s.symm z₀) := ((hSs_iff z₀ hzΘ).mp hzSs).2
  have ht_lt : τL_s (Θ_s.symm z₀) < T₁ := by
    have := abs_lt.mp (hO_tBar z₀ hzO); linarith
  have hzC_prop := hzC_Θ z₀ hzΘ
  have hzC_U : zContact z₀ ∈ U := hzC_prop.1
  have hzC_sig : zContact z₀ ∈ diskSingularLocus F₁ F₂ := hzC_prop.2
  have hflow_eq : ∀ t, flow t z₀ =
      if t ≤ τL_s (Θ_s.symm z₀) then Φ_in (zContact z₀, t - τL_s (Θ_s.symm z₀))
      else Φ_out (zContact z₀, t - τL_s (Θ_s.symm z₀)) :=
    fun t ↦ hflow_Ss_eq t z₀ hzSs hzNot0
  have h0_eq : flow 0 z₀ = z₀ := by
    rw [hflow_eq 0]; simp only [ht_pos.le, ↓reduceIte, zero_sub]
    exact hSs_Φ z₀ hzΘ hzSs
  have htBar_eq : flow (τL_s (Θ_s.symm z₀)) z₀ = zContact z₀ := by
    rw [hflow_eq]; simp only [le_rfl, ↓reduceIte, sub_self]; exact (hΦ0 _ hzC_U).1
  have hdt_in : ∀ t ∈ Icc 0 T₁, t - τL_s (Θ_s.symm z₀) ∈ Ioo (-ε) ε := fun t ht ↦
    ⟨by linarith [ht.1, ht_lt, hT₁_lt_ε], by linarith [ht.2, ht_pos, hT₁_lt_ε]⟩
  have hdt_ball : ∀ t ∈ Icc 0 T₁, t - τL_s (Θ_s.symm z₀) ∈ ball (0 : ℝ) δΦ := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1, ht_lt, hT₁_lt_δΦ], by linarith [ht.2, ht_pos, hT₁_lt_δΦ]⟩
  have hB_mem : ∀ t ∈ Icc 0 T₁, flow t z₀ ∈ B := fun t ht ↦ by
    rw [hflow_eq t]
    have hboth := hO_zC_B z₀ hzO _ (hdt_ball t ht)
    split_ifs <;> [exact hboth.1; exact hboth.2]
  have hode_ne : ∀ t ∈ Icc 0 T₁, t ≠ τL_s (Θ_s.symm z₀) →
      flow t z₀ ∉ diskSingularLocus F₁ F₂ ∧
      HasDerivAt (fun r ↦ flow r z₀) (strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) (flow t z₀)) t := by
    intro t ht hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpiece := hΦin_ode _ ⟨hzC_U, hzC_sig⟩ (t - τL_s (Θ_s.symm z₀))
        (hdt_in t ht) (sub_neg.mpr hlt)
      have hev : (fun r ↦ flow r z₀) =ᶠ[𝓝 t]
          fun r ↦ Φ_in (zContact z₀, r - τL_s (Θ_s.symm z₀)) :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun r hr ↦ by
          rw [hflow_eq r]; simp only [hr.le, ↓reduceIte]
      have hft : flow t z₀ = Φ_in (zContact z₀, t - τL_s (Θ_s.symm z₀)) := by
        rw [hflow_eq t]; simp only [hlt.le, ↓reduceIte]
      rw [hft]
      exact ⟨hpiece.1, (hpiece.2.comp_sub_const t _).congr_of_eventuallyEq hev⟩
    · have hpiece := hΦout_ode _ ⟨hzC_U, hzC_sig⟩ (t - τL_s (Θ_s.symm z₀))
        (hdt_in t ht) (sub_pos.mpr hgt)
      have hev : (fun r ↦ flow r z₀) =ᶠ[𝓝 t]
          fun r ↦ Φ_out (zContact z₀, r - τL_s (Θ_s.symm z₀)) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun r hr ↦ by
          rw [hflow_eq r]; simp only [not_le.mpr hr, ↓reduceIte]
      have hft : flow t z₀ = Φ_out (zContact z₀, t - τL_s (Θ_s.symm z₀)) := by
        rw [hflow_eq t]; simp only [not_le.mpr hgt, ↓reduceIte]
      rw [hft]
      exact ⟨hpiece.1, (hpiece.2.comp_sub_const t _).congr_of_eventuallyEq hev⟩
  have hL_d : HasDerivWithinAt (fun r ↦ flow r z₀)
      (diskExtremalField F₀ F₁ F₂ (zContact z₀)
        (diskIncomingControl F₀ F₁ F₂ (zContact z₀)))
      (Iic (τL_s (Θ_s.symm z₀))) (τL_s (Θ_s.symm z₀)) := by
    have hd0 := ((sub_self (τL_s (Θ_s.symm z₀))).symm ▸ (hΦ_d _ hzC_U).1).comp_sub_const
      (τL_s (Θ_s.symm z₀)) (τL_s (Θ_s.symm z₀))
    exact hd0.hasDerivWithinAt.congr
      (fun r hr ↦ by rw [hflow_eq r]; simp only [mem_Iic.mp hr, ↓reduceIte])
      (by rw [htBar_eq, sub_self, (hΦ0 _ hzC_U).1])
  have hR_d : HasDerivWithinAt (fun r ↦ flow r z₀)
      (diskExtremalField F₀ F₁ F₂ (zContact z₀)
        (diskOutgoingControl F₀ F₁ F₂ (zContact z₀)))
      (Ici (τL_s (Θ_s.symm z₀))) (τL_s (Θ_s.symm z₀)) := by
    have hd0 := ((sub_self (τL_s (Θ_s.symm z₀))).symm ▸ (hΦ_d _ hzC_U).2).comp_sub_const
      (τL_s (Θ_s.symm z₀)) (τL_s (Θ_s.symm z₀))
    refine hd0.hasDerivWithinAt.congr (fun r hr ↦ ?_)
      (by rw [htBar_eq, sub_self, (hΦ0 _ hzC_U).2])
    rcases eq_or_lt_of_le (mem_Ici.mp hr) with hEq | hlt
    · rw [← hEq, htBar_eq, sub_self, (hΦ0 _ hzC_U).2]
    · rw [hflow_eq r]; simp only [not_le.mpr hlt, ↓reduceIte]
  have hcont : ContinuousOn (fun t ↦ flow t z₀) (Icc 0 T₁) := fun t ht ↦ by
    by_cases hteq : t = τL_s (Θ_s.symm z₀)
    · subst hteq
      exact (hL_d.continuousWithinAt.union hR_d.continuousWithinAt).mono
        (by rw [Iic_union_Ici]; exact subset_univ _)
    · exact (hode_ne t ht hteq).2.continuousAt.continuousWithinAt
  have hSu_ex : ∃ δ > 0, ∀ t ∈ Ioo (τL_s (Θ_s.symm z₀)) (τL_s (Θ_s.symm z₀) + δ),
      flow t z₀ ∈ S_u := by
    obtain ⟨δ, hδ_pos, hδ⟩ := hSu_after z₀ hzSs
    exact ⟨δ, hδ_pos, fun t ht ↦ by
      rw [hflow_eq t]; simp only [not_le.mpr ht.1, ↓reduceIte]; exact hδ t ht⟩
  exact ⟨ht_pos, ht_lt, h0_eq, htBar_eq, hcont, hB_mem, hode_ne, hL_d, hR_d, hSu_ex⟩

private theorem diskUnifiedFlow_lip_and_monotone
    {F₀ F₁ F₂ : E4 → E4} {p0 T₁ M_X R c_m : ℝ} {zBar : Z4} {U_E : Set E4}
    {O O_m S_0 S_s : Set Z4} {L_m tBar : Z4 → ℝ} {zContact : Z4 → Z4}
    {Θ_s : OpenPartialHomeomorph Z4 Z4} {flow : ℝ → Z4 → Z4}
    (hU_E : IsOpen U_E) (hF₀_2 : ContDiffOn ℝ 2 F₀ U_E)
    (hF₁_2 : ContDiffOn ℝ 2 F₁ U_E) (hF₂_2 : ContDiffOn ℝ 2 F₂ U_E)
    (hT₁_pos : 0 < T₁) (hMX_pos : 0 < M_X) (hMX_T₁ : M_X * T₁ ≤ R / 4)
    (hO_sub_R4 : ∀ z ∈ O, dist z zBar < R / 4) (hO_sub_Θ : O ⊆ Θ_s.target)
    (hB_U : ∀ z ∈ closedBall zBar R, z.1 ∈ U_E)
    (hB_Om : ∀ z ∈ closedBall zBar R, z ∈ O_m)
    (hX_bd : ∀ z ∈ closedBall zBar R, z ∉ diskSingularLocus F₁ F₂ →
      ‖strongDualCotangentSymplecticForm.hamiltonianVectorField
        (diskMaxHamiltonian F₀ F₁ F₂ p0) z‖ ≤ M_X)
    (hLm_diff : ∀ z ∈ O_m, DifferentiableAt ℝ L_m z)
    (hLm_mono : ∀ {a b : ℝ} {η : ℝ → Z4} {u : ℝ → ℝ × ℝ}, a ≤ b →
      (∀ t ∈ Icc a b, η t ∈ O_m) → (∀ t ∈ Icc a b, u t ∈ unitDisk2D) →
      (∀ t ∈ Icc a b, HasDerivAt η (diskExtremalField F₀ F₁ F₂ (η t) (u t)) t) →
      L_m (η b) - L_m (η a) ≤ -c_m * (b - a))
    (hzC_Θ : ∀ z ∈ Θ_s.target, zContact z ∈ diskSingularLocus F₁ F₂)
    (hflow_S0 : ∀ z₀ ∈ S_0, ContinuousOn (fun t ↦ flow t z₀) (Icc 0 T₁) ∧ flow 0 z₀ = z₀ ∧
      ∀ t ∈ Icc 0 T₁, flow t z₀ ∈ ball zBar R ∧ flow t z₀ ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt (fun r ↦ flow r z₀) (strongDualCotangentSymplecticForm.hamiltonianVectorField
          (diskMaxHamiltonian F₀ F₁ F₂ p0) (flow t z₀)) t)
    (hflow_Ss : ∀ z₀ ∈ S_s ∩ O,
      flow 0 z₀ = z₀ ∧ flow (tBar z₀) z₀ = zContact z₀ ∧
      ContinuousOn (fun t ↦ flow t z₀) (Icc 0 T₁) ∧
      (∀ t ∈ Icc 0 T₁, flow t z₀ ∈ ball zBar R) ∧
      (∀ t ∈ Icc 0 T₁, t ≠ tBar z₀ →
        flow t z₀ ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt (fun r ↦ flow r z₀) (strongDualCotangentSymplecticForm.hamiltonianVectorField
          (diskMaxHamiltonian F₀ F₁ F₂ p0) (flow t z₀)) t))
    (hflow_Sig : ∀ z₀ ∈ diskSingularLocus F₁ F₂ ∩ O,
      flow 0 z₀ = z₀ ∧
      ContinuousOn (fun t ↦ flow t z₀) (Icc 0 T₁) ∧
      (∀ t ∈ Icc 0 T₁, flow t z₀ ∈ ball zBar R) ∧
      (∀ t ∈ Ioc 0 T₁, flow t z₀ ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt (fun r ↦ flow r z₀) (strongDualCotangentSymplecticForm.hamiltonianVectorField
          (diskMaxHamiltonian F₀ F₁ F₂ p0) (flow t z₀)) t))
    (hS0_def : S_0 = O \ (S_s ∪ diskSingularLocus F₁ F₂)) :
    ∀ z₀ ∈ O, ContinuousOn (fun t ↦ flow t z₀) (Icc 0 T₁) ∧ flow 0 z₀ = z₀ ∧
      (∀ t₁ ∈ Icc 0 T₁, ∀ t₂ ∈ Icc 0 T₁, dist (flow t₁ z₀) (flow t₂ z₀) ≤ M_X * |t₁ - t₂|) ∧
      (∀ t ∈ Icc 0 T₁, flow t z₀ ∈ closedBall zBar (R / 2)) ∧
      (∀ t ∈ Ioo 0 T₁, flow t z₀ ∉ diskSingularLocus F₁ F₂ →
        HasDerivAt (fun r ↦ flow r z₀) (strongDualCotangentSymplecticForm.hamiltonianVectorField
          (diskMaxHamiltonian F₀ F₁ F₂ p0) (flow t z₀)) t) ∧
      (∀ t₁ ∈ Icc 0 T₁, ∀ t₂ ∈ Icc 0 T₁, t₁ ≤ t₂ →
        L_m (flow t₂ z₀) - L_m (flow t₁ z₀) ≤ -c_m * (t₂ - t₁)) := by
  intro z₀ hzO
  by_cases h0 : z₀ ∈ S_0
  · obtain ⟨hc, hf0, hp⟩ := hflow_S0 z₀ h0
    exact diskFlow_lip_and_monotone_of_compl_singleton (tStar := -1)
      hU_E hF₀_2 hF₁_2 hF₂_2 hT₁_pos hMX_pos hMX_T₁ (hO_sub_R4 z₀ hzO)
      hB_U hB_Om hX_bd hLm_diff hLm_mono hc hf0 (fun t ht ↦ (hp t ht).1)
      (fun t ht _ ↦ ⟨(hp t (Ioo_subset_Icc_self ht)).2.1, (hp t (Ioo_subset_Icc_self ht)).2.2⟩)
      (fun t ht _ ↦ (hp t (Ioo_subset_Icc_self ht)).2.2)
  · by_cases hSs : z₀ ∈ S_s
    · obtain ⟨hf0, htBar_eq, hc, hB, hode⟩ := hflow_Ss z₀ ⟨hSs, hzO⟩
      exact diskFlow_lip_and_monotone_of_compl_singleton (tStar := tBar z₀)
        hU_E hF₀_2 hF₁_2 hF₂_2 hT₁_pos hMX_pos hMX_T₁ (hO_sub_R4 z₀ hzO)
        hB_U hB_Om hX_bd hLm_diff hLm_mono hc hf0 hB
        (fun t ht hne ↦ hode t (Ioo_subset_Icc_self ht) hne)
        (fun t ht hnot ↦ (hode t (Ioo_subset_Icc_self ht) (fun heq ↦
          hnot (by rw [heq, htBar_eq]; exact hzC_Θ z₀ (hO_sub_Θ hzO)))).2)
    · have hzSig : z₀ ∈ diskSingularLocus F₁ F₂ := by
        by_contra hnot; exact h0 (hS0_def ▸ ⟨hzO, fun h ↦ h.elim hSs hnot⟩)
      obtain ⟨hf0, hc, hB, hode⟩ := hflow_Sig z₀ ⟨hzSig, hzO⟩
      exact diskFlow_lip_and_monotone_of_compl_singleton (tStar := -1)
        hU_E hF₀_2 hF₁_2 hF₂_2 hT₁_pos hMX_pos hMX_T₁ (hO_sub_R4 z₀ hzO)
        hB_U hB_Om hX_bd hLm_diff hLm_mono hc hf0 hB
        (fun t ht _ ↦ hode t ⟨ht.1, ht.2.le⟩) (fun t ht _ ↦ (hode t ⟨ht.1, ht.2.le⟩).2)

/-- **Full-neighborhood unified continuous extremal flow near a hyperbolic singular point
`z̄ ∈ Σ₋`.** For any `C^(n+2)` control-affine disk system (`n : ℕ∞`, including `n = ⊤`) on `ℝ⁴`
satisfying `DiskControlNondeg` at `z̄ ∈ Σ₋`, produces an open neighborhood `O ∋ z̄`, uniform horizon
`T₀ > 0`, codimension-1 `C^(n+1)` switching submanifolds `S^s, S^u` of dimension `7` with slice
charts `chart_s, chart_u` and `C^(n+1)` switching/contact maps `tBar, zContact`, and a unified
extremal flow `flow` on `[0, T₀] × O` that is jointly continuous on `[0, T₀] × O`,
smooth (`C^(n+1)`) on `[0, T₀] × S_0` and off `t = tBar z₀` on `S^s ∩ O`, exits `Σ ∩ O`
immediately into `S^u`, satisfies the at-most-one-switch property on `B`, and uniquely
characterizes every continuous single-switch extremal curve in `B` starting in `O`. -/
theorem exists_unifiedDiskExtremalFlow_of_diskControlNondeg {n : ℕ∞}
    {F₀ F₁ F₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {p0 : ℝ}
    {zBar : EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    (hzBar : zBar ∈ diskHyperbolicLocus F₀ F₁ F₂)
    (hA1 : DiskControlNondeg F₀ F₁ F₂ zBar.1)
    {U_E : Set (EuclideanSpace ℝ (Fin 4))} (hU_E : IsOpen U_E) (hzBar_E : zBar.1 ∈ U_E)
    (hF₀ : ContDiffOn ℝ (n + 2) F₀ U_E) (hF₁ : ContDiffOn ℝ (n + 2) F₁ U_E)
    (hF₂ : ContDiffOn ℝ (n + 2) F₂ U_E) :
    let Z := EuclideanSpace ℝ (Fin 4) × StrongDual ℝ (EuclideanSpace ℝ (Fin 4))
    ∃ (O B : Set Z) (chart_s chart_u : OpenPartialHomeomorph Z Z)
      (L_s L_u : Submodule ℝ Z) (S_s S_u S_0 : Set Z) (T₀ : ℝ)
      (tBar : Z → ℝ) (zContact : Z → Z) (flow : ℝ → Z → Z),
      IsOpen O ∧ zBar ∈ O ∧ IsOpen B ∧ O ⊆ B ∧ 0 < T₀ ∧
      S_0 = O \ (S_s ∪ diskSingularLocus F₁ F₂) ∧ IsOpen S_0 ∧
      O ⊆ S_0 ∪ (S_s ∩ O) ∪ (diskSingularLocus F₁ F₂ ∩ O) ∧
      Module.finrank ℝ L_s = 7 ∧ Module.finrank ℝ L_u = 7 ∧
      (∀ z ∈ chart_s.source, ContDiffAt ℝ (n + 1 : ℕ∞ω) chart_s z) ∧
      (∀ w ∈ chart_s.target, ContDiffAt ℝ (n + 1 : ℕ∞ω) chart_s.symm w) ∧
      (∀ z ∈ chart_u.source, ContDiffAt ℝ (n + 1 : ℕ∞ω) chart_u z) ∧
      (∀ w ∈ chart_u.target, ContDiffAt ℝ (n + 1 : ℕ∞ω) chart_u.symm w) ∧
      IsSliceChart chart_s (L_s : Set Z) S_s ∧ IsSliceChart chart_u (L_u : Set Z) S_u ∧
      (∀ z ∈ S_s, z ∈ chart_s.source) ∧ (∀ z ∈ S_u, z ∈ chart_u.source) ∧
      S_s.Nonempty ∧ S_u.Nonempty ∧ zBar ∈ closure (S_s ∩ O) ∧ zBar ∈ closure S_u ∧
      Disjoint S_s (diskSingularLocus F₁ F₂) ∧ Disjoint S_u (diskSingularLocus F₁ F₂) ∧
      (∀ z₀ ∈ S_s ∩ O, ContDiffAt ℝ (n + 1 : ℕ∞ω) tBar z₀ ∧ 0 < tBar z₀ ∧ tBar z₀ < T₀) ∧
      (∀ z₀ ∈ S_s ∩ O, ContDiffAt ℝ (n + 1 : ℕ∞ω) zContact z₀ ∧
        zContact z₀ ∈ diskHyperbolicLocus F₀ F₁ F₂) ∧
      ContinuousOn (fun p : ℝ × Z ↦ flow p.1 p.2) (Icc 0 T₀ ×ˢ O) ∧
      (∀ z₀ ∈ O, flow 0 z₀ = z₀ ∧ ∀ t ∈ Icc 0 T₀, flow t z₀ ∈ B) ∧
      (∀ t ∈ Ioo 0 T₀, ∀ z₀ ∈ S_0,
        ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun p : ℝ × Z ↦ flow p.1 p.2) (t, z₀)) ∧
      ContDiffOn ℝ (n + 1 : ℕ∞ω) (fun p : ℝ × Z ↦ flow p.1 p.2) (Icc 0 T₀ ×ˢ S_0) ∧
      ContDiffOn ℝ (n + 1 : ℕ∞ω) (fun p : ℝ × Z ↦ flow p.1 p.2)
        {p ∈ Icc 0 T₀ ×ˢ (S_s ∩ O) | p.1 ≠ tBar p.2} ∧
      (∀ z₀ ∈ S_s ∩ O, ∀ w : L_s, (w : Z) = chart_s z₀ → ∀ t ∈ Icc 0 T₀, t ≠ tBar z₀ →
        ContDiffAt ℝ (n + 1 : ℕ∞ω) (fun p : ℝ × L_s ↦ flow p.1 (chart_s.symm (p.2 : Z)))
          (t, w)) ∧
      (∀ z₀ ∈ S_0, ∀ t ∈ Icc 0 T₀,
        flow t z₀ ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt (fun r ↦ flow r z₀)
          (strongDualCotangentSymplecticForm.hamiltonianVectorField
            (diskMaxHamiltonian F₀ F₁ F₂ p0) (flow t z₀)) t) ∧
      (∀ z₀ ∈ S_s ∩ O, flow (tBar z₀) z₀ = zContact z₀ ∧
        (∀ t ∈ Icc 0 T₀, t ≠ tBar z₀ →
          flow t z₀ ∉ diskSingularLocus F₁ F₂ ∧
          HasDerivAt (fun r ↦ flow r z₀)
            (strongDualCotangentSymplecticForm.hamiltonianVectorField
              (diskMaxHamiltonian F₀ F₁ F₂ p0) (flow t z₀)) t) ∧
        HasDerivWithinAt (fun r ↦ flow r z₀)
          (diskExtremalField F₀ F₁ F₂ (zContact z₀)
            (diskIncomingControl F₀ F₁ F₂ (zContact z₀))) (Iic (tBar z₀)) (tBar z₀) ∧
        HasDerivWithinAt (fun r ↦ flow r z₀)
          (diskExtremalField F₀ F₁ F₂ (zContact z₀)
            (diskOutgoingControl F₀ F₁ F₂ (zContact z₀))) (Ici (tBar z₀)) (tBar z₀) ∧
        (∃ δ > 0, ∀ t ∈ Ioo (tBar z₀) (tBar z₀ + δ), flow t z₀ ∈ S_u)) ∧
      (∀ z₀ ∈ diskSingularLocus F₁ F₂ ∩ O,
        z₀ ∈ diskHyperbolicLocus F₀ F₁ F₂ ∧
        (∀ t ∈ Ioc 0 T₀,
          flow t z₀ ∉ diskSingularLocus F₁ F₂ ∧
          HasDerivAt (fun r ↦ flow r z₀)
            (strongDualCotangentSymplecticForm.hamiltonianVectorField
              (diskMaxHamiltonian F₀ F₁ F₂ p0) (flow t z₀)) t) ∧
        HasDerivWithinAt (fun r ↦ flow r z₀)
          (diskExtremalField F₀ F₁ F₂ z₀ (diskOutgoingControl F₀ F₁ F₂ z₀)) (Ici 0) 0) ∧
      (∀ {a b : ℝ} {γ : ℝ → Z} {u : ℝ → ℝ × ℝ},
        (∀ t ∈ Icc a b, γ t ∈ B) → (∀ t ∈ Icc a b, u t ∈ unitDisk2D) →
        (∀ t ∈ Icc a b, HasDerivAt γ (diskExtremalField F₀ F₁ F₂ (γ t) (u t)) t) →
        ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
          γ t₁ ∈ diskSingularLocus F₁ F₂ → γ t₂ ∈ diskSingularLocus F₁ F₂ → t₁ = t₂) ∧
      (∀ z₀ ∈ O, ∀ γ : ℝ → Z,
        ContinuousOn γ (Icc 0 T₀) → γ 0 = z₀ →
        (∀ t ∈ Icc 0 T₀, γ t ∈ B) →
        (∀ t₁ ∈ Icc 0 T₀, ∀ t₂ ∈ Icc 0 T₀,
          γ t₁ ∈ diskSingularLocus F₁ F₂ → γ t₂ ∈ diskSingularLocus F₁ F₂ → t₁ = t₂) →
        (∀ t ∈ Ioo 0 T₀, γ t ∉ diskSingularLocus F₁ F₂ →
          HasDerivAt γ (strongDualCotangentSymplecticForm.hamiltonianVectorField
            (diskMaxHamiltonian F₀ F₁ F₂ p0) (γ t)) t) →
        EqOn γ (fun t ↦ flow t z₀) (Icc 0 T₀)) := by
  dsimp only
  have h2_le : (2 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) + 2 := by simp
  have hF₀_2 : ContDiffOn ℝ 2 F₀ U_E := hF₀.of_le h2_le
  have hF₁_2 : ContDiffOn ℝ 2 F₁ U_E := hF₁.of_le h2_le
  have hF₂_2 : ContDiffOn ℝ 2 F₂ U_E := hF₂.of_le h2_le
  let X : Z4 → Z4 := fun z ↦
    strongDualCotangentSymplecticForm.hamiltonianVectorField
      (diskMaxHamiltonian F₀ F₁ F₂ p0) z
  -- Step 1: Extract full-neighborhood separatrices around `zBar`.
  obtain ⟨Φ_in, Φ_out, U, ε, T, chart_s, chart_u, L_s, L_u, S_s, S_u, Θ_s, τL_s, βL_s, zContact,
    hU_open, hzBar_U, hε_pos, hT_pos, h2T, hΦin_cd, hΦout_cd, hΦ0, hΦ_d, hΦin_ode, hΦout_ode,
    h0_Θs, hzBar_Θs, hΘs_0, hΘs_symm_cd, hΘs_cd, hzC_Θ, hLs_dim, hLu_dim, hLs_ker,
    hcs_cd, hcs_symm_cd, hcu_cd, hcu_symm_cd, hSlice_s, hSlice_u, hcs_sub_Θ, hcs_eq_Θ,
    hSs_iff, hSs_Φ, hSs_sub, hSu_sub, hSs_ne, hSu_ne, hzBar_cl_s, hzBar_cl_u,
    hDisj_s, hDisj_u, _, hSu_after, hSig_mem_Ss⟩ :=
    PaperLib.Optimization.Control.exists_fullNeighborhood_diskSeparatrices (n := n) (p0 := p0)
      hzBar (linearIndependent_pair_of_diskControlNondeg hA1) hU_E hzBar_E hF₀ hF₁ hF₂
  rw [finrank_euclideanSpace_fin] at hLs_dim hLu_dim
  obtain ⟨W_sig, hWsig_open, hzBar_Wsig, δ_sig, hδsig_pos, hWsig⟩ := hSig_mem_Ss
  -- Step 2: Extract hyperbolic strict-monotonicity neighborhood `(O_m, L_m, c_m)` around `zBar`.
  have hF₀_1 : ContDiffAt ℝ 1 F₀ zBar.1 :=
    (hF₀_2.contDiffAt (hU_E.mem_nhds hzBar_E)).of_le one_le_two
  have hF₁_1 : ContDiffAt ℝ 1 F₁ zBar.1 :=
    (hF₁_2.contDiffAt (hU_E.mem_nhds hzBar_E)).of_le one_le_two
  have hF₂_1 : ContDiffAt ℝ 1 F₂ zBar.1 :=
    (hF₂_2.contDiffAt (hU_E.mem_nhds hzBar_E)).of_le one_le_two
  obtain ⟨O_m, L_m, c_m, hOm_open, hzBar_Om, hcm_pos, hLm_zero, hLm_dec, hLm_diff, hLm_mono⟩ :=
    exists_nhds_diskHyperbolicLocus_strictMonotone hzBar hF₀_1 hF₁_1 hF₂_1
  -- Step 3: Compact hyperbolic ball `closedBall zBar R` with uniform velocity bound `M_X`.
  obtain ⟨R, M_X, hR_pos, hMX_pos, hB_V, hB_U, hB_Om, hB_hyp, hB_bd, hX_bd⟩ :=
    diskUnifiedFlow_compact_bound (p0 := p0) hzBar hU_E hzBar_E hF₀_2 hF₁_2 hF₂_2
      hU_open hzBar_U hzBar_Θs hWsig_open hzBar_Wsig hOm_open hzBar_Om
  -- Step 4: Horizon `T₁ > 0`, open neighborhood `O ∋ zBar`, and open regular region `S_0`.
  set T₀ : ℝ := min (min (T / 2) (δ_sig / 2)) (R / (4 * M_X))
  have hT₀_pos : 0 < T₀ := by positivity
  have hT₀_lt_T : T₀ < T :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hT_pos)
  have hT₀_lt_δsig : T₀ < δ_sig :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hδsig_pos)
  have hT₀_lt_ε : T₀ < ε := by linarith
  have hMX_T₀ : M_X * T₀ ≤ R / 4 := by
    calc M_X * T₀ ≤ M_X * (R / (4 * M_X)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hMX_pos.le
      _ = R / 4 := by field_simp [hMX_pos.ne']
  let tBar : Z4 → ℝ := fun z₀ ↦ τL_s (Θ_s.symm z₀)
  have htBar_0 : tBar zBar = 0 := by
    dsimp only [tBar]; rw [← hΘs_0, Θ_s.left_inv h0_Θs, map_zero]
  have htBar_cont : ContinuousAt tBar zBar :=
    τL_s.continuous.continuousAt.comp (hΘs_symm_cd zBar hzBar_Θs).continuousAt
  have hzC_0 : zContact zBar = zBar := by
    have hΦ_at : ContinuousAt Φ_in (zContact zBar, -tBar zBar) :=
      (hΦin_cd.contDiffAt ((hU_open.prod isOpen_Ioo).mem_nhds
        ⟨(hzC_Θ zBar hzBar_Θs).2.1.1, by rw [htBar_0, neg_zero]; simp [hε_pos]⟩)).continuousAt
    have harg : ContinuousAt (fun z ↦ (zContact z, -tBar z)) zBar :=
      (hzC_Θ zBar hzBar_Θs).1.continuousAt.prodMk htBar_cont.neg
    have hlim1 :
        Tendsto (fun z ↦ Φ_in (zContact z, -tBar z)) (𝓝[S_s] zBar) (𝓝 (zContact zBar)) := by
      have h : Tendsto (fun z ↦ Φ_in (zContact z, -tBar z)) (𝓝[S_s] zBar)
          (𝓝 (Φ_in (zContact zBar, -tBar zBar))) :=
        hΦ_at.tendsto.comp harg.continuousWithinAt
      rwa [htBar_0, neg_zero, (hΦ0 _ (hzC_Θ zBar hzBar_Θs).2.1.1).1] at h
    have hlim2 : Tendsto (fun z ↦ Φ_in (zContact z, -tBar z)) (𝓝[S_s] zBar) (𝓝 zBar) := by
      have hev : ∀ᶠ z in 𝓝[S_s] zBar, z ∈ Θ_s.target ∧ z ∈ S_s :=
        (show ∀ᶠ z in 𝓝[S_s] zBar, z ∈ Θ_s.target from
          nhdsWithin_le_nhds (Θ_s.open_target.mem_nhds hzBar_Θs)).and self_mem_nhdsWithin
      exact (continuous_id.continuousWithinAt.tendsto).congr'
        (hev.mono fun z hz ↦ (hSs_Φ z hz.1 hz.2).symm)
    have hne : (𝓝[S_s] zBar).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hzBar_cl_s
    exact tendsto_nhds_unique hlim1 hlim2
  have hΦin_ball : ∀ᶠ p : Z4 × ℝ in 𝓝 (zBar, (0 : ℝ)), Φ_in p ∈ ball zBar R :=
    (hΦin_cd.contDiffAt ((hU_open.prod isOpen_Ioo).mem_nhds
      ⟨hzBar_U, by simp [hε_pos]⟩)).continuousAt.eventually
      (by change ball zBar R ∈ 𝓝 (Φ_in (zBar, 0)); rw [(hΦ0 zBar hzBar_U).1]
          exact isOpen_ball.mem_nhds (Metric.mem_ball_self hR_pos))
  have hΦout_ball : ∀ᶠ p : Z4 × ℝ in 𝓝 (zBar, (0 : ℝ)), Φ_out p ∈ ball zBar R :=
    (hΦout_cd.contDiffAt ((hU_open.prod isOpen_Ioo).mem_nhds
      ⟨hzBar_U, by simp [hε_pos]⟩)).continuousAt.eventually
      (by change ball zBar R ∈ 𝓝 (Φ_out (zBar, 0)); rw [(hΦ0 zBar hzBar_U).2]
          exact isOpen_ball.mem_nhds (Metric.mem_ball_self hR_pos))
  have hΦ_prod := hΦin_ball.and hΦout_ball
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hΦ_prod
  obtain ⟨pUφ, hpUφ, pTφ, hpTφ, hUTφ⟩ := hΦ_prod
  obtain ⟨rΦ, hrΦ_pos, hrΦ⟩ := Metric.mem_nhds_iff.mp hpUφ
  obtain ⟨δΦ, hδΦ_pos, hδΦ⟩ := Metric.mem_nhds_iff.mp hpTφ
  set T₁ : ℝ := min T₀ (δΦ / 2)
  have hT₁_pos : 0 < T₁ := lt_min hT₀_pos (half_pos hδΦ_pos)
  have hT₁_le_T₀ : T₁ ≤ T₀ := min_le_left _ _
  have hT₁_lt_δΦ : T₁ < δΦ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδΦ_pos)
  have hT₁_lt_T : T₁ < T := hT₁_le_T₀.trans_lt hT₀_lt_T
  have hT₁_lt_δsig : T₁ < δ_sig := hT₁_le_T₀.trans_lt hT₀_lt_δsig
  have hT₁_lt_ε : T₁ < ε := hT₁_le_T₀.trans_lt hT₀_lt_ε
  have hMX_T₁ : M_X * T₁ ≤ R / 4 := (mul_le_mul_of_nonneg_left hT₁_le_T₀ hMX_pos.le).trans hMX_T₀
  have hzC_near : ∀ᶠ z in 𝓝 zBar, zContact z ∈ ball zBar rΦ :=
    (hzC_Θ zBar hzBar_Θs).1.continuousAt.eventually
      (by rw [hzC_0]; exact isOpen_ball.mem_nhds (Metric.mem_ball_self hrΦ_pos))
  have htBar_near : ∀ᶠ z in 𝓝 zBar, |tBar z| < T₁ / 2 := htBar_cont.abs.eventually
    (by change Iio (T₁ / 2) ∈ 𝓝 |tBar zBar|; rw [htBar_0, abs_zero]
        exact Iio_mem_nhds (half_pos hT₁_pos))
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp
    ((show ∀ᶠ z in 𝓝 zBar, z ∈ ball zBar (min (R / 4) rΦ) from
      ball_mem_nhds zBar (lt_min (by positivity) hrΦ_pos)).and (hzC_near.and htBar_near))
  let O : Set Z4 := ball zBar r₀
  let B : Set Z4 := ball zBar R
  have hO_open : IsOpen O := isOpen_ball
  have hzBar_O : zBar ∈ O := Metric.mem_ball_self hr₀_pos
  have hB_open : IsOpen B := isOpen_ball
  have hO_sub_R4 : ∀ z ∈ O, dist z zBar < R / 4 := fun z hz ↦
    lt_of_lt_of_le (Metric.mem_ball.mp (hr₀ hz).1) (min_le_left _ _)
  have hO_sub_rΦ : ∀ z ∈ O, z ∈ ball zBar rΦ := fun z hz ↦
    Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp (hr₀ hz).1) (min_le_right _ _))
  have hO_sub_B : O ⊆ B := fun z hz ↦ by
    change dist z zBar < R; linarith [hO_sub_R4 z hz, hR_pos]
  have hO_sub_Θ : O ⊆ Θ_s.target := fun z hz ↦ (hB_V _ (ball_subset_closedBall (hO_sub_B hz))).1
  have hO_zC : ∀ z ∈ O, zContact z ∈ ball zBar rΦ := fun z hz ↦ (hr₀ hz).2.1
  have hO_tBar : ∀ z ∈ O, |tBar z| < T₁ / 2 := fun z hz ↦ (hr₀ hz).2.2
  let S_0 : Set Z4 := O \ (S_s ∪ diskSingularLocus F₁ F₂)
  have hS0_open : IsOpen S_0 := by
    have hcl_sub : closure S_s ∩ O ⊆ S_s ∪ diskSingularLocus F₁ F₂ := by
      intro z ⟨hz_cl, hz_O⟩
      have hz_Θ := hO_sub_Θ hz_O
      have hβ_cont := βL_s.continuous.continuousAt.comp (hΘs_symm_cd z hz_Θ).continuousAt
      have ht_cont := τL_s.continuous.continuousAt.comp (hΘs_symm_cd z hz_Θ).continuousAt
      have hne : (𝓝[S_s] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
      have hev : ∀ᶠ w in 𝓝[S_s] z, w ∈ Θ_s.target ∧ w ∈ S_s :=
        (show ∀ᶠ w in 𝓝[S_s] z, w ∈ Θ_s.target from
          nhdsWithin_le_nhds (Θ_s.open_target.mem_nhds hz_Θ)).and self_mem_nhdsWithin
      have hβ0 : βL_s (Θ_s.symm z) = 0 := tendsto_nhds_unique hβ_cont.continuousWithinAt
        (tendsto_const_nhds.congr' (hev.mono fun w hw ↦ ((hSs_iff w hw.1).mp hw.2).1.symm))
      have ht_nn : 0 ≤ tBar z := ge_of_tendsto ht_cont.continuousWithinAt
        (hev.mono fun w hw ↦ ((hSs_iff w hw.1).mp hw.2).2.le)
      rcases eq_or_lt_of_le ht_nn with ht0 | htpos
      · right
        have hΦ_at : ContinuousAt Φ_in (zContact z, -tBar z) :=
          (hΦin_cd.contDiffAt ((hU_open.prod isOpen_Ioo).mem_nhds
            ⟨(hzC_Θ z hz_Θ).2.1.1, by rw [← ht0, neg_zero]; simp [hε_pos]⟩)).continuousAt
        have harg : ContinuousAt (fun w ↦ (zContact w, -tBar w)) z :=
          (hzC_Θ z hz_Θ).1.continuousAt.prodMk ht_cont.neg
        have hlim1 :
            Tendsto (fun w ↦ Φ_in (zContact w, -tBar w)) (𝓝[S_s] z) (𝓝 (zContact z)) := by
          have h : Tendsto (fun w ↦ Φ_in (zContact w, -tBar w)) (𝓝[S_s] z)
              (𝓝 (Φ_in (zContact z, -tBar z))) :=
            hΦ_at.tendsto.comp harg.continuousWithinAt
          rwa [← ht0, neg_zero, (hΦ0 _ (hzC_Θ z hz_Θ).2.1.1).1] at h
        have hlim2 : Tendsto (fun w ↦ Φ_in (zContact w, -tBar w)) (𝓝[S_s] z) (𝓝 z) :=
          (continuous_id.continuousWithinAt.tendsto).congr'
            (hev.mono fun w hw ↦ (hSs_Φ w hw.1 hw.2).symm)
        exact (tendsto_nhds_unique hlim2 hlim1) ▸ (hzC_Θ z hz_Θ).2.1.2.1
      · left; exact (hSs_iff z hz_Θ).mpr ⟨hβ0, htpos⟩
    have hSig_open : IsOpen (O \ diskSingularLocus F₁ F₂) := by
      have hcont12 : ContinuousOn
          (fun z : Z4 ↦ (linearHamiltonian F₁ z, linearHamiltonian F₂ z)) O := fun z hz ↦
        ((contDiffAt_linearHamiltonian
            (hF₁_2.contDiffAt (hU_E.mem_nhds
              (hB_U z (ball_subset_closedBall (hO_sub_B hz)))))).continuousAt.prodMk
          (contDiffAt_linearHamiltonian
            (hF₂_2.contDiffAt (hU_E.mem_nhds
              (hB_U z (ball_subset_closedBall (hO_sub_B hz)))))).continuousAt).continuousWithinAt
      have heq : O \ diskSingularLocus F₁ F₂ = O ∩
          (fun z : Z4 ↦ (linearHamiltonian F₁ z, linearHamiltonian F₂ z)) ⁻¹'
            {p : ℝ × ℝ | p ≠ (0, 0)} := by ext z; simp [mem_diskSingularLocus_iff, Prod.ext_iff]
      rw [heq]; exact hcont12.isOpen_inter_preimage hO_open isClosed_singleton.isOpen_compl
    have hS0_eq : S_0 = (O \ diskSingularLocus F₁ F₂) \ closure S_s := by
      ext z; constructor
      · rintro ⟨hzO, hzNot⟩
        exact ⟨⟨hzO, fun h ↦ hzNot (Or.inr h)⟩, fun hcl ↦ hzNot (hcl_sub ⟨hcl, hzO⟩)⟩
      · rintro ⟨⟨hzO, hzNotSig⟩, hzNotCl⟩
        exact ⟨hzO, fun h ↦ h.elim (fun hs ↦ hzNotCl (subset_closure hs)) hzNotSig⟩
    rw [hS0_eq]; exact hSig_open.sdiff isClosed_closure
  -- Step 5: Uniqueness on `[0, T₁] × B` with at-most-one-switch.
  have huniq_B : ∀ {γ₁ γ₂ : ℝ → Z4},
      ContinuousOn γ₁ (Icc 0 T₁) → ContinuousOn γ₂ (Icc 0 T₁) → γ₁ 0 = γ₂ 0 →
      (∀ t ∈ Icc 0 T₁, γ₁ t ∈ B) →
      (∀ t₁ ∈ Icc 0 T₁, ∀ t₂ ∈ Icc 0 T₁,
        γ₁ t₁ ∈ diskSingularLocus F₁ F₂ → γ₁ t₂ ∈ diskSingularLocus F₁ F₂ → t₁ = t₂) →
      (∀ t₁ ∈ Icc 0 T₁, ∀ t₂ ∈ Icc 0 T₁,
        γ₂ t₁ ∈ diskSingularLocus F₁ F₂ → γ₂ t₂ ∈ diskSingularLocus F₁ F₂ → t₁ = t₂) →
      (∀ t ∈ Ioo 0 T₁, γ₁ t ∉ diskSingularLocus F₁ F₂ → HasDerivAt γ₁ (X (γ₁ t)) t) →
      (∀ t ∈ Ioo 0 T₁, γ₂ t ∉ diskSingularLocus F₁ F₂ → HasDerivAt γ₂ (X (γ₂ t)) t) →
      EqOn γ₁ γ₂ (Icc 0 T₁) :=
    fun hc₁ hc₂ h0 hB₁ h1sw₁ h1sw₂ hode₁ hode₂ ↦
      eqOn_of_atMostOneSwitch_diskMaxHamiltonian hU_E hF₀_2 hF₁_2 hF₂_2 hT₁_pos
        (fun z hz ↦ hB_U z (ball_subset_closedBall hz))
        (fun z hz hsig ↦ hB_hyp z (ball_subset_closedBall hz) hsig)
        hc₁ hc₂ h0 hB₁ h1sw₁ h1sw₂ hode₁ hode₂
  -- Step 6: Existence of off-singular trajectories on `[0, T₁]` for every `z₀ ∈ S_0`.
  have hS0_exist := diskUnifiedFlow_S0_exist hU_E hF₀ hF₁ hF₂ hF₀_2 hF₁_2 hF₂_2
    hMX_pos hT₁_pos hε_pos hR_pos hMX_T₁ hT₁_lt_ε hT₁_lt_δsig hO_sub_R4
    (fun z hz ↦ ⟨(hB_V z hz).2.1, (hB_V z hz).2.2⟩)
    hB_U hB_hyp hB_bd hΦin_cd (fun z₀ hz₀ ↦ (hΦ0 z₀ hz₀).1) hΦin_ode
    (fun z hz r hr ↦ (hWsig z hz r hr).1) rfl
  -- Step 7: Define the unified flow `flow : ℝ → Z4 → Z4` on all of `[0, T₁] × O`.
  classical
  obtain ⟨flow, hflow_def⟩ : ∃ flow : ℝ → Z4 → Z4, ∀ t z₀, flow t z₀ =
      if h0 : z₀ ∈ S_0 then (hS0_exist z₀ h0).choose t
      else if z₀ ∈ S_s then
        if t ≤ tBar z₀ then Φ_in (zContact z₀, t - tBar z₀) else Φ_out (zContact z₀, t - tBar z₀)
      else Φ_out (z₀, t) := ⟨_, fun _ _ ↦ rfl⟩
  have hflow_S0 : ∀ z₀ ∈ S_0, ContinuousOn (fun t ↦ flow t z₀) (Icc 0 T₁) ∧ flow 0 z₀ = z₀ ∧
      ∀ t ∈ Icc 0 T₁, flow t z₀ ∈ B ∧ flow t z₀ ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt (fun r ↦ flow r z₀) (X (flow t z₀)) t := by
    intro z₀ hz₀
    have hEq : ∀ t, flow t z₀ = (hS0_exist z₀ hz₀).choose t := fun t ↦ by
      rw [hflow_def]; simp only [hz₀, ↓reduceDIte]
    have hspec := (hS0_exist z₀ hz₀).choose_spec
    exact ⟨(funext hEq) ▸ hspec.1, (hEq 0).trans hspec.2.1, fun t ht ↦ by
      have hp := hspec.2.2 t ht; rwa [hEq t, funext hEq]⟩
  have hflow_Ss : ∀ z₀ ∈ S_s ∩ O,
      0 < tBar z₀ ∧ tBar z₀ < T₁ ∧
      flow 0 z₀ = z₀ ∧ flow (tBar z₀) z₀ = zContact z₀ ∧
      ContinuousOn (fun t ↦ flow t z₀) (Icc 0 T₁) ∧
      (∀ t ∈ Icc 0 T₁, flow t z₀ ∈ B) ∧
      (∀ t ∈ Icc 0 T₁, t ≠ tBar z₀ →
        flow t z₀ ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt (fun r ↦ flow r z₀) (X (flow t z₀)) t) ∧
      HasDerivWithinAt (fun r ↦ flow r z₀)
        (diskExtremalField F₀ F₁ F₂ (zContact z₀)
          (diskIncomingControl F₀ F₁ F₂ (zContact z₀))) (Iic (tBar z₀)) (tBar z₀) ∧
      HasDerivWithinAt (fun r ↦ flow r z₀)
        (diskExtremalField F₀ F₁ F₂ (zContact z₀)
          (diskOutgoingControl F₀ F₁ F₂ (zContact z₀))) (Ici (tBar z₀)) (tBar z₀) ∧
      (∃ δ > 0, ∀ t ∈ Ioo (tBar z₀) (tBar z₀ + δ), flow t z₀ ∈ S_u) :=
    diskUnifiedFlow_Ss_props (flow := flow) (p0 := p0) hT₁_lt_ε hT₁_lt_δΦ hO_sub_Θ hO_tBar hSs_iff
      (fun z hz ↦ ⟨(hzC_Θ z hz).2.1.1, (hzC_Θ z hz).2.1.2.1⟩)
      hΦ0 hΦ_d hSs_Φ hΦin_ode hΦout_ode hSu_after
      (fun z₀ hzO dt hdt ↦ hUTφ (hrΦ (hO_zC z₀ hzO)) (hδΦ hdt))
      rfl (fun t z₀ hzSs hnot0 ↦ by
        have hnot0' : z₀ ∉ S_0 := hnot0
        change flow t z₀ = _
        rw [hflow_def]; simp only [hnot0', ↓reduceDIte, hzSs, ↓reduceIte]; rfl)
  have hflow_Sig : ∀ z₀ ∈ diskSingularLocus F₁ F₂ ∩ O,
      z₀ ∈ diskHyperbolicLocus F₀ F₁ F₂ ∧ flow 0 z₀ = z₀ ∧
      ContinuousOn (fun t ↦ flow t z₀) (Icc 0 T₁) ∧
      (∀ t ∈ Icc 0 T₁, flow t z₀ ∈ B) ∧
      (∀ t ∈ Ioc 0 T₁, flow t z₀ ∉ diskSingularLocus F₁ F₂ ∧
        HasDerivAt (fun r ↦ flow r z₀) (X (flow t z₀)) t) ∧
      HasDerivWithinAt (fun r ↦ flow r z₀)
        (diskExtremalField F₀ F₁ F₂ z₀ (diskOutgoingControl F₀ F₁ F₂ z₀)) (Ici 0) 0 := by
    intro z₀ ⟨hzSig, hzO⟩
    have hzNot0 : z₀ ∉ S_0 := fun h ↦ h.2 (Or.inr hzSig)
    have hzNotS : z₀ ∉ S_s := fun h ↦ Set.disjoint_left.mp hDisj_s h hzSig
    have hflow_pt : ∀ t, flow t z₀ = Φ_out (z₀, t) := fun t ↦ by
      rw [hflow_def]; simp only [hzNot0, ↓reduceDIte, hzNotS, ↓reduceIte]
    have hflow_eq : (fun t ↦ flow t z₀) = fun t ↦ Φ_out (z₀, t) := funext hflow_pt
    have hzU : z₀ ∈ U := (hB_V z₀ (ball_subset_closedBall (hO_sub_B hzO))).2.1
    refine ⟨hB_hyp z₀ (ball_subset_closedBall (hO_sub_B hzO)) hzSig,
      (hflow_pt 0).trans (hΦ0 z₀ hzU).2, ?_, ?_, ?_, ?_⟩
    · exact hflow_eq ▸ hΦout_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht ↦ ⟨hzU, by linarith [ht.1, hε_pos], ht.2.trans_lt hT₁_lt_ε⟩)
    · intro t ht; rw [hflow_pt t]
      exact (hUTφ (hrΦ (hO_sub_rΦ z₀ hzO)) (hδΦ (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact ht.2.trans_lt hT₁_lt_δΦ))).2
    · intro t ht; rw [hflow_pt t, hflow_eq]
      exact hΦout_ode z₀ ⟨hzU, hzSig⟩ t ⟨by linarith [ht.1, hε_pos], ht.2.trans_lt hT₁_lt_ε⟩ ht.1
    · rw [hflow_eq]; exact (hΦ_d z₀ hzU).2.hasDerivWithinAt
  -- Step 8: Uniform Lipschitz bound, Arzelà–Ascoli joint continuity, and smoothness on strata.
  have hflow_lip := diskUnifiedFlow_lip_and_monotone hU_E hF₀_2 hF₁_2 hF₂_2 hT₁_pos hMX_pos hMX_T₁
    hO_sub_R4 hO_sub_Θ hB_U hB_Om hX_bd hLm_diff hLm_mono (fun z hz ↦ (hzC_Θ z hz).2.1.2.1)
    hflow_S0 (fun z₀ hz ↦ ⟨(hflow_Ss z₀ hz).2.2.1, (hflow_Ss z₀ hz).2.2.2.1,
      (hflow_Ss z₀ hz).2.2.2.2.1, (hflow_Ss z₀ hz).2.2.2.2.2.1, (hflow_Ss z₀ hz).2.2.2.2.2.2.1⟩)
    (fun z₀ hz ↦ ⟨(hflow_Sig z₀ hz).2.1, (hflow_Sig z₀ hz).2.2.1,
      (hflow_Sig z₀ hz).2.2.2.1, (hflow_Sig z₀ hz).2.2.2.2.1⟩) rfl
  have hflow_contOn := continuousOn_diskUnifiedFlow_of_equicontinuous hU_E hF₀_2 hF₁_2 hF₂_2
    hT₁_pos hR_pos hcm_pos hB_U hB_Om hB_hyp hLm_zero hLm_diff hflow_lip
  have hflow_S0_cdOn : ContDiffOn ℝ (n + 1 : ℕ∞ω)
      (fun p : ℝ × Z4 ↦ flow p.1 p.2) (Icc 0 T₁ ×ˢ S_0) :=
    contDiffOn_offSingular_flow (n := n) (p0 := p0) hU_E hF₀ hF₁ hF₂ hT₁_pos hS0_open
      (fun z₀ hz₀ ↦ (hflow_S0 z₀ hz₀).2.1)
      (fun z₀ hz₀ t ht ↦ ⟨hB_U _ (ball_subset_closedBall ((hflow_S0 z₀ hz₀).2.2 t ht).1),
        ((hflow_S0 z₀ hz₀).2.2 t ht).2.1, ((hflow_S0 z₀ hz₀).2.2 t ht).2.2⟩)
  obtain ⟨hflow_Ss_cdOn, hflow_Ss_chart_cdAt⟩ :=
    diskUnifiedFlow_Ss_contDiff_of_piecewise (n := n) (T₁ := T₁) (tBar := tBar) (flow := flow)
      hU_open hO_open hΦin_cd hΦout_cd hcs_symm_cd hSlice_s hSs_sub
      (fun z₀ hz ↦ τL_s.contDiff.contDiffAt.comp z₀ (hΘs_symm_cd z₀ (hO_sub_Θ hz.2)))
      (fun z₀ hz ↦ (hzC_Θ z₀ (hO_sub_Θ hz.2)).1)
      (fun z₀ hz t ht ↦ ⟨(hzC_Θ z₀ (hO_sub_Θ hz.2)).2.1.1,
        by linarith [ht.1, (hflow_Ss z₀ hz).2.1, hT₁_lt_ε],
        by linarith [ht.2, (hflow_Ss z₀ hz).1, hT₁_lt_ε]⟩)
      (fun t z₀ hzSs ↦ by
        have hnot0 : z₀ ∉ S_0 := fun h ↦ h.2 (Or.inl hzSs)
        rw [hflow_def]; simp only [hnot0, ↓reduceDIte, hzSs, ↓reduceIte])
  -- Step 9: Assemble all conclusion clauses!
  refine ⟨O, B, chart_s, chart_u, L_s, L_u, S_s, S_u, S_0, T₁, tBar, zContact, flow,
    hO_open, hzBar_O, hB_open, hO_sub_B, hT₁_pos, rfl, hS0_open,
    fun z hzO ↦ by
      by_cases hSs : z ∈ S_s
      · exact Or.inl (Or.inr ⟨hSs, hzO⟩)
      · by_cases hSig : z ∈ diskSingularLocus F₁ F₂
        · exact Or.inr ⟨hSig, hzO⟩
        · exact Or.inl (Or.inl ⟨hzO, fun h ↦ h.elim hSs hSig⟩),
    hLs_dim, hLu_dim, hcs_cd, hcs_symm_cd, hcu_cd, hcu_symm_cd,
    hSlice_s, hSlice_u, hSs_sub, hSu_sub, hSs_ne, hSu_ne, ?_, hzBar_cl_u, hDisj_s, hDisj_u,
    fun z₀ hz ↦ ⟨τL_s.contDiff.contDiffAt.comp z₀ (hΘs_symm_cd z₀ (hO_sub_Θ hz.2)),
      (hflow_Ss z₀ hz).1, (hflow_Ss z₀ hz).2.1⟩,
    fun z₀ hz ↦ ⟨(hzC_Θ z₀ (hO_sub_Θ hz.2)).1, (hzC_Θ z₀ (hO_sub_Θ hz.2)).2.1.2⟩,
    hflow_contOn,
    fun z₀ hzO ↦ ⟨(hflow_lip z₀ hzO).2.1, fun t ht ↦ by
      have h := Metric.mem_closedBall.mp ((hflow_lip z₀ hzO).2.2.2.1 t ht)
      rw [Metric.mem_ball]; linarith [hR_pos]⟩,
    fun t ht z₀ hz₀ ↦ hflow_S0_cdOn.contDiffAt
      (Filter.mem_of_superset ((isOpen_Ioo.prod hS0_open).mem_nhds ⟨ht, hz₀⟩)
        (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)),
    hflow_S0_cdOn, hflow_Ss_cdOn, hflow_Ss_chart_cdAt,
    fun z₀ hz₀ t ht ↦ ⟨((hflow_S0 z₀ hz₀).2.2 t ht).2.1, ((hflow_S0 z₀ hz₀).2.2 t ht).2.2⟩,
    fun z₀ hz ↦ ⟨(hflow_Ss z₀ hz).2.2.2.1, (hflow_Ss z₀ hz).2.2.2.2.2.2.1,
      (hflow_Ss z₀ hz).2.2.2.2.2.2.2.1, (hflow_Ss z₀ hz).2.2.2.2.2.2.2.2.1,
      (hflow_Ss z₀ hz).2.2.2.2.2.2.2.2.2⟩,
    fun z₀ hz ↦ ⟨(hflow_Sig z₀ hz).1, (hflow_Sig z₀ hz).2.2.2.2.1, (hflow_Sig z₀ hz).2.2.2.2.2⟩,
    ?_, ?_⟩
  · rw [Metric.mem_closure_iff]; intro δ hδ
    obtain ⟨w, hwSs, hwdist⟩ :=
      Metric.mem_closure_iff.mp hzBar_cl_s (min δ r₀) (lt_min hδ hr₀_pos)
    exact ⟨w, ⟨hwSs, Metric.mem_ball.mpr (by
      rw [dist_comm]; exact lt_of_lt_of_le hwdist (min_le_right _ _))⟩,
      lt_of_lt_of_le hwdist (min_le_left _ _)⟩
  · intro a b γ u hγB hu hγd
    exact eq_of_Lm_mono hcm_pos hLm_zero fun t₁ ht₁ t₂ ht₂ hle ↦
      hLm_mono hle
        (fun t ht ↦ hB_Om _ (ball_subset_closedBall (hγB t ⟨ht₁.1.trans ht.1, ht.2.trans ht₂.2⟩)))
        (fun t ht ↦ hu t ⟨ht₁.1.trans ht.1, ht.2.trans ht₂.2⟩)
        (fun t ht ↦ hγd t ⟨ht₁.1.trans ht.1, ht.2.trans ht₂.2⟩)
  · intro z₀ hzO γ hc h0 hB h1sw hode
    exact huniq_B hc (hflow_lip z₀ hzO).1 (h0.trans (hflow_lip z₀ hzO).2.1.symm)
      hB h1sw (eq_of_Lm_mono hcm_pos hLm_zero (hflow_lip z₀ hzO).2.2.2.2.2)
      hode (hflow_lip z₀ hzO).2.2.2.2.1
end UnifiedFlow
end Dynamics
end
