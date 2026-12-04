/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.StefanProblem.Defs

import PaperLib.Analysis.PDE.StefanProblem.OnePhaseLayer
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import PaperLib.Analysis.PDE.OnePhaseStefan.HeatKernelBounds
import PaperLib.Analysis.PDE.OnePhaseStefan.InitialPotential
import PaperLib.Analysis.PDE.OnePhaseStefan.SingleLayerPotential
import PaperLib.Analysis.PDE.OnePhaseStefan.VolterraContraction
import PaperLib.Analysis.PDE.OnePhaseStefan.LayerRepresentation
import PaperLib.Analysis.PDE.OnePhaseStefan.VolterraExistence
import PaperLib.Analysis.PDE.StefanProblem.MaximumPrinciple
import PaperLib.Analysis.PDE.StefanProblem.SmoothFluxRegularity
import PaperLib.Analysis.PDE.StefanProblem.VolterraForcingRegularity
import PaperLib.Analysis.PDE.StefanProblem.VolterraRegularity

/-!
# Global Classical Existence and Uniqueness for the One-Phase Stefan Problem

This module bridges the normalized Volterra layer-potential existence theory, the Green's identity
layer representation (`OnePhaseLayer`), the coupled Volterra `C^1` regularity theory
(`VolterraForcingRegularity`, `VolterraRegularity`), and the up-to-the-boundary smooth-flux
regularity module (`SmoothFluxRegularity`) to prove global classical existence and physical-domain
uniqueness for the 1D one-phase Stefan problem under arbitrary material parameters and bounded
piecewise-continuous nonnegative boundary heat fluxes.

## Main results

- `PaperLib.StefanProblem.onePhase_wellPosedness_proof`: global classical existence and
  physical-domain uniqueness for `StefanProblem.IsOnePhaseClassicalSol` under arbitrary one-phase
  material parameters `M`, `0 < s₀`, `T₀ ∈ C¹([0, s₀])` with `T_m ≤ T₀` and `T₀(s₀) = T_m`, and
  bounded piecewise-continuous nonnegative boundary heat flux `q_c` with jump set `J`.

## References

- J. R. Cannon, *The One-Dimensional Heat Equation*, Encyclopedia of Mathematics and its
  Applications, Vol. 23, Addison-Wesley, 1984, Ch. 17, Theorems 17.3.1–17.3.2.
- A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall, 1964, Ch. 8.
-/

public section

namespace PaperLib.StefanProblem

open Filter MeasureTheory Set Topology
open PaperLib.PDE
open _root_.StefanProblem

/-! ### 1. Piecewise Flux Bridge and Smooth-Flux Regularity Upgrade -/

private theorem flux_to_piecewiseContinuous {q : ℝ → ℝ} {J : Set ℝ}
    (hq : IsBoundedPiecewiseContinuousFlux q J) :
    PDE.IsPiecewiseContinuousOnIci q := by
  intro b hb
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · refine ⟨∅, fun t ht _ ↦ ?_, fun _ ht ↦ (not_lt_of_ge ht.1 ht.2).elim,
      fun _ ht ↦ (not_lt_of_ge ht.2 ht.1).elim⟩
    rw [le_antisymm ht.2 ht.1]
    exact hq.continuousWithinAt_zero
  · classical
    refine ⟨(hq.jump_locally_finite b hb_pos).toFinset, ?_, ?_, ?_⟩
    · intro t ht htD
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · exact hq.continuousWithinAt_zero
      · have htJ : t ∉ J := fun hJ ↦
          htD ((hq.jump_locally_finite b hb_pos).mem_toFinset.mpr ⟨hJ, ht_pos, ht.2⟩)
        exact hq.continuousWithinAt_compl t ⟨ht.1, htJ⟩
    · intro t ht
      by_cases htJ : t ∈ J
      · exact hq.exists_right_limit t htJ
      · exact ⟨q t, (hq.continuousWithinAt_compl t ⟨ht.1, htJ⟩).tendsto.mono_left
          (nhdsWithin_mono t fun r hr ↦ ht.1.trans (le_of_lt hr))⟩
    · intro t ht
      by_cases htJ : t ∈ J
      · exact hq.exists_left_limit t htJ
      · exact ⟨q t, (hq.continuousAt_compl ⟨ht.1, htJ⟩).tendsto.mono_left nhdsWithin_le_nhds⟩

private lemma normalized_smooth_flux_regularity
    {s₀ : ℝ} {u₀ q : ℝ → ℝ} {J : Set ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hu₀_c1 : ContDiffOn ℝ 1 u₀ (Icc 0 s₀)) (hu₀_s₀ : u₀ s₀ = 0)
    (hq_flux : IsBoundedPiecewiseContinuousFlux q J)
    (hsol : PDE.IsOnePhaseStefanSolution 1 1 1 0 s₀ u₀ q u s)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hsub : Ioo a b ⊆ Ioi 0 \ J)
    (hq_c1 : ContDiffOn ℝ 1 q (Ioo a b)) :
    ∃ Txx Tt : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry Txx) {p : ℝ × ℝ | p.2 ∈ Ioo a b ∧ p.1 ∈ Icc 0 (s p.2)} ∧
      ContinuousOn (Function.uncurry Tt) {p : ℝ × ℝ | p.2 ∈ Ioo a b ∧ p.1 ∈ Icc 0 (s p.2)} ∧
      (∀ t ∈ Ioo a b, ∀ x ∈ Icc 0 (s t),
        HasDerivWithinAt (derivWithin (fun y ↦ u y t) (Icc 0 (s t))) (Txx x t) (Icc 0 (s t)) x) ∧
      (∀ t ∈ Ioo a b, ∀ x ∈ Ico 0 (s t), HasDerivAt (fun τ ↦ u x τ) (Tt x t) t) ∧
      (∀ t ∈ Ioo a b, ∀ x ∈ Icc 0 (s t), Tt x t = 1 * Txx x t) := by
  set T : ℝ := b + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have hbT : b < T := by dsimp [T]; linarith
  obtain ⟨v, hp, hu_eq⟩ :=
    isOnePhaseStefanSolution_layer_volterra_pair hT hs₀ hu₀_c1 hu₀_s₀ hq_flux hsol
  obtain ⟨Mv, hMv_nn, hv_bdd, hs_lip⟩ := hp.exists_lipschitz_bounds hT.le
  obtain ⟨Mq, _, hMq⟩ := hq_flux.exists_bound
  have hq_meas : AEStronglyMeasurable q (volume.restrict (Ioc 0 T)) :=
    aestronglyMeasurable_of_isPiecewiseContinuousOnIci (flux_to_piecewiseContinuous hq_flux) hT.le
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Ioc 0 T)) :=
    (hp.1.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self
  have hs_cont : ContinuousOn s (Icc 0 T) := hp.continuousOn_s hT.le
  obtain ⟨τm, hτm, hs_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT.le⟩ hs_cont
  set δ : ℝ := s τm
  have hδ : 0 < δ := hsol.s_pos hτm.1
  have hs_lo : ∀ τ ∈ Icc 0 T, δ ≤ s τ := fun τ hτ ↦ hs_min hτ
  have hs_deriv_ioo : ∀ τ ∈ Ioo 0 T, HasDerivAt s (-v τ) τ := fun τ hτ ↦
    (hp.hasDerivWithinAt_s hT.le ⟨hτ.1.le, hτ.2.le⟩).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
  have hv_c1_loc : ∀ t₀ ∈ Ioo a b,
      HasDerivAt v (deriv v t₀) t₀ ∧ ContinuousAt (deriv v) t₀ := by
    intro t₀ ht₀
    set a₀ : ℝ := (a + t₀) / 2
    set b₀ : ℝ := (t₀ + b) / 2
    have ha₀ : 0 < a₀ := by dsimp [a₀]; linarith [ht₀.1]
    have hab₀ : a₀ < b₀ := by dsimp [a₀, b₀]; linarith [ht₀.1, ht₀.2]
    have hb₀T : b₀ ≤ T := by dsimp [b₀, T]; linarith [ht₀.2]
    have ht₀_mem : t₀ ∈ Ioo a₀ b₀ :=
      ⟨by dsimp [a₀]; linarith [ht₀.1], by dsimp [b₀]; linarith [ht₀.2]⟩
    have hsub_0T : Icc a₀ b₀ ⊆ Icc 0 T := fun r hr ↦ ⟨by linarith [hr.1], hr.2.trans hb₀T⟩
    obtain ⟨f₁', hf₁'_cont, hf₁_deriv⟩ := phase_volterra_forcing_c1
      (α := 1) (s' := fun τ ↦ -v τ) ha₀ hab₀ hb₀T one_pos hs₀ hδ hu₀_c1.continuousOn hu₀_s₀
      hq_meas (fun τ hτ ↦ hMq τ hτ.1) hv_meas hv_bdd hs_lip hs_lo
      (hp.1.mono hsub_0T).neg (fun t ht ↦ hs_deriv_ioo t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    let f₁ : ℝ → ℝ := fun r ↦
      2 * initPotentialX s₀ u₀ (s r) (1 * r) +
      4 * (∫ τ in (0 : ℝ)..r, causalHeatKernelX (s r) (1 * (r - τ)) * (1 * q τ)) +
      2 * (∫ τ in (0 : ℝ)..r, causalHeatKernelX (s r + s τ) (1 * (r - τ)) * (1 * v τ))
    have hneg_s_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, |(-s t₁) - (-s t₂)| ≤ Mv * |t₁ - t₂| :=
      fun t₁ h₁ t₂ h₂ ↦ by
        rw [show -s t₁ - -s t₂ = -(s t₁ - s t₂) by ring, abs_neg]; exact hs_lip t₁ h₁ t₂ h₂
    have hvolt₁ : ∀ t ∈ Icc a₀ b₀,
        v t = f₁ t + 2 * ∫ τ in (0 : ℝ)..t,
          causalHeatKernelX (1 * (s t - s τ)) (1 * (t - τ)) * (1 * v τ) := by
      intro t ht
      have ht_ioc : t ∈ Ioc 0 T := ⟨by linarith [ht.1], ht.2.trans hb₀T⟩
      have ht_icc : t ∈ Icc 0 T := ⟨ht_ioc.1.le, ht_ioc.2⟩
      have hv_eq := hp.2.2.2 t ht_ioc
      rw [stefanLayerTempX_def] at hv_eq
      have hcp0 := curvePotentialX_eq_integral_t (γ := fun _ ↦ 0) (L := 0)
        (fun _ _ _ _ ↦ by simp) hq_meas (fun τ hτ ↦ hMq τ hτ.1) (s t) ht_icc
      have hcps := curvePotentialX_eq_integral_t hs_lip hv_meas hv_bdd (s t) ht_icc
      have hcpns := curvePotentialX_eq_integral_t (γ := fun τ ↦ -s τ) hneg_s_lip hv_meas hv_bdd
        (s t) ht_icc
      rw [hcp0, hcps, hcpns] at hv_eq
      have heq0 : (∫ τ in (0 : ℝ)..t, causalHeatKernelX (s t - 0) (t - τ) * q τ) =
          ∫ τ in (0 : ℝ)..t, causalHeatKernelX (s t) (1 * (t - τ)) * (1 * q τ) :=
        intervalIntegral.integral_congr fun _ _ ↦ by simp
      have heqs : (∫ τ in (0 : ℝ)..t, causalHeatKernelX (s t - s τ) (t - τ) * v τ) =
          ∫ τ in (0 : ℝ)..t, causalHeatKernelX (1 * (s t - s τ)) (1 * (t - τ)) * (1 * v τ) :=
        intervalIntegral.integral_congr fun _ _ ↦ by simp
      have heqns : (∫ τ in (0 : ℝ)..t, causalHeatKernelX (s t - -s τ) (t - τ) * v τ) =
          ∫ τ in (0 : ℝ)..t, causalHeatKernelX (s t + s τ) (1 * (t - τ)) * (1 * v τ) :=
        intervalIntegral.integral_congr fun _ _ ↦ by simp [sub_neg_eq_add]
      rw [heq0, heqs, heqns] at hv_eq
      dsimp only [f₁]
      rw [one_mul]
      linarith
    obtain ⟨v₁', _, hv₁'_cont, _, hv₁_deriv, _⟩ := coupled_volterra_front_densities_c1
      (α₁ := 1) (α₂ := 1) (ε₁ := 1) (ε₂ := 1) (c₁ := -1) (c₂ := 0) (M := Mv)
      (v₁ := v) (v₂ := fun _ ↦ 0) (s := s) (f₁ := f₁) (f₂ := fun _ ↦ 0)
      (f₁' := f₁') (f₂' := fun _ ↦ 0)
      ha₀ hab₀ hb₀T one_pos one_pos (by norm_num) (by norm_num)
      (hp.1.mono Ioc_subset_Icc_self) continuousOn_const
      (fun τ hτ ↦ hv_bdd τ ⟨hτ.1.le, hτ.2⟩) (fun _ _ ↦ by rw [abs_zero]; exact hMv_nn)
      hs_cont
      (fun t ht ↦ by
        rw [hp.s_zero hT.le, (hp.2.2.1 t ht).1]
        have hrew : (∫ τ in (0 : ℝ)..t, (-1 * v τ + 0 * 0)) = -(∫ τ in (0 : ℝ)..t, v τ) := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring
        rw [hrew]; ring)
      hf₁'_cont continuousOn_const hf₁_deriv (fun _ _ ↦ hasDerivAt_const _ _)
      hvolt₁ (fun _ _ ↦ by simp)
    have hdv_eq : deriv v =ᶠ[𝓝 t₀] v₁' := by
      filter_upwards [Ioo_mem_nhds ht₀_mem.1 ht₀_mem.2] with t ht
      exact (hv₁_deriv t ht).deriv
    have hdv_at : deriv v t₀ = v₁' t₀ := (hv₁_deriv t₀ ht₀_mem).deriv
    exact ⟨hdv_at ▸ hv₁_deriv t₀ ht₀_mem,
      ((hv₁'_cont t₀ ht₀_mem).continuousAt (Ioo_mem_nhds ht₀_mem.1 ht₀_mem.2)).congr hdv_eq.symm⟩
  have hux_cont : ∀ t ∈ Ioo a b, ContinuousOn
      (derivWithin (fun y ↦ stefanLayerTemp T s₀ u₀ q s v y t) (Icc 0 (s t))) (Icc 0 (s t)) := by
    intro t ht
    obtain ⟨Tx, _, _, _, _, hTx_rlat, _, hint, hstefan, hleft⟩ := hsol.exists_derivatives
    have ht_ioc : t ∈ Ioc 0 T := ⟨ha.trans ht.1, ht.2.le.trans hbT.le⟩
    have hst : 0 < s t := hsol.s_pos ht_ioc.1.le
    have hdw_eq_Tx : ∀ x ∈ Icc 0 (s t),
        derivWithin (fun y ↦ stefanLayerTemp T s₀ u₀ q s v y t) (Icc 0 (s t)) x = Tx x t := by
      intro x hx
      have hcongr : derivWithin (fun y ↦ stefanLayerTemp T s₀ u₀ q s v y t) (Icc 0 (s t)) x =
          derivWithin (fun y ↦ u y t) (Icc 0 (s t)) x :=
        derivWithin_congr (fun y hy ↦ (hu_eq t ht_ioc y hy).symm) (hu_eq t ht_ioc x hx).symm
      rw [hcongr]
      have hu_uniq := uniqueDiffOn_Icc hst x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · exact (hleft t ht_ioc.1 (hq_flux.continuousAt_compl (hsub ht))).2.1.derivWithin hu_uniq
      · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
        · exact (hstefan t ht_ioc.1.le).1.derivWithin hu_uniq
        · exact (hint t ht_ioc.1 x ⟨hx_pos, hx_lt⟩).1.hasDerivWithinAt.derivWithin hu_uniq
    have hTx_slice : ContinuousOn (fun x ↦ Tx x t) (Icc 0 (s t)) := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · have h0 := (hleft t ht_ioc.1 (hq_flux.continuousAt_compl (hsub ht))).1
        have hmap : ContinuousWithinAt (fun y : ℝ ↦ (y, t)) (Icc 0 (s t)) 0 :=
          continuousWithinAt_id.prodMk continuousWithinAt_const
        exact h0.comp_of_eq hmap (fun y hy ↦ ⟨ht_ioc.1, hy⟩) rfl
      · have hr := hTx_rlat (x, t) ⟨ht_ioc.1, hx_pos, hx.2⟩
        have hmap : ContinuousWithinAt (fun y : ℝ ↦ (y, t)) (Ioc 0 (s t)) x :=
          continuousWithinAt_id.prodMk continuousWithinAt_const
        have h1 : ContinuousWithinAt (fun y ↦ Tx y t) (Ioc 0 (s t)) x :=
          hr.comp_of_eq hmap (fun y hy ↦ ⟨ht_ioc.1, hy⟩) rfl
        exact h1.mono_of_mem_nhdsWithin (Filter.mem_of_superset
          (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hx_pos)))
          fun y ⟨hy1, hy2⟩ ↦ ⟨hy2, hy1.2⟩)
    exact hTx_slice.congr hdw_eq_Tx
  obtain ⟨uxx, huxx_cont, huxx_sp, huxx_tm⟩ := stefanLayerTemp_smooth_flux_regularity
    ha hab hbT hs₀ hu₀_c1.continuousOn hu₀_s₀ hq_meas (fun τ hτ ↦ hMq τ hτ.1) hq_c1
    hδ hs_lip hs_lo
    ((hp.1.mono (t := Ioo a b) fun τ hτ ↦ ⟨(ha.trans hτ.1).le, hτ.2.le.trans hbT.le⟩).neg)
    (fun τ hτ ↦ hs_deriv_ioo τ ⟨ha.trans hτ.1, hτ.2.trans hbT⟩)
    hv_meas hv_bdd (fun t ht ↦ (hv_c1_loc t ht).2.continuousWithinAt)
    (fun t ht ↦ (hv_c1_loc t ht).1) hux_cont
  refine ⟨uxx, uxx, huxx_cont, huxx_cont, fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_,
    fun _ _ _ _ ↦ (one_mul _).symm⟩
  · have ht_ioc : t ∈ Ioc 0 T := ⟨ha.trans ht.1, ht.2.le.trans hbT.le⟩
    exact (huxx_sp t ht x hx).congr
      (fun y hy ↦ derivWithin_congr (fun z hz ↦ hu_eq t ht_ioc z hz) (hu_eq t ht_ioc y hy))
      (derivWithin_congr (fun z hz ↦ hu_eq t ht_ioc z hz) (hu_eq t ht_ioc x hx))
  · have hs_ca : ContinuousAt s t := (hs_deriv_ioo t ⟨ha.trans ht.1, ht.2.trans hbT⟩).continuousAt
    have hev : (fun τ ↦ u x τ) =ᶠ[𝓝 t] fun τ ↦ stefanLayerTemp T s₀ u₀ q s v x τ := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2, hs_ca.eventually (Ioi_mem_nhds hx.2)] with τ hτ hsτ
      exact hu_eq τ ⟨ha.trans hτ.1, hτ.2.le.trans hbT.le⟩ x ⟨hx.1, hsτ.le⟩
    exact (huxx_tm t ht x hx).congr_of_eventuallyEq hev

/-! ### 2. Normalized Classical Solution Upgrade and Uniqueness -/

private lemma isOnePhaseClassicalSol_of_normalized_stefanSol
    {s₀ : ℝ} {u₀ q : ℝ → ℝ} {J : Set ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hu₀_c1 : ContDiffOn ℝ 1 u₀ (Icc 0 s₀)) (hu₀_s₀ : u₀ s₀ = 0)
    (hq_flux : IsBoundedPiecewiseContinuousFlux q J)
    (hsol : PDE.IsOnePhaseStefanSolution 1 1 1 0 s₀ u₀ q u s) :
    IsOnePhaseClassicalSol (unitOnePhaseMaterial 0) s₀ u₀ q J u s := by
  obtain ⟨Tx, Txx, Tt, hTxx, hTt, hTx_rlat, hTx_s, hint, hstefan, hleft⟩ := hsol.exists_derivatives
  have hdw_eq : ∀ t ∈ Ioi 0 \ J, ∀ x ∈ Icc 0 (s t),
      derivWithin (fun y ↦ u y t) (Icc 0 (s t)) x = Tx x t := fun t ht x hx ↦ by
    have hu_uniq := uniqueDiffOn_Icc (hsol.s_pos ht.1.le) x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact (hleft t ht.1 (hq_flux.continuousAt_compl ht)).2.1.derivWithin hu_uniq
    · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · exact (hstefan t ht.1.le).1.derivWithin hu_uniq
      · exact (hint t ht.1 x ⟨hx_pos, hx_lt⟩).1.hasDerivWithinAt.derivWithin hu_uniq
  have hTx_cont_compl : ContinuousOn (Function.uncurry Tx)
      {p : ℝ × ℝ | p.2 ∈ Ioi 0 \ J ∧ p.1 ∈ Icc 0 (s p.2)} := by
    rintro ⟨x₀, t₀⟩ ⟨ht₀, hx₀⟩
    rcases eq_or_lt_of_le hx₀.1 with rfl | hx_pos
    · exact ((hleft t₀ ht₀.1 (hq_flux.continuousAt_compl ht₀)).1).mono
        fun p hp ↦ ⟨hp.1.1, hp.2⟩
    · exact (hTx_rlat (x₀, t₀) ⟨ht₀.1, hx_pos, hx₀.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds hx_pos)))
          fun p ⟨hp1, hp2⟩ ↦ ⟨hp1.1.1, hp2, hp1.2.2⟩)
  exact
    { interface_init := hsol.s_zero
      interface_pos := fun _ ht ↦ hsol.s_pos ht
      interface_continuousOn := hsol.continuousOn_s
      interface_locally_lipschitz := fun a b ha hab ↦ by
        obtain ⟨τm, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩
          (continuous_abs.comp_continuousOn (hTx_s.mono fun _ hr ↦ ha.le.trans hr.1))
        refine ⟨Real.toNNReal |Tx (s τm) τm|,
          LipschitzOnWith.of_dist_le_mul fun t₁ h₁ t₂ h₂ ↦ ?_⟩
        have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := s) (f' := fun τ ↦ -1 * Tx (s τ) τ) (C := |Tx (s τm) τm|)
          (fun τ (hτ : τ ∈ Icc a b) ↦ (hstefan τ (ha.le.trans hτ.1)).2.mono
            fun _ (hr : _ ∈ Icc a b) ↦ ha.le.trans hr.1)
          (fun τ hτ ↦ by
            rw [Real.norm_eq_abs, neg_one_mul, abs_neg]
            exact isMaxOn_iff.mp hmax τ hτ)
          h₂ h₁
        simpa only [Real.dist_eq, Real.norm_eq_abs, Real.coe_toNNReal _ (abs_nonneg _)] using hmv
      interface_differentiable_compl := fun t ht ↦ (hsol.hasDerivAt_s ht.1).differentiableAt
      interface_deriv_continuousOn :=
        (continuousOn_const.mul (hTx_s.mono (t := Ioi 0 \ J) fun _ ht ↦ ht.1.le)).congr
          fun t ht ↦ ((hstefan t ht.1.le).2.hasDerivAt (Ici_mem_nhds ht.1)).deriv
      temp_continuousOn := hsol.continuousOn_T
      temp_init := fun _ hx ↦ hsol.init_eq hx
      temp_interface := fun _ ht ↦ hsol.interface_eq ht.le
      temp_diff_space_interior := fun t ht x hx ↦ (hint t ht x hx).1.differentiableAt
      temp_diff2_space_interior := fun t ht x hx ↦ ((hint t ht x hx).2.1.congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2)
          fun y hy ↦ (hint t ht y hy).1.deriv)).differentiableAt
      temp_diff_time_interior := fun t ht x hx ↦ (hint t ht x hx).2.2.1.differentiableAt
      temp_deriv_space_continuousOn_interior :=
        (hTx_rlat.mono (t := openLiquidDomain s) fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.le⟩).congr
          fun p hp ↦ (hint p.2 hp.1 p.1 hp.2).1.deriv
      temp_deriv2_space_continuousOn_interior := hTxx.congr fun p hp ↦
        ((hint p.2 hp.1 p.1 hp.2).2.1.congr_of_eventuallyEq
          (Filter.Eventually.mono (Ioo_mem_nhds hp.2.1 hp.2.2)
            fun y hy ↦ (hint p.2 hp.1 y hy).1.deriv)).deriv
      temp_deriv_time_continuousOn_interior := hTt.congr fun p hp ↦
        (hint p.2 hp.1 p.1 hp.2).2.2.1.deriv
      heat_eq := fun t ht x hx ↦ by
        have hev : deriv (fun y ↦ u y t) =ᶠ[𝓝 x] fun y ↦ Tx y t :=
          Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ (hint t ht y hy).1.deriv
        rw [(hint t ht x hx).2.2.1.deriv,
          ((hint t ht x hx).2.1.congr_of_eventuallyEq hev).deriv,
          thermalDiffusivity_unitOnePhaseMaterial, (hint t ht x hx).2.2.2]
      temp_diffOn_space_compl := fun t ht x hx ↦ by
        rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
        · exact (hleft t ht.1 (hq_flux.continuousAt_compl ht)).2.1.differentiableWithinAt
        · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
          · exact (hstefan t ht.1.le).1.differentiableWithinAt
          · exact (hint t ht.1 x ⟨hx_pos, hx_lt⟩).1.hasDerivWithinAt.differentiableWithinAt
      temp_derivWithin_space_continuousOn :=
        hTx_cont_compl.congr fun p hp ↦ hdw_eq p.2 hp.1 p.1 hp.2
      left_neumann := fun t ht ↦ by
        rw [hdw_eq t ht 0 (left_mem_Icc.mpr (hsol.s_pos ht.1.le).le),
          unitOnePhaseMaterial_conductivity]
        exact (hleft t ht.1 (hq_flux.continuousAt_compl ht)).2.2
      stefan_cond := fun t ht ↦ by
        rw [hdw_eq t ht (s t) (right_mem_Icc.mpr (hsol.s_pos ht.1.le).le),
          stefanCoeff_unitOnePhaseMaterial]
        exact (hstefan t ht.1.le).2.hasDerivAt (Ici_mem_nhds ht.1)
      smooth_flux_regularity := fun a b ha hab hsub hq_c1 ↦ by
        simpa only [thermalDiffusivity_unitOnePhaseMaterial] using
          normalized_smooth_flux_regularity hs₀ hu₀_c1 hu₀_s₀ hq_flux hsol ha hab hsub hq_c1 }

private lemma isOnePhaseClassicalSol_normalized_unique
    {s₀ : ℝ} {u₀ q : ℝ → ℝ} {J : Set ℝ} {u₁ u₂ : ℝ → ℝ → ℝ} {s₁ s₂ : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hu₀_c1 : ContDiffOn ℝ 1 u₀ (Icc 0 s₀))
    (hu₀_nn : ∀ x ∈ Icc 0 s₀, 0 ≤ u₀ x) (hu₀_s₀ : u₀ s₀ = 0)
    (hq_flux : IsBoundedPiecewiseContinuousFlux q J) (hq_nn : ∀ t ≥ 0, 0 ≤ q t)
    (hsol₁ : IsOnePhaseClassicalSol (unitOnePhaseMaterial 0) s₀ u₀ q J u₁ s₁)
    (hsol₂ : IsOnePhaseClassicalSol (unitOnePhaseMaterial 0) s₀ u₀ q J u₂ s₂) :
    (∀ t ≥ 0, s₁ t = s₂ t) ∧ (∀ t ≥ 0, ∀ x ∈ Icc 0 (s₁ t), u₁ x t = u₂ x t) := by
  have hs_eq : ∀ t ≥ 0, s₁ t = s₂ t := fun t ht ↦ by
    have hT : 0 < t + 1 := by linarith
    have hp₁ := onePhaseClassicalSol_volterra_pair hT hs₀ hu₀_c1 hu₀_nn hu₀_s₀ hq_flux hq_nn hsol₁
    have hp₂ := onePhaseClassicalSol_volterra_pair hT hs₀ hu₀_c1 hu₀_nn hu₀_s₀ hq_flux hq_nn hsol₂
    exact (volterraPair_unique hT.le hs₀ hu₀_c1 hu₀_s₀ (flux_to_piecewiseContinuous hq_flux)
      hp₁ hp₂).2 ⟨ht, by linarith⟩
  have hdom_eq : closedLiquidDomain s₁ = closedLiquidDomain s₂ := by
    ext p; simp only [mem_closedLiquidDomain]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [← hs_eq p.2 h1]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [hs_eq p.2 h1]⟩
  have hle_dir : ∀ (a b : ℝ → ℝ → ℝ) (sa sb : ℝ → ℝ),
      (∀ t ≥ 0, sa t = sb t) → closedLiquidDomain sa = closedLiquidDomain sb →
      IsOnePhaseClassicalSol (unitOnePhaseMaterial 0) s₀ u₀ q J a sa →
      IsOnePhaseClassicalSol (unitOnePhaseMaterial 0) s₀ u₀ q J b sb →
      ∀ t ≥ 0, ∀ x ∈ Icc 0 (sa t), 0 ≤ a x t - b x t := by
    intro a b sa sb hseq hdomeq ha hb
    refine moving_neumann_dirichlet_min_principle_piecewise (α := 1) one_pos
      hq_flux.jump_locally_finite ha.interface_continuousOn ha.interface_pos
      (ha.temp_continuousOn.sub (hdomeq ▸ hb.temp_continuousOn))
      (fun x hx ↦ by
        rw [ha.interface_init] at hx; rw [ha.temp_init x hx, hb.temp_init x hx, sub_self])
      (fun t ht ↦ by
        rw [ha.temp_interface t ht, hseq t ht.le, hb.temp_interface t ht, sub_self])
      (fun t ht x hx ↦ (ha.temp_diff_space_interior t ht.1 x hx).sub
        (hb.temp_diff_space_interior t ht.1 x (hseq t ht.1.le ▸ hx)))
      (fun t ht x hx ↦ by
        have hx' : x ∈ Ioo 0 (sb t) := hseq t ht.1.le ▸ hx
        have hev : deriv (fun y ↦ a y t - b y t) =ᶠ[𝓝 x]
            fun y ↦ deriv (fun z ↦ a z t) y - deriv (fun z ↦ b z t) y := by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
          exact ((ha.temp_diff_space_interior t ht.1 y hy).hasDerivAt.sub
            (hb.temp_diff_space_interior t ht.1 y (hseq t ht.1.le ▸ hy)).hasDerivAt).deriv
        exact (((ha.temp_diff2_space_interior t ht.1 x hx).hasDerivAt.sub
          (hb.temp_diff2_space_interior t ht.1 x hx').hasDerivAt).congr_of_eventuallyEq
            hev).differentiableAt)
      (fun t ht x hx ↦ (ha.temp_diff_time_interior t ht.1 x hx).sub
        (hb.temp_diff_time_interior t ht.1 x (hseq t ht.1.le ▸ hx)))
      (fun t ht x hx ↦ by
        have hx' : x ∈ Ioo 0 (sb t) := hseq t ht.1.le ▸ hx
        have hev : deriv (fun y ↦ a y t - b y t) =ᶠ[𝓝 x]
            fun y ↦ deriv (fun z ↦ a z t) y - deriv (fun z ↦ b z t) y := by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
          exact ((ha.temp_diff_space_interior t ht.1 y hy).hasDerivAt.sub
            (hb.temp_diff_space_interior t ht.1 y (hseq t ht.1.le ▸ hy)).hasDerivAt).deriv
        have hdxx := (((ha.temp_diff2_space_interior t ht.1 x hx).hasDerivAt.sub
          (hb.temp_diff2_space_interior t ht.1 x hx').hasDerivAt).congr_of_eventuallyEq
            hev).deriv
        have hdt : deriv (fun r ↦ a x r - b x r) t =
            deriv (fun τ ↦ a x τ) t - deriv (fun τ ↦ b x τ) t :=
          ((ha.temp_diff_time_interior t ht.1 x hx).hasDerivAt.sub
            (hb.temp_diff_time_interior t ht.1 x hx').hasDerivAt).deriv
        have hpa := ha.heat_eq t ht.1 x hx
        have hpb := hb.heat_eq t ht.1 x hx'
        simp only [thermalDiffusivity_unitOnePhaseMaterial, one_mul] at hpa hpb
        rw [one_mul, hdxx, hdt, hpa, hpb])
      (fun t ht ↦
        (ha.temp_diffOn_space_compl t ht 0 (left_mem_Icc.mpr (ha.interface_pos t ht.1.le).le)).sub
          (hseq t ht.1.le ▸ hb.temp_diffOn_space_compl t ht 0
            (left_mem_Icc.mpr (hb.interface_pos t ht.1.le).le)))
      (fun t ht ↦ by
        have hda := (ha.temp_diffOn_space_compl t ht 0
          (left_mem_Icc.mpr (ha.interface_pos t ht.1.le).le)).hasDerivWithinAt
        have hdb := (hb.temp_diffOn_space_compl t ht 0
          (left_mem_Icc.mpr (hb.interface_pos t ht.1.le).le)).hasDerivWithinAt
        rw [← hseq t ht.1.le] at hdb
        have hdw : derivWithin (fun y ↦ a y t - b y t) (Icc 0 (sa t)) 0 =
            derivWithin (fun y ↦ a y t) (Icc 0 (sa t)) 0 -
              derivWithin (fun y ↦ b y t) (Icc 0 (sa t)) 0 :=
          (hda.sub hdb).derivWithin
            (uniqueDiffOn_Icc (ha.interface_pos t ht.1.le) 0
              (left_mem_Icc.mpr (ha.interface_pos t ht.1.le).le))
        have hna := ha.left_neumann t ht
        have hnb := hb.left_neumann t ht
        simp only [unitOnePhaseMaterial_conductivity, neg_mul, one_mul] at hna hnb
        rw [← hseq t ht.1.le] at hnb
        rw [hdw]
        linarith)
  refine ⟨hs_eq, fun t ht x hx ↦ ?_⟩
  have h1 := hle_dir u₁ u₂ s₁ s₂ hs_eq hdom_eq hsol₁ hsol₂ t ht x hx
  have h2 := hle_dir u₂ u₁ s₂ s₁ (fun r hr ↦ (hs_eq r hr).symm) hdom_eq.symm hsol₂ hsol₁ t ht x
    (hs_eq t ht ▸ hx)
  linarith

/-! ### 3. Affine Nondimensionalization for `IsOnePhaseClassicalSol` -/

private lemma isOnePhaseClassicalSol_congr_data
    {M : OnePhaseMaterial} {s₀ : ℝ} {T₀₁ T₀₂ q₁ q₂ : ℝ → ℝ} {J : Set ℝ}
    {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsOnePhaseClassicalSol M s₀ T₀₁ q₁ J T s)
    (hT₀ : ∀ x ∈ Icc 0 s₀, T₀₁ x = T₀₂ x)
    (hq : ∀ t ∈ Ioi 0 \ J, q₁ t = q₂ t) :
    IsOnePhaseClassicalSol M s₀ T₀₂ q₂ J T s where
  interface_init := hsol.interface_init
  interface_pos := hsol.interface_pos
  interface_continuousOn := hsol.interface_continuousOn
  interface_locally_lipschitz := hsol.interface_locally_lipschitz
  interface_differentiable_compl := hsol.interface_differentiable_compl
  interface_deriv_continuousOn := hsol.interface_deriv_continuousOn
  temp_continuousOn := hsol.temp_continuousOn
  temp_init x hx := (hsol.temp_init x hx).trans (hT₀ x hx)
  temp_interface := hsol.temp_interface
  temp_diff_space_interior := hsol.temp_diff_space_interior
  temp_diff2_space_interior := hsol.temp_diff2_space_interior
  temp_diff_time_interior := hsol.temp_diff_time_interior
  temp_deriv_space_continuousOn_interior := hsol.temp_deriv_space_continuousOn_interior
  temp_deriv2_space_continuousOn_interior := hsol.temp_deriv2_space_continuousOn_interior
  temp_deriv_time_continuousOn_interior := hsol.temp_deriv_time_continuousOn_interior
  heat_eq := hsol.heat_eq
  temp_diffOn_space_compl := hsol.temp_diffOn_space_compl
  temp_derivWithin_space_continuousOn := hsol.temp_derivWithin_space_continuousOn
  left_neumann t ht := (hsol.left_neumann t ht).trans (hq t ht)
  stefan_cond := hsol.stefan_cond
  smooth_flux_regularity a b ha hab hsub hq₂ :=
    hsol.smooth_flux_regularity a b ha hab hsub (hq₂.congr fun t ht ↦ hq t (hsub ht))

private lemma isOnePhaseClassicalSol_affine_scale
    {M₁ M₂ : OnePhaseMaterial} {s₀ lam mu : ℝ} {T₀ q : ℝ → ℝ} {J : Set ℝ}
    {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu)
    (hα : lam ^ 2 * M₁.thermalDiffusivity = M₂.thermalDiffusivity)
    (hβ : lam ^ 2 * M₁.stefanCoeff / mu = M₂.stefanCoeff)
    (hsol : IsOnePhaseClassicalSol M₁ s₀ T₀ q J T s) :
    IsOnePhaseClassicalSol M₂ (lam * s₀)
      (fun x ↦ M₂.meltingTemp + mu * (T₀ (x / lam) - M₁.meltingTemp))
      (fun t ↦ (M₂.conductivity * mu / (M₁.conductivity * lam)) * q t) J
      (fun x t ↦ M₂.meltingTemp + mu * (T (x / lam) t - M₁.meltingTemp))
      (fun t ↦ lam * s t) := by
  let s_sc : ℝ → ℝ := fun t ↦ lam * s t
  let T' : ℝ → ℝ → ℝ := fun x t ↦ M₂.meltingTemp + mu * (T (x / lam) t - M₁.meltingTemp)
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 / lam, p.2)
  have hφ_cont : Continuous φ := (continuous_fst.div_const lam).prodMk continuous_snd
  have hdiv_Icc : ∀ {b x : ℝ}, x ∈ Icc 0 (lam * b) → x / lam ∈ Icc 0 b := fun {b x} hx ↦
    ⟨div_nonneg hx.1 hlam.le, (div_le_iff₀ hlam).mpr (by linarith [hx.2, mul_comm lam b])⟩
  have hdiv_Ioo : ∀ {b x : ℝ}, x ∈ Ioo 0 (lam * b) → x / lam ∈ Ioo 0 b := fun {b x} hx ↦
    ⟨div_pos hx.1 hlam, (div_lt_iff₀ hlam).mpr (by linarith [hx.2, mul_comm lam b])⟩
  have hdiv_Ico : ∀ {b x : ℝ}, x ∈ Ico 0 (lam * b) → x / lam ∈ Ico 0 b := fun {b x} hx ↦
    ⟨div_nonneg hx.1 hlam.le, (div_lt_iff₀ hlam).mpr (by linarith [hx.2, mul_comm lam b])⟩
  have hlin_at : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y / lam) (1 / lam) x := fun x ↦ by
    simpa [one_div] using (hasDerivAt_id x).div_const lam
  have hdx' : ∀ t > 0, ∀ x ∈ Ioo 0 (s_sc t),
      HasDerivAt (fun y ↦ T' y t) ((mu / lam) * deriv (fun y ↦ T y t) (x / lam)) x := by
    intro t ht x hx
    have hd := (hsol.temp_diff_space_interior t ht (x / lam) (hdiv_Ioo hx)).hasDerivAt
    refine (((hd.comp x (hlin_at x)).sub_const M₁.meltingTemp).const_mul mu |>.const_add
      M₂.meltingTemp).congr_deriv ?_
    field_simp [hlam.ne']
  have hdxx' : ∀ t > 0, ∀ x ∈ Ioo 0 (s_sc t),
      HasDerivAt (deriv (fun y ↦ T' y t))
        ((mu / lam ^ 2) * deriv (deriv (fun y ↦ T y t)) (x / lam)) x := by
    intro t ht x hx
    have hev : deriv (fun y ↦ T' y t) =ᶠ[𝓝 x]
        fun y ↦ (mu / lam) * deriv (fun z ↦ T z t) (y / lam) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact (hdx' t ht y hy).deriv
    have hd2 := (hsol.temp_diff2_space_interior t ht (x / lam) (hdiv_Ioo hx)).hasDerivAt
    refine (((hd2.comp x (hlin_at x)).const_mul (mu / lam)).congr_deriv ?_).congr_of_eventuallyEq
      hev
    field_simp [hlam.ne']
  have hdt' : ∀ t > 0, ∀ x ∈ Ioo 0 (s_sc t),
      HasDerivAt (fun τ ↦ T' x τ) (mu * deriv (fun τ ↦ T (x / lam) τ) t) t := fun t ht x hx ↦
    (((hsol.temp_diff_time_interior t ht (x / lam) (hdiv_Ioo hx)).hasDerivAt.sub_const
      M₁.meltingTemp).const_mul mu).const_add M₂.meltingTemp
  have hdw' : ∀ t ∈ Ioi 0 \ J, ∀ x ∈ Icc 0 (s_sc t),
      HasDerivWithinAt (fun y ↦ T' y t)
        ((mu / lam) * derivWithin (fun y ↦ T y t) (Icc 0 (s t)) (x / lam)) (Icc 0 (s_sc t)) x := by
    intro t ht x hx
    have hd := (hsol.temp_diffOn_space_compl t ht (x / lam) (hdiv_Icc hx)).hasDerivWithinAt
    have hc := (((hd.comp x (hlin_at x).hasDerivWithinAt fun _ hy ↦ hdiv_Icc hy).sub_const
      M₁.meltingTemp).const_mul mu).const_add M₂.meltingTemp
    exact (hc.congr (fun _ _ ↦ rfl) rfl).congr_deriv (by field_simp [hlam.ne'])
  have hdw'_eq : ∀ t ∈ Ioi 0 \ J, ∀ x ∈ Icc 0 (s_sc t),
      derivWithin (fun y ↦ T' y t) (Icc 0 (s_sc t)) x =
        (mu / lam) * derivWithin (fun y ↦ T y t) (Icc 0 (s t)) (x / lam) := fun t ht x hx ↦
    (hdw' t ht x hx).derivWithin
      (uniqueDiffOn_Icc (mul_pos hlam (hsol.interface_pos t ht.1.le)) x hx)
  exact
    { interface_init := congrArg (lam * ·) hsol.interface_init
      interface_pos := fun t ht ↦ mul_pos hlam (hsol.interface_pos t ht)
      interface_continuousOn := continuousOn_const.mul hsol.interface_continuousOn
      interface_locally_lipschitz := fun a b ha hab ↦ by
        obtain ⟨K, hK⟩ := hsol.interface_locally_lipschitz a b ha hab
        refine ⟨Real.toNNReal lam * K,
          LipschitzOnWith.of_dist_le_mul fun t₁ h₁ t₂ h₂ ↦ ?_⟩
        have h := hK.dist_le_mul t₁ h₁ t₂ h₂
        simp only [Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal _ hlam.le] at h ⊢
        change |lam * s t₁ - lam * s t₂| ≤ lam * (K : ℝ) * |t₁ - t₂|
        rw [← mul_sub, abs_mul, abs_of_pos hlam, mul_assoc]
        exact mul_le_mul_of_nonneg_left h hlam.le
      interface_differentiable_compl := fun t ht ↦
        (hsol.interface_differentiable_compl t ht).const_mul lam
      interface_deriv_continuousOn :=
        (continuousOn_const.mul hsol.interface_deriv_continuousOn).congr fun t ht ↦
          ((hsol.interface_differentiable_compl t ht).hasDerivAt.const_mul lam).deriv
      temp_continuousOn := (continuousOn_const.add (continuousOn_const.mul
        ((hsol.temp_continuousOn.comp (hφ_cont.continuousOn (s := closedLiquidDomain s_sc))
          fun p hp ↦ ⟨hp.1, hdiv_Icc hp.2⟩).sub continuousOn_const))).congr fun _ _ ↦ rfl
      temp_init := fun x hx ↦
        congrArg (fun z ↦ M₂.meltingTemp + mu * (z - M₁.meltingTemp))
          (hsol.temp_init (x / lam) (hdiv_Icc hx))
      temp_interface := fun t ht ↦ by
        rw [mul_div_cancel_left₀ (s t) hlam.ne', hsol.temp_interface t ht, sub_self, mul_zero,
          add_zero]
      temp_diff_space_interior := fun t ht x hx ↦ (hdx' t ht x hx).differentiableAt
      temp_diff2_space_interior := fun t ht x hx ↦ (hdxx' t ht x hx).differentiableAt
      temp_diff_time_interior := fun t ht x hx ↦ (hdt' t ht x hx).differentiableAt
      temp_deriv_space_continuousOn_interior :=
        (continuousOn_const.mul (hsol.temp_deriv_space_continuousOn_interior.comp
          (hφ_cont.continuousOn (s := openLiquidDomain s_sc))
          fun p hp ↦ ⟨hp.1, hdiv_Ioo hp.2⟩)).congr fun p hp ↦ (hdx' p.2 hp.1 p.1 hp.2).deriv
      temp_deriv2_space_continuousOn_interior :=
        (continuousOn_const.mul (hsol.temp_deriv2_space_continuousOn_interior.comp
          (hφ_cont.continuousOn (s := openLiquidDomain s_sc))
          fun p hp ↦ ⟨hp.1, hdiv_Ioo hp.2⟩)).congr fun p hp ↦ (hdxx' p.2 hp.1 p.1 hp.2).deriv
      temp_deriv_time_continuousOn_interior :=
        (continuousOn_const.mul (hsol.temp_deriv_time_continuousOn_interior.comp
          (hφ_cont.continuousOn (s := openLiquidDomain s_sc))
          fun p hp ↦ ⟨hp.1, hdiv_Ioo hp.2⟩)).congr fun p hp ↦ (hdt' p.2 hp.1 p.1 hp.2).deriv
      heat_eq := fun t ht x hx ↦ by
        rw [(hdt' t ht x hx).deriv, (hdxx' t ht x hx).deriv,
          hsol.heat_eq t ht (x / lam) (hdiv_Ioo hx), ← hα]
        field_simp [hlam.ne']
      temp_diffOn_space_compl := fun t ht x hx ↦ (hdw' t ht x hx).differentiableWithinAt
      temp_derivWithin_space_continuousOn :=
        (continuousOn_const.mul (hsol.temp_derivWithin_space_continuousOn.comp
          (hφ_cont.continuousOn (s := {p : ℝ × ℝ | p.2 ∈ Ioi 0 \ J ∧ p.1 ∈ Icc 0 (s_sc p.2)}))
          fun p hp ↦ ⟨hp.1, hdiv_Icc hp.2⟩)).congr fun p hp ↦ hdw'_eq p.2 hp.1 p.1 hp.2
      left_neumann := fun t ht ↦ by
        rw [hdw'_eq t ht 0 (left_mem_Icc.mpr (mul_pos hlam (hsol.interface_pos t ht.1.le)).le),
          zero_div]
        have h := hsol.left_neumann t ht
        have hk₁ := M₁.conductivity_ne_zero
        have hlam_ne := hlam.ne'
        calc -M₂.conductivity * ((mu / lam) * derivWithin (fun y ↦ T y t) (Icc 0 (s t)) 0)
            = (M₂.conductivity * mu / (M₁.conductivity * lam)) *
                (-M₁.conductivity * derivWithin (fun y ↦ T y t) (Icc 0 (s t)) 0) := by
              field_simp [hk₁, hlam_ne]
          _ = (M₂.conductivity * mu / (M₁.conductivity * lam)) * q t := by rw [h]
      stefan_cond := fun t ht ↦ by
        rw [hdw'_eq t ht (s_sc t)
          (right_mem_Icc.mpr (mul_pos hlam (hsol.interface_pos t ht.1.le)).le)]
        dsimp only [s_sc]
        rw [mul_div_cancel_left₀ (s t) hlam.ne']
        refine ((hsol.stefan_cond t ht).const_mul lam).congr_deriv ?_
        rw [← hβ]
        field_simp [hlam.ne', hmu.ne']
      smooth_flux_regularity := fun a b ha hab hsub hq'_c1 ↦ by
        set c_q : ℝ := M₂.conductivity * mu / (M₁.conductivity * lam)
        have hc_q : 0 < c_q :=
          div_pos (mul_pos M₂.conductivity_pos hmu) (mul_pos M₁.conductivity_pos hlam)
        have hq_c1 : ContDiffOn ℝ 1 q (Ioo a b) :=
          ((contDiffOn_const (c := c_q⁻¹)).mul hq'_c1).congr fun t _ ↦ by
            change q t = c_q⁻¹ * (c_q * q t)
            rw [← mul_assoc, inv_mul_cancel₀ hc_q.ne', one_mul]
        obtain ⟨Txx₁, Tt₁, hTxx₁, hTt₁, hsp₁, htm₁, hpde₁⟩ :=
          hsol.smooth_flux_regularity a b ha hab hsub hq_c1
        let D' : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Ioo a b ∧ p.1 ∈ Icc 0 (s_sc p.2)}
        refine ⟨fun x t ↦ (mu / lam ^ 2) * Txx₁ (x / lam) t, fun x t ↦ mu * Tt₁ (x / lam) t,
          (continuousOn_const.mul (hTxx₁.comp (hφ_cont.continuousOn (s := D'))
            fun p hp ↦ ⟨hp.1, hdiv_Icc hp.2⟩)).congr fun _ _ ↦ rfl,
          (continuousOn_const.mul (hTt₁.comp (hφ_cont.continuousOn (s := D'))
            fun p hp ↦ ⟨hp.1, hdiv_Icc hp.2⟩)).congr fun _ _ ↦ rfl,
          fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_⟩
        · have hd := ((hsp₁ t ht (x / lam) (hdiv_Icc hx)).comp x (hlin_at x).hasDerivWithinAt
            fun _ hy ↦ hdiv_Icc hy).const_mul (mu / lam)
          exact (hd.congr (fun y hy ↦ hdw'_eq t (hsub ht) y hy)
            (hdw'_eq t (hsub ht) x hx)).congr_deriv (by field_simp [hlam.ne'])
        · exact (((htm₁ t ht (x / lam) (hdiv_Ico hx)).sub_const M₁.meltingTemp).const_mul
            mu).const_add M₂.meltingTemp
        · dsimp only; rw [hpde₁ t ht (x / lam) (hdiv_Icc hx), ← hα]; field_simp [hlam.ne'] }

/-! ### 4. Complete One-Phase Global Classical Well-Posedness -/

/-- **One-phase Stefan global classical existence and uniqueness** (Cannon 1984, *The
One-Dimensional Heat Equation*, Ch. 17, Theorems 17.3.1–17.3.2; Friedman 1964, *Partial
Differential Equations of Parabolic Type*, Ch. 8): for any one-phase material `M`, initial
interface position `0 < s₀`, initial temperature `T₀ ∈ C¹([0, s₀])` satisfying `T_m ≤ T₀` on
`[0, s₀]` and `T₀(s₀) = T_m`, and nonnegative bounded piecewise-continuous boundary heat flux `q_c`
with jump set `J`, there exists a global classical solution `(T, s)` of the 1D one-phase Stefan
problem on `[0, ∞)` that is unique on `[0, ∞)` and `[0, s(t)]`. -/
theorem onePhase_wellPosedness_proof
    (M : OnePhaseMaterial) {s₀ : ℝ} (hs₀ : 0 < s₀) {T₀ q_c : ℝ → ℝ} {J : Set ℝ}
    (hT₀_c1 : ContDiffOn ℝ 1 T₀ (Icc 0 s₀))
    (hT₀_ge : ∀ x ∈ Icc 0 s₀, M.meltingTemp ≤ T₀ x)
    (hT₀_s₀ : T₀ s₀ = M.meltingTemp)
    (hqc_flux : IsBoundedPiecewiseContinuousFlux q_c J)
    (hqc_nonneg : ∀ t ≥ 0, 0 ≤ q_c t) :
    ∃ (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      IsOnePhaseClassicalSol M s₀ T₀ q_c J T s ∧
      ∀ (T' : ℝ → ℝ → ℝ) (s' : ℝ → ℝ),
        IsOnePhaseClassicalSol M s₀ T₀ q_c J T' s' →
        (∀ t ≥ 0, s' t = s t) ∧
        (∀ t ≥ 0, ∀ x ∈ Icc 0 (s t), T' x t = T x t) := by
  set α : ℝ := M.thermalDiffusivity
  set β : ℝ := M.stefanCoeff
  set k : ℝ := M.conductivity
  set Tm : ℝ := M.meltingTemp
  have hα : 0 < α := M.thermalDiffusivity_pos
  have hβ : 0 < β := M.stefanCoeff_pos
  have hk : 0 < k := M.conductivity_pos
  set σ : ℝ := Real.sqrt α
  have hσ : 0 < σ := Real.sqrt_pos.mpr hα
  have hσ_sq : σ ^ 2 = α := Real.sq_sqrt hα.le
  set s₀_hat : ℝ := s₀ / σ
  have hs₀_hat : 0 < s₀_hat := div_pos hs₀ hσ
  let u₀ : ℝ → ℝ := fun y ↦ (β / α) * (T₀ (σ * y) - Tm)
  let q_hat : ℝ → ℝ := fun t ↦ (β / (k * σ)) * q_c t
  have hmaps_init : MapsTo (fun y : ℝ ↦ σ * y) (Icc 0 s₀_hat) (Icc 0 s₀) := fun y hy ↦
    ⟨mul_nonneg hσ.le hy.1,
      (mul_le_mul_of_nonneg_left hy.2 hσ.le).trans_eq (mul_div_cancel₀ s₀ hσ.ne')⟩
  have hu₀_c1 : ContDiffOn ℝ 1 u₀ (Icc 0 s₀_hat) :=
    (contDiffOn_const.mul ((hT₀_c1.comp (contDiff_const.mul contDiff_id).contDiffOn
      hmaps_init).sub contDiffOn_const)).congr fun _ _ ↦ rfl
  have hu₀_nn : ∀ y ∈ Icc 0 s₀_hat, 0 ≤ u₀ y :=
    fun y hy ↦ mul_nonneg (div_nonneg hβ.le hα.le) (sub_nonneg.mpr (hT₀_ge _ (hmaps_init hy)))
  have hu₀_s₀ : u₀ s₀_hat = 0 := by
    dsimp only [u₀, s₀_hat]; rw [mul_div_cancel₀ s₀ hσ.ne', hT₀_s₀, sub_self, mul_zero]
  have hq_hat_flux : IsBoundedPiecewiseContinuousFlux q_hat J := by
    obtain ⟨qBar, hqBar_nn, hqBar⟩ := hqc_flux.exists_bound
    exact
      { jump_subset := hqc_flux.jump_subset
        exists_bound := ⟨(β / (k * σ)) * qBar, by positivity, fun t ht ↦ by
          dsimp only [q_hat]
          rw [abs_mul, abs_of_pos (by positivity : 0 < β / (k * σ))]
          exact mul_le_mul_of_nonneg_left (hqBar t ht) (by positivity)⟩
        jump_locally_finite := hqc_flux.jump_locally_finite
        continuousWithinAt_compl := fun t ht ↦
          continuousWithinAt_const.mul (hqc_flux.continuousWithinAt_compl t ht)
        exists_left_limit := fun t₀ ht₀ ↦ by
          obtain ⟨l, hl⟩ := hqc_flux.exists_left_limit t₀ ht₀
          exact ⟨(β / (k * σ)) * l, hl.const_mul _⟩
        exists_right_limit := fun t₀ ht₀ ↦ by
          obtain ⟨r, hr⟩ := hqc_flux.exists_right_limit t₀ ht₀
          exact ⟨(β / (k * σ)) * r, hr.const_mul _⟩ }
  have hq_hat_nn : ∀ t ≥ 0, 0 ≤ q_hat t := fun t ht ↦ mul_nonneg (by positivity) (hqc_nonneg t ht)
  obtain ⟨qBar, _, hqBar⟩ := hq_hat_flux.exists_bound
  obtain ⟨u, s_hat, hsol_pde⟩ := exists_isOnePhaseStefanSolution_normalized hs₀_hat hu₀_c1 hu₀_nn
    hu₀_s₀ (flux_to_piecewiseContinuous hq_hat_flux) hq_hat_nn
    ⟨qBar, fun t ht ↦ (le_abs_self _).trans (hqBar t ht)⟩
  have hsol_unit : IsOnePhaseClassicalSol (unitOnePhaseMaterial 0) s₀_hat u₀ q_hat J u s_hat :=
    isOnePhaseClassicalSol_of_normalized_stefanSol hs₀_hat hu₀_c1 hu₀_s₀ hq_hat_flux hsol_pde
  have hres := isOnePhaseClassicalSol_affine_scale (M₂ := M) hσ (div_pos hα hβ)
    (by simp only [thermalDiffusivity_unitOnePhaseMaterial, mul_one, hσ_sq, α])
    (by simp only [stefanCoeff_unitOnePhaseMaterial, mul_one, hσ_sq]; field_simp [hα.ne',
      hβ.ne']; rfl)
    hsol_unit
  rw [mul_div_cancel₀ s₀ hσ.ne'] at hres
  have hsol_M : IsOnePhaseClassicalSol M s₀ T₀ q_c J
      (fun x t ↦ Tm + (α / β) * (u (x / σ) t - 0)) (fun t ↦ σ * s_hat t) :=
    isOnePhaseClassicalSol_congr_data hres
      (fun x _ ↦ by
        dsimp only [u₀, unitOnePhaseMaterial_meltingTemp, Tm]
        rw [sub_zero, mul_div_cancel₀ x hσ.ne']; field_simp [hα.ne', hβ.ne']; ring)
      (fun t _ ↦ by
        dsimp only [q_hat, unitOnePhaseMaterial_conductivity, k]
        have hss : σ * σ = α := Real.mul_self_sqrt hα.le
        calc (k * (α / β) / (1 * σ)) * ((β / (k * σ)) * q_c t)
            = (α / (σ * σ)) * q_c t := by field_simp [hα.ne', hβ.ne', hk.ne', hσ.ne']
          _ = q_c t := by rw [hss, div_self hα.ne', one_mul])
  refine ⟨fun x t ↦ Tm + (α / β) * (u (x / σ) t - 0), fun t ↦ σ * s_hat t, hsol_M, ?_⟩
  intro T' s' hsol'
  have hback := isOnePhaseClassicalSol_affine_scale (M₂ := unitOnePhaseMaterial 0)
    (inv_pos.mpr hσ) (div_pos hβ hα)
    (by rw [thermalDiffusivity_unitOnePhaseMaterial, inv_pow, hσ_sq]; exact inv_mul_cancel₀ hα.ne')
    (by rw [stefanCoeff_unitOnePhaseMaterial, inv_pow, hσ_sq]; field_simp [hα.ne', hβ.ne']; rfl)
    hsol'
  have hs₀_eq : σ⁻¹ * s₀ = s₀_hat := by dsimp only [s₀_hat]; rw [div_eq_inv_mul]
  rw [hs₀_eq] at hback
  have hsol'_unit : IsOnePhaseClassicalSol (unitOnePhaseMaterial 0) s₀_hat u₀ q_hat J
      (fun y t ↦ 0 + (β / α) * (T' (y / σ⁻¹) t - Tm)) (fun t ↦ σ⁻¹ * s' t) :=
    isOnePhaseClassicalSol_congr_data hback
      (fun y _ ↦ by
        simp only [unitOnePhaseMaterial_meltingTemp, zero_add]
        dsimp only [u₀, Tm]
        rw [div_inv_eq_mul, mul_comm y σ])
      (fun t _ ↦ by
        dsimp only [q_hat, k]
        have hss : σ * σ = α := Real.mul_self_sqrt hα.le
        calc (1 * (β / α) / (k * σ⁻¹)) * q_c t
            = (β * σ / (k * α)) * q_c t := by field_simp [hα.ne', hk.ne', hσ.ne']
          _ = (β * σ / (k * (σ * σ))) * q_c t := by rw [hss]
          _ = (β / (k * σ)) * q_c t := by field_simp [hk.ne', hσ.ne'])
  obtain ⟨hs_u, hu_u⟩ := isOnePhaseClassicalSol_normalized_unique hs₀_hat hu₀_c1 hu₀_nn hu₀_s₀
    hq_hat_flux hq_hat_nn hsol'_unit hsol_unit
  refine ⟨fun t ht ↦ ?_, fun t ht x hx ↦ ?_⟩
  · have h := hs_u t ht
    calc s' t = σ * (σ⁻¹ * s' t) := by field_simp [hσ.ne']
      _ = σ * s_hat t := by rw [h]
  · have hx' : x / σ ∈ Icc 0 (s_hat t) :=
      ⟨div_nonneg hx.1 hσ.le, (div_le_iff₀ hσ).mpr (by linarith [hx.2, mul_comm σ (s_hat t)])⟩
    have h := hu_u t ht (x / σ) (by rwa [hs_u t ht])
    rw [zero_add, div_inv_eq_mul, div_mul_cancel₀ x hσ.ne'] at h
    dsimp only
    rw [sub_zero]
    calc T' x t = Tm + (α / β) * ((β / α) * (T' x t - Tm)) := by field_simp [hα.ne', hβ.ne']; ring
      _ = Tm + (α / β) * u (x / σ) t := by rw [h]

end PaperLib.StefanProblem
