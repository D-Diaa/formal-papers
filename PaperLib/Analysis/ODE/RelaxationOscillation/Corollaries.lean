/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RelaxationOscillation.KrupaSzmolyan

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Krupa–Szmolyan Relaxation Oscillation Corollaries, Time Rescaling, and Period Integrals

Combines `ODE.krupaSzmolyan_exists_limitCycle` and `ODE.krupaSzmolyan_slowManifold_asymptotics`
with forward-uniqueness, positive time rescaling, slow-branch traversal-time integrals, and the
concrete positive-orthant shifted cubic CRN witness:

1. **Unified domain-localized and global corollaries**:
   - `ODE.IsRelaxationOscillatorOn.exists_limitCycle_and_slowManifold`: simultaneously provides
     the relaxation limit cycle `γ ε`, local uniqueness, Hausdorff convergence, forward invariance
     and orbital attraction for arbitrary global forward solutions on `univ` starting in `U`, and
     the $O(\varepsilon^{2/3})$ slow-manifold graph parameterization on a common threshold `ε₀ > 0`.
   - `ODE.IsRelaxationOscillator.exists_limitCycle`: global specialization (`I = univ`, `J = univ`)
     for any open neighborhood `W` of `singularCycleClosure φ xA xm xM xC`.
2. **Positive time rescaling**:
   - `ODE.krupaSzmolyan_rescaled`: transfers limit-cycle existence, minimal period `T ε / α`,
     Hausdorff convergence, uniqueness in `U`, orbital attraction, and rescaled slow-branch times
     `tᵢ / α` to positively scaled slow-fast vector fields `α • slowFastField ε f g` (`0 < α`).
3. **Asymptotic period integral decomposition**:
   - `ODE.krupaSzmolyan_period_integral_approx`: shrinks `ε₀ > 0` by compactness of `[xA, xm]` and
     `[xM, xC]` so the perturbed graphs stay inside the non-vanishing slow-flow regions, expressing
     `t₂ - t₁` and `t₄ - t₃` as exact interval integrals over `[xA, xm]` and `[xC, xM]` with
     strictly positive remainder `0 < T ε - ((t₂ - t₁) + (t₄ - t₃)) ≤ C_rem * ε ^ (2 / 3)`.
4. **Concrete positive-orthant witness**:
   - `ODE.shiftedCubic_exists_relaxationLimitCycle`: non-vacuous relaxation limit cycle inside
     `Ioi 0 ×ˢ Ioi 0` for the mass-action shifted cubic system `shiftedCubic_crn_setupOn`.

## Main declarations

- `ODE.IsRelaxationOscillatorOn.exists_limitCycle_and_slowManifold`,
  `ODE.IsRelaxationOscillator.exists_limitCycle`,
  `ODE.krupaSzmolyan_rescaled`,
  `ODE.krupaSzmolyan_period_integral_approx`,
  `ODE.shiftedCubic_exists_relaxationLimitCycle`.
-/

public section

open Filter Matrix Metric Set Topology
open scoped ContDiff NNReal

namespace ODE

/-! ## 1. Internal Local-Lipschitz and Forward-Uniqueness Helpers -/

section PrivateHelpers

private lemma locallyLipschitzOn_of_isOpen_contDiffOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E} {v : E → F} (hW : IsOpen W) (hv : ContDiffOn ℝ 1 v W) :
    LocallyLipschitzOn W v := by
  intro p hp
  obtain ⟨K, t, ht, hft⟩ := (hv.contDiffAt (hW.mem_nhds hp)).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hft⟩

private lemma IsRelaxationOscillatorOn.contDiffOn_slowFastField
    {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    {W : Set (ℝ × ℝ)} (hW_sub : W ⊆ I ×ˢ J) (ε : ℝ) :
    ContDiffOn ℝ 1 (slowFastField ε f g) W := by
  have hf1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ f p.1 p.2 / ε) W :=
    ((h.smooth_f.mono hW_sub).div_const ε).of_le (by simp)
  have hg1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2) W :=
    (h.smooth_g.mono hW_sub).of_le (by simp)
  exact hf1.prodMk hg1

private lemma eqOn_Ici_of_globalForwardODESol_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {W : Set E} {p₀ : E} {z z_W : ℝ → E}
    (hW_open : IsOpen W) (hv : LocallyLipschitzOn W v)
    (hzW : IsGlobalForwardODESol v W p₀ z_W)
    (hz : IsGlobalForwardODESol v univ p₀ z) :
    EqOn z z_W (Ici 0) := by
  intro T (hT : 0 ≤ T)
  by_contra hne
  let B : Set ℝ := {t ∈ Icc 0 T | z t ≠ z_W t}
  have hT_mem : T ∈ B := ⟨⟨hT, le_rfl⟩, hne⟩
  have hB_ne : B.Nonempty := ⟨T, hT_mem⟩
  have hB_bdd : BddBelow B := ⟨0, fun t ht ↦ ht.1.1⟩
  set t₀ : ℝ := sInf B
  have ht₀_nonneg : 0 ≤ t₀ := le_csInf hB_ne fun t ht ↦ ht.1.1
  have ht₀_le_T : t₀ ≤ T := csInf_le hB_bdd hT_mem
  have heq_lt : ∀ s ∈ Ico 0 t₀, z s = z_W s := fun s hs ↦ by
    by_contra hs_ne
    have hs_mem : s ∈ B := ⟨⟨hs.1, hs.2.le.trans ht₀_le_T⟩, hs_ne⟩
    exact hs.2.not_ge (csInf_le hB_bdd hs_mem)
  have hz_cont : ContinuousOn z (Icc 0 T) := (hz.restrict_Icc hT).continuousOn
  have hzW_cont : ContinuousOn z_W (Icc 0 T) := (hzW.restrict_Icc hT).continuousOn
  have ht₀_eq : z t₀ = z_W t₀ := by
    rcases ht₀_nonneg.eq_or_lt with hzero | hpos
    · rw [← hzero, hz.apply_zero, hzW.apply_zero]
    · have hsub : Ioo 0 t₀ ⊆ Icc 0 T :=
        fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht₀_le_T⟩
      have hne_bot : (𝓝[Ioo 0 t₀] t₀).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hpos.ne]
        exact ⟨hpos.le, le_rfl⟩
      have hlim_z : Tendsto z (𝓝[Ioo 0 t₀] t₀) (𝓝 (z t₀)) :=
        (hz_cont.continuousWithinAt ⟨ht₀_nonneg, ht₀_le_T⟩).mono hsub
      have hlim_zW : Tendsto z_W (𝓝[Ioo 0 t₀] t₀) (𝓝 (z_W t₀)) :=
        (hzW_cont.continuousWithinAt ⟨ht₀_nonneg, ht₀_le_T⟩).mono hsub
      have hlim_z' : Tendsto z_W (𝓝[Ioo 0 t₀] t₀) (𝓝 (z t₀)) :=
        hlim_z.congr' (eventuallyEq_nhdsWithin_iff.mpr <|
          Filter.Eventually.of_forall fun s hs ↦ heq_lt s ⟨hs.1.le, hs.2⟩)
      exact tendsto_nhds_unique hlim_z' hlim_zW
  have ht₀_lt_T : t₀ < T := lt_of_le_of_ne ht₀_le_T fun heq ↦ hne (heq ▸ ht₀_eq)
  have hz_t₀_mem : z t₀ ∈ W := ht₀_eq.symm ▸ hzW.mem_domain ht₀_nonneg
  have hpre : z ⁻¹' W ∈ 𝓝[Icc 0 T] t₀ :=
    (hz_cont.continuousWithinAt ⟨ht₀_nonneg, ht₀_le_T⟩).preimage_mem_nhdsWithin
      (hW_open.mem_nhds hz_t₀_mem)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp hpre
  set δ : ℝ := min (r / 2) (T - t₀)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (sub_pos.mpr ht₀_lt_T)
  have hδ_le : δ ≤ T - t₀ := min_le_right _ _
  have hz_shift_W : ∀ u ∈ Icc 0 δ, z (u + t₀) ∈ W := fun u hu ↦ by
    apply hr_sub
    refine ⟨?_, ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_right, abs_of_nonneg hu.1]
    exact hu.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_pos))
  have hx₁_univ : IsLocalForwardODESol v univ (z t₀) δ (fun u ↦ z (u + t₀)) :=
    ((hz.restrict_Icc hT).shift ⟨ht₀_nonneg, ht₀_le_T⟩).restrict_Icc hδ_pos.le hδ_le
  have hx₁ : IsLocalForwardODESol v W (z_W t₀) δ (fun u ↦ z (u + t₀)) := by
    rw [isLocalForwardODESol_iff] at hx₁_univ ⊢
    exact ⟨hδ_pos.le, hx₁_univ.2.1.trans ht₀_eq, hz_shift_W, hx₁_univ.2.2.2⟩
  have hx₂ : IsLocalForwardODESol v W (z_W t₀) δ (fun u ↦ z_W (u + t₀)) :=
    ((hzW.restrict_Icc hT).shift ⟨ht₀_nonneg, ht₀_le_T⟩).restrict_Icc hδ_pos.le hδ_le
  have heq_δ := eqOn_Icc_of_locallyLipschitzOn hv hx₁ hx₂
  have hbound : t₀ + δ ≤ t₀ := by
    refine le_csInf hB_ne fun b hb ↦ ?_
    by_contra! hlt_b
    rcases lt_or_ge b t₀ with hlt₀ | hge₀
    · exact hb.2 (heq_lt b ⟨hb.1.1, hlt₀⟩)
    · have hu_mem : b - t₀ ∈ Icc 0 δ := ⟨sub_nonneg.mpr hge₀, by linarith⟩
      have heq_b := heq_δ hu_mem
      dsimp only at heq_b
      rw [sub_add_cancel] at heq_b
      exact hb.2 heq_b
  linarith

end PrivateHelpers

/-! ## 2. Unified Limit-Cycle, Rescaling, Period-Integral, and CRN Corollaries -/

section MainCorollaries

/-- Unified domain-localized Krupa–Szmolyan corollary combining limit-cycle existence, minimal
period, Hausdorff convergence, local uniqueness, orbital attraction (including forward invariance
in `W` for any global forward solution on `univ` starting in `U`), and $O(\varepsilon^{2/3})$
slow-manifold asymptotics on a single threshold `ε₀ > 0`. -/
theorem IsRelaxationOscillatorOn.exists_limitCycle_and_slowManifold
    {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W) (hW_sub : W ⊆ I ×ˢ J)
    (hΓ_sub : singularCycleClosure φ xA xm xM xC ⊆ W) :
    ∃ (U : Set (ℝ × ℝ)) (ε₀ C_psi C_rem : ℝ) (γ : ℝ → ℝ → ℝ × ℝ) (T : ℝ → ℝ)
      (ψ₁ ψ₂ : ℝ → ℝ → ℝ),
      IsOpen U ∧
      singularCycleClosure φ xA xm xM xC ⊆ U ∧
      U ⊆ W ∧
      0 < ε₀ ∧ 0 < C_psi ∧ 0 < C_rem ∧
      Tendsto
        (fun ε ↦ Metric.hausdorffDist (range (γ ε)) (singularCycleClosure φ xA xm xM xC))
        (𝓝[>] 0) (𝓝 0) ∧
      ∀ ε ∈ Ioo 0 ε₀,
        IsPlanarPeriodicOrbit (slowFastField ε f g) (T ε) (γ ε) ∧
        (∀ τ ∈ Ioo 0 (T ε), γ ε τ ≠ γ ε 0) ∧
        range (γ ε) ⊆ U ∧
        (∀ (T' : ℝ) (γ' : ℝ → ℝ × ℝ),
          IsPlanarPeriodicOrbit (slowFastField ε f g) T' γ' →
          range γ' ⊆ U → range γ' = range (γ ε)) ∧
        (∀ p₀ ∈ U, ∃ z : ℝ → ℝ × ℝ,
          IsGlobalForwardODESol (slowFastField ε f g) W p₀ z ∧
          Tendsto (fun t ↦ Metric.infDist (z t) (range (γ ε))) atTop (𝓝 0)) ∧
        (∀ (p₀ : ℝ × ℝ) (z : ℝ → ℝ × ℝ),
          p₀ ∈ U →
          IsGlobalForwardODESol (slowFastField ε f g) univ p₀ z →
          (∀ t ≥ 0, z t ∈ W) ∧
          Tendsto (fun t ↦ Metric.infDist (z t) (range (γ ε))) atTop (𝓝 0)) ∧
        ContDiff ℝ 1 (fun x ↦ ψ₁ x ε) ∧
        ContDiff ℝ 1 (fun x ↦ ψ₂ x ε) ∧
        (∀ x : ℝ, 0 < ψ₁ x ε ∧ ψ₁ x ε ≤ C_psi * ε ^ ((2 : ℝ) / 3)) ∧
        (∀ x : ℝ, 0 < ψ₂ x ε ∧ ψ₂ x ε ≤ C_psi * ε ^ ((2 : ℝ) / 3)) ∧
        ∃ t₁ t₂ t₃ t₄ : ℝ,
          t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₄ ∧ t₄ < t₁ + T ε ∧
          (γ ε t₁).1 = xA ∧ (γ ε t₂).1 = xm ∧ (γ ε t₃).1 = xC ∧ (γ ε t₄).1 = xM ∧
          T ε - ((t₂ - t₁) + (t₄ - t₃)) ≤ C_rem * ε ^ ((2 : ℝ) / 3) ∧
          (∀ t ∈ Icc t₁ t₂,
            (γ ε t).1 ∈ Icc xA xm ∧ (γ ε t).2 = φ (γ ε t).1 - ψ₁ (γ ε t).1 ε) ∧
          (∀ t ∈ Icc t₃ t₄,
            (γ ε t).1 ∈ Icc xM xC ∧ (γ ε t).2 = φ (γ ε t).1 + ψ₂ (γ ε t).1 ε) := by
  obtain ⟨U, ε_lc, γ, T, hU_open, hΓ_U, hU_W, hε_lc, hhaus, hlc⟩ :=
    krupaSzmolyan_exists_limitCycle h hW_open hW_sub hΓ_sub
  have hper_ev : ∀ᶠ ε in 𝓝[>] 0,
      IsPlanarPeriodicOrbit (slowFastField ε f g) (T ε) (γ ε) ∧
      (∀ τ ∈ Ioo 0 (T ε), γ ε τ ≠ γ ε 0) ∧
      range (γ ε) ⊆ I ×ˢ J := by
    filter_upwards [Ioo_mem_nhdsGT hε_lc] with ε hε
    obtain ⟨hp1, hp2, hp3, _, _⟩ := hlc ε hε
    exact ⟨hp1, hp2, hp3.trans (hU_W.trans hW_sub)⟩
  obtain ⟨ε₁, C_psi, C_rem, ψ₁, ψ₂, hε₁, hC_psi, hC_rem, hsm⟩ :=
    krupaSzmolyan_slowManifold_asymptotics h hper_ev hhaus
  refine ⟨U, min ε_lc ε₁, C_psi, C_rem, γ, T, ψ₁, ψ₂,
    hU_open, hΓ_U, hU_W, lt_min hε_lc hε₁, hC_psi, hC_rem, hhaus, fun ε hε ↦ ?_⟩
  have hε_lc_mem : ε ∈ Ioo 0 ε_lc := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hε₁_mem : ε ∈ Ioo 0 ε₁ := ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  obtain ⟨hper, hmin, hrng, huniq, hattr⟩ := hlc ε hε_lc_mem
  obtain ⟨hc1, hc2, hb1, hb2, t₁, t₂, t₃, t₄, hsmono, hends, hrem, hleft, hright⟩ :=
    hsm ε hε₁_mem
  have hlip : LocallyLipschitzOn W (slowFastField ε f g) :=
    locallyLipschitzOn_of_isOpen_contDiffOn hW_open (h.contDiffOn_slowFastField hW_sub ε)
  have hattr_univ : ∀ (p₀ : ℝ × ℝ) (z : ℝ → ℝ × ℝ),
      p₀ ∈ U → IsGlobalForwardODESol (slowFastField ε f g) univ p₀ z →
      (∀ t ≥ 0, z t ∈ W) ∧
      Tendsto (fun t ↦ Metric.infDist (z t) (range (γ ε))) atTop (𝓝 0) := by
    intro p₀ z hp₀ hz
    obtain ⟨z_W, hzW, hlimW⟩ := hattr p₀ hp₀
    have heq := eqOn_Ici_of_globalForwardODESol_open hW_open hlip hzW hz
    refine ⟨fun t ht ↦ heq ht ▸ hzW.mem_domain ht, ?_⟩
    refine hlimW.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    rw [heq ht]
  have ht12 : t₁ < t₂ := hsmono (show (0 : Fin 5) < 1 by decide)
  have ht23 : t₂ < t₃ := hsmono (show (1 : Fin 5) < 2 by decide)
  have ht34 : t₃ < t₄ := hsmono (show (2 : Fin 5) < 3 by decide)
  have ht41 : t₄ < t₁ + T ε := hsmono (show (3 : Fin 5) < 4 by decide)
  have hx1 : (γ ε t₁).1 = xA := congrFun hends 0
  have hx2 : (γ ε t₂).1 = xm := congrFun hends 1
  have hx3 : (γ ε t₃).1 = xC := congrFun hends 2
  have hx4 : (γ ε t₄).1 = xM := congrFun hends 3
  exact ⟨hper, hmin, hrng, huniq, hattr, hattr_univ, hc1, hc2, hb1, hb2,
    t₁, t₂, t₃, t₄, ht12, ht23, ht34, ht41, hx1, hx2, hx3, hx4, hrem, hleft, hright⟩

/-- Global specialization (`I = univ`, `J = univ`) of the Krupa–Szmolyan limit-cycle theorem for
any `IsRelaxationOscillator` and any open neighborhood `W` of `singularCycleClosure`: every global
forward ODE solution on `univ` starting in `U` stays inside `W` for all `t ≥ 0` and converges to
`range (γ ε)`. -/
theorem IsRelaxationOscillator.exists_limitCycle
    {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    (h : IsRelaxationOscillator f g φ xA xm xM xC)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W)
    (hΓ_sub : singularCycleClosure φ xA xm xM xC ⊆ W) :
    ∃ (U : Set (ℝ × ℝ)) (ε₀ : ℝ) (γ : ℝ → ℝ → ℝ × ℝ) (T : ℝ → ℝ),
      IsOpen U ∧
      singularCycleClosure φ xA xm xM xC ⊆ U ∧
      U ⊆ W ∧
      0 < ε₀ ∧
      Tendsto
        (fun ε ↦ Metric.hausdorffDist (range (γ ε)) (singularCycleClosure φ xA xm xM xC))
        (𝓝[>] 0) (𝓝 0) ∧
      ∀ ε ∈ Ioo 0 ε₀,
        IsPlanarPeriodicOrbit (slowFastField ε f g) (T ε) (γ ε) ∧
        (∀ τ ∈ Ioo 0 (T ε), γ ε τ ≠ γ ε 0) ∧
        range (γ ε) ⊆ U ∧
        (∀ (T' : ℝ) (γ' : ℝ → ℝ × ℝ),
          IsPlanarPeriodicOrbit (slowFastField ε f g) T' γ' →
          range γ' ⊆ U → range γ' = range (γ ε)) ∧
        (∀ p₀ ∈ U, ∃ z : ℝ → ℝ × ℝ,
          IsGlobalForwardODESol (slowFastField ε f g) W p₀ z ∧
          Tendsto (fun t ↦ Metric.infDist (z t) (range (γ ε))) atTop (𝓝 0)) ∧
        ∀ (p₀ : ℝ × ℝ) (z : ℝ → ℝ × ℝ),
          p₀ ∈ U →
          IsGlobalForwardODESol (slowFastField ε f g) univ p₀ z →
          (∀ t ≥ 0, z t ∈ W) ∧
          Tendsto (fun t ↦ Metric.infDist (z t) (range (γ ε))) atTop (𝓝 0) := by
  obtain ⟨U, ε₀, _, _, γ, T, _, _, hU_open, hΓ_U, hU_W, hε₀, _, _, hhaus, hall⟩ :=
    h.toOn.exists_limitCycle_and_slowManifold hW_open
      (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩) hΓ_sub
  refine ⟨U, ε₀, γ, T, hU_open, hΓ_U, hU_W, hε₀, hhaus, fun ε hε ↦ ?_⟩
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, _⟩ := hall ε hε
  exact ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩

/-- Positive time-rescaling corollary for `α • slowFastField ε f g` (`0 < α`), producing the
rescaled relaxation limit cycle `γ_α ε t = γ ε (α * t)` with minimal period `T_α ε = T ε / α`,
Hausdorff convergence, uniqueness in `U`, orbital attraction, and rescaled slow-branch times. -/
theorem krupaSzmolyan_rescaled
    {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC α : ℝ}
    (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC) (hα : 0 < α)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W) (hW_sub : W ⊆ I ×ˢ J)
    (hΓ_sub : singularCycleClosure φ xA xm xM xC ⊆ W) :
    ∃ (U : Set (ℝ × ℝ)) (ε₀ C_psi C_rem : ℝ) (γ_α : ℝ → ℝ → ℝ × ℝ) (T_α : ℝ → ℝ)
      (ψ₁ ψ₂ : ℝ → ℝ → ℝ),
      IsOpen U ∧
      singularCycleClosure φ xA xm xM xC ⊆ U ∧
      U ⊆ W ∧
      0 < ε₀ ∧ 0 < C_psi ∧ 0 < C_rem ∧
      Tendsto
        (fun ε ↦ Metric.hausdorffDist (range (γ_α ε)) (singularCycleClosure φ xA xm xM xC))
        (𝓝[>] 0) (𝓝 0) ∧
      ∀ ε ∈ Ioo 0 ε₀,
        IsPlanarPeriodicOrbit (α • slowFastField ε f g) (T_α ε) (γ_α ε) ∧
        (∀ τ ∈ Ioo 0 (T_α ε), γ_α ε τ ≠ γ_α ε 0) ∧
        range (γ_α ε) ⊆ U ∧
        (∀ (T' : ℝ) (γ' : ℝ → ℝ × ℝ),
          IsPlanarPeriodicOrbit (α • slowFastField ε f g) T' γ' →
          range γ' ⊆ U → range γ' = range (γ_α ε)) ∧
        (∀ p₀ ∈ U, ∃ z : ℝ → ℝ × ℝ,
          IsGlobalForwardODESol (α • slowFastField ε f g) W p₀ z ∧
          Tendsto (fun t ↦ Metric.infDist (z t) (range (γ_α ε))) atTop (𝓝 0)) ∧
        (∀ (p₀ : ℝ × ℝ) (z : ℝ → ℝ × ℝ),
          p₀ ∈ U →
          IsGlobalForwardODESol (α • slowFastField ε f g) univ p₀ z →
          (∀ t ≥ 0, z t ∈ W) ∧
          Tendsto (fun t ↦ Metric.infDist (z t) (range (γ_α ε))) atTop (𝓝 0)) ∧
        ContDiff ℝ 1 (fun x ↦ ψ₁ x ε) ∧
        ContDiff ℝ 1 (fun x ↦ ψ₂ x ε) ∧
        (∀ x : ℝ, 0 < ψ₁ x ε ∧ ψ₁ x ε ≤ C_psi * ε ^ ((2 : ℝ) / 3)) ∧
        (∀ x : ℝ, 0 < ψ₂ x ε ∧ ψ₂ x ε ≤ C_psi * ε ^ ((2 : ℝ) / 3)) ∧
        ∃ τ₁ τ₂ τ₃ τ₄ : ℝ,
          τ₁ < τ₂ ∧ τ₂ < τ₃ ∧ τ₃ < τ₄ ∧ τ₄ < τ₁ + T_α ε ∧
          (γ_α ε τ₁).1 = xA ∧ (γ_α ε τ₂).1 = xm ∧
          (γ_α ε τ₃).1 = xC ∧ (γ_α ε τ₄).1 = xM ∧
          T_α ε - ((τ₂ - τ₁) + (τ₄ - τ₃)) ≤ (C_rem / α) * ε ^ ((2 : ℝ) / 3) ∧
          (∀ τ ∈ Icc τ₁ τ₂,
            (γ_α ε τ).1 ∈ Icc xA xm ∧ (γ_α ε τ).2 = φ (γ_α ε τ).1 - ψ₁ (γ_α ε τ).1 ε) ∧
          (∀ τ ∈ Icc τ₃ τ₄,
            (γ_α ε τ).1 ∈ Icc xM xC ∧ (γ_α ε τ).2 = φ (γ_α ε τ).1 + ψ₂ (γ_α ε τ).1 ε) := by
  obtain ⟨U, ε₀, C_psi, C_rem, γ, T, ψ₁, ψ₂,
      hU_open, hΓ_U, hU_W, hε₀, hC_psi, hC_rem, hhaus, hall⟩ :=
    h.exists_limitCycle_and_slowManifold hW_open hW_sub hΓ_sub
  let γ_α : ℝ → ℝ → ℝ × ℝ := fun ε t ↦ γ ε (α * t)
  let T_α : ℝ → ℝ := fun ε ↦ T ε / α
  have hrng_eq : ∀ ε : ℝ, range (γ_α ε) = range (γ ε) := fun ε ↦ by
    ext p
    simp only [γ_α, mem_range]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨α * t, ht⟩, fun ⟨s, hs⟩ ↦ ⟨s / α, by rw [mul_div_cancel₀ s hα.ne', hs]⟩⟩
  have hhaus_α : Tendsto
      (fun ε ↦ Metric.hausdorffDist (range (γ_α ε)) (singularCycleClosure φ xA xm xM xC))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [hrng_eq] using hhaus
  refine ⟨U, ε₀, C_psi, C_rem, γ_α, T_α, ψ₁, ψ₂,
    hU_open, hΓ_U, hU_W, hε₀, hC_psi, hC_rem, hhaus_α, fun ε hε ↦ ?_⟩
  obtain ⟨hper, hmin, hrng, huniq, hattr, _, hc1, hc2, hb1, hb2,
      t₁, t₂, t₃, t₄, ht12, ht23, ht34, ht41, hx1, hx2, hx3, hx4, hrem, hleft, hright⟩ :=
    hall ε hε
  rw [isPlanarPeriodicOrbit_iff] at hper
  rcases hper with ⟨hT_pos, hγ_per, hγ_deriv, hγ_nonconst⟩
  have hper_α : IsPlanarPeriodicOrbit (α • slowFastField ε f g) (T_α ε) (γ_α ε) := by
    rw [isPlanarPeriodicOrbit_iff]
    refine ⟨div_pos hT_pos hα, ?_, ?_, ?_⟩
    · intro t
      dsimp only [γ_α, T_α]
      rw [mul_add, mul_div_cancel₀ _ hα.ne']
      exact hγ_per (α * t)
    · intro t
      have hm : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
        simpa using (hasDerivAt_id t).const_mul α
      exact (hγ_deriv (α * t)).scomp t hm
    · intro hconst
      apply hγ_nonconst
      intro s
      have hs := hconst (s / α)
      dsimp only [γ_α] at hs
      rwa [mul_div_cancel₀ s hα.ne', mul_zero] at hs
  have hmin_α : ∀ τ ∈ Ioo 0 (T_α ε), γ_α ε τ ≠ γ_α ε 0 := by
    intro τ hτ
    dsimp only [γ_α]
    rw [mul_zero]
    refine hmin (α * τ) ⟨mul_pos hα hτ.1, ?_⟩
    exact (lt_div_iff₀' hα).mp hτ.2
  have huniq_α : ∀ (T' : ℝ) (γ' : ℝ → ℝ × ℝ),
      IsPlanarPeriodicOrbit (α • slowFastField ε f g) T' γ' →
      range γ' ⊆ U → range γ' = range (γ_α ε) := by
    intro T' γ' hper' hrng'
    rw [isPlanarPeriodicOrbit_iff] at hper'
    rcases hper' with ⟨hT'_pos, hγ'_per, hγ'_deriv, hγ'_nonconst⟩
    let γ'' : ℝ → ℝ × ℝ := fun s ↦ γ' (s / α)
    have hrng'' : range γ'' = range γ' := by
      ext p
      simp only [γ'', mem_range]
      exact ⟨fun ⟨s, hs⟩ ↦ ⟨s / α, hs⟩,
        fun ⟨t, ht⟩ ↦ ⟨α * t, by rw [mul_div_cancel_left₀ t hα.ne', ht]⟩⟩
    have hper'' : IsPlanarPeriodicOrbit (slowFastField ε f g) (α * T') γ'' := by
      rw [isPlanarPeriodicOrbit_iff]
      refine ⟨mul_pos hα hT'_pos, ?_, ?_, ?_⟩
      · intro s
        dsimp only [γ'']
        rw [add_div, mul_div_cancel_left₀ T' hα.ne']
        exact hγ'_per (s / α)
      · intro s
        have hd : HasDerivAt (fun u : ℝ ↦ u / α) α⁻¹ s := by
          simpa using (hasDerivAt_id s).div_const α
        have hc := (hγ'_deriv (s / α)).scomp s hd
        rw [Pi.smul_apply, smul_smul, inv_mul_cancel₀ hα.ne', one_smul] at hc
        exact hc
      · intro hconst
        apply hγ'_nonconst
        intro t
        have ht := hconst (α * t)
        dsimp only [γ''] at ht
        rwa [mul_div_cancel_left₀ t hα.ne', zero_div] at ht
    rw [← hrng'', hrng_eq, huniq (α * T') γ'' hper'' (hrng''.symm ▸ hrng')]
  have hattr_α : ∀ p₀ ∈ U, ∃ z : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol (α • slowFastField ε f g) W p₀ z ∧
      Tendsto (fun t ↦ Metric.infDist (z t) (range (γ_α ε))) atTop (𝓝 0) := by
    intro p₀ hp₀
    obtain ⟨z_W, hzW, hlimW⟩ := hattr p₀ hp₀
    refine ⟨fun t ↦ z_W (α * t), ?_, ?_⟩
    · rw [isGlobalForwardODESol_iff]
      refine ⟨by simp [hzW.apply_zero], fun t ht ↦ hzW.mem_domain (mul_nonneg hα.le ht),
        fun t ht ↦ ?_⟩
      have hm : HasDerivWithinAt (fun s : ℝ ↦ α * s) α (Ici 0) t := by
        simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul α
      exact (hzW.hasDerivWithinAt (mul_nonneg hα.le ht)).scomp t hm
        (fun s hs ↦ mul_nonneg hα.le hs)
    · rw [hrng_eq]
      exact hlimW.comp (Filter.tendsto_id.const_mul_atTop hα)
  have hlip_α : LocallyLipschitzOn W (α • slowFastField ε f g) :=
    locallyLipschitzOn_of_isOpen_contDiffOn hW_open
      ((h.contDiffOn_slowFastField hW_sub ε).const_smul α)
  have hattr_univ_α : ∀ (p₀ : ℝ × ℝ) (z : ℝ → ℝ × ℝ),
      p₀ ∈ U → IsGlobalForwardODESol (α • slowFastField ε f g) univ p₀ z →
      (∀ t ≥ 0, z t ∈ W) ∧
      Tendsto (fun t ↦ Metric.infDist (z t) (range (γ_α ε))) atTop (𝓝 0) := by
    intro p₀ z hp₀ hz
    obtain ⟨z_W, hzW, hlimW⟩ := hattr_α p₀ hp₀
    have heq := eqOn_Ici_of_globalForwardODESol_open hW_open hlip_α hzW hz
    refine ⟨fun t ht ↦ heq ht ▸ hzW.mem_domain ht, hlimW.congr' ?_⟩
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    rw [heq ht]
  refine ⟨hper_α, hmin_α, (hrng_eq ε).symm ▸ hrng, huniq_α, hattr_α, hattr_univ_α,
    hc1, hc2, hb1, hb2, t₁ / α, t₂ / α, t₃ / α, t₄ / α,
    div_lt_div_of_pos_right ht12 hα,
    div_lt_div_of_pos_right ht23 hα,
    div_lt_div_of_pos_right ht34 hα,
    by rw [← add_div]; exact div_lt_div_of_pos_right ht41 hα,
    by dsimp only [γ_α]; rwa [mul_div_cancel₀ _ hα.ne'],
    by dsimp only [γ_α]; rwa [mul_div_cancel₀ _ hα.ne'],
    by dsimp only [γ_α]; rwa [mul_div_cancel₀ _ hα.ne'],
    by dsimp only [γ_α]; rwa [mul_div_cancel₀ _ hα.ne'],
    ?_, ?_, ?_⟩
  · dsimp only [T_α]
    have heq_rem : T ε / α - ((t₂ / α - t₁ / α) + (t₄ / α - t₃ / α)) =
        (T ε - ((t₂ - t₁) + (t₄ - t₃))) / α := by ring
    rw [heq_rem, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hrem hα.le
  · intro τ hτ
    refine hleft (α * τ) ⟨?_, ?_⟩
    · exact (div_le_iff₀' hα).mp hτ.1
    · exact (le_div_iff₀' hα).mp hτ.2
  · intro τ hτ
    refine hright (α * τ) ⟨?_, ?_⟩
    · exact (div_le_iff₀' hα).mp hτ.1
    · exact (le_div_iff₀' hα).mp hτ.2

/-- Asymptotic slow-fast period integral decomposition: shrinking `ε₀ > 0` by compactness of
`[xA, xm]` and `[xM, xC]` ensures `g(x, φ(x) - ψ₁(x, ε)) < 0` on `[xA, xm]` and
`0 < g(x, φ(x) + ψ₂(x, ε))` on `[xM, xC]`, yielding exact interval-integral formulas for the
slow-branch traversal times `t₂ - t₁` and `t₄ - t₃` with positive $O(\varepsilon^{2/3})$ jump
remainder. -/
theorem krupaSzmolyan_period_integral_approx
    {I J : Set ℝ} {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    (h : IsRelaxationOscillatorOn I J f g φ xA xm xM xC)
    {W : Set (ℝ × ℝ)} (hW_open : IsOpen W) (hW_sub : W ⊆ I ×ˢ J)
    (hΓ_sub : singularCycleClosure φ xA xm xM xC ⊆ W) :
    ∃ (U : Set (ℝ × ℝ)) (ε₀ C_psi C_rem : ℝ) (γ : ℝ → ℝ → ℝ × ℝ) (T : ℝ → ℝ)
      (ψ₁ ψ₂ : ℝ → ℝ → ℝ),
      IsOpen U ∧
      singularCycleClosure φ xA xm xM xC ⊆ U ∧
      U ⊆ W ∧
      0 < ε₀ ∧ 0 < C_psi ∧ 0 < C_rem ∧
      Tendsto
        (fun ε ↦ Metric.hausdorffDist (range (γ ε)) (singularCycleClosure φ xA xm xM xC))
        (𝓝[>] 0) (𝓝 0) ∧
      ∀ ε ∈ Ioo 0 ε₀,
        IsPlanarPeriodicOrbit (slowFastField ε f g) (T ε) (γ ε) ∧
        (∀ τ ∈ Ioo 0 (T ε), γ ε τ ≠ γ ε 0) ∧
        range (γ ε) ⊆ U ∧
        ContDiff ℝ 1 (fun x ↦ ψ₁ x ε) ∧
        ContDiff ℝ 1 (fun x ↦ ψ₂ x ε) ∧
        (∀ x : ℝ, 0 < ψ₁ x ε ∧ ψ₁ x ε ≤ C_psi * ε ^ ((2 : ℝ) / 3)) ∧
        (∀ x : ℝ, 0 < ψ₂ x ε ∧ ψ₂ x ε ≤ C_psi * ε ^ ((2 : ℝ) / 3)) ∧
        (∀ x ∈ Icc xA xm, g x (φ x - ψ₁ x ε) < 0) ∧
        (∀ x ∈ Icc xM xC, 0 < g x (φ x + ψ₂ x ε)) ∧
        ∃ t₁ t₂ t₃ t₄ : ℝ,
          t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₄ ∧ t₄ < t₁ + T ε ∧
          (γ ε t₁).1 = xA ∧ (γ ε t₂).1 = xm ∧ (γ ε t₃).1 = xC ∧ (γ ε t₄).1 = xM ∧
          t₂ - t₁ = ∫ u in xA..xm,
            (deriv φ u - deriv (fun s ↦ ψ₁ s ε) u) / g u (φ u - ψ₁ u ε) ∧
          t₄ - t₃ = ∫ u in xC..xM,
            (deriv φ u + deriv (fun s ↦ ψ₂ s ε) u) / g u (φ u + ψ₂ u ε) ∧
          0 < T ε - ((t₂ - t₁) + (t₄ - t₃)) ∧
          T ε - ((t₂ - t₁) + (t₄ - t₃)) ≤ C_rem * ε ^ ((2 : ℝ) / 3) := by
  obtain ⟨U, ε_base, C_psi, C_rem, γ, T, ψ₁, ψ₂,
      hU_open, hΓ_U, hU_W, hε_base, hC_psi, hC_rem, hhaus, hall⟩ :=
    h.exists_limitCycle_and_slowManifold hW_open hW_sub hΓ_sub
  have hI_left : Icc xA xm ⊆ I := fun x hx ↦ h.mem_I_of_Icc_left hx.1 hx.2
  have hI_right : Icc xM xC ⊆ I := fun x hx ↦ h.mem_I_of_Icc_right hx.1 hx.2
  let K₁ : Set (ℝ × ℝ) := (fun x ↦ (x, φ x)) '' Icc xA xm
  let K₂ : Set (ℝ × ℝ) := (fun x ↦ (x, φ x)) '' Icc xM xC
  have hK₁_comp : IsCompact K₁ :=
    isCompact_Icc.image_of_continuousOn
      (continuousOn_id.prodMk (h.continuousOn_phi.mono hI_left))
  have hK₂_comp : IsCompact K₂ :=
    isCompact_Icc.image_of_continuousOn
      (continuousOn_id.prodMk (h.continuousOn_phi.mono hI_right))
  let Ω₁ : Set (ℝ × ℝ) := (I ×ˢ J) ∩ (fun p : ℝ × ℝ ↦ g p.1 p.2) ⁻¹' Iio 0
  let Ω₂ : Set (ℝ × ℝ) := (I ×ˢ J) ∩ (fun p : ℝ × ℝ ↦ g p.1 p.2) ⁻¹' Ioi 0
  have hΩ₁_open : IsOpen Ω₁ :=
    h.smooth_g.continuousOn.isOpen_inter_preimage (h.open_I.prod h.open_J) isOpen_Iio
  have hΩ₂_open : IsOpen Ω₂ :=
    h.smooth_g.continuousOn.isOpen_inter_preimage (h.open_I.prod h.open_J) isOpen_Ioi
  have hK₁_sub : K₁ ⊆ Ω₁ := by
    rintro _ ⟨x, hx, rfl⟩
    have hxI := hI_left hx
    exact ⟨⟨hxI, h.phi_mem_J x hxI⟩, h.g_neg_le_xm hxI hx.2⟩
  have hK₂_sub : K₂ ⊆ Ω₂ := by
    rintro _ ⟨x, hx, rfl⟩
    have hxI := hI_right hx
    exact ⟨⟨hxI, h.phi_mem_J x hxI⟩, h.g_pos_ge_xM hxI hx.1⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := hK₁_comp.exists_thickening_subset_open hΩ₁_open hK₁_sub
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := hK₂_comp.exists_thickening_subset_open hΩ₂_open hK₂_sub
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  let ε₂ : ℝ := (δ / C_psi) ^ ((3 : ℝ) / 2)
  have hε₂_pos : 0 < ε₂ := Real.rpow_pos_of_pos (div_pos hδ_pos hC_psi) _
  let ε₀ : ℝ := min ε_base ε₂
  have hε₀_pos : 0 < ε₀ := lt_min hε_base hε₂_pos
  refine ⟨U, ε₀, C_psi, C_rem, γ, T, ψ₁, ψ₂,
    hU_open, hΓ_U, hU_W, hε₀_pos, hC_psi, hC_rem, hhaus, fun ε hε ↦ ?_⟩
  have hε_base_mem : ε ∈ Ioo 0 ε_base := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hε_lt_ε₂ : ε < ε₂ := hε.2.trans_le (min_le_right _ _)
  have hbound_δ : C_psi * ε ^ ((2 : ℝ) / 3) < δ := by
    have hrpow : ε ^ ((2 : ℝ) / 3) < ε₂ ^ ((2 : ℝ) / 3) :=
      Real.rpow_lt_rpow hε.1.le hε_lt_ε₂ (by norm_num)
    have hpow_eq : ε₂ ^ ((2 : ℝ) / 3) = δ / C_psi := by
      dsimp only [ε₂]
      rw [← Real.rpow_mul (div_pos hδ_pos hC_psi).le]
      norm_num
    rw [hpow_eq] at hrpow
    exact (lt_div_iff₀' hC_psi).mp hrpow
  obtain ⟨hper, hmin, hrng, _, _, _, hc1, hc2, hb1, hb2,
      t₁, t₂, t₃, t₄, ht12, ht23, ht34, ht41, hx1, hx2, hx3, hx4, hrem, hleft, hright⟩ :=
    hall ε hε_base_mem
  have hg_left : ∀ x ∈ Icc xA xm,
      (x, φ x - ψ₁ x ε) ∈ I ×ˢ J ∧ g x (φ x - ψ₁ x ε) < 0 := by
    intro x hx
    have hmem_th : (x, φ x - ψ₁ x ε) ∈ Metric.thickening δ₁ K₁ := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(x, φ x), mem_image_of_mem _ hx, ?_⟩
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      have h1 := (hb1 x).1
      have h2 := (hb1 x).2
      have hlt : |φ x - ψ₁ x ε - φ x| < δ₁ := by
        rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos h1]
        exact h2.trans_lt (hbound_δ.trans_le (min_le_left _ _))
      exact max_lt hδ₁_pos hlt
    exact hδ₁_sub hmem_th
  have hg_right : ∀ x ∈ Icc xM xC,
      (x, φ x + ψ₂ x ε) ∈ I ×ˢ J ∧ 0 < g x (φ x + ψ₂ x ε) := by
    intro x hx
    have hmem_th : (x, φ x + ψ₂ x ε) ∈ Metric.thickening δ₂ K₂ := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(x, φ x), mem_image_of_mem _ hx, ?_⟩
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      have h1 := (hb2 x).1
      have h2 := (hb2 x).2
      have hlt : |φ x + ψ₂ x ε - φ x| < δ₂ := by
        rw [add_sub_cancel_left, abs_of_pos h1]
        exact h2.trans_lt (hbound_δ.trans_le (min_le_right _ _))
      exact max_lt hδ₂_pos hlt
    exact hδ₂_sub hmem_th
  have hper_copy := hper
  rw [isPlanarPeriodicOrbit_iff] at hper_copy
  rcases hper_copy with ⟨_, _, hγ_deriv, _⟩
  have hγ_cont : Continuous (γ ε) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hγ_deriv t).continuousAt
  have hγ_IJ : ∀ t : ℝ, γ ε t ∈ I ×ˢ J :=
    fun t ↦ (hrng.trans (hU_W.trans hW_sub)) (mem_range_self t)
  have hf_cont : Continuous (fun t ↦ f (γ ε t).1 (γ ε t).2 / ε) :=
    (h.smooth_f.continuousOn.comp_continuous hγ_cont hγ_IJ).div_const ε
  have himg_left : (Prod.fst ∘ γ ε) '' Icc t₁ t₂ ⊆ Icc xA xm := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hleft t ht).1
  have himg_right : (Prod.fst ∘ γ ε) '' Icc t₃ t₄ ⊆ Icc xM xC := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hright t ht).1
  have hquot_left : ContinuousOn
      (fun u ↦ (deriv φ u - deriv (fun s ↦ ψ₁ s ε) u) / g u (φ u - ψ₁ u ε)) (Icc xA xm) := by
    have hnum : ContinuousOn (fun u ↦ deriv φ u - deriv (fun s ↦ ψ₁ s ε) u) (Icc xA xm) :=
      (h.continuousOn_deriv_phi.mono hI_left).sub (hc1.continuous_deriv le_rfl).continuousOn
    have hpair : ContinuousOn (fun u ↦ (u, φ u - ψ₁ u ε)) (Icc xA xm) :=
      continuousOn_id.prodMk ((h.continuousOn_phi.mono hI_left).sub hc1.continuous.continuousOn)
    have hden : ContinuousOn (fun u ↦ g u (φ u - ψ₁ u ε)) (Icc xA xm) :=
      h.smooth_g.continuousOn.comp hpair fun u hu ↦ (hg_left u hu).1
    exact hnum.div hden fun u hu ↦ (hg_left u hu).2.ne
  have hquot_right : ContinuousOn
      (fun u ↦ (deriv φ u + deriv (fun s ↦ ψ₂ s ε) u) / g u (φ u + ψ₂ u ε)) (Icc xM xC) := by
    have hnum : ContinuousOn (fun u ↦ deriv φ u + deriv (fun s ↦ ψ₂ s ε) u) (Icc xM xC) :=
      (h.continuousOn_deriv_phi.mono hI_right).add (hc2.continuous_deriv le_rfl).continuousOn
    have hpair : ContinuousOn (fun u ↦ (u, φ u + ψ₂ u ε)) (Icc xM xC) :=
      continuousOn_id.prodMk ((h.continuousOn_phi.mono hI_right).add hc2.continuous.continuousOn)
    have hden : ContinuousOn (fun u ↦ g u (φ u + ψ₂ u ε)) (Icc xM xC) :=
      h.smooth_g.continuousOn.comp hpair fun u hu ↦ (hg_right u hu).1
    exact hnum.div hden fun u hu ↦ (hg_right u hu).2.ne'
  have hint_left : t₂ - t₁ = ∫ u in xA..xm,
      (deriv φ u - deriv (fun s ↦ ψ₁ s ε) u) / g u (φ u - ψ₁ u ε) := by
    have heq := slowFastField_traversal_time_left_eq ht12.le
      (fun t _ ↦ hγ_deriv t) hf_cont.continuousOn
      (fun t ht ↦ (hleft t ht).2)
      (fun u hu ↦ ⟨h.differentiableAt_phi (hI_left (himg_left hu)),
        (hc1.differentiable one_ne_zero) u, (hg_left u (himg_left hu)).2.ne⟩)
      (hquot_left.mono himg_left)
    rw [hx1, hx2] at heq
    exact heq.symm
  have hint_right : t₄ - t₃ = ∫ u in xC..xM,
      (deriv φ u + deriv (fun s ↦ ψ₂ s ε) u) / g u (φ u + ψ₂ u ε) := by
    have heq := slowFastField_traversal_time_right_eq ht34.le
      (fun t _ ↦ hγ_deriv t) hf_cont.continuousOn
      (fun t ht ↦ (hright t ht).2)
      (fun u hu ↦ ⟨h.differentiableAt_phi (hI_right (himg_right hu)),
        (hc2.differentiable one_ne_zero) u, (hg_right u (himg_right hu)).2.ne'⟩)
      (hquot_right.mono himg_right)
    rw [hx3, hx4] at heq
    exact heq.symm
  refine ⟨hper, hmin, hrng, hc1, hc2, hb1, hb2,
    fun x hx ↦ (hg_left x hx).2, fun x hx ↦ (hg_right x hx).2,
    t₁, t₂, t₃, t₄, ht12, ht23, ht34, ht41, hx1, hx2, hx3, hx4,
    hint_left, hint_right, by linarith, hrem⟩

/-- Concrete non-vacuous positive-orthant instantiation: the mass-action shifted cubic system
`shiftedCubic_crn_setupOn` possesses a unique locally attracting relaxation limit cycle strictly
inside `Ioi 0 ×ˢ Ioi 0` converging in Hausdorff distance to
`singularCycleClosure shiftedCubicPhi 1 2 4 5` as `ε → 0⁺`. -/
theorem shiftedCubic_exists_relaxationLimitCycle :
    ∃ (U : Set (ℝ × ℝ)) (ε₀ : ℝ) (γ : ℝ → ℝ → ℝ × ℝ) (T : ℝ → ℝ),
      IsOpen U ∧
      singularCycleClosure shiftedCubicPhi 1 2 4 5 ⊆ U ∧
      U ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∧
      0 < ε₀ ∧
      Tendsto
        (fun ε ↦ Metric.hausdorffDist (range (γ ε))
          (singularCycleClosure shiftedCubicPhi 1 2 4 5))
        (𝓝[>] 0) (𝓝 0) ∧
      ∀ ε ∈ Ioo 0 ε₀,
        IsPlanarPeriodicOrbit
          (slowFastField ε (fun x y ↦ shiftedCubicF x y * x) (fun x y ↦ shiftedCubicG x y * y))
          (T ε) (γ ε) ∧
        (∀ τ ∈ Ioo 0 (T ε), γ ε τ ≠ γ ε 0) ∧
        range (γ ε) ⊆ U ∧
        (∀ (T' : ℝ) (γ' : ℝ → ℝ × ℝ),
          IsPlanarPeriodicOrbit
            (slowFastField ε (fun x y ↦ shiftedCubicF x y * x) (fun x y ↦ shiftedCubicG x y * y))
            T' γ' →
          range γ' ⊆ U → range γ' = range (γ ε)) ∧
        ∀ (p₀ : ℝ × ℝ) (z : ℝ → ℝ × ℝ),
          p₀ ∈ U →
          IsGlobalForwardODESol
            (slowFastField ε (fun x y ↦ shiftedCubicF x y * x) (fun x y ↦ shiftedCubicG x y * y))
            univ p₀ z →
          (∀ t ≥ 0, z t ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∧
          Tendsto (fun t ↦ Metric.infDist (z t) (range (γ ε))) atTop (𝓝 0) := by
  let W : Set (ℝ × ℝ) := Ioo (0 : ℝ) (505 / 100) ×ˢ Ioi (0 : ℝ)
  have hW_pos : W ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := fun p hp ↦ ⟨hp.1.1, hp.2⟩
  obtain ⟨U, ε₀, _, _, γ, T, _, _, hU_open, hΓ_U, hU_W, hε₀, _, _, hhaus, hall⟩ :=
    shiftedCubic_crn_setupOn.exists_limitCycle_and_slowManifold
      (isOpen_Ioo.prod isOpen_Ioi) Subset.rfl shiftedCubic_crn_setupOn.singularCycleClosure_subset
  refine ⟨U, ε₀, γ, T, hU_open, hΓ_U, hU_W.trans hW_pos, hε₀, hhaus, fun ε hε ↦ ?_⟩
  obtain ⟨hp1, hp2, hp3, hp4, _, hp6, _⟩ := hall ε hε
  refine ⟨hp1, hp2, hp3, hp4, fun p₀ z hp₀ hz ↦ ?_⟩
  obtain ⟨hmemW, hlim⟩ := hp6 p₀ z hp₀ hz
  exact ⟨fun t ht ↦ hW_pos (hmemW t ht), hlim⟩

end MainCorollaries

end ODE

end
