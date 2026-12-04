/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.JumpDirichletHeatKernel.ConeRadialMode

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity

/-!
# Initial-Time Limit, Boundary Continuity, and Spatial Decay of Hankel–Weber Cone Flows

For Euclidean dimension `d ≥ 1` and Bessel order `beta` satisfying `0 < 1 - d / 2 + beta`
(automatic whenever `beta > -1/2` when `d = 1` or `beta = √(lam + (d - 2)² / 4)` with
`lam > 0`), this module extends the radial Hankel–Weber heat flow `radialConeHeatFlow` and the
single-mode caloric flow `coneEigenModeFlow` to `[0, ∞) × ℝᵈ` and proves their global regularity,
initial-datum convergence, and uniform spatial decay:

1. **Time-extended radial and single-mode flows**: `radialConeHeatFlowExt` and
   `coneEigenModeFlowExt`, agreeing with `radialConeHeatFlow` and `coneEigenModeFlow` for `t > 0`
   and with the initial datum `ψ ‖x‖` (respectively `ψ ‖x‖ * sphereZeroHomogeneousExt u x`) for
   `t ≤ 0`, vanishing at `x = 0` and outside `openConeOfSphere Ω` when `u` vanishes off `Ω`.
2. **Joint continuity on `(0, ∞) × ℝᵈ` and initial-time limit**: `continuousOn_radialConeHeatFlow`
   on `(0, ∞) × ℝᵈ` via dominated convergence from `Real.exists_besselI_bounds`, and
   `tendsto_radialConeHeatFlow_init` proving `radialConeHeatFlow d beta ψ t x → ψ ‖x₀‖` as
   `(t, x) → (0⁺, x₀)` for every `x₀ ∈ ℝᵈ` (via exponential decay near `x₀ = 0` and the
   large-argument `Real.besselI` asymptotic matched to the 1D Gaussian heat convolution
   `TauCeti.tendsto_heatKernel_convolution` for `x₀ ≠ 0`).
3. **Continuity on `[0, ∞) × ℝᵈ` and uniform cobounded spatial decay**:
   `continuousOn_radialConeHeatFlowExt`, `continuousOn_coneEigenModeFlowExt` for `u` continuous on
   `closure Ω` and vanishing outside `Ω`, and `exists_abs_coneEigenModeFlowExt_le` yielding
   `|coneEigenModeFlowExt d beta u ψ t x| ≤ C / ‖x‖` uniformly for `t ∈ [0, T]` and `‖x‖ ≥ R`.

## Main declarations

* `ProbabilityTheory.radialConeHeatFlowExt`, `ProbabilityTheory.radialConeHeatFlowExt_def`,
  `ProbabilityTheory.radialConeHeatFlowExt_of_pos`,
  `ProbabilityTheory.radialConeHeatFlowExt_of_nonpos`.
* `ProbabilityTheory.coneEigenModeFlowExt`, `ProbabilityTheory.coneEigenModeFlowExt_def`,
  `ProbabilityTheory.coneEigenModeFlowExt_of_pos`,
  `ProbabilityTheory.coneEigenModeFlowExt_of_nonpos`,
  `ProbabilityTheory.coneEigenModeFlowExt_zero`,
  `ProbabilityTheory.coneEigenModeFlowExt_of_notMem`.
* `ProbabilityTheory.continuousOn_radialConeHeatFlow`,
  `ProbabilityTheory.tendsto_radialConeHeatFlow_init`,
  `ProbabilityTheory.continuousOn_radialConeHeatFlowExt`,
  `ProbabilityTheory.continuousOn_coneEigenModeFlowExt`,
  `ProbabilityTheory.exists_abs_coneEigenModeFlowExt_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Convolution Topology

namespace ProbabilityTheory

/-! ### Section 1: Time-Extended Radial and Single-Mode Caloric Flows -/

section Extensions

/-- Time extension of `radialConeHeatFlow d beta ψ` to `t ≤ 0` given by `ψ ‖x‖`. -/
def radialConeHeatFlowExt (d : ℕ) (beta : ℝ) (ψ : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < t then radialConeHeatFlow d beta ψ t x else ψ ‖x‖

/-- Definitional unfolding of `ProbabilityTheory.radialConeHeatFlowExt`. -/
theorem radialConeHeatFlowExt_def (d : ℕ) (beta : ℝ) (ψ : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    radialConeHeatFlowExt d beta ψ t x =
      if 0 < t then radialConeHeatFlow d beta ψ t x else ψ ‖x‖ := (rfl)

/-- For `t > 0`, `radialConeHeatFlowExt` agrees with `radialConeHeatFlow`. -/
@[simp]
theorem radialConeHeatFlowExt_of_pos (d : ℕ) (beta : ℝ) (ψ : ℝ → ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    radialConeHeatFlowExt d beta ψ t x = radialConeHeatFlow d beta ψ t x := by
  rw [radialConeHeatFlowExt_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h ht).elim

/-- For `t ≤ 0`, `radialConeHeatFlowExt` evaluates to the initial profile `ψ ‖x‖`. -/
@[simp]
theorem radialConeHeatFlowExt_of_nonpos (d : ℕ) (beta : ℝ) (ψ : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    radialConeHeatFlowExt d beta ψ t x = ψ ‖x‖ := by
  rw [radialConeHeatFlowExt_def]
  exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ht h).elim

/-- Time extension of `coneEigenModeFlow d beta u ψ` to `t ≤ 0` given by multiplying
`radialConeHeatFlowExt d beta ψ t x` by `sphereZeroHomogeneousExt u x`. -/
def coneEigenModeFlowExt (d : ℕ) (beta : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) (ψ : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  radialConeHeatFlowExt d beta ψ t x * TauCeti.Manifold.sphereZeroHomogeneousExt u x

/-- Definitional unfolding of `ProbabilityTheory.coneEigenModeFlowExt`. -/
theorem coneEigenModeFlowExt_def (d : ℕ) (beta : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) (ψ : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coneEigenModeFlowExt d beta u ψ t x =
      radialConeHeatFlowExt d beta ψ t x * TauCeti.Manifold.sphereZeroHomogeneousExt u x :=
  (rfl)

/-- For `t > 0`, `coneEigenModeFlowExt` agrees with `coneEigenModeFlow`. -/
@[simp]
theorem coneEigenModeFlowExt_of_pos (d : ℕ) (beta : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) (ψ : ℝ → ℝ) {t : ℝ}
    (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    coneEigenModeFlowExt d beta u ψ t x = coneEigenModeFlow d beta u ψ t x := by
  rw [coneEigenModeFlowExt_def, radialConeHeatFlowExt_of_pos _ _ _ ht, coneEigenModeFlow_def]

/-- For `t ≤ 0`, `coneEigenModeFlowExt` evaluates to `ψ ‖x‖ * sphereZeroHomogeneousExt u x`. -/
@[simp]
theorem coneEigenModeFlowExt_of_nonpos (d : ℕ) (beta : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) (ψ : ℝ → ℝ) {t : ℝ}
    (ht : t ≤ 0) (x : EuclideanSpace ℝ (Fin d)) :
    coneEigenModeFlowExt d beta u ψ t x =
      ψ ‖x‖ * TauCeti.Manifold.sphereZeroHomogeneousExt u x := by
  rw [coneEigenModeFlowExt_def, radialConeHeatFlowExt_of_nonpos _ _ _ ht]

/-- At the cone vertex `x = 0`, `coneEigenModeFlowExt` vanishes for all times `t`. -/
@[simp]
theorem coneEigenModeFlowExt_zero (d : ℕ) (beta : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    coneEigenModeFlowExt d beta u ψ t 0 = 0 := by
  rw [coneEigenModeFlowExt_def, TauCeti.Manifold.sphereZeroHomogeneousExt_zero, mul_zero]

/-- If `u` vanishes outside `Ω`, then `coneEigenModeFlowExt` vanishes outside
`openConeOfSphere Ω`. -/
theorem coneEigenModeFlowExt_of_notMem (d : ℕ) (beta : ℝ)
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ} (hu : ∀ p ∉ Ω, u p = 0)
    (ψ : ℝ → ℝ) (t : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ TauCeti.Manifold.openConeOfSphere Ω) :
    coneEigenModeFlowExt d beta u ψ t x = 0 := by
  by_cases hx0 : x = 0
  · subst hx0; exact coneEigenModeFlowExt_zero d beta u ψ t
  · have hp : TauCeti.Manifold.sphereUnitProj hx0 ∉ Ω := fun hmem ↦
      hx (TauCeti.Manifold.mem_openConeOfSphere_iff_sphereUnitProj.mpr ⟨hx0, hmem⟩)
    rw [coneEigenModeFlowExt_def, TauCeti.Manifold.sphereZeroHomogeneousExt_of_ne_zero hx0,
      hu _ hp, mul_zero]

end Extensions

/-! ### Section 2: Joint Continuity and Initial-Time Limit of `radialConeHeatFlow` -/

section RadialLimit

private lemma exists_interval_supp_bounds {ψ : ℝ → ℝ} (hψ_supp : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ Ioi 0) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ Function.support ψ ⊆ Icc a b := by
  by_cases hne : (tsupport ψ).Nonempty
  · have hc := hψ_supp.isCompact
    obtain ⟨amin, hamin_mem, hamin⟩ := hc.exists_isMinOn hne continuousOn_id
    obtain ⟨amax, hamax_mem, hamax⟩ := hc.exists_isMaxOn hne continuousOn_id
    refine ⟨amin, amax, hψ_sub hamin_mem, (hamin hamin_mem).trans (hamax hamin_mem),
      fun x hx ↦ ⟨hamin (subset_closure hx), hamax (subset_closure hx)⟩⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨1, 1, zero_lt_one, le_rfl, fun x hx ↦ False.elim (hne.subset (subset_closure hx))⟩

private lemma eq_zero_of_tsupport_subset_Ioi {ψ : ℝ → ℝ} (hψ_sub : tsupport ψ ⊆ Ioi 0)
    {r : ℝ} (hr : r ≤ 0) : ψ r = 0 :=
  Function.notMem_support.mp fun h ↦ not_lt.mpr hr (hψ_sub (subset_closure h))

private lemma radialConeHeatFlow_eq_setIntegral_Icc (d : ℕ) (beta : ℝ) {ψ : ℝ → ℝ}
    {a b : ℝ} (ha : 0 < a) (hsupp : Function.support ψ ⊆ Icc a b)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radialConeHeatFlow d beta ψ t x =
      ∫ ρ in Icc a b, ρ ^ (d - 1) * coneRadialHeatKernel d beta t ‖x‖ ρ * ψ ρ := by
  rw [radialConeHeatFlow_def]
  have hcomp_eq : ∀ ρ : ℝ,
      (Ioi (0 : ℝ)).indicator
        (fun ρ ↦ ρ ^ (d - 1) * coneRadialHeatKernel d beta t ‖x‖ ρ * ψ ρ) ρ =
      (Icc a b).indicator
        (fun ρ ↦ ρ ^ (d - 1) * coneRadialHeatKernel d beta t ‖x‖ ρ * ψ ρ) ρ := by
    intro ρ
    by_cases hρ_mem : ρ ∈ Icc a b
    · rw [Set.indicator_of_mem (ha.trans_le hρ_mem.1), Set.indicator_of_mem hρ_mem]
    · rw [Set.indicator_of_notMem hρ_mem]
      by_cases hρ0 : ρ ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hρ0, Function.notMem_support.mp fun h ↦ hρ_mem (hsupp h),
          mul_zero]
      · rw [Set.indicator_of_notMem hρ0]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Icc]
  exact integral_congr_ae (ae_of_all _ hcomp_eq)

private lemma continuousOn_coneRadialHeatKernel_joint (d : ℕ) (beta : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ coneRadialHeatKernel d beta p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0)) := by
  intro ⟨t, r, ρ⟩ ⟨htp, hrp, hρp⟩
  have hev : (fun p : ℝ × ℝ × ℝ ↦ coneRadialHeatKernel d beta p.1 p.2.1 p.2.2) =ᶠ[𝓝 (t, r, ρ)]
      fun p ↦ (1 / p.1) * Real.exp (-(p.2.1 ^ 2 + p.2.2 ^ 2) / (2 * p.1)) *
        (p.2.1 * p.2.2) ^ (1 - (d : ℝ) / 2) * Real.besselI beta (p.2.1 * p.2.2 / p.1) := by
    filter_upwards [(isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_Ioi)).mem_nhds
      ⟨htp, hrp, hρp⟩] with q hq
    exact coneRadialHeatKernel_of_pos d beta hq.1 hq.2.1 hq.2.2
  refine ContinuousAt.continuousWithinAt ?_
  rw [continuousAt_congr hev]
  have harg_cont : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1 * p.2.2 / p.1) (t, r, ρ) :=
    ((continuousAt_fst.comp continuousAt_snd).mul
      (continuousAt_snd.comp continuousAt_snd)).div continuousAt_fst htp.ne'
  have hp : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ (beta, p.2.1 * p.2.2 / p.1)) (t, r, ρ) :=
    continuousAt_const.prodMk harg_cont
  have hbess : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ Real.besselI beta (p.2.1 * p.2.2 / p.1))
      (t, r, ρ) :=
    ContinuousAt.comp (f := fun p : ℝ × ℝ × ℝ ↦ (beta, p.2.1 * p.2.2 / p.1)) (x := (t, r, ρ))
      (Real.continuousAt_besselI (Or.inl (div_pos (mul_pos hrp hρp) htp).ne')) hp
  have hexp_arg : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ -(p.2.1 ^ 2 + p.2.2 ^ 2) / (2 * p.1))
      (t, r, ρ) :=
    (((continuousAt_fst.comp continuousAt_snd).pow 2 |>.add
      ((continuousAt_snd.comp continuousAt_snd).pow 2)).neg).div
      (continuousAt_const.mul continuousAt_fst) (mul_ne_zero two_ne_zero htp.ne')
  have hexp : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦
      Real.exp (-(p.2.1 ^ 2 + p.2.2 ^ 2) / (2 * p.1))) (t, r, ρ) :=
    Real.continuous_exp.continuousAt.comp hexp_arg
  have hrpow : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ (p.2.1 * p.2.2) ^ (1 - (d : ℝ) / 2))
      (t, r, ρ) :=
    ((continuousAt_fst.comp continuousAt_snd).mul
      (continuousAt_snd.comp continuousAt_snd)).rpow continuousAt_const
      (Or.inl (mul_pos hrp hρp).ne')
  exact (((continuousAt_const.div continuousAt_fst htp.ne').mul hexp).mul hrpow).mul hbess

private lemma continuousOn_coneRadialHeatKernel_right (d : ℕ) (beta t r a b : ℝ) (ha : 0 < a) :
    ContinuousOn (fun ρ : ℝ ↦ coneRadialHeatKernel d beta t r ρ) (Icc a b) := by
  by_cases ht : 0 < t
  · by_cases hr : 0 < r
    · exact (continuousOn_coneRadialHeatKernel_joint d beta).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        fun ρ hρ ↦ ⟨ht, hr, ha.trans_le hρ.1⟩
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun ρ _ ↦ ?_
      exact coneRadialHeatKernel_of_nonpos_left d beta t (not_lt.mp hr) ρ
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun ρ _ ↦ ?_
    exact coneRadialHeatKernel_of_nonpos_time d beta (not_lt.mp ht) r ρ

private lemma integrableOn_radialConeHeatFlow_integrand (d : ℕ) (beta : ℝ) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) {a b : ℝ} (ha : 0 < a) (t r : ℝ) :
    IntegrableOn (fun ρ : ℝ ↦ ρ ^ (d - 1) * coneRadialHeatKernel d beta t r ρ * ψ ρ)
      (Icc a b) :=
  ((((continuous_pow (d - 1)).continuousOn).mul
    (continuousOn_coneRadialHeatKernel_right d beta t r a b ha)).mul
    hψ_cont.continuousOn).integrableOn_Icc

/-- Joint continuity of `(t, x) ↦ radialConeHeatFlow d beta ψ t x` on `(0, ∞) × ℝᵈ` whenever
`1 ≤ d` and `0 < 1 - d / 2 + beta`. -/
theorem continuousOn_radialConeHeatFlow (d : ℕ) (hd : 1 ≤ d) {beta : ℝ}
    (hbeta_exp : 0 < 1 - (d : ℝ) / 2 + beta) {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ Ioi 0) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      radialConeHeatFlow d beta ψ q.1 q.2) (Ioi 0 ×ˢ univ) := by
  obtain ⟨a, b, ha, hab, hsupp⟩ := exists_interval_supp_bounds hψ_supp hψ_sub
  have hb_pos : 0 < b := ha.trans_le hab
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hbeta_gt : -1 < beta := by linarith
  obtain ⟨c₁, c₂, -, hc₂, hbess_bd⟩ := Real.exists_besselI_bounds hbeta_gt
  intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  change 0 < t₀ at ht₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [show (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ radialConeHeatFlow d beta ψ q.1 q.2) =
      fun q ↦ ∫ ρ in Icc a b, ρ ^ (d - 1) * coneRadialHeatKernel d beta q.1 ‖q.2‖ ρ * ψ ρ by
    funext q; exact radialConeHeatFlow_eq_setIntegral_Icc d beta ha hsupp q.1 q.2]
  let N : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Ioo (t₀ / 2) (2 * t₀) ×ˢ Metric.ball x₀ 1
  have hN : N ∈ 𝓝 (t₀, x₀) :=
    (isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds
      ⟨⟨half_lt_self ht₀, by linarith⟩, Metric.mem_ball_self zero_lt_one⟩
  let R₀ : ℝ := ‖x₀‖ + 1
  have hR₀_pos : 0 < R₀ := by positivity
  let tb_bound : ℝ := max ((t₀ / 2) ^ (-beta)) ((2 * t₀) ^ (-beta))
  have htb_nn : 0 ≤ tb_bound := le_trans (Real.rpow_nonneg (half_pos ht₀).le _) (le_max_left _ _)
  let C_pre : ℝ := (2 / t₀) * tb_bound * c₂ * Real.exp (R₀ * b / (t₀ / 2))
  have hC_pre_nn : 0 ≤ C_pre := by positivity
  let K₀ : ℝ := C_pre * (R₀ * b) ^ (1 - (d : ℝ) / 2 + beta)
  have hK₀_nn : 0 ≤ K₀ := by positivity
  have hbound_ker_rpow : ∀ t ∈ Ioo (t₀ / 2) (2 * t₀), ∀ r : ℝ, 0 ≤ r → r ≤ R₀ → ∀ ρ ∈ Icc a b,
      |coneRadialHeatKernel d beta t r ρ| ≤ C_pre * (r * ρ) ^ (1 - (d : ℝ) / 2 + beta) := by
    intro t ht r hr0 hrR ρ hρ
    have htp : 0 < t := lt_trans (half_pos ht₀) ht.1
    have hρp : 0 < ρ := ha.trans_le hρ.1
    rcases hr0.eq_or_lt with rfl | hrp
    · rw [coneRadialHeatKernel_zero_left, abs_zero]
      positivity
    · rw [coneRadialHeatKernel_of_pos d beta htp hrp hρp,
        abs_of_pos (mul_pos (mul_pos (mul_pos (one_div_pos.mpr htp) (Real.exp_pos _))
          (Real.rpow_pos_of_pos (mul_pos hrp hρp) _))
          (Real.besselI_pos hbeta_gt (div_pos (mul_pos hrp hρp) htp)))]
      have hz_pos : 0 < r * ρ / t := div_pos (mul_pos hrp hρp) htp
      have hb_le := (hbess_bd (r * ρ / t) hz_pos).2
      have hexp_le : Real.exp (-(r ^ 2 + ρ ^ 2) / (2 * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (by positivity)) (by positivity))
      have h1z_le : (1 + r * ρ / t) ^ (-beta - 1 / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      have hb_le' : Real.besselI beta (r * ρ / t) ≤
          c₂ * (r * ρ / t) ^ beta * Real.exp (r * ρ / t) := by
        calc Real.besselI beta (r * ρ / t)
            ≤ c₂ * (r * ρ / t) ^ beta * (1 + r * ρ / t) ^ (-beta - 1 / 2) *
                Real.exp (r * ρ / t) := hb_le
          _ ≤ c₂ * (r * ρ / t) ^ beta * 1 * Real.exp (r * ρ / t) := by gcongr
          _ = c₂ * (r * ρ / t) ^ beta * Real.exp (r * ρ / t) := by ring
      have hexp_z : Real.exp (r * ρ / t) ≤ Real.exp (R₀ * b / (t₀ / 2)) :=
        Real.exp_le_exp.mpr (div_le_div₀ (by positivity)
          (mul_le_mul hrR hρ.2 hρp.le hR₀_pos.le) (half_pos ht₀) ht.1.le)
      have hpow_prod : (r * ρ) ^ (1 - (d : ℝ) / 2) * (r * ρ / t) ^ beta =
          t ^ (-beta) * (r * ρ) ^ (1 - (d : ℝ) / 2 + beta) := by
        rw [Real.div_rpow (mul_pos hrp hρp).le htp.le, Real.rpow_neg htp.le,
          Real.rpow_add (mul_pos hrp hρp), div_eq_mul_inv]
        ring
      have htb_le : t ^ (-beta) ≤ tb_bound := by
        by_cases hb0 : 0 ≤ beta
        · refine le_trans ?_ (le_max_left _ _)
          rw [Real.rpow_neg htp.le, Real.rpow_neg (half_pos ht₀).le]
          exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos ht₀) _)
            (Real.rpow_le_rpow (half_pos ht₀).le ht.1.le hb0)
        · refine le_trans ?_ (le_max_right _ _)
          exact Real.rpow_le_rpow htp.le ht.2.le (by linarith)
      have ht_inv : 1 / t ≤ 2 / t₀ := by
        rw [one_div, show (2 : ℝ) / t₀ = (t₀ / 2)⁻¹ by ring]
        exact inv_anti₀ (half_pos ht₀) ht.1.le
      calc 1 / t * Real.exp (-(r ^ 2 + ρ ^ 2) / (2 * t)) *
              (r * ρ) ^ (1 - (d : ℝ) / 2) * Real.besselI beta (r * ρ / t)
          ≤ (1 / t) * 1 * (r * ρ) ^ (1 - (d : ℝ) / 2) *
              (c₂ * (r * ρ / t) ^ beta * Real.exp (r * ρ / t)) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity))
              le_rfl (by positivity) (by positivity)) hb_le'
              (Real.besselI_pos hbeta_gt hz_pos).le (by positivity)
        _ = (1 / t) * ((r * ρ) ^ (1 - (d : ℝ) / 2) * (r * ρ / t) ^ beta) *
              c₂ * Real.exp (r * ρ / t) := by ring
        _ = (1 / t) * (t ^ (-beta) * (r * ρ) ^ (1 - (d : ℝ) / 2 + beta)) *
              c₂ * Real.exp (r * ρ / t) := by rw [hpow_prod]
        _ ≤ (2 / t₀) * (tb_bound * (r * ρ) ^ (1 - (d : ℝ) / 2 + beta)) *
              c₂ * Real.exp (R₀ * b / (t₀ / 2)) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul ht_inv (mul_le_mul_of_nonneg_right htb_le
              (by positivity)) (by positivity) (by positivity)) le_rfl
              (by positivity) (by positivity)) hexp_z (by positivity) (by positivity)
        _ = C_pre * (r * ρ) ^ (1 - (d : ℝ) / 2 + beta) := by dsimp only [C_pre]; ring
  have hbound_ker : ∀ t ∈ Ioo (t₀ / 2) (2 * t₀), ∀ r : ℝ, 0 ≤ r → r ≤ R₀ → ∀ ρ ∈ Icc a b,
      |coneRadialHeatKernel d beta t r ρ| ≤ K₀ := by
    intro t ht r hr0 hrR ρ hρ
    have hρp : 0 < ρ := ha.trans_le hρ.1
    refine (hbound_ker_rpow t ht r hr0 hrR ρ hρ).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC_pre_nn
    exact Real.rpow_le_rpow (mul_nonneg hr0 hρp.le)
      (mul_le_mul hrR hρ.2 hρp.le hR₀_pos.le) hbeta_exp.le
  let bound_fn : ℝ → ℝ := fun ρ ↦ K₀ * |ρ ^ (d - 1) * ψ ρ|
  have hbound_int : IntegrableOn bound_fn (Icc a b) volume :=
    ((((continuous_pow (d - 1)).mul hψ_cont).abs.continuousOn).integrableOn_Icc).const_mul K₀
  refine continuousAt_of_dominated (bound := bound_fn) ?_ ?_ hbound_int ?_
  · refine Filter.Eventually.mono hN fun ⟨t, x⟩ ⟨ht, _⟩ ↦ ?_
    exact (integrableOn_radialConeHeatFlow_integrand d beta hψ_cont ha t ‖x‖).aestronglyMeasurable
  · filter_upwards [hN] with ⟨t, x⟩ ⟨ht, hx_ball⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ρ hρ
    have hx_le : ‖x‖ ≤ R₀ := by
      have hx1 : dist x x₀ < 1 := hx_ball
      rw [dist_eq_norm] at hx1
      have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (x - x₀) x₀
      linarith
    have hk := hbound_ker t ht ‖x‖ (norm_nonneg _) hx_le ρ hρ
    rw [Real.norm_eq_abs, show ρ ^ (d - 1) * coneRadialHeatKernel d beta t ‖x‖ ρ * ψ ρ =
        coneRadialHeatKernel d beta t ‖x‖ ρ * (ρ ^ (d - 1) * ψ ρ) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  · refine ae_restrict_of_forall_mem measurableSet_Icc fun ρ hρ ↦ ?_
    have hρp : 0 < ρ := ha.trans_le hρ.1
    refine (continuousAt_const.mul ?_).mul continuousAt_const
    by_cases hx₀ : x₀ = 0
    · subst hx₀
      have hker0 : coneRadialHeatKernel d beta t₀ ‖(0 : EuclideanSpace ℝ (Fin d))‖ ρ = 0 := by
        rw [norm_zero, coneRadialHeatKernel_zero_left]
      rw [ContinuousAt, hker0, tendsto_iff_norm_sub_tendsto_zero]
      simp_rw [sub_zero, Real.norm_eq_abs]
      have hlim_zero : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          C_pre * (‖q.2‖ * ρ) ^ (1 - (d : ℝ) / 2 + beta)) (𝓝 (t₀, 0)) (𝓝 0) := by
        have hc : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            C_pre * (‖q.2‖ * ρ) ^ (1 - (d : ℝ) / 2 + beta)) (t₀, 0) :=
          continuousAt_const.mul
            ((((continuous_norm.continuousAt.comp continuousAt_snd).mul continuousAt_const).rpow
              continuousAt_const (Or.inr hbeta_exp)))
        have hval0 : C_pre * (‖(0 : EuclideanSpace ℝ (Fin d))‖ * ρ) ^ (1 - (d : ℝ) / 2 + beta) =
            0 := by
          simp [Real.zero_rpow hbeta_exp.ne']
        simpa only [hval0] using hc.tendsto
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hlim_zero
      filter_upwards [hN] with ⟨t, x⟩ ⟨ht, hx_ball⟩
      have hx_le : ‖x‖ ≤ R₀ := by
        have hx1 : dist x 0 < 1 := hx_ball
        rw [dist_zero_right] at hx1
        dsimp only [R₀]; linarith [norm_nonneg (0 : EuclideanSpace ℝ (Fin d))]
      exact hbound_ker_rpow t ht ‖x‖ (norm_nonneg _) hx_le ρ hρ
    · have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
      have hsub : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (q.1, (‖q.2‖, ρ)))
          (t₀, x₀) :=
        continuousAt_fst.prodMk ((continuous_norm.continuousAt.comp continuousAt_snd).prodMk
          continuousAt_const)
      have hopen : Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0) ∈ 𝓝 (t₀, (‖x₀‖, ρ)) :=
        (isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_Ioi)).mem_nhds ⟨ht₀, hx₀_pos, hρp⟩
      have hker_at : ContinuousAt
          (fun p : ℝ × ℝ × ℝ ↦ coneRadialHeatKernel d beta p.1 p.2.1 p.2.2) (t₀, (‖x₀‖, ρ)) :=
        (continuousOn_coneRadialHeatKernel_joint d beta).continuousAt hopen
      exact hker_at.comp (f := fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (q.1, (‖q.2‖, ρ))) hsub

private lemma rpow_div_eq_mul_rpow_neg {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a / b) ^ p = a ^ p * b ^ (-p) := by
  rw [Real.div_rpow ha hb, div_eq_mul_inv, Real.rpow_neg hb]

private lemma kernel_rpow_half_simp {t u d : ℝ} (ht : 0 < t) (hu : 0 < u) :
    (1 / t) * u ^ (1 - d / 2) * (u / t) ^ (-(1 / 2 : ℝ)) =
      t ^ (-(1 / 2 : ℝ)) * u ^ (1 / 2 - d / 2) := by
  rw [rpow_div_eq_mul_rpow_neg hu.le ht.le, neg_neg, one_div, ← Real.rpow_neg_one t,
    show t ^ (-1 : ℝ) * u ^ (1 - d / 2) * (u ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) =
      (t ^ (-1 : ℝ) * t ^ (1 / 2 : ℝ)) * (u ^ (1 - d / 2) * u ^ (-(1 / 2 : ℝ))) by ring,
    ← Real.rpow_add ht, ← Real.rpow_add hu]
  congr 2 <;> ring

private lemma exp_kernel_sub_le_exp_sq {t r ρ c : ℝ} (ht : 0 < t)
    (hc : c ^ 2 ≤ (r - ρ) ^ 2) :
    Real.exp (-(r ^ 2 + ρ ^ 2) / (2 * t)) * Real.exp (r * ρ / t) ≤
      Real.exp (-c ^ 2 / (2 * t)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have hident : -(r ^ 2 + ρ ^ 2) / (2 * t) + r * ρ / t = -(r - ρ) ^ 2 / (2 * t) := by
    field_simp [ht.ne']; ring
  rw [hident]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma tendsto_rpow_mul_exp_neg_div_nhdsGT (p : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ t ^ p * Real.exp (-c / t)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (-p)
  let K : ℝ := ((k + 1).factorial : ℝ) / c ^ (k + 1)
  have hK_nn : 0 ≤ K := by positivity
  have hc_lin : Continuous (fun t : ℝ ↦ K * t) := continuous_const.mul continuous_id
  have hlin : Tendsto (fun t : ℝ ↦ K * t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (hc_lin.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le) ?_ hlin
  have hIoc : Ioc (0 : ℝ) 1 ∈ 𝓝[>] 0 :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one))
  filter_upwards [hIoc] with t ⟨ht0, ht1⟩
  have htp : t ^ p ≤ (t ^ k)⁻¹ := by
    rw [← Real.rpow_natCast t k, ← Real.rpow_neg ht0.le]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
  have hfact : (c / t) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp (c / t) :=
    Real.pow_div_factorial_le_exp (c / t) (by positivity) (k + 1)
  have hexp : Real.exp (-c / t) ≤ ((k + 1).factorial : ℝ) * (t / c) ^ (k + 1) := by
    rw [neg_div, Real.exp_neg]
    have hpos_lhs : 0 < (c / t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by positivity
    have hinv := inv_anti₀ hpos_lhs hfact
    refine hinv.trans_eq ?_
    rw [inv_div, div_pow, div_pow, div_eq_mul_inv]
    field_simp [ht0.ne', hc.ne']
  calc t ^ p * Real.exp (-c / t)
      ≤ (t ^ k)⁻¹ * (((k + 1).factorial : ℝ) * (t / c) ^ (k + 1)) :=
        mul_le_mul htp hexp (Real.exp_pos _).le (by positivity)
    _ = K * t := by
        dsimp only [K]
        rw [div_pow, pow_succ t k]
        field_simp [ht0.ne', hc.ne']

private lemma tendsto_radialConeHeatFlow_init_zero (d : ℕ) (hd : 1 ≤ d) {beta : ℝ}
    (hbeta_exp : 0 < 1 - (d : ℝ) / 2 + beta) {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ Ioi 0) :
    Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ radialConeHeatFlow d beta ψ q.1 q.2)
      (𝓝[>] 0 ×ˢ 𝓝 (0 : EuclideanSpace ℝ (Fin d)))
      (𝓝 (ψ ‖(0 : EuclideanSpace ℝ (Fin d))‖)) := by
  have hψ0 : ψ ‖(0 : EuclideanSpace ℝ (Fin d))‖ = 0 := by
    rw [norm_zero]
    exact eq_zero_of_tsupport_subset_Ioi hψ_sub le_rfl
  rw [hψ0]
  obtain ⟨a, b, ha, hab, hsupp⟩ := exists_interval_supp_bounds hψ_supp hψ_sub
  have hb_pos : 0 < b := ha.trans_le hab
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hbeta_gt : -1 < beta := by linarith
  have hbeta_neg : -beta - 1 / 2 < 0 := by linarith
  obtain ⟨c₁, c₂, -, hc₂, hbess_bd⟩ := Real.exists_besselI_bounds hbeta_gt
  let Cψ : ℝ := ∫ ρ in Icc a b, |ρ ^ (d - 1) * ψ ρ|
  have hCψ_nn : 0 ≤ Cψ := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
  let M : ℝ → ℝ := fun t ↦
    c₂ * (((a / 2 * b) ^ (1 - (d : ℝ) / 2 + beta) * t ^ (-1 - beta) +
      t ^ (-(d : ℝ) / 2)) * Real.exp (-a ^ 2 / (8 * t)))
  have hM_lim : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ Cψ * M q.1)
      (𝓝[>] 0 ×ˢ 𝓝 (0 : EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    have h1 := (tendsto_rpow_mul_exp_neg_div_nhdsGT (-1 - beta)
      (by positivity : 0 < a ^ 2 / 8)).const_mul ((a / 2 * b) ^ (1 - (d : ℝ) / 2 + beta))
    have h2 :=
      tendsto_rpow_mul_exp_neg_div_nhdsGT (-(d : ℝ) / 2) (by positivity : 0 < a ^ 2 / 8)
    have hadd := h1.add h2
    rw [mul_zero, add_zero] at hadd
    have hM_t : Tendsto M (𝓝[>] 0) (𝓝 0) := by
      have hmul := hadd.const_mul c₂
      rw [mul_zero] at hmul
      refine hmul.congr fun t ↦ ?_
      dsimp only [M]
      rw [show -a ^ 2 / (8 * t) = -(a ^ 2 / 8) / t by ring]
      ring
    have hfst : Tendsto (Prod.fst : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
        (𝓝[>] 0 ×ˢ 𝓝 (0 : EuclideanSpace ℝ (Fin d))) (𝓝[>] 0) := tendsto_fst
    simpa only [Function.comp_apply, mul_zero] using (hM_t.comp hfst).const_mul Cψ
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hM_lim)
  have hN : (Ioo (0 : ℝ) 1 ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (a / 2)) ∈
      𝓝[>] 0 ×ˢ 𝓝 (0 : EuclideanSpace ℝ (Fin d)) :=
    Filter.prod_mem_prod
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)))
      (Metric.ball_mem_nhds 0 (half_pos ha))
  filter_upwards [hN] with ⟨t, x⟩ ⟨⟨ht0, _⟩, hx_ball⟩
  dsimp only at ht0 hx_ball
  have hrx_lt : ‖x‖ < a / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx_ball
  rw [Real.norm_eq_abs, radialConeHeatFlow_eq_setIntegral_Icc d beta ha hsupp]
  have hker_le : ∀ ρ ∈ Icc a b, |coneRadialHeatKernel d beta t ‖x‖ ρ| ≤ M t := by
    intro ρ ⟨haρ, hρb⟩
    have hρp : 0 < ρ := ha.trans_le haρ
    rcases (norm_nonneg x).eq_or_lt with hrx0 | hrxp
    · rw [← hrx0, coneRadialHeatKernel_zero_left, abs_zero]
      dsimp only [M]
      positivity
    · have hexp_diff :
          Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) * Real.exp (‖x‖ * ρ / t) ≤
            Real.exp (-a ^ 2 / (8 * t)) := by
        have h := exp_kernel_sub_le_exp_sq ht0 (c := a / 2) (r := ‖x‖) (ρ := ρ) (by nlinarith)
        rwa [show -(a / 2) ^ 2 / (2 * t) = -a ^ 2 / (8 * t) by ring] at h
      have hz_pos : 0 < ‖x‖ * ρ / t := div_pos (mul_pos hrxp hρp) ht0
      have hb_le := (hbess_bd (‖x‖ * ρ / t) hz_pos).2
      rw [coneRadialHeatKernel_of_pos d beta ht0 hrxp hρp,
        abs_of_pos (mul_pos (mul_pos (mul_pos (one_div_pos.mpr ht0) (Real.exp_pos _))
          (Real.rpow_pos_of_pos (mul_pos hrxp hρp) _))
          (Real.besselI_pos (by linarith) hz_pos))]
      have hcore : (1 / t) * (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) *
          ((‖x‖ * ρ / t) ^ beta * (1 + ‖x‖ * ρ / t) ^ (-beta - 1 / 2)) ≤
          (a / 2 * b) ^ (1 - (d : ℝ) / 2 + beta) * t ^ (-1 - beta) + t ^ (-(d : ℝ) / 2) := by
        by_cases hz1 : ‖x‖ * ρ / t ≤ 1
        · have h1z : (1 + ‖x‖ * ρ / t) ^ (-beta - 1 / 2) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hbeta_neg.le
          have hrρ_le : (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2 + beta) ≤
              (a / 2 * b) ^ (1 - (d : ℝ) / 2 + beta) :=
            Real.rpow_le_rpow (mul_pos hrxp hρp).le
              (mul_le_mul hrx_lt.le hρb hρp.le (by positivity)) hbeta_exp.le
          have hfac : (1 / t) * (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) * (‖x‖ * ρ / t) ^ beta =
              (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2 + beta) * t ^ (-1 - beta) := by
            rw [rpow_div_eq_mul_rpow_neg (mul_pos hrxp hρp).le ht0.le, one_div,
              ← Real.rpow_neg_one t, Real.rpow_add (mul_pos hrxp hρp),
              show t ^ (-1 : ℝ) * (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) *
                  ((‖x‖ * ρ) ^ beta * t ^ (-beta)) =
                ((‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) * (‖x‖ * ρ) ^ beta) *
                  (t ^ (-1 : ℝ) * t ^ (-beta)) by ring,
              ← Real.rpow_add ht0, show (-1 : ℝ) + -beta = -1 - beta by ring]
          calc (1 / t) * (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) *
                ((‖x‖ * ρ / t) ^ beta * (1 + ‖x‖ * ρ / t) ^ (-beta - 1 / 2))
              ≤ (1 / t) * (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) * ((‖x‖ * ρ / t) ^ beta * 1) := by
                gcongr
            _ = (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2 + beta) * t ^ (-1 - beta) := by
                rw [mul_one]; exact hfac
            _ ≤ (a / 2 * b) ^ (1 - (d : ℝ) / 2 + beta) * t ^ (-1 - beta) := by gcongr
            _ ≤ (a / 2 * b) ^ (1 - (d : ℝ) / 2 + beta) * t ^ (-1 - beta) +
                t ^ (-(d : ℝ) / 2) := le_add_of_nonneg_right (by positivity)
        · push Not at hz1
          have h1z : (1 + ‖x‖ * ρ / t) ^ (-beta - 1 / 2) ≤ (‖x‖ * ρ / t) ^ (-beta - 1 / 2) :=
            Real.rpow_le_rpow_of_nonpos hz_pos (by linarith) hbeta_neg.le
          have hz_pow : (‖x‖ * ρ / t) ^ beta * (‖x‖ * ρ / t) ^ (-beta - 1 / 2) =
              (‖x‖ * ρ / t) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hz_pos]
            congr 1; ring
          have htrρ : t ≤ ‖x‖ * ρ := ((one_lt_div ht0).mp hz1).le
          have hrρ_pow : (‖x‖ * ρ) ^ (1 / 2 - (d : ℝ) / 2) ≤ t ^ (1 / 2 - (d : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos ht0 htrρ (by linarith)
          calc (1 / t) * (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) *
                ((‖x‖ * ρ / t) ^ beta * (1 + ‖x‖ * ρ / t) ^ (-beta - 1 / 2))
              ≤ (1 / t) * (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) *
                  ((‖x‖ * ρ / t) ^ beta * (‖x‖ * ρ / t) ^ (-beta - 1 / 2)) := by gcongr
            _ = t ^ (-(1 / 2 : ℝ)) * (‖x‖ * ρ) ^ (1 / 2 - (d : ℝ) / 2) := by
                rw [hz_pow]; exact kernel_rpow_half_simp ht0 (mul_pos hrxp hρp)
            _ ≤ t ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 - (d : ℝ) / 2) := by gcongr
            _ = t ^ (-(d : ℝ) / 2) := by
                rw [← Real.rpow_add ht0]; congr 1; ring
            _ ≤ (a / 2 * b) ^ (1 - (d : ℝ) / 2 + beta) * t ^ (-1 - beta) +
                t ^ (-(d : ℝ) / 2) := le_add_of_nonneg_left (by positivity)
      calc 1 / t * Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) *
            (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) * Real.besselI beta (‖x‖ * ρ / t)
          ≤ 1 / t * Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) *
              (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) *
              (c₂ * (‖x‖ * ρ / t) ^ beta * (1 + ‖x‖ * ρ / t) ^ (-beta - 1 / 2) *
                Real.exp (‖x‖ * ρ / t)) := by gcongr
        _ = c₂ * ((1 / t) * (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) *
              ((‖x‖ * ρ / t) ^ beta * (1 + ‖x‖ * ρ / t) ^ (-beta - 1 / 2))) *
              (Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) * Real.exp (‖x‖ * ρ / t)) := by ring
        _ ≤ c₂ * ((a / 2 * b) ^ (1 - (d : ℝ) / 2 + beta) * t ^ (-1 - beta) +
              t ^ (-(d : ℝ) / 2)) * Real.exp (-a ^ 2 / (8 * t)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcore hc₂.le) hexp_diff
              (by positivity) (by positivity)
        _ = M t := by dsimp only [M]; ring
  have hnorm_int : |∫ ρ in Icc a b, ρ ^ (d - 1) * coneRadialHeatKernel d beta t ‖x‖ ρ * ψ ρ| ≤
      ∫ ρ in Icc a b, M t * |ρ ^ (d - 1) * ψ ρ| := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on
      (integrableOn_radialConeHeatFlow_integrand d beta hψ_cont ha t ‖x‖).norm
      ((((continuous_pow (d - 1)).mul hψ_cont).abs.continuousOn.integrableOn_Icc).const_mul
        (M t))
      measurableSet_Icc fun ρ hρ ↦ ?_
    rw [Real.norm_eq_abs, show ρ ^ (d - 1) * coneRadialHeatKernel d beta t ‖x‖ ρ * ψ ρ =
        coneRadialHeatKernel d beta t ‖x‖ ρ * (ρ ^ (d - 1) * ψ ρ) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (hker_le ρ hρ) (abs_nonneg _)
  refine hnorm_int.trans_eq ?_
  rw [integral_const_mul]
  dsimp only [Cψ]
  ring

private lemma tendsto_radialConeHeatFlow_init_ne_zero (d : ℕ) (hd : 1 ≤ d) (beta : ℝ)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ Ioi 0) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ≠ 0) :
    Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ radialConeHeatFlow d beta ψ q.1 q.2)
      (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 (ψ ‖x₀‖)) := by
  obtain ⟨a, b, ha, hab, hsupp⟩ := exists_interval_supp_bounds hψ_supp hψ_sub
  have hr₀ : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let g : ℝ → ℝ := fun ρ ↦ ρ ^ (((d : ℝ) - 1) / 2) * ψ ρ
  have hsupp_g : Function.support g ⊆ Icc a b := by
    intro ρ hρ
    refine hsupp (fun h0 ↦ hρ ?_)
    simp [g, h0]
  have hg_cont : Continuous g := by
    have h1 : ContinuousOn g (Iio a) :=
      (continuousOn_const (c := (0 : ℝ))).congr fun ρ hρ ↦ by
        have hnot : ρ ∉ Icc a b := fun hc ↦ not_le.mpr (mem_Iio.mp hρ) hc.1
        rw [show g ρ = ρ ^ (((d : ℝ) - 1) / 2) * ψ ρ from rfl,
          Function.notMem_support.mp fun h ↦ hnot (hsupp h), mul_zero]
    have h2 : ContinuousOn g (Ioi 0) :=
      (continuousOn_id.rpow_const fun ρ hρ ↦ Or.inl (mem_Ioi.mp hρ).ne').mul hψ_cont.continuousOn
    have hunion : Iio a ∪ Ioi 0 = univ := by
      ext ρ
      simp only [mem_union, mem_Iio, mem_Ioi, mem_univ, iff_true]
      exact (lt_or_ge 0 ρ).elim Or.inr fun h ↦ Or.inl (h.trans_lt ha)
    exact continuousOn_univ.mp (hunion ▸ h1.union_of_isOpen h2 isOpen_Iio isOpen_Ioi)
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
  have hg_bd : ∀ ρ : ℝ, ‖g ρ‖ ≤ max Mg 0 := fun ρ ↦ by
    by_cases hρ : ρ ∈ Icc a b
    · exact (hMg ρ hρ).trans (le_max_left _ _)
    · have hg0 : g ρ = 0 := Function.notMem_support.mp fun h ↦ hρ (hsupp_g h)
      rw [hg0, norm_zero]
      exact le_max_right _ _
  have hconv_lim : Tendsto
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (TauCeti.heatKernel (q.1 / 2) ⋆ g) ‖q.2‖)
      (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 (g ‖x₀‖)) := by
    have ht_half : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℝ ↦ t / 2) := continuous_id.div_const 2
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      · exact eventually_nhdsWithin_of_forall fun _ ht ↦ half_pos (mem_Ioi.mp ht)
    have hx_norm : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) (𝓝 x₀) (𝓝 ‖x₀‖) :=
      continuous_norm.continuousAt
    exact (TauCeti.tendsto_heatKernel_convolution hg_cont.aestronglyMeasurable
      (Eventually.of_forall hg_bd) hg_cont.continuousAt).comp (ht_half.prodMap hx_norm)
  have hlead_lim : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ‖q.2‖ ^ (-(((d : ℝ) - 1) / 2)) * (TauCeti.heatKernel (q.1 / 2) ⋆ g) ‖q.2‖)
      (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 (ψ ‖x₀‖)) := by
    have hsnd : Tendsto (Prod.snd : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 x₀) := tendsto_snd
    have hr_cont : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ‖q.2‖ ^ (-(((d : ℝ) - 1) / 2))) (𝓝[>] 0 ×ˢ 𝓝 x₀)
        (𝓝 (‖x₀‖ ^ (-(((d : ℝ) - 1) / 2)))) :=
      ((continuous_norm.continuousAt.rpow_const (Or.inl hr₀.ne')).tendsto).comp hsnd
    have hmul := hr_cont.mul hconv_lim
    have hval : ‖x₀‖ ^ (-(((d : ℝ) - 1) / 2)) * g ‖x₀‖ = ψ ‖x₀‖ := by
      dsimp only [g]
      rw [← mul_assoc, Real.rpow_neg hr₀.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hr₀ _).ne',
        one_mul]
    rwa [hval] at hmul
  obtain ⟨C_bess, hC_bess, hbd_large⟩ := Real.exists_abs_besselI_sub_leading_le_large beta
  let Cψ : ℝ := ∫ ρ in Icc a b, ρ ^ (d - 1) * |ψ ρ|
  have hCψ_nn : 0 ≤ Cψ := setIntegral_nonneg measurableSet_Icc fun ρ hρ ↦
    mul_nonneg (pow_nonneg (ha.trans_le hρ.1).le _) (abs_nonneg _)
  let K_rem : ℝ := C_bess * ((‖x₀‖ / 2) * a) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * Cψ
  have hK_rem_nn : 0 ≤ K_rem := by positivity
  have hrem_lim : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ K_rem * q.1 ^ (1 / 2 : ℝ))
      (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 0) := by
    have ht_sqrt : Tendsto (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) 0 :=
        continuousAt_id.rpow_const (Or.inr (by norm_num))
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hfst : Tendsto (Prod.fst : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
        (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝[>] 0) := tendsto_fst
    simpa only [Function.comp_apply, mul_zero] using (ht_sqrt.comp hfst).const_mul K_rem
  have hdiff_zero : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      radialConeHeatFlow d beta ψ q.1 q.2 -
        ‖q.2‖ ^ (-(((d : ℝ) - 1) / 2)) * (TauCeti.heatKernel (q.1 / 2) ⋆ g) ‖q.2‖)
      (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrem_lim)
    let t₀ : ℝ := (‖x₀‖ / 2) * a
    have ht₀ : 0 < t₀ := mul_pos (half_pos hr₀) ha
    have hN : (Ioc 0 t₀ ×ˢ Metric.ball x₀ (‖x₀‖ / 2)) ∈ 𝓝[>] 0 ×ˢ 𝓝 x₀ :=
      Filter.prod_mem_prod
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht₀)))
        (Metric.ball_mem_nhds x₀ (half_pos hr₀))
    filter_upwards [hN] with ⟨t, x⟩ ⟨⟨ht_pos, ht_le⟩, hx_ball⟩
    dsimp only at ht_pos ht_le hx_ball
    have hrx_ge : ‖x₀‖ / 2 ≤ ‖x‖ := by
      have hdist : dist x x₀ < ‖x₀‖ / 2 := hx_ball
      rw [dist_eq_norm] at hdist
      have htri : ‖x₀‖ ≤ ‖x‖ + ‖x₀ - x‖ := by simpa using norm_add_le x (x₀ - x)
      linarith [norm_sub_rev x x₀]
    have hrx_pos : 0 < ‖x‖ := lt_of_lt_of_le (half_pos hr₀) hrx_ge
    let leadK : ℝ → ℝ := fun ρ ↦
      (1 / t) * Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) * (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) *
        ((2 * Real.pi * (‖x‖ * ρ / t)) ^ (-(1 / 2 : ℝ)) * Real.exp (‖x‖ * ρ / t))
    have hconv_eq : ‖x‖ ^ (-(((d : ℝ) - 1) / 2)) * (TauCeti.heatKernel (t / 2) ⋆ g) ‖x‖ =
        ∫ ρ in Icc a b, ρ ^ (d - 1) * leadK ρ * ψ ρ := by
      rw [TauCeti.heatKernel_convolution_eq_intervalIntegral hsupp_g,
        intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun ρ ⟨haρ, _⟩ ↦ ?_
      have hρp : 0 < ρ := ha.trans_le haρ
      have hρ_cast : ρ ^ (d - 1) = ρ ^ ((d : ℝ) - 1) := by
        rw [← Real.rpow_natCast ρ (d - 1), Nat.cast_sub hd, Nat.cast_one]
      have hexp_eq : -(4 * (t / 2))⁻¹ * (‖x‖ - ρ) ^ 2 =
          -(‖x‖ ^ 2 + ρ ^ 2) / (2 * t) + ‖x‖ * ρ / t := by
        field_simp [ht_pos.ne']; ring
      have hpi_eq : (4 * Real.pi * (t / 2)) ^ (-(1 : ℝ) / 2) =
          (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) := by
        rw [show (4 * Real.pi * (t / 2)) = (2 * Real.pi) * t by ring,
          show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by norm_num,
          Real.mul_rpow (by positivity) ht_pos.le]
      have hbess_pow : (2 * Real.pi * (‖x‖ * ρ / t)) ^ (-(1 / 2 : ℝ)) =
          (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (‖x‖ * ρ) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) := by
        rw [show 2 * Real.pi * (‖x‖ * ρ / t) = (2 * Real.pi * (‖x‖ * ρ)) / t by ring,
          rpow_div_eq_mul_rpow_neg (by positivity) ht_pos.le, neg_neg,
          Real.mul_rpow (by positivity) (mul_pos hrx_pos hρp).le]
      have ht_pow : (1 / t) * t ^ (1 / 2 : ℝ) = t ^ (-(1 / 2 : ℝ)) := by
        rw [one_div, ← Real.rpow_neg_one t, ← Real.rpow_add ht_pos]
        congr 1; norm_num
      have hpow_rρ : (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) * (‖x‖ * ρ) ^ (-(1 / 2 : ℝ)) =
          ‖x‖ ^ (-(((d : ℝ) - 1) / 2)) * ρ ^ (1 / 2 - (d : ℝ) / 2) := by
        rw [← Real.rpow_add (mul_pos hrx_pos hρp), Real.mul_rpow hrx_pos.le hρp.le]
        congr 1 <;> congr 1 <;> ring
      have hρ_tot : ρ ^ ((d : ℝ) - 1) * ρ ^ (1 / 2 - (d : ℝ) / 2) =
          ρ ^ (((d : ℝ) - 1) / 2) := by
        rw [← Real.rpow_add hρp]
        congr 1; ring
      dsimp only [leadK, g]
      rw [hρ_cast, hexp_eq, hpi_eq, hbess_pow, Real.exp_add]
      calc ‖x‖ ^ (-(((d : ℝ) - 1) / 2)) *
            (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) *
              (ρ ^ (((d : ℝ) - 1) / 2) * ψ ρ) *
              (Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) * Real.exp (‖x‖ * ρ / t)))
          = ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) *
              (‖x‖ ^ (-(((d : ℝ) - 1) / 2)) *
                (ρ ^ ((d : ℝ) - 1) * ρ ^ (1 / 2 - (d : ℝ) / 2))) *
              (Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) * Real.exp (‖x‖ * ρ / t)) * ψ ρ := by
            rw [hρ_tot]; ring
        _ = ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * ((1 / t) * t ^ (1 / 2 : ℝ))) *
              (ρ ^ ((d : ℝ) - 1) * ((‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) *
                (‖x‖ * ρ) ^ (-(1 / 2 : ℝ)))) *
              (Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) * Real.exp (‖x‖ * ρ / t)) * ψ ρ := by
            rw [ht_pow, hpow_rρ]; ring
        _ = ρ ^ ((d : ℝ) - 1) * (1 / t * Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) *
              (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) *
              ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (‖x‖ * ρ) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) *
                Real.exp (‖x‖ * ρ / t))) * ψ ρ := by ring
    have hlead_int : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (d - 1) * leadK ρ * ψ ρ) (Icc a b) := by
      have hlead_cont : ContinuousOn leadK (Icc a b) := by
        have hc1 : ContinuousOn (fun ρ : ℝ ↦
            (1 / t) * Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t))) (Icc a b) :=
          continuousOn_const.mul (Real.continuous_exp.comp
            (((continuous_const.add (continuous_pow 2)).neg).div_const (2 * t))).continuousOn
        have hc2 : ContinuousOn (fun ρ : ℝ ↦ (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2)) (Icc a b) :=
          (continuousOn_const.mul continuousOn_id).rpow_const fun ρ hρ ↦
            Or.inl (mul_pos hrx_pos (ha.trans_le hρ.1)).ne'
        have hc3 : ContinuousOn
            (fun ρ : ℝ ↦ (2 * Real.pi * (‖x‖ * ρ / t)) ^ (-(1 / 2 : ℝ))) (Icc a b) :=
          (continuousOn_const.mul
            ((continuousOn_const.mul continuousOn_id).div_const t)).rpow_const fun ρ hρ ↦
              Or.inl (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
                (div_pos (mul_pos hrx_pos (ha.trans_le hρ.1)) ht_pos).ne')
        have hc4 : ContinuousOn (fun ρ : ℝ ↦ Real.exp (‖x‖ * ρ / t)) (Icc a b) :=
          (Real.continuous_exp.comp
            ((continuous_const.mul continuous_id).div_const t)).continuousOn
        exact (hc1.mul hc2).mul (hc3.mul hc4)
      exact ((((continuous_pow (d - 1)).continuousOn.mul hlead_cont).mul
        hψ_cont.continuousOn)).integrableOn_Icc
    rw [radialConeHeatFlow_eq_setIntegral_Icc d beta ha hsupp, hconv_eq,
      ← integral_sub
        (integrableOn_radialConeHeatFlow_integrand d beta hψ_cont ha t ‖x‖) hlead_int,
      Real.norm_eq_abs]
    have hmono : |∫ ρ in Icc a b,
          (ρ ^ (d - 1) * coneRadialHeatKernel d beta t ‖x‖ ρ * ψ ρ -
            ρ ^ (d - 1) * leadK ρ * ψ ρ)| ≤
        ∫ ρ in Icc a b,
          (C_bess * ((‖x₀‖ / 2) * a) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * t ^ (1 / 2 : ℝ)) *
            (ρ ^ (d - 1) * |ψ ρ|) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on
        ((integrableOn_radialConeHeatFlow_integrand d beta hψ_cont ha t ‖x‖).sub hlead_int).norm
        ((((continuous_pow (d - 1)).continuousOn.mul
          hψ_cont.abs.continuousOn).integrableOn_Icc).const_mul _)
        measurableSet_Icc fun ρ ⟨haρ, _⟩ ↦ ?_
      have hρp : 0 < ρ := ha.trans_le haρ
      have hz_ge : 1 ≤ ‖x‖ * ρ / t := (one_le_div ht_pos).mpr
        (ht_le.trans (mul_le_mul hrx_ge haρ ha.le hrx_pos.le))
      have hb_diff := hbd_large (‖x‖ * ρ / t) hz_ge
      have hexp_le :
          Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) * Real.exp (‖x‖ * ρ / t) ≤ 1 := by
        simpa using exp_kernel_sub_le_exp_sq ht_pos (c := 0) (r := ‖x‖) (ρ := ρ)
          (by simpa using sq_nonneg (‖x‖ - ρ))
      have hrρ_ge : (‖x₀‖ / 2) * a ≤ ‖x‖ * ρ := mul_le_mul hrx_ge haρ ha.le hrx_pos.le
      have hrρ_pow : (‖x‖ * ρ) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) ≤
          ((‖x₀‖ / 2) * a) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos (half_pos hr₀) ha) hrρ_ge (by linarith)
      have hpow_comb : (1 / t) * (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) *
          (‖x‖ * ρ / t) ^ (-(3 / 2 : ℝ)) =
          (‖x‖ * ρ) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * t ^ (1 / 2 : ℝ) := by
        rw [rpow_div_eq_mul_rpow_neg (mul_pos hrx_pos hρp).le ht_pos.le, neg_neg, one_div,
          ← Real.rpow_neg_one t,
          show t ^ (-1 : ℝ) * (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) *
              ((‖x‖ * ρ) ^ (-(3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ)) =
            ((‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) * (‖x‖ * ρ) ^ (-(3 / 2 : ℝ))) *
              (t ^ (-1 : ℝ) * t ^ (3 / 2 : ℝ)) by ring,
          ← Real.rpow_add (mul_pos hrx_pos hρp), ← Real.rpow_add ht_pos,
          show 1 - (d : ℝ) / 2 + -(3 / 2 : ℝ) = -(1 / 2 : ℝ) - (d : ℝ) / 2 by ring,
          show (-1 : ℝ) + (3 / 2 : ℝ) = 1 / 2 by norm_num]
      rw [Real.norm_eq_abs, coneRadialHeatKernel_of_pos d beta ht_pos hrx_pos hρp]
      have hsub_fac :
          ρ ^ (d - 1) * (1 / t * Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) *
            (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) * Real.besselI beta (‖x‖ * ρ / t)) * ψ ρ -
          ρ ^ (d - 1) * leadK ρ * ψ ρ =
          (ρ ^ (d - 1) * ψ ρ) * (1 / t * Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) *
            (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2)) *
            (Real.besselI beta (‖x‖ * ρ / t) -
              (2 * Real.pi * (‖x‖ * ρ / t)) ^ (-(1 / 2 : ℝ)) * Real.exp (‖x‖ * ρ / t)) := by
        dsimp only [leadK]; ring
      rw [hsub_fac, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hρp.le _),
        abs_of_pos (mul_pos (mul_pos (one_div_pos.mpr ht_pos) (Real.exp_pos _))
          (Real.rpow_pos_of_pos (mul_pos hrx_pos hρp) _))]
      calc (ρ ^ (d - 1) * |ψ ρ|) *
            (1 / t * Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) * (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2)) *
            |Real.besselI beta (‖x‖ * ρ / t) -
              (2 * Real.pi * (‖x‖ * ρ / t)) ^ (-(1 / 2 : ℝ)) * Real.exp (‖x‖ * ρ / t)|
          ≤ (ρ ^ (d - 1) * |ψ ρ|) *
              (1 / t * Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) * (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2)) *
              (C_bess * (‖x‖ * ρ / t) ^ (-(3 / 2 : ℝ)) * Real.exp (‖x‖ * ρ / t)) := by
            gcongr
        _ = (C_bess * ((1 / t) * (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) *
              (‖x‖ * ρ / t) ^ (-(3 / 2 : ℝ))) *
              (Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) * Real.exp (‖x‖ * ρ / t))) *
              (ρ ^ (d - 1) * |ψ ρ|) := by ring
        _ ≤ (C_bess * (((‖x₀‖ / 2) * a) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * t ^ (1 / 2 : ℝ)) *
              1) * (ρ ^ (d - 1) * |ψ ρ|) := by
            rw [hpow_comb]
            gcongr
        _ = (C_bess * ((‖x₀‖ / 2) * a) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * t ^ (1 / 2 : ℝ)) *
              (ρ ^ (d - 1) * |ψ ρ|) := by ring
    refine hmono.trans_eq ?_
    rw [integral_const_mul]
    dsimp only [K_rem, Cψ]
    ring
  have hsum := hdiff_zero.add hlead_lim
  rw [zero_add] at hsum
  exact hsum.congr fun q ↦ by ring

/-- Initial-time limit of `radialConeHeatFlow d beta ψ t x` as `(t, x) → (0⁺, x₀)` for every
`x₀ ∈ ℝᵈ`, assuming `1 ≤ d`, `0 < 1 - d / 2 + beta`, and `ψ ∈ C_c(0, ∞)`. -/
theorem tendsto_radialConeHeatFlow_init (d : ℕ) (hd : 1 ≤ d) {beta : ℝ}
    (hbeta_exp : 0 < 1 - (d : ℝ) / 2 + beta) {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ Ioi 0)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ radialConeHeatFlow d beta ψ q.1 q.2)
      (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 (ψ ‖x₀‖)) := by
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    exact tendsto_radialConeHeatFlow_init_zero d hd hbeta_exp hψ_cont hψ_supp hψ_sub
  · exact tendsto_radialConeHeatFlow_init_ne_zero d hd beta hψ_cont hψ_supp hψ_sub hx₀

end RadialLimit

/-! ### Section 3: Global Continuity on `[0, ∞) × ℝᵈ` and Uniform Spatial Decay -/

section ExtensionAndDecay

private lemma continuous_of_continuousOn_closure_eq_zero {α : Type*} [TopologicalSpace α]
    {Ω : Set α} (hΩ : IsOpen Ω) {u : α → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (hu0 : ∀ p ∉ Ω, u p = 0) : Continuous u := by
  have hu_compl : ContinuousOn u Ωᶜ :=
    (continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦ hu0 p hp
  have hunion : closure Ω ∪ Ωᶜ = univ := by
    ext p
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hp : p ∈ Ω
    · exact Or.inl (subset_closure hp)
    · exact Or.inr hp
  exact continuousOn_univ.mp
    (hunion ▸ hu_cont.union_of_isClosed hu_compl isClosed_closure hΩ.isClosed_compl)

private lemma exists_abs_sphereZeroHomogeneousExt_le (d : ℕ)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ} (hu_cont : Continuous u) :
    ∃ M ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      |TauCeti.Manifold.sphereZeroHomogeneousExt u x| ≤ M := by
  by_cases hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty
  · have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    have hne_univ : (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).Nonempty :=
      ⟨⟨hne.some, hne.some_mem⟩, mem_univ _⟩
    obtain ⟨pmax, -, hpmax⟩ :=
      isCompact_univ.exists_isMaxOn hne_univ hu_cont.abs.continuousOn
    refine ⟨|u pmax|, abs_nonneg _, fun x ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0
      rw [TauCeti.Manifold.sphereZeroHomogeneousExt_zero, abs_zero]
      exact abs_nonneg _
    · rw [TauCeti.Manifold.sphereZeroHomogeneousExt_of_ne_zero hx0]
      exact hpmax (mem_univ _)
  · refine ⟨0, le_rfl, fun x ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0
      rw [TauCeti.Manifold.sphereZeroHomogeneousExt_zero, abs_zero]
    · exact False.elim (hne ⟨_, (TauCeti.Manifold.sphereUnitProj hx0).2⟩)

private lemma continuousAt_sphereZeroHomogeneousExt (d : ℕ)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ} (hu_cont : Continuous u)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ≠ 0) :
    ContinuousAt (TauCeti.Manifold.sphereZeroHomogeneousExt u) x₀ := by
  classical
  let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := TauCeti.Manifold.sphereUnitProj hx₀
  let proj : EuclideanSpace ℝ (Fin d) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun y ↦ if hy : y = 0 then q else TauCeti.Manifold.sphereUnitProj hy
  have hproj_cont : ContinuousAt proj x₀ := by
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    have hev : ((↑) ∘ proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᶠ[𝓝 x₀]
        fun y ↦ ‖y‖⁻¹ • y := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx₀] with y hy
      have hy0 : y ≠ 0 := hy
      simp [proj, hy0]
    exact ((continuous_norm.continuousAt.inv₀
      (norm_ne_zero_iff.mpr hx₀)).smul continuousAt_id).congr hev.symm
  have hev_ext : TauCeti.Manifold.sphereZeroHomogeneousExt u =ᶠ[𝓝 x₀] u ∘ proj := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx₀] with y hy
    have hy0 : y ≠ 0 := hy
    simp [proj, hy0, TauCeti.Manifold.sphereZeroHomogeneousExt_of_ne_zero hy0]
  exact (hu_cont.continuousAt.comp hproj_cont).congr hev_ext.symm

/-- Global joint continuity of `radialConeHeatFlowExt d beta ψ` on `[0, ∞) × ℝᵈ` whenever `1 ≤ d`,
`0 < 1 - d / 2 + beta`, and `ψ ∈ C_c(0, ∞)`. -/
theorem continuousOn_radialConeHeatFlowExt (d : ℕ) (hd : 1 ≤ d) {beta : ℝ}
    (hbeta_exp : 0 < 1 - (d : ℝ) / 2 + beta) {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ Ioi 0) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      radialConeHeatFlowExt d beta ψ q.1 q.2) (Ici 0 ×ˢ univ) := by
  have hflow_cont := continuousOn_radialConeHeatFlow d hd hbeta_exp hψ_cont hψ_supp hψ_sub
  intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  change 0 ≤ t₀ at ht₀
  rcases ht₀.eq_or_lt with rfl | ht₀_pos
  · have hunion : (Ici (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) =
        (Ioi 0 ×ˢ univ) ∪ ({0} ×ˢ univ) := by
      ext ⟨t, x⟩
      simp only [mem_prod, mem_Ici, mem_univ, and_true, mem_union, mem_Ioi, mem_singleton_iff]
      exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
    rw [hunion]
    refine ContinuousWithinAt.union ?_ ?_
    · rw [ContinuousWithinAt, radialConeHeatFlowExt_of_nonpos d beta ψ le_rfl x₀,
        nhdsWithin_prod_eq, nhdsWithin_univ]
      have hinit := tendsto_radialConeHeatFlow_init d hd hbeta_exp hψ_cont hψ_supp hψ_sub x₀
      refine hinit.congr' ?_
      filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin univ_mem] with q ⟨hq1, _⟩
      exact (radialConeHeatFlowExt_of_pos d beta ψ hq1 q.2).symm
    · have hcont_init : ContinuousWithinAt
          (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ψ ‖q.2‖) ({0} ×ˢ univ) (0, x₀) :=
        (hψ_cont.comp (continuous_norm.comp continuous_snd)).continuousWithinAt
      exact hcont_init.congr
        (fun q hq ↦ radialConeHeatFlowExt_of_nonpos d beta ψ (le_of_eq hq.1) q.2)
        (radialConeHeatFlowExt_of_nonpos d beta ψ le_rfl x₀)
  · have hopen : (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))) ∈ 𝓝 (t₀, x₀) :=
      (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht₀_pos, mem_univ _⟩
    have hcont_at : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        radialConeHeatFlowExt d beta ψ q.1 q.2) (t₀, x₀) :=
      (hflow_cont.continuousAt hopen).congr_of_eventuallyEq
        (Filter.eventually_of_mem hopen fun q ⟨hq1, _⟩ ↦
          radialConeHeatFlowExt_of_pos d beta ψ hq1 q.2)
    exact hcont_at.continuousWithinAt

/-- Global joint continuity of `coneEigenModeFlowExt d beta u ψ` on `[0, ∞) × ℝᵈ` whenever
`1 ≤ d`, `0 < 1 - d / 2 + beta`, `u` is continuous on `closure Ω` and vanishes off open `Ω ⊆ Sⁿ`,
and `ψ ∈ C_c(0, ∞)`. -/
theorem continuousOn_coneEigenModeFlowExt (d : ℕ) (hd : 1 ≤ d) {beta : ℝ}
    (hbeta_exp : 0 < 1 - (d : ℝ) / 2 + beta)
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hΩ : IsOpen Ω)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu0 : ∀ p ∉ Ω, u p = 0)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ Ioi 0) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      coneEigenModeFlowExt d beta u ψ q.1 q.2) (Ici 0 ×ˢ univ) := by
  have hu_all : Continuous u := continuous_of_continuousOn_closure_eq_zero hΩ hu_cont hu0
  obtain ⟨M, hM_nn, hM_bd⟩ := exists_abs_sphereZeroHomogeneousExt_le d hu_all
  have hrad_cont :=
    continuousOn_radialConeHeatFlowExt d hd hbeta_exp hψ_cont hψ_supp hψ_sub
  intro ⟨t₀, x₀⟩ hmem
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    change Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        coneEigenModeFlowExt d beta u ψ q.1 q.2) (𝓝[Ici 0 ×ˢ univ] (t₀, 0))
      (𝓝 (coneEigenModeFlowExt d beta u ψ t₀ 0))
    rw [coneEigenModeFlowExt_zero]
    have hrad0 : radialConeHeatFlowExt d beta ψ t₀ (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
      have ht₀ : 0 ≤ t₀ := hmem.1
      rcases ht₀.eq_or_lt with rfl | ht₀_pos
      · rw [radialConeHeatFlowExt_of_nonpos _ _ _ le_rfl, norm_zero]
        exact eq_zero_of_tsupport_subset_Ioi hψ_sub le_rfl
      · rw [radialConeHeatFlowExt_of_pos _ _ _ ht₀_pos, radialConeHeatFlow_def]
        have hzero : ∀ ρ : ℝ,
            ρ ^ (d - 1) * coneRadialHeatKernel d beta t₀
              ‖(0 : EuclideanSpace ℝ (Fin d))‖ ρ * ψ ρ = 0 := fun ρ ↦ by
          rw [norm_zero, coneRadialHeatKernel_zero_left, mul_zero, zero_mul]
        simp_rw [hzero, integral_zero]
    have hlim_M : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        |radialConeHeatFlowExt d beta ψ q.1 q.2| * M) (𝓝[Ici 0 ×ˢ univ] (t₀, 0)) (𝓝 0) := by
      have htend : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          radialConeHeatFlowExt d beta ψ q.1 q.2) (𝓝[Ici 0 ×ˢ univ] (t₀, 0)) (𝓝 0) := by
        simpa only [hrad0] using (hrad_cont (t₀, 0) hmem).tendsto
      simpa only [abs_zero, zero_mul] using (htend.abs).mul_const M
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_M)
    refine Eventually.of_forall fun q ↦ ?_
    rw [Real.norm_eq_abs, coneEigenModeFlowExt_def, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM_bd q.2) (abs_nonneg _)
  · have hrad_at := hrad_cont (t₀, x₀) hmem
    have hang_at : ContinuousWithinAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        TauCeti.Manifold.sphereZeroHomogeneousExt u q.2) (Ici 0 ×ˢ univ) (t₀, x₀) :=
      ((continuousAt_sphereZeroHomogeneousExt d hu_all hx₀).comp
        continuousAt_snd).continuousWithinAt
    exact (hrad_at.mul hang_at).congr (fun q _ ↦ coneEigenModeFlowExt_def d beta u ψ q.1 q.2)
      (coneEigenModeFlowExt_def d beta u ψ t₀ x₀)

/-- Uniform cobounded `O(1 / ‖x‖)` spatial decay of `coneEigenModeFlowExt d beta u ψ t x` for
`t ∈ [0, T]` whenever `1 ≤ d`, `0 < 1 - d / 2 + beta`, `u` is continuous on `closure Ω` and
vanishes off open `Ω ⊆ Sⁿ`, and `ψ ∈ C_c(0, ∞)`. -/
theorem exists_abs_coneEigenModeFlowExt_le (d : ℕ) (hd : 1 ≤ d) {beta : ℝ}
    (hbeta_exp : 0 < 1 - (d : ℝ) / 2 + beta)
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hΩ : IsOpen Ω)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hu_cont : ContinuousOn u (closure Ω)) (hu0 : ∀ p ∉ Ω, u p = 0)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ Ioi 0) {T : ℝ} (hT : 0 ≤ T) :
    ∃ R > 0, ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x‖ →
      |coneEigenModeFlowExt d beta u ψ t x| ≤ C / ‖x‖ := by
  have hu_all : Continuous u := continuous_of_continuousOn_closure_eq_zero hΩ hu_cont hu0
  obtain ⟨M, hM_nn, hM_bd⟩ := exists_abs_sphereZeroHomogeneousExt_le d hu_all
  obtain ⟨a, b, ha, hab, hsupp⟩ := exists_interval_supp_bounds hψ_supp hψ_sub
  have hb_pos : 0 < b := ha.trans_le hab
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hbeta_gt : -1 < beta := by linarith
  have hbeta_neg : -beta - 1 / 2 < 0 := by linarith
  obtain ⟨c₁, c₂, -, hc₂, hbess_bd⟩ := Real.exists_besselI_bounds hbeta_gt
  have hT1_pos : 0 < T + 1 := by linarith
  let R : ℝ := max (2 * b) ((T + 1) / a) + 1
  have hR_pos : 0 < R := by positivity
  let Cψ : ℝ := ∫ ρ in Icc a b, ρ ^ (d - 1) * |ψ ρ|
  have hCψ_nn : 0 ≤ Cψ := setIntegral_nonneg measurableSet_Icc fun ρ hρ ↦
    mul_nonneg (pow_nonneg (ha.trans_le hρ.1).le _) (abs_nonneg _)
  let C : ℝ := M * (2 * c₂ * (a ^ 2) ^ (1 / 2 - (d : ℝ) / 2) * Cψ)
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨R, hR_pos, C, hC_nn, fun t ⟨ht0, htT⟩ x hxR ↦ ?_⟩
  have hr_gt_2b : 2 * b < ‖x‖ := lt_of_lt_of_le
    (by dsimp only [R]; linarith [le_max_left (2 * b) ((T + 1) / a)]) hxR
  have hr_gt_Ta : (T + 1) / a < ‖x‖ :=
    lt_of_lt_of_le (by dsimp only [R]; linarith [le_max_right (2 * b) ((T + 1) / a)]) hxR
  have hr_pos : 0 < ‖x‖ := lt_trans (by positivity) hr_gt_2b
  rcases ht0.eq_or_lt with rfl | ht_pos
  · have hx_not : ‖x‖ ∉ Icc a b := fun hc ↦ by linarith [hc.2]
    have hψx : ψ ‖x‖ = 0 := Function.notMem_support.mp fun h ↦ hx_not (hsupp h)
    rw [coneEigenModeFlowExt_of_nonpos _ _ _ _ le_rfl, hψx, zero_mul, abs_zero]
    positivity
  · rw [coneEigenModeFlowExt_of_pos _ _ _ _ ht_pos, coneEigenModeFlow_def, abs_mul]
    have hflow_le : |radialConeHeatFlow d beta ψ t x| ≤
        (2 * c₂ * (a ^ 2) ^ (1 / 2 - (d : ℝ) / 2) * Cψ) / ‖x‖ := by
      rw [radialConeHeatFlow_eq_setIntegral_Icc d beta ha hsupp]
      have hker_le : ∀ ρ ∈ Icc a b,
          |coneRadialHeatKernel d beta t ‖x‖ ρ| ≤
            (2 * c₂ * (a ^ 2) ^ (1 / 2 - (d : ℝ) / 2)) / ‖x‖ := by
        intro ρ ⟨haρ, hρb⟩
        have hρp : 0 < ρ := ha.trans_le haρ
        have hz_ge : 1 ≤ ‖x‖ * ρ / t := by
          rw [one_le_div ht_pos]
          have hT1 : t ≤ T + 1 := by linarith
          have hxa : T + 1 ≤ ‖x‖ * a := ((div_lt_iff₀ ha).mp hr_gt_Ta).le
          exact hT1.trans (hxa.trans (mul_le_mul_of_nonneg_left haρ hr_pos.le))
        have hz_pos : 0 < ‖x‖ * ρ / t := lt_of_lt_of_le zero_lt_one hz_ge
        have hb_le := (hbess_bd (‖x‖ * ρ / t) hz_pos).2
        have h1z : (1 + ‖x‖ * ρ / t) ^ (-beta - 1 / 2) ≤ (‖x‖ * ρ / t) ^ (-beta - 1 / 2) :=
          Real.rpow_le_rpow_of_nonpos hz_pos (by linarith) hbeta_neg.le
        have hz_pow : (‖x‖ * ρ / t) ^ beta * (‖x‖ * ρ / t) ^ (-beta - 1 / 2) =
            (‖x‖ * ρ / t) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hz_pos]
          congr 1; ring
        have hexp_diff :
            Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) * Real.exp (‖x‖ * ρ / t) ≤
              Real.exp (-‖x‖ ^ 2 / (8 * t)) := by
          have h :=
            exp_kernel_sub_le_exp_sq ht_pos (c := ‖x‖ / 2) (r := ‖x‖) (ρ := ρ) (by nlinarith)
          rwa [show -(‖x‖ / 2) ^ 2 / (2 * t) = -‖x‖ ^ 2 / (8 * t) by ring] at h
        have hfac : (1 / t) * (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) *
            (‖x‖ * ρ / t) ^ (-(1 / 2 : ℝ)) =
            t ^ (-(1 / 2 : ℝ)) * (‖x‖ * ρ) ^ (1 / 2 - (d : ℝ) / 2) :=
          kernel_rpow_half_simp ht_pos (mul_pos hr_pos hρp)
        have ha2_le : a ^ 2 ≤ ‖x‖ * ρ := by
          have ha_le_r : a ≤ ‖x‖ := by linarith
          calc a ^ 2 = a * a := sq a
            _ ≤ ‖x‖ * ρ := mul_le_mul ha_le_r haρ ha.le hr_pos.le
        have hrρ_pow : (‖x‖ * ρ) ^ (1 / 2 - (d : ℝ) / 2) ≤ (a ^ 2) ^ (1 / 2 - (d : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ha) ha2_le (by linarith)
        have ht_exp_le : t ^ (-(1 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (8 * t)) ≤ 2 / ‖x‖ := by
          have hadd := Real.add_one_le_exp (‖x‖ ^ 2 / (4 * t))
          have hpos_arg : 0 < ‖x‖ ^ 2 / (4 * t) := by positivity
          have hexp2 : Real.exp (-‖x‖ ^ 2 / (4 * t)) ≤ 4 * t / ‖x‖ ^ 2 := by
            rw [neg_div, Real.exp_neg]
            have hinv := inv_anti₀ hpos_arg
              (by linarith : ‖x‖ ^ 2 / (4 * t) ≤ Real.exp (‖x‖ ^ 2 / (4 * t)))
            rwa [inv_div] at hinv
          have hsq :
              (t ^ (-(1 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (8 * t))) ^ 2 ≤ (2 / ‖x‖) ^ 2 := by
            calc (t ^ (-(1 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (8 * t))) ^ 2
                = (t ^ (-(1 / 2 : ℝ))) ^ 2 * (Real.exp (-‖x‖ ^ 2 / (8 * t))) ^ 2 := mul_pow _ _ 2
              _ = t ^ (-1 : ℝ) * Real.exp (-‖x‖ ^ 2 / (4 * t)) := by
                  rw [← Real.rpow_natCast (t ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul ht_pos.le,
                    ← Real.exp_nat_mul]
                  congr 2 <;> ring
              _ ≤ t⁻¹ * (4 * t / ‖x‖ ^ 2) := by
                  rw [Real.rpow_neg_one t]
                  exact mul_le_mul_of_nonneg_left hexp2 (by positivity)
              _ = (2 / ‖x‖) ^ 2 := by
                  field_simp [ht_pos.ne', hr_pos.ne']; ring
          rw [← Real.sqrt_sq
              (by positivity : 0 ≤ t ^ (-(1 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (8 * t))),
            ← Real.sqrt_sq (by positivity : 0 ≤ 2 / ‖x‖)]
          exact Real.sqrt_le_sqrt hsq
        rw [coneRadialHeatKernel_of_pos d beta ht_pos hr_pos hρp,
          abs_of_pos (mul_pos (mul_pos (mul_pos (one_div_pos.mpr ht_pos) (Real.exp_pos _))
            (Real.rpow_pos_of_pos (mul_pos hr_pos hρp) _))
            (Real.besselI_pos hbeta_gt hz_pos))]
        calc 1 / t * Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) *
              (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) * Real.besselI beta (‖x‖ * ρ / t)
            ≤ 1 / t * Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) *
                (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) *
                (c₂ * (‖x‖ * ρ / t) ^ beta * (1 + ‖x‖ * ρ / t) ^ (-beta - 1 / 2) *
                  Real.exp (‖x‖ * ρ / t)) := by gcongr
          _ ≤ 1 / t * Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) *
                (‖x‖ * ρ) ^ (1 - (d : ℝ) / 2) *
                (c₂ * (‖x‖ * ρ / t) ^ (-(1 / 2 : ℝ)) * Real.exp (‖x‖ * ρ / t)) := by
              rw [mul_assoc c₂, ← hz_pow]
              gcongr
          _ = c₂ * (t ^ (-(1 / 2 : ℝ)) *
                (Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) * Real.exp (‖x‖ * ρ / t))) *
                (‖x‖ * ρ) ^ (1 / 2 - (d : ℝ) / 2) := by
              linear_combination c₂ * Real.exp (-(‖x‖ ^ 2 + ρ ^ 2) / (2 * t)) *
                Real.exp (‖x‖ * ρ / t) * hfac
          _ ≤ c₂ * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (8 * t))) *
                (a ^ 2) ^ (1 / 2 - (d : ℝ) / 2) := by gcongr
          _ ≤ c₂ * (2 / ‖x‖) * (a ^ 2) ^ (1 / 2 - (d : ℝ) / 2) := by gcongr
          _ = (2 * c₂ * (a ^ 2) ^ (1 / 2 - (d : ℝ) / 2)) / ‖x‖ := by ring
      let B : ℝ := (2 * c₂ * (a ^ 2) ^ (1 / 2 - (d : ℝ) / 2)) / ‖x‖
      have hmono : |∫ ρ in Icc a b, ρ ^ (d - 1) * coneRadialHeatKernel d beta t ‖x‖ ρ * ψ ρ| ≤
          ∫ ρ in Icc a b, B * (ρ ^ (d - 1) * |ψ ρ|) := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        refine setIntegral_mono_on
          (integrableOn_radialConeHeatFlow_integrand d beta hψ_cont ha t ‖x‖).norm
          ((((continuous_pow (d - 1)).continuousOn.mul
            hψ_cont.abs.continuousOn).integrableOn_Icc).const_mul B)
          measurableSet_Icc fun ρ hρ ↦ ?_
        rw [Real.norm_eq_abs, show ρ ^ (d - 1) * coneRadialHeatKernel d beta t ‖x‖ ρ * ψ ρ =
            coneRadialHeatKernel d beta t ‖x‖ ρ * (ρ ^ (d - 1) * ψ ρ) by ring,
          abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (ha.trans_le hρ.1).le _)]
        exact mul_le_mul_of_nonneg_right (hker_le ρ hρ)
          (mul_nonneg (pow_nonneg (ha.trans_le hρ.1).le _) (abs_nonneg _))
      refine hmono.trans_eq ?_
      rw [integral_const_mul]
      dsimp only [B, Cψ]
      ring
    calc |radialConeHeatFlow d beta ψ t x| * |TauCeti.Manifold.sphereZeroHomogeneousExt u x|
        ≤ ((2 * c₂ * (a ^ 2) ^ (1 / 2 - (d : ℝ) / 2) * Cψ) / ‖x‖) * M :=
          mul_le_mul hflow_le (hM_bd x) (abs_nonneg _) (by positivity)
      _ = C / ‖x‖ := by dsimp only [C]; ring

end ExtensionAndDecay

end ProbabilityTheory

end
