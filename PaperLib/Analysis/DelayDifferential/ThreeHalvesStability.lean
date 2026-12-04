/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.DelayDifferential.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-!
# Measurable $3/2$-Stability and Nonoscillatory Convergence

This module establishes the measurable $3/2$-stability criterion and nonoscillatory convergence
theory for first-order linear delay differential equations $x'(t) + c(t) x(\tau(t)) = 0$ on
half-lines $[t_0, \infty)$ with locally integrable nonnegative coefficient $c \ge 0$ and admissible
measurable delay $\tau$.

## Main declarations

* Delay-iterate and guarded `sSup` integral helpers:
  `ODE.tauMin_iterate_two_le_self`, `ODE.le_of_le_tauMin_iterate_two`,
  `ODE.tauMin_le_of_hasDelayThreshold`, `ODE.integral_tau_nonneg`,
  `ODE.integral_tau_abs_eq`, `ODE.image_integral_tau_abs_eq`, `ODE.integral_tau_le_sSup`,
  `ODE.nonneg_sSup_integral_tau`, `ODE.sSup_integral_tau_le`, `ODE.tendsto_integral_Ici_shift`.
* Measurable $3/2$-stability criterion for oscillatory solutions:
  `ODE.threeHalves_contraction_of_le`, `ODE.threeHalves_contraction`,
  `ODE.threeHalves_contraction_abs`, `ODE.threeHalves_bounded_of_le`, `ODE.threeHalves_bounded`,
  `ODE.threeHalves_tendsto_zero_of_lt`, `ODE.threeHalves_tendsto_zero`,
  `ODE.threeHalves_tendsto_zero_abs`.
* Nonoscillatory monotonicity and divergence-to-zero criterion:
  `ODE.antitoneOn_tendsto_of_eventually_pos`, `ODE.monotoneOn_tendsto_of_eventually_neg`,
  `ODE.eventually_monotone_tendsto_of_not_isOscillatory`,
  `ODE.tendsto_zero_of_not_isOscillatory`, `ODE.tendsto_zero_of_threeHalves_lt`,
  `ODE.tendsto_zero_of_sSup_threeHalves_lt`, `ODE.tendsto_zero_of_sSup_abs_threeHalves_lt`.
* Active and sharpness witnesses:
  `ODE.hasDelayThreshold_sub_one`, `ODE.isLinearDelaySolOn_sub_one_tendsto_zero`,
  `ODE.isLinearDelaySolOn_exp_exp_neg`, `ODE.not_isOscillatory_exp_exp_neg`,
  `ODE.tendsto_integral_exp_neg`, `ODE.tendsto_exp_exp_neg_ne_zero`,
  `ODE.myshkisThreeHalvesSol`, `ODE.myshkisThreeHalvesSol_def`,
  `ODE.myshkisThreeHalvesSol_apply`, `ODE.myshkisThreeHalvesDelay`,
  `ODE.myshkisThreeHalvesDelay_def`, `ODE.myshkisThreeHalvesDelay_apply`,
  `ODE.myshkisThreeHalvesSol_of_mem_left`, `ODE.myshkisThreeHalvesSol_of_mem_right`,
  `ODE.myshkisThreeHalvesSol_add_five_halves`, `ODE.myshkisThreeHalvesSol_add_five`,
  `ODE.myshkisThreeHalvesSol_abs_le_one`, `ODE.continuous_myshkisThreeHalvesSol`,
  `ODE.isLocallyACOnIci_myshkisThreeHalvesSol`, `ODE.isOscillatory_myshkisThreeHalvesSol`,
  `ODE.not_tendsto_zero_myshkisThreeHalvesSol`,
  `ODE.myshkisThreeHalvesDelay_add_five_halves`, `ODE.monotone_myshkisThreeHalvesDelay`,
  `ODE.tauMin_myshkisThreeHalvesDelay`, `ODE.isAdmissibleDelay_myshkisThreeHalvesDelay`,
  `ODE.hasDelayThreshold_myshkisThreeHalvesDelay`,
  `ODE.isLinearDelaySolOn_myshkisThreeHalvesSol`, `ODE.integral_myshkisThreeHalvesDelay_le`,
  `ODE.sSup_integral_myshkisThreeHalvesDelay`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### 1. Delay-Iterate Ordering and Guarded Integral Helpers -/

section Helpers

/-- Under `0 ≤ a < t₀`, `a ≤ t`, `IsAdmissibleDelay τ a`, and `t₀ ≤ (tauMin τ)^[2] t`, the
two-step iterate `(tauMin τ)^[2] t` satisfies `(tauMin τ)^[2] t ≤ tauMin τ t` and
`tauMin τ t ≤ t`. -/
theorem tauMin_iterate_two_le_self {τ : ℝ → ℝ} {a t₀ t : ℝ} (hτ : IsAdmissibleDelay τ a)
    (ha : 0 ≤ a) (hat₀ : a < t₀) (hat : a ≤ t) (ht₀ : t₀ ≤ (tauMin τ)^[2] t) :
    (tauMin τ)^[2] t ≤ tauMin τ t ∧ tauMin τ t ≤ t := by
  have htau2_pos : 0 < tauMin τ (tauMin τ t) := by
    simpa [Function.iterate_succ_apply'] using (ha.trans_lt hat₀).trans_le ht₀
  have hbdd_tau : BddBelow (τ '' Ici (tauMin τ t)) := by
    by_contra hnot
    have hzero : tauMin τ (tauMin τ t) = 0 := by
      rw [tauMin_apply, Real.sInf_of_not_bddBelow hnot]
    linarith
  have htau_le : tauMin τ t ≤ t :=
    tauMin_le_of_le_of_nonneg le_rfl (ha.trans hat) (hτ.le_self hat)
  refine ⟨?_, htau_le⟩
  simpa [Function.iterate_succ_apply'] using tauMin_mono htau_le hbdd_tau

/-- Full chain `t₀ ≤ (tauMin τ)^[2] t ≤ tauMin τ t ≤ t` under `0 ≤ a < t₀`, `a ≤ t`,
`IsAdmissibleDelay τ a`, and `t₀ ≤ (tauMin τ)^[2] t`. -/
theorem le_of_le_tauMin_iterate_two {τ : ℝ → ℝ} {a t₀ t : ℝ} (hτ : IsAdmissibleDelay τ a)
    (ha : 0 ≤ a) (hat₀ : a < t₀) (hat : a ≤ t) (ht₀ : t₀ ≤ (tauMin τ)^[2] t) :
    t₀ ≤ (tauMin τ)^[2] t ∧ (tauMin τ)^[2] t ≤ tauMin τ t ∧ tauMin τ t ≤ t :=
  ⟨ht₀, tauMin_iterate_two_le_self hτ ha hat₀ hat ht₀⟩

/-- Above a delay threshold `ρ ≤ t`, `τ` is bounded below on `[t, ∞)` and `[tauMin τ t, ∞)`,
with `t₁ < tauMin τ t` and `(tauMin τ)^[2] t ≤ tauMin τ t ≤ t`. -/
theorem tauMin_le_of_hasDelayThreshold {τ : ℝ → ℝ} {a t₁ ρ t : ℝ} (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t₁ ρ) (ht : ρ ≤ t) :
    BddBelow (τ '' Ici t) ∧ t₁ < tauMin τ t ∧ BddBelow (τ '' Ici (tauMin τ t)) ∧
      (tauMin τ)^[2] t ≤ tauMin τ t ∧ tauMin τ t ≤ t := by
  have hbdd_t : BddBelow (τ '' Ici t) := bddBelow_image_Ici_mono ht hρ.bddBelow_rho
  have ht₁_lt : t₁ < tauMin τ t := hρ.lt_tauMin_rho.trans_le (tauMin_mono ht hρ.bddBelow_rho)
  have hbdd_tau : BddBelow (τ '' Ici (tauMin τ t)) :=
    bddBelow_image_Ici_mono ht₁_lt.le ((hasDelayThreshold_iff τ a t₁ ρ).mp hρ).2.1
  have htau_le : tauMin τ t ≤ t := tauMin_le_self hbdd_t (hτ.le_self (hρ.a_lt_rho.le.trans ht))
  have htau2_le : (tauMin τ)^[2] t ≤ tauMin τ t := by
    simpa [Function.iterate_succ_apply'] using tauMin_mono htau_le hbdd_tau
  exact ⟨hbdd_t, ht₁_lt, hbdd_tau, htau2_le, htau_le⟩

private lemma tauMin_t₀_le {τ : ℝ → ℝ} {a t₁ ρ t₀ : ℝ} (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t₁ ρ) (ht₀ : ρ ≤ t₀) : tauMin τ t₀ ≤ t₀ :=
  tauMin_le_self (bddBelow_image_Ici_mono ht₀ hρ.bddBelow_rho)
    (hτ.le_self (hρ.a_lt_rho.le.trans ht₀))

private lemma intervalIntegrable_of_locallyIntegrableOn {c : ℝ → ℝ} {a u v : ℝ}
    (hc : LocallyIntegrableOn c (Ici a) volume) (hau : a ≤ u) (hav : a ≤ v) :
    IntervalIntegrable c volume u v :=
  intervalIntegrable_iff.mpr <| (hc.integrableOn_compact_subset
    (fun _ (hw : _ ∈ uIcc u v) ↦ mem_Ici.mpr ((le_min hau hav).trans hw.1))
    isCompact_uIcc).mono_set uIoc_subset_uIcc

private lemma ha_le_tau_of_threshold {τ : ℝ → ℝ} {a t₁ ρ u : ℝ} (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t₁ ρ) (hu : ρ ≤ u) : a ≤ τ u :=
  have hord := tauMin_le_of_hasDelayThreshold hτ hρ hu
  (((hasDelayThreshold_iff τ a t₁ ρ).mp hρ).1.trans hord.2.1.le).trans
    (tauMin_le_apply hord.1 le_rfl)

/-- Nonnegativity of `∫ s in τ u..u, c s` for `u ≥ ρ` when `c ≥ 0` on `Ici a`. -/
theorem integral_tau_nonneg {c τ : ℝ → ℝ} {a t₁ ρ u : ℝ}
    (hc_nonneg : ∀ t ≥ a, 0 ≤ c t) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t₁ ρ) (hu : ρ ≤ u) :
    0 ≤ ∫ s in τ u..u, c s :=
  intervalIntegral.integral_nonneg (hτ.le_self (hρ.a_lt_rho.le.trans hu)) fun s hs ↦
    hc_nonneg s ((ha_le_tau_of_threshold hτ hρ hu).trans hs.1)

/-- On `u ≥ ρ`, integrating `|c s|` over `τ u..u` equals integrating `c s` when `c ≥ 0` on
`Ici a`. -/
theorem integral_tau_abs_eq {c τ : ℝ → ℝ} {a t₁ ρ u : ℝ}
    (hc_nonneg : ∀ t ≥ a, 0 ≤ c t) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t₁ ρ) (hu : ρ ≤ u) :
    ∫ s in τ u..u, |c s| = ∫ s in τ u..u, c s := by
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le (hτ.le_self (hρ.a_lt_rho.le.trans hu))] at hs
  exact abs_of_nonneg (hc_nonneg s ((ha_le_tau_of_threshold hτ hρ hu).trans hs.1))

/-- The image sets `(fun u ↦ ∫ s in τ u..u, |c s|) '' Ici ρ` and
`(fun u ↦ ∫ s in τ u..u, c s) '' Ici ρ` coincide when `c ≥ 0` on `Ici a`. -/
theorem image_integral_tau_abs_eq {c τ : ℝ → ℝ} {a t₁ ρ : ℝ}
    (hc_nonneg : ∀ t ≥ a, 0 ≤ c t) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t₁ ρ) :
    (fun u ↦ ∫ s in τ u..u, |c s|) '' Ici ρ =
      (fun u ↦ ∫ s in τ u..u, c s) '' Ici ρ := by
  ext y
  exact ⟨fun ⟨u, hu, hEq⟩ ↦ ⟨u, hu, hEq ▸ (integral_tau_abs_eq hc_nonneg hτ hρ hu).symm⟩,
    fun ⟨u, hu, hEq⟩ ↦ ⟨u, hu, hEq ▸ integral_tau_abs_eq hc_nonneg hτ hρ hu⟩⟩

/-- Guarded upper bound by `sSup` on `Ici ρ` for `∫ s in τ u..u, c s`. -/
theorem integral_tau_le_sSup {c τ : ℝ → ℝ} {ρ u : ℝ}
    (hbdd : BddAbove ((fun v ↦ ∫ s in τ v..v, c s) '' Ici ρ)) (hu : ρ ≤ u) :
    ∫ s in τ u..u, c s ≤ sSup ((fun v ↦ ∫ s in τ v..v, c s) '' Ici ρ) :=
  le_csSup hbdd ⟨u, hu, rfl⟩

/-- Guarded nonnegativity of `sSup ((fun u ↦ ∫ s in τ u..u, c s) '' Ici ρ)` when `c ≥ 0` on
`Ici a`. -/
theorem nonneg_sSup_integral_tau {c τ : ℝ → ℝ} {a t₁ ρ : ℝ}
    (hc_nonneg : ∀ t ≥ a, 0 ≤ c t) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t₁ ρ)
    (hbdd : BddAbove ((fun u ↦ ∫ s in τ u..u, c s) '' Ici ρ)) :
    0 ≤ sSup ((fun u ↦ ∫ s in τ u..u, c s) '' Ici ρ) :=
  (integral_tau_nonneg hc_nonneg hτ hρ le_rfl).trans (integral_tau_le_sSup hbdd le_rfl)

/-- A pointwise upper bound on `Ici ρ` implies `BddAbove` and the corresponding `sSup` bound for
`(fun u ↦ ∫ s in τ u..u, c s) '' Ici ρ`. -/
theorem sSup_integral_tau_le {c τ : ℝ → ℝ} {ρ B : ℝ}
    (hB : ∀ u ≥ ρ, ∫ s in τ u..u, c s ≤ B) :
    BddAbove ((fun u ↦ ∫ s in τ u..u, c s) '' Ici ρ) ∧
      sSup ((fun u ↦ ∫ s in τ u..u, c s) '' Ici ρ) ≤ B :=
  ⟨⟨B, fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ hB u hu⟩,
    csSup_le ⟨_, ⟨ρ, le_rfl, rfl⟩⟩ fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ hB u hu⟩

/-- Shifting the lower limit of a divergent indefinite integral `∫ s in a..t, c s → +∞` upward
to `c₀ ≥ a` preserves divergence to `+∞`. -/
theorem tendsto_integral_Ici_shift {c : ℝ → ℝ} {a c₀ : ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hac₀ : a ≤ c₀)
    (hdiv : Tendsto (fun t ↦ ∫ s in a..t, c s) atTop atTop) :
    Tendsto (fun t ↦ ∫ s in c₀..t, c s) atTop atTop := by
  have hint₀ := intervalIntegrable_of_locallyIntegrableOn hc_loc le_rfl hac₀
  refine (tendsto_atTop_add_const_right _ (-(∫ s in a..c₀, c s)) hdiv).congr' ?_
  filter_upwards [eventually_ge_atTop c₀] with t ht
  rw [← intervalIntegral.integral_add_adjacent_intervals hint₀
    (intervalIntegrable_of_locallyIntegrableOn hc_loc hac₀ (hac₀.trans ht))]
  ring

end Helpers

/-! ### 2. Measurable $3/2$-Stability Criterion for Oscillatory Solutions -/

section ThreeHalves

private lemma integral_min_one_sub_eq {q : ℝ} (hq : 1 ≤ q) :
    ∫ r in (0 : ℝ)..q, min (1 : ℝ) (q - r) = q - 1 / 2 := by
  have hcont : Continuous fun r : ℝ ↦ min (1 : ℝ) (q - r) :=
    continuous_const.min (continuous_const.sub continuous_id)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (q - 1)) (hcont.intervalIntegrable (q - 1) q)]
  have hleft : ∫ r in (0 : ℝ)..(q - 1), min (1 : ℝ) (q - r) = q - 1 := by
    have hcongr : ∫ r in (0 : ℝ)..(q - 1), min (1 : ℝ) (q - r) = ∫ _ in (0 : ℝ)..(q - 1), 1 :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le (sub_nonneg.mpr hq)] at hr; exact min_eq_left (by linarith [hr.2])
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hright : ∫ r in (q - 1)..q, min (1 : ℝ) (q - r) = 1 / 2 := by
    have hcongr : ∫ r in (q - 1)..q, min (1 : ℝ) (q - r) = ∫ r in (q - 1)..q, (q - r) :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le (by linarith : q - 1 ≤ q)] at hr; exact min_eq_right (by linarith [hr.1])
    have hd : ∀ r ∈ uIcc (q - 1) q, HasDerivAt (fun s ↦ -((q - s) * (q - s)) / 2) (q - r) r :=
      fun r _ ↦ by
        have h1 : HasDerivAt (fun s ↦ q - s) (-1 : ℝ) r := by
          simpa using (hasDerivAt_id' r).const_sub q
        convert ((h1.mul h1).fun_neg.div_const 2) using 1; ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    ring
  rw [hleft, hright]; ring

private lemma integral_min_one_sub_lt {q Fz : ℝ} (hlt : Fz < q) :
    ∫ r in (0 : ℝ)..Fz, min (1 : ℝ) (q - r) < ∫ r in (0 : ℝ)..q, min (1 : ℝ) (q - r) := by
  have hcont : Continuous fun r : ℝ ↦ min (1 : ℝ) (q - r) :=
    continuous_const.min (continuous_const.sub continuous_id)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 Fz) (hcont.intervalIntegrable Fz q)]
  refine lt_add_of_pos_right _ ?_
  let m : ℝ := (Fz + q) / 2
  let c₀ : ℝ := min 1 ((q - Fz) / 2)
  have hFzm : Fz < m := by dsimp [m]; linarith
  have hmq : m < q := by dsimp [m]; linarith
  have hle_m : c₀ * (m - Fz) ≤ ∫ r in Fz..m, min (1 : ℝ) (q - r) := by
    rw [show c₀ * (m - Fz) = ∫ _ in Fz..m, c₀ by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
    refine intervalIntegral.integral_mono_on hFzm.le intervalIntegrable_const
      (hcont.intervalIntegrable Fz m) fun r hr ↦
      le_min (min_le_left _ _) ((min_le_right _ _).trans (by dsimp [m] at hr; linarith [hr.2]))
  have hm_le_q : ∫ r in Fz..m, min (1 : ℝ) (q - r) ≤ ∫ r in Fz..q, min (1 : ℝ) (q - r) :=
    intervalIntegral.integral_mono_interval le_rfl hFzm.le hmq.le
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun r hr ↦ le_min zero_le_one (sub_nonneg.mpr hr.2)))
      (hcont.intervalIntegrable Fz q)
  exact (mul_pos (lt_min one_pos (by linarith)) (sub_pos.mpr hFzm)).trans_le (hle_m.trans hm_le_q)

private lemma threeHalves_last_zero {y : ℝ → ℝ} {t₀ t z δ : ℝ}
    (hy_cont : ContinuousOn y (Ici t₀)) (ht : t₀ ≤ t) (htz : t < z) (hyt : y t = 0)
    (hyz_pos : 0 < y z) (hy_pos_right : ∀ w ∈ Icc z (z + δ), 0 < y w) :
    ∃ t' : ℝ, t ≤ t' ∧ t' < z ∧ y t' = 0 ∧ (∀ u ∈ Icc t' (z + δ), 0 ≤ y u) := by
  let Z : Set ℝ := {u ∈ Icc t z | y u = 0}
  have ht_Z : t ∈ Z := ⟨⟨le_rfl, htz.le⟩, hyt⟩
  have hbddZ : BddAbove Z := ⟨z, fun _ hu ↦ hu.1.2⟩
  let t' : ℝ := sSup Z
  have ht_t' : t ≤ t' := le_csSup hbddZ ht_Z
  have ht'_z : t' ≤ z := csSup_le ⟨t, ht_Z⟩ fun _ hu ↦ hu.1.2
  have hyt' : y t' = 0 := by
    have hZ_closed : IsClosed Z := (hy_cont.mono (Icc_subset_Ici_self.trans
      (Ici_subset_Ici.mpr ht))).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    exact (hZ_closed.closure_eq ▸ csSup_mem_closure ⟨t, ht_Z⟩ hbddZ).2
  have ht'_lt_z : t' < z := ht'_z.lt_of_ne fun hEq ↦ by rw [hEq] at hyt'; linarith
  have hy_pos_Ioc : ∀ u ∈ Ioc t' z, 0 < y u := fun u hu ↦ by
    have hu_ne : y u ≠ 0 := fun hyu0 ↦
      hu.1.not_ge (le_csSup hbddZ ⟨⟨ht_t'.trans hu.1.le, hu.2⟩, hyu0⟩)
    by_contra hnot
    obtain ⟨s, hs, hys⟩ := intermediate_value_Icc hu.2
      (hy_cont.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr (ht.trans (ht_t'.trans hu.1.le)))))
      ⟨(lt_of_le_of_ne (not_lt.mp hnot) hu_ne).le, hyz_pos.le⟩
    have hle : s ≤ t' := le_csSup hbddZ ⟨⟨ht_t'.trans (hu.1.le.trans hs.1), hs.2⟩, hys⟩
    linarith [hu.1, hs.1]
  refine ⟨t', ht_t', ht'_lt_z, hyt', fun u hu ↦ ?_⟩
  rcases le_or_gt u z with huz | hzu
  · rcases hu.1.eq_or_lt with rfl | htu
    · exact hyt'.ge
    · exact (hy_pos_Ioc u ⟨htu, huz⟩).le
  · exact (hy_pos_right u ⟨hzu.le, hu.2⟩).le

private lemma threeHalves_mass_lt_q {c τ y : ℝ → ℝ} {a t₁ ρ t₀ B t t' z δ u₁ : ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hc_nonneg : ∀ t ≥ a, 0 ≤ c t)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t₁ ρ) (ht₀ : ρ ≤ t₀)
    (hy : IsLinearDelaySolOn c τ t₀ y) (hB : ∀ u ≥ ρ, ∫ s in τ u..u, c s ≤ B)
    (ht : t₀ ≤ t) (htz : t < z) (ht_t' : t ≤ t') (ht'_lt_z : t' < z)
    (hy_nonneg_ext : ∀ u ∈ Icc t' (z + δ), 0 ≤ y u)
    (hu₁_mem : u₁ ∈ Ioc z (z + δ)) (hyu₁ : y z < y u₁) :
    ∫ s in t'..z, c s < max B 1 := by
  have htau0_le := tauMin_t₀_le hτ hρ ht₀
  have ha_t₀ : a ≤ t₀ := hρ.a_lt_rho.le.trans ht₀
  have hzu₁ : z < u₁ := hu₁_mem.1
  have ht_z : t ≤ z := htz.le
  have ht_u₁ : t ≤ u₁ := ht_z.trans hzu₁.le
  have h_int_neg : ∫ w in z..u₁, c w * y (τ w) < 0 := by
    have hsub := hy.integral_eq_sub (ht.trans ht_z) (ht.trans ht_u₁)
      (htau0_le.trans (ht.trans ht_z)) (htau0_le.trans (ht.trans ht_u₁))
    linarith
  let W : Set ℝ := {w ∈ Icc z u₁ | ∫ s in z..w, c s = 0}
  have hz_W : z ∈ W := ⟨⟨le_rfl, hzu₁.le⟩, intervalIntegral.integral_same⟩
  have hbddW : BddAbove W := ⟨u₁, fun _ hw ↦ hw.1.2⟩
  let w₀ : ℝ := sSup W
  have hz_w₀ : z ≤ w₀ := le_csSup hbddW hz_W
  have hw₀_u₁ : w₀ ≤ u₁ := csSup_le ⟨z, hz_W⟩ fun _ hw ↦ hw.1.2
  have hc_int_zu₁ := intervalIntegrable_of_locallyIntegrableOn hc_loc
    (ha_t₀.trans (ht.trans ht_z)) (ha_t₀.trans (ht.trans ht_u₁))
  have hc_int_zw₀ : ∫ s in z..w₀, c s = 0 := by
    rcases hz_w₀.eq_or_lt with hEq | hzw₀
    · rw [← hEq, intervalIntegral.integral_same]
    · have hF_cont : ContinuousOn (fun w ↦ ∫ s in z..w, c s) (Icc z u₁) := by
        simpa [uIcc_of_le hzu₁.le] using
          (hc_int_zu₁.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
      have hIco : ∀ w ∈ Ico z w₀, ∫ s in z..w, c s = 0 := fun w hw ↦ by
        obtain ⟨w', hw'W, hww'⟩ := (lt_csSup_iff hbddW ⟨z, hz_W⟩).mp hw.2
        have h0 : 0 ≤ ∫ s in z..w, c s := intervalIntegral.integral_nonneg hw.1 fun s hs ↦
          hc_nonneg s ((ha_t₀.trans (ht.trans ht_z)).trans hs.1)
        have hle : ∫ s in z..w, c s ≤ ∫ s in z..w', c s :=
          intervalIntegral.integral_mono_interval le_rfl hw.1 hww'.le
            ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦
              hc_nonneg s ((ha_t₀.trans (ht.trans ht_z)).trans hs.1.le)))
            (hc_int_zu₁.mono_set (uIcc_subset_uIcc left_mem_uIcc
              (by rw [uIcc_of_le hzu₁.le]; exact hw'W.1)))
        linarith [hw'W.2]
      have hne : (𝓝[Ico z w₀] w₀).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico hzw₀.ne]; exact ⟨hzw₀.le, le_rfl⟩)
      exact tendsto_nhds_unique
        ((hF_cont w₀ ⟨hz_w₀, hw₀_u₁⟩).mono
          (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hw₀_u₁)))
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun w hw ↦ (hIco w hw).symm))
  have h_zw₀_zero : ∫ w in z..w₀, c w * y (τ w) = 0 := by
    have hmul_int := hy.intervalIntegrable_mul_comp (ht.trans ht_z) (ht.trans (ht_z.trans hz_w₀))
      (htau0_le.trans (ht.trans ht_z)) (htau0_le.trans (ht.trans (ht_z.trans hz_w₀)))
    obtain ⟨v₀, _, hv₀_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (htau0_le.trans (ht.trans (ht_z.trans hz_w₀))))
      (hy.locallyAC.continuousOn.mono Icc_subset_Ici_self).abs
    let K : ℝ := |y v₀|
    have hle_abs : |∫ w in z..w₀, c w * y (τ w)| ≤ ∫ w in z..w₀, c w * K := by
      refine (intervalIntegral.abs_integral_le_integral_abs hz_w₀).trans ?_
      refine intervalIntegral.integral_mono_on hz_w₀ hmul_int.abs
        ((hc_int_zu₁.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le hzu₁.le]; exact ⟨hz_w₀, hw₀_u₁⟩))).mul_const K) fun w hw ↦ ?_
      have hw_t₀ : t₀ ≤ w := ht.trans (ht_z.trans hw.1)
      rw [abs_mul, abs_of_nonneg (hc_nonneg w (ha_t₀.trans hw_t₀))]
      exact mul_le_mul_of_nonneg_left
        (hv₀_max ⟨tauMin_le_apply (bddBelow_image_Ici_mono ht₀ hρ.bddBelow_rho) hw_t₀,
          (hτ.le_self (ha_t₀.trans hw_t₀)).trans hw.2⟩)
        (hc_nonneg w (ha_t₀.trans hw_t₀))
    rw [intervalIntegral.integral_mul_const, hc_int_zw₀, zero_mul] at hle_abs
    exact abs_eq_zero.mp (le_antisymm hle_abs (abs_nonneg _))
  have hw₀u₁_neg : ∫ w in w₀..u₁, c w * y (τ w) < 0 := by
    have h1 := hy.intervalIntegrable_mul_comp (ht.trans ht_z) (ht.trans (ht_z.trans hz_w₀))
      (htau0_le.trans (ht.trans ht_z)) (htau0_le.trans (ht.trans (ht_z.trans hz_w₀)))
    have h2 := hy.intervalIntegrable_mul_comp (ht.trans (ht_z.trans hz_w₀)) (ht.trans ht_u₁)
      (htau0_le.trans (ht.trans (ht_z.trans hz_w₀))) (htau0_le.trans (ht.trans ht_u₁))
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hw₀_lt_u₁ : w₀ < u₁ := hw₀_u₁.lt_of_ne fun hEq ↦ by
    rw [hEq, intervalIntegral.integral_same] at hw₀u₁_neg; linarith
  have hex_r : ∃ r ∈ Ioo w₀ u₁, c r * y (τ r) < 0 := by
    by_contra hnot
    push Not at hnot
    have hae : ∀ᵐ r ∂volume.restrict (Ioc w₀ u₁), 0 ≤ c r * y (τ r) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall hnot
    have hge : 0 ≤ ∫ r in w₀..u₁, c r * y (τ r) := by
      rw [intervalIntegral.integral_of_le hw₀_lt_u₁.le]
      exact MeasureTheory.integral_nonneg_of_ae hae
    linarith
  obtain ⟨r, hr_Ioo, hr_neg⟩ := hex_r
  have hz_lt_r : z < r := hz_w₀.trans_lt hr_Ioo.1
  have hr_ge_t : t ≤ r := ht_z.trans hz_lt_r.le
  have hyτr_neg : y (τ r) < 0 := by_contra fun h ↦
    hr_neg.not_ge (mul_nonneg (hc_nonneg r (ha_t₀.trans (ht.trans hr_ge_t))) (not_lt.mp h))
  have hτr_lt_t' : τ r < t' := by_contra fun h ↦
    hyτr_neg.not_ge (hy_nonneg_ext _ ⟨not_lt.mp h,
      (hτ.le_self (ha_t₀.trans (ht.trans hr_ge_t))).trans (hr_Ioo.2.le.trans hu₁_mem.2)⟩)
  have hzr_pos : 0 < ∫ s in z..r, c s := lt_of_le_of_ne
    (intervalIntegral.integral_nonneg hz_lt_r.le fun s hs ↦
      hc_nonneg s ((ha_t₀.trans (ht.trans ht_z)).trans hs.1))
    fun heq ↦ hr_Ioo.1.not_ge (le_csSup hbddW ⟨⟨hz_lt_r.le, hr_Ioo.2.le⟩, heq.symm⟩)
  have ha_τr := ha_le_tau_of_threshold hτ hρ (ht₀.trans (ht.trans hr_ge_t))
  have ha_t' : a ≤ t' := ha_t₀.trans (ht.trans ht_t')
  have h1 := intervalIntegrable_of_locallyIntegrableOn hc_loc ha_t' (ha_t'.trans ht'_lt_z.le)
  have h2 := intervalIntegrable_of_locallyIntegrableOn hc_loc (ha_t'.trans ht'_lt_z.le)
    (ha_t'.trans (ht'_lt_z.le.trans hz_lt_r.le))
  have h3 := intervalIntegrable_of_locallyIntegrableOn hc_loc ha_τr ha_t'
  have h4 := intervalIntegrable_of_locallyIntegrableOn hc_loc ha_t'
    (ha_t'.trans (ht'_lt_z.le.trans hz_lt_r.le))
  have hnonneg_τt' : 0 ≤ ∫ s in τ r..t', c s :=
    intervalIntegral.integral_nonneg hτr_lt_t'.le fun s hs ↦ hc_nonneg s (ha_τr.trans hs.1)
  have hFz_lt_Fr : ∫ s in t'..z, c s < ∫ s in t'..r, c s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]; linarith
  have hFr_le_τr : ∫ s in t'..r, c s ≤ ∫ s in τ r..r, c s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h3 h4]; linarith
  exact hFz_lt_Fr.trans_le
    (hFr_le_τr.trans ((hB r (ht₀.trans (ht.trans hr_ge_t))).trans (le_max_left B 1)))

private lemma threeHalves_deriv_ae_le {c τ y : ℝ → ℝ} {a t₁ ρ t₀ B t t' z δ Mε : ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hc_nonneg : ∀ t ≥ a, 0 ≤ c t)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t₁ ρ) (ht₀ : ρ ≤ t₀)
    (hy : IsLinearDelaySolOn c τ t₀ y) (hB : ∀ u ≥ ρ, ∫ s in τ u..u, c s ≤ B)
    (ht : t₀ ≤ t) (ht_t' : t ≤ t') (ht'_lt_z : t' < z) (hyt' : y t' = 0)
    (htau2 : t₀ ≤ (tauMin τ)^[2] t) (hMε_pos : 0 < Mε) (hδ_pos : 0 < δ)
    (hy_win : ∀ v ∈ Icc ((tauMin τ)^[2] t) z, |y v| ≤ Mε)
    (hy_nonneg_ext : ∀ u ∈ Icc t' (z + δ), 0 ≤ y u)
    (hFz_lt_q : ∫ s in t'..z, c s < max B 1) :
    ∀ᵐ v ∂volume.restrict (Ioc t' z),
      deriv y v ≤ Mε * (min (1 : ℝ) (max B 1 - ∫ s in t'..v, c s) * c v) := by
  let q : ℝ := max B 1
  let F : ℝ → ℝ := fun v ↦ ∫ s in t'..v, c s
  have hord_t := tauMin_le_of_hasDelayThreshold hτ hρ (ht₀.trans ht)
  have htau0_le := tauMin_t₀_le hτ hρ ht₀
  have ha_t₀ : a ≤ t₀ := hρ.a_lt_rho.le.trans ht₀
  have ha_tau_t : a ≤ tauMin τ t := ((hasDelayThreshold_iff τ a t₁ ρ).mp hρ).1.trans hord_t.2.1.le
  have ha_t' : a ≤ t' := ha_t₀.trans (ht.trans ht_t')
  have hc_int_t'z :=
    intervalIntegrable_of_locallyIntegrableOn hc_loc ha_t' (ha_t'.trans ht'_lt_z.le)
  have hy_ae_deriv : ∀ᵐ v ∂volume.restrict (Ioc t' z), deriv y v = -c v * y (τ v) := by
    filter_upwards [hy.ae_hasDerivAt.filter_mono (ae_mono (Measure.restrict_mono
      (fun _ (hw : _ ∈ Ioc t' z) ↦ ht.trans (ht_t'.trans hw.1.le)) le_rfl))]
      with v hv using hv.deriv
  rw [ae_restrict_iff' measurableSet_Ioc] at hy_ae_deriv ⊢
  filter_upwards [hy_ae_deriv] with v hv hv_mem
  rw [hv hv_mem]
  have hv_t : t ≤ v := ht_t'.trans hv_mem.1.le
  have hv_z : v ≤ z := hv_mem.2
  have hcv_nonneg : 0 ≤ c v := hc_nonneg v (ha_t₀.trans (ht.trans hv_t))
  have hFv_le : F v ≤ F z := intervalIntegral.integral_mono_interval le_rfl hv_mem.1.le hv_z
    ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun s hs ↦ hc_nonneg s (ha_t'.trans hs.1.le)))
    hc_int_t'z
  have hmin_nonneg : 0 ≤ min (1 : ℝ) (q - F v) := le_min zero_le_one (by dsimp [q, F]; linarith)
  have hτv_ge : tauMin τ t ≤ τ v := tauMin_le_apply hord_t.1 hv_t
  have hτv_le : τ v ≤ v := hτ.le_self (ha_t₀.trans (ht.trans hv_t))
  have hyτv_abs : |y (τ v)| ≤ Mε := hy_win _ ⟨hord_t.2.2.2.1.trans hτv_ge, hτv_le.trans hv_z⟩
  rcases le_or_gt t' (τ v) with ht'τ | hτt'
  · have hyτv_nonneg : 0 ≤ y (τ v) :=
      hy_nonneg_ext _ ⟨ht'τ, hτv_le.trans (hv_z.trans (by linarith))⟩
    exact (neg_nonpos.mpr (mul_nonneg hcv_nonneg hyτv_nonneg) |>.trans'
      (by rw [neg_mul])).trans (mul_nonneg hMε_pos.le (mul_nonneg hmin_nonneg hcv_nonneg))
  · have hτv_t₀ : t₀ ≤ τ v := htau2.trans (hord_t.2.2.2.1.trans hτv_ge)
    have hτv_tau0 : tauMin τ t₀ ≤ τ v := htau0_le.trans hτv_t₀
    have hsub_y := hy.integral_eq_sub hτv_t₀ (ht.trans ht_t') hτv_tau0
      (htau0_le.trans (ht.trans ht_t'))
    rw [hyt', zero_sub] at hsub_y
    have hmul_int := hy.intervalIntegrable_mul_comp hτv_t₀ (ht.trans ht_t') hτv_tau0
      (htau0_le.trans (ht.trans ht_t'))
    have hc_int_τt' := intervalIntegrable_of_locallyIntegrableOn hc_loc (ha_t₀.trans hτv_t₀) ha_t'
    have h_neg_y_le2 : -y (τ v) ≤ Mε * ∫ w in τ v..t', c w := by
      rw [show -y (τ v) = ∫ w in τ v..t', -(c w * y (τ w)) by
        rw [intervalIntegral.integral_neg, hsub_y], ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hτt'.le hmul_int.neg (hc_int_τt'.const_mul Mε)
        fun w hw ↦ ?_
      have hw_ge_tau : tauMin τ t ≤ w := hτv_ge.trans hw.1
      have hτw_ge : (tauMin τ)^[2] t ≤ τ w := by
        rw [Function.iterate_succ_apply']; exact tauMin_le_apply hord_t.2.2.1 hw_ge_tau
      have hyτw_neg : -y (τ w) ≤ Mε := (neg_le_abs _).trans
        (hy_win _ ⟨hτw_ge, (hτ.le_self (ha_tau_t.trans hw_ge_tau)).trans (hw.2.trans ht'_lt_z.le)⟩)
      rw [show -(c w * y (τ w)) = c w * (-y (τ w)) by ring, show Mε * c w = c w * Mε by ring]
      exact mul_le_mul_of_nonneg_left hyτw_neg (hc_nonneg w (ha_tau_t.trans hw_ge_tau))
    have h_int_τt'_le : ∫ w in τ v..t', c w ≤ q - F v := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals hc_int_τt'
        (intervalIntegrable_of_locallyIntegrableOn hc_loc ha_t' (ha_t'.trans hv_mem.1.le))
      have hle_q : ∫ w in τ v..v, c w ≤ q :=
        (hB v (ht₀.trans (ht.trans hv_t))).trans (le_max_left B 1)
      dsimp [F]; linarith
    have h_neg_y_le : -y (τ v) ≤ Mε * min (1 : ℝ) (q - F v) := by
      rw [mul_min_of_nonneg _ _ hMε_pos.le, mul_one]
      exact le_min ((neg_le_abs _).trans hyτv_abs)
        (h_neg_y_le2.trans (mul_le_mul_of_nonneg_left h_int_τt'_le hMε_pos.le))
    rw [show -c v * y (τ v) = c v * (-y (τ v)) by ring,
      show Mε * (min (1 : ℝ) (q - F v) * c v) = c v * (Mε * min (1 : ℝ) (q - F v)) by ring]
    exact mul_le_mul_of_nonneg_left h_neg_y_le hcv_nonneg

private lemma threeHalves_contraction_pos_contradiction {c τ : ℝ → ℝ} {a t₁ ρ t₀ B : ℝ}
    {y : ℝ → ℝ} (hc_loc : LocallyIntegrableOn c (Ici a) volume)
    (hc_nonneg : ∀ t ≥ a, 0 ≤ c t) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t₁ ρ) (ht₀ : ρ ≤ t₀) (hy : IsLinearDelaySolOn c τ t₀ y)
    (hB : ∀ u ≥ ρ, ∫ s in τ u..u, c s ≤ B) (hB_le : B ≤ 3 / 2)
    {t z Mε δ u₁ : ℝ} (ht : t₀ ≤ t) (htz : t < z) (hyt : y t = 0)
    (htau2 : t₀ ≤ (tauMin τ)^[2] t) (hMε_pos : 0 < Mε)
    (hyz_eq : y z = (max B 1 - 1 / 2) * Mε)
    (hy_win : ∀ v ∈ Icc ((tauMin τ)^[2] t) z, |y v| ≤ Mε)
    (hδ_pos : 0 < δ) (hy_pos_right : ∀ w ∈ Icc z (z + δ), 0 < y w)
    (hu₁_mem : u₁ ∈ Ioc z (z + δ)) (hyu₁ : y z < y u₁) : False := by
  let q : ℝ := max B 1
  have hq_ge : 1 ≤ q := le_max_right B 1
  have hq_le : q ≤ 3 / 2 := max_le hB_le (by norm_num)
  have hyz_pos : 0 < y z := hyz_eq ▸ mul_pos (by linarith) hMε_pos
  have htau0_le := tauMin_t₀_le hτ hρ ht₀
  have ha_t₀ : a ≤ t₀ := hρ.a_lt_rho.le.trans ht₀
  have hy_cont : ContinuousOn y (Ici t₀) :=
    hy.locallyAC.continuousOn.mono (Ici_subset_Ici.mpr htau0_le)
  obtain ⟨t', ht_t', ht'_lt_z, hyt', hy_nonneg_ext⟩ :=
    threeHalves_last_zero hy_cont ht htz hyt hyz_pos hy_pos_right
  have hFz_lt_q := threeHalves_mass_lt_q hc_loc hc_nonneg hτ hρ ht₀ hy hB ht htz ht_t' ht'_lt_z
    hy_nonneg_ext hu₁_mem hyu₁
  have h_ae_ineq := threeHalves_deriv_ae_le hc_loc hc_nonneg hτ hρ ht₀ hy hB ht ht_t' ht'_lt_z
    hyt' htau2 hMε_pos hδ_pos hy_win hy_nonneg_ext hFz_lt_q
  let F : ℝ → ℝ := fun v ↦ ∫ s in t'..v, c s
  have ha_t' : a ≤ t' := ha_t₀.trans (ht.trans ht_t')
  have hc_int_t'z :=
    intervalIntegrable_of_locallyIntegrableOn hc_loc ha_t' (ha_t'.trans ht'_lt_z.le)
  have hF_ac : AbsolutelyContinuousOnInterval F t' z :=
    hc_int_t'z.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hF_ae_deriv : ∀ᵐ v ∂volume.restrict (Ioc t' z), deriv F v = c v := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hc_int_t'z.ae_hasDerivAt_integral] with v hv hv_mem
    rw [uIcc_of_le ht'_lt_z.le] at hv
    exact (hv (Ioc_subset_Icc_self hv_mem) t' (left_mem_Icc.mpr ht'_lt_z.le)).deriv
  have hy_sub_le : y z - y t' ≤ Mε * ∫ v in t'..z, min (1 : ℝ) (q - F v) * c v := by
    have hy_int := hy.locallyAC.intervalIntegrable_deriv (htau0_le.trans (ht.trans ht_t'))
      (htau0_le.trans (ht.trans (ht_t'.trans ht'_lt_z.le)))
    have hrhs_int : IntervalIntegrable (fun v ↦ Mε * (min (1 : ℝ) (q - F v) * c v)) volume t' z :=
      (hc_int_t'z.continuousOn_mul ((continuous_const.min
        (continuous_const.sub continuous_id)).comp_continuousOn hF_ac.continuousOn)).const_mul Mε
    rw [← hy.locallyAC.integral_deriv_eq_sub (htau0_le.trans (ht.trans ht_t'))
      (htau0_le.trans (ht.trans (ht_t'.trans ht'_lt_z.le))),
      ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht'_lt_z.le,
      intervalIntegral.integral_of_le ht'_lt_z.le]
    exact setIntegral_mono_ae_restrict hy_int.1 hrhs_int.1 h_ae_ineq
  have hsubst : ∫ v in t'..z, min (1 : ℝ) (q - F v) * c v =
      ∫ r in (0 : ℝ)..F z, min (1 : ℝ) (q - r) := by
    have hcongr : ∫ v in t'..z, min (1 : ℝ) (q - F v) * c v =
        ∫ v in t'..z, (fun r : ℝ ↦ min (1 : ℝ) (q - r)) (F v) * deriv F v := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht'_lt_z.le]
      filter_upwards [hF_ae_deriv] with v hv using by rw [hv]
    have hFt' : F t' = 0 := intervalIntegral.integral_same
    rw [hcongr, hF_ac.integral_comp_mul_deriv_of_continuous (f := fun r ↦ min (1 : ℝ) (q - r))
      (continuous_const.min (continuous_const.sub continuous_id)), hFt']
  have hlt_final : y z - y t' < (q - 1 / 2) * Mε := by
    calc
      y z - y t' ≤ Mε * ∫ r in (0 : ℝ)..F z, min (1 : ℝ) (q - r) := hsubst ▸ hy_sub_le
      _ < Mε * ∫ r in (0 : ℝ)..q, min (1 : ℝ) (q - r) :=
        mul_lt_mul_of_pos_left (integral_min_one_sub_lt hFz_lt_q) hMε_pos
      _ = (q - 1 / 2) * Mε := by rw [integral_min_one_sub_eq hq_ge, mul_comm]
  rw [hyt', sub_zero] at hlt_final
  linarith

private lemma threeHalves_sInf_window {τ x : ℝ → ℝ} {t₀ t q Mε u₀ : ℝ}
    (hx_cont : ContinuousOn x (Ici t₀)) (ht : t₀ ≤ t) (hxt : x t = 0)
    (hM_bound : ∀ v ∈ Icc ((tauMin τ)^[2] t) t, |x v| ≤ Mε) (hq_half_pos : 0 < q - 1 / 2)
    (hq_half_le : q - 1 / 2 ≤ 1) (hMε_pos : 0 < Mε) (hu₀_t : t ≤ u₀)
    (hu₀_gt : (q - 1 / 2) * Mε < |x u₀|) :
    ∃ z : ℝ, t < z ∧ |x z| = (q - 1 / 2) * Mε ∧
      (∀ v ∈ Icc ((tauMin τ)^[2] t) z, |x v| ≤ Mε) ∧
      ∃ u : ℕ → ℝ, (∀ n, z < u n) ∧ Tendsto u atTop (𝓝 z) ∧
        ∀ n, (q - 1 / 2) * Mε < |x (u n)| := by
  let S : Set ℝ := {u ∈ Ici t | (q - 1 / 2) * Mε < |x u|}
  have hu₀_S : u₀ ∈ S := ⟨hu₀_t, hu₀_gt⟩
  have hbddS : BddBelow S := ⟨t, fun _ hu ↦ hu.1⟩
  let z : ℝ := sInf S
  have htz : t < z := by
    obtain ⟨η, hη_pos, hη_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      ((hx_cont.mono (Ici_subset_Ici.mpr ht)).abs t le_rfl) ((q - 1 / 2) * Mε)
      (mul_pos hq_half_pos hMε_pos)
    have hS_ge : ∀ u ∈ S, t + η ≤ u := fun u hu ↦ by
      by_contra hlt_η
      have hlt := hη_bound hu.1
        (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith)
      dsimp only at hlt
      rw [hxt, abs_zero, Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hlt
      linarith [hu.2]
    linarith [le_csInf ⟨u₀, hu₀_S⟩ hS_ge]
  have hIco_le : ∀ u ∈ Ico t z, |x u| ≤ (q - 1 / 2) * Mε := fun u hu ↦ by
    by_contra hnot_le
    exact hu.2.not_ge (csInf_le hbddS ⟨hu.1, not_le.mp hnot_le⟩)
  have hcl : z ∈ closure (Ico t z) := by rw [closure_Ico htz.ne]; exact ⟨htz.le, le_rfl⟩
  have hne : (𝓝[Ico t z] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hle_z : |x z| ≤ (q - 1 / 2) * Mε := le_of_tendsto
    (((hx_cont.mono (Ici_subset_Ici.mpr ht)).abs z htz.le).mono Ico_subset_Ici_self)
    (eventually_nhdsWithin_of_forall hIco_le)
  choose u huS hu_lt using fun n : ℕ ↦ (csInf_lt_iff hbddS ⟨u₀, hu₀_S⟩).mp
    (lt_add_of_pos_right z (by positivity : 0 < 1 / (n + 1 : ℝ)))
  have hzu : ∀ n, z < u n := fun n ↦ (csInf_le hbddS (huS n)).lt_of_ne fun hEq ↦ by
    have := (huS n).2; rw [← hEq] at this; linarith
  have hu_tend : Tendsto u atTop (𝓝 z) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds
    (by simpa only [one_div, add_zero] using
      (tendsto_const_nhds (x := z)).add tendsto_one_div_add_atTop_nhds_zero_nat)
    (fun n ↦ (hzu n).le) (fun n ↦ (hu_lt n).le)
  have hxz_eq : |x z| = (q - 1 / 2) * Mε := by
    have htend_u : Tendsto (fun n ↦ |x (u n)|) atTop (𝓝 |x z|) :=
      ((hx_cont.mono (Ici_subset_Ici.mpr ht)).abs z htz.le).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨hu_tend, Eventually.of_forall fun n ↦ htz.le.trans (hzu n).le⟩)
    exact le_antisymm hle_z (ge_of_tendsto htend_u (Eventually.of_forall fun n ↦ (huS n).2.le))
  refine ⟨z, htz, hxz_eq, fun v hv ↦ ?_, u, hzu, hu_tend, fun n ↦ (huS n).2⟩
  rcases le_or_gt v t with hvt | htv
  · exact hM_bound v ⟨hv.1, hvt⟩
  · rcases hv.2.lt_or_eq with hvz | rfl
    · exact (hIco_le v ⟨htv.le, hvz⟩).trans (mul_le_of_le_one_left hMε_pos.le hq_half_le)
    · rw [hxz_eq]; exact mul_le_of_le_one_left hMε_pos.le hq_half_le

private lemma threeHalves_sign_step {c τ y : ℝ → ℝ} {a t₁ ρ t₀ B t z Mε : ℝ}
    {u : ℕ → ℝ} (hc_loc : LocallyIntegrableOn c (Ici a) volume)
    (hc_nonneg : ∀ t ≥ a, 0 ≤ c t) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t₁ ρ) (ht₀ : ρ ≤ t₀) (hy : IsLinearDelaySolOn c τ t₀ y)
    (hB : ∀ u ≥ ρ, ∫ s in τ u..u, c s ≤ B) (hB_le : B ≤ 3 / 2)
    (ht : t₀ ≤ t) (htz : t < z) (hyt : y t = 0) (htau2 : t₀ ≤ (tauMin τ)^[2] t)
    (hMε_pos : 0 < Mε) (hyz_eq : y z = (max B 1 - 1 / 2) * Mε)
    (hy_win : ∀ v ∈ Icc ((tauMin τ)^[2] t) z, |y v| ≤ Mε)
    (hzu : ∀ n, z < u n) (hu_tend : Tendsto u atTop (𝓝 z))
    (hu_gt : ∀ n, (max B 1 - 1 / 2) * Mε < |y (u n)|) : False := by
  have hy_cont_z : ContinuousWithinAt y (Ici z) z :=
    (hy.locallyAC.continuousOn.mono
      (Ici_subset_Ici.mpr ((tauMin_t₀_le hτ hρ ht₀).trans (ht.trans htz.le)))) z le_rfl
  obtain ⟨δ, hδ_pos, hδ_pos_on⟩ := Metric.tendsto_nhdsWithin_nhds.mp hy_cont_z (y z)
    (hyz_eq ▸ mul_pos (by linarith [le_max_right B 1]) hMε_pos)
  have hpos_Icc : ∀ w ∈ Icc z (z + δ / 2), 0 < y w := fun w hw ↦ by
    have hlt := hδ_pos_on hw.1
      (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hw.1)]; linarith [hw.2])
    rw [Real.dist_eq, abs_lt] at hlt; linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_tend (δ / 2) (half_pos hδ_pos)
  have huN_mem : u N ∈ Ioc z (z + δ / 2) := ⟨hzu N, by
    have hd := hN N le_rfl
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hzu N).le)] at hd; linarith⟩
  have hyuN_gt : y z < y (u N) := by
    rw [hyz_eq, ← abs_of_pos (hpos_Icc _ (Ioc_subset_Icc_self huN_mem))]
    exact hu_gt N
  exact threeHalves_contraction_pos_contradiction hc_loc hc_nonneg hτ hρ ht₀ hy hB hB_le
    ht htz hyt htau2 hMε_pos hyz_eq hy_win (half_pos hδ_pos) hpos_Icc huN_mem hyuN_gt

private lemma threeHalves_sSup_nonneg {τ x : ℝ → ℝ} {a t₁ ρ t₀ ξ : ℝ}
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t₁ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLocallyACOnIci x (tauMin τ t₀)) (ht₀_ξ : t₀ ≤ ξ)
    (htau2_ξ : t₀ ≤ (tauMin τ)^[2] ξ) :
    0 ≤ sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] ξ) ξ) := by
  have hord := tauMin_le_of_hasDelayThreshold hτ hρ (ht₀.trans ht₀_ξ)
  have hbdd : BddAbove ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] ξ) ξ) :=
    (isCompact_Icc.image_of_continuousOn
      (hx.continuousOn.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr ((tauMin_t₀_le hτ hρ ht₀).trans htau2_ξ)))).abs).bddAbove
  exact (abs_nonneg (x ξ)).trans
    (le_csSup hbdd ⟨ξ, ⟨hord.2.2.2.1.trans hord.2.2.2.2, le_rfl⟩, rfl⟩)

/-- **Measurable $3/2$-stability contraction estimate** (`B`-bound form): if `c ≥ 0` on `[a, ∞)`,
`τ` is admissible with delay threshold `(t₁, ρ)`, `ρ ≤ t₀`, `∫ s in τ u..u, c s ≤ B ≤ 3 / 2` for
all `u ≥ ρ`, and `x` is a solution on `[t₀, ∞)`, then at every zero `t ≥ t₀` with
`t₀ ≤ (tauMin τ)^[2] t`, setting `q := max B 1`, one has
`|x u| ≤ (q - 1 / 2) * sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t)` for all `u ≥ t`. -/
theorem threeHalves_contraction_of_le {c τ : ℝ → ℝ} {a t₁ ρ t₀ B : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hc_nonneg : ∀ t ≥ a, 0 ≤ c t)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t₁ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hB : ∀ u ≥ ρ, ∫ s in τ u..u, c s ≤ B)
    (hB_le : B ≤ 3 / 2) {t : ℝ} (ht : t₀ ≤ t) (hxt : x t = 0) (htau2 : t₀ ≤ (tauMin τ)^[2] t) :
    ∀ u ≥ t, |x u| ≤ (max B 1 - 1 / 2) * sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t) := by
  let q : ℝ := max B 1
  have hq_ge : 1 ≤ q := le_max_right B 1
  have hq_le : q ≤ 3 / 2 := max_le hB_le (by norm_num)
  have hq_half_pos : 0 < q - 1 / 2 := by linarith
  have hq_half_le : q - 1 / 2 ≤ 1 := by linarith
  have htau0_le := tauMin_t₀_le hτ hρ ht₀
  let M : ℝ := sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t)
  have hx_cont : ContinuousOn x (Ici t₀) :=
    hx.locallyAC.continuousOn.mono (Ici_subset_Ici.mpr htau0_le)
  have hbddM : BddAbove ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t) :=
    (isCompact_Icc.image_of_continuousOn
      (hx.locallyAC.continuousOn.mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (htau0_le.trans htau2)))).abs).bddAbove
  have hM_nonneg : 0 ≤ M := threeHalves_sSup_nonneg hτ hρ ht₀ hx.locallyAC ht htau2
  have heps : ∀ ε > 0, ∀ u ≥ t, |x u| ≤ (q - 1 / 2) * max M ε := by
    intro ε hε
    let Mε : ℝ := max M ε
    have hMε_pos : 0 < Mε := lt_of_lt_of_le hε (le_max_right M ε)
    by_contra hnot
    push Not at hnot
    obtain ⟨u₀, hu₀_t, hu₀_gt⟩ := hnot
    obtain ⟨z, htz, hxz_eq, hx_win, u, hzu, hu_tend, hu_gt⟩ :=
      threeHalves_sInf_window (τ := τ) hx_cont ht hxt
        (fun v hv ↦ (le_csSup hbddM ⟨v, hv, rfl⟩).trans (le_max_left M ε))
        hq_half_pos hq_half_le hMε_pos hu₀_t hu₀_gt
    have hxz_ne : x z ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at hxz_eq; linarith [mul_pos hq_half_pos hMε_pos]
    rcases lt_or_gt_of_ne hxz_ne with hxz_neg | hxz_pos
    · exact threeHalves_sign_step hc_loc hc_nonneg hτ hρ ht₀ hx.neg hB hB_le ht htz
        (by simp [hxt]) htau2 hMε_pos (by rw [Pi.neg_apply, ← abs_of_neg hxz_neg, hxz_eq])
        (fun v hv ↦ by simpa only [Pi.neg_apply, abs_neg] using hx_win v hv) hzu hu_tend
        (fun n ↦ by simpa only [Pi.neg_apply, abs_neg] using hu_gt n)
    · exact threeHalves_sign_step hc_loc hc_nonneg hτ hρ ht₀ hx hB hB_le ht htz hxt htau2
        hMε_pos (by rw [← abs_of_pos hxz_pos, hxz_eq]) hx_win hzu hu_tend hu_gt
  intro u hu
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have h1 := (heps δ hδ u hu).trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right hδ.le) (le_add_of_nonneg_left hM_nonneg)) hq_half_pos.le)
  rw [mul_add] at h1
  exact h1.trans (add_le_add_right (mul_le_of_le_one_left hδ.le hq_half_le) _)

/-- **Measurable $3/2$-stability contraction estimate** (guarded `sSup` form): under
`BddAbove ((fun u ↦ ∫ s in τ u..u, c s) '' Ici ρ)` and
`sSup ((fun u ↦ ∫ s in τ u..u, c s) '' Ici ρ) ≤ 3 / 2`, every zero `t ≥ t₀` with
`t₀ ≤ (tauMin τ)^[2] t` satisfies the contraction estimate with
`q = max (sSup ((fun u ↦ ∫ s in τ u..u, c s) '' Ici ρ)) 1`. -/
theorem threeHalves_contraction {c τ : ℝ → ℝ} {a t₁ ρ t₀ : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hc_nonneg : ∀ t ≥ a, 0 ≤ c t)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t₁ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x)
    (hbdd : BddAbove ((fun u ↦ ∫ s in τ u..u, c s) '' Ici ρ))
    (hsSup : sSup ((fun u ↦ ∫ s in τ u..u, c s) '' Ici ρ) ≤ 3 / 2)
    {t : ℝ} (ht : t₀ ≤ t) (hxt : x t = 0) (htau2 : t₀ ≤ (tauMin τ)^[2] t) :
    ∀ u ≥ t, |x u| ≤ (max (sSup ((fun u ↦ ∫ s in τ u..u, c s) '' Ici ρ)) 1 - 1 / 2) *
      sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t) :=
  threeHalves_contraction_of_le hc_loc hc_nonneg hτ hρ ht₀ hx
    (fun _ hu ↦ integral_tau_le_sSup hbdd hu) hsSup ht hxt htau2

/-- **Measurable $3/2$-stability contraction estimate** (`|c|` guarded `sSup` form). -/
theorem threeHalves_contraction_abs {c τ : ℝ → ℝ} {a t₁ ρ t₀ : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hc_nonneg : ∀ t ≥ a, 0 ≤ c t)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t₁ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x)
    (hbdd : BddAbove ((fun u ↦ ∫ s in τ u..u, |c s|) '' Ici ρ))
    (hsSup : sSup ((fun u ↦ ∫ s in τ u..u, |c s|) '' Ici ρ) ≤ 3 / 2)
    {t : ℝ} (ht : t₀ ≤ t) (hxt : x t = 0) (htau2 : t₀ ≤ (tauMin τ)^[2] t) :
    ∀ u ≥ t, |x u| ≤ (max (sSup ((fun u ↦ ∫ s in τ u..u, |c s|) '' Ici ρ)) 1 - 1 / 2) *
      sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t) := by
  have heq := image_integral_tau_abs_eq hc_nonneg hτ hρ
  rw [heq] at hbdd hsSup ⊢
  exact threeHalves_contraction hc_loc hc_nonneg hτ hρ ht₀ hx hbdd hsSup ht hxt htau2

/-- **Boundedness of oscillatory solutions under the $3/2$-bound** (`B`-bound form):
if `c ≥ 0` on `Ici a`, `∫ s in τ u..u, c s ≤ B ≤ 3 / 2` on `Ici ρ`, and `x` is an oscillatory
solution on `[t₀, ∞)` (`ρ ≤ t₀`), then `x` is bounded on `[tauMin τ t₀, ∞)`. -/
theorem threeHalves_bounded_of_le {c τ : ℝ → ℝ} {a t₁ ρ t₀ B : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hc_nonneg : ∀ t ≥ a, 0 ≤ c t)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t₁ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hx_osc : IsOscillatory x)
    (hB : ∀ u ≥ ρ, ∫ s in τ u..u, c s ≤ B) (hB_le : B ≤ 3 / 2) :
    ∃ C : ℝ, ∀ u ≥ tauMin τ t₀, |x u| ≤ C := by
  obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp (tendsto_tauMin_iterate_atTop hτ.tendsto 2) t₀
  obtain ⟨ξ, hξ_ge, hξ_zero⟩ := hx_osc (max t₀ T)
  have ht₀_ξ : t₀ ≤ ξ := (le_max_left t₀ T).trans hξ_ge
  have htau2_ξ : t₀ ≤ (tauMin τ)^[2] ξ := hT ξ ((le_max_right t₀ T).trans hξ_ge)
  have hcontr := threeHalves_contraction_of_le hc_loc hc_nonneg hτ hρ ht₀ hx hB hB_le
    ht₀_ξ hξ_zero htau2_ξ
  have hq_le : max B 1 - 1 / 2 ≤ 1 := by linarith [max_le hB_le (by norm_num : (1 : ℝ) ≤ 3 / 2)]
  have htau0_le := tauMin_t₀_le hτ hρ ht₀
  obtain ⟨v₀, _, hv₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (htau0_le.trans ht₀_ξ))
    (hx.locallyAC.continuousOn.mono Icc_subset_Ici_self).abs
  let C : ℝ := max (|x v₀|) (sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] ξ) ξ))
  refine ⟨C, fun u hu ↦ ?_⟩
  rcases le_or_gt u ξ with huξ | hξu
  · exact (hv₀_max ⟨hu, huξ⟩).trans (le_max_left _ _)
  · exact (hcontr u hξu.le).trans ((mul_le_of_le_one_left
      (threeHalves_sSup_nonneg hτ hρ ht₀ hx.locallyAC ht₀_ξ htau2_ξ) hq_le).trans
      (le_max_right _ _))

/-- **Boundedness of oscillatory solutions under the $3/2$-bound** (guarded `sSup` form). -/
theorem threeHalves_bounded {c τ : ℝ → ℝ} {a t₁ ρ t₀ : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hc_nonneg : ∀ t ≥ a, 0 ≤ c t)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t₁ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hx_osc : IsOscillatory x)
    (hbdd : BddAbove ((fun u ↦ ∫ s in τ u..u, c s) '' Ici ρ))
    (hsSup : sSup ((fun u ↦ ∫ s in τ u..u, c s) '' Ici ρ) ≤ 3 / 2) :
    ∃ C : ℝ, ∀ u ≥ tauMin τ t₀, |x u| ≤ C :=
  threeHalves_bounded_of_le hc_loc hc_nonneg hτ hρ ht₀ hx hx_osc
    (fun _ hu ↦ integral_tau_le_sSup hbdd hu) hsSup

/-- **Decay to zero of oscillatory solutions under the strict $3/2$-bound** (`B`-bound form):
if `c ≥ 0` on `Ici a`, `∫ s in τ u..u, c s ≤ B < 3 / 2` on `Ici ρ`, and `x` is an oscillatory
solution on `[t₀, ∞)` (`ρ ≤ t₀`), then `Tendsto x atTop (𝓝 0)`. -/
theorem threeHalves_tendsto_zero_of_lt {c τ : ℝ → ℝ} {a t₁ ρ t₀ B : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hc_nonneg : ∀ t ≥ a, 0 ≤ c t)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t₁ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hx_osc : IsOscillatory x)
    (hB : ∀ u ≥ ρ, ∫ s in τ u..u, c s ≤ B) (hB_lt : B < 3 / 2) :
    Tendsto x atTop (𝓝 0) := by
  let κ : ℝ := max B 1 - 1 / 2
  have hκ_nonneg : 0 ≤ κ := by dsimp [κ]; linarith [le_max_right B 1]
  have hκ_lt : κ < 1 := by dsimp [κ]; linarith [max_lt hB_lt (by norm_num : (1 : ℝ) < 3 / 2)]
  have htau2_tend := tendsto_atTop_atTop.mp (tendsto_tauMin_iterate_atTop hτ.tendsto 2)
  let P : ℝ → Prop := fun ξ_val ↦ t₀ ≤ ξ_val ∧ x ξ_val = 0 ∧ t₀ ≤ (tauMin τ)^[2] ξ_val
  have hex_next : ∀ T : ℝ, ∃ ξ, P ξ ∧ T < (tauMin τ)^[2] ξ := fun T ↦ by
    obtain ⟨T₂, hT₂⟩ := htau2_tend (max (T + 1) t₀)
    obtain ⟨ξ, hξ_ge, hξ_zero⟩ := hx_osc (max t₀ T₂)
    have hle := hT₂ ξ ((le_max_right t₀ T₂).trans hξ_ge)
    exact ⟨ξ, ⟨(le_max_left t₀ T₂).trans hξ_ge, hξ_zero, (le_max_right (T + 1) t₀).trans hle⟩,
      by linarith [le_max_left (T + 1) t₀]⟩
  choose f₀ hf₀ _ using hex_next t₀
  choose f hfP hflt using fun (p : {r : ℝ // P r}) ↦ hex_next p.1
  let seq : ℕ → {r : ℝ // P r} := Nat.rec ⟨f₀, hf₀⟩ fun _ cur ↦ ⟨f cur, hfP cur⟩
  let ξ : ℕ → ℝ := fun k ↦ (seq k).1
  have hξP : ∀ k, P (ξ k) := fun k ↦ (seq k).2
  have hξstep : ∀ k, ξ k < (tauMin τ)^[2] (ξ (k + 1)) := fun k ↦ hflt (seq k)
  let M₁ : ℝ := sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] (ξ 0)) (ξ 0))
  have hM₁_nonneg : 0 ≤ M₁ :=
    threeHalves_sSup_nonneg hτ hρ ht₀ hx.locallyAC (hξP 0).1 (hξP 0).2.2
  have hdecay : ∀ k : ℕ, ∀ u ≥ ξ k, |x u| ≤ κ ^ (k + 1) * M₁ := fun k ↦ by
    induction k with
    | zero =>
      intro u hu
      simpa [κ, M₁] using threeHalves_contraction_of_le hc_loc hc_nonneg hτ hρ ht₀ hx hB
        hB_lt.le (hξP 0).1 (hξP 0).2.1 (hξP 0).2.2 u hu
    | succ k ih =>
      intro u hu
      have hcontr := threeHalves_contraction_of_le hc_loc hc_nonneg hτ hρ ht₀ hx hB hB_lt.le
        (hξP (k + 1)).1 (hξP (k + 1)).2.1 (hξP (k + 1)).2.2 u hu
      have hord := tauMin_le_of_hasDelayThreshold hτ hρ (ht₀.trans (hξP (k + 1)).1)
      have hsup_le : sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] (ξ (k + 1))) (ξ (k + 1))) ≤
          κ ^ (k + 1) * M₁ :=
        csSup_le ⟨|x (ξ (k + 1))|, ξ (k + 1), ⟨hord.2.2.2.1.trans hord.2.2.2.2, le_rfl⟩, rfl⟩
          fun _ ⟨v, hv, hEq⟩ ↦ hEq ▸ ih v ((hξstep k).le.trans hv.1)
      calc
        |x u| ≤ κ * sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] (ξ (k + 1))) (ξ (k + 1))) :=
          hcontr
        _ ≤ κ * (κ ^ (k + 1) * M₁) := mul_le_mul_of_nonneg_left hsup_le hκ_nonneg
        _ = κ ^ (k + 1 + 1) * M₁ := by rw [pow_succ']; ring
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hpow : Tendsto (fun k : ℕ ↦ κ ^ (k + 1) * M₁) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hκ_nonneg hκ_lt).mul_const κ).mul_const M₁
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hpow ε hε
  refine ⟨ξ K, fun u hu ↦ ?_⟩
  have hK_lt : κ ^ (K + 1) * M₁ < ε := by
    have hd := hK K le_rfl
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (pow_nonneg hκ_nonneg _) hM₁_nonneg)] at hd
  rw [Real.dist_eq, sub_zero]
  dsimp only [Function.comp_def]
  rw [abs_abs]
  exact (hdecay K u hu).trans_lt hK_lt

/-- **Decay to zero of oscillatory solutions under the strict $3/2$-bound** (guarded `sSup`
form). -/
theorem threeHalves_tendsto_zero {c τ : ℝ → ℝ} {a t₁ ρ t₀ : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hc_nonneg : ∀ t ≥ a, 0 ≤ c t)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t₁ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hx_osc : IsOscillatory x)
    (hbdd : BddAbove ((fun u ↦ ∫ s in τ u..u, c s) '' Ici ρ))
    (hsSup : sSup ((fun u ↦ ∫ s in τ u..u, c s) '' Ici ρ) < 3 / 2) :
    Tendsto x atTop (𝓝 0) :=
  threeHalves_tendsto_zero_of_lt hc_loc hc_nonneg hτ hρ ht₀ hx hx_osc
    (fun _ hu ↦ integral_tau_le_sSup hbdd hu) hsSup

/-- **Decay to zero of oscillatory solutions under the strict $3/2$-bound** (`|c|` guarded `sSup`
form). -/
theorem threeHalves_tendsto_zero_abs {c τ : ℝ → ℝ} {a t₁ ρ t₀ : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hc_nonneg : ∀ t ≥ a, 0 ≤ c t)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t₁ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hx_osc : IsOscillatory x)
    (hbdd : BddAbove ((fun u ↦ ∫ s in τ u..u, |c s|) '' Ici ρ))
    (hsSup : sSup ((fun u ↦ ∫ s in τ u..u, |c s|) '' Ici ρ) < 3 / 2) :
    Tendsto x atTop (𝓝 0) := by
  have heq := image_integral_tau_abs_eq hc_nonneg hτ hρ
  rw [heq] at hbdd hsSup
  exact threeHalves_tendsto_zero hc_loc hc_nonneg hτ hρ ht₀ hx hx_osc hbdd hsSup

end ThreeHalves

/-! ### 3. Nonoscillatory Monotonicity and Divergence-to-Zero Criterion -/

section Nonoscillatory

private lemma nonoscillatory_pos_tail {c τ : ℝ → ℝ} {a t₀ : ℝ} {x : ℝ → ℝ}
    (hc_nonneg : ∀ t ≥ a, 0 ≤ c t) (hτ : IsAdmissibleDelay τ a) (ht₀ : a ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hpos : ∀ᶠ t in atTop, 0 < x t) :
    ∃ b, t₀ ≤ b ∧ tauMin τ t₀ ≤ b ∧ AntitoneOn x (Ici b) ∧
      ∃ L ≥ 0, Tendsto x atTop (𝓝 L) ∧ ∀ t ≥ b, L ≤ x t := by
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hpos
  obtain ⟨T_bdd, hT_bdd⟩ := bddBelow_image_Ici_of_tendsto hτ.tendsto
  obtain ⟨T₂, hT₂⟩ := tendsto_atTop_atTop.mp (tendsto_tauMin_atTop hτ.tendsto) T₁
  let b : ℝ := max (max t₀ (tauMin τ t₀)) (max T₁ (max T_bdd T₂))
  have ht₀_b : t₀ ≤ b := (le_max_left _ _).trans (le_max_left _ _)
  have htau₀_b : tauMin τ t₀ ≤ b := (le_max_right _ _).trans (le_max_left _ _)
  have hT₁_b : T₁ ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hTbdd_b : T_bdd ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hT₂_b : T₂ ≤ b := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hanti : AntitoneOn x (Ici b) := fun u hu v hv huv ↦ by
    have hbu : b ≤ u := hu
    have hsub := hx.integral_eq_sub (ht₀_b.trans hbu) (ht₀_b.trans (hbu.trans huv))
      (htau₀_b.trans hbu) (htau₀_b.trans (hbu.trans huv))
    have hnonneg : 0 ≤ ∫ s in u..v, c s * x (τ s) :=
      intervalIntegral.integral_nonneg huv fun s hs ↦
        mul_nonneg (hc_nonneg s ((ht₀.trans ht₀_b).trans (hbu.trans hs.1)))
          (hT₁ (τ s) ((hT₂ s (hT₂_b.trans (hbu.trans hs.1))).trans
            (tauMin_le_apply (hT_bdd s (hTbdd_b.trans (hbu.trans hs.1))) le_rfl))).le
    linarith
  let L : ℝ := sInf (x '' Ici b)
  have hbdd_L : BddBelow (x '' Ici b) :=
    ⟨0, fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ (hT₁ t (hT₁_b.trans ht)).le⟩
  have hL_nonneg : 0 ≤ L := le_csInf ⟨x b, b, le_rfl, rfl⟩
    fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ (hT₁ t (hT₁_b.trans ht)).le
  have hL_tend : Tendsto x atTop (𝓝 L) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨_, ⟨T, hT_mem, rfl⟩, hT_lt⟩ :=
      (csInf_lt_iff hbdd_L ⟨x b, b, le_rfl, rfl⟩).mp (lt_add_of_pos_right L hε)
    refine ⟨T, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hbdd_L ⟨t, hT_mem.trans ht, rfl⟩))]
    linarith [hanti hT_mem (hT_mem.trans ht) ht]
  exact ⟨b, ht₀_b, htau₀_b, hanti, L, hL_nonneg, hL_tend,
    fun t ht ↦ csInf_le hbdd_L ⟨t, ht, rfl⟩⟩

/-- An eventually positive solution of `x'(t) + c(t) x(τ(t)) = 0` with `c ≥ 0` on `Ici a` and
`a ≤ t₀` is eventually antitone and converges to a nonnegative finite limit. -/
theorem antitoneOn_tendsto_of_eventually_pos {c τ : ℝ → ℝ} {a t₀ : ℝ} {x : ℝ → ℝ}
    (hc_nonneg : ∀ t ≥ a, 0 ≤ c t) (hτ : IsAdmissibleDelay τ a) (ht₀ : a ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hpos : ∀ᶠ t in atTop, 0 < x t) :
    ∃ b, AntitoneOn x (Ici b) ∧ ∃ L ≥ 0, Tendsto x atTop (𝓝 L) := by
  obtain ⟨b, _, _, hanti, L, hL_nonneg, hL_tend, _⟩ :=
    nonoscillatory_pos_tail hc_nonneg hτ ht₀ hx hpos
  exact ⟨b, hanti, L, hL_nonneg, hL_tend⟩

/-- An eventually negative solution of `x'(t) + c(t) x(τ(t)) = 0` with `c ≥ 0` on `Ici a` and
`a ≤ t₀` is eventually monotone and converges to a nonpositive finite limit. -/
theorem monotoneOn_tendsto_of_eventually_neg {c τ : ℝ → ℝ} {a t₀ : ℝ} {x : ℝ → ℝ}
    (hc_nonneg : ∀ t ≥ a, 0 ≤ c t) (hτ : IsAdmissibleDelay τ a) (ht₀ : a ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hneg : ∀ᶠ t in atTop, x t < 0) :
    ∃ b, MonotoneOn x (Ici b) ∧ ∃ L ≤ 0, Tendsto x atTop (𝓝 L) := by
  obtain ⟨b, hanti, L, hL_nonneg, hL_tend⟩ := antitoneOn_tendsto_of_eventually_pos hc_nonneg hτ ht₀
    hx.neg (hneg.mono fun _ ht ↦ neg_pos.mpr ht)
  refine ⟨b, fun u hu v hv huv ↦ ?_, -L, neg_nonpos.mpr hL_nonneg,
    (hL_tend.neg).congr fun t ↦ by simp⟩
  have h := hanti hu hv huv
  dsimp only [Pi.neg_apply] at h
  linarith

/-- **Eventual monotonicity and convergence of nonoscillatory solutions**: every nonoscillatory
solution of `x'(t) + c(t) x(τ(t)) = 0` with `c ≥ 0` on `Ici a` and `a ≤ t₀` is eventually antitone
or eventually monotone and converges to a finite limit in `ℝ`. -/
theorem eventually_monotone_tendsto_of_not_isOscillatory {c τ : ℝ → ℝ} {a t₀ : ℝ} {x : ℝ → ℝ}
    (hc_nonneg : ∀ t ≥ a, 0 ≤ c t) (hτ : IsAdmissibleDelay τ a) (ht₀ : a ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hx_nosc : ¬ IsOscillatory x) :
    ((∃ b, AntitoneOn x (Ici b)) ∨ (∃ b, MonotoneOn x (Ici b))) ∧
      ∃ L : ℝ, Tendsto x atTop (𝓝 L) := by
  rcases (not_isOscillatory_iff_eventually_pos_or_neg hx.locallyAC.continuousOn).mp hx_nosc with
    hpos | hneg
  · obtain ⟨b, hanti, L, _, htend⟩ :=
      antitoneOn_tendsto_of_eventually_pos hc_nonneg hτ ht₀ hx hpos
    exact ⟨Or.inl ⟨b, hanti⟩, L, htend⟩
  · obtain ⟨b, hmono, L, _, htend⟩ :=
      monotoneOn_tendsto_of_eventually_neg hc_nonneg hτ ht₀ hx hneg
    exact ⟨Or.inr ⟨b, hmono⟩, L, htend⟩

private lemma tendsto_zero_of_eventually_pos {c τ : ℝ → ℝ} {a t₀ : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hc_nonneg : ∀ t ≥ a, 0 ≤ c t)
    (hτ : IsAdmissibleDelay τ a) (ht₀ : a ≤ t₀) (hx : IsLinearDelaySolOn c τ t₀ x)
    (hpos : ∀ᶠ t in atTop, 0 < x t) (hdiv : Tendsto (fun t ↦ ∫ s in a..t, c s) atTop atTop) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨b, ht₀_b, htau₀_b, _, L, hL_nonneg, hL_tend, hL_le⟩ :=
    nonoscillatory_pos_tail hc_nonneg hτ ht₀ hx hpos
  rcases hL_nonneg.eq_or_lt with hL0 | hL_pos
  · simpa [← hL0] using hL_tend
  · exfalso
    obtain ⟨T_bdd, hT_bdd⟩ := bddBelow_image_Ici_of_tendsto hτ.tendsto
    obtain ⟨T₂, hT₂⟩ := tendsto_atTop_atTop.mp (tendsto_tauMin_atTop hτ.tendsto) b
    let c₀ : ℝ := max b (max T_bdd T₂)
    have hb_c₀ : b ≤ c₀ := le_max_left _ _
    have hTbdd_c₀ : T_bdd ≤ c₀ := (le_max_left _ _).trans (le_max_right _ _)
    have hT₂_c₀ : T₂ ≤ c₀ := (le_max_right _ _).trans (le_max_right _ _)
    have ha_c₀ : a ≤ c₀ := (ht₀.trans ht₀_b).trans hb_c₀
    obtain ⟨t, ht_ge, ht_div⟩ := ((tendsto_atTop.mp (tendsto_integral_Ici_shift hc_loc ha_c₀ hdiv)
      ((x c₀ - L + 1) / L)).and (eventually_ge_atTop c₀)).exists
    have hsub := hx.integral_eq_sub (ht₀_b.trans hb_c₀) ((ht₀_b.trans hb_c₀).trans ht_div)
      (htau₀_b.trans hb_c₀) ((htau₀_b.trans hb_c₀).trans ht_div)
    have hle_int : L * ∫ s in c₀..t, c s ≤ ∫ s in c₀..t, c s * x (τ s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht_div
        ((intervalIntegrable_of_locallyIntegrableOn hc_loc ha_c₀ (ha_c₀.trans ht_div)).const_mul L)
        (hx.intervalIntegrable_mul_comp (ht₀_b.trans hb_c₀) ((ht₀_b.trans hb_c₀).trans ht_div)
          (htau₀_b.trans hb_c₀) ((htau₀_b.trans hb_c₀).trans ht_div)) fun s hs ↦ ?_
      have hτs_ge : b ≤ τ s :=
        (hT₂ s (hT₂_c₀.trans hs.1)).trans (tauMin_le_apply (hT_bdd s (hTbdd_c₀.trans hs.1)) le_rfl)
      calc
        L * c s = c s * L := mul_comm _ _
        _ ≤ c s * x (τ s) :=
          mul_le_mul_of_nonneg_left (hL_le (τ s) hτs_ge) (hc_nonneg s (ha_c₀.trans hs.1))
    have h_prod : x c₀ - L + 1 ≤ L * ∫ s in c₀..t, c s := by
      have := (div_le_iff₀ hL_pos).mp ht_ge; linarith
    linarith [hL_le t (hb_c₀.trans ht_div)]

/-- **Divergence-to-zero criterion for nonoscillatory solutions**: if `x` is nonoscillatory and
`∫ s in a..t, c s → +∞` as `t → +∞`, then `Tendsto x atTop (𝓝 0)`. -/
theorem tendsto_zero_of_not_isOscillatory {c τ : ℝ → ℝ} {a t₀ : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hc_nonneg : ∀ t ≥ a, 0 ≤ c t)
    (hτ : IsAdmissibleDelay τ a) (ht₀ : a ≤ t₀) (hx : IsLinearDelaySolOn c τ t₀ x)
    (hx_nosc : ¬ IsOscillatory x) (hdiv : Tendsto (fun t ↦ ∫ s in a..t, c s) atTop atTop) :
    Tendsto x atTop (𝓝 0) := by
  rcases (not_isOscillatory_iff_eventually_pos_or_neg hx.locallyAC.continuousOn).mp hx_nosc with
    hpos | hneg
  · exact tendsto_zero_of_eventually_pos hc_loc hc_nonneg hτ ht₀ hx hpos hdiv
  · simpa using (tendsto_zero_of_eventually_pos hc_loc hc_nonneg hτ ht₀ hx.neg
      (hneg.mono fun _ ht ↦ neg_pos.mpr ht) hdiv).neg

/-- **Combined $3/2$-stability theorem for all solutions** (`B`-bound form): if `c ≥ 0` on `Ici a`,
`∫ s in τ u..u, c s ≤ B < 3 / 2` on `Ici ρ`, and `∫ s in a..t, c s → +∞`, then every solution `x`
on `[t₀, ∞)` (`ρ ≤ t₀`) satisfies `Tendsto x atTop (𝓝 0)`. -/
theorem tendsto_zero_of_threeHalves_lt {c τ : ℝ → ℝ} {a t₁ ρ t₀ B : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hc_nonneg : ∀ t ≥ a, 0 ≤ c t)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t₁ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hB : ∀ u ≥ ρ, ∫ s in τ u..u, c s ≤ B)
    (hB_lt : B < 3 / 2) (hdiv : Tendsto (fun t ↦ ∫ s in a..t, c s) atTop atTop) :
    Tendsto x atTop (𝓝 0) := by
  by_cases hosc : IsOscillatory x
  · exact threeHalves_tendsto_zero_of_lt hc_loc hc_nonneg hτ hρ ht₀ hx hosc hB hB_lt
  · exact tendsto_zero_of_not_isOscillatory hc_loc hc_nonneg hτ (hρ.a_lt_rho.le.trans ht₀)
      hx hosc hdiv

/-- **Combined $3/2$-stability theorem for all solutions** (guarded `sSup` form). -/
theorem tendsto_zero_of_sSup_threeHalves_lt {c τ : ℝ → ℝ} {a t₁ ρ t₀ : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hc_nonneg : ∀ t ≥ a, 0 ≤ c t)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t₁ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x)
    (hbdd : BddAbove ((fun u ↦ ∫ s in τ u..u, c s) '' Ici ρ))
    (hsSup : sSup ((fun u ↦ ∫ s in τ u..u, c s) '' Ici ρ) < 3 / 2)
    (hdiv : Tendsto (fun t ↦ ∫ s in a..t, c s) atTop atTop) :
    Tendsto x atTop (𝓝 0) :=
  tendsto_zero_of_threeHalves_lt hc_loc hc_nonneg hτ hρ ht₀ hx
    (fun _ hu ↦ integral_tau_le_sSup hbdd hu) hsSup hdiv

/-- **Combined $3/2$-stability theorem for all solutions** (`|c|` guarded `sSup` form). -/
theorem tendsto_zero_of_sSup_abs_threeHalves_lt {c τ : ℝ → ℝ} {a t₁ ρ t₀ : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hc_nonneg : ∀ t ≥ a, 0 ≤ c t)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t₁ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x)
    (hbdd : BddAbove ((fun u ↦ ∫ s in τ u..u, |c s|) '' Ici ρ))
    (hsSup : sSup ((fun u ↦ ∫ s in τ u..u, |c s|) '' Ici ρ) < 3 / 2)
    (hdiv : Tendsto (fun t ↦ ∫ s in a..t, c s) atTop atTop) :
    Tendsto x atTop (𝓝 0) := by
  rw [image_integral_tau_abs_eq hc_nonneg hτ hρ] at hbdd hsSup
  exact tendsto_zero_of_sSup_threeHalves_lt hc_loc hc_nonneg hτ hρ ht₀ hx hbdd hsSup hdiv

end Nonoscillatory

/-! ### 4. Active and Sharpness Witnesses -/

section Witnesses

/-- Delay threshold `(t₁, ρ) = (3 / 2, 3)` above `0` for the constant-lag delay `t ↦ t - 1`. -/
theorem hasDelayThreshold_sub_one : HasDelayThreshold (fun t ↦ t - 1) 0 (3 / 2) 3 := by
  rw [hasDelayThreshold_zero_iff]; simp only [tauMin_sub_const]
  refine ⟨by norm_num, by norm_num, ⟨3, by norm_num⟩, ?_⟩
  have hset : {t : ℝ | 0 < t ∧ 3 / 2 < t - 1} = Ioi (5 / 2) := by
    ext t; simp only [mem_ofPred_eq, mem_Ioi]
    exact ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩
  rw [hset, csInf_Ioi]; norm_num

/-- **Active convergence witness**: every solution of `x'(t) + x(t - 1) = 0` on `[1, ∞)` converges
to `0` as `t → +∞`. -/
theorem isLinearDelaySolOn_sub_one_tendsto_zero (x : ℝ → ℝ)
    (hx : IsLinearDelaySolOn 1 (fun t ↦ t - 1) 1 x) :
    Tendsto x atTop (𝓝 0) := by
  have hbdd : BddBelow ((fun t : ℝ ↦ t - 1) '' Ici 1) :=
    ⟨0, fun _ ⟨v, hv, hEq⟩ ↦ by dsimp only at hEq; linarith [mem_Ici.mp hv]⟩
  have hdiv : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, (1 : ℝ → ℝ) s) atTop atTop := by
    simp only [Pi.one_apply, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    exact tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun _ h ↦ h⟩
  have hc_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ (1 : ℝ → ℝ) t := fun _ _ ↦ zero_le_one
  have hB : ∀ u ≥ (3 : ℝ), ∫ s in (u - 1)..u, (1 : ℝ → ℝ) s ≤ 1 := fun u _ ↦ by
    simp [intervalIntegral.integral_const]
  exact tendsto_zero_of_threeHalves_lt (continuousOn_const.locallyIntegrableOn measurableSet_Ici)
    hc_nonneg (isAdmissibleDelay_sub_const (by norm_num) 0) hasDelayThreshold_sub_one le_rfl
    (hx.mono_t₀ (by norm_num) hbdd) hB (by norm_num) hdiv

/-- **Sharpness witness for integral divergence**: `x(t) = exp (exp (-t) - 1)` solves
`x'(t) + exp (-t) x(t) = 0` on `[0, ∞)`. -/
theorem isLinearDelaySolOn_exp_exp_neg :
    IsLinearDelaySolOn (fun t ↦ Real.exp (-t)) id 0 (fun t ↦ Real.exp (Real.exp (-t) - 1)) := by
  have hs : ContDiff ℝ 1 (fun t ↦ Real.exp (Real.exp (-t) - 1)) :=
    Real.contDiff_exp.comp ((Real.contDiff_exp.comp contDiff_neg).sub contDiff_const)
  refine ⟨isLocallyACOnIci_of_contDiffOn hs.contDiffOn, ae_of_all _ fun t ↦ ?_⟩
  simpa [mul_comm] using ((hasDerivAt_neg t).exp.sub_const (1 : ℝ)).exp

/-- The sharpness witness `x(t) = exp (exp (-t) - 1)` is nonoscillatory. -/
theorem not_isOscillatory_exp_exp_neg :
    ¬ IsOscillatory (fun t ↦ Real.exp (Real.exp (-t) - 1)) := fun h ↦ by
  obtain ⟨t, _, ht⟩ := h 0; exact (Real.exp_pos _).ne' ht

/-- The coefficient `c(t) = exp (-t)` has convergent integral `∫_0^t exp (-s) ds → 1`. -/
theorem tendsto_integral_exp_neg :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-s)) atTop (𝓝 1) := by
  have heq : ∀ t : ℝ, ∫ s in (0 : ℝ)..t, Real.exp (-s) = 1 - Real.exp (-t) := fun t ↦ by
    have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun u ↦ -Real.exp (-u)) (Real.exp (-s)) s :=
      fun s _ ↦ by simpa using (hasDerivAt_neg s).exp.fun_neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 t), neg_zero, Real.exp_zero]
    ring
  simp_rw [heq]
  simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)

/-- The nonoscillatory sharpness witness converges to `exp (-1) ≠ 0`. -/
theorem tendsto_exp_exp_neg_ne_zero :
    Tendsto (fun t ↦ Real.exp (Real.exp (-t) - 1)) atTop (𝓝 (Real.exp (-1))) ∧
      Real.exp (-1) ≠ 0 :=
  ⟨(Real.continuous_exp.tendsto (-1)).comp
    (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).sub_const (1 : ℝ)),
    (Real.exp_pos _).ne'⟩

/-- Myshkis's `5`-periodic extremal solution on `ℝ`, extended by half-period antiperiodicity
`f (t + 5 / 2) = -f t` from `[0, 5 / 2)`. -/
noncomputable def myshkisThreeHalvesSol (t : ℝ) : ℝ :=
  let n : ℤ := ⌊t / (5 / 2)⌋
  let u : ℝ := t - (5 / 2) * n
  (-1 : ℝ) ^ n * if u ≤ 3 / 2 then 1 - u else -1 / 2 - (u - 3 / 2) + (u - 3 / 2) ^ 2 / 2

/-- Definitional unfolding of `ODE.myshkisThreeHalvesSol`. -/
theorem myshkisThreeHalvesSol_def :
    myshkisThreeHalvesSol = fun t ↦
      let n : ℤ := ⌊t / (5 / 2)⌋
      let u : ℝ := t - (5 / 2) * n
      (-1 : ℝ) ^ n * if u ≤ 3 / 2 then 1 - u else -1 / 2 - (u - 3 / 2) + (u - 3 / 2) ^ 2 / 2 :=
  rfl

/-- Pointwise evaluation of `ODE.myshkisThreeHalvesSol`. -/
@[simp, grind =]
theorem myshkisThreeHalvesSol_apply (t : ℝ) :
    myshkisThreeHalvesSol t =
      (-1 : ℝ) ^ ⌊t / (5 / 2)⌋ *
        if t - (5 / 2) * ⌊t / (5 / 2)⌋ ≤ 3 / 2 then 1 - (t - (5 / 2) * ⌊t / (5 / 2)⌋)
        else -1 / 2 - (t - (5 / 2) * ⌊t / (5 / 2)⌋ - 3 / 2) +
          (t - (5 / 2) * ⌊t / (5 / 2)⌋ - 3 / 2) ^ 2 / 2 :=
  rfl

/-- Myshkis's `5 / 2`-increment-periodic extremal delay on `ℝ`. -/
noncomputable def myshkisThreeHalvesDelay (t : ℝ) : ℝ :=
  let n : ℤ := ⌊t / (5 / 2)⌋
  let u : ℝ := t - (5 / 2) * n
  (5 / 2) * n + if u < 3 / 2 then 0 else u - 3 / 2

/-- Definitional unfolding of `ODE.myshkisThreeHalvesDelay`. -/
theorem myshkisThreeHalvesDelay_def :
    myshkisThreeHalvesDelay = fun t ↦
      let n : ℤ := ⌊t / (5 / 2)⌋
      let u : ℝ := t - (5 / 2) * n
      (5 / 2) * n + if u < 3 / 2 then 0 else u - 3 / 2 :=
  rfl

/-- Pointwise evaluation of `ODE.myshkisThreeHalvesDelay`. -/
@[simp, grind =]
theorem myshkisThreeHalvesDelay_apply (t : ℝ) :
    myshkisThreeHalvesDelay t =
      (5 / 2) * ⌊t / (5 / 2)⌋ +
        if t - (5 / 2) * ⌊t / (5 / 2)⌋ < 3 / 2 then 0
        else t - (5 / 2) * ⌊t / (5 / 2)⌋ - 3 / 2 :=
  rfl

private lemma myshkis_floor_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 5 / 2) :
    ⌊t / (5 / 2)⌋ = 0 :=
  Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩

/-- Explicit linear formula for `myshkisThreeHalvesSol` on `[0, 3 / 2]`. -/
theorem myshkisThreeHalvesSol_of_mem_left {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (3 / 2)) :
    myshkisThreeHalvesSol t = 1 - t := by
  rw [myshkisThreeHalvesSol_apply, myshkis_floor_zero ht.1 (by linarith [ht.2])]
  simp [ht.2]

/-- Explicit quadratic formula for `myshkisThreeHalvesSol` on `[3 / 2, 5 / 2]`. -/
theorem myshkisThreeHalvesSol_of_mem_right {t : ℝ} (ht : t ∈ Icc (3 / 2 : ℝ) (5 / 2)) :
    myshkisThreeHalvesSol t = -1 / 2 - (t - 3 / 2) + (t - 3 / 2) ^ 2 / 2 := by
  rcases ht.2.lt_or_eq with hlt | rfl
  · rw [myshkisThreeHalvesSol_apply, myshkis_floor_zero (by linarith [ht.1]) hlt]
    rcases ht.1.eq_or_lt with rfl | hgt
    · norm_num
    · have hnot : ¬ t ≤ 3 / 2 := not_le.mpr hgt
      simp [hnot]
  · rw [myshkisThreeHalvesSol_apply, show ⌊(5 / 2 : ℝ) / (5 / 2)⌋ = 1 by norm_num]; norm_num

private lemma myshkisThreeHalvesSol_add_mul (t : ℝ) (n : ℤ) :
    myshkisThreeHalvesSol (t + (5 / 2) * n) = (-1 : ℝ) ^ n * myshkisThreeHalvesSol t := by
  have hfl : ⌊(t + (5 / 2) * n) / (5 / 2)⌋ = ⌊t / (5 / 2)⌋ + n := by
    rw [show (t + (5 / 2) * n) / (5 / 2) = t / (5 / 2) + n by ring, Int.floor_add_intCast]
  have hu : t + (5 / 2) * n - (5 / 2) * ((⌊t / (5 / 2)⌋ + n : ℤ) : ℝ) =
      t - (5 / 2) * ⌊t / (5 / 2)⌋ := by push_cast; ring
  simp only [myshkisThreeHalvesSol_apply, hfl, hu]
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring

/-- Half-period antiperiodicity `f (t + 5 / 2) = -f t` of `ODE.myshkisThreeHalvesSol`. -/
theorem myshkisThreeHalvesSol_add_five_halves (t : ℝ) :
    myshkisThreeHalvesSol (t + 5 / 2) = -myshkisThreeHalvesSol t := by
  have h := myshkisThreeHalvesSol_add_mul t 1
  push_cast at h
  linarith [show t + 5 / 2 = t + 5 / 2 * 1 by ring]

/-- Full `5`-periodicity `f (t + 5) = f t` of `ODE.myshkisThreeHalvesSol`. -/
theorem myshkisThreeHalvesSol_add_five (t : ℝ) :
    myshkisThreeHalvesSol (t + 5) = myshkisThreeHalvesSol t := by
  rw [show t + 5 = (t + 5 / 2) + 5 / 2 by ring,
    myshkisThreeHalvesSol_add_five_halves, myshkisThreeHalvesSol_add_five_halves, neg_neg]

/-- Global uniform bound `|myshkisThreeHalvesSol t| ≤ 1` for all `t : ℝ`. -/
theorem myshkisThreeHalvesSol_abs_le_one (t : ℝ) : |myshkisThreeHalvesSol t| ≤ 1 := by
  let n : ℤ := ⌊t / (5 / 2)⌋
  let u : ℝ := t - (5 / 2) * n
  have hu0 : 0 ≤ u := by dsimp [u, n]; linarith [Int.floor_le (t / (5 / 2))]
  have hu1 : u < 5 / 2 := by dsimp [u, n]; linarith [Int.lt_floor_add_one (t / (5 / 2))]
  rw [show t = u + (5 / 2) * n by dsimp [u]; ring, myshkisThreeHalvesSol_add_mul, abs_mul,
    abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rcases le_or_gt u (3 / 2) with hu_le | hu_gt
  · rw [myshkisThreeHalvesSol_of_mem_left ⟨hu0, hu_le⟩, abs_le]; constructor <;> linarith
  · rw [myshkisThreeHalvesSol_of_mem_right ⟨hu_gt.le, hu1.le⟩, abs_le]
    have hsq : 0 ≤ (1 - (u - 3 / 2)) ^ 2 := sq_nonneg _
    have hsq' : (u - 3 / 2) ^ 2 ≤ 1 := by nlinarith
    constructor <;> nlinarith

/-- Continuity of `ODE.myshkisThreeHalvesSol` on `ℝ`. -/
theorem continuous_myshkisThreeHalvesSol : Continuous myshkisThreeHalvesSol := by
  have h0_cont : ContinuousOn myshkisThreeHalvesSol (Icc 0 (5 / 2)) := by
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (3 / 2 : ℝ) ≤ 5 / 2)]
    exact ((continuous_const.sub continuous_id).continuousOn.congr
      fun _ ht ↦ myshkisThreeHalvesSol_of_mem_left ht).union_of_isClosed
      ((by fun_prop : Continuous fun t : ℝ ↦
        -1 / 2 - (t - 3 / 2) + (t - 3 / 2) ^ 2 / 2).continuousOn.congr
        fun _ ht ↦ myshkisThreeHalvesSol_of_mem_right ht) isClosed_Icc isClosed_Icc
  have hn_cont : ∀ n : ℤ,
      ContinuousOn myshkisThreeHalvesSol (Icc ((5 / 2) * n) ((5 / 2) * (n + 1 : ℤ))) := fun n ↦ by
    have hshift : ContinuousOn (fun t : ℝ ↦ (-1 : ℝ) ^ n * myshkisThreeHalvesSol (t - (5 / 2) * n))
        (Icc ((5 / 2) * n) ((5 / 2) * (n + 1 : ℤ))) :=
      continuousOn_const.mul (h0_cont.comp (continuous_sub_right ((5 / 2 : ℝ) * n)).continuousOn
        fun t (ht : t ∈ Icc ((5 / 2) * (n : ℝ)) ((5 / 2) * ((n + 1 : ℤ) : ℝ))) ↦ by
          push_cast at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    refine hshift.congr fun t _ ↦ ?_
    have h1 := myshkisThreeHalvesSol_add_mul (t - (5 / 2) * n) n
    rw [sub_add_cancel] at h1
    exact h1
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  let n : ℤ := ⌊t / (5 / 2)⌋
  have hfl_le : (5 / 2 : ℝ) * n ≤ t := by dsimp [n]; linarith [Int.floor_le (t / (5 / 2))]
  have hfl_lt : t < (5 / 2 : ℝ) * ((n + 1 : ℤ) : ℝ) := by
    dsimp [n]; push_cast; linarith [Int.lt_floor_add_one (t / (5 / 2))]
  have hlt_left : (5 / 2 : ℝ) * ((n - 1 : ℤ) : ℝ) < t := by push_cast; linarith
  have h1 : ContinuousOn myshkisThreeHalvesSol
      (Icc ((5 / 2) * ((n - 1 : ℤ) : ℝ)) ((5 / 2) * n)) := by
    simpa [sub_add_cancel] using hn_cont (n - 1)
  have hunion : Icc ((5 / 2 : ℝ) * ((n - 1 : ℤ) : ℝ)) ((5 / 2) * (n : ℝ)) ∪
      Icc ((5 / 2) * (n : ℝ)) ((5 / 2) * ((n + 1 : ℤ) : ℝ)) =
      Icc ((5 / 2) * ((n - 1 : ℤ) : ℝ)) ((5 / 2) * ((n + 1 : ℤ) : ℝ)) :=
    Icc_union_Icc_eq_Icc (by push_cast; linarith) (by push_cast; linarith)
  have hbig : ContinuousOn myshkisThreeHalvesSol
      (Icc ((5 / 2) * ((n - 1 : ℤ) : ℝ)) ((5 / 2) * ((n + 1 : ℤ) : ℝ))) := by
    rw [← hunion]; exact h1.union_of_isClosed (hn_cont n) isClosed_Icc isClosed_Icc
  exact hbig.continuousAt (Icc_mem_nhds hlt_left hfl_lt)

private lemma myshkis_countable_bad :
    ({t : ℝ | ∃ n : ℤ, t = (5 / 2) * n ∨ t = (5 / 2) * n + 3 / 2}).Countable := by
  refine ((countable_range fun n : ℤ ↦ (5 / 2 : ℝ) * n).union
    (countable_range fun n : ℤ ↦ (5 / 2 : ℝ) * n + 3 / 2)).mono ?_
  rintro t ⟨n, rfl | rfl⟩ <;> [exact Or.inl ⟨n, rfl⟩; exact Or.inr ⟨n, rfl⟩]

private lemma measurable_myshkisThreeHalvesDelay : Measurable myshkisThreeHalvesDelay := by
  have hfl : Measurable fun t : ℝ ↦ (⌊t / (5 / 2)⌋ : ℝ) :=
    measurable_from_top.comp (Int.measurable_floor.comp (measurable_id.div_const _))
  have hu : Measurable fun t : ℝ ↦ t - (5 / 2) * (⌊t / (5 / 2)⌋ : ℝ) :=
    measurable_id.sub (measurable_const.mul hfl)
  have hite : Measurable fun t : ℝ ↦
      if t - (5 / 2) * (⌊t / (5 / 2)⌋ : ℝ) < 3 / 2 then (0 : ℝ)
      else t - (5 / 2) * (⌊t / (5 / 2)⌋ : ℝ) - 3 / 2 :=
    Measurable.ite (measurableSet_lt hu measurable_const) measurable_const (hu.sub_const _)
  have hsum : Measurable fun t : ℝ ↦ (5 / 2 : ℝ) * (⌊t / (5 / 2)⌋ : ℝ) +
      if t - (5 / 2) * (⌊t / (5 / 2)⌋ : ℝ) < 3 / 2 then (0 : ℝ)
      else t - (5 / 2) * (⌊t / (5 / 2)⌋ : ℝ) - 3 / 2 := (measurable_const.mul hfl).add hite
  simpa only [myshkisThreeHalvesDelay_def] using hsum

private lemma myshkisThreeHalvesSol_hasDerivAt {t : ℝ}
    (hts : t ∉ {t : ℝ | ∃ n : ℤ, t = (5 / 2) * n ∨ t = (5 / 2) * n + 3 / 2}) :
    HasDerivAt myshkisThreeHalvesSol
      (-myshkisThreeHalvesSol (myshkisThreeHalvesDelay t)) t := by
  let n : ℤ := ⌊t / (5 / 2)⌋
  let w : ℝ := t - (5 / 2) * n
  have hw0 : 0 ≤ w := by dsimp [w, n]; linarith [Int.floor_le (t / (5 / 2))]
  have hw1 : w < 5 / 2 := by dsimp [w, n]; linarith [Int.lt_floor_add_one (t / (5 / 2))]
  have hw_ne0 : w ≠ 0 := fun h ↦ hts ⟨n, Or.inl (by dsimp [w] at h; linarith)⟩
  have hw_ne32 : w ≠ 3 / 2 := fun h ↦ hts ⟨n, Or.inr (by dsimp [w] at h; linarith)⟩
  have hw0_pos : 0 < w := lt_of_le_of_ne hw0 hw_ne0.symm
  have hτ_shift : myshkisThreeHalvesDelay t = myshkisThreeHalvesDelay w + (5 / 2) * n := by
    have hfl : ⌊t / (5 / 2)⌋ = n := rfl
    have hflw : ⌊w / (5 / 2)⌋ = 0 := myshkis_floor_zero hw0 hw1
    simp only [myshkisThreeHalvesDelay_apply, hfl, hflw, Int.cast_zero, mul_zero, sub_zero,
      zero_add]
    dsimp [w]; ring
  rw [hτ_shift, myshkisThreeHalvesSol_add_mul]
  rcases lt_or_gt_of_ne hw_ne32 with hw_lt | hw_gt
  · have hτw : myshkisThreeHalvesDelay w = 0 := by
      rw [myshkisThreeHalvesDelay_apply, myshkis_floor_zero hw0 hw1]; simp [hw_lt]
    have hval0 : myshkisThreeHalvesSol 0 = 1 := by
      simpa using myshkisThreeHalvesSol_of_mem_left ⟨le_rfl, by norm_num⟩
    have hd_model : HasDerivAt (fun s ↦ (-1 : ℝ) ^ n * (1 - (s - (5 / 2) * (n : ℝ))))
        (-((-1 : ℝ) ^ n * 1)) t := by
      have h1 : HasDerivAt (fun s ↦ 1 - (s - (5 / 2) * (n : ℝ))) (-1) t := by
        simpa using ((hasDerivAt_id' t).sub_const ((5 / 2 : ℝ) * n)).const_sub (1 : ℝ)
      convert h1.const_mul ((-1 : ℝ) ^ n) using 1; ring
    have ha_t : (5 / 2 : ℝ) * n < t := by dsimp [w] at hw0_pos; linarith
    have hb_t : t < (5 / 2 : ℝ) * n + 3 / 2 := by dsimp [w] at hw_lt; linarith
    have hev : (fun s ↦ (-1 : ℝ) ^ n * (1 - (s - (5 / 2) * (n : ℝ)))) =ᶠ[𝓝 t]
        myshkisThreeHalvesSol := by
      filter_upwards [Ioo_mem_nhds ha_t hb_t] with s hs
      conv_rhs => rw [show s = (s - (5 / 2) * n) + (5 / 2) * n by ring]
      rw [myshkisThreeHalvesSol_add_mul,
        myshkisThreeHalvesSol_of_mem_left ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    rw [hτw, hval0]
    exact hd_model.congr_of_eventuallyEq hev.symm
  · have hτw : myshkisThreeHalvesDelay w = w - 3 / 2 := by
      rw [myshkisThreeHalvesDelay_apply, myshkis_floor_zero hw0 hw1]
      have hnot : ¬ (w < 3 / 2) := not_lt.mpr hw_gt.le
      simp [hnot]
    have hval_τ : myshkisThreeHalvesSol (w - 3 / 2) = 1 - (w - 3 / 2) :=
      myshkisThreeHalvesSol_of_mem_left ⟨by linarith, by linarith⟩
    have hd_model : HasDerivAt
        (fun s ↦ (-1 : ℝ) ^ n *
          (-1 / 2 - (s - (5 / 2) * (n : ℝ) - 3 / 2) +
            (s - (5 / 2) * (n : ℝ) - 3 / 2) * (s - (5 / 2) * (n : ℝ) - 3 / 2) / 2))
        (-((-1 : ℝ) ^ n * (1 - (w - 3 / 2)))) t := by
      have hlin : HasDerivAt (fun s ↦ s - (5 / 2) * (n : ℝ) - 3 / 2) 1 t := by
        simpa using ((hasDerivAt_id' t).sub_const ((5 / 2 : ℝ) * n)).sub_const (3 / 2 : ℝ)
      convert ((hlin.fun_neg.const_add (-1 / 2 : ℝ)).add ((hlin.mul hlin).div_const 2)).const_mul
        ((-1 : ℝ) ^ n) using 1
      dsimp [w]; ring
    have ha_t : (5 / 2 : ℝ) * n + 3 / 2 < t := by dsimp [w] at hw_gt; linarith
    have hb_t : t < (5 / 2 : ℝ) * n + 5 / 2 := by dsimp [w] at hw1; linarith
    have hev : (fun s ↦ (-1 : ℝ) ^ n *
          (-1 / 2 - (s - (5 / 2) * (n : ℝ) - 3 / 2) +
            (s - (5 / 2) * (n : ℝ) - 3 / 2) * (s - (5 / 2) * (n : ℝ) - 3 / 2) / 2)) =ᶠ[𝓝 t]
        myshkisThreeHalvesSol := by
      filter_upwards [Ioo_mem_nhds ha_t hb_t] with s hs
      conv_rhs => rw [show s = (s - (5 / 2) * n) + (5 / 2) * n by ring]
      rw [myshkisThreeHalvesSol_add_mul,
        myshkisThreeHalvesSol_of_mem_right ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      ring
    rw [hτw, hval_τ]
    exact hd_model.congr_of_eventuallyEq hev.symm

/-- `myshkisThreeHalvesSol` is locally absolutely continuous on every half-line `[b, ∞)`. -/
theorem isLocallyACOnIci_myshkisThreeHalvesSol (b : ℝ) :
    IsLocallyACOnIci myshkisThreeHalvesSol b := by
  intro u v _ huv
  let g : ℝ → ℝ := fun t ↦ -myshkisThreeHalvesSol (myshkisThreeHalvesDelay t)
  have hg_meas : Measurable g :=
    (continuous_myshkisThreeHalvesSol.measurable.comp measurable_myshkisThreeHalvesDelay).neg
  have hg_int : IntervalIntegrable g volume u v :=
    intervalIntegrable_iff.mpr <| IntegrableOn.mono_set
      (IntegrableOn.of_bound isCompact_uIcc.measure_lt_top hg_meas.aestronglyMeasurable 1
        (Eventually.of_forall fun t ↦ by
          simpa only [g, Real.norm_eq_abs, abs_neg] using myshkisThreeHalvesSol_abs_le_one _))
      uIoc_subset_uIcc
  exact ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    continuous_myshkisThreeHalvesSol.continuousOn myshkis_countable_bad
    (fun t ⟨_, hts⟩ ↦ myshkisThreeHalvesSol_hasDerivAt hts) hg_int

/-- `ODE.myshkisThreeHalvesSol` is oscillatory, having zeros `1 + (5 / 2) * n` for all `n : ℤ`. -/
theorem isOscillatory_myshkisThreeHalvesSol : IsOscillatory myshkisThreeHalvesSol := fun T ↦ by
  obtain ⟨n, hn⟩ := exists_nat_gt ((T - 1) / (5 / 2))
  refine ⟨1 + (5 / 2 : ℝ) * (n : ℤ), by
    have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 5 / 2)).mp hn; push_cast; linarith, ?_⟩
  rw [myshkisThreeHalvesSol_add_mul, myshkisThreeHalvesSol_of_mem_left ⟨by norm_num, by norm_num⟩]
  norm_num

/-- `ODE.myshkisThreeHalvesSol` does not tend to `0` at `+∞` since `f (5 * n) = 1`. -/
theorem not_tendsto_zero_myshkisThreeHalvesSol :
    ¬ Tendsto myshkisThreeHalvesSol atTop (𝓝 0) := by
  intro htend
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (T / 5)
  have hval : myshkisThreeHalvesSol (5 * (n : ℝ)) = 1 := by
    rw [show 5 * (n : ℝ) = (0 : ℝ) + (5 / 2) * ((2 * (n : ℤ) : ℤ) : ℝ) by push_cast; ring,
      myshkisThreeHalvesSol_add_mul, myshkisThreeHalvesSol_of_mem_left ⟨le_rfl, by norm_num⟩,
      zpow_mul]; norm_num
  have hd := hT (5 * (n : ℝ)) (by
    have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 5)).mp hn; linarith)
  rw [hval, Real.dist_eq, sub_zero, abs_one] at hd; norm_num at hd

/-- `5 / 2`-increment-periodicity `τ (t + 5 / 2) = τ t + 5 / 2` of
`ODE.myshkisThreeHalvesDelay`. -/
theorem myshkisThreeHalvesDelay_add_five_halves (t : ℝ) :
    myshkisThreeHalvesDelay (t + 5 / 2) = myshkisThreeHalvesDelay t + 5 / 2 := by
  have hfl : ⌊(t + 5 / 2) / (5 / 2)⌋ = ⌊t / (5 / 2)⌋ + 1 := by
    rw [show (t + 5 / 2) / (5 / 2) = t / (5 / 2) + 1 by ring, Int.floor_add_one]
  have hu : t + 5 / 2 - (5 / 2) * ((⌊t / (5 / 2)⌋ + 1 : ℤ) : ℝ) =
      t - (5 / 2) * ⌊t / (5 / 2)⌋ := by push_cast; ring
  simp only [myshkisThreeHalvesDelay_apply, hfl, hu]; push_cast; ring

private lemma myshkisThreeHalvesDelay_bounds (t : ℝ) :
    t - 3 / 2 ≤ myshkisThreeHalvesDelay t ∧ myshkisThreeHalvesDelay t ≤ t := by
  let n : ℤ := ⌊t / (5 / 2)⌋
  let u : ℝ := t - (5 / 2) * n
  have hu0 : 0 ≤ u := by dsimp [u, n]; linarith [Int.floor_le (t / (5 / 2))]
  have hu1 : u < 5 / 2 := by dsimp [u, n]; linarith [Int.lt_floor_add_one (t / (5 / 2))]
  rw [myshkisThreeHalvesDelay_apply]
  change (t - 3 / 2 ≤ (5 / 2) * n + (if u < 3 / 2 then 0 else u - 3 / 2) ∧
    (5 / 2) * n + (if u < 3 / 2 then 0 else u - 3 / 2) ≤ t)
  split_ifs <;> dsimp [u] at * <;> constructor <;> linarith

/-- Monotonicity of `ODE.myshkisThreeHalvesDelay` on `ℝ`. -/
theorem monotone_myshkisThreeHalvesDelay : Monotone myshkisThreeHalvesDelay := by
  intro s t hst
  let ns : ℤ := ⌊s / (5 / 2)⌋; let nt : ℤ := ⌊t / (5 / 2)⌋
  let us : ℝ := s - (5 / 2) * ns; let ut : ℝ := t - (5 / 2) * nt
  have hus1 : us < 5 / 2 := by dsimp [us, ns]; linarith [Int.lt_floor_add_one (s / (5 / 2))]
  have hut0 : 0 ≤ ut := by dsimp [ut, nt]; linarith [Int.floor_le (t / (5 / 2))]
  have hns_le : ns ≤ nt := Int.floor_mono (div_le_div_of_nonneg_right hst (by norm_num))
  rw [myshkisThreeHalvesDelay_apply, myshkisThreeHalvesDelay_apply]
  change (5 / 2) * ns + (if us < 3 / 2 then 0 else us - 3 / 2) ≤
    (5 / 2) * nt + (if ut < 3 / 2 then 0 else ut - 3 / 2)
  rcases hns_le.eq_or_lt with hEq | hlt_n
  · have hus_ut : us ≤ ut := by dsimp [us, ut]; rw [hEq]; linarith
    rw [hEq]; split_ifs <;> linarith
  · have hstep : (ns : ℝ) + 1 ≤ nt := by exact_mod_cast Int.add_one_le_of_lt hlt_n
    have hleft : (if us < 3 / 2 then 0 else us - 3 / 2) ≤ 1 := by split_ifs <;> linarith
    have hright : 0 ≤ (if ut < 3 / 2 then 0 else ut - 3 / 2) := by split_ifs <;> linarith
    linarith

/-- Minimal delayed argument `tauMin` of `ODE.myshkisThreeHalvesDelay` equals itself. -/
theorem tauMin_myshkisThreeHalvesDelay (t : ℝ) :
    tauMin myshkisThreeHalvesDelay t = myshkisThreeHalvesDelay t :=
  le_antisymm (tauMin_le_apply ⟨_, fun _ ⟨_, hv, hEq⟩ ↦
      hEq ▸ monotone_myshkisThreeHalvesDelay hv⟩ le_rfl)
    (le_tauMin fun _ hv ↦ monotone_myshkisThreeHalvesDelay hv)

/-- `ODE.myshkisThreeHalvesDelay` is an admissible delay on `[0, ∞)`. -/
theorem isAdmissibleDelay_myshkisThreeHalvesDelay :
    IsAdmissibleDelay myshkisThreeHalvesDelay 0 :=
  isAdmissibleDelay_of_measurable measurable_myshkisThreeHalvesDelay
    (fun t _ ↦ (myshkisThreeHalvesDelay_bounds t).2)
    (tendsto_atTop_atTop.mpr fun M ↦ ⟨M + 3 / 2, fun t ht ↦ by
      linarith [(myshkisThreeHalvesDelay_bounds t).1]⟩)

/-- Delay threshold `(t₁, ρ) = (2, 3)` above `0` for `ODE.myshkisThreeHalvesDelay`. -/
theorem hasDelayThreshold_myshkisThreeHalvesDelay :
    HasDelayThreshold myshkisThreeHalvesDelay 0 2 3 := by
  rw [hasDelayThreshold_zero_iff]
  have h2 : tauMin myshkisThreeHalvesDelay 2 = 1 / 2 := by
    rw [tauMin_myshkisThreeHalvesDelay, myshkisThreeHalvesDelay_apply,
      myshkis_floor_zero (by norm_num) (by norm_num)]; norm_num
  have hset : {t : ℝ | 0 < t ∧ 2 < tauMin myshkisThreeHalvesDelay t} = Ici (5 / 2) := by
    ext t; simp only [mem_ofPred_eq, tauMin_myshkisThreeHalvesDelay, mem_Ici]
    constructor
    · rintro ⟨ht0, hlt⟩; by_contra hnot
      rw [myshkisThreeHalvesDelay_apply, myshkis_floor_zero ht0.le (not_le.mp hnot)] at hlt
      split_ifs at hlt <;> linarith
    · intro ht
      have h52 : myshkisThreeHalvesDelay (5 / 2) = 5 / 2 := by
        rw [myshkisThreeHalvesDelay_apply, show ⌊(5 / 2 : ℝ) / (5 / 2)⌋ = 1 by norm_num]; norm_num
      exact ⟨by linarith, by linarith [monotone_myshkisThreeHalvesDelay ht]⟩
  refine ⟨by norm_num, by linarith, ⟨5 / 2, by rw [hset]; exact le_rfl⟩, ?_⟩
  rw [hset, csInf_Ici]; norm_num

/-- `ODE.myshkisThreeHalvesSol` is a solution of `x'(t) + x(τ(t)) = 0` on every `[t₀, ∞)`. -/
theorem isLinearDelaySolOn_myshkisThreeHalvesSol (t₀ : ℝ) :
    IsLinearDelaySolOn 1 myshkisThreeHalvesDelay t₀ myshkisThreeHalvesSol := by
  refine ⟨isLocallyACOnIci_myshkisThreeHalvesSol _, ?_⟩
  have h_ex_null : volume {t : ℝ | ∃ n : ℤ, t = (5 / 2) * n ∨ t = (5 / 2) * n + 3 / 2} = 0 :=
    Set.Countable.measure_zero myshkis_countable_bad volume
  filter_upwards [ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr h_ex_null)] with t hts
  simpa only [Pi.one_apply, neg_mul, one_mul] using myshkisThreeHalvesSol_hasDerivAt hts

/-- Integral bound `∫ s in τ t..t, 1 ≤ 3 / 2` for `ODE.myshkisThreeHalvesDelay`. -/
theorem integral_myshkisThreeHalvesDelay_le (t : ℝ) :
    ∫ s in myshkisThreeHalvesDelay t..t, (1 : ℝ → ℝ) s ≤ 3 / 2 := by
  simp only [Pi.one_apply, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  linarith [(myshkisThreeHalvesDelay_bounds t).1]

/-- Exact `sSup` value `3 / 2` on every ray `Ici T` for `ODE.myshkisThreeHalvesDelay`. -/
theorem sSup_integral_myshkisThreeHalvesDelay (T : ℝ) :
    BddAbove ((fun t ↦ ∫ s in myshkisThreeHalvesDelay t..t, (1 : ℝ → ℝ) s) '' Ici T) ∧
      sSup ((fun t ↦ ∫ s in myshkisThreeHalvesDelay t..t, (1 : ℝ → ℝ) s) '' Ici T) = 3 / 2 := by
  have hbdd : BddAbove ((fun t ↦ ∫ s in myshkisThreeHalvesDelay t..t, (1 : ℝ → ℝ) s) '' Ici T) :=
    ⟨3 / 2, fun _ ⟨t, _, hEq⟩ ↦ hEq ▸ integral_myshkisThreeHalvesDelay_le t⟩
  refine ⟨hbdd, le_antisymm (csSup_le ⟨_, ⟨T, le_rfl, rfl⟩⟩ fun _ ⟨t, _, hEq⟩ ↦
      hEq ▸ integral_myshkisThreeHalvesDelay_le t) ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((T - 2) / (5 / 2))
  let t : ℝ := (5 / 2 : ℝ) * (n : ℤ) + 2
  have ht_ge : T ≤ t := by
    have hlt := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 5 / 2)).mp hn
    dsimp [t]; push_cast; linarith
  have hfl : ⌊t / (5 / 2)⌋ = (n : ℤ) := Int.floor_eq_iff.mpr
    ⟨by dsimp [t]; push_cast; linarith, by dsimp [t]; push_cast; linarith⟩
  have hτt : myshkisThreeHalvesDelay t = t - 3 / 2 := by
    rw [myshkisThreeHalvesDelay_apply, hfl]; split_ifs with hlt
    · exfalso; dsimp [t] at hlt; linarith
    · dsimp [t]; ring
  have hint : ∫ s in myshkisThreeHalvesDelay t..t, (1 : ℝ → ℝ) s = 3 / 2 := by
    simp only [Pi.one_apply, intervalIntegral.integral_const, smul_eq_mul, mul_one, hτt]; ring
  exact hint ▸ le_csSup hbdd ⟨t, ht_ge, rfl⟩

end Witnesses

end ODE
