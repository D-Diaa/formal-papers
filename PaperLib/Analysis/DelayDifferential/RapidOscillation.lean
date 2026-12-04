/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.DelayDifferential.Basic

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Generalized $\ell$-Rapid Oscillation and the Constant-$2$ Criterion

Generalized $\ell$-rapid oscillation with respect to $|c|$ and the constant-$2$ stability criterion
for first-order linear delay differential equations $x'(t) + c(t) x(\tau(t)) = 0$ on half-lines
$[a, \infty)$ with locally integrable sign-changing coefficient $c$ and admissible delay $\tau$.
Also provides shared zero-bracket and iterated-contraction helpers reused for sharper stability
criteria.

## Main declarations

* Shared zero-bracket and contraction helpers: `ODE.exists_zero_bracket_of_abs_gt`,
  `ODE.bounded_of_zero_contraction`, `ODE.tendsto_zero_of_zero_contraction`.
* Rapid oscillation predicates: `ODE.HasOscillationSpeedThreshold`,
  `ODE.hasOscillationSpeedThreshold_def`, `ODE.hasOscillationSpeedThreshold_iff`,
  `ODE.HasOscillationSpeedThreshold.nonneg`, `ODE.HasOscillationSpeedThreshold.isOscillatory`,
  `ODE.HasOscillationSpeedThreshold.integral_le`,
  `ODE.HasOscillationSpeedThreshold.mono_threshold`, `ODE.HasOscillationSpeedThreshold.mono_ell`,
  `ODE.HasOscillationSpeedThreshold.neg`, `ODE.hasOscillationSpeedThreshold_neg_iff`,
  `ODE.HasOscillationSpeedThreshold.smul`, `ODE.IsRapidlyOscillating`,
  `ODE.isRapidlyOscillating_def`, `ODE.isRapidlyOscillating_iff`,
  `ODE.isRapidlyOscillating_iff_exists_threshold`, `ODE.IsRapidlyOscillating.nonneg`,
  `ODE.IsRapidlyOscillating.isOscillatory`,
  `ODE.HasOscillationSpeedThreshold.isRapidlyOscillating`,
  `ODE.IsRapidlyOscillating.mono_basepoint`, `ODE.IsRapidlyOscillating.mono_ell`,
  `ODE.IsRapidlyOscillating.neg`, `ODE.isRapidlyOscillating_neg_iff`,
  `ODE.IsRapidlyOscillating.smul`.
* Nonpositive-coefficient rapid oscillation: `ODE.hasOscillationSpeedThreshold_of_nonpos`,
  `ODE.isRapidlyOscillating_of_nonpos`, `ODE.isRapidlyOscillating_sSup_of_nonpos`.
* Constant-$2$ stability criterion: `ODE.rapid_oscillation_contraction`,
  `ODE.bounded_of_isRapidlyOscillating`, `ODE.tendsto_zero_of_isRapidlyOscillating`.
* Active, boundary, and negative witnesses: `ODE.rapidSawtoothDecaySol`,
  `ODE.rapidSawtoothDecaySol_def`, `ODE.rapidSawtoothDecaySol_apply`,
  `ODE.rapidSawtoothDecayCoeff`, `ODE.rapidSawtoothDecayCoeff_def`,
  `ODE.rapidSawtoothDecayCoeff_apply`, `ODE.rapidSawtoothDecayDelay`,
  `ODE.rapidSawtoothDecayDelay_def`, `ODE.rapidSawtoothDecayDelay_apply`,
  `ODE.abs_rapidSawtoothDecayCoeff`, `ODE.locallyIntegrableOn_rapidSawtoothDecayCoeff`,
  `ODE.isAdmissibleDelay_rapidSawtoothDecayDelay`, `ODE.isLocallyACOnIci_rapidSawtoothDecaySol`,
  `ODE.isLinearDelaySolOn_rapidSawtoothDecaySol`, `ODE.isRapidlyOscillating_rapidSawtoothDecaySol`,
  `ODE.tendsto_rapidSawtoothDecaySol_atTop`, `ODE.rapidSawtoothPeriodicSol`,
  `ODE.rapidSawtoothPeriodicSol_def`, `ODE.rapidSawtoothPeriodicSol_apply`,
  `ODE.rapidSawtoothPeriodicCoeff`, `ODE.rapidSawtoothPeriodicCoeff_def`,
  `ODE.rapidSawtoothPeriodicCoeff_apply`, `ODE.rapidSawtoothPeriodicDelay`,
  `ODE.rapidSawtoothPeriodicDelay_def`, `ODE.rapidSawtoothPeriodicDelay_apply`,
  `ODE.abs_rapidSawtoothPeriodicCoeff`, `ODE.locallyIntegrableOn_rapidSawtoothPeriodicCoeff`,
  `ODE.isAdmissibleDelay_rapidSawtoothPeriodicDelay`,
  `ODE.isLocallyACOnIci_rapidSawtoothPeriodicSol`,
  `ODE.isLinearDelaySolOn_rapidSawtoothPeriodicSol`,
  `ODE.isRapidlyOscillating_rapidSawtoothPeriodicSol`,
  `ODE.not_tendsto_rapidSawtoothPeriodicSol_atTop`, `ODE.not_isRapidlyOscillating_sin`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### 1. Shared Zero-Bracket and Iterated-Contraction Helpers -/

section Helpers

private lemma sSup_eq_zero_of_continuousOn {x : ℝ → ℝ} {a : ℝ} {S : Set ℝ}
    (hx : ContinuousOn x (Ici a)) (hS_ne : S.Nonempty) (hS_bdd : BddAbove S)
    (hS_sub : S ⊆ Ici a) (hS_zero : ∀ v ∈ S, x v = 0) (ha_le : a ≤ sSup S) :
    x (sSup S) = 0 := by
  by_contra hne
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hx (sSup S) ha_le) |x (sSup S)| (abs_pos.mpr hne)
  obtain ⟨v, hvS, hv_gt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp (sub_lt_self (sSup S) hδ_pos)
  have hdist : dist v (sSup S) < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_csSup hS_bdd hvS))]
    linarith
  have hnear := hδ (hS_sub hvS) hdist
  rw [Real.dist_eq, hS_zero v hvS, zero_sub, abs_neg] at hnear
  exact lt_irrefl _ hnear

private lemma sInf_eq_zero_of_continuousOn {x : ℝ → ℝ} {a : ℝ} {S : Set ℝ}
    (hx : ContinuousOn x (Ici a)) (hS_ne : S.Nonempty) (hS_bdd : BddBelow S)
    (hS_sub : S ⊆ Ici a) (hS_zero : ∀ v ∈ S, x v = 0) (ha_le : a ≤ sInf S) :
    x (sInf S) = 0 := by
  by_contra hne
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hx (sInf S) ha_le) |x (sInf S)| (abs_pos.mpr hne)
  obtain ⟨v, hvS, hv_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (lt_add_of_pos_right (sInf S) hδ_pos)
  have hdist : dist v (sInf S) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd hvS))]
    linarith
  have hnear := hδ (hS_sub hvS) hdist
  rw [Real.dist_eq, hS_zero v hvS, zero_sub, abs_neg] at hnear
  exact lt_irrefl _ hnear

private lemma intervalIntegrable_abs_of_Icc {c : ℝ → ℝ} {a u v : ℝ}
    (hc : LocallyIntegrableOn c (Ici a) volume) (hau : a ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun t ↦ |c t|) volume u v :=
  ((intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
    (hc.integrableOn_compact_subset (fun _ ht ↦ hau.trans ht.1) isCompact_Icc)).abs

/-- Given an oscillatory function `x` continuous on `[t, ∞)` with `x t = 0` and exceeding `M > 0`
in absolute value at some point `u ≥ t`, there exist zeros `t' < z < y` with `t ≤ t'` such that
`|x z| = M`, `|x| ≤ M` on `[t, z]`, `x` is nonvanishing on `(t', y)`, and `M < |x u|` at some
`u ∈ (z, y)`. -/
theorem exists_zero_bracket_of_abs_gt {x : ℝ → ℝ} {t M : ℝ}
    (hx_cont : ContinuousOn x (Ici t)) (hx_osc : IsOscillatory x)
    (hM : 0 < M) (hxt : x t = 0) (hu : ∃ u ≥ t, M < |x u|) :
    ∃ t' z y : ℝ,
      t ≤ t' ∧ t' < z ∧ z < y ∧ |x z| = M ∧ x t' = 0 ∧ x y = 0 ∧
      (∀ v ∈ Icc t z, |x v| ≤ M) ∧ (∀ v ∈ Ioo t' y, x v ≠ 0) ∧
      (∃ u ∈ Ioo z y, M < |x u|) := by
  let S : Set ℝ := {v : ℝ | t ≤ v ∧ M < |x v|}
  have hS_ne : S.Nonempty := hu
  have hS_bdd : BddBelow S := ⟨t, fun _ hv ↦ hv.1⟩
  let z : ℝ := sInf S
  have htz : t ≤ z := le_csInf hS_ne fun _ hv ↦ hv.1
  have hIco_le : ∀ v ∈ Ico t z, |x v| ≤ M := fun v hv ↦ by
    by_contra hlt
    exact (not_le_of_gt hv.2) (csInf_le hS_bdd ⟨hv.1, not_le.mp hlt⟩)
  have hxz_le : |x z| ≤ M := by
    rcases htz.eq_or_lt with hEq | hlt
    · rw [← hEq, hxt, abs_zero]
      exact hM.le
    · have hmem_cl : z ∈ closure (Ico t z) := by
        rw [closure_Ico hlt.ne]
        exact ⟨hlt.le, le_rfl⟩
      have hne_nb : (𝓝[Ico t z] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
      have hlim : Tendsto (fun v ↦ |x v|) (𝓝[Ico t z] z) (𝓝 |x z|) :=
        (hx_cont.abs z htz).mono_left (nhdsWithin_mono z fun _ hv ↦ hv.1)
      exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall hIco_le)
  have hM_le_xz : M ≤ |x z| := by
    by_contra hlt
    have hlt' : |x z| < M := not_le.mp hlt
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hx_cont.abs z htz) (M - |x z|) (sub_pos.mpr hlt')
    obtain ⟨v, hvS, hv_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (lt_add_of_pos_right z hδ_pos)
    have hdist : dist v z < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd hvS))]
      linarith
    have hnear := hδ hvS.1 hdist
    rw [Real.dist_eq] at hnear
    exact (not_lt_of_ge (by linarith [(abs_lt.mp hnear).2] : |x v| < M).le) hvS.2
  have hxz_eq : |x z| = M := le_antisymm hxz_le hM_le_xz
  have hxz_ne : x z ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hxz_eq; linarith
  have hIcc_le : ∀ v ∈ Icc t z, |x v| ≤ M := fun v hv ↦
    hv.2.lt_or_eq.elim (fun hlt ↦ hIco_le v ⟨hv.1, hlt⟩) (fun hEq ↦ hEq ▸ hxz_eq.le)
  let T₀ : Set ℝ := {v : ℝ | t ≤ v ∧ v ≤ z ∧ x v = 0}
  have hT₀_ne : T₀.Nonempty := ⟨t, le_rfl, htz, hxt⟩
  have hT₀_bdd : BddAbove T₀ := ⟨z, fun _ hv ↦ hv.2.1⟩
  let t' : ℝ := sSup T₀
  have htt' : t ≤ t' := le_csSup hT₀_bdd ⟨le_rfl, htz, hxt⟩
  have ht'z : t' ≤ z := csSup_le hT₀_ne fun _ hv ↦ hv.2.1
  have hxt' : x t' = 0 :=
    sSup_eq_zero_of_continuousOn hx_cont hT₀_ne hT₀_bdd (fun _ hv ↦ hv.1) (fun _ hv ↦ hv.2.2) htt'
  have ht'_lt_z : t' < z := lt_of_le_of_ne ht'z fun hEq ↦ hxz_ne (hEq ▸ hxt')
  let Y₀ : Set ℝ := {v : ℝ | z ≤ v ∧ x v = 0}
  have hY₀_ne : Y₀.Nonempty := hx_osc z
  have hY₀_bdd : BddBelow Y₀ := ⟨z, fun _ hv ↦ hv.1⟩
  let y : ℝ := sInf Y₀
  have hzy : z ≤ y := le_csInf hY₀_ne fun _ hv ↦ hv.1
  have hxy : x y = 0 :=
    sInf_eq_zero_of_continuousOn hx_cont hY₀_ne hY₀_bdd (fun _ hv ↦ htz.trans hv.1)
      (fun _ hv ↦ hv.2) (htz.trans hzy)
  have hz_lt_y : z < y := lt_of_le_of_ne hzy fun hEq ↦ hxz_ne (hEq.symm ▸ hxy)
  have hnozero : ∀ v ∈ Ioo t' y, x v ≠ 0 := by
    intro v hv hxv
    rcases lt_trichotomy v z with hvz | rfl | hzv
    · exact (not_le_of_gt hv.1) (le_csSup hT₀_bdd ⟨htt'.trans hv.1.le, hvz.le, hxv⟩)
    · exact hxz_ne hxv
    · exact (not_le_of_gt hv.2) (csInf_le hY₀_bdd ⟨hzv.le, hxv⟩)
  obtain ⟨u, huS, huy⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hz_lt_y
  have hzu : z < u := lt_of_le_of_ne (csInf_le hS_bdd huS) fun hEq ↦ by
    have hlt := huS.2
    rw [← hEq, hxz_eq] at hlt
    exact lt_irrefl _ hlt
  exact ⟨t', z, y, htt', ht'_lt_z, hz_lt_y, hxz_eq, hxt', hxy, hIcc_le, hnozero,
    ⟨u, ⟨hzu, huy⟩, huS.2⟩⟩

private lemma tauMin_two_bounds {τ : ℝ → ℝ} {a t_ρ ρ t₀ t : ℝ}
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t_ρ ρ)
    (ht₀ : ρ ≤ t₀) (ht : t₀ ≤ t) :
    a ≤ t₀ ∧ tauMin τ t₀ ≤ t₀ ∧ BddBelow (τ '' Ici t) ∧ tauMin τ t ≤ t ∧
      BddBelow (τ '' Ici (tauMin τ t)) ∧ (tauMin τ)^[2] t ≤ tauMin τ t ∧
      tauMin τ t₀ ≤ tauMin τ t := by
  have hat₀ : a ≤ t₀ := hρ.a_lt_rho.le.trans ht₀
  have hbdd_t₀ : BddBelow (τ '' Ici t₀) := bddBelow_image_Ici_mono ht₀ hρ.bddBelow_rho
  have htau₀_le : tauMin τ t₀ ≤ t₀ := tauMin_le_self hbdd_t₀ (hτ.le_self hat₀)
  have hbdd_t : BddBelow (τ '' Ici t) := bddBelow_image_Ici_mono ht hbdd_t₀
  have htau_le : tauMin τ t ≤ t := tauMin_le_self hbdd_t (hτ.le_self (hat₀.trans ht))
  have htau₀_le_tau : tauMin τ t₀ ≤ tauMin τ t := tauMin_mono ht hbdd_t₀
  have ht_ρ_lt : t_ρ < tauMin τ t :=
    hρ.lt_tauMin_rho.trans_le ((tauMin_mono ht₀ hρ.bddBelow_rho).trans htau₀_le_tau)
  have hbdd_tau : BddBelow (τ '' Ici (tauMin τ t)) :=
    bddBelow_image_Ici_mono ht_ρ_lt.le hρ.2.1
  have htau2_le : (tauMin τ)^[2] t ≤ tauMin τ t := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact tauMin_le_self hbdd_tau (hτ.le_self (hρ.1.trans ht_ρ_lt.le))
  exact ⟨hat₀, htau₀_le, hbdd_t, htau_le, hbdd_tau, htau2_le, htau₀_le_tau⟩

/-- **Boundedness from a delayed zero-contraction estimate**: if `x` is continuous on
`[tauMin τ t₀, ∞)`, oscillatory, and satisfies `|x u| ≤ d * sup_{[tauMin^[2] t, t]} |x|` (`d ≤ 1`)
for all `u ≥ t` at sufficiently large zeros `t` with `t₀ ≤ (tauMin τ)^[2] t`, then `x` is bounded
on `[tauMin τ t₀, ∞)`. -/
theorem bounded_of_zero_contraction {τ : ℝ → ℝ} {a t_ρ ρ t₀ d T₀ : ℝ} {x : ℝ → ℝ}
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀)
    (hx_cont : ContinuousOn x (Ici (tauMin τ t₀))) (hx_osc : IsOscillatory x)
    (hd1 : d ≤ 1)
    (hcontract : ∀ t ≥ max t₀ T₀, t₀ ≤ (tauMin τ)^[2] t → x t = 0 →
      ∀ u ≥ t, |x u| ≤ d * sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t)) :
    ∃ C : ℝ, ∀ u ≥ tauMin τ t₀, |x u| ≤ C := by
  obtain ⟨T₁, hT₁⟩ := tendsto_atTop_atTop.mp (tendsto_tauMin_iterate_atTop hτ.tendsto 2) t₀
  obtain ⟨t, ht_ge, hxt⟩ := hx_osc (max (max t₀ T₀) T₁)
  have ht_max : max t₀ T₀ ≤ t := (le_max_left _ _).trans ht_ge
  have ht₀t : t₀ ≤ t := (le_max_left t₀ T₀).trans ht_max
  have hτ_two : t₀ ≤ (tauMin τ)^[2] t := hT₁ t ((le_max_right _ _).trans ht_ge)
  obtain ⟨_, htau₀_le, _, htau_le, _, htau2_le, _⟩ := tauMin_two_bounds hτ hρ ht₀ ht₀t
  obtain ⟨C₁, hC₁⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hx_cont.abs.mono fun _ hv ↦ hv.1)
  have hcomp_win : IsCompact ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t) :=
    isCompact_Icc.image_of_continuousOn
      (hx_cont.abs.mono fun _ hv ↦ (htau₀_le.trans hτ_two).trans hv.1)
  let M₀ : ℝ := sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t)
  have hM₀_nonneg : 0 ≤ M₀ := (abs_nonneg (x t)).trans
    (le_csSup hcomp_win.bddAbove ⟨t, ⟨htau2_le.trans htau_le, le_rfl⟩, rfl⟩)
  refine ⟨max C₁ M₀, fun u hu ↦ ?_⟩
  rcases le_or_gt u t with hut | htu
  · exact (by simpa [Real.norm_eq_abs] using hC₁ u ⟨hu, hut⟩ : |x u| ≤ C₁).trans
      (le_max_left C₁ M₀)
  · exact (hcontract t ht_max hτ_two hxt u htu.le).trans
      ((mul_le_of_le_one_left hM₀_nonneg hd1).trans (le_max_right C₁ M₀))

/-- **Asymptotic convergence to zero from a strict delayed zero-contraction estimate**: under the
same setup as `ODE.bounded_of_zero_contraction` with `0 ≤ d < 1`, `x(t) → 0` as `t → +∞`. -/
theorem tendsto_zero_of_zero_contraction {τ : ℝ → ℝ} {a t_ρ ρ t₀ d T₀ : ℝ} {x : ℝ → ℝ}
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀)
    (hx_cont : ContinuousOn x (Ici (tauMin τ t₀))) (hx_osc : IsOscillatory x)
    (hd_nonneg : 0 ≤ d) (hd_lt : d < 1)
    (hcontract : ∀ t ≥ max t₀ T₀, t₀ ≤ (tauMin τ)^[2] t → x t = 0 →
      ∀ u ≥ t, |x u| ≤ d * sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t)) :
    Tendsto x atTop (𝓝 0) := by
  have hstep : ∀ r : ℝ, ∃ s : ℝ,
      max t₀ T₀ ≤ s ∧ t₀ ≤ (tauMin τ)^[2] s ∧ r + 1 ≤ (tauMin τ)^[2] s ∧ x s = 0 := by
    intro r
    obtain ⟨S, hS⟩ :=
      tendsto_atTop_atTop.mp (tendsto_tauMin_iterate_atTop hτ.tendsto 2) (max t₀ (r + 1))
    obtain ⟨s, hs_ge, hxs⟩ := hx_osc (max (max t₀ T₀) S)
    have hbound := hS s ((le_max_right _ _).trans hs_ge)
    exact ⟨s, (le_max_left _ _).trans hs_ge, (le_max_left _ _).trans hbound,
      (le_max_right _ _).trans hbound, hxs⟩
  obtain ⟨ξ₀, hξ₀_max, hξ₀_two, _, hxξ₀⟩ := hstep 0
  let ξ : ℕ → ℝ := Nat.rec ξ₀ (fun _ prev ↦ (hstep prev).choose)
  have hξ_spec : ∀ k : ℕ, max t₀ T₀ ≤ ξ k ∧ t₀ ≤ (tauMin τ)^[2] (ξ k) ∧ x (ξ k) = 0 := by
    intro k
    induction k with
    | zero => exact ⟨hξ₀_max, hξ₀_two, hxξ₀⟩
    | succ k _ => exact ⟨(hstep (ξ k)).choose_spec.1, (hstep (ξ k)).choose_spec.2.1,
        (hstep (ξ k)).choose_spec.2.2.2⟩
  have hξ_succ : ∀ k : ℕ, ξ k + 1 ≤ (tauMin τ)^[2] (ξ (k + 1)) :=
    fun k ↦ (hstep (ξ k)).choose_spec.2.2.1
  have hξ_tau2_le : ∀ k : ℕ, (tauMin τ)^[2] (ξ k) ≤ ξ k := fun k ↦ by
    obtain ⟨_, _, _, htau_le, _, htau2_le, _⟩ :=
      tauMin_two_bounds hτ hρ ht₀ ((le_max_left t₀ T₀).trans (hξ_spec k).1)
    exact htau2_le.trans htau_le
  have hτ₀_le_ξ₀ : tauMin τ t₀ ≤ (tauMin τ)^[2] (ξ 0) := by
    obtain ⟨_, htau₀_le, _, _, _, _, _⟩ :=
      tauMin_two_bounds hτ hρ ht₀ ((le_max_left t₀ T₀).trans (hξ_spec 0).1)
    exact htau₀_le.trans (hξ_spec 0).2.1
  have hcomp_win : IsCompact ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] (ξ 0)) (ξ 0)) :=
    isCompact_Icc.image_of_continuousOn
      (hx_cont.abs.mono fun _ hv ↦ hτ₀_le_ξ₀.trans hv.1)
  let M₀ : ℝ := sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] (ξ 0)) (ξ 0))
  have hM₀_nonneg : 0 ≤ M₀ :=
    (abs_nonneg (x (ξ 0))).trans (le_csSup hcomp_win.bddAbove ⟨ξ 0, ⟨hξ_tau2_le 0, le_rfl⟩, rfl⟩)
  have hbound_k : ∀ k : ℕ, ∀ u ≥ ξ k, |x u| ≤ d ^ (k + 1) * M₀ := by
    intro k
    induction k with
    | zero =>
      intro u hu
      have h0 := hξ_spec 0
      dsimp only [M₀]
      simpa only [zero_add, pow_one] using hcontract (ξ 0) h0.1 h0.2.1 h0.2.2 u hu
    | succ k ih =>
      intro u hu
      have hk1 := hξ_spec (k + 1)
      have hsub_le : sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] (ξ (k + 1))) (ξ (k + 1))) ≤
          d ^ (k + 1) * M₀ := by
        refine csSup_le ⟨|x (ξ (k + 1))|, ξ (k + 1), ⟨hξ_tau2_le (k + 1), le_rfl⟩, rfl⟩ ?_
        rintro _ ⟨v, hv, rfl⟩
        exact ih v (by linarith [hξ_succ k, hv.1])
      calc
        |x u| ≤ d * sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] (ξ (k + 1))) (ξ (k + 1))) :=
          hcontract (ξ (k + 1)) hk1.1 hk1.2.1 hk1.2.2 u hu
        _ ≤ d * (d ^ (k + 1) * M₀) := mul_le_mul_of_nonneg_left hsub_le hd_nonneg
        _ = d ^ (k + 2) * M₀ := by ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend_pow : Tendsto (fun k : ℕ ↦ d ^ (k + 1) * M₀) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hd_nonneg hd_lt).comp
      (tendsto_add_atTop_nat 1)
    simpa using h0.mul_const M₀
  obtain ⟨k, hk⟩ := (htend_pow.eventually (gt_mem_nhds hε)).exists
  refine ⟨ξ k, fun u hu ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact (hbound_k k u hu).trans_lt hk

end Helpers

/-! ### 2. Generalized $\ell$-Rapid Oscillation -/

section RapidOscillation

/-- A function `x` satisfies the **oscillation-speed threshold** `(t₁, ℓ)` with respect to `|c|` if
`0 ≤ ℓ`, `x` is oscillatory, and every open zero-free interval `(A, B) ⊆ [t₁, ∞)` satisfies
`∫ v in A..B, |c v| ≤ ℓ`. -/
def HasOscillationSpeedThreshold (c : ℝ → ℝ) (t₁ ℓ : ℝ) (x : ℝ → ℝ) : Prop :=
  0 ≤ ℓ ∧ IsOscillatory x ∧
    ∀ ⦃A B : ℝ⦄, t₁ ≤ A → A < B → (∀ v ∈ Ioo A B, x v ≠ 0) → ∫ v in A..B, |c v| ≤ ℓ

/-- Definitional unfolding of `ODE.HasOscillationSpeedThreshold`. -/
theorem hasOscillationSpeedThreshold_def (c : ℝ → ℝ) (t₁ ℓ : ℝ) (x : ℝ → ℝ) :
    HasOscillationSpeedThreshold c t₁ ℓ x =
      (0 ≤ ℓ ∧ IsOscillatory x ∧
        ∀ ⦃A B : ℝ⦄, t₁ ≤ A → A < B → (∀ v ∈ Ioo A B, x v ≠ 0) →
          ∫ v in A..B, |c v| ≤ ℓ) :=
  rfl

/-- Equivalence characterization of `ODE.HasOscillationSpeedThreshold`. -/
@[grind =]
theorem hasOscillationSpeedThreshold_iff (c : ℝ → ℝ) (t₁ ℓ : ℝ) (x : ℝ → ℝ) :
    HasOscillationSpeedThreshold c t₁ ℓ x ↔
      0 ≤ ℓ ∧ IsOscillatory x ∧
        ∀ ⦃A B : ℝ⦄, t₁ ≤ A → A < B → (∀ v ∈ Ioo A B, x v ≠ 0) →
          ∫ v in A..B, |c v| ≤ ℓ :=
  Iff.rfl

/-- Nonnegativity of `ℓ` from `ODE.HasOscillationSpeedThreshold`. -/
theorem HasOscillationSpeedThreshold.nonneg {c : ℝ → ℝ} {t₁ ℓ : ℝ} {x : ℝ → ℝ}
    (hx : HasOscillationSpeedThreshold c t₁ ℓ x) : 0 ≤ ℓ :=
  hx.1

/-- Oscillation of `x` from `ODE.HasOscillationSpeedThreshold`. -/
theorem HasOscillationSpeedThreshold.isOscillatory {c : ℝ → ℝ} {t₁ ℓ : ℝ} {x : ℝ → ℝ}
    (hx : HasOscillationSpeedThreshold c t₁ ℓ x) : IsOscillatory x :=
  hx.2.1

/-- Integral bound on open zero-free intervals above `t₁` from
`ODE.HasOscillationSpeedThreshold`. -/
theorem HasOscillationSpeedThreshold.integral_le {c : ℝ → ℝ} {t₁ ℓ : ℝ} {x : ℝ → ℝ}
    (hx : HasOscillationSpeedThreshold c t₁ ℓ x) {A B : ℝ} (ht₁A : t₁ ≤ A) (hAB : A < B)
    (hnozero : ∀ v ∈ Ioo A B, x v ≠ 0) :
    ∫ v in A..B, |c v| ≤ ℓ :=
  hx.2.2 ht₁A hAB hnozero

/-- Raising the threshold `t₁ ≤ t₁'` preserves `ODE.HasOscillationSpeedThreshold`. -/
theorem HasOscillationSpeedThreshold.mono_threshold {c : ℝ → ℝ} {t₁ t₁' ℓ : ℝ} {x : ℝ → ℝ}
    (hx : HasOscillationSpeedThreshold c t₁ ℓ x) (ht : t₁ ≤ t₁') :
    HasOscillationSpeedThreshold c t₁' ℓ x :=
  ⟨hx.1, hx.2.1, fun _ _ hA hAB hnozero ↦ hx.2.2 (ht.trans hA) hAB hnozero⟩

/-- Increasing the bound `ℓ ≤ ℓ'` preserves `ODE.HasOscillationSpeedThreshold`. -/
theorem HasOscillationSpeedThreshold.mono_ell {c : ℝ → ℝ} {t₁ ℓ ℓ' : ℝ} {x : ℝ → ℝ}
    (hx : HasOscillationSpeedThreshold c t₁ ℓ x) (hℓ : ℓ ≤ ℓ') :
    HasOscillationSpeedThreshold c t₁ ℓ' x :=
  ⟨hx.1.trans hℓ, hx.2.1, fun _ _ hA hAB hnozero ↦ (hx.2.2 hA hAB hnozero).trans hℓ⟩

/-- Negation preserves `ODE.HasOscillationSpeedThreshold`. -/
theorem HasOscillationSpeedThreshold.neg {c : ℝ → ℝ} {t₁ ℓ : ℝ} {x : ℝ → ℝ}
    (hx : HasOscillationSpeedThreshold c t₁ ℓ x) :
    HasOscillationSpeedThreshold c t₁ ℓ (-x) :=
  ⟨hx.1, hx.2.1.neg, fun _ _ hA hAB hnozero ↦
    hx.2.2 hA hAB fun v hv ↦ by simpa using hnozero v hv⟩

/-- `ODE.HasOscillationSpeedThreshold` is invariant under negation. -/
@[simp]
theorem hasOscillationSpeedThreshold_neg_iff {c : ℝ → ℝ} {t₁ ℓ : ℝ} {x : ℝ → ℝ} :
    HasOscillationSpeedThreshold c t₁ ℓ (-x) ↔ HasOscillationSpeedThreshold c t₁ ℓ x :=
  ⟨fun h ↦ by simpa using h.neg, HasOscillationSpeedThreshold.neg⟩

/-- Scalar multiplication preserves `ODE.HasOscillationSpeedThreshold`. -/
theorem HasOscillationSpeedThreshold.smul {c : ℝ → ℝ} {t₁ ℓ : ℝ} {x : ℝ → ℝ} (k : ℝ)
    (hx : HasOscillationSpeedThreshold c t₁ ℓ x) :
    HasOscillationSpeedThreshold c t₁ ℓ (k • x) := by
  refine ⟨hx.1, hx.2.1.smul k, fun A B hA hAB hnozero ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk
  · exfalso
    exact hnozero ((A + B) / 2) ⟨by linarith, by linarith⟩ (by simp)
  · exact hx.2.2 hA hAB fun v hv hxv ↦ hnozero v hv (by simp [smul_eq_mul, hxv])

/-- A function `x` is **$\ell$-rapidly oscillating** (with respect to `|c|`, from basepoint `t₀`)
if `0 ≤ ℓ`, `x` is oscillatory, and there exists an oscillation-speed threshold `t₁ ≥ t₀` such that
every open zero-free interval `(A, B) ⊆ [t₁, ∞)` satisfies `∫ v in A..B, |c v| ≤ ℓ`. -/
def IsRapidlyOscillating (c : ℝ → ℝ) (t₀ ℓ : ℝ) (x : ℝ → ℝ) : Prop :=
  0 ≤ ℓ ∧ IsOscillatory x ∧
    ∃ t₁ ≥ t₀, ∀ ⦃A B : ℝ⦄, t₁ ≤ A → A < B → (∀ v ∈ Ioo A B, x v ≠ 0) →
      ∫ v in A..B, |c v| ≤ ℓ

/-- Definitional unfolding of `ODE.IsRapidlyOscillating`. -/
theorem isRapidlyOscillating_def (c : ℝ → ℝ) (t₀ ℓ : ℝ) (x : ℝ → ℝ) :
    IsRapidlyOscillating c t₀ ℓ x =
      (0 ≤ ℓ ∧ IsOscillatory x ∧
        ∃ t₁ ≥ t₀, ∀ ⦃A B : ℝ⦄, t₁ ≤ A → A < B → (∀ v ∈ Ioo A B, x v ≠ 0) →
          ∫ v in A..B, |c v| ≤ ℓ) :=
  rfl

/-- Equivalence characterization of `ODE.IsRapidlyOscillating`. -/
@[grind =]
theorem isRapidlyOscillating_iff (c : ℝ → ℝ) (t₀ ℓ : ℝ) (x : ℝ → ℝ) :
    IsRapidlyOscillating c t₀ ℓ x ↔
      0 ≤ ℓ ∧ IsOscillatory x ∧
        ∃ t₁ ≥ t₀, ∀ ⦃A B : ℝ⦄, t₁ ≤ A → A < B → (∀ v ∈ Ioo A B, x v ≠ 0) →
          ∫ v in A..B, |c v| ≤ ℓ :=
  Iff.rfl

/-- `ODE.IsRapidlyOscillating` holds if and only if there exists an oscillation-speed threshold
`t₁ ≥ t₀`. -/
theorem isRapidlyOscillating_iff_exists_threshold (c : ℝ → ℝ) (t₀ ℓ : ℝ) (x : ℝ → ℝ) :
    IsRapidlyOscillating c t₀ ℓ x ↔
      ∃ t₁ ≥ t₀, HasOscillationSpeedThreshold c t₁ ℓ x :=
  ⟨fun ⟨hℓ, hosc, t₁, ht₁, hbd⟩ ↦ ⟨t₁, ht₁, hℓ, hosc, hbd⟩,
   fun ⟨t₁, ht₁, hℓ, hosc, hbd⟩ ↦ ⟨hℓ, hosc, t₁, ht₁, hbd⟩⟩

/-- Nonnegativity of `ℓ` from `ODE.IsRapidlyOscillating`. -/
theorem IsRapidlyOscillating.nonneg {c : ℝ → ℝ} {t₀ ℓ : ℝ} {x : ℝ → ℝ}
    (hx : IsRapidlyOscillating c t₀ ℓ x) : 0 ≤ ℓ :=
  hx.1

/-- Oscillation of `x` from `ODE.IsRapidlyOscillating`. -/
theorem IsRapidlyOscillating.isOscillatory {c : ℝ → ℝ} {t₀ ℓ : ℝ} {x : ℝ → ℝ}
    (hx : IsRapidlyOscillating c t₀ ℓ x) : IsOscillatory x :=
  hx.2.1

/-- An oscillation-speed threshold `t₁ ≥ t₀` yields `ODE.IsRapidlyOscillating` at basepoint `t₀`.
-/
theorem HasOscillationSpeedThreshold.isRapidlyOscillating {c : ℝ → ℝ} {t₀ t₁ ℓ : ℝ} {x : ℝ → ℝ}
    (hx : HasOscillationSpeedThreshold c t₁ ℓ x) (ht : t₀ ≤ t₁) :
    IsRapidlyOscillating c t₀ ℓ x :=
  ⟨hx.1, hx.2.1, t₁, ht, hx.2.2⟩

/-- `ODE.IsRapidlyOscillating` transfers to any basepoint `t₀'`. -/
theorem IsRapidlyOscillating.mono_basepoint {c : ℝ → ℝ} {t₀ ℓ : ℝ} {x : ℝ → ℝ}
    (hx : IsRapidlyOscillating c t₀ ℓ x) (t₀' : ℝ) :
    IsRapidlyOscillating c t₀' ℓ x := by
  obtain ⟨t₁, _, hthr⟩ := (isRapidlyOscillating_iff_exists_threshold c t₀ ℓ x).mp hx
  exact (hthr.mono_threshold (le_max_left t₁ t₀')).isRapidlyOscillating (le_max_right t₁ t₀')

/-- Increasing the bound `ℓ ≤ ℓ'` preserves `ODE.IsRapidlyOscillating`. -/
theorem IsRapidlyOscillating.mono_ell {c : ℝ → ℝ} {t₀ ℓ ℓ' : ℝ} {x : ℝ → ℝ}
    (hx : IsRapidlyOscillating c t₀ ℓ x) (hℓ : ℓ ≤ ℓ') :
    IsRapidlyOscillating c t₀ ℓ' x := by
  obtain ⟨t₁, ht₁, hthr⟩ := (isRapidlyOscillating_iff_exists_threshold c t₀ ℓ x).mp hx
  exact (hthr.mono_ell hℓ).isRapidlyOscillating ht₁

/-- Negation preserves `ODE.IsRapidlyOscillating`. -/
theorem IsRapidlyOscillating.neg {c : ℝ → ℝ} {t₀ ℓ : ℝ} {x : ℝ → ℝ}
    (hx : IsRapidlyOscillating c t₀ ℓ x) :
    IsRapidlyOscillating c t₀ ℓ (-x) := by
  obtain ⟨t₁, ht₁, hthr⟩ := (isRapidlyOscillating_iff_exists_threshold c t₀ ℓ x).mp hx
  exact hthr.neg.isRapidlyOscillating ht₁

/-- `ODE.IsRapidlyOscillating` is invariant under negation. -/
@[simp]
theorem isRapidlyOscillating_neg_iff {c : ℝ → ℝ} {t₀ ℓ : ℝ} {x : ℝ → ℝ} :
    IsRapidlyOscillating c t₀ ℓ (-x) ↔ IsRapidlyOscillating c t₀ ℓ x :=
  ⟨fun h ↦ by simpa using h.neg, IsRapidlyOscillating.neg⟩

/-- Scalar multiplication preserves `ODE.IsRapidlyOscillating`. -/
theorem IsRapidlyOscillating.smul {c : ℝ → ℝ} {t₀ ℓ : ℝ} {x : ℝ → ℝ} (k : ℝ)
    (hx : IsRapidlyOscillating c t₀ ℓ x) :
    IsRapidlyOscillating c t₀ ℓ (k • x) := by
  obtain ⟨t₁, ht₁, hthr⟩ := (isRapidlyOscillating_iff_exists_threshold c t₀ ℓ x).mp hx
  exact (hthr.smul k).isRapidlyOscillating ht₁

end RapidOscillation

/-! ### 3. Rapid Oscillation for Nonpositive Coefficients -/

section NonposRapidOscillation

private lemma pos_on_Ioo_of_ne_zero {x : ℝ → ℝ} {φ m ϕ : ℝ}
    (hx : ContinuousOn x (Ioo φ ϕ)) (hm_mem : m ∈ Ioo φ ϕ)
    (hnozero : ∀ v ∈ Ioo φ ϕ, x v ≠ 0) (hm_pos : 0 < x m) :
    ∀ v ∈ Ioo φ ϕ, 0 < x v := by
  intro v hv
  by_contra hle
  have hv_lt : x v < 0 := lt_of_le_of_ne (not_lt.mp hle) (hnozero v hv)
  rcases lt_or_gt_of_ne (show v ≠ m from fun h ↦ by subst h; linarith) with hvm | hmv
  · obtain ⟨s, hs, hxs⟩ := intermediate_value_Icc hvm.le
      (hx.mono fun _ hu ↦ ⟨hv.1.trans_le hu.1, hu.2.trans_lt hm_mem.2⟩) ⟨hv_lt.le, hm_pos.le⟩
    exact hnozero s ⟨hv.1.trans_le hs.1, hs.2.trans_lt hm_mem.2⟩ hxs
  · obtain ⟨s, hs, hxs⟩ := intermediate_value_Icc' hmv.le
      (hx.mono fun _ hu ↦ ⟨hm_mem.1.trans_le hu.1, hu.2.trans_lt hv.2⟩) ⟨hv_lt.le, hm_pos.le⟩
    exact hnozero s ⟨hm_mem.1.trans_le hs.1, hs.2.trans_lt hv.2⟩ hxs

private lemma nonpos_bracket_integral_le {c τ : ℝ → ℝ} {a t_ρ ρ t₀ ℓ φ ϕ : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hc_nonpos : ∀ t ≥ a, c t ≤ 0)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hbound : ∀ t ≥ ρ, ∫ u in τ t..t, |c u| ≤ ℓ)
    (ht₀φ : t₀ ≤ φ) (hφϕ : φ < ϕ) (hxφ : x φ = 0) (hxϕ : x ϕ = 0)
    (hxpos : ∀ v ∈ Ioo φ ϕ, 0 < x v) :
    ∫ u in φ..ϕ, |c u| ≤ ℓ := by
  have hat₀ : a ≤ t₀ := hρ.a_lt_rho.le.trans ht₀
  have htau₀_le : tauMin τ t₀ ≤ t₀ :=
    tauMin_le_self (bddBelow_image_Ici_mono ht₀ hρ.bddBelow_rho) (hτ.le_self hat₀)
  have hc_abs_int := intervalIntegrable_abs_of_Icc hc_loc (hat₀.trans ht₀φ) hφϕ.le
  have hF_cont : ContinuousOn (fun u ↦ ∫ s in φ..u, |c s|) (Icc φ ϕ) := by
    have hAC := hc_abs_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    simpa [uIcc_of_le hφϕ.le] using hAC.continuousOn
  have hstep : ∀ n : ℕ, ∃ w ∈ Ioo (ϕ - (ϕ - φ) / (n + 2)) ϕ,
      ∫ u in φ..w, |c u| ≤ ℓ := by
    intro n
    let vn : ℝ := ϕ - (ϕ - φ) / (n + 2 : ℝ)
    have hdiv_lt : (ϕ - φ) / (n + 2 : ℝ) < ϕ - φ :=
      div_lt_self (sub_pos.mpr hφϕ) (by linarith)
    have hφ_vn : φ < vn := by dsimp [vn]; linarith
    have hvn_ϕ : vn < ϕ := by
      have hdiv_pos : 0 < (ϕ - φ) / (n + 2 : ℝ) := div_pos (sub_pos.mpr hφϕ) (by positivity)
      dsimp [vn]; linarith
    have hint_eq := hx.integral_eq_sub (ht₀φ.trans hφ_vn.le) (ht₀φ.trans hφϕ.le)
      (htau₀_le.trans (ht₀φ.trans hφ_vn.le)) (htau₀_le.trans (ht₀φ.trans hφϕ.le))
    have hint_pos : 0 < ∫ u in vn..ϕ, c u * x (τ u) := by
      have hxv : 0 < x vn := hxpos vn ⟨hφ_vn, hvn_ϕ⟩
      linarith [hxϕ]
    have hw_ex : ∃ w ∈ Ioo vn ϕ, x (τ w) < 0 := by
      by_contra hnone
      push Not at hnone
      have hae : ∀ᵐ w ∂volume.restrict (Ioc vn ϕ), c w * x (τ w) ≤ 0 := by
        have hne : ∀ᵐ w ∂volume.restrict (Ioc vn ϕ), w ≠ ϕ :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with w hw hwne
        have hw_oo : w ∈ Ioo vn ϕ := ⟨hw.1, lt_of_le_of_ne hw.2 hwne⟩
        exact mul_nonpos_of_nonpos_of_nonneg
          (hc_nonpos w ((hat₀.trans ht₀φ).trans (hφ_vn.trans hw_oo.1).le)) (hnone w hw_oo)
      rw [intervalIntegral.integral_of_le hvn_ϕ.le] at hint_pos
      exact lt_irrefl _ (hint_pos.trans_le (setIntegral_nonpos_of_ae_restrict hae))
    obtain ⟨w, hw_oo, hxw_neg⟩ := hw_ex
    have hφw : φ < w := hφ_vn.trans hw_oo.1
    have hwρ : ρ ≤ w := ht₀.trans (ht₀φ.trans hφw.le)
    have hτw_le : τ w ≤ w := hτ.le_self (hat₀.trans (ht₀φ.trans hφw.le))
    have hτw_lt_φ : τ w < φ := by
      by_contra hnot
      rcases (not_lt.mp hnot).eq_or_lt with hEq | hlt
      · rw [← hEq, hxφ] at hxw_neg
        exact lt_irrefl _ hxw_neg
      · exact hxw_neg.not_ge (hxpos (τ w) ⟨hlt, hτw_le.trans_lt hw_oo.2⟩).le
    have ha_lt_τw : a < τ w :=
      hρ.a_lt_tauMin_rho.trans_le (tauMin_le_apply hρ.bddBelow_rho hwρ)
    have hc_abs_τw := intervalIntegrable_abs_of_Icc hc_loc ha_lt_τw.le hτw_le
    have hmono : ∫ u in φ..w, |c u| ≤ ∫ u in τ w..w, |c u| :=
      intervalIntegral.integral_mono_interval hτw_lt_φ.le hφw.le le_rfl
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hc_abs_τw
    exact ⟨w, hw_oo, hmono.trans (hbound w hwρ)⟩
  let w : ℕ → ℝ := fun n ↦ (hstep n).choose
  have hw_mem : ∀ n : ℕ, w n ∈ Ioo (ϕ - (ϕ - φ) / (n + 2)) ϕ := fun n ↦ (hstep n).choose_spec.1
  have hv_tend : Tendsto (fun n : ℕ ↦ ϕ - (ϕ - φ) / (n + 2 : ℝ)) atTop (𝓝 ϕ) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (ϕ - φ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hdiv
  have hw_tend : Tendsto w atTop (𝓝 ϕ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hv_tend tendsto_const_nhds
      (fun n ↦ (hw_mem n).1.le) (fun n ↦ (hw_mem n).2.le)
  have hw_mem_Icc : ∀ n : ℕ, w n ∈ Icc φ ϕ := fun n ↦ by
    have hdiv_lt : (ϕ - φ) / (n + 2 : ℝ) < ϕ - φ :=
      div_lt_self (sub_pos.mpr hφϕ) (by linarith)
    exact ⟨by linarith [(hw_mem n).1], (hw_mem n).2.le⟩
  have hF_tend : Tendsto (fun n : ℕ ↦ ∫ u in φ..w n, |c u|) atTop
      (𝓝 (∫ u in φ..ϕ, |c u|)) :=
    (hF_cont ϕ ⟨hφϕ.le, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_tend
        (Eventually.of_forall hw_mem_Icc))
  exact le_of_tendsto hF_tend (Eventually.of_forall fun n ↦ (hstep n).choose_spec.2)

/-- **Rapid oscillation for nonpositive coefficients**: if `c ≤ 0` on `[a, ∞)`, `x` is an
oscillatory solution of `x'(t) + c(t) x(τ(t)) = 0` on `[t₀, ∞)` with `ρ ≤ t₀`, and
`∫_{τ(t)}^t |c| ≤ ℓ` for all `t ≥ ρ`, then every zero `ξ₀ ≥ t₀` of `x` is an oscillation-speed
threshold `(ξ₀, ℓ)`. -/
theorem hasOscillationSpeedThreshold_of_nonpos {c τ : ℝ → ℝ} {a t_ρ ρ t₀ ℓ ξ₀ : ℝ}
    {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hc_nonpos : ∀ t ≥ a, c t ≤ 0)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hx_osc : IsOscillatory x)
    (hbound : ∀ t ≥ ρ, ∫ u in τ t..t, |c u| ≤ ℓ)
    (ht₀ξ₀ : t₀ ≤ ξ₀) (hxξ₀ : x ξ₀ = 0) :
    HasOscillationSpeedThreshold c ξ₀ ℓ x := by
  have hℓ_nonneg : 0 ≤ ℓ :=
    (intervalIntegral.integral_nonneg (hτ.le_self hρ.a_lt_rho.le)
      fun _ _ ↦ abs_nonneg _).trans (hbound ρ le_rfl)
  refine ⟨hℓ_nonneg, hx_osc, fun A B hξ₀A hAB hnozero ↦ ?_⟩
  have hat₀ : a ≤ t₀ := hρ.a_lt_rho.le.trans ht₀
  have htau₀_le : tauMin τ t₀ ≤ t₀ :=
    tauMin_le_self (bddBelow_image_Ici_mono ht₀ hρ.bddBelow_rho) (hτ.le_self hat₀)
  have hx_cont : ContinuousOn x (Ici ξ₀) :=
    hx.locallyAC.continuousOn.mono (Ici_subset_Ici.mpr (htau₀_le.trans ht₀ξ₀))
  let m : ℝ := (A + B) / 2
  have hmA : A < m := by dsimp [m]; linarith
  have hmB : m < B := by dsimp [m]; linarith
  have hxm : x m ≠ 0 := hnozero m ⟨hmA, hmB⟩
  let Φ₀ : Set ℝ := {u : ℝ | ξ₀ ≤ u ∧ u ≤ m ∧ x u = 0}
  have hΦ₀_ne : Φ₀.Nonempty := ⟨ξ₀, le_rfl, hξ₀A.trans hmA.le, hxξ₀⟩
  have hΦ₀_bdd : BddAbove Φ₀ := ⟨m, fun _ hu ↦ hu.2.1⟩
  let φ : ℝ := sSup Φ₀
  have hξ₀φ : ξ₀ ≤ φ := le_csSup hΦ₀_bdd ⟨le_rfl, hξ₀A.trans hmA.le, hxξ₀⟩
  have hφm : φ ≤ m := csSup_le hΦ₀_ne fun _ hu ↦ hu.2.1
  have hxφ : x φ = 0 :=
    sSup_eq_zero_of_continuousOn hx_cont hΦ₀_ne hΦ₀_bdd (fun _ hu ↦ hu.1) (fun _ hu ↦ hu.2.2) hξ₀φ
  have hφA : φ ≤ A := by
    by_contra hnot
    have hAφ : A < φ := not_le.mp hnot
    exact hφm.eq_or_lt.elim (fun hEq ↦ hxm (hEq ▸ hxφ))
      (fun hlt ↦ hnozero φ ⟨hAφ, hlt.trans hmB⟩ hxφ)
  let Ψ₀ : Set ℝ := {u : ℝ | m ≤ u ∧ x u = 0}
  have hΨ₀_ne : Ψ₀.Nonempty := hx_osc m
  have hΨ₀_bdd : BddBelow Ψ₀ := ⟨m, fun _ hu ↦ hu.1⟩
  let ϕ : ℝ := sInf Ψ₀
  have hmϕ : m ≤ ϕ := le_csInf hΨ₀_ne fun _ hu ↦ hu.1
  have hxϕ : x ϕ = 0 :=
    sInf_eq_zero_of_continuousOn hx_cont hΨ₀_ne hΨ₀_bdd
      (fun _ hu ↦ hξ₀φ.trans (hφm.trans hu.1)) (fun _ hu ↦ hu.2) (hξ₀φ.trans (hφm.trans hmϕ))
  have hBϕ : B ≤ ϕ := by
    by_contra hnot
    have hϕB : ϕ < B := not_le.mp hnot
    exact hmϕ.eq_or_lt.elim (fun hEq ↦ hxm (hEq.symm ▸ hxϕ))
      (fun hlt ↦ hnozero ϕ ⟨hmA.trans hlt, hϕB⟩ hxϕ)
  have hφϕ : φ < ϕ := hφA.trans_lt (hAB.trans_le hBϕ)
  have hnozero_φϕ : ∀ v ∈ Ioo φ ϕ, x v ≠ 0 := by
    intro v hv hxv
    rcases lt_trichotomy v m with hvm | rfl | hmv
    · exact (not_le_of_gt hv.1) (le_csSup hΦ₀_bdd ⟨hξ₀φ.trans hv.1.le, hvm.le, hxv⟩)
    · exact hxm hxv
    · exact (not_le_of_gt hv.2) (csInf_le hΨ₀_bdd ⟨hmv.le, hxv⟩)
  have hm_mem : m ∈ Ioo φ ϕ :=
    ⟨hφm.lt_of_ne (fun h ↦ hxm (h ▸ hxφ)), hmϕ.lt_of_ne (fun h ↦ hxm (h.symm ▸ hxϕ))⟩
  have hx_cont_oo : ContinuousOn x (Ioo φ ϕ) := hx_cont.mono fun _ hv ↦ hξ₀φ.trans hv.1.le
  have hφϕ_int : ∫ u in φ..ϕ, |c u| ≤ ℓ := by
    rcases lt_or_gt_of_ne (hnozero_φϕ m hm_mem) with hneg | hpos
    · have hpos_neg := pos_on_Ioo_of_ne_zero hx_cont_oo.neg hm_mem
        (fun v hv ↦ by simpa using hnozero_φϕ v hv) (by simpa using hneg)
      exact nonpos_bracket_integral_le hc_loc hc_nonpos hτ hρ ht₀ hx.neg hbound
        (ht₀ξ₀.trans hξ₀φ) hφϕ (by simp [hxφ]) (by simp [hxϕ]) hpos_neg
    · have hpos_all := pos_on_Ioo_of_ne_zero hx_cont_oo hm_mem hnozero_φϕ hpos
      exact nonpos_bracket_integral_le hc_loc hc_nonpos hτ hρ ht₀ hx hbound
        (ht₀ξ₀.trans hξ₀φ) hφϕ hxφ hxϕ hpos_all
  have hc_abs_int := intervalIntegrable_abs_of_Icc hc_loc (hat₀.trans (ht₀ξ₀.trans hξ₀φ)) hφϕ.le
  exact (intervalIntegral.integral_mono_interval hφA hAB.le hBϕ
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hc_abs_int).trans hφϕ_int

/-- Every oscillatory solution of `x'(t) + c(t) x(τ(t)) = 0` on `[t₀, ∞)` (`ρ ≤ t₀`) with
nonpositive coefficient `c ≤ 0` and uniform integral delay bound `∫_{τ(t)}^t |c| ≤ ℓ` (`t ≥ ρ`)
is `ℓ`-rapidly oscillating. -/
theorem isRapidlyOscillating_of_nonpos {c τ : ℝ → ℝ} {a t_ρ ρ t₀ ℓ : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hc_nonpos : ∀ t ≥ a, c t ≤ 0)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hx_osc : IsOscillatory x)
    (hbound : ∀ t ≥ ρ, ∫ u in τ t..t, |c u| ≤ ℓ) :
    IsRapidlyOscillating c t₀ ℓ x := by
  obtain ⟨ξ₀, hξ₀, hxξ₀⟩ := hx_osc t₀
  exact (hasOscillationSpeedThreshold_of_nonpos hc_loc hc_nonpos hτ hρ ht₀ hx hx_osc hbound
    hξ₀ hxξ₀).isRapidlyOscillating hξ₀

/-- `sSup`-form of rapid oscillation for nonpositive coefficients `c ≤ 0` when
`t ↦ ∫_{τ(t)}^t |c|` is bounded above on `[ρ, ∞)`. -/
theorem isRapidlyOscillating_sSup_of_nonpos {c τ : ℝ → ℝ} {a t_ρ ρ t₀ : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hc_nonpos : ∀ t ≥ a, c t ≤ 0)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hx_osc : IsOscillatory x)
    (hbdd : BddAbove ((fun t ↦ ∫ u in τ t..t, |c u|) '' Ici ρ)) :
    IsRapidlyOscillating c t₀ (sSup ((fun t ↦ ∫ u in τ t..t, |c u|) '' Ici ρ)) x :=
  isRapidlyOscillating_of_nonpos hc_loc hc_nonpos hτ hρ ht₀ hx hx_osc
    fun t ht ↦ le_csSup hbdd ⟨t, ht, rfl⟩

end NonposRapidOscillation

/-! ### 4. Constant-$2$ Stability Criterion for $\ell$-Rapidly Oscillating Solutions -/

section ConstantTwoStability

private lemma rapid_d_bounds {ℓ q : ℝ} (hℓ_nonneg : 0 ≤ ℓ)
    (hq : (ℓ = 2 ∧ q = 2) ∨ (max ℓ 1 < q ∧ q < 2)) :
    0 < max (q - 1) (1 - (q - ℓ) / 2) ∧
      max (q - 1) (1 - (q - ℓ) / 2) ≤ 1 ∧
      ℓ ≤ q - (q - ℓ) / 2 := by
  rcases hq with ⟨rfl, rfl⟩ | ⟨hq_gt, hq_lt⟩
  · norm_num
  · have hℓq : ℓ < q := (le_max_left ℓ 1).trans_lt hq_gt
    exact ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
      max_le (by linarith) (by linarith), by linarith⟩

/-- **Constant-$2$ contraction estimate**: if `x` is a solution of `x'(t) + c(t) x(τ(t)) = 0` on
`[t₀, ∞)` (`ρ ≤ t₀`) satisfying `ODE.HasOscillationSpeedThreshold c t₁ ℓ x` (`t₀ ≤ t₁`), with
`(ℓ = 2 ∧ q = 2)` or `max ℓ 1 < q < 2`, then at every zero `t ≥ t₁` with `t₀ ≤ (tauMin τ)^[2] t`,
`|x u| ≤ max (q - 1) (1 - (q - ℓ) / 2) * sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t)`
for all `u ≥ t`. -/
theorem rapid_oscillation_contraction {c τ : ℝ → ℝ} {a t_ρ ρ t₀ t₁ ℓ q : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hℓ_nonneg : 0 ≤ ℓ)
    (hx_thr : HasOscillationSpeedThreshold c t₁ ℓ x) (ht₀t₁ : t₀ ≤ t₁)
    (hq : (ℓ = 2 ∧ q = 2) ∨ (max ℓ 1 < q ∧ q < 2))
    {t : ℝ} (ht₁ : t₁ ≤ t) (hτ_two : t₀ ≤ (tauMin τ)^[2] t) (hx_zero : x t = 0) :
    ∀ u ≥ t,
      |x u| ≤ max (q - 1) (1 - (q - ℓ) / 2) *
        sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t) := by
  let d : ℝ := max (q - 1) (1 - (q - ℓ) / 2)
  obtain ⟨hd_pos, hd_le, hℓ_rhs⟩ := rapid_d_bounds hℓ_nonneg hq
  have ht₀t : t₀ ≤ t := ht₀t₁.trans ht₁
  obtain ⟨hat₀, htau₀_le, hbdd_t, htau_le, _, htau2_le, _⟩ :=
    tauMin_two_bounds hτ hρ ht₀ ht₀t
  have hcomp_win : IsCompact ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t) :=
    isCompact_Icc.image_of_continuousOn
      (hx.locallyAC.continuousOn.abs.mono fun _ hv ↦ (htau₀_le.trans hτ_two).trans hv.1)
  let M : ℝ := sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t)
  have hM_nonneg : 0 ≤ M := (abs_nonneg (x t)).trans
    (le_csSup hcomp_win.bddAbove ⟨t, ⟨htau2_le.trans htau_le, le_rfl⟩, rfl⟩)
  have hε_bound : ∀ ε > 0, ∀ u ≥ t, |x u| ≤ d * max M ε := by
    intro ε hε
    let Mε : ℝ := max M ε
    have hMε_pos : 0 < Mε := lt_of_lt_of_le hε (le_max_right M ε)
    have hdMε_pos : 0 < d * Mε := mul_pos hd_pos hMε_pos
    by_contra hnot
    push Not at hnot
    have hx_cont_t : ContinuousOn x (Ici t) :=
      hx.locallyAC.continuousOn.mono (Ici_subset_Ici.mpr (htau₀_le.trans ht₀t))
    obtain ⟨t', z, y, htt', ht'z, hzy, hxz_eq, hxt', hxy, hIcc_le, hnozero, u₀, hu₀, hxu₀⟩ :=
      exists_zero_bracket_of_abs_gt hx_cont_t hx_thr.isOscillatory hdMε_pos hx_zero hnot
    have hwin_z : ∀ v ∈ Icc ((tauMin τ)^[2] t) z, |x v| ≤ Mε := fun v hv ↦ by
      rcases le_or_gt v t with hvt | htv
      · exact (le_csSup hcomp_win.bddAbove ⟨v, ⟨hv.1, hvt⟩, rfl⟩).trans (le_max_left M ε)
      · exact (hIcc_le v ⟨htv.le, hv.2⟩).trans (mul_le_of_le_one_left hMε_pos.le hd_le)
    have ht'y : t' < y := ht'z.trans hzy
    have htotal_int : ∫ p in t'..y, |c p| ≤ ℓ :=
      hx_thr.integral_le (ht₁.trans htt') ht'y hnozero
    obtain ⟨w, hw_mem, hw_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht'y.le)
      (hx_cont_t.abs.mono fun _ hp ↦ htt'.trans hp.1)
    have hxw_gt : d * Mε < |x w| :=
      hxu₀.trans_le (hw_max ⟨ht'z.le.trans hu₀.1.le, hu₀.2.le⟩)
    have hzw : z < w := by
      by_contra hnot_zw
      exact hxw_gt.not_ge (hIcc_le w ⟨htt'.trans hw_mem.1, not_lt.mp hnot_zw⟩)
    have hwy : w < y := lt_of_le_of_ne hw_mem.2 fun hEq ↦ by
      rw [hEq, hxy, abs_zero] at hxw_gt
      exact hdMε_pos.not_ge hxw_gt.le
    have hM_big_pos : 0 < max |x w| Mε := lt_of_lt_of_le hMε_pos (le_max_right _ _)
    have hc_abs_t'y := intervalIntegrable_abs_of_Icc hc_loc (hat₀.trans (ht₀t.trans htt')) ht'y.le
    have hc_abs_sub : ∀ ⦃u₁ u₂ : ℝ⦄, t' ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ y →
        IntervalIntegrable (fun p ↦ |c p|) volume u₁ u₂ := fun u₁ u₂ hu₁ hu₁₂ hu₂ ↦
      hc_abs_t'y.mono_set (by
        rw [uIcc_of_le hu₁₂, uIcc_of_le ht'y.le]
        exact Icc_subset_Icc hu₁ hu₂)
    have hmul_sub : ∀ ⦃u₁ u₂ : ℝ⦄, t' ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ y →
        IntervalIntegrable (fun p ↦ |c p| * |x (τ p)|) volume u₁ u₂ :=
      fun u₁ u₂ hu₁ hu₁₂ hu₂ ↦ by
        have ht₀u₁ : t₀ ≤ u₁ := ht₀t.trans (htt'.trans hu₁)
        simpa [abs_mul] using (hx.intervalIntegrable_mul_comp ht₀u₁ (ht₀u₁.trans hu₁₂)
          (htau₀_le.trans ht₀u₁) (htau₀_le.trans (ht₀u₁.trans hu₁₂))).abs
    have hτ_mem : ∀ p ∈ Icc t' y, τ p ∈ Icc ((tauMin τ)^[2] t) y := fun p hp ↦
      ⟨htau2_le.trans (tauMin_le_apply hbdd_t (htt'.trans hp.1)),
        (hτ.le_self (hat₀.trans (ht₀t.trans (htt'.trans hp.1)))).trans hp.2⟩
    have hτ_le_big : ∀ p ∈ Icc t' y, |x (τ p)| ≤ max |x w| Mε := fun p hp ↦ by
      have hp_mem := hτ_mem p hp
      rcases le_or_gt (τ p) z with hτz | hzτ
      · exact (hwin_z (τ p) ⟨hp_mem.1, hτz⟩).trans (le_max_right _ _)
      · exact (hw_max ⟨ht'z.le.trans hzτ.le, hp_mem.2⟩).trans (le_max_left _ _)
    have hmono_int : ∀ ⦃u₁ u₂ M_bd : ℝ⦄, t' ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ y →
        (∀ p ∈ Ioc u₁ u₂, |x (τ p)| ≤ M_bd) →
        ∫ p in u₁..u₂, |c p| * |x (τ p)| ≤ M_bd * ∫ p in u₁..u₂, |c p| := by
      intro u₁ u₂ M_bd hu₁ hu₁₂ hu₂ hbd
      have h1 : ∫ p in u₁..u₂, |c p| * |x (τ p)| ≤ ∫ p in u₁..u₂, |c p| * M_bd := by
        rw [intervalIntegral.integral_of_le hu₁₂, intervalIntegral.integral_of_le hu₁₂]
        exact setIntegral_mono_on (hmul_sub hu₁ hu₁₂ hu₂).1
          ((hc_abs_sub hu₁ hu₁₂ hu₂).mul_const M_bd).1 measurableSet_Ioc fun p hp ↦
          mul_le_mul_of_nonneg_left (hbd p hp) (abs_nonneg _)
      rwa [intervalIntegral.integral_mul_const M_bd, mul_comm] at h1
    have hwy_bound : |x w| ≤ max |x w| Mε * ∫ p in w..y, |c p| := by
      have hsub := hx.abs_sub_le_integral hwy.le (ht₀t.trans (htt'.trans hw_mem.1))
        (htau₀_le.trans (ht₀t.trans (htt'.trans hw_mem.1)))
      rw [hxy, zero_sub, abs_neg] at hsub
      exact hsub.trans (hmono_int hw_mem.1 hwy.le le_rfl
        fun p hp ↦ hτ_le_big p ⟨hw_mem.1.trans hp.1.le, hp.2⟩)
    have hzw_pos : 0 < ∫ p in z..w, |c p| := by
      have hsub := hx.abs_sub_le_integral hzw.le (ht₀t.trans (htt'.trans ht'z.le))
        (htau₀_le.trans (ht₀t.trans (htt'.trans ht'z.le)))
      have hdiff : 0 < |x w| - |x z| := by linarith [hxz_eq]
      have hle_int := hmono_int ht'z.le hzw.le hwy.le
        fun p hp ↦ hτ_le_big p ⟨ht'z.le.trans hp.1.le, hp.2.trans hwy.le⟩
      exact pos_of_mul_pos_right
        (hdiff.trans_le ((abs_sub_abs_le_abs_sub (x w) (x z)).trans (hsub.trans hle_int)))
        hM_big_pos.le
    have hsplit : (∫ p in t'..z, |c p|) + (∫ p in z..w, |c p|) + (∫ p in w..y, |c p|) =
        ∫ p in t'..y, |c p| := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hc_abs_sub le_rfl ht'z.le hzy.le) (hc_abs_sub ht'z.le hzw.le hwy.le)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hc_abs_sub le_rfl (ht'z.trans hzw).le hwy.le)
        (hc_abs_sub (ht'z.trans hzw).le hwy.le le_rfl)
      rw [← h2, ← h1]
    have hwy_ge : q - 1 ≤ ∫ p in w..y, |c p| := by
      rcases hq with ⟨rfl, rfl⟩ | ⟨_, hq_lt⟩
      · have hd1 : d = 1 := by norm_num [d]
        have hxw_gt_Mε : Mε < |x w| := by simpa [hd1] using hxw_gt
        rw [max_eq_left hxw_gt_Mε.le] at hwy_bound
        have h1_le : 1 ≤ ∫ p in w..y, |c p| :=
          le_of_mul_le_mul_right (by linarith) (hMε_pos.trans hxw_gt_Mε)
        linarith
      · rcases le_or_gt |x w| Mε with hle | hlt
        · rw [max_eq_right hle] at hwy_bound
          have hq1_Mε : (q - 1) * Mε < |x w| :=
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hMε_pos.le).trans_lt hxw_gt
          exact (lt_of_mul_lt_mul_right (by linarith : (q - 1) * Mε < (∫ p in w..y, |c p|) * Mε)
            hMε_pos.le).le
        · rw [max_eq_left hlt.le] at hwy_bound
          have h1_le : 1 ≤ ∫ p in w..y, |c p| :=
            le_of_mul_le_mul_right (by linarith) (hMε_pos.trans hlt)
          linarith
    have hleft_lt : ∫ p in t'..z, |c p| < 1 - (q - ℓ) / 2 := by
      have htotal_rhs : ∫ p in t'..y, |c p| ≤ q - (q - ℓ) / 2 := htotal_int.trans hℓ_rhs
      linarith [hsplit, hzw_pos, hwy_ge, htotal_rhs]
    have ht'z_bound : d * Mε ≤ Mε * ∫ p in t'..z, |c p| := by
      have hsub := hx.abs_sub_le_integral ht'z.le (ht₀t.trans htt')
        (htau₀_le.trans (ht₀t.trans htt'))
      rw [hxt', sub_zero, hxz_eq] at hsub
      refine hsub.trans (hmono_int le_rfl ht'z.le hzy.le fun p hp ↦ ?_)
      have hp_mem := hτ_mem p ⟨hp.1.le, hp.2.trans hzy.le⟩
      have hτp_le_z : τ p ≤ z :=
        (hτ.le_self (hat₀.trans (ht₀t.trans (htt'.trans hp.1.le)))).trans hp.2
      exact hwin_z (τ p) ⟨hp_mem.1, hτp_le_z⟩
    have hcontra : Mε * ∫ p in t'..z, |c p| < d * Mε := calc
      Mε * ∫ p in t'..z, |c p| < Mε * (1 - (q - ℓ) / 2) :=
        mul_lt_mul_of_pos_left hleft_lt hMε_pos
      _ ≤ Mε * d := mul_le_mul_of_nonneg_left (le_max_right _ _) hMε_pos.le
      _ = d * Mε := mul_comm Mε d
    exact lt_irrefl _ (ht'z_bound.trans_lt hcontra)
  intro u hu
  change |x u| ≤ d * M
  rcases hM_nonneg.eq_or_lt with hM0 | hMpos
  · rw [← hM0, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hbd := hε_bound ε hε u hu
    rw [← hM0, max_eq_right hε.le] at hbd
    have hle1 : d * ε ≤ ε := mul_le_of_le_one_left hε.le hd_le
    linarith
  · simpa [M] using hε_bound M hMpos u hu

/-- **Constant-$2$ boundedness criterion**: if `c` is locally integrable on `[a, ∞)`, `τ` is
admissible with delay threshold `(t_ρ, ρ)`, `ρ ≤ t₀`, and `x` is an `ℓ`-rapidly oscillating
solution of `x'(t) + c(t) x(τ(t)) = 0` on `[t₀, ∞)` with `0 ≤ ℓ ≤ 2`, then `x` is bounded on
`[tauMin τ t₀, ∞)`. -/
theorem bounded_of_isRapidlyOscillating {c τ : ℝ → ℝ} {a t_ρ ρ t₀ ℓ : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hℓ_nonneg : 0 ≤ ℓ) (hℓ_le : ℓ ≤ 2)
    (hx_rap : IsRapidlyOscillating c t₀ ℓ x) :
    ∃ C : ℝ, ∀ u ≥ tauMin τ t₀, |x u| ≤ C := by
  obtain ⟨t₁, ht₀t₁, hx_thr⟩ := (isRapidlyOscillating_iff_exists_threshold c t₀ ℓ x).mp hx_rap
  rcases hℓ_le.eq_or_lt with rfl | hℓ_lt
  · have hq : ((2 : ℝ) = 2 ∧ (2 : ℝ) = 2) ∨ (max (2 : ℝ) 1 < 2 ∧ (2 : ℝ) < 2) := Or.inl ⟨rfl, rfl⟩
    refine bounded_of_zero_contraction hτ hρ ht₀ hx.locallyAC.continuousOn
      hx_thr.isOscillatory (T₀ := t₁) (d := max ((2 : ℝ) - 1) (1 - ((2 : ℝ) - 2) / 2))
      (by norm_num) fun t ht_max hτ_two hx_zero u hu ↦
        rapid_oscillation_contraction hc_loc hτ hρ ht₀ hx hℓ_nonneg hx_thr ht₀t₁ hq
          ((le_max_right t₀ t₁).trans ht_max) hτ_two hx_zero u hu
  · let q : ℝ := (max ℓ 1 + 2) / 2
    have hm_lt : max ℓ 1 < 2 := max_lt hℓ_lt (by norm_num)
    have hq : (ℓ = 2 ∧ q = 2) ∨ (max ℓ 1 < q ∧ q < 2) :=
      Or.inr ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
    obtain ⟨_, hd1, _⟩ := rapid_d_bounds hℓ_nonneg hq
    refine bounded_of_zero_contraction hτ hρ ht₀ hx.locallyAC.continuousOn
      hx_thr.isOscillatory (T₀ := t₁) (d := max (q - 1) (1 - (q - ℓ) / 2)) hd1
      fun t ht_max hτ_two hx_zero u hu ↦
        rapid_oscillation_contraction hc_loc hτ hρ ht₀ hx hℓ_nonneg hx_thr ht₀t₁ hq
          ((le_max_right t₀ t₁).trans ht_max) hτ_two hx_zero u hu

/-- **Constant-$2$ asymptotic stability criterion**: if `c` is locally integrable on `[a, ∞)`, `τ`
is admissible with delay threshold `(t_ρ, ρ)`, `ρ ≤ t₀`, and `x` is an `ℓ`-rapidly oscillating
solution of `x'(t) + c(t) x(τ(t)) = 0` on `[t₀, ∞)` with `0 ≤ ℓ < 2`, then `x(t) → 0` as
`t → +∞`. -/
theorem tendsto_zero_of_isRapidlyOscillating {c τ : ℝ → ℝ} {a t_ρ ρ t₀ ℓ : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hℓ_nonneg : 0 ≤ ℓ) (hℓ_lt : ℓ < 2)
    (hx_rap : IsRapidlyOscillating c t₀ ℓ x) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨t₁, ht₀t₁, hx_thr⟩ := (isRapidlyOscillating_iff_exists_threshold c t₀ ℓ x).mp hx_rap
  let q : ℝ := (max ℓ 1 + 2) / 2
  have hm_lt : max ℓ 1 < 2 := max_lt hℓ_lt (by norm_num)
  have hq_gt : max ℓ 1 < q := by dsimp [q]; linarith
  have hq_lt : q < 2 := by dsimp [q]; linarith
  have hq : (ℓ = 2 ∧ q = 2) ∨ (max ℓ 1 < q ∧ q < 2) := Or.inr ⟨hq_gt, hq_lt⟩
  obtain ⟨hd_pos, _, _⟩ := rapid_d_bounds hℓ_nonneg hq
  have hd_lt : max (q - 1) (1 - (q - ℓ) / 2) < 1 := by
    have hℓq : ℓ < q := (le_max_left ℓ 1).trans_lt hq_gt
    exact max_lt (by linarith) (by linarith)
  refine tendsto_zero_of_zero_contraction hτ hρ ht₀ hx.locallyAC.continuousOn
    hx_thr.isOscillatory (T₀ := t₁) hd_pos.le hd_lt fun t ht_max hτ_two hx_zero u hu ↦
      rapid_oscillation_contraction hc_loc hτ hρ ht₀ hx hℓ_nonneg hx_thr ht₀t₁ hq
        ((le_max_right t₀ t₁).trans ht_max) hτ_two hx_zero u hu

end ConstantTwoStability

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma locallyIntegrableOn_of_abs_eq_one {c : ℝ → ℝ} (hm : Measurable c)
    (habs : ∀ t : ℝ, |c t| = 1) (a : ℝ) : LocallyIntegrableOn c (Ici a) volume := by
  refine (locallyIntegrableOn_const (1 : ℝ)).mono hm.aestronglyMeasurable ?_
  filter_upwards with t
  simp [Real.norm_eq_abs, habs t]

private lemma integral_abs_eq_sub_of_abs_eq_one {c : ℝ → ℝ} (habs : ∀ t : ℝ, |c t| = 1)
    (A B : ℝ) : ∫ v in A..B, |c v| = B - A := by
  have hcongr : ∫ v in A..B, |c v| = ∫ _ in A..B, (1 : ℝ) :=
    intervalIntegral.integral_congr fun v _ ↦ habs v
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]

private lemma continuous_of_Icc_cover {f : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (g : ℤ → ℝ → ℝ) (hg_cont : ∀ k : ℤ, Continuous (g k))
    (hf_eq : ∀ k : ℤ, ∀ t ∈ Icc (p * k) (p * k + p), f t = g k t) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro t
  let k : ℤ := ⌊t / p⌋
  by_cases hLeft : t = p * k
  · rw [hLeft, continuousAt_iff_continuous_left_right]
    have hlt_L : p * ((k - 1 : ℤ) : ℝ) < p * k :=
      mul_lt_mul_of_pos_left (by push_cast; linarith) hp
    have heq_L : p * ((k - 1 : ℤ) : ℝ) + p = p * k := by push_cast; ring
    constructor
    · refine (hg_cont (k - 1)).continuousWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Icc_mem_nhdsLE hlt_L] with u hu
        exact hf_eq (k - 1) u ⟨hu.1, heq_L.symm ▸ hu.2⟩
      · exact hf_eq (k - 1) (p * k) ⟨hlt_L.le, heq_L.symm.le⟩
    · refine (hg_cont k).continuousWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Icc_mem_nhdsGE (lt_add_of_pos_right _ hp)] with u hu
        exact hf_eq k u hu
      · exact hf_eq k (p * k) ⟨le_rfl, (lt_add_of_pos_right _ hp).le⟩
  · have h1 : p * k ≤ t := (le_div_iff₀ hp).mp (Int.floor_le (t / p)) |> fun h ↦ by linarith
    have h2 : t < p * k + p := by
      have hk := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (t / p))
      linarith
    refine (hg_cont k).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne h1 (Ne.symm hLeft), h2⟩] with u hu
    exact hf_eq k u ⟨hu.1.le, hu.2.le⟩

/-- Active $1$-halving sawtooth solution $x(t) = 2^{-\lfloor t \rfloor} \min(t - \lfloor t \rfloor,
1 - (t - \lfloor t \rfloor))$. -/
noncomputable def rapidSawtoothDecaySol (t : ℝ) : ℝ :=
  (2 : ℝ) ^ (-⌊t⌋) * min (t - (⌊t⌋ : ℝ)) (1 - (t - (⌊t⌋ : ℝ)))

/-- Definitional unfolding of `ODE.rapidSawtoothDecaySol`. -/
theorem rapidSawtoothDecaySol_def :
    rapidSawtoothDecaySol =
      fun t : ℝ ↦ (2 : ℝ) ^ (-⌊t⌋) * min (t - (⌊t⌋ : ℝ)) (1 - (t - (⌊t⌋ : ℝ))) :=
  rfl

/-- Pointwise evaluation of `ODE.rapidSawtoothDecaySol`. -/
@[simp, grind =]
theorem rapidSawtoothDecaySol_apply (t : ℝ) :
    rapidSawtoothDecaySol t =
      (2 : ℝ) ^ (-⌊t⌋) * min (t - (⌊t⌋ : ℝ)) (1 - (t - (⌊t⌋ : ℝ))) :=
  rfl

/-- $1$-periodic sign-changing coefficient for `ODE.rapidSawtoothDecaySol`: `-1` on `[n, n + 1/2)`
and `1` on `[n + 1/2, n + 1)`. -/
noncomputable def rapidSawtoothDecayCoeff (t : ℝ) : ℝ :=
  if t - (⌊t⌋ : ℝ) < 1 / 2 then -1 else 1

/-- Definitional unfolding of `ODE.rapidSawtoothDecayCoeff`. -/
theorem rapidSawtoothDecayCoeff_def :
    rapidSawtoothDecayCoeff = fun t : ℝ ↦ if t - (⌊t⌋ : ℝ) < 1 / 2 then -1 else 1 :=
  rfl

/-- Pointwise evaluation of `ODE.rapidSawtoothDecayCoeff`. -/
@[simp, grind =]
theorem rapidSawtoothDecayCoeff_apply (t : ℝ) :
    rapidSawtoothDecayCoeff t = if t - (⌊t⌋ : ℝ) < 1 / 2 then -1 else 1 :=
  rfl

/-- Delayed argument `τ(t) = ⌊t⌋ - 1 / 2` for `ODE.rapidSawtoothDecaySol`. -/
noncomputable def rapidSawtoothDecayDelay (t : ℝ) : ℝ :=
  (⌊t⌋ : ℝ) - 1 / 2

/-- Definitional unfolding of `ODE.rapidSawtoothDecayDelay`. -/
theorem rapidSawtoothDecayDelay_def :
    rapidSawtoothDecayDelay = fun t : ℝ ↦ (⌊t⌋ : ℝ) - 1 / 2 :=
  rfl

/-- Pointwise evaluation of `ODE.rapidSawtoothDecayDelay`. -/
@[simp, grind =]
theorem rapidSawtoothDecayDelay_apply (t : ℝ) :
    rapidSawtoothDecayDelay t = (⌊t⌋ : ℝ) - 1 / 2 :=
  rfl

/-- `|rapidSawtoothDecayCoeff t| = 1` everywhere on `ℝ`. -/
theorem abs_rapidSawtoothDecayCoeff (t : ℝ) : |rapidSawtoothDecayCoeff t| = 1 := by
  rw [rapidSawtoothDecayCoeff_apply]
  split_ifs <;> norm_num

private lemma measurable_rapidSawtoothDecayCoeff : Measurable rapidSawtoothDecayCoeff := by
  rw [rapidSawtoothDecayCoeff_def]
  have hm : Measurable (fun t : ℝ ↦ t - (⌊t⌋ : ℝ)) :=
    measurable_id.sub (measurable_from_top.comp Int.measurable_floor)
  exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const

/-- `ODE.rapidSawtoothDecayCoeff` is locally integrable on every ray `[a, ∞)`. -/
theorem locallyIntegrableOn_rapidSawtoothDecayCoeff (a : ℝ) :
    LocallyIntegrableOn rapidSawtoothDecayCoeff (Ici a) volume :=
  locallyIntegrableOn_of_abs_eq_one measurable_rapidSawtoothDecayCoeff
    abs_rapidSawtoothDecayCoeff a

/-- `ODE.rapidSawtoothDecayDelay` is an admissible delay on every ray `[a, ∞)`. -/
theorem isAdmissibleDelay_rapidSawtoothDecayDelay (a : ℝ) :
    IsAdmissibleDelay rapidSawtoothDecayDelay a := by
  refine isAdmissibleDelay_of_measurable
    ((measurable_from_top.comp Int.measurable_floor).sub_const _) ?_ ?_
  · intro t _; rw [rapidSawtoothDecayDelay_apply]; linarith [Int.floor_le t]
  · rw [tendsto_atTop_atTop]
    exact fun M ↦ ⟨M + 3 / 2, fun t ht ↦ by
      rw [rapidSawtoothDecayDelay_apply]; linarith [Int.lt_floor_add_one t]⟩

private lemma rapidSawtoothDecaySol_eq_on_Icc (n : ℤ) {t : ℝ} (ht : t ∈ Icc (n : ℝ) (n + 1)) :
    rapidSawtoothDecaySol t = (2 : ℝ) ^ (-n) * min (t - n) (1 - (t - n)) := by
  rw [rapidSawtoothDecaySol_apply]
  rcases ht.2.lt_or_eq with hlt | rfl
  · rw [Int.floor_eq_iff.mpr ⟨ht.1, hlt⟩]
  · have hfl : ⌊(n : ℝ) + 1⌋ = n + 1 := by
      rw [← Int.cast_one, ← Int.cast_add, Int.floor_intCast]
    rw [hfl]
    simp

private lemma rapidSawtoothDecaySol_int (n : ℤ) : rapidSawtoothDecaySol n = 0 := by
  rw [rapidSawtoothDecaySol_apply, Int.floor_intCast, sub_self]
  simp

private lemma rapidSawtoothDecaySol_int_add_half (n : ℤ) :
    rapidSawtoothDecaySol (n + 1 / 2) = (2 : ℝ) ^ (-(n + 1)) := by
  have hfl : ⌊(n : ℝ) + 1 / 2⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [rapidSawtoothDecaySol_apply, hfl,
    show min ((n : ℝ) + 1 / 2 - n) (1 - ((n : ℝ) + 1 / 2 - n)) = 1 / 2 by norm_num,
    show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; ring

private lemma rapidSawtoothDecaySol_delay (t : ℝ) :
    rapidSawtoothDecaySol (rapidSawtoothDecayDelay t) = (2 : ℝ) ^ (-⌊t⌋) := by
  have hEq : rapidSawtoothDecayDelay t = ((⌊t⌋ - 1 : ℤ) : ℝ) + 1 / 2 := by
    rw [rapidSawtoothDecayDelay_apply]; push_cast; ring
  rw [hEq, rapidSawtoothDecaySol_int_add_half]
  congr 2; ring

private lemma continuous_rapidSawtoothDecaySol : Continuous rapidSawtoothDecaySol := by
  refine continuous_of_Icc_cover zero_lt_one
    (fun n u ↦ (2 : ℝ) ^ (-n) * min (u - n) (1 - (u - n))) ?_ ?_
  · intro n
    exact continuous_const.mul ((continuous_id.sub continuous_const).min
      (continuous_const.sub (continuous_id.sub continuous_const)))
  · intro n t ht
    exact rapidSawtoothDecaySol_eq_on_Icc n (by simpa using ht)

private noncomputable def decayBreakSet : Set ℝ :=
  (fun n : ℤ ↦ (n : ℝ)) '' univ ∪ (fun n : ℤ ↦ (n : ℝ) + 1 / 2) '' univ

private lemma countable_decayBreakSet : decayBreakSet.Countable :=
  (Set.countable_univ.image _).union (Set.countable_univ.image _)

private lemma hasDerivAt_rapidSawtoothDecaySol_off {t : ℝ} (ht : t ∉ decayBreakSet) :
    HasDerivAt rapidSawtoothDecaySol
      (-rapidSawtoothDecayCoeff t * rapidSawtoothDecaySol (rapidSawtoothDecayDelay t)) t := by
  have hne_int : t ≠ (⌊t⌋ : ℝ) := fun h ↦ ht (Or.inl ⟨⌊t⌋, mem_univ _, h.symm⟩)
  have hne_half : t ≠ (⌊t⌋ : ℝ) + 1 / 2 := fun h ↦ ht (Or.inr ⟨⌊t⌋, mem_univ _, h.symm⟩)
  have hgt_int : (⌊t⌋ : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) hne_int.symm
  have hlt_succ : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
  rw [rapidSawtoothDecaySol_delay]
  rcases lt_or_gt_of_ne hne_half with hlt | hgt
  · have hc : rapidSawtoothDecayCoeff t = -1 := by
      rw [rapidSawtoothDecayCoeff_apply]; split_ifs with h <;> linarith
    rw [hc]
    have hder : HasDerivAt (fun u : ℝ ↦ (2 : ℝ) ^ (-⌊t⌋) * (u - ⌊t⌋)) ((2 : ℝ) ^ (-⌊t⌋)) t := by
      simpa using ((hasDerivAt_id t).sub_const (⌊t⌋ : ℝ)).const_mul ((2 : ℝ) ^ (-⌊t⌋))
    have hcongr : rapidSawtoothDecaySol =ᶠ[𝓝 t] fun u ↦ (2 : ℝ) ^ (-⌊t⌋) * (u - ⌊t⌋) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt_int, hlt⟩] with u hu
      rw [rapidSawtoothDecaySol_eq_on_Icc ⌊t⌋ ⟨hu.1.le, by linarith [hu.2]⟩,
        min_eq_left (by linarith [hu.2])]
    simpa using hder.congr_of_eventuallyEq hcongr
  · have hc : rapidSawtoothDecayCoeff t = 1 := by
      rw [rapidSawtoothDecayCoeff_apply]; split_ifs with h <;> linarith
    rw [hc]
    have hder : HasDerivAt (fun u : ℝ ↦ (2 : ℝ) ^ (-⌊t⌋) * (1 - (u - ⌊t⌋)))
        (-(2 : ℝ) ^ (-⌊t⌋)) t := by
      simpa using (((hasDerivAt_id t).sub_const (⌊t⌋ : ℝ)).const_sub (1 : ℝ)).const_mul
        ((2 : ℝ) ^ (-⌊t⌋))
    have hcongr :
        rapidSawtoothDecaySol =ᶠ[𝓝 t] fun u ↦ (2 : ℝ) ^ (-⌊t⌋) * (1 - (u - ⌊t⌋)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, hlt_succ⟩] with u hu
      rw [rapidSawtoothDecaySol_eq_on_Icc ⌊t⌋ ⟨by linarith [hu.1], hu.2.le⟩,
        min_eq_right (by linarith [hu.1])]
    simpa using hder.congr_of_eventuallyEq hcongr

/-- `ODE.rapidSawtoothDecaySol` is locally absolutely continuous on every ray `[b, ∞)`. -/
theorem isLocallyACOnIci_rapidSawtoothDecaySol (b : ℝ) :
    IsLocallyACOnIci rapidSawtoothDecaySol b := by
  refine isLocallyACOnIci_of_hasDerivAt_off_countable_of_intervalIntegrable
    continuous_rapidSawtoothDecaySol.continuousOn countable_decayBreakSet
    (fun _ ht ↦ hasDerivAt_rapidSawtoothDecaySol_off ht.2) ?_
  intro u v _ huv
  have hm : Measurable (fun t ↦ -rapidSawtoothDecayCoeff t *
      rapidSawtoothDecaySol (rapidSawtoothDecayDelay t)) := by
    simp_rw [rapidSawtoothDecaySol_delay]
    exact measurable_rapidSawtoothDecayCoeff.neg.mul
      ((measurable_from_top (f := fun n : ℤ ↦ (2 : ℝ) ^ (-n))).comp Int.measurable_floor)
  refine (intervalIntegrable_const (c := (2 : ℝ) ^ (-⌊u⌋))).mono_fun' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le huv] at ht
  rw [rapidSawtoothDecaySol_delay, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_rapidSawtoothDecayCoeff, one_mul, abs_of_pos (zpow_pos (by norm_num) _)]
  exact zpow_le_zpow_right₀ (by norm_num) (neg_le_neg (Int.floor_mono ht.1.le))

/-- `ODE.rapidSawtoothDecaySol` solves `x'(t) + c(t) x(τ(t)) = 0` on every ray `[t₀, ∞)`. -/
theorem isLinearDelaySolOn_rapidSawtoothDecaySol (t₀ : ℝ) :
    IsLinearDelaySolOn rapidSawtoothDecayCoeff rapidSawtoothDecayDelay t₀
      rapidSawtoothDecaySol := by
  refine ⟨isLocallyACOnIci_rapidSawtoothDecaySol _, ?_⟩
  have hae : ∀ᵐ t ∂volume, t ∉ decayBreakSet :=
    ae_iff.mpr (by simpa using countable_decayBreakSet.measure_zero volume)
  filter_upwards [ae_restrict_of_ae hae] with t ht
  exact hasDerivAt_rapidSawtoothDecaySol_off ht

/-- `ODE.rapidSawtoothDecaySol` is $1$-rapidly oscillating with respect to
`ODE.rapidSawtoothDecayCoeff`. -/
theorem isRapidlyOscillating_rapidSawtoothDecaySol (t₀ : ℝ) :
    IsRapidlyOscillating rapidSawtoothDecayCoeff t₀ 1 rapidSawtoothDecaySol := by
  have hosc : IsOscillatory rapidSawtoothDecaySol := fun T ↦ by
    obtain ⟨n, hn⟩ := exists_int_gt T
    exact ⟨n, hn.le, rapidSawtoothDecaySol_int n⟩
  refine ⟨zero_le_one, hosc, t₀, le_rfl, fun A B _ _ hnozero ↦ ?_⟩
  rw [integral_abs_eq_sub_of_abs_eq_one abs_rapidSawtoothDecayCoeff]
  by_contra hlt
  have hlt' : 1 < B - A := not_le.mp hlt
  let n : ℤ := ⌊A⌋ + 1
  exact hnozero n ⟨by push_cast [n]; exact Int.lt_floor_add_one A,
    by push_cast [n]; linarith [Int.floor_le A]⟩ (rapidSawtoothDecaySol_int n)

/-- `ODE.rapidSawtoothDecaySol` converges to `0` as `t → +∞`. -/
theorem tendsto_rapidSawtoothDecaySol_atTop :
    Tendsto rapidSawtoothDecaySol atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, rapidSawtoothDecaySol_apply, abs_mul,
    abs_of_pos (zpow_pos (by norm_num) _)]
  have hmin_nonneg : 0 ≤ min (t - (⌊t⌋ : ℝ)) (1 - (t - (⌊t⌋ : ℝ))) :=
    le_min (sub_nonneg.mpr (Int.floor_le t)) (by linarith [Int.lt_floor_add_one t])
  have hmin_le : min (t - (⌊t⌋ : ℝ)) (1 - (t - (⌊t⌋ : ℝ))) ≤ 1 :=
    (min_le_left _ _).trans (by linarith [Int.lt_floor_add_one t])
  rw [abs_of_nonneg hmin_nonneg]
  have hN_le : (N : ℤ) ≤ ⌊t⌋ := Int.le_floor.mpr (by exact_mod_cast ht)
  have hzpow : (2 : ℝ) ^ (-⌊t⌋) ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hN_le)
  have hpow : (2 : ℝ) ^ (-(N : ℤ)) = (1 / 2 : ℝ) ^ N := by
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
  calc
    (2 : ℝ) ^ (-⌊t⌋) * min (t - (⌊t⌋ : ℝ)) (1 - (t - (⌊t⌋ : ℝ))) ≤ (2 : ℝ) ^ (-⌊t⌋) * 1 :=
      mul_le_mul_of_nonneg_left hmin_le (zpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (-⌊t⌋) := mul_one _
    _ ≤ (1 / 2 : ℝ) ^ N := hpow ▸ hzpow
    _ < ε := hN

/-- Boundary $2$-periodic sawtooth solution $x_2(t) = \min(r, 2 - r)$ with
$r = t - 2\lfloor t/2 \rfloor$. -/
noncomputable def rapidSawtoothPeriodicSol (t : ℝ) : ℝ :=
  min (t - 2 * (⌊t / 2⌋ : ℝ)) (2 - (t - 2 * (⌊t / 2⌋ : ℝ)))

/-- Definitional unfolding of `ODE.rapidSawtoothPeriodicSol`. -/
theorem rapidSawtoothPeriodicSol_def :
    rapidSawtoothPeriodicSol =
      fun t : ℝ ↦ min (t - 2 * (⌊t / 2⌋ : ℝ)) (2 - (t - 2 * (⌊t / 2⌋ : ℝ))) :=
  rfl

/-- Pointwise evaluation of `ODE.rapidSawtoothPeriodicSol`. -/
@[simp, grind =]
theorem rapidSawtoothPeriodicSol_apply (t : ℝ) :
    rapidSawtoothPeriodicSol t =
      min (t - 2 * (⌊t / 2⌋ : ℝ)) (2 - (t - 2 * (⌊t / 2⌋ : ℝ))) :=
  rfl

/-- $2$-periodic sign-changing coefficient for `ODE.rapidSawtoothPeriodicSol`: `-1` on
`[2k, 2k + 1)` and `1` on `[2k + 1, 2k + 2)`. -/
noncomputable def rapidSawtoothPeriodicCoeff (t : ℝ) : ℝ :=
  if t - 2 * (⌊t / 2⌋ : ℝ) < 1 then -1 else 1

/-- Definitional unfolding of `ODE.rapidSawtoothPeriodicCoeff`. -/
theorem rapidSawtoothPeriodicCoeff_def :
    rapidSawtoothPeriodicCoeff = fun t : ℝ ↦ if t - 2 * (⌊t / 2⌋ : ℝ) < 1 then -1 else 1 :=
  rfl

/-- Pointwise evaluation of `ODE.rapidSawtoothPeriodicCoeff`. -/
@[simp, grind =]
theorem rapidSawtoothPeriodicCoeff_apply (t : ℝ) :
    rapidSawtoothPeriodicCoeff t = if t - 2 * (⌊t / 2⌋ : ℝ) < 1 then -1 else 1 :=
  rfl

/-- $2$-increment-periodic delay for `ODE.rapidSawtoothPeriodicSol`: `2⌊t/2⌋ - 1` on
`[2k, 2k + 1)` and `2⌊t/2⌋ + 1` on `[2k + 1, 2k + 2)`. -/
noncomputable def rapidSawtoothPeriodicDelay (t : ℝ) : ℝ :=
  if t - 2 * (⌊t / 2⌋ : ℝ) < 1 then 2 * (⌊t / 2⌋ : ℝ) - 1 else 2 * (⌊t / 2⌋ : ℝ) + 1

/-- Definitional unfolding of `ODE.rapidSawtoothPeriodicDelay`. -/
theorem rapidSawtoothPeriodicDelay_def :
    rapidSawtoothPeriodicDelay =
      fun t : ℝ ↦
        if t - 2 * (⌊t / 2⌋ : ℝ) < 1 then 2 * (⌊t / 2⌋ : ℝ) - 1 else 2 * (⌊t / 2⌋ : ℝ) + 1 :=
  rfl

/-- Pointwise evaluation of `ODE.rapidSawtoothPeriodicDelay`. -/
@[simp, grind =]
theorem rapidSawtoothPeriodicDelay_apply (t : ℝ) :
    rapidSawtoothPeriodicDelay t =
      if t - 2 * (⌊t / 2⌋ : ℝ) < 1 then 2 * (⌊t / 2⌋ : ℝ) - 1 else 2 * (⌊t / 2⌋ : ℝ) + 1 :=
  rfl

/-- `|rapidSawtoothPeriodicCoeff t| = 1` everywhere on `ℝ`. -/
theorem abs_rapidSawtoothPeriodicCoeff (t : ℝ) : |rapidSawtoothPeriodicCoeff t| = 1 := by
  rw [rapidSawtoothPeriodicCoeff_apply]
  split_ifs <;> norm_num

private lemma measurable_periodic_rem : Measurable (fun t : ℝ ↦ t - 2 * (⌊t / 2⌋ : ℝ)) :=
  measurable_id.sub (measurable_const.mul
    (measurable_from_top.comp (Int.measurable_floor.comp (measurable_id.div_const 2))))

private lemma measurable_rapidSawtoothPeriodicCoeff : Measurable rapidSawtoothPeriodicCoeff := by
  rw [rapidSawtoothPeriodicCoeff_def]
  exact Measurable.ite (measurableSet_lt measurable_periodic_rem measurable_const)
    measurable_const measurable_const

/-- `ODE.rapidSawtoothPeriodicCoeff` is locally integrable on every ray `[a, ∞)`. -/
theorem locallyIntegrableOn_rapidSawtoothPeriodicCoeff (a : ℝ) :
    LocallyIntegrableOn rapidSawtoothPeriodicCoeff (Ici a) volume :=
  locallyIntegrableOn_of_abs_eq_one measurable_rapidSawtoothPeriodicCoeff
    abs_rapidSawtoothPeriodicCoeff a

/-- `ODE.rapidSawtoothPeriodicDelay` is an admissible delay on every ray `[a, ∞)`. -/
theorem isAdmissibleDelay_rapidSawtoothPeriodicDelay (a : ℝ) :
    IsAdmissibleDelay rapidSawtoothPeriodicDelay a := by
  refine isAdmissibleDelay_of_measurable ?_ ?_ ?_
  · rw [rapidSawtoothPeriodicDelay_def]
    have hm_fl : Measurable (fun t : ℝ ↦ (⌊t / 2⌋ : ℝ)) :=
      measurable_from_top.comp (Int.measurable_floor.comp (measurable_id.div_const 2))
    exact Measurable.ite (measurableSet_lt measurable_periodic_rem measurable_const)
      ((measurable_const.mul hm_fl).sub_const 1) ((measurable_const.mul hm_fl).add_const 1)
  · intro t _
    rw [rapidSawtoothPeriodicDelay_apply]
    have hle : 2 * (⌊t / 2⌋ : ℝ) ≤ t := by linarith [Int.floor_le (t / 2)]
    split_ifs <;> linarith
  · rw [tendsto_atTop_atTop]
    refine fun M ↦ ⟨M + 3, fun t ht ↦ ?_⟩
    rw [rapidSawtoothPeriodicDelay_apply]
    have hgt : t - 2 < 2 * (⌊t / 2⌋ : ℝ) := by linarith [Int.lt_floor_add_one (t / 2)]
    split_ifs <;> linarith

private lemma rapidSawtoothPeriodicSol_eq_on_Icc (k : ℤ) {t : ℝ}
    (ht : t ∈ Icc (2 * (k : ℝ)) (2 * k + 2)) :
    rapidSawtoothPeriodicSol t = min (t - 2 * k) (2 - (t - 2 * k)) := by
  rw [rapidSawtoothPeriodicSol_apply]
  rcases ht.2.lt_or_eq with hlt | rfl
  · have hfl : ⌊t / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [ht.1], by linarith⟩
    rw [hfl]
  · have hfl : ⌊(2 * (k : ℝ) + 2) / 2⌋ = k + 1 := by
      rw [show (2 * (k : ℝ) + 2) / 2 = ((k + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
    rw [hfl]
    have h0 : 2 * (k : ℝ) + 2 - 2 * ((k + 1 : ℤ) : ℝ) = 0 := by push_cast; ring
    have h1 : 2 * (k : ℝ) + 2 - 2 * (k : ℝ) = 2 := by ring
    rw [h0, h1]
    norm_num

private lemma rapidSawtoothPeriodicSol_even (k : ℤ) :
    rapidSawtoothPeriodicSol (2 * k) = 0 := by
  rw [rapidSawtoothPeriodicSol_eq_on_Icc k ⟨le_rfl, by linarith⟩, sub_self]
  simp

private lemma rapidSawtoothPeriodicSol_odd (k : ℤ) :
    rapidSawtoothPeriodicSol (2 * k + 1) = 1 := by
  rw [rapidSawtoothPeriodicSol_eq_on_Icc k ⟨by linarith, by linarith⟩]
  norm_num

private lemma rapidSawtoothPeriodicSol_delay (t : ℝ) :
    rapidSawtoothPeriodicSol (rapidSawtoothPeriodicDelay t) = 1 := by
  rw [rapidSawtoothPeriodicDelay_apply]
  split_ifs
  · have hEq : 2 * (⌊t / 2⌋ : ℝ) - 1 = 2 * ((⌊t / 2⌋ - 1 : ℤ) : ℝ) + 1 := by push_cast; ring
    rw [hEq, rapidSawtoothPeriodicSol_odd]
  · exact rapidSawtoothPeriodicSol_odd ⌊t / 2⌋

private lemma continuous_rapidSawtoothPeriodicSol : Continuous rapidSawtoothPeriodicSol := by
  refine continuous_of_Icc_cover (by norm_num : (0 : ℝ) < 2)
    (fun k u ↦ min (u - 2 * k) (2 - (u - 2 * k))) ?_ ?_
  · intro k
    exact (continuous_id.sub continuous_const).min
      (continuous_const.sub (continuous_id.sub continuous_const))
  · intro k t ht
    exact rapidSawtoothPeriodicSol_eq_on_Icc k ht

private noncomputable def periodicBreakSet : Set ℝ :=
  (fun k : ℤ ↦ 2 * (k : ℝ)) '' univ ∪ (fun k : ℤ ↦ 2 * (k : ℝ) + 1) '' univ

private lemma countable_periodicBreakSet : periodicBreakSet.Countable :=
  (Set.countable_univ.image _).union (Set.countable_univ.image _)

private lemma hasDerivAt_rapidSawtoothPeriodicSol_off {t : ℝ} (ht : t ∉ periodicBreakSet) :
    HasDerivAt rapidSawtoothPeriodicSol
      (-rapidSawtoothPeriodicCoeff t *
        rapidSawtoothPeriodicSol (rapidSawtoothPeriodicDelay t)) t := by
  have hne_even : t ≠ 2 * (⌊t / 2⌋ : ℝ) := fun h ↦ ht (Or.inl ⟨⌊t / 2⌋, mem_univ _, h.symm⟩)
  have hne_odd : t ≠ 2 * (⌊t / 2⌋ : ℝ) + 1 := fun h ↦ ht (Or.inr ⟨⌊t / 2⌋, mem_univ _, h.symm⟩)
  have hgt_even : 2 * (⌊t / 2⌋ : ℝ) < t :=
    lt_of_le_of_ne (by linarith [Int.floor_le (t / 2)]) hne_even.symm
  have hlt_next : t < 2 * (⌊t / 2⌋ : ℝ) + 2 := by linarith [Int.lt_floor_add_one (t / 2)]
  rw [rapidSawtoothPeriodicSol_delay, mul_one]
  rcases lt_or_gt_of_ne hne_odd with hlt | hgt
  · have hc : rapidSawtoothPeriodicCoeff t = -1 := by
      rw [rapidSawtoothPeriodicCoeff_apply]; split_ifs <;> linarith
    rw [hc, neg_neg]
    have hder : HasDerivAt (fun u : ℝ ↦ u - 2 * (⌊t / 2⌋ : ℝ)) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (2 * (⌊t / 2⌋ : ℝ))
    have hcongr : rapidSawtoothPeriodicSol =ᶠ[𝓝 t] fun u ↦ u - 2 * (⌊t / 2⌋ : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt_even, hlt⟩] with u hu
      rw [rapidSawtoothPeriodicSol_eq_on_Icc ⌊t / 2⌋ ⟨hu.1.le, by linarith [hu.2]⟩,
        min_eq_left (by linarith [hu.2])]
    exact hder.congr_of_eventuallyEq hcongr
  · have hc : rapidSawtoothPeriodicCoeff t = 1 := by
      rw [rapidSawtoothPeriodicCoeff_apply]; split_ifs <;> linarith
    rw [hc]
    have hder : HasDerivAt (fun u : ℝ ↦ 2 - (u - 2 * (⌊t / 2⌋ : ℝ))) (-1) t := by
      simpa using ((hasDerivAt_id t).sub_const (2 * (⌊t / 2⌋ : ℝ))).const_sub (2 : ℝ)
    have hcongr : rapidSawtoothPeriodicSol =ᶠ[𝓝 t] fun u ↦ 2 - (u - 2 * (⌊t / 2⌋ : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, hlt_next⟩] with u hu
      rw [rapidSawtoothPeriodicSol_eq_on_Icc ⌊t / 2⌋ ⟨by linarith [hu.1], hu.2.le⟩,
        min_eq_right (by linarith [hu.1])]
    exact hder.congr_of_eventuallyEq hcongr

/-- `ODE.rapidSawtoothPeriodicSol` is locally absolutely continuous on every ray `[b, ∞)`. -/
theorem isLocallyACOnIci_rapidSawtoothPeriodicSol (b : ℝ) :
    IsLocallyACOnIci rapidSawtoothPeriodicSol b := by
  refine isLocallyACOnIci_of_hasDerivAt_off_countable_of_intervalIntegrable
    continuous_rapidSawtoothPeriodicSol.continuousOn countable_periodicBreakSet
    (fun _ ht ↦ hasDerivAt_rapidSawtoothPeriodicSol_off ht.2) ?_
  intro u v _ _
  have hm : Measurable (fun t ↦ -rapidSawtoothPeriodicCoeff t *
      rapidSawtoothPeriodicSol (rapidSawtoothPeriodicDelay t)) := by
    simp_rw [rapidSawtoothPeriodicSol_delay, mul_one]
    exact measurable_rapidSawtoothPeriodicCoeff.neg
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hm.aestronglyMeasurable ?_
  filter_upwards with t
  rw [rapidSawtoothPeriodicSol_delay, mul_one, Real.norm_eq_abs, abs_neg,
    abs_rapidSawtoothPeriodicCoeff]

/-- `ODE.rapidSawtoothPeriodicSol` solves `x'(t) + c₂(t) x(τ₂(t)) = 0` on every ray `[t₀, ∞)`. -/
theorem isLinearDelaySolOn_rapidSawtoothPeriodicSol (t₀ : ℝ) :
    IsLinearDelaySolOn rapidSawtoothPeriodicCoeff rapidSawtoothPeriodicDelay t₀
      rapidSawtoothPeriodicSol := by
  refine ⟨isLocallyACOnIci_rapidSawtoothPeriodicSol _, ?_⟩
  have hae : ∀ᵐ t ∂volume, t ∉ periodicBreakSet :=
    ae_iff.mpr (by simpa using countable_periodicBreakSet.measure_zero volume)
  filter_upwards [ae_restrict_of_ae hae] with t ht
  exact hasDerivAt_rapidSawtoothPeriodicSol_off ht

/-- `ODE.rapidSawtoothPeriodicSol` is $2$-rapidly oscillating with respect to
`ODE.rapidSawtoothPeriodicCoeff`. -/
theorem isRapidlyOscillating_rapidSawtoothPeriodicSol (t₀ : ℝ) :
    IsRapidlyOscillating rapidSawtoothPeriodicCoeff t₀ 2 rapidSawtoothPeriodicSol := by
  have hosc : IsOscillatory rapidSawtoothPeriodicSol := fun T ↦ by
    obtain ⟨k, hk⟩ := exists_int_gt (T / 2)
    exact ⟨2 * k, by linarith, rapidSawtoothPeriodicSol_even k⟩
  refine ⟨by norm_num, hosc, t₀, le_rfl, fun A B _ _ hnozero ↦ ?_⟩
  rw [integral_abs_eq_sub_of_abs_eq_one abs_rapidSawtoothPeriodicCoeff]
  by_contra hlt
  have hlt' : 2 < B - A := not_le.mp hlt
  let k : ℤ := ⌊A / 2⌋ + 1
  exact hnozero (2 * k) ⟨by push_cast [k]; linarith [Int.lt_floor_add_one (A / 2)],
    by push_cast [k]; linarith [Int.floor_le (A / 2)]⟩ (rapidSawtoothPeriodicSol_even k)

/-- `ODE.rapidSawtoothPeriodicSol` does not converge to `0` as `t → +∞`, demonstrating sharpness
of `ℓ < 2` in `ODE.tendsto_zero_of_isRapidlyOscillating`. -/
theorem not_tendsto_rapidSawtoothPeriodicSol_atTop :
    ¬ Tendsto rapidSawtoothPeriodicSol atTop (𝓝 0) := by
  intro htend
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨M, hM⟩ := htend (1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := exists_int_gt (M / 2)
  have hdist := hM (2 * (k : ℝ) + 1) (by linarith)
  rw [rapidSawtoothPeriodicSol_odd k, Real.dist_eq, sub_zero, abs_one] at hdist
  norm_num at hdist

/-- Negative witness: `Real.sin` is not `ℓ`-rapidly oscillating with respect to `c ≡ 1` for any
`ℓ < π`. -/
theorem not_isRapidlyOscillating_sin (t₀ : ℝ) {ℓ : ℝ} (hℓ : ℓ < Real.pi) :
    ¬ IsRapidlyOscillating (1 : ℝ → ℝ) t₀ ℓ Real.sin := by
  intro hrap
  obtain ⟨t₁, _, hthr⟩ :=
    (isRapidlyOscillating_iff_exists_threshold (1 : ℝ → ℝ) t₀ ℓ Real.sin).mp hrap
  obtain ⟨k, hk⟩ := exists_nat_gt (t₁ / (2 * Real.pi))
  let A : ℝ := k * (2 * Real.pi)
  have hA : t₁ ≤ A := ((div_lt_iff₀ (by positivity)).mp hk).le
  have hnozero : ∀ v ∈ Ioo A (A + Real.pi), Real.sin v ≠ 0 := by
    intro v hv
    rw [← Real.sin_sub_nat_mul_two_pi v k]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hv.1]) (by linarith [hv.2])).ne'
  have hint := hthr.integral_le hA (lt_add_of_pos_right A Real.pi_pos) hnozero
  have hcalc := integral_abs_eq_sub_of_abs_eq_one (c := (1 : ℝ → ℝ)) (fun _ ↦ by simp)
    A (A + Real.pi)
  linarith

end Witnesses

end ODE
