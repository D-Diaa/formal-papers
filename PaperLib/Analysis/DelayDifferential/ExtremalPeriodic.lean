/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.DelayDifferential.LambdaFunction
public import PaperLib.Analysis.DelayDifferential.RapidOscillation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extremal Periodic Witnesses for Linear Delay Differential Equations

Explicit extremal periodic and antiperiodic solutions, coefficients, and delays demonstrating the
sharpness of the $(\Lambda(s), s)$ stability boundary and exponential decay criteria for linear
delay differential equations $x'(t) + c(t) x(\tau(t)) = 0$.

## Main declarations

* Part (i) — Extremal $\Lambda(s)$-periodic family ($s \in [1, 2]$): `ODE.extremalPeriodicSol`,
  `ODE.extremalPeriodicSol_def`, `ODE.extremalPeriodicSol_apply`,
  `ODE.extremalPeriodicSol_of_mem_left`, `ODE.extremalPeriodicSol_of_mem_right`,
  `ODE.extremalPeriodicSol_add_period`, `ODE.extremalPeriodicSol_abs_le_one`,
  `ODE.continuous_extremalPeriodicSol`, `ODE.isLocallyACOnIci_extremalPeriodicSol`,
  `ODE.isOscillatory_extremalPeriodicSol`, `ODE.not_tendsto_zero_extremalPeriodicSol`,
  `ODE.extremalPeriodicCoeff`, `ODE.extremalPeriodicCoeff_def`, `ODE.extremalPeriodicCoeff_apply`,
  `ODE.abs_extremalPeriodicCoeff`, `ODE.locallyIntegrableOn_extremalPeriodicCoeff`,
  `ODE.extremalPeriodicDelay`, `ODE.extremalPeriodicDelay_def`, `ODE.extremalPeriodicDelay_apply`,
  `ODE.extremalPeriodicDelay_add_period`, `ODE.monotone_extremalPeriodicDelay`,
  `ODE.tauMin_extremalPeriodicDelay`, `ODE.isAdmissibleDelay_extremalPeriodicDelay`,
  `ODE.hasDelayThreshold_extremalPeriodicDelay`, `ODE.sSup_integral_extremalPeriodicDelay`,
  `ODE.isLinearDelaySolOn_extremalPeriodicSol`, `ODE.isRapidlyOscillating_extremalPeriodicSol`,
  `ODE.tauMin_extremalPeriodicDelay_two_odd`.
* Part (ii) — Antiperiodic family ($s \in [1, 2]$) and Lillo's profile:
  `ODE.antiperiodicExtremalSol`, `ODE.antiperiodicExtremalSol_def`,
  `ODE.antiperiodicExtremalSol_apply`, `ODE.antiperiodicExtremalSol_add_period`,
  `ODE.antiperiodicExtremalSol_add_two_period`, `ODE.abs_antiperiodicExtremalSol`,
  `ODE.continuous_antiperiodicExtremalSol`, `ODE.isLocallyACOnIci_antiperiodicExtremalSol`,
  `ODE.isOscillatory_antiperiodicExtremalSol`, `ODE.not_tendsto_zero_antiperiodicExtremalSol`,
  `ODE.antiperiodicExtremalDelay`, `ODE.antiperiodicExtremalDelay_def`,
  `ODE.antiperiodicExtremalDelay_apply`, `ODE.antiperiodicExtremalDelay_add_period`,
  `ODE.sub_antiperiodicExtremalDelay_mem`, `ODE.isAdmissibleDelay_antiperiodicExtremalDelay`,
  `ODE.tauMin_antiperiodicExtremalDelay_bounds`, `ODE.hasDelayThreshold_antiperiodicExtremalDelay`,
  `ODE.sSup_integral_antiperiodicExtremalDelay`, `ODE.antiperiodicExtremalDelay_uniform_bounds`,
  `ODE.isLinearDelaySolOn_antiperiodicExtremalSol`,
  `ODE.isRapidlyOscillating_antiperiodicExtremalSol`, `ODE.lilloExtremalSol`,
  `ODE.lilloExtremalSol_def`, `ODE.lilloExtremalSol_apply`, `ODE.lilloExtremalSol_of_mem_left`,
  `ODE.lilloExtremalSol_of_mem_mid`, `ODE.lilloExtremalSol_of_mem_right`,
  `ODE.lilloExtremalSol_eq_integral_mid`, `ODE.lilloExtremalSol_add_one_eq_antiperiodic`,
  `ODE.isOscillatory_lilloExtremalSol`, `ODE.not_tendsto_zero_lilloExtremalSol`,
  `ODE.lilloExtremalDelay`, `ODE.lilloExtremalDelay_def`, `ODE.lilloExtremalDelay_apply`,
  `ODE.isAdmissibleDelay_lilloExtremalDelay`, `ODE.hasDelayThreshold_lilloExtremalDelay`,
  `ODE.isLinearDelaySolOn_lilloExtremalSol`, `ODE.sSup_integral_lilloExtremalDelay`,
  `ODE.isRapidlyOscillating_lilloExtremalSol`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### 1. Shared Periodic, Antiperiodic, AC, and Integral Helpers -/

section Helpers

private lemma measurable_floor_div (P : ℝ) : Measurable (fun t : ℝ ↦ (⌊t / P⌋ : ℝ)) :=
  measurable_from_top.comp (Int.measurable_floor.comp (measurable_id.div_const P))

private lemma measurable_rem (P : ℝ) : Measurable (fun t : ℝ ↦ t - P * (⌊t / P⌋ : ℝ)) :=
  measurable_id.sub ((measurable_floor_div P).const_mul P)

private lemma measurable_incr_periodic {P : ℝ} {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun t : ℝ ↦ P * (⌊t / P⌋ : ℝ) + g (t - P * (⌊t / P⌋ : ℝ))) :=
  ((measurable_floor_div P).const_mul P).add (hg.comp (measurable_rem P))

private lemma rem_mem_Ico {P : ℝ} (hP : 0 < P) (t : ℝ) : t - P * (⌊t / P⌋ : ℝ) ∈ Ico 0 P :=
  ⟨sub_nonneg.mpr (by linarith [(le_div_iff₀ hP).mp (Int.floor_le (t / P))]),
    by linarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one (t / P))]⟩

private lemma floor_div_eq_zero {P u : ℝ} (hP : 0 < P) (hu0 : 0 ≤ u) (hu1 : u < P) :
    ⌊u / P⌋ = 0 :=
  Int.floor_eq_iff.mpr ⟨by simp [div_nonneg hu0 hP.le], by simp [(div_lt_one hP).mpr hu1]⟩

private lemma floor_add_mul_div_ne {P : ℝ} (hP : P ≠ 0) (t : ℝ) (n : ℤ) :
    ⌊(t + P * n) / P⌋ = ⌊t / P⌋ + n := by
  rw [show (t + P * (n : ℝ)) / P = t / P + n by field_simp [hP], Int.floor_add_intCast]

private lemma rem_add_mul_ne {P : ℝ} (hP : P ≠ 0) (t : ℝ) (n : ℤ) :
    (t + P * n) - P * (⌊(t + P * n) / P⌋ : ℝ) = t - P * (⌊t / P⌋ : ℝ) := by
  rw [floor_add_mul_div_ne hP]; push_cast; ring

private lemma periodic_of_rem {P : ℝ} (g : ℝ → ℝ) (t : ℝ) (n : ℤ) :
    g ((t + P * n) - P * (⌊(t + P * n) / P⌋ : ℝ)) = g (t - P * (⌊t / P⌋ : ℝ)) := by
  by_cases hP : P = 0; · simp only [hP, zero_mul, add_zero]
  · rw [rem_add_mul_ne hP]

private lemma incr_periodic_of_rem {P : ℝ} (g : ℝ → ℝ) (t : ℝ) (n : ℤ) :
    P * (⌊(t + P * n) / P⌋ : ℝ) + g ((t + P * n) - P * (⌊(t + P * n) / P⌋ : ℝ)) =
      P * (⌊t / P⌋ : ℝ) + g (t - P * (⌊t / P⌋ : ℝ)) + P * n := by
  by_cases hP : P = 0; · simp only [hP, zero_mul, add_zero]
  · rw [rem_add_mul_ne hP, floor_add_mul_div_ne hP]; push_cast; ring

private lemma antiperiodic_of_rem {P : ℝ} (hP : P ≠ 0) (g : ℝ → ℝ) (t : ℝ) (n : ℤ) :
    (-1 : ℝ) ^ ⌊(t + P * n) / P⌋ * g ((t + P * n) - P * (⌊(t + P * n) / P⌋ : ℝ)) =
      (-1 : ℝ) ^ n * ((-1 : ℝ) ^ ⌊t / P⌋ * g (t - P * (⌊t / P⌋ : ℝ))) := by
  rw [rem_add_mul_ne hP, floor_add_mul_div_ne hP, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring

private lemma locallyIntegrableOn_of_abs_le_one {c : ℝ → ℝ} (hm : Measurable c)
    (habs : ∀ t : ℝ, |c t| ≤ 1) (a : ℝ) : LocallyIntegrableOn c (Ici a) volume :=
  (locallyIntegrableOn_const (1 : ℝ)).mono hm.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ by simp [Real.norm_eq_abs, habs t])

private lemma continuous_of_twisted_periodic_Icc {f : ℝ → ℝ} {P σ : ℝ} (hP : 0 < P)
    (hf_cont : ContinuousOn f (Icc 0 P))
    (hf_mul : ∀ (t : ℝ) (n : ℤ), f (t + P * n) = σ ^ n * f t) : Continuous f := by
  have hn : ∀ n : ℤ, ContinuousOn f (Icc (P * n) (P * ((n + 1 : ℤ) : ℝ))) := fun n ↦
    ((continuousOn_const (c := σ ^ n)).mul (hf_cont.comp
      (continuous_sub_right (P * (n : ℝ))).continuousOn fun t ht ↦ by
        push_cast at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).congr
      fun t _ ↦ by have h1 := hf_mul (t - P * n) n; rwa [sub_add_cancel] at h1
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  let n : ℤ := ⌊t / P⌋; have hrem := rem_mem_Ico hP t
  have h1 : ContinuousOn f (Icc (P * ((n - 1 : ℤ) : ℝ)) (P * n)) := by
    simpa [sub_add_cancel] using hn (n - 1)
  have hn1 : ((n - 1 : ℤ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
  have hn2 : (n : ℝ) ≤ ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
  have hbig : ContinuousOn f (Icc (P * ((n - 1 : ℤ) : ℝ)) (P * ((n + 1 : ℤ) : ℝ))) := by
    rw [← Icc_union_Icc_eq_Icc (mul_le_mul_of_nonneg_left hn1 hP.le)
      (mul_le_mul_of_nonneg_left hn2 hP.le)]
    exact h1.union_of_isClosed (hn n) isClosed_Icc isClosed_Icc
  exact hbig.continuousAt (Icc_mem_nhds (by push_cast; linarith [hrem.1])
    (by push_cast; linarith [hrem.2]))

private lemma countable_period_shifts (P : ℝ) {S₀ : Set ℝ} (hS₀ : S₀.Countable) :
    ({v : ℝ | ∃ n : ℤ, v = P * n} ∪ {v : ℝ | ∃ n : ℤ, ∃ r ∈ S₀, v = P * n + r}).Countable :=
  ((countable_range fun n : ℤ ↦ P * (n : ℝ)).mono (by rintro v ⟨n, rfl⟩; exact ⟨n, rfl⟩)).union
    ((countable_iUnion fun n : ℤ ↦ hS₀.image (fun r : ℝ ↦ P * n + r)).mono (by
      rintro v ⟨n, r, hr, rfl⟩; exact mem_iUnion.mpr ⟨n, r, hr, rfl⟩))

private lemma hasDerivAt_of_twisted_periodic {c τ x : ℝ → ℝ} {P σ : ℝ} {S₀ : Set ℝ}
    (hP : 0 < P) (hx_mul : ∀ (t : ℝ) (n : ℤ), x (t + P * n) = σ ^ n * x t)
    (hc_mul : ∀ (t : ℝ) (n : ℤ), c (t + P * n) = c t)
    (hτ_mul : ∀ (t : ℝ) (n : ℤ), τ (t + P * n) = τ t + P * n)
    (hx_deriv : ∀ u ∈ Ioo 0 P \ S₀, HasDerivAt x (-c u * x (τ u)) u) {t : ℝ}
    (ht_not : t ∉ {v : ℝ | ∃ n : ℤ, v = P * n} ∪
      {v : ℝ | ∃ n : ℤ, ∃ r ∈ S₀, v = P * n + r}) : HasDerivAt x (-c t * x (τ t)) t := by
  let n : ℤ := ⌊t / P⌋; let u : ℝ := t - P * n; have hrem := rem_mem_Ico hP t
  have hu_pos : 0 < u := lt_of_le_of_ne hrem.1 fun h0 ↦
    ht_not (Or.inl ⟨n, by dsimp only [u] at h0; linarith⟩)
  have hu_not : u ∉ S₀ := fun huS ↦ ht_not (Or.inr ⟨n, u, huS, by dsimp only [u]; ring⟩)
  have hd_shift : HasDerivAt (fun v : ℝ ↦ σ ^ n * x (v - P * n)) (σ ^ n * (-c u * x (τ u))) t :=
    (((hx_deriv u ⟨⟨hu_pos, hrem.2⟩, hu_not⟩).comp t
      ((hasDerivAt_id' t).sub_const (P * (n : ℝ)))).const_mul (σ ^ n)).congr_deriv (by ring)
  have hmem : t ∈ Ioo (P * (n : ℝ)) (P * (n : ℝ) + P) :=
    ⟨by dsimp only [u] at hu_pos; linarith, by dsimp only [n]; linarith [hrem.2]⟩
  have hev : x =ᶠ[𝓝 t] fun v : ℝ ↦ σ ^ n * x (v - P * n) := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with v _
    have hv_eq := hx_mul (v - P * n) n; rwa [sub_add_cancel] at hv_eq
  have heq_d : σ ^ n * (-c u * x (τ u)) = -c t * x (τ t) := by
    rw [show t = u + P * n by dsimp only [u]; ring, hc_mul u n, hτ_mul u n, hx_mul (τ u) n]; ring
  exact (hd_shift.congr_of_eventuallyEq hev).congr_deriv heq_d

private lemma isLocallyACOnIci_and_isLinearDelaySolOn_of_bound {c τ x : ℝ → ℝ} {B : Set ℝ}
    (hx_cont : Continuous x) (hx_bd : ∀ t : ℝ, |x t| ≤ 1)
    (hc_meas : Measurable c) (hc_bd : ∀ t : ℝ, |c t| ≤ 1) (hτ_meas : Measurable τ)
    (hB : B.Countable) (hderiv : ∀ t ∉ B, HasDerivAt x (-c t * x (τ t)) t) :
    (∀ b : ℝ, IsLocallyACOnIci x b) ∧ (∀ t₀ : ℝ, IsLinearDelaySolOn c τ t₀ x) := by
  have hx_ac : ∀ b : ℝ, IsLocallyACOnIci x b := fun b ↦
    isLocallyACOnIci_of_hasDerivAt_off_countable_of_intervalIntegrable hx_cont.continuousOn hB
      (fun t ht ↦ hderiv t ht.2) fun _ _ _ _ ↦ (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
        (hc_meas.neg.mul (hx_cont.measurable.comp hτ_meas)).aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_neg]
          nlinarith [hc_bd t, hx_bd (τ t), abs_nonneg (c t), abs_nonneg (x (τ t))])
  refine ⟨hx_ac, fun t₀ ↦ ⟨hx_ac (tauMin τ t₀), ?_⟩⟩
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (hB.measure_zero volume))] with t ht
  exact hderiv t ht

private lemma monotone_of_incr_periodic {P a : ℝ} {g : ℝ → ℝ} (hP : 0 < P)
    (hg_lb : ∀ u ∈ Ico 0 P, a ≤ g u) (hg_ub : ∀ u ∈ Ico 0 P, g u ≤ a + P)
    (hg_mono : MonotoneOn g (Ico 0 P)) :
    Monotone (fun t : ℝ ↦ P * (⌊t / P⌋ : ℝ) + g (t - P * (⌊t / P⌋ : ℝ))) := by
  intro s t hst; let ns : ℤ := ⌊s / P⌋; let nt : ℤ := ⌊t / P⌋
  have hs_mem := rem_mem_Ico hP s; have ht_mem := rem_mem_Ico hP t
  rcases (Int.floor_mono (div_le_div_of_nonneg_right hst hP.le)).eq_or_lt with hEq | hlt
  · exact add_le_add (by rw [hEq]) (hg_mono hs_mem ht_mem (by rw [hEq]; linarith))
  · have hstep : (ns : ℝ) + 1 ≤ nt := by exact_mod_cast Int.add_one_le_of_lt hlt
    nlinarith [hg_ub (s - P * ns) hs_mem, hg_lb (t - P * nt) ht_mem]

private lemma tauMin_of_monotone {τ : ℝ → ℝ} (hτ : Monotone τ) (t : ℝ) : tauMin τ t = τ t :=
  le_antisymm (tauMin_le_apply ⟨_, fun _ ⟨_, hv, hEq⟩ ↦ hEq ▸ hτ hv⟩ le_rfl)
    (le_tauMin fun _ hv ↦ hτ hv)

private lemma isOscillatory_of_period_zero {x : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (hzero : ∀ k : ℤ, x (P * k) = 0) : IsOscillatory x := fun T ↦ by
  obtain ⟨k, hk⟩ := exists_int_gt (T / P)
  exact ⟨P * k, by linarith [(div_lt_iff₀ hP).mp hk], hzero k⟩

private lemma not_tendsto_zero_of_abs_seq {x : ℝ → ℝ} {P a : ℝ} (hP : 0 < P)
    (hx : ∀ n : ℕ, |x (a + P * n)| = 1) : ¬ Tendsto x atTop (𝓝 0) := by
  intro htend; obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt ((T - a) / P)
  have hd := hT (a + P * n) (by linarith [(div_lt_iff₀ hP).mp hn])
  rw [Real.dist_eq, sub_zero, hx n] at hd; norm_num at hd

private lemma isRapidlyOscillating_of_period_zero_integral {c x : ℝ → ℝ} {P ℓ : ℝ} (hP : 0 < P)
    (hℓ : 0 ≤ ℓ) (hzero : ∀ k : ℤ, x (P * k) = 0)
    (hint_le : ∀ k : ℤ, ∀ A B : ℝ, P * k ≤ A → A < B → B ≤ P * ((k + 1 : ℤ) : ℝ) →
      ∫ z in A..B, |c z| ≤ ℓ) (t₀ : ℝ) : IsRapidlyOscillating c t₀ ℓ x := by
  refine ⟨hℓ, isOscillatory_of_period_zero hP hzero, t₀, le_rfl, fun A B _ hAB hnozero ↦ ?_⟩
  let k : ℤ := ⌊A / P⌋
  have h1 : P * k ≤ A := by linarith [(le_div_iff₀ hP).mp (Int.floor_le (A / P))]
  have h2 : A < P * ((k + 1 : ℤ) : ℝ) := by
    push_cast; linarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one (A / P))]
  have h3 : B ≤ P * ((k + 1 : ℤ) : ℝ) := by
    by_contra hnot; exact hnozero (P * ((k + 1 : ℤ) : ℝ)) ⟨h2, not_le.mp hnot⟩ (hzero (k + 1))
  exact hint_le k A B h1 hAB h3

private lemma hasDelayThreshold_of_sub_le_tauMin {τ : ℝ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hmin : ∀ t : ℝ, t - σ ≤ tauMin τ t) : HasDelayThreshold τ 0 (σ + 1) (2 * σ + 3) := by
  have h1 := hmin (σ + 1); have h2 := hmin (2 * σ + 2); rw [hasDelayThreshold_zero_iff]
  have hmem : 2 * σ + 2 ∈ {t : ℝ | 0 < t ∧ σ + 1 < tauMin τ t} := ⟨by linarith, by linarith⟩
  refine ⟨by linarith, by linarith, ⟨2 * σ + 2, hmem⟩, ?_⟩
  have hinf := csInf_le (⟨0, fun _ ht ↦ ht.1.le⟩ :
    BddBelow {t : ℝ | 0 < t ∧ σ + 1 < tauMin τ t}) hmem; linarith

private lemma csSup_eq_of_le_of_forall_sub_lt {f : ℝ → ℝ} {ρ M : ℝ}
    (hle : ∀ t ≥ ρ, f t ≤ M) (happrox : ∀ ε > 0, ∃ t ≥ ρ, M - ε < f t) :
    BddAbove (f '' Ici ρ) ∧ sSup (f '' Ici ρ) = M := by
  have hbdd : BddAbove (f '' Ici ρ) := ⟨M, fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ hle t ht⟩
  refine ⟨hbdd, le_antisymm (csSup_le ⟨f ρ, ρ, le_rfl, rfl⟩ fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ hle t ht) ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; obtain ⟨t, ht, hlt⟩ := happrox ε hε
  linarith [le_csSup hbdd ⟨t, ht, rfl⟩]

private lemma integral_abs_eq_sub_of_abs_eq_one {c : ℝ → ℝ} (habs : ∀ t : ℝ, |c t| = 1)
    (A B : ℝ) : ∫ v in A..B, |c v| = B - A := by
  rw [intervalIntegral.integral_congr (f := fun v ↦ |c v|) (g := fun _ ↦ (1 : ℝ))
    fun v _ ↦ habs v, intervalIntegral.integral_const, smul_eq_mul, mul_one]

end Helpers

/-! ### 2. Part (i): Extremal $\Lambda(s)$-Periodic Solutions (`s ∈ [1, 2]`) -/

section ExtremalPeriodic

/-- The $\Lambda(s)$-periodic extremal solution $x_s$ on $\mathbb{R}$, equal to $\psi_s(u)$ on
$[0, \Lambda(s) - 1]$ and $\Lambda(s) - u$ on $[\Lambda(s) - 1, \Lambda(s)]$. -/
noncomputable def extremalPeriodicSol (s t : ℝ) : ℝ :=
  let P := stabilityLambda s; let u := t - P * ⌊t / P⌋
  if u ≤ P - 1 then stabilityPsi s u else P - u

/-- Definitional unfolding of `ODE.extremalPeriodicSol`. -/
theorem extremalPeriodicSol_def : extremalPeriodicSol = fun s t ↦
    let P := stabilityLambda s; let u := t - P * ⌊t / P⌋
    if u ≤ P - 1 then stabilityPsi s u else P - u := rfl

/-- Pointwise evaluation of `ODE.extremalPeriodicSol`. -/
@[simp, grind =] theorem extremalPeriodicSol_apply (s t : ℝ) : extremalPeriodicSol s t =
    if t - stabilityLambda s * ⌊t / stabilityLambda s⌋ ≤ stabilityLambda s - 1
    then stabilityPsi s (t - stabilityLambda s * ⌊t / stabilityLambda s⌋)
    else stabilityLambda s - (t - stabilityLambda s * ⌊t / stabilityLambda s⌋) := rfl

/-- Explicit formula `x_s t = stabilityPsi s t` on `[0, stabilityLambda s - 1]`. -/
theorem extremalPeriodicSol_of_mem_left {s t : ℝ} (hs : s ∈ Icc 1 2)
    (ht : t ∈ Icc 0 (stabilityLambda s - 1)) : extremalPeriodicSol s t = stabilityPsi s t := by
  have hP := two_le_stabilityLambda s hs
  rw [extremalPeriodicSol_apply, floor_div_eq_zero (by linarith) ht.1 (by linarith [ht.2])]
  simp only [Int.cast_zero, mul_zero, sub_zero, ht.2, ↓reduceIte]

/-- Explicit formula `x_s t = stabilityLambda s - t` on
`[stabilityLambda s - 1, stabilityLambda s]`. -/
theorem extremalPeriodicSol_of_mem_right {s t : ℝ} (hs : s ∈ Icc 1 2)
    (ht : t ∈ Icc (stabilityLambda s - 1) (stabilityLambda s)) :
    extremalPeriodicSol s t = stabilityLambda s - t := by
  have hP := two_le_stabilityLambda s hs
  rcases ht.2.lt_or_eq with hlt | rfl
  · rw [extremalPeriodicSol_apply, floor_div_eq_zero (by linarith) (by linarith [ht.1]) hlt]
    simp only [Int.cast_zero, mul_zero, sub_zero]
    rcases ht.1.eq_or_lt with rfl | hgt
    · simp only [le_rfl, ↓reduceIte, stabilityPsi_endpoint hs]; ring
    · simp only [not_le.mpr hgt, ↓reduceIte]
  · have hfl : ⌊stabilityLambda s / stabilityLambda s⌋ = 1 := by
      rw [div_self (by linarith), ← Int.cast_one, Int.floor_intCast]
    rw [extremalPeriodicSol_apply, hfl]; simp only [Int.cast_one, mul_one, sub_self,
      show (0 : ℝ) ≤ stabilityLambda s - 1 by linarith, ↓reduceIte, stabilityPsi_zero hs]

private lemma extremalPeriodicSol_add_mul (s t : ℝ) (n : ℤ) :
    extremalPeriodicSol s (t + stabilityLambda s * n) = extremalPeriodicSol s t :=
  periodic_of_rem (fun u ↦ if u ≤ stabilityLambda s - 1 then stabilityPsi s u
    else stabilityLambda s - u) t n

/-- Periodicity `x_s (t + stabilityLambda s) = x_s t` of `ODE.extremalPeriodicSol`. -/
theorem extremalPeriodicSol_add_period (s t : ℝ) :
    extremalPeriodicSol s (t + stabilityLambda s) = extremalPeriodicSol s t := by
  simpa using extremalPeriodicSol_add_mul s t 1

private lemma extremalPeriodicSol_mem_Icc {s : ℝ} (hs : s ∈ Icc 1 2) (t : ℝ) :
    extremalPeriodicSol s t ∈ Icc 0 1 := by
  have hP := two_le_stabilityLambda s hs
  have hrem := rem_mem_Ico (by linarith : 0 < stabilityLambda s) t
  let n : ℤ := ⌊t / stabilityLambda s⌋; let u : ℝ := t - stabilityLambda s * n
  rw [show t = u + stabilityLambda s * n by dsimp only [u]; ring, extremalPeriodicSol_add_mul]
  rcases le_or_gt u (stabilityLambda s - 1) with hu | hu
  · rw [extremalPeriodicSol_of_mem_left hs ⟨hrem.1, hu⟩]
    exact ⟨stabilityPsi_nonneg hs hrem.1, stabilityPsi_le_one hs hu⟩
  · rw [extremalPeriodicSol_of_mem_right hs ⟨hu.le, hrem.2.le⟩]
    exact ⟨by linarith [hrem.2], by linarith⟩

/-- Global uniform bound `|extremalPeriodicSol s t| ≤ 1` for `s ∈ Icc 1 2`. -/
theorem extremalPeriodicSol_abs_le_one {s : ℝ} (hs : s ∈ Icc 1 2) (t : ℝ) :
    |extremalPeriodicSol s t| ≤ 1 := by
  have hm := extremalPeriodicSol_mem_Icc hs t; rw [abs_of_nonneg hm.1]; exact hm.2

/-- Continuity of `ODE.extremalPeriodicSol s` on `ℝ` for `s ∈ Icc 1 2`. -/
theorem continuous_extremalPeriodicSol {s : ℝ} (hs : s ∈ Icc 1 2) :
    Continuous (extremalPeriodicSol s) := by
  have hP := two_le_stabilityLambda s hs
  have h0 : ContinuousOn (extremalPeriodicSol s) (Icc 0 (stabilityLambda s)) := by
    rw [← Icc_union_Icc_eq_Icc (by linarith : (0 : ℝ) ≤ stabilityLambda s - 1) (by linarith)]
    exact ((continuous_stabilityPsi hs).continuousOn.congr fun _ ht ↦
      extremalPeriodicSol_of_mem_left hs ht).union_of_isClosed
      ((continuous_const.sub continuous_id).continuousOn.congr fun _ ht ↦
        extremalPeriodicSol_of_mem_right hs ht) isClosed_Icc isClosed_Icc
  exact continuous_of_twisted_periodic_Icc (by linarith) h0 (σ := 1) fun t n ↦ by
    simpa only [one_zpow, one_mul] using extremalPeriodicSol_add_mul s t n

/-- The $\Lambda(s)$-periodic sign-changing coefficient $c_s$: `-1` on $[0, \Lambda(s) - 1)$ and
`1` on $[\Lambda(s) - 1, \Lambda(s))$. -/
noncomputable def extremalPeriodicCoeff (s t : ℝ) : ℝ :=
  if t - stabilityLambda s * ⌊t / stabilityLambda s⌋ < stabilityLambda s - 1 then -1 else 1

/-- Definitional unfolding of `ODE.extremalPeriodicCoeff`. -/
theorem extremalPeriodicCoeff_def : extremalPeriodicCoeff = fun s t ↦
    if t - stabilityLambda s * ⌊t / stabilityLambda s⌋ < stabilityLambda s - 1 then -1 else 1 := rfl

/-- Pointwise evaluation of `ODE.extremalPeriodicCoeff`. -/
@[simp, grind =] theorem extremalPeriodicCoeff_apply (s t : ℝ) : extremalPeriodicCoeff s t =
    if t - stabilityLambda s * ⌊t / stabilityLambda s⌋ < stabilityLambda s - 1 then -1 else 1 := rfl

/-- Unit magnitude `|extremalPeriodicCoeff s t| = 1` everywhere on `ℝ`. -/
theorem abs_extremalPeriodicCoeff (s t : ℝ) : |extremalPeriodicCoeff s t| = 1 := by
  rw [extremalPeriodicCoeff_apply]; split_ifs <;> norm_num

private lemma measurable_extremalPeriodicCoeff (s : ℝ) : Measurable (extremalPeriodicCoeff s) := by
  rw [extremalPeriodicCoeff_def]; exact Measurable.ite
    (measurableSet_lt (measurable_rem _) measurable_const) measurable_const measurable_const

/-- `ODE.extremalPeriodicCoeff s` is locally integrable on every ray `[a, ∞)`. -/
theorem locallyIntegrableOn_extremalPeriodicCoeff (s a : ℝ) :
    LocallyIntegrableOn (extremalPeriodicCoeff s) (Ici a) volume :=
  locallyIntegrableOn_of_abs_le_one (measurable_extremalPeriodicCoeff s)
    (fun t ↦ (abs_extremalPeriodicCoeff s t).le) a

private lemma extremalPeriodicCoeff_add_mul (s t : ℝ) (n : ℤ) :
    extremalPeriodicCoeff s (t + stabilityLambda s * n) = extremalPeriodicCoeff s t :=
  periodic_of_rem (fun u ↦ if u < stabilityLambda s - 1 then -1 else 1) t n

/-- The $\Lambda(s)$-increment-periodic delay $\tau_s$ on $\mathbb{R}$ for $s \in [1, 2]$. -/
noncomputable def extremalPeriodicDelay (s t : ℝ) : ℝ :=
  let P := stabilityLambda s; let n := ⌊t / P⌋; let u := t - P * n
  P * n + if s = 2 then if u < 1 then -1 else 1
    else if u < s - 1 then -1 else if u < stabilityCut s then u - s
    else if u < P - 1 then u else P - 1

/-- Definitional unfolding of `ODE.extremalPeriodicDelay`. -/
theorem extremalPeriodicDelay_def : extremalPeriodicDelay = fun s t ↦
    let P := stabilityLambda s; let n := ⌊t / P⌋; let u := t - P * n
    P * n + if s = 2 then if u < 1 then -1 else 1
      else if u < s - 1 then -1 else if u < stabilityCut s then u - s
      else if u < P - 1 then u else P - 1 := rfl

/-- Pointwise evaluation of `ODE.extremalPeriodicDelay`. -/
@[simp, grind =] theorem extremalPeriodicDelay_apply (s t : ℝ) :
    extremalPeriodicDelay s t = stabilityLambda s * ⌊t / stabilityLambda s⌋ +
      if s = 2 then if t - stabilityLambda s * ⌊t / stabilityLambda s⌋ < 1 then -1 else 1
      else if t - stabilityLambda s * ⌊t / stabilityLambda s⌋ < s - 1 then -1
      else if t - stabilityLambda s * ⌊t / stabilityLambda s⌋ < stabilityCut s then
        (t - stabilityLambda s * ⌊t / stabilityLambda s⌋) - s
      else if t - stabilityLambda s * ⌊t / stabilityLambda s⌋ < stabilityLambda s - 1 then
        t - stabilityLambda s * ⌊t / stabilityLambda s⌋
      else stabilityLambda s - 1 := rfl

private lemma extremalPeriodicDelay_add_mul (s t : ℝ) (n : ℤ) :
    extremalPeriodicDelay s (t + stabilityLambda s * n) =
      extremalPeriodicDelay s t + stabilityLambda s * n :=
  incr_periodic_of_rem (fun u ↦ if s = 2 then if u < 1 then -1 else 1
    else if u < s - 1 then -1 else if u < stabilityCut s then u - s
    else if u < stabilityLambda s - 1 then u else stabilityLambda s - 1) t n

/-- Increment periodicity `τ_s (t + stabilityLambda s) = τ_s t + stabilityLambda s`. -/
theorem extremalPeriodicDelay_add_period (s t : ℝ) :
    extremalPeriodicDelay s (t + stabilityLambda s) =
      extremalPeriodicDelay s t + stabilityLambda s := by
  simpa using extremalPeriodicDelay_add_mul s t 1

private noncomputable def extremalPeriodicDelayBranch (s u : ℝ) : ℝ :=
  if s = 2 then if u < 1 then -1 else 1
  else if u < s - 1 then -1 else if u < stabilityCut s then u - s
  else if u < stabilityLambda s - 1 then u else stabilityLambda s - 1

private lemma measurable_extremalPeriodicDelay (s : ℝ) : Measurable (extremalPeriodicDelay s) := by
  change Measurable (fun t : ℝ ↦ stabilityLambda s * (⌊t / stabilityLambda s⌋ : ℝ) +
    extremalPeriodicDelayBranch s (t - stabilityLambda s * (⌊t / stabilityLambda s⌋ : ℝ)))
  refine measurable_incr_periodic ?_
  by_cases hs2 : s = 2
  · have hfn : extremalPeriodicDelayBranch s = fun u : ℝ ↦ if u < 1 then (-1 : ℝ) else 1 := by
      ext u; simp only [extremalPeriodicDelayBranch, hs2, ↓reduceIte]
    rw [hfn]; exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  · have hfn : extremalPeriodicDelayBranch s = fun u : ℝ ↦ if u < s - 1 then -1
        else if u < stabilityCut s then u - s
        else if u < stabilityLambda s - 1 then u else stabilityLambda s - 1 := by
      ext u; simp only [extremalPeriodicDelayBranch, hs2, ↓reduceIte]
    rw [hfn]; exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        (measurable_id.sub_const s) (Measurable.ite
          (measurableSet_lt measurable_id measurable_const) measurable_id measurable_const))

private lemma extremalPeriodicDelay_branch_bounds {s u : ℝ} (hs : s ∈ Icc 1 2)
    (hu0 : 0 ≤ u) (huP : u < stabilityLambda s) :
    -1 ≤ extremalPeriodicDelayBranch s u ∧ extremalPeriodicDelayBranch s u ≤ stabilityLambda s - 1 ∧
      0 ≤ u - extremalPeriodicDelayBranch s u ∧ u - extremalPeriodicDelayBranch s u ≤ s := by
  have hP := two_le_stabilityLambda s hs; rw [extremalPeriodicDelayBranch]
  rcases eq_or_lt_of_le hs.2 with rfl | hs2
  · simp only [↓reduceIte, stabilityLambda_two] at huP ⊢
    split_ifs <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hcut := stabilityCut_ordering ⟨hs.1, hs2⟩
    have hsqrt1 : 1 < Real.sqrt (2 * s) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith [hs.1])
    have hcut_sub : stabilityCut s - s = 1 - Real.sqrt (2 * s) := by rw [stabilityCut_def]; ring
    simp only [hs2.ne, ↓reduceIte]
    split_ifs <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma extremalPeriodicDelay_sub_mem {s : ℝ} (hs : s ∈ Icc 1 2) (t : ℝ) :
    0 ≤ t - extremalPeriodicDelay s t ∧ t - extremalPeriodicDelay s t ≤ s := by
  have hP := two_le_stabilityLambda s hs
  have hrem := rem_mem_Ico (by linarith : 0 < stabilityLambda s) t
  have hbd := extremalPeriodicDelay_branch_bounds hs hrem.1 hrem.2; rw [extremalPeriodicDelay_apply]
  change 0 ≤ t - (stabilityLambda s * ⌊t / stabilityLambda s⌋ +
    extremalPeriodicDelayBranch s (t - stabilityLambda s * ⌊t / stabilityLambda s⌋)) ∧
    t - (stabilityLambda s * ⌊t / stabilityLambda s⌋ +
    extremalPeriodicDelayBranch s (t - stabilityLambda s * ⌊t / stabilityLambda s⌋)) ≤ s
  rw [show t - (stabilityLambda s * ⌊t / stabilityLambda s⌋ +
      extremalPeriodicDelayBranch s (t - stabilityLambda s * ⌊t / stabilityLambda s⌋)) =
      (t - stabilityLambda s * ⌊t / stabilityLambda s⌋) -
        extremalPeriodicDelayBranch s (t - stabilityLambda s * ⌊t / stabilityLambda s⌋) by ring]
  exact ⟨hbd.2.2.1, hbd.2.2.2⟩

/-- Monotonicity of `ODE.extremalPeriodicDelay s` on `ℝ` for `s ∈ Icc 1 2`. -/
theorem monotone_extremalPeriodicDelay {s : ℝ} (hs : s ∈ Icc 1 2) :
    Monotone (extremalPeriodicDelay s) := by
  have hP := two_le_stabilityLambda s hs
  change Monotone (fun t : ℝ ↦ stabilityLambda s * (⌊t / stabilityLambda s⌋ : ℝ) +
    extremalPeriodicDelayBranch s (t - stabilityLambda s * (⌊t / stabilityLambda s⌋ : ℝ)))
  refine monotone_of_incr_periodic (by linarith : 0 < stabilityLambda s) (a := -1)
    (fun u hu ↦ (extremalPeriodicDelay_branch_bounds hs hu.1 hu.2).1)
    (fun u hu ↦ by linarith [(extremalPeriodicDelay_branch_bounds hs hu.1 hu.2).2.1])
    fun u₁ _ u₂ _ hu ↦ ?_
  rw [extremalPeriodicDelayBranch, extremalPeriodicDelayBranch]
  rcases eq_or_lt_of_le hs.2 with rfl | hs2
  · simp only [↓reduceIte]; split_ifs <;> linarith
  · have hcut := stabilityCut_ordering ⟨hs.1, hs2⟩; have hcut_pos := stabilityCut_pos hs
    simp only [hs2.ne, ↓reduceIte]; split_ifs <;> linarith

/-- Minimal delayed argument `tauMin` of `ODE.extremalPeriodicDelay s` equals itself. -/
theorem tauMin_extremalPeriodicDelay {s : ℝ} (hs : s ∈ Icc 1 2) (t : ℝ) :
    tauMin (extremalPeriodicDelay s) t = extremalPeriodicDelay s t :=
  tauMin_of_monotone (monotone_extremalPeriodicDelay hs) t

/-- `ODE.extremalPeriodicDelay s` is an admissible delay on every ray `[a, ∞)`. -/
theorem isAdmissibleDelay_extremalPeriodicDelay {s : ℝ} (hs : s ∈ Icc 1 2) (a : ℝ) :
    IsAdmissibleDelay (extremalPeriodicDelay s) a :=
  isAdmissibleDelay_of_measurable (measurable_extremalPeriodicDelay s)
    (fun t _ ↦ by linarith [(extremalPeriodicDelay_sub_mem hs t).1])
    (tendsto_atTop_atTop.mpr fun M ↦ ⟨M + s, fun t ht ↦ by
      linarith [(extremalPeriodicDelay_sub_mem hs t).2]⟩)

/-- Delay threshold `(t₁, ρ) = (1, 2 * stabilityLambda s)` above `0`. -/
theorem hasDelayThreshold_extremalPeriodicDelay {s : ℝ} (hs : s ∈ Icc 1 2) :
    HasDelayThreshold (extremalPeriodicDelay s) 0 1 (2 * stabilityLambda s) := by
  have hP := two_le_stabilityLambda s hs
  have h1 : extremalPeriodicDelay s 1 = 1 := by
    rw [extremalPeriodicDelay_apply, floor_div_eq_zero (by linarith) zero_le_one (by linarith)]
    simp only [Int.cast_zero, mul_zero, sub_zero, zero_add]
    rcases eq_or_lt_of_le hs.2 with rfl | hs2
    · simp only [↓reduceIte, show ¬ ((1 : ℝ) < 1) by norm_num]
    · have hP2 := two_lt_stabilityLambda s ⟨hs.1, hs2⟩
      have hcut : stabilityCut s < 1 := by
        rw [stabilityCut_def]; have hsq : s ^ 2 < 2 * s := by nlinarith [hs.1, hs2]
        have hlt : s < Real.sqrt (2 * s) := by
          have hs_eq : s = Real.sqrt (s ^ 2) := (Real.sqrt_sq (by linarith [hs.1])).symm
          conv_lhs => rw [hs_eq]
          exact Real.sqrt_lt_sqrt (by positivity) hsq
        linarith
      simp only [hs2.ne, ↓reduceIte, show ¬ ((1 : ℝ) < s - 1) by linarith,
        show ¬ ((1 : ℝ) < stabilityCut s) by linarith,
        show (1 : ℝ) < stabilityLambda s - 1 by linarith]
  have hP1 : extremalPeriodicDelay s (stabilityLambda s + 1) = stabilityLambda s + 1 := by
    rw [show stabilityLambda s + 1 = 1 + stabilityLambda s * ((1 : ℤ) : ℝ) by push_cast; ring,
      extremalPeriodicDelay_add_mul, h1]
  rw [hasDelayThreshold_zero_iff]
  have hmem : stabilityLambda s + 1 ∈ {t : ℝ | 0 < t ∧ 1 < tauMin (extremalPeriodicDelay s) t} := by
    rw [mem_ofPred_eq, tauMin_extremalPeriodicDelay hs, hP1]; exact ⟨by linarith, by linarith⟩
  refine ⟨zero_le_one, by rw [tauMin_extremalPeriodicDelay hs, h1]; exact one_pos,
    ⟨stabilityLambda s + 1, hmem⟩, ?_⟩
  have hinf := csInf_le (⟨0, fun _ ht ↦ ht.1.le⟩ :
    BddBelow {t : ℝ | 0 < t ∧ 1 < tauMin (extremalPeriodicDelay s) t}) hmem; linarith

private lemma extremalPeriodicDelay_approx_witness {s : ℝ} (hs : s ∈ Icc 1 2) (ρ ε : ℝ)
    (hε : 0 < ε) : ∃ t ≥ ρ, s - ε < t - extremalPeriodicDelay s t ∧
      ¬ (s ≠ 2 ∧ stabilityCut s ≤ t - stabilityLambda s * ⌊t / stabilityLambda s⌋ ∧
        t - stabilityLambda s * ⌊t / stabilityLambda s⌋ < stabilityLambda s - 1) := by
  have hP := two_le_stabilityLambda s hs; have hP_pos : 0 < stabilityLambda s := by linarith
  obtain ⟨k, hk⟩ := exists_int_gt (ρ / stabilityLambda s)
  have hk_ge : ρ ≤ stabilityLambda s * k := by linarith [(div_lt_iff₀ hP_pos).mp hk]
  rcases eq_or_lt_of_le hs.2 with rfl | hs2
  · let δ : ℝ := min (1 / 2) (ε / 2); let u : ℝ := 1 - δ; let t : ℝ := u + stabilityLambda 2 * k
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    have hu0 : 0 ≤ u := by dsimp only [u, δ]; linarith [min_le_left (1 / 2 : ℝ) (ε / 2)]
    have hu1 : u < 1 := by dsimp only [u]; linarith
    have hτt : extremalPeriodicDelay 2 t = -1 + stabilityLambda 2 * k := by
      dsimp only [t]; rw [extremalPeriodicDelay_add_mul, extremalPeriodicDelay_apply,
        floor_div_eq_zero hP_pos hu0 (by linarith [stabilityLambda_two])]
      simp only [Int.cast_zero, mul_zero, sub_zero, zero_add, ↓reduceIte, hu1]
    refine ⟨t, by dsimp only [t]; linarith, ?_, fun h ↦ absurd rfl h.1⟩
    have hδ2 : δ ≤ ε / 2 := min_le_right _ _; dsimp only [t, u]; rw [hτt]; linarith
  · let u : ℝ := (s - 1 + stabilityCut s) / 2; let t : ℝ := u + stabilityLambda s * k
    have hcut := stabilityCut_ordering ⟨hs.1, hs2⟩
    have hu_l : s - 1 < u := by dsimp only [u]; linarith [hcut.2.1]
    have hu_r : u < stabilityCut s := by dsimp only [u]; linarith [hcut.2.1]
    have hrem : t - stabilityLambda s * ⌊t / stabilityLambda s⌋ = u := by
      dsimp only [t]; rw [floor_add_mul_div_ne hP_pos.ne',
        floor_div_eq_zero hP_pos (by linarith [hcut.1]) (by linarith [hcut.2.2]), zero_add]; ring
    have hτt : extremalPeriodicDelay s t = u - s + stabilityLambda s * k := by
      dsimp only [t]; rw [extremalPeriodicDelay_add_mul, extremalPeriodicDelay_apply,
        floor_div_eq_zero hP_pos (by linarith [hcut.1]) (by linarith [hcut.2.2])]
      simp only [Int.cast_zero, mul_zero, sub_zero, zero_add, hs2.ne, ↓reduceIte]
      split_ifs <;> linarith
    refine ⟨t, by dsimp only [t]; linarith [hcut.1], ?_, ?_⟩
    · dsimp only [t]; rw [hτt]; linarith
    · rw [hrem]; exact fun h ↦ absurd h.2.1 (not_le.mpr hu_r)

/-- Exact `sSup` integral delay `s` on every ray `Ici ρ` for `ODE.extremalPeriodicDelay s`. -/
theorem sSup_integral_extremalPeriodicDelay {s : ℝ} (hs : s ∈ Icc 1 2) (ρ : ℝ) :
    BddAbove ((fun t ↦ ∫ z in extremalPeriodicDelay s t..t, |extremalPeriodicCoeff s z|) '' Ici ρ) ∧
      sSup ((fun t ↦ ∫ z in extremalPeriodicDelay s t..t, |extremalPeriodicCoeff s z|) '' Ici ρ) =
        s := by
  refine csSup_eq_of_le_of_forall_sub_lt (fun t _ ↦ ?_) (fun ε hε ↦ ?_)
  · rw [integral_abs_eq_sub_of_abs_eq_one (abs_extremalPeriodicCoeff s)]
    exact (extremalPeriodicDelay_sub_mem hs t).2
  · obtain ⟨t, ht, hlt, _⟩ := extremalPeriodicDelay_approx_witness hs ρ ε hε
    refine ⟨t, ht, ?_⟩; rwa [integral_abs_eq_sub_of_abs_eq_one (abs_extremalPeriodicCoeff s)]

private lemma extremalPeriodicSol_neg_one {s : ℝ} (hs : s ∈ Icc 1 2) :
    extremalPeriodicSol s (-1) = 1 := by
  have hP := two_le_stabilityLambda s hs
  rw [show (-1 : ℝ) = (stabilityLambda s - 1) + stabilityLambda s * ((-1 : ℤ) : ℝ) by
      push_cast; ring, extremalPeriodicSol_add_mul,
    extremalPeriodicSol_of_mem_left hs ⟨by linarith, le_rfl⟩, stabilityPsi_endpoint hs]

private lemma hasDerivAt_extremalPeriodicSol_Ioo {s u : ℝ} (hs : s ∈ Icc 1 2) (hu0 : 0 < u)
    (huP : u < stabilityLambda s) (hu1 : u ≠ s - 1) (hu2 : u ≠ stabilityCut s)
    (hu3 : u ≠ stabilityLambda s - 1) :
    HasDerivAt (extremalPeriodicSol s)
      (-extremalPeriodicCoeff s u * extremalPeriodicSol s (extremalPeriodicDelay s u)) u := by
  have hP := two_le_stabilityLambda s hs
  have hfl : ⌊u / stabilityLambda s⌋ = 0 := floor_div_eq_zero (by linarith) hu0.le huP
  rcases lt_or_gt_of_ne hu3 with hu_lt_P1 | hu_gt_P1
  · have hc : extremalPeriodicCoeff s u = -1 := by
      rw [extremalPeriodicCoeff_apply, hfl]; simp only [Int.cast_zero, mul_zero, sub_zero,
        hu_lt_P1, ↓reduceIte]
    have hd := (hasDerivAt_stabilityPsi hs ⟨hu0.le, hu_lt_P1.le⟩).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hu0, hu_lt_P1⟩] with v hv
      exact extremalPeriodicSol_of_mem_left hs ⟨hv.1.le, hv.2.le⟩)
    rw [hc, neg_neg, one_mul]; refine hd.congr_deriv ?_
    rcases eq_or_lt_of_le hs.2 with rfl | hs2
    · have hu_lt1 : u < 1 := by rw [stabilityLambda_two] at hu_lt_P1; linarith
      rw [extremalPeriodicDelay_apply, hfl]; simp only [Int.cast_zero, mul_zero, sub_zero, zero_add,
        ↓reduceIte, hu_lt1, extremalPeriodicSol_neg_one hs, stabilityPsi_two]
      exact min_eq_left (le_max_of_le_left (by linarith : 1 ≤ 2 - u))
    · rcases lt_or_gt_of_ne hu1 with hu_lt1 | hu_gt1
      · rw [extremalPeriodicDelay_apply, hfl]; simp only [Int.cast_zero, mul_zero, sub_zero,
          zero_add, hs2.ne, ↓reduceIte, hu_lt1, extremalPeriodicSol_neg_one hs]
        exact min_eq_left (le_max_of_le_left (by linarith : 1 ≤ s - u))
      · rcases lt_or_gt_of_ne hu2 with hu_lt2 | hu_gt2
        · have hτ : extremalPeriodicDelay s u = u - s := by
            rw [extremalPeriodicDelay_apply, hfl]; simp only [Int.cast_zero, mul_zero, sub_zero,
              zero_add, hs2.ne, ↓reduceIte, not_lt.mpr hu_gt1.le, hu_lt2]
          have hsqrt1 : 1 < Real.sqrt (2 * s) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith [hs.1])
          have hcut_sub : stabilityCut s - s = 1 - Real.sqrt (2 * s) := by
            rw [stabilityCut_def]; ring
          have hxτ : extremalPeriodicSol s (u - s) = s - u := by
            rw [show u - s = (u - s + stabilityLambda s) + stabilityLambda s * ((-1 : ℤ) : ℝ) by
                push_cast; ring, extremalPeriodicSol_add_mul,
              extremalPeriodicSol_of_mem_right hs ⟨by linarith, by linarith⟩]; ring
          have hpsi_le : stabilityPsi s u ≤ s - u := by
            rw [stabilityPsi_of_mem_mid hu_gt1.le hu_lt2.le]
            have hsq : Real.sqrt (2 * s) ^ 2 = 2 * s := Real.sq_sqrt (by linarith [hs.1])
            have hle_sqrt : Real.sqrt (2 * s) ≤ s - u + 1 := by
              rw [stabilityCut_def] at hu_lt2; linarith
            nlinarith
          rw [hτ, hxτ, max_eq_left hpsi_le, min_eq_right (by linarith : s - u ≤ 1)]
        · have hτ : extremalPeriodicDelay s u = u := by
            rw [extremalPeriodicDelay_apply, hfl]; simp only [Int.cast_zero, mul_zero, sub_zero,
              zero_add, hs2.ne, ↓reduceIte, not_lt.mpr hu_gt1.le, not_lt.mpr hu_gt2.le, hu_lt_P1]
          have hcut_le := (strictMono_stabilityPsi hs).monotone hu_gt2.le
          rw [stabilityPsi_cut hs] at hcut_le
          have hcut_val : s - stabilityCut s = Real.sqrt (2 * s) - 1 := by
            rw [stabilityCut_def]; ring
          rw [hτ, extremalPeriodicSol_of_mem_left hs ⟨hu0.le, hu_lt_P1.le⟩,
            max_eq_right (by linarith : s - u ≤ stabilityPsi s u),
            min_eq_right (stabilityPsi_le_one hs hu_lt_P1.le)]
  · have hc : extremalPeriodicCoeff s u = 1 := by
      rw [extremalPeriodicCoeff_apply, hfl]; simp only [Int.cast_zero, mul_zero, sub_zero,
        not_lt.mpr hu_gt_P1.le, ↓reduceIte]
    have hτ : extremalPeriodicDelay s u = stabilityLambda s - 1 := by
      rw [extremalPeriodicDelay_apply, hfl]; simp only [Int.cast_zero, mul_zero, sub_zero, zero_add]
      rcases eq_or_lt_of_le hs.2 with rfl | hs2
      · rw [stabilityLambda_two] at hu_gt_P1 ⊢
        simp only [↓reduceIte, show ¬ u < 1 by linarith]; norm_num
      · have hcut := stabilityCut_ordering ⟨hs.1, hs2⟩
        simp only [hs2.ne, ↓reduceIte, show ¬ u < s - 1 by linarith,
          show ¬ u < stabilityCut s by linarith, not_lt.mpr hu_gt_P1.le]
    have hxτ : extremalPeriodicSol s (stabilityLambda s - 1) = 1 := by
      rw [extremalPeriodicSol_of_mem_left hs ⟨by linarith, le_rfl⟩, stabilityPsi_endpoint hs]
    have hd : HasDerivAt (fun v : ℝ ↦ stabilityLambda s - v) (-1) u := by
      convert (hasDerivAt_id' u).const_sub (stabilityLambda s) using 1
    rw [hc, hτ, hxτ]; convert hd.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hu_gt_P1, huP⟩] with v hv
      exact extremalPeriodicSol_of_mem_right hs ⟨hv.1.le, hv.2.le⟩) using 1; ring

private lemma extremalPeriodic_ac_and_sol {s : ℝ} (hs : s ∈ Icc 1 2) :
    (∀ b : ℝ, IsLocallyACOnIci (extremalPeriodicSol s) b) ∧
      (∀ t₀ : ℝ, IsLinearDelaySolOn (extremalPeriodicCoeff s) (extremalPeriodicDelay s) t₀
        (extremalPeriodicSol s)) := by
  have hP : 0 < stabilityLambda s := by linarith [two_le_stabilityLambda s hs]
  refine isLocallyACOnIci_and_isLinearDelaySolOn_of_bound (continuous_extremalPeriodicSol hs)
    (extremalPeriodicSol_abs_le_one hs) (measurable_extremalPeriodicCoeff s)
    (fun t ↦ (abs_extremalPeriodicCoeff s t).le) (measurable_extremalPeriodicDelay s)
    (countable_period_shifts (stabilityLambda s)
      (((Set.countable_singleton (stabilityLambda s - 1)).insert (stabilityCut s)).insert
        (s - 1))) fun t ht ↦ ?_
  refine hasDerivAt_of_twisted_periodic hP (σ := 1)
    (fun t n ↦ by simpa only [one_zpow, one_mul] using extremalPeriodicSol_add_mul s t n)
    (extremalPeriodicCoeff_add_mul s) (extremalPeriodicDelay_add_mul s) (fun u hu ↦ ?_) ht
  exact hasDerivAt_extremalPeriodicSol_Ioo hs hu.1.1 hu.1.2
    (fun h ↦ hu.2 (Or.inl h)) (fun h ↦ hu.2 (Or.inr (Or.inl h))) (fun h ↦ hu.2 (Or.inr (Or.inr h)))

/-- `ODE.extremalPeriodicSol s` is locally absolutely continuous on every half-line `[b, ∞)`. -/
theorem isLocallyACOnIci_extremalPeriodicSol {s : ℝ} (hs : s ∈ Icc 1 2) (b : ℝ) :
    IsLocallyACOnIci (extremalPeriodicSol s) b := (extremalPeriodic_ac_and_sol hs).1 b

/-- `ODE.extremalPeriodicSol s` solves `x'(t) + c_s(t) x(τ_s(t)) = 0` on `[t₀, ∞)`. -/
theorem isLinearDelaySolOn_extremalPeriodicSol {s : ℝ} (hs : s ∈ Icc 1 2) (t₀ : ℝ) :
    IsLinearDelaySolOn (extremalPeriodicCoeff s) (extremalPeriodicDelay s) t₀
      (extremalPeriodicSol s) := (extremalPeriodic_ac_and_sol hs).2 t₀

private lemma extremalPeriodicSol_zero_mul {s : ℝ} (hs : s ∈ Icc 1 2) (k : ℤ) :
    extremalPeriodicSol s (stabilityLambda s * k) = 0 := by
  have hP := two_le_stabilityLambda s hs
  rw [show stabilityLambda s * (k : ℝ) = 0 + stabilityLambda s * k by ring,
    extremalPeriodicSol_add_mul, extremalPeriodicSol_of_mem_left hs ⟨le_rfl, by linarith⟩,
    stabilityPsi_zero hs]

/-- `ODE.extremalPeriodicSol s` is oscillatory for `s ∈ Icc 1 2`. -/
theorem isOscillatory_extremalPeriodicSol {s : ℝ} (hs : s ∈ Icc 1 2) :
    IsOscillatory (extremalPeriodicSol s) :=
  isOscillatory_of_period_zero (by linarith [two_le_stabilityLambda s hs])
    (extremalPeriodicSol_zero_mul hs)

/-- `ODE.extremalPeriodicSol s` does not converge to `0` as `t → +∞`. -/
theorem not_tendsto_zero_extremalPeriodicSol {s : ℝ} (hs : s ∈ Icc 1 2) :
    ¬ Tendsto (extremalPeriodicSol s) atTop (𝓝 0) := by
  have hP := two_le_stabilityLambda s hs
  refine not_tendsto_zero_of_abs_seq (by linarith : 0 < stabilityLambda s)
    (a := stabilityLambda s - 1) fun n ↦ ?_
  rw [show stabilityLambda s - 1 + stabilityLambda s * (n : ℝ) =
      (stabilityLambda s - 1) + stabilityLambda s * ((n : ℤ) : ℝ) by push_cast; ring,
    extremalPeriodicSol_add_mul, extremalPeriodicSol_of_mem_left hs ⟨by linarith, le_rfl⟩,
    stabilityPsi_endpoint hs, abs_one]

/-- `ODE.extremalPeriodicSol s` is $\Lambda(s)$-rapidly oscillating with respect to `c_s`. -/
theorem isRapidlyOscillating_extremalPeriodicSol {s : ℝ} (hs : s ∈ Icc 1 2) (t₀ : ℝ) :
    IsRapidlyOscillating (extremalPeriodicCoeff s) t₀ (stabilityLambda s)
      (extremalPeriodicSol s) := by
  have hP := two_le_stabilityLambda s hs
  refine isRapidlyOscillating_of_period_zero_integral (by linarith : 0 < stabilityLambda s)
    (by linarith) (extremalPeriodicSol_zero_mul hs) (fun k A B h1 _ h2 ↦ ?_) t₀
  rw [integral_abs_eq_sub_of_abs_eq_one (abs_extremalPeriodicCoeff s)]; push_cast at h2; linarith

/-- At $s = 2$ and every odd integer $2k + 1$, `tauMin (extremalPeriodicDelay 2) (2 * k + 1) =
2 * k + 1`. -/
theorem tauMin_extremalPeriodicDelay_two_odd (k : ℤ) :
    tauMin (extremalPeriodicDelay 2) (2 * k + 1) = 2 * k + 1 := by
  rw [tauMin_extremalPeriodicDelay (by norm_num : (2 : ℝ) ∈ Icc 1 2)]
  have hfl : ⌊((2 : ℝ) * k + 1) / stabilityLambda 2⌋ = k := by
    rw [stabilityLambda_two]; exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [extremalPeriodicDelay_apply, hfl, stabilityLambda_two]
  simp only [↓reduceIte, show ¬ ((2 : ℝ) * k + 1 - 2 * k < 1) by linarith]

end ExtremalPeriodic

/-! ### 3. Part (ii): Antiperiodic Family (`s ∈ [1, 2]`) and Lillo's Profile -/

section AntiperiodicExtremal

/-- The antiperiodic extremal solution $y_s(t) = (-1)^{\lfloor t/\Lambda(s)\rfloor} x_s(t)$. -/
noncomputable def antiperiodicExtremalSol (s t : ℝ) : ℝ :=
  (-1 : ℝ) ^ ⌊t / stabilityLambda s⌋ * extremalPeriodicSol s t

/-- Definitional unfolding of `ODE.antiperiodicExtremalSol`. -/
theorem antiperiodicExtremalSol_def : antiperiodicExtremalSol = fun s t ↦
    (-1 : ℝ) ^ ⌊t / stabilityLambda s⌋ * extremalPeriodicSol s t := rfl

/-- Pointwise evaluation of `ODE.antiperiodicExtremalSol`. -/
@[simp, grind =] theorem antiperiodicExtremalSol_apply (s t : ℝ) : antiperiodicExtremalSol s t =
    (-1 : ℝ) ^ ⌊t / stabilityLambda s⌋ * extremalPeriodicSol s t := rfl

private lemma antiperiodicExtremalSol_add_mul {s : ℝ} (hs : s ∈ Icc 1 2) (t : ℝ) (n : ℤ) :
    antiperiodicExtremalSol s (t + stabilityLambda s * n) =
      (-1 : ℝ) ^ n * antiperiodicExtremalSol s t := by
  have hP : 0 < stabilityLambda s := by linarith [two_le_stabilityLambda s hs]
  rw [antiperiodicExtremalSol_apply, antiperiodicExtremalSol_apply,
    floor_add_mul_div_ne hP.ne', extremalPeriodicSol_add_mul,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring

/-- Antiperiodicity `y_s (t + stabilityLambda s) = -y_s t` for `s ∈ Icc 1 2`. -/
theorem antiperiodicExtremalSol_add_period {s : ℝ} (hs : s ∈ Icc 1 2) (t : ℝ) :
    antiperiodicExtremalSol s (t + stabilityLambda s) = -antiperiodicExtremalSol s t := by
  simpa only [Int.cast_one, mul_one, zpow_one, neg_one_mul] using
    antiperiodicExtremalSol_add_mul hs t 1

/-- Full $2\Lambda(s)$-periodicity `y_s (t + 2 * stabilityLambda s) = y_s t`. -/
theorem antiperiodicExtremalSol_add_two_period {s : ℝ} (hs : s ∈ Icc 1 2) (t : ℝ) :
    antiperiodicExtremalSol s (t + 2 * stabilityLambda s) = antiperiodicExtremalSol s t := by
  rw [show t + 2 * stabilityLambda s = (t + stabilityLambda s) + stabilityLambda s by ring,
    antiperiodicExtremalSol_add_period hs, antiperiodicExtremalSol_add_period hs, neg_neg]

/-- Pointwise identity `|antiperiodicExtremalSol s t| = extremalPeriodicSol s t`. -/
theorem abs_antiperiodicExtremalSol {s : ℝ} (hs : s ∈ Icc 1 2) (t : ℝ) :
    |antiperiodicExtremalSol s t| = extremalPeriodicSol s t := by
  rw [antiperiodicExtremalSol_apply, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
    abs_of_nonneg (extremalPeriodicSol_mem_Icc hs t).1]

private lemma antiperiodicExtremalSol_eq_extremal_on_Icc {s : ℝ} (hs : s ∈ Icc 1 2) {t : ℝ}
    (ht : t ∈ Icc 0 (stabilityLambda s)) :
    antiperiodicExtremalSol s t = extremalPeriodicSol s t := by
  have hP := two_le_stabilityLambda s hs
  rcases ht.2.lt_or_eq with hlt | rfl
  · rw [antiperiodicExtremalSol_apply, floor_div_eq_zero (by linarith) ht.1 hlt, zpow_zero, one_mul]
  · rw [antiperiodicExtremalSol_apply,
      show stabilityLambda s = 0 + stabilityLambda s * ((1 : ℤ) : ℝ) by push_cast; ring,
      extremalPeriodicSol_add_mul, extremalPeriodicSol_of_mem_left hs ⟨le_rfl, by linarith⟩,
      stabilityPsi_zero hs, mul_zero]

/-- Continuity of `ODE.antiperiodicExtremalSol s` on `ℝ` for `s ∈ Icc 1 2`. -/
theorem continuous_antiperiodicExtremalSol {s : ℝ} (hs : s ∈ Icc 1 2) :
    Continuous (antiperiodicExtremalSol s) := by
  have hP : 0 < stabilityLambda s := by linarith [two_le_stabilityLambda s hs]
  exact continuous_of_twisted_periodic_Icc hP
    ((continuous_extremalPeriodicSol hs).continuousOn.congr
      fun _ ht ↦ antiperiodicExtremalSol_eq_extremal_on_Icc hs ht)
    (antiperiodicExtremalSol_add_mul hs)

/-- `ODE.antiperiodicExtremalSol s` is oscillatory for `s ∈ Icc 1 2`. -/
theorem isOscillatory_antiperiodicExtremalSol {s : ℝ} (hs : s ∈ Icc 1 2) :
    IsOscillatory (antiperiodicExtremalSol s) :=
  isOscillatory_of_period_zero (by linarith [two_le_stabilityLambda s hs]) fun k ↦ by
    rw [antiperiodicExtremalSol_apply, extremalPeriodicSol_zero_mul hs k, mul_zero]

/-- `ODE.antiperiodicExtremalSol s` does not converge to `0` as `t → +∞`. -/
theorem not_tendsto_zero_antiperiodicExtremalSol {s : ℝ} (hs : s ∈ Icc 1 2) :
    ¬ Tendsto (antiperiodicExtremalSol s) atTop (𝓝 0) := by
  have hP := two_le_stabilityLambda s hs
  refine not_tendsto_zero_of_abs_seq (by linarith : 0 < stabilityLambda s)
    (a := stabilityLambda s - 1) fun n ↦ ?_
  rw [abs_antiperiodicExtremalSol hs,
    show stabilityLambda s - 1 + stabilityLambda s * (n : ℝ) =
      (stabilityLambda s - 1) + stabilityLambda s * ((n : ℤ) : ℝ) by push_cast; ring,
    extremalPeriodicSol_add_mul, extremalPeriodicSol_of_mem_left hs ⟨by linarith, le_rfl⟩,
    stabilityPsi_endpoint hs]

/-- The $\Lambda(s)$-increment-periodic delay $\tilde{\tau}_s$ for $y_s'(t) - y_s(\tilde{\tau}_s(t))
= 0$. -/
noncomputable def antiperiodicExtremalDelay (s t : ℝ) : ℝ :=
  let P := stabilityLambda s; let n := ⌊t / P⌋; let u := t - P * n
  P * n + if s = 2 then if u < 1 then -3 else -1
    else if u < s - 1 then -1 - P else if u < stabilityCut s then u - s - P
    else if u < P - 1 then u else -1

/-- Definitional unfolding of `ODE.antiperiodicExtremalDelay`. -/
theorem antiperiodicExtremalDelay_def : antiperiodicExtremalDelay = fun s t ↦
    let P := stabilityLambda s; let n := ⌊t / P⌋; let u := t - P * n
    P * n + if s = 2 then if u < 1 then -3 else -1
      else if u < s - 1 then -1 - P else if u < stabilityCut s then u - s - P
      else if u < P - 1 then u else -1 := rfl

/-- Pointwise evaluation of `ODE.antiperiodicExtremalDelay`. -/
@[simp, grind =] theorem antiperiodicExtremalDelay_apply (s t : ℝ) :
    antiperiodicExtremalDelay s t = stabilityLambda s * ⌊t / stabilityLambda s⌋ +
      if s = 2 then if t - stabilityLambda s * ⌊t / stabilityLambda s⌋ < 1 then -3 else -1
      else if t - stabilityLambda s * ⌊t / stabilityLambda s⌋ < s - 1 then -1 - stabilityLambda s
      else if t - stabilityLambda s * ⌊t / stabilityLambda s⌋ < stabilityCut s then
        (t - stabilityLambda s * ⌊t / stabilityLambda s⌋) - s - stabilityLambda s
      else if t - stabilityLambda s * ⌊t / stabilityLambda s⌋ < stabilityLambda s - 1 then
        t - stabilityLambda s * ⌊t / stabilityLambda s⌋
      else -1 := rfl

private lemma antiperiodicExtremalDelay_add_mul (s t : ℝ) (n : ℤ) :
    antiperiodicExtremalDelay s (t + stabilityLambda s * n) =
      antiperiodicExtremalDelay s t + stabilityLambda s * n :=
  incr_periodic_of_rem (fun u ↦ if s = 2 then if u < 1 then -3 else -1
    else if u < s - 1 then -1 - stabilityLambda s
    else if u < stabilityCut s then u - s - stabilityLambda s
    else if u < stabilityLambda s - 1 then u else -1) t n

/-- Increment periodicity `τ̃_s (t + stabilityLambda s) = τ̃_s t + stabilityLambda s`. -/
theorem antiperiodicExtremalDelay_add_period (s t : ℝ) :
    antiperiodicExtremalDelay s (t + stabilityLambda s) =
      antiperiodicExtremalDelay s t + stabilityLambda s := by
  simpa using antiperiodicExtremalDelay_add_mul s t 1

private lemma measurable_antiperiodicExtremalDelay (s : ℝ) :
    Measurable (antiperiodicExtremalDelay s) := by
  let g : ℝ → ℝ := fun u ↦ if s = 2 then if u < 1 then -3 else -1
    else if u < s - 1 then -1 - stabilityLambda s
    else if u < stabilityCut s then u - s - stabilityLambda s
    else if u < stabilityLambda s - 1 then u else -1
  change Measurable (fun t : ℝ ↦ stabilityLambda s * (⌊t / stabilityLambda s⌋ : ℝ) +
    g (t - stabilityLambda s * (⌊t / stabilityLambda s⌋ : ℝ)))
  refine measurable_incr_periodic ?_
  by_cases hs2 : s = 2
  · have hfn : g = fun u : ℝ ↦ if u < 1 then (-3 : ℝ) else -1 := by
      ext u; simp only [g, hs2, ↓reduceIte]
    rw [hfn]; exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  · have hfn : g = fun u : ℝ ↦ if u < s - 1 then -1 - stabilityLambda s
        else if u < stabilityCut s then u - s - stabilityLambda s
        else if u < stabilityLambda s - 1 then u else -1 := by ext u; simp only [g, hs2, ↓reduceIte]
    rw [hfn]; exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        ((measurable_id.sub_const s).sub_const _) (Measurable.ite
          (measurableSet_lt measurable_id measurable_const) measurable_id measurable_const))

private lemma antiperiodicExtremalDelay_eq_of_rem {s : ℝ} (hs : s ∈ Icc 1 2) (t : ℝ) :
    let u := t - stabilityLambda s * ⌊t / stabilityLambda s⌋
    (s ≠ 2 ∧ stabilityCut s ≤ u ∧ u < stabilityLambda s - 1 →
      antiperiodicExtremalDelay s t = extremalPeriodicDelay s t) ∧
    (¬ (s ≠ 2 ∧ stabilityCut s ≤ u ∧ u < stabilityLambda s - 1) →
      antiperiodicExtremalDelay s t = extremalPeriodicDelay s t - stabilityLambda s) := by
  have hP := two_le_stabilityLambda s hs
  rw [antiperiodicExtremalDelay_apply, extremalPeriodicDelay_apply]
  rcases eq_or_lt_of_le hs.2 with rfl | hs2
  · simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, not_false_eq_true, true_implies]
    rw [stabilityLambda_two]; exact ⟨False.elim, by split_ifs <;> ring⟩
  · have hcut := stabilityCut_ordering ⟨hs.1, hs2⟩
    simp only [hs2.ne, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    constructor <;> intro h <;> split_ifs <;> first
      | linarith | (exfalso; exact h ⟨by linarith, by linarith⟩)

/-- Uniform lag range `0 ≤ t - antiperiodicExtremalDelay s t ≤ stabilitySigma s`. -/
theorem sub_antiperiodicExtremalDelay_mem {s : ℝ} (hs : s ∈ Icc 1 2) (t : ℝ) :
    t - antiperiodicExtremalDelay s t ∈ Icc 0 (stabilitySigma s) := by
  have hP := two_le_stabilityLambda s hs; have hsub := extremalPeriodicDelay_sub_mem hs t
  have heq := antiperiodicExtremalDelay_eq_of_rem hs t; rw [stabilitySigma_def]
  by_cases hcond : s ≠ 2 ∧ stabilityCut s ≤ t - stabilityLambda s * ⌊t / stabilityLambda s⌋ ∧
      t - stabilityLambda s * ⌊t / stabilityLambda s⌋ < stabilityLambda s - 1
  · rw [heq.1 hcond]; exact ⟨hsub.1, by linarith [hsub.2]⟩
  · rw [heq.2 hcond]; exact ⟨by linarith [hsub.1], by linarith [hsub.2]⟩

/-- `ODE.antiperiodicExtremalDelay s` is an admissible delay on every ray `[a, ∞)`. -/
theorem isAdmissibleDelay_antiperiodicExtremalDelay {s : ℝ} (hs : s ∈ Icc 1 2) (a : ℝ) :
    IsAdmissibleDelay (antiperiodicExtremalDelay s) a :=
  isAdmissibleDelay_of_measurable (measurable_antiperiodicExtremalDelay s)
    (fun t _ ↦ by linarith [(sub_antiperiodicExtremalDelay_mem hs t).1])
    (tendsto_atTop_atTop.mpr fun M ↦ ⟨M + stabilitySigma s, fun t ht ↦ by
      linarith [(sub_antiperiodicExtremalDelay_mem hs t).2]⟩)

/-- Uniform bounds `t - stabilitySigma s ≤ tauMin (antiperiodicExtremalDelay s) t ≤ t - 1`. -/
theorem tauMin_antiperiodicExtremalDelay_bounds {s : ℝ} (hs : s ∈ Icc 1 2) (t : ℝ) :
    t - stabilitySigma s ≤ tauMin (antiperiodicExtremalDelay s) t ∧
      tauMin (antiperiodicExtremalDelay s) t ≤ t - 1 := by
  have hP := two_le_stabilityLambda s hs; have hP_pos : 0 < stabilityLambda s := by linarith
  have hbdd : BddBelow (antiperiodicExtremalDelay s '' Ici t) :=
    ⟨t - stabilitySigma s, fun y hy ↦ by
      rcases hy with ⟨v, hv, rfl⟩; have hv' : t ≤ v := hv
      linarith [(sub_antiperiodicExtremalDelay_mem hs v).2]⟩
  refine ⟨le_tauMin fun v hv ↦ by
    have hv' : t ≤ v := hv; linarith [(sub_antiperiodicExtremalDelay_mem hs v).2], ?_⟩
  let k : ℤ := ⌊t / stabilityLambda s⌋; let u : ℝ := t - stabilityLambda s * k
  have hrem := rem_mem_Ico hP_pos t
  rcases lt_or_ge u (stabilityLambda s - 1) with hu_lt | hu_ge
  · let v : ℝ := stabilityLambda s * k + (stabilityLambda s - 1 / 2)
    have htv : t ≤ v := by dsimp only [v, u, k] at hu_lt ⊢; linarith
    have hv_val : antiperiodicExtremalDelay s v = stabilityLambda s * k - 1 := by
      rw [show v = (stabilityLambda s - 1 / 2) + stabilityLambda s * k by dsimp only [v]; ring,
        antiperiodicExtremalDelay_add_mul, antiperiodicExtremalDelay_apply,
        floor_div_eq_zero hP_pos (by linarith) (by linarith)]
      rcases eq_or_lt_of_le hs.2 with rfl | hs2
      · rw [stabilityLambda_two]
        simp only [Int.cast_zero, mul_zero, sub_zero, zero_add, ↓reduceIte,
          show ¬ ((2 : ℝ) - 1 / 2 < 1) by norm_num]; ring
      · have hcut := stabilityCut_ordering ⟨hs.1, hs2⟩
        simp only [Int.cast_zero, mul_zero, sub_zero, zero_add, hs2.ne, ↓reduceIte,
          show ¬ (stabilityLambda s - 1 / 2 < s - 1) by linarith,
          show ¬ (stabilityLambda s - 1 / 2 < stabilityCut s) by linarith,
          show ¬ (stabilityLambda s - 1 / 2 < stabilityLambda s - 1) by linarith]; ring
    have hle := tauMin_le_apply hbdd htv; rw [hv_val] at hle
    dsimp only [k] at hle; linarith [hrem.1]
  · let v : ℝ := stabilityLambda s * ((k + 1 : ℤ) : ℝ)
    have htv : t ≤ v := by dsimp only [v, k]; push_cast; linarith [hrem.2]
    have hv_val : antiperiodicExtremalDelay s v = stabilityLambda s * k - 1 := by
      rw [show v = 0 + stabilityLambda s * ((k + 1 : ℤ) : ℝ) by dsimp only [v]; ring,
        antiperiodicExtremalDelay_add_mul, antiperiodicExtremalDelay_apply,
        floor_div_eq_zero hP_pos le_rfl hP_pos]
      rcases eq_or_lt_of_le hs.2 with rfl | hs2
      · rw [stabilityLambda_two]
        simp only [Int.cast_zero, mul_zero, sub_zero, zero_add, ↓reduceIte,
          show (0 : ℝ) < 1 by norm_num]; push_cast; ring
      · have hcut_pos := stabilityCut_pos hs
        simp only [Int.cast_zero, mul_zero, sub_zero, zero_add, hs2.ne, ↓reduceIte]
        split_ifs with h1; · push_cast; ring
        · have hs1 : s = 1 := by linarith [hs.1]
          rw [hs1]; push_cast; ring
    have hle := tauMin_le_apply hbdd htv; rw [hv_val] at hle
    dsimp only [u, k] at hu_ge hle; linarith

/-- Delay threshold `(t₁, ρ) = (stabilitySigma s + 1, 2 * stabilitySigma s + 3)` above `0`. -/
theorem hasDelayThreshold_antiperiodicExtremalDelay {s : ℝ} (hs : s ∈ Icc 1 2) :
    HasDelayThreshold (antiperiodicExtremalDelay s) 0
      (stabilitySigma s + 1) (2 * stabilitySigma s + 3) := by
  have hP := two_le_stabilityLambda s hs
  exact hasDelayThreshold_of_sub_le_tauMin (by rw [stabilitySigma_def]; linarith [hs.1])
    fun t ↦ (tauMin_antiperiodicExtremalDelay_bounds hs t).1

/-- Exact `sSup` integral delay `stabilitySigma s` on `Ici ρ` for `ODE.antiperiodicExtremalDelay s`.
-/
theorem sSup_integral_antiperiodicExtremalDelay {s : ℝ} (hs : s ∈ Icc 1 2) (ρ : ℝ) :
    BddAbove ((fun t ↦ ∫ _ in antiperiodicExtremalDelay s t..t, |(-1 : ℝ)|) '' Ici ρ) ∧
      sSup ((fun t ↦ ∫ _ in antiperiodicExtremalDelay s t..t, |(-1 : ℝ)|) '' Ici ρ) =
        stabilitySigma s := by
  have hint_eq : ∀ t : ℝ, ∫ _ in antiperiodicExtremalDelay s t..t, |(-1 : ℝ)| =
      t - antiperiodicExtremalDelay s t := fun t ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul, abs_neg, abs_one, mul_one]
  simp_rw [hint_eq]
  refine csSup_eq_of_le_of_forall_sub_lt (fun t _ ↦ (sub_antiperiodicExtremalDelay_mem hs t).2)
    fun ε hε ↦ ?_
  obtain ⟨t, ht, hlt, hnot⟩ := extremalPeriodicDelay_approx_witness hs ρ ε hε
  refine ⟨t, ht, ?_⟩
  rw [(antiperiodicExtremalDelay_eq_of_rem hs t).2 hnot, stabilitySigma_def]; linarith

/-- Uniform two-step delay and $L^1$ mass bounds for `ODE.antiperiodicExtremalDelay s`. -/
theorem antiperiodicExtremalDelay_uniform_bounds {s : ℝ} (hs : s ∈ Icc 1 2) (t : ℝ) :
    t - (tauMin (antiperiodicExtremalDelay s))^[2] t ≤ 2 * stabilitySigma s ∧
      2 ≤ ∫ _ in (tauMin (antiperiodicExtremalDelay s))^[2] t..t, |(-1 : ℝ)| := by
  have hb1 := tauMin_antiperiodicExtremalDelay_bounds hs t
  have hb2 := tauMin_antiperiodicExtremalDelay_bounds hs (tauMin (antiperiodicExtremalDelay s) t)
  rw [Function.iterate_succ_apply', Function.iterate_one,
    intervalIntegral.integral_const, smul_eq_mul, abs_neg, abs_one, mul_one]
  exact ⟨by linarith, by linarith⟩

private lemma antiperiodicExtremalSol_delay_eq {s u : ℝ} (hs : s ∈ Icc 1 2) (hu0 : 0 < u)
    (huP : u < stabilityLambda s) (hu1 : u ≠ s - 1) (hu2 : u ≠ stabilityCut s)
    (hu3 : u ≠ stabilityLambda s - 1) :
    antiperiodicExtremalSol s (antiperiodicExtremalDelay s u) =
      -extremalPeriodicCoeff s u * extremalPeriodicSol s (extremalPeriodicDelay s u) := by
  have hP := two_le_stabilityLambda s hs
  have hfl : ⌊u / stabilityLambda s⌋ = 0 := floor_div_eq_zero (by linarith) hu0.le huP
  have heq := antiperiodicExtremalDelay_eq_of_rem hs u; dsimp only at heq
  rw [hfl, Int.cast_zero, mul_zero, sub_zero] at heq
  by_cases hcond : s ≠ 2 ∧ stabilityCut s ≤ u ∧ u < stabilityLambda s - 1
  · have hcut := stabilityCut_ordering ⟨hs.1, lt_of_le_of_ne hs.2 hcond.1⟩
    have hτ : extremalPeriodicDelay s u = u := by
      rw [extremalPeriodicDelay_apply, hfl]; simp only [Int.cast_zero, mul_zero, sub_zero, zero_add,
        hcond.1, ↓reduceIte, show ¬ u < s - 1 by linarith, show ¬ u < stabilityCut s by linarith,
        hcond.2.2]
    have hc : extremalPeriodicCoeff s u = -1 := by
      rw [extremalPeriodicCoeff_apply, hfl]; simp only [Int.cast_zero, mul_zero, sub_zero,
        hcond.2.2, ↓reduceIte]
    rw [heq.1 hcond, hτ, hc, neg_neg, one_mul,
      antiperiodicExtremalSol_eq_extremal_on_Icc hs ⟨hu0.le, huP.le⟩]
  · rw [heq.2 hcond]
    rcases lt_or_gt_of_ne hu3 with hu_lt_P1 | hu_gt_P1
    · have hc : extremalPeriodicCoeff s u = -1 := by
        rw [extremalPeriodicCoeff_apply, hfl]; simp only [Int.cast_zero, mul_zero, sub_zero,
          hu_lt_P1, ↓reduceIte]
      have hτ_mem : extremalPeriodicDelay s u ∈ Ico (-1 : ℝ) 0 := by
        rw [extremalPeriodicDelay_apply, hfl]
        simp only [Int.cast_zero, mul_zero, sub_zero, zero_add]
        rcases eq_or_lt_of_le hs.2 with rfl | hs2
        · have hu_lt1 : u < 1 := by rw [stabilityLambda_two] at hu_lt_P1; linarith
          simp only [↓reduceIte, hu_lt1]; norm_num
        · have hcut_lt : u < stabilityCut s := by
            by_contra hnot; exact hcond ⟨hs2.ne, not_lt.mp hnot, hu_lt_P1⟩
          have hsqrt1 : 1 < Real.sqrt (2 * s) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith [hs.1])
          have hcut_sub : stabilityCut s - s = 1 - Real.sqrt (2 * s) := by
            rw [stabilityCut_def]; ring
          simp only [hs2.ne, ↓reduceIte]; split_ifs <;> exact ⟨by linarith, by linarith⟩
      have hmem_add : extremalPeriodicDelay s u + stabilityLambda s ∈
          Icc 0 (stabilityLambda s) := ⟨by linarith [hτ_mem.1], by linarith [hτ_mem.2]⟩
      rw [hc, neg_neg, one_mul, show extremalPeriodicDelay s u - stabilityLambda s =
          (extremalPeriodicDelay s u + stabilityLambda s) + stabilityLambda s * ((-2 : ℤ) : ℝ) by
            push_cast; ring, antiperiodicExtremalSol_add_mul hs]
      conv_rhs => rw [show extremalPeriodicDelay s u =
        (extremalPeriodicDelay s u + stabilityLambda s) + stabilityLambda s * ((-1 : ℤ) : ℝ) by
          push_cast; ring, extremalPeriodicSol_add_mul]
      rw [antiperiodicExtremalSol_eq_extremal_on_Icc hs hmem_add,
        show (-1 : ℝ) ^ (-2 : ℤ) = 1 by norm_num, one_mul]
    · have hc : extremalPeriodicCoeff s u = 1 := by
        rw [extremalPeriodicCoeff_apply, hfl]; simp only [Int.cast_zero, mul_zero, sub_zero,
          not_lt.mpr hu_gt_P1.le, ↓reduceIte]
      have hτ_mem : extremalPeriodicDelay s u ∈ Icc 0 (stabilityLambda s) := by
        rw [extremalPeriodicDelay_apply, hfl]
        simp only [Int.cast_zero, mul_zero, sub_zero, zero_add]
        rcases eq_or_lt_of_le hs.2 with rfl | hs2
        · have hu_gt1 : 1 < u := by rw [stabilityLambda_two] at hu_gt_P1; linarith
          simp only [↓reduceIte, not_lt.mpr hu_gt1.le]; exact ⟨zero_le_one, by linarith⟩
        · have hcut := stabilityCut_ordering ⟨hs.1, hs2⟩
          simp only [hs2.ne, ↓reduceIte, show ¬ u < s - 1 by linarith,
            show ¬ u < stabilityCut s by linarith, not_lt.mpr hu_gt_P1.le]
          exact ⟨by linarith, by linarith⟩
      rw [hc, neg_one_mul, show extremalPeriodicDelay s u - stabilityLambda s =
          extremalPeriodicDelay s u + stabilityLambda s * ((-1 : ℤ) : ℝ) by push_cast; ring,
        antiperiodicExtremalSol_add_mul hs, antiperiodicExtremalSol_eq_extremal_on_Icc hs hτ_mem,
        show (-1 : ℝ) ^ (-1 : ℤ) = -1 by norm_num, neg_one_mul]

private noncomputable def antiperiodicBadSet (s : ℝ) : Set ℝ :=
  {v : ℝ | ∃ n : ℤ, v = stabilityLambda s * n} ∪
    {v : ℝ | ∃ n : ℤ, ∃ r ∈ ({s - 1, stabilityCut s, stabilityLambda s - 1} : Set ℝ),
      v = stabilityLambda s * n + r}

private lemma antiperiodicExtremal_hasDerivAt {s : ℝ} (hs : s ∈ Icc 1 2) {t : ℝ}
    (ht : t ∉ antiperiodicBadSet s) :
    HasDerivAt (antiperiodicExtremalSol s)
      (-(-1 : ℝ → ℝ) t * antiperiodicExtremalSol s (antiperiodicExtremalDelay s t)) t := by
  have hP : 0 < stabilityLambda s := by linarith [two_le_stabilityLambda s hs]
  refine hasDerivAt_of_twisted_periodic hP (antiperiodicExtremalSol_add_mul hs) (fun _ _ ↦ rfl)
    (antiperiodicExtremalDelay_add_mul s) (fun u hu ↦ ?_) ht
  have hev : antiperiodicExtremalSol s =ᶠ[𝓝 u] extremalPeriodicSol s := by
    filter_upwards [isOpen_Ioo.mem_nhds hu.1] with v hv
    exact antiperiodicExtremalSol_eq_extremal_on_Icc hs ⟨hv.1.le, hv.2.le⟩
  have hy := (hasDerivAt_extremalPeriodicSol_Ioo hs hu.1.1 hu.1.2 (fun h ↦ hu.2 (Or.inl h))
    (fun h ↦ hu.2 (Or.inr (Or.inl h))) (fun h ↦ hu.2 (Or.inr (Or.inr h)))).congr_of_eventuallyEq
      hev
  rw [← antiperiodicExtremalSol_delay_eq hs hu.1.1 hu.1.2 (fun h ↦ hu.2 (Or.inl h))
    (fun h ↦ hu.2 (Or.inr (Or.inl h))) (fun h ↦ hu.2 (Or.inr (Or.inr h)))] at hy
  convert hy using 1; simp only [Pi.neg_apply, Pi.one_apply, neg_neg, one_mul]

private lemma antiperiodicExtremal_ac_and_sol {s : ℝ} (hs : s ∈ Icc 1 2) :
    (∀ b : ℝ, IsLocallyACOnIci (antiperiodicExtremalSol s) b) ∧
      (∀ t₀ : ℝ, IsLinearDelaySolOn (-1) (antiperiodicExtremalDelay s) t₀
        (antiperiodicExtremalSol s)) :=
  isLocallyACOnIci_and_isLinearDelaySolOn_of_bound (continuous_antiperiodicExtremalSol hs)
    (fun t ↦ by rw [abs_antiperiodicExtremalSol hs]; exact (extremalPeriodicSol_mem_Icc hs t).2)
    ((measurable_const : Measurable (1 : ℝ → ℝ)).neg)
    (fun _ ↦ by simp only [Pi.neg_apply, abs_neg]; exact abs_one.le)
    (measurable_antiperiodicExtremalDelay s)
    (countable_period_shifts (stabilityLambda s) (((Set.countable_singleton _).insert _).insert _))
    fun _ ht ↦ antiperiodicExtremal_hasDerivAt hs ht

/-- `ODE.antiperiodicExtremalSol s` is locally absolutely continuous on `[b, ∞)`. -/
theorem isLocallyACOnIci_antiperiodicExtremalSol {s : ℝ} (hs : s ∈ Icc 1 2) (b : ℝ) :
    IsLocallyACOnIci (antiperiodicExtremalSol s) b := (antiperiodicExtremal_ac_and_sol hs).1 b

/-- `ODE.antiperiodicExtremalSol s` solves `x'(t) + (-1) * x(τ̃_s(t)) = 0` on `[t₀, ∞)`. -/
theorem isLinearDelaySolOn_antiperiodicExtremalSol {s : ℝ} (hs : s ∈ Icc 1 2) (t₀ : ℝ) :
    IsLinearDelaySolOn (-1) (antiperiodicExtremalDelay s) t₀ (antiperiodicExtremalSol s) :=
  (antiperiodicExtremal_ac_and_sol hs).2 t₀

/-- `ODE.antiperiodicExtremalSol s` is $\Lambda(s)$-rapidly oscillating with respect to `-1`. -/
theorem isRapidlyOscillating_antiperiodicExtremalSol {s : ℝ} (hs : s ∈ Icc 1 2) (t₀ : ℝ) :
    IsRapidlyOscillating (-1) t₀ (stabilityLambda s) (antiperiodicExtremalSol s) := by
  have hP := two_le_stabilityLambda s hs
  refine isRapidlyOscillating_of_period_zero_integral (by linarith : 0 < stabilityLambda s)
    (by linarith) (fun k ↦ by
      rw [antiperiodicExtremalSol_apply, extremalPeriodicSol_zero_mul hs k, mul_zero])
    (fun k A B h1 _ h2 ↦ ?_) t₀
  rw [integral_abs_eq_sub_of_abs_eq_one (c := (-1 : ℝ → ℝ)) (fun _ ↦ by norm_num)]
  push_cast at h2; linarith

/-! ### 3b. Lillo's Antiperiodic Profile `lilloExtremalSol` -/

/-- Lillo's antiperiodic extremal profile $g$ on $\mathbb{R}$ with half-period
$P_L = \Lambda(9/8) = 13/8 + \ln 2$. -/
noncomputable def lilloExtremalSol (t : ℝ) : ℝ :=
  let P := stabilityLambda (9 / 8); let n := ⌊t / P⌋; let u := t - P * n
  (-1 : ℝ) ^ n * if u ≤ 9 / 8 then 1 - u
    else if u ≤ 13 / 8 then -1 / 8 - (u - 9 / 8) + (u - 9 / 8) ^ 2 / 2
    else -1 / 2 * Real.exp (u - 13 / 8)

/-- Definitional unfolding of `ODE.lilloExtremalSol`. -/
theorem lilloExtremalSol_def : lilloExtremalSol = fun t ↦
    let P := stabilityLambda (9 / 8); let n := ⌊t / P⌋; let u := t - P * n
    (-1 : ℝ) ^ n * if u ≤ 9 / 8 then 1 - u
      else if u ≤ 13 / 8 then -1 / 8 - (u - 9 / 8) + (u - 9 / 8) ^ 2 / 2
      else -1 / 2 * Real.exp (u - 13 / 8) := rfl

/-- Pointwise evaluation of `ODE.lilloExtremalSol`. -/
@[simp, grind =] theorem lilloExtremalSol_apply (t : ℝ) : lilloExtremalSol t =
    (-1 : ℝ) ^ ⌊t / stabilityLambda (9 / 8)⌋ *
      if t - stabilityLambda (9 / 8) * ⌊t / stabilityLambda (9 / 8)⌋ ≤ 9 / 8 then
        1 - (t - stabilityLambda (9 / 8) * ⌊t / stabilityLambda (9 / 8)⌋)
      else if t - stabilityLambda (9 / 8) * ⌊t / stabilityLambda (9 / 8)⌋ ≤ 13 / 8 then
        -1 / 8 - (t - stabilityLambda (9 / 8) * ⌊t / stabilityLambda (9 / 8)⌋ - 9 / 8) +
          (t - stabilityLambda (9 / 8) * ⌊t / stabilityLambda (9 / 8)⌋ - 9 / 8) ^ 2 / 2
      else -1 / 2 * Real.exp
        (t - stabilityLambda (9 / 8) * ⌊t / stabilityLambda (9 / 8)⌋ - 13 / 8) := rfl

private lemma stabilityLambda_nine_eighths_gt_13_8 : 13 / 8 < stabilityLambda (9 / 8) := by
  rw [stabilityLambda_nine_eighths]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

private lemma lilloExtremalSol_add_mul (t : ℝ) (n : ℤ) :
    lilloExtremalSol (t + stabilityLambda (9 / 8) * n) = (-1 : ℝ) ^ n * lilloExtremalSol t :=
  antiperiodic_of_rem (by linarith [stabilityLambda_nine_eighths_gt_13_8])
    (fun u ↦ if u ≤ 9 / 8 then 1 - u else if u ≤ 13 / 8 then
      -1 / 8 - (u - 9 / 8) + (u - 9 / 8) ^ 2 / 2 else -1 / 2 * Real.exp (u - 13 / 8)) t n

/-- Explicit linear formula `lilloExtremalSol t = 1 - t` on `[0, 9 / 8]`. -/
theorem lilloExtremalSol_of_mem_left {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (9 / 8)) :
    lilloExtremalSol t = 1 - t := by
  have hP := stabilityLambda_nine_eighths_gt_13_8
  rw [lilloExtremalSol_apply, floor_div_eq_zero (by linarith) ht.1 (by linarith [ht.2])]
  simp only [Int.cast_zero, mul_zero, sub_zero, zpow_zero, one_mul, ht.2, ↓reduceIte]

/-- Explicit quadratic formula on `[9 / 8, 13 / 8]` for `ODE.lilloExtremalSol`. -/
theorem lilloExtremalSol_of_mem_mid {t : ℝ} (ht : t ∈ Icc (9 / 8 : ℝ) (13 / 8)) :
    lilloExtremalSol t = -1 / 8 - (t - 9 / 8) + (t - 9 / 8) ^ 2 / 2 := by
  have hP := stabilityLambda_nine_eighths_gt_13_8
  rw [lilloExtremalSol_apply,
    floor_div_eq_zero (by linarith) (by linarith [ht.1]) (by linarith [ht.2])]
  simp only [Int.cast_zero, mul_zero, sub_zero, zpow_zero, one_mul]
  rcases ht.1.eq_or_lt with rfl | hgt; · norm_num
  · simp only [not_le.mpr hgt, ↓reduceIte, ht.2]

/-- Explicit exponential formula on `[13 / 8, stabilityLambda (9 / 8)]`. -/
theorem lilloExtremalSol_of_mem_right {t : ℝ}
    (ht : t ∈ Icc (13 / 8 : ℝ) (stabilityLambda (9 / 8))) :
    lilloExtremalSol t = -1 / 2 * Real.exp (t - 13 / 8) := by
  have hP := stabilityLambda_nine_eighths_gt_13_8
  rcases ht.2.lt_or_eq with hlt | rfl
  · rw [lilloExtremalSol_apply, floor_div_eq_zero (by linarith) (by linarith [ht.1]) hlt]
    simp only [Int.cast_zero, mul_zero, sub_zero, zpow_zero, one_mul]
    rcases ht.1.eq_or_lt with rfl | hgt; · norm_num
    · simp only [show ¬ (t ≤ 9 / 8) by linarith, not_le.mpr hgt, ↓reduceIte]
  · rw [show stabilityLambda (9 / 8) = 0 + stabilityLambda (9 / 8) * ((1 : ℤ) : ℝ) by
        push_cast; ring, lilloExtremalSol_add_mul,
      lilloExtremalSol_of_mem_left ⟨le_rfl, by norm_num⟩, stabilityLambda_nine_eighths,
      show (0 : ℝ) + (13 / 8 + Real.log 2) * ((1 : ℤ) : ℝ) - 13 / 8 = Real.log 2 by
        push_cast; ring, Real.exp_log (by norm_num)]
    norm_num

/-- Integral identity `lilloExtremalSol t = -1 / 8 - ∫ v in 0..(t - 9 / 8), (1 - v)` on
`[9 / 8, 13 / 8]`. -/
theorem lilloExtremalSol_eq_integral_mid {t : ℝ} (ht : t ∈ Icc (9 / 8 : ℝ) (13 / 8)) :
    lilloExtremalSol t = -1 / 8 - ∫ v in (0 : ℝ)..(t - 9 / 8), (1 - v) := by
  have hd : ∀ v ∈ uIcc (0 : ℝ) (t - 9 / 8),
      HasDerivAt (fun w : ℝ ↦ w - w * w / 2) (1 - v) v := fun v _ ↦ by
    have hmul : HasDerivAt (fun w : ℝ ↦ w * w) (v + v) v := by
      convert (hasDerivAt_id' v).fun_mul (hasDerivAt_id' v) using 1; ring
    convert (hasDerivAt_id' v).sub (hmul.div_const 2) using 1; ring
  rw [lilloExtremalSol_of_mem_mid ht, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.sub continuous_id).intervalIntegrable _ _)]; ring

/-- Global shift identity matching Lillo's profile to `ODE.antiperiodicExtremalSol (9 / 8)`. -/
theorem lilloExtremalSol_add_one_eq_antiperiodic (t : ℝ) :
    lilloExtremalSol (t + 1) = antiperiodicExtremalSol (9 / 8) (t + stabilityLambda (9 / 8)) := by
  have hs : (9 / 8 : ℝ) ∈ Icc 1 2 := by norm_num
  have hP := stabilityLambda_nine_eighths_gt_13_8
  let P := stabilityLambda (9 / 8); let n : ℤ := ⌊t / P⌋; let u : ℝ := t - P * n
  have hrem := rem_mem_Ico (by linarith : 0 < P) t
  rw [show t = u + P * n by dsimp only [u]; ring, show u + P * n + 1 = (u + 1) + P * n by ring,
    show u + P * n + P = (u + P) + P * n by ring,
    lilloExtremalSol_add_mul, antiperiodicExtremalSol_add_mul hs]
  congr 1; rw [antiperiodicExtremalSol_add_period hs,
    antiperiodicExtremalSol_eq_extremal_on_Icc hs ⟨hrem.1, hrem.2.le⟩]
  rcases le_or_gt u (1 / 8) with hu1 | hu1
  · rw [lilloExtremalSol_of_mem_left ⟨by linarith [hrem.1], by linarith⟩,
      extremalPeriodicSol_of_mem_left hs ⟨hrem.1, by linarith⟩,
      stabilityPsi_of_le_sub_one (by linarith)]; ring
  · rcases le_or_gt u (5 / 8) with hu2 | hu2
    · rw [lilloExtremalSol_of_mem_mid ⟨by linarith, by linarith⟩,
        extremalPeriodicSol_of_mem_left hs ⟨hrem.1, by linarith⟩,
        stabilityPsi_of_mem_mid (by linarith) (by rw [stabilityCut_nine_eighths]; exact hu2)]; ring
    · rcases le_or_gt u (P - 1) with hu3 | hu3
      · have hsqrt98 : Real.sqrt (2 * ((9 : ℝ) / 8)) = 3 / 2 := by
          rw [show (2 : ℝ) * (9 / 8) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [lilloExtremalSol_of_mem_right ⟨by linarith, by linarith⟩,
          extremalPeriodicSol_of_mem_left hs ⟨hrem.1, hu3⟩,
          stabilityPsi_of_mem_right hs (by rw [stabilityCut_nine_eighths]; linarith) hu3,
          stabilityCut_nine_eighths, hsqrt98, show u + 1 - 13 / 8 = u - 5 / 8 by ring]; ring
      · rw [show u + 1 = (u + 1 - P) + P * ((1 : ℤ) : ℝ) by push_cast; ring,
          lilloExtremalSol_add_mul,
          lilloExtremalSol_of_mem_left ⟨by linarith, by linarith [hrem.2]⟩,
          extremalPeriodicSol_of_mem_right hs ⟨hu3.le, hrem.2.le⟩, zpow_one]; ring

private lemma lilloExtremalSol_eq_shift (t : ℝ) :
    lilloExtremalSol t = antiperiodicExtremalSol (9 / 8) (t + (stabilityLambda (9 / 8) - 1)) := by
  have h := lilloExtremalSol_add_one_eq_antiperiodic (t - 1)
  rwa [sub_add_cancel, show t - 1 + stabilityLambda (9 / 8) = t + (stabilityLambda (9 / 8) - 1) by
    ring] at h

/-- `ODE.lilloExtremalSol` is oscillatory. -/
theorem isOscillatory_lilloExtremalSol : IsOscillatory lilloExtremalSol := fun T ↦ by
  obtain ⟨u, _, hy⟩ := isOscillatory_antiperiodicExtremalSol (by norm_num : (9 / 8 : ℝ) ∈ Icc 1 2)
    (T + (stabilityLambda (9 / 8) - 1))
  exact ⟨u - (stabilityLambda (9 / 8) - 1), by linarith,
    by rw [lilloExtremalSol_eq_shift, sub_add_cancel, hy]⟩

/-- `ODE.lilloExtremalSol` does not converge to `0` as `t → +∞`. -/
theorem not_tendsto_zero_lilloExtremalSol : ¬ Tendsto lilloExtremalSol atTop (𝓝 0) := by
  intro htend
  have hcomp : Tendsto (fun u : ℝ ↦ lilloExtremalSol (u - (stabilityLambda (9 / 8) - 1)))
      atTop (𝓝 0) :=
    htend.comp (tendsto_atTop_add_const_right atTop (-(stabilityLambda (9 / 8) - 1)) tendsto_id)
  rw [show (fun u ↦ lilloExtremalSol (u - (stabilityLambda (9 / 8) - 1))) =
      antiperiodicExtremalSol (9 / 8) from funext fun u ↦ by
        rw [lilloExtremalSol_eq_shift, sub_add_cancel]] at hcomp
  exact not_tendsto_zero_antiperiodicExtremalSol (by norm_num : (9 / 8 : ℝ) ∈ Icc 1 2) hcomp

/-- The retarded argument associated to Lillo's profile `ODE.lilloExtremalSol`. -/
noncomputable def lilloExtremalDelay (t : ℝ) : ℝ :=
  antiperiodicExtremalDelay (9 / 8) (t + (stabilityLambda (9 / 8) - 1)) -
    (stabilityLambda (9 / 8) - 1)

/-- Definitional unfolding of `ODE.lilloExtremalDelay`. -/
theorem lilloExtremalDelay_def : lilloExtremalDelay = fun t ↦
    antiperiodicExtremalDelay (9 / 8) (t + (stabilityLambda (9 / 8) - 1)) -
      (stabilityLambda (9 / 8) - 1) := rfl

/-- Pointwise evaluation of `ODE.lilloExtremalDelay`. -/
@[simp, grind =] theorem lilloExtremalDelay_apply (t : ℝ) : lilloExtremalDelay t =
    antiperiodicExtremalDelay (9 / 8) (t + (stabilityLambda (9 / 8) - 1)) -
      (stabilityLambda (9 / 8) - 1) := rfl

/-- `ODE.lilloExtremalDelay` is an admissible delay on every ray `[a, ∞)`. -/
theorem isAdmissibleDelay_lilloExtremalDelay (a : ℝ) : IsAdmissibleDelay lilloExtremalDelay a := by
  have hs : (9 / 8 : ℝ) ∈ Icc 1 2 := by norm_num
  refine isAdmissibleDelay_of_measurable (by rw [lilloExtremalDelay_def]; exact
      ((measurable_antiperiodicExtremalDelay (9 / 8)).comp (measurable_id.add_const _)).sub_const _)
    (fun t _ ↦ by rw [lilloExtremalDelay_apply]; linarith
      [(sub_antiperiodicExtremalDelay_mem hs (t + (stabilityLambda (9 / 8) - 1))).1])
    (tendsto_atTop_atTop.mpr fun M ↦ ⟨M + stabilitySigma (9 / 8), fun t ht ↦ by
      rw [lilloExtremalDelay_apply]
      linarith [(sub_antiperiodicExtremalDelay_mem hs (t + (stabilityLambda (9 / 8) - 1))).2]⟩)

/-- Delay threshold `(t₁, ρ) = (stabilitySigma (9 / 8) + 1, 2 * stabilitySigma (9 / 8) + 3)`. -/
theorem hasDelayThreshold_lilloExtremalDelay :
    HasDelayThreshold lilloExtremalDelay 0
      (stabilitySigma (9 / 8) + 1) (2 * stabilitySigma (9 / 8) + 3) := by
  have hs : (9 / 8 : ℝ) ∈ Icc 1 2 := by norm_num
  have hsig_pos : 0 < stabilitySigma (9 / 8) := by
    rw [stabilitySigma_nine_eighths]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  exact hasDelayThreshold_of_sub_le_tauMin hsig_pos fun t ↦ le_tauMin fun v _ ↦ by
    rw [lilloExtremalDelay_apply]
    linarith [(sub_antiperiodicExtremalDelay_mem hs (v + (stabilityLambda (9 / 8) - 1))).2]

/-- `ODE.lilloExtremalSol` solves `x'(t) + (-1) * x(lilloExtremalDelay t) = 0` on `[t₀, ∞)`. -/
theorem isLinearDelaySolOn_lilloExtremalSol (t₀ : ℝ) :
    IsLinearDelaySolOn (-1) lilloExtremalDelay t₀ lilloExtremalSol := by
  have hs : (9 / 8 : ℝ) ∈ Icc 1 2 := by norm_num
  let Δ : ℝ := stabilityLambda (9 / 8) - 1
  have hcont : Continuous lilloExtremalSol := by
    rw [show lilloExtremalSol = fun t ↦ antiperiodicExtremalSol (9 / 8) (t + Δ) from
      funext lilloExtremalSol_eq_shift]
    exact (continuous_antiperiodicExtremalSol hs).comp (continuous_id.add continuous_const)
  have hτ_meas : Measurable lilloExtremalDelay := by
    rw [lilloExtremalDelay_def]
    exact ((measurable_antiperiodicExtremalDelay (9 / 8)).comp
      (measurable_id.add_const _)).sub_const _
  refine (isLocallyACOnIci_and_isLinearDelaySolOn_of_bound hcont
    (fun t ↦ by
      rw [lilloExtremalSol_eq_shift, abs_antiperiodicExtremalSol hs]
      exact (extremalPeriodicSol_mem_Icc hs _).2)
    ((measurable_const : Measurable (1 : ℝ → ℝ)).neg)
    (fun _ ↦ by simp only [Pi.neg_apply, abs_neg]; exact abs_one.le) hτ_meas
    ((countable_period_shifts (stabilityLambda (9 / 8))
      (((Set.countable_singleton (stabilityLambda (9 / 8) - 1)).insert
        (stabilityCut (9 / 8))).insert (9 / 8 - 1))).image (fun v ↦ v - Δ))
    fun t ht ↦ ?_).2 t₀
  have ht_shift : t + Δ ∉ antiperiodicBadSet (9 / 8) := fun hmem ↦ ht ⟨t + Δ, hmem, by ring⟩
  have hcomp := (((antiperiodicExtremal_hasDerivAt hs ht_shift).comp t
    ((hasDerivAt_id' t).add_const Δ)).congr_deriv (mul_one _)).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ lilloExtremalSol_eq_shift v)
  have hc_eq : (-1 : ℝ → ℝ) (t + Δ) = (-1 : ℝ → ℝ) t := rfl
  have heq : antiperiodicExtremalSol (9 / 8) (antiperiodicExtremalDelay (9 / 8) (t + Δ)) =
      lilloExtremalSol (lilloExtremalDelay t) := by
    rw [lilloExtremalSol_eq_shift, lilloExtremalDelay_apply, sub_add_cancel]
  rw [hc_eq, heq] at hcomp; exact hcomp

/-- Exact `sSup` integral delay `11 / 4 + Real.log 2` on `Ici ρ` for `ODE.lilloExtremalDelay`. -/
theorem sSup_integral_lilloExtremalDelay (ρ : ℝ) :
    BddAbove ((fun t ↦ ∫ _ in lilloExtremalDelay t..t, |(-1 : ℝ)|) '' Ici ρ) ∧
      sSup ((fun t ↦ ∫ _ in lilloExtremalDelay t..t, |(-1 : ℝ)|) '' Ici ρ) =
        11 / 4 + Real.log 2 := by
  have hs : (9 / 8 : ℝ) ∈ Icc 1 2 := by norm_num
  let Δ : ℝ := stabilityLambda (9 / 8) - 1
  have himg : (fun t ↦ ∫ _ in lilloExtremalDelay t..t, |(-1 : ℝ)|) '' Ici ρ =
      (fun u ↦ ∫ _ in antiperiodicExtremalDelay (9 / 8) u..u, |(-1 : ℝ)|) '' Ici (ρ + Δ) := by
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t + Δ, show ρ + Δ ≤ t + Δ by linarith [mem_Ici.mp ht], ?_⟩; dsimp only
      rw [lilloExtremalDelay_apply, intervalIntegral.integral_const,
        intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, abs_neg, abs_one, mul_one,
        mul_one]; dsimp only [Δ]; ring
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u - Δ, show ρ ≤ u - Δ by linarith [mem_Ici.mp hu], ?_⟩; dsimp only
      rw [lilloExtremalDelay_apply, intervalIntegral.integral_const,
        intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, abs_neg, abs_one, mul_one,
        mul_one]; dsimp only [Δ]; rw [sub_add_cancel]; ring
  rw [himg, ← stabilitySigma_nine_eighths]
  exact sSup_integral_antiperiodicExtremalDelay hs (ρ + Δ)

/-- `ODE.lilloExtremalSol` is `(13 / 8 + Real.log 2)`-rapidly oscillating with respect to `-1`. -/
theorem isRapidlyOscillating_lilloExtremalSol (t₀ : ℝ) :
    IsRapidlyOscillating (-1) t₀ (13 / 8 + Real.log 2) lilloExtremalSol := by
  have hs : (9 / 8 : ℝ) ∈ Icc 1 2 := by norm_num
  let Δ : ℝ := stabilityLambda (9 / 8) - 1
  have hrap := isRapidlyOscillating_antiperiodicExtremalSol hs (t₀ + Δ)
  rw [isRapidlyOscillating_iff] at hrap ⊢; obtain ⟨hℓ, _, t₁, ht₁, hbd⟩ := hrap
  refine ⟨by rw [← stabilityLambda_nine_eighths]; exact hℓ, isOscillatory_lilloExtremalSol,
    t₁ - Δ, by linarith, fun A B hA hAB hnozero ↦ ?_⟩
  rw [← stabilityLambda_nine_eighths]
  have h1 := hbd (A := A + Δ) (B := B + Δ) (by linarith) (by linarith) fun v hv ↦ by
    have hv' := hnozero (v - Δ) ⟨by linarith [hv.1], by linarith [hv.2]⟩
    rwa [lilloExtremalSol_eq_shift, sub_add_cancel] at hv'
  simpa [intervalIntegral.integral_const] using h1

end AntiperiodicExtremal

end ODE
