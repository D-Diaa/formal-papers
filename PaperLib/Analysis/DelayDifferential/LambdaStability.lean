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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-!
# Sharp $(\Lambda(s), s)$-Stability and Exponential Contraction Decay

Sharp $(\Lambda(s), s)$-stability criterion and quantitative exponential decay for $\ell$-rapidly
oscillating solutions of $x'(t) + c(t) x(\tau(t)) = 0$ on $[t_0, \infty)$ with locally integrable
$c$ of arbitrary sign and admissible measurable delay $\tau$.

## Main declarations

* Thresholds & contraction parameters: `ODE.hasDelayThreshold_of_isAdmissibleDelay`,
  `ODE.hasDelayThreshold_zero_of_isAdmissibleDelay`, `ODE.existsUnique_lambdaContractionParam`,
  `ODE.lambdaContractionParam`, `ODE.lambdaStrictThreshold`, `ODE.lambdaContractionFactor`.
* $(\Lambda(s), s)$-stability (`\label{thm:dd-lambda-stability}`):
  `ODE.lambda_contraction_of_param`, `ODE.lambda_contraction_of_le`, `ODE.lambda_contraction`,
  `ODE.bounded_of_isRapidlyOscillating_of_le`, `ODE.bounded_of_isRapidlyOscillating_of_sSup_le`,
  `ODE.tendsto_zero_of_isRapidlyOscillating_of_lt`,
  `ODE.tendsto_zero_of_isRapidlyOscillating_of_sSup_lt`.
* Exponential decay (`\label{thm:dd-exponential-decay}`): `ODE.exp_decay_of_zero_contraction`,
  `ODE.exp_decay_of_isRapidlyOscillating_lt_two_explicit`,
  `ODE.exp_decay_of_isRapidlyOscillating_lt_two`,
  `ODE.exp_decay_of_isRapidlyOscillating_lt_stabilityLambda_explicit`,
  `ODE.exp_decay_of_isRapidlyOscillating_lt_stabilityLambda`,
  `ODE.exp_decay_of_isRapidlyOscillating_sSup_lt_stabilityLambda`.
* Witnesses: `ODE.lambdaContractionFactor_two_one`, `ODE.hasDelayThreshold_rapidSawtoothDecayDelay`,
  `ODE.exp_decay_rapidSawtoothDecaySol`, `ODE.hasDelayThreshold_rapidSawtoothPeriodicDelay`,
  `ODE.sSup_integral_rapidSawtoothPeriodicCoeff`, `ODE.bounded_rapidSawtoothPeriodicSol`,
  `ODE.sharpness_boundary_rapidSawtoothPeriodicSol`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### 1. Delay Threshold Helpers from `IsAdmissibleDelay` -/

section DelayThresholdHelpers

/-- Construct `ODE.HasDelayThreshold` directly from `ODE.IsAdmissibleDelay`. -/
theorem hasDelayThreshold_of_isAdmissibleDelay {τ : ℝ → ℝ} {a t₁ ρ : ℝ}
    (hτ : IsAdmissibleDelay τ a) (hat₁ : a ≤ t₁) (hbdd : BddBelow (τ '' Ici t₁))
    (ha_lt : a < tauMin τ t₁)
    (hsInf : sInf {t : ℝ | a < t ∧ BddBelow (τ '' Ici t) ∧ t₁ < tauMin τ t} < ρ) :
    HasDelayThreshold τ a t₁ ρ := by
  rw [hasDelayThreshold_iff]; refine ⟨hat₁, hbdd, ha_lt, ?_, hsInf⟩
  obtain ⟨T₀, hT₀⟩ := bddBelow_image_Ici_of_tendsto hτ.tendsto
  obtain ⟨T₁, hT₁⟩ := tendsto_atTop_atTop.mp (tendsto_tauMin_atTop hτ.tendsto) (t₁ + 1)
  refine ⟨max (a + 1) (max T₀ T₁), by linarith [le_max_left (a + 1) (max T₀ T₁)],
    hT₀ _ ((le_max_left T₀ T₁).trans (le_max_right (a + 1) _)), ?_⟩
  linarith [hT₁ _ ((le_max_right T₀ T₁).trans (le_max_right (a + 1) _))]

/-- Simplified `ODE.HasDelayThreshold` constructor at basepoint `a = 0`. -/
theorem hasDelayThreshold_zero_of_isAdmissibleDelay {τ : ℝ → ℝ} {t₁ ρ : ℝ}
    (hτ : IsAdmissibleDelay τ 0) (ht₁ : 0 ≤ t₁) (hpos : 0 < tauMin τ t₁)
    (hsInf : sInf {t : ℝ | 0 < t ∧ t₁ < tauMin τ t} < ρ) : HasDelayThreshold τ 0 t₁ ρ := by
  have hbdd : BddBelow (τ '' Ici t₁) := by
    by_contra hnot
    linarith [show tauMin τ t₁ = 0 by rw [tauMin_apply, Real.sInf_of_not_bddBelow hnot]]
  rw [← setOf_lt_tauMin_zero_eq ht₁] at hsInf
  exact hasDelayThreshold_of_isAdmissibleDelay hτ ht₁ hbdd hpos hsInf

end DelayThresholdHelpers

/-! ### 2. Fixed-Point Contraction Parameter for $\Lambda(s)$ -/

section ContractionParam

/-- For `s ∈ [1, 2]` and `l' ∈ (Λ(s) - 1, Λ(s))`, `α = ψ_s(l' - α)` has a unique solution in
`[1 + l' - Λ(s), 1]`. -/
theorem existsUnique_lambdaContractionParam {s l' : ℝ}
    (hs : s ∈ Icc 1 2) (hl' : l' ∈ Ioo (stabilityLambda s - 1) (stabilityLambda s)) :
    ∃! α : ℝ, α ∈ Icc (1 + l' - stabilityLambda s) 1 ∧ α = stabilityPsi s (l' - α) := by
  have hl'_lt : l' < stabilityLambda s := hl'.2
  let j : ℝ → ℝ := fun α ↦ α - stabilityPsi s (l' - α)
  have hj_cont : Continuous j :=
    continuous_id.sub ((continuous_stabilityPsi hs).comp (continuous_const.sub continuous_id))
  have hj_mono : StrictMono j := fun α₁ α₂ hα ↦ by
    have hpsi := strictMono_stabilityPsi hs (by linarith : l' - α₂ < l' - α₁); dsimp [j]; linarith
  have hj_a₀ : j (1 + l' - stabilityLambda s) < 0 := by
    change (1 + l' - stabilityLambda s) - stabilityPsi s (l' - (1 + l' - stabilityLambda s)) < 0
    rw [show l' - (1 + l' - stabilityLambda s) = stabilityLambda s - 1 by ring,
      stabilityPsi_endpoint hs]; linarith
  have hj_one : 0 < j 1 := by
    have h2 := two_le_stabilityLambda s hs
    have hlt_psi := stabilityPsi_lt_one hs (by linarith : l' - 1 < stabilityLambda s - 1)
    change 0 < 1 - stabilityPsi s (l' - 1); linarith
  obtain ⟨α, hα_mem, hα_zero⟩ := intermediate_value_Icc
    (by linarith : 1 + l' - stabilityLambda s ≤ 1) hj_cont.continuousOn ⟨hj_a₀.le, hj_one.le⟩
  refine ⟨α, ⟨hα_mem, sub_eq_zero.mp hα_zero⟩, fun β ⟨_, hβ_eq⟩ ↦ hj_mono.injective (by
    change β - stabilityPsi s (l' - β) = j α; rw [← hβ_eq, sub_self, hα_zero])⟩

/-- Fixed-point contraction parameter `α ∈ (1 + l' - Λ(s), 1)` solving `α = ψ_s(l' - α)` for
`s ∈ [1, 2]` and `l' ∈ (Λ(s) - 1, Λ(s))`, normalized to `1` at `l' = Λ(s)` and `0` elsewhere. -/
noncomputable def lambdaContractionParam (s l' : ℝ) : ℝ :=
  if l' = stabilityLambda s then 1 else if h : s ∈ Icc 1 2 ∧
    l' ∈ Ioo (stabilityLambda s - 1) (stabilityLambda s) then
      (existsUnique_lambdaContractionParam h.1 h.2).exists.choose else 0

theorem lambdaContractionParam_def (s l' : ℝ) : lambdaContractionParam s l' =
    if l' = stabilityLambda s then 1 else if h : s ∈ Icc 1 2 ∧
      l' ∈ Ioo (stabilityLambda s - 1) (stabilityLambda s) then
        (existsUnique_lambdaContractionParam h.1 h.2).exists.choose else 0 := rfl

theorem lambdaContractionParam_eq_one_of_eq {s l' : ℝ} (h : l' = stabilityLambda s) :
    lambdaContractionParam s l' = 1 := by rw [lambdaContractionParam_def]; split_ifs; rfl

theorem lambdaContractionParam_stabilityLambda (s : ℝ) :
    lambdaContractionParam s (stabilityLambda s) = 1 := lambdaContractionParam_eq_one_of_eq rfl

/-- Specification of `ODE.lambdaContractionParam` for `s ∈ [1, 2]` and
`l' ∈ (Λ(s) - 1, Λ(s))`: strict containment in `(1 + l' - Λ(s), 1)` and fixed-point equation. -/
theorem lambdaContractionParam_spec {s l' : ℝ}
    (hs : s ∈ Icc 1 2) (hl' : l' ∈ Ioo (stabilityLambda s - 1) (stabilityLambda s)) :
    lambdaContractionParam s l' ∈ Ioo (1 + l' - stabilityLambda s) 1 ∧
      lambdaContractionParam s l' = stabilityPsi s (l' - lambdaContractionParam s l') := by
  have hl'_lt : l' < stabilityLambda s := hl'.2
  have hspec := (existsUnique_lambdaContractionParam hs hl').exists.choose_spec
  have hval : lambdaContractionParam s l' =
      (existsUnique_lambdaContractionParam hs hl').exists.choose := by
    rw [lambdaContractionParam_def]; split_ifs with h1 h2
    · exact absurd h1 hl'_lt.ne
    · rfl
    · exact absurd ⟨hs, hl'⟩ h2
  rw [hval]; refine ⟨⟨hspec.1.1.lt_of_ne fun hEq ↦ ?_, hspec.1.2.lt_of_ne fun hEq ↦ ?_⟩, hspec.2⟩
  · have h1 : 1 + l' - stabilityLambda s = stabilityPsi s (stabilityLambda s - 1) := by
      have h2 := hspec.2; rw [← hEq] at h2
      rwa [show l' - (1 + l' - stabilityLambda s) = stabilityLambda s - 1 by ring] at h2
    rw [stabilityPsi_endpoint hs] at h1; linarith
  · have h1 : 1 = stabilityPsi s (l' - 1) := by have h2 := hspec.2; rwa [hEq] at h2
    linarith [stabilityPsi_lt_one hs (by linarith : l' - 1 < stabilityLambda s - 1)]

/-- Uniqueness characterization of `ODE.lambdaContractionParam` on `(Λ(s) - 1, Λ(s)]`. -/
theorem lambdaContractionParam_eq {s l' α : ℝ} (hs : s ∈ Icc 1 2)
    (hl' : l' ∈ Ioc (stabilityLambda s - 1) (stabilityLambda s))
    (hα_mem : α ∈ Icc (1 + l' - stabilityLambda s) 1) (hα_eq : α = stabilityPsi s (l' - α)) :
    lambdaContractionParam s l' = α := by
  rcases hl'.2.eq_or_lt with rfl | hlt
  · rw [le_antisymm hα_mem.2 (by linarith [hα_mem.1]), lambdaContractionParam_stabilityLambda]
  · have hspec := lambdaContractionParam_spec hs ⟨hl'.1, hlt⟩
    exact (existsUnique_lambdaContractionParam hs ⟨hl'.1, hlt⟩).unique
      ⟨Ioo_subset_Icc_self hspec.1, hspec.2⟩ ⟨hα_mem, hα_eq⟩

theorem lambdaContractionParam_pos {s l' : ℝ} (hs : s ∈ Icc 1 2)
    (hl' : l' ∈ Ioc (stabilityLambda s - 1) (stabilityLambda s)) :
    0 < lambdaContractionParam s l' := by
  rcases hl'.2.eq_or_lt with rfl | hlt
  · rw [lambdaContractionParam_stabilityLambda]; norm_num
  · linarith [hl'.1, (lambdaContractionParam_spec hs ⟨hl'.1, hlt⟩).1.1]

theorem lambdaContractionParam_lt_one {s l' : ℝ} (hs : s ∈ Icc 1 2)
    (hl' : l' ∈ Ioo (stabilityLambda s - 1) (stabilityLambda s)) :
    lambdaContractionParam s l' < 1 := (lambdaContractionParam_spec hs hl').1.2

theorem lambdaContractionParam_le_one {s l' : ℝ} (hs : s ∈ Icc 1 2)
    (hl' : l' ∈ Ioc (stabilityLambda s - 1) (stabilityLambda s)) :
    lambdaContractionParam s l' ≤ 1 := by
  rcases hl'.2.eq_or_lt with rfl | hlt
  · rw [lambdaContractionParam_stabilityLambda]
  · exact (lambdaContractionParam_lt_one hs ⟨hl'.1, hlt⟩).le

theorem lambdaContractionParam_eq_stabilityPsi {s l' : ℝ} (hs : s ∈ Icc 1 2)
    (hl' : l' ∈ Ioc (stabilityLambda s - 1) (stabilityLambda s)) :
    lambdaContractionParam s l' = stabilityPsi s (l' - lambdaContractionParam s l') := by
  rcases hl'.2.eq_or_lt with rfl | hlt
  · rw [lambdaContractionParam_stabilityLambda, stabilityPsi_endpoint hs]
  · exact (lambdaContractionParam_spec hs ⟨hl'.1, hlt⟩).2

/-- Auxiliary threshold `(max ℓ (Λ(s) - 1) + Λ(s)) / 2` in `(Λ(s) - 1, Λ(s))` for `ℓ < Λ(s)`. -/
noncomputable def lambdaStrictThreshold (s ℓ : ℝ) : ℝ :=
  (max ℓ (stabilityLambda s - 1) + stabilityLambda s) / 2

theorem lambdaStrictThreshold_def (s ℓ : ℝ) :
    lambdaStrictThreshold s ℓ = (max ℓ (stabilityLambda s - 1) + stabilityLambda s) / 2 := rfl

@[simp, grind =] theorem lambdaStrictThreshold_apply (s ℓ : ℝ) :
    lambdaStrictThreshold s ℓ = (max ℓ (stabilityLambda s - 1) + stabilityLambda s) / 2 := rfl

theorem le_lambdaStrictThreshold {s ℓ : ℝ} (hℓ : ℓ ≤ stabilityLambda s) :
    ℓ ≤ lambdaStrictThreshold s ℓ := by
  rw [lambdaStrictThreshold_def]; linarith [le_max_left ℓ (stabilityLambda s - 1)]

theorem lambdaStrictThreshold_le {s ℓ : ℝ} (hℓ : ℓ ≤ stabilityLambda s) :
    lambdaStrictThreshold s ℓ ≤ stabilityLambda s := by
  rw [lambdaStrictThreshold_def]
  linarith [max_le hℓ (by linarith : stabilityLambda s - 1 ≤ stabilityLambda s)]

theorem lambdaStrictThreshold_mem_Ioo {s ℓ : ℝ} (hℓ : ℓ < stabilityLambda s) :
    lambdaStrictThreshold s ℓ ∈ Ioo (stabilityLambda s - 1) (stabilityLambda s) := by
  rw [lambdaStrictThreshold_def]; have h1 := le_max_right ℓ (stabilityLambda s - 1)
  have h2 := max_lt hℓ (by linarith : stabilityLambda s - 1 < stabilityLambda s)
  exact ⟨by linarith, by linarith⟩

theorem lambdaStrictThreshold_stabilityLambda (s : ℝ) :
    lambdaStrictThreshold s (stabilityLambda s) = stabilityLambda s := by
  rw [lambdaStrictThreshold_def, max_eq_left (by linarith)]; ring

/-- Canonical contraction factor for the $(\Lambda(s), s)$-criterion: equals `1` at `ℓ = Λ(s)`
and `lambdaContractionParam s (lambdaStrictThreshold s ℓ)` otherwise. -/
noncomputable def lambdaContractionFactor (s ℓ : ℝ) : ℝ :=
  if ℓ = stabilityLambda s then 1 else lambdaContractionParam s (lambdaStrictThreshold s ℓ)

theorem lambdaContractionFactor_def (s ℓ : ℝ) :
    lambdaContractionFactor s ℓ =
      if ℓ = stabilityLambda s then 1 else lambdaContractionParam s (lambdaStrictThreshold s ℓ) :=
  rfl

theorem lambdaContractionFactor_eq_one_of_eq {s ℓ : ℝ} (h : ℓ = stabilityLambda s) :
    lambdaContractionFactor s ℓ = 1 := by rw [lambdaContractionFactor_def]; split_ifs; rfl

theorem lambdaContractionFactor_stabilityLambda (s : ℝ) :
    lambdaContractionFactor s (stabilityLambda s) = 1 := lambdaContractionFactor_eq_one_of_eq rfl

theorem lambdaContractionFactor_pos {s ℓ : ℝ} (hs : s ∈ Icc 1 2) (hℓ : ℓ ≤ stabilityLambda s) :
    0 < lambdaContractionFactor s ℓ := by
  rw [lambdaContractionFactor_def]; split_ifs with hEq
  · norm_num
  · have hm := lambdaStrictThreshold_mem_Ioo (hℓ.lt_of_ne hEq)
    exact lambdaContractionParam_pos hs ⟨hm.1, hm.2.le⟩

theorem lambdaContractionFactor_le_one {s ℓ : ℝ} (hs : s ∈ Icc 1 2) (hℓ : ℓ ≤ stabilityLambda s) :
    lambdaContractionFactor s ℓ ≤ 1 := by
  rw [lambdaContractionFactor_def]; split_ifs with hEq
  · exact le_rfl
  · have hm := lambdaStrictThreshold_mem_Ioo (hℓ.lt_of_ne hEq)
    exact lambdaContractionParam_le_one hs ⟨hm.1, hm.2.le⟩

theorem lambdaContractionFactor_lt_one {s ℓ : ℝ} (hs : s ∈ Icc 1 2) (hℓ : ℓ < stabilityLambda s) :
    lambdaContractionFactor s ℓ < 1 := by
  rw [lambdaContractionFactor_def]; split_ifs with hEq
  · exact absurd hEq hℓ.ne
  · exact lambdaContractionParam_lt_one hs (lambdaStrictThreshold_mem_Ioo hℓ)

theorem lambdaContractionFactor_eq_stabilityPsi {s ℓ : ℝ}
    (hs : s ∈ Icc 1 2) (hℓ : ℓ ≤ stabilityLambda s) :
    lambdaContractionFactor s ℓ =
      stabilityPsi s (lambdaStrictThreshold s ℓ - lambdaContractionFactor s ℓ) := by
  rw [lambdaContractionFactor_def]; split_ifs with hEq
  · subst hEq; rw [lambdaStrictThreshold_stabilityLambda, stabilityPsi_endpoint hs]
  · have hm := lambdaStrictThreshold_mem_Ioo (hℓ.lt_of_ne hEq)
    exact lambdaContractionParam_eq_stabilityPsi hs ⟨hm.1, hm.2.le⟩
end ContractionParam

/-! ### 3. Sharp $(\Lambda(s), s)$-Stability Criterion -/

section LambdaStability

private lemma tauMin_two_bounds {τ : ℝ → ℝ} {a t_ρ ρ t₀ t : ℝ}
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀) (ht : t₀ ≤ t) :
    a ≤ t₀ ∧ tauMin τ t₀ ≤ t₀ ∧ BddBelow (τ '' Ici t) ∧ tauMin τ t ≤ t ∧
      BddBelow (τ '' Ici (tauMin τ t)) ∧ (tauMin τ)^[2] t ≤ tauMin τ t ∧
      tauMin τ t₀ ≤ tauMin τ t := by
  have hat₀ := hρ.a_lt_rho.le.trans ht₀
  have hbdd_t₀ := bddBelow_image_Ici_mono ht₀ hρ.bddBelow_rho
  have hbdd_t := bddBelow_image_Ici_mono ht hbdd_t₀
  have htau₀_le_tau := tauMin_mono ht hbdd_t₀
  have ht_ρ_lt := hρ.lt_tauMin_rho.trans_le ((tauMin_mono ht₀ hρ.bddBelow_rho).trans htau₀_le_tau)
  have hbdd_tau := bddBelow_image_Ici_mono ht_ρ_lt.le ((hasDelayThreshold_iff τ a t_ρ ρ).mp hρ).2.1
  refine ⟨hat₀, tauMin_le_self hbdd_t₀ (hτ.le_self hat₀), hbdd_t,
    tauMin_le_self hbdd_t (hτ.le_self (hat₀.trans ht)), hbdd_tau, ?_, htau₀_le_tau⟩
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact tauMin_le_self hbdd_tau (hτ.le_self (((hasDelayThreshold_iff τ a t_ρ ρ).mp hρ).1.trans
    ht_ρ_lt.le))

private lemma intervalIntegrable_abs_of_Icc {c : ℝ → ℝ} {a u v : ℝ}
    (hc : LocallyIntegrableOn c (Ici a) volume) (hau : a ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun t ↦ |c t|) volume u v :=
  ((intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
    (hc.integrableOn_compact_subset (fun _ ht ↦ hau.trans ht.1) isCompact_Icc)).abs

private lemma isCompact_abs_image_Icc {x : ℝ → ℝ} {b u v : ℝ}
    (hx : ContinuousOn x (Ici b)) (hbu : b ≤ u) : IsCompact ((fun t ↦ |x t|) '' Icc u v) :=
  isCompact_Icc.image_of_continuousOn (hx.abs.mono fun _ ht ↦ hbu.trans ht.1)

private lemma abs_le_mul_inv_sSup {x : ℝ → ℝ} {b u v w Mε : ℝ}
    (hx : ContinuousOn x (Ici b)) (hbu : b ≤ u) (hMε : 0 < Mε) (hw : w ∈ Icc u v) :
    |x w| ≤ Mε * (Mε⁻¹ * sSup ((fun t ↦ |x t|) '' Icc u v)) := by
  have hsup := le_csSup (isCompact_abs_image_Icc (v := v) hx hbu).bddAbove ⟨w, hw, rfl⟩
  rwa [← mul_assoc, mul_inv_cancel₀ hMε.ne', one_mul]

private lemma inv_sSup_le_of_forall {x : ℝ → ℝ} {u v Mε R : ℝ}
    (huv : u ≤ v) (hMε : 0 < Mε) (hbd : ∀ w ∈ Icc u v, |x w| ≤ Mε * R) :
    Mε⁻¹ * sSup ((fun t ↦ |x t|) '' Icc u v) ≤ R := by
  have hsup : sSup ((fun t ↦ |x t|) '' Icc u v) ≤ Mε * R := by
    refine csSup_le ⟨|x u|, u, ⟨le_rfl, huv⟩, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩; exact hbd w hw
  have hmul := mul_le_mul_of_nonneg_left hsup (inv_nonneg.mpr hMε.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hMε.ne', one_mul] at hmul

private lemma integral_abs_mul_tau_le {c τ : ℝ → ℝ} {t₀ u₁ u₂ M_bd : ℝ} {x : ℝ → ℝ}
    (hx : IsLinearDelaySolOn c τ t₀ x) (hc_abs : IntervalIntegrable (fun p ↦ |c p|) volume u₁ u₂)
    (ht₀u₁ : t₀ ≤ u₁) (hu₁₂ : u₁ ≤ u₂) (htau₀_u₁ : tauMin τ t₀ ≤ u₁)
    (hbd : ∀ p ∈ Ioc u₁ u₂, |x (τ p)| ≤ M_bd) :
    ∫ p in u₁..u₂, |c p| * |x (τ p)| ≤ M_bd * ∫ p in u₁..u₂, |c p| := by
  have hmul_int : IntervalIntegrable (fun p ↦ |c p| * |x (τ p)|) volume u₁ u₂ := by
    simpa [abs_mul] using (hx.intervalIntegrable_mul_comp ht₀u₁ (ht₀u₁.trans hu₁₂)
      htau₀_u₁ (htau₀_u₁.trans hu₁₂)).abs
  have h1 : ∫ p in u₁..u₂, |c p| * |x (τ p)| ≤ ∫ p in u₁..u₂, |c p| * M_bd := by
    rw [intervalIntegral.integral_of_le hu₁₂, intervalIntegral.integral_of_le hu₁₂]
    exact setIntegral_mono_on hmul_int.1 (hc_abs.mul_const M_bd).1 measurableSet_Ioc
      fun p hp ↦ mul_le_mul_of_nonneg_left (hbd p hp) (abs_nonneg _)
  rwa [intervalIntegral.integral_mul_const M_bd, mul_comm] at h1

private lemma continuousOn_sSup_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun v ↦ sSup (f '' Icc a v)) (Icc a b) := by
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hf
  have hmono : MonotoneOn (fun v ↦ sSup (f '' Icc a v)) (Icc a b) := fun v hv w hw hvw ↦
    csSup_le_csSup (isCompact_Icc.image_of_continuousOn
      (hf.mono (Icc_subset_Icc_right hw.2))).bddAbove
      ⟨f a, a, ⟨le_rfl, hv.1⟩, rfl⟩ (image_mono (Icc_subset_Icc_right hvw))
  rw [Metric.continuousOn_iff]; intro v hv ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun w hw hdist ↦ ?_⟩
  have hbound : ∀ p q : ℝ, p ∈ Icc a b → q ∈ Icc a b → p ≤ q → dist q p < δ →
      sSup (f '' Icc a q) ≤ sSup (f '' Icc a p) + ε / 2 := fun p q hp hq hpq hdpq ↦ by
    have hbdd_p := (isCompact_Icc.image_of_continuousOn
      (hf.mono (Icc_subset_Icc_right hp.2))).bddAbove
    refine csSup_le ⟨f a, a, ⟨le_rfl, hq.1⟩, rfl⟩ fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ ?_
    rcases le_or_gt u p with hup | hpu
    · exact (le_csSup hbdd_p ⟨u, ⟨hu.1, hup⟩, rfl⟩).trans (by linarith)
    · have hdu : dist u p < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hpu.le)]
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hpq)] at hdpq; linarith [hu.2]
      have hfd := hδ u ⟨hu.1, hu.2.trans hq.2⟩ p hp hdu; rw [Real.dist_eq] at hfd
      linarith [(abs_lt.mp hfd).2, le_csSup hbdd_p ⟨p, ⟨hp.1, le_rfl⟩, rfl⟩]
  rw [Real.dist_eq]; rcases le_total v w with hvw | hwv
  · have hle := hmono hv hw hvw; have hup := hbound v w hv hw hvw hdist
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
  · have hle := hmono hw hv hwv; have hup := hbound w v hw hv hwv (by rwa [dist_comm])
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; linarith

private lemma lambda_z_int_lt {c τ : ℝ → ℝ} {a t_ρ ρ t₀ t₁ l' α : ℝ} {x : ℝ → ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hc_loc : LocallyIntegrableOn c (Ici a) volume)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hx_thr : HasOscillationSpeedThreshold c t₁ l' x)
    (ht₀t₁ : t₀ ≤ t₁) {t t' z y Mε : ℝ} (ht₁ : t₁ ≤ t) (htt' : t ≤ t') (ht'z : t' < z)
    (hzy : z < y) (hxz_eq : |x z| = α * Mε) (hxy : x y = 0)
    (hIcc_le : ∀ v ∈ Icc t z, |x v| ≤ α * Mε) (hnozero : ∀ v ∈ Ioo t' y, x v ≠ 0)
    (hMε_pos : 0 < Mε) (hwin_z : ∀ v ∈ Icc ((tauMin τ)^[2] t) z, |x v| ≤ Mε)
    (hu₀_mem : ∃ u₀ ∈ Ioo z y, α * Mε < |x u₀|) : ∫ p in t'..z, |c p| < l' - α := by
  have ht₀t := ht₀t₁.trans ht₁; have ht'y := ht'z.trans hzy
  obtain ⟨hat₀, htau₀_le, hbdd_t, _, _, htau2_le, _⟩ := tauMin_two_bounds hτ hρ ht₀ ht₀t
  have htotal_int := hx_thr.integral_le (ht₁.trans htt') ht'y hnozero
  obtain ⟨w, hw_mem, hw_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht'y.le)
    ((hx.locallyAC.continuousOn.mono (Ici_subset_Ici.mpr (htau₀_le.trans ht₀t))).abs.mono
      fun _ hp ↦ htt'.trans hp.1)
  obtain ⟨u₀, hu₀, hxu₀⟩ := hu₀_mem
  have hxw_gt : α * Mε < |x w| := hxu₀.trans_le (hw_max ⟨ht'z.le.trans hu₀.1.le, hu₀.2.le⟩)
  have hzw : z < w := by
    by_contra h; exact hxw_gt.not_ge (hIcc_le w ⟨htt'.trans hw_mem.1, not_lt.mp h⟩)
  have hwy : w < y := lt_of_le_of_ne hw_mem.2 fun hEq ↦ by
    rw [hEq, hxy, abs_zero] at hxw_gt; exact (mul_pos hα_pos hMε_pos).not_ge hxw_gt.le
  have hc_abs_t'y := intervalIntegrable_abs_of_Icc hc_loc (hat₀.trans (ht₀t.trans htt')) ht'y.le
  have hc_abs_sub : ∀ ⦃u₁ u₂ : ℝ⦄, t' ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ y →
      IntervalIntegrable (fun p ↦ |c p|) volume u₁ u₂ := fun u₁ u₂ hu₁ hu₁₂ hu₂ ↦
    hc_abs_t'y.mono_set (by rw [uIcc_of_le hu₁₂, uIcc_of_le ht'y.le]; exact Icc_subset_Icc hu₁ hu₂)
  have hτ_le_big : ∀ p ∈ Icc t' y, |x (τ p)| ≤ max |x w| Mε := fun p hp ↦ by
    rcases le_or_gt (τ p) z with hτz | hzτ
    · exact (hwin_z (τ p) ⟨htau2_le.trans (tauMin_le_apply hbdd_t (htt'.trans hp.1)), hτz⟩).trans
        (le_max_right _ _)
    · exact (hw_max ⟨ht'z.le.trans hzτ.le,
        (hτ.le_self (hat₀.trans (ht₀t.trans (htt'.trans hp.1)))).trans hp.2⟩).trans
        (le_max_left _ _)
  have hwy_bound : |x w| ≤ max |x w| Mε * ∫ p in w..y, |c p| := by
    have hsub := hx.abs_sub_le_integral hwy.le (ht₀t.trans (htt'.trans hw_mem.1))
      (htau₀_le.trans (ht₀t.trans (htt'.trans hw_mem.1)))
    rw [hxy, zero_sub, abs_neg] at hsub
    exact hsub.trans (integral_abs_mul_tau_le hx (hc_abs_sub hw_mem.1 hwy.le le_rfl)
      (ht₀t.trans (htt'.trans hw_mem.1)) hwy.le (htau₀_le.trans (ht₀t.trans (htt'.trans hw_mem.1)))
      fun p hp ↦ hτ_le_big p ⟨hw_mem.1.trans hp.1.le, hp.2⟩)
  have hzw_pos : 0 < ∫ p in z..w, |c p| := by
    have hsub := hx.abs_sub_le_integral hzw.le (ht₀t.trans (htt'.trans ht'z.le))
      (htau₀_le.trans (ht₀t.trans (htt'.trans ht'z.le)))
    have hle_int := integral_abs_mul_tau_le hx (hc_abs_sub ht'z.le hzw.le hwy.le)
      (ht₀t.trans (htt'.trans ht'z.le)) hzw.le (htau₀_le.trans (ht₀t.trans (htt'.trans ht'z.le)))
      fun p hp ↦ hτ_le_big p ⟨ht'z.le.trans hp.1.le, hp.2.trans hwy.le⟩
    exact pos_of_mul_pos_right ((by linarith [hxz_eq] : 0 < |x w| - |x z|).trans_le
      ((abs_sub_abs_le_abs_sub (x w) (x z)).trans (hsub.trans hle_int)))
      (lt_of_lt_of_le hMε_pos (le_max_right _ _)).le
  have hsplit : (∫ p in t'..z, |c p|) + (∫ p in z..w, |c p|) + (∫ p in w..y, |c p|) =
      ∫ p in t'..y, |c p| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc_abs_sub le_rfl (ht'z.trans hzw).le hwy.le) (hc_abs_sub (ht'z.trans hzw).le hwy.le le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals (hc_abs_sub le_rfl ht'z.le hzy.le)
        (hc_abs_sub ht'z.le hzw.le hwy.le)]
  have hwy_ge : α ≤ ∫ p in w..y, |c p| := by
    rcases le_or_gt |x w| Mε with hle | hlt
    · rw [max_eq_right hle] at hwy_bound
      exact (lt_of_mul_lt_mul_right (by linarith : α * Mε < (∫ p in w..y, |c p|) * Mε)
        hMε_pos.le).le
    · rw [max_eq_left hlt.le] at hwy_bound
      exact hα_le.trans (le_of_mul_le_mul_right (by linarith) (hMε_pos.trans hlt))
  linarith

private lemma lambda_abs_tau_le {c τ : ℝ → ℝ} {a t_ρ ρ t₀ s : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀) (hx : IsLinearDelaySolOn c τ t₀ x)
    (hbound : ∀ u ≥ ρ, ∫ ζ in τ u..u, |c ζ| ≤ s)
    {t t' z Mε : ℝ} (ht₀t : t₀ ≤ t) (hτ_two : t₀ ≤ (tauMin τ)^[2] t)
    (htt' : t ≤ t') (hxt' : x t' = 0) (hMε_pos : 0 < Mε)
    (hwin_z : ∀ v ∈ Icc ((tauMin τ)^[2] t) z, |x v| ≤ Mε) {ζ : ℝ} (hζ : ζ ∈ Icc t' z) :
    |x (τ ζ)| ≤ Mε * min 1 (max (Mε⁻¹ * sSup ((fun u ↦ |x u|) '' Icc t' ζ))
      (s - ∫ p in t'..ζ, |c p|)) := by
  obtain ⟨hat₀, htau₀_le, hbdd_t, _, hbdd_tau, htau2_le, _⟩ := tauMin_two_bounds hτ hρ ht₀ ht₀t
  have hζ_ge_t := htt'.trans hζ.1; have hτζ_ge := tauMin_le_apply hbdd_t hζ_ge_t
  have hτζ_ge2 := htau2_le.trans hτζ_ge; have hτζ_le := hτ.le_self (hat₀.trans (ht₀t.trans hζ_ge_t))
  rw [mul_min_of_nonneg _ _ hMε_pos.le, mul_one]
  refine le_min (hwin_z (τ ζ) ⟨hτζ_ge2, hτζ_le.trans hζ.2⟩) ?_
  rw [mul_max_of_nonneg _ _ hMε_pos.le]
  rcases le_or_gt t' (τ ζ) with ht'τ | hτt'
  · exact le_max_of_le_left (abs_le_mul_inv_sSup hx.locallyAC.continuousOn
      (htau₀_le.trans (ht₀t.trans htt')) hMε_pos ⟨ht'τ, hτζ_le⟩)
  · refine le_max_of_le_right ?_
    have hτζ_t₀ := hτ_two.trans hτζ_ge2
    have hsub := hx.abs_sub_le_integral hτt'.le hτζ_t₀ (htau₀_le.trans hτζ_t₀)
    rw [hxt', zero_sub, abs_neg] at hsub
    have hc_abs_τζ := intervalIntegrable_abs_of_Icc hc_loc (hat₀.trans hτζ_t₀) hτζ_le
    have hc_abs_τt' := hc_abs_τζ.mono_set (by
      rw [uIcc_of_le hτt'.le, uIcc_of_le hτζ_le]; exact Icc_subset_Icc_right hζ.1)
    have hmono := integral_abs_mul_tau_le hx hc_abs_τt' hτζ_t₀ hτt'.le (htau₀_le.trans hτζ_t₀)
      fun p hp ↦ hwin_z (τ p) ⟨by
        rw [Function.iterate_succ_apply', Function.iterate_one]
        exact tauMin_le_apply hbdd_tau (hτζ_ge.trans hp.1.le),
        (hτ.le_self (hat₀.trans (hτζ_t₀.trans hp.1.le))).trans (hp.2.trans (hζ.1.trans hζ.2))⟩
    have hc_abs_t'ζ := hc_abs_τζ.mono_set (by
      rw [uIcc_of_le hζ.1, uIcc_of_le hτζ_le]; exact Icc_subset_Icc_left hτt'.le)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hc_abs_τt' hc_abs_t'ζ
    have hs_bd := hbound ζ (ht₀.trans (ht₀t.trans hζ_ge_t))
    exact hsub.trans (hmono.trans (mul_le_mul_of_nonneg_left (by linarith) hMε_pos.le))

private lemma lambda_mid_branch_step {c τ : ℝ → ℝ} {a t_ρ ρ t₀ s : ℝ} {x : ℝ → ℝ}
    (hs : s ∈ Icc 1 2) (hc_loc : LocallyIntegrableOn c (Ici a) volume)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hbound : ∀ u ≥ ρ, ∫ ζ in τ u..u, |c ζ| ≤ s)
    {t t' z Mε z₁ u₂ : ℝ} (ht₀t : t₀ ≤ t) (hτ_two : t₀ ≤ (tauMin τ)^[2] t)
    (htt' : t ≤ t') (hxt' : x t' = 0) (hMε_pos : 0 < Mε)
    (hwin_z : ∀ v ∈ Icc ((tauMin τ)^[2] t) z, |x v| ≤ Mε)
    (ht'z₁ : t' ≤ z₁) (hz₁u₂ : z₁ < u₂) (hu₂z : u₂ ≤ z)
    (hFz₁ : ∫ p in t'..z₁, |c p| = s - 1) (hFu₂ : ∫ p in t'..u₂, |c p| ≤ stabilityCut s)
    (hGz₁ : Mε⁻¹ * sSup ((fun u ↦ |x u|) '' Icc t' z₁) ≤ s - 1)
    (hstrict : ∀ q ∈ Ico z₁ u₂,
      Mε⁻¹ * sSup ((fun u ↦ |x u|) '' Icc t' q) < s - ∫ p in t'..q, |c p|) :
    Mε⁻¹ * sSup ((fun u ↦ |x u|) '' Icc t' u₂) ≤ stabilityPsi s (∫ p in t'..u₂, |c p|) := by
  let F : ℝ → ℝ := fun v ↦ ∫ p in t'..v, |c p|
  let G : ℝ → ℝ := fun v ↦ Mε⁻¹ * sSup ((fun u ↦ |x u|) '' Icc t' v)
  change F z₁ = s - 1 at hFz₁; change F u₂ ≤ stabilityCut s at hFu₂; change G z₁ ≤ s - 1 at hGz₁
  obtain ⟨hat₀, htau₀_le, _, _, _, _, _⟩ := tauMin_two_bounds hτ hρ ht₀ ht₀t
  have ht'z := ht'z₁.trans (hz₁u₂.le.trans hu₂z)
  have hc_abs_t'z := intervalIntegrable_abs_of_Icc hc_loc (hat₀.trans (ht₀t.trans htt')) ht'z
  have hF_mono : MonotoneOn F (Icc t' z) := fun v₁ hv₁ v₂ hv₂ hv₁₂ ↦
    intervalIntegral.integral_mono_interval le_rfl hv₁.1 hv₁₂ (Eventually.of_forall fun _ ↦
      abs_nonneg _) (hc_abs_t'z.mono_set (by
        rw [uIcc_of_le (hv₁.1.trans hv₁₂), uIcc_of_le ht'z]; exact Icc_subset_Icc_right hv₂.2))
  have hF_ac := hc_abs_t'z.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hF_deriv : ∀ᵐ q ∂volume, q ∈ Icc t' z → HasDerivAt F |c q| q := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hc_abs_t'z] with q hq hmem
    rw [uIcc_of_le ht'z] at hq; exact hq hmem t' (left_mem_Icc.mpr ht'z)
  have hxz₁_le : |x z₁| ≤ Mε * (s - 1) :=
    (abs_le_mul_inv_sSup hx.locallyAC.continuousOn (htau₀_le.trans (ht₀t.trans htt'))
      hMε_pos ⟨ht'z₁, le_rfl⟩).trans (mul_le_mul_of_nonneg_left hGz₁ hMε_pos.le)
  have hu_bound : ∀ u ∈ Icc z₁ u₂, |x u| ≤ Mε * stabilityPsi s (F u) := fun u hu ↦ by
    have hu_t'z : u ∈ Icc t' z := ⟨ht'z₁.trans hu.1, hu.2.trans hu₂z⟩
    have hFu_ge : s - 1 ≤ F u := by
      rw [← hFz₁]; exact hF_mono ⟨ht'z₁, hz₁u₂.le.trans hu₂z⟩ hu_t'z hu.1
    rw [stabilityPsi_of_mem_mid hFu_ge
      ((hF_mono hu_t'z ⟨ht'z₁.trans hz₁u₂.le, hu₂z⟩ hu.2).trans hFu₂)]
    rcases hu.1.eq_or_lt with rfl | hz₁u
    · rw [hFz₁]; simpa using hxz₁_le
    · have ht₀z₁ := ht₀t.trans (htt'.trans ht'z₁)
      have hsub := hx.abs_sub_le_integral hz₁u.le ht₀z₁ (htau₀_le.trans ht₀z₁)
      have hmul_int : IntervalIntegrable (fun q ↦ |c q| * |x (τ q)|) volume z₁ u := by
        simpa [abs_mul] using (hx.intervalIntegrable_mul_comp ht₀z₁ (ht₀z₁.trans hz₁u.le)
          (htau₀_le.trans ht₀z₁) (htau₀_le.trans (ht₀z₁.trans hz₁u.le))).abs
      have hsub_u : uIcc z₁ u ⊆ uIcc t' z := by
        rw [uIcc_of_le hz₁u.le, uIcc_of_le ht'z]; exact Icc_subset_Icc ht'z₁ (hu.2.trans hu₂z)
      have hrhs_int : IntervalIntegrable (fun q ↦ Mε * ((s - F q) * |c q|)) volume z₁ u :=
        ((hc_abs_t'z.mono_set hsub_u).continuousOn_mul (continuousOn_const.sub
          (hF_ac.continuousOn.mono hsub_u))).const_mul Mε
      have hae_le : ∀ᵐ q ∂volume.restrict (Ioc z₁ u),
          |c q| * |x (τ q)| ≤ Mε * ((s - F q) * |c q|) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioo]
        refine Eventually.of_forall fun q hq ↦ ?_
        have hq_t'z : q ∈ Icc t' z := ⟨ht'z₁.trans hq.1.le, hq.2.le.trans (hu.2.trans hu₂z)⟩
        have hq_tau := lambda_abs_tau_le hc_loc hτ hρ ht₀ hx hbound ht₀t hτ_two htt' hxt'
          hMε_pos hwin_z hq_t'z
        have hFq_ge : s - 1 ≤ F q := by
          rw [← hFz₁]; exact hF_mono ⟨ht'z₁, hz₁u₂.le.trans hu₂z⟩ hq_t'z hq.1.le
        have hmin_eq : min 1 (max (G q) (s - F q)) = s - F q := by
          rw [max_eq_right (hstrict q ⟨hq.1.le, hq.2.trans_le hu.2⟩).le, min_eq_right (by linarith)]
        dsimp [F, G] at hmin_eq; rw [hmin_eq] at hq_tau
        rw [show Mε * ((s - F q) * |c q|) = |c q| * (Mε * (s - F q)) by ring]
        exact mul_le_mul_of_nonneg_left hq_tau (abs_nonneg _)
      have hint_le : ∫ q in z₁..u, |c q| * |x (τ q)| ≤ Mε * ∫ q in z₁..u, (s - F q) * |c q| := by
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hz₁u.le,
          intervalIntegral.integral_of_le hz₁u.le]
        exact setIntegral_mono_ae_restrict hmul_int.1 hrhs_int.1 hae_le
      have hcongr : ∫ q in z₁..u, (s - F q) * |c q| =
          ∫ q in z₁..u, (fun r : ℝ ↦ s - r) (F q) * deriv F q := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hz₁u.le]
        filter_upwards [ae_restrict_of_ae hF_deriv, ae_restrict_mem measurableSet_Ioc]
          with q hq hmem
        rw [(hq ⟨ht'z₁.trans hmem.1.le, hmem.2.trans (hu.2.trans hu₂z)⟩).deriv]
      have hsubst : ∫ q in z₁..u, (s - F q) * |c q| =
          s * (F u - (s - 1)) - (F u ^ 2 - (s - 1) ^ 2) / 2 := by
        rw [hcongr]
        have hch : ∫ q in z₁..u, (fun r : ℝ ↦ s - r) (F q) * deriv F q =
            ∫ r in F z₁..F u, (s - r) :=
          (hF_ac.mono hsub_u).integral_comp_mul_deriv_of_continuous
            (continuous_const.sub continuous_id)
        rw [hch, hFz₁]
        have hd : ∀ r ∈ uIcc (s - 1) (F u), HasDerivAt
            (fun w : ℝ ↦ s * (w - (s - 1)) - (w ^ 2 - (s - 1) ^ 2) / 2) (s - r) r := fun r _ ↦ by
          have h1 : HasDerivAt (fun w : ℝ ↦ w - (s - 1)) 1 r := by
            simpa only [id_eq] using (hasDerivAt_id r).sub_const (s - 1)
          have h2 : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * r) r :=
            (((hasDerivAt_id' r).mul (hasDerivAt_id' r)).congr_of_eventuallyEq
              (Eventually.of_forall fun w ↦ by dsimp; ring)).congr_deriv (by ring)
          exact ((h1.const_mul s).sub ((h2.sub_const ((s - 1) ^ 2)).div_const 2)).congr_deriv
            (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.sub continuous_id).intervalIntegrable _ _)]; ring
      rw [hsubst] at hint_le
      have hsub_le : |x u| ≤ |x z₁| + ∫ q in z₁..u, |c q| * |x (τ q)| := by
        linarith [abs_sub_abs_le_abs_sub (x u) (x z₁)]
      exact (by linarith [hsub_le, hxz₁_le, hint_le] : |x u| ≤
        Mε * (s - 1) + Mε * (s * (F u - (s - 1)) - (F u ^ 2 - (s - 1) ^ 2) / 2)).trans_eq (by ring)
  change Mε⁻¹ * sSup ((fun u ↦ |x u|) '' Icc t' u₂) ≤ stabilityPsi s (F u₂)
  refine inv_sSup_le_of_forall (ht'z₁.trans hz₁u₂.le) hMε_pos fun u hu ↦ ?_
  rcases le_or_gt u z₁ with huz₁ | hz₁u
  · have h1 := (abs_le_mul_inv_sSup hx.locallyAC.continuousOn (htau₀_le.trans (ht₀t.trans htt'))
      hMε_pos ⟨hu.1, huz₁⟩).trans (mul_le_mul_of_nonneg_left hGz₁ hMε_pos.le)
    have hFu₂_ge := hF_mono ⟨ht'z₁, hz₁u₂.le.trans hu₂z⟩ ⟨ht'z₁.trans hz₁u₂.le, hu₂z⟩ hz₁u₂.le
    calc |x u| ≤ Mε * (s - 1) := h1
      _ = Mε * stabilityPsi s (F z₁) := by rw [hFz₁, stabilityPsi_of_le_sub_one le_rfl]
      _ ≤ Mε * stabilityPsi s (F u₂) :=
          mul_le_mul_of_nonneg_left ((strictMono_stabilityPsi hs).monotone hFu₂_ge) hMε_pos.le
  · have hFu_le := hF_mono ⟨ht'z₁.trans hz₁u.le, hu.2.trans hu₂z⟩ ⟨ht'z₁.trans hz₁u₂.le, hu₂z⟩ hu.2
    exact (hu_bound u ⟨hz₁u.le, hu.2⟩).trans
      (mul_le_mul_of_nonneg_left ((strictMono_stabilityPsi hs).monotone hFu_le) hMε_pos.le)

private lemma lambda_exp_branch_contra {c τ : ℝ → ℝ} {a t_ρ ρ t₀ s l' α : ℝ} {x : ℝ → ℝ}
    (hs : s ∈ Ico 1 2) (hc_loc : LocallyIntegrableOn c (Ici a) volume)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hbound : ∀ u ≥ ρ, ∫ ζ in τ u..u, |c ζ| ≤ s)
    {t t' z Mε z₂ : ℝ} (ht₀t : t₀ ≤ t) (hτ_two : t₀ ≤ (tauMin τ)^[2] t)
    (htt' : t ≤ t') (hxz_eq : |x z| = α * Mε) (hxt' : x t' = 0) (hMε_pos : 0 < Mε)
    (hwin_z : ∀ v ∈ Icc ((tauMin τ)^[2] t) z, |x v| ≤ Mε)
    (ht'z₂ : t' ≤ z₂) (hz₂z : z₂ ≤ z) (hFz₂ : ∫ p in t'..z₂, |c p| = stabilityCut s)
    (hGz₂ : Mε⁻¹ * sSup ((fun u ↦ |x u|) '' Icc t' z₂) ≤ Real.sqrt (2 * s) - 1)
    (hFz_lt : ∫ p in t'..z, |c p| < l' - α) (hα_eq : α = stabilityPsi s (l' - α)) : False := by
  let F : ℝ → ℝ := fun v ↦ ∫ p in t'..v, |c p|
  let G : ℝ → ℝ := fun v ↦ Mε⁻¹ * sSup ((fun u ↦ |x u|) '' Icc t' v)
  let E : ℝ → ℝ := fun p ↦ Real.exp (-(F p - stabilityCut s))
  let Y : ℝ → ℝ := fun p ↦ ∫ u in z₂..p, |c u| * |x (τ u)|
  change F z₂ = stabilityCut s at hFz₂; change G z₂ ≤ Real.sqrt (2 * s) - 1 at hGz₂
  obtain ⟨hat₀, htau₀_le, _, _, _, _, _⟩ := tauMin_two_bounds hτ hρ ht₀ ht₀t
  have ht'z := ht'z₂.trans hz₂z
  have hc_abs_t'z := intervalIntegrable_abs_of_Icc hc_loc (hat₀.trans (ht₀t.trans htt')) ht'z
  have hF_ac : AbsolutelyContinuousOnInterval F z₂ z :=
    (hc_abs_t'z.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).mono (by
      rw [uIcc_of_le hz₂z, uIcc_of_le ht'z]; exact Icc_subset_Icc_left ht'z₂)
  have hF_mono : MonotoneOn F (Icc t' z) := fun v₁ hv₁ v₂ hv₂ hv₁₂ ↦
    intervalIntegral.integral_mono_interval le_rfl hv₁.1 hv₁₂ (Eventually.of_forall fun _ ↦
      abs_nonneg _) (hc_abs_t'z.mono_set (by
        rw [uIcc_of_le (hv₁.1.trans hv₁₂), uIcc_of_le ht'z]; exact Icc_subset_Icc_right hv₂.2))
  have hF_deriv : ∀ᵐ p, p ∈ uIoc z₂ z → HasDerivAt F |c p| p := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hc_abs_t'z] with p hp hmem
    rw [uIcc_of_le ht'z] at hp; rw [uIoc_of_le hz₂z] at hmem
    exact hp ⟨ht'z₂.trans hmem.1.le, hmem.2⟩ t' (left_mem_Icc.mpr ht'z)
  have hE_ac : AbsolutelyContinuousOnInterval E z₂ z := hF_ac.comp_of_contDiffAt fun _ _ ↦
    (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const).neg).contDiffAt
  have hE_deriv : ∀ᵐ p, p ∈ uIoc z₂ z → HasDerivAt E (-|c p| * E p) p := by
    filter_upwards [hF_deriv] with p hp hmem
    exact (((hp hmem).sub_const (stabilityCut s)).neg.exp).congr_deriv (by dsimp [E]; ring)
  have hY_int : IntervalIntegrable (fun u ↦ |c u| * |x (τ u)|) volume z₂ z := by
    have ht₀z₂ := ht₀t.trans (htt'.trans ht'z₂)
    simpa [abs_mul] using (hx.intervalIntegrable_mul_comp ht₀z₂ (ht₀z₂.trans hz₂z)
      (htau₀_le.trans ht₀z₂) (htau₀_le.trans (ht₀z₂.trans hz₂z))).abs
  have hY_ac := hY_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hY_deriv : ∀ᵐ p, p ∈ uIoc z₂ z → HasDerivAt Y (|c p| * |x (τ p)|) p := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hY_int] with p hp hmem
    exact hp (uIoc_subset_uIcc hmem) z₂ (by rw [uIcc_of_le hz₂z]; exact left_mem_Icc.mpr hz₂z)
  have hY_nonneg : ∀ p ∈ Icc z₂ z, 0 ≤ Y p := fun p hp ↦
    intervalIntegral.integral_nonneg hp.1 fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hx_bound : ∀ p ∈ Icc z₂ z, ∀ u ∈ Icc t' p,
      |x u| ≤ Mε * (Real.sqrt (2 * s) - 1) + Y p := fun p hp u hu ↦ by
    rcases le_or_gt u z₂ with huz₂ | hz₂u
    · exact ((abs_le_mul_inv_sSup hx.locallyAC.continuousOn (htau₀_le.trans (ht₀t.trans htt'))
        hMε_pos ⟨hu.1, huz₂⟩).trans (mul_le_mul_of_nonneg_left hGz₂ hMε_pos.le)).trans
        (le_add_of_nonneg_right (hY_nonneg p hp))
    · have h1 := (abs_le_mul_inv_sSup hx.locallyAC.continuousOn (htau₀_le.trans (ht₀t.trans htt'))
        hMε_pos ⟨ht'z₂, le_rfl⟩).trans (mul_le_mul_of_nonneg_left hGz₂ hMε_pos.le)
      have ht₀z₂ := ht₀t.trans (htt'.trans ht'z₂)
      have hsub := hx.abs_sub_le_integral hz₂u.le ht₀z₂ (htau₀_le.trans ht₀z₂)
      have hmono := intervalIntegral.integral_mono_interval le_rfl hz₂u.le hu.2
        (Eventually.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (hY_int.mono_set (by
          rw [uIcc_of_le hp.1, uIcc_of_le hz₂z]; exact Icc_subset_Icc_right hp.2))
      linarith [(abs_sub_abs_le_abs_sub (x u) (x z₂)).trans (hsub.trans hmono)]
  have hτp_bound : ∀ p ∈ Icc z₂ z, |x (τ p)| - Y p ≤ Mε * (Real.sqrt (2 * s) - 1) := by
    intro p hp; have hp_t'z : p ∈ Icc t' z := ⟨ht'z₂.trans hp.1, hp.2⟩
    have htau := lambda_abs_tau_le hc_loc hτ hρ ht₀ hx hbound ht₀t hτ_two htt' hxt'
      hMε_pos hwin_z hp_t'z
    have hGp_le : Mε * G p ≤ Mε * (Real.sqrt (2 * s) - 1) + Y p := by
      have hsup : sSup ((fun u ↦ |x u|) '' Icc t' p) ≤ Mε * (Real.sqrt (2 * s) - 1) + Y p := by
        refine csSup_le ⟨|x t'|, t', ⟨le_rfl, ht'z₂.trans hp.1⟩, rfl⟩ ?_
        rintro _ ⟨u, hu, rfl⟩; exact hx_bound p hp u hu
      dsimp [G]; rwa [← mul_assoc, mul_inv_cancel₀ hMε_pos.ne', one_mul]
    have hsF_le : Mε * (s - F p) ≤ Mε * (Real.sqrt (2 * s) - 1) + Y p := by
      have hFp_ge := hFz₂ ▸ hF_mono ⟨ht'z₂, hz₂z⟩ hp_t'z hp.1; rw [stabilityCut_def] at hFp_ge
      linarith [mul_le_mul_of_nonneg_left (by linarith : s - F p ≤ Real.sqrt (2 * s) - 1)
        hMε_pos.le, hY_nonneg p hp]
    have h1 : |x (τ p)| ≤ Mε * max (G p) (s - F p) :=
      htau.trans (by rw [mul_min_of_nonneg _ _ hMε_pos.le]; exact min_le_right _ _)
    rw [mul_max_of_nonneg _ _ hMε_pos.le] at h1; linarith [max_le hGp_le hsF_le]
  have hibp := hE_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hY_ac hE_deriv hY_deriv
  change ∫ p in z₂..z, E p * (|c p| * |x (τ p)|) =
    E z * Y z - E z₂ * Y z₂ - ∫ p in z₂..z, (-|c p| * E p) * Y p at hibp
  have hEz₂ : E z₂ = 1 := by
    dsimp [E]; rw [hFz₂, stabilityCut_def, sub_self, neg_zero, Real.exp_zero]
  have hI₁ := hY_int.continuousOn_mul (hE_ac.continuousOn.mono (by rw [uIcc_of_le hz₂z]))
  have hI₂ := (hE_ac.intervalIntegrable_of_ae_hasDerivAt hE_deriv).mul_continuousOn
    (hY_ac.continuousOn.mono (by rw [uIcc_of_le hz₂z]))
  have hI₃ : IntervalIntegrable (fun p ↦ E p * |c p| * (Mε * (Real.sqrt (2 * s) - 1)))
      volume z₂ z :=
    (((hE_ac.intervalIntegrable_of_ae_hasDerivAt hE_deriv).neg).congr_ae
      (ae_of_all _ fun p ↦ by dsimp; ring)).mul_const _
  have hEY_eq : E z * Y z = ∫ p in z₂..z, E p * |c p| * (|x (τ p)| - Y p) := by
    have hYz₂ : Y z₂ = 0 := intervalIntegral.integral_same
    rw [hYz₂, mul_zero, sub_zero] at hibp
    rw [show E z * Y z = ∫ p in z₂..z, (E p * (|c p| * |x (τ p)|) + (-|c p| * E p) * Y p) by
      rw [intervalIntegral.integral_add hI₁ hI₂]; linarith]
    exact intervalIntegral.integral_congr fun p _ ↦ by ring
  have hE_int_eq : ∫ p in z₂..z, E p * |c p| = 1 - E z := by
    have hftc := hE_ac.integral_eq_sub_of_ae_hasDerivAt hE_deriv; rw [hEz₂] at hftc
    rw [show ∫ p in z₂..z, E p * |c p| = - ∫ p in z₂..z, (-|c p| * E p) by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun p _ ↦ by ring,
      hftc]; ring
  have hEY_le : E z * Y z ≤ Mε * (Real.sqrt (2 * s) - 1) * (1 - E z) := by
    have hmono := intervalIntegral.integral_mono_on hz₂z
      ((hI₁.add hI₂).congr_ae (ae_of_all _ fun p ↦ by dsimp; ring)) hI₃ fun p hp ↦
      mul_le_mul_of_nonneg_left (hτp_bound p hp) (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
    rw [hEY_eq]; calc ∫ p in z₂..z, E p * |c p| * (|x (τ p)| - Y p) ≤ _ := hmono
      _ = Mε * (Real.sqrt (2 * s) - 1) * (1 - E z) := by
          rw [intervalIntegral.integral_mul_const, hE_int_eq]; ring
  have hY_le : Y z ≤ Mε * (Real.sqrt (2 * s) - 1) * (Real.exp (F z - stabilityCut s) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hEY_le (Real.exp_pos (F z - stabilityCut s)).le
    have hprod : Real.exp (F z - stabilityCut s) * E z = 1 := by
      dsimp [E]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Y z = Real.exp (F z - stabilityCut s) * (E z * Y z) := by rw [← mul_assoc, hprod, one_mul]
      _ ≤ Real.exp (F z - stabilityCut s) * (Mε * (Real.sqrt (2 * s) - 1) * (1 - E z)) := hmul
      _ = Mε * (Real.sqrt (2 * s) - 1) * (Real.exp (F z - stabilityCut s) - 1) := by
          linear_combination -Mε * (Real.sqrt (2 * s) - 1) * hprod
  have hxz_bound := hxz_eq ▸ hx_bound z ⟨hz₂z, le_rfl⟩ z ⟨ht'z, le_rfl⟩
  have hα_le_psi : α ≤ stabilityPsi s (F z) := by
    rw [stabilityPsi_of_ge_cut hs (by rw [← hFz₂]; exact hF_mono ⟨ht'z₂, hz₂z⟩ ⟨ht'z, le_rfl⟩ hz₂z)]
    exact le_of_mul_le_mul_right (by linarith) hMε_pos
  have hpsi_lt : stabilityPsi s (F z) < α := by
    rw [hα_eq]; exact strictMono_stabilityPsi (Ico_subset_Icc_self hs) hFz_lt
  exact lt_irrefl α (hα_le_psi.trans_lt hpsi_lt)

private lemma lambda_mid_strict {c τ : ℝ → ℝ} {a t_ρ ρ t₀ s : ℝ} {x : ℝ → ℝ}
    (hs : s ∈ Ico 1 2) (hc_loc : LocallyIntegrableOn c (Ici a) volume)
    (hτ : IsAdmissibleDelay τ a) (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hbound : ∀ u ≥ ρ, ∫ ζ in τ u..u, |c ζ| ≤ s)
    {t t' z Mε z₁ : ℝ} (ht₀t : t₀ ≤ t) (hτ_two : t₀ ≤ (tauMin τ)^[2] t)
    (htt' : t ≤ t') (hxt' : x t' = 0) (hMε_pos : 0 < Mε)
    (hwin_z : ∀ v ∈ Icc ((tauMin τ)^[2] t) z, |x v| ≤ Mε)
    (ht'z₁ : t' ≤ z₁) (hz₁z : z₁ ≤ z)
    (hF_cont : ContinuousOn (fun v ↦ ∫ p in t'..v, |c p|) (Icc t' z))
    (hF_mono : MonotoneOn (fun v ↦ ∫ p in t'..v, |c p|) (Icc t' z))
    (hG_cont : ContinuousOn (fun v ↦ Mε⁻¹ * sSup ((fun u ↦ |x u|) '' Icc t' v)) (Icc t' z))
    (hFz₁ : ∫ p in t'..z₁, |c p| = s - 1)
    (hGz₁ : Mε⁻¹ * sSup ((fun u ↦ |x u|) '' Icc t' z₁) ≤ s - 1) :
    ∀ v ∈ Icc z₁ z, ∫ p in t'..v, |c p| < stabilityCut s →
      Mε⁻¹ * sSup ((fun u ↦ |x u|) '' Icc t' v) < s - ∫ p in t'..v, |c p| := by
  let F : ℝ → ℝ := fun v ↦ ∫ p in t'..v, |c p|
  let G : ℝ → ℝ := fun v ↦ Mε⁻¹ * sSup ((fun u ↦ |x u|) '' Icc t' v)
  intro v hv hFv; by_contra hnot_lt
  let S : Set ℝ := {q ∈ Icc z₁ v | s - F q ≤ G q}
  have hS_closed : IsClosed S := by
    have hsub := Icc_subset_Icc ht'z₁ hv.2
    rw [show S = Icc z₁ v ∩ ((fun q ↦ s - F q - G q) ⁻¹' Iic 0) by ext q; simp [S]]
    exact ((continuousOn_const.sub (hF_cont.mono hsub)).sub
      (hG_cont.mono hsub)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hbdd_S : BddBelow S := ⟨z₁, fun _ hq ↦ hq.1.1⟩
  let ϖ : ℝ := sInf S
  have hϖ_mem := hS_closed.csInf_mem ⟨v, ⟨hv.1, le_rfl⟩, not_lt.mp hnot_lt⟩ hbdd_S
  have hz₁ϖ := hϖ_mem.1.1.lt_of_ne fun hEq ↦ by
    have hge := hϖ_mem.2; rw [← hEq] at hge; dsimp [F, G] at hge; linarith [hFz₁, hGz₁, hs.2]
  have hFϖ_lt : F ϖ < stabilityCut s := (hF_mono ⟨ht'z₁.trans hϖ_mem.1.1, hϖ_mem.1.2.trans hv.2⟩
    ⟨ht'z₁.trans hv.1, hv.2⟩ hϖ_mem.1.2).trans_lt hFv
  have hstep := lambda_mid_branch_step (Ico_subset_Icc_self hs) hc_loc hτ hρ ht₀ hx hbound
    ht₀t hτ_two htt' hxt' hMε_pos hwin_z ht'z₁ hz₁ϖ (hϖ_mem.1.2.trans hv.2) hFz₁ hFϖ_lt.le hGz₁
    fun q hq ↦ by
      by_contra hq_not
      exact hq.2.not_ge (csInf_le hbdd_S ⟨⟨hq.1, hq.2.le.trans hϖ_mem.1.2⟩, not_lt.mp hq_not⟩)
  have hFϖ_ge : s - 1 ≤ F ϖ := by
    dsimp [F]; rw [← hFz₁]
    exact hF_mono ⟨ht'z₁, hz₁z⟩ ⟨ht'z₁.trans hϖ_mem.1.1, hϖ_mem.1.2.trans hv.2⟩ hϖ_mem.1.1
  have hdiff_pos : 0 < (s - F ϖ) - stabilityPsi s (F ϖ) := by
    rw [stabilityPsi_of_mem_mid hFϖ_ge hFϖ_lt.le]
    have hsq := Real.sq_sqrt (by linarith [hs.1] : 0 ≤ 2 * s)
    rw [show (s - F ϖ) - ((s - 1) + (s * (F ϖ - (s - 1)) - (F ϖ ^ 2 - (s - 1) ^ 2) / 2)) =
        ((F ϖ - stabilityCut s) * (F ϖ - (1 + s + Real.sqrt (2 * s)))) / 2 by
      rw [stabilityCut_def]; linarith [hsq]]
    have hsqrt_pos := Real.sqrt_pos.mpr (by linarith [hs.1] : 0 < 2 * s)
    rw [stabilityCut_def] at hFϖ_lt
    exact div_pos (mul_pos_of_neg_of_neg (by rw [stabilityCut_def]; linarith) (by linarith))
      (by norm_num)
  linarith [hstep, hϖ_mem.2]

/-- **Sharp $(\Lambda(s), s)$-contraction criterion (fixed-point parameter form)**:
for `s ∈ [1, 2]`, `l' ∈ (Λ(s) - 1, Λ(s)]`, and `α ∈ [1 + l' - Λ(s), 1]` with `α = ψ_s(l' - α)`,
at every zero `t ≥ t₁` with `t₀ ≤ (tauMin τ)^[2] t`,
`|x u| ≤ α * sup_{[(tauMin τ)^[2] t, t]} |x|` (`u ≥ t`). -/
theorem lambda_contraction_of_param {c τ : ℝ → ℝ} {a t_ρ ρ t₀ t₁ s l' α : ℝ} {x : ℝ → ℝ}
    (hs : s ∈ Icc 1 2) (hl' : l' ∈ Ioc (stabilityLambda s - 1) (stabilityLambda s))
    (hα_mem : α ∈ Icc (1 + l' - stabilityLambda s) 1) (hα_eq : α = stabilityPsi s (l' - α))
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀)
    (hx : IsLinearDelaySolOn c τ t₀ x) (hbound : ∀ u ≥ ρ, ∫ ζ in τ u..u, |c ζ| ≤ s)
    (hx_thr : HasOscillationSpeedThreshold c t₁ l' x) (ht₀t₁ : t₀ ≤ t₁)
    {t : ℝ} (ht₁ : t₁ ≤ t) (hτ_two : t₀ ≤ (tauMin τ)^[2] t) (hx_zero : x t = 0) :
    ∀ u ≥ t, |x u| ≤ α * sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t) := by
  have hα_pos : 0 < α := by linarith [hl'.1, hα_mem.1]
  have hα_le : α ≤ 1 := hα_mem.2; have ht₀t := ht₀t₁.trans ht₁
  obtain ⟨hat₀, htau₀_le, hbdd_t, htau_le, _, htau2_le, _⟩ := tauMin_two_bounds hτ hρ ht₀ ht₀t
  have hcomp_win :=
    isCompact_abs_image_Icc (v := t) hx.locallyAC.continuousOn (htau₀_le.trans hτ_two)
  let M : ℝ := sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t)
  have hM_nonneg : 0 ≤ M := (abs_nonneg (x t)).trans
    (le_csSup hcomp_win.bddAbove ⟨t, ⟨htau2_le.trans htau_le, le_rfl⟩, rfl⟩)
  have hε_bound : ∀ ε > 0, ∀ u ≥ t, |x u| ≤ α * max M ε := by
    intro ε hε; let Mε : ℝ := max M ε; have hMε_pos : 0 < Mε := lt_of_lt_of_le hε (le_max_right M ε)
    by_contra hnot; push Not at hnot
    obtain ⟨t', z, y, htt', ht'z, hzy, hxz_eq, hxt', hxy, hIcc_le, hnozero, hu₀⟩ :=
      exists_zero_bracket_of_abs_gt (hx.locallyAC.continuousOn.mono
        (Ici_subset_Ici.mpr (htau₀_le.trans ht₀t))) hx_thr.isOscillatory
        (mul_pos hα_pos hMε_pos) hx_zero hnot
    have hwin_z : ∀ v ∈ Icc ((tauMin τ)^[2] t) z, |x v| ≤ Mε := fun v hv ↦ by
      rcases le_or_gt v t with hvt | htv
      · exact (le_csSup hcomp_win.bddAbove ⟨v, ⟨hv.1, hvt⟩, rfl⟩).trans (le_max_left M ε)
      · exact (hIcc_le v ⟨htv.le, hv.2⟩).trans (mul_le_of_le_one_left hMε_pos.le hα_le)
    have hFz_lt := lambda_z_int_lt hα_pos hα_le hc_loc hτ hρ ht₀ hx hx_thr ht₀t₁ ht₁ htt' ht'z
      hzy hxz_eq hxy hIcc_le hnozero hMε_pos hwin_z hu₀
    let F : ℝ → ℝ := fun v ↦ ∫ p in t'..v, |c p|
    let G : ℝ → ℝ := fun v ↦ Mε⁻¹ * sSup ((fun u ↦ |x u|) '' Icc t' v)
    have hc_abs_t'z := intervalIntegrable_abs_of_Icc hc_loc (hat₀.trans (ht₀t.trans htt')) ht'z.le
    have hF_cont : ContinuousOn F (Icc t' z) := by
      simpa [uIcc_of_le ht'z.le] using
        (hc_abs_t'z.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
    have hF_mono : MonotoneOn F (Icc t' z) := fun v₁ hv₁ v₂ hv₂ hv₁₂ ↦
      intervalIntegral.integral_mono_interval le_rfl hv₁.1 hv₁₂ (Eventually.of_forall fun _ ↦
        abs_nonneg _) (hc_abs_t'z.mono_set (by
          rw [uIcc_of_le (hv₁.1.trans hv₁₂), uIcc_of_le ht'z.le]; exact Icc_subset_Icc_right hv₂.2))
    have hG_cont : ContinuousOn G (Icc t' z) := continuousOn_const.mul (continuousOn_sSup_Icc
      (hx.locallyAC.continuousOn.abs.mono fun _ hv ↦ (htau₀_le.trans (ht₀t.trans htt')).trans hv.1))
    have hGz_eq : G z = α := by
      have hsup_eq : sSup ((fun u ↦ |x u|) '' Icc t' z) = α * Mε := le_antisymm
        (csSup_le ⟨|x z|, z, ⟨ht'z.le, le_rfl⟩, rfl⟩ fun _ ⟨u, hu, hEq⟩ ↦
          hEq ▸ hIcc_le u ⟨htt'.trans hu.1, hu.2⟩)
        (hxz_eq ▸ le_csSup (isCompact_abs_image_Icc (v := z) hx.locallyAC.continuousOn
          (htau₀_le.trans (ht₀t.trans htt'))).bddAbove ⟨z, ⟨ht'z.le, le_rfl⟩, rfl⟩)
      dsimp [G]; rw [hsup_eq, mul_comm α Mε, ← mul_assoc, inv_mul_cancel₀ hMε_pos.ne', one_mul]
    have hG_le_F : ∀ v ∈ Icc t' z, F v ≤ s - 1 → G v ≤ F v := fun v hv _ ↦
      inv_sSup_le_of_forall hv.1 hMε_pos fun u hu ↦ by
        have ht₀t' := ht₀t.trans htt'
        have hsub := hx.abs_sub_le_integral hu.1 ht₀t' (htau₀_le.trans ht₀t')
        rw [hxt', sub_zero] at hsub
        have hc_abs_t'u := hc_abs_t'z.mono_set (by
          rw [uIcc_of_le hu.1, uIcc_of_le ht'z.le]; exact Icc_subset_Icc_right (hu.2.trans hv.2))
        have hmono_u := integral_abs_mul_tau_le hx hc_abs_t'u ht₀t' hu.1 (htau₀_le.trans ht₀t')
          fun p hp ↦ hwin_z (τ p) ⟨htau2_le.trans (tauMin_le_apply hbdd_t (htt'.trans hp.1.le)),
            (hτ.le_self (hat₀.trans (ht₀t'.trans hp.1.le))).trans (hp.2.trans (hu.2.trans hv.2))⟩
        exact hsub.trans (hmono_u.trans (mul_le_mul_of_nonneg_left
          (hF_mono ⟨hu.1, hu.2.trans hv.2⟩ hv hu.2) hMε_pos.le))
    by_cases hFz_sub : F z ≤ s - 1
    · have h1 := hGz_eq ▸ hG_le_F z ⟨ht'z.le, le_rfl⟩ hFz_sub
      have h2 := (stabilityPsi_of_le_sub_one hFz_sub).symm
      have h3 : stabilityPsi s (F z) < α := by
        rw [hα_eq]; exact strictMono_stabilityPsi hs hFz_lt
      linarith
    · have hs_lt_Fz := not_le.mp hFz_sub
      rcases hs.2.eq_or_lt with rfl | hs2
      · have hsub := hx.abs_sub_le_integral ht'z.le (ht₀t.trans htt')
          (htau₀_le.trans (ht₀t.trans htt'))
        rw [hxt', sub_zero, hxz_eq] at hsub
        have hmono_z := integral_abs_mul_tau_le hx hc_abs_t'z (ht₀t.trans htt') ht'z.le
          (htau₀_le.trans (ht₀t.trans htt')) fun p hp ↦ hwin_z (τ p)
            ⟨htau2_le.trans (tauMin_le_apply hbdd_t (htt'.trans hp.1.le)),
              (hτ.le_self (hat₀.trans (ht₀t.trans (htt'.trans hp.1.le)))).trans hp.2⟩
        have h1 : α ≤ F z := le_of_mul_le_mul_right (by linarith) hMε_pos
        rw [stabilityPsi_two] at hα_eq; linarith
      · have hs_ico : s ∈ Ico 1 2 := ⟨hs.1, hs2⟩
        obtain ⟨z₁, hz₁_mem, hFz₁⟩ := intermediate_value_Icc ht'z.le hF_cont
          ⟨by rw [show F t' = 0 from intervalIntegral.integral_same]; linarith [hs.1], hs_lt_Fz.le⟩
        have hz₁z := hz₁_mem.2.lt_of_ne fun hEq ↦ by rw [hEq] at hFz₁; linarith
        have hGz₁ : G z₁ ≤ s - 1 := by
          have hle := hG_le_F z₁ hz₁_mem hFz₁.le; rwa [hFz₁] at hle
        have hmid_strict := lambda_mid_strict hs_ico hc_loc hτ hρ ht₀ hx hbound ht₀t hτ_two
          htt' hxt' hMε_pos hwin_z hz₁_mem.1 hz₁_mem.2 hF_cont hF_mono hG_cont hFz₁ hGz₁
        by_cases hFz_cut : F z < stabilityCut s
        · have hstep := lambda_mid_branch_step hs hc_loc hτ hρ ht₀ hx hbound ht₀t hτ_two
            htt' hxt' hMε_pos hwin_z hz₁_mem.1 hz₁z le_rfl hFz₁ hFz_cut.le hGz₁ fun q hq ↦
              hmid_strict q ⟨hq.1, hq.2.le⟩ ((hF_mono ⟨hz₁_mem.1.trans hq.1, hq.2.le⟩
                ⟨ht'z.le, le_rfl⟩ hq.2.le).trans_lt hFz_cut)
          have h1 : α ≤ stabilityPsi s (F z) := hGz_eq ▸ hstep
          have h2 : stabilityPsi s (F z) < α := by
            rw [hα_eq]; exact strictMono_stabilityPsi hs hFz_lt
          linarith
        · let Z₂ : Set ℝ := {r ∈ Icc z₁ z | stabilityCut s ≤ F r}
          have hZ₂_closed : IsClosed Z₂ := by
            rw [show Z₂ = Icc z₁ z ∩ (F ⁻¹' Ici (stabilityCut s)) by ext r; simp [Z₂]]
            exact (hF_cont.mono (Icc_subset_Icc_left hz₁_mem.1)).preimage_isClosed_of_isClosed
              isClosed_Icc isClosed_Ici
          have hbdd_Z₂ : BddBelow Z₂ := ⟨z₁, fun _ hr ↦ hr.1.1⟩
          let z₂ : ℝ := sInf Z₂
          have hz₂_mem := hZ₂_closed.csInf_mem ⟨z, ⟨hz₁z.le, le_rfl⟩, not_lt.mp hFz_cut⟩ hbdd_Z₂
          have hz₁z₂ := hz₂_mem.1.1.lt_of_ne fun hEq ↦
            (sub_one_lt_stabilityCut hs_ico).not_ge (by have h := hz₂_mem.2; rwa [← hEq, hFz₁] at h)
          have hFz₂_le : F z₂ ≤ stabilityCut s := by
            by_contra hlt_cut
            obtain ⟨r, hr_mem, hFr⟩ := intermediate_value_Icc hz₁z₂.le
              (hF_cont.mono (Icc_subset_Icc hz₁_mem.1 hz₂_mem.1.2))
              ⟨(hFz₁ ▸ sub_one_lt_stabilityCut hs_ico).le, (not_le.mp hlt_cut).le⟩
            have hz₂_le_r := csInf_le hbdd_Z₂ ⟨⟨hr_mem.1, hr_mem.2.trans hz₂_mem.1.2⟩, hFr.ge⟩
            rw [le_antisymm hr_mem.2 hz₂_le_r] at hFr; linarith [not_le.mp hlt_cut]
          have hFz₂ : F z₂ = stabilityCut s := le_antisymm hFz₂_le hz₂_mem.2
          have hmid_step := lambda_mid_branch_step hs hc_loc hτ hρ ht₀ hx hbound ht₀t hτ_two
            htt' hxt' hMε_pos hwin_z hz₁_mem.1 hz₁z₂ hz₂_mem.1.2 hFz₁ hFz₂_le hGz₁
            fun q hq ↦ hmid_strict q ⟨hq.1, hq.2.le.trans hz₂_mem.1.2⟩ (by
              by_contra hnot_lt
              exact hq.2.not_ge (csInf_le hbdd_Z₂ ⟨⟨hq.1, hq.2.le.trans hz₂_mem.1.2⟩,
                not_lt.mp hnot_lt⟩))
          have hGz₂ : G z₂ ≤ Real.sqrt (2 * s) - 1 := by
            calc G z₂ ≤ stabilityPsi s (F z₂) := hmid_step
              _ = stabilityPsi s (stabilityCut s) := by rw [hFz₂]
              _ = Real.sqrt (2 * s) - 1 := stabilityPsi_cut hs
          exact lambda_exp_branch_contra hs_ico hc_loc hτ hρ ht₀ hx hbound ht₀t hτ_two
            htt' hxz_eq hxt' hMε_pos hwin_z (hz₁_mem.1.trans hz₁z₂.le) hz₂_mem.1.2 hFz₂ hGz₂
            hFz_lt hα_eq
  intro u hu; change |x u| ≤ α * M
  rcases hM_nonneg.eq_or_lt with hM0 | hMpos
  · rw [← hM0, mul_zero]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hbd := hε_bound ε hε u hu; rw [← hM0, max_eq_right hε.le] at hbd
    linarith [mul_le_of_le_one_left hε.le hα_le]
  · simpa [M] using hε_bound M hMpos u hu

/-- **Sharp $(\Lambda(s), s)$-contraction criterion (`s`-bound form)**: for `s ∈ [1, 2]` and
`ℓ ≤ Λ(s)`, every zero `t ≥ t₁` with `t₀ ≤ (tauMin τ)^[2] t` contracts by
`ODE.lambdaContractionFactor s ℓ`. -/
theorem lambda_contraction_of_le {c τ : ℝ → ℝ} {a t_ρ ρ t₀ t₁ s ℓ : ℝ} {x : ℝ → ℝ}
    (hs : s ∈ Icc 1 2) (hℓ : ℓ ≤ stabilityLambda s)
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀) (hx : IsLinearDelaySolOn c τ t₀ x)
    (hbound : ∀ u ≥ ρ, ∫ ζ in τ u..u, |c ζ| ≤ s)
    (hx_thr : HasOscillationSpeedThreshold c t₁ ℓ x) (ht₀t₁ : t₀ ≤ t₁)
    {t : ℝ} (ht₁ : t₁ ≤ t) (hτ_two : t₀ ≤ (tauMin τ)^[2] t) (hx_zero : x t = 0) :
    ∀ u ≥ t, |x u| ≤ lambdaContractionFactor s ℓ *
      sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t) := by
  rcases hℓ.eq_or_lt with rfl | hlt
  · exact lambda_contraction_of_param hs
      (by rw [lambdaStrictThreshold_stabilityLambda]; exact ⟨by linarith, le_rfl⟩)
      (by rw [lambdaContractionFactor_stabilityLambda, lambdaStrictThreshold_stabilityLambda]
          exact ⟨by linarith, le_rfl⟩)
      (lambdaContractionFactor_eq_stabilityPsi hs le_rfl) hc_loc hτ hρ ht₀ hx hbound
      (hx_thr.mono_ell (le_lambdaStrictThreshold le_rfl)) ht₀t₁ ht₁ hτ_two hx_zero
  · have hmem := lambdaStrictThreshold_mem_Ioo hlt
    have hspec := (lambdaContractionParam_spec hs hmem).1
    have hα_eq : lambdaContractionFactor s ℓ =
        lambdaContractionParam s (lambdaStrictThreshold s ℓ) := by
      rw [lambdaContractionFactor_def]; split_ifs with h1
      · exact absurd h1 hlt.ne
      · rfl
    exact lambda_contraction_of_param hs ⟨hmem.1, hmem.2.le⟩
      (hα_eq ▸ ⟨hspec.1.le, hspec.2.le⟩) (lambdaContractionFactor_eq_stabilityPsi hs hlt.le)
      hc_loc hτ hρ ht₀ hx hbound (hx_thr.mono_ell (le_lambdaStrictThreshold hlt.le)) ht₀t₁ ht₁
      hτ_two hx_zero

/-- **Sharp $(\Lambda(s), s)$-contraction criterion (guarded `sSup` form)**. -/
theorem lambda_contraction {c τ : ℝ → ℝ} {a t_ρ ρ t₀ t₁ s ℓ : ℝ} {x : ℝ → ℝ}
    (hs : s ∈ Icc 1 2) (hℓ : ℓ ≤ stabilityLambda s)
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀) (hx : IsLinearDelaySolOn c τ t₀ x)
    (hbdd : BddAbove ((fun u ↦ ∫ ζ in τ u..u, |c ζ|) '' Ici ρ))
    (hsSup : sSup ((fun u ↦ ∫ ζ in τ u..u, |c ζ|) '' Ici ρ) ≤ s)
    (hx_thr : HasOscillationSpeedThreshold c t₁ ℓ x) (ht₀t₁ : t₀ ≤ t₁)
    {t : ℝ} (ht₁ : t₁ ≤ t) (hτ_two : t₀ ≤ (tauMin τ)^[2] t) (hx_zero : x t = 0) :
    ∀ u ≥ t, |x u| ≤ lambdaContractionFactor s ℓ *
      sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t) :=
  lambda_contraction_of_le hs hℓ hc_loc hτ hρ ht₀ hx
    (fun _ hu ↦ (le_csSup hbdd ⟨_, hu, rfl⟩).trans hsSup) hx_thr ht₀t₁ ht₁ hτ_two hx_zero

/-- **Sharp $(\Lambda(s), s)$-boundedness criterion (`s`-bound form)**: for `s ∈ [1, 2]` and
`ℓ ≤ Λ(s)`, every `ℓ`-rapidly oscillating solution on `[t₀, ∞)` is bounded on `[tauMin τ t₀, ∞)`.
-/
theorem bounded_of_isRapidlyOscillating_of_le {c τ : ℝ → ℝ} {a t_ρ ρ t₀ s ℓ : ℝ} {x : ℝ → ℝ}
    (hs : s ∈ Icc 1 2) (hℓ : ℓ ≤ stabilityLambda s)
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀) (hx : IsLinearDelaySolOn c τ t₀ x)
    (hbound : ∀ u ≥ ρ, ∫ ζ in τ u..u, |c ζ| ≤ s) (hx_rap : IsRapidlyOscillating c t₀ ℓ x) :
    ∃ C : ℝ, ∀ u ≥ tauMin τ t₀, |x u| ≤ C :=
  let ⟨t₁, ht₀t₁, hx_thr⟩ := (isRapidlyOscillating_iff_exists_threshold c t₀ ℓ x).mp hx_rap
  bounded_of_zero_contraction hτ hρ ht₀ hx.locallyAC.continuousOn hx_thr.isOscillatory
    (T₀ := t₁) (lambdaContractionFactor_le_one hs hℓ) fun _ ht_max hτ_two hx_zero u hu ↦
      lambda_contraction_of_le hs hℓ hc_loc hτ hρ ht₀ hx hbound hx_thr ht₀t₁
        ((le_max_right t₀ t₁).trans ht_max) hτ_two hx_zero u hu

/-- **Sharp $(\Lambda(s), s)$-boundedness criterion (guarded `sSup` form)**. -/
theorem bounded_of_isRapidlyOscillating_of_sSup_le {c τ : ℝ → ℝ} {a t_ρ ρ t₀ s ℓ : ℝ}
    {x : ℝ → ℝ} (hs : s ∈ Icc 1 2) (hℓ : ℓ ≤ stabilityLambda s)
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀) (hx : IsLinearDelaySolOn c τ t₀ x)
    (hbdd : BddAbove ((fun u ↦ ∫ ζ in τ u..u, |c ζ|) '' Ici ρ))
    (hsSup : sSup ((fun u ↦ ∫ ζ in τ u..u, |c ζ|) '' Ici ρ) ≤ s)
    (hx_rap : IsRapidlyOscillating c t₀ ℓ x) : ∃ C : ℝ, ∀ u ≥ tauMin τ t₀, |x u| ≤ C :=
  bounded_of_isRapidlyOscillating_of_le hs hℓ hc_loc hτ hρ ht₀ hx
    (fun _ hu ↦ (le_csSup hbdd ⟨_, hu, rfl⟩).trans hsSup) hx_rap

/-- **Sharp $(\Lambda(s), s)$-asymptotic stability criterion (`s`-bound form)**: for `s ∈ [1, 2]`
and `ℓ < Λ(s)`, every `ℓ`-rapidly oscillating solution on `[t₀, ∞)` satisfies `x(t) → 0`. -/
theorem tendsto_zero_of_isRapidlyOscillating_of_lt {c τ : ℝ → ℝ} {a t_ρ ρ t₀ s ℓ : ℝ} {x : ℝ → ℝ}
    (hs : s ∈ Icc 1 2) (hℓ : ℓ < stabilityLambda s)
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀) (hx : IsLinearDelaySolOn c τ t₀ x)
    (hbound : ∀ u ≥ ρ, ∫ ζ in τ u..u, |c ζ| ≤ s) (hx_rap : IsRapidlyOscillating c t₀ ℓ x) :
    Tendsto x atTop (𝓝 0) :=
  let ⟨t₁, ht₀t₁, hx_thr⟩ := (isRapidlyOscillating_iff_exists_threshold c t₀ ℓ x).mp hx_rap
  tendsto_zero_of_zero_contraction hτ hρ ht₀ hx.locallyAC.continuousOn hx_thr.isOscillatory
    (T₀ := t₁) (lambdaContractionFactor_pos hs hℓ.le).le (lambdaContractionFactor_lt_one hs hℓ)
    fun _ ht_max hτ_two hx_zero u hu ↦ lambda_contraction_of_le hs hℓ.le hc_loc hτ hρ ht₀ hx
      hbound hx_thr ht₀t₁ ((le_max_right t₀ t₁).trans ht_max) hτ_two hx_zero u hu

/-- **Sharp $(\Lambda(s), s)$-asymptotic stability criterion (guarded `sSup` form)**. -/
theorem tendsto_zero_of_isRapidlyOscillating_of_sSup_lt {c τ : ℝ → ℝ} {a t_ρ ρ t₀ s ℓ : ℝ}
    {x : ℝ → ℝ} (hs : s ∈ Icc 1 2) (hℓ : ℓ < stabilityLambda s)
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀) (hx : IsLinearDelaySolOn c τ t₀ x)
    (hbdd : BddAbove ((fun u ↦ ∫ ζ in τ u..u, |c ζ|) '' Ici ρ))
    (hsSup : sSup ((fun u ↦ ∫ ζ in τ u..u, |c ζ|) '' Ici ρ) ≤ s)
    (hx_rap : IsRapidlyOscillating c t₀ ℓ x) : Tendsto x atTop (𝓝 0) :=
  tendsto_zero_of_isRapidlyOscillating_of_lt hs hℓ hc_loc hτ hρ ht₀ hx
    (fun _ hu ↦ (le_csSup hbdd ⟨_, hu, rfl⟩).trans hsSup) hx_rap

end LambdaStability

/-! ### 4. Exponential Decay under Strict Contraction -/

section ExponentialDecay

private lemma exp_decay_window_step {c τ : ℝ → ℝ} {a t_ρ ρ t₀ t₁ ℓ d C D : ℝ}
    {x : ℝ → ℝ} (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀) (hx : IsLinearDelaySolOn c τ t₀ x)
    (hx_thr : HasOscillationSpeedThreshold c t₁ ℓ x) (ht₀t₁ : t₀ ≤ t₁) (hd_pos : 0 < d)
    (hcontract : ∀ t ≥ t₁, t₀ ≤ (tauMin τ)^[2] t → x t = 0 →
      ∀ u ≥ t, |x u| ≤ d * sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t))
    (hC_pos : 0 < C) (hD_pos : 0 < D) (hC : ∀ t ≥ t₁, t - (tauMin τ)^[2] t ≤ C)
    (hD : ∀ t ≥ t₁, D ≤ ∫ z in ((tauMin τ)^[2] t)..t, |c z|) {p r : ℝ} (ht₁p : t₁ ≤ p)
    (hpr : p + (C * ((Nat.floor (ℓ / D) + 1 : ℕ) : ℝ) + C + 1) ≤ r) :
    ∀ u ≥ r, |x u| ≤ d * sSup ((fun v ↦ |x v|) '' Icc p r) := by
  let β : ℕ := Nat.floor (ℓ / D) + 1; have hpr' : p + (C * (β : ℝ) + C + 1) ≤ r := hpr
  have hβ_pos : 0 < (β : ℝ) := by positivity
  have hDβ : ℓ < D * (β : ℝ) := by
    have hlt : ℓ / D < (β : ℝ) := by dsimp [β]; push_cast; exact Nat.lt_floor_add_one (ℓ / D)
    linarith [(div_lt_iff₀ hD_pos).mp hlt]
  let rseq : ℕ → ℝ := Nat.rec r (fun _ prev ↦ (tauMin τ)^[2] prev)
  have hrseq_bounds : ∀ j : ℕ, j ≤ β →
      r - (j : ℝ) * C ≤ rseq j ∧ rseq j ≤ r ∧ t₁ ≤ rseq j := fun j ↦ by
    induction j with
    | zero =>
      intro _; dsimp [rseq]
      exact ⟨by norm_num, le_rfl, by linarith [show (0 : ℝ) ≤ C * (β : ℝ) + C + 1 by positivity]⟩
    | succ j ih =>
      intro hj_le; obtain ⟨hlow, hup, ht₁_rj⟩ := ih (Nat.le_of_succ_le hj_le)
      have hj1_real : ((j : ℝ) + 1) ≤ (β : ℝ) := by exact_mod_cast hj_le
      have hC_rj := hC (rseq j) ht₁_rj
      have hrseq_succ : rseq (j + 1) = (tauMin τ)^[2] (rseq j) := rfl
      have hlow' : r - ((j : ℝ) + 1) * C ≤ rseq (j + 1) := by rw [hrseq_succ]; linarith
      obtain ⟨_, _, _, htau_le, _, htau2_le, _⟩ :=
        tauMin_two_bounds hτ hρ ht₀ (ht₀t₁.trans ht₁_rj)
      have hC_ge : 0 ≤ ((β : ℝ) - ((j : ℝ) + 1)) * C := mul_nonneg (by linarith) hC_pos.le
      exact ⟨by push_cast; exact hlow', (hrseq_succ ▸ htau2_le.trans htau_le).trans hup,
        by nlinarith⟩
  have hrβ_low : r - C * (β : ℝ) ≤ rseq β := by nlinarith [(hrseq_bounds β le_rfl).1]
  have hrβ_up : rseq β ≤ r := (hrseq_bounds β le_rfl).2.1
  have ht₁_rCβ : t₁ ≤ r - C * (β : ℝ) := by nlinarith [hC_pos, hpr']
  have hat₀ := hρ.a_lt_rho.le.trans ht₀
  have htau₀_le := tauMin_le_self (bddBelow_image_Ici_mono ht₀ hρ.bddBelow_rho) (hτ.le_self hat₀)
  have hle_full : r - C * (β : ℝ) ≤ r := by nlinarith [hC_pos, hβ_pos]
  have hc_abs_full :=
    intervalIntegrable_abs_of_Icc hc_loc (hat₀.trans (ht₀t₁.trans ht₁_rCβ)) hle_full
  have hc_abs_step : ∀ j < β,
      IntervalIntegrable (fun z ↦ |c z|) volume (rseq j) (rseq (j + 1)) := fun j hj ↦ by
    have hb1 := hrseq_bounds j hj.le
    obtain ⟨_, _, _, htau_le, _, htau2_le, _⟩ := tauMin_two_bounds hτ hρ ht₀ (ht₀t₁.trans hb1.2.2)
    refine hc_abs_full.mono_set ?_
    rw [uIcc_of_ge (htau2_le.trans htau_le), uIcc_of_le hle_full]
    have hlow_j1 : r - C * (β : ℝ) ≤ rseq (j + 1) := by
      have : ((j + 1 : ℕ) : ℝ) ≤ (β : ℝ) := by exact_mod_cast hj
      nlinarith [(hrseq_bounds (j + 1) hj).1]
    exact Icc_subset_Icc hlow_j1 hb1.2.1
  have hsum_int :
      ∑ j ∈ Finset.range β, ∫ z in rseq (j + 1)..rseq j, |c z| = ∫ z in rseq β..r, |c z| := by
    rw [show ∑ j ∈ Finset.range β, ∫ z in rseq (j + 1)..rseq j, |c z| =
        - ∑ j ∈ Finset.range β, ∫ z in rseq j..rseq (j + 1), |c z| by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_symm _ _,
      intervalIntegral.sum_integral_adjacent_intervals hc_abs_step]
    change -∫ z in r..rseq β, |c z| = ∫ z in rseq β..r, |c z|
    rw [intervalIntegral.integral_symm, neg_neg]
  have hD_sum : (β : ℝ) * D ≤ ∑ j ∈ Finset.range β, ∫ z in rseq (j + 1)..rseq j, |c z| :=
    calc (β : ℝ) * D = ∑ _ ∈ Finset.range β, D := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range β, ∫ z in rseq (j + 1)..rseq j, |c z| :=
          Finset.sum_le_sum fun j hj ↦ hD (rseq j) (hrseq_bounds j (Finset.mem_range.mp hj).le).2.2
  have hint_gt_ell : ℓ < ∫ z in (r - C * (β : ℝ))..r, |c z| := by
    have hmono := intervalIntegral.integral_mono_interval hrβ_low hrβ_up le_rfl
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hc_abs_full
    nlinarith
  have hw_ex : ∃ w ∈ Ioo (r - C * (β : ℝ)) r, x w = 0 := by
    by_contra hnone; push Not at hnone
    linarith [hx_thr.integral_le ht₁_rCβ (by linarith [mul_pos hC_pos hβ_pos]) hnone]
  obtain ⟨w, hw_mem, hxw⟩ := hw_ex; have ht₁w := ht₁_rCβ.trans hw_mem.1.le
  have htau2_w_ge : p ≤ (tauMin τ)^[2] w := by linarith [hw_mem.1, hC w ht₁w]
  obtain ⟨_, _, _, htau_le_w, _, htau2_le_w, _⟩ := tauMin_two_bounds hτ hρ ht₀ (ht₀t₁.trans ht₁w)
  have hne_w : ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] w) w).Nonempty :=
    ⟨|x w|, w, ⟨htau2_le_w.trans htau_le_w, le_rfl⟩, rfl⟩
  have hsup_le := csSup_le_csSup (isCompact_abs_image_Icc (v := r) hx.locallyAC.continuousOn
    (htau₀_le.trans (ht₀t₁.trans ht₁p))).bddAbove hne_w
    (image_mono (Icc_subset_Icc htau2_w_ge hw_mem.2.le))
  exact fun u hu ↦ (hcontract w ht₁w (ht₀t₁.trans (ht₁p.trans htau2_w_ge)) hxw u
    (hw_mem.2.le.trans hu)).trans (mul_le_mul_of_nonneg_left hsup_le hd_pos.le)

/-- **Quantitative exponential decay from a strict zero-contraction estimate**: under uniform
two-step lag `t - (tauMin τ)^[2] t ≤ C` and mass `∫_{(tauMin τ)^[2] t}^t |c| ≥ D` (`C, D > 0`)
for `t ≥ t₁`, any solution with contraction factor `d ∈ (0, 1)` decays exponentially on `[t₁, ∞)`
with rate `γ = -log d / (C * (⌊ℓ / D⌋₊ + 1) + C + 1)`. -/
theorem exp_decay_of_zero_contraction {c τ : ℝ → ℝ} {a t_ρ ρ t₀ t₁ ℓ d C D : ℝ}
    {x : ℝ → ℝ} (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀) (hx : IsLinearDelaySolOn c τ t₀ x)
    (hx_thr : HasOscillationSpeedThreshold c t₁ ℓ x) (ht₀t₁ : t₀ ≤ t₁) (hd_pos : 0 < d)
    (hd_lt : d < 1)
    (hcontract : ∀ t ≥ t₁, t₀ ≤ (tauMin τ)^[2] t → x t = 0 →
      ∀ u ≥ t, |x u| ≤ d * sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t))
    (hC_pos : 0 < C) (hD_pos : 0 < D) (hC : ∀ t ≥ t₁, t - (tauMin τ)^[2] t ≤ C)
    (hD : ∀ t ≥ t₁, D ≤ ∫ z in ((tauMin τ)^[2] t)..t, |c z|) :
    0 < d⁻¹ ∧ 0 < -Real.log d / (C * ((Nat.floor (ℓ / D) + 1 : ℕ) : ℝ) + C + 1) ∧
      0 < C * ((Nat.floor (ℓ / D) + 1 : ℕ) : ℝ) + C + 1 ∧
      ∀ t ≥ t₁, |x t| ≤ d⁻¹ * sSup ((fun u ↦ |x u|) ''
            Icc t₁ (t₁ + (C * ((Nat.floor (ℓ / D) + 1 : ℕ) : ℝ) + C + 1))) *
          Real.exp (-(-Real.log d / (C * ((Nat.floor (ℓ / D) + 1 : ℕ) : ℝ) + C + 1)) *
            (t - t₁)) := by
  let δ : ℝ := C * ((Nat.floor (ℓ / D) + 1 : ℕ) : ℝ) + C + 1
  let M : ℝ := d⁻¹; let γ : ℝ := -Real.log d / δ
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hlog_neg := Real.log_neg hd_pos hd_lt
  have hwin : ∀ p r : ℝ, t₁ ≤ p → p + δ ≤ r →
      ∀ u ≥ r, |x u| ≤ d * sSup ((fun v ↦ |x v|) '' Icc p r) := fun p r ↦
    exp_decay_window_step hc_loc hτ hρ ht₀ hx hx_thr ht₀t₁ hd_pos hcontract hC_pos hD_pos hC hD
  have htau₀_le := tauMin_le_self (bddBelow_image_Ici_mono ht₀ hρ.bddBelow_rho)
    (hτ.le_self (hρ.a_lt_rho.le.trans ht₀))
  let S₀ : ℝ := sSup ((fun u ↦ |x u|) '' Icc t₁ (t₁ + δ))
  have hcomp_S₀ :=
    isCompact_abs_image_Icc (v := t₁ + δ) hx.locallyAC.continuousOn (htau₀_le.trans ht₀t₁)
  have hS₀_nonneg : 0 ≤ S₀ :=
    (abs_nonneg (x t₁)).trans (le_csSup hcomp_S₀.bddAbove ⟨t₁, ⟨le_rfl, by linarith⟩, rfl⟩)
  have hpow_bound : ∀ k : ℕ, ∀ u ≥ t₁ + (k : ℝ) * δ, |x u| ≤ d ^ k * S₀ := fun k ↦ by
    induction k with
    | zero =>
      intro u hu; simp only [CharP.cast_eq_zero, zero_mul, add_zero, pow_zero, one_mul] at hu ⊢
      rcases le_or_gt u (t₁ + δ) with hle | hgt
      · exact le_csSup hcomp_S₀.bddAbove ⟨u, ⟨hu, hle⟩, rfl⟩
      · exact (hwin t₁ (t₁ + δ) le_rfl le_rfl u hgt.le).trans
          (mul_le_of_le_one_left hS₀_nonneg hd_lt.le)
    | succ k ih =>
      intro u hu
      have hsup_le : sSup ((fun v ↦ |x v|) '' Icc (t₁ + (k : ℝ) * δ)
          (t₁ + ((k + 1 : ℕ) : ℝ) * δ)) ≤ d ^ k * S₀ :=
        csSup_le ⟨|x (t₁ + (k : ℝ) * δ)|, t₁ + (k : ℝ) * δ,
          ⟨le_rfl, by push_cast; linarith⟩, rfl⟩ fun _ ⟨v, hv, hEq⟩ ↦ hEq ▸ ih v hv.1
      calc |x u| ≤ d * sSup ((fun v ↦ |x v|) '' Icc (t₁ + (k : ℝ) * δ)
            (t₁ + ((k + 1 : ℕ) : ℝ) * δ)) :=
          hwin (t₁ + (k : ℝ) * δ) (t₁ + ((k + 1 : ℕ) : ℝ) * δ)
            (le_add_of_nonneg_right (by positivity)) (by push_cast; linarith) u hu
        _ ≤ d * (d ^ k * S₀) := mul_le_mul_of_nonneg_left hsup_le hd_pos.le
        _ = d ^ (k + 1) * S₀ := by rw [pow_succ']; ring
  refine ⟨inv_pos.mpr hd_pos, div_pos (neg_pos.mpr hlog_neg) hδ_pos, hδ_pos, fun t ht₁ ↦ ?_⟩
  let k : ℕ := Nat.floor ((t - t₁) / δ)
  have hk_le : t₁ + (k : ℝ) * δ ≤ t := by
    linarith [(le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht₁) hδ_pos.le))]
  have hd_pow_le : d ^ k ≤ M * Real.exp (-γ * (t - t₁)) := by
    have hexp_k : d ^ k = Real.exp ((k : ℝ) * Real.log d) := by
      conv_lhs => rw [← Real.exp_log hd_pos]; rw [← Real.exp_nat_mul]
    rw [hexp_k, show M * Real.exp (-γ * (t - t₁)) = Real.exp (((t - t₁) / δ - 1) * Real.log d) by
      rw [show ((t - t₁) / δ - 1) * Real.log d = -Real.log d + (-γ * (t - t₁)) by
        dsimp [γ]; field_simp [hδ_pos.ne']; ring, Real.exp_add, Real.exp_neg, Real.exp_log hd_pos]]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_right (by linarith [Nat.lt_floor_add_one ((t - t₁) / δ)]) hlog_neg.le)
  calc |x t| ≤ d ^ k * S₀ := hpow_bound k t hk_le
    _ ≤ (M * Real.exp (-γ * (t - t₁))) * S₀ := mul_le_mul_of_nonneg_right hd_pow_le hS₀_nonneg
    _ = M * S₀ * Real.exp (-γ * (t - t₁)) := by ring

private lemma exp_decay_shift_threshold {x : ℝ → ℝ} {b t₁ t₂ M₂ γ : ℝ}
    (hx_cont : ContinuousOn x (Ici b)) (hbt₁ : b ≤ t₁) (ht₁t₂ : t₁ ≤ t₂) (hγ_pos : 0 < γ)
    (hdecay : ∀ t ≥ t₂, |x t| ≤ M₂ * Real.exp (-γ * (t - t₂))) :
    ∃ M > 0, ∃ γ' > 0, ∀ t ≥ t₁, |x t| ≤ M * Real.exp (-γ' * (t - t₁)) := by
  obtain ⟨v₀, _, hv₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₁t₂)
    (hx_cont.abs.mono fun _ hu ↦ hbt₁.trans hu.1)
  let B : ℝ := max M₂ |x v₀|; let M : ℝ := max (B * Real.exp (γ * (t₂ - t₁))) 1
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_right _ _), γ, hγ_pos, fun t ht ↦ ?_⟩
  rcases le_or_gt t t₂ with hle | hgt
  · have hxv : |x t| ≤ B := (hv₀_max ⟨ht, hle⟩).trans (le_max_right _ _)
    have h1 : 1 ≤ Real.exp (γ * (t₂ - t₁)) * Real.exp (-γ * (t - t₁)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc |x t| ≤ B := hxv
      _ = B * 1 := (mul_one B).symm
      _ ≤ B * (Real.exp (γ * (t₂ - t₁)) * Real.exp (-γ * (t - t₁))) :=
          mul_le_mul_of_nonneg_left h1 ((abs_nonneg _).trans hxv)
      _ ≤ M * Real.exp (-γ * (t - t₁)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · calc |x t| ≤ M₂ * (Real.exp (γ * (t₂ - t₁)) * Real.exp (-γ * (t - t₁))) := by
          rw [show Real.exp (γ * (t₂ - t₁)) * Real.exp (-γ * (t - t₁)) = Real.exp (-γ * (t - t₂))
            from by rw [← Real.exp_add]; congr 1; ring]; exact hdecay t hgt.le
      _ ≤ B * (Real.exp (γ * (t₂ - t₁)) * Real.exp (-γ * (t - t₁))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (Real.exp_pos _).le
            (Real.exp_pos _).le)
      _ ≤ M * Real.exp (-γ * (t - t₁)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

private lemma exp_decay_of_isRapidlyOscillating_exists {c τ : ℝ → ℝ}
    {a t_ρ ρ t₀ t₁ ℓ d C D : ℝ} {x : ℝ → ℝ}
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀) (hx : IsLinearDelaySolOn c τ t₀ x)
    (hx_rap : IsRapidlyOscillating c t₀ ℓ x) (ht₀t₁ : t₀ ≤ t₁) (hd_pos : 0 < d) (hd_lt : d < 1)
    (hcontract : ∀ t₂ ≥ t₀, HasOscillationSpeedThreshold c t₂ ℓ x →
      ∀ t ≥ t₂, t₀ ≤ (tauMin τ)^[2] t → x t = 0 →
      ∀ u ≥ t, |x u| ≤ d * sSup ((fun v ↦ |x v|) '' Icc ((tauMin τ)^[2] t) t))
    (hC_pos : 0 < C) (hD_pos : 0 < D) (hC : ∀ t ≥ t₁, t - (tauMin τ)^[2] t ≤ C)
    (hD : ∀ t ≥ t₁, D ≤ ∫ z in ((tauMin τ)^[2] t)..t, |c z|) :
    ∃ M > 0, ∃ γ > 0, ∀ t ≥ t₁, |x t| ≤ M * Real.exp (-γ * (t - t₁)) := by
  obtain ⟨t₁', _, hx_thr'⟩ := (isRapidlyOscillating_iff_exists_threshold c t₀ ℓ x).mp hx_rap
  let t₂ : ℝ := max t₁ t₁'; have ht₁t₂ := le_max_left t₁ t₁'; have ht₀t₂ := ht₀t₁.trans ht₁t₂
  have hx_thr := hx_thr'.mono_threshold (le_max_right t₁ t₁')
  obtain ⟨_, hγ, _, hdecay⟩ := exp_decay_of_zero_contraction hc_loc hτ hρ ht₀ hx hx_thr ht₀t₂
    hd_pos hd_lt (hcontract t₂ ht₀t₂ hx_thr) hC_pos hD_pos
    (fun t ht ↦ hC t (ht₁t₂.trans ht)) (fun t ht ↦ hD t (ht₁t₂.trans ht))
  exact exp_decay_shift_threshold hx.locallyAC.continuousOn
    ((tauMin_le_self (bddBelow_image_Ici_mono ht₀ hρ.bddBelow_rho)
      (hτ.le_self (hρ.a_lt_rho.le.trans ht₀))).trans ht₀t₁) ht₁t₂ hγ hdecay

/-- **Quantitative exponential decay in regime (a) (`0 ≤ ℓ < 2`, explicit constants)**. -/
theorem exp_decay_of_isRapidlyOscillating_lt_two_explicit
    {c τ : ℝ → ℝ} {a t_ρ ρ t₀ t₁ ℓ q C D : ℝ} {x : ℝ → ℝ} (hq : max ℓ 1 < q ∧ q < 2)
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀) (hx : IsLinearDelaySolOn c τ t₀ x)
    (hx_thr : HasOscillationSpeedThreshold c t₁ ℓ x) (ht₀t₁ : t₀ ≤ t₁) (hC_pos : 0 < C)
    (hD_pos : 0 < D) (hC : ∀ t ≥ t₁, t - (tauMin τ)^[2] t ≤ C)
    (hD : ∀ t ≥ t₁, D ≤ ∫ z in ((tauMin τ)^[2] t)..t, |c z|) :
    0 < (max (q - 1) (1 - (q - ℓ) / 2))⁻¹ ∧ 0 < -Real.log (max (q - 1) (1 - (q - ℓ) / 2)) /
        (C * ((Nat.floor (ℓ / D) + 1 : ℕ) : ℝ) + C + 1) ∧
      0 < C * ((Nat.floor (ℓ / D) + 1 : ℕ) : ℝ) + C + 1 ∧
      ∀ t ≥ t₁, |x t| ≤ (max (q - 1) (1 - (q - ℓ) / 2))⁻¹ * sSup ((fun u ↦ |x u|) ''
            Icc t₁ (t₁ + (C * ((Nat.floor (ℓ / D) + 1 : ℕ) : ℝ) + C + 1))) *
          Real.exp (-(-Real.log (max (q - 1) (1 - (q - ℓ) / 2)) /
              (C * ((Nat.floor (ℓ / D) + 1 : ℕ) : ℝ) + C + 1)) * (t - t₁)) :=
  exp_decay_of_zero_contraction hc_loc hτ hρ ht₀ hx hx_thr ht₀t₁
    (lt_of_lt_of_le (by linarith [hx_thr.nonneg, (le_max_left ℓ 1).trans_lt hq.1])
      (le_max_right _ _))
    (max_lt (by linarith [hq.2]) (by linarith [(le_max_left ℓ 1).trans_lt hq.1]))
    (fun _ ht hτ_two hxt u hu ↦ rapid_oscillation_contraction hc_loc hτ hρ ht₀ hx hx_thr.nonneg
      hx_thr ht₀t₁ (Or.inr hq) ht hτ_two hxt u hu) hC_pos hD_pos hC hD

/-- **Exponential decay in regime (a) (`0 ≤ ℓ < 2`, existential form)**. -/
theorem exp_decay_of_isRapidlyOscillating_lt_two
    {c τ : ℝ → ℝ} {a t_ρ ρ t₀ t₁ ℓ C D : ℝ} {x : ℝ → ℝ} (hℓ_lt : ℓ < 2)
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀) (hx : IsLinearDelaySolOn c τ t₀ x)
    (hx_rap : IsRapidlyOscillating c t₀ ℓ x) (ht₀t₁ : t₀ ≤ t₁) (hC_pos : 0 < C)
    (hD_pos : 0 < D) (hC : ∀ t ≥ t₁, t - (tauMin τ)^[2] t ≤ C)
    (hD : ∀ t ≥ t₁, D ≤ ∫ z in ((tauMin τ)^[2] t)..t, |c z|) :
    ∃ M > 0, ∃ γ > 0, ∀ t ≥ t₁, |x t| ≤ M * Real.exp (-γ * (t - t₁)) :=
  let q : ℝ := (max ℓ 1 + 2) / 2
  have hm_lt : max ℓ 1 < 2 := max_lt hℓ_lt (by norm_num)
  have hq : max ℓ 1 < q ∧ q < 2 := ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  exp_decay_of_isRapidlyOscillating_exists hc_loc hτ hρ ht₀ hx hx_rap ht₀t₁
    (lt_of_lt_of_le (by linarith [hx_rap.nonneg, (le_max_left ℓ 1).trans_lt hq.1])
      (le_max_right _ _))
    (max_lt (by linarith [hq.2]) (by linarith [(le_max_left ℓ 1).trans_lt hq.1]))
    (fun _ ht₀t₂ hx_thr _ ht hτ_two hxt u hu ↦ rapid_oscillation_contraction hc_loc hτ hρ ht₀ hx
      hx_rap.nonneg hx_thr ht₀t₂ (Or.inr hq) ht hτ_two hxt u hu) hC_pos hD_pos hC hD

/-- **Quantitative exponential decay in regime (b) (`s ∈ [1, 2]`, `ℓ < Λ(s)`, explicit constants)**.
-/
theorem exp_decay_of_isRapidlyOscillating_lt_stabilityLambda_explicit
    {c τ : ℝ → ℝ} {a t_ρ ρ t₀ t₁ s ℓ C D : ℝ} {x : ℝ → ℝ}
    (hs : s ∈ Icc 1 2) (hℓ : ℓ < stabilityLambda s)
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀) (hx : IsLinearDelaySolOn c τ t₀ x)
    (hbound : ∀ u ≥ ρ, ∫ ζ in τ u..u, |c ζ| ≤ s)
    (hx_thr : HasOscillationSpeedThreshold c t₁ ℓ x) (ht₀t₁ : t₀ ≤ t₁) (hC_pos : 0 < C)
    (hD_pos : 0 < D) (hC : ∀ t ≥ t₁, t - (tauMin τ)^[2] t ≤ C)
    (hD : ∀ t ≥ t₁, D ≤ ∫ z in ((tauMin τ)^[2] t)..t, |c z|) :
    0 < (lambdaContractionFactor s ℓ)⁻¹ ∧ 0 < -Real.log (lambdaContractionFactor s ℓ) /
        (C * ((Nat.floor (ℓ / D) + 1 : ℕ) : ℝ) + C + 1) ∧
      0 < C * ((Nat.floor (ℓ / D) + 1 : ℕ) : ℝ) + C + 1 ∧
      ∀ t ≥ t₁, |x t| ≤ (lambdaContractionFactor s ℓ)⁻¹ * sSup ((fun u ↦ |x u|) ''
            Icc t₁ (t₁ + (C * ((Nat.floor (ℓ / D) + 1 : ℕ) : ℝ) + C + 1))) *
          Real.exp (-(-Real.log (lambdaContractionFactor s ℓ) /
              (C * ((Nat.floor (ℓ / D) + 1 : ℕ) : ℝ) + C + 1)) * (t - t₁)) :=
  exp_decay_of_zero_contraction hc_loc hτ hρ ht₀ hx hx_thr ht₀t₁
    (lambdaContractionFactor_pos hs hℓ.le) (lambdaContractionFactor_lt_one hs hℓ)
    (fun _ ht hτ_two hxt u hu ↦ lambda_contraction_of_le hs hℓ.le hc_loc hτ hρ ht₀ hx hbound
      hx_thr ht₀t₁ ht hτ_two hxt u hu) hC_pos hD_pos hC hD

/-- **Exponential decay in regime (b) (`s ∈ [1, 2]`, `ℓ < Λ(s)`, existential form)**. -/
theorem exp_decay_of_isRapidlyOscillating_lt_stabilityLambda
    {c τ : ℝ → ℝ} {a t_ρ ρ t₀ t₁ s ℓ C D : ℝ} {x : ℝ → ℝ}
    (hs : s ∈ Icc 1 2) (hℓ : ℓ < stabilityLambda s)
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀) (hx : IsLinearDelaySolOn c τ t₀ x)
    (hbound : ∀ u ≥ ρ, ∫ ζ in τ u..u, |c ζ| ≤ s)
    (hx_rap : IsRapidlyOscillating c t₀ ℓ x) (ht₀t₁ : t₀ ≤ t₁) (hC_pos : 0 < C)
    (hD_pos : 0 < D) (hC : ∀ t ≥ t₁, t - (tauMin τ)^[2] t ≤ C)
    (hD : ∀ t ≥ t₁, D ≤ ∫ z in ((tauMin τ)^[2] t)..t, |c z|) :
    ∃ M > 0, ∃ γ > 0, ∀ t ≥ t₁, |x t| ≤ M * Real.exp (-γ * (t - t₁)) :=
  exp_decay_of_isRapidlyOscillating_exists hc_loc hτ hρ ht₀ hx hx_rap ht₀t₁
    (lambdaContractionFactor_pos hs hℓ.le) (lambdaContractionFactor_lt_one hs hℓ)
    (fun _ ht₀t₂ hx_thr _ ht hτ_two hxt u hu ↦ lambda_contraction_of_le hs hℓ.le hc_loc hτ hρ ht₀
      hx hbound hx_thr ht₀t₂ ht hτ_two hxt u hu) hC_pos hD_pos hC hD

/-- **Exponential decay in regime (b) (`s ∈ [1, 2]`, `ℓ < Λ(s)`, guarded `sSup` form)**. -/
theorem exp_decay_of_isRapidlyOscillating_sSup_lt_stabilityLambda
    {c τ : ℝ → ℝ} {a t_ρ ρ t₀ t₁ s ℓ C D : ℝ} {x : ℝ → ℝ}
    (hs : s ∈ Icc 1 2) (hℓ : ℓ < stabilityLambda s)
    (hc_loc : LocallyIntegrableOn c (Ici a) volume) (hτ : IsAdmissibleDelay τ a)
    (hρ : HasDelayThreshold τ a t_ρ ρ) (ht₀ : ρ ≤ t₀) (hx : IsLinearDelaySolOn c τ t₀ x)
    (hbdd : BddAbove ((fun u ↦ ∫ ζ in τ u..u, |c ζ|) '' Ici ρ))
    (hsSup : sSup ((fun u ↦ ∫ ζ in τ u..u, |c ζ|) '' Ici ρ) ≤ s)
    (hx_rap : IsRapidlyOscillating c t₀ ℓ x) (ht₀t₁ : t₀ ≤ t₁) (hC_pos : 0 < C)
    (hD_pos : 0 < D) (hC : ∀ t ≥ t₁, t - (tauMin τ)^[2] t ≤ C)
    (hD : ∀ t ≥ t₁, D ≤ ∫ z in ((tauMin τ)^[2] t)..t, |c z|) :
    ∃ M > 0, ∃ γ > 0, ∀ t ≥ t₁, |x t| ≤ M * Real.exp (-γ * (t - t₁)) :=
  exp_decay_of_isRapidlyOscillating_lt_stabilityLambda hs hℓ hc_loc hτ hρ ht₀ hx
    (fun _ hu ↦ (le_csSup hbdd ⟨_, hu, rfl⟩).trans hsSup) hx_rap ht₀t₁ hC_pos hD_pos hC hD

end ExponentialDecay

/-! ### 5. Active Contraction, Exponential Decay, and Boundary Sharpness Witnesses -/

section Witnesses

private lemma integral_abs_eq_sub_of_abs_eq_one {c : ℝ → ℝ} (habs : ∀ t : ℝ, |c t| = 1)
    (A B : ℝ) : ∫ v in A..B, |c v| = B - A := by
  rw [intervalIntegral.integral_congr fun v _ ↦ habs v, intervalIntegral.integral_const,
    smul_eq_mul, mul_one]

/-- Exact evaluation `lambdaStrictThreshold 2 1 = 3 / 2`. -/
theorem lambdaStrictThreshold_two_one : lambdaStrictThreshold 2 1 = 3 / 2 := by
  rw [lambdaStrictThreshold_def, stabilityLambda_two]; norm_num

/-- Exact fixed-point contraction parameter `lambdaContractionParam 2 (3 / 2) = 3 / 4`. -/
theorem lambdaContractionParam_two_three_halves : lambdaContractionParam 2 (3 / 2) = 3 / 4 := by
  refine lambdaContractionParam_eq (s := 2) (l' := 3 / 2) (α := 3 / 4) (by norm_num) ?_ ?_ ?_ <;>
    first | rw [stabilityLambda_two]; norm_num | rw [stabilityPsi_two]; norm_num

/-- Active contraction factor witness `lambdaContractionFactor 2 1 = 3 / 4`. -/
theorem lambdaContractionFactor_two_one : lambdaContractionFactor 2 1 = 3 / 4 := by
  have hne : (1 : ℝ) ≠ stabilityLambda 2 := by rw [stabilityLambda_two]; norm_num
  rw [lambdaContractionFactor_def]; split_ifs with h1
  · exact absurd h1 hne
  · rw [lambdaStrictThreshold_two_one, lambdaContractionParam_two_three_halves]

/-- Exact tail infimum `tauMin rapidSawtoothDecayDelay t = ⌊t⌋ - 1 / 2`. -/
theorem tauMin_rapidSawtoothDecayDelay (t : ℝ) :
    tauMin rapidSawtoothDecayDelay t = (⌊t⌋ : ℝ) - 1 / 2 :=
  le_antisymm (tauMin_le_apply ⟨(⌊t⌋ : ℝ) - 1 / 2, fun _ ⟨v, hv, hEq⟩ ↦ hEq ▸ by
    rw [rapidSawtoothDecayDelay_apply]
    linarith [(Int.cast_le.mpr (Int.floor_mono hv) : (⌊t⌋ : ℝ) ≤ (⌊v⌋ : ℝ))]⟩ le_rfl)
    (le_tauMin fun v hv ↦ by
      rw [rapidSawtoothDecayDelay_apply]
      linarith [(Int.cast_le.mpr (Int.floor_mono hv) : (⌊t⌋ : ℝ) ≤ (⌊v⌋ : ℝ))])

/-- Exact two-step iterate `(tauMin rapidSawtoothDecayDelay)^[2] t = ⌊t⌋ - 3 / 2`. -/
theorem tauMin_iterate_two_rapidSawtoothDecayDelay (t : ℝ) :
    (tauMin rapidSawtoothDecayDelay)^[2] t = (⌊t⌋ : ℝ) - 3 / 2 := by
  rw [Function.iterate_succ_apply', Function.iterate_one, tauMin_rapidSawtoothDecayDelay,
    tauMin_rapidSawtoothDecayDelay]
  have hfl : ⌊(⌊t⌋ : ℝ) - 1 / 2⌋ = ⌊t⌋ - 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [hfl]; push_cast; ring

/-- Active delay threshold witness `HasDelayThreshold rapidSawtoothDecayDelay (-2) (-1) 1`. -/
theorem hasDelayThreshold_rapidSawtoothDecayDelay :
    HasDelayThreshold rapidSawtoothDecayDelay (-2) (-1) 1 := by
  have hbdd : BddBelow (rapidSawtoothDecayDelay '' Ici (-1)) :=
    ⟨-3 / 2, fun _ ⟨v, hv, hEq⟩ ↦ hEq ▸ by
      rw [rapidSawtoothDecayDelay_apply]
      have hflr : (-1 : ℝ) ≤ (⌊v⌋ : ℝ) := by exact_mod_cast Int.le_floor.mpr (by exact_mod_cast hv)
      linarith⟩
  have hset : {t : ℝ | (-2 : ℝ) < t ∧ BddBelow (rapidSawtoothDecayDelay '' Ici t) ∧
      (-1 : ℝ) < tauMin rapidSawtoothDecayDelay t} = Ici 0 := by
    ext t; simp only [mem_ofPred_eq, tauMin_rapidSawtoothDecayDelay, mem_Ici]
    refine ⟨fun ⟨_, _, hlt⟩ ↦ ?_, fun ht0 ↦ ⟨by linarith, ⟨-1 / 2, fun _ ⟨v, hv, hEq⟩ ↦ hEq ▸ by
      rw [rapidSawtoothDecayDelay_apply]
      have hflr : (0 : ℝ) ≤ (⌊v⌋ : ℝ) := by
        exact_mod_cast Int.le_floor.mpr (by exact_mod_cast (ht0.trans hv))
      linarith⟩, by
      have hflr : (0 : ℝ) ≤ (⌊t⌋ : ℝ) := by exact_mod_cast Int.le_floor.mpr (by exact_mod_cast ht0)
      linarith⟩⟩
    have hzero : (0 : ℤ) ≤ ⌊t⌋ := by
      by_contra hnot; have hler : (⌊t⌋ : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast (by omega : ⌊t⌋ ≤ -1)
      linarith
    exact (by exact_mod_cast hzero : (0 : ℝ) ≤ (⌊t⌋ : ℝ)).trans (Int.floor_le t)
  refine hasDelayThreshold_of_isAdmissibleDelay (isAdmissibleDelay_rapidSawtoothDecayDelay (-2))
    (by norm_num) hbdd (by rw [tauMin_rapidSawtoothDecayDelay]; norm_num) ?_
  rw [hset, csInf_Ici]; norm_num

/-- Oscillation-speed threshold `(t₁, 1)` for `ODE.rapidSawtoothDecaySol`. -/
theorem hasOscillationSpeedThreshold_rapidSawtoothDecaySol (t₁ : ℝ) :
    HasOscillationSpeedThreshold rapidSawtoothDecayCoeff t₁ 1 rapidSawtoothDecaySol := by
  obtain ⟨_, _, hthr⟩ := (isRapidlyOscillating_iff_exists_threshold rapidSawtoothDecayCoeff t₁ 1
    rapidSawtoothDecaySol).mp (isRapidlyOscillating_rapidSawtoothDecaySol t₁)
  refine ⟨zero_le_one, hthr.isOscillatory, fun A B _ _ hnozero ↦ ?_⟩
  rw [integral_abs_eq_sub_of_abs_eq_one abs_rapidSawtoothDecayCoeff]
  by_contra hlt; have hlt' := not_le.mp hlt; let n : ℤ := ⌊A⌋ + 1
  exact hnozero n ⟨by push_cast [n]; exact Int.lt_floor_add_one A,
    by push_cast [n]; linarith [Int.floor_le A]⟩
    (by rw [rapidSawtoothDecaySol_apply, Int.floor_intCast, sub_self]; simp)

/-- Active explicit exponential decay witness using `ODE.rapidSawtoothDecaySol`:
`|rapidSawtoothDecaySol t| ≤ (1 / 3) * exp (-(log (4 / 3) / 6) * (t - 1))` for all `t ≥ 1`. -/
theorem exp_decay_rapidSawtoothDecaySol : ∀ t ≥ (1 : ℝ),
    |rapidSawtoothDecaySol t| ≤ (1 / 3 : ℝ) * Real.exp (-(Real.log (4 / 3) / 6) * (t - 1)) := by
  obtain ⟨_, _, _, hdecay⟩ := exp_decay_of_isRapidlyOscillating_lt_two_explicit
    (ℓ := 1) (q := 3 / 2) (C := 5 / 2) (D := 3 / 2) (by norm_num)
    (locallyIntegrableOn_rapidSawtoothDecayCoeff (-2))
    (isAdmissibleDelay_rapidSawtoothDecayDelay (-2)) hasDelayThreshold_rapidSawtoothDecayDelay
    le_rfl (isLinearDelaySolOn_rapidSawtoothDecaySol 1)
    (hasOscillationSpeedThreshold_rapidSawtoothDecaySol 1) le_rfl (by norm_num) (by norm_num)
    (fun t _ ↦ by
      rw [tauMin_iterate_two_rapidSawtoothDecayDelay]; linarith [Int.lt_floor_add_one t])
    (fun t _ ↦ by
      rw [integral_abs_eq_sub_of_abs_eq_one abs_rapidSawtoothDecayCoeff,
        tauMin_iterate_two_rapidSawtoothDecayDelay]; linarith [Int.floor_le t])
  have hδ_eq : (5 / 2 : ℝ) * ((Nat.floor ((1 : ℝ) / (3 / 2)) + 1 : ℕ) : ℝ) + 5 / 2 + 1 = 6 := by
    rw [show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num,
      Nat.floor_eq_zero.mpr (by norm_num : (2 / 3 : ℝ) < 1)]; norm_num
  have hS_le : sSup ((fun u ↦ |rapidSawtoothDecaySol u|) '' Icc 1 (1 + 6)) ≤ 1 / 4 := by
    refine csSup_le ⟨|rapidSawtoothDecaySol 1|, 1, ⟨le_rfl, by norm_num⟩, rfl⟩ fun _ ⟨u, hu, hEq⟩ ↦
      hEq ▸ ?_
    dsimp only; rw [rapidSawtoothDecaySol_apply, abs_mul, abs_of_pos (zpow_pos (by norm_num) _)]
    have hfl : (1 : ℤ) ≤ ⌊u⌋ := Int.le_floor.mpr (by exact_mod_cast hu.1)
    have hzpow : (2 : ℝ) ^ (-⌊u⌋) ≤ 1 / 2 := by
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg hfl)
    have hmin_nonneg : 0 ≤ min (u - (⌊u⌋ : ℝ)) (1 - (u - (⌊u⌋ : ℝ))) :=
      le_min (sub_nonneg.mpr (Int.floor_le u)) (by linarith [Int.lt_floor_add_one u])
    have hmin_le : min (u - (⌊u⌋ : ℝ)) (1 - (u - (⌊u⌋ : ℝ))) ≤ 1 / 2 := by
      rcases le_total (u - (⌊u⌋ : ℝ)) (1 / 2) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    rw [abs_of_nonneg hmin_nonneg]
    exact (mul_le_mul hzpow hmin_le hmin_nonneg (by norm_num)).trans (by norm_num)
  intro t ht; have ht_dec := hdecay t ht
  rw [show max ((3 / 2 : ℝ) - 1) (1 - (3 / 2 - 1) / 2) = 3 / 4 by norm_num, hδ_eq,
    show ((3 / 4 : ℝ))⁻¹ = 4 / 3 by norm_num, show -Real.log (3 / 4) / 6 = Real.log (4 / 3) / 6
      from by rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv]; ring] at ht_dec
  exact ht_dec.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

private lemma monotone_rapidSawtoothPeriodicDelay : Monotone rapidSawtoothPeriodicDelay := by
  intro u v huv; let k : ℤ := ⌊u / 2⌋; let m : ℤ := ⌊v / 2⌋
  have hkm : k ≤ m := Int.floor_mono (by linarith)
  rw [rapidSawtoothPeriodicDelay_apply, rapidSawtoothPeriodicDelay_apply]
  change (if u - 2 * (k : ℝ) < 1 then 2 * (k : ℝ) - 1 else 2 * (k : ℝ) + 1) ≤
    if v - 2 * (m : ℝ) < 1 then 2 * (m : ℝ) - 1 else 2 * (m : ℝ) + 1
  rcases hkm.eq_or_lt with hEq | hlt
  · rw [← hEq]; split_ifs <;> linarith
  have hkm1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
  split_ifs <;> linarith

/-- Exact tail infimum `tauMin rapidSawtoothPeriodicDelay t = rapidSawtoothPeriodicDelay t`. -/
theorem tauMin_rapidSawtoothPeriodicDelay (t : ℝ) :
    tauMin rapidSawtoothPeriodicDelay t = rapidSawtoothPeriodicDelay t :=
  le_antisymm (tauMin_le_apply ⟨rapidSawtoothPeriodicDelay t, fun _ ⟨_, hv, hEq⟩ ↦
    hEq ▸ monotone_rapidSawtoothPeriodicDelay hv⟩ le_rfl)
    (le_tauMin fun _ hv ↦ monotone_rapidSawtoothPeriodicDelay hv)

/-- Delay threshold witness `HasDelayThreshold rapidSawtoothPeriodicDelay 0 1 4`. -/
theorem hasDelayThreshold_rapidSawtoothPeriodicDelay :
    HasDelayThreshold rapidSawtoothPeriodicDelay 0 1 4 := by
  have htau1 : tauMin rapidSawtoothPeriodicDelay 1 = 1 := by
    have hfl : ⌊(1 : ℝ) / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [tauMin_rapidSawtoothPeriodicDelay, rapidSawtoothPeriodicDelay_apply, hfl]; norm_num
  have hset : {t : ℝ | 0 < t ∧ 1 < tauMin rapidSawtoothPeriodicDelay t} = Ici 3 := by
    ext t; simp only [mem_ofPred_eq, tauMin_rapidSawtoothPeriodicDelay,
      rapidSawtoothPeriodicDelay_apply, mem_Ici]
    refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun ht3 ↦ ⟨by linarith, ?_⟩⟩
    · by_contra hnot; have ht3 := not_le.mp hnot
      have hfl : ⌊t / 2⌋ ≤ 1 := Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; linarith))
      have hflr : (⌊t / 2⌋ : ℝ) ≤ 1 := by exact_mod_cast hfl
      split_ifs at hlt with h
      · linarith
      · rcases hfl.eq_or_lt with h1 | hlt1
        · rw [h1] at h; push_cast at h; linarith
        · linarith [(by exact_mod_cast (by omega : ⌊t / 2⌋ ≤ 0) : (⌊t / 2⌋ : ℝ) ≤ 0)]
    · have hfl : (1 : ℤ) ≤ ⌊t / 2⌋ := Int.le_floor.mpr (by push_cast; linarith)
      have hflr : (1 : ℝ) ≤ (⌊t / 2⌋ : ℝ) := by exact_mod_cast hfl
      split_ifs with h
      · have hle1 : ⌊t / 2⌋ ≠ 1 := fun hEq ↦ by rw [hEq] at h; push_cast at h; linarith
        linarith [(by exact_mod_cast (by omega : 2 ≤ ⌊t / 2⌋) : (2 : ℝ) ≤ (⌊t / 2⌋ : ℝ))]
      · linarith
  refine hasDelayThreshold_zero_of_isAdmissibleDelay
    (isAdmissibleDelay_rapidSawtoothPeriodicDelay 0) (by norm_num) (by rw [htau1]; norm_num) ?_
  rw [hset, csInf_Ici]; norm_num

/-- Exact delay integral supremum `s = 2 = Λ(2)` for `ODE.rapidSawtoothPeriodicCoeff` and
`ODE.rapidSawtoothPeriodicDelay`. -/
theorem sSup_integral_rapidSawtoothPeriodicCoeff (ρ : ℝ) :
    BddAbove ((fun u ↦ ∫ ζ in rapidSawtoothPeriodicDelay u..u,
        |rapidSawtoothPeriodicCoeff ζ|) '' Ici ρ) ∧
      sSup ((fun u ↦ ∫ ζ in rapidSawtoothPeriodicDelay u..u,
        |rapidSawtoothPeriodicCoeff ζ|) '' Ici ρ) = 2 := by
  have heval : ∀ u : ℝ, ∫ ζ in rapidSawtoothPeriodicDelay u..u, |rapidSawtoothPeriodicCoeff ζ| =
      u - rapidSawtoothPeriodicDelay u := fun u ↦
    integral_abs_eq_sub_of_abs_eq_one abs_rapidSawtoothPeriodicCoeff _ _
  have hle2 : ∀ u : ℝ, u - rapidSawtoothPeriodicDelay u ≤ 2 := fun u ↦ by
    rw [rapidSawtoothPeriodicDelay_apply]
    have h1 := Int.floor_le (u / 2); have h2 := Int.lt_floor_add_one (u / 2); split_ifs <;> linarith
  have hbdd : BddAbove ((fun u ↦ ∫ ζ in rapidSawtoothPeriodicDelay u..u,
      |rapidSawtoothPeriodicCoeff ζ|) '' Ici ρ) :=
    ⟨2, by rintro _ ⟨u, _, rfl⟩; dsimp only; rw [heval u]; exact hle2 u⟩
  refine ⟨hbdd, le_antisymm (csSup_le ⟨_, ⟨ρ, le_rfl, rfl⟩⟩ (by
    rintro _ ⟨u, _, rfl⟩; dsimp only; rw [heval u]; exact hle2 u)) ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε); obtain ⟨k, hk⟩ := exists_int_gt (max ρ 0 / 2)
  let u : ℝ := 2 * (k : ℝ) + 1 - 1 / ((n : ℝ) + 2)
  have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
  have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hk_ge : ρ ≤ 2 * (k : ℝ) := by linarith [le_max_left ρ 0]
  have hu_ge : ρ ≤ u := by dsimp [u]; linarith
  have hfl : ⌊u / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hlt : u - 2 * (k : ℝ) < 1 := by dsimp [u]; linarith
  have hu_val : u - rapidSawtoothPeriodicDelay u = 2 - 1 / ((n : ℝ) + 2) := by
    rw [rapidSawtoothPeriodicDelay_apply, hfl]; split_ifs; dsimp [u]; ring
  have hle_sup : u - rapidSawtoothPeriodicDelay u ≤ sSup ((fun v ↦
      ∫ ζ in rapidSawtoothPeriodicDelay v..v, |rapidSawtoothPeriodicCoeff ζ|) '' Ici ρ) := by
    rw [← heval u]; exact le_csSup hbdd ⟨u, hu_ge, rfl⟩
  have hinv_lt : (1 : ℝ) / ((n : ℝ) + 2) < ε :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr (by linarith [(div_lt_iff₀ hε).mp hn])
  linarith

/-- Boundary boundedness witness for `ODE.rapidSawtoothPeriodicSol` at `s = 2, ℓ = 2 = Λ(2)`. -/
theorem bounded_rapidSawtoothPeriodicSol :
    ∃ C : ℝ, ∀ u ≥ tauMin rapidSawtoothPeriodicDelay 4, |rapidSawtoothPeriodicSol u| ≤ C :=
  let hsSup := sSup_integral_rapidSawtoothPeriodicCoeff 4
  bounded_of_isRapidlyOscillating_of_sSup_le (s := 2) (ℓ := 2) (by norm_num)
    (by rw [stabilityLambda_two]) (locallyIntegrableOn_rapidSawtoothPeriodicCoeff 0)
    (isAdmissibleDelay_rapidSawtoothPeriodicDelay 0) hasDelayThreshold_rapidSawtoothPeriodicDelay
    le_rfl (isLinearDelaySolOn_rapidSawtoothPeriodicSol 4) hsSup.1 hsSup.2.le
    (isRapidlyOscillating_rapidSawtoothPeriodicSol 4)

/-- Boundary sharpness witness: at `s = 2 = Λ(2)`, `ODE.rapidSawtoothPeriodicSol` satisfies the
$(\Lambda(s), s)$-hypotheses, is bounded, and yet does not converge to `0`. -/
theorem sharpness_boundary_rapidSawtoothPeriodicSol :
    sSup ((fun u ↦ ∫ ζ in rapidSawtoothPeriodicDelay u..u,
        |rapidSawtoothPeriodicCoeff ζ|) '' Ici (4 : ℝ)) = stabilityLambda 2 ∧
      IsRapidlyOscillating rapidSawtoothPeriodicCoeff 4 (stabilityLambda 2)
        rapidSawtoothPeriodicSol ∧
      (∃ C : ℝ, ∀ u ≥ tauMin rapidSawtoothPeriodicDelay 4, |rapidSawtoothPeriodicSol u| ≤ C) ∧
      ¬ Tendsto rapidSawtoothPeriodicSol atTop (𝓝 0) := by
  rw [stabilityLambda_two]; exact ⟨(sSup_integral_rapidSawtoothPeriodicCoeff 4).2,
    isRapidlyOscillating_rapidSawtoothPeriodicSol 4, bounded_rapidSawtoothPeriodicSol,
    not_tendsto_rapidSawtoothPeriodicSol_atTop⟩
end Witnesses
end ODE
