module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.ChartAdaptedNorms
import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowShadowingStep

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bi-Infinite Hyperbolic Flow Shadowing

This module establishes the general bi-infinite hyperbolic flow shadowing theorem
(`exists_flowShadowing_params`) on a hyperbolic basic set `Λ` for an arbitrary bounded step-time
window `[t₀, t₁]` (`0 < t₀ ≤ t₁`).

Given a finite `FlowAtlas gRiem Λ`, `FlowShadowingParams h 𝒜 t₀ t₁` packages:
- adapted-norm equivalence and chart-splitting bounds (`norm_bounds`),
- uniform flow-box diffeomorphism controls (`flowBox_params`),
- forward/backward Poincaré transition properties (`step_props`) with uniform contraction factor
  `θ < 1`,
- unique bi-infinite shadowing (`shadowing`) with orbits remaining inside `Λ` via local maximality
  (`shadow_mem_Lambda`), and
- two-sided exponential separation (`two_sided_exp_sep`) and forward/backward plaque contraction
  (`forward_exp_decay`, `backward_exp_decay`).
-/

open Bundle Filter Manifold Metric Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

section FlowShadowing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

/-- Parameter package for bi-infinite hyperbolic flow shadowing on a bounded step-time window
`[t₀, t₁]`. -/
public structure FlowShadowingParams
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) (t₀ t₁ : ℝ) where
  /-- Adapted-metric decay rate `μ > 0`. -/
  μ : ℝ
  /-- Adapted-metric integration window `T > 0`. -/
  T : ℝ
  /-- Lower Euclidean-to-adapted comparison constant on `ker(chartTimeForm)`. -/
  cE : ℝ
  /-- Upper Euclidean-to-adapted comparison constant on `E`. -/
  CE : ℝ
  /-- Uniform chart-splitting operator norm bound `BCh`. -/
  BCh : ℝ
  /-- Uniform flow-box radius `rBox`. -/
  rBox : ℝ
  /-- Flow-box derivative tolerance `ηBox ∈ (0, 1/4]`. -/
  ηBox : ℝ
  /-- Uniform contraction factor `θ ∈ (0, 1)`. -/
  θ : ℝ
  /-- Transverse adapted-norm shadowing radius `ρH > 0`. -/
  ρH : ℝ
  /-- Pseudo-orbit jump tolerance `δSh > 0`. -/
  δSh : ℝ
  /-- Time-shift Lipschitz constant `Cs > 0`. -/
  Cs : ℝ
  μ_pos : 0 < μ
  T_pos : 0 < T
  cE_pos : 0 < cE
  cE_le_CE : cE ≤ CE
  BCh_pos : 0 < BCh
  rBox_pos : 0 < rBox
  rBox_le_rCh : rBox ≤ 𝒜.rCh
  ηBox_pos : 0 < ηBox
  ηBox_le : ηBox ≤ 1 / 4
  θ_pos : 0 < θ
  θ_lt_one : θ < 1
  ρH_pos : 0 < ρH
  δSh_pos : 0 < δSh
  δSh_lt_δAt : δSh < 𝒜.δAt
  Cs_pos : 0 < Cs
  ρE_le_rBox : ρH / cE ≤ rBox / 4
  norm_bounds : ∀ (a : Fin 𝒜.L) (x : M), x ∈ Λ → x ∈ 𝒜.outerSet a →
    (∀ w : E, chartTimeForm h 𝒜 a x w = 0 → cE * ‖w‖ ≤ chartAdapH h 𝒜 μ T a x w) ∧
    (∀ w : E, chartAdapH h 𝒜 μ T a x w ≤ CE * ‖w‖) ∧
    ‖chartProjS h 𝒜 a x‖ ≤ BCh ∧ ‖chartProjU h 𝒜 a x‖ ≤ BCh ∧
    ‖chartProjH h 𝒜 a x‖ ≤ BCh ∧ ‖chartTimeForm h 𝒜 a x‖ ≤ BCh ∧
    ‖chartX 𝒜 X a x‖ ≤ BCh
  flowBox_params : ∀ (a : Fin 𝒜.L) (x : M), x ∈ Λ → x ∈ 𝒜.midSet a →
    ∀ w ∈ Metric.closedBall (0 : E) rBox,
      flowBox h 𝒜 a x w ∈ (𝒜.chart a).source ∧
      DifferentiableAt ℝ (flowBoxChart h 𝒜 a x) w ∧
      ‖fderiv ℝ (flowBoxChart h 𝒜 a x) w - ContinuousLinearMap.id ℝ E‖ ≤ ηBox
  step_props : ∀ (a b : Fin 𝒜.L) (x z : M) (t : ℝ),
    x ∈ Λ → Metric.ball x 𝒜.δAt ⊆ 𝒜.innerSet a →
    z ∈ Λ → Metric.ball z 𝒜.δAt ⊆ 𝒜.innerSet b →
    t ∈ Set.Icc t₀ t₁ → dist (φ t x) z ≤ δSh →
    (∀ v : E, chartTimeForm h 𝒜 a x v = 0 → chartAdapH h 𝒜 μ T a x v ≤ ρH →
      flowBox h 𝒜 b z (transStep h 𝒜 rBox a b x z t v) =
        φ (t - transTimeShift h 𝒜 rBox a b x z t v) (flowBox h 𝒜 a x v) ∧
      transStep h 𝒜 rBox b a z x (-t) (transStep h 𝒜 rBox a b x z t v) = v ∧
      |transTimeShift h 𝒜 rBox a b x z t v| ≤ Cs * (‖v‖ + dist (φ t x) z) ∧
      |transTimeShift h 𝒜 rBox a b x z t v| ≤ t₀ / 2) ∧
    (∀ u : E, chartTimeForm h 𝒜 b z u = 0 → chartAdapH h 𝒜 μ T b z u ≤ ρH →
      transStep h 𝒜 rBox a b x z t (transStep h 𝒜 rBox b a z x (-t) u) = u) ∧
    (∀ v₁ v₂ : E, chartTimeForm h 𝒜 a x v₁ = 0 → chartAdapH h 𝒜 μ T a x v₁ ≤ ρH →
      chartTimeForm h 𝒜 a x v₂ = 0 → chartAdapH h 𝒜 μ T a x v₂ ≤ ρH →
      chartAdapS h 𝒜 μ T b z
        (transStep h 𝒜 rBox a b x z t v₁ - transStep h 𝒜 rBox a b x z t v₂) ≤
        θ * chartAdapH h 𝒜 μ T a x (v₁ - v₂)) ∧
    (∀ u₁ u₂ : E, chartTimeForm h 𝒜 b z u₁ = 0 → chartAdapH h 𝒜 μ T b z u₁ ≤ ρH →
      chartTimeForm h 𝒜 b z u₂ = 0 → chartAdapH h 𝒜 μ T b z u₂ ≤ ρH →
      chartAdapU h 𝒜 μ T a x
        (transStep h 𝒜 rBox b a z x (-t) u₁ - transStep h 𝒜 rBox b a z x (-t) u₂) ≤
        θ * chartAdapH h 𝒜 μ T b z (u₁ - u₂))
  shadowing : ∀ (x : ℤ → M) (a : ℤ → Fin 𝒜.L) (t : ℤ → ℝ),
    (∀ n, x n ∈ Λ) →
    (∀ n, Metric.ball (x n) 𝒜.δAt ⊆ 𝒜.innerSet (a n)) →
    (∀ n, t n ∈ Set.Icc t₀ t₁) →
    (∀ n, dist (φ (t n) (x n)) (x (n + 1)) ≤ δSh) →
    ∃! v : ℤ → E,
      (∀ n, chartTimeForm h 𝒜 (a n) (x n) (v n) = 0 ∧
        chartAdapH h 𝒜 μ T (a n) (x n) (v n) ≤ ρH) ∧
      (∀ n, transStep h 𝒜 rBox (a n) (a (n + 1)) (x n) (x (n + 1)) (t n) (v n) = v (n + 1))
  shadow_mem_Lambda : ∀ (x : ℤ → M) (a : ℤ → Fin 𝒜.L) (t : ℤ → ℝ) (v : ℤ → E),
    (∀ n, x n ∈ Λ) →
    (∀ n, Metric.ball (x n) 𝒜.δAt ⊆ 𝒜.innerSet (a n)) →
    (∀ n, t n ∈ Set.Icc t₀ t₁) →
    (∀ n, dist (φ (t n) (x n)) (x (n + 1)) ≤ δSh) →
    (∀ n, chartTimeForm h 𝒜 (a n) (x n) (v n) = 0 ∧
      chartAdapH h 𝒜 μ T (a n) (x n) (v n) ≤ ρH) →
    (∀ n, transStep h 𝒜 rBox (a n) (a (n + 1)) (x n) (x (n + 1)) (t n) (v n) = v (n + 1)) →
    ∀ n, flowBox h 𝒜 (a n) (x n) (v n) ∈ Λ

/-- Two-sided exponential separation along any finite matched segment of a `δSh`-pseudo-orbit. -/
public theorem FlowShadowingParams.two_sided_exp_sep
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (P : FlowShadowingParams h 𝒜 t₀ t₁)
    {N : ℕ} {x : ℤ → M} {a : ℤ → Fin 𝒜.L} {t : ℤ → ℝ} {v w : ℤ → E}
    (hx : ∀ k, |k| ≤ (N : ℤ) → x k ∈ Λ)
    (ha : ∀ k, |k| ≤ (N : ℤ) → Metric.ball (x k) 𝒜.δAt ⊆ 𝒜.innerSet (a k))
    (ht : ∀ k, -(N : ℤ) ≤ k → k < (N : ℤ) → t k ∈ Set.Icc t₀ t₁)
    (hjump : ∀ k, -(N : ℤ) ≤ k → k < (N : ℤ) → dist (φ (t k) (x k)) (x (k + 1)) ≤ P.δSh)
    (hv : ∀ k, |k| ≤ (N : ℤ) → chartTimeForm h 𝒜 (a k) (x k) (v k) = 0 ∧
      chartAdapH h 𝒜 P.μ P.T (a k) (x k) (v k) ≤ P.ρH)
    (hw : ∀ k, |k| ≤ (N : ℤ) → chartTimeForm h 𝒜 (a k) (x k) (w k) = 0 ∧
      chartAdapH h 𝒜 P.μ P.T (a k) (x k) (w k) ≤ P.ρH)
    (hv_step : ∀ k, -(N : ℤ) ≤ k → k < (N : ℤ) →
      transStep h 𝒜 P.rBox (a k) (a (k + 1)) (x k) (x (k + 1)) (t k) (v k) = v (k + 1))
    (hw_step : ∀ k, -(N : ℤ) ≤ k → k < (N : ℤ) →
      transStep h 𝒜 P.rBox (a k) (a (k + 1)) (x k) (x (k + 1)) (t k) (w k) = w (k + 1)) :
    chartAdapH h 𝒜 P.μ P.T (a 0) (x 0) (v 0 - w 0) ≤ P.θ ^ N * (2 * P.ρH) := by
  let s : ℤ → ℝ := fun k ↦ chartAdapS h 𝒜 P.μ P.T (a k) (x k) (v k - w k)
  let u : ℤ → ℝ := fun k ↦ chartAdapU h 𝒜 P.μ P.T (a k) (x k) (v k - w k)
  refine Dynamics.two_sided_exp_sep P.θ_pos.le (s := s) (u := u) (M := 2 * P.ρH) ?_ ?_
  · intro k hklo hkhi
    have hk : |k| ≤ (N : ℤ) := abs_le.mpr ⟨hklo, hkhi.le⟩
    have hk1 : |k + 1| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hsp := P.step_props (a k) (a (k + 1)) (x k) (x (k + 1)) (t k)
      (hx k hk) (ha k hk) (hx (k + 1) hk1) (ha (k + 1) hk1) (ht k hklo hkhi) (hjump k hklo hkhi)
    refine ⟨?_, ?_⟩
    · dsimp only [s, u]
      rw [← hv_step k hklo hkhi, ← hw_step k hklo hkhi]
      exact hsp.2.2.1 (v k) (w k) (hv k hk).1 (hv k hk).2 (hw k hk).1 (hw k hk).2
    · dsimp only [s, u]
      have hvq : transStep h 𝒜 P.rBox (a (k + 1)) (a k) (x (k + 1)) (x k) (-t k) (v (k + 1)) =
          v k := by
        rw [← hv_step k hklo hkhi]
        exact (hsp.1 (v k) (hv k hk).1 (hv k hk).2).2.1
      have hwq : transStep h 𝒜 P.rBox (a (k + 1)) (a k) (x (k + 1)) (x k) (-t k) (w (k + 1)) =
          w k := by
        rw [← hw_step k hklo hkhi]
        exact (hsp.1 (w k) (hw k hk).1 (hw k hk).2).2.1
      rw [← hvq, ← hwq]
      exact hsp.2.2.2 (v (k + 1)) (w (k + 1))
        (hv (k + 1) hk1).1 (hv (k + 1) hk1).2 (hw (k + 1) hk1).1 (hw (k + 1) hk1).2
  · intro k hk
    dsimp only [s, u]
    rw [← chartAdapH_eq, sub_eq_add_neg]
    calc chartAdapH h 𝒜 P.μ P.T (a k) (x k) (v k + -w k)
        ≤ chartAdapH h 𝒜 P.μ P.T (a k) (x k) (v k) +
            chartAdapH h 𝒜 P.μ P.T (a k) (x k) (-w k) :=
          chartAdapH_add_le h 𝒜 P.μ P.T_pos.le (a k) (x k) (v k) (-w k)
      _ = chartAdapH h 𝒜 P.μ P.T (a k) (x k) (v k) +
            chartAdapH h 𝒜 P.μ P.T (a k) (x k) (w k) := by rw [chartAdapH_neg]
      _ ≤ 2 * P.ρH := by linarith [(hv k hk).2, (hw k hk).2]

/-- Forward plaque contraction along a forward `δSh`-pseudo-orbit. -/
public theorem FlowShadowingParams.forward_exp_decay
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (P : FlowShadowingParams h 𝒜 t₀ t₁)
    {x : ℕ → M} {a : ℕ → Fin 𝒜.L} {t : ℕ → ℝ} {v w : ℕ → E}
    (hx : ∀ k, x k ∈ Λ)
    (ha : ∀ k, Metric.ball (x k) 𝒜.δAt ⊆ 𝒜.innerSet (a k))
    (ht : ∀ k, t k ∈ Set.Icc t₀ t₁)
    (hjump : ∀ k, dist (φ (t k) (x k)) (x (k + 1)) ≤ P.δSh)
    (hv : ∀ k, chartTimeForm h 𝒜 (a k) (x k) (v k) = 0 ∧
      chartAdapH h 𝒜 P.μ P.T (a k) (x k) (v k) ≤ P.ρH)
    (hw : ∀ k, chartTimeForm h 𝒜 (a k) (x k) (w k) = 0 ∧
      chartAdapH h 𝒜 P.μ P.T (a k) (x k) (w k) ≤ P.ρH)
    (hv_step : ∀ k, transStep h 𝒜 P.rBox (a k) (a (k + 1)) (x k) (x (k + 1)) (t k) (v k) =
      v (k + 1))
    (hw_step : ∀ k, transStep h 𝒜 P.rBox (a k) (a (k + 1)) (x k) (x (k + 1)) (t k) (w k) =
      w (k + 1)) :
    ∀ k : ℕ, chartAdapH h 𝒜 P.μ P.T (a k) (x k) (v k - w k) ≤
      P.θ ^ k * chartAdapS h 𝒜 P.μ P.T (a 0) (x 0) (v 0 - w 0) := by
  let s : ℕ → ℝ := fun k ↦ chartAdapS h 𝒜 P.μ P.T (a k) (x k) (v k - w k)
  let u : ℕ → ℝ := fun k ↦ chartAdapU h 𝒜 P.μ P.T (a k) (x k) (v k - w k)
  have hdec := Dynamics.forward_exp_decay P.θ_pos.le P.θ_lt_one (s := s) (u := u) (M := 2 * P.ρH)
    (fun k ↦ chartAdapS_nonneg h 𝒜 P.μ P.T_pos.le (a k) (x k) _)
    (fun k ↦ by
      have hsp := P.step_props (a k) (a (k + 1)) (x k) (x (k + 1)) (t k)
        (hx k) (ha k) (hx (k + 1)) (ha (k + 1)) (ht k) (hjump k)
      refine ⟨?_, ?_⟩
      · dsimp only [s, u]
        rw [← hv_step k, ← hw_step k]
        exact hsp.2.2.1 (v k) (w k) (hv k).1 (hv k).2 (hw k).1 (hw k).2
      · dsimp only [s, u]
        have hvq := (hsp.1 (v k) (hv k).1 (hv k).2).2.1
        have hwq := (hsp.1 (w k) (hw k).1 (hw k).2).2.1
        rw [hv_step k] at hvq; rw [hw_step k] at hwq
        rw [← hvq, ← hwq]
        exact hsp.2.2.2 (v (k + 1)) (w (k + 1))
          (hv (k + 1)).1 (hv (k + 1)).2 (hw (k + 1)).1 (hw (k + 1)).2)
    (fun k ↦ by
      dsimp only [s, u]
      rw [← chartAdapH_eq, sub_eq_add_neg]
      calc chartAdapH h 𝒜 P.μ P.T (a k) (x k) (v k + -w k)
          ≤ chartAdapH h 𝒜 P.μ P.T (a k) (x k) (v k) +
              chartAdapH h 𝒜 P.μ P.T (a k) (x k) (-w k) :=
            chartAdapH_add_le h 𝒜 P.μ P.T_pos.le (a k) (x k) (v k) (-w k)
        _ = chartAdapH h 𝒜 P.μ P.T (a k) (x k) (v k) +
              chartAdapH h 𝒜 P.μ P.T (a k) (x k) (w k) := by rw [chartAdapH_neg]
        _ ≤ 2 * P.ρH := by linarith [(hv k).2, (hw k).2])
  intro k
  exact (hdec k).2

/-- Backward plaque contraction along a backward `δSh`-pseudo-orbit. -/
public theorem FlowShadowingParams.backward_exp_decay
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (P : FlowShadowingParams h 𝒜 t₀ t₁)
    {x : ℤ → M} {a : ℤ → Fin 𝒜.L} {t : ℤ → ℝ} {v w : ℤ → E}
    (hx : ∀ k : ℕ, x (-(k : ℤ)) ∈ Λ)
    (ha : ∀ k : ℕ, Metric.ball (x (-(k : ℤ))) 𝒜.δAt ⊆ 𝒜.innerSet (a (-(k : ℤ))))
    (ht : ∀ k : ℕ, t (-((k + 1 : ℕ) : ℤ)) ∈ Set.Icc t₀ t₁)
    (hjump : ∀ k : ℕ, dist (φ (t (-((k + 1 : ℕ) : ℤ))) (x (-((k + 1 : ℕ) : ℤ))))
      (x (-(k : ℤ))) ≤ P.δSh)
    (hv : ∀ k : ℕ, chartTimeForm h 𝒜 (a (-(k : ℤ))) (x (-(k : ℤ))) (v (-(k : ℤ))) = 0 ∧
      chartAdapH h 𝒜 P.μ P.T (a (-(k : ℤ))) (x (-(k : ℤ))) (v (-(k : ℤ))) ≤ P.ρH)
    (hw : ∀ k : ℕ, chartTimeForm h 𝒜 (a (-(k : ℤ))) (x (-(k : ℤ))) (w (-(k : ℤ))) = 0 ∧
      chartAdapH h 𝒜 P.μ P.T (a (-(k : ℤ))) (x (-(k : ℤ))) (w (-(k : ℤ))) ≤ P.ρH)
    (hv_step : ∀ k : ℕ, transStep h 𝒜 P.rBox (a (-((k + 1 : ℕ) : ℤ))) (a (-(k : ℤ)))
      (x (-((k + 1 : ℕ) : ℤ))) (x (-(k : ℤ))) (t (-((k + 1 : ℕ) : ℤ)))
      (v (-((k + 1 : ℕ) : ℤ))) = v (-(k : ℤ)))
    (hw_step : ∀ k : ℕ, transStep h 𝒜 P.rBox (a (-((k + 1 : ℕ) : ℤ))) (a (-(k : ℤ)))
      (x (-((k + 1 : ℕ) : ℤ))) (x (-(k : ℤ))) (t (-((k + 1 : ℕ) : ℤ)))
      (w (-((k + 1 : ℕ) : ℤ))) = w (-(k : ℤ))) :
    ∀ k : ℕ, chartAdapH h 𝒜 P.μ P.T (a (-(k : ℤ))) (x (-(k : ℤ)))
        (v (-(k : ℤ)) - w (-(k : ℤ))) ≤
      P.θ ^ k * chartAdapU h 𝒜 P.μ P.T (a 0) (x 0) (v 0 - w 0) := by
  let s : ℤ → ℝ := fun n ↦ chartAdapS h 𝒜 P.μ P.T (a n) (x n) (v n - w n)
  let u : ℤ → ℝ := fun n ↦ chartAdapU h 𝒜 P.μ P.T (a n) (x n) (v n - w n)
  have hdec := Dynamics.backward_exp_decay P.θ_pos.le P.θ_lt_one (s := s) (u := u) (M := 2 * P.ρH)
    (fun k ↦ chartAdapU_nonneg h 𝒜 P.μ P.T_pos.le (a (-(k : ℤ))) (x (-(k : ℤ))) _)
    (fun k ↦ by
      have hsp := P.step_props (a (-((k + 1 : ℕ) : ℤ))) (a (-(k : ℤ)))
        (x (-((k + 1 : ℕ) : ℤ))) (x (-(k : ℤ))) (t (-((k + 1 : ℕ) : ℤ)))
        (hx (k + 1)) (ha (k + 1)) (hx k) (ha k) (ht k) (hjump k)
      refine ⟨?_, ?_⟩
      · dsimp only [s, u]
        rw [← hv_step k, ← hw_step k]
        exact hsp.2.2.1 _ _ (hv (k + 1)).1 (hv (k + 1)).2 (hw (k + 1)).1 (hw (k + 1)).2
      · dsimp only [s, u]
        have hvq := (hsp.1 _ (hv (k + 1)).1 (hv (k + 1)).2).2.1
        have hwq := (hsp.1 _ (hw (k + 1)).1 (hw (k + 1)).2).2.1
        rw [hv_step k] at hvq; rw [hw_step k] at hwq
        rw [← hvq, ← hwq]
        exact hsp.2.2.2 _ _ (hv k).1 (hv k).2 (hw k).1 (hw k).2)
    (fun k ↦ by
      dsimp only [s, u]
      rw [← chartAdapH_eq, sub_eq_add_neg]
      calc chartAdapH h 𝒜 P.μ P.T (a (-(k : ℤ))) (x (-(k : ℤ)))
              (v (-(k : ℤ)) + -w (-(k : ℤ)))
          ≤ chartAdapH h 𝒜 P.μ P.T (a (-(k : ℤ))) (x (-(k : ℤ))) (v (-(k : ℤ))) +
              chartAdapH h 𝒜 P.μ P.T (a (-(k : ℤ))) (x (-(k : ℤ))) (-w (-(k : ℤ))) :=
            chartAdapH_add_le h 𝒜 P.μ P.T_pos.le _ _ _ _
        _ = chartAdapH h 𝒜 P.μ P.T (a (-(k : ℤ))) (x (-(k : ℤ))) (v (-(k : ℤ))) +
              chartAdapH h 𝒜 P.μ P.T (a (-(k : ℤ))) (x (-(k : ℤ))) (w (-(k : ℤ))) := by
            rw [chartAdapH_neg]
        _ ≤ 2 * P.ρH := by linarith [(hv k).2, (hw k).2])
  intro k
  exact (hdec k).2

/-! ### Internal Construction of `FlowShadowingParams` -/

private lemma ShadowParam.shadowing
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (S : ShadowParam h 𝒜 t₀ t₁)
    (x : ℤ → M) (a : ℤ → Fin 𝒜.L) (t : ℤ → ℝ)
    (hx : ∀ n, x n ∈ Λ)
    (ha : ∀ n, Metric.ball (x n) 𝒜.δAt ⊆ 𝒜.innerSet (a n))
    (ht : ∀ n, t n ∈ Set.Icc t₀ t₁)
    (hjump : ∀ n, dist (φ (t n) (x n)) (x (n + 1)) ≤ S.δSh) :
    ∃! v : ℤ → E,
      (∀ n, chartTimeForm h 𝒜 (a n) (x n) (v n) = 0 ∧
        chartAdapH h 𝒜 S.μ S.T (a n) (x n) (v n) ≤ S.ρH) ∧
      (∀ n, transStep h 𝒜 S.rBox (a n) (a (n + 1)) (x n) (x (n + 1)) (t n) (v n) = v (n + 1)) := by
  obtain ⟨h1KA1, _, _, hinv2, _, _, hρE_ρDom, _, _⟩ := S.derived_bounds
  have hmid : ∀ n, x n ∈ 𝒜.midSet (a n) := fun n ↦
    𝒜.innerSet_sub_midSet (a n) (ha n (Metric.mem_ball_self 𝒜.δAt_pos))
  have hsrc : ∀ n, x n ∈ (𝒜.chart (a n)).source := fun n ↦ 𝒜.midSet_sub_source (a n) (hmid n)
  have hO : ∀ n, x n ∈ 𝒜.outerSet (a n) := fun n ↦ 𝒜.midSet_sub_outerSet (a n) (hmid n)
  let P : ℤ → E → E := fun n ↦ transStep h 𝒜 S.rBox (a n) (a (n + 1)) (x n) (x (n + 1)) (t n)
  let Q : ℤ → E → E := fun n ↦ transStep h 𝒜 S.rBox (a (n + 1)) (a n) (x (n + 1)) (x n) (-t n)
  let Φ : (ℤ → E) → (ℤ → E) := fun v n ↦
    chartProjS h 𝒜 (a n) (x n) (P (n - 1) (v (n - 1))) +
      chartProjU h 𝒜 (a n) (x n) (Q n (v (n + 1)))
  let Tker : ℤ → Set E := fun n ↦ {w : E | chartTimeForm h 𝒜 (a n) (x n) w = 0}
  let nrm : ℤ → E → ℝ := fun n w ↦ chartAdapH h 𝒜 S.μ S.T (a n) (x n) w
  have hΦ_S : ∀ v n, Φ v n ∈ Tker n := fun v n ↦ by
    dsimp only [Tker, Φ]
    have h1 : chartTimeForm h 𝒜 (a n) (x n)
        (chartProjS h 𝒜 (a n) (x n) (P (n - 1) (v (n - 1)))) = 0 := by
      have := chartTimeForm_chartProjH h 𝒜 (hx n) (hsrc n)
        (chartProjS h 𝒜 (a n) (x n) (P (n - 1) (v (n - 1))))
      simpa [chartProjH_apply, chartProjS_idem h 𝒜 (hx n) (hsrc n),
        chartProjU_chartProjS h 𝒜 (hx n) (hsrc n)] using this
    have h2 : chartTimeForm h 𝒜 (a n) (x n) (chartProjU h 𝒜 (a n) (x n) (Q n (v (n + 1)))) = 0 := by
      have := chartTimeForm_chartProjH h 𝒜 (hx n) (hsrc n)
        (chartProjU h 𝒜 (a n) (x n) (Q n (v (n + 1))))
      simpa [chartProjH_apply, chartProjU_idem h 𝒜 (hx n) (hsrc n),
        chartProjS_chartProjU h 𝒜 (hx n) (hsrc n)] using this
    simp [map_add, h1, h2]
  have hΦ_contr : ∀ v w : ℤ → E,
      (∀ n, v n ∈ Tker n ∧ nrm n (v n) ≤ S.ρH) →
      (∀ n, w n ∈ Tker n ∧ nrm n (w n) ≤ S.ρH) →
      ∀ n, nrm n (Φ v n - Φ w n) ≤
        S.θ * max (nrm (n - 1) (v (n - 1) - w (n - 1))) (nrm (n + 1) (v (n + 1) - w (n + 1))) := by
    intro v w hv hw n
    have hsub_eq : Φ v n - Φ w n =
        chartProjS h 𝒜 (a n) (x n) (P (n - 1) (v (n - 1)) - P (n - 1) (w (n - 1))) +
        chartProjU h 𝒜 (a n) (x n) (Q n (v (n + 1)) - Q n (w (n + 1))) := by
      simp only [Φ, map_sub]; abel
    rw [show nrm n (Φ v n - Φ w n) = chartAdapH h 𝒜 S.μ S.T (a n) (x n) (Φ v n - Φ w n) from rfl,
      hsub_eq, chartAdapH_projS_add_projU h 𝒜 S.μ S.T (hx n) (hsrc n)]
    have hsp1 := S.step_props (a (n - 1)) (a n) (x (n - 1)) (x n) (t (n - 1))
      (hx (n - 1)) (ha (n - 1)) (hx n) (ha n) (ht (n - 1))
      (by simpa [sub_add_cancel] using hjump (n - 1))
    have hsp2 := S.step_props (a n) (a (n + 1)) (x n) (x (n + 1)) (t n)
      (hx n) (ha n) (hx (n + 1)) (ha (n + 1)) (ht n) (hjump n)
    have hS_le : chartAdapS h 𝒜 S.μ S.T (a n) (x n)
        (P (n - 1) (v (n - 1)) - P (n - 1) (w (n - 1))) ≤
        S.θ * nrm (n - 1) (v (n - 1) - w (n - 1)) := by
      have := hsp1.2.2.1 (v (n - 1)) (w (n - 1))
        (hv (n - 1)).1 (hv (n - 1)).2 (hw (n - 1)).1 (hw (n - 1)).2
      simpa only [P, sub_add_cancel] using this
    have hU_le : chartAdapU h 𝒜 S.μ S.T (a n) (x n) (Q n (v (n + 1)) - Q n (w (n + 1))) ≤
        S.θ * nrm (n + 1) (v (n + 1) - w (n + 1)) :=
      hsp2.2.2.2 (v (n + 1)) (w (n + 1))
        (hv (n + 1)).1 (hv (n + 1)).2 (hw (n + 1)).1 (hw (n + 1)).2
    rw [mul_max_of_nonneg _ _ S.hθ_pos.le]
    exact max_le_max hS_le hU_le
  have hΦ0 : ∀ n, nrm n (Φ (fun _ ↦ 0) n) ≤ (1 - S.θ) * S.ρH := fun n ↦ by
    dsimp only [nrm, Φ]
    rw [chartAdapH_projS_add_projU h 𝒜 S.μ S.T (hx n) (hsrc n)]
    have h0n := flowBoxChart_zero h 𝒜 (hsrc n)
    have hinv0 := banachInv_center h0n S.hrBox_pos S.hηBox_pos.le (by linarith [S.hηBox_le])
      (fun w hw ↦ (S.hbox (a n) (x n) (hx n) (hmid n) w hw).2.1)
      (fun w hw ↦ (S.hbox (a n) (x n) (hx n) (hmid n) w hw).2.2)
    refine max_le ?_ ?_
    · have hc1 := S.core (a (n - 1)) (a n) (x (n - 1)) (x n) (t (n - 1))
        (hx (n - 1)) (ha (n - 1)) (hx n) (ha n) (ht (n - 1))
        (by simpa [sub_add_cancel] using hjump (n - 1))
      dsimp only at hc1
      have hfb := hc1.1 0 (map_zero _) (by
        rw [norm_zero, S.hρDom_eq]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) S.hB1_pos.le) S.hKA1_pos.le)
          S.hρEcap_pos.le)
      have hinv_bd := (banachInv_bounds h0n S.hrBox_pos S.hηBox_pos.le (by linarith [S.hηBox_le])
        (fun w hw ↦ (S.hbox (a n) (x n) (hx n) (hmid n) w hw).2.1)
        (fun w hw ↦ (S.hbox (a n) (x n) (hx n) (hmid n) w hw).2.2)
        hfb.2.2 (Metric.mem_closedBall_self (by nlinarith [S.hrBox_pos, S.hηBox_le]))).1
      rw [hinv0, sub_zero] at hinv_bd
      have hP0 : chartAdapS h 𝒜 S.μ S.T (a n) (x n) (P (n - 1) 0) ≤
          S.CE * (2 * (S.δSh / 𝒜.cDist)) := by
        have h1 : P (n - 1) 0 = chartProjH h 𝒜 (a n) (x n) (flowBoxInv h 𝒜 (a n) (x n) S.rBox
            (𝒜.chart (a n) (φ (t (n - 1)) (flowBox h 𝒜 (a (n - 1)) (x (n - 1)) 0)))) := by
          simp only [P, transStep_eq, sub_add_cancel]
        rw [h1, chartAdapS_projH h 𝒜 S.μ S.T (hx n) (hsrc n)]
        have h2 : chartAdapS h 𝒜 S.μ S.T (a n) (x n) _ ≤ S.CE * ‖flowBoxInv h 𝒜 (a n) (x n) S.rBox
            (𝒜.chart (a n) (φ (t (n - 1)) (flowBox h 𝒜 (a (n - 1)) (x (n - 1)) 0)))‖ :=
          (le_max_left _ _).trans ((S.hnorm_bounds (a n) (x n) (hx n) (hO n)).2.1 _)
        have h3 : ‖𝒜.chart (a n) (φ (t (n - 1)) (flowBox h 𝒜 (a (n - 1)) (x (n - 1)) 0)) -
            𝒜.chart (a n) (x n)‖ ≤ S.δSh / 𝒜.cDist := by
          have := hfb.2.1
          rw [norm_zero, mul_zero, zero_add] at this
          exact this.trans (div_le_div_of_nonneg_right
            (by simpa [sub_add_cancel] using hjump (n - 1)) 𝒜.cDist_pos.le)
        exact h2.trans (mul_le_mul_of_nonneg_left
          (hinv_bd.trans (mul_le_mul hinv2 h3 (norm_nonneg _) (by norm_num))) S.hCE_pos.le)
      calc chartAdapS h 𝒜 S.μ S.T (a n) (x n) (P (n - 1) 0)
          ≤ S.CE * (2 * (S.δSh / 𝒜.cDist)) := hP0
        _ ≤ (2 * S.CE * S.KA1 / 𝒜.cDist) * S.δSh := by
            have : 0 ≤ S.CE * (S.δSh / 𝒜.cDist) :=
              mul_nonneg S.hCE_pos.le (div_nonneg S.hδSh_pos.le 𝒜.cDist_pos.le)
            nlinarith [h1KA1, show (2 * S.CE * S.KA1 / 𝒜.cDist) * S.δSh =
              2 * S.KA1 * (S.CE * (S.δSh / 𝒜.cDist)) by ring]
        _ ≤ (1 - S.θ) * S.ρH := S.hδ_selfmap
    · have hc2 := S.core (a n) (a (n + 1)) (x n) (x (n + 1)) (t n)
        (hx n) (ha n) (hx (n + 1)) (ha (n + 1)) (ht n) (hjump n)
      dsimp only at hc2
      have hbb := hc2.2.2.1 0 (map_zero _) (by simp only [norm_zero]; exact S.hρEcap_pos.le)
      have hinv_bd := (banachInv_bounds h0n S.hrBox_pos S.hηBox_pos.le (by linarith [S.hηBox_le])
        (fun w hw ↦ (S.hbox (a n) (x n) (hx n) (hmid n) w hw).2.1)
        (fun w hw ↦ (S.hbox (a n) (x n) (hx n) (hmid n) w hw).2.2)
        hbb.2.2.1 (Metric.mem_closedBall_self (by nlinarith [S.hrBox_pos, S.hηBox_le]))).1
      rw [hinv0, sub_zero] at hinv_bd
      have hQ0 : chartAdapU h 𝒜 S.μ S.T (a n) (x n) (Q n 0) ≤
          S.CE * (2 * (S.KA1 * (S.δSh / 𝒜.cDist))) := by
        rw [show Q n 0 = chartProjH h 𝒜 (a n) (x n) (flowBoxInv h 𝒜 (a n) (x n) S.rBox
            (𝒜.chart (a n) (φ (-t n) (flowBox h 𝒜 (a (n + 1)) (x (n + 1)) 0)))) from rfl,
          chartAdapU_projH h 𝒜 S.μ S.T (hx n) (hsrc n)]
        have h2 : chartAdapU h 𝒜 S.μ S.T (a n) (x n) _ ≤ S.CE * ‖flowBoxInv h 𝒜 (a n) (x n) S.rBox
            (𝒜.chart (a n) (φ (-t n) (flowBox h 𝒜 (a (n + 1)) (x (n + 1)) 0)))‖ :=
          (le_max_right _ _).trans ((S.hnorm_bounds (a n) (x n) (hx n) (hO n)).2.1 _)
        have h3 : ‖𝒜.chart (a n) (φ (-t n) (flowBox h 𝒜 (a (n + 1)) (x (n + 1)) 0)) -
            𝒜.chart (a n) (x n)‖ ≤ S.KA1 * (S.δSh / 𝒜.cDist) := by
          have := hbb.2.1
          rw [norm_zero, zero_add] at this
          exact this.trans (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (hjump n) 𝒜.cDist_pos.le) S.hKA1_pos.le)
        exact h2.trans (mul_le_mul_of_nonneg_left
          (hinv_bd.trans (mul_le_mul hinv2 h3 (norm_nonneg _) (by norm_num))) S.hCE_pos.le)
      calc chartAdapU h 𝒜 S.μ S.T (a n) (x n) (Q n 0)
          ≤ S.CE * (2 * (S.KA1 * (S.δSh / 𝒜.cDist))) := hQ0
        _ = (2 * S.CE * S.KA1 / 𝒜.cDist) * S.δSh := by ring
        _ ≤ (1 - S.θ) * S.ρH := S.hδ_selfmap
  have hΦ_mem : ∀ v : ℤ → E, (∀ n, v n ∈ Tker n ∧ nrm n (v n) ≤ S.ρH) →
      ∀ n, Φ v n ∈ Tker n ∧ nrm n (Φ v n) ≤ S.ρH := fun v hv n ↦ by
    refine ⟨hΦ_S v n, ?_⟩
    have h0mem : ∀ k, (0 : E) ∈ Tker k ∧ nrm k 0 ≤ S.ρH := fun k ↦
      ⟨map_zero _, by simp only [nrm, chartAdapH_zero]; exact S.hρH_pos.le⟩
    have hcontr := hΦ_contr v (fun _ ↦ 0) hv h0mem n
    simp only [sub_zero] at hcontr
    have htri : nrm n (Φ v n) ≤ nrm n (Φ v n - Φ (fun _ ↦ 0) n) + nrm n (Φ (fun _ ↦ 0) n) := by
      have := chartAdapH_add_le h 𝒜 S.μ S.hT_pos.le (a n) (x n) (Φ v n - Φ (fun _ ↦ 0) n)
        (Φ (fun _ ↦ 0) n)
      rwa [sub_add_cancel] at this
    have hmax : max (nrm (n - 1) (v (n - 1))) (nrm (n + 1) (v (n + 1))) ≤ S.ρH :=
      max_le (hv (n - 1)).2 (hv (n + 1)).2
    calc nrm n (Φ v n) ≤ S.θ * S.ρH + (1 - S.θ) * S.ρH :=
          htri.trans (add_le_add (hcontr.trans (mul_le_mul_of_nonneg_left hmax S.hθ_pos.le))
            (hΦ0 n))
      _ = S.ρH := by ring
  obtain ⟨v, ⟨hv_mem, hv_fix⟩, hv_uniq⟩ := existsUnique_coord_fixedPoint S.hcE_pos S.hCE_pos.le
    S.hθ_pos.le S.hθ_lt1 S.hρH_pos.le
    (fun n w ↦ chartAdapH_nonneg h 𝒜 S.μ S.hT_pos.le (a n) (x n) w)
    (fun n w ↦ chartAdapH_neg h 𝒜 S.μ S.T (a n) (x n) w)
    (fun n w₁ w₂ ↦ chartAdapH_add_le h 𝒜 S.μ S.hT_pos.le (a n) (x n) w₁ w₂)
    (fun n w hw ↦ (S.hnorm_bounds (a n) (x n) (hx n) (hO n)).1 w hw)
    (fun n w ↦ (S.hnorm_bounds (a n) (x n) (hx n) (hO n)).2.1 w)
    (fun n ↦ map_zero _)
    (fun n ↦ isClosed_singleton.preimage (chartTimeForm h 𝒜 (a n) (x n)).continuous)
    (fun n w₁ hw₁ w₂ hw₂ ↦ by
      change chartTimeForm h 𝒜 (a n) (x n) (w₁ - w₂) = 0
      rw [map_sub, hw₁, hw₂, sub_self])
    Φ hΦ_mem hΦ_contr
  have hv_step : ∀ n, P n (v n) = v (n + 1) := by
    intro n
    let q : E := Q n (v (n + 1))
    let δ : E := v n - q
    have hsp := S.step_props (a n) (a (n + 1)) (x n) (x (n + 1)) (t n)
      (hx n) (ha n) (hx (n + 1)) (ha (n + 1)) (ht n) (hjump n)
    have hc := S.core (a n) (a (n + 1)) (x n) (x (n + 1)) (t n)
      (hx n) (ha n) (hx (n + 1)) (ha (n + 1)) (ht n) (hjump n)
    dsimp only at hc
    have hvn_norm : ‖v n‖ ≤ S.ρEcap := by
      have := (S.hnorm_bounds (a n) (x n) (hx n) (hO n)).1 (v n) (hv_mem n).1
      exact le_of_mul_le_mul_left (this.trans ((hv_mem n).2.trans_eq S.hρH_eq)) S.hcE_pos
    have hv1_norm : ‖v (n + 1)‖ ≤ S.ρEcap := by
      have := (S.hnorm_bounds (a (n + 1)) (x (n + 1)) (hx (n + 1)) (hO (n + 1))).1
        (v (n + 1)) (hv_mem (n + 1)).1
      exact le_of_mul_le_mul_left (this.trans ((hv_mem (n + 1)).2.trans_eq S.hρH_eq)) S.hcE_pos
    have hq_norm : ‖q‖ ≤ S.ρDom := (hc.2.2.1 (v (n + 1)) (hv_mem (n + 1)).1 hv1_norm).2.2.2
    have hq0 : chartTimeForm h 𝒜 (a n) (x n) q = 0 :=
      chartTimeForm_transStep h 𝒜 S.rBox (hx n) (hsrc n) (-t n) (v (n + 1))
    have hPq : P n q = v (n + 1) := hsp.2.1 (v (n + 1)) (hv_mem (n + 1)).1 (hv_mem (n + 1)).2
    have hv_eq_n : v n = Φ v n := (congrFun hv_fix n).symm
    have hv_eq_n1 : v (n + 1) = Φ v (n + 1) := (congrFun hv_fix (n + 1)).symm
    have hδU : chartProjU h 𝒜 (a n) (x n) δ = 0 := by
      have h1 : chartProjU h 𝒜 (a n) (x n) (v n) = chartProjU h 𝒜 (a n) (x n) q := by
        conv_lhs => rw [hv_eq_n]
        simp only [Φ, q, map_add, chartProjU_chartProjS h 𝒜 (hx n) (hsrc n),
          chartProjU_idem h 𝒜 (hx n) (hsrc n), zero_add]
      simp only [δ, map_sub, h1, sub_self]
    have hδS : chartProjS h 𝒜 (a n) (x n) δ = δ := by
      have hvn0 : chartTimeForm h 𝒜 (a n) (x n) (v n) = 0 := (hv_mem n).1
      have hδ0 : chartTimeForm h 𝒜 (a n) (x n) δ = 0 := by
        simp only [δ, map_sub, hvn0, hq0, sub_self]
      have hH := chartProjH_of_timeForm_zero h 𝒜 (hx n) (hsrc n) hδ0
      rw [chartProjH_apply, hδU, add_zero] at hH
      exact hH
    have hSP_eq : chartProjS h 𝒜 (a (n + 1)) (x (n + 1)) (P n (v n) - P n q) = 0 := by
      have h1 : chartProjS h 𝒜 (a (n + 1)) (x (n + 1)) (v (n + 1)) =
          chartProjS h 𝒜 (a (n + 1)) (x (n + 1)) (P n (v n)) := by
        conv_lhs => rw [hv_eq_n1]
        simp only [Φ, add_sub_cancel_right, map_add,
          chartProjS_idem h 𝒜 (hx (n + 1)) (hsrc (n + 1)),
          chartProjS_chartProjU h 𝒜 (hx (n + 1)) (hsrc (n + 1)), add_zero]
      rw [hPq, map_sub, h1, sub_self]
    let w₁ : E := flowBoxInv h 𝒜 (a (n + 1)) (x (n + 1)) S.rBox
      (𝒜.chart (a (n + 1)) (φ (t n) (flowBox h 𝒜 (a n) (x n) (v n))))
    let w₂ : E := flowBoxInv h 𝒜 (a (n + 1)) (x (n + 1)) S.rBox
      (𝒜.chart (a (n + 1)) (φ (t n) (flowBox h 𝒜 (a n) (x n) q)))
    have hlin := hc.2.1 (v n) q (hv_mem n).1 (hvn_norm.trans hρE_ρDom) hq0 hq_norm
    have hSw : chartProjS h 𝒜 (a (n + 1)) (x (n + 1)) (w₁ - w₂) = 0 := by
      have h1 : P n (v n) - P n q = chartProjH h 𝒜 (a (n + 1)) (x (n + 1)) (w₁ - w₂) := by
        simp only [P, transStep_eq, w₁, w₂, map_sub]
      have h2 := hSP_eq
      rw [h1, chartProjH_apply, map_add, chartProjS_idem h 𝒜 (hx (n + 1)) (hsrc (n + 1)),
        chartProjS_chartProjU h 𝒜 (hx (n + 1)) (hsrc (n + 1)), add_zero] at h2
      exact h2
    let A : E →L[ℝ] E := chartFlowDeriv 𝒜 φ (a n) (a (n + 1)) (t n) (x n)
    let y : M := φ (t n) (x n)
    have hy_mid : y ∈ 𝒜.midSet (a (n + 1)) :=
      𝒜.innerSet_sub_midSet (a (n + 1))
        (ha (n + 1) (by rw [Metric.mem_ball]; exact (hjump n).trans_lt S.hδ_δAt))
    have hysrc : y ∈ (𝒜.chart (a (n + 1))).source := 𝒜.midSet_sub_source (a (n + 1)) hy_mid
    have hSA_bd : ‖chartProjS h 𝒜 (a (n + 1)) (x (n + 1)) (A δ)‖ ≤ S.B1 * S.εStep * ‖δ‖ := by
      have hsub : chartProjS h 𝒜 (a (n + 1)) (x (n + 1)) (A δ) =
          -chartProjS h 𝒜 (a (n + 1)) (x (n + 1)) ((w₁ - w₂) - A δ) := by
        rw [map_sub (chartProjS h 𝒜 (a (n + 1)) (x (n + 1))) (w₁ - w₂) (A δ), hSw, zero_sub,
          neg_neg]
      rw [hsub, norm_neg]
      have hSbd : ‖chartProjS h 𝒜 (a (n + 1)) (x (n + 1))‖ ≤ S.B1 :=
        (S.hBCh (a (n + 1)) (x (n + 1)) (hx (n + 1)) (hO (n + 1))).1.trans S.hBCh_le_B1
      calc ‖chartProjS h 𝒜 (a (n + 1)) (x (n + 1)) ((w₁ - w₂) - A δ)‖
          ≤ S.B1 * ‖(w₁ - w₂) - A δ‖ :=
            ((chartProjS h 𝒜 (a (n + 1)) (x (n + 1))).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right hSbd (norm_nonneg _))
        _ ≤ S.B1 * (S.εStep * ‖δ‖) := mul_le_mul_of_nonneg_left hlin S.hB1_pos.le
        _ = S.B1 * S.εStep * ‖δ‖ := by ring
    have hSAy : chartProjS h 𝒜 (a (n + 1)) y (A δ) = A δ := by
      dsimp only [A]
      rw [chartProjS_chartFlowDeriv h 𝒜 (hx n) (hsrc n) hysrc, hδS]
    have hKA_n : ‖A‖ ≤ S.KA := S.hKA (a n) (a (n + 1)) (t n)
      ⟨by linarith [(ht n).1, S.ht₀, S.ht₀₁], (ht n).2⟩ (x n) (hx n) (hO n)
      (𝒜.midSet_sub_outerSet (a (n + 1)) hy_mid)
    have hsp_sw := (S.hδSp (a (n + 1)) y (x (n + 1)) (h.mem_of_flow (t n) (hx n)) hy_mid
      (hx (n + 1)) (hmid (n + 1)) ((hjump n).trans S.hδ_δSp)).1
    have hAδ_le : ‖A δ‖ ≤ (S.B1 * S.εStep + S.εSp * S.KA) * ‖δ‖ := by
      have htri : ‖A δ‖ ≤ ‖chartProjS h 𝒜 (a (n + 1)) (x (n + 1)) (A δ)‖ +
          ‖chartProjS h 𝒜 (a (n + 1)) y (A δ) -
            chartProjS h 𝒜 (a (n + 1)) (x (n + 1)) (A δ)‖ := by
        have h1 := norm_add_le (chartProjS h 𝒜 (a (n + 1)) (x (n + 1)) (A δ))
          (chartProjS h 𝒜 (a (n + 1)) y (A δ) -
            chartProjS h 𝒜 (a (n + 1)) (x (n + 1)) (A δ))
        have h2 : chartProjS h 𝒜 (a (n + 1)) (x (n + 1)) (A δ) +
            (chartProjS h 𝒜 (a (n + 1)) y (A δ) -
              chartProjS h 𝒜 (a (n + 1)) (x (n + 1)) (A δ)) = A δ := by
          rw [add_sub_cancel, hSAy]
        rwa [h2] at h1
      have hsw_apply : ‖chartProjS h 𝒜 (a (n + 1)) y (A δ) -
          chartProjS h 𝒜 (a (n + 1)) (x (n + 1)) (A δ)‖ ≤ S.εSp * (S.KA * ‖δ‖) := by
        have h1 : ‖(chartProjS h 𝒜 (a (n + 1)) y -
            chartProjS h 𝒜 (a (n + 1)) (x (n + 1))) (A δ)‖ ≤ S.εSp * ‖A δ‖ :=
          ((chartProjS h 𝒜 (a (n + 1)) y -
            chartProjS h 𝒜 (a (n + 1)) (x (n + 1))).le_opNorm (A δ)).trans
              (mul_le_mul_of_nonneg_right hsp_sw (norm_nonneg _))
        have h2 : ‖A δ‖ ≤ S.KA * ‖δ‖ :=
          (A.le_opNorm δ).trans (mul_le_mul_of_nonneg_right hKA_n (norm_nonneg δ))
        rw [FunLike.coe_sub, Pi.sub_apply] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left h2 S.hεSp_pos.le)
      linarith
    have hB_n : ‖chartFlowDeriv 𝒜 φ (a (n + 1)) (a n) (-t n) y‖ ≤ S.KA := by
      refine S.hKA (a (n + 1)) (a n) (-t n)
        ⟨by linarith [(ht n).2], by linarith [(ht n).1, S.ht₀, S.ht₀₁]⟩
        y (h.mem_of_flow (t n) (hx n)) (𝒜.midSet_sub_outerSet (a (n + 1)) hy_mid) ?_
      have hinv : φ (-t n) y = x n := by
        dsimp only [y]; rw [← h.1.add_apply, neg_add_cancel, h.1.zero_apply]
      rw [hinv]; exact hO n
    have hδ_le : ‖δ‖ ≤ S.KA * ‖A δ‖ := by
      have heq := chartFlowDeriv_neg_comp h.1 𝒜 (hsrc n) hysrc δ
      conv_lhs => rw [← heq]
      exact ((chartFlowDeriv 𝒜 φ (a (n + 1)) (a n) (-t n) y).le_opNorm (A δ)).trans
        (mul_le_mul_of_nonneg_right hB_n (norm_nonneg _))
    have hc1 : S.KA * (S.B1 * S.εStep) ≤ 1 / 4 := by
      have h2 := (le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) S.hKA1_pos)
        S.hB1_pos)).mp S.hεStep_le2
      have h3 : S.KA * (S.B1 * S.εStep) ≤ S.KA1 * S.B1 * S.εStep := by
        nlinarith [mul_nonneg S.hB1_pos.le S.hεStep_pos.le, S.hKA1_eq]
      linarith
    have hc2 : S.KA * (S.εSp * S.KA) ≤ 1 / 4 := by
      have h2 := (le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) S.hKA1_pos)
        S.hKA1_pos)).mp S.hεSp_le
      have h3 : S.KA * S.KA ≤ S.KA1 * S.KA1 := by nlinarith [S.hKA_pos, S.hKA1_eq]
      nlinarith [S.hεSp_pos]
    have hδ0 : δ = 0 := by
      have hhalf : ‖δ‖ ≤ (1 / 2) * ‖δ‖ := by
        calc ‖δ‖ ≤ S.KA * ((S.B1 * S.εStep + S.εSp * S.KA) * ‖δ‖) :=
              hδ_le.trans (mul_le_mul_of_nonneg_left hAδ_le S.hKA_pos.le)
          _ = (S.KA * (S.B1 * S.εStep) + S.KA * (S.εSp * S.KA)) * ‖δ‖ := by ring
          _ ≤ (1 / 2) * ‖δ‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg δ)
      exact norm_le_zero_iff.mp (by linarith)
    rw [sub_eq_zero.mp hδ0, hPq]
  refine ⟨v, ⟨hv_mem, hv_step⟩, fun w ⟨hw_mem, hw_step⟩ ↦ ?_⟩
  refine hv_uniq w ⟨hw_mem, ?_⟩
  funext n
  have hsp2 := S.step_props (a n) (a (n + 1)) (x n) (x (n + 1)) (t n)
    (hx n) (ha n) (hx (n + 1)) (ha (n + 1)) (ht n) (hjump n)
  have hP_prev : P (n - 1) (w (n - 1)) = w n := by
    simpa [P, sub_add_cancel] using hw_step (n - 1)
  have hQ_cur : Q n (w (n + 1)) = w n := by
    rw [← hw_step n]
    exact (hsp2.1 (w n) (hw_mem n).1 (hw_mem n).2).2.1
  dsimp only [Φ]
  rw [hP_prev, hQ_cur, ← chartProjH_apply,
    chartProjH_of_timeForm_zero h 𝒜 (hx n) (hsrc n) (hw_mem n).1]

private lemma ShadowParam.mem_Lambda
    {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
    {𝒜 : FlowAtlas gRiem Λ} {t₀ t₁ : ℝ} (S : ShadowParam h 𝒜 t₀ t₁)
    (x : ℤ → M) (a : ℤ → Fin 𝒜.L) (t : ℤ → ℝ) (v : ℤ → E)
    (hx : ∀ n, x n ∈ Λ)
    (ha : ∀ n, Metric.ball (x n) 𝒜.δAt ⊆ 𝒜.innerSet (a n))
    (ht : ∀ n, t n ∈ Set.Icc t₀ t₁)
    (hjump : ∀ n, dist (φ (t n) (x n)) (x (n + 1)) ≤ S.δSh)
    (hv : ∀ n, chartTimeForm h 𝒜 (a n) (x n) (v n) = 0 ∧
      chartAdapH h 𝒜 S.μ S.T (a n) (x n) (v n) ≤ S.ρH)
    (hv_step : ∀ n, transStep h 𝒜 S.rBox (a n) (a (n + 1)) (x n) (x (n + 1)) (t n) (v n) =
      v (n + 1)) :
    ∀ n, flowBox h 𝒜 (a n) (x n) (v n) ∈ Λ := by
  have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  have hmid : ∀ n, x n ∈ 𝒜.midSet (a n) := fun n ↦
    𝒜.innerSet_sub_midSet (a n) (ha n (Metric.mem_ball_self 𝒜.δAt_pos))
  have hsrc : ∀ n, x n ∈ (𝒜.chart (a n)).source := fun n ↦ 𝒜.midSet_sub_source (a n) (hmid n)
  let dt : ℤ → ℝ := fun k ↦
    t k - transTimeShift h 𝒜 S.rBox (a k) (a (k + 1)) (x k) (x (k + 1)) (t k) (v k)
  have hdt_bds : ∀ k, t₀ / 2 ≤ dt k ∧ dt k ≤ 2 * t₁ := fun k ↦ by
    have hsp := S.step_props (a k) (a (k + 1)) (x k) (x (k + 1)) (t k)
      (hx k) (ha k) (hx (k + 1)) (ha (k + 1)) (ht k) (hjump k)
    have hs := (hsp.1 (v k) (hv k).1 (hv k).2).2.2.2
    rw [abs_le] at hs
    dsimp only [dt]
    constructor <;> linarith [(ht k).1, (ht k).2, S.ht₀, S.ht₀₁]
  have hstep_orb : ∀ k, flowBox h 𝒜 (a (k + 1)) (x (k + 1)) (v (k + 1)) =
      φ (dt k) (flowBox h 𝒜 (a k) (x k) (v k)) := fun k ↦ by
    have hsp := S.step_props (a k) (a (k + 1)) (x k) (x (k + 1)) (t k)
      (hx k) (ha k) (hx (k + 1)) (ha (k + 1)) (ht k) (hjump k)
    rw [← hv_step k]
    exact (hsp.1 (v k) (hv k).1 (hv k).2).1
  let σ : ℤ → ℝ := fun n ↦
    if 0 ≤ n then ∑ k ∈ Finset.range n.toNat, dt k
    else -∑ k ∈ Finset.range (-n).toNat, dt (-(k : ℤ) - 1)
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hσ_succ : ∀ k : ℤ, σ (k + 1) = σ k + dt k := by
    intro k
    by_cases hk : 0 ≤ k
    · have hk1 : 0 ≤ k + 1 := by omega
      have hto : (k + 1).toNat = k.toNat + 1 := by omega
      have hk_cast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
      simp only [σ, hk, hk1, ↓reduceIte, hto, Finset.sum_range_succ, hk_cast]
    · by_cases hk1 : k = -1
      · subst hk1; simp [σ]
      · have hneg1 : ¬ (0 ≤ k + 1) := by omega
        have hto : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
        have hcast : -((-(k + 1)).toNat : ℤ) - 1 = k := by omega
        simp only [σ, hk, hneg1, ↓reduceIte, hto, Finset.sum_range_succ, hcast]
        ring
  let y₀ : M := flowBox h 𝒜 (a 0) (x 0) (v 0)
  have hφσ : ∀ n : ℤ, φ (σ n) y₀ = flowBox h 𝒜 (a n) (x n) (v n) := by
    intro n
    refine Int.induction_on n (by simp [hσ0, h.1.zero_apply, y₀])
      (fun m ih ↦ ?_) (fun m ih ↦ ?_)
    · rw [hσ_succ, add_comm, h.1.add_apply, ih, ← hstep_orb]
    · have h1 : σ (-(m : ℤ)) = σ (-(m : ℤ) - 1) + dt (-(m : ℤ) - 1) := by
        simpa [sub_add_cancel] using hσ_succ (-(m : ℤ) - 1)
      have h2 := hstep_orb (-(m : ℤ) - 1)
      rw [sub_add_cancel] at h2
      have h3 := congrArg (φ (-dt (-(m : ℤ) - 1))) h2
      rw [← h.1.add_apply, neg_add_cancel, h.1.zero_apply, ← ih, ← h.1.add_apply, h1] at h3
      simpa [add_comm, add_left_comm, add_assoc] using h3
  have hdist_box : ∀ n, dist (flowBox h 𝒜 (a n) (x n) (v n)) (x n) ≤ S.ε₀ := fun n ↦ by
    have hvn : ‖v n‖ ≤ S.ρEcap := by
      have := (S.hnorm_bounds (a n) (x n) (hx n) (𝒜.midSet_sub_outerSet (a n) (hmid n))).1
        (v n) (hv n).1
      exact le_of_mul_le_mul_left (this.trans ((hv n).2.trans_eq S.hρH_eq)) S.hcE_pos
    have hv_rCh : ‖v n‖ ≤ 𝒜.rCh := hvn.trans (S.hρE_rCh.trans (by linarith [𝒜.rCh_pos]))
    have hx_in := ha n (Metric.mem_ball_self 𝒜.δAt_pos)
    have hv_mid : flowBox h 𝒜 (a n) (x n) (v n) ∈ 𝒜.midSet (a n) := by
      rw [flowBox_of_timeForm_zero h 𝒜 (hx n) (hsrc n) (hv n).1]
      exact ⟨𝒜.chart (a n) (x n) + v n, 𝒜.add_mem_mid_of_inner hx_in hv_rCh, rfl⟩
    have hch_eq : 𝒜.chart (a n) (flowBox h 𝒜 (a n) (x n) (v n)) =
        𝒜.chart (a n) (x n) + v n := by
      rw [flowBox_of_timeForm_zero h 𝒜 (hx n) (hsrc n) (hv n).1]
      exact (𝒜.chart (a n)).right_inv
        (𝒜.closedBall_two_sub_target (a n) (𝒜.add_mem_mid_of_inner hx_in hv_rCh))
    have hbd := (𝒜.dist_bounds_pts hv_mid (hmid n)).2
    rw [hch_eq, add_sub_cancel_left] at hbd
    calc dist (flowBox h 𝒜 (a n) (x n) (v n)) (x n)
        ≤ 𝒜.CNorm * ‖v n‖ := hbd
      _ ≤ 𝒜.CNorm * (S.ε₀ / (2 * 𝒜.CNorm)) :=
          mul_le_mul_of_nonneg_left (hvn.trans S.hρE_ε₀) hCNorm_pos.le
      _ = S.ε₀ / 2 := by field_simp [hCNorm_pos.ne']
      _ ≤ S.ε₀ := by
          have h2c : 0 < 2 * 𝒜.CNorm := mul_pos (by norm_num) hCNorm_pos
          have h3 : S.ρEcap * (2 * 𝒜.CNorm) ≤ S.ε₀ := (le_div_iff₀ h2c).mp S.hρE_ε₀
          have h4 : 0 ≤ S.ρEcap * (2 * 𝒜.CNorm) := mul_nonneg S.hρEcap_pos.le h2c.le
          linarith
  have hσ_mono : ∀ m n : ℤ, m ≤ n → σ m + (t₀ / 2) * ((n - m : ℤ) : ℝ) ≤ σ n := by
    intro m n hmn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + k := ⟨(n - m).toNat, by omega⟩
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := (hdt_bds (m + k)).1
      have hsucc := hσ_succ (m + k)
      have hcast : (((m + (k + 1 : ℕ) : ℤ) - m : ℤ) : ℝ) = ((k : ℕ) : ℝ) + 1 := by
        push_cast; ring
      have hcast' : (((m + (k : ℕ) : ℤ) - m : ℤ) : ℝ) = ((k : ℕ) : ℝ) := by
        push_cast; ring
      have h1 := ih (by omega)
      rw [hcast'] at h1
      rw [hcast, show m + ((k + 1 : ℕ) : ℤ) = m + (k : ℤ) + 1 by omega, hsucc]
      linarith
  have hy₀_in_U : ∀ τ : ℝ, φ τ y₀ ∈ S.Uiso := fun τ ↦ by
    let N : ℕ := Nat.ceil (|τ| / (t₀ / 2)) + 1
    have hN_gt : |τ| / (t₀ / 2) < (N : ℝ) := by
      dsimp only [N]; push_cast; linarith [Nat.le_ceil (|τ| / (t₀ / 2))]
    have hN_mul : |τ| < (t₀ / 2) * (N : ℝ) := by
      have := (div_lt_iff₀ (half_pos S.ht₀)).mp hN_gt
      linarith [mul_comm (N : ℝ) (t₀ / 2)]
    have hσ_lo : σ (-(N : ℤ)) ≤ τ := by
      have h1 := hσ_mono (-(N : ℤ)) 0 (by omega)
      rw [hσ0, zero_sub, neg_neg, Int.cast_natCast] at h1
      linarith [(abs_le.mp hN_mul.le).1]
    have hσ_hi : τ < σ (N : ℤ) := by
      have h1 := hσ_mono 0 (N : ℤ) (by omega)
      rw [hσ0, zero_add, sub_zero, Int.cast_natCast] at h1
      linarith [le_abs_self τ]
    let Sfin : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun k ↦ σ k ≤ τ)
    have hSne : Sfin.Nonempty := ⟨-(N : ℤ), Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hσ_lo⟩⟩
    let k₀ : ℤ := Sfin.max' hSne
    have hk₀_mem : k₀ ∈ Sfin := Finset.max'_mem Sfin hSne
    have hk₀_icc : k₀ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := (Finset.mem_filter.mp hk₀_mem).1
    have hk₀_le : σ k₀ ≤ τ := (Finset.mem_filter.mp hk₀_mem).2
    have hk₀_lt_N : k₀ < (N : ℤ) := by
      rcases lt_or_eq_of_le (Finset.mem_Icc.mp hk₀_icc).2 with hlt | heq
      · exact hlt
      · exfalso; rw [heq] at hk₀_le; linarith
    have hτ_lt : τ < σ (k₀ + 1) := by
      by_contra hge
      have hmem1 : k₀ + 1 ∈ Sfin := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk₀_icc).1; omega, by omega⟩,
          le_of_not_gt hge⟩
      have hle1 : k₀ + 1 ≤ k₀ := Finset.le_max' Sfin (k₀ + 1) hmem1
      omega
    let s : ℝ := τ - σ k₀
    have hs_icc : s ∈ Set.Icc (0 : ℝ) (2 * t₁) := by
      refine ⟨by linarith, ?_⟩
      have h2 := (hdt_bds k₀).2
      rw [hσ_succ k₀] at hτ_lt
      linarith
    have hφτ : φ τ y₀ = φ s (flowBox h 𝒜 (a k₀) (x k₀) (v k₀)) := by
      rw [← hφσ k₀, ← h.1.add_apply, show s + σ k₀ = τ by dsimp only [s]; ring]
    rw [hφτ]
    exact S.hεIso (φ s (x k₀)) (h.mem_of_flow s (hx k₀)) _
      (S.hε₀ (x k₀) (hx k₀) _ (hdist_box k₀) s hs_icc)
  have hy₀_Λ : y₀ ∈ Λ := by
    rw [← S.hUiso_max, Set.mem_iInter]
    intro τ
    refine ⟨φ (-τ) y₀, subset_closure (hy₀_in_U (-τ)), ?_⟩
    dsimp only
    rw [← h.1.add_apply, add_neg_cancel, h.1.zero_apply]
  intro n
  rw [← hφσ n]
  exact h.mem_of_flow (σ n) hy₀_Λ

/-- **Bi-Infinite Hyperbolic Flow Shadowing Theorem**: for any hyperbolic basic set `Λ`, finite
chart atlas `𝒜`, and bounded step-time window `[t₀, t₁]` (`0 < t₀ ≤ t₁`), there exists a
`FlowShadowingParams` package yielding unique shadowing orbits in `Λ` with uniform contraction
factor `θ < 1`. -/
public theorem exists_flowShadowing_params
    (hΛ : IsHyperbolicFlowBasicSet φ X gRiem Λ)
    (h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam)
    (𝒜 : FlowAtlas gRiem Λ) {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁) :
    Nonempty (FlowShadowingParams h 𝒜 t₀ t₁) := by
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le ht₀ ht₀₁
  obtain ⟨μ, T, cA, CA, hμ_pos, hT_pos, hcA_pos, hcA_le, _, hH_equiv, hS_contr, hU_contr⟩ :=
    h.exists_adaptedNorm_params
  obtain ⟨BCh, hBCh_pos, hBCh⟩ := exists_chartSplitting_bounds h 𝒜
  obtain ⟨KA, hKA_pos, hKA⟩ := exists_chartFlowDeriv_bound h 𝒜 t₁
  let B1 : ℝ := max BCh 1
  have hB1_pos : 0 < B1 := lt_of_lt_of_le one_pos (le_max_right BCh 1)
  let cE : ℝ := (cA / 2) * 𝒜.cNorm
  let CE : ℝ := CA * 𝒜.CNorm * B1
  have hcE_pos : 0 < cE := mul_pos (half_pos hcA_pos) 𝒜.cNorm_pos
  have hCNorm_pos : 0 < 𝒜.CNorm := 𝒜.cNorm_pos.trans_le 𝒜.cNorm_le_CNorm
  have hCA_pos : 0 < CA := hcA_pos.trans_le hcA_le
  have hCE_pos : 0 < CE := mul_pos (mul_pos hCA_pos hCNorm_pos) hB1_pos
  have hcE_le_CE : cE ≤ CE := by
    have h1 : (cA / 2) * 𝒜.cNorm ≤ CA * 𝒜.CNorm :=
      mul_le_mul (by linarith) 𝒜.cNorm_le_CNorm 𝒜.cNorm_pos.le hCA_pos.le
    calc cE ≤ CA * 𝒜.CNorm := h1
      _ = CA * 𝒜.CNorm * 1 := (mul_one _).symm
      _ ≤ CA * 𝒜.CNorm * B1 :=
          mul_le_mul_of_nonneg_left (le_max_right BCh 1) (mul_nonneg hCA_pos.le hCNorm_pos.le)
  have hnorm_bounds : ∀ (a : Fin 𝒜.L) (x : M), x ∈ Λ → x ∈ 𝒜.outerSet a →
      (∀ w : E, chartTimeForm h 𝒜 a x w = 0 → cE * ‖w‖ ≤ chartAdapH h 𝒜 μ T a x w) ∧
      (∀ w : E, chartAdapH h 𝒜 μ T a x w ≤ CE * ‖w‖) ∧
      ‖chartProjS h 𝒜 a x‖ ≤ BCh ∧ ‖chartProjU h 𝒜 a x‖ ≤ BCh ∧
      ‖chartProjH h 𝒜 a x‖ ≤ BCh ∧ ‖chartTimeForm h 𝒜 a x‖ ≤ BCh ∧
      ‖chartX 𝒜 X a x‖ ≤ BCh := by
    intro a x hxΛ hxO
    have hxsrc : x ∈ (𝒜.chart a).source := 𝒜.outerSet_sub_source a hxO
    have hb := hBCh a x hxΛ hxO
    refine ⟨fun w hw0 ↦ ?_, fun w ↦ ?_, hb⟩
    · have hwH : dChartSymm 𝒜 a x w ∈ Es x ⊔ Eu x := by
        have hproj := chartProjH_of_timeForm_zero h 𝒜 hxΛ hxsrc hw0
        have h1 : dChartSymm 𝒜 a x w = splitProjH Es Eu X x (dChartSymm 𝒜 a x w) := by
          conv_lhs => rw [← hproj]
          rw [chartProjH_apply_eq h 𝒜 a hxΛ, dChartSymm_dChart 𝒜 hxsrc]
        rw [h1]; exact h.splitProjH_mem hxΛ _
      rw [chartAdapH_eq_adaptedNormH h 𝒜 μ T hxΛ hxsrc]
      calc cE * ‖w‖ = (cA / 2) * (𝒜.cNorm * ‖w‖) := by dsimp only [cE]; ring
        _ ≤ (cA / 2) * riemannianNorm gRiem x (dChartSymm 𝒜 a x w) :=
            mul_le_mul_of_nonneg_left (𝒜.norm_dChartSymm_bounds hxO w).1 (half_pos hcA_pos).le
        _ ≤ adaptedNormH φ gRiem Es Eu X μ T x (dChartSymm 𝒜 a x w) := (hH_equiv x hxΛ _ hwH).1
    · rw [← chartAdapH_projH h 𝒜 μ T hxΛ hxsrc, chartAdapH_eq_adaptedNormH h 𝒜 μ T hxΛ hxsrc]
      have hwH : dChartSymm 𝒜 a x (chartProjH h 𝒜 a x w) ∈ Es x ⊔ Eu x := by
        rw [chartProjH_apply_eq h 𝒜 a hxΛ, dChartSymm_dChart 𝒜 hxsrc]
        exact h.splitProjH_mem hxΛ _
      calc adaptedNormH φ gRiem Es Eu X μ T x (dChartSymm 𝒜 a x (chartProjH h 𝒜 a x w))
          ≤ CA * riemannianNorm gRiem x (dChartSymm 𝒜 a x (chartProjH h 𝒜 a x w)) :=
            (hH_equiv x hxΛ _ hwH).2
        _ ≤ CA * (𝒜.CNorm * ‖chartProjH h 𝒜 a x w‖) :=
            mul_le_mul_of_nonneg_left (𝒜.norm_dChartSymm_bounds hxO _).2 hCA_pos.le
        _ ≤ CA * (𝒜.CNorm * (BCh * ‖w‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (((chartProjH h 𝒜 a x).le_opNorm w).trans
                (mul_le_mul_of_nonneg_right hb.2.2.1 (norm_nonneg w)))
              hCNorm_pos.le) hCA_pos.le
        _ ≤ CE * ‖w‖ := by
            calc CA * (𝒜.CNorm * (BCh * ‖w‖))
                = (CA * 𝒜.CNorm) * (BCh * ‖w‖) := by ring
              _ ≤ (CA * 𝒜.CNorm) * (B1 * ‖w‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (le_max_left BCh 1) (norm_nonneg w))
                    (mul_nonneg hCA_pos.le hCNorm_pos.le)
              _ = CE * ‖w‖ := by dsimp only [CE]; ring
  let lam0 : ℝ := Real.exp (-μ * t₀)
  have hlam0_pos : 0 < lam0 := Real.exp_pos _
  have hlam0_lt1 : lam0 < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  let θ : ℝ := (1 + lam0) / 2
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith
  let gap : ℝ := θ - lam0
  have hgap_pos : 0 < gap := by dsimp only [gap, θ]; linarith
  let KA1 : ℝ := KA + 1
  have hKA1_pos : 0 < KA1 := by dsimp only [KA1]; linarith
  let εAd : ℝ := min (gap * cE / (4 * KA1)) 1
  have hεAd_pos : 0 < εAd := lt_min (div_pos (mul_pos hgap_pos hcE_pos) (by positivity)) one_pos
  let εSp : ℝ := min (1 / (4 * KA1 * KA1)) 1
  have hεSp_pos : 0 < εSp := lt_min (div_pos one_pos (by positivity)) one_pos
  let εStep : ℝ := min (gap * cE / (4 * CE)) (1 / (4 * KA1 * B1))
  have hεStep_pos : 0 < εStep := lt_min
    (div_pos (mul_pos hgap_pos hcE_pos) (by positivity))
    (div_pos one_pos (by positivity))
  let εFlow : ℝ := min (εStep / 2) 1
  have hεFlow_pos : 0 < εFlow := lt_min (half_pos hεStep_pos) one_pos
  let ηBox : ℝ := min (1 / 4) (εStep / (4 * KA1))
  have hηBox_pos : 0 < ηBox := lt_min (by norm_num) (div_pos hεStep_pos (by positivity))
  have hηBox_le : ηBox ≤ 1 / 4 := min_le_left _ _
  have hηBox_err : (ηBox / (1 - ηBox)) * KA1 ≤ εStep / 2 := by
    have h1m : 3 / 4 ≤ 1 - ηBox := by linarith
    have hle : ηBox ≤ εStep / (4 * KA1) := min_le_right _ _
    calc (ηBox / (1 - ηBox)) * KA1
        ≤ (ηBox / (3 / 4)) * KA1 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hηBox_pos.le (by norm_num) h1m)
            hKA1_pos.le
      _ ≤ ((εStep / (4 * KA1)) / (3 / 4)) * KA1 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle (by norm_num)) hKA1_pos.le
      _ = εStep / 3 := by field_simp [hKA1_pos.ne']
      _ ≤ εStep / 2 := by linarith
  obtain ⟨rBox, hrBox_pos, hrBox_le, hbox⟩ := exists_flowBox_params h 𝒜 hηBox_pos
  obtain ⟨ρFlow, hρFlow_pos, _, hflow⟩ := exists_chartFlow_deriv_close h 𝒜 t₁ hεFlow_pos
  obtain ⟨δAd, hδAd_pos, hδAd⟩ := exists_chartAdap_uniformContinuous h 𝒜 μ T hεAd_pos
  obtain ⟨δSp_raw, hδSp_raw_pos, hδSp_raw⟩ :=
    exists_chartSplitting_uniformContinuous h 𝒜 hεSp_pos
  let δSp : ℝ := δSp_raw / 2
  have hδSp_pos : 0 < δSp := half_pos hδSp_raw_pos
  have hδSp : ∀ (a : Fin 𝒜.L) (x y : M),
      x ∈ Λ → x ∈ 𝒜.midSet a → y ∈ Λ → y ∈ 𝒜.midSet a → dist x y ≤ δSp →
      ‖chartProjS h 𝒜 a x - chartProjS h 𝒜 a y‖ ≤ εSp ∧
      ‖chartProjU h 𝒜 a x - chartProjU h 𝒜 a y‖ ≤ εSp ∧
      ‖chartProjH h 𝒜 a x - chartProjH h 𝒜 a y‖ ≤ εSp ∧
      ‖chartTimeForm h 𝒜 a x - chartTimeForm h 𝒜 a y‖ ≤ εSp ∧
      ‖chartX 𝒜 X a x - chartX 𝒜 X a y‖ ≤ εSp :=
    fun a x y hx hxm hy hym hle ↦
      hδSp_raw a x y ⟨hx, hxm⟩ ⟨hy, hym⟩ (hle.trans_lt (half_lt_self hδSp_raw_pos))
  obtain ⟨Uiso, hUiso_open, hΛUiso, hUiso_max⟩ := hΛ.2.1
  obtain ⟨εIso, hεIso_pos, hεIso⟩ :=
    exists_thickening_subset_of_isCompact_isOpen h.2.1 hUiso_open hΛUiso
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := exists_uniform_flow_close h (T := 2 * t₁) (by linarith) hεIso_pos
  let Mdom : ℝ := 8 * B1 * B1 * KA1 * KA1 + 8
  have hMdom_pos : 0 < Mdom := by positivity
  let Cs : ℝ := 2 * B1 * KA1 / 𝒜.cDist + 2 * B1 * KA1
  have hCs_pos : 0 < Cs :=
    add_pos (div_pos (mul_pos (mul_pos (by norm_num) hB1_pos) hKA1_pos) 𝒜.cDist_pos)
      (mul_pos (mul_pos (by norm_num) hB1_pos) hKA1_pos)
  let ρEcap : ℝ := min (min (ρFlow / (2 * Mdom)) (rBox / (4 * Mdom)))
    (min (t₀ / (8 * Cs)) (min (ε₀ / (2 * 𝒜.CNorm)) (𝒜.rCh / 4)))
  have hρEcap_pos : 0 < ρEcap :=
    lt_min (lt_min (div_pos hρFlow_pos (by positivity)) (div_pos hrBox_pos (by positivity)))
      (lt_min (div_pos ht₀ (by positivity))
        (lt_min (div_pos hε₀_pos (by positivity)) (div_pos 𝒜.rCh_pos (by norm_num))))
  let ρH : ℝ := cE * ρEcap
  have hρH_pos : 0 < ρH := mul_pos hcE_pos hρEcap_pos
  let δSh : ℝ := min (min (𝒜.δAt / 2) (min δAd δSp))
    (min (𝒜.cDist * ρEcap / 2)
      (min ((1 - θ) * ρH * 𝒜.cDist / (4 * CE * KA1)) (t₀ / (8 * Cs))))
  have hδSh_pos : 0 < δSh :=
    lt_min (lt_min (half_pos 𝒜.δAt_pos) (lt_min hδAd_pos hδSp_pos))
      (lt_min (div_pos (mul_pos 𝒜.cDist_pos hρEcap_pos) (by norm_num))
        (lt_min (div_pos (mul_pos (mul_pos (by linarith) hρH_pos) 𝒜.cDist_pos) (by positivity))
          (div_pos ht₀ (by positivity))))
  let S : ShadowParam h 𝒜 t₀ t₁ := {
    ht₀ := ht₀, ht₀₁ := ht₀₁
    μ := μ, T := T, BCh := BCh, KA := KA, cE := cE, CE := CE
    lam0 := lam0, θ := θ, gap := gap, KA1 := KA1
    εAd := εAd, εSp := εSp, εStep := εStep, εFlow := εFlow
    ηBox := ηBox, rBox := rBox, ρFlow := ρFlow, δAd := δAd, δSp := δSp
    Uiso := Uiso, εIso := εIso, ε₀ := ε₀
    B1 := B1, Mdom := Mdom, Cs := Cs, ρEcap := ρEcap, ρH := ρH, δSh := δSh
    ρDom := 4 * B1 * KA1 * ρEcap
    hμ_pos := hμ_pos, hT_pos := hT_pos, hBCh_pos := hBCh_pos, hKA_pos := hKA_pos
    hcE_pos := hcE_pos, hCE_pos := hCE_pos, hcE_le_CE := hcE_le_CE
    hlam0_eq := rfl, hlam0_pos := hlam0_pos, hlam0_lt1 := hlam0_lt1
    hθ_pos := hθ_pos, hθ_lt1 := hθ_lt1, hgap_eq := rfl, hgap_pos := hgap_pos
    hKA1_eq := rfl, hKA1_pos := hKA1_pos
    hεAd_pos := hεAd_pos, hεAd_le := min_le_left _ _
    hεSp_pos := hεSp_pos, hεSp_le := min_le_left _ _
    hεStep_pos := hεStep_pos, hεStep_le1 := min_le_left _ _, hεStep_le2 := min_le_right _ _
    hεFlow_pos := hεFlow_pos, hεFlow_le1 := min_le_left _ _, hεFlow_le2 := min_le_right _ _
    hηBox_pos := hηBox_pos, hηBox_le := hηBox_le, hηBox_err := hηBox_err
    hrBox_pos := hrBox_pos, hrBox_le := hrBox_le, hρFlow_pos := hρFlow_pos
    hB1_pos := hB1_pos, h1_le_B1 := le_max_right BCh 1, hBCh_le_B1 := le_max_left BCh 1
    hMdom_eq := rfl, hMdom_pos := hMdom_pos, hCs_eq := rfl, hCs_pos := hCs_pos
    hρEcap_pos := hρEcap_pos, hρH_eq := rfl, hρH_pos := hρH_pos
    hδSh_pos := hδSh_pos, hρDom_eq := rfl
    hρE_rBox := (min_le_left _ _).trans (min_le_right _ _)
    hρE_ρFlow := (min_le_left _ _).trans (min_le_left _ _)
    hρE_t₀ := (min_le_right _ _).trans (min_le_left _ _)
    hρE_ε₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    hρE_rCh := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    hδ_δAt := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self 𝒜.δAt_pos)
    hδ_δAd := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    hδ_δSp := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    hδ_cDist := by
      have h1 : δSh ≤ 𝒜.cDist * ρEcap / 2 := (min_le_right _ _).trans (min_le_left _ _)
      rw [div_le_iff₀ 𝒜.cDist_pos]
      linarith
    hδ_t₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    hδ_selfmap := by
      have h1 : δSh ≤ (1 - θ) * ρH * 𝒜.cDist / (4 * CE * KA1) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : δSh * (4 * CE * KA1) ≤ (1 - θ) * ρH * 𝒜.cDist :=
        (le_div_iff₀ (by positivity)).mp h1
      rw [div_mul_eq_mul_div, div_le_iff₀ 𝒜.cDist_pos]
      nlinarith [mul_nonneg hCE_pos.le hKA1_pos.le, hδSh_pos]
    hS_contr := hS_contr, hU_contr := hU_contr
    hBCh := hBCh, hKA := hKA, hnorm_bounds := hnorm_bounds
    hbox := hbox, hflow := hflow, hδAd := hδAd, hδSp := hδSp
    hUiso_max := hUiso_max, hεIso := hεIso, hε₀ := hε₀
  }
  have hMrBox := S.derived_bounds.2.1
  exact ⟨{
    μ := S.μ, T := S.T, cE := S.cE, CE := S.CE, BCh := S.BCh
    rBox := S.rBox, ηBox := S.ηBox, θ := S.θ, ρH := S.ρH, δSh := S.δSh, Cs := S.Cs
    μ_pos := S.hμ_pos, T_pos := S.hT_pos, cE_pos := S.hcE_pos, cE_le_CE := S.hcE_le_CE
    BCh_pos := S.hBCh_pos, rBox_pos := S.hrBox_pos, rBox_le_rCh := S.hrBox_le
    ηBox_pos := S.hηBox_pos, ηBox_le := S.hηBox_le, θ_pos := S.hθ_pos, θ_lt_one := S.hθ_lt1
    ρH_pos := S.hρH_pos, δSh_pos := S.hδSh_pos, δSh_lt_δAt := S.hδ_δAt, Cs_pos := S.hCs_pos
    ρE_le_rBox := by
      rw [show S.ρH / S.cE = S.ρEcap from mul_div_cancel_left₀ S.ρEcap S.hcE_pos.ne']
      have h1M : 1 ≤ S.Mdom := by
        rw [S.hMdom_eq]
        have hpos : 0 ≤ 8 * S.B1 * S.B1 * S.KA1 * S.KA1 := by
          have := S.hB1_pos.le; have := S.hKA1_pos.le; positivity
        linarith
      exact (le_mul_of_one_le_left S.hρEcap_pos.le h1M).trans hMrBox
    norm_bounds := S.hnorm_bounds
    flowBox_params := S.hbox
    step_props := S.step_props
    shadowing := S.shadowing
    shadow_mem_Lambda := S.mem_Lambda
  }⟩

end FlowShadowing

end Dynamics
