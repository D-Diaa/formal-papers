/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.WinklerCao.Defs

import PaperLib.Analysis.NonlinearParabolicRegularity.HodgeIntertwining
import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannInitialTrace
import PaperLib.Analysis.NonlinearParabolicRegularity.WinklerHeatProof

/-!
# Winkler–Cao Homogeneous Neumann Heat-Semigroup Dispersive Estimates

This module formalizes the Winkler (2010, Lemma 1.3) and Cao (2015, Lemma 2.1) `L^q → L^p`
dispersive, gradient-smoothing, gradient-propagator, and divergence-smoothing estimates for the
homogeneous Neumann heat semigroup `e^{tΔ}` on smooth bounded connected Euclidean domains
`Ω ⊆ ℝⁿ` (`n ≥ 2`), directly over canonical `ContinuousLinearMap` families on `MeasureTheory.Lp`
(with zero proxy structures).

It proves the canonical Winkler–Cao dispersive estimates theorem together with its damped,
supercritical Keller–Segel, and `C^0`-core corollaries under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.NonlinearParabolicRegularity.winklerCao_neumannHeat_dispersive_estimates`:
  canonical proved theorem (under standard Lean axioms).
* `PaperLib.Analysis.NonlinearParabolicRegularity.winklerCao_damped_dispersive_estimates`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.winklerCao_kellerSegel_supercritical_bounds`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.winklerCao_c0_core_membership`: derived
  corollaries (under standard Lean axioms).

## References

* M. Winkler, *Aggregation vs. global diffusive behavior in the higher-dimensional Keller-Segel
  model*, J. Differential Equations 248 (2010), 2889–2905, DOI:10.1016/j.jde.2010.02.008.
* X. Cao, *Global bounded solutions of the higher-dimensional Keller-Segel system under smallness
  conditions in optimal spaces*, Discrete Contin. Dyn. Syst. 35 (2015), 1891–1904,
  DOI:10.3934/dcds.2015.35.1891.
-/

public section

noncomputable section

namespace PaperLib.Analysis.NonlinearParabolicRegularity

open Filter MeasureTheory Set Topology
open TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace

/-! ### Canonical Winkler–Cao Dispersive Estimates & Corollaries -/

section WinklerCaoDispersive

private lemma isClassicalNeumannHeatSolution_of_contDiffAt_inner {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h1 : ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Ici (0 : ℝ)))
    (h2 : ∀ z ∈ closure Ω ×ˢ Ioi (0 : ℝ), ContDiffAt ℝ ∞ (Function.uncurry u) z)
    (h3 : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
      deriv (u x) t = Laplacian.laplacian (fun y ↦ u y t) x)
    (h4 : ∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t →
      ∀ ν : EuclideanSpace ℝ (Fin n), HasInwardUnitNormalAt Ω ν x →
        ⟪gradient (fun y ↦ u y t) x, ν⟫_ℝ = 0)
    (h5 : ∀ x ∈ closure Ω, u x 0 = u₀ x) :
    IsClassicalNeumannHeatSolution Ω u₀ u := by
  refine isClassicalNeumannHeatSolution_iff.mpr
    ⟨h1, fun z hz ↦ (h2 z hz).contDiffWithinAt, h3, fun x hx t ht ν hν ↦ ?_, h5⟩
  have hdiff : DifferentiableAt ℝ (fun y ↦ u y t) x :=
    ((h2 (x, t) ⟨frontier_subset_closure hx, ht⟩).comp x
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hray : HasDerivAt (fun r : ℝ ↦ x + r • ν) ν 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add x
  have hfd_at : HasFDerivAt (fun y ↦ u y t)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient (fun y ↦ u y t) x))
      (x + (0 : ℝ) • ν) := by
    simpa using hdiff.hasGradientAt.hasFDerivAt
  have hcomp := hfd_at.comp_hasDerivAt 0 hray
  have hderiv0 :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient (fun y ↦ u y t) x)) ν =
        0 := by
    simpa [InnerProductSpace.toDual_apply_apply] using h4 x hx t ht ν hν
  exact (hcomp.congr_deriv hderiv0).hasDerivWithinAt

/-- **Winkler–Cao dispersive estimates (Winkler 2010, Lemma 1.3; Cao 2015, Lemma 2.1)** under
standard Lean axioms: on every smooth bounded connected Euclidean domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), the
homogeneous Neumann heat semigroup `e^{tΔ}` and its gradient, gradient-propagator, and
divergence-heat operators exist as canonical `ContinuousLinearMap` families on
`MeasureTheory.Lp` satisfying `IsNeumannDispersiveFamily` with strictly positive spectral gap
`λ₁(Ω) > 0`, sharp `L^q → L^p` dispersive and smoothing bounds, weak-gradient intertwining,
Green duality, and classical `C(closure Ω)` and `C¹(closure Ω)` Neumann heat compatibility. -/
theorem winklerCao_neumannHeat_dispersive_estimates {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ (lam₁ k₁ k₂ k₃ k₄ : ℝ)
      (heatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
        Lp ℝ q (volume.restrict Ω) →L[ℝ] Lp ℝ p (volume.restrict Ω))
      (gradHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
        Lp ℝ q (volume.restrict Ω) →L[ℝ]
          Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω))
      (gradPropOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
        Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω) →L[ℝ]
          Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω))
      (divHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
        Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω) →L[ℝ]
          Lp ℝ p (volume.restrict Ω)),
      IsNeumannDispersiveFamily Ω lam₁ k₁ k₂ k₃ k₄ heatOp gradHeatOp gradPropOp divHeatOp := by
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, hρ_neg, hρ_fr⟩ :=
    exists_globalSmoothDefiningFunction hn hΩ.isSmoothBoundedDomain
  let Ωo : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ.isOpen⟩
  have hρ_norm : ∀ x ∈ frontier (Ωo : Set (EuclideanSpace ℝ (Fin n))), ‖gradient ρ x‖ = 1 :=
    fun x hx ↦ (hρ_fr x hx).1
  obtain ⟨S⟩ := exists_neumannEigenbasis hn (Ω := Ωo) hΩ hρ_cd hρ_pos hρ_zero hρ_norm
  obtain ⟨H⟩ := exists_hodgeEigenbasis hn (Ω := Ωo) hΩ.isSmoothBoundedDomain
    hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  obtain ⟨lam₁, k₁, k₂, k₃, k₄, hlam₁, hk₁, hk₂, hk₃, hk₄,
    hc1, hc2, hc3, hc4, hc5a, hc5b, hc6⟩ :=
    exists_winklerCao_norm_bounds S H hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  refine ⟨lam₁, k₁, k₂, k₃, k₄, neumannHeatOp S, neumannGradHeatOp S, hodgeGradPropOp H,
    neumannDivHeatOp S,
    { measurableSet := hΩ.isOpen.measurableSet
      isBounded := hΩ.isBounded
      scalar := ⟨hlam₁, hk₁,
        ⟨fun p _ _ ↦ (hc2 p).1,
          fun p q r _ _ _ _ _ _ _ _ ht hs ↦ neumannHeatOp_comp_add S p q r ht hs⟩,
        hc1, fun p _ _ ht w hw ↦ (hc2 p).2 ht w hw⟩
      gradHeat := ⟨hk₂, hc3⟩
      gradProp := ⟨hk₃,
        ⟨fun p _ hp ↦ hc5a p hp.1 hp.2,
          fun p q r _ _ _ _ _ _ _ _ ht hs ↦ hodgeGradPropOp_comp_add H p q r ht hs⟩,
        hc4, hc5b, fun p _ _ _ _ ht u₀ hu₀ hu₀_diff hu₀_grad ↦
          hodgeGradPropOp_gradient_eq_neumannGradHeatOp S H
            hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm p ht hu₀ hu₀_diff hu₀_grad
            (coeFn_continuousOnClosureToLp hΩ.isOpen.measurableSet hΩ.isBounded p hu₀)
            (coeFn_continuousOnClosureVecToLp hΩ.isOpen.measurableSet hΩ.isBounded p hu₀_grad)⟩
      divHeat := ⟨hk₄, hc6, fun q p q' p' _ _ _ _ _ _ _ _ _ ht W φ ↦
        integral_neumannDivHeatOp_mul_eq_neg_inner_gradHeatOp S q p q' p' ht W φ⟩
      compat := ⟨?_, ?_⟩ }⟩
  · intro u₀ hu₀
    obtain ⟨u, h1, h2, h3, h4, h5, hcompat⟩ :=
      exists_classical_neumannHeat_of_continuousOn S hρ_cd hρ_pos hρ_zero hρ_neg hρ_fr hu₀
    exact ⟨u, isClassicalNeumannHeatSolution_of_contDiffAt_inner h1 h2 h3 h4 h5,
      fun q p _ _ hqp _ ht ↦ hcompat q p hqp ht _
        (coeFn_continuousOnClosureToLp hΩ.isOpen.measurableSet hΩ.isBounded q hu₀)⟩
  · intro u₀ hu₀ hu₀_diff hu₀_grad hu₀_nc
    obtain ⟨u, h1, h2, h3, h4, h5, hgrad_cont, hcompat⟩ :=
      exists_classical_neumannHeat_gradContinuousOn S H
        hρ_cd hρ_pos hρ_zero hρ_neg hρ_fr hu₀ hu₀_diff hu₀_grad hu₀_nc
    exact ⟨u, isClassicalNeumannHeatSolution_of_contDiffAt_inner h1 h2 h3 h4 h5, hgrad_cont,
      fun q p _ _ hqp _ ht ↦ hcompat q p hqp ht _
        (coeFn_continuousOnClosureToLp hΩ.isOpen.measurableSet hΩ.isBounded q hu₀)⟩

private lemma norm_exp_smul_le_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {A B lam₁ γ t : ℝ} (h : ‖x‖ ≤ A * Real.exp (-lam₁ * t) * B) :
    ‖Real.exp (-γ * t) • x‖ ≤ A * Real.exp (-(lam₁ + γ) * t) * B := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    Real.exp (-γ * t) * ‖x‖ ≤ Real.exp (-γ * t) * (A * Real.exp (-lam₁ * t) * B) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = A * (Real.exp (-lam₁ * t) * Real.exp (-γ * t)) * B := by ring
    _ = A * Real.exp (-(lam₁ + γ) * t) * B := by rw [← Real.exp_add]; congr 3; ring

/-- Damped Winkler–Cao dispersive estimates: for any damping rate `γ : ℝ`, multiplying all four
homogeneous Neumann heat operator families by `exp (-γ * t)` shifts the exponential decay rate
from `lam₁` to `lam₁ + γ`. -/
theorem winklerCao_damped_dispersive_estimates {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothConnectedDomain Ω) (γ : ℝ) :
    ∃ (lam₁ k₁ k₂ k₃ k₄ : ℝ)
      (heatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
        Lp ℝ q (volume.restrict Ω) →L[ℝ] Lp ℝ p (volume.restrict Ω))
      (gradHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
        Lp ℝ q (volume.restrict Ω) →L[ℝ]
          Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω))
      (gradPropOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
        Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω) →L[ℝ]
          Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω))
      (divHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
        Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω) →L[ℝ]
          Lp ℝ p (volume.restrict Ω)),
      IsNeumannDispersiveFamily Ω lam₁ k₁ k₂ k₃ k₄
          heatOp gradHeatOp gradPropOp divHeatOp ∧
      (∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p →
        ∀ {t : ℝ}, 0 < t → ∀ w : Lp ℝ q (volume.restrict Ω), ∫ x in Ω, w x = 0 →
          ‖Real.exp (-γ * t) • heatOp q p t w‖ ≤
            k₁ * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
              Real.exp (-(lam₁ + γ) * t) * ‖w‖) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], ∀ {t : ℝ}, 0 ≤ t →
        ∀ w : Lp ℝ p (volume.restrict Ω), ∫ x in Ω, w x = 0 →
          ‖Real.exp (-γ * t) • heatOp p p t w‖ ≤
            k₁ * Real.exp (-(lam₁ + γ) * t) * ‖w‖) ∧
      (∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p →
        ∀ {t : ℝ}, 0 < t → ∀ w : Lp ℝ q (volume.restrict Ω),
          ‖Real.exp (-γ * t) • gradHeatOp q p t w‖ ≤
            k₂ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
              Real.exp (-(lam₁ + γ) * t) * ‖w‖) ∧
      (∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], 2 ≤ q → q ≤ p → p < ⊤ →
        ∀ {t : ℝ}, 0 < t → ∀ V : Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω),
          ‖Real.exp (-γ * t) • gradPropOp q p t V‖ ≤
            k₃ * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
              Real.exp (-(lam₁ + γ) * t) * ‖V‖) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 ≤ p → p < ⊤ → ∀ {t : ℝ}, 0 ≤ t →
        ∀ V : Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω),
          ‖Real.exp (-γ * t) • gradPropOp p p t V‖ ≤
            k₃ * Real.exp (-(lam₁ + γ) * t) * ‖V‖) ∧
      (∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], 1 < q → q ≤ p →
        ∀ {t : ℝ}, 0 < t → ∀ W : Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω),
          ‖Real.exp (-γ * t) • divHeatOp q p t W‖ ≤
            k₄ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
              Real.exp (-(lam₁ + γ) * t) * ‖W‖) := by
  obtain ⟨lam₁, k₁, k₂, k₃, k₄, heatOp, gradHeatOp, gradPropOp, divHeatOp, hfam⟩ :=
    winklerCao_neumannHeat_dispersive_estimates hn hΩ
  exact ⟨lam₁, k₁, k₂, k₃, k₄, heatOp, gradHeatOp, gradPropOp, divHeatOp, hfam,
    fun _ _ _ _ hqp _ ht _ hw ↦ norm_exp_smul_le_of_le (hfam.norm_heatOp_le hqp ht hw),
    fun _ _ _ ht _ hw ↦ norm_exp_smul_le_of_le (hfam.norm_heatOp_self_le ht hw),
    fun _ _ _ _ hqp _ ht w ↦ norm_exp_smul_le_of_le (hfam.norm_gradHeatOp_le hqp ht w),
    fun _ _ _ _ hq2 hqp hpt _ ht V ↦
      norm_exp_smul_le_of_le (hfam.norm_gradPropOp_le hq2 hqp hpt ht V),
    fun _ _ hp2 hpt _ ht V ↦
      norm_exp_smul_le_of_le (hfam.norm_gradPropOp_self_le hp2 hpt ht V),
    fun _ _ _ _ hq hqp _ ht W ↦ norm_exp_smul_le_of_le (hfam.norm_divHeatOp_le hq hqp ht W)⟩

/-- Supercritical Keller–Segel smoothing corollary: for any `p₀ > 3` and damping rate
`γ : ℝ`, both the `L^{p₀/3} → L^{p₀/2}` damped divergence-heat operator and the
`L^{p₀/2} → L^{p₀}` damped gradient-heat operator share the common temporal singularity
`t ^ (-smoothingExponent n p₀)`. -/
theorem winklerCao_kellerSegel_supercritical_bounds {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothConnectedDomain Ω) (γ : ℝ)
    {p₀ : ℝ} (hp₀ : 3 < p₀)
    [Fact (1 ≤ ENNReal.ofReal (p₀ / 3))] [Fact (1 ≤ ENNReal.ofReal (p₀ / 2))]
    [Fact (1 ≤ ENNReal.ofReal p₀)] :
    ∃ (lam₁ k₁ k₂ k₃ k₄ : ℝ)
      (heatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
        Lp ℝ q (volume.restrict Ω) →L[ℝ] Lp ℝ p (volume.restrict Ω))
      (gradHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
        Lp ℝ q (volume.restrict Ω) →L[ℝ]
          Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω))
      (gradPropOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
        Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω) →L[ℝ]
          Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω))
      (divHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
        Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω) →L[ℝ]
          Lp ℝ p (volume.restrict Ω)),
      IsNeumannDispersiveFamily Ω lam₁ k₁ k₂ k₃ k₄
          heatOp gradHeatOp gradPropOp divHeatOp ∧
      (∀ {t : ℝ}, 0 < t →
        ∀ W : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal (p₀ / 3)) (volume.restrict Ω),
          ‖Real.exp (-γ * t) •
              divHeatOp (ENNReal.ofReal (p₀ / 3)) (ENNReal.ofReal (p₀ / 2)) t W‖ ≤
            k₄ * (1 + t ^ (-smoothingExponent n p₀)) *
              Real.exp (-(lam₁ + γ) * t) * ‖W‖) ∧
      (∀ {t : ℝ}, 0 < t →
        ∀ w : Lp ℝ (ENNReal.ofReal (p₀ / 2)) (volume.restrict Ω),
          ‖Real.exp (-γ * t) •
              gradHeatOp (ENNReal.ofReal (p₀ / 2)) (ENNReal.ofReal p₀) t w‖ ≤
            k₂ * (1 + t ^ (-smoothingExponent n p₀)) *
              Real.exp (-(lam₁ + γ) * t) * ‖w‖) := by
  obtain ⟨lam₁, k₁, k₂, k₃, k₄, heatOp, gradHeatOp, gradPropOp, divHeatOp, hfam,
    -, -, hgrad, -, -, hdiv⟩ := winklerCao_damped_dispersive_estimates hn hΩ γ
  have hp_pos : 0 < p₀ := by linarith
  have h1_lt : (1 : ℝ≥0∞) < ENNReal.ofReal (p₀ / 3) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have h32 : ENNReal.ofReal (p₀ / 3) ≤ ENNReal.ofReal (p₀ / 2) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have h21 : ENNReal.ofReal (p₀ / 2) ≤ ENNReal.ofReal p₀ :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hexp1 : -1 / 2 - (n : ℝ) / 2 *
      ((ENNReal.ofReal (p₀ / 3)).toReal⁻¹ - (ENNReal.ofReal (p₀ / 2)).toReal⁻¹) =
      -smoothingExponent n p₀ := by
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
      smoothingExponent_def]; field_simp [hp_pos.ne']; ring
  have hexp2 : -1 / 2 - (n : ℝ) / 2 *
      ((ENNReal.ofReal (p₀ / 2)).toReal⁻¹ - (ENNReal.ofReal p₀).toReal⁻¹) =
      -smoothingExponent n p₀ := by
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hp_pos.le,
      smoothingExponent_def]; field_simp [hp_pos.ne']; ring
  refine ⟨lam₁, k₁, k₂, k₃, k₄, heatOp, gradHeatOp, gradPropOp, divHeatOp, hfam,
    fun ht W ↦ ?_, fun ht w ↦ ?_⟩
  · simpa only [hexp1] using
      hdiv (ENNReal.ofReal (p₀ / 3)) (ENNReal.ofReal (p₀ / 2)) h1_lt h32 ht W
  · simpa only [hexp2] using
      hgrad (ENNReal.ofReal (p₀ / 2)) (ENNReal.ofReal p₀) h21 ht w

/-- `C^0`-core membership corollary: on every smooth bounded connected domain `Ω ⊆ ℝⁿ` (`n ≥ 2`),
the Winkler–Cao semigroup converges strongly as `t → 0⁺` to `[u₀]_r` in `L^r(Ω)` (`1 ≤ r ≤ ∞`)
for every `u₀ ∈ C(closure Ω)`, and its gradient propagator converges strongly as `t → 0⁺` to
`[∇u₀]_p` in `L^p(Ω; ℝⁿ)` (`2 ≤ p < ∞`) for every Neumann-compatible `u₀ ∈ C¹(closure Ω)`. -/
theorem winklerCao_c0_core_membership {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ (lam₁ k₁ k₂ k₃ k₄ : ℝ)
      (heatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
        Lp ℝ q (volume.restrict Ω) →L[ℝ] Lp ℝ p (volume.restrict Ω))
      (gradHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
        Lp ℝ q (volume.restrict Ω) →L[ℝ]
          Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω))
      (gradPropOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
        Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω) →L[ℝ]
          Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω))
      (divHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
        Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω) →L[ℝ]
          Lp ℝ p (volume.restrict Ω)),
      IsNeumannDispersiveFamily Ω lam₁ k₁ k₂ k₃ k₄
          heatOp gradHeatOp gradPropOp divHeatOp ∧
      (∀ (r : ℝ≥0∞) [Fact (1 ≤ r)] (u₀ : EuclideanSpace ℝ (Fin n) → ℝ),
        ContinuousOn u₀ (closure Ω) →
        Tendsto (fun t ↦ heatOp r r t (continuousOnClosureToLp Ω r u₀))
          (𝓝[>] 0) (𝓝 (continuousOnClosureToLp Ω r u₀))) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 ≤ p → p < ⊤ →
        ∀ u₀ : EuclideanSpace ℝ (Fin n) → ℝ,
          ContinuousOn u₀ (closure Ω) → DifferentiableOn ℝ u₀ Ω →
          ContinuousOn (gradient u₀) (closure Ω) →
          (∀ x ∈ frontier Ω, ∀ ν : EuclideanSpace ℝ (Fin n), HasInwardUnitNormalAt Ω ν x →
            inner ℝ (gradient u₀ x) ν = 0) →
          Tendsto (fun t ↦ gradPropOp p p t (continuousOnClosureVecToLp Ω p (gradient u₀)))
            (𝓝[>] 0) (𝓝 (continuousOnClosureVecToLp Ω p (gradient u₀)))) := by
  obtain ⟨lam₁, k₁, k₂, k₃, k₄, heatOp, gradHeatOp, gradPropOp, divHeatOp, hfam⟩ :=
    winklerCao_neumannHeat_dispersive_estimates hn hΩ
  exact ⟨lam₁, k₁, k₂, k₃, k₄, heatOp, gradHeatOp, gradPropOp, divHeatOp, hfam,
    fun r _ u₀ hu₀ ↦ tendsto_heatOp_zero_of_isNeumannDispersiveFamily hfam r hu₀,
    fun p _ hp2 hpt u₀ hu₀ hu₀_diff hu₀_grad hu₀_nc ↦
      tendsto_gradPropOp_zero_of_isNeumannDispersiveFamily
        hΩ.isOpen hfam p hp2 hpt hu₀ hu₀_diff hu₀_grad hu₀_nc⟩

end WinklerCaoDispersive

end PaperLib.Analysis.NonlinearParabolicRegularity

end
