/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.AccretiveSum.Basic
public import PaperLib.Analysis.Semigroups.WeightedEvolution.WeightedLp
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import PaperLib.Analysis.UnboundedOperator.AccretiveSum.Relation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Module.LinearPMap
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.Sobolev.WeakDeriv.GelfandTriple
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Exponentially Weighted Time Derivative $\partial_0$ on $L_{2,\rho}(\mathbb{R}; H)$

This module constructs and analyzes the time-derivative operator
$\partial_0 : H_\rho^1(\mathbb{R}; H) \subseteq L_{2,\rho}(\mathbb{R}; H) \to
L_{2,\rho}(\mathbb{R}; H)$
for an arbitrary real weight $\rho \in \mathbb{R}$ and arbitrary real Hilbert space $H$,
proved under standard Lean axioms:

1. **Definition via weak Lebesgue differentiation**: `timeDerivDomain ρ H` is the submodule of
   `u : WeightedL2 ρ H` admitting a weak derivative `v : WeightedL2 ρ H` with respect to Lebesgue
   measure (`TauCeti.HasWeakLineDerivOn volume ⊤ u v 1`), and `timeDeriv ρ H` maps `u ↦ v`.
2. **Domain density and closedness**: test functions `testFunWeightedL2 ρ H φ` lie in
   `timeDerivDomain ρ H` with `timeDeriv ρ H φ = φ'`, whence `timeDeriv ρ H` is densely defined;
   and `timeDeriv ρ H` is closed.
3. **Unitary conjugation, integration by parts, and real part**: `weightedL2ToUnweighted ρ H`
   conjugates `∂₀` to `∂_t + ρ I` on `Lp H 2 volume`, whose representatives vanish at `±∞`.
   Integrating by parts yields `⟪∂₀ u, v⟫ + ⟪u, ∂₀ v⟫ = 2ρ ⟪u, v⟫` and `⟪∂₀ u, u⟫ = ρ ‖u‖²`.
4. **Exact adjoint and m-accretivity**: for every `ρ : ℝ`,
   `(timeDeriv ρ H)† = -timeDeriv ρ H + 2ρ I`. For every `c ≤ ρ`, `(timeDeriv ρ H).subScalar c`
   is m-accretive; in particular `timeDeriv ρ H` is m-accretive for `ρ ≥ 0`, with resolvent bound
   `‖(lam I + ∂₀)⁻¹‖ ≤ (lam + ρ)⁻¹` for `lam > -ρ` and
   `‖(I + ε ∂₀)⁻¹‖ ≤ (1 + ε ρ)⁻¹` for `ε > 0`, `1 + ε ρ > 0`.

## Main definitions

* `PaperLib.WeightedEvolution.timeDerivDomain`, `PaperLib.WeightedEvolution.timeDeriv`.

## Main results

* `PaperLib.WeightedEvolution.mem_timeDerivDomain_iff`,
  `PaperLib.WeightedEvolution.mem_timeDeriv_domain_iff`,
  `PaperLib.WeightedEvolution.hasWeakLineDerivOn_timeDeriv`,
  `PaperLib.WeightedEvolution.timeDeriv_eq_of_hasWeakLineDerivOn`.
* `PaperLib.WeightedEvolution.testFunWeightedL2_mem_timeDeriv_domain`,
  `PaperLib.WeightedEvolution.timeDeriv_testFunWeightedL2`,
  `PaperLib.WeightedEvolution.dense_domain_timeDeriv`,
  `PaperLib.WeightedEvolution.isClosed_timeDeriv`.
* `PaperLib.WeightedEvolution.hasWeakLineDerivOn_weightedL2ToUnweighted_iff`,
  `PaperLib.WeightedEvolution.inner_timeDeriv_add_inner`,
  `PaperLib.WeightedEvolution.inner_timeDeriv_self`,
  `PaperLib.WeightedEvolution.inner_self_timeDeriv`,
  `PaperLib.WeightedEvolution.adjoint_timeDeriv_eq`.
* `PaperLib.WeightedEvolution.isMAccretive_timeDeriv_subScalar`,
  `PaperLib.WeightedEvolution.isMAccretive_timeDeriv`,
  `PaperLib.WeightedEvolution.neg_mem_resolventSet_timeDeriv`,
  `PaperLib.WeightedEvolution.norm_resolvent_neg_timeDeriv_le`,
  `PaperLib.WeightedEvolution.norm_invAddSmul_timeDeriv_le`.

## References

* R. Picard, *A structural observation for linear material laws in classical mathematical physics*,
  Math. Methods Appl. Sci. **32** (2009), no. 14, 1768–1803, `doi:10.1002/mma.1110`.
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Springer, 2000, `doi:10.1007/b97696`.
* K.-J. Engel and R. Nagel, *One-parameter semigroups for linear evolution equations*,
  Semigroup Forum **63** (2001), 278–280, `doi:10.1007/s002330010042`.
* T. Kato, *Nonlinear semigroups and evolution equations*,
  J. Math. Soc. Japan **19** (1967), no. 4, 508–520, `doi:10.2969/jmsj/01940508`.
* J. Prüss, *Evolutionary Integral Equations and Applications*, Birkhäuser, 1993,
  `doi:10.1007/978-3-0348-8570-6`.
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace LinearPMap Distributions Topology

namespace PaperLib.WeightedEvolution

section DefinitionAndBasic

private theorem eq_of_hasWeakLineDerivOn {ρ : ℝ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {u v₁ v₂ : ℝ → H}
    (h₁ : TauCeti.HasWeakLineDerivOn volume ⊤ u v₁ 1)
    (h₂ : TauCeti.HasWeakLineDerivOn volume ⊤ u v₂ 1) :
    v₁ =ᵐ[expWeightMeasure ρ] v₂ := by
  have hae : v₁ =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] v₂ := h₁.ae_eq h₂
  rw [Opens.coe_top, Measure.restrict_univ] at hae
  exact (expWeightMeasure_absolutelyContinuous_volume ρ).ae_eq hae

/-- Domain `H¹_ρ(ℝ; H)` of the exponentially weighted time derivative `timeDeriv ρ H`, consisting
of elements `u ∈ WeightedL2 ρ H` possessing a weak Lebesgue derivative `v ∈ WeightedL2 ρ H`. -/
def timeDerivDomain (ρ : ℝ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : Submodule ℝ (WeightedL2 ρ H) where
  carrier := { u : WeightedL2 ρ H | ∃ v : WeightedL2 ρ H,
    TauCeti.HasWeakLineDerivOn volume ⊤ (u : ℝ → H) (v : ℝ → H) 1 }
  zero_mem' := by
    refine ⟨0, (TauCeti.hasWeakLineDerivOn_zero (μ := volume) (Ω := ⊤) (F := H) (v := 1)).congr_ae
      ?_ |>.congr_ae_deriv ?_⟩
    · exact ae_restrict_of_ae ((volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq
        (Lp.coeFn_zero H 2 (expWeightMeasure ρ))).symm
    · exact ae_restrict_of_ae ((volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq
        (Lp.coeFn_zero H 2 (expWeightMeasure ρ))).symm
  add_mem' := by
    rintro u₁ u₂ ⟨v₁, h₁⟩ ⟨v₂, h₂⟩
    refine ⟨v₁ + v₂, ?_⟩
    have hadd := h₁.add h₂
    refine (hadd.congr_ae ?_).congr_ae_deriv ?_
    · exact ae_restrict_of_ae ((volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq
        (Lp.coeFn_add u₁ u₂)).symm
    · exact ae_restrict_of_ae ((volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq
        (Lp.coeFn_add v₁ v₂)).symm
  smul_mem' := by
    rintro c u ⟨v, h⟩
    refine ⟨c • v, ?_⟩
    have hsmul := h.const_smul c
    refine (hsmul.congr_ae ?_).congr_ae_deriv ?_
    · exact ae_restrict_of_ae ((volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq
        (Lp.coeFn_smul c u)).symm
    · exact ae_restrict_of_ae ((volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq
        (Lp.coeFn_smul c v)).symm

/-- Membership characterization for `timeDerivDomain`. -/
theorem mem_timeDerivDomain_iff {ρ : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (u : WeightedL2 ρ H) :
    u ∈ timeDerivDomain ρ H ↔ ∃ v : WeightedL2 ρ H,
      TauCeti.HasWeakLineDerivOn volume ⊤ (u : ℝ → H) (v : ℝ → H) 1 := Iff.rfl

/-- The exponentially weighted time derivative `∂₀ : H¹_ρ(ℝ; H) ⊆ WeightedL2 ρ H → WeightedL2 ρ H`.
-/
def timeDeriv (ρ : ℝ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : WeightedL2 ρ H →ₗ.[ℝ] WeightedL2 ρ H where
  domain := timeDerivDomain ρ H
  toFun :=
    { toFun := fun u ↦ u.2.choose
      map_add' := fun u₁ u₂ ↦ by
        apply Lp.ext
        have hsum : TauCeti.HasWeakLineDerivOn volume ⊤
            ((u₁ + u₂ : WeightedL2 ρ H) : ℝ → H)
            ((u₁.2.choose + u₂.2.choose : WeightedL2 ρ H) : ℝ → H) 1 := by
          refine ((u₁.2.choose_spec.add u₂.2.choose_spec).congr_ae ?_).congr_ae_deriv ?_
          · exact ae_restrict_of_ae ((volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq
              (Lp.coeFn_add u₁.1 u₂.1)).symm
          · exact ae_restrict_of_ae ((volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq
              (Lp.coeFn_add u₁.2.choose u₂.2.choose)).symm
        exact eq_of_hasWeakLineDerivOn (u₁ + u₂).2.choose_spec hsum
      map_smul' := fun c u ↦ by
        apply Lp.ext
        have hsmul : TauCeti.HasWeakLineDerivOn volume ⊤
            ((c • u : WeightedL2 ρ H) : ℝ → H)
            ((c • u.2.choose : WeightedL2 ρ H) : ℝ → H) 1 := by
          refine ((u.2.choose_spec.const_smul c).congr_ae ?_).congr_ae_deriv ?_
          · exact ae_restrict_of_ae ((volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq
              (Lp.coeFn_smul c u.1)).symm
          · exact ae_restrict_of_ae ((volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq
              (Lp.coeFn_smul c u.2.choose)).symm
        exact eq_of_hasWeakLineDerivOn (c • u).2.choose_spec hsmul }

/-- Domain characterization for `timeDeriv ρ H`. -/
theorem mem_timeDeriv_domain_iff {ρ : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (u : WeightedL2 ρ H) :
    u ∈ (timeDeriv ρ H).domain ↔ ∃ v : WeightedL2 ρ H,
      TauCeti.HasWeakLineDerivOn volume ⊤ (u : ℝ → H) (v : ℝ → H) 1 := Iff.rfl

/-- `timeDeriv ρ H u` is a weak Lebesgue derivative of `u`. -/
theorem hasWeakLineDerivOn_timeDeriv {ρ : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (u : (timeDeriv ρ H).domain) :
    TauCeti.HasWeakLineDerivOn volume ⊤ ((u : WeightedL2 ρ H) : ℝ → H)
      ((timeDeriv ρ H u : WeightedL2 ρ H) : ℝ → H) 1 :=
  u.2.choose_spec

/-- Uniqueness characterization: any `v : WeightedL2 ρ H` serving as a weak derivative of `u`
places `u` in `(timeDeriv ρ H).domain` with `timeDeriv ρ H ⟨u, _⟩ = v`. -/
theorem timeDeriv_eq_of_hasWeakLineDerivOn {ρ : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {u v : WeightedL2 ρ H}
    (h : TauCeti.HasWeakLineDerivOn volume ⊤ (u : ℝ → H) (v : ℝ → H) 1) :
    ∃ hu : u ∈ (timeDeriv ρ H).domain, timeDeriv ρ H ⟨u, hu⟩ = v :=
  ⟨⟨v, h⟩, Lp.ext (eq_of_hasWeakLineDerivOn (⟨v, h⟩ : u ∈ (timeDeriv ρ H).domain).choose_spec h)⟩

/-- Every test function `φ : 𝓓(⊤, H)` lies in `(timeDeriv ρ H).domain`, with weak time
derivative given by `TestFunction.lineDerivCLM ℝ 1 φ`. -/
theorem testFunWeightedL2_mem_timeDeriv_domain {ρ : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (φ : 𝓓((⊤ : Opens ℝ), H)) :
    testFunWeightedL2 ρ H φ ∈ (timeDeriv ρ H).domain := by
  refine ⟨testFunWeightedL2 ρ H (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ 1 φ), ?_⟩
  have hcl : TauCeti.HasWeakLineDerivOn volume ⊤ (φ : ℝ → H)
      (fun t ↦ lineDeriv ℝ (φ : ℝ → H) t 1) 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (φ.continuous.locallyIntegrable.locallyIntegrableOn _) ?_ fun t _ ↦ ?_
    · have hc : Continuous fun t ↦ lineDeriv ℝ (φ : ℝ → H) t 1 := by
        have hderiv : (fun t ↦ lineDeriv ℝ (φ : ℝ → H) t 1) =
            fun t ↦ fderiv ℝ (φ : ℝ → H) t 1 := funext fun t ↦ by
          rw [((φ.contDiff.differentiable (by simp)) t).lineDeriv_eq_fderiv]
        rw [hderiv]
        exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
      exact hc.locallyIntegrable.locallyIntegrableOn _
    · exact ((φ.contDiff.differentiable (by simp)) t).lineDifferentiableAt.hasLineDerivAt
  have hcoe : (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ 1 φ : ℝ → H) =
      fun t ↦ lineDeriv ℝ (φ : ℝ → H) t 1 := funext fun t ↦ by
    exact TestFunction.lineDerivCLM_apply_of_le (le_refl ⊤)
  refine (hcl.congr_ae ?_).congr_ae_deriv ?_
  · exact ae_restrict_of_ae (coeFn_testFunWeightedL2 ρ φ).symm
  · rw [← hcoe]
    exact ae_restrict_of_ae (coeFn_testFunWeightedL2 ρ _).symm

/-- Evaluation of `timeDeriv ρ H` on a test function `φ : 𝓓(⊤, H)`. -/
theorem timeDeriv_testFunWeightedL2 {ρ : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (φ : 𝓓((⊤ : Opens ℝ), H)) :
    timeDeriv ρ H ⟨testFunWeightedL2 ρ H φ, testFunWeightedL2_mem_timeDeriv_domain φ⟩ =
      testFunWeightedL2 ρ H (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ 1 φ) := by
  have hmem := testFunWeightedL2_mem_timeDeriv_domain (ρ := ρ) φ
  have h1 := hasWeakLineDerivOn_timeDeriv (ρ := ρ) ⟨testFunWeightedL2 ρ H φ, hmem⟩
  have h2 : TauCeti.HasWeakLineDerivOn volume ⊤ (testFunWeightedL2 ρ H φ : ℝ → H)
      (testFunWeightedL2 ρ H (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ 1 φ) : ℝ → H) 1 := by
    have hcl : TauCeti.HasWeakLineDerivOn volume ⊤ (φ : ℝ → H)
        (fun t ↦ lineDeriv ℝ (φ : ℝ → H) t 1) 1 := by
      refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        (φ.continuous.locallyIntegrable.locallyIntegrableOn _) ?_ fun t _ ↦ ?_
      · have hc : Continuous fun t ↦ lineDeriv ℝ (φ : ℝ → H) t 1 := by
          have hderiv : (fun t ↦ lineDeriv ℝ (φ : ℝ → H) t 1) =
              fun t ↦ fderiv ℝ (φ : ℝ → H) t 1 := funext fun t ↦ by
            rw [((φ.contDiff.differentiable (by simp)) t).lineDeriv_eq_fderiv]
          rw [hderiv]
          exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
        exact hc.locallyIntegrable.locallyIntegrableOn _
      · exact ((φ.contDiff.differentiable (by simp)) t).lineDifferentiableAt.hasLineDerivAt
    have hcoe : (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ 1 φ : ℝ → H) =
        fun t ↦ lineDeriv ℝ (φ : ℝ → H) t 1 := funext fun t ↦
      TestFunction.lineDerivCLM_apply_of_le (le_refl ⊤)
    refine (hcl.congr_ae ?_).congr_ae_deriv ?_
    · exact ae_restrict_of_ae (coeFn_testFunWeightedL2 ρ φ).symm
    · rw [← hcoe]
      exact ae_restrict_of_ae (coeFn_testFunWeightedL2 ρ _).symm
  exact Lp.ext (eq_of_hasWeakLineDerivOn h1 h2)

/-- `timeDeriv ρ H` is densely defined for every `ρ : ℝ` and real Hilbert space `H`. -/
theorem dense_domain_timeDeriv (ρ : ℝ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    Dense ((timeDeriv ρ H).domain : Set (WeightedL2 ρ H)) := by
  refine (denseRange_testFunWeightedL2 ρ H).mono ?_
  rintro _ ⟨φ, rfl⟩
  exact testFunWeightedL2_mem_timeDeriv_domain φ

private theorem inner_testFunWeightedL2_tensor_exp {ρ : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (u : WeightedL2 ρ H)
    (η : 𝓓((⊤ : Opens ℝ), ℝ)) (y : H) :
    ⟪u, testFunWeightedL2 ρ H
        (tensorTestFun (TestFunction.smulLeftCLM (contDiff_exp_mul (2 * ρ)) η) y)⟫_ℝ =
      ⟪∫ t : ℝ, (η t) • (u : ℝ → H) t ∂volume, y⟫_ℝ := by
  let ψ := TestFunction.smulLeftCLM (contDiff_exp_mul (2 * ρ)) η
  have hloc : LocallyIntegrable (u : ℝ → H) volume :=
    locallyIntegrable_of_memLp_expWeightMeasure ρ (Lp.memLp u)
  have hint : Integrable (fun t : ℝ ↦ (η t) • (u : ℝ → H) t) volume :=
    η.integrable_smul (hloc.locallyIntegrableOn _)
  rw [WeightedL2.inner_eq_integral_volume, real_inner_comm y _, ← innerSL_apply_apply ℝ y,
    ← ContinuousLinearMap.integral_comp_comm (innerSL ℝ y) hint]
  refine integral_congr_ae ?_
  filter_upwards [(coeFn_testFunWeightedL2 ρ (tensorTestFun ψ y))] with t ht
  rw [ht, tensorTestFun_apply, innerSL_apply_apply]
  have hψ : ψ t = Real.exp (2 * ρ * t) * η t := by
    simp only [ψ, TestFunction.smulLeftCLM_apply, smul_eq_mul]
  rw [hψ, real_inner_smul_right, real_inner_smul_right, real_inner_comm (u t) y,
    ← mul_assoc, ← mul_assoc, ← Real.exp_add]
  have hexp0 : -2 * ρ * t + 2 * ρ * t = 0 := by ring
  rw [hexp0, Real.exp_zero, one_mul, mul_comm]

/-- `timeDeriv ρ H` is a closed operator on `WeightedL2 ρ H`. -/
theorem isClosed_timeDeriv (ρ : ℝ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    (timeDeriv ρ H).IsClosed := by
  rw [LinearPMap.IsClosed]
  let Φ : 𝓓((⊤ : Opens ℝ), ℝ) → H → (WeightedL2 ρ H × WeightedL2 ρ H) →L[ℝ] ℝ := fun φ y ↦
    (innerSL ℝ (testFunWeightedL2 ρ H (tensorTestFun
      (TestFunction.smulLeftCLM (contDiff_exp_mul (2 * ρ))
        (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ 1 φ)) y))).comp
        (ContinuousLinearMap.fst ℝ (WeightedL2 ρ H) (WeightedL2 ρ H)) +
      (innerSL ℝ (testFunWeightedL2 ρ H (tensorTestFun
        (TestFunction.smulLeftCLM (contDiff_exp_mul (2 * ρ)) φ) y))).comp
          (ContinuousLinearMap.snd ℝ (WeightedL2 ρ H) (WeightedL2 ρ H))
  have hgraph : ((timeDeriv ρ H).graph : Set (WeightedL2 ρ H × WeightedL2 ρ H)) =
      ⋂ (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (y : H), (Φ φ y) ⁻¹' {0} := by
    ext ⟨u, v⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu, rfl, rfl⟩ φ y
      have hweak := (hasWeakLineDerivOn_timeDeriv hu).integral_lineDeriv_smul_eq_neg_integral_smul φ
      have hcoe1 : (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ 1 φ : ℝ → ℝ) =
          fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 := funext fun t ↦
        TestFunction.lineDerivCLM_apply_of_le (le_refl ⊤)
      simp only [Φ, _root_.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply]
      rw [real_inner_comm (hu : WeightedL2 ρ H) _,
        real_inner_comm (timeDeriv ρ H hu : WeightedL2 ρ H) _,
        inner_testFunWeightedL2_tensor_exp (hu : WeightedL2 ρ H) _ y,
        inner_testFunWeightedL2_tensor_exp (timeDeriv ρ H hu) φ y,
        ← inner_add_left]
      have hsum0 : (∫ t : ℝ, (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ 1 φ t) •
            (hu : WeightedL2 ρ H) t ∂volume) +
          ∫ t : ℝ, (φ t) • (timeDeriv ρ H hu : WeightedL2 ρ H) t ∂volume = 0 := by
        rw [hcoe1, hweak, neg_add_cancel]
      rw [hsum0, inner_zero_left]
    · intro hΦ
      have hu_loc : LocallyIntegrable (u : ℝ → H) volume :=
        locallyIntegrable_of_memLp_expWeightMeasure ρ (Lp.memLp u)
      have hv_loc : LocallyIntegrable (v : ℝ → H) volume :=
        locallyIntegrable_of_memLp_expWeightMeasure ρ (Lp.memLp v)
      have hweak : TauCeti.HasWeakLineDerivOn volume ⊤ (u : ℝ → H) (v : ℝ → H) 1 := by
        rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
        refine ⟨inferInstance, hu_loc.locallyIntegrableOn _, hv_loc.locallyIntegrableOn _,
          fun φ ↦ ?_⟩
        rw [← sub_eq_zero, sub_neg_eq_add]
        refine ext_inner_right ℝ fun y ↦ ?_
        have h0 := hΦ φ y
        have hcoe1 : (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ 1 φ : ℝ → ℝ) =
            fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 := funext fun t ↦
          TestFunction.lineDerivCLM_apply_of_le (le_refl ⊤)
        simp only [Φ, _root_.add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply] at h0
        rw [real_inner_comm u _, real_inner_comm v _,
          inner_testFunWeightedL2_tensor_exp u _ y,
          inner_testFunWeightedL2_tensor_exp v φ y, ← inner_add_left, hcoe1] at h0
        rw [inner_zero_left]
        exact h0
      obtain ⟨hu, huv⟩ := timeDeriv_eq_of_hasWeakLineDerivOn hweak
      exact ⟨⟨u, hu⟩, rfl, huv⟩
  rw [hgraph]
  exact isClosed_iInter fun φ ↦ isClosed_iInter fun y ↦
    isClosed_singleton.preimage (Φ φ y).continuous

end DefinitionAndBasic

section ConjugationAndAdjoint

variable {ρ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem lineDeriv_smulLeft_exp (c : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (t : ℝ) :
    lineDeriv ℝ ((TestFunction.smulLeftCLM (contDiff_exp_mul c) φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
      ℝ → ℝ) t 1 =
      Real.exp (c * t) * (lineDeriv ℝ (φ : ℝ → ℝ) t 1 + c * φ t) := by
  let ψ := TestFunction.smulLeftCLM (contDiff_exp_mul c) φ
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t :=
    ((hasDerivAt_id' t |>.const_mul c).exp).congr_deriv (by ring)
  have h2 : HasDerivAt (φ : ℝ → ℝ) (lineDeriv ℝ (φ : ℝ → ℝ) t 1) t := by
    rw [((φ.contDiff.differentiable (by simp)) t).lineDeriv_eq_fderiv]
    exact ((φ.contDiff.differentiable (by simp)) t).hasFDerivAt.hasDerivAt
  have hprod : HasDerivAt (ψ : ℝ → ℝ)
      (c * Real.exp (c * t) * φ t + Real.exp (c * t) * lineDeriv ℝ (φ : ℝ → ℝ) t 1) t := by
    refine (h1.mul h2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    simp only [ψ, TestFunction.smulLeftCLM_apply, smul_eq_mul, Pi.mul_apply]
  have hld : lineDeriv ℝ (ψ : ℝ → ℝ) t 1 =
      c * Real.exp (c * t) * φ t + Real.exp (c * t) * lineDeriv ℝ (φ : ℝ → ℝ) t 1 := by
    have hfd := hprod.hasFDerivAt.fderiv
    rw [((ψ.contDiff.differentiable (by simp)) t).lineDeriv_eq_fderiv, hfd]
    simp
  rw [hld]
  ring

/-- **Unitary conjugation identity**: `u` has weak derivative `v` in `L_{2,ρ}(ℝ; H)` iff
`g = U_ρ u` has weak derivative `U_ρ v - ρ g` in `L²(ℝ; H)`. -/
theorem hasWeakLineDerivOn_weightedL2ToUnweighted_iff (u v : WeightedL2 ρ H) :
    TauCeti.HasWeakLineDerivOn volume ⊤ (u : ℝ → H) (v : ℝ → H) 1 ↔
      TauCeti.HasWeakLineDerivOn volume ⊤ (weightedL2ToUnweighted ρ H u : ℝ → H)
        ((weightedL2ToUnweighted ρ H v - ρ • weightedL2ToUnweighted ρ H u : Lp H 2 volume) :
          ℝ → H) 1 := by
  let g := weightedL2ToUnweighted ρ H u
  let h := weightedL2ToUnweighted ρ H v
  have hu_loc : LocallyIntegrable (u : ℝ → H) volume :=
    locallyIntegrable_of_memLp_expWeightMeasure ρ (Lp.memLp u)
  have hv_loc : LocallyIntegrable (v : ℝ → H) volume :=
    locallyIntegrable_of_memLp_expWeightMeasure ρ (Lp.memLp v)
  have hg_loc : LocallyIntegrable (g : ℝ → H) volume := (Lp.memLp g).locallyIntegrable one_le_two
  have hg'_loc : LocallyIntegrable ((h - ρ • g : Lp H 2 volume) : ℝ → H) volume :=
    (Lp.memLp _).locallyIntegrable one_le_two
  have hg'_ae : ((h - ρ • g : Lp H 2 volume) : ℝ → H) =ᵐ[volume]
      fun t ↦ Real.exp (-ρ * t) • (v t - ρ • u t) := by
    filter_upwards [Lp.coeFn_sub h (ρ • g), Lp.coeFn_smul ρ g,
      coeFn_weightedL2ToUnweighted ρ u, coeFn_weightedL2ToUnweighted ρ v] with t hsub hsm hu0 hv0
    rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, hu0, hv0, smul_sub, smul_comm]
  constructor
  · intro huv
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hg_loc.locallyIntegrableOn _, hg'_loc.locallyIntegrableOn _,
      fun φ ↦ ?_⟩
    let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.smulLeftCLM (contDiff_exp_mul (-ρ)) φ
    have hψ_deriv : ∀ t : ℝ, lineDeriv ℝ (ψ : ℝ → ℝ) t 1 =
        Real.exp (-ρ * t) * (lineDeriv ℝ (φ : ℝ → ℝ) t 1 - ρ * φ t) := fun t ↦ by
      simpa only [ψ, neg_mul, sub_eq_add_neg] using lineDeriv_smulLeft_exp (-ρ) φ t
    have hweak := huv.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hL : ∫ t : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • g t ∂volume =
        (∫ t : ℝ, lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • u t ∂volume) +
          ∫ t : ℝ, (ρ * Real.exp (-ρ * t) * φ t) • u t ∂volume := by
      have hi1 : Integrable (fun t : ℝ ↦ lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • u t) volume :=
        TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn (hu_loc.locallyIntegrableOn _) ψ 1
      have hi2 : Integrable (fun t : ℝ ↦ (ρ * Real.exp (-ρ * t) * φ t) • u t) volume := by
        let η := TestFunction.smulLeftCLM (contDiff_exp_mul (-ρ)) φ
        have hi := (η.integrable_smul (hu_loc.locallyIntegrableOn _)).smul ρ
        refine hi.congr (Eventually.of_forall fun t ↦ ?_)
        simp only [η, Pi.smul_apply, TestFunction.smulLeftCLM_apply, smul_eq_mul, smul_smul]
        ring_nf
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_weightedL2ToUnweighted ρ u] with t ht
      rw [ht, hψ_deriv t, smul_smul, ← add_smul]
      congr 1
      ring
    have hR : -∫ t : ℝ, φ t • ((h - ρ • g : Lp H 2 volume) : ℝ → H) t ∂volume =
        (-∫ t : ℝ, ψ t • v t ∂volume) + ∫ t : ℝ, (ρ * Real.exp (-ρ * t) * φ t) • u t ∂volume := by
      have hi1 : Integrable (fun t : ℝ ↦ ψ t • v t) volume :=
        ψ.integrable_smul (hv_loc.locallyIntegrableOn _)
      have hi2 : Integrable (fun t : ℝ ↦ (ρ * Real.exp (-ρ * t) * φ t) • u t) volume := by
        let η := TestFunction.smulLeftCLM (contDiff_exp_mul (-ρ)) φ
        have hi := (η.integrable_smul (hu_loc.locallyIntegrableOn _)).smul ρ
        refine hi.congr (Eventually.of_forall fun t ↦ ?_)
        simp only [η, Pi.smul_apply, TestFunction.smulLeftCLM_apply, smul_eq_mul, smul_smul]
        ring_nf
      have hi1neg : Integrable (fun t : ℝ ↦ -(ψ t • v t)) volume := hi1.neg
      rw [← integral_neg, ← integral_neg, ← integral_add hi1neg hi2]
      refine integral_congr_ae ?_
      filter_upwards [hg'_ae] with t ht
      rw [ht]
      simp only [ψ, TestFunction.smulLeftCLM_apply, smul_eq_mul, smul_sub, smul_smul]
      module
    rw [hL, hweak, hR]
  · intro hgh
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hu_loc.locallyIntegrableOn _, hv_loc.locallyIntegrableOn _, fun φ ↦ ?_⟩
    let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.smulLeftCLM (contDiff_exp_mul ρ) φ
    have hψ_deriv : ∀ t : ℝ, lineDeriv ℝ (ψ : ℝ → ℝ) t 1 =
        Real.exp (ρ * t) * (lineDeriv ℝ (φ : ℝ → ℝ) t 1 + ρ * φ t) := fun t ↦ by
      simpa only [ψ] using lineDeriv_smulLeft_exp ρ φ t
    have hweak := hgh.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hL : ∫ t : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • u t ∂volume =
        (∫ t : ℝ, lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • g t ∂volume) -
          ∫ t : ℝ, (ρ * φ t) • u t ∂volume := by
      have hi1 : Integrable (fun t : ℝ ↦ lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • g t) volume :=
        TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
          (hg_loc.locallyIntegrableOn _) ψ 1
      have hi2 : Integrable (fun t : ℝ ↦ (ρ * φ t) • u t) volume := by
        have hi := (φ.integrable_smul (hu_loc.locallyIntegrableOn _)).smul ρ
        refine hi.congr (Eventually.of_forall fun t ↦ ?_)
        rw [Pi.smul_apply, smul_smul]
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_weightedL2ToUnweighted ρ u] with t ht
      rw [ht, hψ_deriv t, smul_smul,
        show Real.exp (ρ * t) * (lineDeriv ℝ (φ : ℝ → ℝ) t 1 + ρ * φ t) * Real.exp (-ρ * t) =
          (Real.exp (ρ * t) * Real.exp (-ρ * t)) * (lineDeriv ℝ (φ : ℝ → ℝ) t 1 + ρ * φ t) by
          ring,
        ← Real.exp_add, show ρ * t + -ρ * t = 0 by ring, Real.exp_zero, one_mul, ← sub_smul]
      congr 1
      ring
    have hR : -∫ t : ℝ, φ t • v t ∂volume =
        (-∫ t : ℝ, ψ t • ((h - ρ • g : Lp H 2 volume) : ℝ → H) t ∂volume) -
          ∫ t : ℝ, (ρ * φ t) • u t ∂volume := by
      have hi1 : Integrable (fun t : ℝ ↦ ψ t • ((h - ρ • g : Lp H 2 volume) : ℝ → H) t) volume :=
        ψ.integrable_smul (hg'_loc.locallyIntegrableOn _)
      have hi2 : Integrable (fun t : ℝ ↦ (ρ * φ t) • u t) volume := by
        have hi := (φ.integrable_smul (hu_loc.locallyIntegrableOn _)).smul ρ
        refine hi.congr (Eventually.of_forall fun t ↦ ?_)
        rw [Pi.smul_apply, smul_smul]
      have hi1neg :
          Integrable (fun t : ℝ ↦ -(ψ t • ((h - ρ • g : Lp H 2 volume) : ℝ → H) t)) volume :=
        hi1.neg
      rw [← integral_neg, ← integral_neg, ← integral_sub hi1neg hi2]
      refine integral_congr_ae ?_
      filter_upwards [hg'_ae] with t ht
      rw [ht]
      have hexp1 : Real.exp (ρ * t) * φ t * Real.exp (-ρ * t) = φ t := by
        calc Real.exp (ρ * t) * φ t * Real.exp (-ρ * t)
            = (Real.exp (ρ * t) * Real.exp (-ρ * t)) * φ t := by ring
          _ = φ t := by rw [← Real.exp_add, show ρ * t + -ρ * t = 0 by ring, Real.exp_zero, one_mul]
      simp only [ψ, TestFunction.smulLeftCLM_apply, smul_eq_mul]
      rw [smul_smul, smul_sub, smul_smul, hexp1, mul_comm (φ t) ρ]
      module
    rw [hL, hweak, hR]

omit [CompleteSpace H] in
private theorem exists_continuous_tendsto_zero_of_hasWeakLineDerivOn
    {g g' : Lp H 2 (volume : Measure ℝ)}
    (h : TauCeti.HasWeakLineDerivOn volume ⊤ (g : ℝ → H) (g' : ℝ → H) 1) :
    ∃ w : ℝ → H, Continuous w ∧ (g : ℝ → H) =ᵐ[volume] w ∧
      Tendsto w (cocompact ℝ) (𝓝 0) := by
  obtain ⟨c, hc⟩ := h.exists_ae_eq_add_intervalIntegral_top 0
  have hloc := (Lp.memLp g').locallyIntegrable one_le_two
  let w : ℝ → H := fun t ↦ c + ∫ s in (0 : ℝ)..t, (g' : ℝ → H) s
  have hw_cont : Continuous w :=
    continuous_const.add <| intervalIntegral.continuous_primitive
      (fun a b ↦ (hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable) 0
  have hw_bd : ∀ t : ℝ, ‖w t‖ ≤
      (eLpNorm (g : ℝ → H) 2 (volume.restrict (Ioo t (t + 1)))).toReal +
        (eLpNorm (g' : ℝ → H) 2 (volume.restrict (Ioo t (t + 1)))).toReal := by
    intro t
    have hI : volume (Ioo t (t + 1)) = 1 := by
      rw [Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_one]
    have hdI : IntegrableOn (g' : ℝ → H) (Ioo t (t + 1)) volume :=
      (hloc.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hb := (h.mono (Ω' := ⟨Ioo t (t + 1), isOpen_Ioo⟩) le_top).norm_le_setAverage_add_integral
      (lt_add_one t) hdI hw_cont.continuousOn (ae_restrict_of_ae hc)
      (left_mem_Icc.2 (lt_add_one t).le)
    have havg : ⨍ s in Ioo t (t + 1), ‖(g : ℝ → H) s‖ = ∫ s in Ioo t (t + 1), ‖(g : ℝ → H) s‖ := by
      simp [setAverage_eq]
    rw [havg] at hb
    have : IsFiniteMeasure (volume.restrict (Ioo t (t + 1))) :=
      isFiniteMeasure_restrict.2 (by rw [hI]; exact ENNReal.one_ne_top)
    have h1 : ∫ s in Ioo t (t + 1), ‖(g : ℝ → H) s‖ ≤
        (eLpNorm (g : ℝ → H) 2 (volume.restrict (Ioo t (t + 1)))).toReal := by
      have hle := (Lp.memLp g).restrict (Ioo t (t + 1)) |>.integral_norm_le_mul_eLpNorm one_le_two
      simpa only [Measure.restrict_apply_univ, hI, ENNReal.one_rpow, ENNReal.toReal_one,
        one_mul] using hle
    have h2 : ∫ s in Ioo t (t + 1), ‖(g' : ℝ → H) s‖ ≤
        (eLpNorm (g' : ℝ → H) 2 (volume.restrict (Ioo t (t + 1)))).toReal := by
      have hle := (Lp.memLp g').restrict (Ioo t (t + 1)) |>.integral_norm_le_mul_eLpNorm one_le_two
      simpa only [Measure.restrict_apply_univ, hI, ENNReal.one_rpow, ENNReal.toReal_one,
        one_mul] using hle
    exact hb.trans (add_le_add h1 h2)
  have htend : Tendsto w (cocompact ℝ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun t ↦ norm_nonneg _) hw_bd ?_
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (TauCeti.tendsto_eLpNorm_restrict_Ioo (by norm_num) (Lp.memLp g))).add
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (TauCeti.tendsto_eLpNorm_restrict_Ioo (by norm_num) (Lp.memLp g')))
  exact ⟨w, hw_cont, hc, htend⟩

private theorem inner_lp_add_inner_eq_zero (g g' h h' : Lp H 2 (volume : Measure ℝ))
    (hg_w : TauCeti.HasWeakLineDerivOn volume ⊤ (g : ℝ → H) (g' : ℝ → H) 1)
    (hh_w : TauCeti.HasWeakLineDerivOn volume ⊤ (h : ℝ → H) (h' : ℝ → H) 1) :
    ⟪g', h⟫_ℝ + ⟪h', g⟫_ℝ = 0 := by
  obtain ⟨wg, hwg_cont, hwg_ae, hwg_lim⟩ :=
    exists_continuous_tendsto_zero_of_hasWeakLineDerivOn hg_w
  obtain ⟨wh, hwh_cont, hwh_ae, hwh_lim⟩ :=
    exists_continuous_tendsto_zero_of_hasWeakLineDerivOn hh_w
  have hint_g'h : Integrable (fun r : ℝ ↦ ⟪(g' : ℝ → H) r, (h : ℝ → H) r⟫_ℝ) volume :=
    L2.integrable_inner (𝕜 := ℝ) g' h
  have hint_h'g : Integrable (fun r : ℝ ↦ ⟪(h' : ℝ → H) r, (g : ℝ → H) r⟫_ℝ) volume :=
    L2.integrable_inner (𝕜 := ℝ) h' g
  let ι : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  let Φ : H →L[ℝ] StrongDual ℝ H := ι.gelfandDual.comp ι
  let dg : ℝ → StrongDual ℝ H := fun t ↦ Φ ((g' : ℝ → H) t)
  let dh : ℝ → StrongDual ℝ H := fun t ↦ Φ ((h' : ℝ → H) t)
  have hg_top : TauCeti.HasWeakLineDerivOn volume ⊤ (fun t ↦ ι.gelfandDual (ι ((g : ℝ → H) t)))
      dg 1 :=
    hg_w.clm_comp Φ
  have hh_top : TauCeti.HasWeakLineDerivOn volume ⊤ (fun t ↦ ι.gelfandDual (ι ((h : ℝ → H) t)))
      dh 1 :=
    hh_w.clm_comp Φ
  have hgt_top : MemLp dg 2 volume := (Lp.memLp g').continuousLinearMap_comp Φ
  have hht_top : MemLp dh 2 volume := (Lp.memLp h').continuousLinearMap_comp Φ
  have hIBP : ∀ n : ℕ, ∫ r in (-n : ℝ)..(n : ℝ),
      (⟪(g' : ℝ → H) r, (h : ℝ → H) r⟫_ℝ + ⟪(h' : ℝ → H) r, (g : ℝ → H) r⟫_ℝ) =
      ⟪wg (n : ℝ), wh (n : ℝ)⟫_ℝ - ⟪wg (-n : ℝ), wh (-n : ℝ)⟫_ℝ := fun n ↦ by
    have hmem_neg : -(n : ℝ) ∈ Icc (-(n : ℝ) - 1) ((n : ℝ) + 1) :=
      ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    have hmem_pos : (n : ℝ) ∈ Icc (-(n : ℝ) - 1) ((n : ℝ) + 1) :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith⟩
    have hg_dual : TauCeti.HasWeakLineDerivOn volume
        ⟨Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1), isOpen_Ioo⟩
        (fun t ↦ ι.gelfandDual (ι ((g : ℝ → H) t))) dg 1 :=
      hg_top.mono le_top
    have hh_dual : TauCeti.HasWeakLineDerivOn volume
        ⟨Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1), isOpen_Ioo⟩
        (fun t ↦ ι.gelfandDual (ι ((h : ℝ → H) t))) dh 1 :=
      hh_top.mono le_top
    have key := TauCeti.HasWeakLineDerivOn.inner_sub_inner_eq_integral_of_gelfandDual
      (ι := ι) (a := -(n : ℝ) - 1) (b := (n : ℝ) + 1)
      hg_dual hh_dual
      ((Lp.memLp g).restrict (Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1))) (hgt_top.restrict _)
      ((Lp.memLp h).restrict (Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1))) (hht_top.restrict _)
      hwg_cont.continuousOn hwh_cont.continuousOn
      (ae_restrict_of_ae hwg_ae) (ae_restrict_of_ae hwh_ae) hmem_neg hmem_pos
    have hcongr : ∫ r in (-n : ℝ)..(n : ℝ),
          (⟪(g' : ℝ → H) r, (h : ℝ → H) r⟫_ℝ + ⟪(h' : ℝ → H) r, (g : ℝ → H) r⟫_ℝ) =
        ∫ r in (-n : ℝ)..(n : ℝ), (dg r ((h : ℝ → H) r) + dh r ((g : ℝ → H) r)) := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      simp only [dg, dh, Φ, ι, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.id_apply]
    exact hcongr.trans key.symm
  have hlim_L : Tendsto (fun n : ℕ ↦ ∫ r in (-n : ℝ)..(n : ℝ),
      (⟪(g' : ℝ → H) r, (h : ℝ → H) r⟫_ℝ + ⟪(h' : ℝ → H) r, (g : ℝ → H) r⟫_ℝ))
      atTop (𝓝 (∫ r : ℝ, (⟪(g' : ℝ → H) r, (h : ℝ → H) r⟫_ℝ +
        ⟪(h' : ℝ → H) r, (g : ℝ → H) r⟫_ℝ) ∂volume)) :=
    intervalIntegral_tendsto_integral (hint_g'h.add hint_h'g)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have hlim_R : Tendsto (fun n : ℕ ↦ ⟪wg (n : ℝ), wh (n : ℝ)⟫_ℝ - ⟪wg (-n : ℝ), wh (-n : ℝ)⟫_ℝ)
      atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ ↦ ⟪wg (n : ℝ), wh (n : ℝ)⟫_ℝ) atTop (𝓝 ⟪(0 : H), (0 : H)⟫_ℝ) :=
      ((hwg_lim.comp (tendsto_natCast_atTop_atTop.mono_right atTop_le_cocompact)).inner
        (hwh_lim.comp (tendsto_natCast_atTop_atTop.mono_right atTop_le_cocompact)))
    have hm : Tendsto (fun n : ℕ ↦ ⟪wg (-n : ℝ), wh (-n : ℝ)⟫_ℝ) atTop (𝓝 ⟪(0 : H), (0 : H)⟫_ℝ) :=
      ((hwg_lim.comp ((tendsto_neg_atTop_atBot.comp
          tendsto_natCast_atTop_atTop).mono_right atBot_le_cocompact)).inner
        (hwh_lim.comp ((tendsto_neg_atTop_atBot.comp
          tendsto_natCast_atTop_atTop).mono_right atBot_le_cocompact)))
    simpa only [inner_zero_left, sub_self] using hp.sub hm
  have hint_zero : ∫ r : ℝ,
      (⟪(g' : ℝ → H) r, (h : ℝ → H) r⟫_ℝ + ⟪(h' : ℝ → H) r, (g : ℝ → H) r⟫_ℝ) ∂volume = 0 :=
    tendsto_nhds_unique (hlim_L.congr fun n ↦ hIBP n) hlim_R
  rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner g' h)
    (L2.integrable_inner h' g)]
  exact hint_zero

/-- **Integration by parts on `WeightedL2 ρ H`**:
`⟪∂₀ u, v⟫ + ⟪u, ∂₀ v⟫ = 2ρ ⟪u, v⟫` for all `u, v ∈ (timeDeriv ρ H).domain`. -/
theorem inner_timeDeriv_add_inner (u v : (timeDeriv ρ H).domain) :
    ⟪timeDeriv ρ H u, (v : WeightedL2 ρ H)⟫_ℝ + ⟪(u : WeightedL2 ρ H), timeDeriv ρ H v⟫_ℝ =
      (2 * ρ) * ⟪(u : WeightedL2 ρ H), (v : WeightedL2 ρ H)⟫_ℝ := by
  let g := weightedL2ToUnweighted ρ H (u : WeightedL2 ρ H)
  let h := weightedL2ToUnweighted ρ H (v : WeightedL2 ρ H)
  let g' : Lp H 2 (volume : Measure ℝ) := weightedL2ToUnweighted ρ H (timeDeriv ρ H u) - ρ • g
  let h' : Lp H 2 (volume : Measure ℝ) := weightedL2ToUnweighted ρ H (timeDeriv ρ H v) - ρ • h
  have hg_w : TauCeti.HasWeakLineDerivOn volume ⊤ (g : ℝ → H) (g' : ℝ → H) 1 :=
    (hasWeakLineDerivOn_weightedL2ToUnweighted_iff (u : WeightedL2 ρ H) (timeDeriv ρ H u)).mp
      (hasWeakLineDerivOn_timeDeriv u)
  have hh_w : TauCeti.HasWeakLineDerivOn volume ⊤ (h : ℝ → H) (h' : ℝ → H) 1 :=
    (hasWeakLineDerivOn_weightedL2ToUnweighted_iff (v : WeightedL2 ρ H) (timeDeriv ρ H v)).mp
      (hasWeakLineDerivOn_timeDeriv v)
  have hsum_inner : ⟪g', h⟫_ℝ + ⟪h', g⟫_ℝ = 0 :=
    inner_lp_add_inner_eq_zero g g' h h' hg_w hh_w
  dsimp only [g', h'] at hsum_inner
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at hsum_inner
  rw [← (weightedL2ToUnweighted ρ H).inner_map_map (timeDeriv ρ H u) (v : WeightedL2 ρ H),
    real_inner_comm (timeDeriv ρ H v) (u : WeightedL2 ρ H),
    ← (weightedL2ToUnweighted ρ H).inner_map_map (timeDeriv ρ H v) (u : WeightedL2 ρ H),
    ← (weightedL2ToUnweighted ρ H).inner_map_map (u : WeightedL2 ρ H) (v : WeightedL2 ρ H)]
  change ⟪weightedL2ToUnweighted ρ H (timeDeriv ρ H u), h⟫_ℝ +
      ⟪weightedL2ToUnweighted ρ H (timeDeriv ρ H v), g⟫_ℝ = (2 * ρ) * ⟪g, h⟫_ℝ
  rw [real_inner_comm g h] at hsum_inner
  linarith

/-- **Quadratic form of `timeDeriv`**: `⟪∂₀ u, u⟫ = ρ ‖u‖²` for every `u ∈ (timeDeriv ρ H).domain`.
-/
theorem inner_timeDeriv_self (u : (timeDeriv ρ H).domain) :
    ⟪timeDeriv ρ H u, (u : WeightedL2 ρ H)⟫_ℝ = ρ * ‖(u : WeightedL2 ρ H)‖ ^ 2 := by
  have h := inner_timeDeriv_add_inner u u
  rw [real_inner_comm (timeDeriv ρ H u) (u : WeightedL2 ρ H), real_inner_self_eq_norm_sq] at h
  linarith

/-- Symmetric quadratic form: `⟪u, ∂₀ u⟫ = ρ ‖u‖²`. -/
theorem inner_self_timeDeriv (u : (timeDeriv ρ H).domain) :
    ⟪(u : WeightedL2 ρ H), timeDeriv ρ H u⟫_ℝ = ρ * ‖(u : WeightedL2 ρ H)‖ ^ 2 := by
  rw [real_inner_comm, inner_timeDeriv_self]

end ConjugationAndAdjoint

section AdjointEq

/-- **Exact Hilbert-space adjoint of `timeDeriv`**: `(timeDeriv ρ H)† = -timeDeriv ρ H + 2ρ I`
for every `ρ : ℝ` and real Hilbert space `H`. -/
theorem adjoint_timeDeriv_eq (ρ : ℝ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    (timeDeriv ρ H)† = -timeDeriv ρ H +
      (((2 * ρ) • ContinuousLinearMap.id ℝ (WeightedL2 ρ H) : _).toPMap ⊤) := by
  let R : WeightedL2 ρ H →ₗ.[ℝ] WeightedL2 ρ H := -timeDeriv ρ H +
    (((2 * ρ) • ContinuousLinearMap.id ℝ (WeightedL2 ρ H) : _).toPMap ⊤)
  have hRdom : R.domain = (timeDeriv ρ H).domain := by
    change (timeDeriv ρ H).domain ⊓ ⊤ = (timeDeriv ρ H).domain
    exact inf_top_eq _
  have hd : Dense ((timeDeriv ρ H).domain : Set (WeightedL2 ρ H)) := dense_domain_timeDeriv ρ H
  have hfa : (timeDeriv ρ H).IsFormalAdjoint R := by
    intro u v
    have hvT : (v : WeightedL2 ρ H) ∈ (timeDeriv ρ H).domain := v.2.1
    have hRv : R v = -timeDeriv ρ H ⟨(v : WeightedL2 ρ H), hvT⟩ +
        (2 * ρ) • (v : WeightedL2 ρ H) := rfl
    rw [hRv, inner_add_right, inner_neg_right, inner_smul_right]
    have hibp := inner_timeDeriv_add_inner u ⟨(v : WeightedL2 ρ H), hvT⟩
    change ⟪timeDeriv ρ H u, (v : WeightedL2 ρ H)⟫_ℝ =
      -⟪(u : WeightedL2 ρ H), timeDeriv ρ H ⟨(v : WeightedL2 ρ H), hvT⟩⟫_ℝ +
        (2 * ρ) * ⟪(u : WeightedL2 ρ H), (v : WeightedL2 ρ H)⟫_ℝ
    linarith
  have hle : R ≤ (timeDeriv ρ H)† := hfa.le_adjoint hd
  have hdom_sub : (timeDeriv ρ H)†.domain ≤ R.domain := by
    intro w hw
    rw [hRdom, mem_timeDeriv_domain_iff]
    let z : WeightedL2 ρ H := (timeDeriv ρ H)† ⟨w, hw⟩
    refine ⟨(2 * ρ) • w - z, ?_⟩
    have hw_loc : LocallyIntegrable (w : ℝ → H) volume :=
      locallyIntegrable_of_memLp_expWeightMeasure ρ (Lp.memLp w)
    have hz_loc : LocallyIntegrable (((2 * ρ) • w - z : WeightedL2 ρ H) : ℝ → H) volume :=
      locallyIntegrable_of_memLp_expWeightMeasure ρ (Lp.memLp _)
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hw_loc.locallyIntegrableOn _, hz_loc.locallyIntegrableOn _,
      fun φ ↦ ?_⟩
    refine ext_inner_right ℝ fun y ↦ ?_
    let η := TestFunction.smulLeftCLM (contDiff_exp_mul (2 * ρ)) φ
    have hη_deriv : ∀ t : ℝ, lineDeriv ℝ (η : ℝ → ℝ) t 1 =
        Real.exp (2 * ρ * t) * (lineDeriv ℝ (φ : ℝ → ℝ) t 1 + (2 * ρ) * φ t) := fun t ↦ by
      simpa only [η] using lineDeriv_smulLeft_exp (2 * ρ) φ t
    let Φ := tensorTestFun η y
    have hadj := (LinearPMap.adjoint_isFormalAdjoint hd) ⟨w, hw⟩
      ⟨testFunWeightedL2 ρ H Φ, testFunWeightedL2_mem_timeDeriv_domain Φ⟩
    have hTD := timeDeriv_testFunWeightedL2 (ρ := ρ) Φ
    have hpair1 : ⟪z, testFunWeightedL2 ρ H Φ⟫_ℝ =
        ⟪∫ t : ℝ, (φ t) • (z : ℝ → H) t ∂volume, y⟫_ℝ :=
      inner_testFunWeightedL2_tensor_exp z φ y
    have h_deriv_Φ : (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ 1 Φ : ℝ → H) =
        fun t ↦ lineDeriv ℝ (η : ℝ → ℝ) t 1 • y := funext fun t ↦ by
      rw [TestFunction.lineDerivCLM_apply_of_le (le_refl ⊤)]
      have h1 : HasDerivAt (η : ℝ → ℝ) (lineDeriv ℝ (η : ℝ → ℝ) t 1) t := by
        rw [((η.contDiff.differentiable (by simp)) t).lineDeriv_eq_fderiv]
        exact ((η.contDiff.differentiable (by simp)) t).hasFDerivAt.hasDerivAt
      have hsm : HasDerivAt (Φ : ℝ → H) (lineDeriv ℝ (η : ℝ → ℝ) t 1 • y) t :=
        (h1.smul_const y).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ rfl)
      have hfd := hsm.hasFDerivAt.fderiv
      rw [((Φ.contDiff.differentiable (by simp)) t).lineDeriv_eq_fderiv, hfd]
      simp
    have hpair2 : ⟪w, timeDeriv ρ H ⟨testFunWeightedL2 ρ H Φ,
          testFunWeightedL2_mem_timeDeriv_domain Φ⟩⟫_ℝ =
        ⟪∫ t : ℝ, (lineDeriv ℝ (φ : ℝ → ℝ) t 1 + (2 * ρ) * φ t) • (w : ℝ → H) t ∂volume, y⟫_ℝ := by
      rw [hTD]
      have h2 := congrArg (fun g : 𝓓((⊤ : Opens ℝ), H) ↦ ⟪w, testFunWeightedL2 ρ H g⟫_ℝ)
        (show TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ 1 Φ =
          tensorTestFun (TestFunction.smulLeftCLM (contDiff_exp_mul (2 * ρ))
            (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ 1 φ + (2 * ρ) • φ)) y by
          ext t
          rw [congrArg (fun f : ℝ → H ↦ f t) h_deriv_Φ]
          dsimp only
          rw [hη_deriv t, tensorTestFun_apply, TestFunction.smulLeftCLM_apply, smul_eq_mul,
            FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            TestFunction.lineDerivCLM_apply_of_le (le_refl ⊤)])
      rw [h2, inner_testFunWeightedL2_tensor_exp w _ y]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        TestFunction.lineDerivCLM_apply_of_le (le_refl ⊤)]
    have heq_yz :
        ⟪∫ t : ℝ, (lineDeriv ℝ (φ : ℝ → ℝ) t 1 + (2 * ρ) * φ t) • (w : ℝ → H) t ∂volume, y⟫_ℝ =
        ⟪∫ t : ℝ, (φ t) • (z : ℝ → H) t ∂volume, y⟫_ℝ := by
      rw [← hpair2, ← hadj, hpair1]
    have hsplit_w : ∫ t : ℝ, (lineDeriv ℝ (φ : ℝ → ℝ) t 1 + (2 * ρ) * φ t) • (w : ℝ → H) t ∂volume =
        (∫ t : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • (w : ℝ → H) t ∂volume) +
          ∫ t : ℝ, ((2 * ρ) * φ t) • (w : ℝ → H) t ∂volume := by
      have hi1 : Integrable (fun t : ℝ ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 • (w : ℝ → H) t) volume :=
        TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
          (hw_loc.locallyIntegrableOn _) φ 1
      have hi2 : Integrable (fun t : ℝ ↦ ((2 * ρ) * φ t) • (w : ℝ → H) t) volume := by
        have hi := (φ.integrable_smul (hw_loc.locallyIntegrableOn _)).smul (2 * ρ)
        refine hi.congr (Eventually.of_forall fun t ↦ ?_)
        rw [Pi.smul_apply, smul_smul]
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [add_smul]
    have hsplit_wz : ∫ t : ℝ, φ t • (((2 * ρ) • w - z : WeightedL2 ρ H) : ℝ → H) t ∂volume =
        (∫ t : ℝ, ((2 * ρ) * φ t) • (w : ℝ → H) t ∂volume) -
          ∫ t : ℝ, (φ t) • (z : ℝ → H) t ∂volume := by
      have hi1 : Integrable (fun t : ℝ ↦ ((2 * ρ) * φ t) • (w : ℝ → H) t) volume := by
        have hi := (φ.integrable_smul (hw_loc.locallyIntegrableOn _)).smul (2 * ρ)
        refine hi.congr (Eventually.of_forall fun t ↦ ?_)
        rw [Pi.smul_apply, smul_smul]
      have hi2 : Integrable (fun t : ℝ ↦ φ t • (z : ℝ → H) t) volume :=
        φ.integrable_smul
          ((locallyIntegrable_of_memLp_expWeightMeasure ρ (Lp.memLp z)).locallyIntegrableOn _)
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [(volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq (Lp.coeFn_sub
          ((2 * ρ) • w) z),
        (volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq (Lp.coeFn_smul (2 * ρ) w)]
        with t hsub hsm
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_sub, smul_smul, mul_comm (φ t)]
    rw [hsplit_w, inner_add_left] at heq_yz
    rw [hsplit_wz, inner_neg_left, inner_sub_left]
    linarith
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom_sub)).symm

end AdjointEq

section MAccretive

variable {ρ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Shifted time derivative `(timeDeriv ρ H).subScalar c` is m-accretive whenever `c ≤ ρ`. -/
theorem isMAccretive_timeDeriv_subScalar {ρ c : ℝ} (hc : c ≤ ρ) :
    PaperLib.LinearPMap.IsMAccretive ((timeDeriv ρ H).subScalar c) := by
  let S := (timeDeriv ρ H).subScalar c
  have hcl : S.IsClosed := by
    let ψ : WeightedL2 ρ H × WeightedL2 ρ H → WeightedL2 ρ H × WeightedL2 ρ H :=
      fun p ↦ (p.1, p.2 + c • p.1)
    have hpre : (S.graph : Set (WeightedL2 ρ H × WeightedL2 ρ H)) =
        ψ ⁻¹' ((timeDeriv ρ H).graph : Set (WeightedL2 ρ H × WeightedL2 ρ H)) := by
      ext ⟨u, v⟩
      simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_preimage, ψ]
      constructor
      · rintro ⟨x, rfl, rfl⟩
        have hxT : (x : WeightedL2 ρ H) ∈ (timeDeriv ρ H).domain := by
          simpa only [S, LinearPMap.subScalar_domain] using x.2
        refine ⟨⟨(x : WeightedL2 ρ H), hxT⟩, rfl, ?_⟩
        rw [LinearPMap.subScalar_apply]
        exact (sub_add_cancel (timeDeriv ρ H ⟨(x : WeightedL2 ρ H), hxT⟩)
          (c • (x : WeightedL2 ρ H))).symm
      · rintro ⟨x, hxu, hxv⟩
        have hxS : (x : WeightedL2 ρ H) ∈ S.domain := by
          simpa only [S, LinearPMap.subScalar_domain] using x.2
        refine ⟨⟨(x : WeightedL2 ρ H), hxS⟩, hxu, ?_⟩
        rw [LinearPMap.subScalar_apply]
        change timeDeriv ρ H x - c • (x : WeightedL2 ρ H) = v
        rw [hxv, hxu]
        module
    have hψcont : Continuous ψ :=
      continuous_fst.prodMk
        (continuous_snd.add
          ((continuous_const : Continuous fun _ : WeightedL2 ρ H × WeightedL2 ρ H ↦ c).smul
            continuous_fst))
    rw [LinearPMap.IsClosed, hpre]
    exact (isClosed_timeDeriv ρ H).preimage hψcont
  have hd : Dense (S.domain : Set (WeightedL2 ρ H)) := by
    rw [LinearPMap.subScalar_domain]
    exact dense_domain_timeDeriv ρ H
  rw [PaperLib.LinearPMap.isMAccretive_iff_adjoint_isAccretive hcl hd]
  refine ⟨(LinearPMap.isAccretive_iff S).mpr fun x ↦ ?_, ?_⟩
  · have hxT : (x : WeightedL2 ρ H) ∈ (timeDeriv ρ H).domain := by
      simpa only [S, LinearPMap.subScalar_domain] using x.2
    rw [LinearPMap.subScalar_apply, inner_sub_right,
      inner_self_timeDeriv ⟨(x : WeightedL2 ρ H), hxT⟩, real_inner_smul_right,
      real_inner_self_eq_norm_sq, RCLike.re_to_real]
    have hdiff : 0 ≤ (ρ - c) * ‖(x : WeightedL2 ρ H)‖ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg _)
    linarith
  · rw [LinearPMap.isAccretive_iff]
    intro y
    have hadj_eq : S† = (timeDeriv ρ H)† -
        ((c • ContinuousLinearMap.id ℝ (WeightedL2 ρ H) : _).toPMap ⊤) := by
      have hsub : S = timeDeriv ρ H +
          ((((-c) • ContinuousLinearMap.id ℝ (WeightedL2 ρ H) : _).toPMap ⊤)) := by
        refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
        · simp only [S, LinearPMap.subScalar_domain, LinearPMap.add_domain,
            LinearMap.toPMap_domain, inf_top_eq]
        · have hxT : (x : WeightedL2 ρ H) ∈ (timeDeriv ρ H).domain := by
            simpa only [S, LinearPMap.subScalar_domain] using hx₁
          change (timeDeriv ρ H).subScalar c ⟨(x : WeightedL2 ρ H), hx₁⟩ =
            timeDeriv ρ H ⟨(x : WeightedL2 ρ H), hxT⟩ + (-c) • (x : WeightedL2 ρ H)
          rw [LinearPMap.subScalar_apply, neg_smul, sub_eq_add_neg]
      have hsc_adj :
          ((-c) • ContinuousLinearMap.id ℝ (WeightedL2 ρ H)).adjoint =
            (-c) • ContinuousLinearMap.id ℝ (WeightedL2 ρ H) := by
        refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
        simp only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply,
          id_eq, real_inner_smul_left, real_inner_smul_right]
      rw [hsub, PaperLib.LinearPMap.adjoint_add_continuousLinearMap (dense_domain_timeDeriv ρ H)]
      refine LinearPMap.ext ?_ fun z hz₁ hz₂ ↦ ?_
      · simp only [LinearPMap.add_domain, LinearPMap.sub_domain, LinearMap.toPMap_domain,
          inf_top_eq]
      · have hz_adj : (z : WeightedL2 ρ H) ∈ (timeDeriv ρ H)†.domain :=
          (Submodule.mem_inf.mp hz₁).1
        change (timeDeriv ρ H)† ⟨(z : WeightedL2 ρ H), hz_adj⟩ +
            ((-c) • ContinuousLinearMap.id ℝ (WeightedL2 ρ H)).adjoint (z : WeightedL2 ρ H) =
          (timeDeriv ρ H)† ⟨(z : WeightedL2 ρ H), hz_adj⟩ -
            (c • ContinuousLinearMap.id ℝ (WeightedL2 ρ H)) (z : WeightedL2 ρ H)
        rw [hsc_adj, _root_.smul_apply, _root_.smul_apply, ContinuousLinearMap.coe_id', id_eq,
          neg_smul, sub_eq_add_neg]
    set wy : WeightedL2 ρ H := (y : WeightedL2 ρ H)
    have hy_td : wy ∈ (timeDeriv ρ H)†.domain := by
      have hy1 : wy ∈ S†.domain := y.2
      rw [hadj_eq] at hy1
      exact (Submodule.mem_inf.mp hy1).1
    have hy_dom : wy ∈ (timeDeriv ρ H).domain := by
      have hy1 := hy_td
      rw [adjoint_timeDeriv_eq] at hy1
      exact (Submodule.mem_inf.mp hy1).1
    have hval : S† y = -timeDeriv ρ H ⟨wy, hy_dom⟩ + (2 * ρ - c) • wy := by
      have h1 : S† y = (timeDeriv ρ H)† ⟨wy, hy_td⟩ - c • wy :=
        (le_of_eq hadj_eq).2 (x := y)
          (y := ⟨wy, Submodule.mem_inf.mpr ⟨hy_td, trivial⟩⟩) rfl
      have h2 : (timeDeriv ρ H)† ⟨wy, hy_td⟩ = -timeDeriv ρ H ⟨wy, hy_dom⟩ + (2 * ρ) • wy :=
        (le_of_eq (adjoint_timeDeriv_eq ρ H)).2 (x := ⟨wy, hy_td⟩)
          (y := ⟨wy, Submodule.mem_inf.mpr ⟨hy_dom, trivial⟩⟩) rfl
      rw [h1, h2]
      module
    rw [RCLike.re_to_real, hval]
    change ⟪wy, -timeDeriv ρ H ⟨wy, hy_dom⟩ + (2 * ρ - c) • wy⟫_ℝ ≥ 0
    rw [inner_add_right, inner_neg_right, inner_smul_right,
      inner_self_timeDeriv ⟨wy, hy_dom⟩, real_inner_self_eq_norm_sq]
    have hdiff : 0 ≤ (ρ - c) * ‖wy‖ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg _)
    linarith

/-- For `ρ ≥ 0` (in particular `ρ > 0`), `timeDeriv ρ H` is m-accretive on `WeightedL2 ρ H`. -/
theorem isMAccretive_timeDeriv {ρ : ℝ} (hρ : 0 ≤ ρ) :
    PaperLib.LinearPMap.IsMAccretive (timeDeriv ρ H) := by
  have hsub := isMAccretive_timeDeriv_subScalar (ρ := ρ) (H := H) (c := 0) hρ
  rwa [LinearPMap.subScalar_zero] at hsub

/-- For any `ρ : ℝ` and `lam > -ρ`, `-lam` lies in the resolvent set of `timeDeriv ρ H`. -/
theorem neg_mem_resolventSet_timeDeriv {ρ lam : ℝ} (hlam : -ρ < lam) :
    (-lam) ∈ (timeDeriv ρ H).resolventSet := by
  have hc : (lam + ρ) / 2 > 0 := by linarith
  let S := (timeDeriv ρ H).subScalar (ρ - (lam + ρ) / 2)
  have hshift : PaperLib.LinearPMap.IsMAccretive S :=
    isMAccretive_timeDeriv_subScalar (ρ := ρ) (H := H) (by linarith)
  have hres := hshift.neg_mem_resolventSet hc
  have hR := LinearPMap.isResolventAt_resolvent hres
  let R : WeightedL2 ρ H →L[ℝ] WeightedL2 ρ H := S.resolvent (-((lam + ρ) / 2))
  have hdom : ∀ y : WeightedL2 ρ H, R y ∈ (timeDeriv ρ H).domain := fun y ↦ by
    simpa only [S, LinearPMap.subScalar_domain] using hR.mem_domain y
  have hcoeff : -((lam + ρ) / 2) + (ρ - (lam + ρ) / 2) = -lam := by ring
  refine LinearPMap.IsResolventAt.mem_resolventSet (A := timeDeriv ρ H) (R := R)
    ⟨hdom, fun y ↦ ?_, fun x ↦ ?_⟩
  · have hsm := hR.smul_sub_apply y
    rw [LinearPMap.subScalar_apply] at hsm
    have heq : (-((lam + ρ) / 2)) • R y -
          (timeDeriv ρ H ⟨R y, hdom y⟩ - (ρ - (lam + ρ) / 2) • R y) =
        (-lam) • R y - timeDeriv ρ H ⟨R y, hdom y⟩ := by
      calc (-((lam + ρ) / 2)) • R y -
            (timeDeriv ρ H ⟨R y, hdom y⟩ - (ρ - (lam + ρ) / 2) • R y)
          = (-((lam + ρ) / 2) + (ρ - (lam + ρ) / 2)) • R y - timeDeriv ρ H ⟨R y, hdom y⟩ := by
            rw [add_smul]; module
        _ = (-lam) • R y - timeDeriv ρ H ⟨R y, hdom y⟩ := by rw [hcoeff]
    rwa [heq] at hsm
  · have hxS : (x : WeightedL2 ρ H) ∈ S.domain := by
      simpa only [S, LinearPMap.subScalar_domain] using x.2
    have hleft := hR.apply_smul_sub ⟨(x : WeightedL2 ρ H), hxS⟩
    rw [LinearPMap.subScalar_apply] at hleft
    have heq : (-((lam + ρ) / 2)) • (x : WeightedL2 ρ H) -
          (timeDeriv ρ H x - (ρ - (lam + ρ) / 2) • (x : WeightedL2 ρ H)) =
        (-lam) • (x : WeightedL2 ρ H) - timeDeriv ρ H x := by
      calc (-((lam + ρ) / 2)) • (x : WeightedL2 ρ H) -
            (timeDeriv ρ H x - (ρ - (lam + ρ) / 2) • (x : WeightedL2 ρ H))
          = (-((lam + ρ) / 2) + (ρ - (lam + ρ) / 2)) • (x : WeightedL2 ρ H) -
              timeDeriv ρ H x := by
            rw [add_smul]; module
        _ = (-lam) • (x : WeightedL2 ρ H) - timeDeriv ρ H x := by rw [hcoeff]
    rwa [heq] at hleft

/-- Exact resolvent bound `‖(timeDeriv ρ H).resolvent (-lam)‖ ≤ (lam + ρ)⁻¹` for `lam > -ρ`. -/
theorem norm_resolvent_neg_timeDeriv_le {ρ lam : ℝ} (hlam : -ρ < lam) :
    ‖(timeDeriv ρ H).resolvent (-lam)‖ ≤ (lam + ρ)⁻¹ := by
  have hres := neg_mem_resolventSet_timeDeriv (H := H) hlam
  have hR := LinearPMap.isResolventAt_resolvent hres
  have hpos : 0 < lam + ρ := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hpos.le) fun y ↦ ?_
  let x : (timeDeriv ρ H).domain := ⟨(timeDeriv ρ H).resolvent (-lam) y, hR.mem_domain y⟩
  have hxy : (-lam) • (x : WeightedL2 ρ H) - timeDeriv ρ H x = y := hR.smul_sub_apply y
  have hinner : (lam + ρ) * ‖(x : WeightedL2 ρ H)‖ ^ 2 ≤ ‖(x : WeightedL2 ρ H)‖ * ‖y‖ := by
    have heq : ⟪(x : WeightedL2 ρ H), -y⟫_ℝ = (lam + ρ) * ‖(x : WeightedL2 ρ H)‖ ^ 2 := by
      have hneg_y : -y = timeDeriv ρ H x + lam • (x : WeightedL2 ρ H) := by
        rw [← hxy]; module
      rw [hneg_y, inner_add_right, inner_self_timeDeriv, inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    calc (lam + ρ) * ‖(x : WeightedL2 ρ H)‖ ^ 2
        = ⟪(x : WeightedL2 ρ H), -y⟫_ℝ := heq.symm
      _ ≤ ‖⟪(x : WeightedL2 ρ H), -y⟫_ℝ‖ := le_abs_self _
      _ ≤ ‖(x : WeightedL2 ρ H)‖ * ‖-y‖ := norm_inner_le_norm _ _
      _ = ‖(x : WeightedL2 ρ H)‖ * ‖y‖ := by rw [norm_neg]
  by_cases hx0 : (x : WeightedL2 ρ H) = 0
  · change ‖(x : WeightedL2 ρ H)‖ ≤ (lam + ρ)⁻¹ * ‖y‖
    rw [hx0, norm_zero]
    positivity
  · have hxpos : 0 < ‖(x : WeightedL2 ρ H)‖ := norm_pos_iff.mpr hx0
    have hmul : (lam + ρ) * ‖(x : WeightedL2 ρ H)‖ ≤ ‖y‖ := by
      nlinarith [sq (‖(x : WeightedL2 ρ H)‖)]
    change ‖(x : WeightedL2 ρ H)‖ ≤ (lam + ρ)⁻¹ * ‖y‖
    rw [inv_mul_eq_div, le_div_iff₀' hpos]
    exact hmul

/-- Resolvent bound `‖PaperLib.LinearPMap.invAddSmul (timeDeriv ρ H) eps‖ ≤ (1 + eps * ρ)⁻¹`
for `eps > 0` with `1 + eps * ρ > 0`. -/
theorem norm_invAddSmul_timeDeriv_le {ρ eps : ℝ} (heps : 0 < eps) (hpos : 0 < 1 + eps * ρ) :
    ‖PaperLib.LinearPMap.invAddSmul (timeDeriv ρ H) eps‖ ≤ (1 + eps * ρ)⁻¹ := by
  rw [PaperLib.LinearPMap.invAddSmul_def, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (inv_pos.mpr heps)]
  have hlam : -ρ < eps⁻¹ := by
    have hmul : eps * (-ρ) < eps * eps⁻¹ := by
      rw [mul_inv_cancel₀ heps.ne']
      linarith
    exact lt_of_mul_lt_mul_left hmul heps.le
  have hbd := norm_resolvent_neg_timeDeriv_le (H := H) hlam
  calc eps⁻¹ * ‖(timeDeriv ρ H).resolvent (-eps⁻¹)‖
      ≤ eps⁻¹ * (eps⁻¹ + ρ)⁻¹ := mul_le_mul_of_nonneg_left hbd (inv_pos.mpr heps).le
    _ = (1 + eps * ρ)⁻¹ := by
        have hne : eps ≠ 0 := heps.ne'
        field_simp

end MAccretive

section Witnesses

-- Concrete non-vacuity witness on `WeightedL2 1 ℝ`: the bump function `φ` lies in
-- `(timeDeriv 1 ℝ).domain` with `0 < ‖φ‖`, `⟪∂₀ φ, φ⟫ = ‖φ‖²`, and `timeDeriv 1 ℝ` is m-accretive.
example :
    ∃ (φ : 𝓓((⊤ : Opens ℝ), ℝ)),
      testFunWeightedL2 1 ℝ φ ∈ (timeDeriv 1 ℝ).domain ∧
      0 < ‖testFunWeightedL2 1 ℝ φ‖ ∧
      ⟪timeDeriv 1 ℝ ⟨testFunWeightedL2 1 ℝ φ, testFunWeightedL2_mem_timeDeriv_domain φ⟩,
        testFunWeightedL2 1 ℝ φ⟫_ℝ = ‖testFunWeightedL2 1 ℝ φ‖ ^ 2 ∧
      PaperLib.LinearPMap.IsMAccretive (timeDeriv 1 ℝ) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨⇑b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  have hne : testFunWeightedL2 1 ℝ φ ≠ 0 := by
    intro h0
    have hae : (φ : ℝ → ℝ) =ᵐ[volume] 0 := by
      filter_upwards [coeFn_testFunWeightedL2 1 φ,
        (volume_absolutelyContinuous_expWeightMeasure 1).ae_eq (Lp.coeFn_zero ℝ 2
          (expWeightMeasure 1))] with t h1 h2
      rw [← h1, h0, h2]
    have hzero : (φ : ℝ → ℝ) = 0 :=
      (Continuous.ae_eq_iff_eq volume φ.continuous continuous_zero).mp hae
    have hb0 : b 0 = 0 := congrFun hzero 0
    have hbpos : 0 < b 0 := b.pos_of_mem_ball (Metric.mem_ball_self two_pos)
    linarith
  have hmem := testFunWeightedL2_mem_timeDeriv_domain (ρ := 1) φ
  have hself := inner_timeDeriv_self (ρ := 1) (H := ℝ) ⟨testFunWeightedL2 1 ℝ φ, hmem⟩
  rw [one_mul] at hself
  exact ⟨φ, hmem, norm_pos_iff.mpr hne, hself, isMAccretive_timeDeriv (H := ℝ) zero_le_one⟩

end Witnesses

end PaperLib.WeightedEvolution
