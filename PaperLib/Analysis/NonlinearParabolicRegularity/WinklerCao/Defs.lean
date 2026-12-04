/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Homogeneous Neumann Heat-Semigroup Dispersive Definitions, Kernels, and `C^0`-Core Bridges

This module provides (under standard Lean axioms) the canonical definitions, modular semigroup and
dispersive-estimate structures, projection API, Euler Gamma Duhamel kernel theorems, and
`C^0`-core convergence bridges for homogeneous Neumann heat-semigroup dispersive estimates on
bounded Euclidean domains `Ω ⊆ ℝⁿ`.

## Main definitions

* `PaperLib.Analysis.NonlinearParabolicRegularity.continuousOnClosureToLp`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.continuousOnClosureVecToLp`:
  canonical embeddings of scalar and vector functions continuous on `closure Ω` into `Lp`.
* `PaperLib.Analysis.NonlinearParabolicRegularity.IsClassicalNeumannHeatSolution`:
  classical smooth solution predicate for the homogeneous Neumann heat IBVP on
  `closure Ω × [0, ∞)` using `ContDiffWithinAt` on `closure Ω × (0, ∞)` and the intrinsic
  inward-ray boundary derivative condition.
* `PaperLib.Analysis.NonlinearParabolicRegularity.IsLpSemigroup`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.IsScalarNeumannDispersive`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.IsGradHeatSmoothing`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.IsGradPropDispersive`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.IsDivHeatSmoothing`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.IsNeumannClassicalCompat`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.IsNeumannDispersiveFamily`:
  modular `Lp` semigroup, dispersive, smoothing, duality, and classical-compatibility structures.
* `PaperLib.Analysis.NonlinearParabolicRegularity.smoothingExponent`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.duhamelKernelIntegral`:
  critical temporal singularity exponent `1 / 2 + n / (2 * p₀)` and closed-form Euler Gamma
  Duhamel kernel integral `ν⁻¹ + Γ(1 - β) * ν ^ (β - 1)`.

## Main results

* `PaperLib.Analysis.NonlinearParabolicRegularity.memLp_of_continuousOn_closure`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.coeFn_continuousOnClosureToLp`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.continuousOnClosureToLp_const`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.coeFn_continuousOnClosureVecToLp`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.continuousOnClosureVecToLp_const`.
* `PaperLib.Analysis.NonlinearParabolicRegularity.IsLpSemigroup.comp_add_self` and the
  projection API on `IsNeumannDispersiveFamily`.
* `PaperLib.Analysis.NonlinearParabolicRegularity.duhamelKernelIntegral_pos`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.smoothingExponent_lt_one`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.integrableOn_one_add_rpow_neg_mul_exp_neg`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.integral_Ioi_one_add_rpow_neg_mul_exp_neg`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.integral_Icc_duhamelKernel_le`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.tendsto_integral_Ioi_duhamelKernel_tail`.
* `PaperLib.Analysis.NonlinearParabolicRegularity.tendsto_heatOp_zero_of_isNeumannDispersiveFamily`,
  `PaperLib.Analysis.NonlinearParabolicRegularity`
  `.tendsto_gradPropOp_zero_of_isNeumannDispersiveFamily`.

## References

* E. B. Davies, *Heat Kernels and Spectral Theory*, Cambridge University Press (1989),
  DOI:10.1017/CBO9780511566158.
* O. A. Ladyzhenskaya, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasi-linear Equations
  of Parabolic Type*, American Mathematical Society (1968), DOI:10.1090/mmono/023.
* M. Winkler, *Aggregation vs. global diffusive behavior in the higher-dimensional Keller-Segel
  model*, J. Differential Equations 248 (2010), 2889–2905, DOI:10.1016/j.jde.2010.02.008.
* X. Cao, *Global bounded solutions of the higher-dimensional Keller-Segel system under smallness
  conditions in optimal spaces*, Discrete Contin. Dyn. Syst. 35 (2015), 1891–1904,
  DOI:10.3934/dcds.2015.35.1891.
-/

noncomputable section

namespace PaperLib.Analysis.NonlinearParabolicRegularity

open Filter MeasureTheory Set Topology
open TauCeti.PDE (IsSmoothBoundedDomain IsSmoothConnectedDomain HasInwardUnitNormalAt
  sum_diag_hessianMatrix_eq_laplacian hessianMatrix_neg)
open scoped ContDiff ENNReal InnerProductSpace

/-! ### Continuous-on-Closure `Lp` Embeddings -/

section ContinuousOnClosureEmbeddings

variable {n : ℕ}

/-- Every function continuous on `closure Ω` belongs to `MemLp f r (volume.restrict Ω)` for any
bounded measurable set `Ω ⊆ ℝⁿ` and `r : ℝ≥0∞`. -/
public theorem memLp_of_continuousOn_closure {E : Type*} [NormedAddCommGroup E]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (r : ℝ≥0∞) {f : EuclideanSpace ℝ (Fin n) → E} (hf : ContinuousOn f (closure Ω)) :
    MemLp f r (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩb.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable hΩm) C
    ((ae_restrict_mem hΩm).mono fun x hx ↦ hC x (subset_closure hx))

/-- Embeds a scalar function `u₀ : ℝⁿ → ℝ` continuous on `closure Ω` into
`Lp ℝ r (volume.restrict Ω)` for bounded measurable `Ω`, returning `0` outside the domain
hypotheses. -/
public def continuousOnClosureToLp (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ≥0∞)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) : Lp ℝ r (volume.restrict Ω) := by
  classical
  exact if h : MeasurableSet Ω ∧ Bornology.IsBounded Ω ∧ ContinuousOn u₀ (closure Ω) then
    (memLp_of_continuousOn_closure h.1 h.2.1 r h.2.2).toLp u₀
  else 0

/-- Unfolding of `continuousOnClosureToLp` when `Ω` is measurable and bounded and `u₀` is
continuous on `closure Ω`. -/
public theorem continuousOnClosureToLp_eq_toLp {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (r : ℝ≥0∞)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀ : ContinuousOn u₀ (closure Ω)) :
    continuousOnClosureToLp Ω r u₀ = (memLp_of_continuousOn_closure hΩm hΩb r hu₀).toLp u₀ := by
  classical
  exact dite_eq_left ⟨hΩm, hΩb, hu₀⟩

/-- Vanishing of `continuousOnClosureToLp` outside the domain and continuity hypotheses. -/
public theorem continuousOnClosureToLp_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin n))} (r : ℝ≥0∞)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ¬ (MeasurableSet Ω ∧ Bornology.IsBounded Ω ∧ ContinuousOn u₀ (closure Ω))) :
    continuousOnClosureToLp Ω r u₀ = 0 := by
  classical
  exact dite_eq_right h

/-- Almost-everywhere agreement of `continuousOnClosureToLp` with `u₀` on a bounded measurable
domain `Ω` when `u₀` is continuous on `closure Ω`. -/
public theorem coeFn_continuousOnClosureToLp {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (r : ℝ≥0∞)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀ : ContinuousOn u₀ (closure Ω)) :
    (continuousOnClosureToLp Ω r u₀ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] u₀ := by
  rw [continuousOnClosureToLp_eq_toLp hΩm hΩb r hu₀]
  exact MemLp.coeFn_toLp _

/-- On constant scalar functions `x ↦ c`, `continuousOnClosureToLp` equals `Lp.const`. -/
@[simp]
public theorem continuousOnClosureToLp_const {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (r : ℝ≥0∞) (c : ℝ) :
    continuousOnClosureToLp Ω r (fun _ ↦ c) =
      @Lp.const _ _ _ r (volume.restrict Ω) _ ⟨by simpa using hΩb.measure_lt_top⟩ c := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩb.measure_lt_top⟩
  rw [Lp.ext_iff]
  exact (coeFn_continuousOnClosureToLp hΩm hΩb r continuousOn_const).trans
    (Lp.coeFn_const r (volume.restrict Ω) c).symm

/-- Embeds a vector field `V₀ : ℝⁿ → ℝⁿ` continuous on `closure Ω` into
`Lp (EuclideanSpace ℝ (Fin n)) r (volume.restrict Ω)` for bounded measurable `Ω`, returning `0`
outside the domain hypotheses. -/
public def continuousOnClosureVecToLp (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ≥0∞)
    (V₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Lp (EuclideanSpace ℝ (Fin n)) r (volume.restrict Ω) := by
  classical
  exact if h : MeasurableSet Ω ∧ Bornology.IsBounded Ω ∧ ContinuousOn V₀ (closure Ω) then
    (memLp_of_continuousOn_closure h.1 h.2.1 r h.2.2).toLp V₀
  else 0

/-- Unfolding of `continuousOnClosureVecToLp` when `Ω` is measurable and bounded and `V₀` is
continuous on `closure Ω`. -/
public theorem continuousOnClosureVecToLp_eq_toLp {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (r : ℝ≥0∞)
    {V₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV₀ : ContinuousOn V₀ (closure Ω)) :
    continuousOnClosureVecToLp Ω r V₀ =
      (memLp_of_continuousOn_closure hΩm hΩb r hV₀).toLp V₀ := by
  classical
  exact dite_eq_left ⟨hΩm, hΩb, hV₀⟩

/-- Vanishing of `continuousOnClosureVecToLp` outside the domain and continuity hypotheses. -/
public theorem continuousOnClosureVecToLp_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin n))} (r : ℝ≥0∞)
    {V₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h : ¬ (MeasurableSet Ω ∧ Bornology.IsBounded Ω ∧ ContinuousOn V₀ (closure Ω))) :
    continuousOnClosureVecToLp Ω r V₀ = 0 := by
  classical
  exact dite_eq_right h

/-- Almost-everywhere agreement of `continuousOnClosureVecToLp` with `V₀` on a bounded measurable
domain `Ω` when `V₀` is continuous on `closure Ω`. -/
public theorem coeFn_continuousOnClosureVecToLp {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (r : ℝ≥0∞)
    {V₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV₀ : ContinuousOn V₀ (closure Ω)) :
    (continuousOnClosureVecToLp Ω r V₀ :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict Ω] V₀ := by
  rw [continuousOnClosureVecToLp_eq_toLp hΩm hΩb r hV₀]
  exact MemLp.coeFn_toLp _

/-- On constant vector fields `x ↦ v`, `continuousOnClosureVecToLp` equals `Lp.const`. -/
@[simp]
public theorem continuousOnClosureVecToLp_const {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (r : ℝ≥0∞)
    (v : EuclideanSpace ℝ (Fin n)) :
    continuousOnClosureVecToLp Ω r (fun _ ↦ v) =
      @Lp.const _ _ _ r (volume.restrict Ω) _ ⟨by simpa using hΩb.measure_lt_top⟩ v := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩb.measure_lt_top⟩
  rw [Lp.ext_iff]
  exact (coeFn_continuousOnClosureVecToLp hΩm hΩb r continuousOn_const).trans
    (Lp.coeFn_const r (volume.restrict Ω) v).symm

end ContinuousOnClosureEmbeddings

/-! ### Classical Homogeneous Neumann Heat Solutions & Modular Dispersive Structures -/

section NeumannDispersiveDefinitions

variable {n : ℕ}

/-- Classical smooth solution of the homogeneous Neumann heat IBVP on `closure Ω × [0, ∞)` with
initial datum `u₀ : ℝⁿ → ℝ`, formulated intrinsically via `ContDiffWithinAt` on
`closure Ω × (0, ∞)` and vanishing inward-ray boundary derivative along every inward unit
normal. -/
public def IsClassicalNeumannHeatSolution (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Ici (0 : ℝ)) ∧
    (∀ z ∈ closure Ω ×ˢ Ioi (0 : ℝ),
      ContDiffWithinAt ℝ ∞ (Function.uncurry u) (closure Ω ×ˢ Ioi (0 : ℝ)) z) ∧
    (∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
      deriv (u x) t = Laplacian.laplacian (fun y ↦ u y t) x) ∧
    (∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t →
      ∀ ν : EuclideanSpace ℝ (Fin n), HasInwardUnitNormalAt Ω ν x →
        HasDerivWithinAt (fun r : ℝ ↦ u (x + r • ν) t) 0 (Ici (0 : ℝ)) 0) ∧
    ∀ x ∈ closure Ω, u x 0 = u₀ x

/-- Definitional equivalence characterizing `IsClassicalNeumannHeatSolution`. -/
@[grind =]
public theorem isClassicalNeumannHeatSolution_iff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsClassicalNeumannHeatSolution Ω u₀ u ↔
      ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Ici (0 : ℝ)) ∧
        (∀ z ∈ closure Ω ×ˢ Ioi (0 : ℝ),
          ContDiffWithinAt ℝ ∞ (Function.uncurry u) (closure Ω ×ˢ Ioi (0 : ℝ)) z) ∧
        (∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
          deriv (u x) t = Laplacian.laplacian (fun y ↦ u y t) x) ∧
        (∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t →
          ∀ ν : EuclideanSpace ℝ (Fin n), HasInwardUnitNormalAt Ω ν x →
            HasDerivWithinAt (fun r : ℝ ↦ u (x + r • ν) t) 0 (Ici (0 : ℝ)) 0) ∧
        ∀ x ∈ closure Ω, u x 0 = u₀ x := by
  rw [IsClassicalNeumannHeatSolution]

/-- Multi-exponent `Lp` semigroup law on an admissible exponent predicate `P : ℝ≥0∞ → Prop`:
`T p p 0 = id` and `T p r (t + s) = (T q r t).comp (T p q s)` for `t, s > 0`. -/
public structure IsLpSemigroup {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (P : ℝ≥0∞ → Prop)
    (T : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
      Lp F q (volume.restrict Ω) →L[ℝ] Lp F p (volume.restrict Ω)) : Prop where
  /-- Identity at `t = 0` for every admissible exponent `p`. -/
  zero_self : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], P p → T p p 0 = ContinuousLinearMap.id ℝ _
  /-- Semigroup composition law across admissible exponents `p, q, r` for `t, s > 0`. -/
  comp_add : ∀ (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)],
    P p → P q → P r → ∀ {t s : ℝ}, 0 < t → 0 < s →
      T p r (t + s) = (T q r t).comp (T p q s)

/-- Diagonal semigroup composition `T p p (t + s) = (T p p t).comp (T p p s)` for all `0 ≤ t`,
`0 ≤ s` at any admissible exponent `p`. -/
public theorem IsLpSemigroup.comp_add_self {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {P : ℝ≥0∞ → Prop}
    {T : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
      Lp F q (volume.restrict Ω) →L[ℝ] Lp F p (volume.restrict Ω)}
    (hT : IsLpSemigroup Ω P T) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : P p)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    T p p (t + s) = (T p p t).comp (T p p s) := by
  rcases ht.eq_or_lt with rfl | ht'
  · rw [zero_add, hT.zero_self p hp, ContinuousLinearMap.id_comp]
  · rcases hs.eq_or_lt with rfl | hs'
    · rw [add_zero, hT.zero_self p hp, ContinuousLinearMap.comp_id]
    · exact hT.comp_add p p p hp hp hp ht' hs'

/-- Scalar homogeneous Neumann heat-semigroup dispersive estimates on `Ω` with spectral gap
`lam₁ > 0` and dispersive constant `k₁ > 0`. -/
public structure IsScalarNeumannDispersive (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (lam₁ k₁ : ℝ)
    (heatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
      Lp ℝ q (volume.restrict Ω) →L[ℝ] Lp ℝ p (volume.restrict Ω)) : Prop where
  /-- Strict positivity of the Neumann spectral gap `lam₁`. -/
  lam₁_pos : 0 < lam₁
  /-- Strict positivity of the scalar dispersive constant `k₁`. -/
  k₁_pos : 0 < k₁
  /-- Full-range `Lp` semigroup law for `heatOp` on `1 ≤ p ≤ ∞`. -/
  semigroup : IsLpSemigroup Ω (fun _ ↦ True) heatOp
  /-- Zero-mean `L^q → L^p` dispersive estimate (`1 ≤ q ≤ p ≤ ∞`, `t > 0`). -/
  norm_le : ∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p → ∀ {t : ℝ}, 0 < t →
    ∀ w : Lp ℝ q (volume.restrict Ω), ∫ x in Ω, w x = 0 →
      ‖heatOp q p t w‖ ≤
        k₁ * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
          Real.exp (-lam₁ * t) * ‖w‖
  /-- Diagonal zero-mean `L^p → L^p` exponential decay (`1 ≤ p ≤ ∞`, `t ≥ 0`). -/
  norm_self_le : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], ∀ {t : ℝ}, 0 ≤ t →
    ∀ w : Lp ℝ p (volume.restrict Ω), ∫ x in Ω, w x = 0 →
      ‖heatOp p p t w‖ ≤ k₁ * Real.exp (-lam₁ * t) * ‖w‖

/-- Gradient-heat `L^q → L^p` smoothing estimate on `Ω` with spectral gap `lam₁` and constant
`k₂ > 0`. -/
public structure IsGradHeatSmoothing (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (lam₁ k₂ : ℝ)
    (gradHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
      Lp ℝ q (volume.restrict Ω) →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω)) : Prop where
  /-- Strict positivity of the gradient-heat smoothing constant `k₂`. -/
  k₂_pos : 0 < k₂
  /-- Gradient-heat `L^q → L^p` smoothing bound (`1 ≤ q ≤ p ≤ ∞`, `t > 0`). -/
  norm_le : ∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p → ∀ {t : ℝ}, 0 < t →
    ∀ w : Lp ℝ q (volume.restrict Ω),
      ‖gradHeatOp q p t w‖ ≤
        k₂ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
          Real.exp (-lam₁ * t) * ‖w‖

/-- Gradient-propagator `Lp` semigroup, dispersive estimates, and weak-gradient intertwining with
`gradHeatOp` on `2 ≤ q ≤ p < ∞`. -/
public structure IsGradPropDispersive (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (lam₁ k₃ : ℝ)
    (gradPropOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
      Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω) →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω))
    (gradHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
      Lp ℝ q (volume.restrict Ω) →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω)) : Prop where
  /-- Strict positivity of the gradient-propagator dispersive constant `k₃`. -/
  k₃_pos : 0 < k₃
  /-- `Lp` semigroup law for `gradPropOp` on `2 ≤ p < ∞`. -/
  semigroup : IsLpSemigroup Ω (fun p ↦ 2 ≤ p ∧ p < ⊤) gradPropOp
  /-- Gradient-propagator `L^q → L^p` dispersive bound (`2 ≤ q ≤ p < ∞`, `t > 0`). -/
  norm_le : ∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], 2 ≤ q → q ≤ p → p < ⊤ →
    ∀ {t : ℝ}, 0 < t → ∀ V : Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω),
      ‖gradPropOp q p t V‖ ≤
        k₃ * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
          Real.exp (-lam₁ * t) * ‖V‖
  /-- Diagonal `L^p → L^p` exponential decay (`2 ≤ p < ∞`, `t ≥ 0`). -/
  norm_self_le : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 ≤ p → p < ⊤ → ∀ {t : ℝ}, 0 ≤ t →
    ∀ V : Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω),
      ‖gradPropOp p p t V‖ ≤ k₃ * Real.exp (-lam₁ * t) * ‖V‖
  /-- Weak-gradient intertwining `gradPropOp p p t [∇u₀]_p = gradHeatOp p p t [u₀]_p`. -/
  intertwine : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 ≤ p → p < ⊤ → ∀ {t : ℝ}, 0 < t →
    ∀ u₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn u₀ (closure Ω) → DifferentiableOn ℝ u₀ Ω →
      ContinuousOn (gradient u₀) (closure Ω) →
      gradPropOp p p t (continuousOnClosureVecToLp Ω p (gradient u₀)) =
        gradHeatOp p p t (continuousOnClosureToLp Ω p u₀)

/-- Divergence-heat `L^q → L^p` smoothing bound and Green duality with `gradHeatOp` for
`1 < q ≤ p ≤ ∞`. -/
public structure IsDivHeatSmoothing (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (lam₁ k₄ : ℝ)
    (divHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
      Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω) →L[ℝ]
        Lp ℝ p (volume.restrict Ω))
    (gradHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
      Lp ℝ q (volume.restrict Ω) →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω)) : Prop where
  /-- Strict positivity of the divergence-heat smoothing constant `k₄`. -/
  k₄_pos : 0 < k₄
  /-- Divergence-heat `L^q → L^p` smoothing bound (`1 < q ≤ p ≤ ∞`, `t > 0`). -/
  norm_le : ∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], 1 < q → q ≤ p →
    ∀ {t : ℝ}, 0 < t → ∀ W : Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω),
      ‖divHeatOp q p t W‖ ≤
        k₄ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
          Real.exp (-lam₁ * t) * ‖W‖
  /-- Green duality pairing between `divHeatOp` and `gradHeatOp` for Hölder-conjugate exponents. -/
  duality : ∀ (q p q' p' : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)]
    [Fact (1 ≤ q')] [Fact (1 ≤ p')],
    1 < q → q ≤ p → ENNReal.HolderConjugate q q' → ENNReal.HolderConjugate p p' →
    ∀ {t : ℝ}, 0 < t →
      ∀ (W : Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω))
        (φ : Lp ℝ p' (volume.restrict Ω)),
        ∫ x in Ω, (divHeatOp q p t W) x * φ x =
          -∫ x in Ω, inner ℝ (W x) ((gradHeatOp p' q' t φ) x)

/-- Classical `C(closure Ω)` and Neumann-compatible `C¹(closure Ω)` heat-equation compatibility
for `heatOp` and `gradHeatOp`. -/
public structure IsNeumannClassicalCompat (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (heatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
      Lp ℝ q (volume.restrict Ω) →L[ℝ] Lp ℝ p (volume.restrict Ω))
    (gradHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
      Lp ℝ q (volume.restrict Ω) →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω)) : Prop where
  /-- Classical `C(closure Ω)` homogeneous Neumann heat compatibility. -/
  continuousOn_compat : ∀ u₀ : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn u₀ (closure Ω) →
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      IsClassicalNeumannHeatSolution Ω u₀ u ∧
      ∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p →
        ∀ {t : ℝ}, 0 < t →
          ((heatOp q p t (continuousOnClosureToLp Ω q u₀) :
              EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] fun x ↦ u x t) ∧
          ((gradHeatOp q p t (continuousOnClosureToLp Ω q u₀) :
              EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict Ω]
            fun x ↦ gradient (fun y ↦ u y t) x)
  /-- Classical `C¹(closure Ω)` Neumann-compatible gradient-heat compatibility. -/
  c1_compat : ∀ u₀ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContinuousOn u₀ (closure Ω) → DifferentiableOn ℝ u₀ Ω →
    ContinuousOn (gradient u₀) (closure Ω) →
    (∀ x ∈ frontier Ω, ∀ ν : EuclideanSpace ℝ (Fin n), HasInwardUnitNormalAt Ω ν x →
      inner ℝ (gradient u₀ x) ν = 0) →
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      IsClassicalNeumannHeatSolution Ω u₀ u ∧
      ContinuousOn
        (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ u y z.2) z.1)
        (closure Ω ×ˢ Ici (0 : ℝ)) ∧
      ∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p →
        ∀ {t : ℝ}, 0 < t →
          ((heatOp q p t (continuousOnClosureToLp Ω q u₀) :
              EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] fun x ↦ u x t) ∧
          ((gradHeatOp q p t (continuousOnClosureToLp Ω q u₀) :
              EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict Ω]
            fun x ↦ gradient (fun y ↦ u y t) x)

/-- Modular homogeneous Neumann heat-semigroup dispersive and classical compatibility structure
over the four `ContinuousLinearMap` operator families on `MeasureTheory.Lp`: scalar heat
`heatOp`, gradient-heat `gradHeatOp`, gradient-propagator `gradPropOp`, and divergence-heat
`divHeatOp`. -/
public structure IsNeumannDispersiveFamily (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (lam₁ k₁ k₂ k₃ k₄ : ℝ)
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
        Lp ℝ p (volume.restrict Ω)) : Prop where
  /-- Measurability of the domain `Ω`. -/
  measurableSet : MeasurableSet Ω
  /-- Boundedness of the domain `Ω`. -/
  isBounded : Bornology.IsBounded Ω
  /-- Scalar Neumann heat semigroup dispersive estimates. -/
  scalar : IsScalarNeumannDispersive Ω lam₁ k₁ heatOp
  /-- Gradient-heat smoothing estimates. -/
  gradHeat : IsGradHeatSmoothing Ω lam₁ k₂ gradHeatOp
  /-- Gradient-propagator semigroup, dispersive estimates, and intertwining. -/
  gradProp : IsGradPropDispersive Ω lam₁ k₃ gradPropOp gradHeatOp
  /-- Divergence-heat smoothing estimates and Green duality. -/
  divHeat : IsDivHeatSmoothing Ω lam₁ k₄ divHeatOp gradHeatOp
  /-- Classical `C(closure Ω)` and `C¹(closure Ω)` Neumann heat compatibility. -/
  compat : IsNeumannClassicalCompat Ω heatOp gradHeatOp

section DispersiveFamilyAPI

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {lam₁ k₁ k₂ k₃ k₄ : ℝ}
  {heatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
    Lp ℝ q (volume.restrict Ω) →L[ℝ] Lp ℝ p (volume.restrict Ω)}
  {gradHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
    Lp ℝ q (volume.restrict Ω) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω)}
  {gradPropOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
    Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω)}
  {divHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
    Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω) →L[ℝ]
      Lp ℝ p (volume.restrict Ω)}
  (h : IsNeumannDispersiveFamily Ω lam₁ k₁ k₂ k₃ k₄ heatOp gradHeatOp gradPropOp divHeatOp)

include h

/-- Measurability of the domain `Ω` in `IsNeumannDispersiveFamily`. -/
public theorem IsNeumannDispersiveFamily.measurableSet_domain : MeasurableSet Ω :=
  h.measurableSet

/-- Boundedness of the domain `Ω` in `IsNeumannDispersiveFamily`. -/
public theorem IsNeumannDispersiveFamily.isBounded_domain : Bornology.IsBounded Ω :=
  h.isBounded

/-- Positivity of the spectral gap `lam₁` in `IsNeumannDispersiveFamily`. -/
public theorem IsNeumannDispersiveFamily.spectralGap_pos : 0 < lam₁ :=
  h.scalar.lam₁_pos

/-- Positivity of the scalar dispersive constant `k₁`. -/
public theorem IsNeumannDispersiveFamily.k₁_pos : 0 < k₁ :=
  h.scalar.k₁_pos

/-- Positivity of the gradient-heat smoothing constant `k₂`. -/
public theorem IsNeumannDispersiveFamily.k₂_pos : 0 < k₂ :=
  h.gradHeat.k₂_pos

/-- Positivity of the gradient-propagator dispersive constant `k₃`. -/
public theorem IsNeumannDispersiveFamily.k₃_pos : 0 < k₃ :=
  h.gradProp.k₃_pos

/-- Positivity of the divergence-heat smoothing constant `k₄`. -/
public theorem IsNeumannDispersiveFamily.k₄_pos : 0 < k₄ :=
  h.divHeat.k₄_pos

/-- Scalar zero-mean `L^q → L^p` dispersive estimate (`1 ≤ q ≤ p ≤ ∞`, `t > 0`). -/
public theorem IsNeumannDispersiveFamily.norm_heatOp_le
    {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)] (hqp : q ≤ p) {t : ℝ} (ht : 0 < t)
    {w : Lp ℝ q (volume.restrict Ω)} (hw : ∫ x in Ω, w x = 0) :
    ‖heatOp q p t w‖ ≤
      k₁ * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
        Real.exp (-lam₁ * t) * ‖w‖ :=
  h.scalar.norm_le q p hqp ht w hw

/-- Identity property `heatOp p p 0 = id` at `t = 0`. -/
public theorem IsNeumannDispersiveFamily.heatOp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    heatOp p p 0 = ContinuousLinearMap.id ℝ _ :=
  h.scalar.semigroup.zero_self p trivial

/-- Semigroup composition `heatOp p r (t + s) = (heatOp q r t).comp (heatOp p q s)` for
`t, s > 0`. -/
public theorem IsNeumannDispersiveFamily.heatOp_comp_add
    (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    heatOp p r (t + s) = (heatOp q r t).comp (heatOp p q s) :=
  h.scalar.semigroup.comp_add p q r trivial trivial trivial ht hs

/-- Diagonal zero-mean `L^p → L^p` exponential decay (`t ≥ 0`). -/
public theorem IsNeumannDispersiveFamily.norm_heatOp_self_le
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {t : ℝ} (ht : 0 ≤ t)
    {w : Lp ℝ p (volume.restrict Ω)} (hw : ∫ x in Ω, w x = 0) :
    ‖heatOp p p t w‖ ≤ k₁ * Real.exp (-lam₁ * t) * ‖w‖ :=
  h.scalar.norm_self_le p ht w hw

/-- Gradient-heat `L^q → L^p` smoothing estimate (`1 ≤ q ≤ p ≤ ∞`, `t > 0`). -/
public theorem IsNeumannDispersiveFamily.norm_gradHeatOp_le
    {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)] (hqp : q ≤ p) {t : ℝ} (ht : 0 < t)
    (w : Lp ℝ q (volume.restrict Ω)) :
    ‖gradHeatOp q p t w‖ ≤
      k₂ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
        Real.exp (-lam₁ * t) * ‖w‖ :=
  h.gradHeat.norm_le q p hqp ht w

/-- Gradient-propagator `L^q → L^p` dispersive bound (`2 ≤ q ≤ p < ∞`, `t > 0`). -/
public theorem IsNeumannDispersiveFamily.norm_gradPropOp_le
    {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)] (hq2 : 2 ≤ q) (hqp : q ≤ p) (hpt : p < ⊤)
    {t : ℝ} (ht : 0 < t) (V : Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω)) :
    ‖gradPropOp q p t V‖ ≤
      k₃ * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
        Real.exp (-lam₁ * t) * ‖V‖ :=
  h.gradProp.norm_le q p hq2 hqp hpt ht V

/-- Identity property `gradPropOp p p 0 = id` at `t = 0` (`2 ≤ p < ∞`). -/
public theorem IsNeumannDispersiveFamily.gradPropOp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp2 : 2 ≤ p) (hpt : p < ⊤) :
    gradPropOp p p 0 = ContinuousLinearMap.id ℝ _ :=
  h.gradProp.semigroup.zero_self p ⟨hp2, hpt⟩

/-- Semigroup composition `gradPropOp p r (t + s) = (gradPropOp q r t).comp (gradPropOp p q s)`
for `2 ≤ p, q, r < ∞` and `t, s > 0`. -/
public theorem IsNeumannDispersiveFamily.gradPropOp_comp_add
    (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (hp2 : 2 ≤ p) (hpt : p < ⊤) (hq2 : 2 ≤ q) (hqt : q < ⊤) (hr2 : 2 ≤ r) (hrt : r < ⊤)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    gradPropOp p r (t + s) = (gradPropOp q r t).comp (gradPropOp p q s) :=
  h.gradProp.semigroup.comp_add p q r ⟨hp2, hpt⟩ ⟨hq2, hqt⟩ ⟨hr2, hrt⟩ ht hs

/-- Diagonal `L^p → L^p` gradient-propagator exponential decay (`2 ≤ p < ∞`, `t ≥ 0`). -/
public theorem IsNeumannDispersiveFamily.norm_gradPropOp_self_le
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hpt : p < ⊤) {t : ℝ} (ht : 0 ≤ t)
    (V : Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω)) :
    ‖gradPropOp p p t V‖ ≤ k₃ * Real.exp (-lam₁ * t) * ‖V‖ :=
  h.gradProp.norm_self_le p hp2 hpt ht V

/-- Weak-gradient intertwining `gradPropOp p p t [∇u₀]_p = gradHeatOp p p t [u₀]_p`. -/
public theorem IsNeumannDispersiveFamily.gradPropOp_intertwine
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hpt : p < ⊤) {t : ℝ} (ht : 0 < t)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀ : ContinuousOn u₀ (closure Ω))
    (hu₀_diff : DifferentiableOn ℝ u₀ Ω) (hu₀_grad : ContinuousOn (gradient u₀) (closure Ω)) :
    gradPropOp p p t (continuousOnClosureVecToLp Ω p (gradient u₀)) =
      gradHeatOp p p t (continuousOnClosureToLp Ω p u₀) :=
  h.gradProp.intertwine p hp2 hpt ht u₀ hu₀ hu₀_diff hu₀_grad

/-- Divergence-heat `L^q → L^p` smoothing bound (`1 < q ≤ p ≤ ∞`, `t > 0`). -/
public theorem IsNeumannDispersiveFamily.norm_divHeatOp_le
    {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)] (hq : 1 < q) (hqp : q ≤ p) {t : ℝ} (ht : 0 < t)
    (W : Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω)) :
    ‖divHeatOp q p t W‖ ≤
      k₄ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
        Real.exp (-lam₁ * t) * ‖W‖ :=
  h.divHeat.norm_le q p hq hqp ht W

/-- Green duality between `divHeatOp` and `gradHeatOp` for Hölder-conjugate exponents. -/
public theorem IsNeumannDispersiveFamily.divHeatOp_duality
    {q p q' p' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)] [Fact (1 ≤ q')] [Fact (1 ≤ p')]
    (hq : 1 < q) (hqp : q ≤ p) (hqq' : ENNReal.HolderConjugate q q')
    (hpp' : ENNReal.HolderConjugate p p') {t : ℝ} (ht : 0 < t)
    (W : Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω))
    (φ : Lp ℝ p' (volume.restrict Ω)) :
    ∫ x in Ω, (divHeatOp q p t W) x * φ x =
      -∫ x in Ω, inner ℝ (W x) ((gradHeatOp p' q' t φ) x) :=
  h.divHeat.duality q p q' p' hq hqp hqq' hpp' ht W φ

/-- Classical `C(closure Ω)` homogeneous Neumann heat compatibility. -/
public theorem IsNeumannDispersiveFamily.classical_compat
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀ : ContinuousOn u₀ (closure Ω)) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ, IsClassicalNeumannHeatSolution Ω u₀ u ∧
      ∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p → ∀ {t : ℝ}, 0 < t →
        ((heatOp q p t (continuousOnClosureToLp Ω q u₀) :
            EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] fun x ↦ u x t) ∧
        ((gradHeatOp q p t (continuousOnClosureToLp Ω q u₀) :
            EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict Ω]
          fun x ↦ gradient (fun y ↦ u y t) x) :=
  h.compat.continuousOn_compat u₀ hu₀

/-- Classical `C¹(closure Ω)` Neumann-compatible gradient-heat compatibility. -/
public theorem IsNeumannDispersiveFamily.classical_grad_compat
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀ : ContinuousOn u₀ (closure Ω))
    (hu₀_diff : DifferentiableOn ℝ u₀ Ω) (hu₀_grad : ContinuousOn (gradient u₀) (closure Ω))
    (hu₀_nc : ∀ x ∈ frontier Ω, ∀ ν : EuclideanSpace ℝ (Fin n), HasInwardUnitNormalAt Ω ν x →
      inner ℝ (gradient u₀ x) ν = 0) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ, IsClassicalNeumannHeatSolution Ω u₀ u ∧
      ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ u y z.2) z.1)
        (closure Ω ×ˢ Ici (0 : ℝ)) ∧
      ∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p → ∀ {t : ℝ}, 0 < t →
        ((heatOp q p t (continuousOnClosureToLp Ω q u₀) :
            EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] fun x ↦ u x t) ∧
        ((gradHeatOp q p t (continuousOnClosureToLp Ω q u₀) :
            EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict Ω]
          fun x ↦ gradient (fun y ↦ u y t) x) :=
  h.compat.c1_compat u₀ hu₀ hu₀_diff hu₀_grad hu₀_nc

end DispersiveFamilyAPI

/-- Critical gradient/divergence temporal singularity exponent
`βₙ(p₀) := 1 / 2 + n / (2 * p₀)`. -/
public def smoothingExponent (n : ℕ) (p₀ : ℝ) : ℝ :=
  1 / 2 + (n : ℝ) / (2 * p₀)

/-- Definitional unfolding of `smoothingExponent`. -/
public theorem smoothingExponent_def (n : ℕ) (p₀ : ℝ) :
    smoothingExponent n p₀ = 1 / 2 + (n : ℝ) / (2 * p₀) := by
  rw [smoothingExponent]

/-- Closed-form Euler Gamma value `ν⁻¹ + Γ(1 - β) * ν ^ (β - 1)` of the improper
Duhamel kernel integral `∫₀^∞ (1 + u ^ (-β)) * exp (-ν * u) du`. -/
public def duhamelKernelIntegral (β ν : ℝ) : ℝ :=
  ν⁻¹ + Real.Gamma (1 - β) * ν ^ (β - 1)

/-- Definitional unfolding of `duhamelKernelIntegral`. -/
public theorem duhamelKernelIntegral_def (β ν : ℝ) :
    duhamelKernelIntegral β ν = ν⁻¹ + Real.Gamma (1 - β) * ν ^ (β - 1) := by
  rw [duhamelKernelIntegral]

end NeumannDispersiveDefinitions

/-! ### Euler Gamma Duhamel Kernel Theorems & `C^0`-Core Bridges -/

section GammaDuhamelAndCore

/-- Strict positivity of `duhamelKernelIntegral β ν` for `β < 1` and `0 < ν`. -/
public theorem duhamelKernelIntegral_pos {β ν : ℝ} (hβ : β < 1) (hν : 0 < ν) :
    0 < duhamelKernelIntegral β ν := by
  rw [duhamelKernelIntegral_def]
  exact add_pos (inv_pos.mpr hν)
    (mul_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hβ)) (Real.rpow_pos_of_pos hν _))

/-- In the supercritical regime `n < p₀`, `smoothingExponent n p₀ < 1`. -/
public theorem smoothingExponent_lt_one {n : ℕ} {p₀ : ℝ} (hnp : (n : ℝ) < p₀) :
    smoothingExponent n p₀ < 1 := by
  have hp₀ : 0 < p₀ := (Nat.cast_nonneg n).trans_lt hnp
  rw [smoothingExponent_def]
  have hdiv : (n : ℝ) / (2 * p₀) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
  linarith

private lemma rpow_neg_mul_exp_neg_eq {β ν u : ℝ} (hν : 0 < ν) (hu : 0 < u) :
    u ^ (-β) * Real.exp (-ν * u) = ν ^ β * (Real.exp (-(ν * u)) * (ν * u) ^ (1 - β - 1)) := by
  have hcancel : ν ^ β * ν ^ (-β) = 1 := by
    rw [← Real.rpow_add hν, add_neg_cancel, Real.rpow_zero]
  rw [show 1 - β - 1 = -β by ring, Real.mul_rpow hν.le hu.le, neg_mul]
  calc u ^ (-β) * Real.exp (-(ν * u))
      = (ν ^ β * ν ^ (-β)) * (u ^ (-β) * Real.exp (-(ν * u))) := by rw [hcancel, one_mul]
    _ = ν ^ β * (Real.exp (-(ν * u)) * (ν ^ (-β) * u ^ (-β))) := by ring

private lemma integrableOn_Ioi_rpow_neg_mul_exp_neg {β ν : ℝ} (hβ : β < 1) (hν : 0 < ν) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-β) * Real.exp (-ν * u)) (Ioi 0) volume := by
  have hcomp : IntegrableOn (fun u : ℝ ↦ Real.exp (-(ν * u)) * (ν * u) ^ (1 - β - 1))
      (Ioi 0) volume := by
    simpa only [Function.comp_def] using (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ Real.exp (-x) * x ^ (1 - β - 1)) 0 hν).mpr
        (by simpa [mul_zero] using Real.GammaIntegral_convergent (sub_pos.mpr hβ))
  exact IntegrableOn.congr_fun (hcomp.const_mul (ν ^ β))
    (fun u (hu : 0 < u) ↦ (rpow_neg_mul_exp_neg_eq hν hu).symm) measurableSet_Ioi

private lemma integral_Ioi_rpow_neg_mul_exp_neg {β ν : ℝ} (hβ : β < 1) (hν : 0 < ν) :
    ∫ u in Ioi (0 : ℝ), u ^ (-β) * Real.exp (-ν * u) = Real.Gamma (1 - β) * ν ^ (β - 1) := by
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun x : ℝ ↦ Real.exp (-x) * x ^ (1 - β - 1)) 0 hν
  rw [mul_zero, smul_eq_mul, ← Real.Gamma_eq_integral (sub_pos.mpr hβ)] at hsub
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun u (hu : 0 < u) ↦ rpow_neg_mul_exp_neg_eq hν hu),
    integral_const_mul, hsub,
    show ν ^ β * (ν⁻¹ * Real.Gamma (1 - β)) = Real.Gamma (1 - β) * (ν ^ β * ν⁻¹) by ring,
    ← Real.rpow_neg_one ν, ← Real.rpow_add hν, ← sub_eq_add_neg]

/-- For `β < 1` and `0 < ν`, the Duhamel kernel `u ↦ (1 + u ^ (-β)) * exp (-ν * u)` is
integrable on `(0, ∞)`. -/
public theorem integrableOn_one_add_rpow_neg_mul_exp_neg {β ν : ℝ} (hβ : β < 1) (hν : 0 < ν) :
    IntegrableOn (fun u : ℝ ↦ (1 + u ^ (-β)) * Real.exp (-ν * u)) (Ioi 0) volume := by
  rw [show (fun u : ℝ ↦ (1 + u ^ (-β)) * Real.exp (-ν * u)) =
      fun u ↦ Real.exp (-ν * u) + u ^ (-β) * Real.exp (-ν * u) by ext u; ring]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) 0).add
    (integrableOn_Ioi_rpow_neg_mul_exp_neg hβ hν)

/-- Exact improper integral identity
`∫ u in Ioi 0, (1 + u ^ (-β)) * exp (-ν * u) = duhamelKernelIntegral β ν`
for `β < 1` and `0 < ν`. -/
public theorem integral_Ioi_one_add_rpow_neg_mul_exp_neg {β ν : ℝ} (hβ : β < 1) (hν : 0 < ν) :
    ∫ u in Ioi (0 : ℝ), (1 + u ^ (-β)) * Real.exp (-ν * u) = duhamelKernelIntegral β ν := by
  rw [show (fun u : ℝ ↦ (1 + u ^ (-β)) * Real.exp (-ν * u)) =
        fun u ↦ Real.exp (-ν * u) + u ^ (-β) * Real.exp (-ν * u) by ext u; ring,
    integral_add (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) 0)
      (integrableOn_Ioi_rpow_neg_mul_exp_neg hβ hν),
    integral_exp_mul_Ioi (neg_lt_zero.mpr hν) 0, mul_zero, Real.exp_zero,
    integral_Ioi_rpow_neg_mul_exp_neg hβ hν, duhamelKernelIntegral_def,
    neg_div_neg_eq, one_div]

/-- Uniform finite-horizon Duhamel convolution bound
`∫ s in 0..t, (1 + (t - s) ^ (-β)) * exp (-ν * (t - s)) ≤ duhamelKernelIntegral β ν`
for `β < 1`, `0 < ν`, and `0 ≤ t`. -/
public theorem integral_Icc_duhamelKernel_le {β ν t : ℝ} (hβ : β < 1) (hν : 0 < ν) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (1 + (t - s) ^ (-β)) * Real.exp (-ν * (t - s)) ≤
      duhamelKernelIntegral β ν := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ (1 + u ^ (-β)) * Real.exp (-ν * u)) t (a := 0) (b := t)
  rw [sub_self, sub_zero] at hsub
  rw [hsub, intervalIntegral.integral_of_le ht, ← integral_Ioi_one_add_rpow_neg_mul_exp_neg hβ hν]
  exact setIntegral_mono_set (integrableOn_one_add_rpow_neg_mul_exp_neg hβ hν)
    ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) ↦ by positivity)
    (Eventually.of_forall fun u hu ↦ hu.1)

/-- Vanishing improper-tail limit
`Tendsto (fun T ↦ ∫ u in Ioi T, (1 + u ^ (-β)) * exp (-ν * u)) atTop (𝓝 0)`
for `β < 1` and `0 < ν`. -/
public theorem tendsto_integral_Ioi_duhamelKernel_tail {β ν : ℝ} (hβ : β < 1) (hν : 0 < ν) :
    Tendsto (fun T : ℝ ↦ ∫ u in Ioi T, (1 + u ^ (-β)) * Real.exp (-ν * u)) atTop (𝓝 0) := by
  have hint := integrableOn_one_add_rpow_neg_mul_exp_neg hβ hν
  let g : ℝ → ℝ := fun z ↦ (1 + z ^ (-β)) * Real.exp (-ν * z)
  have hlim : Tendsto (fun T : ℝ ↦ ∫ u in Ioi (0 : ℝ), (Ioi T).indicator g u) atTop
      (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) :=
    tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall fun T ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun T ↦
        (ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) ↦ by
          dsimp only [g]
          by_cases hT : u ∈ Ioi T
          · rw [indicator_of_mem hT, Real.norm_of_nonneg (by positivity)]
          · rw [indicator_of_notMem hT, norm_zero]; positivity)
      hint
      ((ae_restrict_mem measurableSet_Ioi).mono fun u _ ↦
        tendsto_const_nhds.congr' ((eventually_ge_atTop u).mono fun T hT ↦
          (indicator_of_notMem (not_lt.mpr hT) g).symm))
  rw [integral_zero] at hlim
  refine hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hT)]

private lemma norm_lp_le_of_ae_bound_on_closure {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {E : Type*} [NormedAddCommGroup E] (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {r : ℝ≥0∞} {g : Lp E r (volume.restrict Ω)} {f : EuclideanSpace ℝ (Fin n) → E}
    (hae : (g : EuclideanSpace ℝ (Fin n) → E) =ᵐ[volume.restrict Ω] f)
    {C : ℝ} (hC0 : 0 ≤ C) (hb : ∀ x ∈ closure Ω, ‖f x‖ ≤ C) :
    ‖g‖ ≤ (volume.restrict Ω).real univ ^ r.toReal⁻¹ * C := by
  have hfinΩ : volume.restrict Ω univ < ⊤ := by simpa using hΩb.measure_lt_top
  rw [Lp.norm_def]
  have he : eLpNorm g r (volume.restrict Ω) ≤
      volume.restrict Ω univ ^ r.toReal⁻¹ * ENNReal.ofReal C :=
    eLpNorm_le_of_ae_bound (p := r) (Lp.memLp g).aestronglyMeasurable (by
      filter_upwards [hae, ae_restrict_mem hΩm] with x hx hxΩ
      exact hx ▸ hb x (subset_closure hxΩ))
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hfinΩ.ne)
      ENNReal.ofReal_ne_top) he).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hC0]; rfl

private lemma tendsto_lp_of_continuousOn_closure_prod_Ici {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {E : Type*} [NormedAddCommGroup E]
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {F : ℝ → Lp E r (volume.restrict Ω)} {f₀ : Lp E r (volume.restrict Ω)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → E} {u₀ : EuclideanSpace ℝ (Fin n) → E}
    (hu_cont : ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Ici (0 : ℝ)))
    (hu_init : ∀ x ∈ closure Ω, u x 0 = u₀ x)
    (hf₀ : (f₀ : EuclideanSpace ℝ (Fin n) → E) =ᵐ[volume.restrict Ω] u₀)
    (hF : ∀ {t : ℝ}, 0 < t →
      (F t : EuclideanSpace ℝ (Fin n) → E) =ᵐ[volume.restrict Ω] fun x ↦ u x t) :
    Tendsto F (𝓝[>] 0) (𝓝 f₀) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  let M : ℝ := (volume.restrict Ω).real univ ^ r.toReal⁻¹
  have hM_nonneg : 0 ≤ M := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hM1_pos : 0 < M + 1 := by linarith
  obtain ⟨δ₀, hδ₀, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((hΩb.isCompact_closure.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hu_cont.mono (prod_mono_right Icc_subset_Ici_self))) (ε / (2 * (M + 1))) (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun t ht_pos ht_dist ↦ ?_⟩
  have ht_pos' : 0 < t := ht_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos'] at ht_dist
  have hae_diff : ((F t - f₀ : Lp E r (volume.restrict Ω)) :
      EuclideanSpace ℝ (Fin n) → E) =ᵐ[volume.restrict Ω] fun x ↦ u x t - u₀ x := by
    filter_upwards [Lp.coeFn_sub (F t) f₀, hF ht_pos', hf₀] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3]
  have hpt : ∀ x ∈ closure Ω, ‖u x t - u₀ x‖ ≤ ε / (2 * (M + 1)) := fun x hx ↦ by
    rw [← hu_init x hx, ← dist_eq_norm]
    refine (hδ_uc (x, t) ⟨hx, ht_pos'.le, (ht_dist.trans_le (min_le_right _ _)).le⟩
      (x, 0) ⟨hx, le_rfl, zero_le_one⟩ ?_).le
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos ht_pos',
      max_eq_right ht_pos'.le]
    exact ht_dist.trans_le (min_le_left _ _)
  rw [dist_eq_norm]
  calc ‖F t - f₀‖ ≤ M * (ε / (2 * (M + 1))) :=
        norm_lp_le_of_ae_bound_on_closure hΩm hΩb hae_diff (by positivity) hpt
    _ ≤ (M + 1) * (ε / (2 * (M + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε / 2 := by field_simp [hM1_pos.ne']
    _ < ε := half_lt_self hε

section CoreBridges

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {lam₁ k₁ k₂ k₃ k₄ : ℝ}
  {heatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
    Lp ℝ q (volume.restrict Ω) →L[ℝ] Lp ℝ p (volume.restrict Ω)}
  {gradHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
    Lp ℝ q (volume.restrict Ω) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω)}
  {gradPropOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
    Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) p (volume.restrict Ω)}
  {divHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
    Lp (EuclideanSpace ℝ (Fin n)) q (volume.restrict Ω) →L[ℝ]
      Lp ℝ p (volume.restrict Ω)}

/-- Scalar `C^0`-core bridge: for any `IsNeumannDispersiveFamily` on `Ω`, every `u₀` continuous
on `closure Ω` satisfies `heatOp r r t [u₀]_r → [u₀]_r` in `L^r(Ω)` as `t → 0⁺`
(`1 ≤ r ≤ ∞`). -/
public theorem tendsto_heatOp_zero_of_isNeumannDispersiveFamily
    (hfam : IsNeumannDispersiveFamily Ω lam₁ k₁ k₂ k₃ k₄
      heatOp gradHeatOp gradPropOp divHeatOp)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀ : ContinuousOn u₀ (closure Ω)) :
    Tendsto (fun t ↦ heatOp r r t (continuousOnClosureToLp Ω r u₀))
      (𝓝[>] 0) (𝓝 (continuousOnClosureToLp Ω r u₀)) := by
  obtain ⟨u, hu_sol, hu_op⟩ := hfam.classical_compat hu₀
  exact tendsto_lp_of_continuousOn_closure_prod_Ici hfam.measurableSet hfam.isBounded
    (isClassicalNeumannHeatSolution_iff.mp hu_sol).1
    (isClassicalNeumannHeatSolution_iff.mp hu_sol).2.2.2.2
    (coeFn_continuousOnClosureToLp hfam.measurableSet hfam.isBounded r hu₀)
    fun {t} ht ↦ (hu_op r r le_rfl ht).1

/-- Gradient `C^0`-core bridge: for any `IsNeumannDispersiveFamily` on an open domain `Ω`,
every Neumann-compatible `C¹(closure Ω)` profile `u₀` satisfies
`gradPropOp p p t [∇u₀]_p → [∇u₀]_p` in `L^p(Ω; ℝⁿ)` as `t → 0⁺` (`2 ≤ p < ∞`). -/
public theorem tendsto_gradPropOp_zero_of_isNeumannDispersiveFamily
    (hΩo : IsOpen Ω)
    (hfam : IsNeumannDispersiveFamily Ω lam₁ k₁ k₂ k₃ k₄
      heatOp gradHeatOp gradPropOp divHeatOp)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hpt : p < ⊤)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀ : ContinuousOn u₀ (closure Ω))
    (hu₀_diff : DifferentiableOn ℝ u₀ Ω) (hu₀_grad : ContinuousOn (gradient u₀) (closure Ω))
    (hu₀_nc : ∀ x ∈ frontier Ω, ∀ ν : EuclideanSpace ℝ (Fin n), HasInwardUnitNormalAt Ω ν x →
      inner ℝ (gradient u₀ x) ν = 0) :
    Tendsto (fun t ↦ gradPropOp p p t (continuousOnClosureVecToLp Ω p (gradient u₀)))
      (𝓝[>] 0) (𝓝 (continuousOnClosureVecToLp Ω p (gradient u₀))) := by
  obtain ⟨u, hu_sol, hu_grad_cont, hu_op⟩ :=
    hfam.classical_grad_compat hu₀ hu₀_diff hu₀_grad hu₀_nc
  have hgrad_init : ∀ x ∈ closure Ω, gradient (fun y ↦ u y 0) x = gradient u₀ x := by
    have hslice_cont : ContinuousOn (gradient (fun y ↦ u y 0)) (closure Ω) :=
      hu_grad_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨hx, le_rfl⟩
    have heq_open : EqOn (gradient (fun y ↦ u y 0)) (gradient u₀) Ω := fun x hx ↦ by
      have hev : (fun y ↦ u y 0) =ᶠ[𝓝 x] u₀ :=
        Filter.eventually_of_mem (hΩo.mem_nhds hx) fun y hy ↦
          (isClassicalNeumannHeatSolution_iff.mp hu_sol).2.2.2.2 y (subset_closure hy)
      simp only [gradient, hev.fderiv_eq]
    exact heq_open.of_subset_closure hslice_cont hu₀_grad subset_closure subset_rfl
  exact tendsto_lp_of_continuousOn_closure_prod_Ici hΩo.measurableSet hfam.isBounded
    (u := fun x t ↦ gradient (fun y ↦ u y t) x)
    hu_grad_cont hgrad_init
    (coeFn_continuousOnClosureVecToLp hΩo.measurableSet hfam.isBounded p hu₀_grad)
    fun {t} ht ↦ by
      rw [hfam.gradPropOp_intertwine hp2 hpt ht hu₀ hu₀_diff hu₀_grad]
      exact (hu_op p p le_rfl ht).2

end CoreBridges

end GammaDuhamelAndCore

end PaperLib.Analysis.NonlinearParabolicRegularity

end
