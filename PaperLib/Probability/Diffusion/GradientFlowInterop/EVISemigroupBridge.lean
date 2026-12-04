module

public import TauCeti.Analysis.GradientFlow.EVI.Basic
public import TauCeti.Analysis.GradientFlow.EVI.Semigroup
public import TauCeti.Analysis.GradientFlow.EVI.Stability
public import TauCeti.Analysis.GradientFlow.GeodesicConvex
public import TauCeti.Analysis.GradientFlow.DeGiorgiInterpolation
public import PaperLib.Analysis.GradientFlow.EVIFunctional.Basic
public import PaperLib.Analysis.GradientFlow.EVIGeneration.Semigroup
public import PaperLib.Analysis.GradientFlow.HilbertSubdifferential

import PaperLib.Analysis.GradientFlow.EVIFunctional.Asymptotics
import PaperLib.Analysis.GradientFlow.EVIGeneration.Converse
import PaperLib.Analysis.Variational.HilbertCurveCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Cross-Stack Metric EVI Semigroup, Geodesic Convexity, and Hilbert Subdifferential Bridges

This module establishes under standard Lean axioms the cross-stack interoperability bridges
connecting metric evolution variational inequality (`EVI_λ`) gradient flows, semiflow generation,
Γ-convergence stability, De Giorgi variational interpolations, geodesic `λ`-convexity, and
infinite-dimensional Hilbert subdifferential evolution equations across arbitrary curvature
parameters `λ ∈ ℝ`:

1. **Bidirectional `EVI_λ`, maximal-slope, and semiflow equivalences**:
   `isEVISolution_iff_mhEVIFunctional` characterizes `TauCeti.IsEVISolution` for lower
   semicontinuous `λ`-geodesically convex energies in terms of `TauCeti.eviDomain` invariance,
   right-continuity at `0`, and positive-time `2`-curves of maximal slope with respect to
   `TauCeti.descendingSlope`, while `isEVISolution_iff_eviSemiflow_eq` and
   `isEVISolution_iff_eviFlow_eq` identify `EVI_λ` trajectories with orbits of
   `TauCeti.eviSemiflow` without convexity hypotheses.
2. **Semiflow `λ`-contraction, Γ-stability, and De Giorgi interpolation bridges**:
   `eviSemiflow_lambda_contraction_bridge` and `lipschitzWith_eviSemiflow` establish exponential
   `e^{-λ t}` contraction of `TauCeti.eviSemiflow` across all `λ ∈ ℝ`;
   `tendstoGamma_mem_eviDomain_and_eviFlow_eq` transports `EVI_λ` semiflow orbits across
   `TauCeti.TendstoGamma` limits; and `tendsto_deGiorgiInterpolant_eviSemiflow` proves convergence
   of `TauCeti.deGiorgiInterpolant` selections to `TauCeti.eviSemiflow` under
   `TauCeti.HasUniformPenalizedResolvent`.
3. **Daneri–Savaré converse (`EVI_λ ⟹ GeodesicallyConvex`) and Hadamard equivalence**:
   `eviSolution_implies_geodesicConvexity` and `convexAlongGeodesics_of_forall_isEVISolution`
   recover geodesic `λ`-convexity from existence of `EVI_λ` trajectories along geodesic interiors,
   and `geodesicallyConvex_iff_eviDomain_eq_closure_catZero` closes the two-way characterization
   on complete Hadamard (`CAT(0)`) spaces.
4. **Exponential energy-dissipation decay and unique global minimizers (`λ > 0`)**:
   `eviEnergyDissipation_exponential_decay`, `eviSemiflow_pos_exponential_decay`, and
   `existsUnique_minimizer_and_eviSemiflow_decay` establish `e^{-2 λ t}` energy decay along
   `TauCeti.eviSemiflow` together with existence, uniqueness, and `e^{-λ t}` state attraction of
   the global minimizer on complete metric spaces.
5. **Brézis–Komura Hilbert subdifferential equivalence and minimal-section law**:
   `hilbertSubdiffFlow_is_tauCetiEVISolution`, `tauCetiEVISolution_is_hilbertSubdiffFlow`,
   `isEVISolution_iff_isSubdifferentialGradientCurve`, and `ae_neg_deriv_eq_minimalSubgradient`
   prove the exact bidirectional equivalence between `TauCeti.IsEVISolution` and strong Hilbert
   subdifferential trajectories `TauCeti.IsSubdifferentialGradientCurve` on real inner product and
   Hilbert spaces, identifying the velocity almost everywhere with `-TauCeti.minimalSubgradient`.

## Main declarations

* `Probability.Diffusion.GradientFlowInterop.isEVISolution_iff_mhEVIFunctional`
* `Probability.Diffusion.GradientFlowInterop.isEVISolution_iff_eviSemiflow_eq`
* `Probability.Diffusion.GradientFlowInterop.eviSemiflow_lambda_contraction_bridge`
* `Probability.Diffusion.GradientFlowInterop.lipschitzWith_eviSemiflow`
* `Probability.Diffusion.GradientFlowInterop.tendstoGamma_mem_eviDomain_and_eviFlow_eq`
* `Probability.Diffusion.GradientFlowInterop.tendsto_deGiorgiInterpolant_eviSemiflow`
* `Probability.Diffusion.GradientFlowInterop.eviSolution_implies_geodesicConvexity`
* `Probability.Diffusion.GradientFlowInterop.convexAlongGeodesics_of_forall_isEVISolution`
* `Probability.Diffusion.GradientFlowInterop.geodesicallyConvex_iff_eviDomain_eq_closure_catZero`
* `Probability.Diffusion.GradientFlowInterop.eviEnergyDissipation_exponential_decay`
* `Probability.Diffusion.GradientFlowInterop.existsUnique_minimizer_and_eviSemiflow_decay`
* `Probability.Diffusion.GradientFlowInterop.hilbertSubdiffFlow_is_tauCetiEVISolution`
* `Probability.Diffusion.GradientFlowInterop.tauCetiEVISolution_is_hilbertSubdiffFlow`
* `Probability.Diffusion.GradientFlowInterop.isEVISolution_iff_isSubdifferentialGradientCurve`
* `Probability.Diffusion.GradientFlowInterop.ae_neg_deriv_eq_minimalSubgradient`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Interval

namespace Probability.Diffusion.GradientFlowInterop

/-! ### 1. Bidirectional EVI, Maximal-Slope, and Semiflow Equivalences -/

section EVIFunctionalEquivalence

variable {X : Type*}

private lemma isCurveOfMaximalSlope_mono {p q : ℝ} {φ : X → EReal} {g : X → ℝ≥0∞}
    [PseudoMetricSpace X] {u : ℝ → X} {I J : Set ℝ}
    (h : TauCeti.IsCurveOfMaximalSlope p q φ g u J) (hIJ : I ⊆ J) :
    TauCeti.IsCurveOfMaximalSlope p q φ g u I := by
  rw [TauCeti.isCurveOfMaximalSlope_iff] at h ⊢
  exact ⟨fun _ hs ↦ h.1 (hIJ hs), fun _ hs _ ht hst ↦ h.2 (hIJ hs) (hIJ ht) hst⟩

/-- **Cross-stack `EVI_λ` and maximal-slope functional equivalence.** For any metric space `X`,
curvature parameter `lam : ℝ`, lower semicontinuous `lam`-geodesically convex energy
`φ : X → EReal` never taking the value `⊥`, and curve `u : ℝ → X`, `u` is a
`TauCeti.IsEVISolution lam φ u` trajectory if and only if `u` maps `[0, ∞)` into
`TauCeti.eviDomain lam φ`, is right-continuous at `0`, and restricts on `[t₀, ∞)` for every
`t₀ > 0` to a `2`-curve of maximal slope for `φ` with respect to `TauCeti.descendingSlope φ`. -/
theorem isEVISolution_iff_mhEVIFunctional [MetricSpace X] {lam : ℝ} {φ : X → EReal}
    (hconv : TauCeti.GeodesicallyConvex lam φ) (hlsc : LowerSemicontinuous φ)
    (hbot : ∀ x, φ x ≠ ⊥) {u : ℝ → X} :
    TauCeti.IsEVISolution lam φ u ↔
      (∀ t ≥ 0, u t ∈ TauCeti.eviDomain lam φ) ∧
        ContinuousWithinAt u (Ici 0) 0 ∧
        ∀ t₀ > 0, TauCeti.IsCurveOfMaximalSlope 2 2 φ (TauCeti.descendingSlope φ) u (Ici t₀) := by
  constructor
  · intro hu
    refine ⟨fun t ht ↦ hu.apply_mem_eviDomain ht, hu.continuousOn 0 self_mem_Ici,
      fun t₀ ht₀ ↦ isCurveOfMaximalSlope_mono (hu.isCurveOfMaximalSlope hlsc) ?_⟩
    exact fun t (ht : t₀ ≤ t) ↦ ht₀.trans_le ht
  · rintro ⟨hdom, hcont0, hcms⟩
    exact TauCeti.isEVISolution_of_forall_pos_isCurveOfMaximalSlope hconv hlsc hbot hdom hcont0 hcms

/-- **Trajectory–flow equivalence across all `λ ∈ ℝ`.** On a metric space `X` with lower
semicontinuous energy `φ : X → EReal`, a curve `u : ℝ → X` is an `EVI_lam` solution if and only if
its initial point lies in `TauCeti.eviDomain lam φ` and `u` agrees on `[0, ∞)` with the generated
evolution `t ↦ TauCeti.eviFlow lam φ t.toNNReal (u 0)`. -/
theorem isEVISolution_iff_eviFlow_eq [MetricSpace X] {lam : ℝ} {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) {u : ℝ → X} :
    TauCeti.IsEVISolution lam φ u ↔
      u 0 ∈ TauCeti.eviDomain lam φ ∧
        ∀ t ≥ 0, u t = TauCeti.eviFlow lam φ t.toNNReal (u 0) := by
  constructor
  · intro hu
    refine ⟨hu.apply_mem_eviDomain le_rfl, fun t ht ↦ ?_⟩
    have heq := hu.eviFlow_eq hlsc t.toNNReal
    rwa [Real.coe_toNNReal t ht, eq_comm] at heq
  · rintro ⟨hx₀, hflow⟩
    exact (TauCeti.isEVISolution_eviFlow hx₀).congr fun t (ht : 0 ≤ t) ↦ (hflow t ht).symm

/-- **Trajectory–semiflow equivalence across all `λ ∈ ℝ`.** On a metric space `X` with lower
semicontinuous energy `φ : X → EReal`, `TauCeti.IsEVISolution lam φ u` holds if and only if there
exists an initial state `x₀ : TauCeti.eviDomain lam φ` whose `TauCeti.eviSemiflow lam hlsc` orbit
coincides with `u` at every nonnegative time. -/
theorem isEVISolution_iff_eviSemiflow_eq [MetricSpace X] {lam : ℝ} {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) {u : ℝ → X} :
    TauCeti.IsEVISolution lam φ u ↔
      ∃ x₀ : TauCeti.eviDomain lam φ,
        ∀ t ≥ 0, u t = (TauCeti.eviSemiflow lam hlsc t.toNNReal x₀ : X) := by
  rw [isEVISolution_iff_eviFlow_eq hlsc]
  constructor
  · rintro ⟨hx₀, hflow⟩
    exact ⟨⟨u 0, hx₀⟩, fun t ht ↦ by simpa using hflow t ht⟩
  · rintro ⟨x₀, horb⟩
    have hu0 : u 0 = (x₀ : X) := by simpa using horb 0 le_rfl
    refine ⟨hu0 ▸ x₀.2, fun t ht ↦ ?_⟩
    simpa [hu0] using horb t ht

end EVIFunctionalEquivalence

/-! ### 2. Semiflow `λ`-Contraction, Γ-Stability, and De Giorgi Variational Interpolation -/

section SemiflowContractionAndStability

variable {X : Type*}

/-- **Daneri–Savaré `λ`-contraction bridge for `TauCeti.eviSemiflow`.** Across all curvature
parameters `lam : ℝ` and times `t : ℝ≥0`, the continuous semiflow `TauCeti.eviSemiflow lam hlsc` of
a lower semicontinuous energy `φ : X → EReal` on a metric space `X` satisfies
`dist (S_t x) (S_t y) ≤ exp (-(lam * t)) * dist x y` on `TauCeti.eviDomain lam φ`. -/
theorem eviSemiflow_lambda_contraction_bridge [MetricSpace X] {lam : ℝ} {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) (t : ℝ≥0) (x y : TauCeti.eviDomain lam φ) :
    dist (TauCeti.eviSemiflow lam hlsc t x) (TauCeti.eviSemiflow lam hlsc t y) ≤
      Real.exp (-(lam * t)) * dist x y := by
  rw [Subtype.dist_eq, Subtype.dist_eq, TauCeti.coe_eviSemiflow_apply,
    TauCeti.coe_eviSemiflow_apply]
  exact TauCeti.dist_eviFlow_le hlsc x.2 y.2 t

/-- Global `LipschitzWith` formulation of `eviSemiflow_lambda_contraction_bridge` on the invariant
domain `TauCeti.eviDomain lam φ`. -/
theorem lipschitzWith_eviSemiflow [MetricSpace X] {lam : ℝ} {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) (t : ℝ≥0) :
    LipschitzWith (Real.toNNReal (Real.exp (-(lam * t)))) (TauCeti.eviSemiflow lam hlsc t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact eviSemiflow_lambda_contraction_bridge hlsc t x y

/-- **Γ-convergence bridge to `TauCeti.eviDomain` and `TauCeti.eviSemiflow`.** When lower
semicontinuous energies `F n` Γ-converge (`TauCeti.TendstoGamma F φ`) on a metric space `X` and
their `EVI_lam` trajectories `U n` converge pointwise on `[0, ∞)` to a continuous curve `u`
avoiding `⊥` at positive times (with `{y | φ y ≠ ⊤}` nonempty), `u 0` belongs to
`TauCeti.eviDomain lam φ` and `u` coincides on `[0, ∞)` with the limit semiflow orbit
`TauCeti.eviSemiflow lam hΓ.lowerSemicontinuous`. -/
theorem tendstoGamma_mem_eviDomain_and_eviFlow_eq [MetricSpace X] {lam : ℝ}
    {F : ℕ → X → EReal} {φ : X → EReal} {U : ℕ → ℝ → X} {u : ℝ → X}
    (hΓ : TauCeti.TendstoGamma F φ) (hF : ∀ n, LowerSemicontinuous (F n))
    (hU : ∀ n, TauCeti.IsEVISolution lam (F n) (U n))
    (hlim : ∀ t ≥ 0, Tendsto (fun n ↦ U n t) atTop (𝓝 (u t)))
    (hu : ContinuousOn u (Ici 0)) (hdom : ∃ y, φ y ≠ ⊤) (hbot : ∀ t > 0, φ (u t) ≠ ⊥) :
    ∃ x₀ : TauCeti.eviDomain lam φ, (x₀ : X) = u 0 ∧
      ∀ t ≥ 0, u t = (TauCeti.eviSemiflow lam hΓ.lowerSemicontinuous t.toNNReal x₀ : X) := by
  have hu_evi : TauCeti.IsEVISolution lam φ u :=
    hΓ.isEVISolution_of_tendsto hF hU hlim hu hdom hbot
  have hx₀ : u 0 ∈ TauCeti.eviDomain lam φ := hu_evi.apply_mem_eviDomain le_rfl
  refine ⟨⟨u 0, hx₀⟩, rfl, fun t ht ↦ ?_⟩
  simpa [Real.coe_toNNReal t ht] using (hu_evi.eviFlow_eq hΓ.lowerSemicontinuous t.toNNReal).symm

/-- **De Giorgi variational interpolation bridge to `TauCeti.eviSemiflow`.** On a complete metric
space `X`, suppose `φ : X → EReal` satisfies `TauCeti.HasUniformPenalizedResolvent lam τ_star φ` and
`L ≤ φ x` holds globally. For any sequence of positive step sizes `τ k → 0` eventually below
`τ_star`, initial point `x₀` with `φ x₀ ≠ ⊤`, discrete minimizing-movement chains `U` starting at
`x₀`, and intermediate resolvent selections `V k n r ∈ J_r (U (τ k) n)` agreeing with `U` at the
nodes, `TauCeti.deGiorgiInterpolant (τ k) (V k) t` converges as `k → ∞` at every `t > 0` to the
`TauCeti.eviSemiflow` state at `x₀`. -/
theorem tendsto_deGiorgiInterpolant_eviSemiflow [MetricSpace X] [CompleteSpace X]
    {lam L : ℝ} {τ_star : ℝ≥0} {φ : X → EReal}
    (h : TauCeti.HasUniformPenalizedResolvent lam τ_star φ)
    (hL : ∀ x, (L : EReal) ≤ φ x) {x₀ : X} (hx₀ : φ x₀ ≠ ⊤)
    {U : ℝ≥0 → ℕ → X} (hU0 : ∀ τ ∈ Ioo 0 τ_star, U τ 0 = x₀)
    (hU : ∀ τ ∈ Ioo 0 τ_star, ∀ n, U τ (n + 1) ∈ TauCeti.moreauYosidaResolvent φ τ (U τ n))
    {τ : ℕ → ℝ≥0} (hτ_pos : ∀ k, 0 < τ k) (hτ_lt : ∀ k, τ k < τ_star)
    (hτ0 : Tendsto τ atTop (𝓝 0))
    {V : ℕ → ℕ → ℝ → X}
    (hV : ∀ k n, ∀ r ∈ Ioc 0 (τ k : ℝ),
      V k n r ∈ TauCeti.moreauYosidaResolvent φ r.toNNReal (U (τ k) n))
    (hVU : ∀ k n, V k n (τ k) = U (τ k) (n + 1)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k ↦ TauCeti.deGiorgiInterpolant (τ k) (V k) t) atTop
      (𝓝 (TauCeti.eviFlow lam φ t.toNNReal x₀)) := by
  have hunif := h.tendstoUniformlyOn_movementInterpolant hx₀ hU0 hU ht.le
  have hpt : Tendsto (fun σ : ℝ≥0 ↦ TauCeti.movementInterpolant σ (U σ) t) (𝓝[>] 0)
      (𝓝 (TauCeti.eviFlow lam φ t.toNNReal x₀)) :=
    hunif.tendsto_at ⟨ht.le, le_rfl⟩
  have hτ_nhds : Tendsto τ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ0
      (Eventually.of_forall fun k ↦ hτ_pos k)
  have hdisc : Tendsto (fun k ↦ U (τ k) ⌈t / τ k⌉₊) atTop
      (𝓝 (TauCeti.eviFlow lam φ t.toNNReal x₀)) := by
    simpa only [Function.comp_def, TauCeti.movementInterpolant_def] using hpt.comp hτ_nhds
  have hx₀_eq : φ x₀ = ((φ x₀).toReal : EReal) :=
    (EReal.coe_toReal hx₀ (h.isProper.ne_bot x₀)).symm
  have hS : ∀ k, φ (U (τ k) 0) ≤ ((φ x₀).toReal : EReal) := fun k ↦ by
    rw [hU0 (τ k) ⟨hτ_pos k, hτ_lt k⟩, ← hx₀_eq]
  exact TauCeti.tendsto_deGiorgiInterpolant_of_forall_mem_moreauYosidaResolvent
    (u := fun r ↦ TauCeti.eviFlow lam φ r.toNNReal x₀) hL hS hτ_pos hτ0 hV hVU ht hdisc

end SemiflowContractionAndStability

/-! ### 3. Daneri–Savaré Converse (`EVI_λ ⟹ GeodesicallyConvex`) and Hadamard Equivalence -/

section DaneriSavareBridge

variable {X : Type*}

/-- **Daneri–Savaré converse along all geodesics.** On any pseudometric space `X` and for any
curvature parameter `lam : ℝ` and lower semicontinuous energy `φ : X → EReal`, if every interior
point of every geodesic segment joining two finite-domain points starts an `EVI_lam` trajectory,
then `φ` is `lam`-convex along all geodesics (`TauCeti.ConvexAlongGeodesics lam φ`). -/
theorem convexAlongGeodesics_of_forall_isEVISolution [PseudoMetricSpace X] {lam : ℝ}
    {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    (hsol : ∀ ⦃x₀ x₁ : X⦄ ⦃γ : ℝ → X⦄, φ x₀ ≠ ⊤ → φ x₁ ≠ ⊤ →
      TauCeti.IsGeodesicSegment γ x₀ x₁ → ∀ s ∈ Ioo (0 : ℝ) 1,
        ∃ u : ℝ → X, TauCeti.IsEVISolution lam φ u ∧ u 0 = γ s) :
    TauCeti.ConvexAlongGeodesics lam φ :=
  TauCeti.convexAlongGeodesics_of_mem_eviDomain hlsc fun _ _ _ hx₀ hx₁ hγ s hs ↦
    TauCeti.mem_eviDomain.2 (hsol hx₀ hx₁ hγ s hs)

/-- **Daneri–Savaré converse (`EVI_λ ⟹ GeodesicallyConvex`).** On a geodesic pseudometric space
`X`, for any `lam : ℝ` and lower semicontinuous energy `φ : X → EReal`, if every interior point of
every geodesic segment between points of `{x | φ x ≠ ⊤}` initiates a `TauCeti.IsEVISolution lam φ`
curve, then `TauCeti.GeodesicallyConvex lam φ` holds. -/
theorem eviSolution_implies_geodesicConvexity [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
    {lam : ℝ} {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    (hsol : ∀ ⦃x₀ x₁ : X⦄ ⦃γ : ℝ → X⦄, φ x₀ ≠ ⊤ → φ x₁ ≠ ⊤ →
      TauCeti.IsGeodesicSegment γ x₀ x₁ → ∀ s ∈ Ioo (0 : ℝ) 1,
        ∃ u : ℝ → X, TauCeti.IsEVISolution lam φ u ∧ u 0 = γ s) :
    TauCeti.GeodesicallyConvex lam φ :=
  (convexAlongGeodesics_of_forall_isEVISolution hlsc hsol).geodesicallyConvex

/-- **Two-way `EVI_λ` generation–convexity equivalence on complete Hadamard (`CAT(0)`) spaces.**
On a complete `CAT(0)` metric space `X`, for a proper lower semicontinuous energy `φ : X → EReal`
with nonempty Moreau–Yosida resolvents on `(0, τ_star)` over `closure {z | φ z ≠ ⊤}`
(`τ_star > 0`), `TauCeti.ConvexAlongGeodesics lam φ` (and `TauCeti.GeodesicallyConvex lam φ`) is
equivalent to dense `EVI_lam` generation `TauCeti.eviDomain lam φ = closure {x | φ x ≠ ⊤}` whenever
`{z | φ z ≠ ⊤}` is geodetically convex in `closure {z | φ z ≠ ⊤}`. -/
theorem geodesicallyConvex_iff_eviDomain_eq_closure_catZero [MetricSpace X] [CompleteSpace X]
    [TauCeti.IsCATZeroSpace X] {lam : ℝ} {τ_star : ℝ≥0} {φ : X → EReal}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ) (hτ_star : 0 < τ_star)
    (hres : ∀ τ ∈ Ioo 0 τ_star, ∀ x ∈ closure {z | φ z ≠ ⊤},
      (TauCeti.moreauYosidaResolvent φ τ x).Nonempty)
    (hgeo_clos : ∀ ⦃x₀ x₁ : X⦄ ⦃γ : ℝ → X⦄, φ x₀ ≠ ⊤ → φ x₁ ≠ ⊤ →
      TauCeti.IsGeodesicSegment γ x₀ x₁ → ∀ s ∈ Ioo (0 : ℝ) 1,
        γ s ∈ closure {z | φ z ≠ ⊤}) :
    TauCeti.GeodesicallyConvex lam φ ↔
      TauCeti.eviDomain lam φ = closure {x | φ x ≠ ⊤} := by
  constructor
  · intro hgc
    exact hgc.eviDomain_eq_closure hφ hlsc hτ_star hres
  · intro hdom
    refine TauCeti.geodesicallyConvex_of_mem_eviDomain hlsc fun _ _ _ hx₀ hx₁ hγ s hs ↦ ?_
    rw [hdom]
    exact hgeo_clos hx₀ hx₁ hγ s hs

end DaneriSavareBridge

/-! ### 4. Exponential Energy-Dissipation Decay and Unique Global Minimizers (`λ > 0`) -/

section ExponentialDecay

variable {X : Type*}

/-- **Exponential `e^{-2 λ t}` energy-dissipation decay along `TauCeti.eviSemiflow` (`λ > 0`).**
On a metric space `X` with `0 < lam`, lower semicontinuous energy `φ : X → EReal`, global minimizer
`x_star`, and initial state `x : TauCeti.eviDomain lam φ` of finite energy (`φ (x : X) ≠ ⊤`), the
energy gap along `TauCeti.eviSemiflow lam hlsc` decays at rate `e^{-2 lam t}` for all `t : ℝ≥0`. -/
theorem eviEnergyDissipation_exponential_decay [MetricSpace X] {lam : ℝ} (hlam : 0 < lam)
    {φ : X → EReal} (hlsc : LowerSemicontinuous φ) {x_star : X}
    (hmin : ∀ y : X, φ x_star ≤ φ y) (x : TauCeti.eviDomain lam φ)
    (hx : φ (x : X) ≠ ⊤) (t : ℝ≥0) :
    (φ (TauCeti.eviSemiflow lam hlsc t x : X)).toReal - (φ x_star).toReal ≤
      Real.exp (-(2 * lam * t)) * ((φ (x : X)).toReal - (φ x_star).toReal) := by
  have hu : TauCeti.IsEVISolution lam φ (fun r : ℝ ↦ TauCeti.eviFlow lam φ r.toNNReal (x : X)) :=
    TauCeti.isEVISolution_eviFlow x.2
  have hdecay := hu.sub_le_exp_mul_sub_zero hlam hlsc hmin (by simpa using hx) t.2
  simpa using hdecay

/-- Positive-time `e^{-2 λ (t - t₀)}` energy decay along `TauCeti.eviSemiflow` for arbitrary
initial states `x : TauCeti.eviDomain lam φ` (including boundary states with `φ (x : X) = ⊤`). -/
theorem eviSemiflow_pos_exponential_decay [MetricSpace X] {lam : ℝ} (hlam : 0 < lam)
    {φ : X → EReal} (hlsc : LowerSemicontinuous φ) {x_star : X}
    (hmin : ∀ y : X, φ x_star ≤ φ y) (x : TauCeti.eviDomain lam φ)
    {t₀ t : ℝ≥0} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    (φ (TauCeti.eviSemiflow lam hlsc t x : X)).toReal - (φ x_star).toReal ≤
      Real.exp (-(2 * lam * ((t : ℝ) - t₀))) *
        ((φ (TauCeti.eviSemiflow lam hlsc t₀ x : X)).toReal - (φ x_star).toReal) := by
  have hu : TauCeti.IsEVISolution lam φ (fun r : ℝ ↦ TauCeti.eviFlow lam φ r.toNNReal (x : X)) :=
    TauCeti.isEVISolution_eviFlow x.2
  have hdecay := hu.sub_le_exp_mul_sub hlam hlsc hmin (NNReal.coe_pos.2 ht₀)
    (NNReal.coe_le_coe.2 ht)
  simpa using hdecay

/-- **Unique global minimizer and simultaneous state/energy exponential decay (`λ > 0`).** On a
complete metric space `X` with `0 < lam`, lower semicontinuous energy `φ : X → EReal`, and nonempty
`TauCeti.eviDomain lam φ`, there exists a unique global minimizer `x_star` of `φ`; moreover `x_star`
belongs to `TauCeti.eviDomain lam φ`, is a fixed point of `TauCeti.eviFlow lam φ`, and attracts
every orbit of `TauCeti.eviSemiflow lam hlsc` at rate `e^{-lam t}` in distance and `e^{-2 lam t}`
in energy. -/
theorem existsUnique_minimizer_and_eviSemiflow_decay [MetricSpace X] [CompleteSpace X]
    {lam : ℝ} (hlam : 0 < lam) {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    (hne : (TauCeti.eviDomain lam φ).Nonempty) :
    ∃! x_star : X, (∀ y : X, φ x_star ≤ φ y) ∧
      x_star ∈ TauCeti.eviDomain lam φ ∧
      (∀ t : ℝ≥0, TauCeti.eviFlow lam φ t x_star = x_star) ∧
      (∀ (x : TauCeti.eviDomain lam φ) (t : ℝ≥0),
        dist (TauCeti.eviSemiflow lam hlsc t x : X) x_star ≤
          Real.exp (-(lam * t)) * dist (x : X) x_star) ∧
      ∀ (x : TauCeti.eviDomain lam φ), φ (x : X) ≠ ⊤ → ∀ t : ℝ≥0,
        (φ (TauCeti.eviSemiflow lam hlsc t x : X)).toReal - (φ x_star).toReal ≤
          Real.exp (-(2 * lam * t)) * ((φ (x : X)).toReal - (φ x_star).toReal) := by
  obtain ⟨x_star, ⟨hmin, hmem, htop, _, hfix, hquad⟩, huniq⟩ :=
    TauCeti.existsUnique_isMin_of_nonempty_eviDomain hlam hlsc hne
  have hbot := TauCeti.ne_bot_of_nonempty_eviDomain hlsc hne
  refine ⟨x_star, ⟨hmin, hmem, hfix, fun x t ↦ ?_, fun x hx t ↦
    eviEnergyDissipation_exponential_decay hlam hlsc hmin x hx t⟩, fun z hz ↦ ?_⟩
  · have hu := TauCeti.isEVISolution_eviFlow x.2
    simpa using hu.dist_le_exp_of_isMin hlam hlsc hmin t.2
  · have hz_le : φ z ≤ φ x_star := hz.1 x_star
    have hz_top : φ z ≠ ⊤ := ne_top_of_le_ne_top htop hz_le
    have hqz := hquad z hz_top
    rw [← EReal.coe_toReal hz_top (hbot z), ← EReal.coe_toReal htop (hbot x_star),
      EReal.coe_le_coe_iff] at hz_le
    exact dist_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _)))

end ExponentialDecay

/-! ### 5. Brézis–Komura Hilbert Subdifferential Equivalence and Minimal-Section Law -/

section HilbertSubdifferentialBridge

section InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma absolutelyContinuousOnInterval_exp_mul_dist_sq {lam : ℝ} {u : ℝ → H} (y : H)
    {a b : ℝ} (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval
      (fun r ↦ Real.exp (lam * (r - a)) * (‖u r - y‖ ^ 2 / 2)) a b := by
  have hquad : AbsolutelyContinuousOnInterval (fun r ↦ ‖u r - y‖ ^ 2 / 2) a b :=
    hu.comp_of_contDiffAt (φ := fun z : H ↦ ‖z - y‖ ^ 2 / 2) fun z _ ↦
      (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const 2).contDiffAt
  have hexp : AbsolutelyContinuousOnInterval (fun r ↦ Real.exp (lam * (r - a))) a b :=
    ((Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn
      ).absolutelyContinuousOnInterval
  exact hexp.smul hquad

private lemma hasDerivAt_exp_mul_dist_sq {lam : ℝ} {u : ℝ → H} {v y : H} {a r : ℝ}
    (hu : HasDerivAt u v r) :
    HasDerivAt (fun τ ↦ Real.exp (lam * (τ - a)) * (‖u τ - y‖ ^ 2 / 2))
      (Real.exp (lam * (r - a)) * (⟪u r - y, v⟫ + lam * (‖u r - y‖ ^ 2 / 2))) r := by
  have hq : HasDerivAt (fun τ ↦ ‖u τ - y‖ ^ 2 / 2) ⟪u r - y, v⟫ r := by
    convert ((hu.sub_const y).norm_sq.div_const 2) using 1
    ring
  have hexp : HasDerivAt (fun τ ↦ Real.exp (lam * (τ - a)))
      (Real.exp (lam * (r - a)) * lam) r := by
    simpa [mul_comm] using (((hasDerivAt_id r).sub_const a).const_mul lam).exp
  convert hexp.mul hq using 1
  ring

private lemma antitoneOn_of_isSubdifferentialGradientCurve {lam : ℝ} {φ : H → EReal}
    (hlsc : LowerSemicontinuous φ) {u : ℝ → H}
    (hu : TauCeti.IsSubdifferentialGradientCurve lam φ u) :
    AntitoneOn (fun t ↦ φ (u t)) (Ioi 0) := by
  rcases TauCeti.isSubdifferentialGradientCurve_def lam φ u |>.1 hu with
    ⟨hcont, hac, hfin, hae⟩
  intro s (hs : 0 < s) t (ht : 0 < t) hst
  by_contra hlt
  push Not at hlt
  set S := Icc s t ∩ u ⁻¹' (φ ⁻¹' Iic (φ (u s)))
  have hu_Icc : ContinuousOn u (Icc s t) :=
    hcont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hs.le))
  have hS_closed : IsClosed S :=
    hu_Icc.preimage_isClosed_of_isClosed isClosed_Icc (hlsc.isClosed_preimage _)
  have hsS : s ∈ S := ⟨⟨le_rfl, hst⟩, mem_preimage.2 (mem_preimage.2 (mem_Iic.2 le_rfl))⟩
  have hbdd : BddAbove S := ⟨t, fun r hr ↦ hr.1.2⟩
  set a := sSup S
  have haS : a ∈ S := hS_closed.csSup_mem ⟨s, hsS⟩ hbdd
  have ha_pos : 0 < a := hs.trans_le (le_csSup hbdd hsS)
  have hat : a ≤ t := haS.1.2
  have hgt : ∀ r ∈ Icc a t, φ (u a) ≤ φ (u r) := by
    intro r hr
    rcases hr.1.eq_or_lt with rfl | har
    · exact le_rfl
    · have hrS : r ∉ S := fun hrS ↦ (le_csSup hbdd hrS).not_gt har
      have hsr : φ (u s) < φ (u r) := by
        by_contra hle
        exact hrS ⟨⟨haS.1.1.trans har.le, hr.2⟩, not_lt.1 hle⟩
      exact haS.2.trans hsr.le
  set G : ℝ → ℝ := fun r ↦ Real.exp (lam * (r - a)) * (‖u r - u a‖ ^ 2 / 2)
  have hG_ac : AbsolutelyContinuousOnInterval G a t :=
    absolutelyContinuousOnInterval_exp_mul_dist_sq (u a) (hac ha_pos hat)
  have hG_deriv_nonpos : ∀ᵐ r ∂volume.restrict (Ioc a t), deriv G r ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae] with r hr hrI
    have hr_pos : 0 < r := ha_pos.trans hrI.1
    obtain ⟨v, hv_der, hv_sub⟩ := hr hr_pos
    have hG_der := hasDerivAt_exp_mul_dist_sq (lam := lam) (y := u a) (a := a) hv_der
    rw [hG_der.deriv]
    have hineq := TauCeti.toReal_add_le_toReal_of_mem_strongSubdifferential hv_sub
      (hfin ha_pos).1
    have hφ_le : (φ (u a)).toReal ≤ (φ (u r)).toReal :=
      EReal.toReal_le_toReal (hgt r (Ioc_subset_Icc_self hrI))
        (hfin ha_pos).2 (hfin hr_pos).1
    have hin : ⟪-v, u a - u r⟫ = ⟪u r - u a, v⟫ := by
      rw [inner_neg_left, show u a - u r = -(u r - u a) by abel, inner_neg_right, neg_neg,
        real_inner_comm]
    rw [hin, norm_sub_rev (u a) (u r)] at hineq
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hftc := hG_ac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hat] at hftc
  have hint_nonpos : ∫ r in Ioc a t, deriv G r ≤ 0 :=
    integral_nonpos_of_ae hG_deriv_nonpos
  have hGa : G a = 0 := by simp [G]
  have hGt_le : G t ≤ 0 := by linarith
  have hGt_nn : 0 ≤ G t := mul_nonneg (Real.exp_pos _).le (by positivity)
  have hnorm0 : ‖u t - u a‖ ^ 2 / 2 = 0 :=
    (mul_eq_zero.1 (le_antisymm hGt_le hGt_nn)).resolve_left (Real.exp_pos _).ne'
  have huta : u t = u a := sub_eq_zero.1 (norm_eq_zero.1
    (sq_eq_zero_iff.1 (by linarith)))
  exact (haS.2.trans_lt hlt).ne (huta ▸ rfl)

/-- **Brézis–Komura forward bridge (`IsSubdifferentialGradientCurve ⟹ IsEVISolution`).** On any
real inner product space `H` (without completeness or geodesic-convexity assumptions), every strong
subdifferential gradient trajectory `TauCeti.IsSubdifferentialGradientCurve lam φ u` of a lower
semicontinuous energy `φ : H → EReal` is a metric `TauCeti.IsEVISolution lam φ u` trajectory. -/
theorem hilbertSubdiffFlow_is_tauCetiEVISolution {lam : ℝ} {φ : H → EReal}
    (hlsc : LowerSemicontinuous φ) {u : ℝ → H}
    (hu : TauCeti.IsSubdifferentialGradientCurve lam φ u) :
    TauCeti.IsEVISolution lam φ u := by
  have hanti := antitoneOn_of_isSubdifferentialGradientCurve hlsc hu
  rcases TauCeti.isSubdifferentialGradientCurve_def lam φ u |>.1 hu with
    ⟨hcont, hac, hfin, hae⟩
  have hbot_all : ∀ y : H, φ y ≠ ⊥ := by
    have hpos : volume (Ioi (0 : ℝ)) ≠ 0 := by simp
    have hex : ∃ r ∈ Ioi (0 : ℝ), ∃ v : H, HasDerivAt u v r ∧
        -v ∈ TauCeti.strongSubdifferential lam φ (u r) := by
      by_contra hno
      push Not at hno
      have hsub : Ioi (0 : ℝ) ⊆ {r : ℝ | ¬ (0 < r → ∃ v : H, HasDerivAt u v r ∧
          -v ∈ TauCeti.strongSubdifferential lam φ (u r))} :=
        fun r hr himp ↦ let ⟨v, hv1, hv2⟩ := himp hr; hno r hr v hv1 hv2
      exact hpos (measure_mono_null hsub (ae_iff.1 hae))
    obtain ⟨r, -, v, -, hv_sub⟩ := hex
    exact TauCeti.apply_ne_bot_of_mem_strongSubdifferential hv_sub
  have hint_pos : ∀ y : H, φ y ≠ ⊤ → ∀ s t : ℝ, 0 < s → s < t →
      Real.exp (lam * (t - s)) * (dist (u t) y ^ 2 / 2) - dist (u s) y ^ 2 / 2 ≤
        (∫ r in 0..(t - s), Real.exp (lam * r)) * ((φ y).toReal - (φ (u t)).toReal) := by
    intro y hy s t hs hst
    have ht : 0 < t := hs.trans hst
    set c : ℝ := (φ y).toReal - (φ (u t)).toReal
    set G : ℝ → ℝ := fun r ↦ Real.exp (lam * (r - s)) * (‖u r - y‖ ^ 2 / 2)
    have hG_ac : AbsolutelyContinuousOnInterval G s t :=
      absolutelyContinuousOnInterval_exp_mul_dist_sq y (hac hs hst.le)
    have hbound_ae : ∀ᵐ r ∂volume.restrict (Ioc s t),
        deriv G r ≤ Real.exp (lam * (r - s)) * c := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hae] with r hr hrI
      have hr_pos : 0 < r := hs.trans hrI.1
      obtain ⟨v, hv_der, hv_sub⟩ := hr hr_pos
      have hG_der := hasDerivAt_exp_mul_dist_sq (lam := lam) (y := y) (a := s) hv_der
      rw [hG_der.deriv]
      have hineq := TauCeti.toReal_add_le_toReal_of_mem_strongSubdifferential hv_sub hy
      have hφ_le : (φ (u t)).toReal ≤ (φ (u r)).toReal :=
        EReal.toReal_le_toReal (hanti hr_pos ht hrI.2) (hfin ht).2 (hfin hr_pos).1
      have hin : ⟪-v, y - u r⟫ = ⟪u r - y, v⟫ := by
        rw [inner_neg_left, show y - u r = -(u r - y) by abel, inner_neg_right, neg_neg,
          real_inner_comm]
      rw [hin, norm_sub_rev y (u r)] at hineq
      exact mul_le_mul_of_nonneg_left (by dsimp [c]; linarith) (Real.exp_pos _).le
    have hftc := hG_ac.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hst.le] at hftc
    have hMaj_ii : IntervalIntegrable (fun r ↦ Real.exp (lam * (r - s)) * c) volume s t :=
      ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.sub continuous_const))).mul continuous_const).intervalIntegrable s t
    have hle_int : ∫ r in Ioc s t, deriv G r ≤
        ∫ r in Ioc s t, Real.exp (lam * (r - s)) * c :=
      integral_mono_ae hG_ac.intervalIntegrable_deriv.1 hMaj_ii.1 hbound_ae
    have hshift : ∫ r in Ioc s t, Real.exp (lam * (r - s)) * c =
        (∫ r in 0..(t - s), Real.exp (lam * r)) * c := by
      rw [← intervalIntegral.integral_of_le hst.le, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_right (fun q ↦ Real.exp (lam * q)) s, sub_self]
    have hGs : G s = dist (u s) y ^ 2 / 2 := by simp [G, dist_eq_norm]
    have hGt : G t = Real.exp (lam * (t - s)) * (dist (u t) y ^ 2 / 2) := by
      simp [G, dist_eq_norm]
    linarith
  refine TauCeti.isEVISolution_of_apply_le hlsc hcont ⟨u 1, (hfin one_pos).1⟩
    (fun t ht ↦ (hfin ht).2) fun y hy s t hs hst ↦ ?_
  have ht : 0 < t := hs.trans_lt hst
  have hint_all : Real.exp (lam * (t - s)) * (dist (u t) y ^ 2 / 2) - dist (u s) y ^ 2 / 2 ≤
      (∫ r in 0..(t - s), Real.exp (lam * r)) * ((φ y).toReal - (φ (u t)).toReal) := by
    rcases hs.eq_or_lt with rfl | hs_pos
    · have hcl : (0 : ℝ) ∈ closure (Ioo 0 t) := by
        rw [closure_Ioo ht.ne]; exact ⟨le_rfl, ht.le⟩
      have hu0 : ContinuousWithinAt (fun r ↦ dist (u r) y ^ 2 / 2) (Ioo 0 t) 0 :=
        (((hcont 0 self_mem_Ici).mono (Ioo_subset_Ioi_self.trans Ioi_subset_Ici_self)).dist
          continuousWithinAt_const).pow 2 |>.div_const 2
      have hE : Continuous fun T ↦ ∫ r in 0..T, Real.exp (lam * r) :=
        intervalIntegral.continuous_primitive (fun _ _ ↦ (by fun_prop : Continuous fun r ↦
          Real.exp (lam * r)).intervalIntegrable _ _) 0
      refine ContinuousWithinAt.closure_le hcl
        (f := fun q ↦ Real.exp (lam * (t - q)) * (dist (u t) y ^ 2 / 2) - dist (u q) y ^ 2 / 2)
        (g := fun q ↦ (∫ r in 0..(t - q), Real.exp (lam * r)) *
          ((φ y).toReal - (φ (u t)).toReal)) ?_ ?_ fun q hq ↦ hint_pos y hy q t hq.1 hq.2
      · exact ((by fun_prop : Continuous fun q ↦
          Real.exp (lam * (t - q)) * (dist (u t) y ^ 2 / 2)).continuousWithinAt).sub hu0
      · exact ((hE.comp (continuous_sub_left t)).mul continuous_const).continuousWithinAt
    · exact hint_pos y hy s t hs_pos hst
  have hE_pos : 0 < ∫ r in 0..(t - s), Real.exp (lam * r) :=
    TauCeti.integral_exp_mul_pos lam (sub_pos.2 hst)
  rw [← EReal.coe_toReal (hfin ht).1 (hfin ht).2, ← EReal.coe_toReal hy (hbot_all y),
    ← EReal.coe_add, EReal.coe_le_coe_iff, ← sub_le_iff_le_add',
    le_div_iff₀ (by positivity)]
  nlinarith

end InnerProductSpace

section CompleteHilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Brézis–Komura converse bridge (`IsEVISolution ⟹ IsSubdifferentialGradientCurve`).** On any
complete real Hilbert space `H`, every metric `TauCeti.IsEVISolution lam φ u` trajectory of a lower
semicontinuous energy `φ : H → EReal` is a strong Hilbert subdifferential gradient trajectory
`TauCeti.IsSubdifferentialGradientCurve lam φ u`. -/
theorem tauCetiEVISolution_is_hilbertSubdiffFlow {lam : ℝ} {φ : H → EReal}
    (hlsc : LowerSemicontinuous φ) {u : ℝ → H}
    (hu : TauCeti.IsEVISolution lam φ u) :
    TauCeti.IsSubdifferentialGradientCurve lam φ u := by
  have hcms := hu.isCurveOfMaximalSlope hlsc
  have hac : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval u a b :=
    fun a b ha hab ↦ ((TauCeti.isCurveOfMaximalSlope_iff.1 hcms).2 ha (ha.trans_le hab) hab).1
  have hloc : LocallyLipschitzOn (Ioi 0) u := hu.locallyLipschitzOn hlsc
  have hn : ∀ n : ℕ, ∀ᵐ t, t ∈ Ioo ((n : ℝ) + 1)⁻¹ (n + 2) →
      HasDerivAt u (deriv u t) t := fun n ↦ by
    set a : ℝ := ((n : ℝ) + 1)⁻¹
    set b : ℝ := (n : ℝ) + 2
    have ha : 0 < a := by positivity
    have hab : a ≤ b := (inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])).trans
      (by linarith [n.cast_nonneg (α := ℝ)])
    have hsub : Icc a b ⊆ Ioi 0 := fun r hr ↦ ha.trans_le hr.1
    have hae_Icc := hloc.ae_hasDerivAt_deriv_hilbert hab hsub
    rw [ae_restrict_iff' measurableSet_Icc] at hae_Icc
    filter_upwards [hae_Icc] with t ht ht_oo using ht (Ioo_subset_Icc_self ht_oo)
  have hae_der : ∀ᵐ t : ℝ, 0 < t → HasDerivAt u (deriv u t) t := by
    filter_upwards [ae_all_iff.2 hn] with t ht ht0
    obtain ⟨n, hn_gt⟩ := exists_nat_gt (max t t⁻¹)
    have ht_lt : t < (n : ℝ) + 2 := by linarith [le_max_left t t⁻¹]
    have hinv_lt : t⁻¹ < (n : ℝ) + 1 := by linarith [le_max_right t t⁻¹]
    exact ht n ⟨(inv_lt_comm₀ ht0 (by positivity)).1 hinv_lt, ht_lt⟩
  refine TauCeti.isSubdifferentialGradientCurve_def lam φ u |>.2
    ⟨hu.continuousOn, hac, fun t ht ↦ ⟨hu.apply_ne_top ht, hu.apply_ne_bot ht⟩, ?_⟩
  filter_upwards [hae_der] with t ht_der ht0
  have hd := ht_der ht0
  refine ⟨deriv u t, hd, ?_⟩
  rw [TauCeti.mem_strongSubdifferential_iff]
  refine ⟨hu.apply_ne_bot ht0, hu.apply_ne_top ht0, fun y ↦ ?_⟩
  rcases eq_or_ne (φ y) ⊤ with hy | hy
  · rw [hy]; exact le_top
  have hbot_y : φ y ≠ ⊥ :=
    TauCeti.ne_bot_of_nonempty_eviDomain hlsc ⟨u 0, hu.apply_mem_eviDomain le_rfl⟩ y
  have hd_sq : HasDerivAt (fun r ↦ dist (u r) y ^ 2 / 2) ⟪u t - y, deriv u t⟫ t := by
    simp only [dist_eq_norm]
    convert (((hd.sub_const y).norm_sq).div_const 2) using 1
    ring
  have hT : Tendsto
      (fun s ↦ ((slope (fun r ↦ dist (u r) y ^ 2 / 2) t s : ℝ) : EReal))
      (𝓝[>] t) (𝓝 ((⟪u t - y, deriv u t⟫ : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp
      ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1 hd_sq.hasDerivWithinAt)
  have hevi := hu.limsup_slope_add_le hy ht0
  rw [hT.limsup_eq, ← EReal.coe_toReal (hu.apply_ne_top ht0) (hu.apply_ne_bot ht0),
    ← EReal.coe_toReal hy hbot_y, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff,
    dist_eq_norm] at hevi
  rw [← EReal.coe_toReal (hu.apply_ne_top ht0) (hu.apply_ne_bot ht0),
    ← EReal.coe_toReal hy hbot_y, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hin : ⟪-deriv u t, y - u t⟫ = ⟪u t - y, deriv u t⟫ := by
    rw [inner_neg_left, show y - u t = -(u t - y) by abel, inner_neg_right, neg_neg,
      real_inner_comm]
  rw [hin, norm_sub_rev y (u t)]
  linarith

/-- **Exact Brézis–Komura equivalence on Hilbert spaces across all `λ ∈ ℝ`.** For any lower
semicontinuous energy `φ : H → EReal` on a complete real Hilbert space `H` and any `lam : ℝ`,
`TauCeti.IsEVISolution lam φ u` holds if and only if
`TauCeti.IsSubdifferentialGradientCurve lam φ u` holds. -/
theorem isEVISolution_iff_isSubdifferentialGradientCurve {lam : ℝ} {φ : H → EReal}
    (hlsc : LowerSemicontinuous φ) {u : ℝ → H} :
    TauCeti.IsEVISolution lam φ u ↔ TauCeti.IsSubdifferentialGradientCurve lam φ u :=
  ⟨tauCetiEVISolution_is_hilbertSubdiffFlow hlsc, hilbertSubdiffFlow_is_tauCetiEVISolution hlsc⟩

/-- **Minimal-norm subgradient velocity law (`-u'(t) = ∂_λ^∘ φ(u(t))` a.e.).** On a complete real
Hilbert space `H`, for a proper lower semicontinuous `lam`-geodesically convex energy
`φ : H → EReal` and an `EVI_lam` solution `u : ℝ → H`, for Lebesgue-almost every `t > 0` the curve
`u` is strongly differentiable at `t` with `-deriv u t = TauCeti.minimalSubgradient lam φ (u t)`. -/
theorem ae_neg_deriv_eq_minimalSubgradient {lam : ℝ} {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hgc : TauCeti.GeodesicallyConvex lam φ) {u : ℝ → H}
    (hu : TauCeti.IsEVISolution lam φ u) :
    ∀ᵐ t : ℝ, 0 < t →
      HasDerivAt u (-TauCeti.minimalSubgradient lam φ (u t)) t ∧
        -deriv u t = TauCeti.minimalSubgradient lam φ (u t) := by
  have hsub := (TauCeti.isSubdifferentialGradientCurve_def lam φ u).1
    (tauCetiEVISolution_is_hilbertSubdiffFlow hlsc hu)
  filter_upwards [hsub.2.2.2, hu.ae_descendingSlope_eq_metricDerivative hlsc] with t ht_sub ht_md
    ht0
  obtain ⟨v, hv_der, hv_mem⟩ := ht_sub ht0
  have hv_eq : v = deriv u t := hv_der.deriv.symm
  have hne : (TauCeti.strongSubdifferential lam φ (u t)).Nonempty := ⟨-v, hv_mem⟩
  have hsl_eq := TauCeti.descendingSlope_eq_ofReal_norm_minimalSubgradient hφ hlsc hgc hne
  have hmd_val : TauCeti.metricDerivative u t = ENNReal.ofReal ‖v‖ := by
    have hlim : Tendsto (fun s : ℝ ↦ edist (u s) (u t) / edist s t) (𝓝[≠] t)
        (𝓝 (ENNReal.ofReal ‖v‖)) := by
      have hsl := hasDerivAt_iff_tendsto_slope.1 hv_der
      have hnorm : Tendsto (fun s : ℝ ↦ ENNReal.ofReal ‖slope u t s‖) (𝓝[≠] t)
          (𝓝 (ENNReal.ofReal ‖v‖)) :=
        (ENNReal.continuous_ofReal.comp continuous_norm).continuousAt.tendsto.comp hsl
      refine hnorm.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hst : s ≠ t)
      rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv, edist_dist, edist_dist,
        dist_eq_norm, Real.dist_eq, ← ENNReal.ofReal_div_of_pos (abs_pos.2 (sub_ne_zero.2 hst)),
        div_eq_inv_mul]
    rw [TauCeti.metricDerivative_def, hlim.limsup_eq]
  have hnorm_eq : ‖-v‖ = ‖TauCeti.minimalSubgradient lam φ (u t)‖ := by
    have h1 : ENNReal.ofReal ‖TauCeti.minimalSubgradient lam φ (u t)‖ = ENNReal.ofReal ‖v‖ :=
      hsl_eq.symm.trans ((ht_md ht0).trans hmd_val)
    rw [norm_neg]
    exact ((ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _)).1 h1).symm
  obtain ⟨w, hw_spec, hw_uniq⟩ :=
    TauCeti.existsUnique_minimal_norm_strongSubdifferential hne
  have hm_eq_w : TauCeti.minimalSubgradient lam φ (u t) = w :=
    hw_uniq _ ⟨TauCeti.minimalSubgradient_mem hne, fun z hz ↦ TauCeti.norm_minimalSubgradient_le hz⟩
  have hv_eq_w : -v = w :=
    hw_uniq (-v) ⟨hv_mem, fun z hz ↦ hnorm_eq.le.trans (TauCeti.norm_minimalSubgradient_le hz)⟩
  have hneg_v : -v = TauCeti.minimalSubgradient lam φ (u t) := hv_eq_w.trans hm_eq_w.symm
  have hv_val : v = -TauCeti.minimalSubgradient lam φ (u t) := by
    rw [← hneg_v, neg_neg]
  exact ⟨hv_val ▸ hv_der, hv_eq ▸ hneg_v⟩

/-- **Non-vacuity witness on a nontrivial complete Hilbert space.** On any nontrivial complete real
Hilbert space `H`, the `1`-strongly convex quadratic energy `φ y = ‖y‖^2 / 2` admits a nonzero
initial point `x₀` whose orbit `u t = exp (-t) • x₀` simultaneously satisfies
`TauCeti.IsEVISolution 1 φ u`, `TauCeti.IsSubdifferentialGradientCurve 1 φ u`, strict initial
energy gap, and exact `e^{-2 t}` energy dissipation. -/
theorem exists_hilbert_evi_subdiff_witness [Nontrivial H] :
    let φ : H → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
    ∃ x₀ : H, x₀ ≠ 0 ∧
      TauCeti.IsEVISolution 1 φ (fun t ↦ Real.exp (-t) • x₀) ∧
      TauCeti.IsSubdifferentialGradientCurve 1 φ (fun t ↦ Real.exp (-t) • x₀) ∧
      0 < (φ x₀).toReal - (φ 0).toReal ∧
      ∀ t : ℝ≥0,
        (φ (TauCeti.eviFlow 1 φ t x₀)).toReal - (φ 0).toReal =
          Real.exp (-(2 * (t : ℝ))) * ((φ x₀).toReal - (φ 0).toReal) := by
  intro φ
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hlsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
  have hevi : TauCeti.IsEVISolution 1 φ (fun t ↦ Real.exp (-t) • x₀) :=
    TauCeti.isEVISolution_exp_neg_smul x₀
  refine ⟨x₀, hx₀, hevi, tauCetiEVISolution_is_hilbertSubdiffFlow hlsc hevi, ?_, fun t ↦ ?_⟩
  · simp only [φ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      EReal.toReal_coe, sub_zero]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.2 hx₀)) two_pos
  · simp only [φ, TauCeti.eviFlow_half_norm_sq t x₀, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_pow, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, EReal.toReal_coe, sub_zero]
    rw [← Real.exp_nat_mul]
    ring_nf

end CompleteHilbertSpace

end HilbertSubdifferentialBridge

end Probability.Diffusion.GradientFlowInterop

end

end
