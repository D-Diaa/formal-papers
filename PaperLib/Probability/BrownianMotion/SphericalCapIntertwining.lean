module

public import PaperLib.Probability.Diffusion.EntranceAbsorption
public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.MarkovProcess.StrongStationaryTime
public import PaperLib.Probability.StochasticGeometry.SphericalCap
public import PaperLib.Probability.MarkovProcess.SphericalHeatKernel
public import PaperLib.Probability.StochasticCalculus.OccupationTimes
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic

import PaperLib.Geometry.Riemannian.IsometryLaplacian
import PaperLib.Geometry.Riemannian.SphereLaplacian
import PaperLib.Probability.MarkovProcess.SphericalHeatPositivity
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Probability.HasLaw
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic

/-!
# Accelerated Spherical Brownian Motion, Cap Intertwinings, and Properties (under standard Lean
axioms)

Develops the canonical probabilistic interfaces and theory (under standard Lean axioms) for
accelerated spherical Brownian motion and spherical-cap intertwinings on
`RoundSphere n = S^{n+1} ⊂ ℝ^{n+2}` (`n : ℕ`):

1. **Core probabilistic predicates**:
   - `PaperLib.ProbabilityTheory.IsAcceleratedSphericalBrownianMotion`: $\mathcal{F}$-adapted, a.s.
     continuous process on `RoundSphere n` started a.s. at `x`, solving the Stroock–Varadhan
     martingale problem for `(Δ_{S^{n+1}}, C²(S^{n+1}))` under a probability measure `P`.
   - `PaperLib.ProbabilityTheory.IsRadialCapDiffusion`: variance-$2$ entrance-to-absorption
     diffusion `(B, R, τ)` on `[0, π]` with drift `sphericalCapDrift n`, staying strictly in
     `(0, π)` on `(0, τ)` and absorbed at `π` on `[τ, ∞)`.
   - `PaperLib.ProbabilityTheory.IsSphericalCapIntertwining`: coupling of an accelerated spherical
     Brownian motion `X` started at `x` with a radial cap diffusion `(B, R, τ)` where `τ` is an
     inclusive Diaconis–Fill strong stationary time, each marginal `X_t` is mixed by
     `sphericalCapMeasure` on `{t < τ}` and `uniformSphereMeasure` on `{τ ≤ t}`, and `X_τ` is
     mixed by `sphericalCapMeasure n x (R τ)`.
   - `PaperLib.ProbabilityTheory.IsFullCoupledSphericalCap`,
     `PaperLib.ProbabilityTheory.IsReflectionCoupledSphericalCap`,
     `PaperLib.ProbabilityTheory.IsAntipodalSphericalCapDiffusion`: the three concrete
     spherical-cap couplings on `S^{n+1}` (`1 ≤ n`), with complete projection APIs.
2. **Uniqueness, equivariance, and atomless sharp stationarity (under standard Lean axioms)**:
   - `PaperLib.ProbabilityTheory.IsAcceleratedSphericalBrownianMotion.map_eq_sphericalHeatMeasure`:
     unique time marginals `P.map (X t) = sphericalHeatMeasure (n + 1) t x` for all `t > 0`.
   - `PaperLib.ProbabilityTheory.IsAcceleratedSphericalBrownianMotion.map_unitSphereEquiv` and
     `PaperLib.ProbabilityTheory.IsSphericalCapIntertwining.map_unitSphereEquiv`:
     `O(n + 2)`-equivariance.
   - `PaperLib.ProbabilityTheory.IsSphericalCapIntertwining.ae_hittingTime_eq_sInf`,
     `hasLaw_at_hittingTime`, `prob_hittingTime_eq_zero`, `isSharpStrictStrongStationaryTime`,
     `separationDiscrepancy_eq_probReal_ge`, `probReal_ge_eq_one_sub_heatKernel`:
     atomlessness and sharp strict strong stationarity from standard Lean axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.sphereC2Domain`,
  `PaperLib.ProbabilityTheory.sphereCoordDynkin`,
  `PaperLib.ProbabilityTheory.IsAcceleratedSphericalBrownianMotion`,
  `PaperLib.ProbabilityTheory.IsRadialCapDiffusion`,
  `PaperLib.ProbabilityTheory.IsSphericalCapIntertwining`,
  `PaperLib.ProbabilityTheory.IsFullCoupledSphericalCap`,
  `PaperLib.ProbabilityTheory.IsReflectionCoupledSphericalCap`,
  `PaperLib.ProbabilityTheory.IsAntipodalSphericalCapDiffusion`.
* `PaperLib.ProbabilityTheory.IsAcceleratedSphericalBrownianMotion.map_eq_sphericalHeatMeasure`,
  `PaperLib.ProbabilityTheory.IsAcceleratedSphericalBrownianMotion.map_unitSphereEquiv`,
  `PaperLib.ProbabilityTheory.IsSphericalCapIntertwining.map_unitSphereEquiv`,
  `PaperLib.ProbabilityTheory.IsSphericalCapIntertwining.ae_hittingTime_eq_sInf`,
  `PaperLib.ProbabilityTheory.IsSphericalCapIntertwining.hasLaw_at_hittingTime`,
  `PaperLib.ProbabilityTheory.IsSphericalCapIntertwining.prob_hittingTime_eq_zero`,
  `PaperLib.ProbabilityTheory.IsSphericalCapIntertwining.isSharpStrictStrongStationaryTime`,
  `PaperLib.ProbabilityTheory.IsSphericalCapIntertwining.separationDiscrepancy_eq_probReal_ge`,
  `PaperLib.ProbabilityTheory.IsSphericalCapIntertwining.probReal_ge_eq_one_sub_heatKernel`.

## References

* E. P. Hsu, *Stochastic Analysis on Manifolds*, Graduate Studies in Mathematics, vol. 38,
  American Mathematical Society, 2002 (DOI: `10.1090/gsm/038`).
* M. Arnaudon, K. Coulibaly-Pasquier, and L. Miclo, *Construction of set-valued dual processes on
  manifolds*, Forum Math. Sigma 11 (2023), Paper No. e48, and *Couplings of Brownian motions with
  set-valued dual processes on Riemannian manifolds*, J. Éc. polytech. — Math. 11 (2024)
  (DOI: `10.5802/jep.258`).
* K. Coulibaly-Pasquier and L. Miclo, *On the evolution by duality of domains on manifolds*,
  Mém. Soc. Math. Fr. (N.S.) 171 (2021) (DOI: `10.24033/msmf.479`).
* L. C. G. Rogers and J. W. Pitman, *Markov Functions*, Ann. Probab. 9 (1981)
  (DOI: `10.1214/aop/1176994363`).
* T. Lindvall and L. C. G. Rogers, *Coupling of Multidimensional Diffusions by Reflection*,
  Ann. Probab. 14 (1986) (DOI: `10.1214/aop/1176992442`).
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module ProbabilityTheory Real Set TauCeti
open TauCeti.Probability TopologicalSpace
open scoped ENNReal Manifold NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Core Probabilistic Definitions -/

/-- The class $C^2(\mathbb{S}^{n+1}, \mathbb{R})$ of twice continuously differentiable real-valued
functions on the unit round sphere `RoundSphere n`. -/
@[expose] def sphereC2Domain (n : ℕ) : Set (RoundSphere n → ℝ) :=
  {f | ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) 2 f}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphereC2Domain`. -/
@[simp, grind =]
theorem mem_sphereC2Domain_iff {n : ℕ} {f : RoundSphere n → ℝ} :
    f ∈ sphereC2Domain n ↔ ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) 2 f := Iff.rfl

/-- An **accelerated spherical Brownian motion** on $\mathbb{S}^{n+1}$ started at $x$ relative to
$(\mathcal{F}_t)$ under $P$: $P$ is a probability measure, $X$ is $\mathcal{F}$-adapted and
almost-surely continuous with $X_0 = x$ almost surely, and $X$ solves the Stroock–Varadhan
martingale problem for $(\Delta_{\mathbb{S}^{n+1}}, C^2(\mathbb{S}^{n+1}))$. -/
@[expose] def IsAcceleratedSphericalBrownianMotion {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → RoundSphere n)
    (x : RoundSphere n) : Prop :=
  IsProbabilityMeasure P ∧ Adapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
    (∀ᵐ ω ∂P, X 0 ω = x) ∧
    IsMartingaleProblemSolution (TauCeti.Manifold.laplaceBeltrami (𝓡 (n + 1)))
      (sphereC2Domain n) ℱ X P

/-- Definitional characterization of
`PaperLib.ProbabilityTheory.IsAcceleratedSphericalBrownianMotion`. -/
@[grind =]
theorem isAcceleratedSphericalBrownianMotion_iff {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → RoundSphere n} {x : RoundSphere n} :
    IsAcceleratedSphericalBrownianMotion P ℱ X x ↔
      IsProbabilityMeasure P ∧ Adapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
        (∀ᵐ ω ∂P, X 0 ω = x) ∧
        IsMartingaleProblemSolution (TauCeti.Manifold.laplaceBeltrami (𝓡 (n + 1)))
          (sphereC2Domain n) ℱ X P := Iff.rfl

/-- A **radial spherical-cap diffusion** `(B, R, τ)` at dimension parameter `n`: an
entrance-to-absorption diffusion on `[0, π]` with variance $2$ and drift `sphericalCapDrift n`,
staying strictly inside `(0, π)` for `0 < t < τ` and absorbed at `π` for `t ≥ τ` almost surely. -/
@[expose] def IsRadialCapDiffusion (n : ℕ) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (B R : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) : Prop :=
  IsEntranceAbsorptionDiffusion P ℱ B 0 Real.pi (sphericalCapDrift n) R τ ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → t < τ ω → R t ω ∈ Set.Ioo (0 : ℝ) Real.pi) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω ≤ t → R t ω = Real.pi)

/-- Definitional characterization of `PaperLib.ProbabilityTheory.IsRadialCapDiffusion`. -/
@[grind =]
theorem isRadialCapDiffusion_iff {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B R : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} :
    IsRadialCapDiffusion n P ℱ B R τ ↔
      IsEntranceAbsorptionDiffusion P ℱ B 0 Real.pi (sphericalCapDrift n) R τ ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → t < τ ω → R t ω ∈ Set.Ioo (0 : ℝ) Real.pi) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω ≤ t → R t ω = Real.pi) := Iff.rfl

/-- A **spherical-cap intertwining** `(X, B, R, τ)` on $\mathbb{S}^{n+1}$ started at `x` relative
to filtrations `(ℱX, ℱR)`: `X` is an `ℱX`-accelerated spherical Brownian motion started at `x`,
`(B, R, τ)` is an `ℱR`-radial spherical-cap diffusion, `τ` is an inclusive Diaconis–Fill strong
stationary time for `X` with target `uniformSphereMeasure`, each time marginal `X_t` is mixed by
`sphericalCapMeasure n x (R t)` on `{t < τ}` and `uniformSphereMeasure` on `{τ ≤ t}`, and `X_τ`
is mixed by `sphericalCapMeasure n x (R τ)`. -/
@[expose] def IsSphericalCapIntertwining {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱX ℱR : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → RoundSphere n)
    (B R : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) (x : RoundSphere n) : Prop :=
  IsAcceleratedSphericalBrownianMotion P ℱX X x ∧
    IsRadialCapDiffusion n P ℱR B R τ ∧
    IsStrongStationaryTime P X (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))))
      (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧
    (∃ K : ℝ≥0 → Ω → Measure (RoundSphere n),
      (∀ t : ℝ≥0, P.map (X t) = P.bind (K t)) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, t < τ ω →
        K t ω = sphericalCapMeasure n x (R t ω) ∧ R t ω < Real.pi) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, τ ω ≤ t →
        K t ω = uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))))) ∧
    P.map (fun ω ↦ X (τ ω) ω) = P.bind (fun ω ↦ sphericalCapMeasure n x (R (τ ω) ω))

/-- Definitional characterization of `PaperLib.ProbabilityTheory.IsSphericalCapIntertwining`. -/
@[grind =]
theorem isSphericalCapIntertwining_iff {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱX ℱR : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → RoundSphere n}
    {B R : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {x : RoundSphere n} :
    IsSphericalCapIntertwining P ℱX ℱR X B R τ x ↔
      IsAcceleratedSphericalBrownianMotion P ℱX X x ∧
        IsRadialCapDiffusion n P ℱR B R τ ∧
        IsStrongStationaryTime P X (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))))
          (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧
        (∃ K : ℝ≥0 → Ω → Measure (RoundSphere n),
          (∀ t : ℝ≥0, P.map (X t) = P.bind (K t)) ∧
          (∀ t : ℝ≥0, ∀ᵐ ω ∂P, t < τ ω →
            K t ω = sphericalCapMeasure n x (R t ω) ∧ R t ω < Real.pi) ∧
          (∀ t : ℝ≥0, ∀ᵐ ω ∂P, τ ω ≤ t →
            K t ω = uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))))) ∧
        P.map (fun ω ↦ X (τ ω) ω) = P.bind (fun ω ↦ sphericalCapMeasure n x (R (τ ω) ω)) :=
  Iff.rfl

/-- Ambient coordinate Dynkin martingale $M^v_t(\omega) = \langle v, X_t(\omega) \rangle -
\langle v, X_0(\omega) \rangle + (n + 1) \int_0^t \langle v, X_s(\omega) \rangle\,\mathrm{d}s$
associated to an accelerated spherical Brownian motion on $\mathbb{S}^{n+1}$. -/
@[expose] def sphereCoordDynkin {n : ℕ} {Ω : Type*} (X : ℝ≥0 → Ω → RoundSphere n)
    (v : EuclideanSpace ℝ (Fin (n + 2))) (t : ℝ≥0) (ω : Ω) : ℝ :=
  dynkinProcess (TauCeti.Manifold.laplaceBeltrami (𝓡 (n + 1))) X
    (fun y : RoundSphere n ↦ ⟪v, (y : EuclideanSpace ℝ (Fin (n + 2)))⟫) t ω

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphereCoordDynkin`. -/
theorem sphereCoordDynkin_def {n : ℕ} {Ω : Type*} (X : ℝ≥0 → Ω → RoundSphere n)
    (v : EuclideanSpace ℝ (Fin (n + 2))) (t : ℝ≥0) (ω : Ω) :
    sphereCoordDynkin X v t ω =
      dynkinProcess (TauCeti.Manifold.laplaceBeltrami (𝓡 (n + 1))) X
        (fun y : RoundSphere n ↦ ⟪v, (y : EuclideanSpace ℝ (Fin (n + 2)))⟫) t ω := rfl

/-- Explicit expansion of `PaperLib.ProbabilityTheory.sphereCoordDynkin`. -/
@[grind =]
theorem sphereCoordDynkin_apply {n : ℕ} {Ω : Type*} (X : ℝ≥0 → Ω → RoundSphere n)
    (v : EuclideanSpace ℝ (Fin (n + 2))) (t : ℝ≥0) (ω : Ω) :
    sphereCoordDynkin X v t ω =
      ⟪v, (X t ω : EuclideanSpace ℝ (Fin (n + 2)))⟫ -
        ⟪v, (X 0 ω : EuclideanSpace ℝ (Fin (n + 2)))⟫ -
        ∫ s in (0 : ℝ)..(t : ℝ),
          TauCeti.Manifold.laplaceBeltrami (𝓡 (n + 1))
            (fun y : RoundSphere n ↦ ⟪v, (y : EuclideanSpace ℝ (Fin (n + 2)))⟫)
            (X s.toNNReal ω) := rfl

/-- **Full-coupled spherical-cap process** (synchronous radial-Brownian coupling): for `1 ≤ n`
and an accelerated spherical Brownian motion `X` started at `x₀ = sphereNorthPole n`,
`(B^N, R₁, τ₁)` satisfies the synchronous Itô SDE driven by the radial Brownian driver `B^N` of
`X` (`dB^N_t = ⟨N(x₀, X_t), dX_t⟩ / √2`) with
`R₁(t ∧ τ₁) = -√2 B^N_{t ∧ τ₁} + ∫₀^{t ∧ τ₁} n (2 cot ρ(x₀, X_s) - cot R₁(s)) ds`. -/
@[expose] def IsFullCoupledSphericalCap {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → RoundSphere n)
    (BN R₁ : ℝ≥0 → Ω → ℝ) (τ₁ : Ω → ℝ≥0) : Prop :=
  1 ≤ n ∧
    IsAcceleratedSphericalBrownianMotion P ℱ X (sphereNorthPole n) ∧
    IsFilteredPreBrownianReal ℱ BN P ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ BN t ω)) ∧
    (∃ (𝒢₁ : Filtration ℝ≥0 mΩ) (B₁ : ℝ≥0 → Ω → ℝ),
      IsSphericalCapIntertwining P ℱ 𝒢₁ X B₁ R₁ τ₁ (sphereNorthPole n)) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → t ≤ τ₁ ω →
      X t ω ≠ sphereNorthPole n ∧ X t ω ≠ sphereSouthPole n) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ₁ ω → sphereGeodesicDist (sphereNorthPole n) (X t ω) ≤ R₁ t ω) ∧
    (∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      Martingale (fun t ω ↦ BN t ω * sphereCoordDynkin X v t ω -
        Real.sqrt 2 * ∫ s in (0 : ℝ)..(t : ℝ),
          ⟪v, sphereUnitNormal (sphereNorthPole n) (X s.toNNReal ω)⟫) ℱ P) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntervalIntegrable
        (fun s : ℝ ↦ (n : ℝ) *
          (Real.cos (sphereGeodesicDist (sphereNorthPole n) (X s.toNNReal ω)) /
            Real.sin (sphereGeodesicDist (sphereNorthPole n) (X s.toNNReal ω))))
        volume 0 ((min t (τ₁ ω) : ℝ≥0) : ℝ) ∧
      sphereGeodesicDist (sphereNorthPole n) (X (min t (τ₁ ω)) ω) =
        -Real.sqrt 2 * BN (min t (τ₁ ω)) ω +
          ∫ s in (0 : ℝ)..((min t (τ₁ ω) : ℝ≥0) : ℝ),
            (n : ℝ) * (Real.cos (sphereGeodesicDist (sphereNorthPole n) (X s.toNNReal ω)) /
              Real.sin (sphereGeodesicDist (sphereNorthPole n) (X s.toNNReal ω)))) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntervalIntegrable
        (fun s : ℝ ↦ (n : ℝ) *
          (2 * (Real.cos (sphereGeodesicDist (sphereNorthPole n) (X s.toNNReal ω)) /
            Real.sin (sphereGeodesicDist (sphereNorthPole n) (X s.toNNReal ω))) -
            Real.cos (R₁ s.toNNReal ω) / Real.sin (R₁ s.toNNReal ω)))
        volume 0 ((min t (τ₁ ω) : ℝ≥0) : ℝ) ∧
      R₁ (min t (τ₁ ω)) ω =
        -Real.sqrt 2 * BN (min t (τ₁ ω)) ω +
          ∫ s in (0 : ℝ)..((min t (τ₁ ω) : ℝ≥0) : ℝ),
            (n : ℝ) *
              (2 * (Real.cos (sphereGeodesicDist (sphereNorthPole n) (X s.toNNReal ω)) /
                Real.sin (sphereGeodesicDist (sphereNorthPole n) (X s.toNNReal ω))) -
                Real.cos (R₁ s.toNNReal ω) / Real.sin (R₁ s.toNNReal ω)))

/-- **Reflection-coupled / decoupled spherical-cap process** (boundary local-time reflection):
for `1 ≤ n`, `(W, R₂, L, τ₂)` is driven by a Brownian motion `W` independent of the entire
trajectory `X`, with Revuz–Yor zero-level local time `L` of `Z_t = R₂(t) - ρ(x₀, X_t)` supported
on `{s : R₂(s) = ρ(x₀, X_s)}`, satisfying
`R₂(t ∧ τ₂) = -√2 W_{t ∧ τ₂} + 2 L_{t ∧ τ₂} - ∫₀^{t ∧ τ₂} n cot R₂(s) ds`. -/
@[expose] def IsReflectionCoupledSphericalCap {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → RoundSphere n)
    (W R₂ L : ℝ≥0 → Ω → ℝ) (τ₂ : Ω → ℝ≥0) : Prop :=
  1 ≤ n ∧
    IsAcceleratedSphericalBrownianMotion P ℱ X (sphereNorthPole n) ∧
    IsFilteredPreBrownianReal ℱ W P ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧
    IndepFun (fun ω t ↦ W t ω) (fun ω t ↦ X t ω) P ∧
    (∃ (𝒢₂ : Filtration ℝ≥0 mΩ) (B₂ : ℝ≥0 → Ω → ℝ),
      IsSphericalCapIntertwining P ℱ 𝒢₂ X B₂ R₂ τ₂ (sphereNorthPole n)) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ₂ ω → sphereGeodesicDist (sphereNorthPole n) (X t ω) ≤ R₂ t ω) ∧
    Adapted ℱ L ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ L t ω) ∧ Monotone (fun t ↦ L t ω) ∧ L 0 ω = 0) ∧
    (∃ Lfam : Ω → ℝ → StieltjesFunction ℝ≥0,
      HasOccupationDensity P (fun t ω ↦ R₂ t ω - sphereGeodesicDist (sphereNorthPole n) (X t ω))
        (fun _ ↦ nnRealIdStieltjes) Lfam ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, L t ω = Lfam ω 0 t) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        (Lfam ω 0).measure
          {s : ℝ≥0 | s ≤ min t (τ₂ ω) ∧
            R₂ s ω ≠ sphereGeodesicDist (sphereNorthPole n) (X s ω)} = 0)) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntervalIntegrable
        (fun s : ℝ ↦ (n : ℝ) * (Real.cos (R₂ s.toNNReal ω) / Real.sin (R₂ s.toNNReal ω)))
        volume 0 ((min t (τ₂ ω) : ℝ≥0) : ℝ) ∧
      R₂ (min t (τ₂ ω)) ω =
        -Real.sqrt 2 * W (min t (τ₂ ω)) ω + 2 * L (min t (τ₂ ω)) ω -
          ∫ s in (0 : ℝ)..((min t (τ₂ ω) : ℝ≥0) : ℝ),
            (n : ℝ) * (Real.cos (R₂ s.toNNReal ω) / Real.sin (R₂ s.toNNReal ω)))

/-- **Antipodal spherical-cap diffusion coupling** (Arnaudon–Coulibaly-Pasquier–Miclo, Section 3.2):
for `1 ≤ n`, a spherical diffusion `Y` on `S^{n+1}` adapted to `ℱY`, started at `x₀` and absorbed
at `-x₀` at `τ₃ = inf {t : Y_t = -x₀}`, whose polar distance `R₃(t) = ρ(x₀, Y_t)` intertwines the
`ℱX`-Brownian motion `X` and which solves the stopped `ℱY`-martingale problem with generator
`Δ_{S^{n+1}} f(y) - (b_n(ρ(x₀, y)) - n cot ρ(x₀, y)) ⟨N(x₀, y), ∇f(y)⟩` on `C²` functions constant
near `±x₀`. -/
@[expose] def IsAntipodalSphericalCapDiffusion {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱX ℱY : Filtration ℝ≥0 mΩ) (X Y : ℝ≥0 → Ω → RoundSphere n)
    (R₃ : ℝ≥0 → Ω → ℝ) (τ₃ : Ω → ℝ≥0) : Prop :=
  1 ≤ n ∧
    IsAcceleratedSphericalBrownianMotion P ℱX X (sphereNorthPole n) ∧
    Adapted ℱY Y ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) ∧
    (∀ᵐ ω ∂P, Y 0 ω = sphereNorthPole n) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, R₃ t ω = sphereGeodesicDist (sphereNorthPole n) (Y t ω)) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ₃ ω ≤ t → Y t ω = sphereSouthPole n) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ₃ ω → sphereGeodesicDist (sphereNorthPole n) (X t ω) ≤ R₃ t ω) ∧
    (∃ B₃ : ℝ≥0 → Ω → ℝ,
      IsSphericalCapIntertwining P ℱX ℱY X B₃ R₃ τ₃ (sphereNorthPole n)) ∧
    ∀ f : RoundSphere n → ℝ, ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) 2 f →
      (∃ c₀ c₁ : ℝ, f =ᶠ[𝓝 (sphereNorthPole n)] (fun _ ↦ c₀) ∧
        f =ᶠ[𝓝 (sphereSouthPole n)] (fun _ ↦ c₁)) →
      let Lf : RoundSphere n → ℝ := fun y ↦
        TauCeti.Manifold.laplaceBeltrami (𝓡 (n + 1)) f y -
          (sphericalCapDrift n (sphereGeodesicDist (sphereNorthPole n) y) -
            (n : ℝ) * (Real.cos (sphereGeodesicDist (sphereNorthPole n) y) /
              Real.sin (sphereGeodesicDist (sphereNorthPole n) y))) *
          ⟪sphereUnitNormal (sphereNorthPole n) y,
            mvfderiv (𝓡 (n + 1)) ((↑) : RoundSphere n → EuclideanSpace ℝ (Fin (n + 2))) y
              (TauCeti.Manifold.mgradient (𝓡 (n + 1)) f y)⟫
      Martingale (fun t ω ↦ f (Y (min t (τ₃ ω)) ω) - f (sphereNorthPole n) -
        ∫ s in (0 : ℝ)..((min t (τ₃ ω) : ℝ≥0) : ℝ), Lf (Y s.toNNReal ω)) ℱY P

/-! ### 2. Projection Lemmas -/

namespace IsAcceleratedSphericalBrownianMotion

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → RoundSphere n} {x : RoundSphere n}

protected lemma isProbabilityMeasure (hX : IsAcceleratedSphericalBrownianMotion P ℱ X x) :
    IsProbabilityMeasure P := hX.1

protected lemma adapted (hX : IsAcceleratedSphericalBrownianMotion P ℱ X x) :
    Adapted ℱ X := hX.2.1

protected lemma ae_continuous (hX : IsAcceleratedSphericalBrownianMotion P ℱ X x) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := hX.2.2.1

protected lemma ae_apply_zero (hX : IsAcceleratedSphericalBrownianMotion P ℱ X x) :
    ∀ᵐ ω ∂P, X 0 ω = x := hX.2.2.2.1

protected lemma martingaleProblem (hX : IsAcceleratedSphericalBrownianMotion P ℱ X x) :
    IsMartingaleProblemSolution (TauCeti.Manifold.laplaceBeltrami (𝓡 (n + 1)))
      (sphereC2Domain n) ℱ X P := hX.2.2.2.2

protected lemma measurable (hX : IsAcceleratedSphericalBrownianMotion P ℱ X x) (t : ℝ≥0) :
    Measurable (X t) := (hX.adapted t).mono (ℱ.le t) le_rfl

end IsAcceleratedSphericalBrownianMotion

namespace IsRadialCapDiffusion

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B R : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0}

protected lemma isEntranceAbsorptionDiffusion (hR : IsRadialCapDiffusion n P ℱ B R τ) :
    IsEntranceAbsorptionDiffusion P ℱ B 0 Real.pi (sphericalCapDrift n) R τ := hR.1

protected lemma ae_mem_Ioo (hR : IsRadialCapDiffusion n P ℱ B R τ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → t < τ ω → R t ω ∈ Set.Ioo (0 : ℝ) Real.pi := hR.2.1

protected lemma ae_eq_pi_of_ge (hR : IsRadialCapDiffusion n P ℱ B R τ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω ≤ t → R t ω = Real.pi := hR.2.2

protected lemma isProbabilityMeasure (hR : IsRadialCapDiffusion n P ℱ B R τ) :
    IsProbabilityMeasure P := hR.1.isProbabilityMeasure

protected lemma measurable (hR : IsRadialCapDiffusion n P ℱ B R τ) (t : ℝ≥0) :
    Measurable (R t) := (hR.1.adapted t).mono (ℱ.le t) le_rfl

protected lemma measurable_hittingTime (hR : IsRadialCapDiffusion n P ℱ B R τ) :
    Measurable τ := hR.1.measurable_hittingTime

/-- Almost surely $\tau = \inf \{t \ge 0 \mid R_t = \pi\}$. -/
theorem ae_hittingTime_eq_sInf (hR : IsRadialCapDiffusion n P ℱ B R τ) :
    ∀ᵐ ω ∂P, τ ω = sInf {t : ℝ≥0 | R t ω = Real.pi} := by
  filter_upwards [hR.1.ae_apply_zero, hR.1.ae_apply_hittingTime, hR.ae_mem_Ioo] with
    ω h0 hpi hioo
  refine le_antisymm ?_ (csInf_le (OrderBot.bddBelow _) hpi)
  refine le_csInf ⟨τ ω, hpi⟩ fun t ht ↦ ?_
  by_contra hlt
  push Not at hlt
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht_pos
  · exact Real.pi_pos.ne (h0.symm.trans ht)
  · exact (hioo t ht_pos hlt).2.ne ht

end IsRadialCapDiffusion

namespace IsSphericalCapIntertwining

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {ℱX ℱR : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → RoundSphere n}
  {B R : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {x : RoundSphere n}

protected lemma bm (hI : IsSphericalCapIntertwining P ℱX ℱR X B R τ x) :
    IsAcceleratedSphericalBrownianMotion P ℱX X x := hI.1

protected lemma radial (hI : IsSphericalCapIntertwining P ℱX ℱR X B R τ x) :
    IsRadialCapDiffusion n P ℱR B R τ := hI.2.1

protected lemma isStrongStationaryTime (hI : IsSphericalCapIntertwining P ℱX ℱR X B R τ x) :
    IsStrongStationaryTime P X (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))))
      (fun ω ↦ (τ ω : WithTop ℝ≥0)) := hI.2.2.1

protected lemma map_at_hittingTime (hI : IsSphericalCapIntertwining P ℱX ℱR X B R τ x) :
    P.map (fun ω ↦ X (τ ω) ω) = P.bind (fun ω ↦ sphericalCapMeasure n x (R (τ ω) ω)) :=
  hI.2.2.2.2

/-- Almost surely $\tau = \inf \{t \ge 0 \mid R_t = \pi\}$. -/
theorem ae_hittingTime_eq_sInf (hI : IsSphericalCapIntertwining P ℱX ℱR X B R τ x) :
    ∀ᵐ ω ∂P, τ ω = sInf {t : ℝ≥0 | R t ω = Real.pi} :=
  hI.radial.ae_hittingTime_eq_sInf

end IsSphericalCapIntertwining

namespace IsFullCoupledSphericalCap

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → RoundSphere n}
  {BN R₁ : ℝ≥0 → Ω → ℝ} {τ₁ : Ω → ℝ≥0}

protected lemma one_le (h : IsFullCoupledSphericalCap P ℱ X BN R₁ τ₁) : 1 ≤ n := h.1

protected lemma bm (h : IsFullCoupledSphericalCap P ℱ X BN R₁ τ₁) :
    IsAcceleratedSphericalBrownianMotion P ℱ X (sphereNorthPole n) := h.2.1

protected lemma preBrownian (h : IsFullCoupledSphericalCap P ℱ X BN R₁ τ₁) :
    IsFilteredPreBrownianReal ℱ BN P := h.2.2.1

protected lemma ae_continuous_driver (h : IsFullCoupledSphericalCap P ℱ X BN R₁ τ₁) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ BN t ω) := h.2.2.2.1

protected lemma exists_intertwining (h : IsFullCoupledSphericalCap P ℱ X BN R₁ τ₁) :
    ∃ (𝒢₁ : Filtration ℝ≥0 mΩ) (B₁ : ℝ≥0 → Ω → ℝ),
      IsSphericalCapIntertwining P ℱ 𝒢₁ X B₁ R₁ τ₁ (sphereNorthPole n) := h.2.2.2.2.1

protected lemma ae_avoid_poles (h : IsFullCoupledSphericalCap P ℱ X BN R₁ τ₁) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → t ≤ τ₁ ω →
      X t ω ≠ sphereNorthPole n ∧ X t ω ≠ sphereSouthPole n := h.2.2.2.2.2.1

protected lemma ae_geodesicDist_le (h : IsFullCoupledSphericalCap P ℱ X BN R₁ τ₁) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ₁ ω →
      sphereGeodesicDist (sphereNorthPole n) (X t ω) ≤ R₁ t ω := h.2.2.2.2.2.2.1

protected lemma covariation_martingale (h : IsFullCoupledSphericalCap P ℱ X BN R₁ τ₁)
    (v : EuclideanSpace ℝ (Fin (n + 2))) :
    Martingale (fun t ω ↦ BN t ω * sphereCoordDynkin X v t ω -
      Real.sqrt 2 * ∫ s in (0 : ℝ)..(t : ℝ),
        ⟪v, sphereUnitNormal (sphereNorthPole n) (X s.toNNReal ω)⟫) ℱ P := h.2.2.2.2.2.2.2.1 v

protected lemma ae_radial_sde (h : IsFullCoupledSphericalCap P ℱ X BN R₁ τ₁) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntervalIntegrable
        (fun s : ℝ ↦ (n : ℝ) *
          (Real.cos (sphereGeodesicDist (sphereNorthPole n) (X s.toNNReal ω)) /
            Real.sin (sphereGeodesicDist (sphereNorthPole n) (X s.toNNReal ω))))
        volume 0 ((min t (τ₁ ω) : ℝ≥0) : ℝ) ∧
      sphereGeodesicDist (sphereNorthPole n) (X (min t (τ₁ ω)) ω) =
        -Real.sqrt 2 * BN (min t (τ₁ ω)) ω +
          ∫ s in (0 : ℝ)..((min t (τ₁ ω) : ℝ≥0) : ℝ),
            (n : ℝ) * (Real.cos (sphereGeodesicDist (sphereNorthPole n) (X s.toNNReal ω)) /
              Real.sin (sphereGeodesicDist (sphereNorthPole n) (X s.toNNReal ω))) :=
  h.2.2.2.2.2.2.2.2.1

protected lemma ae_radius_sde (h : IsFullCoupledSphericalCap P ℱ X BN R₁ τ₁) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntervalIntegrable
        (fun s : ℝ ↦ (n : ℝ) *
          (2 * (Real.cos (sphereGeodesicDist (sphereNorthPole n) (X s.toNNReal ω)) /
            Real.sin (sphereGeodesicDist (sphereNorthPole n) (X s.toNNReal ω))) -
            Real.cos (R₁ s.toNNReal ω) / Real.sin (R₁ s.toNNReal ω)))
        volume 0 ((min t (τ₁ ω) : ℝ≥0) : ℝ) ∧
      R₁ (min t (τ₁ ω)) ω =
        -Real.sqrt 2 * BN (min t (τ₁ ω)) ω +
          ∫ s in (0 : ℝ)..((min t (τ₁ ω) : ℝ≥0) : ℝ),
            (n : ℝ) *
              (2 * (Real.cos (sphereGeodesicDist (sphereNorthPole n) (X s.toNNReal ω)) /
                Real.sin (sphereGeodesicDist (sphereNorthPole n) (X s.toNNReal ω))) -
                Real.cos (R₁ s.toNNReal ω) / Real.sin (R₁ s.toNNReal ω)) :=
  h.2.2.2.2.2.2.2.2.2

end IsFullCoupledSphericalCap

namespace IsReflectionCoupledSphericalCap

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → RoundSphere n}
  {W R₂ L : ℝ≥0 → Ω → ℝ} {τ₂ : Ω → ℝ≥0}

protected lemma one_le (h : IsReflectionCoupledSphericalCap P ℱ X W R₂ L τ₂) : 1 ≤ n := h.1

protected lemma bm (h : IsReflectionCoupledSphericalCap P ℱ X W R₂ L τ₂) :
    IsAcceleratedSphericalBrownianMotion P ℱ X (sphereNorthPole n) := h.2.1

protected lemma preBrownian (h : IsReflectionCoupledSphericalCap P ℱ X W R₂ L τ₂) :
    IsFilteredPreBrownianReal ℱ W P := h.2.2.1

protected lemma ae_continuous_driver (h : IsReflectionCoupledSphericalCap P ℱ X W R₂ L τ₂) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := h.2.2.2.1

protected lemma indep_bm (h : IsReflectionCoupledSphericalCap P ℱ X W R₂ L τ₂) :
    IndepFun (fun ω t ↦ W t ω) (fun ω t ↦ X t ω) P := h.2.2.2.2.1

protected lemma exists_intertwining (h : IsReflectionCoupledSphericalCap P ℱ X W R₂ L τ₂) :
    ∃ (𝒢₂ : Filtration ℝ≥0 mΩ) (B₂ : ℝ≥0 → Ω → ℝ),
      IsSphericalCapIntertwining P ℱ 𝒢₂ X B₂ R₂ τ₂ (sphereNorthPole n) := h.2.2.2.2.2.1

protected lemma ae_geodesicDist_le (h : IsReflectionCoupledSphericalCap P ℱ X W R₂ L τ₂) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ₂ ω →
      sphereGeodesicDist (sphereNorthPole n) (X t ω) ≤ R₂ t ω := h.2.2.2.2.2.2.1

protected lemma adapted_localTime (h : IsReflectionCoupledSphericalCap P ℱ X W R₂ L τ₂) :
    Adapted ℱ L := h.2.2.2.2.2.2.2.1

protected lemma ae_localTime_regular (h : IsReflectionCoupledSphericalCap P ℱ X W R₂ L τ₂) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ L t ω) ∧ Monotone (fun t ↦ L t ω) ∧ L 0 ω = 0 :=
  h.2.2.2.2.2.2.2.2.1

protected lemma exists_occupationDensity (h : IsReflectionCoupledSphericalCap P ℱ X W R₂ L τ₂) :
    ∃ Lfam : Ω → ℝ → StieltjesFunction ℝ≥0,
      HasOccupationDensity P (fun t ω ↦ R₂ t ω - sphereGeodesicDist (sphereNorthPole n) (X t ω))
        (fun _ ↦ nnRealIdStieltjes) Lfam ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, L t ω = Lfam ω 0 t) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        (Lfam ω 0).measure
          {s : ℝ≥0 | s ≤ min t (τ₂ ω) ∧
            R₂ s ω ≠ sphereGeodesicDist (sphereNorthPole n) (X s ω)} = 0) :=
  h.2.2.2.2.2.2.2.2.2.1

protected lemma ae_radius_sde (h : IsReflectionCoupledSphericalCap P ℱ X W R₂ L τ₂) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntervalIntegrable
        (fun s : ℝ ↦ (n : ℝ) * (Real.cos (R₂ s.toNNReal ω) / Real.sin (R₂ s.toNNReal ω)))
        volume 0 ((min t (τ₂ ω) : ℝ≥0) : ℝ) ∧
      R₂ (min t (τ₂ ω)) ω =
        -Real.sqrt 2 * W (min t (τ₂ ω)) ω + 2 * L (min t (τ₂ ω)) ω -
          ∫ s in (0 : ℝ)..((min t (τ₂ ω) : ℝ≥0) : ℝ),
            (n : ℝ) * (Real.cos (R₂ s.toNNReal ω) / Real.sin (R₂ s.toNNReal ω)) :=
  h.2.2.2.2.2.2.2.2.2.2

end IsReflectionCoupledSphericalCap

namespace IsAntipodalSphericalCapDiffusion

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {ℱX ℱY : Filtration ℝ≥0 mΩ} {X Y : ℝ≥0 → Ω → RoundSphere n}
  {R₃ : ℝ≥0 → Ω → ℝ} {τ₃ : Ω → ℝ≥0}

protected lemma one_le (h : IsAntipodalSphericalCapDiffusion P ℱX ℱY X Y R₃ τ₃) : 1 ≤ n := h.1

protected lemma bm (h : IsAntipodalSphericalCapDiffusion P ℱX ℱY X Y R₃ τ₃) :
    IsAcceleratedSphericalBrownianMotion P ℱX X (sphereNorthPole n) := h.2.1

protected lemma adapted (h : IsAntipodalSphericalCapDiffusion P ℱX ℱY X Y R₃ τ₃) :
    Adapted ℱY Y := h.2.2.1

protected lemma ae_continuous (h : IsAntipodalSphericalCapDiffusion P ℱX ℱY X Y R₃ τ₃) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) := h.2.2.2.1

protected lemma ae_apply_zero (h : IsAntipodalSphericalCapDiffusion P ℱX ℱY X Y R₃ τ₃) :
    ∀ᵐ ω ∂P, Y 0 ω = sphereNorthPole n := h.2.2.2.2.1

protected lemma ae_radius_eq (h : IsAntipodalSphericalCapDiffusion P ℱX ℱY X Y R₃ τ₃) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R₃ t ω = sphereGeodesicDist (sphereNorthPole n) (Y t ω) := h.2.2.2.2.2.1

protected lemma ae_absorbed_southPole (h : IsAntipodalSphericalCapDiffusion P ℱX ℱY X Y R₃ τ₃) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ₃ ω ≤ t → Y t ω = sphereSouthPole n := h.2.2.2.2.2.2.1

protected lemma ae_geodesicDist_le (h : IsAntipodalSphericalCapDiffusion P ℱX ℱY X Y R₃ τ₃) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ₃ ω →
      sphereGeodesicDist (sphereNorthPole n) (X t ω) ≤ R₃ t ω := h.2.2.2.2.2.2.2.1

protected lemma exists_intertwining (h : IsAntipodalSphericalCapDiffusion P ℱX ℱY X Y R₃ τ₃) :
    ∃ B₃ : ℝ≥0 → Ω → ℝ,
      IsSphericalCapIntertwining P ℱX ℱY X B₃ R₃ τ₃ (sphereNorthPole n) := h.2.2.2.2.2.2.2.2.1

protected lemma martingale_stopped (h : IsAntipodalSphericalCapDiffusion P ℱX ℱY X Y R₃ τ₃)
    {f : RoundSphere n → ℝ} (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ) 2 f)
    (hconst : ∃ c₀ c₁ : ℝ, f =ᶠ[𝓝 (sphereNorthPole n)] (fun _ ↦ c₀) ∧
      f =ᶠ[𝓝 (sphereSouthPole n)] (fun _ ↦ c₁)) :
    let Lf : RoundSphere n → ℝ := fun y ↦
      TauCeti.Manifold.laplaceBeltrami (𝓡 (n + 1)) f y -
        (sphericalCapDrift n (sphereGeodesicDist (sphereNorthPole n) y) -
          (n : ℝ) * (Real.cos (sphereGeodesicDist (sphereNorthPole n) y) /
            Real.sin (sphereGeodesicDist (sphereNorthPole n) y))) *
        ⟪sphereUnitNormal (sphereNorthPole n) y,
          mvfderiv (𝓡 (n + 1)) ((↑) : RoundSphere n → EuclideanSpace ℝ (Fin (n + 2))) y
            (TauCeti.Manifold.mgradient (𝓡 (n + 1)) f y)⟫
    Martingale (fun t ω ↦ f (Y (min t (τ₃ ω)) ω) - f (sphereNorthPole n) -
      ∫ s in (0 : ℝ)..((min t (τ₃ ω) : ℝ≥0) : ℝ), Lf (Y s.toNNReal ω)) ℱY P :=
  h.2.2.2.2.2.2.2.2.2 f hf hconst

end IsAntipodalSphericalCapDiffusion

/-! ### 3. Uniqueness of Time Marginals (`P.map (X t) = sphericalHeatMeasure (n + 1) t x`) -/

private lemma tendsto_dyadicFloor (u : ℝ≥0) :
    Tendsto (fun k : ℕ ↦ ((⌊((k : ℝ) + 1) * (u : ℝ)⌋₊ : ℝ≥0) / ((k : ℝ≥0) + 1))) atTop (𝓝 u) := by
  have hlo : Tendsto (fun k : ℕ ↦ (u : ℝ) - 1 / ((k : ℝ) + 1)) atTop (𝓝 (u : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (u : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine NNReal.tendsto_coe.mp (tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun k ↦ ?_) (fun k ↦ ?_))
  · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
    rw [sub_div' hk.ne', div_le_div_iff_of_pos_right hk]
    linarith [Nat.lt_floor_add_one (((k : ℝ) + 1) * (u : ℝ))]
  · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
    rw [div_le_iff₀ hk]
    linarith [Nat.floor_le (a := ((k : ℝ) + 1) * (u : ℝ)) (by positivity)]

private lemma measurable_comp_hittingTime {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {X : ℝ≥0 → Ω → E} {τ : Ω → ℝ≥0}
    (hX_meas : ∀ t, Measurable (X t)) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hτ : Measurable τ) :
    AEMeasurable (fun ω ↦ X (τ ω) ω) P := by
  let q : ℕ → ℕ → ℝ≥0 := fun k m ↦ (m : ℝ≥0) / ((k : ℝ≥0) + 1)
  have happrox : ∀ k, Measurable (fun ω ↦ X (q k ⌊((k : ℝ) + 1) * (τ ω : ℝ)⌋₊) ω) := fun k s hs ↦ by
    rw [show (fun ω ↦ X (q k ⌊((k : ℝ) + 1) * (τ ω : ℝ)⌋₊) ω) ⁻¹' s =
        ⋃ m : ℕ, {ω | ⌊((k : ℝ) + 1) * (τ ω : ℝ)⌋₊ = m} ∩ (X (q k m)) ⁻¹' s by ext; simp]
    exact MeasurableSet.iUnion fun m ↦ ((Nat.floor_mono.measurable.comp (measurable_const.mul
      (NNReal.continuous_coe.measurable.comp hτ))) (measurableSet_singleton m)).inter (hX_meas _ hs)
  refine aemeasurable_of_tendsto_metrizable_ae atTop (fun k ↦ (happrox k).aemeasurable) ?_
  filter_upwards [hX_cont] with ω hω
  exact hω.continuousAt.tendsto.comp (tendsto_dyadicFloor (τ ω))

/-- At the stopping time `τ` of a spherical-cap intertwining, `X_τ` is uniformly distributed on
`RoundSphere n`. -/
theorem IsSphericalCapIntertwining.hasLaw_at_hittingTime {n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱX ℱR : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → RoundSphere n} {B R : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {x : RoundSphere n}
    (hI : IsSphericalCapIntertwining P ℱX ℱR X B R τ x) :
    HasLaw (fun ω ↦ X (τ ω) ω) (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))) P := by
  have : IsProbabilityMeasure P := hI.bm.isProbabilityMeasure
  refine ⟨measurable_comp_hittingTime hI.bm.measurable hI.bm.ae_continuous
    hI.radial.measurable_hittingTime, ?_⟩
  rw [hI.map_at_hittingTime,
    Measure.bind_congr_right (hI.radial.1.ae_apply_hittingTime.mono fun ω hω ↦ by
      rw [hω, sphericalCapMeasure_pi]),
    Measure.bind_const, measure_univ, one_smul]

private lemma exists_harmonic_sum_near_roundSphere (n : ℕ)
    (φ : C(RoundSphere n, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (Y : ∀ k, MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 2)) k),
      ‖φ - ∑ k ∈ Finset.range N, (Y k).1‖ < δ := by
  have hmem : φ ∈ closure ((⨆ k : ℕ,
      MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 2)) k : Submodule ℝ _) :
        Set C(RoundSphere n, ℝ)) :=
    (congrArg (fun M : Submodule ℝ C(RoundSphere n, ℝ) ↦ φ ∈ (M : Set C(RoundSphere n, ℝ)))
      (MvPolynomial.topologicalClosure_iSup_sphericalHarmonicSubmodule
        (σ := Fin (n + 2)))).mpr Submodule.mem_top
  rw [MvPolynomial.iSup_sphericalHarmonicSubmodule_eq_range_sphereEval,
    Subalgebra.coe_toSubmodule, Metric.mem_closure_iff] at hmem
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hmem δ hδ
  change dist φ (MvPolynomial.sphereEval p) < δ at hp
  have hp_mem : MvPolynomial.sphereEval p ∈
      ⨆ (k : ℕ) (_ : k ≤ p.totalDegree),
        MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 2)) k :=
    MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule le_rfl
  suffices hdecomp : ∀ (D : ℕ) (h : C(RoundSphere n, ℝ)),
      h ∈ ⨆ (k : ℕ) (_ : k ≤ D), MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 2)) k →
      ∃ Y : ∀ k, MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 2)) k,
        h = ∑ k ∈ Finset.range (D + 1), (Y k).1 by
    obtain ⟨Y, hY⟩ := hdecomp p.totalDegree (MvPolynomial.sphereEval p) hp_mem
    refine ⟨p.totalDegree + 1, Y, ?_⟩
    simpa only [dist_eq_norm, hY] using hp
  intro D
  induction D with
  | zero =>
    intro h hh
    have hh0 : h ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 2)) 0 := by simpa using hh
    exact ⟨fun k ↦ if hk : k = 0 then hk ▸ ⟨h, hh0⟩ else 0, by simp⟩
  | succ D ih =>
    intro h hh
    have hsup : (⨆ (k : ℕ) (_ : k ≤ D + 1),
          MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 2)) k) =
        (⨆ (k : ℕ) (_ : k ≤ D), MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 2)) k) ⊔
          MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 2)) (D + 1) := by
      refine le_antisymm (iSup₂_le fun k hk ↦ ?_) (sup_le (iSup₂_le fun k hk ↦
          le_iSup₂_of_le k (by omega) le_rfl) (le_iSup₂_of_le (D + 1) le_rfl le_rfl))
      rcases Nat.le_succ_iff.mp hk with hkD | rfl
      · exact le_sup_of_le_left (le_iSup₂_of_le k hkD le_rfl)
      · exact le_sup_right
    rw [hsup, Submodule.mem_sup] at hh
    rcases hh with ⟨h₁, hh₁, h₂, hh₂, rfl⟩
    obtain ⟨Y₁, hY₁⟩ := ih h₁ hh₁
    refine ⟨fun k ↦ if hk : k = D + 1 then hk ▸ ⟨h₂, hh₂⟩ else Y₁ k, ?_⟩
    rw [Finset.sum_range_succ, hY₁]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ne : k ≠ D + 1 := (Finset.mem_range.mp hk).ne
      simp [hk_ne]
    · simp

private lemma continuous_integral_comp_bm {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → RoundSphere n} {x : RoundSphere n}
    (hX : IsAcceleratedSphericalBrownianMotion P ℱ X x) (f : C(RoundSphere n, ℝ)) :
    Continuous (fun t : ℝ ↦ ∫ ω, f (X t.toNNReal ω) ∂P) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine continuous_of_dominated (bound := fun _ ↦ ‖f‖)
    (fun t ↦ (f.continuous.measurable.comp (hX.measurable t.toNNReal)).aestronglyMeasurable)
    (fun t ↦ ae_of_all _ fun ω ↦ f.norm_coe_le_norm (X t.toNNReal ω))
    (integrable_const _) ?_
  filter_upwards [hX.ae_continuous] with ω hω
  exact f.continuous.comp (hω.comp continuous_real_toNNReal)

/-- For any spherical harmonic `Y` of degree `k` on `RoundSphere n` and any accelerated spherical
Brownian motion `X` started at `x`, `E[Y(X_t)] = exp(-λ_{n+1, k} t) Y(x)`. -/
theorem IsAcceleratedSphericalBrownianMotion.integral_harmonic_eq {n k : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → RoundSphere n} {x : RoundSphere n}
    (hX : IsAcceleratedSphericalBrownianMotion P ℱ X x)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 2)) k) (t : ℝ≥0) :
    ∫ ω, Y.1 (X t ω) ∂P = Real.exp (-sphericalEigenvalue (n + 1) k * (t : ℝ)) * Y.1 x := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let u : ℝ → ℝ := fun s ↦ ∫ ω, Y.1 (X s.toNNReal ω) ∂P
  let lam : ℝ := sphericalEigenvalue (n + 1) k
  have hY_c2 : (Y.1 : RoundSphere n → ℝ) ∈ sphereC2Domain n :=
    (MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule Y.2).of_le (by simp)
  have hY_eig : ∀ y : RoundSphere n,
      TauCeti.Manifold.laplaceBeltrami (𝓡 (n + 1)) Y.1 y = -lam * Y.1 y := fun y ↦ by
    have h := MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule Y.2 y
    rw [h]; dsimp only [lam]; rw [sphericalEigenvalue_def]
  have hY_int : ∀ s : ℝ≥0, Integrable (fun ω ↦ Y.1 (X s ω)) P := fun s ↦
    Integrable.of_bound
      (Y.1.continuous.measurable.comp (hX.measurable s)).aestronglyMeasurable ‖Y.1‖
      (ae_of_all _ fun ω ↦ Y.1.norm_coe_le_norm (X s ω))
  have hu0 : u 0 = Y.1 x := by
    dsimp only [u]; rw [Real.toNNReal_zero]
    rw [integral_congr_ae (hX.ae_apply_zero.mono fun ω hω ↦ by rw [hω]), integral_const,
      probReal_univ, one_smul]
  have hu_cont : Continuous u := continuous_integral_comp_bm hX Y.1
  have hu_int_eq : ∀ s : ℝ, 0 ≤ s → u s - Y.1 x = -lam * ∫ r in (0 : ℝ)..s, u r := by
    intro s hs
    have hdyn := hX.martingaleProblem.integral_comp_sub_eq hY_c2
      (hY_int s.toNNReal) (hY_int 0)
    have h0_eq : ∫ ω, Y.1 (X 0 ω) ∂P = Y.1 x := by
      rw [integral_congr_ae (hX.ae_apply_zero.mono fun ω hω ↦ by rw [hω]), integral_const,
        probReal_univ, one_smul]
    rw [h0_eq, Real.coe_toNNReal s hs] at hdyn
    have hswap : ∫ ω, (∫ r in (0 : ℝ)..s,
          TauCeti.Manifold.laplaceBeltrami (𝓡 (n + 1)) Y.1 (X r.toNNReal ω)) ∂P =
        -lam * ∫ r in (0 : ℝ)..s, u r := by
      simp_rw [hY_eig, intervalIntegral.integral_const_mul, integral_const_mul]
      congr 1
      have hmeas_prod : AEStronglyMeasurable
          (Function.uncurry fun (ω : Ω) (r : ℝ) ↦ Y.1 (X r.toNNReal ω))
          (P.prod (volume.restrict (Set.Ioc 0 s))) := by
        let q : ℕ → ℕ → ℝ≥0 := fun j m ↦ (m : ℝ≥0) / ((j : ℝ≥0) + 1)
        have hstep : ∀ j, Measurable (fun p : Ω × ℝ ↦
            Y.1 (X (q j ⌊((j : ℝ) + 1) * (p.2.toNNReal : ℝ)⌋₊) p.1)) := fun j ↦ by
          refine Y.1.continuous.measurable.comp fun A hA ↦ ?_
          rw [show (fun p : Ω × ℝ ↦ X (q j ⌊((j : ℝ) + 1) * (p.2.toNNReal : ℝ)⌋₊) p.1) ⁻¹' A =
              ⋃ m : ℕ, (X (q j m) ⁻¹' A) ×ˢ {r : ℝ | ⌊((j : ℝ) + 1) * (r.toNNReal : ℝ)⌋₊ = m} by
            ext ⟨ω, r⟩; simp [and_comm]]
          exact MeasurableSet.iUnion fun m ↦ (hX.measurable _ hA).prod
            ((Nat.floor_mono.measurable.comp (measurable_const.mul
              (NNReal.continuous_coe.measurable.comp continuous_real_toNNReal.measurable)))
              (measurableSet_singleton m))
        refine aemeasurable_of_tendsto_metrizable_ae atTop (fun j ↦ (hstep j).aemeasurable) ?_
          |>.aestronglyMeasurable
        have hae_prod : ∀ᵐ p : Ω × ℝ ∂(P.prod (volume.restrict (Set.Ioc 0 s))),
            Continuous (fun t ↦ X t p.1) :=
          Measure.quasiMeasurePreserving_fst.ae hX.ae_continuous
        filter_upwards [hae_prod] with ⟨ω, r⟩ hω
        exact Y.1.continuous.continuousAt.tendsto.comp
          (hω.continuousAt.tendsto.comp (tendsto_dyadicFloor r.toNNReal))
      have hint_prod : Integrable
          (Function.uncurry fun (ω : Ω) (r : ℝ) ↦ Y.1 (X r.toNNReal ω))
          (P.prod (volume.restrict (Set.Ioc 0 s))) :=
        Integrable.of_bound hmeas_prod ‖Y.1‖ (ae_of_all _ fun ⟨ω, r⟩ ↦ Y.1.norm_coe_le_norm _)
      simp_rw [intervalIntegral.integral_of_le hs]
      exact MeasureTheory.integral_integral_swap hint_prod
    exact hdyn.trans hswap
  have hu_deriv : ∀ s : ℝ, 0 < s → HasDerivAt u (-lam * u s) s := fun s hs ↦ by
    have hftc : HasDerivAt (fun r : ℝ ↦ Y.1 x + (-lam) * ∫ v in (0 : ℝ)..r, u v)
        (-lam * u s) s := by
      have h1 := intervalIntegral.integral_hasDerivAt_right (hu_cont.intervalIntegrable 0 s)
        (hu_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hu_cont.continuousAt
      simpa using (h1.const_mul (-lam)).const_add (Y.1 x)
    refine hftc.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with r hr
    linarith [hu_int_eq r hr.le]
  let w : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * u s
  have hw_cont : ContinuousOn w (Set.Icc 0 (t : ℝ)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hu_cont).continuousOn
  have hw_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) (t : ℝ), HasDerivAt w 0 s := fun s hs ↦ by
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (lam * r)) (Real.exp (lam * s) * lam) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul lam).exp
    exact (he.mul (hu_deriv s hs.1)).congr_deriv (by ring)
  have hw_eq : Real.exp (lam * (t : ℝ)) * u (t : ℝ) = Real.exp (lam * 0) * u 0 := by
    change w (t : ℝ) = w 0
    rcases eq_or_lt_of_le t.coe_nonneg with ht0 | ht_pos
    · rw [← ht0]
    · obtain ⟨c, -, hslope⟩ := exists_hasDerivAt_eq_slope w (fun _ ↦ 0) ht_pos hw_cont
        (fun s hs ↦ hw_deriv s hs)
      have hsub : w (t : ℝ) - w 0 = 0 := by
        have h := (eq_div_iff (sub_ne_zero.mpr ht_pos.ne')).mp hslope
        simpa using h.symm
      linarith
  rw [mul_zero, Real.exp_zero, one_mul, hu0] at hw_eq
  have hret : u (t : ℝ) = Real.exp (-lam * (t : ℝ)) * Y.1 x := by
    have h1 := congrArg (fun z ↦ Real.exp (-lam * (t : ℝ)) * z) hw_eq
    rw [← mul_assoc, ← Real.exp_add, show -lam * (t : ℝ) + lam * (t : ℝ) = 0 by ring,
      Real.exp_zero, one_mul] at h1
    exact h1
  simpa only [u, Real.toNNReal_coe] using hret

/-- **Uniqueness of time marginals**: every accelerated spherical Brownian motion `X` on
`RoundSphere n` started at `x` has time-`t` marginal equal to
`sphericalHeatMeasure (n + 1) t x` for all `t > 0`. -/
theorem IsAcceleratedSphericalBrownianMotion.map_eq_sphericalHeatMeasure {n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → RoundSphere n} {x : RoundSphere n}
    (hX : IsAcceleratedSphericalBrownianMotion P ℱ X x) {t : ℝ≥0} (ht : 0 < t) :
    P.map (X t) = sphericalHeatMeasure (n + 1) (t : ℝ) x := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map (X t)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable t).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (sphericalHeatMeasure (n + 1) (t : ℝ) x) :=
    isProbabilityMeasure_sphericalHeatMeasure (n + 1) (NNReal.coe_pos.mpr ht) x
  have hint_eq : ∀ φ : C(RoundSphere n, ℝ),
      ∫ y, φ y ∂P.map (X t) = ∫ y, φ y ∂sphericalHeatMeasure (n + 1) (t : ℝ) x := by
    intro φ
    have hharm : ∀ (k : ℕ) (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin (n + 2)) k),
        ∫ y, Y.1 y ∂P.map (X t) =
          ∫ y, Y.1 y ∂sphericalHeatMeasure (n + 1) (t : ℝ) x := fun k Y ↦ by
      rw [integral_map (hX.measurable t).aemeasurable Y.1.continuous.aestronglyMeasurable,
        hX.integral_harmonic_eq Y t, sphericalHeatMeasure_def,
        integral_withDensity_eq_integral_toReal_smul
          (continuous_sphericalHeatKernel_right (n + 1) (t : ℝ) x).measurable.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hrew : (fun y : RoundSphere n ↦
            (ENNReal.ofReal (sphericalHeatKernel (n + 1) (t : ℝ) x y)).toReal • Y.1 y) =
          fun y ↦ sphericalHeatKernel (n + 1) (t : ℝ) x y * Y.1 y := funext fun y ↦ by
        rw [smul_eq_mul, ENNReal.toReal_ofReal (sphericalHeatKernel_nonneg (n + 1) (t : ℝ) x y)]
      rw [hrew, integral_sphericalHeatKernel_mul_harmonic (n + 1) k (NNReal.coe_pos.mpr ht) x Y]
    refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
    obtain ⟨N, Y, hY⟩ := exists_harmonic_sum_near_roundSphere n φ (half_pos hε)
    let g : C(RoundSphere n, ℝ) := ∑ k ∈ Finset.range N, (Y k).1
    have hg_eq : ∫ y, g y ∂P.map (X t) =
        ∫ y, g y ∂sphericalHeatMeasure (n + 1) (t : ℝ) x := by
      have h1 : ∀ μ : Measure (RoundSphere n), IsProbabilityMeasure μ →
          ∫ y, g y ∂μ = ∑ k ∈ Finset.range N, ∫ y, (Y k).1 y ∂μ := fun μ _ ↦ by
        simp_rw [g, ContinuousMap.coe_sum, Finset.sum_apply]
        exact integral_finsetSum _ fun k _ ↦
          (Y k).1.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [h1 _ inferInstance, h1 _ inferInstance]
      exact Finset.sum_congr rfl fun k _ ↦ hharm k (Y k)
    have hdiff_le : ∀ μ : Measure (RoundSphere n), IsProbabilityMeasure μ →
        |∫ y, φ y ∂μ - ∫ y, g y ∂μ| ≤ ε / 2 := fun μ _ ↦ by
      rw [← integral_sub (φ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
      calc |∫ y, (φ y - g y) ∂μ|
          ≤ ∫ y, |φ y - g y| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : RoundSphere n, (ε / 2) ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
              (ae_of_all _ fun y ↦ (ContinuousMap.norm_coe_le_norm (φ - g) y).trans hY.le)
        _ = ε / 2 := by rw [integral_const, probReal_univ, one_smul]
    calc |∫ y, φ y ∂P.map (X t) - ∫ y, φ y ∂sphericalHeatMeasure (n + 1) (t : ℝ) x|
        = |(∫ y, φ y ∂P.map (X t) - ∫ y, g y ∂P.map (X t)) -
            (∫ y, φ y ∂sphericalHeatMeasure (n + 1) (t : ℝ) x -
              ∫ y, g y ∂sphericalHeatMeasure (n + 1) (t : ℝ) x)| := by rw [hg_eq]; ring_nf
      _ ≤ |∫ y, φ y ∂P.map (X t) - ∫ y, g y ∂P.map (X t)| +
            |∫ y, φ y ∂sphericalHeatMeasure (n + 1) (t : ℝ) x -
              ∫ y, g y ∂sphericalHeatMeasure (n + 1) (t : ℝ) x| := abs_sub _ _
      _ ≤ ε / 2 + ε / 2 :=
            add_le_add (hdiff_le (P.map (X t)) inferInstance)
              (hdiff_le (sphericalHeatMeasure (n + 1) (t : ℝ) x) inferInstance)
      _ = ε := add_halves ε
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ hint_eq f.toContinuousMap

/-! ### 4. Orthogonal Equivariance -/

/-- **`O(n + 2)`-equivariance of accelerated spherical Brownian motion**: pushing `X` forward by
`U ∈ O(n + 2)` yields an accelerated spherical Brownian motion started at `U x`. -/
theorem IsAcceleratedSphericalBrownianMotion.map_unitSphereEquiv {n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → RoundSphere n} {x : RoundSphere n}
    (hX : IsAcceleratedSphericalBrownianMotion P ℱ X x)
    (U : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2))) :
    IsAcceleratedSphericalBrownianMotion P ℱ (fun t ω ↦ U.unitSphereEquiv (X t ω))
      (U.unitSphereEquiv x) := by
  have hU_cont : Continuous U.unitSphereEquiv := U.isometry_unitSphereEquiv.continuous
  let Φ := U.unitSphereRiemannianIsometry (n := n + 1) (k := n + 1)
  have hΦ_coe : (⇑Φ : RoundSphere n → RoundSphere n) = U.unitSphereEquiv :=
    U.coe_unitSphereRiemannianIsometry
  refine ⟨hX.isProbabilityMeasure, fun t ↦ hU_cont.measurable.comp (hX.adapted t),
    hX.ae_continuous.mono fun _ hω ↦ hU_cont.comp hω,
    hX.ae_apply_zero.mono fun _ hω ↦ congrArg U.unitSphereEquiv hω, ?_⟩
  refine hX.martingaleProblem.map U.unitSphereEquiv
    (fun g hg ↦ hg.comp (U.contMDiff_unitSphereEquiv.of_le le_top))
    (fun g hg ↦ funext fun y ↦ by
      rw [← hΦ_coe]
      exact Φ.laplaceBeltrami_comp (hg (Φ y)))

/-- **`O(n + 2)`-equivariance of spherical-cap intertwinings**: pushing `X` forward by
`U ∈ O(n + 2)` transports a spherical-cap intertwining started at `x` to one started at `U x` with
the exact same radial diffusion `(B, R, τ)`. -/
theorem IsSphericalCapIntertwining.map_unitSphereEquiv {n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱX ℱR : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → RoundSphere n} {B R : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {x : RoundSphere n}
    (hI : IsSphericalCapIntertwining P ℱX ℱR X B R τ x)
    (U : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2))) :
    IsSphericalCapIntertwining P ℱX ℱR (fun t ω ↦ U.unitSphereEquiv (X t ω)) B R τ
      (U.unitSphereEquiv x) := by
  have : IsProbabilityMeasure P := hI.bm.isProbabilityMeasure
  have hU_meas : Measurable U.unitSphereEquiv := U.isometry_unitSphereEquiv.continuous.measurable
  have hmap_unif : (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))).map U.unitSphereEquiv =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) := by
    have hfun : (⇑U.unitSphereEquiv : RoundSphere n → RoundSphere n) =
        Subtype.map U (fun z hz ↦ by simpa using hz) :=
      funext fun z ↦ Subtype.ext (LinearIsometryEquiv.coe_unitSphereEquiv_apply U z)
    rw [hfun]; exact U.map_uniformSphereMeasure
  have hU_pre_unif : ∀ A : Set (RoundSphere n), MeasurableSet A →
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) (U.unitSphereEquiv ⁻¹' A) =
        uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) A := fun A hA ↦ by
    rw [← Measure.map_apply hU_meas hA, hmap_unif]
  obtain ⟨K, hK_map, hK_pre, hK_post⟩ := hI.2.2.2.1
  have hK_aemeas : ∀ t : ℝ≥0, AEMeasurable (K t) P := fun t ↦ by
    let K' : Ω → Measure (RoundSphere n) :=
      fun ω ↦ if t < τ ω then sphericalCapMeasure n x (R t ω)
        else uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))
    have hK'_meas : Measurable K' :=
      ((measurable_sphericalCapMeasure n x).comp (hI.radial.measurable t)).ite
        (hI.radial.measurable_hittingTime measurableSet_Ioi) measurable_const
    refine hK'_meas.aemeasurable.congr ?_
    filter_upwards [hK_pre t, hK_post t] with ω h1 h2
    by_cases hlt : t < τ ω
    · simp only [K', ite_eq_left hlt, (h1 hlt).1]
    · simp only [K', ite_eq_right hlt, h2 (not_lt.mp hlt)]
  refine ⟨hI.bm.map_unitSphereEquiv U, hI.radial, ?_, ?_, ?_⟩
  · refine ⟨hI.isStrongStationaryTime.1, fun t ↦ hU_meas.comp (hI.isStrongStationaryTime.2.1 t),
      fun t A hA ↦ ?_⟩
    have hpre : (fun ω ↦ U.unitSphereEquiv (X t ω)) ⁻¹' A = X t ⁻¹' (U.unitSphereEquiv ⁻¹' A) := rfl
    rw [hpre, hI.isStrongStationaryTime.2.2 t (hU_meas hA), hU_pre_unif A hA]
  · refine ⟨fun t ω ↦ (K t ω).map U.unitSphereEquiv, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · dsimp only
      rw [show (fun ω ↦ U.unitSphereEquiv (X t ω)) = U.unitSphereEquiv ∘ X t from rfl,
        ← Measure.map_map hU_meas (hI.bm.measurable t), hK_map t,
        Measure.map_bind (hK_aemeas t) hU_meas.aemeasurable]
    · filter_upwards [hK_pre t] with ω hω hlt
      exact ⟨by rw [(hω hlt).1, map_unitSphereEquiv_sphericalCapMeasure], (hω hlt).2⟩
    · filter_upwards [hK_post t] with ω hω hle
      rw [hω hle, hmap_unif]
  · have hKτ : AEMeasurable (fun ω ↦ sphericalCapMeasure n x (R (τ ω) ω)) P :=
      (measurable_sphericalCapMeasure n x).comp_aemeasurable
        (measurable_comp_hittingTime hI.radial.measurable hI.radial.1.ae_continuous
          hI.radial.measurable_hittingTime)
    rw [show (fun ω ↦ U.unitSphereEquiv (X (τ ω) ω)) = U.unitSphereEquiv ∘ (fun ω ↦ X (τ ω) ω) from
        rfl,
      ← AEMeasurable.map_map_of_aemeasurable hU_meas.aemeasurable
        (measurable_comp_hittingTime hI.bm.measurable hI.bm.ae_continuous
          hI.radial.measurable_hittingTime),
      hI.map_at_hittingTime, Measure.map_bind hKτ hU_meas.aemeasurable]
    exact Measure.bind_congr_right (ae_of_all _ fun ω ↦
      map_unitSphereEquiv_sphericalCapMeasure n U x (R (τ ω) ω))

/-! ### 5. Atomlessness and Sharp Strict Strong Stationarity -/

private lemma sphericalCapMeasure_le_hemisphere_inv_mul (n : ℕ) (x : RoundSphere n)
    {r : ℝ} (hr : Real.pi / 2 < r) (A : Set (RoundSphere n)) :
    sphericalCapMeasure n x r A ≤
      ENNReal.ofReal
        ((uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))).real
          (sphericalCap x (Real.pi / 2)))⁻¹ *
        uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2))) A := by
  set ν := uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))
  set H := sphericalCap x (Real.pi / 2)
  have hr_pos : 0 < r := Real.pi_div_two_pos.trans hr
  have hH_pos : 0 < ν H := uniformSphereMeasure_sphericalCap_pos x Real.pi_div_two_pos
  have hH_ne_top : ν H ≠ ∞ := measure_ne_top ν H
  have hofReal : ENNReal.ofReal (ν.real H)⁻¹ = (ν H)⁻¹ := by
    rw [measureReal_def, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hH_pos.ne' hH_ne_top),
      ENNReal.ofReal_toReal hH_ne_top]
  rw [sphericalCapMeasure_of_pos n x hr_pos, cond_apply (measurableSet_sphericalCap x r), hofReal]
  exact mul_le_mul (ENNReal.inv_le_inv.mpr (measure_mono (sphericalCap_mono x hr.le)))
    (measure_mono inter_subset_right) bot_le bot_le

private lemma separationDiscrepancy_bind_sphericalCap_eq (n : ℕ) (x : RoundSphere n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Ω → Measure (RoundSphere n)} {Rt : Ω → ℝ} (hRt : Measurable Rt)
    {S : Set Ω} (hS : MeasurableSet S)
    (hpre : ∀ᵐ ω ∂P, ω ∉ S → K ω = sphericalCapMeasure n x (Rt ω) ∧ Rt ω < Real.pi)
    (hpost : ∀ᵐ ω ∂P, ω ∈ S → K ω = uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))) :
    separationDiscrepancy (P.bind K)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))) =
      P.real Sᶜ := by
  classical
  set ν := uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))
  have : ν.IsOpenPosMeasure := by
    dsimp only [ν]
    rw [uniformSphereMeasure_def]
    exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  set y₀ : RoundSphere n := -x
  set Λ := sphericalCapKernel n x
  let S' : Set Ω := S ∪ {ω | Real.pi ≤ Rt ω}
  have hS'_meas : MeasurableSet S' := hS.union (hRt measurableSet_Ici)
  let Dt : Ω → ℝ := fun ω ↦ if ω ∈ S' then Real.pi else Rt ω
  have hDt_meas : Measurable Dt := Measurable.ite hS'_meas measurable_const hRt
  have hbad_zero : P (Sᶜ ∩ {ω | Real.pi ≤ Rt ω}) = 0 :=
    measure_mono_null (fun ω ⟨hωS, hωpi⟩ ↦ by
      change ¬ (ω ∉ S → K ω = sphericalCapMeasure n x (Rt ω) ∧ Rt ω < Real.pi)
      intro h; exact (not_lt.mpr hωpi) (h hωS).2) (ae_iff.mp hpre)
  have hS'c_eq : P.real S'ᶜ = P.real Sᶜ := by
    have hsplit : Sᶜ = S'ᶜ ∪ (Sᶜ ∩ {ω | Real.pi ≤ Rt ω}) := by
      ext ω
      simp only [S', compl_union, mem_inter_iff, mem_compl_iff, Set.mem_ofPred_eq, mem_union,
        not_le]
      rcases lt_or_ge (Rt ω) Real.pi with h | h <;> tauto
    have hdisj : Disjoint S'ᶜ (Sᶜ ∩ {ω | Real.pi ≤ Rt ω}) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ (not_or.mp h1).2 h2.2
    rw [measureReal_def, measureReal_def, hsplit,
      measure_union hdisj (hS.compl.inter (hRt measurableSet_Ici)), hbad_zero, add_zero]
  have hae_K : K =ᵐ[P] fun ω ↦ Λ (Dt ω) := by
    filter_upwards [hpre, hpost] with ω h1 h2
    by_cases hωS : ω ∈ S
    · have hmem : ω ∈ S' := Or.inl hωS
      simp [Dt, hmem, Λ, h2 hωS, ν]
    · have hnot : ω ∉ S' := by simp [S', hωS, not_le.mpr (h1 hωS).2]
      simp [Dt, hnot, Λ, (h1 hωS).1]
  rw [Measure.bind_congr_right hae_K, ← Measure.bind_map hDt_meas.aemeasurable Λ.aemeasurable,
    ← hS'c_eq]
  let A : ℕ → Set (RoundSphere n) := fun k ↦ Metric.ball y₀ (1 / ((k : ℝ) + 1))
  let F : ℕ → Set Ω := fun k ↦
    S'ᶜ ∩ {ω | Rt ω ≤ Real.pi / 2 ∨ (1 / ((k : ℝ) + 1)) ^ 2 ≤ 2 * (1 + Real.cos (Rt ω))}
  let c₀ : ℝ := (ν.real (sphericalCap x (Real.pi / 2)))⁻¹
  have hF_meas : ∀ k, MeasurableSet (F k) := fun k ↦
    hS'_meas.compl.inter ((measurableSet_le hRt measurable_const).union
      (measurableSet_le measurable_const
        (measurable_const.mul (measurable_const.add (Real.continuous_cos.measurable.comp hRt)))))
  have hF_mono : Monotone F := fun i j hij ω hω ↦ ⟨hω.1, hω.2.imp_right fun hsq ↦
    (pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le (by positivity) (by gcongr)) 2).trans hsq⟩
  have hF_iUnion : (⋃ k, F k) = S'ᶜ := by
    refine Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun ω hω ↦ ?_
    have hlt : Rt ω < Real.pi := not_le.mp (not_or.mp hω).2
    rcases le_or_gt (Rt ω) (Real.pi / 2) with hle | hgt
    · exact mem_iUnion.mpr ⟨0, hω, Or.inl hle⟩
    · have hcos_gt : -1 < Real.cos (Rt ω) := by
        simpa [Real.cos_pi] using
          Real.strictAntiOn_cos ⟨(Real.pi_div_two_pos.trans hgt).le, hlt.le⟩
            ⟨Real.pi_pos.le, le_rfl⟩ hlt
      have hpos : 0 < 2 * (1 + Real.cos (Rt ω)) := by linarith
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (Real.sqrt_pos.mpr hpos)
      exact mem_iUnion.mpr ⟨k, hω, Or.inr
        ((pow_le_pow_left₀ (by positivity) hk.le 2).trans (Real.sq_sqrt hpos.le).le)⟩
  have hrem_iInter : (⋂ k, S'ᶜ \ F k) = ∅ := by rw [← sdiff_iUnion, hF_iUnion, Set.sdiff_self]
  have htendsto_prod : Tendsto (fun k ↦ c₀ * P.real (S'ᶜ \ F k)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := P)
      (fun k ↦ (hS'_meas.compl.diff (hF_meas k)).nullMeasurableSet)
      (fun _ _ hij ↦ sdiff_subset_sdiff_right (hF_mono hij)) ⟨0, measure_ne_top P _⟩
    rw [hrem_iInter, measure_empty] at h1
    have hreal : Tendsto (fun k ↦ P.real (S'ᶜ \ F k)) atTop (𝓝 0) := by
      simpa [measureReal_def, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simpa using hreal.const_mul c₀
  refine separationDiscrepancy_bind_eq_of_shrinking_events P Λ hDt_meas ν hS'_meas
    (F := F) (A := A) (c := fun _ ↦ c₀) (fun ω hω ↦ by simp [Dt, hω, Λ, ν]) hF_meas
    (fun _ ↦ inter_subset_left) (fun _ ↦ Metric.isOpen_ball.measurableSet)
    (fun k ↦ by
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact (Metric.isOpen_ball.measure_pos ν ⟨y₀, Metric.mem_ball_self hk_pos⟩).ne')
    (fun _ ↦ inv_nonneg.mpr measureReal_nonneg) (fun k ω hω ↦ ?_) (fun k ω hω ↦ ?_) htendsto_prod
  · have hnot : ω ∉ S' := hω.1
    have hlt : Rt ω < Real.pi := not_le.mp (not_or.mp hnot).2
    rw [show Dt ω = Rt ω by simp [Dt, hnot], sphericalCapKernel_apply]
    rcases le_or_gt (Rt ω) 0 with hr0 | hr0
    · rw [sphericalCapMeasure_of_le_zero n x hr0,
        Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet]
      have hnot_ball : x ∉ A k := fun hmem ↦ by
        have hsq : dist x y₀ ^ 2 = 4 := by
          rw [dist_neg_sq_eq_two_mul_one_add_cos_sphereGeodesicDist, sphereGeodesicDist_self,
            Real.cos_zero]; norm_num
        have hlt1 : dist x y₀ < 1 :=
          (by simpa [A, Metric.mem_ball, dist_comm] using hmem :
            dist x y₀ < 1 / ((k : ℝ) + 1)).trans_le
            (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
        nlinarith [dist_nonneg (x := x) (y := y₀)]
      exact Set.indicator_of_notMem hnot_ball _
    · have hsq_le : (1 / ((k : ℝ) + 1)) ^ 2 ≤ 2 * (1 + Real.cos (Rt ω)) := by
        rcases hω.2 with hle | hsq
        · have hcos_nn : 0 ≤ Real.cos (Rt ω) :=
            Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hr0.le, hle⟩
          have h1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
            div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
          nlinarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity]
        · exact hsq
      have hdisj : Disjoint (A k) (sphericalCap x (Rt ω)) := by
        rw [Set.disjoint_left]; intro z hz_ball hz_cap
        have hcos := Real.antitoneOn_cos (sphereGeodesicDist_mem_Icc x z) ⟨hr0.le, hlt.le⟩ hz_cap
        have hdist_sq : (1 / ((k : ℝ) + 1)) ^ 2 ≤ dist z y₀ ^ 2 := by
          rw [dist_neg_sq_eq_two_mul_one_add_cos_sphereGeodesicDist]; linarith
        have hltz : dist z y₀ < 1 / ((k : ℝ) + 1) := by
          simpa [A, Metric.mem_ball, dist_comm] using hz_ball
        nlinarith [dist_nonneg (x := z) (y := y₀)]
      rw [sphericalCapMeasure_of_pos n x hr0, cond_apply (measurableSet_sphericalCap x (Rt ω)),
        hdisj.symm.inter_eq, measure_empty, mul_zero]
  · have hnot : ω ∉ S' := hω.1
    have hgt : Real.pi / 2 < Rt ω := by
      by_contra hle; exact hω.2 ⟨hω.1, Or.inl (not_lt.mp hle)⟩
    rw [show Dt ω = Rt ω by simp [Dt, hnot], sphericalCapKernel_apply]
    exact sphericalCapMeasure_le_hemisphere_inv_mul n x hgt (A k)

namespace IsSphericalCapIntertwining

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {ℱX ℱR : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → RoundSphere n}
  {B R : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {x : RoundSphere n}

/-- Inclusive separation identity for every spherical-cap intertwining:
`separationDiscrepancy (P.map (X t)) uniformSphereMeasure = P.real {ω | t < τ ω}`. -/
theorem separationDiscrepancy_eq_probReal_gt (hI : IsSphericalCapIntertwining P ℱX ℱR X B R τ x)
    (t : ℝ≥0) :
    separationDiscrepancy (P.map (X t))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))) =
      P.real {ω | t < τ ω} := by
  have : IsProbabilityMeasure P := hI.bm.isProbabilityMeasure
  obtain ⟨K, hK_map, hK_pre, hK_post⟩ := hI.2.2.2.1
  rw [hK_map t]
  have h := separationDiscrepancy_bind_sphericalCap_eq n x (hI.radial.measurable t)
    (hI.radial.measurable_hittingTime (measurableSet_Iic (a := t)))
    ((hK_pre t).mono fun ω hω hnot ↦ hω (not_le.mp hnot)) (hK_post t)
  convert h using 2
  ext ω; simp

/-- **Exact heat-kernel tail formula** for every `t > 0`:
`P.real {ω | t < τ ω} = 1 - roundSphereVolume (n + 1) * sphericalHeatKernel (n + 1) t x (-x)`. -/
theorem probReal_gt_eq_one_sub_heatKernel (hI : IsSphericalCapIntertwining P ℱX ℱR X B R τ x)
    {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | t < τ ω} =
      1 - TauCeti.roundSphereVolume (n + 1) *
        sphericalHeatKernel (n + 1) (t : ℝ) x (-x) := by
  rw [← hI.separationDiscrepancy_eq_probReal_gt t, hI.bm.map_eq_sphericalHeatMeasure ht,
    separationDiscrepancy_sphericalHeatMeasure (Nat.succ_pos n) (NNReal.coe_pos.mpr ht) x]

/-- **Automatic atomlessness** of the strong stationary time `τ` in every spherical-cap
intertwining: `P {ω | τ ω = t} = 0` for every `t : ℝ≥0` (proved under standard Lean axioms from
continuity of the
antipodal heat kernel `t ↦ P^{(n+1)}_t(x, -x)` on `(0, ∞)` and `R 0 = 0 ≠ π = R τ`). -/
theorem prob_hittingTime_eq_zero (hI : IsSphericalCapIntertwining P ℱX ℱR X B R τ x) (t : ℝ≥0) :
    P {ω | τ ω = t} = 0 := by
  have : IsProbabilityMeasure P := hI.bm.isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht_pos
  · refine measure_mono_null (fun ω (hω : τ ω = 0) ↦ ?_)
      (ae_iff.mp (hI.radial.1.ae_apply_zero.and hI.radial.1.ae_apply_hittingTime))
    intro ⟨h0, hpi⟩
    rw [hω] at hpi
    exact Real.pi_pos.ne (h0.symm.trans hpi)
  · let s : ℕ → ℝ≥0 := fun k ↦ t * ((k : ℝ≥0) + 1) / ((k : ℝ≥0) + 2)
    have hs_pos : ∀ k, 0 < s k := fun k ↦ by positivity
    have hs_lt : ∀ k, s k < t := fun k ↦ by
      dsimp only [s]
      rw [div_lt_iff₀ (by positivity)]
      have : (k : ℝ≥0) + 1 < (k : ℝ≥0) + 2 := by
        exact_mod_cast (by omega : k + 1 < k + 2)
      exact mul_lt_mul_of_pos_left this ht_pos
    have hs_mono : Monotone s := fun i j hij ↦ by
      dsimp only [s]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hij' : (i : ℝ≥0) ≤ (j : ℝ≥0) := Nat.cast_le.mpr hij
      calc t * ((i : ℝ≥0) + 1) * ((j : ℝ≥0) + 2)
          = t * ((i : ℝ≥0) * (j : ℝ≥0) + (i : ℝ≥0) + (i : ℝ≥0) + (j : ℝ≥0) + 2) := by ring
        _ ≤ t * ((i : ℝ≥0) * (j : ℝ≥0) + (i : ℝ≥0) + (j : ℝ≥0) + (j : ℝ≥0) + 2) := by gcongr
        _ = t * ((j : ℝ≥0) + 1) * ((i : ℝ≥0) + 2) := by ring
    have hs_tendsto : Tendsto (fun k ↦ (s k : ℝ)) atTop (𝓝 (t : ℝ)) := by
      have hratio : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
        have hrew : (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) =
            fun k : ℕ ↦ 1 - 1 / (((k + 1 : ℕ) : ℝ) + 1) := funext fun k ↦ by
          push_cast
          have hk : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
          field_simp [hk]; ring
        rw [hrew]
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp (tendsto_add_atTop_nat 1))
      simpa [s, mul_div_assoc] using hratio.const_mul (t : ℝ)
    have hcont_heat : ContinuousAt (fun u : ℝ ↦
        1 - TauCeti.roundSphereVolume (n + 1) * sphericalHeatKernel (n + 1) u x (-x)) (t : ℝ) := by
      have h0 : ContinuousAt (fun u : ℝ ↦ sphericalHeatKernel (n + 1) u x (-x)) (t : ℝ) := by
        have hmap : Continuous (fun u : ℝ ↦ (u, x, -x)) := by fun_prop
        have hcomp : ContinuousOn (fun u : ℝ ↦ sphericalHeatKernel (n + 1) u x (-x)) (Set.Ioi 0) :=
          (continuousOn_sphericalHeatKernel (n + 1)).comp hmap.continuousOn
            (fun u (hu : 0 < u) ↦ ⟨hu, trivial⟩)
        exact hcomp.continuousAt (isOpen_Ioi.mem_nhds (NNReal.coe_pos.mpr ht_pos))
      exact continuousAt_const.sub (continuousAt_const.mul h0)
    have hlim_prob : Tendsto (fun k ↦ P.real {ω | s k < τ ω}) atTop (𝓝 (P.real {ω | t < τ ω})) := by
      simp_rw [fun k ↦ hI.probReal_gt_eq_one_sub_heatKernel (hs_pos k),
        hI.probReal_gt_eq_one_sub_heatKernel ht_pos]
      exact hcont_heat.tendsto.comp hs_tendsto
    have hinter : (⋂ k, {ω | s k < τ ω}) = {ω | t ≤ τ ω} := by
      ext ω
      simp only [mem_iInter, mem_ofPred_eq]
      refine ⟨fun h ↦ NNReal.coe_le_coe.mp (le_of_tendsto hs_tendsto
        (Eventually.of_forall fun k ↦ NNReal.coe_le_coe.mpr (h k).le)),
        fun h k ↦ (hs_lt k).trans_le h⟩
    have hlim_meas : Tendsto (fun k ↦ P.real {ω | s k < τ ω}) atTop (𝓝 (P.real {ω | t ≤ τ ω})) := by
      have h1 := tendsto_measure_iInter_atTop (μ := P) (s := fun k ↦ {ω | s k < τ ω})
        (fun k ↦ (hI.radial.measurable_hittingTime measurableSet_Ioi).nullMeasurableSet)
        (fun i j hij ω hω ↦ (hs_mono hij).trans_lt hω) ⟨0, measure_ne_top P _⟩
      rw [hinter] at h1
      simpa [measureReal_def, Function.comp_def] using
        (ENNReal.tendsto_toReal (measure_ne_top P _)).comp h1
    have hreal_eq : P.real {ω | t ≤ τ ω} = P.real {ω | t < τ ω} :=
      tendsto_nhds_unique hlim_meas hlim_prob
    have hmeas_eq : P {ω | t ≤ τ ω} = P {ω | t < τ ω} :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top P _)).mp hreal_eq
    have hsplit : {ω | t ≤ τ ω} = {ω | τ ω = t} ∪ {ω | t < τ ω} := by
      ext ω; simp [le_iff_eq_or_lt, eq_comm]
    have hdisj : Disjoint {ω | τ ω = t} {ω | t < τ ω} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ ne_of_lt (show t < τ ω from h2) h1.symm
    have hsum : P {ω | τ ω = t} + P {ω | t < τ ω} = P {ω | t < τ ω} := by
      rw [← measure_union hdisj (hI.radial.measurable_hittingTime measurableSet_Ioi),
        ← hsplit, hmeas_eq]
    have hfin : P {ω | t < τ ω} ≠ ⊤ := measure_ne_top P _
    exact (ENNReal.add_right_inj hfin).mp (by simpa using hsum)

/-- Every spherical-cap intertwining yields a **sharp strict strong stationary time** `τ` for
`X`. -/
theorem isSharpStrictStrongStationaryTime (hI : IsSphericalCapIntertwining P ℱX ℱR X B R τ x) :
    IsSharpStrictStrongStationaryTime P X
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))) (fun ω ↦ (τ ω : WithTop ℝ≥0)) := by
  have : IsProbabilityMeasure P := hI.bm.isProbabilityMeasure
  have hae_ne : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, τ ω ≠ t := fun t ↦ by
    rw [ae_iff]; simpa using hI.prob_hittingTime_eq_zero t
  have hprob_eq : ∀ t : ℝ≥0, P.real {ω | t < τ ω} = P.real {ω | t ≤ τ ω} := fun t ↦ by
    rw [measureReal_def, measureReal_def]; congr 1
    refine measure_congr ?_
    filter_upwards [hae_ne t] with ω hω
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hω.symm⟩
  have hstrict : IsStrictStrongStationaryTime P X
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))) (fun ω ↦ (τ ω : WithTop ℝ≥0)) := by
    refine ⟨fun t ↦ ?_, hI.isStrongStationaryTime.2.1, fun t A hA ↦ ?_⟩
    · convert hI.radial.measurable_hittingTime (measurableSet_Iio (a := t)) using 1
      ext ω; exact WithTop.coe_lt_coe
    · have hset_lt : {ω | (τ ω : WithTop ℝ≥0) < (t : WithTop ℝ≥0)} =ᵐ[P]
          {ω | (τ ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
        filter_upwards [hae_ne t] with ω hω
        simp only [WithTop.coe_lt_coe, WithTop.coe_le_coe]
        exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hω⟩
      rw [measure_congr (hset_lt.inter EventuallyEqSet.rfl), hI.isStrongStationaryTime.2.2 t hA,
        measure_congr hset_lt]
  refine ⟨hstrict, fun t ↦ ?_⟩
  rw [hI.separationDiscrepancy_eq_probReal_gt t, hprob_eq t]
  congr 1; ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, WithTop.coe_lt_coe, not_lt]

/-- Strict separation identity:
`separationDiscrepancy (P.map (X t)) uniformSphereMeasure = P.real {ω | t ≤ τ ω}`. -/
theorem separationDiscrepancy_eq_probReal_ge (hI : IsSphericalCapIntertwining P ℱX ℱR X B R τ x)
    (t : ℝ≥0) :
    separationDiscrepancy (P.map (X t))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 2)))) =
      P.real {ω | t ≤ τ ω} := by
  rw [hI.isSharpStrictStrongStationaryTime.2 t]
  congr 1; ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, WithTop.coe_lt_coe, not_lt]

/-- Exact antipodal heat-kernel representation of the inclusive tail `P.real {ω | t ≤ τ ω}` for
every `t > 0`. -/
theorem probReal_ge_eq_one_sub_heatKernel (hI : IsSphericalCapIntertwining P ℱX ℱR X B R τ x)
    {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | t ≤ τ ω} =
      1 - TauCeti.roundSphereVolume (n + 1) *
        sphericalHeatKernel (n + 1) (t : ℝ) x (-x) := by
  rw [← hI.separationDiscrepancy_eq_probReal_ge t, hI.bm.map_eq_sphericalHeatMeasure ht,
    separationDiscrepancy_sphericalHeatMeasure (Nat.succ_pos n) (NNReal.coe_pos.mpr ht) x]

end IsSphericalCapIntertwining

end PaperLib.ProbabilityTheory

end
