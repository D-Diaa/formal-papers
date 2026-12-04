module

public import PaperLib.Probability.BrownianMotion.SphericalCapIntertwining

import PaperLib.Geometry.Riemannian.IsometryLaplacian
import PaperLib.Geometry.Riemannian.SphereLaplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic

/-!
# Circle Realization (`n = 0`), Sharpness Counterexamples, and Coupling Predicate APIs

Explicit circle realization (under standard Lean axioms), hypothesis-sharpness counterexamples,
stopped-path measurability helpers, and `@[grind =]` `_iff` characterizations accompanying
`PaperLib.Probability.BrownianMotion.SphericalCapIntertwining`:

1. **Definitional `_iff` characterizations** for the three concrete spherical-cap coupling
   predicates (`isFullCoupledSphericalCap_iff`, `isReflectionCoupledSphericalCap_iff`,
   `isAntipodalSphericalCapDiffusion_iff`).
2. **Circle realization (`n = 0`) (under standard Lean axioms)**:
   `PaperLib.ProbabilityTheory.isAcceleratedSphericalBrownianMotion_circle` realizes accelerated
   spherical Brownian motion on $\mathbb{S}^1$ via `t ↦ cos(√2 W_t) x + sin(√2 W_t) x⊥`.
3. **Hypothesis-sharpness counterexamples (under standard Lean axioms)**:
   - `PaperLib.ProbabilityTheory.not_isAcceleratedSphericalBrownianMotion_const`,
   - `PaperLib.ProbabilityTheory.not_isEntranceAbsorptionDiffusion_zero_drift`,
   - `PaperLib.ProbabilityTheory.not_isEntranceAbsorptionDiffusion_double_volatility`.
4. **Stopped-path measurability and compact-cap law pushforward**:
   - `PaperLib.ProbabilityTheory.IsRadialCapDiffusion.measurable_hittingTime_prod_stopped`,
   - `PaperLib.ProbabilityTheory.map_stopped_sphereClosedCapCompact_eq`.

## Main results

* `PaperLib.ProbabilityTheory.isFullCoupledSphericalCap_iff`,
  `PaperLib.ProbabilityTheory.isReflectionCoupledSphericalCap_iff`,
  `PaperLib.ProbabilityTheory.isAntipodalSphericalCapDiffusion_iff`.
* `PaperLib.ProbabilityTheory.isAcceleratedSphericalBrownianMotion_circle`,
  `PaperLib.ProbabilityTheory.not_isAcceleratedSphericalBrownianMotion_const`,
  `PaperLib.ProbabilityTheory.not_isEntranceAbsorptionDiffusion_zero_drift`,
  `PaperLib.ProbabilityTheory.not_isEntranceAbsorptionDiffusion_double_volatility`,
  `PaperLib.ProbabilityTheory.IsRadialCapDiffusion.measurable_hittingTime_prod_stopped`,
  `PaperLib.ProbabilityTheory.map_stopped_sphereClosedCapCompact_eq`.

## References

* E. P. Hsu, *Stochastic Analysis on Manifolds*, Graduate Studies in Mathematics, vol. 38,
  American Mathematical Society, 2002 (DOI: `10.1090/gsm/038`).
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, 1999
  (DOI: `10.1007/978-3-662-06400-9`).
* K. Itô and H. P. McKean, Jr., *Diffusion Processes and Their Sample Paths*, Classics in
  Mathematics, Springer, 1996 (DOI: `10.1007/978-3-642-62025-6`).
* T. Lindvall and L. C. G. Rogers, *Coupling of Multidimensional Diffusions by Reflection*,
  Ann. Probab. 14 (1986) (DOI: `10.1214/aop/1176992442`).
* K. Coulibaly-Pasquier and L. Miclo, *On the evolution by duality of domains on manifolds*,
  Mém. Soc. Math. Fr. (N.S.) 171 (2021) (DOI: `10.24033/msmf.479`).
* M. Arnaudon, K. Coulibaly-Pasquier, and L. Miclo, *Couplings of Brownian motions with
  set-valued dual processes on Riemannian manifolds*, J. Éc. polytech. — Math. 11 (2024)
  (DOI: `10.5802/jep.258`).
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module ProbabilityTheory Real Set TauCeti
open TauCeti.Probability TopologicalSpace
open scoped ENNReal Manifold NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Definitional `_iff` Characterizations for Coupling Predicates -/

/-- Definitional characterization of `PaperLib.ProbabilityTheory.IsFullCoupledSphericalCap`. -/
@[grind =]
theorem isFullCoupledSphericalCap_iff {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → RoundSphere n}
    {BN R₁ : ℝ≥0 → Ω → ℝ} {τ₁ : Ω → ℝ≥0} :
    IsFullCoupledSphericalCap P ℱ X BN R₁ τ₁ ↔
      1 ≤ n ∧
        IsAcceleratedSphericalBrownianMotion P ℱ X (sphereNorthPole n) ∧
        IsFilteredPreBrownianReal ℱ BN P ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ BN t ω)) ∧
        (∃ (𝒢₁ : Filtration ℝ≥0 mΩ) (B₁ : ℝ≥0 → Ω → ℝ),
          IsSphericalCapIntertwining P ℱ 𝒢₁ X B₁ R₁ τ₁ (sphereNorthPole n)) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → t ≤ τ₁ ω →
          X t ω ≠ sphereNorthPole n ∧ X t ω ≠ sphereSouthPole n) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ₁ ω →
          sphereGeodesicDist (sphereNorthPole n) (X t ω) ≤ R₁ t ω) ∧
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
                    Real.cos (R₁ s.toNNReal ω) / Real.sin (R₁ s.toNNReal ω))) := Iff.rfl

/-- Definitional characterization of
`PaperLib.ProbabilityTheory.IsReflectionCoupledSphericalCap`. -/
@[grind =]
theorem isReflectionCoupledSphericalCap_iff {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → RoundSphere n}
    {W R₂ L : ℝ≥0 → Ω → ℝ} {τ₂ : Ω → ℝ≥0} :
    IsReflectionCoupledSphericalCap P ℱ X W R₂ L τ₂ ↔
      1 ≤ n ∧
        IsAcceleratedSphericalBrownianMotion P ℱ X (sphereNorthPole n) ∧
        IsFilteredPreBrownianReal ℱ W P ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧
        IndepFun (fun ω t ↦ W t ω) (fun ω t ↦ X t ω) P ∧
        (∃ (𝒢₂ : Filtration ℝ≥0 mΩ) (B₂ : ℝ≥0 → Ω → ℝ),
          IsSphericalCapIntertwining P ℱ 𝒢₂ X B₂ R₂ τ₂ (sphereNorthPole n)) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ₂ ω →
          sphereGeodesicDist (sphereNorthPole n) (X t ω) ≤ R₂ t ω) ∧
        Adapted ℱ L ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ L t ω) ∧ Monotone (fun t ↦ L t ω) ∧ L 0 ω = 0) ∧
        (∃ Lfam : Ω → ℝ → StieltjesFunction ℝ≥0,
          HasOccupationDensity P
            (fun t ω ↦ R₂ t ω - sphereGeodesicDist (sphereNorthPole n) (X t ω))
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
                (n : ℝ) * (Real.cos (R₂ s.toNNReal ω) / Real.sin (R₂ s.toNNReal ω))) := Iff.rfl

/-- Definitional characterization of
`PaperLib.ProbabilityTheory.IsAntipodalSphericalCapDiffusion`. -/
@[grind =]
theorem isAntipodalSphericalCapDiffusion_iff {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱX ℱY : Filtration ℝ≥0 mΩ} {X Y : ℝ≥0 → Ω → RoundSphere n}
    {R₃ : ℝ≥0 → Ω → ℝ} {τ₃ : Ω → ℝ≥0} :
    IsAntipodalSphericalCapDiffusion P ℱX ℱY X Y R₃ τ₃ ↔
      1 ≤ n ∧
        IsAcceleratedSphericalBrownianMotion P ℱX X (sphereNorthPole n) ∧
        Adapted ℱY Y ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) ∧
        (∀ᵐ ω ∂P, Y 0 ω = sphereNorthPole n) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, R₃ t ω = sphereGeodesicDist (sphereNorthPole n) (Y t ω)) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ₃ ω ≤ t → Y t ω = sphereSouthPole n) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ₃ ω →
          sphereGeodesicDist (sphereNorthPole n) (X t ω) ≤ R₃ t ω) ∧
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
            ∫ s in (0 : ℝ)..((min t (τ₃ ω) : ℝ≥0) : ℝ), Lf (Y s.toNNReal ω)) ℱY P := Iff.rfl

/-! ### 2. Circle Realization (`n = 0`) and Sharpness Witnesses (under standard Lean axioms)-/

private lemma tendsto_dyadicFloor_witness (u : ℝ≥0) :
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

private lemma aemeasurable_comp_time {Ω E : Type*} [MeasurableSpace Ω]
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
  exact hω.continuousAt.tendsto.comp (tendsto_dyadicFloor_witness (τ ω))

/-- **Base-case (under standard Lean axioms) realization on $\mathbb{S}^1$ (`n = 0`)**: given any
  filtered pre-Brownian
motion `W` with everywhere-continuous sample paths and any starting point `x ∈ S¹`, choosing an
orthogonal unit vector `x⊥ ∈ S¹`, the process `X_t = cos(√2 W_t) x + sin(√2 W_t) x⊥` is an
accelerated spherical Brownian motion on `S¹` started at `x`. -/
theorem isAcceleratedSphericalBrownianMotion_circle {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (x xPerp : RoundSphere 0)
    (hortho : ⟪(x : EuclideanSpace ℝ (Fin 2)), (xPerp : EuclideanSpace ℝ (Fin 2))⟫ = 0) :
    IsAcceleratedSphericalBrownianMotion P ℱ
      (fun t ω ↦ TauCeti.sphereGreatCircle x xPerp hortho (Real.sqrt 2 * W t ω)) x := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let γ : ℝ → RoundSphere 0 := TauCeti.sphereGreatCircle x xPerp hortho
  have hγ_smooth : ContMDiff 𝓘(ℝ) (𝓡 1) (⊤ : ℕ∞) γ :=
    (TauCeti.contMDiff_sphereGreatCircle x xPerp hortho).of_le le_top
  have hγ_cont : Continuous γ := hγ_smooth.continuous
  have hγ_iso : TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ) (𝓡 1) γ := by
    refine ⟨hγ_smooth, fun θ ↦ ?_, fun θ v w ↦ ?_⟩
    · have hnorm1 : ‖mfderiv 𝓘(ℝ) (𝓡 1) γ θ (1 : TangentSpace 𝓘(ℝ) θ)‖ = 1 := by
        have h := TauCeti.norm_curveVelocity_sphereGreatCircle (n := 1) x xPerp hortho θ
        rwa [TauCeti.Manifold.curveVelocity_apply] at h
      have hne : mfderiv 𝓘(ℝ) (𝓡 1) γ θ (1 : TangentSpace 𝓘(ℝ) θ) ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero] at hnorm1; norm_num at hnorm1
      have hinj : Function.Injective (mfderiv 𝓘(ℝ) (𝓡 1) γ θ) := by
        intro a b hab
        let d : ℝ := (a : ℝ) - (b : ℝ)
        have h1 : d • mfderiv 𝓘(ℝ) (𝓡 1) γ θ (1 : TangentSpace 𝓘(ℝ) θ) = 0 := by
          rw [← map_smul, show d • (1 : TangentSpace 𝓘(ℝ) θ) = a - b from mul_one d,
            map_sub, hab, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hne)
      have hfin : Module.finrank ℝ (TangentSpace 𝓘(ℝ) θ) =
          Module.finrank ℝ (TangentSpace (𝓡 1) (γ θ)) := by
        change Module.finrank ℝ ℝ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))
        simp
      have hbij : Function.Bijective (mfderiv 𝓘(ℝ) (𝓡 1) γ θ) :=
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
      let e : TangentSpace 𝓘(ℝ) θ ≃ₗ[ℝ] TangentSpace (𝓡 1) (γ θ) :=
        LinearEquiv.ofBijective (mfderiv 𝓘(ℝ) (𝓡 1) γ θ).toLinearMap hbij
      exact ⟨e.toContinuousLinearEquiv, rfl⟩
    · rw [TauCeti.inner_tangentSpace_sphere]
      have hvel : mvfderiv (𝓡 1) ((↑) : RoundSphere 0 → EuclideanSpace ℝ (Fin 2)) (γ θ)
          (mfderiv 𝓘(ℝ) (𝓡 1) γ θ (1 : TangentSpace 𝓘(ℝ) θ)) =
          -Real.sin θ • (x : EuclideanSpace ℝ (Fin 2)) +
            Real.cos θ • (xPerp : EuclideanSpace ℝ (Fin 2)) := by
        have h := TauCeti.mvfderiv_coe_curveVelocity_sphereGreatCircle (n := 1) x xPerp hortho θ
        rw [TauCeti.Manifold.curveVelocity_apply] at h
        exact h
      have hsmul : ∀ u : ℝ,
          mvfderiv (𝓡 1) ((↑) : RoundSphere 0 → EuclideanSpace ℝ (Fin 2)) (γ θ)
            (mfderiv 𝓘(ℝ) (𝓡 1) γ θ u) =
          u • (-Real.sin θ • (x : EuclideanSpace ℝ (Fin 2)) +
            Real.cos θ • (xPerp : EuclideanSpace ℝ (Fin 2))) := fun u ↦ by
        have h1 : mfderiv 𝓘(ℝ) (𝓡 1) γ θ u =
            u • mfderiv 𝓘(ℝ) (𝓡 1) γ θ (1 : TangentSpace 𝓘(ℝ) θ) := by
          rw [← map_smul]; congr 1; exact (mul_one u).symm
        rw [h1, map_smul, hvel]
      let v' : ℝ := v
      let w' : ℝ := w
      change ⟪mvfderiv (𝓡 1) ((↑) : RoundSphere 0 → EuclideanSpace ℝ (Fin 2)) (γ θ)
          (mfderiv 𝓘(ℝ) (𝓡 1) γ θ v'),
        mvfderiv (𝓡 1) ((↑) : RoundSphere 0 → EuclideanSpace ℝ (Fin 2)) (γ θ)
          (mfderiv 𝓘(ℝ) (𝓡 1) γ θ w')⟫ = inner ℝ v' w'
      rw [hsmul v', hsmul w', inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
      have hsq : ‖-Real.sin θ • (x : EuclideanSpace ℝ (Fin 2)) +
          Real.cos θ • (xPerp : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere xPerp, inner_smul_left,
          inner_smul_right, hortho]
        simp [sq_abs, Real.sin_sq_add_cos_sq]
      rw [hsq, mul_one, RCLike.conj_to_real, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  have hY_mp := isMartingaleProblemSolution_affine_preBrownian hW
    (hW.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hW_cont) 0 0 (Real.sqrt 2)
  have hY_eq : (fun (t : ℝ≥0) ω ↦ (0 : ℝ) + 0 * (t : ℝ) + Real.sqrt 2 * W t ω) =
      fun t ω ↦ Real.sqrt 2 * W t ω := by ext t ω; ring
  rw [hY_eq] at hY_mp
  have hgen_eq : itoGenerator (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ Real.sqrt 2) =
      fun g θ ↦ deriv (deriv g) θ := by
    ext g θ; rw [itoGenerator_apply, zero_mul, zero_add, Real.sq_sqrt zero_le_two]; ring
  rw [hgen_eq] at hY_mp
  have hper_bdd : ∀ g : ℝ → ℝ, (∀ θ, g (θ + 2 * Real.pi) = g θ) → Continuous g →
      ∃ C, ∀ θ, |g θ| ≤ C := fun g hper hg ↦ by
    obtain ⟨θ₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hg.abs.continuousOn
    refine ⟨|g θ₀|, fun θ ↦ ?_⟩
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    let r : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hr_mem : r ∈ Set.Icc 0 (2 * Real.pi) := by
      have h1 := Int.floor_le (θ / (2 * Real.pi))
      have h2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
      constructor
      · have := (le_div_iff₀ h2pi).mp h1; linarith
      · have := (div_lt_iff₀ h2pi).mp h2; linarith
    have hshift : ∀ m : ℤ, g (r + (m : ℝ) * (2 * Real.pi)) = g r := fun m ↦ by
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih =>
        push_cast at ih ⊢
        rw [show r + ((m : ℝ) + 1) * (2 * Real.pi) =
          (r + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring, hper, ih]
      | pred m ih =>
        push_cast at ih ⊢
        have h1 := hper (r + (-(m : ℝ) - 1) * (2 * Real.pi))
        rw [show r + (-(m : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
          r + -(m : ℝ) * (2 * Real.pi) by ring] at h1
        rw [← h1, ih]
    have hgr : g θ = g r := by
      have := hshift k
      rwa [show r + (k : ℝ) * (2 * Real.pi) = θ by dsimp only [r]; ring] at this
    rw [hgr]; exact hmax hr_mem
  have hγ_per : ∀ θ : ℝ, γ (θ + 2 * Real.pi) = γ θ := fun θ ↦ by
    ext i
    simp [γ, TauCeti.coe_sphereGreatCircle, Real.cos_add_two_pi, Real.sin_add_two_pi]
  refine ⟨inferInstance, fun t ↦ hγ_cont.measurable.comp (measurable_const.mul (hW.adapted t)),
    ae_of_all _ fun ω ↦ hγ_cont.comp (continuous_const.mul (hW_cont ω)),
    hW.eval_zero_ae_eq_zero.mono fun ω hω ↦ by
      dsimp only; rw [hω, mul_zero]; exact TauCeti.sphereGreatCircle_zero x xPerp hortho, ?_⟩
  refine hY_mp.map γ (fun f hf ↦ ?_) (fun f hf ↦ ?_)
  · have hcomp_c2 : ContDiff ℝ 2 (f ∘ γ) :=
      contMDiff_iff_contDiff.mp (hf.comp (hγ_smooth.of_le (by simp)))
    have hper0 : ∀ θ, (f ∘ γ) (θ + 2 * Real.pi) = (f ∘ γ) θ := fun θ ↦ by
      simp [Function.comp_apply, hγ_per]
    have hper1 : ∀ θ, deriv (f ∘ γ) (θ + 2 * Real.pi) = deriv (f ∘ γ) θ := fun θ ↦ by
      have h1 : HasDerivAt ((f ∘ γ) ∘ fun u : ℝ ↦ u + 2 * Real.pi)
          (deriv (f ∘ γ) (θ + 2 * Real.pi) * 1) θ :=
        (hcomp_c2.differentiable two_ne_zero (θ + 2 * Real.pi)).hasDerivAt.comp θ
          ((hasDerivAt_id θ).add_const (2 * Real.pi))
      rw [mul_one, show ((f ∘ γ) ∘ fun u : ℝ ↦ u + 2 * Real.pi) = f ∘ γ from funext hper0] at h1
      exact h1.deriv.symm
    have hper2 : ∀ θ, deriv (deriv (f ∘ γ)) (θ + 2 * Real.pi) = deriv (deriv (f ∘ γ)) θ :=
      fun θ ↦ by
        have h1 : HasDerivAt ((deriv (f ∘ γ)) ∘ fun u : ℝ ↦ u + 2 * Real.pi)
            (deriv (deriv (f ∘ γ)) (θ + 2 * Real.pi) * 1) θ :=
          (hcomp_c2.differentiable_deriv_two (θ + 2 * Real.pi)).hasDerivAt.comp θ
            ((hasDerivAt_id θ).add_const (2 * Real.pi))
        rw [mul_one, show ((deriv (f ∘ γ)) ∘ fun u : ℝ ↦ u + 2 * Real.pi) = deriv (f ∘ γ) from
          funext hper1] at h1
        exact h1.deriv.symm
    have hc1 : ContDiff ℝ 1 (deriv (f ∘ γ)) :=
      (contDiff_succ_iff_deriv.mp (hcomp_c2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (f ∘ γ))).2.2
    exact ⟨hcomp_c2, hper_bdd _ hper0 hcomp_c2.continuous, hper_bdd _ hper1 hc1.continuous,
      hper_bdd _ hper2 (hc1.continuous_deriv le_rfl)⟩
  · ext θ
    have hcomp_c2 : ContDiff ℝ 2 (f ∘ γ) :=
      contMDiff_iff_contDiff.mp (hf.comp (hγ_smooth.of_le (by simp)))
    have hiso_eq := hγ_iso.laplaceBeltrami_comp (x := θ) (hf (γ θ))
    have hflat : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ) (f ∘ γ) θ = deriv (deriv (f ∘ γ)) θ := by
      rw [TauCeti.Manifold.laplaceBeltrami_eq_laplacian hcomp_c2]
      have hfd : DifferentiableAt ℝ (fderiv ℝ (f ∘ γ)) θ :=
        (hcomp_c2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero θ
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (OrthonormalBasis.singleton Unit ℝ) hfd]
      simp
    rw [← hflat, hiso_eq]; rfl

/-- **Sharpness counterexample 1**: no constant spherical process `X_t ≡ x` is an accelerated
spherical Brownian motion on `RoundSphere n` (for any `n : ℕ`). -/
theorem not_isAcceleratedSphericalBrownianMotion_const {n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (x : RoundSphere n) :
    ¬ IsAcceleratedSphericalBrownianMotion P ℱ (fun _ _ ↦ x) x := by
  intro hX
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let f : RoundSphere n → ℝ :=
    fun y ↦ ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫
  have hf_c2 : f ∈ sphereC2Domain n :=
    ((innerSL ℝ (x : EuclideanSpace ℝ (Fin (n + 2)))).contDiff.contMDiff.comp
      contMDiff_coe_sphere).of_le le_top
  have hlap : ∀ y : RoundSphere n,
      TauCeti.Manifold.laplaceBeltrami (𝓡 (n + 1)) f y = -((n + 1 : ℕ) : ℝ) * f y := fun y ↦ by
    have h := TauCeti.Manifold.laplaceBeltrami_comp_inner_coe_sphere (n := n + 1) x
      (contDiff_id.contDiffAt (x := _)) (q := y)
    have hd1 : deriv (id : ℝ → ℝ)
        ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫ = 1 :=
      congrFun deriv_id' _
    have hd2 : deriv (deriv (id : ℝ → ℝ))
        ⟪(x : EuclideanSpace ℝ (Fin (n + 2))), (y : EuclideanSpace ℝ (Fin (n + 2)))⟫ = 0 := by
      rw [deriv_id']; exact deriv_const _ _
    simp only [id_eq, hd1, hd2, mul_zero, zero_sub, mul_one] at h
    simpa [f] using h.trans (by push_cast; ring)
  have hdyn := hX.martingaleProblem.integral_comp_sub_eq hf_c2 (t := 1)
    (integrable_const _) (integrable_const _)
  have hfx : f x = 1 := by
    simp [f, norm_eq_of_mem_sphere x]
  simp only [hlap, hfx, mul_one, sub_self, intervalIntegral.integral_const, NNReal.coe_one,
    sub_zero, smul_eq_mul, one_mul, integral_const, probReal_univ] at hdyn
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  linarith

/-- **Sharpness counterexample 2**: at `n = 0`, no zero-drift entrance-to-absorption diffusion on
`[0, π]` exists (drift `0` contradicts `E[R_{T ∧ τ}] = 0` vs `R_τ = π > 0`). -/
theorem not_isEntranceAbsorptionDiffusion_zero_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (B R : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) :
    ¬ IsEntranceAbsorptionDiffusion P ℱ B 0 Real.pi 0 R τ := by
  intro hR
  have : IsProbabilityMeasure P := hR.isProbabilityMeasure
  have hid_c2 : HasContinuousSecondDerivOn (Set.Icc 0 Real.pi) id :=
    HasContinuousSecondDerivOn.of_contDiff contDiff_id _
  have hgen : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi,
      (fun _ : ℝ ↦ (0 : ℝ)) x = diffusionGenerator 0 (fun _ ↦ 2) id x := fun x _ ↦ by
    simp [diffusionGenerator_apply]
  have hT : ∀ k : ℕ, ∫ ω, R (min (k : ℝ≥0) (τ ω)) ω ∂P = 0 := fun k ↦ by
    have h := hR.stopped_dynkin_integral_eq hid_c2 continuousOn_const hgen (k : ℝ≥0)
    simp only [id_eq, sub_zero, intervalIntegral.integral_zero, integral_zero] at h
    exact h
  have htend : Tendsto (fun k : ℕ ↦ ∫ ω, R (min (k : ℝ≥0) (τ ω)) ω ∂P) atTop
      (𝓝 (∫ ω, R (τ ω) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.pi)
      (fun k ↦ (aemeasurable_comp_time (fun t ↦ (hR.adapted t).mono (ℱ.le t) le_rfl)
        hR.ae_continuous (measurable_const.min hR.measurable_hittingTime)).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ ?_) ?_
    · filter_upwards [hR.ae_mem_Icc] with ω hω
      have hmem := hω (min (k : ℝ≥0) (τ ω)) (min_le_right _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]; exact hmem.2
    · filter_upwards [hR.ae_continuous] with ω _
      obtain ⟨N, hN⟩ := exists_nat_ge (τ ω)
      exact tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ by
        rw [min_eq_right (hN.trans (Nat.cast_le.mpr hk))]
  have hpi0 : ∫ ω, R (τ ω) ω ∂P = 0 :=
    tendsto_nhds_unique htend (by simp [hT])
  rw [integral_congr_ae hR.ae_apply_hittingTime, integral_const, probReal_univ, one_smul] at hpi0
  exact Real.pi_pos.ne' hpi0

/-- **Sharpness counterexample 3**: doubling the volatility from `√2` to `2` on the `n = 0`
spherical-cap drift `b_0(r) = 2 / r` violates the variance-`2` entrance-to-absorption identity on
`[0, π]` (testing `f(r) = r²` gives `E[R_{1 ∧ τ}²] = 6 E[1 ∧ τ]` for variance `2` vs `8 E[1 ∧ τ]`
for variance `4`). -/
theorem not_isEntranceAbsorptionDiffusion_double_volatility {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (B R : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0)
    (hτ_pos : ∀ᵐ ω ∂P, 0 < τ ω)
    (hdouble : ∀ T : ℝ≥0, ∫ ω, (R (min T (τ ω)) ω) ^ 2 ∂P =
      8 * ∫ ω, ((min T (τ ω) : ℝ≥0) : ℝ) ∂P) :
    ¬ IsEntranceAbsorptionDiffusion P ℱ B 0 Real.pi (sphericalCapDrift 0) R τ := by
  intro hR
  have : IsProbabilityMeasure P := hR.isProbabilityMeasure
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  have hf_c2 : HasContinuousSecondDerivOn (Set.Icc 0 Real.pi) f :=
    HasContinuousSecondDerivOn.of_contDiff (contDiff_id.pow 2) _
  have hgen : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi,
      (6 : ℝ) = diffusionGenerator (sphericalCapDrift 0) (fun _ ↦ 2) f x := fun x hx ↦ by
    have hd1 : deriv f x = 2 * x := by simp [f]
    have hd2 : deriv (deriv f) x = 2 := by
      have hfun : deriv f = fun y : ℝ ↦ 2 * y := funext fun y ↦ by simp [f]
      rw [hfun, deriv_const_mul_field, deriv_id'', mul_one]
    rw [diffusionGenerator_apply, sphericalCapDrift_zero_dim, hd1, hd2]
    field_simp [hx.1.ne']
    ring
  have hdyn := hR.stopped_dynkin_integral_eq hf_c2 continuousOn_const hgen 1
  simp only [f, zero_pow two_ne_zero, sub_zero, intervalIntegral.integral_const, smul_eq_mul,
    integral_mul_const] at hdyn
  have hvar2 : ∫ ω, (R (min 1 (τ ω)) ω) ^ 2 ∂P =
      6 * ∫ ω, ((min 1 (τ ω) : ℝ≥0) : ℝ) ∂P := by
    rw [hdyn, mul_comm]
  have hint_pos : 0 < ∫ ω, ((min 1 (τ ω) : ℝ≥0) : ℝ) ∂P := by
    refine integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun ω ↦ (min 1 (τ ω)).coe_nonneg)
      (Integrable.of_bound
        (NNReal.continuous_coe.measurable.comp
          (measurable_const.min hR.measurable_hittingTime)).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (min 1 (τ ω)).coe_nonneg]
          exact_mod_cast min_le_left 1 (τ ω))) |>.mpr ?_
    have hsupp : ∀ᵐ ω ∂P, ω ∈ Function.support (fun ω ↦ ((min 1 (τ ω) : ℝ≥0) : ℝ)) :=
      hτ_pos.mono fun ω hω ↦ by
        simp only [Function.mem_support, ne_eq, NNReal.coe_eq_zero]
        exact (lt_min zero_lt_one hω).ne'
    have hfull : P (Function.support (fun ω ↦ ((min 1 (τ ω) : ℝ≥0) : ℝ))) = 1 := by
      rw [← measure_univ (μ := P)]
      exact measure_congr (hsupp.mono fun ω hω ↦ ⟨fun _ ↦ trivial, fun _ ↦ hω⟩)
    rw [hfull]; exact zero_lt_one
  linarith [hdouble 1]

/-! ### 3. Compact-Cap Law Pushforward Helpers -/

/-- For any radial cap diffusion `(B, R, τ)` with everywhere-continuous sample paths `R`, the pair
`ω ↦ (τ ω, fun t ↦ R (min t (τ ω)) ω)` is measurable into `ℝ≥0 × (ℝ≥0 → ℝ)`. -/
theorem IsRadialCapDiffusion.measurable_hittingTime_prod_stopped {n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B R : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0}
    (hR : IsRadialCapDiffusion n P ℱ B R τ) (hR_cont : ∀ ω, Continuous (fun t ↦ R t ω)) :
    Measurable (fun ω ↦ (τ ω, fun t : ℝ≥0 ↦ R (min t (τ ω)) ω)) := by
  refine hR.measurable_hittingTime.prodMk (measurable_pi_iff.mpr fun t ↦ ?_)
  let q : ℕ → ℕ → ℝ≥0 := fun k m ↦ (m : ℝ≥0) / ((k : ℝ≥0) + 1)
  have happrox : ∀ k, Measurable (fun ω ↦
      R (q k ⌊((k : ℝ) + 1) * ((min t (τ ω) : ℝ≥0) : ℝ)⌋₊) ω) := fun k s hs ↦ by
    rw [show (fun ω ↦ R (q k ⌊((k : ℝ) + 1) * ((min t (τ ω) : ℝ≥0) : ℝ)⌋₊) ω) ⁻¹' s =
        ⋃ m : ℕ, {ω | ⌊((k : ℝ) + 1) * ((min t (τ ω) : ℝ≥0) : ℝ)⌋₊ = m} ∩
          (R (q k m)) ⁻¹' s by ext; simp]
    exact MeasurableSet.iUnion fun m ↦ ((Nat.floor_mono.measurable.comp (measurable_const.mul
      (NNReal.continuous_coe.measurable.comp (measurable_const.min hR.measurable_hittingTime))))
      (measurableSet_singleton m)).inter (hR.measurable _ hs)
  refine measurable_of_tendsto_metrizable happrox (tendsto_pi_nhds.mpr fun ω ↦
    (hR_cont ω).continuousAt.tendsto.comp (tendsto_dyadicFloor_witness (min t (τ ω))))

/-- Equal stopped radius laws `P₁.map (τ₁, R₁(· ∧ τ₁)) = P₂.map (τ₂, R₂(· ∧ τ₂))` push forward
along `r ↦ sphereClosedCapCompact x r` (with respect to any Borel `MeasurableSpace` on
`NonemptyCompacts (RoundSphere n)`) to equal stopped compact-cap trajectory laws. -/
theorem map_stopped_sphereClosedCapCompact_eq {n : ℕ}
    [MeasurableSpace (TopologicalSpace.NonemptyCompacts (RoundSphere n))]
    [BorelSpace (TopologicalSpace.NonemptyCompacts (RoundSphere n))]
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {τ₁ : Ω₁ → ℝ≥0} {R₁ : ℝ≥0 → Ω₁ → ℝ} {τ₂ : Ω₂ → ℝ≥0} {R₂ : ℝ≥0 → Ω₂ → ℝ}
    (x : RoundSphere n)
    (hm₁ : AEMeasurable (fun ω ↦ (τ₁ ω, fun t : ℝ≥0 ↦ R₁ (min t (τ₁ ω)) ω)) P₁)
    (hm₂ : AEMeasurable (fun ω ↦ (τ₂ ω, fun t : ℝ≥0 ↦ R₂ (min t (τ₂ ω)) ω)) P₂)
    (heq : P₁.map (fun ω ↦ (τ₁ ω, fun t : ℝ≥0 ↦ R₁ (min t (τ₁ ω)) ω)) =
      P₂.map (fun ω ↦ (τ₂ ω, fun t : ℝ≥0 ↦ R₂ (min t (τ₂ ω)) ω))) :
    P₁.map (fun ω ↦ (τ₁ ω, fun t : ℝ≥0 ↦ sphereClosedCapCompact x (R₁ (min t (τ₁ ω)) ω))) =
      P₂.map (fun ω ↦ (τ₂ ω, fun t : ℝ≥0 ↦ sphereClosedCapCompact x (R₂ (min t (τ₂ ω)) ω))) := by
  let Φ : ℝ≥0 × (ℝ≥0 → ℝ) → ℝ≥0 × (ℝ≥0 → TopologicalSpace.NonemptyCompacts (RoundSphere n)) :=
    fun p ↦ (p.1, fun t ↦ sphereClosedCapCompact x (p.2 t))
  have hΦ : Measurable Φ := measurable_fst.prodMk (measurable_pi_iff.mpr fun t ↦
    (lipschitzWith_sphereClosedCapCompact x).continuous.measurable.comp
      ((measurable_pi_apply t).comp measurable_snd))
  have h1 := congrArg (Measure.map Φ) heq
  rwa [AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hm₁,
    AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hm₂] at h1

end PaperLib.ProbabilityTheory

end
