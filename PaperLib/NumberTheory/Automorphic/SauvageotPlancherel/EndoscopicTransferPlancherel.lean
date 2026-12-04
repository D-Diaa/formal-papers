module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.BernsteinSmoothTransfer
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.BesselPoincareOrbital
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.PlancherelDensity
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.WhittakerTemperedIsolation

import all PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.PlancherelDensity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Functorial and Endoscopic Spectral Transfer for Sauvageot Plancherel Equidistribution

This module develops the measure-theoretic and spectral transfer theory linking Langlands–Shelstad
orbital test-function transfer `f ↦ f^H` and functorial spectral parameter lifts `ξ : Θ_H → Θ_G` to
François Sauvageot's Plancherel density and continuity-set sandwich principle (*Principe de densité
pour les groupes réductifs*, Compositio Math. 108 (1997), 151–184, §§6–7; J. Arthur, *The Endoscopic
Classification of Representations*, AMS Colloquium Publications 61 (2013), Ch. 2; R. P. Langlands
and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), 219–271). All
results are proved unconditionally under standard Lean axioms.

1. **Topological frontier preimages and pushforward continuity sets**: for any continuous spectral
   transfer `ξ : Θ_H → Θ_G`, `frontier (ξ ⁻¹' Ω) ⊆ ξ ⁻¹' (frontier Ω)` (`frontier_preimage_subset`,
   strengthened to exact equality `frontier_preimage_eq_of_isOpenMap` when `IsOpenMap ξ`). Hence
   `IsContinuitySet (μ_H.map ξ) Ω → IsContinuitySet μ_H (ξ ⁻¹' Ω)`
   (`IsContinuitySet.preimage_of_map`) and, more generally under
   `Measure.AbsolutelyContinuous (μ_H.map ξ) μ_G` or weighted pushforward domination outside a
   `μ_H`-null singular locus `{θ_H | Δ θ_H = 0}`, every `μ_G`-continuity set pulls back to a
   `μ_H`-continuity set.
2. **Langlands–Shelstad endoscopic spectral transfers (`EndoscopicSpectralTransfer`) and pullback
   sandwiches**: bundled ℝ-linear test transfer `transferTest : 𝒜_G →ₗ[ℝ] 𝒜_H` (`f ↦ f^H`),
   continuous spectral lift `spectralMap : Θ_H → Θ_G` (`ξ`), and continuous nonnegative transfer
   weight `transferWeight : Θ_H → ℝ≥0` (`Δ`) intertwined via
   `T_H(f^H)(θ_H) = Δ(θ_H) * T_G(f)(ξ(θ_H))`, closed under identity, transitive endoscopic
   composition `M → H → G`, nonnegative weight scaling, and multi-place tensor products. Under
   `((Δ · μ_H).map ξ) ≤ ENNReal.ofReal C • μ_G`, every `AdmissibleSandwich` on `(Θ_G, μ_G)` pulls
   back to an `AdmissibleSandwich` on `(Θ_H, μ_H)` with `L¹` defect `gap ≤ C * s.gap`.
3. **Endoscopic Sauvageot equidistribution on preimage windows**: asymptotic equidistribution on
   lifted windows `ξ ⁻¹' Ω` purely from trace convergence on transferred test functions `f^H`,
   unweighted measure equidistribution `(ν_H n).real (ξ ⁻¹' Ω) → μ_H.real (ξ ⁻¹' Ω)`, full
   `Θ_H`-weighted equidistribution under properness, and quantitative stable-minus-endoscopic
   asymptotic positivity (`eventually_sub_endoscopic_pos_of_tendsto`).
4. **Multi-place factorizable endoscopic transfer and tempered preimage support**: tensor-product
   endoscopic transfer `EndoscopicSpectralTransfer.tensor` via `BernsteinSmoothTransfer`, product
   preimage continuity sets, tempered Plancherel concentration pullback via
   `WhittakerTemperedIsolation`, and Bessel–endoscopic window isolation via `BesselPoincareOrbital`.
5. **Concrete quadratic base-change / endoscopic fold `ξ(x) = x²` on `ℝ → ℝ` and sharpness**:
   explicit realization on `C_c(ℝ, ℝ)` with discriminant weight `Δ(x) = |x|`, exact Jacobian
   pushforward `(Δ · volume).map (x ↦ x²) = volume.restrict [0, ∞) ≤ 1 • volume`,
   disconnected symmetric preimage equidistribution on `ξ ⁻¹' [1, 4] = [-2, -1] ∪ [1, 2]`, and
   sharpness counterexamples when `AbsolutelyContinuous` or continuity of `ξ` is omitted.

## Main definitions

* `PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.EndoscopicSpectralTransfer`: bundled
  Langlands–Shelstad test-function and spectral transfer `(transferTest, spectralMap,
  transferWeight)` intertwining `transform_G` and `transform_H`.
* `SauvageotPlancherel.EndoscopicSpectralTransfer.id`,
  `SauvageotPlancherel.EndoscopicSpectralTransfer.comp`,
  `SauvageotPlancherel.EndoscopicSpectralTransfer.smulWeight`,
  `SauvageotPlancherel.EndoscopicSpectralTransfer.tensor`: identity, transitive composition, scalar
  weight scaling, and two-place algebraic tensor product of endoscopic spectral transfers.
* `SauvageotPlancherel.EndoscopicSpectralTransfer.weightedMeasure`,
  `SauvageotPlancherel.EndoscopicSpectralTransfer.pullbackTarget`,
  `SauvageotPlancherel.EndoscopicSpectralTransfer.pullbackSandwich`: transfer-weighted Plancherel
  measure `Δ · μ_H`, spectral pullback target, and pullback `AdmissibleSandwich`.
* `SauvageotPlancherel.quadraticFoldMap`, `SauvageotPlancherel.quadraticFoldWeight`,
  `SauvageotPlancherel.quadraticFoldTransferTest`,
  `SauvageotPlancherel.quadraticFoldEndoscopicTransfer`: concrete quadratic base-change / endoscopic
  fold `ξ(x) = x²` on `ℝ → ℝ` with discriminant transfer factor `Δ(x) = |x|`.

## Main results

* `SauvageotPlancherel.frontier_preimage_subset`,
  `SauvageotPlancherel.frontier_preimage_eq_of_isOpenMap`,
  `SauvageotPlancherel.IsContinuitySet.preimage_of_map`,
  `SauvageotPlancherel.IsContinuitySet.preimage_of_map_absolutelyContinuous`: topological boundary
  preimage inclusion and continuity-set pullback under pushforward and absolute continuity.
* `SauvageotPlancherel.EndoscopicSpectralTransfer.gap_pullbackSandwich_le`,
  `SauvageotPlancherel.EndoscopicSpectralTransfer.exists_pullbackSandwich_indicator_continuous`:
  pullback admissible sandwich construction with `L¹` defect bound `gap ≤ C * s.gap` and `ε`-tight
  transferred indicator sandwiches on `ξ ⁻¹' Ω`.
* `SauvageotPlancherel.EndoscopicSpectralTransfer.tendsto_setIntegral_preimage_of_isContinuitySet`,
  `SauvageotPlancherel.EndoscopicSpectralTransfer.tendsto_measureReal_preimage_of_isContinuitySet`,
  `SauvageotPlancherel.eventually_sub_endoscopic_pos_of_tendsto`: endoscopic Sauvageot
  equidistribution on preimage windows and stable-minus-endoscopic asymptotic positivity.
* `SauvageotPlancherel.plancherel_preimage_nonTempered_eq_zero`,
  `SauvageotPlancherel.EndoscopicSpectralTransfer.sauvageot_bessel_preimage_isolation`: functorial
  pullback of tempered Plancherel concentration and Bessel–endoscopic period isolation.
* `SauvageotPlancherel.weightedMeasure_quadraticFold_map_eq_restrict`,
  `SauvageotPlancherel.exists_quadraticFold_endoscopic_equidistribution`,
  `SauvageotPlancherel.not_isContinuitySet_preimage_without_ac`,
  `SauvageotPlancherel.not_frontier_preimage_subset_without_continuous`: exact Jacobian pushforward
  for `ξ(x) = x²`, disconnected preimage equidistribution, and hypothesis-sharpness counterexamples.

## References

* F. Sauvageot, *Principe de densité pour les groupes réductifs*, Compositio Mathematica 108
  (1997), no. 2, 151–184, Sections 6–7, doi:10.1023/A:1000216412619.
* J. Arthur, *The Endoscopic Classification of Representations: Orthogonal and Symplectic Groups*,
  American Mathematical Society Colloquium Publications 61 (2013), Chapter 2,
  ISBN 978-0-8218-4990-3.
* R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Mathematische Annalen
  278 (1987), 219–271, doi:10.1007/BF01458070.
* S. W. Shin, *Automorphic Plancherel density theorem*, Israel Journal of Mathematics 192 (2012),
  no. 1, 83–120, Sections 3–5, doi:10.1007/s11856-012-0018-z.

## Tags

endoscopic transfer, Langlands-Shelstad transfer factor, functoriality, Plancherel density,
continuity set, pushforward measure, Sauvageot sandwich, quadratic base change
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SauvageotPlancherel

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal TensorProduct

/-! ### 1. Functorial Spectral Pushforwards and Preimage Continuity Sets -/

section SpectralPushforwardAndContinuitySets

/-- **Topological Frontier Preimage Inclusion**: for any continuous map `ξ : Θ_H → Θ_G` between
topological spaces and any subset `Ω ⊆ Θ_G`, the boundary of the preimage is contained in the
preimage of the boundary: `frontier (ξ ⁻¹' Ω) ⊆ ξ ⁻¹' (frontier Ω)`. -/
theorem frontier_preimage_subset {Θ_H Θ_G : Type*} [TopologicalSpace Θ_H] [TopologicalSpace Θ_G]
    {ξ : Θ_H → Θ_G} (hξ : Continuous ξ) (Ω : Set Θ_G) :
    frontier (ξ ⁻¹' Ω) ⊆ ξ ⁻¹' (frontier Ω) := by
  have hcl : closure (ξ ⁻¹' Ω) ⊆ ξ ⁻¹' (closure Ω) :=
    closure_minimal (Set.preimage_mono subset_closure) (isClosed_closure.preimage hξ)
  have hint : ξ ⁻¹' (interior Ω) ⊆ interior (ξ ⁻¹' Ω) :=
    interior_maximal (Set.preimage_mono interior_subset) (isOpen_interior.preimage hξ)
  exact fun θ hθ ↦ ⟨hcl hθ.1, fun hi ↦ hθ.2 (hint hi)⟩

/-- **Exact Frontier Preimage Identity for Open Continuous Transfers**: when `ξ : Θ_H → Θ_G` is both
continuous and an open map (`IsOpenMap ξ`, modeling unramified covering projections or coordinate
projections), `frontier (ξ ⁻¹' Ω) = ξ ⁻¹' (frontier Ω)`. -/
theorem frontier_preimage_eq_of_isOpenMap {Θ_H Θ_G : Type*}
    [TopologicalSpace Θ_H] [TopologicalSpace Θ_G]
    {ξ : Θ_H → Θ_G} (hξ : Continuous ξ) (hopen : IsOpenMap ξ) (Ω : Set Θ_G) :
    frontier (ξ ⁻¹' Ω) = ξ ⁻¹' (frontier Ω) := by
  have hcl_eq : ∀ S : Set Θ_G, closure (ξ ⁻¹' S) = ξ ⁻¹' (closure S) := fun S ↦ by
    apply Subset.antisymm
    · exact closure_minimal (Set.preimage_mono subset_closure) (isClosed_closure.preimage hξ)
    · intro θ hθ
      rw [mem_closure_iff]
      intro U hU hθU
      have hξU_open : IsOpen (ξ '' U) := hopen U hU
      have hξθ_mem : ξ θ ∈ ξ '' U := ⟨θ, hθU, rfl⟩
      obtain ⟨y, hy_img, hyS⟩ := mem_closure_iff.mp hθ (ξ '' U) hξU_open hξθ_mem
      rcases hy_img with ⟨x, hxU, rfl⟩
      exact ⟨x, hxU, hyS⟩
  have hint_eq : interior (ξ ⁻¹' Ω) = ξ ⁻¹' (interior Ω) := by
    rw [interior_eq_compl_closure_compl, interior_eq_compl_closure_compl]
    change (closure (ξ ⁻¹' Ωᶜ))ᶜ = ξ ⁻¹' (closure Ωᶜ)ᶜ
    rw [hcl_eq Ωᶜ, preimage_compl]
  rw [frontier, hcl_eq Ω, hint_eq]
  rfl

/-- Any scalar domination `ν ≤ c • μ` (`c : ℝ≥0∞`) implies `Measure.AbsolutelyContinuous ν μ`. -/
theorem absolutelyContinuous_of_le_smul {Θ : Type*} [MeasurableSpace Θ]
    {ν μ : Measure Θ} {c : ℝ≥0∞} (hle : ν ≤ c • μ) :
    ν.AbsolutelyContinuous μ := by
  refine Measure.AbsolutelyContinuous.mk fun S _ hμS ↦ le_antisymm ?_ zero_le
  calc
    ν S ≤ (c • μ) S := hle S
    _ = c * μ S := by rw [smul_apply, smul_eq_mul]
    _ = 0 := by rw [hμS, mul_zero]

/-- Absolute continuity transfers `IsContinuitySet`: if `ν ≪ μ`, every `μ`-continuity set is a
`ν`-continuity set. -/
theorem IsContinuitySet.of_absolutelyContinuous {Θ : Type*} [TopologicalSpace Θ]
    [MeasurableSpace Θ] {ν μ : Measure Θ} {Ω : Set Θ}
    (hac : ν.AbsolutelyContinuous μ) (hΩ : IsContinuitySet μ Ω) :
    IsContinuitySet ν Ω :=
  hac hΩ

/-- **Preimage Continuity Set under `AEMeasurable` Spectral Pushforward**: if `ξ : Θ_H → Θ_G` is
continuous and `μ_H`-a.e. measurable on `[OpensMeasurableSpace Θ_G]`, then every
`(μ_H.map ξ)`-continuity set `Ω ⊆ Θ_G` pulls back to a `μ_H`-continuity set `ξ ⁻¹' Ω`. -/
theorem IsContinuitySet.preimage_of_map_aemeasurable {Θ_H Θ_G : Type*}
    [TopologicalSpace Θ_H] [MeasurableSpace Θ_H]
    [TopologicalSpace Θ_G] [MeasurableSpace Θ_G] [OpensMeasurableSpace Θ_G]
    {μ_H : Measure Θ_H} {ξ : Θ_H → Θ_G} (hξ : Continuous ξ) (hξ_meas : AEMeasurable ξ μ_H)
    {Ω : Set Θ_G} (hΩ : IsContinuitySet (μ_H.map ξ) Ω) :
    IsContinuitySet μ_H (ξ ⁻¹' Ω) := by
  rw [isContinuitySet_iff] at hΩ ⊢
  have hmap : (μ_H.map ξ) (frontier Ω) = μ_H (ξ ⁻¹' (frontier Ω)) :=
    Measure.map_apply_of_aemeasurable hξ_meas isClosed_frontier.measurableSet
  rw [hmap] at hΩ
  exact measure_mono_null (frontier_preimage_subset hξ Ω) hΩ

/-- **Preimage Continuity Set under Continuous Pushforward on Topological Borel Spaces**: for any
continuous spectral transfer `ξ : Θ_H → Θ_G` with `[OpensMeasurableSpace Θ_H] [BorelSpace Θ_G]`,
`IsContinuitySet (μ_H.map ξ) Ω` implies `IsContinuitySet μ_H (ξ ⁻¹' Ω)`. -/
theorem IsContinuitySet.preimage_of_map {Θ_H Θ_G : Type*}
    [TopologicalSpace Θ_H] [MeasurableSpace Θ_H] [OpensMeasurableSpace Θ_H]
    [TopologicalSpace Θ_G] [MeasurableSpace Θ_G] [BorelSpace Θ_G]
    {μ_H : Measure Θ_H} {ξ : Θ_H → Θ_G} (hξ : Continuous ξ)
    {Ω : Set Θ_G} (hΩ : IsContinuitySet (μ_H.map ξ) Ω) :
    IsContinuitySet μ_H (ξ ⁻¹' Ω) :=
  hΩ.preimage_of_map_aemeasurable hξ hξ.measurable.aemeasurable

/-- **Functorial Continuity-Set Pullback under Pushforward Absolute Continuity**: whenever
`ξ : Θ_H → Θ_G` is continuous and `(μ_H.map ξ).AbsolutelyContinuous μ_G`, every `μ_G`-continuity set
`Ω ⊆ Θ_G` pulls back to a `μ_H`-continuity set `ξ ⁻¹' Ω ⊆ Θ_H`. -/
theorem IsContinuitySet.preimage_of_map_absolutelyContinuous {Θ_H Θ_G : Type*}
    [TopologicalSpace Θ_H] [MeasurableSpace Θ_H] [OpensMeasurableSpace Θ_H]
    [TopologicalSpace Θ_G] [MeasurableSpace Θ_G] [BorelSpace Θ_G]
    {μ_H : Measure Θ_H} {μ_G : Measure Θ_G} {ξ : Θ_H → Θ_G}
    (hξ : Continuous ξ) (hac : (μ_H.map ξ).AbsolutelyContinuous μ_G)
    {Ω : Set Θ_G} (hΩ : IsContinuitySet μ_G Ω) :
    IsContinuitySet μ_H (ξ ⁻¹' Ω) :=
  (hΩ.of_absolutelyContinuous hac).preimage_of_map hξ

/-- **Continuity-Set Pullback under Scalar Pushforward Domination**: if `ξ : Θ_H → Θ_G` is
continuous and `μ_H.map ξ ≤ c • μ_G`, then `IsContinuitySet μ_G Ω` implies
`IsContinuitySet μ_H (ξ ⁻¹' Ω)`. -/
theorem IsContinuitySet.preimage_of_map_le_smul {Θ_H Θ_G : Type*}
    [TopologicalSpace Θ_H] [MeasurableSpace Θ_H] [OpensMeasurableSpace Θ_H]
    [TopologicalSpace Θ_G] [MeasurableSpace Θ_G] [BorelSpace Θ_G]
    {μ_H : Measure Θ_H} {μ_G : Measure Θ_G} {ξ : Θ_H → Θ_G}
    (hξ : Continuous ξ) {c : ℝ≥0∞} (hle : μ_H.map ξ ≤ c • μ_G)
    {Ω : Set Θ_G} (hΩ : IsContinuitySet μ_G Ω) :
    IsContinuitySet μ_H (ξ ⁻¹' Ω) :=
  hΩ.preimage_of_map_absolutelyContinuous hξ (absolutelyContinuous_of_le_smul hle)

/-- Pushforward preservation of `Measure.AbsolutelyContinuous` under a measurable map `ξ`. -/
theorem absolutelyContinuous_map_of_measurable {Θ_H Θ_G : Type*}
    [MeasurableSpace Θ_H] [MeasurableSpace Θ_G] {μ₁ μ₂ : Measure Θ_H}
    {ξ : Θ_H → Θ_G} (hξ : Measurable ξ) (hac : μ₁.AbsolutelyContinuous μ₂) :
    (μ₁.map ξ).AbsolutelyContinuous (μ₂.map ξ) := by
  refine Measure.AbsolutelyContinuous.mk fun T hT hμ₂T ↦ ?_
  rw [Measure.map_apply hξ hT] at hμ₂T ⊢
  exact hac hμ₂T

/-- **Singular-Locus Absolute Continuity Recovery**: if a nonnegative measurable transfer weight
`Δ : Θ_H → ℝ≥0` vanishes only on a `μ_H`-null singular locus (`μ_H {θ | Δ θ = 0} = 0`), then `μ_H`
is absolutely continuous with respect to `μ_H.withDensity (fun θ ↦ (Δ θ : ℝ≥0∞))`. -/
theorem absolutelyContinuous_of_withDensity_zero_null {Θ_H : Type*} [MeasurableSpace Θ_H]
    {μ_H : Measure Θ_H} {Δ : Θ_H → ℝ≥0} (hΔ : Measurable Δ)
    (hnull : μ_H {θ : Θ_H | Δ θ = 0} = 0) :
    μ_H.AbsolutelyContinuous (μ_H.withDensity fun θ ↦ (Δ θ : ℝ≥0∞)) := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hwdS ↦ ?_
  rw [withDensity_apply _ hS] at hwdS
  have hΔ_enn : Measurable fun θ : Θ_H ↦ (Δ θ : ℝ≥0∞) := hΔ.coe_nnreal_ennreal
  have hae_zero : (fun θ : Θ_H ↦ (Δ θ : ℝ≥0∞)) =ᵐ[μ_H.restrict S] 0 :=
    (lintegral_eq_zero_iff hΔ_enn).mp hwdS
  have hrest_null : μ_H (S ∩ {θ : Θ_H | Δ θ ≠ 0}) = 0 := by
    have hae' : {θ : Θ_H | ¬ (Δ θ : ℝ≥0∞) = 0} = {θ : Θ_H | Δ θ ≠ 0} := by
      ext θ
      simp only [Set.mem_ofPred_eq, ENNReal.coe_eq_zero]
    have h0 := ae_iff.mp hae_zero
    change (μ_H.restrict S) {θ : Θ_H | ¬ (Δ θ : ℝ≥0∞) = 0} = 0 at h0
    rwa [hae', Measure.restrict_apply' hS, Set.inter_comm] at h0
  have hsub : S ⊆ (S ∩ {θ : Θ_H | Δ θ ≠ 0}) ∪ {θ : Θ_H | Δ θ = 0} := fun θ hθS ↦ by
    by_cases h0 : Δ θ = 0
    · exact Or.inr h0
    · exact Or.inl ⟨hθS, h0⟩
  exact measure_mono_null hsub (measure_union_null hrest_null hnull)

end SpectralPushforwardAndContinuitySets

/-! ### 2. Langlands–Shelstad Endoscopic Spectral Transfers and Pullback Sandwiches -/

section EndoscopicSpectralTransferAndPullback

/-- **Langlands–Shelstad Endoscopic Spectral Transfer**: couples an ℝ-linear geometric test-function
transfer `transferTest : 𝒜_G →ₗ[ℝ] 𝒜_H` (`f ↦ f^H`), a continuous functorial spectral parameter map
`spectralMap : Θ_H → Θ_G` (`ξ`), and a continuous nonnegative transfer-factor weight
`transferWeight : Θ_H → ℝ≥0` (`Δ`) intertwined via
`transform_H (transferTest f) θ_H = transferWeight θ_H * transform_G f (spectralMap θ_H)`. -/
@[ext]
structure EndoscopicSpectralTransfer {𝒜_G 𝒜_H Θ_G Θ_H : Type*}
    [AddCommGroup 𝒜_G] [Module ℝ 𝒜_G] [AddCommGroup 𝒜_H] [Module ℝ 𝒜_H]
    [TopologicalSpace Θ_G] [TopologicalSpace Θ_H]
    (transform_G : 𝒜_G →ₗ[ℝ] (Θ_G → ℝ)) (transform_H : 𝒜_H →ₗ[ℝ] (Θ_H → ℝ)) where
  /-- Geometric Langlands–Shelstad orbital test-function transfer `f ↦ f^H`. -/
  transferTest : 𝒜_G →ₗ[ℝ] 𝒜_H
  /-- Continuous functorial/endoscopic spectral parameter lift `ξ : Θ_H → Θ_G`. -/
  spectralMap : Θ_H → Θ_G
  /-- Continuity of the spectral parameter map `ξ : Θ_H → Θ_G`. -/
  continuous_spectralMap : Continuous spectralMap
  /-- Nonnegative spectral transfer-factor weight `Δ : Θ_H → ℝ≥0`. -/
  transferWeight : Θ_H → ℝ≥0
  /-- Continuity of the nonnegative spectral transfer-factor weight `Δ`. -/
  continuous_transferWeight : Continuous transferWeight
  /-- Pointwise spectral trace/character intertwining relation
  `T_H(f^H)(θ_H) = Δ(θ_H) * T_G(f)(ξ(θ_H))`. -/
  intertwines : ∀ (f : 𝒜_G) (θ_H : Θ_H),
    transform_H (transferTest f) θ_H =
      (transferWeight θ_H : ℝ) * transform_G f (spectralMap θ_H)

namespace EndoscopicSpectralTransfer

section BasicAlgebra

variable {𝒜_G 𝒜_H 𝒜_M Θ_G Θ_H Θ_M : Type*}
  [AddCommGroup 𝒜_G] [Module ℝ 𝒜_G]
  [AddCommGroup 𝒜_H] [Module ℝ 𝒜_H]
  [AddCommGroup 𝒜_M] [Module ℝ 𝒜_M]
  [TopologicalSpace Θ_G] [TopologicalSpace Θ_H] [TopologicalSpace Θ_M]
  {transform_G : 𝒜_G →ₗ[ℝ] (Θ_G → ℝ)}
  {transform_H : 𝒜_H →ₗ[ℝ] (Θ_H → ℝ)}
  {transform_M : 𝒜_M →ₗ[ℝ] (Θ_M → ℝ)}

/-- Continuity of the real-valued transfer weight `θ_H ↦ (E.transferWeight θ_H : ℝ)`. -/
@[fun_prop]
theorem continuous_coe_transferWeight (E : EndoscopicSpectralTransfer transform_G transform_H) :
    Continuous fun θ_H : Θ_H ↦ (E.transferWeight θ_H : ℝ) :=
  NNReal.continuous_coe.comp E.continuous_transferWeight

/-- Borel measurability of `E.spectralMap` on topological Borel spaces. -/
@[fun_prop]
theorem measurable_spectralMap [MeasurableSpace Θ_G] [BorelSpace Θ_G]
    [MeasurableSpace Θ_H] [OpensMeasurableSpace Θ_H]
    (E : EndoscopicSpectralTransfer transform_G transform_H) :
    Measurable E.spectralMap :=
  E.continuous_spectralMap.measurable

/-- Borel measurability of `E.transferWeight` on `[OpensMeasurableSpace Θ_H]`. -/
@[fun_prop]
theorem measurable_transferWeight [MeasurableSpace Θ_H] [OpensMeasurableSpace Θ_H]
    (E : EndoscopicSpectralTransfer transform_G transform_H) :
    Measurable E.transferWeight :=
  E.continuous_transferWeight.measurable

/-- Identity endoscopic spectral transfer on `(𝒜_G, Θ_G)` with `f^G = f`, `ξ = id`, and `Δ = 1`. -/
@[expose, simps]
def id (transform_G : 𝒜_G →ₗ[ℝ] (Θ_G → ℝ)) :
    EndoscopicSpectralTransfer transform_G transform_G where
  transferTest := LinearMap.id
  spectralMap := _root_.id
  continuous_spectralMap := continuous_id
  transferWeight := 1
  continuous_transferWeight := continuous_const
  intertwines f θ := by simp only [LinearMap.id_apply, Pi.one_apply, NNReal.coe_one, one_mul, id_eq]

/-- **Transitive Composition of Endoscopic Spectral Transfers (`M → H → G`)** (Arthur 2013, Ch. 2):
composing `E_GH : EndoscopicSpectralTransfer transform_G transform_H` with
`E_HM : EndoscopicSpectralTransfer transform_H transform_M` yields the composite transfer
`f ↦ (f^H)^M` along `ξ_{GH} ∘ ξ_{HM}` with product transfer factor
`Δ_{HM}(θ_M) * Δ_{GH}(ξ_{HM}(θ_M))`. -/
@[expose, simps]
def comp (E_HM : EndoscopicSpectralTransfer transform_H transform_M)
    (E_GH : EndoscopicSpectralTransfer transform_G transform_H) :
    EndoscopicSpectralTransfer transform_G transform_M where
  transferTest := E_HM.transferTest.comp E_GH.transferTest
  spectralMap := E_GH.spectralMap ∘ E_HM.spectralMap
  continuous_spectralMap := E_GH.continuous_spectralMap.comp E_HM.continuous_spectralMap
  transferWeight θ_M := E_HM.transferWeight θ_M * E_GH.transferWeight (E_HM.spectralMap θ_M)
  continuous_transferWeight :=
    E_HM.continuous_transferWeight.mul
      (E_GH.continuous_transferWeight.comp E_HM.continuous_spectralMap)
  intertwines f θ_M := by
    simp only [LinearMap.comp_apply, Function.comp_apply, NNReal.coe_mul]
    rw [E_HM.intertwines (E_GH.transferTest f) θ_M, E_GH.intertwines f (E_HM.spectralMap θ_M),
      mul_assoc]

/-- Nonnegative scalar rescaling `(c • f^H, ξ, c • Δ)` of an endoscopic spectral transfer. -/
@[expose, simps]
def smulWeight (c : ℝ≥0) (E : EndoscopicSpectralTransfer transform_G transform_H) :
    EndoscopicSpectralTransfer transform_G transform_H where
  transferTest := (c : ℝ) • E.transferTest
  spectralMap := E.spectralMap
  continuous_spectralMap := E.continuous_spectralMap
  transferWeight := c • E.transferWeight
  continuous_transferWeight := continuous_const.mul E.continuous_transferWeight
  intertwines f θ_H := by
    simp only [LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    rw [E.intertwines f θ_H, mul_assoc]

/-- Right identity law `E.comp (id transform_G) = E` for endoscopic transfer composition. -/
@[simp]
theorem comp_id (E : EndoscopicSpectralTransfer transform_G transform_H) :
    E.comp (id transform_G) = E :=
  EndoscopicSpectralTransfer.ext (LinearMap.ext fun _ ↦ rfl) rfl (funext fun _ ↦ mul_one _)

/-- Unit weight rescaling law `E.smulWeight 1 = E` for endoscopic spectral transfers. -/
@[simp]
theorem one_smulWeight (E : EndoscopicSpectralTransfer transform_G transform_H) :
    E.smulWeight 1 = E :=
  EndoscopicSpectralTransfer.ext (LinearMap.ext fun f ↦ by simp [smulWeight]) rfl
    (funext fun _ ↦ one_mul _)

/-- Spectral pullback target `(E.pullbackTarget g)(θ_H) = Δ(θ_H) * g(ξ(θ_H))` on `Θ_H` associated to
a target function `g : Θ_G → ℝ`. -/
@[expose]
def pullbackTarget (E : EndoscopicSpectralTransfer transform_G transform_H)
    (g : Θ_G → ℝ) (θ_H : Θ_H) : ℝ :=
  (E.transferWeight θ_H : ℝ) * g (E.spectralMap θ_H)

/-- On any weighted indicator `Ω.indicator w` on `Θ_G`, `E.pullbackTarget (Ω.indicator w)` coincides
with the preimage indicator `(ξ ⁻¹' Ω).indicator (θ_H ↦ Δ(θ_H) * w(ξ(θ_H)))`. -/
theorem pullbackTarget_indicator (E : EndoscopicSpectralTransfer transform_G transform_H)
    (Ω : Set Θ_G) (w : Θ_G → ℝ) :
    E.pullbackTarget (Ω.indicator w) =
      (E.spectralMap ⁻¹' Ω).indicator
        (fun θ_H ↦ (E.transferWeight θ_H : ℝ) * w (E.spectralMap θ_H)) := by
  ext θ_H
  by_cases hθ : E.spectralMap θ_H ∈ Ω
  · have hmem : θ_H ∈ E.spectralMap ⁻¹' Ω := hθ
    simp only [pullbackTarget, Set.indicator_of_mem hθ, Set.indicator_of_mem hmem]
  · have hnot : θ_H ∉ E.spectralMap ⁻¹' Ω := hθ
    simp only [pullbackTarget, Set.indicator_of_notMem hθ, Set.indicator_of_notMem hnot, mul_zero]

/-- When `E.transferWeight = 1` (unweighted functorial transfer), `E.pullbackTarget (Ω.indicator 1)`
equals the characteristic preimage indicator `(E.spectralMap ⁻¹' Ω).indicator 1`. -/
theorem pullbackTarget_indicator_one_of_weight_one
    (E : EndoscopicSpectralTransfer transform_G transform_H)
    (h1 : E.transferWeight = 1) (Ω : Set Θ_G) :
    E.pullbackTarget (Ω.indicator 1) = (E.spectralMap ⁻¹' Ω).indicator 1 := by
  rw [E.pullbackTarget_indicator Ω 1]
  congr 1
  ext θ_H
  simp only [h1, Pi.one_apply, NNReal.coe_one, mul_one]

end BasicAlgebra

section WeightedMeasureAndPullbackSandwich

variable {𝒜_G 𝒜_H Θ_G Θ_H : Type*}
  [AddCommGroup 𝒜_G] [Module ℝ 𝒜_G] [AddCommGroup 𝒜_H] [Module ℝ 𝒜_H]
  [TopologicalSpace Θ_G] [MeasurableSpace Θ_G] [BorelSpace Θ_G]
  [TopologicalSpace Θ_H] [MeasurableSpace Θ_H] [OpensMeasurableSpace Θ_H]
  {transform_G : 𝒜_G →ₗ[ℝ] (Θ_G → ℝ)} {transform_H : 𝒜_H →ₗ[ℝ] (Θ_H → ℝ)}

omit [MeasurableSpace Θ_G] [BorelSpace Θ_G] in
/-- The transfer-factor-weighted Plancherel measure `Δ · μ_H` on `Θ_H`, defined via
`μ_H.withDensity (fun θ_H ↦ (E.transferWeight θ_H : ℝ≥0∞))`. -/
noncomputable def weightedMeasure (E : EndoscopicSpectralTransfer transform_G transform_H)
    (μ_H : Measure Θ_H) : Measure Θ_H :=
  μ_H.withDensity fun θ_H ↦ (E.transferWeight θ_H : ℝ≥0∞)

omit [MeasurableSpace Θ_G] [BorelSpace Θ_G] [OpensMeasurableSpace Θ_H] in
/-- When `E.transferWeight = 1`, `E.weightedMeasure μ_H = μ_H`. -/
@[simp]
theorem weightedMeasure_of_weight_one (E : EndoscopicSpectralTransfer transform_G transform_H)
    (h1 : E.transferWeight = 1) (μ_H : Measure Θ_H) :
    E.weightedMeasure μ_H = μ_H := by
  unfold weightedMeasure
  have hfun : (fun θ_H : Θ_H ↦ (E.transferWeight θ_H : ℝ≥0∞)) = 1 :=
    funext fun θ_H ↦ by simp only [h1, Pi.one_apply, ENNReal.coe_one]
  rw [hfun, withDensity_one]

omit [MeasurableSpace Θ_G] [BorelSpace Θ_G] in
/-- Integrating `h : Θ_H → ℝ` against `E.weightedMeasure μ_H` yields `∫ Δ(θ_H) * h(θ_H) dμ_H`. -/
theorem integral_weightedMeasure (E : EndoscopicSpectralTransfer transform_G transform_H)
    (μ_H : Measure Θ_H) (h : Θ_H → ℝ) :
    (∫ θ_H, h θ_H ∂E.weightedMeasure μ_H) =
      ∫ θ_H, (E.transferWeight θ_H : ℝ) * h θ_H ∂μ_H := by
  unfold weightedMeasure
  rw [integral_withDensity_eq_integral_smul E.measurable_transferWeight]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ NNReal.smul_def _ _)

omit [MeasurableSpace Θ_G] [BorelSpace Θ_G] in
/-- Set integral against `E.weightedMeasure μ_H` over any measurable window `S ⊆ Θ_H`. -/
theorem setIntegral_weightedMeasure (E : EndoscopicSpectralTransfer transform_G transform_H)
    (μ_H : Measure Θ_H) {S : Set Θ_H} (hS : MeasurableSet S) (h : Θ_H → ℝ) :
    (∫ θ_H in S, h θ_H ∂E.weightedMeasure μ_H) =
      ∫ θ_H in S, (E.transferWeight θ_H : ℝ) * h θ_H ∂μ_H := by
  unfold weightedMeasure
  rw [setIntegral_withDensity_eq_setIntegral_smul E.measurable_transferWeight h hS]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ NNReal.smul_def _ _)

/-- On any measurable `Ω ⊆ Θ_G`, the real pushforward measure
`((E.weightedMeasure μ_H).map E.spectralMap).real Ω` equals `∫_{ξ ⁻¹' Ω} Δ(θ_H) dμ_H`. -/
theorem measureReal_map_weightedMeasure (E : EndoscopicSpectralTransfer transform_G transform_H)
    (μ_H : Measure Θ_H) {Ω : Set Θ_G} (hΩ : MeasurableSet Ω) :
    ((E.weightedMeasure μ_H).map E.spectralMap).real Ω =
      ∫ θ_H in E.spectralMap ⁻¹' Ω, (E.transferWeight θ_H : ℝ) ∂μ_H := by
  have hpre_meas : MeasurableSet (E.spectralMap ⁻¹' Ω) := E.measurable_spectralMap hΩ
  rw [map_measureReal_apply E.measurable_spectralMap hΩ,
    ← integral_indicator_one hpre_meas, E.integral_weightedMeasure μ_H,
    ← integral_indicator hpre_meas]
  refine integral_congr_ae (Eventually.of_forall fun θ_H ↦ ?_)
  by_cases hθ : θ_H ∈ E.spectralMap ⁻¹' Ω
  · simp only [Set.indicator_of_mem hθ, Pi.one_apply, mul_one]
  · simp only [Set.indicator_of_notMem hθ, mul_zero]

/-- If `(E.weightedMeasure μ_H).map E.spectralMap ≤ c • μ_G` and the singular locus
`{θ_H | E.transferWeight θ_H = 0}` is `μ_H`-null, then `(μ_H.map E.spectralMap) ≪ μ_G` and every
`μ_G`-continuity set pulls back to a `μ_H`-continuity set. -/
theorem absolutelyContinuous_map_of_weightedMeasure_le_smul
    (E : EndoscopicSpectralTransfer transform_G transform_H)
    {μ_H : Measure Θ_H} {μ_G : Measure Θ_G} {c : ℝ≥0∞}
    (hdom : (E.weightedMeasure μ_H).map E.spectralMap ≤ c • μ_G)
    (hnull : μ_H {θ_H : Θ_H | E.transferWeight θ_H = 0} = 0) :
    (μ_H.map E.spectralMap).AbsolutelyContinuous μ_G := by
  have hac₁ : (μ_H.map E.spectralMap).AbsolutelyContinuous
      ((E.weightedMeasure μ_H).map E.spectralMap) :=
    absolutelyContinuous_map_of_measurable E.measurable_spectralMap
      (absolutelyContinuous_of_withDensity_zero_null E.measurable_transferWeight hnull)
  exact hac₁.trans (absolutelyContinuous_of_le_smul hdom)

/-- Continuity-set pullback under weighted endoscopic pushforward domination outside a `μ_H`-null
singular locus `{θ_H | Δ θ_H = 0}`. -/
theorem isContinuitySet_preimage_of_weightedMeasure_le_smul
    (E : EndoscopicSpectralTransfer transform_G transform_H)
    {μ_H : Measure Θ_H} {μ_G : Measure Θ_G} {c : ℝ≥0∞}
    (hdom : (E.weightedMeasure μ_H).map E.spectralMap ≤ c • μ_G)
    (hnull : μ_H {θ_H : Θ_H | E.transferWeight θ_H = 0} = 0)
    {Ω : Set Θ_G} (hΩ : IsContinuitySet μ_G Ω) :
    IsContinuitySet μ_H (E.spectralMap ⁻¹' Ω) :=
  hΩ.preimage_of_map_absolutelyContinuous E.continuous_spectralMap
    (E.absolutelyContinuous_map_of_weightedMeasure_le_smul hdom hnull)

/-- **Endoscopic Spectral Integrability Transfer**: under
`(E.weightedMeasure μ_H).map E.spectralMap ≤ ENNReal.ofReal C • μ_G`, every `μ_G`-integrable
spectral transform `transform_G f` transfers to a `μ_H`-integrable spectral transform
`transform_H (E.transferTest f)`. -/
theorem integrable_transferTest (E : EndoscopicSpectralTransfer transform_G transform_H)
    {μ_G : Measure Θ_G} {μ_H : Measure Θ_H} {C : ℝ}
    (hdom : (E.weightedMeasure μ_H).map E.spectralMap ≤ ENNReal.ofReal C • μ_G)
    {f : 𝒜_G} (hf : Integrable (transform_G f) μ_G) :
    Integrable (transform_H (E.transferTest f)) μ_H := by
  have hmap_int : Integrable (transform_G f) ((E.weightedMeasure μ_H).map E.spectralMap) :=
    (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hdom
  have hcomp_int : Integrable (transform_G f ∘ E.spectralMap) (E.weightedMeasure μ_H) :=
    hmap_int.comp_measurable E.measurable_spectralMap
  unfold weightedMeasure at hcomp_int
  rw [integrable_withDensity_iff_integrable_smul E.measurable_transferWeight] at hcomp_int
  refine hcomp_int.congr (Eventually.of_forall fun θ_H ↦ ?_)
  change E.transferWeight θ_H • transform_G f (E.spectralMap θ_H) =
    transform_H (E.transferTest f) θ_H
  rw [E.intertwines f θ_H, NNReal.smul_def, smul_eq_mul]

/-- **Spectral Pushforward Integral Identity**: for any `f ∈ 𝒜_G` whose transform `transform_G f`
is integrable against `(E.weightedMeasure μ_H).map E.spectralMap`, integrating `T_H(f^H)` over
`μ_H` equals integrating `T_G(f)` over `(E.weightedMeasure μ_H).map E.spectralMap`. -/
theorem integral_transferTest_eq_integral_map
    (E : EndoscopicSpectralTransfer transform_G transform_H)
    (μ_H : Measure Θ_H) {f : 𝒜_G}
    (hf_meas : AEStronglyMeasurable (transform_G f) ((E.weightedMeasure μ_H).map E.spectralMap)) :
    (∫ θ_H, transform_H (E.transferTest f) θ_H ∂μ_H) =
      ∫ θ_G, transform_G f θ_G ∂((E.weightedMeasure μ_H).map E.spectralMap) := by
  have hfun : transform_H (E.transferTest f) =
      fun θ_H ↦ (E.transferWeight θ_H : ℝ) * transform_G f (E.spectralMap θ_H) :=
    funext fun θ_H ↦ E.intertwines f θ_H
  rw [hfun, ← E.integral_weightedMeasure μ_H,
    integral_map E.measurable_spectralMap.aemeasurable hf_meas]

/-- **Pullback Admissible Sandwich Construction**: under
`(E.weightedMeasure μ_H).map E.spectralMap ≤ ENNReal.ofReal C • μ_G`, every admissible sandwich
`s : AdmissibleSandwich transform_G μ_G g` pulls back via `(s.lower^H, s.upper^H)` to an admissible
sandwich on `(Θ_H, μ_H)` for `E.pullbackTarget g`. -/
@[expose, simps]
def pullbackSandwich (E : EndoscopicSpectralTransfer transform_G transform_H)
    {μ_G : Measure Θ_G} {μ_H : Measure Θ_H} {C : ℝ}
    (hdom : (E.weightedMeasure μ_H).map E.spectralMap ≤ ENNReal.ofReal C • μ_G)
    {g : Θ_G → ℝ} (s : AdmissibleSandwich transform_G μ_G g) :
    AdmissibleSandwich transform_H μ_H (E.pullbackTarget g) where
  lower := E.transferTest s.lower
  upper := E.transferTest s.upper
  lower_le θ_H := by
    rw [E.intertwines s.lower θ_H, pullbackTarget]
    exact mul_le_mul_of_nonneg_left (s.lower_le (E.spectralMap θ_H))
      (E.transferWeight θ_H).coe_nonneg
  le_upper θ_H := by
    rw [E.intertwines s.upper θ_H, pullbackTarget]
    exact mul_le_mul_of_nonneg_left (s.le_upper (E.spectralMap θ_H))
      (E.transferWeight θ_H).coe_nonneg
  integrable_lower := E.integrable_transferTest hdom s.integrable_lower
  integrable_upper := E.integrable_transferTest hdom s.integrable_upper

/-- **Quantitative `L¹` Defect Bound for Endoscopic Pullback Sandwiches**: whenever `0 ≤ C` and
`(E.weightedMeasure μ_H).map E.spectralMap ≤ ENNReal.ofReal C • μ_G`, the `L¹(μ_H)` gap of
`E.pullbackSandwich hdom s` is bounded above by `C * s.gap`. -/
theorem gap_pullbackSandwich_le (E : EndoscopicSpectralTransfer transform_G transform_H)
    {μ_G : Measure Θ_G} {μ_H : Measure Θ_H} {C : ℝ} (hC : 0 ≤ C)
    (hdom : (E.weightedMeasure μ_H).map E.spectralMap ≤ ENNReal.ofReal C • μ_G)
    {g : Θ_G → ℝ} (s : AdmissibleSandwich transform_G μ_G g) :
    (E.pullbackSandwich hdom s).gap ≤ C * s.gap := by
  let s_H := E.pullbackSandwich hdom s
  let d_G : Θ_G → ℝ := fun θ_G ↦ transform_G s.upper θ_G - transform_G s.lower θ_G
  have hd_smul_int : Integrable d_G (ENNReal.ofReal C • μ_G) :=
    s.integrable_sub.smul_measure ENNReal.ofReal_ne_top
  have hd_map_meas : AEStronglyMeasurable d_G ((E.weightedMeasure μ_H).map E.spectralMap) :=
    hd_smul_int.aestronglyMeasurable.mono_measure hdom
  have hfun : (fun θ_H ↦ transform_H s_H.upper θ_H - transform_H s_H.lower θ_H) =
      fun θ_H ↦ (E.transferWeight θ_H : ℝ) * d_G (E.spectralMap θ_H) := by
    ext θ_H
    simp only [s_H, pullbackSandwich_upper, pullbackSandwich_lower, d_G]
    rw [E.intertwines s.upper θ_H, E.intertwines s.lower θ_H, mul_sub]
  have heq_map : s_H.gap = ∫ θ_G, d_G θ_G ∂((E.weightedMeasure μ_H).map E.spectralMap) := by
    rw [s_H.gap_eq_sub, ← integral_sub s_H.integrable_upper s_H.integrable_lower, hfun,
      ← E.integral_weightedMeasure μ_H,
      integral_map E.measurable_spectralMap.aemeasurable hd_map_meas]
  calc
    s_H.gap = ∫ θ_G, d_G θ_G ∂((E.weightedMeasure μ_H).map E.spectralMap) := heq_map
    _ ≤ ∫ θ_G, d_G θ_G ∂(ENNReal.ofReal C • μ_G) :=
        integral_mono_measure hdom (Eventually.of_forall s.transform_sub_nonneg) hd_smul_int
    _ = C * s.gap := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul,
          s.gap_eq_sub, ← integral_sub s.integrable_upper s.integrable_lower]

end WeightedMeasureAndPullbackSandwich

end EndoscopicSpectralTransfer

end EndoscopicSpectralTransferAndPullback

/-! ### 3. Endoscopic Sauvageot Equidistribution on Preimage Windows -/

section EndoscopicPreimageEquidistribution

namespace EndoscopicSpectralTransfer

variable {𝒜_G 𝒜_H Θ_G Θ_H : Type*}
  [AddCommGroup 𝒜_G] [Module ℝ 𝒜_G] [AddCommGroup 𝒜_H] [Module ℝ 𝒜_H]
  [TopologicalSpace Θ_G] [T2Space Θ_G] [LocallyCompactSpace Θ_G]
  [MeasurableSpace Θ_G] [BorelSpace Θ_G]
  [TopologicalSpace Θ_H] [MeasurableSpace Θ_H] [OpensMeasurableSpace Θ_H]
  {transform_G : 𝒜_G →ₗ[ℝ] (Θ_G → ℝ)} {transform_H : 𝒜_H →ₗ[ℝ] (Θ_H → ℝ)}

/-- **Endoscopic Preimage Continuity-Set Sandwich Theorem (Weighted Form)**: if `transform_G` is
`L¹(μ_G)`-sandwich-dense on `(Θ_G, μ_G)` and `(E.weightedMeasure μ_H).map E.spectralMap ≤
ENNReal.ofReal C • μ_G` (`0 ≤ C`), then for every relatively compact `μ_G`-continuity set `Ω ⊆ Θ_G`,
every continuous weight `w : Θ_G → ℝ`, and every `ε > 0`, there exist `f_low, f_upp ∈ 𝒜_G` whose
endoscopic transfers `(f_low^H, f_upp^H)` form an admissible sandwich on `(Θ_H, μ_H)` for
`(ξ ⁻¹' Ω).indicator (θ_H ↦ Δ(θ_H) * w(ξ(θ_H)))` with `gap < ε`. -/
theorem exists_pullbackSandwich_indicator_continuous
    (E : EndoscopicSpectralTransfer transform_G transform_H)
    {μ_G : Measure Θ_G} [IsFiniteMeasureOnCompacts μ_G]
    [μ_G.OuterRegular] [μ_G.InnerRegularCompactLTTop]
    (hdense_G : IsSandwichDense transform_G μ_G)
    {μ_H : Measure Θ_H} {C : ℝ} (hC : 0 ≤ C)
    (hdom : (E.weightedMeasure μ_H).map E.spectralMap ≤ ENNReal.ofReal C • μ_G)
    {Ω : Set Θ_G} (hΩ_compact : IsCompact (closure Ω)) (hΩ_cont : IsContinuitySet μ_G Ω)
    {w : Θ_G → ℝ} (hw : Continuous w) {ε : ℝ} (hε : 0 < ε) :
    ∃ s_G : AdmissibleSandwich transform_G μ_G (Ω.indicator w),
      (E.pullbackSandwich hdom s_G).gap < ε := by
  have hC1_pos : 0 < C + 1 := by linarith
  set δ : ℝ := ε / (C + 1)
  have hδ_pos : 0 < δ := div_pos hε hC1_pos
  obtain ⟨s_G, hs_G⟩ :=
    hdense_G.exists_admissibleSandwich_indicator_continuous hΩ_compact hΩ_cont hw hδ_pos
  refine ⟨s_G, ?_⟩
  have hle₁ := E.gap_pullbackSandwich_le hC hdom s_G
  have hle₂ : C * s_G.gap ≤ (C + 1) * s_G.gap :=
    mul_le_mul_of_nonneg_right (by linarith) s_G.gap_nonneg
  have hlt₃ : (C + 1) * s_G.gap < (C + 1) * δ :=
    mul_lt_mul_of_pos_left hs_G hC1_pos
  have heq : (C + 1) * δ = ε := mul_div_cancel₀ ε hC1_pos.ne'
  linarith [hle₁, hle₂, hlt₃, heq]

/-- Characteristic-weight specialization (`w = 1`) of
`exists_pullbackSandwich_indicator_continuous`. -/
theorem exists_pullbackSandwich_indicator_one
    (E : EndoscopicSpectralTransfer transform_G transform_H)
    {μ_G : Measure Θ_G} [IsFiniteMeasureOnCompacts μ_G]
    [μ_G.OuterRegular] [μ_G.InnerRegularCompactLTTop]
    (hdense_G : IsSandwichDense transform_G μ_G)
    {μ_H : Measure Θ_H} {C : ℝ} (hC : 0 ≤ C)
    (hdom : (E.weightedMeasure μ_H).map E.spectralMap ≤ ENNReal.ofReal C • μ_G)
    {Ω : Set Θ_G} (hΩ_compact : IsCompact (closure Ω)) (hΩ_cont : IsContinuitySet μ_G Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : AdmissibleSandwich transform_H μ_H
        ((E.spectralMap ⁻¹' Ω).indicator (fun θ_H ↦ (E.transferWeight θ_H : ℝ))),
      s.gap < ε := by
  obtain ⟨s_G, hgap⟩ := E.exists_pullbackSandwich_indicator_continuous hdense_G hC hdom
    hΩ_compact hΩ_cont (w := (1 : Θ_G → ℝ)) continuous_const hε
  have htar : E.pullbackTarget (Ω.indicator 1) =
      (E.spectralMap ⁻¹' Ω).indicator (fun θ_H ↦ (E.transferWeight θ_H : ℝ)) := by
    rw [E.pullbackTarget_indicator Ω 1]
    congr 1; ext θ_H; simp only [Pi.one_apply, mul_one]
  let s₀ := E.pullbackSandwich hdom s_G
  exact ⟨{
    lower := s₀.lower
    upper := s₀.upper
    lower_le := fun θ_H ↦ htar ▸ s₀.lower_le θ_H
    le_upper := fun θ_H ↦ htar ▸ s₀.le_upper θ_H
    integrable_lower := s₀.integrable_lower
    integrable_upper := s₀.integrable_upper
  }, hgap⟩

/-- **Endoscopic Sauvageot Equidistribution on Preimage Windows (Transferred-Test Form)**: suppose
`transform_G` is `L¹(μ_G)`-sandwich-dense, `(E.weightedMeasure μ_H).map E.spectralMap ≤
ENNReal.ofReal C • μ_G` (`0 ≤ C`), and a sequence of measures `ν_H : ℕ → Measure Θ_H` converges to
`μ_H` solely along transferred test elements `E.transferTest f` (`f ∈ 𝒜_G` with
`Integrable (transform_G f) μ_G`). Then for every measurable relatively compact `μ_G`-continuity
set `Ω ⊆ Θ_G` and continuous weight `w : Θ_G → ℝ`,
`∫_{ξ ⁻¹' Ω} Δ(θ_H) w(ξ(θ_H)) d(ν_H n) → ∫_{ξ ⁻¹' Ω} Δ(θ_H) w(ξ(θ_H)) dμ_H`. -/
theorem tendsto_setIntegral_preimage_of_isContinuitySet
    (E : EndoscopicSpectralTransfer transform_G transform_H)
    {μ_G : Measure Θ_G} [IsFiniteMeasureOnCompacts μ_G]
    [μ_G.OuterRegular] [μ_G.InnerRegularCompactLTTop]
    (hdense_G : IsSandwichDense transform_G μ_G)
    {μ_H : Measure Θ_H} {C : ℝ} (hC : 0 ≤ C)
    (hdom : (E.weightedMeasure μ_H).map E.spectralMap ≤ ENNReal.ofReal C • μ_G)
    {Ω : Set Θ_G} (hΩ_meas : MeasurableSet Ω) (hΩ_compact : IsCompact (closure Ω))
    (hΩ_cont : IsContinuitySet μ_G Ω) {w : Θ_G → ℝ} (hw : Continuous w)
    {ν_H : ℕ → Measure Θ_H}
    (hint : ∀ f : 𝒜_G, Integrable (transform_G f) μ_G →
      ∀ᶠ n in atTop, Integrable (transform_H (E.transferTest f)) (ν_H n))
    (htrace : ∀ f : 𝒜_G, Integrable (transform_G f) μ_G →
      Tendsto (fun n ↦ ∫ θ_H, transform_H (E.transferTest f) θ_H ∂(ν_H n)) atTop
        (𝓝 (∫ θ_H, transform_H (E.transferTest f) θ_H ∂μ_H))) :
    Tendsto
      (fun n ↦ ∫ θ_H in E.spectralMap ⁻¹' Ω,
        (E.transferWeight θ_H : ℝ) * w (E.spectralMap θ_H) ∂(ν_H n))
      atTop
      (𝓝 (∫ θ_H in E.spectralMap ⁻¹' Ω,
        (E.transferWeight θ_H : ℝ) * w (E.spectralMap θ_H) ∂μ_H)) := by
  have hpre_meas : MeasurableSet (E.spectralMap ⁻¹' Ω) := E.measurable_spectralMap hΩ_meas
  let w_H : Θ_H → ℝ := fun θ_H ↦ (E.transferWeight θ_H : ℝ) * w (E.spectralMap θ_H)
  have hw_H_cont : Continuous w_H :=
    E.continuous_coe_transferWeight.mul (hw.comp E.continuous_spectralMap)
  rw [← integral_indicator hpre_meas, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨s_G, hs_gap⟩ := E.exists_pullbackSandwich_indicator_continuous hdense_G hC hdom
    hΩ_compact hΩ_cont hw hε2
  let s_H₀ := E.pullbackSandwich hdom s_G
  have htar_eq : E.pullbackTarget (Ω.indicator w) = (E.spectralMap ⁻¹' Ω).indicator w_H :=
    E.pullbackTarget_indicator Ω w
  let s_H : AdmissibleSandwich transform_H μ_H ((E.spectralMap ⁻¹' Ω).indicator w_H) :=
    { lower := s_H₀.lower
      upper := s_H₀.upper
      lower_le := fun θ_H ↦ htar_eq ▸ s_H₀.lower_le θ_H
      le_upper := fun θ_H ↦ htar_eq ▸ s_H₀.le_upper θ_H
      integrable_lower := s_H₀.integrable_lower
      integrable_upper := s_H₀.integrable_upper }
  have hs_H_gap : s_H.gap < ε / 2 := hs_gap
  have hg_meas : AEStronglyMeasurable ((E.spectralMap ⁻¹' Ω).indicator w_H) μ_H :=
    hw_H_cont.aestronglyMeasurable.indicator hpre_meas
  have hIl := s_H.integral_lower_le hg_meas
  have hIu := s_H.integral_le_upper hg_meas
  have hgap_sub := s_H.gap_eq_sub
  have hlim_low := Metric.tendsto_nhds.mp (htrace s_G.lower s_G.integrable_lower) (ε / 2) hε2
  have hlim_upp := Metric.tendsto_nhds.mp (htrace s_G.upper s_G.integrable_upper) (ε / 2) hε2
  filter_upwards [hint s_G.lower s_G.integrable_lower, hint s_G.upper s_G.integrable_upper,
    hlim_low, hlim_upp] with n hlow_int hupp_int hlow hupp
  have hbds := setIntegral_bounds_of_admissibleSandwich hpre_meas hw_H_cont.aestronglyMeasurable
    s_H hlow_int hupp_int
  have hlow_eq : s_H.lower = E.transferTest s_G.lower := rfl
  have hupp_eq : s_H.upper = E.transferTest s_G.upper := rfl
  rw [hlow_eq] at hbds hIl hgap_sub
  rw [hupp_eq] at hbds hIu hgap_sub
  rw [Real.dist_eq] at hlow hupp ⊢
  have hlow' := (abs_lt.mp hlow).1
  have hupp' := (abs_lt.mp hupp).2
  change |(∫ θ_H in E.spectralMap ⁻¹' Ω, w_H θ_H ∂(ν_H n)) -
    (∫ θ_H, (E.spectralMap ⁻¹' Ω).indicator w_H θ_H ∂μ_H)| < ε
  refine abs_lt.mpr ⟨?_, ?_⟩ <;>
    linarith [hbds.1, hbds.2, hIl, hIu, hgap_sub, hs_H_gap, hlow', hupp']

/-- **Unweighted Functorial Preimage Measure Equidistribution**: when `E.transferWeight = 1`
(unweighted functorial transfer) and `(μ_H.map E.spectralMap) ≤ ENNReal.ofReal C • μ_G` (`0 ≤ C`),
convergence along transferred test elements `f^H` implies
`(ν_H n).real (E.spectralMap ⁻¹' Ω) → μ_H.real (E.spectralMap ⁻¹' Ω)` on every measurable
relatively compact `μ_G`-continuity set `Ω`. -/
theorem tendsto_measureReal_preimage_of_isContinuitySet
    (E : EndoscopicSpectralTransfer transform_G transform_H)
    (h1 : E.transferWeight = 1)
    {μ_G : Measure Θ_G} [IsFiniteMeasureOnCompacts μ_G]
    [μ_G.OuterRegular] [μ_G.InnerRegularCompactLTTop]
    (hdense_G : IsSandwichDense transform_G μ_G)
    {μ_H : Measure Θ_H} {C : ℝ} (hC : 0 ≤ C)
    (hdom : μ_H.map E.spectralMap ≤ ENNReal.ofReal C • μ_G)
    {Ω : Set Θ_G} (hΩ_meas : MeasurableSet Ω) (hΩ_compact : IsCompact (closure Ω))
    (hΩ_cont : IsContinuitySet μ_G Ω) {ν_H : ℕ → Measure Θ_H}
    (hint : ∀ f : 𝒜_G, Integrable (transform_G f) μ_G →
      ∀ᶠ n in atTop, Integrable (transform_H (E.transferTest f)) (ν_H n))
    (htrace : ∀ f : 𝒜_G, Integrable (transform_G f) μ_G →
      Tendsto (fun n ↦ ∫ θ_H, transform_H (E.transferTest f) θ_H ∂(ν_H n)) atTop
        (𝓝 (∫ θ_H, transform_H (E.transferTest f) θ_H ∂μ_H))) :
    Tendsto (fun n ↦ (ν_H n).real (E.spectralMap ⁻¹' Ω)) atTop
      (𝓝 (μ_H.real (E.spectralMap ⁻¹' Ω))) := by
  have hdom' : (E.weightedMeasure μ_H).map E.spectralMap ≤ ENNReal.ofReal C • μ_G := by
    rwa [E.weightedMeasure_of_weight_one h1 μ_H]
  have h := E.tendsto_setIntegral_preimage_of_isContinuitySet hdense_G hC hdom'
    hΩ_meas hΩ_compact hΩ_cont (w := (1 : Θ_G → ℝ)) continuous_const hint htrace
  have hpre_meas : MeasurableSet (E.spectralMap ⁻¹' Ω) := E.measurable_spectralMap hΩ_meas
  have hfun_one : (fun θ_H : Θ_H ↦ (E.transferWeight θ_H : ℝ) * (1 : Θ_G → ℝ) (E.spectralMap θ_H)) =
      (1 : Θ_H → ℝ) := by
    ext θ_H; simp only [h1, Pi.one_apply, NNReal.coe_one, mul_one]
  have hlhs : (fun n ↦ ∫ θ_H in E.spectralMap ⁻¹' Ω,
        (E.transferWeight θ_H : ℝ) * (1 : Θ_G → ℝ) (E.spectralMap θ_H) ∂(ν_H n)) =
      fun n ↦ (ν_H n).real (E.spectralMap ⁻¹' Ω) := by
    ext n
    rw [hfun_one, ← integral_indicator hpre_meas, integral_indicator_one hpre_meas]
  have hrhs : (∫ θ_H in E.spectralMap ⁻¹' Ω,
        (E.transferWeight θ_H : ℝ) * (1 : Θ_G → ℝ) (E.spectralMap θ_H) ∂μ_H) =
      μ_H.real (E.spectralMap ⁻¹' Ω) := by
    rw [hfun_one, ← integral_indicator hpre_meas, integral_indicator_one hpre_meas]
  rwa [hlhs, hrhs] at h

/-- **Unconditional `C_c(Θ_G, ℝ)` Endoscopic Preimage Equidistribution** (Arthur 2013, Ch. 2;
Sauvageot 1997, §7): for `E : EndoscopicSpectralTransfer (compactlySupportedToFun Θ_G) transform_H`
with `(E.weightedMeasure μ_H).map E.spectralMap ≤ ENNReal.ofReal C • μ_G` (`0 ≤ C`), convergence of
`ν_H n` along transferred test functions `E.transferTest φ` yields preimage equidistribution on
every relatively compact measurable set `Ω ⊆ Θ_G` satisfying `μ_G (frontier Ω) = 0`. -/
theorem tendsto_setIntegral_preimage_compactlySupported
    (E : EndoscopicSpectralTransfer (compactlySupportedToFun Θ_G) transform_H)
    {μ_G : Measure Θ_G} [IsFiniteMeasureOnCompacts μ_G]
    [μ_G.OuterRegular] [μ_G.InnerRegularCompactLTTop]
    {μ_H : Measure Θ_H} {C : ℝ} (hC : 0 ≤ C)
    (hdom : (E.weightedMeasure μ_H).map E.spectralMap ≤ ENNReal.ofReal C • μ_G)
    {Ω : Set Θ_G} (hΩ_meas : MeasurableSet Ω) (hΩ_compact : IsCompact (closure Ω))
    (hΩ_frontier : μ_G (frontier Ω) = 0) {w : Θ_G → ℝ} (hw : Continuous w)
    {ν_H : ℕ → Measure Θ_H}
    (hint : ∀ φ : CompactlySupportedContinuousMap Θ_G ℝ,
      ∀ᶠ n in atTop, Integrable (transform_H (E.transferTest φ)) (ν_H n))
    (htrace : ∀ φ : CompactlySupportedContinuousMap Θ_G ℝ,
      Tendsto (fun n ↦ ∫ θ_H, transform_H (E.transferTest φ) θ_H ∂(ν_H n)) atTop
        (𝓝 (∫ θ_H, transform_H (E.transferTest φ) θ_H ∂μ_H))) :
    Tendsto
      (fun n ↦ ∫ θ_H in E.spectralMap ⁻¹' Ω,
        (E.transferWeight θ_H : ℝ) * w (E.spectralMap θ_H) ∂(ν_H n))
      atTop
      (𝓝 (∫ θ_H in E.spectralMap ⁻¹' Ω,
        (E.transferWeight θ_H : ℝ) * w (E.spectralMap θ_H) ∂μ_H)) :=
  E.tendsto_setIntegral_preimage_of_isContinuitySet (isSandwichDense_compactlySupported μ_G)
    hC hdom hΩ_meas hΩ_compact (isContinuitySet_iff.mpr hΩ_frontier) hw
    (fun φ _ ↦ hint φ) (fun φ _ ↦ htrace φ)

end EndoscopicSpectralTransfer

/-- **Proper Preimage Equidistribution for Arbitrary `Θ_H`-Continuous Weights**: on locally compact
Hausdorff Borel spaces `(Θ_H, μ_H)` and `(Θ_G, μ_G)`, if `ξ : Θ_H → Θ_G` is continuous with
`(μ_H.map ξ).AbsolutelyContinuous μ_G` and `IsCompact (closure (ξ ⁻¹' Ω))` for a measurable
`μ_G`-continuity set `Ω`, then any `L¹(μ_H)`-sandwich-dense transform `transform_H` yields
`∫_{ξ ⁻¹' Ω} w_H d(ν_H n) → ∫_{ξ ⁻¹' Ω} w_H dμ_H` for every `w_H ∈ C(Θ_H, ℝ)`. -/
theorem sauvageot_tendsto_preimage_setIntegral_of_absolutelyContinuous {𝒜_H Θ_H Θ_G : Type*}
    [AddCommGroup 𝒜_H] [Module ℝ 𝒜_H]
    [TopologicalSpace Θ_H] [T2Space Θ_H] [LocallyCompactSpace Θ_H]
    [MeasurableSpace Θ_H] [BorelSpace Θ_H]
    [TopologicalSpace Θ_G] [MeasurableSpace Θ_G] [BorelSpace Θ_G]
    {transform_H : 𝒜_H →ₗ[ℝ] (Θ_H → ℝ)} {μ_H : Measure Θ_H} {μ_G : Measure Θ_G}
    [IsFiniteMeasureOnCompacts μ_H] [μ_H.OuterRegular] [μ_H.InnerRegularCompactLTTop]
    (hdense_H : IsSandwichDense transform_H μ_H)
    {ξ : Θ_H → Θ_G} (hξ : Continuous ξ) (hac : (μ_H.map ξ).AbsolutelyContinuous μ_G)
    {Ω : Set Θ_G} (hΩ_meas : MeasurableSet Ω)
    (hpre_compact : IsCompact (closure (ξ ⁻¹' Ω))) (hΩ_cont : IsContinuitySet μ_G Ω)
    {w_H : Θ_H → ℝ} (hw_H : Continuous w_H) {ν_H : ℕ → Measure Θ_H}
    (hint : ∀ f : 𝒜_H, Integrable (transform_H f) μ_H →
      ∀ᶠ n in atTop, Integrable (transform_H f) (ν_H n))
    (htrace : ∀ f : 𝒜_H, Integrable (transform_H f) μ_H →
      Tendsto (fun n ↦ ∫ θ_H, transform_H f θ_H ∂(ν_H n)) atTop
        (𝓝 (∫ θ_H, transform_H f θ_H ∂μ_H))) :
    Tendsto (fun n ↦ ∫ θ_H in ξ ⁻¹' Ω, w_H θ_H ∂(ν_H n)) atTop
      (𝓝 (∫ θ_H in ξ ⁻¹' Ω, w_H θ_H ∂μ_H)) :=
  sauvageot_tendsto_setIntegral_of_isContinuitySet hdense_H (hξ.measurable hΩ_meas)
    hpre_compact (hΩ_cont.preimage_of_map_absolutelyContinuous hξ hac) hw_H hint htrace

/-- **Asymptotic Stable-Minus-Endoscopic Spectral Mass Positivity**: if
`(ν_G n).real Ω → μ_G.real Ω` and `(ν_H n).real (ξ ⁻¹' Ω) → μ_H.real (ξ ⁻¹' Ω)` on a measurable
window `Ω ⊆ Θ_G` where `c * (μ_H.map ξ).real Ω < μ_G.real Ω`, then eventually
`0 < (ν_G n).real Ω - c * (ν_H n).real (ξ ⁻¹' Ω)`. -/
theorem eventually_sub_endoscopic_pos_of_tendsto {Θ_H Θ_G : Type*}
    [MeasurableSpace Θ_H] [MeasurableSpace Θ_G]
    {μ_H : Measure Θ_H} {μ_G : Measure Θ_G} {ξ : Θ_H → Θ_G} (hξ : Measurable ξ)
    {Ω : Set Θ_G} (hΩ_meas : MeasurableSet Ω) {c : ℝ}
    (hstrict : c * (μ_H.map ξ).real Ω < μ_G.real Ω)
    {ν_G : ℕ → Measure Θ_G} {ν_H : ℕ → Measure Θ_H}
    (hlim_G : Tendsto (fun n ↦ (ν_G n).real Ω) atTop (𝓝 (μ_G.real Ω)))
    (hlim_H : Tendsto (fun n ↦ (ν_H n).real (ξ ⁻¹' Ω)) atTop (𝓝 (μ_H.real (ξ ⁻¹' Ω)))) :
    ∀ᶠ n in atTop, 0 < (ν_G n).real Ω - c * (ν_H n).real (ξ ⁻¹' Ω) := by
  have hmap_eq : (μ_H.map ξ).real Ω = μ_H.real (ξ ⁻¹' Ω) :=
    map_measureReal_apply hξ hΩ_meas
  rw [hmap_eq] at hstrict
  have hdiff_pos : 0 < μ_G.real Ω - c * μ_H.real (ξ ⁻¹' Ω) := sub_pos.mpr hstrict
  have hlim_sub : Tendsto (fun n ↦ (ν_G n).real Ω - c * (ν_H n).real (ξ ⁻¹' Ω)) atTop
      (𝓝 (μ_G.real Ω - c * μ_H.real (ξ ⁻¹' Ω))) :=
    hlim_G.sub (tendsto_const_nhds.mul hlim_H)
  exact (tendsto_order.mp hlim_sub).1 0 hdiff_pos

end EndoscopicPreimageEquidistribution

/-! ### 4. Multi-Place Factorizable Endoscopic Transfer and Tempered Preimage Support -/

section ProductEndoscopicTransferAndTemperedness

namespace EndoscopicSpectralTransfer

/-- **Two-Place Algebraic Tensor Product of Endoscopic Spectral Transfers**: combines local
endoscopic transfers `E₁` and `E₂` into a multi-place transfer `(f₁ ⊗ f₂) ↦ f₁^H ⊗ f₂^H`
intertwining `tensorTransform` via `Prod.map E₁.spectralMap E₂.spectralMap` and product weight
`(θ₁, θ₂) ↦ Δ₁(θ₁) * Δ₂(θ₂)`. -/
@[expose, simps]
def tensor {𝒜_G₁ 𝒜_H₁ 𝒜_G₂ 𝒜_H₂ Θ_G₁ Θ_H₁ Θ_G₂ Θ_H₂ : Type*}
    [AddCommGroup 𝒜_G₁] [Module ℝ 𝒜_G₁] [AddCommGroup 𝒜_H₁] [Module ℝ 𝒜_H₁]
    [AddCommGroup 𝒜_G₂] [Module ℝ 𝒜_G₂] [AddCommGroup 𝒜_H₂] [Module ℝ 𝒜_H₂]
    [TopologicalSpace Θ_G₁] [TopologicalSpace Θ_H₁]
    [TopologicalSpace Θ_G₂] [TopologicalSpace Θ_H₂]
    {T_G₁ : 𝒜_G₁ →ₗ[ℝ] (Θ_G₁ → ℝ)} {T_H₁ : 𝒜_H₁ →ₗ[ℝ] (Θ_H₁ → ℝ)}
    {T_G₂ : 𝒜_G₂ →ₗ[ℝ] (Θ_G₂ → ℝ)} {T_H₂ : 𝒜_H₂ →ₗ[ℝ] (Θ_H₂ → ℝ)}
    (E₁ : EndoscopicSpectralTransfer T_G₁ T_H₁)
    (E₂ : EndoscopicSpectralTransfer T_G₂ T_H₂) :
    EndoscopicSpectralTransfer (tensorTransform T_G₁ T_G₂) (tensorTransform T_H₁ T_H₂) where
  transferTest := TensorProduct.map E₁.transferTest E₂.transferTest
  spectralMap := Prod.map E₁.spectralMap E₂.spectralMap
  continuous_spectralMap := E₁.continuous_spectralMap.prodMap E₂.continuous_spectralMap
  transferWeight p := E₁.transferWeight p.1 * E₂.transferWeight p.2
  continuous_transferWeight :=
    (E₁.continuous_transferWeight.comp continuous_fst).mul
      (E₂.continuous_transferWeight.comp continuous_snd)
  intertwines t := by
    refine TensorProduct.inductionOn
      (motive := fun z ↦ ∀ p : Θ_H₁ × Θ_H₂,
        tensorTransform T_H₁ T_H₂ (TensorProduct.map E₁.transferTest E₂.transferTest z) p =
          ((E₁.transferWeight p.1 * E₂.transferWeight p.2 : ℝ≥0) : ℝ) *
            tensorTransform T_G₁ T_G₂ z (Prod.map E₁.spectralMap E₂.spectralMap p))
      t (fun f₁ f₂ ⟨θ₁, θ₂⟩ ↦ ?_) (fun x y hx hy p ↦ ?_)
    · simp only [TensorProduct.map_tmul, tensorTransform_tmul, NNReal.coe_mul]
      dsimp only [Prod.map]; rw [E₁.intertwines f₁ θ₁, E₂.intertwines f₂ θ₂]; ring
    · simp only [map_add, Pi.add_apply]; rw [hx p, hy p]; ring

/-- Pure-tensor intertwining identity for `E₁.tensor E₂` on pure tensors `f₁ ⊗ₜ f₂`. -/
theorem intertwines_tensor {𝒜_G₁ 𝒜_H₁ 𝒜_G₂ 𝒜_H₂ Θ_G₁ Θ_H₁ Θ_G₂ Θ_H₂ : Type*}
    [AddCommGroup 𝒜_G₁] [Module ℝ 𝒜_G₁] [AddCommGroup 𝒜_H₁] [Module ℝ 𝒜_H₁]
    [AddCommGroup 𝒜_G₂] [Module ℝ 𝒜_G₂] [AddCommGroup 𝒜_H₂] [Module ℝ 𝒜_H₂]
    [TopologicalSpace Θ_G₁] [TopologicalSpace Θ_H₁]
    [TopologicalSpace Θ_G₂] [TopologicalSpace Θ_H₂]
    {T_G₁ : 𝒜_G₁ →ₗ[ℝ] (Θ_G₁ → ℝ)} {T_H₁ : 𝒜_H₁ →ₗ[ℝ] (Θ_H₁ → ℝ)}
    {T_G₂ : 𝒜_G₂ →ₗ[ℝ] (Θ_G₂ → ℝ)} {T_H₂ : 𝒜_H₂ →ₗ[ℝ] (Θ_H₂ → ℝ)}
    (E₁ : EndoscopicSpectralTransfer T_G₁ T_H₁) (E₂ : EndoscopicSpectralTransfer T_G₂ T_H₂)
    (f₁ : 𝒜_G₁) (f₂ : 𝒜_G₂) (θ₁ : Θ_H₁) (θ₂ : Θ_H₂) :
    tensorTransform T_H₁ T_H₂ ((E₁.tensor E₂).transferTest (f₁ ⊗ₜ[ℝ] f₂)) (θ₁, θ₂) =
      ((E₁.transferWeight θ₁ : ℝ) * (E₂.transferWeight θ₂ : ℝ)) *
        (T_G₁ f₁ (E₁.spectralMap θ₁) * T_G₂ f₂ (E₂.spectralMap θ₂)) := by
  simpa [tensorTransform_tmul, NNReal.coe_mul] using
    (E₁.tensor E₂).intertwines (f₁ ⊗ₜ[ℝ] f₂) (θ₁, θ₂)

/-- Preimage window evaluation of `besselSpectralMeasure` along an endoscopic spectral transfer:
`(besselSpectralMeasure μ_H B).real (E.spectralMap ⁻¹' Ω) = ∫_{ξ ⁻¹' Ω} ‖B(θ_H)‖² dμ_H`. -/
theorem besselSpectralMeasure_preimage_real {𝒜_G 𝒜_H Θ_G Θ_H : Type*}
    [AddCommGroup 𝒜_G] [Module ℝ 𝒜_G] [AddCommGroup 𝒜_H] [Module ℝ 𝒜_H]
    [TopologicalSpace Θ_G] [MeasurableSpace Θ_G] [BorelSpace Θ_G]
    [TopologicalSpace Θ_H] [MeasurableSpace Θ_H] [OpensMeasurableSpace Θ_H]
    {T_G : 𝒜_G →ₗ[ℝ] (Θ_G → ℝ)} {T_H : 𝒜_H →ₗ[ℝ] (Θ_H → ℝ)}
    (E : EndoscopicSpectralTransfer T_G T_H) (μ_H : Measure Θ_H)
    {B : Θ_H → ℂ} (hB : Measurable (besselPeriodWeight B))
    {Ω : Set Θ_G} (hΩ : MeasurableSet Ω) :
    (besselSpectralMeasure μ_H B).real (E.spectralMap ⁻¹' Ω) =
      ∫ θ_H in E.spectralMap ⁻¹' Ω, ‖B θ_H‖ ^ 2 ∂μ_H :=
  measureReal_besselSpectralMeasure μ_H hB (E.measurable_spectralMap hΩ)

/-- **Bessel–Endoscopic Preimage Period Isolation**: combining `EndoscopicSpectralTransfer` with
Bessel period weights `‖B n θ_H‖²`, if geometric relative trace functionals `I_geom n f` on `H`
expand as `∫ T_H(f)(θ_H) * ‖B n θ_H‖² d(μ_spec n)` and converge along transferred elements `f^H` to
`∫ T_H(f^H) dμ_H`, then on any measurable relatively compact `μ_G`-continuity set `Ω`,
`∫_{ξ ⁻¹' Ω} Δ(θ_H) w(ξ(θ_H)) ‖B n θ_H‖² d(μ_spec n) → ∫_{ξ ⁻¹' Ω} Δ(θ_H) w(ξ(θ_H)) dμ_H`. -/
theorem sauvageot_bessel_preimage_isolation {𝒜_G 𝒜_H Θ_G Θ_H : Type*}
    [AddCommGroup 𝒜_G] [Module ℝ 𝒜_G] [AddCommGroup 𝒜_H] [Module ℝ 𝒜_H]
    [TopologicalSpace Θ_G] [T2Space Θ_G] [LocallyCompactSpace Θ_G]
    [MeasurableSpace Θ_G] [BorelSpace Θ_G]
    [TopologicalSpace Θ_H] [MeasurableSpace Θ_H] [OpensMeasurableSpace Θ_H]
    {T_G : 𝒜_G →ₗ[ℝ] (Θ_G → ℝ)} {T_H : 𝒜_H →ₗ[ℝ] (Θ_H → ℝ)}
    (E : EndoscopicSpectralTransfer T_G T_H)
    {μ_G : Measure Θ_G} [IsFiniteMeasureOnCompacts μ_G]
    [μ_G.OuterRegular] [μ_G.InnerRegularCompactLTTop]
    (hdense_G : IsSandwichDense T_G μ_G)
    {μ_H : Measure Θ_H} {C : ℝ} (hC : 0 ≤ C)
    (hdom : (E.weightedMeasure μ_H).map E.spectralMap ≤ ENNReal.ofReal C • μ_G)
    {μ_spec : ℕ → Measure Θ_H} {B : ℕ → Θ_H → ℂ}
    (hB : ∀ n : ℕ, Measurable fun θ_H ↦ ‖B n θ_H‖₊ ^ 2)
    {I_geom : ℕ → 𝒜_H → ℝ}
    (hrtf : ∀ (n : ℕ) (f_H : 𝒜_H), I_geom n f_H = ∫ θ_H, T_H f_H θ_H * ‖B n θ_H‖ ^ 2 ∂(μ_spec n))
    (hint : ∀ f : 𝒜_G, Integrable (T_G f) μ_G →
      ∀ᶠ n in atTop, Integrable (fun θ_H ↦ T_H (E.transferTest f) θ_H * ‖B n θ_H‖ ^ 2) (μ_spec n))
    (hlim : ∀ f : 𝒜_G, Integrable (T_G f) μ_G →
      Tendsto (fun n ↦ I_geom n (E.transferTest f)) atTop
        (𝓝 (∫ θ_H, T_H (E.transferTest f) θ_H ∂μ_H)))
    {Ω : Set Θ_G} (hΩ_meas : MeasurableSet Ω) (hΩ_compact : IsCompact (closure Ω))
    (hΩ_cont : IsContinuitySet μ_G Ω) {w : Θ_G → ℝ} (hw : Continuous w) :
    Tendsto
      (fun n ↦ ∫ θ_H in E.spectralMap ⁻¹' Ω,
        (E.transferWeight θ_H : ℝ) * w (E.spectralMap θ_H) * ‖B n θ_H‖ ^ 2 ∂(μ_spec n))
      atTop
      (𝓝 (∫ θ_H in E.spectralMap ⁻¹' Ω,
        (E.transferWeight θ_H : ℝ) * w (E.spectralMap θ_H) ∂μ_H)) := by
  let ν_H : ℕ → Measure Θ_H :=
    fun n ↦ (μ_spec n).withDensity fun θ_H ↦ ((‖B n θ_H‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)
  have hpre_meas : MeasurableSet (E.spectralMap ⁻¹' Ω) := E.measurable_spectralMap hΩ_meas
  have hν := E.tendsto_setIntegral_preimage_of_isContinuitySet hdense_G hC hdom
    hΩ_meas hΩ_compact hΩ_cont hw (ν_H := ν_H)
    (fun f hf ↦ by
      filter_upwards [hint f hf] with n hn
      dsimp only [ν_H]; rw [integrable_withDensity_iff_integrable_smul (hB n)]
      refine hn.congr (Eventually.of_forall fun θ_H ↦ ?_)
      simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_pow, coe_nnNorm]; ring)
    (fun f hf ↦ by
      have hfun : (fun n ↦ ∫ θ_H, T_H (E.transferTest f) θ_H ∂(ν_H n)) =
          fun n ↦ I_geom n (E.transferTest f) := by
        ext n; dsimp only [ν_H]
        rw [integral_withDensity_eq_integral_smul (hB n), hrtf n (E.transferTest f)]
        refine integral_congr_ae (Eventually.of_forall fun θ_H ↦ ?_)
        simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_pow, coe_nnNorm]; ring
      rw [hfun]; exact hlim f hf)
  have hlhs : (fun n ↦ ∫ θ_H in E.spectralMap ⁻¹' Ω,
        (E.transferWeight θ_H : ℝ) * w (E.spectralMap θ_H) ∂(ν_H n)) =
      fun n ↦ ∫ θ_H in E.spectralMap ⁻¹' Ω,
        (E.transferWeight θ_H : ℝ) * w (E.spectralMap θ_H) * ‖B n θ_H‖ ^ 2 ∂(μ_spec n) := by
    ext n; dsimp only [ν_H]
    rw [setIntegral_withDensity_eq_setIntegral_smul (hB n) _ hpre_meas]
    refine integral_congr_ae (Eventually.of_forall fun θ_H ↦ ?_)
    simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_pow, coe_nnNorm]; ring
  rwa [hlhs] at hν

end EndoscopicSpectralTransfer

/-- **Multi-Place Preimage Continuity Set Preservation**: for continuous local spectral lifts
`ξ₁ : Θ_H₁ → Θ_G₁` and `ξ₂ : Θ_H₂ → Θ_G₂` with `(μ_Hᵢ.map ξᵢ).AbsolutelyContinuous μ_Gᵢ`, the
product preimage `(Prod.map ξ₁ ξ₂) ⁻¹' (Ω₁ ×ˢ Ω₂)` is a `(μ_H₁.prod μ_H₂)`-continuity set whenever
`Ω₁` and `Ω₂` are continuity sets. -/
theorem IsContinuitySet.prod_preimage_of_map_absolutelyContinuous
    {Θ_H₁ Θ_G₁ Θ_H₂ Θ_G₂ : Type*}
    [TopologicalSpace Θ_H₁] [MeasurableSpace Θ_H₁] [OpensMeasurableSpace Θ_H₁]
    [TopologicalSpace Θ_G₁] [MeasurableSpace Θ_G₁] [BorelSpace Θ_G₁]
    [TopologicalSpace Θ_H₂] [MeasurableSpace Θ_H₂] [OpensMeasurableSpace Θ_H₂]
    [TopologicalSpace Θ_G₂] [MeasurableSpace Θ_G₂] [BorelSpace Θ_G₂]
    {μ_H₁ : Measure Θ_H₁} {μ_G₁ : Measure Θ_G₁}
    {μ_H₂ : Measure Θ_H₂} {μ_G₂ : Measure Θ_G₂}
    {ξ₁ : Θ_H₁ → Θ_G₁} {ξ₂ : Θ_H₂ → Θ_G₂}
    (hξ₁ : Continuous ξ₁) (hac₁ : (μ_H₁.map ξ₁).AbsolutelyContinuous μ_G₁)
    (hξ₂ : Continuous ξ₂) (hac₂ : (μ_H₂.map ξ₂).AbsolutelyContinuous μ_G₂)
    {Ω₁ : Set Θ_G₁} {Ω₂ : Set Θ_G₂}
    (hΩ₁ : IsContinuitySet μ_G₁ Ω₁) (hΩ₂ : IsContinuitySet μ_G₂ Ω₂) :
    IsContinuitySet (μ_H₁.prod μ_H₂) ((Prod.map ξ₁ ξ₂) ⁻¹' (Ω₁ ×ˢ Ω₂)) := by
  have hpre_eq : (Prod.map ξ₁ ξ₂) ⁻¹' (Ω₁ ×ˢ Ω₂) = (ξ₁ ⁻¹' Ω₁) ×ˢ (ξ₂ ⁻¹' Ω₂) := rfl
  rw [hpre_eq]
  exact (hΩ₁.preimage_of_map_absolutelyContinuous hξ₁ hac₁).prod
    (hΩ₂.preimage_of_map_absolutelyContinuous hξ₂ hac₂)

/-- **Functorial Pullback of Tempered Plancherel Support**: if `μ_G (Set.univ \ Θ_temp_G) = 0` for a
measurable tempered locus `Θ_temp_G ⊆ Θ_G` and `(μ_H.map ξ).AbsolutelyContinuous μ_G` for measurable
`ξ : Θ_H → Θ_G`, then `μ_H (Set.univ \ (ξ ⁻¹' Θ_temp_G)) = 0` and every Bochner integral over `Θ_H`
restricts without loss to `ξ ⁻¹' Θ_temp_G`. -/
theorem plancherel_preimage_nonTempered_eq_zero {Θ_H Θ_G : Type*}
    [MeasurableSpace Θ_H] [MeasurableSpace Θ_G]
    {μ_H : Measure Θ_H} {μ_G : Measure Θ_G} {ξ : Θ_H → Θ_G} (hξ : Measurable ξ)
    (hac : (μ_H.map ξ).AbsolutelyContinuous μ_G)
    {Θ_temp_G : Set Θ_G} (h_meas : MeasurableSet Θ_temp_G)
    (hnull_G : μ_G (Set.univ \ Θ_temp_G) = 0) :
    μ_H (Set.univ \ (ξ ⁻¹' Θ_temp_G)) = 0 := by
  have hmap_zero : (μ_H.map ξ) (Set.univ \ Θ_temp_G) = 0 := hac hnull_G
  rw [Measure.map_apply hξ (MeasurableSet.univ.diff h_meas)] at hmap_zero
  have hpre_sdiff : Set.univ \ (ξ ⁻¹' Θ_temp_G) = ξ ⁻¹' (Set.univ \ Θ_temp_G) := by
    ext θ_H
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_preimage, true_and]
  rwa [hpre_sdiff]

/-- Lossless Bochner integral restriction over `ξ ⁻¹' Θ_temp_G` under
`plancherel_preimage_nonTempered_eq_zero`. -/
theorem setIntegral_preimage_tempered_eq_integral {Θ_H Θ_G E : Type*}
    [MeasurableSpace Θ_H] [MeasurableSpace Θ_G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ_H : Measure Θ_H} {μ_G : Measure Θ_G} {ξ : Θ_H → Θ_G} (hξ : Measurable ξ)
    (hac : (μ_H.map ξ).AbsolutelyContinuous μ_G)
    {Θ_temp_G : Set Θ_G} (h_meas : MeasurableSet Θ_temp_G)
    (hnull_G : μ_G (Set.univ \ Θ_temp_G) = 0) (Φ : Θ_H → E) :
    (∫ θ_H in ξ ⁻¹' Θ_temp_G, Φ θ_H ∂μ_H) = ∫ θ_H, Φ θ_H ∂μ_H :=
  setIntegral_tempered_eq_integral
    (plancherel_preimage_nonTempered_eq_zero hξ hac h_meas hnull_G) Φ

end ProductEndoscopicTransferAndTemperedness

/-! ### 5. Concrete Quadratic Fold `ξ(x) = x²` on `ℝ → ℝ` and Hypothesis Sharpness -/

section QuadraticFoldRealizationAndSharpness

/-- Quadratic base-change / endoscopic spectral fold `ξ : ℝ → ℝ` given by `ξ(x) = x²`. -/
@[expose]
def quadraticFoldMap (x : ℝ) : ℝ :=
  x ^ 2

/-- Continuity of `quadraticFoldMap`. -/
@[fun_prop]
theorem continuous_quadraticFoldMap : Continuous quadraticFoldMap :=
  continuous_pow 2

/-- Properness of `quadraticFoldMap`: for every relatively compact subset `Ω ⊆ ℝ`
(`IsCompact (closure Ω)`), `closure (quadraticFoldMap ⁻¹' Ω)` is compact in `ℝ`. -/
theorem isCompact_closure_preimage_quadraticFoldMap {Ω : Set ℝ}
    (hΩ : IsCompact (closure Ω)) :
    IsCompact (closure (quadraticFoldMap ⁻¹' Ω)) := by
  obtain ⟨R, hR⟩ := hΩ.bddAbove
  set M : ℝ := Real.sqrt (max R 0) + 1
  refine (isCompact_Icc (a := -M) (b := M)).of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx ↦ ?_) isClosed_Icc)
  change x ^ 2 ∈ Ω at hx
  have hxR : x ^ 2 ≤ max R 0 := (hR (subset_closure hx)).trans (le_max_left R 0)
  have habs_le : |x| ≤ M := by
    have hsqrt_x : |x| = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
    have hmono : Real.sqrt (x ^ 2) ≤ Real.sqrt (max R 0) := Real.sqrt_le_sqrt hxR
    dsimp only [M]
    linarith [hsqrt_x, hmono]
  exact abs_le.mp habs_le

/-- Weyl–Langlands–Shelstad discriminant transfer weight `Δ(x) = |x| ∈ ℝ≥0` for the quadratic fold
`quadraticFoldMap`. -/
@[expose]
def quadraticFoldWeight (x : ℝ) : ℝ≥0 :=
  ⟨|x|, abs_nonneg x⟩

/-- Continuity of `quadraticFoldWeight`. -/
@[fun_prop]
theorem continuous_quadraticFoldWeight : Continuous quadraticFoldWeight :=
  Continuous.subtype_mk continuous_abs _

/-- Concrete ℝ-linear test-function transfer `C_c(ℝ, ℝ) →ₗ[ℝ] C_c(ℝ, ℝ)` sending `φ` to
`φ^H(x) = |x| * φ(x²)`. -/
noncomputable def quadraticFoldTransferTest :
    CompactlySupportedContinuousMap ℝ ℝ →ₗ[ℝ] CompactlySupportedContinuousMap ℝ ℝ where
  toFun φ :=
    { toFun := fun x ↦ |x| * φ (x ^ 2)
      continuous_toFun := continuous_abs.mul (φ.toContinuousMap.continuous.comp (continuous_pow 2))
      hasCompactSupport' := by
        obtain ⟨R, hR⟩ := φ.hasCompactSupport.bddAbove
        set M : ℝ := Real.sqrt (max R 0) + 1
        refine HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-M) M) isCompact_Icc
          fun x hx ↦ ?_
        by_contra hnotM
        have hgt : M < |x| := by
          by_contra hle
          exact hnotM (abs_le.mp (not_lt.mp hle))
        have hM_nonneg : 0 ≤ Real.sqrt (max R 0) := Real.sqrt_nonneg _
        have hsq_gt : max R 0 < x ^ 2 := by
          have h1 : (Real.sqrt (max R 0)) ^ 2 = max R 0 :=
            Real.sq_sqrt (le_max_right R 0)
          have h2 : M ^ 2 < |x| ^ 2 :=
            pow_lt_pow_left₀ hgt (by dsimp only [M]; positivity) two_ne_zero
          rw [sq_abs] at h2
          dsimp only [M] at h2
          nlinarith [h1, h2, hM_nonneg]
        have hx2_not_supp : x ^ 2 ∉ tsupport φ := fun hm ↦
          not_le_of_gt (lt_of_le_of_lt (le_max_left R 0) hsq_gt) (hR hm)
        have hφ0 : φ (x ^ 2) = 0 := image_eq_zero_of_notMem_tsupport hx2_not_supp
        exact hx (by simp only [hφ0, mul_zero]) }
  map_add' φ ψ := CompactlySupportedContinuousMap.ext fun x ↦ by
    change |x| * (φ (x ^ 2) + ψ (x ^ 2)) = |x| * φ (x ^ 2) + |x| * ψ (x ^ 2)
    ring
  map_smul' c φ := CompactlySupportedContinuousMap.ext fun x ↦ by
    change |x| * (c * φ (x ^ 2)) = c * (|x| * φ (x ^ 2))
    ring

/-- Pointwise evaluation of `quadraticFoldTransferTest`. -/
@[simp]
theorem quadraticFoldTransferTest_apply (φ : CompactlySupportedContinuousMap ℝ ℝ) (x : ℝ) :
    quadraticFoldTransferTest φ x = |x| * φ (x ^ 2) := by
  rfl

/-- **Concrete Quadratic Base-Change / Endoscopic Spectral Transfer** on `C_c(ℝ, ℝ)` with
`ξ(x) = x²` and discriminant weight `Δ(x) = |x|`. -/
@[expose, simps]
noncomputable def quadraticFoldEndoscopicTransfer :
    EndoscopicSpectralTransfer (compactlySupportedToFun ℝ) (compactlySupportedToFun ℝ) where
  transferTest := quadraticFoldTransferTest
  spectralMap := quadraticFoldMap
  continuous_spectralMap := continuous_quadraticFoldMap
  transferWeight := quadraticFoldWeight
  continuous_transferWeight := continuous_quadraticFoldWeight
  intertwines φ x := by
    simp only [compactlySupportedToFun_apply, quadraticFoldTransferTest_apply,
      quadraticFoldWeight, quadraticFoldMap]
    rfl

/-- Helper evaluating `∫_{Icc u v} x dx = (v² - u²) / 2` for `u ≤ v`. -/
private theorem setIntegral_Icc_id {u v : ℝ} (huv : u ≤ v) :
    (∫ x in Set.Icc u v, x ∂(volume : Measure ℝ)) = (v ^ 2 - u ^ 2) / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv]
  have hderiv : ∀ x ∈ Set.uIcc u v, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x _ ↦ by
    have hmul : HasDerivAt (fun t : ℝ ↦ t ^ 2) (1 * x + x * 1) x := by
      simpa only [sq, Pi.mul_def] using (hasDerivAt_id' x).mul (hasDerivAt_id' x)
    have hd := hmul.div_const (2 : ℝ); rwa [show (1 * x + x * 1) / 2 = x by ring] at hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_id'.intervalIntegrable (μ := volume) u v)
  linarith [hftc]

/-- Helper evaluating `∫_{Icc u v} (-x) dx = (u² - v²) / 2` for `u ≤ v`. -/
private theorem setIntegral_Icc_neg_id {u v : ℝ} (huv : u ≤ v) :
    (∫ x in Set.Icc u v, (-x) ∂(volume : Measure ℝ)) = (u ^ 2 - v ^ 2) / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv]
  have hderiv : ∀ x ∈ Set.uIcc u v, HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-x) x := fun x _ ↦ by
    have hmul : HasDerivAt (fun t : ℝ ↦ t ^ 2) (1 * x + x * 1) x := by
      simpa only [sq, Pi.mul_def] using (hasDerivAt_id' x).mul (hasDerivAt_id' x)
    have hd := (hmul.div_const (2 : ℝ)).neg; rwa [show -((1 * x + x * 1) / 2) = -x by ring] at hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_neg.intervalIntegrable (μ := volume) u v)
  linarith [hftc]

/-- Helper computing the symmetric preimage of `[a, b]` (`0 ≤ a ≤ b`) under `x ↦ x²`. -/
private theorem preimage_quadraticFoldMap_Icc_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    quadraticFoldMap ⁻¹' (Set.Icc a b) =
      Set.Icc (-Real.sqrt b) (-Real.sqrt a) ∪ Set.Icc (Real.sqrt a) (Real.sqrt b) := by
  have hb_nonneg : 0 ≤ b := ha.trans hab; ext x
  simp only [mem_preimage, quadraticFoldMap, mem_Icc, mem_union]; constructor
  · rintro ⟨hax, hxb⟩
    have hlow : Real.sqrt a ≤ |x| := by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hax
    have hupp : |x| ≤ Real.sqrt b := by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hxb
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hlow hupp; exact Or.inr ⟨hlow, hupp⟩
    · rw [abs_of_nonpos hx0] at hlow hupp; exact Or.inl ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have ha_le := pow_le_pow_left₀ (Real.sqrt_nonneg a) (by linarith : Real.sqrt a ≤ -x) 2
      have hb_ge := pow_le_pow_left₀ (by linarith [Real.sqrt_nonneg a, h2])
        (by linarith : -x ≤ Real.sqrt b) 2
      rw [Real.sq_sqrt ha, neg_sq] at ha_le; rw [Real.sq_sqrt hb_nonneg, neg_sq] at hb_ge
      exact ⟨ha_le, hb_ge⟩
    · have ha_le := pow_le_pow_left₀ (Real.sqrt_nonneg a) h1 2
      have hb_ge := pow_le_pow_left₀ ((Real.sqrt_nonneg a).trans h1) h2 2
      rw [Real.sq_sqrt ha] at ha_le; rw [Real.sq_sqrt hb_nonneg] at hb_ge; exact ⟨ha_le, hb_ge⟩

/-- **Exact Jacobian Pushforward Identity for Quadratic Endoscopic Fold**: pushing forward the
`|x|`-weighted Lebesgue measure along `ξ(x) = x²` produces exact Lebesgue measure restricted to the
image `[0, ∞) ⊆ ℝ`. -/
theorem weightedMeasure_quadraticFold_map_eq_restrict :
    (quadraticFoldEndoscopicTransfer.weightedMeasure (volume : Measure ℝ)).map quadraticFoldMap =
      (volume : Measure ℝ).restrict (Set.Ici (0 : ℝ)) := by
  symm
  refine Measure.ext_of_Icc _ _ fun a b hab ↦ ?_
  rw [Measure.map_apply continuous_quadraticFoldMap.measurable measurableSet_Icc,
    Measure.restrict_apply measurableSet_Icc]
  by_cases hb : b < 0
  · have hpre_empty : quadraticFoldMap ⁻¹' Set.Icc a b = ∅ := by
      ext x; simp only [mem_preimage, quadraticFoldMap, mem_Icc, mem_empty_iff_false, iff_false]
      intro hmem; linarith [sq_nonneg x, hmem.2, hb]
    have hint_empty : Set.Icc a b ∩ Set.Ici (0 : ℝ) = ∅ := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Ici, mem_empty_iff_false, iff_false]
      intro hmem; linarith [hmem.1.2, hmem.2, hb]
    rw [hpre_empty, hint_empty, measure_empty, measure_empty]
  · push Not at hb
    set a' : ℝ := max a 0
    have ha'_nonneg : 0 ≤ a' := le_max_right a 0
    have ha'b : a' ≤ b := max_le hab hb
    have hpre_eq : quadraticFoldMap ⁻¹' Set.Icc a b = quadraticFoldMap ⁻¹' Set.Icc a' b := by
      ext x; simp only [mem_preimage, quadraticFoldMap, mem_Icc, a', max_le_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, sq_nonneg x⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    have hint_eq : Set.Icc a b ∩ Set.Ici (0 : ℝ) = Set.Icc a' b := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Ici, a', max_le_iff]; tauto
    rw [hint_eq, Real.volume_Icc, hpre_eq, preimage_quadraticFoldMap_Icc_of_nonneg ha'_nonneg ha'b]
    set L : Set ℝ := Set.Icc (-Real.sqrt b) (-Real.sqrt a')
    set R : Set ℝ := Set.Icc (Real.sqrt a') (Real.sqrt b)
    let ν := quadraticFoldEndoscopicTransfer.weightedMeasure (volume : Measure ℝ)
    have hLR_sub_zero : L ∩ R ⊆ {(0 : ℝ)} := fun x ⟨hL, hR⟩ ↦
      mem_singleton_iff.mpr (le_antisymm (hL.2.trans (neg_nonpos.mpr (Real.sqrt_nonneg a')))
        ((Real.sqrt_nonneg a').trans hR.1))
    have hν_zero : ν {(0 : ℝ)} = 0 := by
      change ((volume : Measure ℝ).withDensity _) {(0 : ℝ)} = 0
      rw [withDensity_apply _ (measurableSet_singleton 0)]
      exact setLIntegral_measure_zero _ _ Real.volume_singleton
    have hunion : ν (L ∪ R) = ν L + ν R := by
      have h := measure_union_add_inter L (μ := ν) (t := R) measurableSet_Icc
      rwa [measure_mono_null hLR_sub_zero hν_zero, add_zero] at h
    have hsqrt_le : Real.sqrt a' ≤ Real.sqrt b := Real.sqrt_le_sqrt ha'b
    have hνR : ν R = ENNReal.ofReal ((b - a') / 2) := by
      change ((volume : Measure ℝ).withDensity fun x ↦ (quadraticFoldWeight x : ℝ≥0∞)) R = _
      rw [withDensity_apply _ measurableSet_Icc]
      have hae_R : ∀ x ∈ R, (quadraticFoldWeight x : ℝ≥0∞) = ENNReal.ofReal x := fun x hx ↦ by
        have hx0 : 0 ≤ x := (Real.sqrt_nonneg a').trans hx.1
        simp only [quadraticFoldWeight, ENNReal.ofReal_eq_coe_nnreal hx0]
        congr 1; ext; exact abs_of_nonneg hx0
      rw [setLIntegral_congr_fun measurableSet_Icc hae_R,
        ← ofReal_integral_eq_lintegral_ofReal (continuous_id'.continuousOn.integrableOn_Icc)
          (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦
            (Real.sqrt_nonneg a').trans hx.1),
        setIntegral_Icc_id hsqrt_le, Real.sq_sqrt hb, Real.sq_sqrt ha'_nonneg]
    have hνL : ν L = ENNReal.ofReal ((b - a') / 2) := by
      change ((volume : Measure ℝ).withDensity fun x ↦ (quadraticFoldWeight x : ℝ≥0∞)) L = _
      rw [withDensity_apply _ measurableSet_Icc]
      have hae_L : ∀ x ∈ L, (quadraticFoldWeight x : ℝ≥0∞) = ENNReal.ofReal (-x) := fun x hx ↦ by
        have hx0 : x ≤ 0 := hx.2.trans (neg_nonpos.mpr (Real.sqrt_nonneg a'))
        simp only [quadraticFoldWeight, ENNReal.ofReal_eq_coe_nnreal (neg_nonneg.mpr hx0)]
        congr 1; ext; exact abs_of_nonpos hx0
      have hint_neg : (∫ x in L, (-x) ∂(volume : Measure ℝ)) = (b - a') / 2 := by
        rw [setIntegral_Icc_neg_id (neg_le_neg hsqrt_le), neg_sq, neg_sq,
          Real.sq_sqrt hb, Real.sq_sqrt ha'_nonneg]
      rw [setLIntegral_congr_fun measurableSet_Icc hae_L,
        ← ofReal_integral_eq_lintegral_ofReal (continuous_neg.continuousOn.integrableOn_Icc)
          (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦
            neg_nonneg.mpr (hx.2.trans (neg_nonpos.mpr (Real.sqrt_nonneg a')))), hint_neg]
    rw [hunion, hνL, hνR, ← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]

/-- Global domination bound `((Δ · volume).map quadraticFoldMap) ≤ ENNReal.ofReal 1 • volume`. -/
theorem weightedMeasure_quadraticFold_map_le_volume :
    (quadraticFoldEndoscopicTransfer.weightedMeasure (volume : Measure ℝ)).map quadraticFoldMap ≤
      ENNReal.ofReal (1 : ℝ) • (volume : Measure ℝ) := by
  rw [weightedMeasure_quadraticFold_map_eq_restrict, ENNReal.ofReal_one, one_smul]
  exact Measure.restrict_le_self

/-- **Unweighted Pushforward Absolute Continuity of Quadratic Fold**: even though `ξ'(0) = 0` is a
ramified critical point, `((volume : Measure ℝ).map quadraticFoldMap)` is absolutely continuous with
respect to Lebesgue measure `volume` on `ℝ`. -/
theorem absolutelyContinuous_volume_map_quadraticFold :
    ((volume : Measure ℝ).map quadraticFoldMap).AbsolutelyContinuous (volume : Measure ℝ) := by
  refine quadraticFoldEndoscopicTransfer.absolutelyContinuous_map_of_weightedMeasure_le_smul
    weightedMeasure_quadraticFold_map_le_volume ?_
  have hzero_set :
      {x : ℝ | quadraticFoldEndoscopicTransfer.transferWeight x = 0} = ({(0 : ℝ)} : Set ℝ) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ← NNReal.coe_inj, NNReal.coe_zero]
    exact abs_eq_zero
  rw [hzero_set]; exact Real.volume_singleton

/-- **Concrete Non-Vacuity Realization of Quadratic Endoscopic Transfer**: on `Ω = [1, 4] ⊆ ℝ`,
`quadraticFoldMap ⁻¹' Ω = [-2, -1] ∪ [1, 2]` is a disconnected Lebesgue continuity set of measure
`2` and `|x|`-weighted integral `3`, admits `ε`-tight transferred `C_c(ℝ, ℝ)` sandwiches, and
satisfies endoscopic Sauvageot equidistribution along `ν_H n = (1 + (n + 1)⁻¹) • volume`. -/
theorem exists_quadraticFold_endoscopic_equidistribution :
    let Ω : Set ℝ := Set.Icc 1 4; let μ : Measure ℝ := volume
    ∃ ν_H : ℕ → Measure ℝ,
      IsContinuitySet μ Ω ∧ IsContinuitySet μ (quadraticFoldMap ⁻¹' Ω) ∧
      quadraticFoldMap ⁻¹' Ω = Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2 ∧
      μ.real (quadraticFoldMap ⁻¹' Ω) = 2 ∧
      (∫ x in quadraticFoldMap ⁻¹' Ω, (quadraticFoldWeight x : ℝ) ∂μ) = 3 ∧
      (∀ {ε : ℝ}, 0 < ε → ∃ s : AdmissibleSandwich (compactlySupportedToFun ℝ) μ
          ((quadraticFoldMap ⁻¹' Ω).indicator (fun x ↦ (quadraticFoldWeight x : ℝ))), s.gap < ε) ∧
      Tendsto (fun n ↦ ∫ x in quadraticFoldMap ⁻¹' Ω, (quadraticFoldWeight x : ℝ) ∂(ν_H n))
        atTop (𝓝 3) := by
  dsimp only
  let Ω : Set ℝ := Set.Icc (1 : ℝ) 4; let μ : Measure ℝ := volume
  let c : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  let ν_H : ℕ → Measure ℝ := fun n ↦ ENNReal.ofReal (c n) • μ
  have h14 : (1 : ℝ) ≤ 4 := by norm_num
  have hΩ_compact : IsCompact (closure Ω) := by rw [closure_Icc]; exact isCompact_Icc
  have hΩ_cont : IsContinuitySet μ Ω := by
    rw [isContinuitySet_iff, frontier_Icc h14]
    exact measure_union_null (s := {(1 : ℝ)}) (t := {(4 : ℝ)})
      Real.volume_singleton Real.volume_singleton
  have hpre_cont : IsContinuitySet μ (quadraticFoldMap ⁻¹' Ω) :=
    hΩ_cont.preimage_of_map_absolutelyContinuous continuous_quadraticFoldMap
      absolutelyContinuous_volume_map_quadraticFold
  have hpre_eq : quadraticFoldMap ⁻¹' Ω = Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc 1 2 := by
    rw [preimage_quadraticFoldMap_Icc_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) h14, Real.sqrt_one,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hpre_vol : μ.real (quadraticFoldMap ⁻¹' Ω) = 2 := by
    rw [hpre_eq]
    have hdisj : Disjoint (Set.Icc (-2 : ℝ) (-1)) (Set.Icc 1 2) :=
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.1]
    rw [measureReal_union hdisj measurableSet_Icc isCompact_Icc.measure_lt_top.ne
      isCompact_Icc.measure_lt_top.ne]; simp only [μ, Measure.real, Real.volume_Icc]; norm_num
  have hmap_spec : quadraticFoldEndoscopicTransfer.spectralMap = quadraticFoldMap := rfl
  have hmap_wt : quadraticFoldEndoscopicTransfer.transferWeight = quadraticFoldWeight := rfl
  have hpre_wint : (∫ x in quadraticFoldMap ⁻¹' Ω, (quadraticFoldWeight x : ℝ) ∂μ) = 3 := by
    have hm := quadraticFoldEndoscopicTransfer.measureReal_map_weightedMeasure μ
      (Ω := Ω) measurableSet_Icc
    rw [hmap_spec, hmap_wt, weightedMeasure_quadraticFold_map_eq_restrict] at hm
    rw [← hm, Measure.real, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (fun x (hx : x ∈ Set.Icc (1 : ℝ) 4) ↦ (by linarith [hx.1] : 0 ≤ x)),
      Real.volume_Icc]; norm_num
  have hdense := isSandwichDense_compactlySupported μ
  have hc_nonneg : ∀ n : ℕ, 0 ≤ c n := fun n ↦ by positivity
  have hc_lim : Tendsto c atTop (𝓝 1) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hdom_quad := weightedMeasure_quadraticFold_map_le_volume
  refine ⟨ν_H, hΩ_cont, hpre_cont, hpre_eq, hpre_vol, hpre_wint,
    fun {ε} hε ↦ quadraticFoldEndoscopicTransfer.exists_pullbackSandwich_indicator_one
      hdense zero_le_one hdom_quad hΩ_compact hΩ_cont hε, ?_⟩
  have hlim := quadraticFoldEndoscopicTransfer.tendsto_setIntegral_preimage_compactlySupported
    zero_le_one hdom_quad measurableSet_Icc hΩ_compact (isContinuitySet_iff.mp hΩ_cont)
    (w := (1 : ℝ → ℝ)) continuous_const (ν_H := ν_H)
    (fun f ↦ Eventually.of_forall fun _ ↦
      (quadraticFoldEndoscopicTransfer.integrable_transferTest hdom_quad
        (f.toContinuousMap.continuous.integrable_of_hasCompactSupport
          f.hasCompactSupport)).smul_measure ENNReal.ofReal_ne_top)
    (fun f ↦ by
      have hfun : (fun n ↦ ∫ x, compactlySupportedToFun ℝ
            (quadraticFoldEndoscopicTransfer.transferTest f) x ∂(ν_H n)) =
          fun n ↦ c n * ∫ x, compactlySupportedToFun ℝ
            (quadraticFoldEndoscopicTransfer.transferTest f) x ∂μ := by
        ext n; rw [integral_smul_measure, ENNReal.toReal_ofReal (hc_nonneg n), smul_eq_mul]
      rw [hfun]; simpa only [one_mul] using hc_lim.mul tendsto_const_nhds)
  simp only [Pi.one_apply, mul_one] at hlim; rwa [hmap_spec, hmap_wt, hpre_wint] at hlim

/-- **Sharpness of Pushforward Absolute Continuity**: `Ω = [1, 4]` is a Lebesgue continuity set on
`ℝ` and `quadraticFoldMap` is continuous, yet for `μ_H = Measure.dirac 1`,
`quadraticFoldMap ⁻¹' Ω` fails to be a `μ_H`-continuity set. -/
theorem not_isContinuitySet_preimage_without_ac :
    let Ω : Set ℝ := Set.Icc 1 4; let μ_H : Measure ℝ := Measure.dirac 1
    IsContinuitySet (volume : Measure ℝ) Ω ∧ Continuous quadraticFoldMap ∧
      ¬ ((μ_H.map quadraticFoldMap).AbsolutelyContinuous (volume : Measure ℝ)) ∧
      ¬ IsContinuitySet μ_H (quadraticFoldMap ⁻¹' Ω) := by
  dsimp only
  let Ω : Set ℝ := Set.Icc (1 : ℝ) 4; let μ_H : Measure ℝ := Measure.dirac 1
  have hΩ_cont : IsContinuitySet (volume : Measure ℝ) Ω := by
    rw [isContinuitySet_iff, frontier_Icc (by norm_num : (1 : ℝ) ≤ 4)]
    exact measure_union_null (s := {1}) (t := {4}) Real.volume_singleton Real.volume_singleton
  have hnot_ac : ¬ ((μ_H.map quadraticFoldMap).AbsolutelyContinuous (volume : Measure ℝ)) := by
    intro hac
    have hmap1 : (μ_H.map quadraticFoldMap) {(1 : ℝ)} = 1 := by
      rw [Measure.map_apply continuous_quadraticFoldMap.measurable (measurableSet_singleton 1)]
      have h1_pre : (1 : ℝ) ∈ quadraticFoldMap ⁻¹' {(1 : ℝ)} := by simp [quadraticFoldMap]
      exact Measure.dirac_apply_of_mem h1_pre
    have h0 : (μ_H.map quadraticFoldMap) {(1 : ℝ)} = 0 := hac Real.volume_singleton
    rw [hmap1] at h0; exact one_ne_zero h0
  have hnot_cont : ¬ IsContinuitySet μ_H (quadraticFoldMap ⁻¹' Ω) := by
    rw [isContinuitySet_iff]
    have h1_mem_cl : (1 : ℝ) ∈ closure (quadraticFoldMap ⁻¹' Ω) :=
      subset_closure (by simp [Ω, quadraticFoldMap])
    have h1_not_int : (1 : ℝ) ∉ interior (quadraticFoldMap ⁻¹' Ω) := fun hint ↦ by
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
      obtain ⟨r, hr_pos, hball⟩ := hint
      set δ : ℝ := min (r / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
      have hmem_ball : (1 - δ) ∈ Metric.ball (1 : ℝ) r := by
        rw [Metric.mem_ball, Real.dist_eq, show (1 - δ) - 1 = -δ by ring, abs_neg,
          abs_of_pos hδ_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
      have hx_in : (1 - δ) ^ 2 ∈ Set.Icc (1 : ℝ) 4 := hball hmem_ball
      nlinarith [hx_in.1, hδ_pos, min_le_right (r / 2) (1 / 2)]
    have h1_front : (1 : ℝ) ∈ frontier (quadraticFoldMap ⁻¹' Ω) := ⟨h1_mem_cl, h1_not_int⟩
    rw [Measure.dirac_apply_of_mem h1_front]; exact one_ne_zero
  exact ⟨hΩ_cont, continuous_quadraticFoldMap, hnot_ac, hnot_cont⟩

/-- **Sharpness of Continuity in `frontier_preimage_subset`**: for the discontinuous step transfer
`ξ(x) = if x < 0 then 0 else 2` and `Ω = (-1, 1) ⊆ ℝ`, `0 ∈ frontier (ξ ⁻¹' Ω)` whereas
`ξ ⁻¹' (frontier Ω) = ∅`, refuting `frontier (ξ ⁻¹' Ω) ⊆ ξ ⁻¹' (frontier Ω)`. -/
theorem not_frontier_preimage_subset_without_continuous :
    let ξ : ℝ → ℝ := fun x ↦ if x < 0 then 0 else 2
    let Ω : Set ℝ := Set.Ioo (-1 : ℝ) 1
    ¬ Continuous ξ ∧ ¬ (frontier (ξ ⁻¹' Ω) ⊆ ξ ⁻¹' (frontier Ω)) := by
  dsimp only
  let ξ : ℝ → ℝ := fun x ↦ if x < 0 then (0 : ℝ) else 2
  let Ω : Set ℝ := Set.Ioo (-1 : ℝ) 1
  have hpre : ξ ⁻¹' Ω = Set.Iio (0 : ℝ) := by
    ext x; by_cases hx : x < 0 <;> simp [ξ, Ω, hx]
  have h0_front : (0 : ℝ) ∈ frontier (ξ ⁻¹' Ω) := by
    rw [hpre, frontier_Iio]; exact mem_singleton 0
  have h0_not : (0 : ℝ) ∉ ξ ⁻¹' (frontier Ω) := by
    rw [mem_preimage, frontier_Ioo (by norm_num : (-1 : ℝ) < 1)]
    have hξ0 : ξ 0 = 2 := by simp [ξ]
    rw [hξ0]; simp only [mem_insert_iff, mem_singleton_iff]; norm_num
  have hnot_sub : ¬ (frontier (ξ ⁻¹' Ω) ⊆ ξ ⁻¹' (frontier Ω)) :=
    fun hsub ↦ h0_not (hsub h0_front)
  exact ⟨fun hcont ↦ hnot_sub (frontier_preimage_subset hcont Ω), hnot_sub⟩

end QuadraticFoldRealizationAndSharpness

end PaperLib.NumberTheory.Automorphic.SauvageotPlancherel
