module

public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic

import PaperLib.Analysis.Sobolev.Hardy.Radial
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# Gauss–Green Divergence Inequalities, Exact Ball Identities, and Global `C¹` Radial Fields

This module establishes the Gauss–Green divergence inequality on bounded Lipschitz domains, exact
Gauss–Green and radial divergence equalities on Euclidean balls, and global `C¹` regularity and
divergence bounds for radial vector fields on `ℝ^d`:

1. **Gauss–Green divergence inequality on bounded Lipschitz domains**: combining
   `HasLocallyFinitePerimeterOn` from `PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic` with
   `HasLocallyFinitePerimeterOn.integral_trace_fderiv_eq_integral_inner_outerNormal` (in
   `PaperLib.Geometry.MeasureTheory`) yields
   `|∫_Ω tr(Dφ)| ≤ ∫_{∂Ω} ‖φ‖ dμHE` (and its signed and surface-measure counterparts) for all `C¹`
   vector fields `φ` on bounded Lipschitz domains.
2. **Exact ball Gauss–Green and radial divergence equalities**: on open balls `ball c R`,
   `∫_{ball c R} tr(Dφ) = ∫_{sphere c R} ⟪φ y, R⁻¹ • (y - c)⟫`, and for radial `ψ ∈ C¹([0, R])`
   with `ψ 0 = 0`, `∫_{ball 0 R} (ψ'(‖x‖) + (d - 1) / ‖x‖ * ψ(‖x‖))` equals both
   `∫_{sphere 0 R} ψ(R) dμHE[d - 1]` and `∫ x, ψ ‖x‖ ∂euclideanSurfaceMeasure (ball 0 R)`.
3. **Global `C¹` radial vector fields (`TauCeti.radialVectorField`)**: for `ψ ∈ C¹([0, ∞))`
   satisfying `ψ 0 = 0` and `derivWithin ψ (Set.Ici 0) 0 = 0`, `x ↦ (ψ ‖x‖ / ‖x‖) • x` (vanishing
   at `0`) is globally `C¹`, has divergence `ψ'(‖x‖) + (d - 1) / ‖x‖ * ψ(‖x‖)` for `x ≠ 0`, and
   satisfies `∫_Ω (ψ'(‖x‖) + (d - 1) / ‖x‖ * ψ(‖x‖)) ≤ ∫_{∂Ω} |ψ(‖x‖)| dσ_Ω` on bounded Lipschitz
   domains `Ω ⊆ ℝ^d`.

## Main declarations

* `Set.IsLipschitzDomainWith.abs_integral_trace_fderiv_le_frontier`,
  `Set.IsLipschitzDomainWith.integral_trace_fderiv_le_frontier`,
  `MeasureTheory.IsBoundedLipschitzDomain.abs_integral_trace_fderiv_le_frontier`,
  `MeasureTheory.IsBoundedLipschitzDomain.integral_trace_fderiv_le_frontier`,
  `MeasureTheory.IsBoundedLipschitzDomain.integral_trace_fderiv_le_euclideanSurfaceMeasure`.
* `TauCeti.setIntegral_ball_trace_fderiv_eq_sphere`,
  `TauCeti.setIntegral_ball_radial_divergence_eq_sphere`,
  `TauCeti.setIntegral_ball_radial_divergence_eq_euclideanSurfaceMeasure`.
* `TauCeti.radialVectorField`, `TauCeti.radialVectorField_def`, `TauCeti.radialVectorField_zero`,
  `TauCeti.radialVectorField_of_ne_zero`, `TauCeti.norm_radialVectorField`,
  `TauCeti.contDiff_radialVectorField`, `TauCeti.trace_fderiv_radialVectorField`,
  `MeasureTheory.IsBoundedLipschitzDomain.integral_radial_divergence_le_euclideanSurfaceMeasure`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open PaperLib.Geometry.MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace TauCeti

/-! ### 1. Gauss–Green Divergence Inequalities on Product Lipschitz Domains -/

section ProductGaussGreen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Gauss–Green divergence inequality (absolute-value form) on bounded Lipschitz domains.**
For every bounded Lipschitz domain `Ω` in `WithLp 2 (ℝ × E)` and every `C¹` vector field
`φ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)`,
`|∫ x in Ω, tr(Dφ x)| ≤ ∫ y in frontier Ω, ‖φ y‖ ∂μHE[finrank ℝ (WithLp 2 (ℝ × E)) - 1]`. -/
theorem _root_.Set.IsLipschitzDomainWith.abs_integral_trace_fderiv_le_frontier
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Ω)
    {φ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hφ : ContDiff ℝ 1 φ) :
    |∫ x in Ω, LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (fderiv ℝ φ x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))| ≤
      ∫ y in frontier Ω, ‖φ y‖ ∂μHE[finrank ℝ (WithLp 2 (ℝ × E)) - 1] := by
  let W := WithLp 2 (ℝ × E)
  let rb := reducedBoundary volume (⊤ : Opens W) Ω
  let ν := outerNormal volume (⊤ : Opens W) Ω
  let k := finrank ℝ W - 1
  obtain ⟨hΩopen, -⟩ := (Set.isLipschitzDomainWith_iff ..).1 hΩ
  have hKc : IsCompact (closure Ω) := isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨χ, hχ, _, hχ1, hχc, _⟩ := hKc.exists_contDiff_cutoff isOpen_univ (subset_univ _)
  let φ' : W → W := fun x ↦ χ x • φ x
  have hφ' : ContDiff ℝ 1 φ' := (hχ.of_le (by simp)).smul hφ
  have h_eq_on : ∀ x ∈ closure Ω, φ' =ᶠ[𝓝 x] φ := fun x hx ↦ by
    filter_upwards [isOpen_interior.mem_nhds (hχ1 hx)] with y hy
    simp [φ', show χ y = 1 from interior_subset hy]
  have hGG :=
    (hΩ.hasLocallyFinitePerimeterOn hb).integral_trace_fderiv_eq_integral_inner_outerNormal
      hφ' hχc.smul_right (subset_univ _)
  have hLHS : ∫ x in Ω, LinearMap.trace ℝ W (fderiv ℝ φ x : W →ₗ[ℝ] W) =
      ∫ x in Ω, LinearMap.trace ℝ W (fderiv ℝ φ' x : W →ₗ[ℝ] W) :=
    setIntegral_congr_fun hΩopen.measurableSet fun x hx ↦ by
      rw [(h_eq_on x (subset_closure hx)).fderiv_eq]
  have hRHS : ∫ y in rb, ⟪φ' y, ν y⟫_ℝ ∂μHE[k] = ∫ y in rb, ⟪φ y, ν y⟫_ℝ ∂μHE[k] :=
    setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun y hy ↦ by
      rw [(h_eq_on y (frontier_subset_closure (reducedBoundary_subset_frontier hy))).eq_of_nhds]
  change |∫ x in Ω, LinearMap.trace ℝ W (fderiv ℝ φ x : W →ₗ[ℝ] W)| ≤
    ∫ y in frontier Ω, ‖φ y‖ ∂μHE[k]
  rw [hLHS, hGG, hRHS]
  have hfr_cpt : IsCompact (frontier Ω) :=
    isCompact_of_isClosed_isBounded isClosed_frontier (hb.closure.subset frontier_subset_closure)
  obtain ⟨y₀, hM_bound⟩ := hfr_cpt.exists_bound_of_continuousOn hφ.continuous.norm.continuousOn
  have hint_fr : IntegrableOn (fun y ↦ ‖φ y‖) (frontier Ω) μHE[k] :=
    Measure.integrableOn_of_bounded (hΩ.euclideanHausdorffMeasure_frontier_lt_top hb).ne
      hφ.continuous.norm.aestronglyMeasurable (M := y₀)
      ((ae_restrict_mem isClosed_frontier.measurableSet).mono fun y hy ↦ by
        simpa using hM_bound y hy)
  have hint_rb : IntegrableOn (fun y ↦ ‖φ y‖) rb μHE[k] :=
    hint_fr.mono_set reducedBoundary_subset_frontier
  have hint_in : IntegrableOn (fun y ↦ ⟪φ y, ν y⟫_ℝ) rb μHE[k] := by
    have hcongr : EqOn (fun y ↦ ⟪φ y, ν y⟫_ℝ)
        (fun y ↦ ⟪φ y, outerNormalBorel volume (⊤ : Opens W) Ω y⟫_ℝ) rb := fun y hy ↦ by
      dsimp only [ν]; rw [outerNormalBorel_of_mem hy]
    rw [integrableOn_congr_fun hcongr measurableSet_reducedBoundary_measurability]
    refine hint_rb.mono' ((continuous_inner.measurable.comp
      (hφ.continuous.measurable.prodMk measurable_outerNormalBorel)).aestronglyMeasurable
      |>.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with y hy
    rw [outerNormalBorel_of_mem hy]
    simpa [Real.norm_eq_abs, norm_outerNormal hy] using
      abs_real_inner_le_norm (φ y) (outerNormal volume (⊤ : Opens W) Ω y)
  rw [← Real.norm_eq_abs]
  calc ‖∫ y in rb, ⟪φ y, ν y⟫_ℝ ∂μHE[k]‖
      ≤ ∫ y in rb, ‖⟪φ y, ν y⟫_ℝ‖ ∂μHE[k] := norm_integral_le_integral_norm _
    _ ≤ ∫ y in rb, ‖φ y‖ ∂μHE[k] :=
        setIntegral_mono_on hint_in.norm hint_rb measurableSet_reducedBoundary_measurability
          fun y hy ↦ by
          dsimp only [ν]
          simpa [Real.norm_eq_abs, norm_outerNormal hy] using
            abs_real_inner_le_norm (φ y) (outerNormal volume (⊤ : Opens W) Ω y)
    _ ≤ ∫ y in frontier Ω, ‖φ y‖ ∂μHE[k] :=
        setIntegral_mono_set hint_fr (Eventually.of_forall fun _ ↦ norm_nonneg _)
          reducedBoundary_subset_frontier.eventuallySubset

/-- **Gauss–Green divergence inequality on bounded Lipschitz domains.** For every bounded
Lipschitz domain `Ω` in `WithLp 2 (ℝ × E)` and every `C¹` vector field `φ`,
`∫ x in Ω, tr(Dφ x) ≤ ∫ y in frontier Ω, ‖φ y‖ ∂μHE[finrank ℝ (WithLp 2 (ℝ × E)) - 1]`. -/
theorem _root_.Set.IsLipschitzDomainWith.integral_trace_fderiv_le_frontier
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Ω)
    {φ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in Ω, LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (fderiv ℝ φ x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) ≤
      ∫ y in frontier Ω, ‖φ y‖ ∂μHE[finrank ℝ (WithLp 2 (ℝ × E)) - 1] :=
  (le_abs_self _).trans (hΩ.abs_integral_trace_fderiv_le_frontier hb hφ)

end ProductGaussGreen

end TauCeti

namespace MeasureTheory

/-! ### 2. Transport to Euclidean Bounded Lipschitz Domains -/

section EuclideanGaussGreen

open TauCeti TauCeti.PDE

private lemma trace_fderiv_conj_linearIsometryEquiv_euc {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (e : F ≃ₗᵢ[ℝ] G) (f : F → F) (hf : Differentiable ℝ f) (w : G) :
    LinearMap.trace ℝ G (fderiv ℝ (fun z ↦ e (f (e.symm z))) w : G →ₗ[ℝ] G) =
      LinearMap.trace ℝ F (fderiv ℝ f (e.symm w) : F →ₗ[ℝ] F) := by
  have hf_at : HasFDerivAt (fun z ↦ e (f (e.symm z)))
      (e.toContinuousLinearMap.comp
        ((fderiv ℝ f (e.symm w)).comp e.symm.toContinuousLinearMap)) w :=
    e.toContinuousLinearMap.hasFDerivAt.comp w
      ((hf (e.symm w)).hasFDerivAt.comp w e.symm.toContinuousLinearMap.hasFDerivAt)
  let b := stdOrthonormalBasis ℝ F
  rw [hf_at.fderiv, LinearMap.trace_eq_sum_inner _ (b.map e), LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [OrthonormalBasis.map_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply]
  change ⟪e (b i), e ((fderiv ℝ f (e.symm w)) (e.symm (e (b i))))⟫_ℝ = _
  rw [e.symm_apply_apply, e.inner_map_map]

private lemma measurePreserving_euclideanHausdorffMeasure_of_linearIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (k : ℕ) (e : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving e μHE[k] μHE[k] where
  measurable := e.continuous.measurable
  map_eq := by
    ext s hs
    have hpre : e ⁻¹' s = e.symm '' s := by ext x; simp [e.symm_apply_eq]
    rw [Measure.map_apply e.continuous.measurable hs, hpre]
    simpa using e.symm.isometry.euclideanHausdorffMeasure_image (d := k) (s := s)

/-- **Euclidean Gauss–Green divergence inequality (absolute-value form).** For every bounded
Lipschitz domain `Ω ⊆ ℝ^d` and every `C¹` vector field `φ : ℝ^d → ℝ^d`,
`|∫ x in Ω, tr(Dφ x)| ≤ ∫ y in frontier Ω, ‖φ y‖ ∂μHE[d - 1]`. -/
theorem IsBoundedLipschitzDomain.abs_integral_trace_fderiv_le_frontier {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiff ℝ 1 φ) :
    |∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| ≤
      ∫ y in frontier Ω, ‖φ y‖ ∂μHE[d - 1] := by
  let X := EuclideanSpace ℝ (Fin d)
  let Y := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))
  have hd : 0 < d := hΩ.dim_pos
  obtain ⟨L, hLD, hbdd⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let e := euclideanSplitEquiv hd
  let me := e.toHomeomorph.toMeasurableEquiv
  let ψ : Y → Y := fun z ↦ e (φ (e.symm z))
  have hψ : ContDiff ℝ 1 ψ := e.contDiff.comp (hφ.comp e.symm.contDiff)
  have hLHS : ∫ x in Ω, LinearMap.trace ℝ X (fderiv ℝ φ x : X →ₗ[ℝ] X) =
      ∫ z in e '' Ω, LinearMap.trace ℝ Y (fderiv ℝ ψ z : Y →ₗ[ℝ] Y) := by
    have hmp : MeasurePreserving me volume volume := measurePreserving_euclideanSplitEquiv hd
    rw [show (e '' Ω) = me '' Ω from rfl, hmp.setIntegral_image_emb me.measurableEmbedding]
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
    have htr := trace_fderiv_conj_linearIsometryEquiv_euc e φ (hφ.differentiable one_ne_zero) (e x)
    rw [e.symm_apply_apply] at htr; exact htr.symm
  have hdim : finrank ℝ Y - 1 = d - 1 := by
    rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hRHS : ∫ y in frontier Ω, ‖φ y‖ ∂μHE[d - 1] =
      ∫ w in frontier (e '' Ω), ‖ψ w‖ ∂μHE[finrank ℝ Y - 1] := by
    have himg : frontier (e '' Ω) = me '' frontier Ω := (e.toHomeomorph.image_frontier Ω).symm
    have hmp : MeasurePreserving me μHE[d - 1] μHE[d - 1] :=
      measurePreserving_euclideanHausdorffMeasure_of_linearIsometryEquiv (d - 1) e
    rw [hdim, himg, hmp.setIntegral_image_emb me.measurableEmbedding]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ ↦ ?_
    change ‖φ x‖ = ‖ψ (e x)‖; simp [ψ, e.norm_map, e.symm_apply_apply]
  change |∫ x in Ω, LinearMap.trace ℝ X (fderiv ℝ φ x : X →ₗ[ℝ] X)| ≤ _
  rw [hLHS, hRHS]
  exact hLD.abs_integral_trace_fderiv_le_frontier hbdd hψ

/-- **Euclidean Gauss–Green divergence inequality.** For every bounded Lipschitz domain `Ω ⊆ ℝ^d`
and every `C¹` vector field `φ : ℝ^d → ℝ^d`,
`∫ x in Ω, tr(Dφ x) ≤ ∫ y in frontier Ω, ‖φ y‖ ∂μHE[d - 1]`. -/
theorem IsBoundedLipschitzDomain.integral_trace_fderiv_le_frontier {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≤
      ∫ y in frontier Ω, ‖φ y‖ ∂μHE[d - 1] :=
  (le_abs_self _).trans (hΩ.abs_integral_trace_fderiv_le_frontier hφ)

/-- **Euclidean Gauss–Green divergence inequality against
`TauCeti.PDE.euclideanSurfaceMeasure`.** -/
theorem IsBoundedLipschitzDomain.integral_trace_fderiv_le_euclideanSurfaceMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≤
      ∫ y, ‖φ y‖ ∂TauCeti.PDE.euclideanSurfaceMeasure Ω := by
  simpa only [TauCeti.PDE.euclideanSurfaceMeasure_def] using
    hΩ.integral_trace_fderiv_le_frontier hφ

end EuclideanGaussGreen

end MeasureTheory

namespace TauCeti

/-! ### 3. Exact Ball Gauss–Green and Radial Divergence Equalities -/

section BallGaussGreen

private lemma continuous_trace_fderiv_ball {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {ψ : F → F} (hψ : ContDiff ℝ 1 ψ) :
    Continuous (fun x ↦ LinearMap.trace ℝ F (fderiv ℝ ψ x : F →ₗ[ℝ] F)) := by
  simp_rw [fun x ↦
    LinearMap.trace_eq_sum_inner (fderiv ℝ ψ x : F →ₗ[ℝ] F) (stdOrthonormalBasis ℝ F)]
  exact continuous_finsetSum _ fun i _ ↦
    continuous_const.inner ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)

private lemma trace_smulRight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (α : E →L[ℝ] ℝ) (v : E) :
    LinearMap.trace ℝ E ((α.smulRight v : E →L[ℝ] E) : E →ₗ[ℝ] E) = α v := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
    real_inner_smul_right]
  have hsum : ∑ i, α (b i) * ⟪b i, v⟫_ℝ = α (∑ i, ⟪b i, v⟫_ℝ • b i) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  rw [hsum, b.sum_repr']

private lemma hasFDerivAt_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) : HasFDerivAt norm (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hsq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have h1 := ((hasDerivAt_id (‖x‖ ^ 2)).sqrt hsq).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [show ((fun y ↦ √(id y)) ∘ fun t : E ↦ ‖t‖ ^ 2) = norm from
    funext fun t ↦ Real.sqrt_sq (norm_nonneg t)] at h1
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
  simp only [smul_apply, id_eq, Real.sqrt_sq (norm_nonneg x), smul_eq_mul, innerSL_apply_apply]
  field_simp [norm_ne_zero_iff.2 hx]; ring

private lemma continuous_sphere_radial_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (h1 : 1 ≤ finrank ℝ E) {φ : E → E} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun ρ : ℝ ↦ ρ ^ (finrank ℝ E - 1) *
      ∫ u in sphere (0 : E) 1, ⟪φ (ρ • u), u⟫_ℝ ∂μHE[finrank ℝ E - 1]) := by
  have hNontriv : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  have hm₁_lt : μHE[finrank ℝ E - 1] (sphere (0 : E) 1) < ⊤ := by
    rw [euclideanHausdorffMeasure_sphere (0 : E) one_pos]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top)
      (by simp)
  refine (continuous_pow (finrank ℝ E - 1)).mul (continuous_iff_continuousAt.2 fun t ↦ ?_)
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let m₁ : ℝ := (μHE[finrank ℝ E - 1] : Measure E).real (sphere (0 : E) 1)
  have hm₁ : 0 ≤ m₁ := ENNReal.toReal_nonneg
  have huc : UniformContinuousOn φ (closedBall (0 : E) (|t| + 1)) :=
    (isCompact_closedBall (0 : E) (|t| + 1)).uniformContinuousOn_of_continuous
      hφ.continuous.continuousOn
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (m₁ + 1))
    (div_pos hε (by positivity))
  refine Metric.eventually_nhds_iff.2 ⟨min δ₁ 1, lt_min hδ₁ one_pos, fun ρ hρ ↦ ?_⟩
  have hρ_le : |ρ| ≤ |t| + 1 := by
    have hsub : |ρ - t| < 1 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hρ) (min_le_right _ _)
    linarith [abs_sub_abs_le_abs_sub ρ t]
  have hint_sph : ∀ s : ℝ, IntegrableOn (fun u : E ↦ ⟪φ (s • u), u⟫_ℝ) (sphere (0 : E) 1)
      μHE[finrank ℝ E - 1] := fun s ↦ by
    have hc : Continuous fun u : E ↦ ⟪φ (s • u), u⟫_ℝ :=
      continuous_inner.comp ((hφ.continuous.comp (continuous_const.smul continuous_id)).prodMk
        continuous_id)
    obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hc.norm.continuousOn
    exact Measure.integrableOn_of_bounded hm₁_lt.ne hc.aestronglyMeasurable (M := M)
      ((ae_restrict_mem isClosed_sphere.measurableSet).mono fun u hu ↦ by simpa using hM u hu)
  rw [Real.dist_eq, ← integral_sub (hint_sph ρ) (hint_sph t), ← Real.norm_eq_abs]
  have hpt_le : ∀ u ∈ sphere (0 : E) 1,
      ‖⟪φ (ρ • u), u⟫_ℝ - ⟪φ (t • u), u⟫_ℝ‖ ≤ ε / (m₁ + 1) := fun u hu ↦ by
    have hnu : ‖u‖ = 1 := by simpa using hu
    have h1' : ρ • u ∈ closedBall (0 : E) (|t| + 1) := by
      rw [mem_closedBall_zero_iff, norm_smul, hnu, mul_one, Real.norm_eq_abs]; exact hρ_le
    have h2' : t • u ∈ closedBall (0 : E) (|t| + 1) := by
      rw [mem_closedBall_zero_iff, norm_smul, hnu, mul_one, Real.norm_eq_abs]; linarith
    have hd : dist (ρ • u) (t • u) < δ₁ := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, hnu, mul_one, Real.norm_eq_abs]
      exact lt_of_lt_of_le (by simpa [Real.dist_eq] using hρ) (min_le_left _ _)
    rw [Real.norm_eq_abs, ← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      (by simpa [hnu, dist_eq_norm] using (hδ₁_uc (ρ • u) h1' (t • u) h2' hd).le)
  calc ‖∫ u in sphere (0 : E) 1, (⟪φ (ρ • u), u⟫_ℝ - ⟪φ (t • u), u⟫_ℝ) ∂μHE[finrank ℝ E - 1]‖
      ≤ ∫ u in sphere (0 : E) 1, ‖⟪φ (ρ • u), u⟫_ℝ - ⟪φ (t • u), u⟫_ℝ‖
          ∂μHE[finrank ℝ E - 1] := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in sphere (0 : E) 1, (ε / (m₁ + 1)) ∂μHE[finrank ℝ E - 1] :=
        setIntegral_mono_on ((hint_sph ρ).sub (hint_sph t)).norm
          (integrableOn_const (hs := hm₁_lt.ne)) isClosed_sphere.measurableSet hpt_le
    _ = (ε / (m₁ + 1)) * m₁ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith

private lemma integrableOn_smoothTransition_radial
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [DecidableEq E]
    {r R : ℝ} (hRr : 0 < R - r) {φ : E → E} (hφ : ContDiff ℝ 1 φ) :
    let w : ℝ → ℝ := fun ρ ↦ (R - r)⁻¹ * deriv Real.smoothTransition ((R - ρ) / (R - r))
    IntegrableOn (fun x : E ↦ if x = 0 then 0 else w ‖x‖ * ⟪φ x, ‖x‖⁻¹ • x⟫_ℝ) (ball 0 R) := by
  intro w
  let G : E → ℝ := fun x ↦ if x = 0 then 0 else w ‖x‖ * ⟪φ x, ‖x‖⁻¹ • x⟫_ℝ
  have hmeas_diff : MeasurableSet (ball (0 : E) R \ {(0 : E)}) :=
    measurableSet_ball.diff (measurableSet_singleton 0)
  have hG_cont : ContinuousOn G (ball (0 : E) R \ {(0 : E)}) := by
    refine ContinuousOn.congr (f := fun x ↦ w ‖x‖ * ⟪φ x, ‖x‖⁻¹ • x⟫_ℝ) ?_ fun x hx ↦ by
      simp [G, show x ≠ 0 from by simpa using hx.2]
    have hw_cont : Continuous w := continuous_const.mul
      ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl |>.comp
        ((continuous_const.sub continuous_id).div_const _))
    exact (hw_cont.continuousOn.comp continuous_norm.continuousOn (fun _ _ ↦ mem_univ _)).mul
      (continuous_inner.continuousOn.comp (hφ.continuous.continuousOn.prodMk
        ((continuousOn_inv₀.comp continuous_norm.continuousOn
          (fun x hx ↦ norm_ne_zero_iff.2 (by simpa using hx.2))).smul continuousOn_id))
          (fun _ _ ↦ mem_univ _))
  obtain ⟨M₁, hM₁⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hφ.continuous.norm.continuousOn
  have h_ind_int : IntegrableOn ((ball (0 : E) R \ {(0 : E)}).indicator G) (ball (0 : E) R) := by
    refine Measure.integrableOn_of_bounded measure_ball_lt_top.ne
      ((aestronglyMeasurable_indicator_iff hmeas_diff).2 (hG_cont.aestronglyMeasurable hmeas_diff))
      (M := (R - r)⁻¹ * max M₁ 0 * max M₂ 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    by_cases hx0 : x ∈ ({(0 : E)} : Set E)
    · rw [Set.indicator_of_notMem (by simp [hx0]), norm_zero]; positivity
    · rw [Set.indicator_of_mem (by simp [hx, hx0])]
      have hne : x ≠ 0 := by simpa using hx0
      have hnx : 0 < ‖x‖ := norm_pos_iff.2 hne
      have hd_le : |deriv Real.smoothTransition ((R - ‖x‖) / (R - r))| ≤ max M₁ 0 :=
        (show |deriv Real.smoothTransition ((R - ‖x‖) / (R - r))| ≤ M₁ by
          simpa [Real.norm_eq_abs] using hM₁ _).trans (le_max_left _ _)
      have h1 : |w ‖x‖| ≤ (R - r)⁻¹ * max M₁ 0 := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hRr)]
        exact mul_le_mul_of_nonneg_left hd_le (inv_nonneg.2 hRr.le)
      have h2 : |⟪φ x, ‖x‖⁻¹ • x⟫_ℝ| ≤ max M₂ 0 := by
        have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hnx.le, inv_mul_cancel₀ hnx.ne']
        have hφ_le : ‖φ x‖ ≤ max M₂ 0 :=
          (show ‖φ x‖ ≤ M₂ by simpa using hM₂ x (ball_subset_closedBall hx)).trans (le_max_left _ _)
        exact (abs_real_inner_le_norm _ _).trans (by simpa [hunit] using hφ_le)
      rw [show G x = w ‖x‖ * ⟪φ x, ‖x‖⁻¹ • x⟫_ℝ from by simp [G, hne], Real.norm_eq_abs, abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (inv_nonneg.2 hRr.le) (le_max_right _ _))
  refine h_ind_int.congr ?_
  have hae_ne : ∀ᵐ x ∂(volume : Measure E), x ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hae_ne] with x hx hne
  exact Set.indicator_of_mem (mem_sdiff_singleton.2 ⟨hx, hne⟩) G

private lemma setIntegral_ball_smoothTransition_eq_Ioo
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (h1 : 1 ≤ finrank ℝ E)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {φ : E → E} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in ball (0 : E) R, Real.smoothTransition ((R - ‖x‖) / (R - r)) *
        LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) =
      ∫ ρ in Ioo r R, ((R - r)⁻¹ * deriv Real.smoothTransition ((R - ρ) / (R - r))) *
        (ρ ^ (finrank ℝ E - 1) *
          ∫ u in sphere (0 : E) 1, ⟪φ (ρ • u), u⟫_ℝ ∂μHE[finrank ℝ E - 1]) := by
  classical
  have hNontriv : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  have hRr : 0 < R - r := sub_pos.2 hrR
  let divφ : E → ℝ := fun x ↦ LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E)
  let χ : E → ℝ := fun x ↦ Real.smoothTransition ((R - ‖x‖) / (R - r))
  let Φ : E → E := fun x ↦ χ x • φ x
  let w : ℝ → ℝ := fun ρ ↦ (R - r)⁻¹ * deriv Real.smoothTransition ((R - ρ) / (R - r))
  let G : E → ℝ := fun x ↦ if x = 0 then 0 else w ‖x‖ * ⟪φ x, ‖x‖⁻¹ • x⟫_ℝ
  have hχ_loc0 : χ =ᶠ[𝓝 (0 : E)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
    exact Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ hRr, one_mul]; linarith [mem_ball_zero_iff.1 hy])
  have hχ_cd : ContDiff ℝ 1 χ := contDiff_iff_contDiffAt.2 fun x ↦ by
    by_cases hx0 : x = 0
    · exact hx0 ▸ contDiffAt_const.congr_of_eventuallyEq hχ_loc0
    · exact Real.smoothTransition.contDiff.contDiffAt.comp x
        ((contDiffAt_const.sub (contDiffAt_norm ℝ hx0)).div_const (R - r))
  have hχ_cpt : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R) fun x hx ↦ by
      by_contra hnx
      exact hx (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (le_of_not_ge (by simpa [mem_closedBall_zero_iff] using hnx))) hRr.le))
  have hpt_ball : ∀ x ∈ ball (0 : E) R,
      LinearMap.trace ℝ E (fderiv ℝ Φ x : E →ₗ[ℝ] E) = χ x * divφ x - G x := fun x _ ↦ by
    have hfd_Φ : fderiv ℝ Φ x = χ x • fderiv ℝ φ x + (fderiv ℝ χ x).smulRight (φ x) :=
      ((hχ_cd.differentiable one_ne_zero x).hasFDerivAt.smul
        (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
    have htr : LinearMap.trace ℝ E (fderiv ℝ Φ x : E →ₗ[ℝ] E) =
        fderiv ℝ χ x (φ x) + χ x * divφ x := by
      rw [hfd_Φ, add_comm]
      change LinearMap.trace ℝ E (((fderiv ℝ χ x).smulRight (φ x) : E →L[ℝ] E) +
          χ x • fderiv ℝ φ x : E →ₗ[ℝ] E) = _
      rw [map_add, LinearMap.map_smul, smul_eq_mul, trace_smulRight]
    rw [htr]
    by_cases hx0 : x = 0
    · subst hx0; simp [G, hχ_loc0.fderiv_eq]
    · have harg_d : HasFDerivAt (fun y ↦ (R - ‖y‖) / (R - r))
          ((-(R - r)⁻¹ * ‖x‖⁻¹) • innerSL ℝ x) x :=
        (((hasFDerivAt_const R x).sub (hasFDerivAt_norm_of_ne_zero hx0)).mul_const
          (R - r)⁻¹).congr_fderiv (ContinuousLinearMap.ext fun y ↦ by simp; ring)
      have hχ_d : HasFDerivAt χ _ x :=
        (Real.smoothTransition.contDiff.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt
          x harg_d
      rw [hχ_d.fderiv]
      simp only [G, hx0, ↓reduceIte, w, smul_apply, smul_eq_mul, innerSL_apply_apply,
        real_inner_smul_right, real_inner_comm x (φ x)]
      ring
  have hzero_ball : ∫ x in ball (0 : E) R, (χ x * divφ x - G x) = 0 := by
    have hzero := integral_trace_fderiv_eq_zero (mu := (volume : Measure E)) (W := Φ)
      (hχ_cd.smul hφ) hχ_cpt.smul_right
    have hcompl : ∀ x ∉ closedBall (0 : E) R,
        LinearMap.trace ℝ E (fderiv ℝ Φ x : E →ₗ[ℝ] E) = 0 := fun x hx ↦ by
      have hloc : Φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
        have hyR : R < ‖y‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hy)
        have hle : (R - ‖y‖) / (R - r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hRr.le
        simp [Φ, χ, Real.smoothTransition.zero_of_nonpos hle]
      simp [hloc.fderiv_eq]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      ← integral_indicator isClosed_closedBall.measurableSet] at hzero
    have hae_ball : (closedBall (0 : E) R).indicator
          (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ Φ x : E →ₗ[ℝ] E)) =ᵐ[volume]
        (ball (0 : E) R).indicator
          (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ Φ x : E →ₗ[ℝ] E)) := by
      have hae_sph : ∀ᵐ x ∂(volume : Measure E), x ∉ sphere (0 : E) R := by
        rw [ae_iff]
        have hset : {x : E | ¬ x ∉ sphere (0 : E) R} = sphere (0 : E) R := by ext x; simp
        rw [hset]; exact Measure.addHaar_sphere (volume : Measure E) (0 : E) R
      filter_upwards [hae_sph] with x hx
      by_cases hxb : x ∈ ball (0 : E) R
      · simp [hxb, ball_subset_closedBall hxb]
      · have hxc : x ∉ closedBall (0 : E) R := fun hc ↦ hxb (mem_ball_zero_iff.2
          (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hc) (mem_sphere_zero_iff_norm.not.1 hx)))
        simp [hxb, hxc]
    rw [integral_congr_ae hae_ball, integral_indicator measurableSet_ball] at hzero
    rw [← setIntegral_congr_fun measurableSet_ball hpt_ball, hzero]
  have hχdiv_int : IntegrableOn (fun x ↦ χ x * divφ x) (ball (0 : E) R) := by
    have hc : Continuous (fun x ↦ χ x * divφ x) :=
      hχ_cd.continuous.mul (continuous_trace_fderiv_ball hφ)
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hc.norm.continuousOn
    exact Measure.integrableOn_of_bounded measure_ball_lt_top.ne hc.aestronglyMeasurable (M := M)
      ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
        simpa using hM x (ball_subset_closedBall hx))
  have hG_int : IntegrableOn G (ball (0 : E) R) := integrableOn_smoothTransition_radial hRr hφ
  have hsplit : ∫ x in ball (0 : E) R, χ x * divφ x = ∫ x in ball (0 : E) R, G x :=
    sub_eq_zero.1 ((integral_sub hχdiv_int hG_int).symm.trans hzero_ball)
  rw [hsplit, setIntegral_ball_eq_integral_Ioo_setIntegral_sphere 0 R hG_int]
  let h : ℝ → ℝ := fun ρ ↦
    ρ ^ (finrank ℝ E - 1) * ∫ u in sphere (0 : E) 1, ⟪φ (ρ • u), u⟫_ℝ ∂μHE[finrank ℝ E - 1]
  have h_eq_Ioo : ∀ ρ ∈ Ioo 0 R,
      ∫ y in sphere (0 : E) ρ, G y ∂μHE[finrank ℝ E - 1] =
        (Ioo r R).indicator (fun ρ ↦ w ρ * h ρ) ρ := fun ρ hρ ↦ by
    have hcongr : EqOn G (fun y ↦ w ρ * ⟪φ y, ρ⁻¹ • y⟫_ℝ) (sphere (0 : E) ρ) := fun y hy ↦ by
      have hny : ‖y‖ = ρ := by simpa using hy
      simp [G, norm_pos_iff.1 (hny ▸ hρ.1), hny]
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hcongr, integral_const_mul,
      setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (finrank ℝ E - 1) 0 hρ.1, smul_eq_mul]
    have hsp_eq : ∫ u in sphere (0 : E) 1, ⟪φ (0 + ρ • u), ρ⁻¹ • (0 + ρ • u)⟫_ℝ
          ∂μHE[finrank ℝ E - 1] =
        ∫ u in sphere (0 : E) 1, ⟪φ (ρ • u), u⟫_ℝ ∂μHE[finrank ℝ E - 1] := by
      simp [inv_smul_smul₀ hρ.1.ne']
    rw [hsp_eq]
    change w ρ * h ρ = (Ioo r R).indicator (fun ρ ↦ w ρ * h ρ) ρ
    by_cases hρ_mem : ρ ∈ Ioo r R
    · rw [indicator_of_mem hρ_mem]
    · rw [indicator_of_notMem hρ_mem]
      have hρ_le : ρ ≤ r := by
        simp only [mem_Ioo, not_and, not_lt] at hρ_mem
        exact le_of_not_gt fun hgt ↦ (hρ_mem hgt).not_gt hρ.2
      by_cases hlt : ρ < r
      · exact mul_eq_zero_of_left (mul_eq_zero_of_right _ (Real.smoothTransition.deriv_of_one_lt
          (by rw [lt_div_iff₀ hRr, one_mul]; linarith))) _
      · have hρr : ρ = r := le_antisymm hρ_le (le_of_not_gt hlt)
        subst hρr
        have hd1 : deriv Real.smoothTransition 1 = 0 := by
          have heq : EqOn Real.smoothTransition (fun _ : ℝ ↦ (1 : ℝ)) (Ici 1) :=
            fun _ ht ↦ Real.smoothTransition.one_of_one_le ht
          have hd_w : derivWithin Real.smoothTransition (Ici 1) 1 = 0 := by
            rw [derivWithin_congr heq (Real.smoothTransition.one_of_one_le le_rfl)]; simp
          rw [← (Real.smoothTransition.contDiff.differentiable one_ne_zero
            1).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 1), hd_w]
        dsimp only [w]; rw [div_self hRr.ne', hd1, mul_zero, zero_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo h_eq_Ioo, ← integral_indicator measurableSet_Ioo,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun ρ ↦ ?_)
  by_cases hρ_mem : ρ ∈ Ioo r R
  · simp [hρ_mem, hr.trans hρ_mem.1, hρ_mem.2, w, h]
  · simp [hρ_mem]

private lemma tendsto_integral_Ioo_smoothTransition_mul
    {R : ℝ} {r : ℕ → ℝ} (hr_lt : ∀ n, r n < R) (hr_lim : Tendsto r atTop (𝓝 R))
    {h : ℝ → ℝ} (h_cont : Continuous h) :
    Tendsto (fun n ↦ ∫ ρ in Ioo (r n) R,
        ((R - r n)⁻¹ * deriv Real.smoothTransition ((R - ρ) / (R - r n))) * h ρ)
      atTop (𝓝 (h R)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδ_h⟩ := Metric.eventually_nhds_iff.1
    (Metric.tendsto_nhds.1 (h_cont.tendsto R) (ε / 2) (half_pos hε))
  refine (hr_lim.eventually (Ioi_mem_nhds (sub_lt_self R hδ))).mono fun n hn ↦ ?_
  have hRr : 0 < R - r n := sub_pos.2 (hr_lt n)
  let w : ℝ → ℝ := fun ρ ↦ (R - r n)⁻¹ * deriv Real.smoothTransition ((R - ρ) / (R - r n))
  have hw_nn : ∀ ρ, 0 ≤ w ρ := fun ρ ↦
    mul_nonneg (inv_nonneg.2 hRr.le) Real.smoothTransition.monotone.deriv_nonneg
  have hw_cont : Continuous w := continuous_const.mul
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl |>.comp
      ((continuous_const.sub continuous_id).div_const _))
  have hw_int_one : ∫ ρ in Ioo (r n) R, w ρ = 1 := by
    have hFTC : ∫ ρ in (r n)..R, w ρ = (-Real.smoothTransition ((R - R) / (R - r n))) -
        (-Real.smoothTransition ((R - r n) / (R - r n))) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ -Real.smoothTransition ((R - t) / (R - r n)))
        (fun ρ _ ↦ ?_) (hw_cont.intervalIntegrable _ _)
      have harg : HasDerivAt (fun t ↦ (R - t) / (R - r n)) (-(R - r n)⁻¹) ρ :=
        (((hasDerivAt_const ρ R).sub (hasDerivAt_id ρ)).div_const (R - r n)).congr_deriv
          (by simp [div_eq_mul_inv])
      exact (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        _).hasDerivAt.comp ρ harg).neg.congr_deriv (by simp [w]; ring)
    rw [intervalIntegral.integral_of_le (hr_lt n).le, integral_Ioc_eq_integral_Ioo] at hFTC
    rw [hFTC]
    simp [div_self hRr.ne', Real.smoothTransition.zero_of_nonpos,
      Real.smoothTransition.one_of_one_le]
  have hw_i : IntegrableOn w (Ioo (r n) R) :=
    (hw_cont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hwh_i : IntegrableOn (fun ρ ↦ w ρ * h ρ) (Ioo (r n) R) :=
    ((hw_cont.mul h_cont).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have h_diff : (∫ ρ in Ioo (r n) R, w ρ * h ρ) - h R = ∫ ρ in Ioo (r n) R, w ρ * (h ρ - h R) := by
    have h1 : (∫ ρ in Ioo (r n) R, w ρ * h R) = h R := by
      rw [integral_mul_const, hw_int_one, one_mul]
    conv_lhs => rw [← h1]
    rw [← integral_sub hwh_i (hw_i.mul_const (h R))]
    exact setIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ by ring
  have h_dist_bd : ∀ ρ ∈ Ioo (r n) R, |h ρ - h R| ≤ ε / 2 := fun ρ hρ ↦ by
    have hlt : dist ρ R < δ := by rw [Real.dist_eq, abs_of_neg (sub_neg.2 hρ.2)]; linarith [hρ.1]
    exact (show |h ρ - h R| < ε / 2 by simpa [Real.dist_eq] using hδ_h hlt).le
  rw [Real.dist_eq, h_diff, ← Real.norm_eq_abs]
  have hwh_diff_i : IntegrableOn (fun ρ ↦ w ρ * (h ρ - h R)) (Ioo (r n) R) :=
    ((hw_cont.mul (h_cont.sub continuous_const)).continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  calc ‖∫ ρ in Ioo (r n) R, w ρ * (h ρ - h R)‖
      ≤ ∫ ρ in Ioo (r n) R, ‖w ρ * (h ρ - h R)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ρ in Ioo (r n) R, w ρ * (ε / 2) :=
        setIntegral_mono_on hwh_diff_i.norm (hw_i.mul_const (ε / 2)) measurableSet_Ioo fun ρ hρ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn ρ)]
          exact mul_le_mul_of_nonneg_left (h_dist_bd ρ hρ) (hw_nn ρ)
    _ = (∫ ρ in Ioo (r n) R, w ρ) * (ε / 2) := integral_mul_const _ _
    _ = ε / 2 := by rw [hw_int_one, one_mul]
    _ < ε := half_lt_self hε

private lemma setIntegral_ball_zero_trace_fderiv_eq_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (h1 : 1 ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R)
    {φ : E → E} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in ball (0 : E) R, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) =
      ∫ y in sphere (0 : E) R, ⟪φ y, R⁻¹ • y⟫_ℝ ∂μHE[finrank ℝ E - 1] := by
  let divφ : E → ℝ := fun x ↦ LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E)
  let h : ℝ → ℝ := fun ρ ↦ ρ ^ (finrank ℝ E - 1) *
    ∫ u in sphere (0 : E) 1, ⟪φ (ρ • u), u⟫_ℝ ∂μHE[finrank ℝ E - 1]
  have hdiv_cont : Continuous divφ := continuous_trace_fderiv_ball hφ
  let r : ℕ → ℝ := fun n ↦ R * (1 - ((n : ℝ) + 2)⁻¹)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ mul_pos hR (sub_pos.2 (inv_lt_one_of_one_lt₀ (by linarith)))
  have hr_lt : ∀ n, r n < R := fun n ↦ by nlinarith [show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity]
  have hr_lim : Tendsto r atTop (𝓝 R) := by
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [r] using (tendsto_const_nhds (x := R)).mul hsub
  have hLHS_lim : Tendsto (fun n ↦
      ∫ x in ball (0 : E) R, Real.smoothTransition ((R - ‖x‖) / (R - r n)) * divφ x)
      atTop (𝓝 (∫ x in ball (0 : E) R, divφ x)) := by
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hdiv_cont.norm.continuousOn
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max M 0)
      (fun n ↦ (Real.smoothTransition.continuous.comp
        ((continuous_const.sub continuous_norm).div_const _)).mul hdiv_cont |>.aestronglyMeasurable)
      (integrableOn_const (hs := measure_ball_lt_top.ne))
      (fun n ↦ (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      have hdiv_le : |divφ x| ≤ max M 0 :=
        (show |divφ x| ≤ M by simpa using hM x (ball_subset_closedBall hx)).trans (le_max_left _ _)
      exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (abs_nonneg _)).trans
        (by rwa [one_mul])
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hxb : ‖x‖ < R := mem_ball_zero_iff.1 hx
      refine tendsto_const_nhds.congr'
        ((hr_lim.eventually (Ioi_mem_nhds (by linarith))).mono fun n hn ↦ ?_)
      have hge : 1 ≤ (R - ‖x‖) / (R - r n) := by
        rw [le_div_iff₀ (sub_pos.2 (hr_lt n)), one_mul]; linarith
      dsimp only; rw [Real.smoothTransition.one_of_one_le hge, one_mul]
  have h_eq_all : ∫ x in ball (0 : E) R, divφ x = h R :=
    tendsto_nhds_unique hLHS_lim ((tendsto_integral_Ioo_smoothTransition_mul hr_lt hr_lim
      (continuous_sphere_radial_inner h1 hφ)).congr' (Eventually.of_forall fun n ↦
        (setIntegral_ball_smoothTransition_eq_Ioo h1 (hr_pos n) (hr_lt n) hφ).symm))
  rw [show (∫ x in ball (0 : E) R, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E)) =
      ∫ x in ball (0 : E) R, divφ x from rfl, h_eq_all]
  dsimp only [h]
  rw [setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (finrank ℝ E - 1) 0 hR, smul_eq_mul]
  congr 1; simp [inv_smul_smul₀ hR.ne']

/-- **Exact Gauss–Green divergence theorem on open Euclidean balls.** In any finite-dimensional
real inner product space `E` with `1 ≤ finrank ℝ E`, for every `c : E`, `0 < R`, and every `C¹`
vector field `φ : E → E`,
`∫ x in ball c R, tr(Dφ x) = ∫ y in sphere c R, ⟪φ y, R⁻¹ • (y - c)⟫ ∂μHE[finrank ℝ E - 1]`. -/
theorem setIntegral_ball_trace_fderiv_eq_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h1 : 1 ≤ finrank ℝ E) (c : E) {R : ℝ} (hR : 0 < R) {φ : E → E} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in ball c R, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) =
      ∫ y in sphere c R, ⟪φ y, R⁻¹ • (y - c)⟫_ℝ ∂μHE[finrank ℝ E - 1] := by
  let ψ : E → E := fun x ↦ φ (c + x)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_const.add contDiff_id)
  have hpre_ball : (c + ·) ⁻¹' ball c R = ball (0 : E) R := by rw [preimage_add_ball, sub_self]
  have hLHS : ∫ x in ball c R, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) =
      ∫ x in ball (0 : E) R, LinearMap.trace ℝ E (fderiv ℝ ψ x : E →ₗ[ℝ] E) := by
    rw [← hpre_ball, ← (measurePreserving_add_left (volume : Measure E) c).setIntegral_preimage_emb
      (measurableEmbedding_addLeft c), hpre_ball]
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    have hadd_fd : HasFDerivAt (fun y : E ↦ c + y) (ContinuousLinearMap.id ℝ E) x := by
      have h := (hasFDerivAt_const (𝕜 := ℝ) c x).add (hasFDerivAt_id (𝕜 := ℝ) x)
      rwa [zero_add] at h
    have hd : HasFDerivAt ψ (fderiv ℝ φ (c + x)) x := by
      have h := (hφ.differentiable one_ne_zero (c + x)).hasFDerivAt.comp x hadd_fd
      rwa [ContinuousLinearMap.comp_id] at h
    rw [hd.fderiv]
  have hRHS : ∫ y in sphere c R, ⟪φ y, R⁻¹ • (y - c)⟫_ℝ ∂μHE[finrank ℝ E - 1] =
      ∫ y in sphere (0 : E) R, ⟪ψ y, R⁻¹ • y⟫_ℝ ∂μHE[finrank ℝ E - 1] := by
    have hmp_H : MeasurePreserving (c + ·) μHE[finrank ℝ E - 1] μHE[finrank ℝ E - 1] := by
      refine ⟨(continuous_const_add c).measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply (continuous_const_add c).measurable hs,
        show (c + ·) ⁻¹' s = ((-c) + ·) '' s by ext x; simp]
      exact (isometry_add_left (-c)).euclideanHausdorffMeasure_image (d := finrank ℝ E - 1) (s := s)
    have hpre_sph : (c + ·) ⁻¹' sphere c R = sphere (0 : E) R := by ext x; simp
    rw [← hpre_sph, ← hmp_H.setIntegral_preimage_emb (measurableEmbedding_addLeft c), hpre_sph]
    exact setIntegral_congr_fun isClosed_sphere.measurableSet fun x _ ↦ by simp [ψ]
  rw [hLHS, hRHS]; exact setIntegral_ball_zero_trace_fderiv_eq_sphere h1 hR hψ

private lemma abs_radial_div_le {d : ℕ} (hd : 0 < d) {R M r : ℝ} (hr : r ∈ Ioo 0 R)
    {ψ : ℝ → ℝ} (hM : |derivWithin ψ (Icc 0 R) r| ≤ M) (hlip : |ψ r| ≤ M * r) :
    |deriv ψ r + (((d : ℝ) - 1) / r) * ψ r| ≤ M + ((d : ℝ) - 1) * M := by
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
  have h1 : |deriv ψ r| ≤ M := by rwa [← derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
  have h2 : |(((d : ℝ) - 1) / r) * ψ r| ≤ ((d : ℝ) - 1) * M := calc
    |(((d : ℝ) - 1) / r) * ψ r| = (((d : ℝ) - 1) / r) * |ψ r| := by
      rw [abs_mul, abs_div, abs_of_nonneg hd1, abs_of_pos hr.1]
    _ ≤ (((d : ℝ) - 1) / r) * (M * r) := mul_le_mul_of_nonneg_left hlip (div_nonneg hd1 hr.1.le)
    _ = ((d : ℝ) - 1) * M := by field_simp [hr.1.ne']
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma integrableOn_radial_div {d : ℕ} (hd : 0 < d) {R M : ℝ}
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Icc 0 R))
    (hderiv_cont : ContinuousOn (derivWithin ψ (Icc 0 R)) (Icc 0 R))
    (hM_bound : ∀ r ∈ Icc 0 R, |derivWithin ψ (Icc 0 R) r| ≤ M)
    (hψ_lip : ∀ r ∈ Icc 0 R, |ψ r| ≤ M * r) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
        deriv ψ ‖x‖ + (((d : ℝ) - 1) / ‖x‖) * ψ ‖x‖)
      (ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
  let X := EuclideanSpace ℝ (Fin d)
  have hNontriv : Nontrivial X := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; exact hd
  let f : X → ℝ := fun x ↦ deriv ψ ‖x‖ + (((d : ℝ) - 1) / ‖x‖) * ψ ‖x‖
  let S : Set X := ball 0 R \ {0}
  have hmeas_diff : MeasurableSet S := measurableSet_ball.diff (measurableSet_singleton 0)
  have hnorm_mem : MapsTo norm S (Icc 0 R) := fun x hx ↦
    ⟨norm_nonneg x, (mem_ball_zero_iff.1 hx.1).le⟩
  have hf_cont : ContinuousOn f S := ContinuousOn.add
    ((hderiv_cont.comp continuous_norm.continuousOn hnorm_mem).congr fun x hx ↦
      (derivWithin_of_mem_nhds (Icc_mem_nhds (norm_pos_iff.2 (by simpa using hx.2))
        (mem_ball_zero_iff.1 hx.1))).symm)
    (ContinuousOn.mul (ContinuousOn.div continuousOn_const continuous_norm.continuousOn
      fun x hx ↦ norm_ne_zero_iff.2 (by simpa using hx.2))
      (hψ.continuousOn.comp continuous_norm.continuousOn hnorm_mem))
  have h_ind_int : IntegrableOn (S.indicator f) (ball (0 : X) R) := by
    refine Measure.integrableOn_of_bounded measure_ball_lt_top.ne
      ((aestronglyMeasurable_indicator_iff hmeas_diff).2 (hf_cont.aestronglyMeasurable hmeas_diff))
      (M := max (M + ((d : ℝ) - 1) * M) 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    by_cases hx0 : x = 0
    · rw [Set.indicator_of_notMem (by simp [S, hx0]), norm_zero]; positivity
    · rw [Set.indicator_of_mem (mem_sdiff_singleton.2 ⟨hx, hx0⟩), Real.norm_eq_abs]
      have hr : ‖x‖ ∈ Ioo 0 R := ⟨norm_pos_iff.2 hx0, mem_ball_zero_iff.1 hx⟩
      exact (abs_radial_div_le hd hr (hM_bound ‖x‖ (Ioo_subset_Icc_self hr))
        (hψ_lip ‖x‖ (Ioo_subset_Icc_self hr))).trans (le_max_left _ _)
  have hae_ne : ∀ᵐ x ∂(volume : Measure X), x ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
  refine h_ind_int.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hae_ne] with x hx hne
  exact Set.indicator_of_mem (mem_sdiff_singleton.2 ⟨hx, hne⟩) f

/-- **Exact radial divergence equality on Euclidean balls.** For `0 < d`, `0 < R`, and any
`ψ ∈ C¹([0, R])` with `ψ 0 = 0`,
`∫ x in ball (0 : ℝ^d) R, (ψ'(‖x‖) + (d - 1) / ‖x‖ * ψ(‖x‖)) = ∫ _ in sphere 0 R, ψ R ∂μHE[d - 1]`.
-/
theorem setIntegral_ball_radial_divergence_eq_sphere
    {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Icc 0 R)) (hψ0 : ψ 0 = 0) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) R,
        (deriv ψ ‖x‖ + (((d : ℝ) - 1) / ‖x‖) * ψ ‖x‖) =
      ∫ _ in sphere (0 : EuclideanSpace ℝ (Fin d)) R, ψ R ∂μHE[d - 1] := by
  let X := EuclideanSpace ℝ (Fin d)
  have hNontriv : Nontrivial X := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; exact hd
  let f : X → ℝ := fun x ↦ deriv ψ ‖x‖ + (((d : ℝ) - 1) / ‖x‖) * ψ ‖x‖
  have hderiv_cont : ContinuousOn (derivWithin ψ (Icc 0 R)) (Icc 0 R) :=
    hψ.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc.image_of_continuousOn hderiv_cont.norm).isBounded.subset_closedBall 0
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]
  have hM_bound : ∀ r ∈ Icc 0 R, |derivWithin ψ (Icc 0 R) r| ≤ M := fun r hr ↦ by
    have hmem : ‖derivWithin ψ (Icc 0 R) r‖ ∈ closedBall (0 : ℝ) M₀ := hM₀ (mem_image_of_mem _ hr)
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_left _ _)
  have hψ_lip : ∀ r ∈ Icc 0 R, |ψ r| ≤ M * r := fun r hr ↦ by
    have hmv := (convex_Icc 0 R).norm_image_sub_le_of_norm_derivWithin_le
      (hψ.differentiableOn one_ne_zero) (fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hM_bound x hx) (left_mem_Icc.2 hR.le) hr
    simpa [hψ0, Real.norm_eq_abs, abs_of_nonneg hr.1] using hmv
  have hf_int : IntegrableOn f (ball (0 : X) R) :=
    integrableOn_radial_div hd hψ hderiv_cont hM_bound hψ_lip
  rw [show (∫ x in ball (0 : X) R, (deriv ψ ‖x‖ + (((d : ℝ) - 1) / ‖x‖) * ψ ‖x‖)) =
      ∫ x in ball (0 : X) R, f x from rfl, setIntegral_ball_eq_integral_Ioo_setIntegral_sphere 0 R
      hf_int]
  simp only [X, finrank_euclideanSpace_fin]
  let c₀ : ℝ := (d : ℝ) * volume.real (ball (0 : X) 1)
  have hsphere : ∀ r ∈ Ioo 0 R,
      ∫ y in sphere (0 : X) r, f y ∂μHE[d - 1] =
        (deriv ψ r + (((d : ℝ) - 1) / r) * ψ r) * (c₀ * r ^ (d - 1)) := fun r hr ↦ by
    have hcongr : EqOn f (fun _ ↦ deriv ψ r + (((d : ℝ) - 1) / r) * ψ r) (sphere (0 : X) r) :=
      fun y hy ↦ by simp [f, show ‖y‖ = r by simpa using hy]
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hcongr, setIntegral_const, smul_eq_mul,
      mul_comm, measureReal_def, show d - 1 = finrank ℝ X - 1 from by simp [X],
      euclideanHausdorffMeasure_sphere (0 : X) hr.1, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.1.le]
    rfl
  rw [setIntegral_congr_fun measurableSet_Ioo hsphere]
  have hIoo : ∫ r in Ioo 0 R, (deriv ψ r + (((d : ℝ) - 1) / r) * ψ r) * (c₀ * r ^ (d - 1)) =
      c₀ * ∫ r in (0 : ℝ)..R, (deriv ψ r + (((d : ℝ) - 1) / r) * ψ r) * r ^ (d - 1) := by
    simp_rw [show ∀ r, (deriv ψ r + (((d : ℝ) - 1) / r) * ψ r) * (c₀ * r ^ (d - 1)) =
      c₀ * ((deriv ψ r + (((d : ℝ) - 1) / r) * ψ r) * r ^ (d - 1)) from fun _ ↦ by ring]
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hR.le]
  let F : ℝ → ℝ := fun r ↦ r ^ (d - 1) * ψ r
  have hF_cont : ContinuousOn F (Icc 0 R) :=
    (continuous_pow (d - 1)).continuousOn.mul hψ.continuousOn
  have hF_deriv : ∀ r ∈ Ioo 0 R,
      HasDerivAt F ((deriv ψ r + (((d : ℝ) - 1) / r) * ψ r) * r ^ (d - 1)) r := fun r hr ↦ by
    have hψ_at : HasDerivAt ψ (deriv ψ r) r :=
      ((hψ.differentiableOn one_ne_zero r (Ioo_subset_Icc_self hr)).differentiableAt
        (Icc_mem_nhds hr.1 hr.2)).hasDerivAt
    refine ((hasDerivAt_pow (d - 1) r).mul hψ_at).congr_deriv ?_
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.2 hd.ne') with h1 | h2
    · rw [← h1]; simp
    · have hsub : (d - 1 : ℕ) - 1 + 1 = d - 1 := Nat.sub_add_cancel (by omega)
      rw [show ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 by rw [Nat.cast_sub hd]; simp]
      have hrpow : r ^ (d - 1) = r * r ^ ((d - 1) - 1) := by conv_lhs => rw [← hsub, pow_succ']
      field_simp [hr.1.ne']; rw [hrpow]; ring
  have hF_int : IntervalIntegrable
      (fun r ↦ (deriv ψ r + (((d : ℝ) - 1) / r) * ψ r) * r ^ (d - 1)) volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le]
    let gIoo : ℝ → ℝ := fun r ↦ (deriv ψ r + (((d : ℝ) - 1) / r) * ψ r) * r ^ (d - 1)
    have hg_meas : AEStronglyMeasurable ((Ioo 0 R).indicator gIoo) volume := by
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo]
      exact ContinuousOn.aestronglyMeasurable (ContinuousOn.mul (ContinuousOn.add
        ((hderiv_cont.mono Ioo_subset_Icc_self).congr fun r hr ↦
          (derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)).symm)
        (ContinuousOn.mul (ContinuousOn.div continuousOn_const continuousOn_id fun _ hr ↦ hr.1.ne')
          (hψ.continuousOn.mono Ioo_subset_Icc_self))) (continuous_pow _).continuousOn)
        measurableSet_Ioo
    have hg_ind_int : IntegrableOn ((Ioo 0 R).indicator gIoo) (Ioo 0 R) := by
      refine Measure.integrableOn_of_bounded measure_Ioo_lt_top.ne hg_meas
        (M := (M + ((d : ℝ) - 1) * M) * R ^ (d - 1)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [indicator_of_mem hr, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr.1.le _)]
      exact mul_le_mul (abs_radial_div_le hd hr (hM_bound r (Ioo_subset_Icc_self hr))
          (hψ_lip r (Ioo_subset_Icc_self hr)))
        (pow_le_pow_left₀ hr.1.le hr.2.le _) (pow_nonneg hr.1.le _) (by positivity)
    exact hg_ind_int.congr_fun (fun r hr ↦ indicator_of_mem hr _) measurableSet_Ioo
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hF_cont hF_deriv hF_int
  rw [hIoo, hFTC, show F 0 = 0 by simp [F, hψ0], sub_zero, setIntegral_const, smul_eq_mul,
    measureReal_def, show d - 1 = finrank ℝ X - 1 from by simp [X],
    euclideanHausdorffMeasure_sphere (0 : X) hR, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le]
  simp only [c₀, F, measureReal_def]; ring

/-- **Exact radial divergence equality on Euclidean balls against
`TauCeti.PDE.euclideanSurfaceMeasure`.** For `0 < d`, `0 < R`, and any `ψ ∈ C¹([0, R])` with
`ψ 0 = 0`, the radial divergence integral over `ball 0 R` equals
`∫ x, ψ ‖x‖ ∂TauCeti.PDE.euclideanSurfaceMeasure (ball 0 R)`. -/
theorem setIntegral_ball_radial_divergence_eq_euclideanSurfaceMeasure
    {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R)
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Icc 0 R)) (hψ0 : ψ 0 = 0) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) R,
        (deriv ψ ‖x‖ + (((d : ℝ) - 1) / ‖x‖) * ψ ‖x‖) =
      ∫ x, ψ ‖x‖
        ∂TauCeti.PDE.euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; exact hd
  rw [setIntegral_ball_radial_divergence_eq_sphere hd hR hψ hψ0,
    TauCeti.PDE.euclideanSurfaceMeasure_def, frontier_ball (0 : EuclideanSpace ℝ (Fin d)) hR.ne']
  exact setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ by
    rw [show ‖x‖ = R by simpa using hx]

end BallGaussGreen

/-! ### 4. Global `C¹` Radial Vector Fields and Radial Divergence Bounds -/

section RadialVectorField

/-- The radial vector field `x ↦ (ψ ‖x‖ / ‖x‖) • x` (and `0` at `x = 0`) on
`EuclideanSpace ℝ (Fin d)` associated to a scalar profile `ψ : ℝ → ℝ`. -/
def radialVectorField {d : ℕ} (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  @ite _ (x = 0) (Classical.propDecidable (x = 0)) 0 ((ψ ‖x‖ / ‖x‖) • x)

/-- Unfolding identity for `TauCeti.radialVectorField`. -/
theorem radialVectorField_def {d : ℕ} (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radialVectorField ψ x =
      @ite _ (x = 0) (Classical.propDecidable (x = 0)) 0 ((ψ ‖x‖ / ‖x‖) • x) := by rfl

/-- Evaluation of `TauCeti.radialVectorField` at the origin. -/
@[simp, grind =] theorem radialVectorField_zero {d : ℕ} (ψ : ℝ → ℝ) :
    radialVectorField (d := d) ψ 0 = 0 := by simp [radialVectorField_def]

/-- Evaluation of `TauCeti.radialVectorField` away from the origin. -/
theorem radialVectorField_of_ne_zero {d : ℕ} (ψ : ℝ → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) : radialVectorField ψ x = (ψ ‖x‖ / ‖x‖) • x := by
  simp [radialVectorField_def, hx]

/-- When `ψ 0 = 0`, the Euclidean norm of `TauCeti.radialVectorField ψ x` equals `|ψ ‖x‖|`
everywhere on `ℝ^d`. -/
@[simp, grind =] theorem norm_radialVectorField {d : ℕ} {ψ : ℝ → ℝ} (hψ0 : ψ 0 = 0)
    (x : EuclideanSpace ℝ (Fin d)) : ‖radialVectorField ψ x‖ = |ψ ‖x‖| := by
  by_cases hx : x = 0
  · subst hx; simp [hψ0]
  · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [radialVectorField_of_ne_zero ψ hx, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos hnx, div_mul_cancel₀ _ hnx.ne']

private lemma radialVectorField_eq_smul {d : ℕ} (ψ : ℝ → ℝ) :
    radialVectorField (d := d) ψ = fun x ↦ (ψ ‖x‖ / ‖x‖) • x := by
  ext x; by_cases hx : x = 0 <;> simp [radialVectorField_def, hx]

private lemma tendsto_div_nhdsWithin_Ici_zero {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) (hψ0 : ψ 0 = 0) (hdψ0 : derivWithin ψ (Ici 0) 0 = 0) :
    Tendsto (fun r : ℝ ↦ ψ r / r) (𝓝[Ici 0] 0) (𝓝 0) := by
  have hd0 : HasDerivWithinAt ψ 0 (Ici 0) 0 := by
    have h := (hψ.differentiableOn one_ne_zero 0 (mem_Ici.2 le_rfl)).hasDerivWithinAt
    rwa [hdψ0] at h
  have hpos : Tendsto (fun r : ℝ ↦ ψ r / r) (𝓝[Ioi 0] 0) (𝓝 0) :=
    ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).mp
      (hd0.mono Ioi_subset_Ici_self)).congr fun r ↦ by simp [slope_def_field, hψ0, div_eq_inv_mul]
  rw [Metric.tendsto_nhdsWithin_nhds] at hpos ⊢
  intro ε hε; obtain ⟨δ, hδ, hδ_lt⟩ := hpos ε hε
  refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
  rcases eq_or_lt_of_le (mem_Ici.mp hr) with rfl | hr_pos
  · simpa using hε
  · exact hδ_lt hr_pos hdist

private lemma hasFDerivAt_radialAux_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) (hψ0 : ψ 0 = 0)
    (hdψ0 : derivWithin ψ (Ici 0) 0 = 0) :
    HasFDerivAt (fun x : E ↦ (ψ ‖x‖ / ‖x‖) • x) (0 : E →L[ℝ] E) 0 := by
  rw [hasFDerivAt_iff_tendsto]
  have hnorm_lim : Tendsto (norm : E → ℝ) (𝓝 0) (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_norm.tendsto' 0 0 norm_zero) (Eventually.of_forall norm_nonneg)
  refine ((continuous_abs.tendsto' 0 0 abs_zero).comp
    ((tendsto_div_nhdsWithin_Ici_zero hψ hψ0 hdψ0).comp hnorm_lim)).congr fun x ↦ ?_
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
    simp only [Function.comp_apply, sub_zero, zero_apply, smul_zero, norm_smul, Real.norm_eq_abs,
      abs_div, abs_of_pos hnx]
    rw [div_mul_cancel₀ _ hnx.ne', div_eq_inv_mul]

private lemma hasFDerivAt_radialAux_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ (ψ ‖y‖ / ‖y‖) • y)
      ((ψ ‖x‖ / ‖x‖) • ContinuousLinearMap.id ℝ E +
        (deriv ψ ‖x‖ - ψ ‖x‖ / ‖x‖) • (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (‖x‖⁻¹ • x)) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hψ_at : HasDerivAt ψ (deriv ψ ‖x‖) ‖x‖ :=
    ((hψ.differentiableOn one_ne_zero ‖x‖ (mem_Ici.2 hnx.le)).differentiableAt
      (Ici_mem_nhds hnx)).hasDerivAt
  have hdiv_at := hψ_at.div (hasDerivAt_id ‖x‖) hnx.ne'
  have hsmul_at : HasFDerivAt (fun y : E ↦ (ψ ‖y‖ / ‖y‖) • y) _ x :=
    (hdiv_at.comp_hasFDerivAt x (hasFDerivAt_norm_of_ne_zero hx)).smul (hasFDerivAt_id x)
  refine hsmul_at.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, Function.comp_apply, Pi.div_apply, id_eq, innerSL_apply_apply,
    real_inner_smul_left, smul_smul]
  congr 1; congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
  linear_combination (deriv ψ ‖x‖ * ⟪x, v⟫_ℝ * ‖x‖⁻¹ ^ 2) * mul_inv_cancel₀ hnx.ne'

private lemma contDiff_radialAux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) (hψ0 : ψ 0 = 0)
    (hdψ0 : derivWithin ψ (Ici 0) 0 = 0) :
    ContDiff ℝ 1 (fun x : E ↦ (ψ ‖x‖ / ‖x‖) • x) := by
  let F : E → E := fun x ↦ (ψ ‖x‖ / ‖x‖) • x
  refine contDiff_one_iff_fderiv.mpr ⟨fun x ↦ ?_, continuous_iff_continuousAt.mpr fun x ↦ ?_⟩
  · by_cases hx : x = 0
    · subst hx; exact (hasFDerivAt_radialAux_zero hψ hψ0 hdψ0).differentiableAt
    · exact (hasFDerivAt_radialAux_of_ne_zero hψ hx).differentiableAt
  · by_cases hx : x = 0
    · subst hx
      have hf0 : fderiv ℝ F 0 = 0 := (hasFDerivAt_radialAux_zero hψ hψ0 hdψ0).fderiv
      rw [ContinuousAt, hf0, tendsto_zero_iff_norm_tendsto_zero]
      let B : ℝ → ℝ := fun r ↦ |ψ r / r| + |derivWithin ψ (Ici 0) r - ψ r / r|
      have hnorm_lim : Tendsto (norm : E → ℝ) (𝓝 0) (𝓝[Ici 0] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuous_norm.tendsto' 0 0 norm_zero) (Eventually.of_forall norm_nonneg)
      have hq_lim := tendsto_div_nhdsWithin_Ici_zero hψ hψ0 hdψ0
      have hd_lim : Tendsto (derivWithin ψ (Ici 0)) (𝓝[Ici 0] 0) (𝓝 0) := by
        have h := ((hψ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).continuousWithinAt
          (mem_Ici.2 le_rfl)).tendsto
        rwa [hdψ0] at h
      have hB_r : Tendsto B (𝓝[Ici 0] 0) (𝓝 0) := by
        simpa using hq_lim.abs.add (hd_lim.sub hq_lim).abs
      have hbound : ∀ y : E, ‖fderiv ℝ F y‖ ≤ B ‖y‖ := fun y ↦ by
        by_cases hy : y = 0
        · subst hy; rw [hf0, norm_zero]; dsimp only [B]; positivity
        · have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
          have hu_norm : ‖‖y‖⁻¹ • y‖ = 1 := by
            rw [norm_smul, norm_inv, Real.norm_of_nonneg hny.le, inv_mul_cancel₀ hny.ne']
          rw [(hasFDerivAt_radialAux_of_ne_zero hψ hy).fderiv,
            (derivWithin_of_mem_nhds (Ici_mem_nhds hny)).symm]
          refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp only [B]; positivity) fun v ↦ ?_
          simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
          have h1 : ‖(ψ ‖y‖ / ‖y‖) • v‖ = |ψ ‖y‖ / ‖y‖| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
          have h2 : ‖(derivWithin ψ (Ici 0) ‖y‖ - ψ ‖y‖ / ‖y‖) •
              (⟪‖y‖⁻¹ • y, v⟫_ℝ • (‖y‖⁻¹ • y))‖ ≤
              |derivWithin ψ (Ici 0) ‖y‖ - ψ ‖y‖ / ‖y‖| * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu_norm, mul_one]
            exact mul_le_mul_of_nonneg_left
              ((abs_real_inner_le_norm _ _).trans_eq (by rw [hu_norm, one_mul])) (abs_nonneg _)
          exact (norm_add_le _ _).trans ((add_le_add h1.le h2).trans_eq (by dsimp only [B]; ring))
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (hB_r.comp hnorm_lim)
    · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hnorm_cd : ContDiffAt ℝ 1 (norm : E → ℝ) x := (contDiffAt_norm ℝ hx).of_le le_top
      have hF_cd : ContDiffAt ℝ 1 F x :=
        (((hψ.contDiffAt (Ici_mem_nhds hnx)).comp x hnorm_cd).div hnorm_cd hnx.ne').smul
          contDiffAt_id
      exact (hF_cd.fderiv_right (m := 0) le_rfl).continuousAt

private lemma trace_fderiv_radialAux
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) {y : E} (hy : y ≠ 0) :
    LinearMap.trace ℝ E (fderiv ℝ (fun z : E ↦ (ψ ‖z‖ / ‖z‖) • z) y : E →ₗ[ℝ] E) =
      deriv ψ ‖y‖ + (((finrank ℝ E : ℝ) - 1) / ‖y‖) * ψ ‖y‖ := by
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  let u : E := ‖y‖⁻¹ • y
  have hu_sq : ⟪u, u⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, Real.norm_of_nonneg hny.le,
      inv_mul_cancel₀ hny.ne', one_pow]
  rw [(hasFDerivAt_radialAux_of_ne_zero hψ hy).fderiv]
  change LinearMap.trace ℝ E (((ψ ‖y‖ / ‖y‖) • ContinuousLinearMap.id ℝ E +
    (deriv ψ ‖y‖ - ψ ‖y‖ / ‖y‖) • (innerSL ℝ u).smulRight u : E →L[ℝ] E) : E →ₗ[ℝ] E) = _
  rw [ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.map_smul, ContinuousLinearMap.coe_id, LinearMap.trace_id,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul, trace_smulRight,
    innerSL_apply_apply, hu_sq, smul_eq_mul, smul_eq_mul]
  field_simp [hny.ne']; ring

/-- **Global `C¹` regularity of `TauCeti.radialVectorField`.** If `ψ ∈ C¹([0, ∞))` satisfies
`ψ 0 = 0` and `derivWithin ψ (Set.Ici 0) 0 = 0`, then `TauCeti.radialVectorField ψ` is globally
`C¹` on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_radialVectorField {d : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) (hψ0 : ψ 0 = 0) (hdψ0 : derivWithin ψ (Ici 0) 0 = 0) :
    ContDiff ℝ 1 (radialVectorField (d := d) ψ) := by
  rw [radialVectorField_eq_smul]; exact contDiff_radialAux hψ hψ0 hdψ0

/-- **Divergence of `TauCeti.radialVectorField` away from the origin.** If `ψ ∈ C¹([0, ∞))`, then
for every nonzero `x ∈ ℝ^d`,
`tr(D(radialVectorField ψ)(x)) = deriv ψ ‖x‖ + ((d - 1) / ‖x‖) * ψ ‖x‖`. -/
theorem trace_fderiv_radialVectorField {d : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (radialVectorField (d := d) ψ) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      deriv ψ ‖x‖ + (((d : ℝ) - 1) / ‖x‖) * ψ ‖x‖ := by
  rw [radialVectorField_eq_smul]
  simpa only [finrank_euclideanSpace_fin] using trace_fderiv_radialAux hψ hx

end RadialVectorField

end TauCeti

namespace MeasureTheory

section RadialDomainBound

/-- **Radial Gauss–Green divergence inequality on bounded Lipschitz domains.** For any bounded
Lipschitz domain `Ω ⊆ ℝ^d` and any radial profile `ψ ∈ C¹([0, ∞))` satisfying `ψ 0 = 0` and
`derivWithin ψ (Set.Ici 0) 0 = 0`,
`∫ x in Ω, (deriv ψ ‖x‖ + ((d - 1) / ‖x‖) * ψ ‖x‖) ≤ ∫ x, |ψ ‖x‖| ∂euclideanSurfaceMeasure Ω`. -/
theorem IsBoundedLipschitzDomain.integral_radial_divergence_le_euclideanSurfaceMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) (hψ0 : ψ 0 = 0)
    (hdψ0 : derivWithin ψ (Ici 0) 0 = 0) :
    ∫ x in Ω, (deriv ψ ‖x‖ + (((d : ℝ) - 1) / ‖x‖) * ψ ‖x‖) ≤
      ∫ x, |ψ ‖x‖| ∂TauCeti.PDE.euclideanSurfaceMeasure Ω := by
  have hd : 0 < d := hΩ.dim_pos
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]; exact hd
  have hgg := hΩ.integral_trace_fderiv_le_euclideanSurfaceMeasure
    (TauCeti.contDiff_radialVectorField hψ hψ0 hdψ0)
  simp_rw [TauCeti.norm_radialVectorField hψ0] at hgg
  have hae_ne : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), x ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton]
  have hLHS : ∫ x in Ω,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (TauCeti.radialVectorField (d := d) ψ) x :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∫ x in Ω, (deriv ψ ‖x‖ + (((d : ℝ) - 1) / ‖x‖) * ψ ‖x‖) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae_ne] with x hx
    exact TauCeti.trace_fderiv_radialVectorField hψ hx
  rwa [hLHS] at hgg

end RadialDomainBound

end MeasureTheory

end
