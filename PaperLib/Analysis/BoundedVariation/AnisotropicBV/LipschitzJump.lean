module

public import PaperLib.Analysis.BoundedVariation.AnisotropicBV.LipschitzGaussGreen
public import Mathlib.Basic.Real.Sign

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.BoundedVariation.LebesgueDecomposition
import TauCeti.Analysis.BoundedVariation.PolarDecomposition
import TauCeti.Analysis.BoundedVariation.Space
import TauCeti.Analysis.BoundedVariation.WeakDerivative
import TauCeti.Analysis.Distribution.AELeOfIntegral
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Ambient Lipschitz-Domain Sobolev Trace and BV Zero-Extension Jump Structure

Let `E` and `F` be finite-dimensional real inner product spaces with
`Module.finrank ℝ F = Module.finrank ℝ E + 1`, and let `Ω : Opens F` be a bounded Lipschitz domain
(`Set.IsLipschitzDomain E`). Building on
`PaperLib.Analysis.BoundedVariation.AnisotropicBV.LipschitzGaussGreen`, this module establishes
under standard Lean axioms:

1. **Coordinate-independent ambient Sobolev boundary trace and Gauss–Green identity**
   (`PaperLib.AnisotropicBV.W1p.lipschitzDomainTrace`,
   `PaperLib.AnisotropicBV.W1p.lipschitzDomainTrace_ae_eq_of_continuousOn`,
   `PaperLib.AnisotropicBV.W1p.eq_lipschitzDomainTrace`, and
   `W1p.integral_value_mul_divergenceCLM_add_inner_gradient_eq_of_isLipschitzDomain` in
   `PaperLib.AnisotropicBV`):
   transporting `TauCeti.W1p.frontierTrace` via an orthonormal identification
   `F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` produces a canonical bounded linear trace operator
   `W^{1,p}(Ω) →L[ℝ] L^p(∂Ω, μHE[dim F - 1])` (`1 ≤ p < ∞`) uniquely characterized by agreement on
   smooth compactly supported functions and satisfying the ambient Sobolev Gauss–Green formula.
2. **Exact BV jump structure for zero extensions of `W^{1,p}(Ω)` functions**
   (`PaperLib.AnisotropicBV.memBV_indicator_w1p_of_isLipschitzDomain`,
   `PaperLib.AnisotropicBV.acDerivativeDensity_indicator_w1p_of_isLipschitzDomain`,
   `PaperLib.AnisotropicBV.map_singularPart_variationMeasure_indicator_w1p_eq_of_isLipschitzDomain`,
   `PaperLib.AnisotropicBV.polarDensity_singularPart_indicator_w1p_ae_of_isLipschitzDomain`, and
   `lintegral_even_polarDensity_singularPart_indicator_w1p_of_isLipschitzDomain` in
   `PaperLib.AnisotropicBV`):
   for `u ∈ W^{1,p}(Ω)` (`1 ≤ p < ∞`), its zero extension `Ω.indicator u` belongs to `BV(F)`, has
   absolutely continuous gradient density `Ω.indicator (∇u)`, has singular variation pushforward
   `|Tr u| μHE[dim F - 1] ⌞ ∂Ω`, has polar density `-sign(Tr u) ν_Ω` almost everywhere with respect
   to the singular variation measure, and satisfies the surface jump representation for arbitrary
   even measurable integrands on `∂Ω`.

## Main declarations

* `PaperLib.AnisotropicBV.W1p.lipschitzDomainTrace`,
  `PaperLib.AnisotropicBV.W1p.lipschitzDomainTrace_ae_eq_of_continuousOn`,
  `PaperLib.AnisotropicBV.W1p.eq_lipschitzDomainTrace`, and
  `W1p.integral_value_mul_divergenceCLM_add_inner_gradient_eq_of_isLipschitzDomain`
  (in `PaperLib.AnisotropicBV`).
* `PaperLib.AnisotropicBV.map_singularPart_variationMeasure_indicator_w1p_eq`,
  `PaperLib.AnisotropicBV.singularPart_variationMeasure_indicator_w1p_univ`,
  `PaperLib.AnisotropicBV.polarDensity_singularPart_indicator_w1p_ae`,
  `PaperLib.AnisotropicBV.lintegral_even_polarDensity_singularPart_indicator_w1p`.
* `PaperLib.AnisotropicBV.memBV_indicator_w1p_of_isLipschitzDomain`,
  `PaperLib.AnisotropicBV.acDerivativeDensity_indicator_w1p_of_isLipschitzDomain`,
  `PaperLib.AnisotropicBV.map_singularPart_variationMeasure_indicator_w1p_eq_of_isLipschitzDomain`,
  `PaperLib.AnisotropicBV.polarDensity_singularPart_indicator_w1p_ae_of_isLipschitzDomain`, and
  `lintegral_even_polarDensity_singularPart_indicator_w1p_of_isLipschitzDomain`
  (in `PaperLib.AnisotropicBV`).
-/

public section

noncomputable section

namespace PaperLib.AnisotropicBV

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace TestFunction
open PaperLib.Geometry.MeasureTheory
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal
open scoped RealInnerProductSpace Topology

/-! ### 1. Ambient Lipschitz-domain Sobolev trace and Gauss–Green formula -/

section AmbientLipschitzTrace

variable {F E : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def lipschitzModelIso (hdim : finrank ℝ F = finrank ℝ E + 1) :
    F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
  have hrank : finrank ℝ F = finrank ℝ (WithLp 2 (ℝ × E)) := by
    rw [← (WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.finrank_eq, finrank_prod, finrank_self]; omega
  (((stdOrthonormalBasis ℝ F).reindex (finCongr hrank)).repr.trans
    (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))).repr.symm).toAffineIsometryEquiv

private def modelImgOpens (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (Ω : Opens F) :
    Opens (WithLp 2 (ℝ × E)) :=
  ⟨e '' (Ω : Set F), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma coe_modelImgOpens_eq_preimage (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (Ω : Opens F) :
    (modelImgOpens e Ω : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' (Ω : Set F) := by
  ext z
  change z ∈ e '' (Ω : Set F) ↔ e.symm z ∈ (Ω : Set F)
  exact ⟨fun ⟨x, hx, hxz⟩ ↦ by simpa [← hxz] using hx,
    fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩⟩

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E]
  [BorelSpace E] in
private lemma exists_isLipschitzDomainWith_modelImgOpens {Ω : Opens F}
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) :
    ∃ L : ℝ≥0, (modelImgOpens e Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L := by
  have hb_img : IsBounded (e '' (Ω : Set F)) := e.lipschitzWith.isBounded_image hb
  have hLip : (e '' (Ω : Set F)).IsLipschitzDomain E := (Set.isLipschitzDomain_image_iff e).2 hΩ
  exact hLip.exists_isLipschitzDomainWith
    (isCompact_of_isClosed_isBounded isClosed_frontier
      (hb_img.closure.subset frontier_subset_closure))

private lemma measurePreserving_lipschitzModelIso_frontier
    (hdim : finrank ℝ F = finrank ℝ E + 1) (Ω : Opens F) :
    MeasurePreserving (lipschitzModelIso hdim)
      ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F)))
      ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (modelImgOpens (lipschitzModelIso hdim) Ω : Set _))) := by
  let e := lipschitzModelIso hdim
  have hrank : finrank ℝ F - 1 = finrank ℝ E := by omega
  have hmp_glob : MeasurePreserving e
      (μHE[finrank ℝ F - 1] : Measure F)
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))) := by
    rw [hrank]
    exact e.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (finrank ℝ E)
  have hfr_pre : e ⁻¹' frontier (modelImgOpens e Ω : Set _) = frontier (Ω : Set F) := by
    change e ⁻¹' frontier (e '' (Ω : Set F)) = frontier (Ω : Set F)
    rw [← e.coe_toHomeomorph, ← e.toHomeomorph.image_frontier, e.coe_toHomeomorph,
      e.injective.preimage_image]
  have hres := hmp_glob.restrict_preimage_emb e.toHomeomorph.measurableEmbedding
    (frontier (modelImgOpens e Ω : Set _))
  rwa [hfr_pre] at hres

/-- **Boundary trace operator on a bounded Lipschitz domain** `Ω ⊆ F` (`1 ≤ p < ∞`),
`W^{1,p}(Ω) →L[ℝ] L^p(frontier Ω, μHE[finrank ℝ F - 1])`, uniquely determined independently of
charts or coordinates by `PaperLib.AnisotropicBV.W1p.eq_lipschitzDomainTrace`. -/
def W1p.lipschitzDomainTrace {Ω : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (hdim : finrank ℝ F = finrank ℝ E + 1) :
    W1p volume Ω p →L[ℝ]
      Lp ℝ p ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))) :=
  let e := lipschitzModelIso hdim
  let hex := exists_isLipschitzDomainWith_modelImgOpens hΩ hb e
  let hLip := hex.choose_spec
  let hb_img : IsBounded (modelImgOpens e Ω : Set (WithLp 2 (ℝ × E))) :=
    e.lipschitzWith.isBounded_image hb
  ((Lp.compMeasurePreservingₗᵢ ℝ e
      (measurePreserving_lipschitzModelIso_frontier hdim Ω)).toContinuousLinearMap).comp <|
    (W1p.frontierTrace hp hLip hb_img).comp <|
      W1p.compAffineIsometryEquivL e.symm (coe_modelImgOpens_eq_preimage e Ω)

/-- **Classical boundary consistency of `W1p.lipschitzDomainTrace`.** Whenever `u ∈ W^{1,p}(Ω)`
agrees `volume`-a.e. on `Ω` with a function `f` continuous on `closure Ω`, its trace equals `f`
`μHE[finrank ℝ F - 1]`-almost everywhere on `frontier Ω`. -/
theorem W1p.lipschitzDomainTrace_ae_eq_of_continuousOn {Ω : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ (∞ : ℝ≥0∞)) (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (hdim : finrank ℝ F = finrank ℝ E + 1) {u : W1p volume Ω p} {f : F → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set F)))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set F)] f) :
    W1p.lipschitzDomainTrace hp hΩ hb hdim u =ᵐ[
      (μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))] f := by
  let e := lipschitzModelIso hdim
  let hex := exists_isLipschitzDomainWith_modelImgOpens hΩ hb e
  let hLip := hex.choose_spec
  let hb_img : IsBounded (modelImgOpens e Ω : Set (WithLp 2 (ℝ × E))) :=
    e.lipschitzWith.isBounded_image hb
  let pushu := W1p.compAffineIsometryEquivL e.symm (coe_modelImgOpens_eq_preimage e Ω) u
  have hf_img : ContinuousOn (f ∘ e.symm) (closure (modelImgOpens e Ω : Set _)) := by
    have hcl : closure (modelImgOpens e Ω : Set _) = e '' closure (Ω : Set F) := by
      change closure (e '' (Ω : Set F)) = _
      rw [← e.coe_toHomeomorph, ← e.toHomeomorph.image_closure, e.coe_toHomeomorph]
    rw [hcl]
    refine hf.comp e.symm.continuous.continuousOn ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa [e] using hx
  have hu_img : W1p.value pushu =ᵐ[volume.restrict (modelImgOpens e Ω : Set _)] f ∘ e.symm := by
    have hmp_inv : MeasurePreserving e.symm (volume.restrict (modelImgOpens e Ω : Set _))
        (volume.restrict (Ω : Set F)) := by
      have hres := e.symm.measurePreserving.restrict_preimage_emb
        e.symm.toHomeomorph.measurableEmbedding (Ω : Set F)
      rwa [← coe_modelImgOpens_eq_preimage e Ω] at hres
    exact (W1p.value_compAffineIsometryEquivL_ae e.symm
      (coe_modelImgOpens_eq_preimage e Ω) u).trans (hmp_inv.quasiMeasurePreserving.ae_eq_comp hu)
  have htr := W1p.frontierTrace_ae_eq_of_continuousOn hp hLip hb_img hf_img hu_img
  have hmp_fr := measurePreserving_lipschitzModelIso_frontier hdim Ω
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (W1p.frontierTrace hp hLip hb_img pushu) hmp_fr,
    hmp_fr.quasiMeasurePreserving.ae_eq_comp htr] with x hx1 hx2
  have hcoe :
      (Lp.compMeasurePreservingₗᵢ ℝ e hmp_fr (W1p.frontierTrace hp hLip hb_img pushu) :
        Lp ℝ p _) =
      Lp.compMeasurePreserving e hmp_fr (W1p.frontierTrace hp hLip hb_img pushu) := rfl
  change ((Lp.compMeasurePreservingₗᵢ ℝ e hmp_fr)
    (W1p.frontierTrace hp hLip hb_img pushu) : F → ℝ) x = f x
  rw [hcoe, hx1]
  simpa [Function.comp_apply, e] using hx2

private lemma exists_extensionL_of_isLipschitzDomain {Ω : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (hdim : finrank ℝ F = finrank ℝ E + 1) :
    ∃ T : W1p volume Ω p →L[ℝ] W1p volume (⊤ : Opens F) p,
      (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ (W1p volume Ω p) := by
  let e := lipschitzModelIso hdim
  obtain ⟨L, hLip⟩ := exists_isLipschitzDomainWith_modelImgOpens hΩ hb e
  have hb_img : IsBounded (modelImgOpens e Ω : Set (WithLp 2 (ℝ × E))) :=
    e.lipschitzWith.isBounded_image hb
  obtain ⟨T₀, hT₀⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (p := p) hLip hb_img
  have htop_pre : ((⊤ : Opens F) : Set F) =
      e ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set _) := by simp
  let pullTop : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) p →L[ℝ] W1p volume (⊤ : Opens F) p :=
    W1p.compAffineIsometryEquivL e htop_pre
  let pushΩ : W1p volume Ω p →L[ℝ] W1p volume (modelImgOpens e Ω) p :=
    W1p.compAffineIsometryEquivL e.symm (coe_modelImgOpens_eq_preimage e Ω)
  refine ⟨pullTop.comp (T₀.comp pushΩ), ?_⟩
  apply ContinuousLinearMap.ext; intro u; apply W1p.ext_value; apply Lp.ext
  have hT₀u : W1p.restrictL (le_top : modelImgOpens e Ω ≤ ⊤) (T₀ (pushΩ u)) = pushΩ u :=
    congrArg (· (pushΩ u)) hT₀.1
  have hpull_Ω : ∀ᵐ x ∂volume.restrict (Ω : Set F),
      W1p.value (pullTop (T₀ (pushΩ u))) x = W1p.value (T₀ (pushΩ u)) (e x) :=
    ae_restrict_of_ae_restrict_of_subset (subset_univ _)
      (W1p.value_compAffineIsometryEquivL_ae e htop_pre (T₀ (pushΩ u)))
  have hmp : MeasurePreserving e (volume.restrict (Ω : Set F))
      (volume.restrict (modelImgOpens e Ω : Set _)) := by
    have hres := e.measurePreserving.restrict_preimage_emb e.toHomeomorph.measurableEmbedding
      (modelImgOpens e Ω : Set _)
    rwa [show e ⁻¹' (modelImgOpens e Ω : Set _) = (Ω : Set F) from
      preimage_image_eq _ e.injective] at hres
  have hae_model : ∀ᵐ z ∂volume.restrict (modelImgOpens e Ω : Set _),
      W1p.value (T₀ (pushΩ u)) z = W1p.value u (e.symm z) := by
    filter_upwards [W1p.value_restrictL_ae (le_top : modelImgOpens e Ω ≤ ⊤) (T₀ (pushΩ u)),
      hT₀u ▸ W1p.value_compAffineIsometryEquivL_ae e.symm
        (coe_modelImgOpens_eq_preimage e Ω) u] with z hz1 hz2
    exact hz1.symm.trans hz2
  filter_upwards [W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (pullTop (T₀ (pushΩ u))),
    hpull_Ω, hmp.quasiMeasurePreserving.ae hae_model] with x hx1 hx2 hx3
  exact hx1.trans (hx2.trans (by simpa [e] using hx3))

private lemma denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain
    {Ω : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (hdim : finrank ℝ F = finrank ℝ E + 1) :
    DenseRange fun φ : 𝓓((⊤ : Opens F), ℝ) ↦
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ) := by
  obtain ⟨T, hT⟩ := exists_extensionL_of_isLipschitzDomain (p := p) hΩ hb hdim
  have hsurj : Function.Surjective
      (W1p.restrictL (p := p) (mu := volume) (le_top : Ω ≤ ⊤)) :=
    fun u ↦ ⟨T u, by rw [← ContinuousLinearMap.comp_apply, hT, ContinuousLinearMap.id_apply]⟩
  exact hsurj.denseRange.comp (W1p.denseRange_ofTestFunctionₗ_top hp)
    (W1p.restrictL le_top).continuous

/-- **Uniqueness of `W1p.lipschitzDomainTrace`.** Any bounded linear operator
`W^{1,p}(Ω) →L[ℝ] L^p(frontier Ω)` sending restrictions of test functions in `𝓓(⊤, ℝ)` to their
pointwise frontier restrictions equals `W1p.lipschitzDomainTrace`. -/
theorem W1p.eq_lipschitzDomainTrace {Ω : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ (∞ : ℝ≥0∞)) (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (hdim : finrank ℝ F = finrank ℝ E + 1)
    (T : W1p volume Ω p →L[ℝ]
      Lp ℝ p ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))))
    (hT : ∀ φ : 𝓓((⊤ : Opens F), ℝ),
      T (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ)) =ᵐ[
        (μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))] φ) :
    T = W1p.lipschitzDomainTrace hp hΩ hb hdim := by
  refine DFunLike.coe_injective <|
    (denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain hp hΩ hb hdim).equalizer
      T.continuous (W1p.lipschitzDomainTrace hp hΩ hb hdim).continuous (funext fun φ ↦ ?_)
  exact Lp.ext ((hT φ).trans (W1p.lipschitzDomainTrace_ae_eq_of_continuousOn hp hΩ hb hdim
    φ.continuous.continuousOn (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)).symm)

private lemma frontier_measures_of_isLipschitzDomain {Ω : Opens F}
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (hdim : finrank ℝ F = finrank ℝ E + 1) :
    (volume : Measure F) (frontier (Ω : Set F)) = 0 ∧
      μHE[finrank ℝ F - 1] (frontier (Ω : Set F)) < (∞ : ℝ≥0∞) ∧
      HasLocallyFinitePerimeterOn volume ⊤ (Ω : Set F) := by
  let e := lipschitzModelIso hdim
  obtain ⟨L, hLip⟩ := exists_isLipschitzDomainWith_modelImgOpens hΩ hb e
  have hb_img : IsBounded (modelImgOpens e Ω : Set (WithLp 2 (ℝ × E))) :=
    e.lipschitzWith.isBounded_image hb
  have hfr_pre : e ⁻¹' frontier (modelImgOpens e Ω : Set _) = frontier (Ω : Set F) := by
    change e ⁻¹' frontier (e '' (Ω : Set F)) = frontier (Ω : Set F)
    rw [← e.coe_toHomeomorph, ← e.toHomeomorph.image_frontier, e.coe_toHomeomorph,
      e.injective.preimage_image]
  have hvol : (volume : Measure F) (frontier (Ω : Set F)) = 0 := by
    rw [← hfr_pre, e.measurePreserving.measure_preimage isClosed_frontier.nullMeasurableSet]
    exact volume_frontier_eq_zero_of_isLipschitzDomainWith hLip hb_img
  have hrank : finrank ℝ F - 1 = finrank ℝ E := by omega
  have hmpH := e.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (finrank ℝ E)
  have hHfin : μHE[finrank ℝ F - 1] (frontier (Ω : Set F)) < (∞ : ℝ≥0∞) := by
    have hpreH := hmpH.measure_preimage (s := frontier (modelImgOpens e Ω : Set _))
      isClosed_frontier.nullMeasurableSet
    rw [AffineIsometryEquiv.coe_toIsometryEquiv] at hpreH
    rw [hrank, ← hfr_pre, hpreH]
    exact euclideanHausdorffMeasure_frontier_lt_top_of_isLipschitzDomainWith hLip hb_img
  have hperim : perimeter volume ⊤ (Ω : Set F) < (∞ : ℝ≥0∞) := by
    have htop : Opens.comap ⟨e, e.continuous⟩ (⊤ : Opens (WithLp 2 (ℝ × E))) = ⊤ := by ext; rfl
    have hpreΩ : e ⁻¹' (modelImgOpens e Ω : Set (WithLp 2 (ℝ × E))) = (Ω : Set F) :=
      e.injective.preimage_image (Ω : Set F)
    have hp_eq := e.perimeter_comap e.measurePreserving (Ω := ⊤)
      (s := (modelImgOpens e Ω : Set (WithLp 2 (ℝ × E))))
    rw [htop, hpreΩ] at hp_eq
    rw [hp_eq]
    exact perimeter_lt_top_of_isLipschitzDomainWith hLip hb_img
  exact ⟨hvol, hHfin, HasLocallyFinitePerimeterOn.of_perimeter_ne_top
    (Ω.isOpen.measurableSet.nullMeasurableSet.mono Measure.restrict_le_self) hperim.ne⟩

/-- **Exact Sobolev `W^{1,p}` Gauss–Green integration by parts on a bounded Lipschitz domain**
`Ω ⊆ F` (`1 ≤ p < ∞`). -/
theorem W1p.integral_value_mul_divergenceCLM_add_inner_gradient_eq_of_isLipschitzDomain
    {Ω : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (hdim : finrank ℝ F = finrank ℝ E + 1)
    (u : W1p volume Ω p) (Φ : 𝓓((⊤ : Opens F), F)) :
    ∫ x in (Ω : Set F), (W1p.value u x * divergenceCLM Φ x + ⟪W1p.gradient u x, Φ x⟫_ℝ) =
      ∫ y in frontier (Ω : Set F),
        W1p.lipschitzDomainTrace hp hΩ hb hdim u y *
          ⟪Φ y, outerNormalBorel volume ⊤ (Ω : Set F) y⟫_ℝ ∂μHE[finrank ℝ F - 1] := by
  obtain ⟨-, hHfin, hs⟩ := frontier_measures_of_isLipschitzDomain hΩ hb hdim
  exact sobolev_gaussGreen_of_trace rfl hs hHfin
    (euclideanHausdorffMeasure_frontier_sdiff_reducedBoundary_eq_zero_of_isLipschitzDomain hΩ hb)
    (W1p.lipschitzDomainTrace hp hΩ hb hdim)
    (denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain hp hΩ hb hdim)
    (fun f ↦ W1p.lipschitzDomainTrace_ae_eq_of_continuousOn hp hΩ hb hdim f.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae le_top f))
    u Φ

end AmbientLipschitzTrace

/-! ### 2. Singular-variation and polar-density jump representation for zero extensions -/

section ZeroExtensionJump

private lemma abs_mul_neg_sign (r : ℝ) : |r| * (-Real.sign r) = -r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [abs_of_neg hr, Real.sign_of_neg hr]; ring
  · simp
  · rw [abs_of_pos hr, Real.sign_of_pos hr]; ring

private lemma zero_extension_jump_of_gaussGreen {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {Ω : Opens X} {k : ℕ} (hb : IsBounded (Ω : Set X))
    (hvol_fr : (volume : Measure X) (frontier (Ω : Set X)) = 0)
    (hHfin : μHE[k] (frontier (Ω : Set X)) < (∞ : ℝ≥0∞))
    (hsdiff : μHE[k] (frontier (Ω : Set X) \ reducedBoundary volume ⊤ (Ω : Set X)) = 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p volume Ω p)
    {tr_u : X → ℝ} (htr_int : IntegrableOn tr_u (frontier (Ω : Set X)) μHE[k])
    (hGG : ∀ Φ : 𝓓((⊤ : Opens X), X),
      ∫ x in (Ω : Set X), (W1p.value u x * divergenceCLM Φ x + ⟪W1p.gradient u x, Φ x⟫_ℝ) =
        ∫ y in frontier (Ω : Set X),
          tr_u y * ⟪Φ y, outerNormalBorel volume ⊤ (Ω : Set X) y⟫_ℝ ∂μHE[k]) :
    let uExt := (Ω : Set X).indicator (W1p.value u)
    let ν : Measure (↥(⊤ : Opens X)) := (volume : Measure X).comap Subtype.val
    let ω := (variationMeasure volume (⊤ : Opens X) uExt).singularPart ν
    MemBV volume ⊤ uExt ∧
      (acDerivativeDensity volume ⊤ uExt ν =ᵐ[ν]
        fun z ↦ (Ω : Set X).indicator (W1p.gradient u) z.1) ∧
      Measure.map Subtype.val ω =
        ((μHE[k] : Measure X).restrict (frontier (Ω : Set X))).withDensity
          (fun y ↦ ENNReal.ofReal |tr_u y|) ∧
      (polarDensity volume ⊤ uExt =ᵐ[ω]
        fun z ↦ (-Real.sign (tr_u z.1)) • outerNormalBorel volume ⊤ (Ω : Set X) z.1) ∧
      (∀ G : X → ℝ, Measurable G → (∀ v, G (-v) = G v) →
        ∫⁻ z : ↥(⊤ : Opens X), ENNReal.ofReal (G (polarDensity volume ⊤ uExt z)) ∂ω =
          ∫⁻ y in frontier (Ω : Set X),
            ENNReal.ofReal |tr_u y| *
              ENNReal.ofReal (G (outerNormalBorel volume ⊤ (Ω : Set X) y)) ∂μHE[k]) := by
  intro uExt ν ω
  let _ : IsFiniteMeasure ((volume : Measure X).restrict (Ω : Set X)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let _ : IsFiniteMeasure ((μHE[k] : Measure X).restrict (frontier (Ω : Set X))) :=
    isFiniteMeasure_restrict.2 hHfin.ne
  have hemb_top : MeasurableEmbedding (Subtype.val : ↥(⊤ : Opens X) → X) :=
    (⊤ : Opens X).isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hran_top : range (Subtype.val : ↥(⊤ : Opens X) → X) = univ :=
    eq_univ_of_forall fun x ↦ ⟨⟨x, trivial⟩, rfl⟩
  have hmap_comap (μ₀ : Measure X) :
      Measure.map (Subtype.val : ↥(⊤ : Opens X) → X)
        (μ₀.comap (Subtype.val : ↥(⊤ : Opens X) → X)) = μ₀ := by
    rw [hemb_top.map_comap, hran_top, Measure.restrict_univ]
  have hmp_comap (μ₀ : Measure X) :
      MeasurePreserving (Subtype.val : ↥(⊤ : Opens X) → X)
        (μ₀.comap (Subtype.val : ↥(⊤ : Opens X) → X)) μ₀ :=
    ⟨measurable_subtype_coe, hmap_comap μ₀⟩
  -- 1. `MemBV volume ⊤ uExt`.
  have hu_int : Integrable uExt volume :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).2
      ((Lp.memLp (W1p.value u)).integrable Fact.out)
  have hgrad_int : IntegrableOn (W1p.gradient u) (Ω : Set X) volume :=
    (Lp.memLp (W1p.gradient u)).integrable Fact.out
  have hpair_eq (Φ : 𝓓((⊤ : Opens X), X)) :
      ∫ x, divergenceCLM Φ x * uExt x =
        -(∫ x in (Ω : Set X), ⟪W1p.gradient u x, Φ x⟫_ℝ) +
          ∫ y in frontier (Ω : Set X),
            tr_u y * ⟪Φ y, outerNormalBorel volume ⊤ (Ω : Set X) y⟫_ℝ ∂μHE[k] := by
    have hmul : (fun x ↦ divergenceCLM Φ x * uExt x) =
        (Ω : Set X).indicator (fun x ↦ W1p.value u x * divergenceCLM Φ x) := by
      ext x; by_cases hx : x ∈ (Ω : Set X) <;> simp [uExt, hx, mul_comm]
    have hi1 : IntegrableOn (fun x ↦ W1p.value u x * divergenceCLM Φ x) (Ω : Set X) volume := by
      have huΩ : IntegrableOn (W1p.value u) (Ω : Set X) volume :=
        (Lp.memLp (W1p.value u)).integrable Fact.out
      obtain ⟨D_max, hD_max⟩ :=
        (divergenceCLM Φ).hasCompactSupport.norm.exists_bound_of_continuous
          (divergenceCLM Φ).continuous.norm
      exact Integrable.mono' (huΩ.norm.mul_const D_max)
        (huΩ.aestronglyMeasurable.mul (divergenceCLM Φ).continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [Real.norm_eq_abs]
          exact (le_abs_self _).trans (hD_max x))
    have hi2 : IntegrableOn (fun x ↦ ⟪W1p.gradient u x, Φ x⟫_ℝ) (Ω : Set X) volume := by
      obtain ⟨M, hM⟩ := Φ.hasCompactSupport.norm.exists_bound_of_continuous Φ.continuous.norm
      exact Integrable.mono' (hgrad_int.norm.mul_const M)
        (hgrad_int.aestronglyMeasurable.inner Φ.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM x)) (norm_nonneg _)))
    have hsplit := hGG Φ
    rw [integral_add hi1 hi2] at hsplit
    rw [hmul, integral_indicator Ω.isOpen.measurableSet]
    linarith
  have htv_le : totalVariationOn volume ⊤ uExt ≤
      ENNReal.ofReal ((∫ x in (Ω : Set X), ‖W1p.gradient u x‖) +
        ∫ y in frontier (Ω : Set X), |tr_u y| ∂μHE[k]) := by
    rw [totalVariationOn_le_iff]
    intro Φ hΦ
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hpair_eq Φ]
    have hb1 : -(∫ x in (Ω : Set X), ⟪W1p.gradient u x, Φ x⟫_ℝ) ≤
        ∫ x in (Ω : Set X), ‖W1p.gradient u x‖ := by
      refine (neg_le_abs _).trans ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_)
      refine integral_mono_ae ?_ hgrad_int.norm (Eventually.of_forall fun x ↦ ?_)
      · exact (hgrad_int.aestronglyMeasurable.inner Φ.continuous.aestronglyMeasurable).norm |>
          fun h ↦ Integrable.mono' hgrad_int.norm h (Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_of_le_one_right (norm_nonneg _) (hΦ z)))
      · dsimp only
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hΦ x))
    have hb2 : ∫ y in frontier (Ω : Set X),
          tr_u y * ⟪Φ y, outerNormalBorel volume ⊤ (Ω : Set X) y⟫_ℝ ∂μHE[k] ≤
        ∫ y in frontier (Ω : Set X), |tr_u y| ∂μHE[k] := by
      refine (le_abs_self _).trans
        ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_)
      have hdom : ∀ y,
          ‖tr_u y * ⟪Φ y, outerNormalBorel volume ⊤ (Ω : Set X) y⟫_ℝ‖ ≤ |tr_u y| := fun y ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 : |⟪Φ y, outerNormalBorel volume ⊤ (Ω : Set X) y⟫_ℝ| ≤ 1 :=
          (abs_real_inner_le_norm _ _).trans
            ((mul_le_of_le_one_right (norm_nonneg _) (norm_outerNormalBorel_le_one y)).trans
              (hΦ y))
        exact mul_le_of_le_one_right (abs_nonneg _) h1
      refine integral_mono_ae ?_ htr_int.abs (Eventually.of_forall hdom)
      exact Integrable.mono' htr_int.abs
        ((htr_int.aestronglyMeasurable.mul
          (Φ.continuous.aestronglyMeasurable.inner
            measurable_outerNormalBorel.aestronglyMeasurable)).norm)
        (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_norm]; exact hdom y)
    exact add_le_add hb1 hb2
  have hbv : MemBV volume ⊤ uExt :=
    memBV_iff.2 ⟨hu_int.integrableOn, htv_le.trans_lt ENNReal.ofReal_lt_top⟩
  have hu_loc : LocallyIntegrableOn uExt (⊤ : Opens X) volume :=
    hbv.integrableOn.locallyIntegrableOn
  have hfin_var : ∀ K, IsCompact K → K ⊆ (⊤ : Opens X) →
      ∃ U : Opens X, K ⊆ (U : Set X) ∧ totalVariationOn volume U uExt ≠ ∞ :=
    fun K _ hK ↦ ⟨⊤, hK, hbv.totalVariationOn_lt_top.ne⟩
  -- 2. `acDerivativeDensity` and singular-part pairing via `ae_eq_acDerivativeDensity`.
  let σ_fr : Measure X :=
    ((μHE[k] : Measure X).restrict (frontier (Ω : Set X))).withDensity
      (fun y ↦ ENNReal.ofReal |tr_u y|)
  let μ_tr : Measure (↥(⊤ : Opens X)) := σ_fr.comap Subtype.val
  let τ_tr : ↥(⊤ : Opens X) → X :=
    fun z ↦ (-Real.sign (tr_u z.1)) • outerNormalBorel volume ⊤ (Ω : Set X) z.1
  let g_ac : ↥(⊤ : Opens X) → X := fun z ↦ (Ω : Set X).indicator (W1p.gradient u) z.1
  have hσ_fin : σ_fr univ < (∞ : ℝ≥0∞) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ abs_nonneg _)).1
      htr_int.abs.hasFiniteIntegral
  let _ : IsFiniteMeasure σ_fr := ⟨hσ_fin⟩
  have hμ_tr_fin : μ_tr univ < (∞ : ℝ≥0∞) :=
    (hemb_top.comap_apply σ_fr univ).trans_lt (measure_lt_top σ_fr _)
  let _ : IsFiniteMeasure μ_tr := ⟨hμ_tr_fin⟩
  have hsing_μ_tr : μ_tr ⟂ₘ ν := by
    refine ⟨((Subtype.val : ↥(⊤ : Opens X) → X) ⁻¹' frontier (Ω : Set X))ᶜ,
      (isClosed_frontier.measurableSet.preimage measurable_subtype_coe).compl, ?_, ?_⟩
    · have hsub : (Subtype.val : ↥(⊤ : Opens X) → X) ''
          ((Subtype.val : ↥(⊤ : Opens X) → X) ⁻¹' frontier (Ω : Set X))ᶜ =
          (frontier (Ω : Set X))ᶜ := by
        ext x; constructor
        · rintro ⟨z, hz, rfl⟩; exact hz
        · intro hx; exact ⟨⟨x, trivial⟩, hx, rfl⟩
      rw [hemb_top.comap_apply, hsub, withDensity_apply _ isClosed_frontier.measurableSet.compl,
        Measure.restrict_restrict isClosed_frontier.measurableSet.compl,
        compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
    · rw [compl_compl, hemb_top.comap_apply]
      have himg : (Subtype.val : ↥(⊤ : Opens X) → X) ''
          ((Subtype.val : ↥(⊤ : Opens X) → X) ⁻¹' frontier (Ω : Set X)) =
          frontier (Ω : Set X) := by
        ext x; exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun hx ↦ ⟨⟨x, trivial⟩, hx, rfl⟩⟩
      rw [himg, hvol_fr]
  have hg_int : Integrable g_ac ν := by
    have hind : Integrable ((Ω : Set X).indicator (W1p.gradient u)) volume :=
      (integrable_indicator_iff Ω.isOpen.measurableSet).2 hgrad_int
    exact (hmp_comap volume).integrable_comp_of_integrable hind
  have hτ_aem : AEStronglyMeasurable
      (fun y : X ↦ (-Real.sign (tr_u y)) • outerNormalBorel volume ⊤ (Ω : Set X) y) σ_fr := by
    have hsign_meas : Measurable Real.sign := by
      have heq : Real.sign = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 :=
        funext fun _ ↦ rfl
      rw [heq]
      exact measurable_const.ite measurableSet_Iio
        (measurable_const.ite measurableSet_Ioi measurable_const)
    have hsign_m : AEStronglyMeasurable (fun y ↦ -Real.sign (tr_u y))
        ((μHE[k] : Measure X).restrict (frontier (Ω : Set X))) :=
      (hsign_meas.comp_aemeasurable
        htr_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.neg
    exact (hsign_m.smul measurable_outerNormalBorel.aestronglyMeasurable).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hτ_int : Integrable τ_tr μ_tr := by
    refine Integrable.of_bound
      (hτ_aem.comp_quasiMeasurePreserving (hmp_comap σ_fr).quasiMeasurePreserving) 1
      (Eventually.of_forall fun z ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    have hs1 : |Real.sign (tr_u z.1)| ≤ 1 := by
      rcases lt_trichotomy (tr_u z.1) 0 with h | h | h
      · simp [Real.sign_of_neg h]
      · simp [h]
      · simp [Real.sign_of_pos h]
    exact (mul_le_mul hs1 (norm_outerNormalBorel_le_one z.1) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have hμ_tr_pair (Φ : 𝓓((⊤ : Opens X), X)) :
      ∫ z, ⟪Φ z, τ_tr z⟫_ℝ ∂μ_tr =
        -∫ y in frontier (Ω : Set X),
          tr_u y * ⟪Φ y, outerNormalBorel volume ⊤ (Ω : Set X) y⟫_ℝ ∂μHE[k] := by
    have hcomp := (hmp_comap σ_fr).integral_comp hemb_top
      (fun y : X ↦ ⟪Φ y, (-Real.sign (tr_u y)) • outerNormalBorel volume ⊤ (Ω : Set X) y⟫_ℝ)
    dsimp only [τ_tr, μ_tr]
    rw [hcomp, integral_withDensity_eq_integral_toReal_smul₀
      htr_int.abs.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, inner_smul_right, ← mul_assoc,
      abs_mul_neg_sign, neg_mul]
  have hac : acDerivativeDensity volume ⊤ uExt ν =ᵐ[ν] g_ac := by
    refine (ae_eq_acDerivativeDensity hu_loc hfin_var ν hg_int.locallyIntegrable
      hτ_int.locallyIntegrable hsing_μ_tr fun Φ ↦ ?_).symm
    have hg_pair : ∫ z, ⟪Φ z, g_ac z⟫_ℝ ∂ν =
        ∫ x in (Ω : Set X), ⟪W1p.gradient u x, Φ x⟫_ℝ := by
      rw [(hmp_comap volume).integral_comp hemb_top
        (fun x : X ↦ ⟪Φ x, (Ω : Set X).indicator (W1p.gradient u) x⟫_ℝ)]
      have hind_eq : (fun x : X ↦ ⟪Φ x, (Ω : Set X).indicator (W1p.gradient u) x⟫_ℝ) =
          (Ω : Set X).indicator (fun x ↦ ⟪W1p.gradient u x, Φ x⟫_ℝ) := by
        ext x; by_cases hx : x ∈ (Ω : Set X) <;> simp [hx, real_inner_comm]
      rw [hind_eq, integral_indicator Ω.isOpen.measurableSet]
    rw [hg_pair, hμ_tr_pair Φ, sub_neg_eq_add, hpair_eq Φ]
  -- 3. Identify `ω` and `polarDensity` on `ω` via Radon–Nikodym against `ρ = ω + μ_tr`.
  have hω_pair (Φ : 𝓓((⊤ : Opens X), X)) :
      ∫ z, ⟪Φ z, polarDensity volume ⊤ uExt z⟫_ℝ ∂ω = ∫ z, ⟪Φ z, τ_tr z⟫_ℝ ∂μ_tr := by
    have hleb :=
      integral_divergenceCLM_mul_eq_neg_integral_inner_acDerivativeDensity_sub_singularPart
        hu_loc hfin_var ν Φ
    have hac_int : ∫ z, ⟪Φ z, acDerivativeDensity volume ⊤ uExt ν z⟫_ℝ ∂ν =
        ∫ x in (Ω : Set X), ⟪W1p.gradient u x, Φ x⟫_ℝ := by
      have hc : (fun z : ↥(⊤ : Opens X) ↦ ⟪Φ z.1, acDerivativeDensity volume ⊤ uExt ν z⟫_ℝ) =ᵐ[ν]
          fun z : ↥(⊤ : Opens X) ↦ ⟪Φ z.1, g_ac z⟫_ℝ := hac.mono fun z hz ↦ by dsimp only; rw [hz]
      rw [integral_congr_ae hc, (hmp_comap volume).integral_comp hemb_top
        (fun x : X ↦ ⟪Φ x, (Ω : Set X).indicator (W1p.gradient u) x⟫_ℝ)]
      have hind_eq : (fun x : X ↦ ⟪Φ x, (Ω : Set X).indicator (W1p.gradient u) x⟫_ℝ) =
          (Ω : Set X).indicator (fun x ↦ ⟪W1p.gradient u x, Φ x⟫_ℝ) := by
        ext x; by_cases hx : x ∈ (Ω : Set X) <;> simp [hx, real_inner_comm]
      rw [hind_eq, integral_indicator Ω.isOpen.measurableSet]
    rw [hpair_eq Φ, hac_int] at hleb
    rw [hμ_tr_pair Φ]
    linarith
  have hvar_fin : variationMeasure volume (⊤ : Opens X) uExt univ < (∞ : ℝ≥0∞) := by
    rw [variationMeasure_univ hu_loc hfin_var]
    exact hbv.totalVariationOn_lt_top
  let _ : IsFiniteMeasure (variationMeasure volume (⊤ : Opens X) uExt) := ⟨hvar_fin⟩
  let ρ : Measure (↥(⊤ : Opens X)) := ω + μ_tr
  have hωρ : ω ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hμρ : μ_tr ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  let d_vec : ↥(⊤ : Opens X) → X := fun z ↦
    (ω.rnDeriv ρ z).toReal • polarDensity volume ⊤ uExt z - (μ_tr.rnDeriv ρ z).toReal • τ_tr z
  have hpol_loc : LocallyIntegrable (polarDensity volume ⊤ uExt) ω :=
    (locallyIntegrable_polarDensity (μ := volume) (Ω := ⊤) (u := uExt)).mono_measure
      (Measure.singularPart_le _ _)
  have hd_loc : LocallyIntegrable d_vec ρ :=
    (locallyIntegrable_toReal_rnDeriv_smul hωρ hpol_loc).sub
      (locallyIntegrable_toReal_rnDeriv_smul hμρ hτ_int.locallyIntegrable)
  have hae_d0 := ae_enorm_le_of_forall_enorm_integral_inner_le (k := 0) hd_loc
    measurable_const (by simp) fun U _ Φ _ _ ↦ by
      let S_Φ : Set ↥(⊤ : Opens X) := Subtype.val ⁻¹' tsupport Φ
      have hS_cpt : IsCompact S_Φ :=
        (⊤ : Opens X).isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_iff.2 (by
          have himg : Subtype.val '' S_Φ = tsupport Φ :=
            Set.image_preimage_eq (tsupport Φ) fun x ↦ ⟨⟨x, trivial⟩, rfl⟩
          exact himg.symm ▸ Φ.hasCompactSupport)
      obtain ⟨M, hM⟩ := Φ.hasCompactSupport.exists_bound_of_continuous Φ.continuous
      have mk_int : ∀ {w : ↥(⊤ : Opens X) → X}, LocallyIntegrable w ρ →
          Integrable (fun z : ↥(⊤ : Opens X) ↦ ⟪Φ z.1, w z⟫_ℝ) ρ := fun {w} hw ↦ by
        have hw_on := hw.integrableOn_isCompact hS_cpt
        have h_on : IntegrableOn (fun z : ↥(⊤ : Opens X) ↦ ⟪Φ z.1, w z⟫_ℝ) S_Φ ρ :=
          (hw_on.norm.const_mul M).mono'
            ((Φ.continuous.comp continuous_subtype_val).aestronglyMeasurable.inner
              hw_on.aestronglyMeasurable)
            (ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (hM z.1) (norm_nonneg _)))
        refine (integrableOn_iff_integrable_of_support_subset fun z hz ↦ ?_).1 h_on
        by_contra hnot
        exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
      have hi1 := mk_int (locallyIntegrable_toReal_rnDeriv_smul hωρ hpol_loc)
      have hi2 := mk_int (locallyIntegrable_toReal_rnDeriv_smul hμρ hτ_int.locallyIntegrable)
      simp_rw [d_vec, inner_sub_right]
      rw [integral_sub hi1 hi2]
      simp_rw [inner_smul_right]
      have hr1 : ∫ z, (ω.rnDeriv ρ z).toReal * ⟪Φ z.1, polarDensity volume ⊤ uExt z⟫_ℝ ∂ρ =
          ∫ z, ⟪Φ z.1, polarDensity volume ⊤ uExt z⟫_ℝ ∂ω := by
        simpa [mul_comm] using integral_toReal_rnDeriv_mul hωρ
          (f := fun z ↦ ⟪Φ z.1, polarDensity volume ⊤ uExt z⟫_ℝ)
      have hr2 : ∫ z, (μ_tr.rnDeriv ρ z).toReal * ⟪Φ z.1, τ_tr z⟫_ℝ ∂ρ =
          ∫ z, ⟪Φ z.1, τ_tr z⟫_ℝ ∂μ_tr := by
        simpa [mul_comm] using integral_toReal_rnDeriv_mul hμρ (f := fun z ↦ ⟪Φ z.1, τ_tr z⟫_ℝ)
      rw [hr1, hr2, hω_pair Φ, sub_self, eNorm_zero]
      exact zero_le
  have hpol_norm1 : ∀ᵐ z ∂ω, ‖polarDensity volume ⊤ uExt z‖ = 1 :=
    ae_mono (Measure.singularPart_le _ _) (ae_norm_polarDensity_eq_one hu_loc hfin_var)
  have htr_ae_ne0 : ∀ᵐ y ∂σ_fr, tr_u y ≠ 0 := by
    have h0 : σ_fr {y | tr_u y = 0} = 0 := by
      let g : X → ℝ := htr_int.aestronglyMeasurable.mk tr_u
      have hgm : Measurable g := htr_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
      have hge : tr_u =ᵐ[(μHE[k] : Measure X).restrict (frontier (Ω : Set X))] g :=
        htr_int.aestronglyMeasurable.ae_eq_mk
      have hnull_g : σ_fr {y | g y = 0} = 0 := by
        change σ_fr (g ⁻¹' {0}) = 0
        rw [withDensity_apply _ (hgm (measurableSet_singleton 0)),
          setLIntegral_congr_fun_ae (hgm (measurableSet_singleton 0)) (by
            filter_upwards [hge] with y hy1 hy2
            rw [hy1, show g y = 0 from hy2, abs_zero, ENNReal.ofReal_zero])]
        simp
      have hdiff_null : σ_fr {y | tr_u y ≠ g y} = 0 :=
        withDensity_absolutelyContinuous _ _ (ae_iff.1 hge)
      exact measure_mono_null (fun y hy ↦ by
        by_cases he : tr_u y = g y
        · exact Or.inl (by change g y = 0; rw [← he, hy])
        · exact Or.inr he) (measure_union_null hnull_g hdiff_null)
    exact ae_iff.2 (by simpa only [Classical.not_not] using h0)
  have hτ_norm1 : ∀ᵐ z ∂μ_tr, ‖τ_tr z‖ = 1 := by
    have hred_ae : ∀ᵐ y ∂σ_fr, y ∈ reducedBoundary volume ⊤ (Ω : Set X) := by
      have hsdiff_res : ((μHE[k] : Measure X).restrict (frontier (Ω : Set X)))
          (frontier (Ω : Set X) \ reducedBoundary volume ⊤ (Ω : Set X)) = 0 :=
        nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans hsdiff.le)
      have hr : σ_fr (frontier (Ω : Set X) \ reducedBoundary volume ⊤ (Ω : Set X)) = 0 :=
        withDensity_absolutelyContinuous _ _ hsdiff_res
      have hfr_ae : ∀ᵐ y ∂σ_fr, y ∈ frontier (Ω : Set X) :=
        withDensity_absolutelyContinuous _ _
          (ae_restrict_mem isClosed_frontier.measurableSet)
      filter_upwards [hfr_ae, compl_mem_ae_iff.2 hr] with y hyF hyNR
      by_contra hnot
      exact hyNR ⟨hyF, hnot⟩
    have hae_y : ∀ᵐ y ∂σ_fr,
        ‖(-Real.sign (tr_u y)) • outerNormalBorel volume ⊤ (Ω : Set X) y‖ = 1 := by
      filter_upwards [htr_ae_ne0, hred_ae] with y hne0 hred
      rw [norm_smul, Real.norm_eq_abs, abs_neg, outerNormalBorel_of_mem hred, norm_outerNormal hred,
        mul_one]
      rcases lt_or_gt_of_ne hne0 with h | h
      · simp [Real.sign_of_neg h]
      · simp [Real.sign_of_pos h]
    exact (hmp_comap σ_fr).quasiMeasurePreserving.ae hae_y
  have hω_eq_μ : ω = μ_tr := by
    have hae_eq : ∀ᵐ z ∂ρ, (ω.rnDeriv ρ z).toReal • polarDensity volume ⊤ uExt z =
        (μ_tr.rnDeriv ρ z).toReal • τ_tr z :=
      hae_d0.mono fun z hz ↦ sub_eq_zero.1 (by simpa using hz)
    have hω_fin : ∀ᵐ z ∂ρ, ω.rnDeriv ρ z ≠ (∞ : ℝ≥0∞) :=
      (Measure.rnDeriv_lt_top ω ρ).mono fun _ h ↦ h.ne
    have hμ_fin : ∀ᵐ z ∂ρ, μ_tr.rnDeriv ρ z ≠ (∞ : ℝ≥0∞) :=
      (Measure.rnDeriv_lt_top μ_tr ρ).mono fun _ h ↦ h.ne
    have hpol_ae_ρ : ∀ᵐ z ∂ρ, ω.rnDeriv ρ z = 0 ∨ ‖polarDensity volume ⊤ uExt z‖ = 1 := by
      have hm_eq : ρ.withDensity (ω.rnDeriv ρ) = ω := Measure.withDensity_rnDeriv_eq ω ρ hωρ
      obtain ⟨S, hsub, hSm, hS0⟩ := exists_measurable_superset_of_null (ae_iff.1 hpol_norm1)
      have hlint : ∫⁻ z in S, ω.rnDeriv ρ z ∂ρ = 0 := by
        rw [← withDensity_apply _ hSm, hm_eq, hS0]
      have hae_S : ∀ᵐ z ∂ρ, z ∈ S → ω.rnDeriv ρ z = 0 :=
        (setLIntegral_eq_zero_iff' hSm (Measure.measurable_rnDeriv ω ρ).aemeasurable).1 hlint
      have hnull_int : ρ (S ∩ {z | ω.rnDeriv ρ z ≠ 0}) = 0 := by
        rw [ae_iff] at hae_S
        convert hae_S using 2
        ext z
        simp [not_imp]
      rw [ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) hnull_int
      simp only [mem_ofPred_eq, not_or] at hz
      exact ⟨hsub hz.2, hz.1⟩
    have hτ_ae_ρ : ∀ᵐ z ∂ρ, μ_tr.rnDeriv ρ z = 0 ∨ ‖τ_tr z‖ = 1 := by
      have hm_eq : ρ.withDensity (μ_tr.rnDeriv ρ) = μ_tr :=
        Measure.withDensity_rnDeriv_eq μ_tr ρ hμρ
      obtain ⟨S, hsub, hSm, hS0⟩ := exists_measurable_superset_of_null (ae_iff.1 hτ_norm1)
      have hlint : ∫⁻ z in S, μ_tr.rnDeriv ρ z ∂ρ = 0 := by
        rw [← withDensity_apply _ hSm, hm_eq, hS0]
      have hae_S : ∀ᵐ z ∂ρ, z ∈ S → μ_tr.rnDeriv ρ z = 0 :=
        (setLIntegral_eq_zero_iff' hSm (Measure.measurable_rnDeriv μ_tr ρ).aemeasurable).1 hlint
      have hnull_int : ρ (S ∩ {z | μ_tr.rnDeriv ρ z ≠ 0}) = 0 := by
        rw [ae_iff] at hae_S
        convert hae_S using 2
        ext z
        simp [not_imp]
      rw [ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) hnull_int
      simp only [mem_ofPred_eq, not_or] at hz
      exact ⟨hsub hz.2, hz.1⟩
    have hrn_eq : ω.rnDeriv ρ =ᵐ[ρ] μ_tr.rnDeriv ρ := by
      filter_upwards [hae_eq, hω_fin, hμ_fin, hpol_ae_ρ, hτ_ae_ρ]
        with z hz hωf hμf hpol hτ
      have hnorm : (ω.rnDeriv ρ z).toReal * ‖polarDensity volume ⊤ uExt z‖ =
          (μ_tr.rnDeriv ρ z).toReal * ‖τ_tr z‖ := by
        have := congrArg norm hz
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using this
      rcases hpol with hω0 | hp1 <;> rcases hτ with hμ0 | ht1
      · rw [hω0, hμ0]
      · rw [hω0, ENNReal.toReal_zero, zero_mul, ht1, mul_one] at hnorm
        have hμ0' : μ_tr.rnDeriv ρ z = 0 :=
          (ENNReal.toReal_eq_zero_iff _).1 hnorm.symm |>.resolve_right hμf
        rw [hω0, hμ0']
      · rw [hμ0, ENNReal.toReal_zero, zero_mul, hp1, mul_one] at hnorm
        have hω0' : ω.rnDeriv ρ z = 0 :=
          (ENNReal.toReal_eq_zero_iff _).1 hnorm |>.resolve_right hωf
        rw [hω0', hμ0]
      · rw [hp1, ht1, mul_one, mul_one] at hnorm
        exact (ENNReal.toReal_eq_toReal_iff' hωf hμf).1 hnorm
    rw [← Measure.withDensity_rnDeriv_eq ω ρ hωρ, ← Measure.withDensity_rnDeriv_eq μ_tr ρ hμρ]
    exact withDensity_congr_ae hrn_eq
  have hpol_eq : polarDensity volume ⊤ uExt =ᵐ[ω] τ_tr := by
    have hae_eq : ∀ᵐ z ∂ρ, (ω.rnDeriv ρ z).toReal • polarDensity volume ⊤ uExt z =
        (μ_tr.rnDeriv ρ z).toReal • τ_tr z :=
      hae_d0.mono fun z hz ↦ sub_eq_zero.1 (by simpa using hz)
    have hω_fin : ∀ᵐ z ∂ω, ω.rnDeriv ρ z ≠ (∞ : ℝ≥0∞) :=
      hωρ.ae_le ((Measure.rnDeriv_lt_top ω ρ).mono fun _ h ↦ h.ne)
    have hω_pos : ∀ᵐ z ∂ω, ω.rnDeriv ρ z ≠ 0 := by
      have hm_eq : ρ.withDensity (ω.rnDeriv ρ) = ω := Measure.withDensity_rnDeriv_eq ω ρ hωρ
      have h0 : ω {z | ω.rnDeriv ρ z = 0} = 0 := by
        have hw0 : (ρ.withDensity (ω.rnDeriv ρ)) ((ω.rnDeriv ρ) ⁻¹' {0}) = 0 := by
          rw [withDensity_apply _ ((Measure.measurable_rnDeriv ω ρ) (measurableSet_singleton 0)),
            setLIntegral_congr_fun_ae ((Measure.measurable_rnDeriv ω ρ) (measurableSet_singleton 0))
              (ae_of_all _ fun z hz ↦ hz)]
          simp
        rwa [hm_eq] at hw0
      exact ae_iff.2 (by simpa only [Classical.not_not] using h0)
    have hrn_eq_ω : ∀ᵐ z ∂ω, ω.rnDeriv ρ z = μ_tr.rnDeriv ρ z :=
      Eventually.of_forall fun z ↦ by rw [hω_eq_μ]
    filter_upwards [hωρ.ae_le hae_eq, hω_fin, hω_pos, hrn_eq_ω] with z hz hfin hpos hrn
    have htr_pos : (ω.rnDeriv ρ z).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hpos, hfin⟩
    rw [← hrn] at hz
    exact smul_right_injective X htr_pos hz
  refine ⟨hbv, hac, ?_, hpol_eq, ?_⟩
  · rw [hω_eq_μ]; exact hmap_comap σ_fr
  · intro G hGm hGeven
    have hne0_ω : ∀ᵐ z ∂ω, tr_u z.1 ≠ 0 := by
      rw [hω_eq_μ]; exact (hmp_comap σ_fr).quasiMeasurePreserving.ae htr_ae_ne0
    have h1 : (fun z : ↥(⊤ : Opens X) ↦ ENNReal.ofReal (G (polarDensity volume ⊤ uExt z))) =ᵐ[ω]
        fun z ↦ ENNReal.ofReal (G (outerNormalBorel volume ⊤ (Ω : Set X) z.1)) := by
      filter_upwards [hpol_eq, hne0_ω] with z hz hne0
      rw [hz]
      dsimp only [τ_tr]
      rcases lt_or_gt_of_ne hne0 with h | h
      · rw [Real.sign_of_neg h, neg_neg, one_smul]
      · rw [Real.sign_of_pos h, neg_one_smul, hGeven]
    rw [lintegral_congr_ae h1, hω_eq_μ,
      (hmp_comap σ_fr).lintegral_comp_emb hemb_top
        (fun y ↦ ENNReal.ofReal (G (outerNormalBorel volume ⊤ (Ω : Set X) y)))]
    dsimp only [σ_fr]
    rw [lintegral_withDensity_eq_lintegral_mul₀
      (g := fun y ↦ ENNReal.ofReal (G (outerNormalBorel volume ⊤ (Ω : Set X) y)))
      htr_int.abs.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      ((hGm.comp measurable_outerNormalBorel).ennreal_ofReal.aemeasurable)]
    exact lintegral_congr_ae (ae_of_all _ fun _ ↦ rfl)

section ModelSpaceJump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma zero_extension_jump_of_isLipschitzDomainWith
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u : W1p volume Ω p) :
    let uExt := (Ω : Set (WithLp 2 (ℝ × E))).indicator (W1p.value u)
    let ν : Measure (↥(⊤ : Opens (WithLp 2 (ℝ × E)))) :=
      (volume : Measure (WithLp 2 (ℝ × E))).comap Subtype.val
    let ω := (variationMeasure volume (⊤ : Opens (WithLp 2 (ℝ × E))) uExt).singularPart ν
    MemBV volume ⊤ uExt ∧
      (acDerivativeDensity volume ⊤ uExt ν =ᵐ[ν]
        fun z ↦ (Ω : Set (WithLp 2 (ℝ × E))).indicator (W1p.gradient u) z.1) ∧
      Measure.map Subtype.val ω =
        ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
            (frontier (Ω : Set (WithLp 2 (ℝ × E))))).withDensity
          (fun y ↦ ENNReal.ofReal |W1p.frontierTrace hp hΩ hb u y|) ∧
      (polarDensity volume ⊤ uExt =ᵐ[ω]
        fun z ↦ (-Real.sign (W1p.frontierTrace hp hΩ hb u z.1)) •
          outerNormalBorel volume ⊤ (Ω : Set (WithLp 2 (ℝ × E))) z.1) ∧
      (∀ G : WithLp 2 (ℝ × E) → ℝ, Measurable G → (∀ v, G (-v) = G v) →
        ∫⁻ z : ↥(⊤ : Opens (WithLp 2 (ℝ × E))), ENNReal.ofReal (G (polarDensity volume ⊤ uExt z))
            ∂ω =
          ∫⁻ y in frontier (Ω : Set (WithLp 2 (ℝ × E))),
            ENNReal.ofReal |W1p.frontierTrace hp hΩ hb u y| *
              ENNReal.ofReal (G (outerNormalBorel volume ⊤ (Ω : Set (WithLp 2 (ℝ × E))) y))
            ∂μHE[finrank ℝ E]) := by
  let _ : IsFiniteMeasure
      ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))) :=
    isFiniteMeasure_restrict.2
      (euclideanHausdorffMeasure_frontier_lt_top_of_isLipschitzDomainWith hΩ hb).ne
  exact zero_extension_jump_of_gaussGreen hb
    (volume_frontier_eq_zero_of_isLipschitzDomainWith hΩ hb)
    (euclideanHausdorffMeasure_frontier_lt_top_of_isLipschitzDomainWith hΩ hb)
    (euclideanHausdorffMeasure_frontier_sdiff_reducedBoundary_eq_zero hΩ hb) u
    ((Lp.memLp (W1p.frontierTrace hp hΩ hb u)).integrable Fact.out)
    (W1p.integral_value_mul_divergenceCLM_add_inner_gradient_eq hp hΩ hb u)

/-- **Pushforward of the singular variation measure of the zero extension of `u ∈ W^{1,p}(Ω)`**
on a bounded model-space Lipschitz domain (`1 ≤ p < ∞`):
`Measure.map Subtype.val ((variationMeasure volume ⊤ (Ω.indicator u)).singularPart ν) =`
`(|Tr u|) • (μHE[dim E] ⌞ frontier Ω)`. -/
theorem map_singularPart_variationMeasure_indicator_w1p_eq
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u : W1p volume Ω p) :
    let uExt := (Ω : Set (WithLp 2 (ℝ × E))).indicator (W1p.value u)
    let ν : Measure (↥(⊤ : Opens (WithLp 2 (ℝ × E)))) :=
      (volume : Measure (WithLp 2 (ℝ × E))).comap Subtype.val
    Measure.map Subtype.val
        ((variationMeasure volume (⊤ : Opens (WithLp 2 (ℝ × E))) uExt).singularPart ν) =
      ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E))))).withDensity
        (fun y ↦ ENNReal.ofReal |W1p.frontierTrace hp hΩ hb u y|) :=
  (zero_extension_jump_of_isLipschitzDomainWith hp hΩ hb u).2.2.1

/-- **Exact singular variation mass of the zero extension of `u ∈ W^{1,p}(Ω)`** on a bounded
model-space Lipschitz domain (`1 ≤ p < ∞`):
`((variationMeasure volume ⊤ (Ω.indicator u)).singularPart ν) univ = ∫⁻_{∂Ω} |Tr u| dμHE[dim E]`. -/
theorem singularPart_variationMeasure_indicator_w1p_univ
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u : W1p volume Ω p) :
    let uExt := (Ω : Set (WithLp 2 (ℝ × E))).indicator (W1p.value u)
    let ν : Measure (↥(⊤ : Opens (WithLp 2 (ℝ × E)))) :=
      (volume : Measure (WithLp 2 (ℝ × E))).comap Subtype.val
    ((variationMeasure volume (⊤ : Opens (WithLp 2 (ℝ × E))) uExt).singularPart ν) univ =
      ∫⁻ y in frontier (Ω : Set (WithLp 2 (ℝ × E))),
        ENNReal.ofReal |W1p.frontierTrace hp hΩ hb u y| ∂μHE[finrank ℝ E] := by
  intro uExt ν
  have hmap := map_singularPart_variationMeasure_indicator_w1p_eq hp hΩ hb u
  have hemb : MeasurableEmbedding (Subtype.val : ↥(⊤ : Opens (WithLp 2 (ℝ × E))) → _) :=
    (⊤ : Opens (WithLp 2 (ℝ × E))).isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have huniv :
      ((variationMeasure volume (⊤ : Opens (WithLp 2 (ℝ × E))) uExt).singularPart ν) univ =
      (Measure.map Subtype.val
        ((variationMeasure volume (⊤ : Opens (WithLp 2 (ℝ × E))) uExt).singularPart ν))
        univ := by
    rw [hemb.map_apply, preimage_univ]
  rw [huniv, hmap, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- **Polar-density jump alignment** on the singular variation measure of the zero extension of
`u ∈ W^{1,p}(Ω)` on a bounded model-space Lipschitz domain (`1 ≤ p < ∞`). -/
theorem polarDensity_singularPart_indicator_w1p_ae
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u : W1p volume Ω p) :
    let uExt := (Ω : Set (WithLp 2 (ℝ × E))).indicator (W1p.value u)
    let ν : Measure (↥(⊤ : Opens (WithLp 2 (ℝ × E)))) :=
      (volume : Measure (WithLp 2 (ℝ × E))).comap Subtype.val
    let ω := (variationMeasure volume (⊤ : Opens (WithLp 2 (ℝ × E))) uExt).singularPart ν
    polarDensity volume (⊤ : Opens (WithLp 2 (ℝ × E))) uExt =ᵐ[ω]
      fun z ↦ (-Real.sign (W1p.frontierTrace hp hΩ hb u z.1)) •
        outerNormalBorel volume ⊤ (Ω : Set (WithLp 2 (ℝ × E))) z.1 :=
  (zero_extension_jump_of_isLipschitzDomainWith hp hΩ hb u).2.2.2.1

/-- **Even polar-density surface integral formula** for the singular part of `D(Ω.indicator u)`
on a bounded model-space Lipschitz domain (`1 ≤ p < ∞`). -/
theorem lintegral_even_polarDensity_singularPart_indicator_w1p
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u : W1p volume Ω p)
    {G : WithLp 2 (ℝ × E) → ℝ} (hGm : Measurable G) (hGeven : ∀ v, G (-v) = G v) :
    let uExt := (Ω : Set (WithLp 2 (ℝ × E))).indicator (W1p.value u)
    let ν : Measure (↥(⊤ : Opens (WithLp 2 (ℝ × E)))) :=
      (volume : Measure (WithLp 2 (ℝ × E))).comap Subtype.val
    let ω := (variationMeasure volume (⊤ : Opens (WithLp 2 (ℝ × E))) uExt).singularPart ν
    ∫⁻ z : ↥(⊤ : Opens (WithLp 2 (ℝ × E))), ENNReal.ofReal (G (polarDensity volume ⊤ uExt z))
        ∂ω =
      ∫⁻ y in frontier (Ω : Set (WithLp 2 (ℝ × E))),
        ENNReal.ofReal |W1p.frontierTrace hp hΩ hb u y| *
          ENNReal.ofReal (G (outerNormalBorel volume ⊤ (Ω : Set (WithLp 2 (ℝ × E))) y))
        ∂μHE[finrank ℝ E] :=
  (zero_extension_jump_of_isLipschitzDomainWith hp hΩ hb u).2.2.2.2 G hGm hGeven

end ModelSpaceJump

section AmbientJump

variable {F E : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma zero_extension_jump_of_isLipschitzDomain
    {Ω : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (hdim : finrank ℝ F = finrank ℝ E + 1) (u : W1p volume Ω p) :
    let uExt := (Ω : Set F).indicator (W1p.value u)
    let ν : Measure (↥(⊤ : Opens F)) := (volume : Measure F).comap Subtype.val
    let ω := (variationMeasure volume (⊤ : Opens F) uExt).singularPart ν
    MemBV volume ⊤ uExt ∧
      (acDerivativeDensity volume ⊤ uExt ν =ᵐ[ν]
        fun z ↦ (Ω : Set F).indicator (W1p.gradient u) z.1) ∧
      Measure.map Subtype.val ω =
        ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))).withDensity
          (fun y ↦ ENNReal.ofReal |W1p.lipschitzDomainTrace hp hΩ hb hdim u y|) ∧
      (polarDensity volume ⊤ uExt =ᵐ[ω]
        fun z ↦ (-Real.sign (W1p.lipschitzDomainTrace hp hΩ hb hdim u z.1)) •
          outerNormalBorel volume ⊤ (Ω : Set F) z.1) ∧
      (∀ G : F → ℝ, Measurable G → (∀ v, G (-v) = G v) →
        ∫⁻ z : ↥(⊤ : Opens F), ENNReal.ofReal (G (polarDensity volume ⊤ uExt z)) ∂ω =
          ∫⁻ y in frontier (Ω : Set F),
            ENNReal.ofReal |W1p.lipschitzDomainTrace hp hΩ hb hdim u y| *
              ENNReal.ofReal (G (outerNormalBorel volume ⊤ (Ω : Set F) y))
            ∂μHE[finrank ℝ F - 1]) := by
  obtain ⟨hvol, hHfin, -⟩ := frontier_measures_of_isLipschitzDomain hΩ hb hdim
  let _ : IsFiniteMeasure ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))) :=
    isFiniteMeasure_restrict.2 hHfin.ne
  exact zero_extension_jump_of_gaussGreen hb hvol hHfin
    (euclideanHausdorffMeasure_frontier_sdiff_reducedBoundary_eq_zero_of_isLipschitzDomain hΩ hb) u
    ((Lp.memLp (W1p.lipschitzDomainTrace hp hΩ hb hdim u)).integrable Fact.out)
    (W1p.integral_value_mul_divergenceCLM_add_inner_gradient_eq_of_isLipschitzDomain
      hp hΩ hb hdim u)

/-- **BV membership of the zero extension of `u ∈ W^{1,p}(Ω)`** on a bounded Lipschitz domain
`Ω ⊆ F` (`1 ≤ p < ∞`). -/
theorem memBV_indicator_w1p_of_isLipschitzDomain
    {Ω : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (hdim : finrank ℝ F = finrank ℝ E + 1) (u : W1p volume Ω p) :
    MemBV volume (⊤ : Opens F) ((Ω : Set F).indicator (W1p.value u)) :=
  (zero_extension_jump_of_isLipschitzDomain hp hΩ hb hdim u).1

/-- **Absolutely continuous gradient density of `D(Ω.indicator u)`** on a bounded Lipschitz
domain `Ω ⊆ F` (`1 ≤ p < ∞`). -/
theorem acDerivativeDensity_indicator_w1p_of_isLipschitzDomain
    {Ω : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (hdim : finrank ℝ F = finrank ℝ E + 1) (u : W1p volume Ω p) :
    let uExt := (Ω : Set F).indicator (W1p.value u)
    let ν : Measure (↥(⊤ : Opens F)) := (volume : Measure F).comap Subtype.val
    acDerivativeDensity volume ⊤ uExt ν =ᵐ[ν]
      fun z ↦ (Ω : Set F).indicator (W1p.gradient u) z.1 :=
  (zero_extension_jump_of_isLipschitzDomain hp hΩ hb hdim u).2.1

/-- **Pushforward of the singular variation measure of the zero extension of `u ∈ W^{1,p}(Ω)`**
on a bounded Lipschitz domain `Ω ⊆ F` (`1 ≤ p < ∞`). -/
theorem map_singularPart_variationMeasure_indicator_w1p_eq_of_isLipschitzDomain
    {Ω : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (hdim : finrank ℝ F = finrank ℝ E + 1) (u : W1p volume Ω p) :
    let uExt := (Ω : Set F).indicator (W1p.value u)
    let ν : Measure (↥(⊤ : Opens F)) := (volume : Measure F).comap Subtype.val
    Measure.map Subtype.val ((variationMeasure volume (⊤ : Opens F) uExt).singularPart ν) =
      ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))).withDensity
        (fun y ↦ ENNReal.ofReal |W1p.lipschitzDomainTrace hp hΩ hb hdim u y|) :=
  (zero_extension_jump_of_isLipschitzDomain hp hΩ hb hdim u).2.2.1

/-- **Polar-density jump alignment** on the singular variation measure of `Ω.indicator u` on a
bounded Lipschitz domain `Ω ⊆ F` (`1 ≤ p < ∞`). -/
theorem polarDensity_singularPart_indicator_w1p_ae_of_isLipschitzDomain
    {Ω : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (hdim : finrank ℝ F = finrank ℝ E + 1) (u : W1p volume Ω p) :
    let uExt := (Ω : Set F).indicator (W1p.value u)
    let ν : Measure (↥(⊤ : Opens F)) := (volume : Measure F).comap Subtype.val
    let ω := (variationMeasure volume (⊤ : Opens F) uExt).singularPart ν
    polarDensity volume (⊤ : Opens F) uExt =ᵐ[ω]
      fun z ↦ (-Real.sign (W1p.lipschitzDomainTrace hp hΩ hb hdim u z.1)) •
        outerNormalBorel volume ⊤ (Ω : Set F) z.1 :=
  (zero_extension_jump_of_isLipschitzDomain hp hΩ hb hdim u).2.2.2.1

/-- **Even polar-density surface integral formula** for the singular part of `D(Ω.indicator u)`
on a bounded Lipschitz domain `Ω ⊆ F` (`1 ≤ p < ∞`). -/
theorem lintegral_even_polarDensity_singularPart_indicator_w1p_of_isLipschitzDomain
    {Ω : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (hdim : finrank ℝ F = finrank ℝ E + 1) (u : W1p volume Ω p)
    {G : F → ℝ} (hGm : Measurable G) (hGeven : ∀ v, G (-v) = G v) :
    let uExt := (Ω : Set F).indicator (W1p.value u)
    let ν : Measure (↥(⊤ : Opens F)) := (volume : Measure F).comap Subtype.val
    let ω := (variationMeasure volume (⊤ : Opens F) uExt).singularPart ν
    ∫⁻ z : ↥(⊤ : Opens F), ENNReal.ofReal (G (polarDensity volume ⊤ uExt z)) ∂ω =
      ∫⁻ y in frontier (Ω : Set F),
        ENNReal.ofReal |W1p.lipschitzDomainTrace hp hΩ hb hdim u y| *
          ENNReal.ofReal (G (outerNormalBorel volume ⊤ (Ω : Set F) y)) ∂μHE[finrank ℝ F - 1] :=
  (zero_extension_jump_of_isLipschitzDomain hp hΩ hb hdim u).2.2.2.2 G hGm hGeven

end AmbientJump

end ZeroExtensionJump

end PaperLib.AnisotropicBV

end
