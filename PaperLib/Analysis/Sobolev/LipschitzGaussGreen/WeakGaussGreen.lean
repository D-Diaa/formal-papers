module

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.SmoothGaussGreen
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import PaperLib.Geometry.MeasureTheory.EssentialBoundary
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.BilinearMap
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Global Test-Function Density, `L^∞`–`L²` Pairings, and Weak `W^{1,2}` Gauss–Green Identities

This module establishes three foundational components for elliptic boundary-value problems and
inverse problems on Euclidean bounded Lipschitz domains `Ω ⊆ ℝ^d`:

1. **Extension and global test-function density on `W^{1,p}(Ω)`**: every bounded Lipschitz domain
   `Ω : Opens (EuclideanSpace ℝ (Fin d))` admits a bounded linear extension operator
   `W1p volume Ω p →L[ℝ] W1p volume ⊤ p` (`1 ≤ p ≤ ∞`) right-inverse to `W1p.restrictL`, and
   for `1 ≤ p < ∞` restrictions of global test functions `𝓓(⊤, ℝ)` are dense in `W^{1,p}(Ω)`
   (`MeasureTheory.IsBoundedLipschitzDomain.denseRange_restrictL_ofTestFunctionₗ`).
2. **`L^∞`–`L²` bilinear pairing helpers**: continuous linear scalar-weight multiplication
   `MeasureTheory.lpScalarWeightL`, weighted bilinear pairing `MeasureTheory.lpWeightedPairingL`
   (with integrability and integral formulas for `MemLp a ∞ μ` functions), and Sobolev
   value/gradient weighted bilinear forms `TauCeti.PDE.w1pValueWeightedBilin` and
   `TauCeti.PDE.w1pGradientWeightedBilin`.
3. **Weak `W^{1,2}(Ω)` Gauss–Green / integration-by-parts identities**: for all `u, v ∈ W^{1,2}(Ω)`
   on a bounded Lipschitz domain `Ω ⊆ ℝ^d`,
   `∫_Ω (⟪∇u, w⟫ v + u ⟪∇v, w⟫) = ∫_{∂*Ω} Tr(u) Tr(v) ⟪w, ν_Ω⟫ dσ_Ω`
   together with coordinatewise (`w1pPartialDerivL`), single-function, vector-divergence
   (`sobolevDivL`), zero-trace (`w1p0Submodule` / `frontierTraceEuclidL = 0`), and `μHE[d - 1]`
   variants, plus a concrete positive witness on `ball (0 : EuclideanSpace ℝ (Fin 2)) 1`.

## Main declarations

* `MeasureTheory.IsBoundedLipschitzDomain.exists_extensionL`,
  `MeasureTheory.IsBoundedLipschitzDomain.restrictL_top_surjective`,
  `MeasureTheory.IsBoundedLipschitzDomain.denseRange_restrictL_ofTestFunctionₗ`.
* `MeasureTheory.lpScalarWeightL`, `MeasureTheory.lpScalarWeightL_apply_ae`,
  `MeasureTheory.lpWeightedPairingL`, `MeasureTheory.lpWeightedPairingL_apply`,
  `MeasureTheory.integrable_mul_of_memLp_top`, `MeasureTheory.lpWeightedPairingL_toLp_apply`,
  `TauCeti.PDE.w1pValueWeightedBilin`, `TauCeti.PDE.w1pValueWeightedBilin_apply`,
  `TauCeti.PDE.w1pGradientWeightedBilin`, `TauCeti.PDE.w1pGradientWeightedBilin_apply`.
* `IsBoundedLipschitzDomain.setIntegral_inner_gradient_mul_eq_integral_trace_outerNormal`,
  `IsBoundedLipschitzDomain.setIntegral_w1pPartialDerivL_mul_eq_integral_trace_outerNormal`,
  `IsBoundedLipschitzDomain.setIntegral_w1pPartialDerivL_eq_integral_trace_outerNormal`,
  `IsBoundedLipschitzDomain.setIntegral_sobolevDivL_mul_add_eq_integral_trace_outerNormal`,
  `IsBoundedLipschitzDomain.setIntegral_sobolevDivL_eq_integral_trace_outerNormal`,
  `IsBoundedLipschitzDomain.setIntegral_w1pPartialDerivL_mul_eq_zero_of_mem_w1p0_left`,
  `IsBoundedLipschitzDomain.setIntegral_w1pPartialDerivL_mul_eq_zero_of_mem_w1p0_right`,
  `IsBoundedLipschitzDomain.setIntegral_w1pPartialDerivL_mul_eq_neg_of_mem_w1p0_right`,
  `IsBoundedLipschitzDomain.setIntegral_sobolevDivL_eq_zero_of_vecFrontierTrace_eq_zero`,
  `MeasureTheory.ball_fin_two_weak_gauss_green_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace
  Topology

/-! ### 1. Extension and Global Test-Function Density on Bounded Lipschitz Domains -/

namespace MeasureTheory

section Density

open TauCeti

/-- **Sobolev extension on Euclidean bounded Lipschitz domains.** Every bounded Lipschitz domain
`Ω ⊆ ℝ^d` admits a bounded linear extension `W^{1,p}(Ω) →L[ℝ] W^{1,p}(ℝ^d)` (`1 ≤ p ≤ ∞`)
right-inverse to `TauCeti.W1p.restrictL le_top`. -/
theorem IsBoundedLipschitzDomain.exists_extensionL {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ T : W1p volume Ω p →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p,
      (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ (W1p volume Ω p) := by
  have hd : 0 < d := hΩ.dim_pos
  let e := (TauCeti.PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv
  obtain ⟨L, hLD, hbdd⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨TauCeti.PDE.euclideanSplitEquiv hd '' (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (TauCeti.PDE.euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hpreΩ : (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      e.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (TauCeti.PDE.euclideanSplitEquiv hd).toEquiv.image_eq_preimage_symm _
  have hpreΩ' : (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      e ⁻¹' (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
    rw [hpreΩ]; ext x; simp
  obtain ⟨T', hT'⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (Ω := Ω') (p := p) hLD hbdd
  have hpre_top : ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) =
      e ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) : Set _) := by
    simp
  let T : W1p volume Ω p →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p :=
    (W1p.compAffineIsometryEquivL e hpre_top).comp
      (T'.comp (W1p.compAffineIsometryEquivL e.symm hpreΩ))
  have hmp_Ω : MeasurePreserving e (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))) := by
    have h1 := e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
    rwa [← hpreΩ'] at h1
  refine ⟨T, ContinuousLinearMap.ext fun u ↦ W1p.ext_value (Lp.ext ?_)⟩
  let u' := W1p.compAffineIsometryEquivL e.symm hpreΩ u
  have hres' : W1p.restrictL (le_top : Ω' ≤ ⊤) (T' u') = u' := congrArg (· u') hT'.1
  have hval_T' : W1p.value (T' u') =ᵐ[volume.restrict (Ω' : Set _)] W1p.value u' :=
    (W1p.value_restrictL_ae (le_top : Ω' ≤ ⊤) (T' u')).symm.trans
      (Filter.EventuallyEq.of_eq (congrArg (fun w ↦ (W1p.value w : _ → ℝ)) hres'))
  have hTu_ae : W1p.value ((W1p.compAffineIsometryEquivL e hpre_top) (T' u')) =ᵐ[volume]
      fun x ↦ W1p.value (T' u') (e x) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      W1p.value_compAffineIsometryEquivL_ae e hpre_top (T' u')
  filter_upwards [W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (T u),
    ae_restrict_of_ae hTu_ae,
    hmp_Ω.quasiMeasurePreserving.ae hval_T',
    hmp_Ω.quasiMeasurePreserving.ae
      (W1p.value_compAffineIsometryEquivL_ae e.symm hpreΩ u)] with x hx1 hx2 hx3 hx4
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hx1]
  change W1p.value ((W1p.compAffineIsometryEquivL e hpre_top) (T' u')) x = _
  rw [hx2, hx3, hx4, AffineIsometryEquiv.symm_apply_apply]

/-- Restriction from the whole space to a Euclidean bounded Lipschitz domain is surjective on
`W^{1,p}(Ω)` for every `1 ≤ p ≤ ∞`. -/
theorem IsBoundedLipschitzDomain.restrictL_top_surjective {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Function.Surjective (W1p.restrictL (p := p) (mu := volume) (le_top : Ω ≤ ⊤)) := by
  obtain ⟨T, hT⟩ := hΩ.exists_extensionL (p := p)
  exact fun u ↦ ⟨T u, by simpa using congrArg (· u) hT⟩

/-- **Density of global test functions in `W^{1,p}(Ω)` on bounded Lipschitz domains.** For
`1 ≤ p < ∞`, restrictions of whole-space test functions `𝓓(⊤, ℝ)` are dense in `W^{1,p}(Ω)`. -/
theorem IsBoundedLipschitzDomain.denseRange_restrictL_ofTestFunctionₗ {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞)) :
    DenseRange fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) ↦
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ) :=
  (hΩ.restrictL_top_surjective (p := p)).denseRange.comp
    (W1p.denseRange_ofTestFunctionₗ_top hp) (W1p.restrictL le_top).continuous

end Density

/-! ### 2. `L^∞`–`L²` Bilinear Pairing Helpers -/

section WeightedLpPairing

open TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- Continuous linear multiplication of an `L²` function by an `L^∞` scalar weight. -/
def lpScalarWeightL (μ : Measure X) (a : Lp ℝ ∞ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL μ ∞ 2 2 a

/-- Pointwise a.e. action of `MeasureTheory.lpScalarWeightL`. -/
theorem lpScalarWeightL_apply_ae (μ : Measure X) (a : Lp ℝ ∞ μ) (f : Lp ℝ 2 μ) :
    lpScalarWeightL μ a f =ᵐ[μ] fun x ↦ a x * f x := by
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) a f] with x hx
  simpa [lpScalarWeightL] using hx

/-- Continuous bilinear `L²` pairing weighted by an `L^∞` scalar field:
`(f, g) ↦ ∫ x, a x * f x * g x ∂μ`. -/
def lpWeightedPairingL (μ : Measure X) (a : Lp ℝ ∞ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2).comp (lpScalarWeightL μ a)

/-- Integral formula for `MeasureTheory.lpWeightedPairingL`. -/
@[simp]
theorem lpWeightedPairingL_apply (μ : Measure X) (a : Lp ℝ ∞ μ) (f g : Lp ℝ 2 μ) :
    lpWeightedPairingL μ a f g = ∫ x, a x * f x * g x ∂μ := by
  rw [lpWeightedPairingL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [lpScalarWeightL_apply_ae μ a f] with x hx
  simp [hx]

/-- Integrability of `x ↦ a x * f x * g x` for `a ∈ L^∞(μ)` and `f, g ∈ L²(μ)`. -/
theorem integrable_mul_of_memLp_top {μ : Measure X} {a : X → ℝ} (ha : MemLp a ∞ μ)
    (f g : Lp ℝ 2 μ) :
    Integrable (fun x ↦ a x * f x * g x) μ := by
  have haf : MemLp (fun x ↦ a x * f x) 2 μ := by
    exact (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin (𝕜 := ℝ) (p := ⊤) (q := 2)
      (f := a) (g := fun x ↦ f x) 2 ha (Lp.memLp f)
  exact memLp_one_iff_integrable.mp
    ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin (𝕜 := ℝ) (p := 2) (q := 2)
      (f := fun x ↦ a x * f x) (g := fun x ↦ g x) 1 haf (Lp.memLp g))

/-- Integral formula for `MeasureTheory.lpWeightedPairingL` evaluated on `ha.toLp a`. -/
theorem lpWeightedPairingL_toLp_apply (μ : Measure X) {a : X → ℝ} (ha : MemLp a ∞ μ)
    (f g : Lp ℝ 2 μ) :
    lpWeightedPairingL μ (ha.toLp a) f g = ∫ x, a x * f x * g x ∂μ := by
  rw [lpWeightedPairingL_apply]
  refine integral_congr_ae ?_
  filter_upwards [ha.coeFn_toLp] with x hx
  rw [hx]

end WeightedLpPairing

end MeasureTheory

namespace TauCeti.PDE

open TauCeti

/-- Continuous bilinear `L^∞`-weighted value pairing on `W^{1,2}(Ω)`:
`(u, v) ↦ ∫ x in Ω, a x * W1p.value u x * W1p.value v x`. -/
def w1pValueWeightedBilin {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (a : Lp ℝ ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (lpWeightedPairingL (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) a).bilinearComp
    W1p.valueL W1p.valueL

@[simp]
theorem w1pValueWeightedBilin_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (a : Lp ℝ ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u v : W1p volume Ω 2) :
    w1pValueWeightedBilin a u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), a x * W1p.value u x * W1p.value v x := by
  simp [w1pValueWeightedBilin]

/-- Continuous bilinear `L^∞`-weighted gradient pairing on `W^{1,2}(Ω)`:
`(u, v) ↦ ∫ x in Ω, A x (W1p.gradient u x) (W1p.gradient v x)`. -/
def w1pGradientWeightedBilin {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : Lp (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ∞
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (lpBilinearMap (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) A).bilinearComp
    W1p.gradientL W1p.gradientL

@[simp]
theorem w1pGradientWeightedBilin_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : Lp (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ∞
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u v : W1p volume Ω 2) :
    w1pGradientWeightedBilin A u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), A x (W1p.gradient u x) (W1p.gradient v x) := by
  simp [w1pGradientWeightedBilin]

end TauCeti.PDE

/-! ### 3. Weak `W^{1,2}` Gauss–Green Identities on Bounded Lipschitz Domains -/

namespace MeasureTheory

section WeakGaussGreen

open TauCeti TauCeti.PDE

/-- Continuous linear directional projection `u ↦ ⟪W1p.gradient u, w⟫` in `L²(Ω)`. -/
private def w1pDirDerivL {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) :
    W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ((innerSL ℝ w).compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).comp
    W1p.gradientL

private theorem w1pDirDerivL_apply_ae {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) (u : W1p volume Ω 2) :
    w1pDirDerivL Ω w u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ⟪W1p.gradient u x, w⟫_ℝ := by
  rw [w1pDirDerivL, ContinuousLinearMap.comp_apply, W1p.gradientL_apply]
  filter_upwards [(innerSL ℝ w).coeFn_compLpL (W1p.gradient u)] with x hx
  rw [hx, innerSL_apply_apply, real_inner_comm]

private def weakGaussGreenBulkBilin {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  let ip := (ContinuousLinearMap.mul ℝ ℝ).lpPairing
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) 2 2
  ip.bilinearComp (w1pDirDerivL Ω w) W1p.valueL + ip.bilinearComp W1p.valueL (w1pDirDerivL Ω w)

private theorem weakGaussGreenBulkBilin_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) (u v : W1p volume Ω 2) :
    weakGaussGreenBulkBilin Ω w u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (⟪W1p.gradient u x, w⟫_ℝ * W1p.value v x + W1p.value u x * ⟪W1p.gradient v x, w⟫_ℝ) := by
  have hint1 : Integrable (fun x ↦ ⟪W1p.gradient u x, w⟫_ℝ * W1p.value v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine ((Lp.memLp (w1pDirDerivL Ω w u)).integrable_mul (Lp.memLp (W1p.value v))).congr ?_
    filter_upwards [w1pDirDerivL_apply_ae Ω w u] with x hx; simp [hx]
  have hint2 : Integrable (fun x ↦ W1p.value u x * ⟪W1p.gradient v x, w⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine ((Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (w1pDirDerivL Ω w v))).congr ?_
    filter_upwards [w1pDirDerivL_apply_ae Ω w v] with x hx; simp [hx]
  have h1 : ((ContinuousLinearMap.mul ℝ ℝ).lpPairing
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) 2 2)
        (w1pDirDerivL Ω w u) (W1p.value v) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪W1p.gradient u x, w⟫_ℝ * W1p.value v x := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [w1pDirDerivL_apply_ae Ω w u] with x hx
    simp [hx]
  have h2 : ((ContinuousLinearMap.mul ℝ ℝ).lpPairing
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) 2 2)
        (W1p.value u) (w1pDirDerivL Ω w v) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value u x * ⟪W1p.gradient v x, w⟫_ℝ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [w1pDirDerivL_apply_ae Ω w v] with x hx
    simp [hx]
  simp only [weakGaussGreenBulkBilin, add_apply,
    ContinuousLinearMap.bilinearComp_apply, W1p.valueL_apply, h1, h2]
  exact (integral_add hint1 hint2).symm

private theorem memLp_outerNormalBorel_inner {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) :
    MemLp (Set.indicator (reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        (Ω : Set (EuclideanSpace ℝ (Fin d))))
      fun y ↦ ⟪w, outerNormalBorel volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ)
      ∞ (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let rb := reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hm : Measurable (Set.indicator rb fun y ↦
      ⟪w, outerNormalBorel volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ) :=
    ((continuous_const.inner continuous_id).measurable.comp
      measurable_outerNormalBorel).indicator measurableSet_reducedBoundary_measurability
  refine memLp_top_of_bound hm.aestronglyMeasurable ‖w‖ (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ rb
  · rw [Set.indicator_of_mem hy, outerNormalBorel_of_mem hy, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm w _).trans (by rw [norm_outerNormal hy, mul_one])
  · rw [Set.indicator_of_notMem hy, norm_zero]; exact norm_nonneg w

private def outerNormalBorelInnerLp {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d)) :
    Lp ℝ ∞ (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (memLp_outerNormalBorel_inner Ω w).toLp _

private def weakGaussGreenBdryBilin {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (w : EuclideanSpace ℝ (Fin d)) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (lpWeightedPairingL (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (outerNormalBorelInnerLp Ω w)).bilinearComp
    (frontierTraceEuclidL hΩ.dim_pos hΩ) (frontierTraceEuclidL hΩ.dim_pos hΩ)

private theorem weakGaussGreenBdryBilin_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (w : EuclideanSpace ℝ (Fin d)) (u v : W1p volume Ω 2) :
    weakGaussGreenBdryBilin hΩ w u v =
      ∫ y in reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          (Ω : Set (EuclideanSpace ℝ (Fin d))),
        frontierTraceEuclidL hΩ.dim_pos hΩ u y * frontierTraceEuclidL hΩ.dim_pos hΩ v y *
          ⟪w, outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
            (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  let rb := reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  rw [weakGaussGreenBdryBilin, ContinuousLinearMap.bilinearComp_apply, outerNormalBorelInnerLp,
    lpWeightedPairingL_toLp_apply σ (memLp_outerNormalBorel_inner Ω w),
    ← integral_indicator measurableSet_reducedBoundary_measurability]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ rb
  · simp only [rb, Set.indicator_of_mem hy, outerNormalBorel_of_mem hy]
    ring
  · simp [rb, hy]

private theorem weakGaussGreen_testFunction {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (w : EuclideanSpace ℝ (Fin d))
    (φ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    weakGaussGreenBulkBilin Ω w
        (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ))
        (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)) =
      weakGaussGreenBdryBilin hΩ w
        (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ))
        (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)) := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let uφ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  let vψ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
  rw [weakGaussGreenBulkBilin_apply, weakGaussGreenBdryBilin_apply]
  have hu_val :=
    W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) (U := Ω) (Omega := ⊤) le_top φ
  have hv_val :=
    W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) (U := Ω) (Omega := ⊤) le_top ψ
  have hu_grad : W1p.gradient uφ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (W1p.gradient_restrictL_ae le_top _).trans
      (ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae φ))
  have hv_grad : W1p.gradient vψ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (W1p.gradient_restrictL_ae le_top _).trans
      (ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae ψ))
  have hu_tr : frontierTraceEuclidL hΩ.dim_pos hΩ uφ =ᵐ[σ] φ :=
    frontierTraceEuclidL_ae_eq_of_continuousOn hΩ.dim_pos hΩ φ.continuous.continuousOn hu_val
  have hv_tr : frontierTraceEuclidL hΩ.dim_pos hΩ vψ =ᵐ[σ] ψ :=
    frontierTraceEuclidL_ae_eq_of_continuousOn hΩ.dim_pos hΩ ψ.continuous.continuousOn hv_val
  have hLHS : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (⟪W1p.gradient uφ x, w⟫_ℝ * W1p.value vψ x +
          W1p.value uφ x * ⟪W1p.gradient vψ x, w⟫_ℝ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x w * ψ x +
          φ x * fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x w) := by
    refine integral_congr_ae ?_
    filter_upwards [hu_val, hv_val, hu_grad, hv_grad] with x hx1 hx2 hxg1 hxg2
    rw [hx1, hx2, hxg1, hxg2, inner_gradient_left, inner_gradient_left]
  have hRHS : ∫ y in reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          (Ω : Set (EuclideanSpace ℝ (Fin d))),
        frontierTraceEuclidL hΩ.dim_pos hΩ uφ y * frontierTraceEuclidL hΩ.dim_pos hΩ vψ y *
          ⟪w, outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
            (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ ∂σ =
      ∫ y in reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          (Ω : Set (EuclideanSpace ℝ (Fin d))),
        φ y * ψ y * ⟪w, outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ ∂σ := by
    refine integral_congr_ae ?_
    filter_upwards [hu_tr.filter_mono (ae_mono Measure.restrict_le_self),
      hv_tr.filter_mono (ae_mono Measure.restrict_le_self)] with y hy1 hy2
    rw [hy1, hy2]
  exact hLHS.trans <|
    (hΩ.integral_fderiv_mul_add_eq_integral_inner_outerNormal_surface isOpen_univ
      (subset_univ _) (φ.contDiff.of_le (by simp)).contDiffOn
      (ψ.contDiff.of_le (by simp)).contDiffOn w).trans hRHS.symm

/-- **Weak `W^{1,2}` directional Gauss–Green identity on bounded Lipschitz domains.** For every
bounded Lipschitz domain `Ω ⊆ ℝ^d`, direction `w : ℝ^d`, and `u, v ∈ W^{1,2}(Ω)`,
`∫_Ω (⟪∇u, w⟫ v + u ⟪∇v, w⟫) = ∫_{∂*Ω} Tr(u) Tr(v) ⟪w, ν_Ω⟫ dσ_Ω`. -/
theorem IsBoundedLipschitzDomain.setIntegral_inner_gradient_mul_eq_integral_trace_outerNormal
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (w : EuclideanSpace ℝ (Fin d)) (u v : W1p volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (⟪W1p.gradient u x, w⟫_ℝ * W1p.value v x + W1p.value u x * ⟪W1p.gradient v x, w⟫_ℝ) =
      ∫ y in reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          (Ω : Set (EuclideanSpace ℝ (Fin d))),
        frontierTraceEuclidL hΩ.dim_pos hΩ u y * frontierTraceEuclidL hΩ.dim_pos hΩ v y *
          ⟪w, outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
            (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [← weakGaussGreenBulkBilin_apply Ω w u v, ← weakGaussGreenBdryBilin_apply hΩ w u v]
  have hdense := hΩ.denseRange_restrictL_ofTestFunctionₗ (p := 2) ENNReal.ofNat_ne_top
  have hleft (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (v' : W1p volume Ω 2) :
      weakGaussGreenBulkBilin Ω w
          (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) v' =
        weakGaussGreenBdryBilin hΩ w
          (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) v' :=
    hdense.induction_on v' (isClosed_eq
      (weakGaussGreenBulkBilin Ω w _).continuous
      (weakGaussGreenBdryBilin hΩ w _).continuous) (weakGaussGreen_testFunction hΩ w φ)
  refine hdense.induction_on u (isClosed_eq ?_ ?_) (fun φ ↦ hleft φ v)
  · exact ((weakGaussGreenBulkBilin Ω w).flip v).continuous
  · exact ((weakGaussGreenBdryBilin hΩ w).flip v).continuous

/-- **Weak `W^{1,2}` directional Gauss–Green identity against `μHE[d - 1]`.** -/
theorem
    IsBoundedLipschitzDomain.setIntegral_inner_gradient_mul_eq_integral_trace_outerNormal_hausdorff
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (w : EuclideanSpace ℝ (Fin d)) (u v : W1p volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (⟪W1p.gradient u x, w⟫_ℝ * W1p.value v x + W1p.value u x * ⟪W1p.gradient v x, w⟫_ℝ) =
      ∫ y in reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          (Ω : Set (EuclideanSpace ℝ (Fin d))),
        frontierTraceEuclidL hΩ.dim_pos hΩ u y * frontierTraceEuclidL hΩ.dim_pos hΩ v y *
          ⟪w, outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
            (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ
        ∂μHE[d - 1] := by
  rw [hΩ.setIntegral_inner_gradient_mul_eq_integral_trace_outerNormal w u v,
    euclideanSurfaceMeasure_restrict_reducedBoundary]

/-- **Weak `W^{1,2}` coordinate partial-derivative Gauss–Green identity on bounded Lipschitz
domains**: for `u, v ∈ W^{1,2}(Ω)` and `i : Fin d`,
`∫_Ω (∂_i u · v + u · ∂_i v) = ∫_{∂*Ω} Tr(u) Tr(v) (ν_Ω)_i dσ_Ω`. -/
theorem IsBoundedLipschitzDomain.setIntegral_w1pPartialDerivL_mul_eq_integral_trace_outerNormal
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (i : Fin d) (u v : W1p volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (w1pPartialDerivL i u x * W1p.value v x + W1p.value u x * w1pPartialDerivL i v x) =
      ∫ y in reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          (Ω : Set (EuclideanSpace ℝ (Fin d))),
        frontierTraceEuclidL hΩ.dim_pos hΩ u y * frontierTraceEuclidL hΩ.dim_pos hΩ v y *
          outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
            (Ω : Set (EuclideanSpace ℝ (Fin d))) y i
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have h := hΩ.setIntegral_inner_gradient_mul_eq_integral_trace_outerNormal
    (EuclideanSpace.single i 1) u v
  have hLHS : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (w1pPartialDerivL i u x * W1p.value v x + W1p.value u x * w1pPartialDerivL i v x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (⟪W1p.gradient u x, EuclideanSpace.single i 1⟫_ℝ * W1p.value v x +
          W1p.value u x * ⟪W1p.gradient v x, EuclideanSpace.single i 1⟫_ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [w1pPartialDerivL_apply_ae i u, w1pPartialDerivL_apply_ae i v] with x h1 h2
    rw [h1, h2]
  rw [hLHS, h]
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul]

/-- **Weak `W^{1,2}` coordinate partial-derivative Gauss–Green identity against `μHE[d - 1]`.** -/
theorem IsBoundedLipschitzDomain.setIntegral_w1pPartialDerivL_mul_eq_trace_outerNormal_hausdorff
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (i : Fin d) (u v : W1p volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (w1pPartialDerivL i u x * W1p.value v x + W1p.value u x * w1pPartialDerivL i v x) =
      ∫ y in reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          (Ω : Set (EuclideanSpace ℝ (Fin d))),
        frontierTraceEuclidL hΩ.dim_pos hΩ u y * frontierTraceEuclidL hΩ.dim_pos hΩ v y *
          outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
            (Ω : Set (EuclideanSpace ℝ (Fin d))) y i
        ∂μHE[d - 1] := by
  rw [hΩ.setIntegral_w1pPartialDerivL_mul_eq_integral_trace_outerNormal i u v,
    euclideanSurfaceMeasure_restrict_reducedBoundary]

/-- **Weak `W^{1,2}` single-function directional Gauss–Green identity**:
`∫_Ω ⟪∇u, w⟫ = ∫_{∂*Ω} Tr(u) ⟪w, ν_Ω⟫ dσ_Ω`. -/
theorem IsBoundedLipschitzDomain.setIntegral_inner_gradient_eq_integral_trace_outerNormal
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (w : EuclideanSpace ℝ (Fin d)) (u : W1p volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪W1p.gradient u x, w⟫_ℝ =
      ∫ y in reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          (Ω : Set (EuclideanSpace ℝ (Fin d))),
        frontierTraceEuclidL hΩ.dim_pos hΩ u y *
          ⟪w, outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
            (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  let one := constW1p hfin 1
  have h := hΩ.setIntegral_inner_gradient_mul_eq_integral_trace_outerNormal w u one
  have hLHS : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪W1p.gradient u x, w⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (⟪W1p.gradient u x, w⟫_ℝ * W1p.value one x +
          W1p.value u x * ⟪W1p.gradient one x, w⟫_ℝ) := by
    refine integral_congr_ae ?_
    have hone_v : (W1p.value one : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (1 : ℝ) :=
      value_constW1p_ae hfin 1
    have hone_g : (W1p.gradient one : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
      rw [show one = constW1p hfin 1 from rfl, gradient_constW1p]; exact Lp.coeFn_zero _ _ _
    filter_upwards [hone_v, hone_g] with x hv hg
    simp [hv, hg]
  have hRHS_tr : frontierTraceEuclidL hΩ.dim_pos hΩ one =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (1 : ℝ) :=
    frontierTraceEuclidL_constW1p_ae hΩ.dim_pos hΩ hfin 1
  have hRHS : ∫ y in reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
            (Ω : Set (EuclideanSpace ℝ (Fin d))),
          frontierTraceEuclidL hΩ.dim_pos hΩ u y * frontierTraceEuclidL hΩ.dim_pos hΩ one y *
            ⟪w, outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
              (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      ∫ y in reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          (Ω : Set (EuclideanSpace ℝ (Fin d))),
        frontierTraceEuclidL hΩ.dim_pos hΩ u y *
          ⟪w, outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
            (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    refine integral_congr_ae ?_
    filter_upwards [hRHS_tr.filter_mono (ae_mono Measure.restrict_le_self)] with y hy
    rw [hy, mul_one]
  exact hLHS.trans (h.trans hRHS)

/-- **Weak `W^{1,2}` single-function coordinate partial-derivative Gauss–Green identity**:
`∫_Ω ∂_i u = ∫_{∂*Ω} Tr(u) (ν_Ω)_i dσ_Ω`. -/
theorem IsBoundedLipschitzDomain.setIntegral_w1pPartialDerivL_eq_integral_trace_outerNormal
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (i : Fin d) (u : W1p volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w1pPartialDerivL i u x =
      ∫ y in reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          (Ω : Set (EuclideanSpace ℝ (Fin d))),
        frontierTraceEuclidL hΩ.dim_pos hΩ u y *
          outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
            (Ω : Set (EuclideanSpace ℝ (Fin d))) y i
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have h := hΩ.setIntegral_inner_gradient_eq_integral_trace_outerNormal
    (EuclideanSpace.single i 1) u
  have hLHS : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w1pPartialDerivL i u x =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪W1p.gradient u x, EuclideanSpace.single i 1⟫_ℝ :=
    integral_congr_ae (w1pPartialDerivL_apply_ae i u)
  rw [hLHS, h]
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul]

/-- **Weak `W^{1,2}` vector-divergence integration by parts on bounded Lipschitz domains**: for
`u ∈ H¹(Ω; ℝ^d)` and `v ∈ W^{1,2}(Ω)`,
`∫_Ω (div u · v + ∑_i u_i · ∂_i v) = ∫_{∂*Ω} (∑_i Tr(u_i) (ν_Ω)_i) Tr(v) dσ_Ω`. -/
theorem IsBoundedLipschitzDomain.setIntegral_sobolevDivL_mul_add_eq_integral_trace_outerNormal
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevH1Vec Ω) (v : W1p volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (sobolevDivL u x * W1p.value v x +
          ∑ i : Fin d, W1p.value (u i) x * w1pPartialDerivL i v x) =
      ∫ y in reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (∑ i : Fin d, frontierTraceEuclidL hΩ.dim_pos hΩ (u i) y *
          outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
            (Ω : Set (EuclideanSpace ℝ (Fin d))) y i) *
          frontierTraceEuclidL hΩ.dim_pos hΩ v y
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  let rb := reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let ν := outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hterm (i : Fin d) :=
    hΩ.setIntegral_w1pPartialDerivL_mul_eq_integral_trace_outerNormal i (u i) v
  have hint_bulk (i : Fin d) : Integrable (fun x ↦
      w1pPartialDerivL i (u i) x * W1p.value v x +
        W1p.value (u i) x * w1pPartialDerivL i v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp (w1pPartialDerivL i (u i))).integrable_mul (Lp.memLp (W1p.value v))).add
      ((Lp.memLp (W1p.value (u i))).integrable_mul (Lp.memLp (w1pPartialDerivL i v)))
  have hint_bdry (i : Fin d) : Integrable (fun y ↦
      frontierTraceEuclidL hΩ.dim_pos hΩ (u i) y * frontierTraceEuclidL hΩ.dim_pos hΩ v y *
        ν y i) (σ.restrict rb) := by
    let g : EuclideanSpace ℝ (Fin d) → ℝ := Set.indicator rb fun y ↦
      ⟪EuclideanSpace.single i (1 : ℝ),
        outerNormalBorel volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ
    have hg_mem : MemLp g ∞ σ := memLp_outerNormalBorel_inner Ω (EuclideanSpace.single i 1)
    refine (integrable_mul_of_memLp_top hg_mem (frontierTraceEuclidL hΩ.dim_pos hΩ (u i))
      (frontierTraceEuclidL hΩ.dim_pos hΩ v)).integrableOn.congr_fun ?_
      measurableSet_reducedBoundary_measurability
    intro y hy
    simp only [g, Set.indicator_of_mem hy, outerNormalBorel_of_mem hy,
      EuclideanSpace.inner_single_left, map_one, one_mul]
    ring
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hterm i)
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint_bulk i),
    ← integral_finsetSum Finset.univ (fun i _ ↦ hint_bdry i)] at hsum
  have hLHS : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (sobolevDivL u x * W1p.value v x +
          ∑ i : Fin d, W1p.value (u i) x * w1pPartialDerivL i v x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ∑ i : Fin d,
        (w1pPartialDerivL i (u i) x * W1p.value v x +
          W1p.value (u i) x * w1pPartialDerivL i v x) := by
    refine integral_congr_ae ?_
    have hdiv_ae : (sobolevDivL u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ∑ i : Fin d, w1pPartialDerivL i (u i) x := by
      rw [sobolevDivL_apply]
      exact Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ w1pPartialDerivL i (u i)
    filter_upwards [hdiv_ae] with x hx
    rw [hx, Finset.sum_mul, Finset.sum_add_distrib]
  have hRHS : ∫ y in rb, (∑ i : Fin d, frontierTraceEuclidL hΩ.dim_pos hΩ (u i) y * ν y i) *
        frontierTraceEuclidL hΩ.dim_pos hΩ v y ∂σ =
      ∫ y in rb, ∑ i : Fin d,
        frontierTraceEuclidL hΩ.dim_pos hΩ (u i) y * frontierTraceEuclidL hΩ.dim_pos hΩ v y *
          ν y i ∂σ := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  exact hLHS.trans (hsum.trans hRHS.symm)

/-- **Weak `W^{1,2}` vector-divergence Gauss–Green theorem on bounded Lipschitz domains**:
`∫_Ω div u = ∫_{∂*Ω} ∑_i Tr(u_i) (ν_Ω)_i dσ_Ω`. -/
theorem IsBoundedLipschitzDomain.setIntegral_sobolevDivL_eq_integral_trace_outerNormal
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevH1Vec Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), sobolevDivL u x =
      ∫ y in reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin d, frontierTraceEuclidL hΩ.dim_pos hΩ (u i) y *
          outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
            (Ω : Set (EuclideanSpace ℝ (Fin d))) y i
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top⟩
  have hLHS : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), sobolevDivL u x =
      ∑ i : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w1pPartialDerivL i (u i) x := by
    have hdiv_ae : (sobolevDivL u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ∑ i : Fin d, w1pPartialDerivL i (u i) x := by
      rw [sobolevDivL_apply]
      exact Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ w1pPartialDerivL i (u i)
    rw [integral_congr_ae hdiv_ae,
      integral_finsetSum Finset.univ fun i _ ↦ (Lp.memLp _).integrable one_le_two]
  have hRHS : ∫ y in reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
            (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∑ i : Fin d, frontierTraceEuclidL hΩ.dim_pos hΩ (u i) y *
            outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
              (Ω : Set (EuclideanSpace ℝ (Fin d))) y i
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      ∑ i : Fin d, ∫ y in reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
            (Ω : Set (EuclideanSpace ℝ (Fin d))),
          frontierTraceEuclidL hΩ.dim_pos hΩ (u i) y *
            outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
              (Ω : Set (EuclideanSpace ℝ (Fin d))) y i
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    refine integral_finsetSum Finset.univ fun i _ ↦ ?_
    let rb := reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
      (Ω : Set (EuclideanSpace ℝ (Fin d)))
    let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
    have hfin : IsFiniteMeasure σ :=
      ⟨by rw [euclideanSurfaceMeasure_univ, ← inter_self (frontier _),
            ← euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet]
          exact euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ⟩
    let g : EuclideanSpace ℝ (Fin d) → ℝ := Set.indicator rb fun y ↦
      ⟪EuclideanSpace.single i (1 : ℝ),
        outerNormalBorel volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ
    have hg_mem : MemLp g ∞ σ := memLp_outerNormalBorel_inner Ω (EuclideanSpace.single i 1)
    refine (integrable_mul_of_memLp_top hg_mem (frontierTraceEuclidL hΩ.dim_pos hΩ (u i))
      (Lp.const 2 σ 1)).integrableOn.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability,
      ae_restrict_of_ae (Lp.coeFn_const 2 σ (1 : ℝ))] with y hy h1
    change g y * frontierTraceEuclidL hΩ.dim_pos hΩ (u i) y * (Lp.const 2 σ (1 : ℝ)) y =
      frontierTraceEuclidL hΩ.dim_pos hΩ (u i) y *
        outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          (Ω : Set (EuclideanSpace ℝ (Fin d))) y i
    simp only [g, rb, Set.indicator_of_mem hy, outerNormalBorel_of_mem hy,
      EuclideanSpace.inner_single_left, map_one, one_mul, h1, Function.const_apply, mul_one]
    rw [mul_comm]
  rw [hLHS, hRHS]
  exact Finset.sum_congr rfl fun i _ ↦
    hΩ.setIntegral_w1pPartialDerivL_eq_integral_trace_outerNormal i (u i)

/-! ### 4. Zero-Trace (`W^{1,2}_0(Ω)`) Specializations -/

/-- **Zero-trace specialization (left factor)**: if `u ∈ W^{1,2}_0(Ω)`, the boundary term in
the weak Gauss–Green identity vanishes. -/
theorem IsBoundedLipschitzDomain.setIntegral_w1pPartialDerivL_mul_eq_zero_of_mem_w1p0_left
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (i : Fin d) {u : W1p volume Ω 2} (hu : u ∈ w1p0Submodule volume Ω 2)
    (v : W1p volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (w1pPartialDerivL i u x * W1p.value v x + W1p.value u x * w1pPartialDerivL i v x) = 0 := by
  rw [hΩ.setIntegral_w1pPartialDerivL_mul_eq_integral_trace_outerNormal i u v]
  have htr : frontierTraceEuclidL hΩ.dim_pos hΩ u = 0 :=
    (mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hΩ.dim_pos hΩ u).mp hu
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(Lp.eq_zero_iff_ae_eq_zero.mp htr).filter_mono
    (ae_mono Measure.restrict_le_self)] with y hy
  simp [hy]

/-- **Zero-trace specialization (right factor)**: if `v ∈ W^{1,2}_0(Ω)`, the boundary term in
the weak Gauss–Green identity vanishes. -/
theorem IsBoundedLipschitzDomain.setIntegral_w1pPartialDerivL_mul_eq_zero_of_mem_w1p0_right
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (i : Fin d) (u : W1p volume Ω 2) {v : W1p volume Ω 2} (hv : v ∈ w1p0Submodule volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (w1pPartialDerivL i u x * W1p.value v x + W1p.value u x * w1pPartialDerivL i v x) = 0 := by
  rw [hΩ.setIntegral_w1pPartialDerivL_mul_eq_integral_trace_outerNormal i u v]
  have htr : frontierTraceEuclidL hΩ.dim_pos hΩ v = 0 :=
    (mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hΩ.dim_pos hΩ v).mp hv
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(Lp.eq_zero_iff_ae_eq_zero.mp htr).filter_mono
    (ae_mono Measure.restrict_le_self)] with y hy
  simp [hy]

/-- **Zero-trace integration by parts**: for `u ∈ W^{1,2}(Ω)` and `v ∈ W^{1,2}_0(Ω)`,
`∫_Ω ∂_i u · v = - ∫_Ω u · ∂_i v`. -/
theorem IsBoundedLipschitzDomain.setIntegral_w1pPartialDerivL_mul_eq_neg_of_mem_w1p0_right
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (i : Fin d) (u : W1p volume Ω 2) {v : W1p volume Ω 2} (hv : v ∈ w1p0Submodule volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w1pPartialDerivL i u x * W1p.value v x =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value u x * w1pPartialDerivL i v x := by
  have hint1 : Integrable (fun x ↦ w1pPartialDerivL i u x * W1p.value v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp (w1pPartialDerivL i u)).integrable_mul (Lp.memLp (W1p.value v))
  have hint2 : Integrable (fun x ↦ W1p.value u x * w1pPartialDerivL i v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (w1pPartialDerivL i v))
  have h0 := hΩ.setIntegral_w1pPartialDerivL_mul_eq_zero_of_mem_w1p0_right i u hv
  rw [integral_add hint1 hint2] at h0
  linarith

/-- **Zero-trace vector-divergence theorem**: if `vecFrontierTraceEuclidL hΩ.dim_pos hΩ u = 0`
(equivalently `u ∈ H¹₀(Ω; ℝ^d)`), then `∫_Ω div u = 0`. -/
theorem IsBoundedLipschitzDomain.setIntegral_sobolevDivL_eq_zero_of_vecFrontierTrace_eq_zero
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : SobolevH1Vec Ω} (hu : vecFrontierTraceEuclidL hΩ.dim_pos hΩ u = 0) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), sobolevDivL u x = 0 := by
  rw [hΩ.setIntegral_sobolevDivL_eq_integral_trace_outerNormal u]
  have htr : ∀ i : Fin d,
      (frontierTraceEuclidL hΩ.dim_pos hΩ (u i) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := fun i ↦
    Lp.eq_zero_iff_ae_eq_zero.mp <| by
      simpa [vecFrontierTraceEuclidL_apply] using congrArg (fun z ↦ z i) hu
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(ae_all_iff.2 htr).filter_mono (ae_mono Measure.restrict_le_self)] with y hy
  exact Finset.sum_eq_zero fun i _ ↦ by simp [hy i]

/-! ### 5. Concrete Positive Witness on `B(0, 1) ⊆ ℝ²` -/

/-- **Concrete nontrivial weak Gauss–Green witness on `B(0, 1) ⊆ ℝ²`**: taking `u(x) = x₀`
(`coordW1pBall 1 0`) and `v = 1` (`constW1p _ 1`), both sides of
`setIntegral_w1pPartialDerivL_mul_eq_integral_trace_outerNormal` equal `volume.real (ball 0 1) > 0`.
-/
theorem ball_fin_two_weak_gauss_green_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      isBoundedLipschitzDomain_ball (by decide) 0 one_pos
    let u : W1p volume Ω 2 := coordW1pBall 1 0
    let v : W1p volume Ω 2 := constW1p measure_ball_lt_top 1
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (w1pPartialDerivL 0 u x * W1p.value v x + W1p.value u x * w1pPartialDerivL 0 v x)) =
        ∫ y in sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          frontierTraceEuclidL hΩ.dim_pos hΩ u y * frontierTraceEuclidL hΩ.dim_pos hΩ v y *
            outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
              (Ω : Set (EuclideanSpace ℝ (Fin 2))) y 0
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      0 < ∫ y in sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          frontierTraceEuclidL hΩ.dim_pos hΩ u y * frontierTraceEuclidL hΩ.dim_pos hΩ v y *
            outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
              (Ω : Set (EuclideanSpace ℝ (Fin 2))) y 0
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro Ω hΩ u v
  have hGG := hΩ.setIntegral_w1pPartialDerivL_mul_eq_integral_trace_outerNormal 0 u v
  have h1 : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  have hrb : reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) = sphere 0 1 :=
    TauCeti.reducedBoundary_ball h1 0 one_pos
  erw [hrb] at hGG
  have hproj : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hw0 : TauCeti.HasWeakFDerivOn volume Ω (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
      (fun _ ↦ innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
    refine (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hproj.contDiffOn).congr_ae_deriv ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    ext v
    rw [innerSL_apply_apply, inner_gradient_left]
    change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x v =
      innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) v
    rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv]
    simp [EuclideanSpace.inner_single_left]
  have hu_grad : (W1p.gradient u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    filter_upwards [((W1p.hasWeakFDerivOn u).congr_ae (value_coordW1pBall_ae 1 0)).ae_eq hw0]
      with x hx
    exact innerSL_inj.1 hx
  have hv_grad : W1p.gradient v = 0 := gradient_constW1p measure_ball_lt_top 1
  have hLHS : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (w1pPartialDerivL 0 u x * W1p.value v x + W1p.value u x * w1pPartialDerivL 0 v x)) =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    have hdu : w1pPartialDerivL 0 u =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [w1pPartialDerivL_apply_ae 0 u, hu_grad] with x hx1 hx2
      rw [hx1, hx2]
      simp
    have hv_grad_ae : (W1p.gradient v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
      rw [hv_grad]
      exact Lp.coeFn_zero _ _ _
    have hdv : w1pPartialDerivL 0 v =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [w1pPartialDerivL_apply_ae 0 v, hv_grad_ae] with x hx1 hx2
      rw [hx1, hx2, Pi.zero_apply, inner_zero_left]
    have hae : (fun x ↦ w1pPartialDerivL 0 u x * W1p.value v x +
        W1p.value u x * w1pPartialDerivL 0 v x) =ᵐ[volume.restrict (Ω : Set _)]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [hdu, hdv, value_constW1p_ae measure_ball_lt_top 1] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
      ring
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hpos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).ne'
      measure_ball_lt_top.ne
  exact ⟨hGG, hGG ▸ hLHS.symm ▸ hpos⟩

end WeakGaussGreen

end MeasureTheory

end
