module

public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Trace
public import PaperLib.MeasureTheory.Function.PseudoRearrangement
public import PaperLib.MeasureTheory.Function.SymmetricRearrangement
public import TauCeti.Analysis.BoundedVariation.Space

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Divergence
import PaperLib.Analysis.SobolevSymmetrization.CoareaShell
import PaperLib.Analysis.SobolevSymmetrization.PolyaSzego
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Isoperimetric
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# General-`L^p` Boundary Traces, Surface Isoperimetry, and Non-Homogeneous Coarea Shell Bounds

This module develops general-exponent `L^p` Euclidean boundary traces (`1 ≤ p < ∞`), perimeter
domination and frontier surface-area isoperimetry, zero-extension `BV` estimates, and the
non-homogeneous Fleming–Rishel coarea shell inequality on bounded Lipschitz domains
`Ω ⊆ EuclideanSpace ℝ (Fin d)`:

1. **General-`p` Euclidean frontier trace (`MeasureTheory.euclidFrontierTraceLp`)**: for
   `1 ≤ p < ∞`, conjugating `TauCeti.W1p.frontierTrace` by `euclideanSplitEquiv hΩ.dim_pos`
   defines a continuous linear trace `W^{1,p}(Ω) →L[ℝ] L^p(∂Ω, σ_Ω)` characterized by boundary
   restriction on functions continuous on `closure Ω` and having kernel `W^{1,p}_0(Ω)`. We
   establish constant Sobolev functions (`constW1pLp`), continuous exponent lowering
   `W^{1,p}(Ω) →L[ℝ] W^{1,1}(Ω)` (`w1pToOneL`) with `σ_Ω`-a.e. trace agreement, and trace
   compatibility with `W1p.posPartAbove`, `W1p.posPart`, nonnegativity, `W1p.abs`, `W1p.inf`, and
   interval clamping.
2. **Perimeter domination and frontier surface-area isoperimetry**: testing De Giorgi perimeter
   against smooth compactly supported vector fields via the Lipschitz Gauss–Green divergence
   inequality yields `P(Ω) ≤ σ_Ω(ℝ^d)`. Computing the exact frontier surface measure and perimeter
   of the Schwarz-symmetrized ball `Ω*` and combining with the Euclidean isoperimetric inequality
   yields `σ_{Ω*}(ℝ^d) ≤ σ_Ω(ℝ^d)` (`|∂Ω*| ≤ |∂Ω|`).
3. **Zero-extension `BV` bound and non-homogeneous Fleming–Rishel coarea shell inequality**:
   extending `w ∈ W^{1,1}(Ω)` by zero outside `Ω` produces an element of `BV(ℝ^d)` with total
   variation at most `∫_Ω ‖∇w‖ + ∫ |Tr w| dσ_Ω`. Applying the scalar coarea formula and boundary
   layer-cake representation to the clamped Sobolev function of `u ∈ W^{1,p}(Ω)` (`1 ≤ p < ∞`) on
   `[t₁, t₂]` (`0 ≤ t₁ ≤ t₂`) bounds `∫_{t₁}^{t₂} P({x ∈ Ω | t < u(x)}) dt` (and its Euclidean
   isoperimetric distribution-function lower bound for `0 ≤ᵐ u`) by
   `∫_{t₁ < u ≤ t₂} ‖∇u‖ + ∫_{t₁}^{t₂} σ_Ω.real {y | t < Tr u(y)} dt`, with exact equality
   witnessed on the planar unit disk `B(0, 1) ⊂ ℝ²`.

## Main declarations

* `MeasureTheory.denseRange_restrictL_ofTestFunctionₗ_top_of_isBoundedLipschitzDomain`,
  `MeasureTheory.euclidFrontierTraceLp`, `MeasureTheory.euclidFrontierTraceLp_def`,
  `MeasureTheory.euclidFrontierTraceLp_ae_eq_of_continuousOn`,
  `MeasureTheory.mem_w1p0Submodule_iff_euclidFrontierTraceLp_eq_zero`,
  `MeasureTheory.ker_euclidFrontierTraceLp`.
* `MeasureTheory.constW1pLp`, `MeasureTheory.constW1pLp_def`, `MeasureTheory.value_constW1pLp_ae`,
  `MeasureTheory.gradient_constW1pLp`, `MeasureTheory.gradient_constW1pLp_ae`,
  `MeasureTheory.euclidFrontierTraceLp_constW1pLp_ae`,
  `MeasureTheory.w1pToOneL`, `MeasureTheory.w1pToOneL_def`, `MeasureTheory.value_w1pToOneL_ae`,
  `MeasureTheory.gradient_w1pToOneL_ae`, `MeasureTheory.euclidFrontierTraceLp_w1pToOneL_ae`.
* `MeasureTheory.euclidFrontierTraceLp_posPartAbove_ae`,
  `MeasureTheory.euclidFrontierTraceLp_posPart_ae`,
  `MeasureTheory.euclidFrontierTraceLp_nonneg_ae`,
  `MeasureTheory.euclidFrontierTraceLp_abs_ae`,
  `MeasureTheory.euclidFrontierTraceLp_inf_ae`,
  `MeasureTheory.value_inf_posPartAbove_constW1pLp_ae`,
  `MeasureTheory.euclidFrontierTraceLp_inf_posPartAbove_constW1pLp_ae`,
  `MeasureTheory.setIntegral_norm_gradient_inf_posPartAbove_constW1pLp`.
* `MeasureTheory.IsBoundedLipschitzDomain.perimeter_le_euclideanSurfaceMeasure`,
  `MeasureTheory.euclideanSurfaceMeasure_symmetrizedBall_eq_ofReal`,
  `MeasureTheory.euclideanSurfaceMeasure_symmetrizedBall_eq_perimeter`,
  `MeasureTheory.euclideanSurfaceMeasure_symmetrizedBall_pos`,
  `MeasureTheory.euclideanSurfaceMeasure_symmetrizedBall_lt_top`,
  `MeasureTheory.IsBoundedLipschitzDomain.euclideanSurfaceMeasure_symmetrizedBall_le`,
  `MeasureTheory.IsBoundedLipschitzDomain.euclideanSurfaceMeasure_real_symmetrizedBall_le`.
* `MeasureTheory.totalVariationOn_indicator_value_le`, `MeasureTheory.memBV_indicator_value`,
  `MeasureTheory.setIntegral_perimeter_setOf_lt_le_gradient_add_trace`,
  `MeasureTheory.setIntegral_perimeter_setOf_lt_abs_le_gradient_add_trace`,
  `MeasureTheory.setIntegral_rpow_distributionFun_le_gradient_add_trace`,
  `MeasureTheory.setIntegral_rpow_distributionFun_le_gradient_add_trace_of_pos`,
  `MeasureTheory.nontrivial_w1p_ball_fin_two`,
  `MeasureTheory.trace_variation_ball_fin_two_witness`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TestFunction
open TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace Topology

namespace MeasureTheory

open PaperLib.Analysis.Sobolev hiding isFiniteMeasure_euclideanSurfaceMeasure

/-! ### 1. General-`p` Euclidean Frontier Trace, Exponent Lowering, and Lattice Compatibility -/

section FrontierTraceLp

variable {d : ℕ}

private theorem isFiniteMeasure_euclideanSurfaceMeasure
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    IsFiniteMeasure (euclideanSurfaceMeasure Ω) := by
  refine ⟨?_⟩
  rw [euclideanSurfaceMeasure_univ, ← inter_self (frontier Ω),
    ← euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet]
  exact euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Restrictions to `Ω` of compactly supported smooth functions on `ℝ^d` are dense in
`W^{1,p}(Ω)` (`1 ≤ p < ∞`) for every bounded Lipschitz domain `Ω ⊆ ℝ^d`. -/
theorem denseRange_restrictL_ofTestFunctionₗ_top_of_isBoundedLipschitzDomain
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    DenseRange fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) ↦
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ) := by
  let hd := hΩ.dim_pos
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let Ω' := euclideanSplitOpens hd Ω
  have hpreΩ := euclideanSplitOpens_eq_preimage hd Ω
  have hpreΩ' := euclideanSplitOpens_preimage_eq hd Ω
  obtain ⟨T', hT', _⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (Ω := Ω') (p := p)
    hLD.choose_spec.1 hLD.choose_spec.2
  have hpre_top : ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) =
      e ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) : Set _) := by simp
  let T : W1p volume Ω p →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p :=
    (W1p.compAffineIsometryEquivL e hpre_top).comp
      (T'.comp (W1p.compAffineIsometryEquivL e.symm hpreΩ))
  have hmp_Ω : MeasurePreserving e (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (volume.restrict (Ω' : Set _)) := by
    have he_coe : (e : _ → _) = euclideanSplitEquiv hd := rfl
    rw [hpreΩ', he_coe]
    exact (euclideanSplitEquiv hd).measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
  have hsurj : Function.Surjective (W1p.restrictL (p := p) (mu := volume) (le_top : Ω ≤ ⊤)) := by
    intro u
    let u' := W1p.compAffineIsometryEquivL e.symm hpreΩ u
    refine ⟨T u, W1p.ext_value (Lp.ext ?_)⟩
    have hres' : W1p.restrictL (le_top : Ω' ≤ ⊤) (T' u') = u' := congrArg (· u') hT'
    have hval_T' : W1p.value (T' u') =ᵐ[volume.restrict (Ω' : Set _)] W1p.value u' :=
      (W1p.value_restrictL_ae (le_top : Ω' ≤ ⊤) (T' u')).symm.trans
        (EventuallyEq.of_eq (congrArg (fun w ↦ (W1p.value w : _ → ℝ)) hres'))
    have hTu_ae : W1p.value (T u) =ᵐ[volume] fun x ↦ W1p.value (T' u') (e x) := by
      dsimp only [T, ContinuousLinearMap.comp_apply, u']
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        W1p.value_compAffineIsometryEquivL_ae e hpre_top (T' u')
    filter_upwards [W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (T u),
      ae_restrict_of_ae hTu_ae, hmp_Ω.quasiMeasurePreserving.ae hval_T',
      hmp_Ω.quasiMeasurePreserving.ae (W1p.value_compAffineIsometryEquivL_ae e.symm hpreΩ u)]
      with x h1 h2 h3 h4
    exact h1.trans (h2.trans (h3.trans (h4.trans (by simp))))
  exact hsurj.denseRange.comp (W1p.denseRange_ofTestFunctionₗ_top hp)
    (W1p.restrictL le_top).continuous

/-- Canonical general-exponent Euclidean boundary trace `W^{1,p}(Ω) →L[ℝ] L^p(∂Ω, σ_Ω)`
(`1 ≤ p < ∞`) on a bounded Lipschitz domain `Ω ⊆ ℝ^d`, obtained by conjugating
`TauCeti.W1p.frontierTrace` along `euclideanSplitEquiv hΩ.dim_pos`. -/
def euclidFrontierTraceLp
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    W1p volume Ω p →L[ℝ]
      Lp ℝ p (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  let hd := hΩ.dim_pos
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let pullL := W1p.compAffineIsometryEquivL (p := p)
    (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm (euclideanSplitOpens_eq_preimage hd Ω)
  let tr' := W1p.frontierTrace (Ω := euclideanSplitOpens hd Ω) (p := p) hp
    hLD.choose_spec.1 hLD.choose_spec.2
  let backL := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ (euclideanSplitEquiv hd)
    (measurePreserving_euclideanSplitEquiv_surface hd Ω)).toContinuousLinearMap
  backL.comp (tr'.comp pullL)

/-- Definitional unfolding of `MeasureTheory.euclidFrontierTraceLp`. -/
theorem euclidFrontierTraceLp_def
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    euclidFrontierTraceLp hΩ hp =
      let hd := hΩ.dim_pos
      let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
      let pullL := W1p.compAffineIsometryEquivL (p := p)
        (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm (euclideanSplitOpens_eq_preimage hd Ω)
      let tr' := W1p.frontierTrace (Ω := euclideanSplitOpens hd Ω) (p := p) hp
        hLD.choose_spec.1 hLD.choose_spec.2
      let backL := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ (euclideanSplitEquiv hd)
        (measurePreserving_euclideanSplitEquiv_surface hd Ω)).toContinuousLinearMap
      backL.comp (tr'.comp pullL) := by rfl

/-- On a bounded Lipschitz domain `Ω ⊆ ℝ^d`, if `u ∈ W^{1,p}(Ω)` (`1 ≤ p < ∞`) agrees a.e. on
`Ω` with `f` continuous on `closure Ω`, then `euclidFrontierTraceLp hΩ hp u =ᵐ[σ_Ω] f`. -/
theorem euclidFrontierTraceLp_ae_eq_of_continuousOn
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {u : W1p volume Ω p}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) :
    euclidFrontierTraceLp hΩ hp u =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      f := by
  let hd := hΩ.dim_pos
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let hpre := euclideanSplitOpens_eq_preimage hd Ω
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let hmp := measurePreserving_euclideanSplitEquiv_surface hd Ω
  let u' := W1p.compAffineIsometryEquivL e.symm hpre u
  have hsymm : ∀ x, e.symm (euclideanSplitEquiv hd x) = x := fun x ↦ e.symm_apply_apply x
  have hcl : MapsTo e.symm (closure (euclideanSplitOpens hd Ω : Set _)) (closure (Ω : Set _)) :=
    fun y hy ↦ by
      change y ∈ closure ((euclideanSplitEquiv hd).toHomeomorph '' (Ω : Set _)) at hy
      rw [← (euclideanSplitEquiv hd).toHomeomorph.image_closure] at hy
      rcases hy with ⟨x, hx, rfl⟩
      change e.symm (euclideanSplitEquiv hd x) ∈ _; rwa [hsymm x]
  have hmp_vol : MeasurePreserving e.symm
      (volume.restrict (euclideanSplitOpens hd Ω : Set _)) (volume.restrict (Ω : Set _)) := by
    have hsymm_coe : (e.symm : _ → _) = (euclideanSplitEquiv hd).symm := rfl
    rw [hsymm_coe, hpre]
    exact (euclideanSplitEquiv hd).symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  have hu' : W1p.value u' =ᵐ[volume.restrict (euclideanSplitOpens hd Ω : Set _)]
      fun y ↦ f (e.symm y) :=
    (W1p.value_compAffineIsometryEquivL_ae e.symm hpre u).trans
      (hmp_vol.quasiMeasurePreserving.ae hu)
  have htr' := W1p.frontierTrace_ae_eq_of_continuousOn (Ω := euclideanSplitOpens hd Ω) (p := p) hp
    hLD.choose_spec.1 hLD.choose_spec.2 (hf.comp e.symm.continuous.continuousOn hcl) hu'
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (W1p.frontierTrace (Ω := euclideanSplitOpens hd Ω) (p := p) hp
        hLD.choose_spec.1 hLD.choose_spec.2 u') hmp,
    hmp.quasiMeasurePreserving.ae htr'] with x hx1 hx2
  change (Lp.compMeasurePreserving (euclideanSplitEquiv hd) hmp
    (W1p.frontierTrace (Ω := euclideanSplitOpens hd Ω) (p := p) hp
      hLD.choose_spec.1 hLD.choose_spec.2 u')) x = f x
  rw [hx1, Function.comp_apply, hx2, Function.comp_apply, hsymm x]

/-- Kernel characterization: `u ∈ W^{1,p}_0(Ω)` iff `euclidFrontierTraceLp hΩ hp u = 0`. -/
theorem mem_w1p0Submodule_iff_euclidFrontierTraceLp_eq_zero
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : W1p volume Ω p) :
    u ∈ w1p0Submodule volume Ω p ↔ euclidFrontierTraceLp hΩ hp u = 0 := by
  let hd := hΩ.dim_pos
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let backLI := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ (euclideanSplitEquiv hd)
    (measurePreserving_euclideanSplitEquiv_surface hd Ω)
  have hdef : euclidFrontierTraceLp hΩ hp u =
      backLI (W1p.frontierTrace (Ω := euclideanSplitOpens hd Ω) (p := p) hp
        hLD.choose_spec.1 hLD.choose_spec.2
        (W1p.compAffineIsometryEquivL e.symm (euclideanSplitOpens_eq_preimage hd Ω) u)) := rfl
  rw [W1p.mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq_zero
    (Ω := euclideanSplitOpens hd Ω) (p := p) hp hLD.choose_spec.1 hLD.choose_spec.2 e
    (euclideanSplitOpens_eq_preimage hd Ω) u, hdef]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ backLI.injective (by simpa using h)⟩

/-- The kernel of `euclidFrontierTraceLp hΩ hp` is `W^{1,p}_0(Ω)`. -/
theorem ker_euclidFrontierTraceLp
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    LinearMap.ker (euclidFrontierTraceLp hΩ hp).toLinearMap =
      (w1p0Submodule volume Ω p).toSubmodule := by
  ext u
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ClosedSubmodule.mem_toSubmodule_iff,
    mem_w1p0Submodule_iff_euclidFrontierTraceLp_eq_zero hΩ hp]

private lemma memLp_const_of_isBounded
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (c : ℝ) :
    MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp aestronglyMeasurable_const,
    lintegral_const]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg eNorm_ne_top)
    (by simpa using hb.measure_lt_top)

/-- Constant scalar function `c` viewed as an element of `W^{1,p}(Ω)` (`1 ≤ p < ∞`) on any
bounded open set `Ω ⊆ ℝ^d`. -/
def constW1pLp (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (c : ℝ) : W1p volume Ω p :=
  let hmem := memLp_const_of_isBounded hb hp c
  W1p.mk (hmem.toLp _) 0 <| by
    have hconst : HasWeakFDerivOn volume Ω (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) 0 :=
      hasWeakFDerivOn_iff.2 fun _ ↦ hasWeakLineDerivOn_const c
    refine (hconst.congr_ae hmem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
    rw [hx, Pi.zero_apply, Pi.zero_apply, map_zero]

/-- Definitional unfolding of `MeasureTheory.constW1pLp`. -/
theorem constW1pLp_def (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (c : ℝ) :
    constW1pLp hb hp c =
      have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
        ⟨by simpa using hb.measure_lt_top⟩
      W1p.const (mu := volume) (Omega := Ω) (p := p) c := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hb.measure_lt_top⟩
  refine W1p.ext_value (Lp.ext ?_)
  rw [constW1pLp, W1p.value_mk, W1p.value_const]
  exact (memLp_const_of_isBounded hb hp c).coeFn_toLp.trans (Lp.coeFn_const p _ c).symm

/-- Almost everywhere on `Ω`, the value of `constW1pLp hb hp c` equals `c`. -/
theorem value_constW1pLp_ae (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (c : ℝ) :
    W1p.value (constW1pLp hb hp c) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun _ ↦ c := by
  rw [constW1pLp, W1p.value_mk]; exact (memLp_const_of_isBounded hb hp c).coeFn_toLp

/-- The weak gradient of `constW1pLp hb hp c` is `0`. -/
@[simp, grind =] theorem gradient_constW1pLp (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (c : ℝ) :
    W1p.gradient (constW1pLp hb hp c) = 0 := W1p.gradient_mk _ _ _

/-- Almost everywhere on `Ω`, the weak gradient of `constW1pLp hb hp c` vanishes. -/
theorem gradient_constW1pLp_ae (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (c : ℝ) :
    W1p.gradient (constW1pLp hb hp c) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      0 := by rw [gradient_constW1pLp]; exact Lp.coeFn_zero _ _ _

/-- On a bounded Lipschitz domain, `euclidFrontierTraceLp` of `constW1pLp` equals `c` a.e. -/
theorem euclidFrontierTraceLp_constW1pLp_ae
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (c : ℝ) :
    euclidFrontierTraceLp hΩ hp (constW1pLp (isBounded_of_isBoundedLipschitzDomain hΩ) hp c) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ c :=
  euclidFrontierTraceLp_ae_eq_of_continuousOn hΩ hp continuousOn_const
    (value_constW1pLp_ae (isBounded_of_isBoundedLipschitzDomain hΩ) hp c)

private lemma toReal_rpow_one_sub_inv_le_max_one {a : ℝ} (ha : 0 ≤ a)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    a ^ (1 - 1 / p.toReal) ≤ max 1 a := by
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have he0 : 0 ≤ 1 - 1 / p.toReal :=
    sub_nonneg.2 (div_le_one_of_le₀ hp1 (zero_le_one.trans hp1))
  have he1 : 1 - 1 / p.toReal ≤ 1 := sub_le_self 1 (by positivity)
  rcases le_or_gt a 1 with ha1 | h1a
  · exact (Real.rpow_le_one ha ha1 he0).trans (le_max_left _ _)
  · exact (Real.rpow_le_self_of_one_le h1a.le he1).trans (le_max_right _ _)

private def lpToOneL {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Lp E p μ →L[ℝ] Lp E 1 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f.1, Lp.antitone (Fact.out : (1 : ℝ≥0∞) ≤ p) f.2⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
    (max 1 (μ univ).toReal) fun f ↦ by
      let f1 : Lp E 1 μ := ⟨f.1, Lp.antitone (Fact.out : (1 : ℝ≥0∞) ≤ p) f.2⟩
      have hnorm : ‖f1‖ = ∫ x, ‖f x‖ ∂μ := L1.norm_eq_integral_norm f1
      have hle := Lp.integral_norm_le_mul_norm f
      rw [← ENNReal.toReal_rpow] at hle
      exact (hnorm.trans_le hle).trans (mul_le_mul_of_nonneg_right
        (toReal_rpow_one_sub_inv_le_max_one ENNReal.toReal_nonneg hp) (norm_nonneg f))

private lemma coeFn_lpToOneL_ae {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure α) [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp E p μ) : lpToOneL μ hp f =ᵐ[μ] f := EventuallyEq.rfl

/-- Continuous linear exponent-lowering inclusion `W^{1,p}(Ω) →L[ℝ] W^{1,1}(Ω)` (`1 ≤ p < ∞`) on
any bounded open set `Ω ⊆ ℝ^d`. -/
def w1pToOneL (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    W1p volume Ω p →L[ℝ] W1p volume Ω 1 :=
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hb.measure_lt_top⟩
  LinearMap.mkContinuous
    { toFun := W1p.ofExponentLE (Fact.out : (1 : ℝ≥0∞) ≤ p)
      map_add' := W1p.ofExponentLE_add (Fact.out : (1 : ℝ≥0∞) ≤ p)
      map_smul' := W1p.ofExponentLE_smul (Fact.out : (1 : ℝ≥0∞) ≤ p) }
    (max 1 (volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))))) fun u ↦ by
      let J1 : Sobolev1JetLp volume Ω 1 := W1p.ofExponentLE (Fact.out : (1 : ℝ≥0∞) ≤ p) u
      have hcoe : (J1 : EuclideanSpace ℝ (Fin d) → _) = (u : Sobolev1JetLp volume Ω p) := by
        dsimp only [J1]; rw [W1p.coe_ofExponentLE, Lp.coeFn_ofExponentLEL]
      have h1 : ‖J1‖ = ∫ x, ‖(u : Sobolev1JetLp volume Ω p) x‖
          ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [L1.norm_eq_integral_norm J1, hcoe]
      have hle := Lp.integral_norm_le_mul_norm (u : Sobolev1JetLp volume Ω p)
      rw [Measure.restrict_apply_univ, ← ENNReal.toReal_rpow, ← Measure.real_def] at hle
      exact (h1.trans_le hle).trans (mul_le_mul_of_nonneg_right
        (toReal_rpow_one_sub_inv_le_max_one measureReal_nonneg hp) (norm_nonneg u))

/-- Definitional unfolding of `MeasureTheory.w1pToOneL` on elements. -/
theorem w1pToOneL_def (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : W1p volume Ω p) :
    w1pToOneL hb hp u =
      have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
        ⟨by simpa using hb.measure_lt_top⟩
      W1p.ofExponentLE (Fact.out : (1 : ℝ≥0∞) ≤ p) u := Subtype.ext (Subtype.ext rfl)

/-- Almost everywhere on `Ω`, `w1pToOneL` preserves the Sobolev value. -/
theorem value_w1pToOneL_ae (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : W1p volume Ω p) :
    W1p.value (w1pToOneL hb hp u) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      W1p.value u := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hb.measure_lt_top⟩
  exact EventuallyEq.of_eq (W1p.coeFn_value_ofExponentLE (Fact.out : (1 : ℝ≥0∞) ≤ p) u)

/-- Almost everywhere on `Ω`, `w1pToOneL` preserves the weak gradient. -/
theorem gradient_w1pToOneL_ae (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : W1p volume Ω p) :
    W1p.gradient (w1pToOneL hb hp u) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      W1p.gradient u := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hb.measure_lt_top⟩
  exact EventuallyEq.of_eq (W1p.coeFn_gradient_ofExponentLE (Fact.out : (1 : ℝ≥0∞) ≤ p) u)

/-- On a bounded Lipschitz domain `Ω ⊆ ℝ^d`, lowering the Sobolev exponent from `p` to `1` via
`w1pToOneL` preserves the Euclidean frontier trace `σ_Ω`-almost everywhere. -/
theorem euclidFrontierTraceLp_w1pToOneL_ae
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : W1p volume Ω p) :
    euclidFrontierTraceLp hΩ hp u =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      euclidFrontierTraceLp hΩ ENNReal.one_ne_top
        (w1pToOneL (isBounded_of_isBoundedLipschitzDomain hΩ) hp u) := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : IsFiniteMeasure σ := isFiniteMeasure_euclideanSurfaceMeasure hΩ
  let L₁ : W1p volume Ω p →L[ℝ] Lp ℝ 1 σ := (lpToOneL σ hp).comp (euclidFrontierTraceLp hΩ hp)
  let L₂ : W1p volume Ω p →L[ℝ] Lp ℝ 1 σ :=
    (euclidFrontierTraceLp hΩ ENNReal.one_ne_top).comp
      (w1pToOneL (isBounded_of_isBoundedLipschitzDomain hΩ) hp)
  have heq : L₁ = L₂ := DFunLike.coe_injective <|
    (denseRange_restrictL_ofTestFunctionₗ_top_of_isBoundedLipschitzDomain hΩ hp).equalizer
      L₁.continuous L₂.continuous <| funext fun φ ↦ by
        let uφ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ)
        have hv : W1p.value uφ =ᵐ[volume.restrict (Ω : Set _)] φ :=
          W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ
        have h1 : L₁ uφ =ᵐ[σ] φ := (coeFn_lpToOneL_ae σ hp _).trans
          (euclidFrontierTraceLp_ae_eq_of_continuousOn hΩ hp φ.continuous.continuousOn hv)
        have h2 : L₂ uφ =ᵐ[σ] φ :=
          euclidFrontierTraceLp_ae_eq_of_continuousOn hΩ ENNReal.one_ne_top
            φ.continuous.continuousOn
            ((value_w1pToOneL_ae (isBounded_of_isBoundedLipschitzDomain hΩ) hp uφ).trans hv)
        exact Lp.ext (h1.trans h2.symm)
  exact (coeFn_lpToOneL_ae σ hp (euclidFrontierTraceLp hΩ hp u)).symm.trans
    (EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 1 σ ↦ (f : _ → ℝ)) (congrArg (· u) heq)))

/-- For `1 ≤ p < ∞` and `0 ≤ k`, the frontier trace commutes with positive truncation above `k`:
`euclidFrontierTraceLp hΩ hp ((u - k)⁺) =ᵐ[σ_Ω] max (euclidFrontierTraceLp hΩ hp u - k) 0`. -/
theorem euclidFrontierTraceLp_posPartAbove_ae
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {k : ℝ} (hk : 0 ≤ k) (u : W1p volume Ω p) :
    euclidFrontierTraceLp hΩ hp (W1p.posPartAbove hp hk u) =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun y ↦ max (euclidFrontierTraceLp hΩ hp u y - k) 0 := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : IsFiniteMeasure σ := isFiniteMeasure_euclideanSurfaceMeasure hΩ
  let T₁ : W1p volume Ω p → Lp ℝ p σ :=
    fun w ↦ euclidFrontierTraceLp hΩ hp (W1p.posPartAbove hp hk w)
  let T₂ : W1p volume Ω p → Lp ℝ p σ :=
    fun w ↦ Lp.posPart (euclidFrontierTraceLp hΩ hp w - Lp.const p σ k)
  have hc₁ : Continuous T₁ :=
    (euclidFrontierTraceLp hΩ hp).continuous.comp (W1p.continuous_posPartAbove hp hk)
  have hc₂ : Continuous T₂ :=
    Lp.continuous_posPart.comp ((euclidFrontierTraceLp hΩ hp).continuous.sub continuous_const)
  have hT₂_ae : ∀ g : Lp ℝ p σ, Lp.posPart (g - Lp.const p σ k) =ᵐ[σ] fun y ↦ max (g y - k) 0 :=
    fun g ↦ by
      filter_upwards [Lp.coeFn_posPart (g - Lp.const p σ k), Lp.coeFn_sub g (Lp.const p σ k),
        Lp.coeFn_const p σ k] with y hpos hsub hc
      rw [hpos, hsub, Pi.sub_apply, hc, Function.const_apply]
  have heq : T₁ u = T₂ u := by
    refine (denseRange_restrictL_ofTestFunctionₗ_top_of_isBoundedLipschitzDomain hΩ hp).induction_on
      u (isClosed_eq hc₁ hc₂) fun φ ↦ ?_
    let uφ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ)
    have hv := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p) (le_top : Ω ≤ ⊤) φ
    have hv_trunc : W1p.value (W1p.posPartAbove hp hk uφ) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ max (φ x - k) 0 :=
      (W1p.value_posPartAbove_ae hp hk uφ).trans (hv.mono fun x hφx ↦ by dsimp only; rw [hφx])
    have htr₁ := euclidFrontierTraceLp_ae_eq_of_continuousOn hΩ hp
      ((φ.continuous.sub continuous_const).max continuous_const).continuousOn hv_trunc
    have htr₂ : T₂ uφ =ᵐ[σ] fun y ↦ max (φ y - k) 0 := by
      filter_upwards [hT₂_ae (euclidFrontierTraceLp hΩ hp uφ),
        euclidFrontierTraceLp_ae_eq_of_continuousOn hΩ hp φ.continuous.continuousOn hv]
        with y hy hφy
      dsimp only [T₂]; rw [hy, hφy]
    exact Lp.ext (htr₁.trans htr₂.symm)
  exact (EventuallyEq.of_eq (congrArg (fun f : Lp ℝ p σ ↦ (f : _ → ℝ)) heq)).trans
    (hT₂_ae (euclidFrontierTraceLp hΩ hp u))

/-- The frontier trace commutes with `W1p.posPart`. -/
theorem euclidFrontierTraceLp_posPart_ae
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : W1p volume Ω p) :
    euclidFrontierTraceLp hΩ hp (W1p.posPart hp u) =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun y ↦ max (euclidFrontierTraceLp hΩ hp u y) 0 := by
  have h := euclidFrontierTraceLp_posPartAbove_ae hΩ hp (le_refl (0 : ℝ)) u
  rw [W1p.posPartAbove_zero hp] at h
  exact h.mono fun y hy ↦ by simpa only [sub_zero] using hy

/-- Order preservation of `euclidFrontierTraceLp` on `a.e.` nonnegative Sobolev functions. -/
theorem euclidFrontierTraceLp_nonneg_ae
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {u : W1p volume Ω p}
    (hu : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] W1p.value u) :
    0 ≤ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      euclidFrontierTraceLp hΩ hp u := by
  have hpos_eq : W1p.posPart hp u = u := W1p.ext_value (Lp.ext <| by
    filter_upwards [W1p.value_posPart hp u ▸ Lp.coeFn_posPart (W1p.value u), hu] with x hx hnn
    rw [hx, max_eq_left (by simpa using hnn)])
  filter_upwards [euclidFrontierTraceLp_posPart_ae hΩ hp u] with y hy
  rw [hpos_eq] at hy; rw [Pi.zero_apply, hy]; exact le_max_right _ _

/-- Modulus compatibility of `euclidFrontierTraceLp`. -/
theorem euclidFrontierTraceLp_abs_ae
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : W1p volume Ω p) :
    euclidFrontierTraceLp hΩ hp (W1p.abs hp u) =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun y ↦ |euclidFrontierTraceLp hΩ hp u y| := by
  have hneg_ae : euclidFrontierTraceLp hΩ hp (-u) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      -(euclidFrontierTraceLp hΩ hp u : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [map_neg]; exact Lp.coeFn_neg _
  rw [W1p.abs_def, W1p.negPart_def, map_add]
  filter_upwards [Lp.coeFn_add (euclidFrontierTraceLp hΩ hp (W1p.posPart hp u))
      (euclidFrontierTraceLp hΩ hp (W1p.posPart hp (-u))), euclidFrontierTraceLp_posPart_ae hΩ hp u,
    euclidFrontierTraceLp_posPart_ae hΩ hp (-u), hneg_ae] with y hadd hp1 hp2 hneg
  rw [hadd, Pi.add_apply, hp1, hp2, hneg, Pi.neg_apply]
  set a := euclidFrontierTraceLp hΩ hp u y
  rcases le_or_gt 0 a with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le), zero_add, abs_of_neg h]

private lemma sub_max_sub_zero_eq_min (a b : ℝ) : b - max (b - a) 0 = min a b := by
  rcases le_total a b with h | h <;> simp [h]

private lemma clm_inf_ae_aux {σ : Measure (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (T : W1p volume Ω p →L[ℝ] Lp ℝ p σ)
    (hpos : ∀ w, T (W1p.posPart hp w) =ᵐ[σ] fun y ↦ max (T w y) 0) (u v : W1p volume Ω p) :
    T (W1p.inf hp u v) =ᵐ[σ] fun y ↦ min (T u y) (T v y) := by
  have h1 : T (W1p.inf hp u v) =ᵐ[σ] ⇑(T v) - ⇑(T (W1p.posPart hp (v - u))) := by
    rw [W1p.inf_def, map_sub]; exact Lp.coeFn_sub _ _
  have h2 : T (v - u) =ᵐ[σ] ⇑(T v) - ⇑(T u) := by rw [map_sub]; exact Lp.coeFn_sub _ _
  filter_upwards [h1, hpos (v - u), h2] with y hy1 hpvu hy2
  have hpvu' : T (W1p.posPart hp (v - u)) y = max (T v y - T u y) 0 := by
    change T (W1p.posPart hp (v - u)) y = max (T (v - u) y) 0 at hpvu
    have hy2' : T (v - u) y = T v y - T u y := hy2
    rw [hpvu, hy2']
  have hy1' : T (W1p.inf hp u v) y = T v y - T (W1p.posPart hp (v - u)) y := hy1
  change T (W1p.inf hp u v) y = min (T u y) (T v y)
  rw [hy1', hpvu', sub_max_sub_zero_eq_min]

/-- Lattice-infimum compatibility of `euclidFrontierTraceLp`:
`euclidFrontierTraceLp (u ⊓ v) =ᵐ[σ_Ω] min (euclidFrontierTraceLp u) (euclidFrontierTraceLp v)`. -/
theorem euclidFrontierTraceLp_inf_ae
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (u v : W1p volume Ω p) :
    euclidFrontierTraceLp hΩ hp (W1p.inf hp u v) =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun y ↦ min (euclidFrontierTraceLp hΩ hp u y) (euclidFrontierTraceLp hΩ hp v y) :=
  clm_inf_ae_aux hp (euclidFrontierTraceLp hΩ hp) (euclidFrontierTraceLp_posPart_ae hΩ hp) u v

/-- Almost-everywhere value of the clamped Sobolev function
`w = W1p.inf hp (W1p.posPartAbove hp ht₁ u) (constW1pLp hb hp (t₂ - t₁))`. -/
theorem value_inf_posPartAbove_constW1pLp_ae
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (t₂ : ℝ)
    (u : W1p volume Ω p) :
    W1p.value (W1p.inf hp (W1p.posPartAbove hp ht₁ u) (constW1pLp hb hp (t₂ - t₁))) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ min (max (W1p.value u x - t₁) 0) (t₂ - t₁) := by
  filter_upwards [W1p.value_inf_ae hp (W1p.posPartAbove hp ht₁ u) (constW1pLp hb hp (t₂ - t₁)),
    W1p.value_posPartAbove_ae hp ht₁ u, value_constW1pLp_ae hb hp (t₂ - t₁)] with x hinf hpos hc
  rw [hinf, hpos, hc]

/-- Almost-everywhere frontier trace of the clamped Sobolev function `w = W1p.inf hp
(W1p.posPartAbove hp ht₁ u) (constW1pLp (isBounded_of_isBoundedLipschitzDomain hΩ) hp (t₂ - t₁))`.
-/
theorem euclidFrontierTraceLp_inf_posPartAbove_constW1pLp_ae
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (t₂ : ℝ)
    (u : W1p volume Ω p) :
    euclidFrontierTraceLp hΩ hp
        (W1p.inf hp (W1p.posPartAbove hp ht₁ u)
          (constW1pLp (isBounded_of_isBoundedLipschitzDomain hΩ) hp (t₂ - t₁))) =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun y ↦ min (max (euclidFrontierTraceLp hΩ hp u y - t₁) 0) (t₂ - t₁) := by
  filter_upwards [euclidFrontierTraceLp_inf_ae hΩ hp (W1p.posPartAbove hp ht₁ u)
      (constW1pLp (isBounded_of_isBoundedLipschitzDomain hΩ) hp (t₂ - t₁)),
    euclidFrontierTraceLp_posPartAbove_ae hΩ hp ht₁ u,
    euclidFrontierTraceLp_constW1pLp_ae hΩ hp (t₂ - t₁)] with y hinf hpos hc
  rw [hinf, hpos, hc]

/-- For `0 ≤ t₁ ≤ t₂`, the `L¹(Ω)` norm of the weak gradient of the clamped Sobolev function
`w = W1p.inf hp (W1p.posPartAbove hp ht₁ u) (constW1pLp hb hp (t₂ - t₁))` equals the integral of
`‖∇u‖` over the level shell `{x ∈ Ω | t₁ < u(x) ≤ t₂}`. -/
theorem setIntegral_norm_gradient_inf_posPartAbove_constW1pLp
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (u : W1p volume Ω p) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖W1p.gradient
          (W1p.inf hp (W1p.posPartAbove hp ht₁ u) (constW1pLp hb hp (t₂ - t₁))) x‖ =
      ∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) |
          t₁ < W1p.value u x ∧ W1p.value u x ≤ t₂}, ‖W1p.gradient u x‖ := by
  let v := W1p.posPartAbove hp ht₁ u
  let c := constW1pLp hb hp (t₂ - t₁)
  let w := W1p.inf hp v c
  let T : Set (EuclideanSpace ℝ (Fin d)) := {x | t₁ < W1p.value u x ∧ W1p.value u x ≤ t₂}
  have hmu : Measurable (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (Lp.stronglyMeasurable (W1p.value u)).measurable
  have hTm : MeasurableSet T :=
    (measurableSet_lt measurable_const hmu).inter (measurableSet_le hmu measurable_const)
  have hshell_eq : {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) |
      t₁ < W1p.value u x ∧ W1p.value u x ≤ t₂} =
      (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ T := rfl
  rw [hshell_eq, inter_comm, ← Measure.restrict_restrict hTm, ← integral_indicator hTm]
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_inf_ae hp v c, W1p.value_posPartAbove_ae hp ht₁ u,
    W1p.gradient_posPartAbove_ae hp ht₁ u, value_constW1pLp_ae hb hp (t₂ - t₁),
    gradient_constW1pLp_ae hb hp (t₂ - t₁), W1p.gradient_ae_eq_zero_on_level_set hp u t₂]
    with x hginf hvpos hgpos hvc hgc hlev₂
  have hg2 : {y | W1p.value c y ≤ W1p.value v y}.indicator (⇑(W1p.gradient c)) x = 0 := by
    by_cases hle : W1p.value c x ≤ W1p.value v x
    · rw [indicator_of_mem hle]; dsimp only [c]; rw [hgc, Pi.zero_apply]
    · exact indicator_of_notMem hle _
  rw [hginf, hg2, add_zero]
  rcases le_or_gt (W1p.value u x) t₁ with hut₁ | ht₁u
  · rw [indicator_of_notMem fun (h : x ∈ T) ↦ hut₁.not_gt h.1]
    by_cases hlt : W1p.value v x < W1p.value c x
    · rw [indicator_of_mem hlt, hgpos, indicator_of_notMem hut₁.not_gt, norm_zero]
    · rw [indicator_of_notMem hlt, norm_zero]
  · rcases lt_trichotomy (W1p.value u x) t₂ with hut₂ | hu_eq_t₂ | ht₂u
    · have hvc_lt : W1p.value v x < W1p.value c x := by
        rw [hvpos, hvc, max_eq_left (sub_nonneg.2 ht₁u.le)]; linarith
      rw [indicator_of_mem hvc_lt, hgpos, indicator_of_mem ht₁u,
        indicator_of_mem (show x ∈ T from ⟨ht₁u, hut₂.le⟩)]
    · have hvc_not : ¬ W1p.value v x < W1p.value c x := by
        rw [hvpos, hvc, hu_eq_t₂, max_eq_left (sub_nonneg.2 ht₁₂)]; exact lt_irrefl _
      rw [indicator_of_notMem hvc_not, norm_zero,
        indicator_of_mem (show x ∈ T from ⟨ht₁u, hu_eq_t₂.le⟩), hlev₂ hu_eq_t₂, norm_zero]
    · have hvc_not : ¬ W1p.value v x < W1p.value c x := by
        rw [hvpos, hvc, max_eq_left (sub_nonneg.2 ht₁u.le)]; linarith
      rw [indicator_of_notMem hvc_not, norm_zero,
        indicator_of_notMem fun (h : x ∈ T) ↦ ht₂u.not_ge h.2]

end FrontierTraceLp

/-! ### 2. Perimeter Domination and Frontier Surface-Area Isoperimetry -/

/-- **De Giorgi perimeter domination on bounded Lipschitz domains.** -/
theorem IsBoundedLipschitzDomain.perimeter_le_euclideanSurfaceMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    TauCeti.perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω ≤
      TauCeti.PDE.euclideanSurfaceMeasure Ω univ := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have hσ_lt : σ univ < ⊤ := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_univ, ← inter_self (frontier Ω),
      ← TauCeti.PDE.euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet]
    exact TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
  have : IsFiniteMeasure σ := ⟨hσ_lt⟩
  rw [TauCeti.perimeter_eq_iSup hΩ.isOpen.measurableSet.nullMeasurableSet,
    ← ENNReal.ofReal_toReal hσ_lt.ne]
  refine iSup₂_le fun φ hφ ↦ ENNReal.ofReal_le_ofReal ?_
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ divergenceCLM_apply φ x]
  have hint : Integrable (fun y ↦ ‖φ y‖) σ :=
    Integrable.of_bound φ.continuous.norm.aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ by simpa using hφ y)
  refine (hΩ.integral_trace_fderiv_le_euclideanSurfaceMeasure
    (φ.contDiff.of_le (by simp))).trans ?_
  calc ∫ y, ‖φ y‖ ∂σ ≤ ∫ _, (1 : ℝ) ∂σ := integral_mono hint (integrable_const 1) hφ
    _ = (σ univ).toReal := by rw [integral_const, smul_eq_mul, mul_one, Measure.real_def]

section SymmetrizedBallSurface
variable {d : ℕ}

/-- Exact Euclidean `(d - 1)`-dimensional frontier surface measure of the Schwarz-symmetrized ball
`symmetrizedBall volume S` of a bounded set `S ⊆ ℝ^d` (`0 < d`, `0 < volume S`):
`σ_{S*}(ℝ^d) = d * ω_d ^ (1 / d) * |S| ^ (1 - 1 / d)`. -/
theorem euclideanSurfaceMeasure_symmetrizedBall_eq_ofReal (hd : 0 < d)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_bdd : IsBounded S) (hS_pos : 0 < volume S) :
    euclideanSurfaceMeasure (symmetrizedBall volume S) univ =
      ENNReal.ofReal ((d : ℝ) *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ ((d : ℝ)⁻¹) *
        (volume.real S) ^ (1 - (d : ℝ)⁻¹)) := by
  have hrank : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (hrank ▸ hd)
  have hS_fin : volume S ≠ ⊤ := hS_bdd.measure_lt_top.ne
  let R := symmetrizedRadius volume S
  have hR_pos : 0 < R := symmetrizedRadius_pos volume hS_pos hS_fin
  rw [symmetrizedBall_eq_ball_symmetrizedRadius volume hS_fin, euclideanSurfaceMeasure_univ,
    frontier_ball 0 hR_pos.ne', show d - 1 = finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 by rw [hrank],
    euclideanHausdorffMeasure_sphere 0 hR_pos, hrank,
    ← ofReal_measureReal (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)).ne,
    ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_pow hR_pos.le,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg d),
    ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg d) measureReal_nonneg)]
  congr 1
  set ωd := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  set V := volume.real S
  have hω_pos : 0 < ωd := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne'
    measure_ball_lt_top.ne
  have hV_pos : 0 < V := ENNReal.toReal_pos hS_pos.ne' hS_fin
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have hR_eq : R = (V / ωd) ^ ((d : ℝ)⁻¹) := by
    rw [show R = symmetrizedRadius volume S from rfl, symmetrizedRadius_def, hrank,
      ite_eq_right_iff.2 fun h0 ↦ absurd h0 hd.ne']
  have hexp : (d : ℝ)⁻¹ * ((d - 1 : ℕ) : ℝ) = 1 - (d : ℝ)⁻¹ := by
    rw [Nat.cast_pred hd, mul_sub, mul_one, inv_mul_cancel₀ hd_ne]
  have hω_split : ωd = ωd ^ ((d : ℝ)⁻¹) * ωd ^ (1 - (d : ℝ)⁻¹) := by
    conv_lhs => rw [← Real.rpow_one ωd, show (1 : ℝ) = (d : ℝ)⁻¹ + (1 - (d : ℝ)⁻¹) by ring,
      Real.rpow_add hω_pos]
  rw [hR_eq, ← Real.rpow_mul_natCast (div_nonneg hV_pos.le hω_pos.le), hexp,
    Real.div_rpow hV_pos.le hω_pos.le]
  have hω_rpow_ne : ωd ^ (1 - (d : ℝ)⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hω_pos _).ne'
  calc (d : ℝ) * ωd * (V ^ (1 - (d : ℝ)⁻¹) / ωd ^ (1 - (d : ℝ)⁻¹))
      = (d : ℝ) * (ωd / ωd ^ (1 - (d : ℝ)⁻¹)) * V ^ (1 - (d : ℝ)⁻¹) := by ring
    _ = (d : ℝ) * ωd ^ ((d : ℝ)⁻¹) * V ^ (1 - (d : ℝ)⁻¹) := by
        congr 2; rw [div_eq_iff hω_rpow_ne]; exact hω_split

/-- For every bounded set `S ⊆ ℝ^d` (`0 < d`), the Euclidean frontier surface measure of
`symmetrizedBall volume S` equals its De Giorgi perimeter. -/
theorem euclideanSurfaceMeasure_symmetrizedBall_eq_perimeter (hd : 0 < d)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_bdd : IsBounded S) :
    euclideanSurfaceMeasure (symmetrizedBall volume S) univ =
      perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (symmetrizedBall volume S) := by
  have hrank : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (hrank ▸ hd)
  have hS_fin : volume S ≠ ⊤ := hS_bdd.measure_lt_top.ne
  rcases eq_or_ne (volume S) 0 with h0 | hne
  · have hempty : symmetrizedBall volume S = ∅ := by ext x; simp [h0]
    rw [hempty, perimeter_empty, euclideanSurfaceMeasure_univ, frontier_empty, measure_empty]
  · let R := symmetrizedRadius volume S
    have hR_pos : 0 < R := symmetrizedRadius_pos volume (pos_iff_ne_zero.2 hne) hS_fin
    rw [symmetrizedBall_eq_ball_symmetrizedRadius volume hS_fin, euclideanSurfaceMeasure_univ,
      frontier_ball 0 hR_pos.ne',
      show d - 1 = finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 by rw [hrank],
      euclideanHausdorffMeasure_sphere 0 hR_pos, perimeter_ball hR_pos,
      ENNReal.ofReal_pow hR_pos.le]
    ring

/-- For bounded `S ⊆ ℝ^d` with `0 < d` and `0 < volume S`, the symmetrized ball has strictly
positive frontier surface measure. -/
theorem euclideanSurfaceMeasure_symmetrizedBall_pos (hd : 0 < d)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_bdd : IsBounded S) (hS_pos : 0 < volume S) :
    0 < euclideanSurfaceMeasure (symmetrizedBall volume S) univ := by
  rw [euclideanSurfaceMeasure_symmetrizedBall_eq_ofReal hd hS_bdd hS_pos, ENNReal.ofReal_pos]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hω_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hV_pos : 0 < volume.real S := ENNReal.toReal_pos hS_pos.ne' hS_bdd.measure_lt_top.ne
  positivity

/-- For bounded `S ⊆ ℝ^d` (`0 < d`), the symmetrized ball has finite frontier surface measure. -/
theorem euclideanSurfaceMeasure_symmetrizedBall_lt_top (hd : 0 < d)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_bdd : IsBounded S) :
    euclideanSurfaceMeasure (symmetrizedBall volume S) univ < ⊤ := by
  rcases eq_or_ne (volume S) 0 with h0 | hne
  · have hempty : symmetrizedBall volume S = ∅ := by ext x; simp [h0]
    rw [hempty, euclideanSurfaceMeasure_univ, frontier_empty, measure_empty]
    exact ENNReal.zero_lt_top
  · rw [euclideanSurfaceMeasure_symmetrizedBall_eq_ofReal hd hS_bdd (pos_iff_ne_zero.2 hne)]
    exact ENNReal.ofReal_lt_top

end SymmetrizedBallSurface

/-- **Frontier surface-area isoperimetry on bounded Lipschitz domains (`ℝ≥0∞` form).** -/
theorem IsBoundedLipschitzDomain.euclideanSurfaceMeasure_symmetrizedBall_le {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    TauCeti.PDE.euclideanSurfaceMeasure (symmetrizedBall volume Ω) univ ≤
      TauCeti.PDE.euclideanSurfaceMeasure Ω univ := by
  rcases eq_or_ne (volume Ω) 0 with h0 | hne
  · have hempty : symmetrizedBall volume Ω = ∅ := by ext x; simp [h0]
    rw [hempty, TauCeti.PDE.euclideanSurfaceMeasure_univ, frontier_empty, measure_empty]
    exact zero_le
  · rw [euclideanSurfaceMeasure_symmetrizedBall_eq_ofReal hΩ.dim_pos
      (isBounded_of_isBoundedLipschitzDomain hΩ) (pos_iff_ne_zero.2 hne)]
    have hiso :=
      hΩ.isOpen.measurableSet.nullMeasurableSet.ofReal_mul_volume_real_rpow_mul_le_perimeter
        (isBounded_of_isBoundedLipschitzDomain hΩ).measure_lt_top.ne hne
    rw [finrank_euclideanSpace_fin] at hiso
    exact hiso.trans hΩ.perimeter_le_euclideanSurfaceMeasure

/-- **Frontier surface-area isoperimetry on bounded Lipschitz domains (`|∂Ω*| ≤ |∂Ω|`).** -/
theorem IsBoundedLipschitzDomain.euclideanSurfaceMeasure_real_symmetrizedBall_le {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    (TauCeti.PDE.euclideanSurfaceMeasure (symmetrizedBall volume Ω)).real univ ≤
      (TauCeti.PDE.euclideanSurfaceMeasure Ω).real univ := by
  have hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω univ < ⊤ := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_univ, ← inter_self (frontier Ω),
      ← TauCeti.PDE.euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet]
    exact TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
  exact ENNReal.toReal_mono hfin.ne hΩ.euclideanSurfaceMeasure_symmetrizedBall_le

/-! ### 3. Zero-Extension `BV` Bound and Non-Homogeneous Fleming–Rishel Coarea Shell Inequality -/
section ZeroExtensionAndCoarea

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma continuous_integral_l1_of_lipschitz {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {F : α → E → ℝ} {K : ℝ≥0}
    (hF_int : ∀ g : Lp E 1 μ, Integrable (fun x ↦ F x (g x)) μ)
    (hF_lip : ∀ x a b, |F x a - F x b| ≤ (K : ℝ) * ‖a - b‖) :
    Continuous (fun g : Lp E 1 μ ↦ ∫ x, F x (g x) ∂μ) := by
  refine (LipschitzWith.of_dist_le_mul (K := K) fun g₁ g₂ ↦ ?_).continuous
  rw [Real.dist_eq, ← integral_sub (hF_int g₁) (hF_int g₂), ← Real.norm_eq_abs, dist_eq_norm,
    L1.norm_eq_integral_norm]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae ((hF_int g₁).sub (hF_int g₂)).norm
    ((L1.integrable_coeFn (g₁ - g₂)).norm.const_mul (K : ℝ)) ?_
  filter_upwards [Lp.coeFn_sub g₁ g₂] with x hx
  rw [Real.norm_eq_abs, hx, Pi.sub_apply]
  exact hF_lip x (g₁ x) (g₂ x)

private lemma abs_integral_value_mul_divergenceCLM_add_inner_gradient_le
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (w : W1p volume Ω 1)
    (V : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), EuclideanSpace ℝ (Fin d))) :
    |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (W1p.value w x * divergenceCLM V x + ⟪W1p.gradient w x, V x⟫_ℝ)| ≤
      ∫ y, |euclidFrontierTraceLp hΩ ENNReal.one_ne_top w y| * ‖V y‖
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : IsFiniteMeasure μΩ :=
    ⟨by simpa [μΩ] using (isBounded_of_isBoundedLipschitzDomain hΩ).measure_lt_top⟩
  have : IsFiniteMeasure σ := isFiniteMeasure_euclideanSurfaceMeasure hΩ
  obtain ⟨M, hM⟩ := V.hasCompactSupport.exists_bound_of_continuous V.continuous
  obtain ⟨Md, hMd⟩ := (divergenceCLM V).hasCompactSupport.exists_bound_of_continuous
    (divergenceCLM V).continuous
  have h_int_val : ∀ g : Lp ℝ 1 μΩ, Integrable (fun x ↦ g x * divergenceCLM V x) μΩ := fun g ↦ by
    simpa only [mul_comm] using (L1.integrable_coeFn g).bdd_mul
      (divergenceCLM V).continuous.aestronglyMeasurable (Eventually.of_forall hMd)
  have h_int_grad : ∀ g : Lp (EuclideanSpace ℝ (Fin d)) 1 μΩ,
      Integrable (fun x ↦ ⟪g x, V x⟫_ℝ) μΩ := fun g ↦
    ((L1.integrable_coeFn g).norm.const_mul (max M 0)).mono'
      ((Lp.aestronglyMeasurable g).inner V.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left _ _)) (norm_nonneg _)))
  have hc_val : Continuous (fun g : Lp ℝ 1 μΩ ↦ ∫ x, g x * divergenceCLM V x ∂μΩ) :=
    continuous_integral_l1_of_lipschitz (F := fun x r ↦ r * divergenceCLM V x)
      (K := Real.toNNReal (max Md 0)) h_int_val fun x a b ↦ by
      have hMd' : |divergenceCLM V x| ≤ max Md 0 := by
        have h1 : ‖divergenceCLM V x‖ ≤ Md := hMd x
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (le_max_left _ _)
      rw [← sub_mul, abs_mul, Real.coe_toNNReal _ (le_max_right _ _), mul_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hMd' (abs_nonneg _)
  have hc_grad : Continuous (fun g : Lp (EuclideanSpace ℝ (Fin d)) 1 μΩ ↦
      ∫ x, ⟪g x, V x⟫_ℝ ∂μΩ) :=
    continuous_integral_l1_of_lipschitz (F := fun x v ↦ ⟪v, V x⟫_ℝ)
      (K := Real.toNNReal (max M 0)) h_int_grad fun x a b ↦ by
      rw [← inner_sub_left, Real.coe_toNNReal _ (le_max_right _ _)]
      exact (abs_real_inner_le_norm _ _).trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left _ _)) (norm_nonneg _))
  have hcLHS : Continuous fun u : W1p volume Ω 1 ↦
      |∫ x in (Ω : Set _), (W1p.value u x * divergenceCLM V x + ⟪W1p.gradient u x, V x⟫_ℝ)| := by
    refine (((hc_val.comp (W1p.valueL (p := 1)).continuous).add
      (hc_grad.comp (W1p.gradientL (p := 1)).continuous)).abs).congr fun u ↦ ?_
    simp only [Function.comp_apply, Pi.add_apply, W1p.valueL_apply, W1p.gradientL_apply, μΩ]
    rw [integral_add (h_int_val (W1p.value u)) (h_int_grad (W1p.gradient u))]
  have h_int_tr : ∀ g : Lp ℝ 1 σ, Integrable (fun y ↦ |g y| * ‖V y‖) σ := fun g ↦
    ((L1.integrable_coeFn g).norm.const_mul (max M 0)).mono'
      ((Lp.aestronglyMeasurable g).norm.mul V.continuous.norm.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_norm, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM y).trans (le_max_left _ _)) (abs_nonneg _))
  have hc_bdry : Continuous (fun g : Lp ℝ 1 σ ↦ ∫ y, |g y| * ‖V y‖ ∂σ) :=
    continuous_integral_l1_of_lipschitz (F := fun y r ↦ |r| * ‖V y‖)
      (K := Real.toNNReal (max M 0)) h_int_tr fun y a b ↦ by
      rw [← sub_mul, abs_mul, abs_norm, Real.coe_toNNReal _ (le_max_right _ _), mul_comm,
        Real.norm_eq_abs]
      exact mul_le_mul ((hM y).trans (le_max_left _ _)) (abs_abs_sub_abs_le a b)
        (abs_nonneg _) (le_max_right _ _)
  have hcRHS : Continuous fun u : W1p volume Ω 1 ↦
      ∫ y, |euclidFrontierTraceLp hΩ ENNReal.one_ne_top u y| * ‖V y‖ ∂σ :=
    hc_bdry.comp (euclidFrontierTraceLp hΩ ENNReal.one_ne_top).continuous
  refine (denseRange_restrictL_ofTestFunctionₗ_top_of_isBoundedLipschitzDomain hΩ
    ENNReal.one_ne_top).induction_on w (isClosed_le hcLHS hcRHS) fun f ↦ ?_
  let uf := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 1 f)
  have hval : W1p.value uf =ᵐ[μΩ] f := W1p.value_restrictL_ofTestFunctionₗ_ae le_top f
  have hgrad : W1p.gradient uf =ᵐ[μΩ] ∇ (f : EuclideanSpace ℝ (Fin d) → ℝ) := by
    refine (W1p.gradient_restrictL_ae le_top _).trans
      (ae_restrict_of_ae_restrict_of_subset (subset_univ _) ?_)
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 1 f
  have htr : euclidFrontierTraceLp hΩ ENNReal.one_ne_top uf =ᵐ[σ] f :=
    euclidFrontierTraceLp_ae_eq_of_continuousOn hΩ ENNReal.one_ne_top f.continuous.continuousOn hval
  have hL_eq : ∫ x in (Ω : Set _),
        (W1p.value uf x * divergenceCLM V x + ⟪W1p.gradient uf x, V x⟫_ℝ) =
      ∫ x in (Ω : Set _), LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (fun y ↦ f y • V y) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    refine integral_congr_ae ?_
    filter_upwards [hval, hgrad] with x hv hg
    rw [hv, hg, trace_fderiv_smul (f.contDiff.differentiable (by simp) x)
      (V.contDiff.differentiable (by simp) x), ← divergenceCLM_apply, ← inner_gradient_left]
  have hR_eq : ∫ y, |euclidFrontierTraceLp hΩ ENNReal.one_ne_top uf y| * ‖V y‖ ∂σ =
      ∫ y in frontier (Ω : Set _), ‖f y • V y‖ ∂μHE[d - 1] := by
    calc ∫ y, |euclidFrontierTraceLp hΩ ENNReal.one_ne_top uf y| * ‖V y‖ ∂σ
        = ∫ y, ‖f y • V y‖ ∂σ :=
          integral_congr_ae (htr.mono fun y hy ↦ by
            change |euclidFrontierTraceLp hΩ ENNReal.one_ne_top uf y| * ‖V y‖ = ‖f y • V y‖
            rw [hy, norm_smul, Real.norm_eq_abs])
      _ = ∫ y in frontier (Ω : Set _), ‖f y • V y‖ ∂μHE[d - 1] := by
          rw [show σ = _ from euclideanSurfaceMeasure_def _]
  rw [hL_eq, hR_eq]
  exact hΩ.abs_integral_trace_fderiv_le_frontier
    ((f.contDiff.of_le (by simp)).smul (V.contDiff.of_le (by simp)))

/-- **Zero-extension total variation bound on bounded Lipschitz domains.** For every bounded
Lipschitz domain `Ω ⊆ ℝ^d` and `w ∈ W^{1,1}(Ω)`, extending `W1p.value w` by zero outside `Ω` gives
`totalVariationOn volume ⊤ (Ω.indicator (W1p.value w)) ≤ ENNReal.ofReal (∫_Ω ‖∇w‖ + ∫ |Tr w| dσ_Ω)`.
-/
theorem totalVariationOn_indicator_value_le
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (w : W1p volume Ω 1) :
    totalVariationOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        ((Ω : Set (EuclideanSpace ℝ (Fin d))).indicator (W1p.value w)) ≤
      ENNReal.ofReal ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖W1p.gradient w x‖) +
        ∫ y, |euclidFrontierTraceLp hΩ ENNReal.one_ne_top w y|
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : IsFiniteMeasure μΩ :=
    ⟨by simpa [μΩ] using (isBounded_of_isBoundedLipschitzDomain hΩ).measure_lt_top⟩
  have : IsFiniteMeasure σ := isFiniteMeasure_euclideanSurfaceMeasure hΩ
  have hgrad_int : Integrable (fun x ↦ ‖W1p.gradient w x‖) μΩ :=
    (L1.integrable_coeFn (W1p.gradient w)).norm
  have htr_int : Integrable (fun y ↦ |euclidFrontierTraceLp hΩ ENNReal.one_ne_top w y|) σ :=
    (L1.integrable_coeFn (euclidFrontierTraceLp hΩ ENNReal.one_ne_top w)).norm
  refine totalVariationOn_le_iff.2 fun V hV ↦ ENNReal.ofReal_le_ofReal ?_
  have hGG := abs_integral_value_mul_divergenceCLM_add_inner_gradient_le hΩ w V
  obtain ⟨Md, hMd⟩ := (divergenceCLM V).hasCompactSupport.exists_bound_of_continuous
    (divergenceCLM V).continuous
  have hbulk1 : Integrable (fun x ↦ W1p.value w x * divergenceCLM V x) μΩ := by
    simpa only [mul_comm] using (L1.integrable_coeFn (W1p.value w)).bdd_mul
      (divergenceCLM V).continuous.aestronglyMeasurable (Eventually.of_forall hMd)
  have hbulk2 : Integrable (fun x ↦ ⟪W1p.gradient w x, V x⟫_ℝ) μΩ :=
    hgrad_int.mono' ((Lp.aestronglyMeasurable _).inner V.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hV x)))
  have hpair : ∫ x, divergenceCLM V x * (Ω : Set _).indicator (W1p.value w) x =
      ∫ x, W1p.value w x * divergenceCLM V x ∂μΩ := by
    rw [← integral_indicator Ω.isOpen.measurableSet]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ (Ω : Set _) <;> simp [hx, mul_comm])
  have hnorm_inner : |∫ x, ⟪W1p.gradient w x, V x⟫_ℝ ∂μΩ| ≤ ∫ x, ‖W1p.gradient w x‖ ∂μΩ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono hbulk2.norm hgrad_int fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hV x))
  have hnorm_tr : ∫ y, |euclidFrontierTraceLp hΩ ENNReal.one_ne_top w y| * ‖V y‖ ∂σ ≤
      ∫ y, |euclidFrontierTraceLp hΩ ENNReal.one_ne_top w y| ∂σ :=
    integral_mono (htr_int.mono'
      (htr_int.aestronglyMeasurable.mul V.continuous.norm.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_norm]
        exact mul_le_of_le_one_right (abs_nonneg _) (hV y)))
      htr_int fun y ↦ mul_le_of_le_one_right (abs_nonneg _) (hV y)
  rw [hpair]
  set A := ∫ x, W1p.value w x * divergenceCLM V x ∂μΩ
  set B := ∫ x, ⟪W1p.gradient w x, V x⟫_ℝ ∂μΩ
  have hAB : |A + B| ≤ ∫ y, |euclidFrontierTraceLp hΩ ENNReal.one_ne_top w y| * ‖V y‖ ∂σ := by
    simpa only [A, B, μΩ, σ, integral_add hbulk1 hbulk2] using hGG
  have htri : A ≤ |A + B| + |B| := by
    calc A ≤ |A| := le_abs_self A
      _ = |(A + B) - B| := by rw [add_sub_cancel_right]
      _ ≤ |A + B| + |B| := abs_sub (A + B) B
  linarith [hAB, hnorm_inner, hnorm_tr]

/-- **Zero-extension `BV` membership on bounded Lipschitz domains.** Extending `w ∈ W^{1,1}(Ω)` by
zero outside `Ω` yields a function in `MemBV volume ⊤`. -/
theorem memBV_indicator_value
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (w : W1p volume Ω 1) :
    MemBV volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
      ((Ω : Set (EuclideanSpace ℝ (Fin d))).indicator (W1p.value w)) := by
  have hint : IntegrableOn ((Ω : Set (EuclideanSpace ℝ (Fin d))).indicator (W1p.value w))
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _) volume := by
    rw [Opens.coe_top, integrableOn_univ]
    exact (integrable_indicator_iff Ω.isOpen.measurableSet).2 (L1.integrable_coeFn (W1p.value w))
  exact memBV_iff.2
    ⟨hint, (totalVariationOn_indicator_value_le hΩ w).trans_lt ENNReal.ofReal_lt_top⟩

private lemma integral_min_max_sub_eq_setIntegral_measureReal {α : Type*} [MeasurableSpace α]
    (σ : Measure α) [IsFiniteMeasure σ] {f : α → ℝ} (hf : Measurable f)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) :
    ∫ y, min (max (f y - t₁) 0) (t₂ - t₁) ∂σ =
      ∫ t in Ioo t₁ t₂, σ.real {y | t < f y} := by
  let g : α → ℝ := fun y ↦ min (max (f y - t₁) 0) (t₂ - t₁)
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ le_min (le_max_right _ _) (sub_nonneg.2 ht₁₂)
  have hg_meas : Measurable g :=
    ((hf.sub measurable_const).max measurable_const).min measurable_const
  let E : Set (α × ℝ) := {p | p.2 < f p.1}
  have hEm : MeasurableSet E := measurableSet_lt measurable_snd (hf.comp measurable_fst)
  have hpt : ∀ y, ENNReal.ofReal (g y) =
      ∫⁻ t in Ioo t₁ t₂, E.indicator (1 : α × ℝ → ℝ≥0∞) (y, t) := fun y ↦ by
    have hind : (fun t ↦ E.indicator (1 : α × ℝ → ℝ≥0∞) (y, t)) = (Iio (f y)).indicator 1 := by
      ext t; by_cases ht : t < f y <;> simp [E, ht]
    rw [hind, lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
    have hset : Iio (f y) ∩ Ioo t₁ t₂ = Ioo t₁ (min (f y) t₂) := by
      ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioo, lt_min_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
    rw [hset, Real.volume_Ioo]
    dsimp only [g]
    rcases le_or_gt (f y) t₁ with hft₁ | ht₁f
    · rw [max_eq_right (sub_nonpos.2 hft₁), min_eq_left (sub_nonneg.2 ht₁₂),
        min_eq_left (hft₁.trans ht₁₂), ENNReal.ofReal_zero,
        ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 hft₁)]
    · congr 1
      rcases le_or_gt (f y) t₂ with hft₂ | ht₂f
      · rw [max_eq_left (sub_nonneg.2 ht₁f.le), min_eq_left (sub_le_sub_right hft₂ t₁),
          min_eq_left hft₂]
      · rw [max_eq_left (sub_nonneg.2 ht₁f.le), min_eq_right (sub_le_sub_right ht₂f.le t₁),
          min_eq_right ht₂f.le]
  have hlin : ∫⁻ y, ENNReal.ofReal (g y) ∂σ = ∫⁻ t in Ioo t₁ t₂, σ {y | t < f y} := by
    simp_rw [hpt]
    rw [lintegral_lintegral_swap (f := fun y t ↦ E.indicator (1 : α × ℝ → ℝ≥0∞) (y, t))
      (measurable_const.indicator hEm).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    have hsec : (fun y ↦ E.indicator (1 : α × ℝ → ℝ≥0∞) (y, t)) = {y | t < f y}.indicator 1 := by
      ext y; by_cases hy : t < f y <;> simp [E, hy]
    rw [hsec, lintegral_indicator_one (measurableSet_lt measurable_const hf)]
  have htail_m : Measurable (fun t : ℝ ↦ σ {y | t < f y}) :=
    Antitone.measurable fun _ _ h ↦ measure_mono fun _ hy ↦ h.trans_lt hy
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn) hg_meas.aestronglyMeasurable,
    hlin, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      htail_m.ennreal_toReal.aestronglyMeasurable]
  congr 1
  exact (setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦
    ENNReal.ofReal_toReal (measure_ne_top σ _)).symm

private lemma aemeasurable_and_setLIntegral_perimeter_le
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : W1p volume Ω p)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    AEMeasurable (fun t : ℝ ↦ perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) | t < W1p.value u x})
      (volume.restrict (Ioo t₁ t₂)) ∧
    (∫⁻ t in Ioo t₁ t₂, perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) | t < W1p.value u x}) ≤
      ENNReal.ofReal ((∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) |
          t₁ < W1p.value u x ∧ W1p.value u x ≤ t₂}, ‖W1p.gradient u x‖) +
        ∫ t in Ioo t₁ t₂,
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real
            {y | t < euclidFrontierTraceLp hΩ hp u y}) := by
  let U₀ : EuclideanSpace ℝ (Fin d) → ℝ :=
    (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator (W1p.value u)
  have hU₀_aem : AEMeasurable U₀
      (volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact ((Lp.stronglyMeasurable (W1p.value u)).measurable.indicator
      Ω.isOpen.measurableSet).aemeasurable
  have hae_m : AEMeasurable (fun t : ℝ ↦ perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) | t < W1p.value u x})
      (volume.restrict (Ioo t₁ t₂)) :=
    (measurable_perimeter_setOf_lt hU₀_aem).aemeasurable.restrict.congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ congrArg (perimeter volume ⊤) <| by
        ext x; by_cases hx : x ∈ Ω <;> simp [U₀, hx, (ht₁.trans_lt ht.1).not_gt])
  let wp := W1p.inf hp (W1p.posPartAbove hp ht₁ u)
    (constW1pLp (isBounded_of_isBoundedLipschitzDomain hΩ) hp (t₂ - t₁))
  let w₁ := w1pToOneL (isBounded_of_isBoundedLipschitzDomain hΩ) hp wp
  let W : EuclideanSpace ℝ (Fin d) → ℝ := (Ω : Set _).indicator (W1p.value w₁)
  let W₀ : EuclideanSpace ℝ (Fin d) → ℝ :=
    (Ω : Set _).indicator (fun x ↦ min (max (W1p.value u x - t₁) 0) (t₂ - t₁))
  have hW_ae : W =ᵐ[volume] W₀ := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1
      ((value_w1pToOneL_ae (isBounded_of_isBoundedLipschitzDomain hΩ) hp wp).trans
        (value_inf_posPartAbove_constW1pLp_ae
          (isBounded_of_isBoundedLipschitzDomain hΩ) hp ht₁ t₂ u))] with x hx
    by_cases hxΩ : x ∈ Ω
    · simp only [W, W₀, SetLike.mem_coe, hxΩ, indicator_of_mem]; exact hx hxΩ
    · simp [W, W₀, hxΩ]
  have hW₀_loc : LocallyIntegrableOn W₀ (⊤ : Opens (EuclideanSpace ℝ (Fin d))) volume :=
    (memBV_indicator_value hΩ w₁).integrableOn.locallyIntegrableOn.congr (ae_restrict_of_ae hW_ae)
  let P : ℝ → ℝ≥0∞ := fun t ↦ perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
    {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) | t < W1p.value u x}
  have hcoarea : (∫⁻ t in Ioo t₁ t₂, P t) ≤ totalVariationOn volume ⊤ W := by
    rw [← lintegral_indicator measurableSet_Ioo,
      ← lintegral_add_left_eq_self ((Ioo t₁ t₂).indicator P) t₁,
      totalVariationOn_congr_ae (ae_restrict_of_ae hW_ae),
      totalVariationOn_eq_lintegral_perimeter hW₀_loc]
    refine lintegral_mono fun s ↦ ?_
    by_cases hs : t₁ + s ∈ Ioo t₁ t₂
    · rw [indicator_of_mem hs]
      have hs0 : 0 < s := by linarith [hs.1]
      have hs_top : s < t₂ - t₁ := by linarith [hs.2]
      refine (congrArg (perimeter volume ⊤) ?_).le
      ext x
      by_cases hxΩ : x ∈ Ω
      · simp only [W₀, SetLike.mem_coe, hxΩ, indicator_of_mem, mem_ofPred_eq, true_and,
          lt_min_iff, hs_top, and_true, lt_max_iff, hs0.not_gt, or_false]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      · simp [W₀, hxΩ, hs0.not_gt]
    · simp [hs]
  have hgrad_eq : ∫ x in (Ω : Set _), ‖W1p.gradient w₁ x‖ =
      ∫ x in {x ∈ (Ω : Set _) | t₁ < W1p.value u x ∧ W1p.value u x ≤ t₂}, ‖W1p.gradient u x‖ :=
    (integral_congr_ae
      ((gradient_w1pToOneL_ae (isBounded_of_isBoundedLipschitzDomain hΩ) hp wp).mono
        fun _ hx ↦ by rw [hx])).trans
      (setIntegral_norm_gradient_inf_posPartAbove_constW1pLp
        (isBounded_of_isBoundedLipschitzDomain hΩ) hp ht₁ ht₁₂ u)
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : IsFiniteMeasure σ := isFiniteMeasure_euclideanSurfaceMeasure hΩ
  have htr_eq : ∫ y, |euclidFrontierTraceLp hΩ ENNReal.one_ne_top w₁ y| ∂σ =
      ∫ t in Ioo t₁ t₂, σ.real {y | t < euclidFrontierTraceLp hΩ hp u y} := by
    have hae : (fun y ↦ |euclidFrontierTraceLp hΩ ENNReal.one_ne_top w₁ y|) =ᵐ[σ]
        fun y ↦ min (max (euclidFrontierTraceLp hΩ hp u y - t₁) 0) (t₂ - t₁) := by
      filter_upwards [(euclidFrontierTraceLp_w1pToOneL_ae hΩ hp wp).symm,
        euclidFrontierTraceLp_inf_posPartAbove_constW1pLp_ae hΩ hp ht₁ t₂ u] with y hy1 hy2
      rw [hy1, hy2, abs_of_nonneg (le_min (le_max_right _ _) (sub_nonneg.2 ht₁₂))]
    rw [integral_congr_ae hae]
    exact integral_min_max_sub_eq_setIntegral_measureReal σ
      (Lp.stronglyMeasurable (euclidFrontierTraceLp hΩ hp u)).measurable ht₁₂
  exact ⟨hae_m, hcoarea.trans ((totalVariationOn_indicator_value_le hΩ w₁).trans_eq
    (by rw [hgrad_eq, htr_eq]))⟩

/-- **Non-homogeneous Fleming–Rishel coarea shell inequality.** On any bounded Lipschitz domain
`Ω ⊆ ℝ^d`, for `1 ≤ p < ∞`, `u ∈ W^{1,p}(Ω)`, and levels `0 ≤ t₁ ≤ t₂`,
`∫_{t₁}^{t₂} P({x ∈ Ω | t < u(x)}) dt ≤ ∫_{t₁ < u ≤ t₂} ‖∇u‖ + ∫_{t₁}^{t₂} σ_Ω.real {t < Tr u} dt`.
-/
theorem setIntegral_perimeter_setOf_lt_le_gradient_add_trace
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : W1p volume Ω p)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    (∫ t in Ioo t₁ t₂,
        (perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) | t < W1p.value u x}).toReal) ≤
      (∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) |
          t₁ < W1p.value u x ∧ W1p.value u x ≤ t₂}, ‖W1p.gradient u x‖) +
        ∫ t in Ioo t₁ t₂,
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real
            {y | t < euclidFrontierTraceLp hΩ hp u y} := by
  obtain ⟨hae_m, hlin_le⟩ := aemeasurable_and_setLIntegral_perimeter_le hΩ hp u ht₁ ht₁₂
  have hlin_ne : (∫⁻ t in Ioo t₁ t₂,
      perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        {x ∈ (Ω : Set _) | t < W1p.value u x}) ≠ ⊤ := (hlin_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hint_per := integrable_toReal_of_lintegral_ne_top hae_m hlin_ne
  have hRHS_nn : 0 ≤ (∫ x in {x ∈ (Ω : Set _) | t₁ < W1p.value u x ∧ W1p.value u x ≤ t₂},
        ‖W1p.gradient u x‖) +
      ∫ t in Ioo t₁ t₂,
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real
          {y | t < euclidFrontierTraceLp hΩ hp u y} :=
    add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
      (integral_nonneg fun _ ↦ measureReal_nonneg)
  refine (ENNReal.ofReal_le_ofReal_iff hRHS_nn).1 ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint_per
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
  exact (lintegral_congr_ae ((ae_lt_top' hae_m hlin_ne).mono fun _ ht ↦
    ENNReal.ofReal_toReal ht.ne)).trans_le hlin_le

/-- **Modulus non-homogeneous Fleming–Rishel coarea shell inequality.** For `u ∈ W^{1,p}(Ω)`
(`1 ≤ p < ∞`) on a bounded Lipschitz domain `Ω ⊆ ℝ^d` and `0 ≤ t₁ ≤ t₂`,
`∫_{t₁}^{t₂} P({x ∈ Ω | t < |u(x)|}) ≤ ∫_{t₁ < |u| ≤ t₂} ‖∇u‖ + ∫_{t₁}^{t₂} σ_Ω.real {t < |Tr u|}`.
-/
theorem setIntegral_perimeter_setOf_lt_abs_le_gradient_add_trace
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : W1p volume Ω p)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    (∫ t in Ioo t₁ t₂,
        (perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) | t < |W1p.value u x|}).toReal) ≤
      (∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) |
          t₁ < |W1p.value u x| ∧ |W1p.value u x| ≤ t₂}, ‖W1p.gradient u x‖) +
        ∫ t in Ioo t₁ t₂,
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real
            {y | t < |euclidFrontierTraceLp hΩ hp u y|} := by
  have h := setIntegral_perimeter_setOf_lt_le_gradient_add_trace hΩ hp (W1p.abs hp u) ht₁ ht₁₂
  have hL := setIntegral_congr_fun (μ := volume) measurableSet_Ioo fun t (_ : t ∈ Ioo t₁ t₂) ↦
    congrArg ENNReal.toReal (perimeter_congr_ae (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin d))))
      (ae_restrict_of_ae (ae_eq_set_sep_of_ae_eq (W1p.value_abs_ae hp u) (t < ·))))
  have hG : (∫ x in {x ∈ (Ω : Set _) |
          t₁ < W1p.value (W1p.abs hp u) x ∧ W1p.value (W1p.abs hp u) x ≤ t₂},
        ‖W1p.gradient (W1p.abs hp u) x‖) =
      ∫ x in {x ∈ (Ω : Set _) | t₁ < |W1p.value u x| ∧ |W1p.value u x| ≤ t₂},
        ‖W1p.gradient u x‖ :=
    (setIntegral_congr_set
      (ae_eq_set_sep_of_ae_eq (W1p.value_abs_ae hp u) (fun r ↦ t₁ < r ∧ r ≤ t₂))).trans
      (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (sep_subset _ _)
        (W1p.norm_gradient_abs_ae hp u)))
  have hT : (∫ t in Ioo t₁ t₂,
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real
          {y | t < euclidFrontierTraceLp hΩ hp (W1p.abs hp u) y}) =
      ∫ t in Ioo t₁ t₂,
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real
          {y | t < |euclidFrontierTraceLp hΩ hp u y|} :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ measureReal_congr <|
      eventuallyEqSet_iff.2 ((euclidFrontierTraceLp_abs_ae hΩ hp u).mono fun y hy ↦ by simp [hy])
  rwa [hL, hG, hT] at h

private lemma setIntegral_rpow_distributionFun_le_perimeter_aux
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {u : W1p volume Ω p}
    (hu : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] W1p.value u)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hzero_case : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      volume {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) | t < W1p.value u x} = 0 →
      (0 : ℝ) ^ (1 - (d : ℝ)⁻¹) = 0) :
    (d : ℝ) * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ ((d : ℝ)⁻¹) *
        (∫ t in Ioo t₁ t₂,
          (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
            (W1p.value u) t) ^ (1 - (d : ℝ)⁻¹)) ≤
      ∫ t in Ioo t₁ t₂,
        (perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) | t < W1p.value u x}).toReal := by
  obtain ⟨hae_m, hlin_le⟩ := aemeasurable_and_setLIntegral_perimeter_le hΩ hp u ht₁ ht₁₂
  have hlin_ne : (∫⁻ t in Ioo t₁ t₂,
      perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        {x ∈ (Ω : Set _) | t < W1p.value u x}) ≠ ⊤ := (hlin_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hint_per := integrable_toReal_of_lintegral_ne_top hae_m hlin_ne
  let c : ℝ := (d : ℝ) * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ ((d : ℝ)⁻¹)
  have hc_nn : 0 ≤ c := by positivity
  have hexp_nn : 0 ≤ 1 - (d : ℝ)⁻¹ :=
    sub_nonneg.2 (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hΩ.dim_pos))
  let μu : ℝ → ℝ := distributionFun (volume.restrict (Ω : Set _)) (W1p.value u)
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using (isBounded_of_isBoundedLipschitzDomain hΩ).measure_lt_top⟩
  have hint_μu : IntegrableOn (fun t : ℝ ↦ c * μu t ^ (1 - (d : ℝ)⁻¹)) (Ioo t₁ t₂) volume := by
    refine (integrableOn_const
      (C := c * (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))).real univ ^
        (1 - (d : ℝ)⁻¹))
      (hs := Real.volume_Ioo ▸ ENNReal.ofReal_ne_top)).mono'
      (((Antitone.measurable (antitone_distributionFun _ _)).pow_const _).const_mul
        c).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
    have hμ_nn : 0 ≤ μu t := distributionFun_nonneg _ _ t
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc_nn (Real.rpow_nonneg hμ_nn _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hμ_nn (distributionFun_le_measureReal_univ _ _ t) hexp_nn) hc_nn
  rw [← integral_const_mul]
  refine integral_mono_ae hint_μu hint_per ?_
  filter_upwards [ae_lt_top' hae_m hlin_ne, hzero_case] with t ht hz
  have hEt_m : MeasurableSet {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) | t < W1p.value u x} :=
    Ω.isOpen.measurableSet.inter
      (measurableSet_lt measurable_const (Lp.stronglyMeasurable (W1p.value u)).measurable)
  have hEt_fin : volume {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) | t < W1p.value u x} ≠ ⊤ :=
    ne_top_of_le_ne_top (isBounded_of_isBoundedLipschitzDomain hΩ).measure_lt_top.ne
      (measure_mono (sep_subset _ _))
  rw [distributionFun_restrict_eq_of_nonneg hu t]
  rcases eq_or_ne (volume {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) | t < W1p.value u x}) 0
      with h0 | hpos
  · simp only [Measure.real_def, h0, ENNReal.toReal_zero, hz h0, mul_zero]
    exact ENNReal.toReal_nonneg
  · have hiso := hEt_m.nullMeasurableSet.mul_volume_real_rpow_mul_le_perimeter_toReal
      hEt_fin hpos ht.ne
    rwa [finrank_euclideanSpace_fin] at hiso

/-- **Euclidean isoperimetric distribution-function shell inequality (`d ≥ 2`).** For `2 ≤ d`,
every bounded Lipschitz domain `Ω ⊆ ℝ^d`, `1 ≤ p < ∞`, `u ∈ W^{1,p}(Ω)` with `0 ≤ᵐ W1p.value u`
on `Ω`, and `0 ≤ t₁ ≤ t₂`, `d * ω_d^(1/d) * ∫_{t₁}^{t₂} μ_u(t)^(1 - 1/d)` is bounded by
`∫_{t₁ < u ≤ t₂} ‖∇u‖ + ∫_{t₁}^{t₂} σ_Ω.real {t < Tr u}`. -/
theorem setIntegral_rpow_distributionFun_le_gradient_add_trace (hd : 2 ≤ d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {u : W1p volume Ω p}
    (hu : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] W1p.value u)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    (d : ℝ) * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ ((d : ℝ)⁻¹) *
        (∫ t in Ioo t₁ t₂,
          (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
            (W1p.value u) t) ^ (1 - (d : ℝ)⁻¹)) ≤
      (∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) |
          t₁ < W1p.value u x ∧ W1p.value u x ≤ t₂}, ‖W1p.gradient u x‖) +
        ∫ t in Ioo t₁ t₂,
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real
            {y | t < euclidFrontierTraceLp hΩ hp u y} := by
  have hexp_pos : 0 < 1 - (d : ℝ)⁻¹ := by
    have hinv : (d : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two (by exact_mod_cast hd)
    linarith
  exact (setIntegral_rpow_distributionFun_le_perimeter_aux hΩ hp hu ht₁ ht₁₂
    (Eventually.of_forall fun _ _ ↦ Real.zero_rpow hexp_pos.ne')).trans
    (setIntegral_perimeter_setOf_lt_le_gradient_add_trace hΩ hp u ht₁ ht₁₂)

/-- **Euclidean isoperimetric distribution-function shell inequality across all positive dimensions
(`0 < μ_u` a.e.).** On any bounded Lipschitz domain `Ω ⊆ ℝ^d` (`d ≥ 1`), if `0 ≤ᵐ W1p.value u` and
`0 < distributionFun (volume.restrict Ω) (W1p.value u) t` for a.e. `t ∈ (t₁, t₂)` (`0 ≤ t₁ ≤ t₂`),
the distribution-function shell inequality holds including `d = 1`. -/
theorem setIntegral_rpow_distributionFun_le_gradient_add_trace_of_pos
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {u : W1p volume Ω p}
    (hu : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] W1p.value u)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hpos_μ : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      0 < distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (W1p.value u) t) :
    (d : ℝ) * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ ((d : ℝ)⁻¹) *
        (∫ t in Ioo t₁ t₂,
          (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
            (W1p.value u) t) ^ (1 - (d : ℝ)⁻¹)) ≤
      (∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) |
          t₁ < W1p.value u x ∧ W1p.value u x ≤ t₂}, ‖W1p.gradient u x‖) +
        ∫ t in Ioo t₁ t₂,
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).real
            {y | t < euclidFrontierTraceLp hΩ hp u y} :=
  (setIntegral_rpow_distributionFun_le_perimeter_aux hΩ hp hu ht₁ ht₁₂
    (hpos_μ.mono fun t ht h0 ↦ by
      rw [distributionFun_restrict_eq_of_nonneg hu t, Measure.real_def, h0,
        ENNReal.toReal_zero] at ht
      exact (lt_irrefl 0 ht).elim)).trans
    (setIntegral_perimeter_setOf_lt_le_gradient_add_trace hΩ hp u ht₁ ht₁₂)

end ZeroExtensionAndCoarea

/-! ### 4. Concrete `Nontrivial` Theorem and Planar Unit-Disk Sharpness Witness -/

section PlanarWitness

/-- `W^{1,p}(B(0, 1))` on the open unit disk in `ℝ²` is nontrivial for every `1 ≤ p ≤ ∞`. -/
theorem nontrivial_w1p_ball_fin_two {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Nontrivial
      (W1p volume (⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin 2))) p) := by
  let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
  let μB := (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (B : Set _)
  have : IsFiniteMeasure μB := ⟨by simp [μB, B]⟩
  refine ⟨⟨W1p.const (mu := volume) (Omega := B) (p := p) 1, 0, fun h0 ↦ ?_⟩⟩
  have hv0 : Lp.const p μB (1 : ℝ) = 0 := by
    rw [← W1p.value_const (mu := volume) (Omega := B) (p := p) 1, h0, ← W1p.valueL_apply,
      map_zero]
  have hae := (Lp.coeFn_const p μB (1 : ℝ)).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hv0)
  have hnull : volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := by
    have h1 := ae_iff.mp hae; simpa [μB, B, one_ne_zero] using h1
  exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).ne' hnull

/-- **Concrete witness and sharpness on `ball (0 : EuclideanSpace ℝ (Fin 2)) 1`.** On the planar
unit disk `B = B(0, 1) ⊂ ℝ²`, the constant function `u = constW1pLp _ _ 1 ∈ W^{1,2}(B)` is
nonzero with nonzero frontier trace, its zero extension lies in `BV(ℝ²)`, and `B` and `u` achieve
strictly positive equality simultaneously in perimeter domination, frontier surface-area
isoperimetry, and both non-homogeneous coarea and distribution-function shell inequalities on
`(0, 1)`. -/
theorem trace_variation_ball_fin_two_witness :
    let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hB : IsBoundedLipschitzDomain (B : Set (EuclideanSpace ℝ (Fin 2))) :=
      isBoundedLipschitzDomain_ball_fin_two
    let u : W1p volume B 2 :=
      constW1pLp (isBounded_of_isBoundedLipschitzDomain hB) ENNReal.ofNat_ne_top 1
    u ≠ 0 ∧ euclidFrontierTraceLp hB ENNReal.ofNat_ne_top u ≠ 0 ∧
      symmetrizedBall volume (B : Set (EuclideanSpace ℝ (Fin 2))) =
        (B : Set (EuclideanSpace ℝ (Fin 2))) ∧
      0 < perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
        (B : Set (EuclideanSpace ℝ (Fin 2))) ∧
      perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
        (B : Set (EuclideanSpace ℝ (Fin 2))) =
        euclideanSurfaceMeasure (B : Set (EuclideanSpace ℝ (Fin 2))) univ ∧
      MemBV volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
        ((B : Set (EuclideanSpace ℝ (Fin 2))).indicator
          (W1p.value (w1pToOneL (isBounded_of_isBoundedLipschitzDomain hB)
            ENNReal.ofNat_ne_top u))) ∧
      0 < (∫ t in Ioo (0 : ℝ) 1,
        (perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
          {x ∈ (B : Set (EuclideanSpace ℝ (Fin 2))) | t < W1p.value u x}).toReal) ∧
      (∫ t in Ioo (0 : ℝ) 1,
        (perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
          {x ∈ (B : Set (EuclideanSpace ℝ (Fin 2))) | t < W1p.value u x}).toReal) =
        (∫ x in {x ∈ (B : Set (EuclideanSpace ℝ (Fin 2))) |
            0 < W1p.value u x ∧ W1p.value u x ≤ 1}, ‖W1p.gradient u x‖) +
          ∫ t in Ioo (0 : ℝ) 1,
            (euclideanSurfaceMeasure (B : Set (EuclideanSpace ℝ (Fin 2)))).real
              {y | t < euclidFrontierTraceLp hB ENNReal.ofNat_ne_top u y} ∧
      (2 : ℝ) * (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ ((2 : ℝ)⁻¹) *
        (∫ t in Ioo (0 : ℝ) 1,
          (distributionFun (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2))))
            (W1p.value u) t) ^ (1 - (2 : ℝ)⁻¹)) =
        ∫ t in Ioo (0 : ℝ) 1,
          (perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
            {x ∈ (B : Set (EuclideanSpace ℝ (Fin 2))) | t < W1p.value u x}).toReal := by
  intro B hB u
  let BS : Set (EuclideanSpace ℝ (Fin 2)) := (B : Set (EuclideanSpace ℝ (Fin 2)))
  have hsymm : symmetrizedBall volume BS = BS :=
    symmetrizedBall_eq_ball_of_measure_ball_eq volume rfl
  have hB_pos : 0 < volume BS := Metric.measure_ball_pos volume 0 one_pos
  have hper_eq : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) BS =
      euclideanSurfaceMeasure BS univ := by
    have h1 := euclideanSurfaceMeasure_symmetrizedBall_eq_perimeter (by decide : 0 < 2)
      (isBounded_of_isBoundedLipschitzDomain hB)
    rw [hsymm] at h1
    exact h1.symm
  have hσ_pos : 0 < euclideanSurfaceMeasure BS univ := by
    have h1 := euclideanSurfaceMeasure_symmetrizedBall_pos (by decide : 0 < 2)
      (isBounded_of_isBoundedLipschitzDomain hB) hB_pos
    rwa [hsymm] at h1
  have hσ_lt : euclideanSurfaceMeasure BS univ < ⊤ := by
    have h1 := euclideanSurfaceMeasure_symmetrizedBall_lt_top (by decide : 0 < 2)
      (isBounded_of_isBoundedLipschitzDomain hB)
    rwa [hsymm] at h1
  have hu_ae : W1p.value u =ᵐ[volume.restrict BS] fun _ ↦ (1 : ℝ) :=
    value_constW1pLp_ae (isBounded_of_isBoundedLipschitzDomain hB) ENNReal.ofNat_ne_top 1
  have htr_ae : euclidFrontierTraceLp hB ENNReal.ofNat_ne_top u =ᵐ[
      euclideanSurfaceMeasure BS] fun _ ↦ (1 : ℝ) :=
    euclidFrontierTraceLp_constW1pLp_ae hB ENNReal.ofNat_ne_top 1
  have htr_ne : euclidFrontierTraceLp hB ENNReal.ofNat_ne_top u ≠ 0 := fun h0 ↦
    hσ_pos.ne' <| by
      have h := ae_iff.mp (htr_ae.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp h0))
      simpa [one_ne_zero] using h
  have hset_B : ∀ t ∈ Ioo (0 : ℝ) 1, {x ∈ BS | t < W1p.value u x} =ᵐ[volume] BS := fun t ht ↦
    ae_eq_set.2 ⟨measure_mono_null (fun x hx ↦ absurd hx.1.1 hx.2) measure_empty,
      measure_eq_zero_iff_ae_notMem.2 (((ae_restrict_iff' B.isOpen.measurableSet).1 hu_ae).mono
        fun x hx hm ↦ hm.2 ⟨hm.1, by rw [hx hm.1]; exact ht.2⟩)⟩
  have hvol_Ioo : volume.real (Ioo (0 : ℝ) 1) = 1 := by
    rw [Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  have hLHS_eq : (∫ t in Ioo (0 : ℝ) 1,
        (perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
          {x ∈ BS | t < W1p.value u x}).toReal) =
      (euclideanSurfaceMeasure BS).real univ := by
    have hcongr : EqOn
        (fun t : ℝ ↦ (perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
          {x ∈ BS | t < W1p.value u x}).toReal)
        (fun _ : ℝ ↦ (euclideanSurfaceMeasure BS).real univ) (Ioo 0 1) := fun t ht ↦ by
      dsimp only
      rw [perimeter_congr_ae (ae_restrict_of_ae (hset_B t ht)), hper_eq, Measure.real_def]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, hvol_Ioo, one_smul]
  have hgrad_zero : (∫ x in {x ∈ BS | 0 < W1p.value u x ∧ W1p.value u x ≤ 1},
      ‖W1p.gradient u x‖) = 0 := by
    have hg0 : W1p.gradient u = 0 :=
      gradient_constW1pLp (isBounded_of_isBoundedLipschitzDomain hB) ENNReal.ofNat_ne_top 1
    exact integral_eq_zero_of_ae <|
      (ae_restrict_of_ae_restrict_of_subset (sep_subset _ _) (hg0 ▸ Lp.coeFn_zero _ _ _)).mono
        fun _ hx ↦ by simp [hx]
  have htr_int_eq : (∫ t in Ioo (0 : ℝ) 1,
        (euclideanSurfaceMeasure BS).real
          {y | t < euclidFrontierTraceLp hB ENNReal.ofNat_ne_top u y}) =
      (euclideanSurfaceMeasure BS).real univ := by
    have hcongr : EqOn
        (fun t : ℝ ↦ (euclideanSurfaceMeasure BS).real
          {y | t < euclidFrontierTraceLp hB ENNReal.ofNat_ne_top u y})
        (fun _ : ℝ ↦ (euclideanSurfaceMeasure BS).real univ) (Ioo 0 1) := fun t ht ↦
      measureReal_congr (eventuallyEqSet_iff.2 (htr_ae.mono fun y hy ↦ by simp [hy, ht.2]))
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, hvol_Ioo, one_smul]
  have hiso_eq : (2 : ℝ) * (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ ((2 : ℝ)⁻¹) *
      (∫ t in Ioo (0 : ℝ) 1,
        (distributionFun (volume.restrict BS) (W1p.value u) t) ^ (1 - (2 : ℝ)⁻¹)) =
      (euclideanSurfaceMeasure BS).real univ := by
    have hu_nn : 0 ≤ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))] W1p.value u :=
      hu_ae.mono fun _ hx ↦ by rw [hx]; exact zero_le_one
    have hcongr : EqOn
        (fun t : ℝ ↦ (distributionFun (volume.restrict BS) (W1p.value u) t) ^ (1 - (2 : ℝ)⁻¹))
        (fun _ : ℝ ↦ (volume.real BS) ^ (1 - (2 : ℝ)⁻¹)) (Ioo 0 1) := fun t ht ↦ by
      dsimp only [BS]
      rw [distributionFun_restrict_eq_of_nonneg hu_nn t, measureReal_congr (hset_B t ht)]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, hvol_Ioo, one_smul]
    have hsurf := euclideanSurfaceMeasure_symmetrizedBall_eq_ofReal (by decide : 0 < 2)
      (isBounded_of_isBoundedLipschitzDomain hB) hB_pos
    rw [hsymm] at hsurf
    have hRHS : (euclideanSurfaceMeasure BS).real univ =
        (2 : ℝ) * (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ ((2 : ℝ)⁻¹) *
          volume.real BS ^ (1 - (2 : ℝ)⁻¹) := by
      rw [Measure.real_def, hsurf, ENNReal.toReal_ofReal (by positivity)]
      norm_num [BS]
    exact hRHS.symm
  exact ⟨fun h0 ↦ htr_ne (by rw [h0, map_zero]), htr_ne, hsymm, hper_eq.symm ▸ hσ_pos, hper_eq,
    memBV_indicator_value hB
      (w1pToOneL (isBounded_of_isBoundedLipschitzDomain hB) ENNReal.ofNat_ne_top u),
    hLHS_eq ▸ ENNReal.toReal_pos hσ_pos.ne' hσ_lt.ne,
    by rw [hLHS_eq, hgrad_zero, zero_add, htr_int_eq], by rw [hiso_eq, hLHS_eq]⟩

end PlanarWitness
end MeasureTheory
end
