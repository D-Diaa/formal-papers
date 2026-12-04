module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Haar.Unique

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Fiber-Integration Pushforward Along Real-Valued Smooth Submersions

This module constructs Hörmander's fiber-integration pushforward of compactly supported smooth
test functions along a real-valued smooth submersion `f : E → ℝ` on an open subset `Ω ⊆ E` of a
finite-dimensional real normed space equipped with an additive Haar measure `μ`.

1. **Local straightening charts and fiber integration**: around each point `a ∈ Ω` where
   `fderiv ℝ f a ≠ 0`, the complemented-kernel implicit function theorem constructs a smooth open
   partial homeomorphism straightening `f` to the first coordinate of `ℝ × ker (Df(a))`. Changing
   variables via the Jacobian determinant and disintegrating the additive Haar measure yields a
   smooth compactly supported fiber integral representing `∫ x, ψ x • u (f x) ∂μ`.
2. **Global test-function pushforward (`TestFunction.submersionPushforwardCLM`)**: uniqueness via
   `ae_eq_zero_of_integral_contDiff_smul_eq_zero` and localization via smooth partitions of unity
   (`TestFunction.exists_sum_subordinate`) glue the local fiber integrals into a continuous linear
   operator `𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω', ℝ)` satisfying
   `tsupport (submersionPushforwardCLM μ f hf hmaps hsub φ) ⊆ f '' tsupport φ` and the general
   vector-valued Fubini-coarea pairing
   `∫ x, φ x • u (f x) ∂μ = ∫ t, submersionPushforwardCLM μ f hf hmaps hsub φ t • u t`.
3. **Pullback of local integrability (`MeasureTheory.LocallyIntegrableOn.comp_submersion`)**:
   pulling back locally integrable functions on `Ω'` along `f` preserves local integrability
   on `Ω`.

## Main declarations

* `TestFunction.submersionPushforwardCLM`: continuous linear fiber-integration pushforward
  `𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω', ℝ)` along a smooth submersion `f : E → ℝ`.
* `TestFunction.tsupport_submersionPushforwardCLM_subset`: topological support inclusion
  `tsupport (submersionPushforwardCLM μ f hf hmaps hsub φ) ⊆ f '' tsupport φ`.
* `TestFunction.submersionPushforwardCLM_apply_eq_zero_of_notMem_image`: vanishing outside the
  image of `tsupport φ`.
* `TestFunction.integral_smul_comp_eq_submersionPushforwardCLM`: vector-valued fiber-integration
  identity `∫ x, φ x • u (f x) ∂μ = ∫ t, submersionPushforwardCLM μ f hf hmaps hsub φ t • u t`.
* `MeasureTheory.LocallyIntegrableOn.comp_submersion`: local integrability of `u ∘ f` on `Ω` from
  local integrability of `u` on `Ω'`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology

/-! ### Local straightening charts and fiber integration -/

namespace TestFunction

section PolymorphicSliceJets

private theorem iteratedFDeriv_fst_of_joint {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (k : ℕ) {w : ℝ × H → ℝ} (hw : ContDiff ℝ ∞ w) (t : ℝ) (z : H) :
    iteratedFDeriv ℝ k (fun s ↦ w (s, z)) t =
      (iteratedFDeriv ℝ k w (t, z)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ ℝ H) := by
  let ι : ℝ →L[ℝ] ℝ × H := ContinuousLinearMap.inl ℝ ℝ H
  let g : ℝ × H → ℝ := fun q ↦ w ((0, z) + q)
  have h1 : (fun s ↦ w (s, z)) = g ∘ ι := by funext s; simp [g, ι]
  have hg_cd : ContDiff ℝ ∞ g := hw.comp (contDiff_const.add contDiff_id)
  rw [h1, ι.iteratedFDeriv_comp_right hg_cd t (by simp)]
  have hg_eq : iteratedFDeriv ℝ k g (ι t) = iteratedFDeriv ℝ k w ((0, z) + ι t) :=
    iteratedFDeriv_comp_add_left (n := k) (f := w) (0, z) (ι t)
  rw [hg_eq]
  simp [ι]

private theorem continuous_iteratedFDeriv_fst_of_joint {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (k : ℕ) {w : ℝ × H → ℝ} (hw : ContDiff ℝ ∞ w) :
    Continuous (fun p : H × ℝ ↦ iteratedFDeriv ℝ k (fun s ↦ w (s, p.1)) p.2) := by
  have heq : (fun p : H × ℝ ↦ iteratedFDeriv ℝ k (fun s ↦ w (s, p.1)) p.2) = fun p ↦
      (iteratedFDeriv ℝ k w (p.2, p.1)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ ℝ H) :=
    funext fun p ↦ iteratedFDeriv_fst_of_joint k hw p.2 p.1
  rw [heq]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    (fun _ : Fin k ↦ ContinuousLinearMap.inl ℝ ℝ H)).continuous.comp
    ((hw.continuous_iteratedFDeriv (m := k) (by simp)).comp continuous_swap)

private theorem norm_iteratedFDeriv_fst_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (k : ℕ) {w : ℝ × H → ℝ} (hw : ContDiff ℝ ∞ w) (t : ℝ) (z : H) :
    ‖iteratedFDeriv ℝ k (fun s ↦ w (s, z)) t‖ ≤ ‖iteratedFDeriv ℝ k w (t, z)‖ := by
  rw [iteratedFDeriv_fst_of_joint k hw t z]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hinl : ‖ContinuousLinearMap.inl ℝ ℝ H‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s ↦ ?_
    simp [Prod.norm_def]
  calc ‖iteratedFDeriv ℝ k w (t, z)‖ * ∏ _ : Fin k, ‖ContinuousLinearMap.inl ℝ ℝ H‖
      ≤ ‖iteratedFDeriv ℝ k w (t, z)‖ * ∏ _ : Fin k, (1 : ℝ) := by
        gcongr
    _ = ‖iteratedFDeriv ℝ k w (t, z)‖ := by simp

end PolymorphicSliceJets

section LocalChart

universe u

private theorem range_eq_top_of_ne_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E →L[ℝ] ℝ} (hL : L ≠ 0) :
    LinearMap.range (L : E →ₗ[ℝ] ℝ) = ⊤ := by
  rw [LinearMap.range_eq_top]
  obtain ⟨v, hv⟩ : ∃ v : E, L v ≠ 0 := by
    by_contra! h
    exact hL (ContinuousLinearMap.ext h)
  intro t
  refine ⟨(t / L v) • v, ?_⟩
  simp [div_mul_cancel₀ t hv]

private theorem closedComplemented_of_finiteDimensional {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : Submodule ℝ E) :
    p.ClosedComplemented := by
  obtain ⟨q, hq⟩ := p.exists_isCompl
  exact Submodule.ClosedComplemented.of_isCompl_isClosed hq
    (Submodule.isClosed_of_finiteDimensional p) (Submodule.isClosed_of_finiteDimensional q)

private structure LocalSubmersionChart {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (Ω : Opens E) (f : E → ℝ) (a : E) : Type (u + 1) where
  kerType : Type u
  [instNACG : NormedAddCommGroup kerType]
  [instNS : NormedSpace ℝ kerType]
  [instFD : FiniteDimensional ℝ kerType]
  [instMS : MeasurableSpace kerType]
  [instBS : BorelSpace kerType]
  coordEquiv : E ≃L[ℝ] ℝ × kerType
  chart : OpenPartialHomeomorph E E
  mem_source : a ∈ chart.source
  source_subset : chart.source ⊆ Ω
  contDiffOn_chart : ContDiffOn ℝ ∞ chart chart.source
  contDiffOn_symm : ContDiffOn ℝ ∞ chart.symm chart.target
  det_symm_ne_zero : ∀ y ∈ chart.target, (fderiv ℝ chart.symm y).det ≠ 0
  fst_coordEquiv_chart : ∀ x ∈ chart.source, (coordEquiv (chart x)).1 = f x

attribute [local instance] LocalSubmersionChart.instNACG LocalSubmersionChart.instNS
  LocalSubmersionChart.instFD LocalSubmersionChart.instMS LocalSubmersionChart.instBS

private def mkLocalSubmersionChart {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens E} {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {a : E} (ha : a ∈ Ω) (hsub : fderiv ℝ f a ≠ 0) :
    LocalSubmersionChart Ω f a := by
  let f' : E →L[ℝ] ℝ := fderiv ℝ f a
  have hf_at : ContDiffAt ℝ ∞ f a := hf.contDiffAt (Ω.isOpen.mem_nhds ha)
  have hfs : HasStrictFDerivAt f f' a := hf_at.hasStrictFDerivAt_fderiv (by simp)
  have hrange : LinearMap.range (f' : E →ₗ[ℝ] ℝ) = ⊤ := range_eq_top_of_ne_zero hsub
  have hker : f'.ker.ClosedComplemented := closedComplemented_of_finiteDimensional f'.ker
  let Φ := hfs.implicitToOpenPartialHomeomorphOfComplemented f f' hrange hker
  let J : E ≃L[ℝ] ℝ × f'.ker := f'.implicitCoordEquiv hrange hker
  let W : Set E := (Ω : Set E) ∩ hfs.implicitCoordSource hrange hker
  have hW : IsOpen W := Ω.isOpen.inter (hfs.isOpen_implicitCoordSource hrange hker)
  let e : OpenPartialHomeomorph E E := (Φ.restrOpen W hW).transHomeomorph J.symm.toHomeomorph
  have he_src_mem : a ∈ e.source :=
    ⟨hfs.mem_implicitToOpenPartialHomeomorphOfComplemented_source hrange hker, ha,
      hfs.mem_implicitCoordSource hrange hker⟩
  have he_src_sub : e.source ⊆ Ω := fun z hz ↦ hz.2.1
  have he_cd : ContDiffOn ℝ ∞ e e.source := fun z hz ↦
    (J.symm.contDiff.contDiffAt.comp z
      (hfs.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented
        (hf.contDiffAt (Ω.isOpen.mem_nhds hz.2.1)) hrange hker)).contDiffWithinAt
  have he_symm_eq : ⇑e.symm = Φ.symm ∘ J := rfl
  have he_symm_cd : ContDiffOn ℝ ∞ e.symm e.target := by
    intro y hy
    obtain ⟨hyt, hyW⟩ := hy
    have hCy : ContDiffAt ℝ ∞ f (Φ.symm (J y)) := hf.contDiffAt (Ω.isOpen.mem_nhds hyW.1)
    rw [he_symm_eq]
    exact ((hfs.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_mem hrange hker
      hyt hyW.2 hCy).comp y J.contDiff.contDiffAt).contDiffWithinAt
  have hdet : ∀ y ∈ e.target, (fderiv ℝ e.symm y).det ≠ 0 := by
    intro y hy
    have hx : e.symm y ∈ e.source := e.map_target hy
    have hdiff_symm : DifferentiableAt ℝ e.symm y :=
      (he_symm_cd.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
    have hdiff_e : DifferentiableAt ℝ e (e.symm y) :=
      (he_cd.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
    have hcomp :
        (fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y) = ContinuousLinearMap.id ℝ E := by
      rw [← fderiv_comp y hdiff_e hdiff_symm]
      have hev : e ∘ e.symm =ᶠ[𝓝 y] fun z ↦ z :=
        Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hy) fun z hz ↦ e.right_inv hz
      rw [hev.fderiv_eq, fderiv_fun_id]
    intro h0
    have h1 : ((fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y)).det = 1 := by
      rw [hcomp]; exact LinearMap.det_id
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h1
    change _ * (fderiv ℝ e.symm y).det = 1 at h1
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have hfst : ∀ x ∈ e.source, (J (e x)).1 = f x := by
    intro x _
    have h1 : e x = J.symm (Φ x) := rfl
    rw [h1, J.apply_symm_apply]
    exact hfs.implicitToOpenPartialHomeomorphOfComplemented_fst hrange hker x
  exact
    { kerType := f'.ker
      coordEquiv := J
      chart := e
      mem_source := he_src_mem
      source_subset := he_src_sub
      contDiffOn_chart := he_cd
      contDiffOn_symm := he_symm_cd
      det_symm_ne_zero := hdet
      fst_coordEquiv_chart := hfst }

private theorem LocalSubmersionChart.det_chart_ne_zero {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {Ω : Opens E} {f : E → ℝ} {a : E}
    (C : LocalSubmersionChart Ω f a) {x : E} (hx : x ∈ C.chart.source) :
    (fderiv ℝ C.chart x).det ≠ 0 := by
  have hy : C.chart x ∈ C.chart.target := C.chart.map_source hx
  have hdiff_c : DifferentiableAt ℝ C.chart x :=
    (C.contDiffOn_chart.contDiffAt (C.chart.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hdiff_s : DifferentiableAt ℝ C.chart.symm (C.chart x) :=
    (C.contDiffOn_symm.contDiffAt (C.chart.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hcomp :
      (fderiv ℝ C.chart.symm (C.chart x)).comp (fderiv ℝ C.chart x) =
        ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp x hdiff_s hdiff_c]
    have hev : C.chart.symm ∘ C.chart =ᶠ[𝓝 x] fun z ↦ z :=
      Filter.eventuallyEq_of_mem (C.chart.open_source.mem_nhds hx) fun z hz ↦ C.chart.left_inv hz
    rw [hev.fderiv_eq, fderiv_fun_id]
  intro h0
  have h1 : ((fderiv ℝ C.chart.symm (C.chart x)).comp (fderiv ℝ C.chart x)).det = 1 := by
    rw [hcomp]; exact LinearMap.det_id
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h1
  change _ * (fderiv ℝ C.chart x).det = 1 at h1
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

section ChartFiber

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {Ω' : Opens ℝ} {f : E → ℝ} {a : E}

private def chartKerMeasure (C : LocalSubmersionChart Ω f a) : Measure C.kerType :=
  Measure.addHaar

private local instance instIsAddHaarMeasureChartKer (C : LocalSubmersionChart Ω f a) :
    (chartKerMeasure C).IsAddHaarMeasure := by
  dsimp [chartKerMeasure]
  infer_instance

private def chartHaarFactor (μ : Measure E) [μ.IsAddHaarMeasure]
    (C : LocalSubmersionChart Ω f a) : ℝ≥0 :=
  have : (μ.map C.coordEquiv).IsAddHaarMeasure := C.coordEquiv.isAddHaarMeasure_map μ
  Measure.addHaarScalarFactor (μ.map C.coordEquiv) ((volume : Measure ℝ).prod (chartKerMeasure C))

omit [FiniteDimensional ℝ E] in
private theorem chartHaarFactor_pos (μ : Measure E) [μ.IsAddHaarMeasure]
    (C : LocalSubmersionChart Ω f a) : 0 < chartHaarFactor μ C :=
  have : (μ.map C.coordEquiv).IsAddHaarMeasure := C.coordEquiv.isAddHaarMeasure_map μ
  Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

omit [FiniteDimensional ℝ E] in
private theorem map_coordEquiv_eq_smul (μ : Measure E) [μ.IsAddHaarMeasure]
    (C : LocalSubmersionChart Ω f a) :
    μ.map C.coordEquiv =
      (chartHaarFactor μ C : ℝ≥0∞) • ((volume : Measure ℝ).prod (chartKerMeasure C)) :=
  have : (μ.map C.coordEquiv).IsAddHaarMeasure := C.coordEquiv.isAddHaarMeasure_map μ
  Measure.isAddLeftInvariant_eq_smul _ _

private def chartJacFactor (μ : Measure E) [μ.IsAddHaarMeasure]
    (C : LocalSubmersionChart Ω f a) : ℝ × C.kerType → ℝ :=
  (C.coordEquiv.symm ⁻¹' C.chart.target).indicator fun p ↦
    (chartHaarFactor μ C : ℝ) * |(fderiv ℝ C.chart.symm (C.coordEquiv.symm p)).det|

private def chartPullbackWeight (μ : Measure E) [μ.IsAddHaarMeasure]
    (C : LocalSubmersionChart Ω f a) (ψ : E → ℝ) (p : ℝ × C.kerType) : ℝ :=
  chartJacFactor μ C p * ψ (C.chart.symm (C.coordEquiv.symm p))

omit [FiniteDimensional ℝ E] in
private theorem support_chartPullbackWeight_subset (μ : Measure E) [μ.IsAddHaarMeasure]
    (C : LocalSubmersionChart Ω f a) {K : Set E}
    {ψ : E → ℝ} (hsupp : Function.support ψ ⊆ K) :
    Function.support (chartPullbackWeight μ C ψ) ⊆ C.coordEquiv '' (C.chart '' K) := by
  intro p hp
  rw [Function.mem_support] at hp
  by_cases hpt : p ∈ C.coordEquiv.symm ⁻¹' C.chart.target
  · have hψp : ψ (C.chart.symm (C.coordEquiv.symm p)) ≠ 0 := by
      intro h0
      exact hp (by simp [chartPullbackWeight, h0])
    have hxK : C.chart.symm (C.coordEquiv.symm p) ∈ K := hsupp hψp
    refine ⟨C.chart (C.chart.symm (C.coordEquiv.symm p)), ⟨_, hxK, rfl⟩, ?_⟩
    rw [C.chart.right_inv hpt, C.coordEquiv.apply_symm_apply]
  · exfalso
    apply hp
    simp [chartPullbackWeight, chartJacFactor, indicator_of_notMem hpt]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem contDiffOn_abs_det_chart_symm (C : LocalSubmersionChart Ω f a) :
    ContDiffOn ℝ ∞ (fun p : ℝ × C.kerType ↦ |(fderiv ℝ C.chart.symm (C.coordEquiv.symm p)).det|)
      (C.coordEquiv.symm ⁻¹' C.chart.target) := by
  intro p hp
  have hy : C.coordEquiv.symm p ∈ C.chart.target := hp
  have hdet_cd : ContDiffAt ℝ ∞
      (fun q : ℝ × C.kerType ↦ (fderiv ℝ C.chart.symm (C.coordEquiv.symm q)).det) p := by
    have hfderiv_cd : ContDiffOn ℝ ∞ (fderiv ℝ C.chart.symm) C.chart.target :=
      C.contDiffOn_symm.fderiv_of_isOpen C.chart.open_target (by simp)
    have hfderiv_at : ContDiffAt ℝ ∞ (fderiv ℝ C.chart.symm) (C.coordEquiv.symm p) :=
      hfderiv_cd.contDiffAt (C.chart.open_target.mem_nhds hy)
    exact ContinuousLinearMap.contDiff_det.contDiffAt.comp p
      (hfderiv_at.comp p C.coordEquiv.symm.contDiff.contDiffAt)
  have hne : (fderiv ℝ C.chart.symm (C.coordEquiv.symm p)).det ≠ 0 := C.det_symm_ne_zero _ hy
  rcases lt_trichotomy ((fderiv ℝ C.chart.symm (C.coordEquiv.symm p)).det) 0 with hlt | heq | hgt
  · have hev : ∀ᶠ q in 𝓝 p, (fderiv ℝ C.chart.symm (C.coordEquiv.symm q)).det < 0 :=
      hdet_cd.continuousAt.eventually (gt_mem_nhds hlt)
    refine (hdet_cd.neg.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hev] with q hq
    exact abs_of_neg hq
  · exact absurd heq hne
  · have hev : ∀ᶠ q in 𝓝 p, 0 < (fderiv ℝ C.chart.symm (C.coordEquiv.symm q)).det :=
      hdet_cd.continuousAt.eventually (lt_mem_nhds hgt)
    refine (hdet_cd.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hev] with q hq
    exact abs_of_pos hq

omit [FiniteDimensional ℝ E] in
private theorem contDiffOn_chartJacFactor (μ : Measure E) [μ.IsAddHaarMeasure]
    (C : LocalSubmersionChart Ω f a) :
    ContDiffOn ℝ ∞ (chartJacFactor μ C) (C.coordEquiv.symm ⁻¹' C.chart.target) := by
  refine ((contDiffOn_const (c := (chartHaarFactor μ C : ℝ))).mul
    (contDiffOn_abs_det_chart_symm C)).congr fun p hp ↦ ?_
  simp [chartJacFactor, indicator_of_mem hp]

omit [FiniteDimensional ℝ E] in
private theorem contDiff_chartPullbackWeight (μ : Measure E) [μ.IsAddHaarMeasure]
    (C : LocalSubmersionChart Ω f a) {K : Set E} (hK : IsCompact K) (hKsrc : K ⊆ C.chart.source)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : Function.support ψ ⊆ K) :
    ContDiff ℝ ∞ (chartPullbackWeight μ C ψ) := by
  let L : Set (ℝ × C.kerType) := C.coordEquiv '' (C.chart '' K)
  have hL : IsCompact L :=
    (hK.image_of_continuousOn (C.chart.continuousOn.mono hKsrc)).image C.coordEquiv.continuous
  have hLtgt : L ⊆ C.coordEquiv.symm ⁻¹' C.chart.target := by
    rintro _ ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    simp only [mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    exact C.chart.map_source (hKsrc hx)
  have hWopen : IsOpen (C.coordEquiv.symm ⁻¹' C.chart.target) :=
    C.chart.open_target.preimage C.coordEquiv.symm.continuous
  refine contDiff_iff_contDiffAt.2 fun p ↦ ?_
  by_cases hp : p ∈ C.coordEquiv.symm ⁻¹' C.chart.target
  · have hψ_comp : ContDiffAt ℝ ∞ (fun q ↦ ψ (C.chart.symm (C.coordEquiv.symm q))) p :=
      hψ.contDiffAt.comp p
        ((C.contDiffOn_symm.contDiffAt (C.chart.open_target.mem_nhds hp)).comp p
          C.coordEquiv.symm.contDiff.contDiffAt)
    have hjac_at : ContDiffAt ℝ ∞ (chartJacFactor μ C) p :=
      (contDiffOn_chartJacFactor μ C).contDiffAt (hWopen.mem_nhds hp)
    exact hjac_at.mul hψ_comp
  · have hpL : p ∉ L := fun h ↦ hp (hLtgt h)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hpL] with q hq
    exact Function.notMem_support.1 fun h ↦
      hq (support_chartPullbackWeight_subset μ C hsupp h)

private def chartFiberIntegral (μ : Measure E) [μ.IsAddHaarMeasure]
    (C : LocalSubmersionChart Ω f a) (ψ : E → ℝ) (t : ℝ) : ℝ :=
  ∫ z : C.kerType, chartPullbackWeight μ C ψ (t, z) ∂(chartKerMeasure C)

omit [FiniteDimensional ℝ E] in
private theorem support_chartFiberIntegral_subset (μ : Measure E) [μ.IsAddHaarMeasure]
    (C : LocalSubmersionChart Ω f a) {K : Set E} (hKsrc : K ⊆ C.chart.source)
    {ψ : E → ℝ} (hsupp : Function.support ψ ⊆ K) :
    Function.support (chartFiberIntegral μ C ψ) ⊆ f '' K := by
  intro t ht
  rw [Function.mem_support] at ht
  have hex : ∃ z : C.kerType, chartPullbackWeight μ C ψ (t, z) ≠ 0 := by
    by_contra! h0
    exact ht (by simp [chartFiberIntegral, h0])
  obtain ⟨z, hz⟩ := hex
  obtain ⟨y, ⟨x, hxK, rfl⟩, hy⟩ := support_chartPullbackWeight_subset μ C hsupp hz
  refine ⟨x, hxK, ?_⟩
  have hfst := congrArg Prod.fst hy
  dsimp only at hfst
  rw [← hfst]
  exact (C.fst_coordEquiv_chart x (hKsrc hxK)).symm

omit [FiniteDimensional ℝ E] in
private theorem contDiff_and_iteratedFDeriv_chartFiberIntegral (μ : Measure E)
    [μ.IsAddHaarMeasure] (C : LocalSubmersionChart Ω f a) {K : Set E} (hK : IsCompact K)
    (hKsrc : K ⊆ C.chart.source) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : Function.support ψ ⊆ K) :
    ContDiff ℝ ∞ (chartFiberIntegral μ C ψ) ∧
      ∀ (k : ℕ) (t : ℝ),
        ‖iteratedFDeriv ℝ k (chartFiberIntegral μ C ψ) t‖ ≤
          (chartKerMeasure C).real (Prod.snd '' (C.coordEquiv '' (C.chart '' K))) *
            ⨆ z : Prod.snd '' (C.coordEquiv '' (C.chart '' K)),
              ‖iteratedFDeriv ℝ k (chartPullbackWeight μ C ψ) (t, z.1)‖ := by
  let L : Set (ℝ × C.kerType) := C.coordEquiv '' (C.chart '' K)
  have hL : IsCompact L :=
    (hK.image_of_continuousOn (C.chart.continuousOn.mono hKsrc)).image C.coordEquiv.continuous
  let K₂ : Set C.kerType := Prod.snd '' L
  have hK₂ : IsCompact K₂ := hL.image continuous_snd
  have hw_cd : ContDiff ℝ ∞ (chartPullbackWeight μ C ψ) :=
    contDiff_chartPullbackWeight μ C hK hKsrc hψ hsupp
  have hvanish : ∀ (t : ℝ) (z : C.kerType), z ∉ K₂ → chartPullbackWeight μ C ψ (t, z) = 0 := by
    intro t z hz
    refine Function.notMem_support.1 fun hp ↦ hz ?_
    exact ⟨(t, z), support_chartPullbackWeight_subset μ C hsupp hp, rfl⟩
  let gSub : K₂ → ℝ → ℝ := fun z s ↦ chartPullbackWeight μ C ψ (s, z.1)
  have hint_eq : ∀ t : ℝ, chartFiberIntegral μ C ψ t =
      ∫ z : K₂, gSub z t ∂((chartKerMeasure C).comap Subtype.val) := by
    intro t
    rw [integral_subtype_comap hK₂.isClosed.measurableSet
      (fun z ↦ chartPullbackWeight μ C ψ (t, z))]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (hvanish t)).symm
  have : CompactSpace K₂ := isCompact_iff_compactSpace.mp hK₂
  have hfin : IsFiniteMeasure ((chartKerMeasure C).comap (Subtype.val : K₂ → C.kerType)) := by
    constructor
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦ hK₂.isClosed.measurableSet.subtype_image hs) _ MeasurableSet.univ,
      Subtype.coe_image_univ]
    exact hK₂.measure_lt_top
  have hgSub_cd : ∀ z : K₂, ContDiffOn ℝ ∞ (gSub z) univ := fun z ↦
    (hw_cd.comp (contDiff_id.prodMk contDiff_const)).contDiffOn
  have hjets : ∀ k : ℕ, ContinuousOn
      (fun p : K₂ × ℝ ↦ iteratedFDeriv ℝ k (gSub p.1) p.2) (univ ×ˢ univ) := by
    intro k
    have hc := continuous_iteratedFDeriv_fst_of_joint k hw_cd
    exact (hc.comp (continuous_subtype_val.prodMap continuous_id)).continuousOn
  have hcd_sub : ContDiff ℝ ∞
      (fun t ↦ ∫ z : K₂, gSub z t ∂((chartKerMeasure C).comap Subtype.val)) :=
    contDiffOn_univ.1 <|
      TauCeti.contDiffOn_integral_of_continuous_jets
        (μ := (chartKerMeasure C).comap Subtype.val) isOpen_univ hgSub_cd hjets
  have hfun_eq : chartFiberIntegral μ C ψ =
      fun t ↦ ∫ z : K₂, gSub z t ∂((chartKerMeasure C).comap Subtype.val) := funext hint_eq
  refine ⟨hfun_eq ▸ hcd_sub, fun k t ↦ ?_⟩
  rw [hfun_eq,
    TauCeti.iteratedFDeriv_integral_of_continuous_jets
      (μ := (chartKerMeasure C).comap Subtype.val) isOpen_univ hgSub_cd hjets k (mem_univ t)]
  have hmeas_univ : ((chartKerMeasure C).comap (Subtype.val : K₂ → C.kerType)).real univ =
      (chartKerMeasure C).real K₂ := by
    simp only [Measure.real, Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦ hK₂.isClosed.measurableSet.subtype_image hs) _ MeasurableSet.univ,
      Subtype.coe_image_univ]
  have hbdd : BddAbove (range fun z : K₂ ↦
      ‖iteratedFDeriv ℝ k (chartPullbackWeight μ C ψ) (t, z.1)‖) := by
    rw [← image_univ]
    exact (isCompact_univ.image
      ((hw_cd.continuous_iteratedFDeriv (m := k) (by simp)).norm.comp
        (continuous_const.prodMk continuous_subtype_val))).bddAbove
  have hbound : ∀ z : K₂, ‖iteratedFDeriv ℝ k (gSub z) t‖ ≤
      ⨆ w : K₂, ‖iteratedFDeriv ℝ k (chartPullbackWeight μ C ψ) (t, w.1)‖ := fun z ↦
    (norm_iteratedFDeriv_fst_le k hw_cd t z.1).trans (le_ciSup hbdd z)
  calc ‖∫ z : K₂, iteratedFDeriv ℝ k (gSub z) t
        ∂((chartKerMeasure C).comap Subtype.val)‖
      ≤ ((chartKerMeasure C).comap (Subtype.val : K₂ → C.kerType)).real univ *
          ⨆ w : K₂, ‖iteratedFDeriv ℝ k (chartPullbackWeight μ C ψ) (t, w.1)‖ :=
        (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hbound)).trans_eq
          (mul_comm _ _)
    _ = (chartKerMeasure C).real K₂ *
          ⨆ w : K₂, ‖iteratedFDeriv ℝ k (chartPullbackWeight μ C ψ) (t, w.1)‖ := by
        rw [hmeas_univ]

private theorem integrable_and_integral_chartFiberIntegral
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (C : LocalSubmersionChart Ω f a) {K : Set E} (hK : IsCompact K)
    (hKsrc : K ⊆ C.chart.source) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : Function.support ψ ⊆ K) {u : ℝ → F}
    (hu : IntegrableOn u (f '' K) volume) (hfK : ContinuousOn f K) :
    Integrable (fun x ↦ ψ x • u (f x)) μ ∧
      Integrable (fun t ↦ chartFiberIntegral μ C ψ t • u t) volume ∧
      ∫ x, ψ x • u (f x) ∂μ = ∫ t, chartFiberIntegral μ C ψ t • u t := by
  let L : Set (ℝ × C.kerType) := C.coordEquiv '' (C.chart '' K)
  have hL : IsCompact L :=
    (hK.image_of_continuousOn (C.chart.continuousOn.mono hKsrc)).image C.coordEquiv.continuous
  let K₁ : Set ℝ := f '' K
  have hK₁ : IsCompact K₁ := hK.image_of_continuousOn hfK
  let K₂ : Set C.kerType := Prod.snd '' L
  have hK₂ : IsCompact K₂ := hL.image continuous_snd
  have hLsub : L ⊆ K₁ ×ˢ K₂ := by
    rintro p ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨⟨x, hx, ?_⟩, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩⟩
    exact (C.fst_coordEquiv_chart x (hKsrc hx)).symm
  let w : ℝ × C.kerType → ℝ := chartPullbackWeight μ C ψ
  have hw_cd : ContDiff ℝ ∞ w := contDiff_chartPullbackWeight μ C hK hKsrc hψ hsupp
  have hw_supp : Function.support w ⊆ L := support_chartPullbackWeight_subset μ C hsupp
  let u₁ : ℝ → F := K₁.indicator u
  have hu₁ : Integrable u₁ volume := hu.integrable_indicator hK₁.isClosed.measurableSet
  have hwu_eq : ∀ p : ℝ × C.kerType, w p • u p.1 = w p • u₁ p.1 := by
    intro p
    by_cases hp : p ∈ L
    · simp [u₁, indicator_of_mem (hLsub hp).1]
    · have hw0 : w p = 0 := Function.notMem_support.1 fun h ↦ hp (hw_supp h)
      simp [hw0]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ p ∈ L, ‖w p‖ ≤ M :=
    hL.exists_bound_of_continuousOn hw_cd.continuous.continuousOn
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hw_le : ∀ p : ℝ × C.kerType, ‖w p‖ ≤ M₀ := by
    intro p
    by_cases hp : p ∈ L
    · exact (hM p hp).trans (le_max_left M 0)
    · have hw0 : w p = 0 := Function.notMem_support.1 fun h ↦ hp (hw_supp h)
      simpa [hw0] using hM₀_nn
  let g₂ : C.kerType → ℝ := K₂.indicator (fun _ ↦ 1)
  have hg₂ : Integrable g₂ (chartKerMeasure C) :=
    (integrableOn_const hK₂.measure_lt_top.ne).integrable_indicator hK₂.isClosed.measurableSet
  let ν : Measure (ℝ × C.kerType) := (volume : Measure ℝ).prod (chartKerMeasure C)
  have hwu_int : Integrable (fun p : ℝ × C.kerType ↦ w p • u p.1) ν := by
    have haes : AEStronglyMeasurable (fun p : ℝ × C.kerType ↦ w p • u₁ p.1) ν :=
      hw_cd.continuous.aestronglyMeasurable.smul hu₁.aestronglyMeasurable.comp_fst
    have hdom : Integrable (fun p : ℝ × C.kerType ↦ (M₀ * ‖u₁ p.1‖) * g₂ p.2) ν :=
      (hu₁.norm.const_mul M₀).mul_prod hg₂
    have hle : ∀ p : ℝ × C.kerType, ‖w p • u₁ p.1‖ ≤ (M₀ * ‖u₁ p.1‖) * g₂ p.2 := by
      intro p
      by_cases hp2 : p.2 ∈ K₂
      · rw [norm_smul]
        simp only [g₂, indicator_of_mem hp2, mul_one]
        exact mul_le_mul_of_nonneg_right (hw_le p) (norm_nonneg _)
      · have hpL : p ∉ L := fun hp ↦ hp2 (hLsub hp).2
        have hw0 : w p = 0 := Function.notMem_support.1 fun h ↦ hpL (hw_supp h)
        simp only [hw0, zero_smul, norm_zero, g₂, indicator_of_notMem hp2, mul_zero, le_refl]
    exact (hdom.mono' haes (Filter.Eventually.of_forall hle)).congr
      (Filter.Eventually.of_forall fun p ↦ (hwu_eq p).symm)
  have hpt : ∀ p : ℝ × C.kerType,
      (chartHaarFactor μ C : ℝ) •
        (C.coordEquiv.symm ⁻¹' C.chart.target).indicator
          (fun q ↦ |(fderiv ℝ C.chart.symm (C.coordEquiv.symm q)).det| •
            (ψ (C.chart.symm (C.coordEquiv.symm q)) •
              u (f (C.chart.symm (C.coordEquiv.symm q))))) p =
        w p • u p.1 := by
    intro p
    by_cases hp : C.coordEquiv.symm p ∈ C.chart.target
    · have hmem : p ∈ C.coordEquiv.symm ⁻¹' C.chart.target := hp
      have hxsrc : C.chart.symm (C.coordEquiv.symm p) ∈ C.chart.source := C.chart.map_target hp
      have hf_eq : f (C.chart.symm (C.coordEquiv.symm p)) = p.1 := by
        rw [← C.fst_coordEquiv_chart _ hxsrc, C.chart.right_inv hp, C.coordEquiv.apply_symm_apply]
      rw [indicator_of_mem hmem, hf_eq]
      simp only [w, chartPullbackWeight, chartJacFactor, indicator_of_mem hmem, smul_smul]
      ring_nf
    · have hnot : p ∉ C.coordEquiv.symm ⁻¹' C.chart.target := hp
      simp [w, chartPullbackWeight, chartJacFactor, indicator_of_notMem hnot]
  let e : E ≃ᵐ (ℝ × C.kerType) := C.coordEquiv.toHomeomorph.toMeasurableEquiv
  have he_coe : (e : E → ℝ × C.kerType) = C.coordEquiv := rfl
  have he_symm : ∀ p : ℝ × C.kerType, e.symm p = C.coordEquiv.symm p := fun _ ↦ rfl
  have hc_pos : (chartHaarFactor μ C : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (chartHaarFactor_pos μ C).ne'
  have hc_ne_top : (chartHaarFactor μ C : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hc_real_ne : (chartHaarFactor μ C : ℝ) ≠ 0 :=
    NNReal.coe_ne_zero.2 (chartHaarFactor_pos μ C).ne'
  let H : E → F := fun y ↦
    |(fderiv ℝ C.chart.symm y).det| • (ψ (C.chart.symm y) • u (f (C.chart.symm y)))
  have hH_int : Integrable (C.chart.target.indicator H) μ := by
    have hscaled : Integrable (fun p ↦ (chartHaarFactor μ C : ℝ) •
        (C.coordEquiv.symm ⁻¹' C.chart.target).indicator (fun q ↦ H (C.coordEquiv.symm q)) p) ν :=
      hwu_int.congr (Filter.Eventually.of_forall fun p ↦ (hpt p).symm)
    have hnu : Integrable (fun p ↦ C.chart.target.indicator H (e.symm p)) ν := by
      refine (integrable_smul_iff hc_real_ne _).1 ?_
      exact hscaled.congr (Filter.Eventually.of_forall fun p ↦ by
        simp only [Pi.smul_apply, H, he_symm]; rfl)
    have hmap_int : Integrable (fun p ↦ C.chart.target.indicator H (e.symm p))
        (μ.map e) := by
      rw [he_coe, map_coordEquiv_eq_smul μ C, integrable_smul_measure hc_pos hc_ne_top]
      exact hnu
    have hcomp : Integrable (C.chart.target.indicator H) (Measure.map e.symm (μ.map e)) :=
      (integrable_map_equiv e.symm (C.chart.target.indicator H)).2 hmap_int
    have hmap_eq : Measure.map e.symm (μ.map e) = μ := by
      rw [Measure.map_map e.symm.measurable e.measurable]
      simp
    rwa [hmap_eq] at hcomp
  have hx_int : Integrable (fun x ↦ ψ x • u (f x)) μ := by
    have hsub_src : Function.support (fun x ↦ ψ x • u (f x)) ⊆ C.chart.source :=
      (Function.support_smul_subset_left ψ (fun x ↦ u (f x))).trans (hsupp.trans hKsrc)
    rw [← integrableOn_iff_integrable_of_support_subset hsub_src]
    have himg : C.chart.symm '' C.chart.target = C.chart.source :=
      C.chart.symm.image_source_eq_target
    rw [← himg]
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ
      C.chart.open_target.measurableSet
      (fun y hy ↦ (C.contDiffOn_symm.contDiffAt
        (C.chart.open_target.mem_nhds hy)).differentiableAt (by simp)
          |>.hasFDerivAt.hasFDerivWithinAt)
      C.chart.symm.injOn]
    exact (integrable_indicator_iff C.chart.open_target.measurableSet).1 hH_int
  have ht_int : Integrable (fun t ↦ chartFiberIntegral μ C ψ t • u t) volume := by
    have hfib_cd := (contDiff_and_iteratedFDeriv_chartFiberIntegral μ C hK hKsrc hψ hsupp).1
    have hfib_supp := support_chartFiberIntegral_subset μ C hKsrc hsupp
    obtain ⟨B, hB⟩ := hK₁.exists_bound_of_continuousOn hfib_cd.continuous.continuousOn
    let B₀ : ℝ := max B 0
    have hB₀_nn : 0 ≤ B₀ := le_max_right B 0
    have haes : AEStronglyMeasurable (fun t ↦ chartFiberIntegral μ C ψ t • u₁ t) volume :=
      hfib_cd.continuous.aestronglyMeasurable.smul hu₁.aestronglyMeasurable
    have hle : ∀ t : ℝ, ‖chartFiberIntegral μ C ψ t • u₁ t‖ ≤ B₀ * ‖u₁ t‖ := by
      intro t
      by_cases ht : t ∈ K₁
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right ((hB t ht).trans (le_max_left B 0)) (norm_nonneg _)
      · have hg0 : chartFiberIntegral μ C ψ t = 0 :=
          Function.notMem_support.1 fun h ↦ ht (hfib_supp h)
        simp [hg0, mul_nonneg hB₀_nn (norm_nonneg _)]
    have heq : ∀ t : ℝ, chartFiberIntegral μ C ψ t • u₁ t = chartFiberIntegral μ C ψ t • u t := by
      intro t
      by_cases ht : t ∈ K₁
      · simp [u₁, indicator_of_mem ht]
      · have hg0 : chartFiberIntegral μ C ψ t = 0 :=
          Function.notMem_support.1 fun h ↦ ht (hfib_supp h)
        simp [hg0]
    exact ((hu₁.norm.const_mul B₀).mono' haes (Filter.Eventually.of_forall hle)).congr
      (Filter.Eventually.of_forall heq)
  refine ⟨hx_int, ht_int, ?_⟩
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF]
  have hs_zero : ∀ x ∉ C.chart.source, ψ x • u (f x) = 0 := by
    intro x hx
    have hxK : x ∉ K := fun h ↦ hx (hKsrc h)
    have hψ0 : ψ x = 0 := Function.notMem_support.1 fun h ↦ hxK (hsupp h)
    simp [hψ0]
  calc ∫ x, ψ x • u (f x) ∂μ
      = ∫ x in C.chart.source, ψ x • u (f x) ∂μ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hs_zero).symm
    _ = ∫ y in C.chart.target, H y ∂μ :=
        integral_target_eq_integral_abs_det_fderiv_smul μ
          (f := C.chart.symm)
          (fun y hy ↦ (C.contDiffOn_symm.contDiffAt
            (C.chart.open_target.mem_nhds hy)).differentiableAt (by simp) |>.hasFDerivAt)
          (fun x ↦ ψ x • u (f x))
    _ = ∫ y, C.chart.target.indicator H y ∂μ :=
        (integral_indicator C.chart.open_target.measurableSet).symm
    _ = ∫ p, C.chart.target.indicator H (C.coordEquiv.symm p) ∂(μ.map e) := by
        rw [integral_map_equiv e (fun p ↦ C.chart.target.indicator H (C.coordEquiv.symm p))]
        simp only [he_coe, C.coordEquiv.symm_apply_apply]
    _ = (chartHaarFactor μ C : ℝ) •
          ∫ p, (C.coordEquiv.symm ⁻¹' C.chart.target).indicator
            (fun q ↦ H (C.coordEquiv.symm q)) p ∂ν := by
        rw [he_coe, map_coordEquiv_eq_smul μ C, integral_smul_measure]
        simp only [ENNReal.coe_toReal]
        rw [show (fun x ↦ C.chart.target.indicator H (C.coordEquiv.symm x)) =
            (C.coordEquiv.symm ⁻¹' C.chart.target).indicator (fun q ↦ H (C.coordEquiv.symm q))
          from funext fun p ↦
            (Set.indicator_comp_right C.coordEquiv.symm (s := C.chart.target) (g := H)).symm]
    _ = ∫ p, w p • u p.1 ∂ν := by
        rw [← integral_smul]
        exact integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∫ t, ∫ z : C.kerType, w (t, z) • u t ∂(chartKerMeasure C) :=
        integral_prod _ hwu_int
    _ = ∫ t, chartFiberIntegral μ C ψ t • u t := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        exact integral_smul_const (μ := chartKerMeasure C) (fun z ↦ w (t, z)) (u t)

private theorem locallyIntegrableOn_comp_submersion_aux
    {F : Type*} [NormedAddCommGroup F]
    {Ω : Set E} {Ω' : Set ℝ} {u : ℝ → F}
    (hu : LocallyIntegrableOn u Ω' volume) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hΩ : IsOpen Ω) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) :
    LocallyIntegrableOn (fun x ↦ u (f x)) Ω μ := by
  let Ωo : Opens E := ⟨Ω, hΩ⟩
  intro a ha
  let C := mkLocalSubmersionChart (Ω := Ωo) hf ha (hsub a ha)
  let ν : Measure (ℝ × C.kerType) := (volume : Measure ℝ).prod (chartKerMeasure C)
  have hw : LocallyIntegrableOn (fun p : ℝ × C.kerType ↦ u p.1) (Prod.fst ⁻¹' Ω') ν := by
    rintro ⟨t, z⟩ htz
    obtain ⟨S, hS_mem, hS_int⟩ := hu t htz
    obtain ⟨K₂, hK₂_comp, hK₂_mem⟩ := exists_compact_mem_nhds z
    have hfin : IsFiniteMeasure ((chartKerMeasure C).restrict K₂) :=
      ⟨by simpa using hK₂_comp.measure_lt_top⟩
    have hint : IntegrableOn (fun p : ℝ × C.kerType ↦ u p.1) (S ×ˢ K₂) ν := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact hS_int.integrable.comp_fst ((chartKerMeasure C).restrict K₂)
    have hnhds : S ×ˢ K₂ ∈ 𝓝[Prod.fst ⁻¹' Ω'] (t, z) := by
      have hprod : Prod.fst ⁻¹' Ω' = Ω' ×ˢ (univ : Set C.kerType) := by ext p; simp
      rw [hprod, nhdsWithin_prod_eq, nhdsWithin_univ]
      exact Filter.prod_mem_prod hS_mem hK₂_mem
    exact ⟨S ×ˢ K₂, hnhds, hint⟩
  let V : Set E := C.coordEquiv ⁻¹' (Prod.fst ⁻¹' Ω')
  have hV_loc : LocallyIntegrableOn (fun y ↦ u (C.coordEquiv y).1) V μ := by
    intro x hx
    obtain ⟨T, hT_mem, hT_int⟩ := hw (C.coordEquiv x) hx
    have hT_map : IntegrableOn (fun p : ℝ × C.kerType ↦ u p.1) T (μ.map C.coordEquiv) := by
      rw [IntegrableOn, map_coordEquiv_eq_smul μ C, Measure.restrict_smul]
      exact hT_int.smul_measure ENNReal.coe_ne_top
    let e : E ≃ᵐ (ℝ × C.kerType) := C.coordEquiv.toHomeomorph.toMeasurableEquiv
    have hT_pre : IntegrableOn (fun y ↦ u (C.coordEquiv y).1) (C.coordEquiv ⁻¹' T) μ := by
      rw [IntegrableOn] at hT_map ⊢
      exact (integrableOn_map_equiv e).1 hT_map
    have hpre_mem : C.coordEquiv ⁻¹' T ∈ 𝓝[V] x :=
      (C.coordEquiv.continuous.continuousWithinAt.tendsto_nhdsWithin
        (fun _ hy ↦ hy)) hT_mem
    exact ⟨C.coordEquiv ⁻¹' T, hpre_mem, hT_pre⟩
  have hmaps_C : MapsTo C.chart C.chart.source V := by
    intro x hx
    change (C.coordEquiv (C.chart x)).1 ∈ Ω'
    rw [C.fst_coordEquiv_chart x hx]
    exact hmaps (C.source_subset hx)
  have hchart_loc : LocallyIntegrableOn (fun x ↦ u (C.coordEquiv (C.chart x)).1)
      C.chart.source μ :=
    hV_loc.comp_contDiffOn_diffeo C.chart.open_source (C.contDiffOn_chart.of_le (by simp))
      C.chart.injOn (fun x hx ↦ C.det_chart_ne_zero hx) hmaps_C
  have hcongr : (fun x ↦ u (C.coordEquiv (C.chart x)).1) =ᵐ[μ.restrict C.chart.source]
      fun x ↦ u (f x) := by
    rw [EventuallyEq, ae_restrict_iff' C.chart.open_source.measurableSet]
    exact Filter.Eventually.of_forall fun x hx ↦ by rw [C.fst_coordEquiv_chart x hx]
  obtain ⟨S, hS_mem, hS_int⟩ := (hchart_loc.congr hcongr) a C.mem_source
  rw [C.chart.open_source.nhdsWithin_eq C.mem_source] at hS_mem
  rw [hΩ.nhdsWithin_eq ha]
  exact ⟨S, hS_mem, hS_int⟩

omit [FiniteDimensional ℝ E] in
private theorem chartFiberIntegral_seminorm_bound (μ : Measure E) [μ.IsAddHaarMeasure]
    (C : LocalSubmersionChart Ω f a) (K₀ : Compacts E)
    (η : E → ℝ) (hη_cd : ContDiff ℝ ∞ η) (hη_hc : HasCompactSupport η)
    (hη_supp : tsupport η ⊆ C.chart.source) (k : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (φ : 𝓓_{K₀}(E, ℝ)) (t : ℝ),
      ‖iteratedFDeriv ℝ k (chartFiberIntegral μ C (fun x ↦ η x * φ x)) t‖ ≤
        C₀ * ((Finset.Iic k).sup fun m ↦ N[ℝ]_{K₀, ⊤, m}) φ := by
  let K : Set E := (K₀ : Set E) ∩ tsupport η
  have hK : IsCompact K := K₀.isCompact.inter_right (isClosed_tsupport η)
  have hKsrc : K ⊆ C.chart.source := inter_subset_right.trans hη_supp
  let W : Set (ℝ × C.kerType) := C.coordEquiv.symm ⁻¹' C.chart.target
  have hW : IsOpen W := C.chart.open_target.preimage C.coordEquiv.symm.continuous
  let L : Set (ℝ × C.kerType) := C.coordEquiv '' (C.chart '' K)
  have hL : IsCompact L :=
    (hK.image_of_continuousOn (C.chart.continuousOn.mono hKsrc)).image C.coordEquiv.continuous
  have hLsub : L ⊆ W := by
    rintro _ ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    simp only [W, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    exact C.chart.map_source (hKsrc hx)
  let K₂ : Set C.kerType := Prod.snd '' L
  let g : ℝ × C.kerType → E := fun p ↦ C.chart.symm (C.coordEquiv.symm p)
  have hg_cd : ContDiffOn ℝ k g W :=
    (C.contDiffOn_symm.comp C.coordEquiv.symm.contDiff.contDiffOn
      (mapsTo_preimage _ _)).of_le (by simp)
  let w₀ : ℝ × C.kerType → ℝ := chartPullbackWeight μ C η
  have hw₀_cd : ContDiff ℝ ∞ w₀ :=
    contDiff_chartPullbackWeight μ C hη_hc.isCompact hη_supp hη_cd subset_closure
  let Lop : (ℝ × C.kerType) → ℝ →L[ℝ] ℝ := fun p ↦ ContinuousLinearMap.mul ℝ ℝ (w₀ p)
  have hLop_cd : ContDiffOn ℝ k Lop W :=
    (((ContinuousLinearMap.mul ℝ ℝ).contDiff.comp hw₀_cd).of_le (by simp)).contDiffOn
  obtain ⟨C₁, hC₁⟩ := hLop_cd.exists_norm_iteratedFDerivWithin_clm_apply_comp_le hg_cd
    hW.uniqueDiffOn uniqueDiffOn_univ (mapsTo_univ _ _) hL hLsub
  refine ⟨(chartKerMeasure C).real K₂ * max C₁ 0,
    mul_nonneg ENNReal.toReal_nonneg (le_max_right C₁ 0), fun φ t ↦ ?_⟩
  let ψ : E → ℝ := fun x ↦ η x * φ x
  have hψ_cd : ContDiff ℝ ∞ ψ := hη_cd.mul φ.contDiff
  have hψ_supp : Function.support ψ ⊆ K := fun x hx ↦
    ⟨φ.support_subset (Function.support_mul_subset_right η φ hx),
      subset_tsupport η (Function.support_mul_subset_left η φ hx)⟩
  have hfib := (contDiff_and_iteratedFDeriv_chartFiberIntegral μ C hK hKsrc hψ_cd hψ_supp).2 k t
  change ‖iteratedFDeriv ℝ k (chartFiberIntegral μ C ψ) t‖ ≤
    (chartKerMeasure C).real K₂ * ⨆ z : K₂,
      ‖iteratedFDeriv ℝ k (chartPullbackWeight μ C ψ) (t, z.1)‖ at hfib
  let δ : ℝ := ((Finset.Iic k).sup fun m ↦ N[ℝ]_{K₀, ⊤, m}) φ
  have hδ_nn : 0 ≤ δ := apply_nonneg _ φ
  have hcomp_eq : chartPullbackWeight μ C ψ = fun y ↦ Lop y (φ (g y)) := by
    funext y
    simp only [Lop, ContinuousLinearMap.mul_apply', w₀, chartPullbackWeight, ψ, g]
    ring
  have hpt_bound : ∀ z : K₂,
      ‖iteratedFDeriv ℝ k (chartPullbackWeight μ C ψ) (t, z.1)‖ ≤ max C₁ 0 * δ := by
    intro z
    by_cases hzL : (t, z.1) ∈ L
    · have hδ_hyp : ∀ i ≤ k, ∀ p ∈ L,
          ‖iteratedFDerivWithin ℝ i (φ : E → ℝ) univ (g p)‖ ≤ δ := by
        intro i hi _ _
        rw [iteratedFDerivWithin_univ]
        exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ (by simp)).trans
          (Seminorm.le_finset_sup_apply (Finset.mem_Iic.2 hi))
      have hW_eq : iteratedFDeriv ℝ k (chartPullbackWeight μ C ψ) (t, z.1) =
          iteratedFDerivWithin ℝ k (fun y ↦ Lop y (φ (g y))) W (t, z.1) := by
        rw [hcomp_eq, iteratedFDerivWithin_of_isOpen k hW (hLsub hzL)]
      rw [hW_eq]
      exact (hC₁ φ (φ.contDiff.of_le (by simp)).contDiffOn δ hδ_hyp (t, z.1) hzL).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hδ_nn)
    · have hev : chartPullbackWeight μ C ψ =ᶠ[𝓝 (t, z.1)] fun _ ↦ (0 : ℝ) := by
        refine Filter.eventuallyEq_of_mem (hL.isClosed.isOpen_compl.mem_nhds hzL) fun q hq ↦ ?_
        exact Function.notMem_support.1 fun h ↦
          hq (support_chartPullbackWeight_subset μ C hψ_supp h)
      have h0 : iteratedFDeriv ℝ k (chartPullbackWeight μ C ψ) (t, z.1) = 0 := by
        rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply]
      rw [h0, norm_zero]
      exact mul_nonneg (le_max_right C₁ 0) hδ_nn
  by_cases hne : Nonempty K₂
  · exact hfib.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ciSup_le hpt_bound) ENNReal.toReal_nonneg)
  · rw [not_nonempty_iff] at hne
    rw [Real.iSup_of_isEmpty, mul_zero] at hfib
    exact hfib.trans (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (le_max_right C₁ 0)) hδ_nn)

end ChartFiber

end LocalChart

/-! ### Global test-function pushforward and Fubini-coarea pairing -/

section GlobalPushforward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {Ω' : Opens ℝ}

private theorem eq_of_integral_contDiff_smul_eq {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (h : ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u → ∫ t, g₁ t * u t = ∫ t, g₂ t * u t) :
    g₁ = g₂ := by
  have hloc : LocallyIntegrable (g₁ - g₂) volume := (hg₁.sub hg₂).locallyIntegrable
  have hint1 : ∀ (u : ℝ → ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
      Integrable (fun t ↦ u t * g₁ t) volume := fun u hu hcu ↦
    (hu.continuous.mul hg₁).integrable_of_hasCompactSupport hcu.mul_right
  have hint2 : ∀ (u : ℝ → ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
      Integrable (fun t ↦ u t * g₂ t) volume := fun u hu hcu ↦
    (hu.continuous.mul hg₂).integrable_of_hasCompactSupport hcu.mul_right
  have hae : ∀ᵐ t ∂volume, (g₁ - g₂) t = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun u hu hcu ↦ ?_
    simp_rw [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub (hint1 u hu hcu) (hint2 u hu hcu), sub_eq_zero]
    simpa only [mul_comm] using h u hu hcu
  exact (hg₁.ae_eq_iff_eq volume hg₂).1 (hae.mono fun t ht ↦ sub_eq_zero.1 ht)

omit [FiniteDimensional ℝ E] in
private theorem integrable_test_mul_comp (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (ψ : 𝓓(Ω, ℝ)) {u : ℝ → ℝ} (hu : Continuous u) :
    Integrable (fun x ↦ ψ x * u (f x)) μ := by
  have hcont : ContinuousOn (fun x ↦ ψ x * u (f x)) (tsupport (ψ : E → ℝ)) :=
    ψ.continuous.continuousOn.mul (hu.comp_continuousOn (hf.continuousOn.mono ψ.tsupport_subset))
  have hint : IntegrableOn (fun x ↦ ψ x * u (f x)) (tsupport (ψ : E → ℝ)) μ :=
    hcont.integrableOn_compact ψ.hasCompactSupport
  have hsupp : Function.support (fun x ↦ ψ x * u (f x)) ⊆ tsupport (ψ : E → ℝ) :=
    (Function.support_mul_subset_left _ _).trans subset_closure
  exact (integrableOn_iff_integrable_of_support_subset hsupp).1 hint

private noncomputable def chartFiberSum (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (C : (a : Ω) → LocalSubmersionChart Ω f a.1)
    {s : Finset Ω} (ψ : s → 𝓓(Ω, ℝ))
    (hψ_supp : ∀ i : s, tsupport (ψ i : E → ℝ) ⊆ (C i.1).chart.source)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hψ_tsupp : ∀ i : s, tsupport (ψ i : E → ℝ) ⊆ K) : 𝓓(Ω', ℝ) :=
  let gFun : ℝ → ℝ := fun t ↦ ∑ i : s, chartFiberIntegral μ (C i.1) (ψ i) t
  have hcd_i : ∀ i : s, ContDiff ℝ ∞ (chartFiberIntegral μ (C i.1) (ψ i)) := fun i ↦
    (contDiff_and_iteratedFDeriv_chartFiberIntegral μ (C i.1) (ψ i).hasCompactSupport
      (hψ_supp i) (ψ i).contDiff subset_closure).1
  have hgFun_supp : Function.support gFun ⊆ f '' K := by
    intro t ht
    rw [Function.mem_support] at ht
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    exact ((support_chartFiberIntegral_subset μ (C i.1) (hψ_supp i) subset_closure).trans
      (image_mono (hψ_tsupp i))) (Function.mem_support.2 hi)
  have hKf : IsCompact (f '' K) := hK.image_of_continuousOn (hf.continuousOn.mono hKΩ)
  have hgFun_tsupp : tsupport gFun ⊆ f '' K := closure_minimal hgFun_supp hKf.isClosed
  ⟨gFun, ContDiff.sum fun i _ ↦ hcd_i i,
    HasCompactSupport.of_support_subset_isCompact hKf hgFun_supp,
    hgFun_tsupp.trans ((image_mono hKΩ).trans hmaps.image_subset)⟩

omit [FiniteDimensional ℝ E] in
private theorem coe_chartFiberSum (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (C : (a : Ω) → LocalSubmersionChart Ω f a.1)
    {s : Finset Ω} (ψ : s → 𝓓(Ω, ℝ))
    (hψ_supp : ∀ i : s, tsupport (ψ i : E → ℝ) ⊆ (C i.1).chart.source)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hψ_tsupp : ∀ i : s, tsupport (ψ i : E → ℝ) ⊆ K) :
    (chartFiberSum μ hf hmaps C ψ hψ_supp hK hKΩ hψ_tsupp : ℝ → ℝ) =
      fun t ↦ ∑ i : s, chartFiberIntegral μ (C i.1) (ψ i) t :=
  rfl

omit [FiniteDimensional ℝ E] in
private theorem tsupport_chartFiberSum_subset (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (C : (a : Ω) → LocalSubmersionChart Ω f a.1)
    {s : Finset Ω} (ψ : s → 𝓓(Ω, ℝ))
    (hψ_supp : ∀ i : s, tsupport (ψ i : E → ℝ) ⊆ (C i.1).chart.source)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hψ_tsupp : ∀ i : s, tsupport (ψ i : E → ℝ) ⊆ K) :
    tsupport (chartFiberSum μ hf hmaps C ψ hψ_supp hK hKΩ hψ_tsupp : ℝ → ℝ) ⊆ f '' K := by
  refine closure_minimal ?_ (hK.image_of_continuousOn (hf.continuousOn.mono hKΩ)).isClosed
  intro t ht
  rw [coe_chartFiberSum, Function.mem_support] at ht
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  exact ((support_chartFiberIntegral_subset μ (C i.1) (hψ_supp i) subset_closure).trans
    (image_mono (hψ_tsupp i))) (Function.mem_support.2 hi)

private theorem chartFiberSum_integral_eq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (φ : 𝓓(Ω, ℝ)) (C : (a : Ω) → LocalSubmersionChart Ω f a.1)
    {s : Finset Ω} (ψ : s → 𝓓(Ω, ℝ))
    (hψ_supp : ∀ i : s, tsupport (ψ i : E → ℝ) ⊆ (C i.1).chart.source)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hψ_tsupp : ∀ i : s, tsupport (ψ i : E → ℝ) ⊆ K)
    (hψ_sum : ∀ x : E, ∑ i : s, ψ i x = φ x)
    {u : ℝ → F} (hu : LocallyIntegrableOn u Ω' volume) :
    ∫ x, φ x • u (f x) ∂μ =
      ∫ t, chartFiberSum μ hf hmaps C ψ hψ_supp hK hKΩ hψ_tsupp t • u t := by
  have hi_u : ∀ i : s,
      Integrable (fun x ↦ ψ i x • u (f x)) μ ∧
        Integrable (fun t ↦ chartFiberIntegral μ (C i.1) (ψ i) t • u t) volume ∧
        ∫ x, ψ i x • u (f x) ∂μ = ∫ t, chartFiberIntegral μ (C i.1) (ψ i) t • u t := by
    intro i
    have hfKi : ContinuousOn f (tsupport (ψ i : E → ℝ)) :=
      hf.continuousOn.mono (ψ i).tsupport_subset
    have hKi : IsCompact (f '' tsupport (ψ i : E → ℝ)) :=
      (ψ i).hasCompactSupport.image_of_continuousOn hfKi
    have huKi : IntegrableOn u (f '' tsupport (ψ i : E → ℝ)) volume :=
      hu.integrableOn_compact_subset ((image_mono (ψ i).tsupport_subset).trans hmaps.image_subset)
        hKi
    exact integrable_and_integral_chartFiberIntegral μ (C i.1) (ψ i).hasCompactSupport
      (hψ_supp i) (ψ i).contDiff subset_closure huKi hfKi
  have hsum_x : (fun x ↦ φ x • u (f x)) = fun x ↦ ∑ i : s, ψ i x • u (f x) := by
    funext x
    rw [← hψ_sum x, Finset.sum_smul]
  have hsum_t : (fun t ↦ chartFiberSum μ hf hmaps C ψ hψ_supp hK hKΩ hψ_tsupp t • u t) =
      fun t ↦ ∑ i : s, chartFiberIntegral μ (C i.1) (ψ i) t • u t := by
    funext t
    rw [coe_chartFiberSum]
    change (∑ i : s, chartFiberIntegral μ (C i.1) (ψ i) t) • u t = _
    rw [Finset.sum_smul]
  rw [hsum_x, hsum_t, integral_finsetSum _ fun i _ ↦ (hi_u i).1,
    integral_finsetSum _ fun i _ ↦ (hi_u i).2.1]
  exact Finset.sum_congr rfl fun i _ ↦ (hi_u i).2.2

private theorem exists_subordinate_chart_sum {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) (φ : 𝓓(Ω, ℝ)) :
    ∃ (C : (a : Ω) → LocalSubmersionChart Ω f a.1) (s : Finset Ω) (ψ : s → 𝓓(Ω, ℝ)),
      (∀ i : s, tsupport (ψ i : E → ℝ) ⊆ (C i.1).chart.source) ∧
      (∀ i : s, tsupport (ψ i : E → ℝ) ⊆ tsupport (φ : E → ℝ)) ∧
      (∀ x : E, ∑ i : s, ψ i x = φ x) := by
  classical
  let C (a : Ω) : LocalSubmersionChart Ω f a.1 := mkLocalSubmersionChart hf a.2 (hsub a.1 a.2)
  let U : Ω → Set E := fun a ↦ (C a).chart.source
  have hcover : tsupport (φ : E → ℝ) ⊆ ⋃ a, U a := fun x hx ↦
    mem_iUnion.2 ⟨⟨x, φ.tsupport_subset hx⟩, (C ⟨x, φ.tsupport_subset hx⟩).mem_source⟩
  obtain ⟨s, ψ, hψ_supp, hψ_sum, hψ_norm⟩ :=
    φ.exists_sum_subordinate U (fun a ↦ (C a).chart.open_source) hcover
  refine ⟨C, s, ψ, hψ_supp, fun i ↦ ?_, fun x ↦ ?_⟩
  · refine closure_minimal ?_ isClosed_closure
    intro x hx
    rw [Function.mem_support] at hx
    have hne : φ x ≠ 0 :=
      fun h0 ↦ hx (norm_le_zero_iff.1 ((hψ_norm i x).trans_eq (by rw [h0, norm_zero])))
    exact subset_tsupport _ hne
  · simpa using congrArg (fun ξ : 𝓓(Ω, ℝ) ↦ ξ x) hψ_sum

private theorem exists_localChartDecomp (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) (φ : 𝓓(Ω, ℝ)) :
    ∃ g : 𝓓(Ω', ℝ), (tsupport (g : ℝ → ℝ) ⊆ f '' tsupport (φ : E → ℝ)) ∧
      ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
        ∫ x, φ x * u (f x) ∂μ = ∫ t, g t * u t := by
  obtain ⟨C, s, ψ, hψ_supp, hψ_tsupp, hψ_sum⟩ := exists_subordinate_chart_sum hf hsub φ
  let g := chartFiberSum μ hf hmaps C ψ hψ_supp φ.hasCompactSupport φ.tsupport_subset hψ_tsupp
  refine ⟨g, tsupport_chartFiberSum_subset μ hf hmaps C ψ hψ_supp φ.hasCompactSupport
    φ.tsupport_subset hψ_tsupp, fun u hu _ ↦ ?_⟩
  exact chartFiberSum_integral_eq μ hf hmaps φ C ψ hψ_supp φ.hasCompactSupport
    φ.tsupport_subset hψ_tsupp hψ_sum
    ((hu.continuous.locallyIntegrable (μ := volume)).locallyIntegrableOn Ω')

private def submersionPushforwardFun (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω', ℝ) :=
  (exists_localChartDecomp μ hf hmaps hsub φ).choose

private theorem submersionPushforwardFun_spec (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) (φ : 𝓓(Ω, ℝ)) :
    (tsupport (submersionPushforwardFun μ f hf hmaps hsub φ : ℝ → ℝ) ⊆
        f '' tsupport (φ : E → ℝ)) ∧
      ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
        ∫ x, φ x * u (f x) ∂μ =
          ∫ t, submersionPushforwardFun μ f hf hmaps hsub φ t * u t :=
  (exists_localChartDecomp μ hf hmaps hsub φ).choose_spec

private theorem submersionPushforwardFun_unique (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) (φ : 𝓓(Ω, ℝ)) (g : 𝓓(Ω', ℝ))
    (hg : ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      ∫ t, g t * u t = ∫ x, φ x * u (f x) ∂μ) :
    g = submersionPushforwardFun μ f hf hmaps hsub φ := by
  ext t
  refine congrFun (eq_of_integral_contDiff_smul_eq g.continuous
    (submersionPushforwardFun μ f hf hmaps hsub φ).continuous fun u hu hcu ↦ ?_) t
  rw [hg u hu hcu]
  exact (submersionPushforwardFun_spec μ f hf hmaps hsub φ).2 u hu hcu

private theorem submersionPushforwardFun_add (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) (φ₁ φ₂ : 𝓓(Ω, ℝ)) :
    submersionPushforwardFun μ f hf hmaps hsub (φ₁ + φ₂) =
      submersionPushforwardFun μ f hf hmaps hsub φ₁ +
        submersionPushforwardFun μ f hf hmaps hsub φ₂ := by
  refine (submersionPushforwardFun_unique μ f hf hmaps hsub (φ₁ + φ₂)
    (submersionPushforwardFun μ f hf hmaps hsub φ₁ +
      submersionPushforwardFun μ f hf hmaps hsub φ₂) fun u hu hcu ↦ ?_).symm
  let g₁ := submersionPushforwardFun μ f hf hmaps hsub φ₁
  let g₂ := submersionPushforwardFun μ f hf hmaps hsub φ₂
  have hg₁_int : Integrable (fun t ↦ g₁ t * u t) volume :=
    (g₁.continuous.mul hu.continuous).integrable_of_hasCompactSupport
      g₁.hasCompactSupport.mul_right
  have hg₂_int : Integrable (fun t ↦ g₂ t * u t) volume :=
    (g₂.continuous.mul hu.continuous).integrable_of_hasCompactSupport
      g₂.hasCompactSupport.mul_right
  have h1 : ∫ t, g₁ t * u t = ∫ x, φ₁ x * u (f x) ∂μ :=
    (submersionPushforwardFun_spec μ f hf hmaps hsub φ₁).2 u hu hcu |>.symm
  have h2 : ∫ t, g₂ t * u t = ∫ x, φ₂ x * u (f x) ∂μ :=
    (submersionPushforwardFun_spec μ f hf hmaps hsub φ₂).2 u hu hcu |>.symm
  have hadd_t : (fun t ↦ (g₁ + g₂) t * u t) = fun t ↦ g₁ t * u t + g₂ t * u t := by
    funext t; simp [add_mul]
  have hadd_x : (fun x ↦ (φ₁ + φ₂) x * u (f x)) = fun x ↦ φ₁ x * u (f x) + φ₂ x * u (f x) := by
    funext x; simp [add_mul]
  rw [hadd_t, integral_add hg₁_int hg₂_int, h1, h2, ← integral_add
    (integrable_test_mul_comp μ hf φ₁ hu.continuous)
    (integrable_test_mul_comp μ hf φ₂ hu.continuous), ← hadd_x]

private theorem submersionPushforwardFun_smul (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) (c : ℝ) (φ : 𝓓(Ω, ℝ)) :
    submersionPushforwardFun μ f hf hmaps hsub (c • φ) =
      c • submersionPushforwardFun μ f hf hmaps hsub φ := by
  refine (submersionPushforwardFun_unique μ f hf hmaps hsub (c • φ)
    (c • submersionPushforwardFun μ f hf hmaps hsub φ) fun u hu hcu ↦ ?_).symm
  have hsmul_t : (fun t ↦ (c • submersionPushforwardFun μ f hf hmaps hsub φ) t * u t) =
      fun t ↦ c * (submersionPushforwardFun μ f hf hmaps hsub φ t * u t) := by
    funext t; simp [smul_eq_mul, mul_assoc]
  have hsmul_x : (fun x ↦ (c • φ) x * u (f x)) = fun x ↦ c * (φ x * u (f x)) := by
    funext x; simp [smul_eq_mul, mul_assoc]
  rw [hsmul_t, integral_const_mul,
    ← (submersionPushforwardFun_spec μ f hf hmaps hsub φ).2 u hu hcu, ← integral_const_mul,
    ← hsmul_x]

private theorem continuous_submersionPushforwardFun_comp (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) (K₀ : Compacts E) (hK₀ : (K₀ : Set E) ⊆ Ω) :
    Continuous (submersionPushforwardFun μ f hf hmaps hsub ∘ TestFunction.ofSupportedIn hK₀) := by
  classical
  let C (a : Ω) : LocalSubmersionChart Ω f a.1 := mkLocalSubmersionChart hf a.2 (hsub a.1 a.2)
  let U : Ω → Set E := fun a ↦ (C a).chart.source
  obtain ⟨χ, hχ_eq, -⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞)) K₀.isCompact hK₀
  have hcover : tsupport (χ : E → ℝ) ⊆ ⋃ a, U a := fun x hx ↦
    mem_iUnion.2 ⟨⟨x, χ.tsupport_subset hx⟩, (C ⟨x, χ.tsupport_subset hx⟩).mem_source⟩
  obtain ⟨s, η, hη_supp, hη_sum, -⟩ :=
    χ.exists_sum_subordinate U (fun a ↦ (C a).chart.open_source) hcover
  have hK'c : IsCompact (f '' (K₀ : Set E)) :=
    K₀.isCompact.image_of_continuousOn (hf.continuousOn.mono hK₀)
  let K' : Compacts ℝ := ⟨f '' (K₀ : Set E), hK'c⟩
  have hK'Ω' : (K' : Set ℝ) ⊆ Ω' := (image_mono hK₀).trans hmaps.image_subset
  let Afun : 𝓓_{K₀}(E, ℝ) → ℝ → ℝ :=
    fun φ t ↦ submersionPushforwardFun μ f hf hmaps hsub (TestFunction.ofSupportedIn hK₀ φ) t
  have hA_eq : ∀ φ : 𝓓_{K₀}(E, ℝ),
      Afun φ = fun t ↦ ∑ i : s, chartFiberIntegral μ (C i.1) (fun x ↦ η i x * φ x) t := by
    intro φ
    let ψ : s → 𝓓(Ω, ℝ) := fun i ↦
      ⟨fun x ↦ η i x * φ x, (η i).contDiff.mul φ.contDiff, φ.hasCompactSupport.mul_left,
        (tsupport_mul_subset_right (f := fun x ↦ η i x) (g := fun x ↦ φ x)).trans
          (φ.tsupport_subset.trans hK₀)⟩
    have hψ_supp : ∀ i : s, tsupport (ψ i : E → ℝ) ⊆ U i.1 := fun i ↦
      (tsupport_mul_subset_left (f := fun x ↦ η i x) (g := fun x ↦ φ x)).trans (hη_supp i)
    have hψ_tsupp : ∀ i : s, tsupport (ψ i : E → ℝ) ⊆ K₀ := fun i ↦
      (tsupport_mul_subset_right (f := fun x ↦ η i x) (g := fun x ↦ φ x)).trans
        φ.tsupport_subset
    have hψ_sum : ∀ x : E, ∑ i : s, ψ i x = TestFunction.ofSupportedIn hK₀ φ x := by
      intro x
      simp only [ψ, TestFunction.coe_mk, TestFunction.coe_ofSupportedIn, ← Finset.sum_mul]
      have hχx : ∑ i : s, η i x = χ x := by
        simpa using congrArg (fun ξ : 𝓓(Ω, ℝ) ↦ ξ x) hη_sum
      rw [hχx]
      by_cases hx : x ∈ K₀
      · rw [hχ_eq.self_of_nhdsSet x hx, one_mul]
      · have hφ0 : φ x = 0 := φ.zero_on_compl hx
        rw [hφ0, mul_zero]
    let g := chartFiberSum μ hf hmaps C ψ hψ_supp K₀.isCompact hK₀ hψ_tsupp
    have hg_eq : g = submersionPushforwardFun μ f hf hmaps hsub
        (TestFunction.ofSupportedIn hK₀ φ) := by
      refine submersionPushforwardFun_unique μ f hf hmaps hsub _ g fun u hu _ ↦ ?_
      exact (chartFiberSum_integral_eq μ hf hmaps (TestFunction.ofSupportedIn hK₀ φ) C ψ hψ_supp
        K₀.isCompact hK₀ hψ_tsupp hψ_sum
        ((hu.continuous.locallyIntegrable (μ := volume)).locallyIntegrableOn Ω')).symm
    exact congrArg (fun ξ : 𝓓(Ω', ℝ) ↦ (ξ : ℝ → ℝ)) hg_eq.symm
  have hA_add : ∀ φ₁ φ₂ x, Afun (φ₁ + φ₂) x = Afun φ₁ x + Afun φ₂ x := fun φ₁ φ₂ x ↦ by
    have hof : TestFunction.ofSupportedIn hK₀ (φ₁ + φ₂) =
        TestFunction.ofSupportedIn hK₀ φ₁ + TestFunction.ofSupportedIn hK₀ φ₂ := rfl
    simp only [Afun, hof, submersionPushforwardFun_add, FunLike.coe_add, Pi.add_apply]
  have hA_smul : ∀ (c : ℝ) φ x, Afun (c • φ) x = c • Afun φ x := fun c φ x ↦ by
    have hof : TestFunction.ofSupportedIn hK₀ (c • φ) =
        c • TestFunction.ofSupportedIn hK₀ φ := rfl
    simp only [Afun, hof, submersionPushforwardFun_smul, FunLike.coe_smul, Pi.smul_apply]
  have hA_cd : ∀ φ, ContDiff ℝ (⊤ : ℕ∞) (Afun φ) := fun φ ↦
    (submersionPushforwardFun μ f hf hmaps hsub (TestFunction.ofSupportedIn hK₀ φ)).contDiff
  have hA_supp : ∀ φ, EqOn (Afun φ) 0 (K' : Set ℝ)ᶜ := by
    intro φ t ht
    refine Function.notMem_support.1 fun hmem ↦ ht ?_
    have hsub_t := (submersionPushforwardFun_spec μ f hf hmaps hsub
      (TestFunction.ofSupportedIn hK₀ φ)).1 (subset_tsupport _ hmem)
    exact (image_mono (by simpa using φ.tsupport_subset)) hsub_t
  have hA_bound : ∀ k : ℕ, (k : ℕ∞) ≤ (⊤ : ℕ∞) →
      ∃ (S : Finset ℕ) (M : ℝ), 0 ≤ M ∧ ∀ (φ : 𝓓_{K₀}(E, ℝ)) (t : ℝ), t ∈ K' →
        ‖iteratedFDeriv ℝ k (Afun φ) t‖ ≤ M * (S.sup fun m ↦ N[ℝ]_{K₀, ⊤, m}) φ := by
    intro k _
    have hci : ∀ i : s, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (φ : 𝓓_{K₀}(E, ℝ)) (t : ℝ),
        ‖iteratedFDeriv ℝ k (chartFiberIntegral μ (C i.1) (fun x ↦ η i x * φ x)) t‖ ≤
          C₀ * ((Finset.Iic k).sup fun m ↦ N[ℝ]_{K₀, ⊤, m}) φ := fun i ↦
      chartFiberIntegral_seminorm_bound μ (C i.1) K₀ (η i) (η i).contDiff
        (η i).hasCompactSupport (hη_supp i) k
    choose C₀ hC₀_nn hC₀ using hci
    refine ⟨Finset.Iic k, ∑ i : s, C₀ i, Finset.sum_nonneg fun i _ ↦ hC₀_nn i, fun φ t _ ↦ ?_⟩
    rw [hA_eq φ]
    have hcd_i : ∀ i ∈ (Finset.univ : Finset s),
        ContDiff ℝ (k : ℕ∞ω) (chartFiberIntegral μ (C i.1) (fun x ↦ η i x * φ x)) := by
      intro i _
      have hKi : IsCompact ((K₀ : Set E) ∩ tsupport (η i : E → ℝ)) :=
        K₀.isCompact.inter_right (isClosed_tsupport _)
      have hψ_supp : Function.support (fun x ↦ η i x * φ x) ⊆
          (K₀ : Set E) ∩ tsupport (η i : E → ℝ) := fun x hx ↦
        ⟨φ.support_subset (Function.support_mul_subset_right _ _ hx),
          subset_tsupport _ (Function.support_mul_subset_left _ _ hx)⟩
      exact ((contDiff_and_iteratedFDeriv_chartFiberIntegral μ (C i.1) hKi
        (inter_subset_right.trans (hη_supp i)) ((η i).contDiff.mul φ.contDiff) hψ_supp).1).of_le
        (by simp)
    rw [iteratedFDeriv_sum hcd_i, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ hC₀ i φ t
  let A_lm : 𝓓_{K₀}(E, ℝ) →ₗ[ℝ] 𝓓_{K'}(ℝ, ℝ) :=
    { toFun φ := ⟨Afun φ, hA_cd φ, hA_supp φ⟩
      map_add' φ₁ φ₂ := ContDiffMapSupportedIn.ext (hA_add φ₁ φ₂)
      map_smul' c φ := ContDiffMapSupportedIn.ext (hA_smul c φ) }
  have hA_cont : Continuous A_lm := by
    refine WithSeminorms.continuous_of_isBounded
      (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K₀)
      (ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ K') A_lm (.of_real fun k ↦ ?_)
    obtain ⟨S, M, hM, h⟩ := hA_bound k le_top
    refine ⟨S, M, fun φ ↦ ?_⟩
    exact (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ
      (mul_nonneg hM (apply_nonneg _ _)) k (A_lm φ)).2 fun t ht ↦ h φ t ht
  let A : 𝓓_{K₀}(E, ℝ) →L[ℝ] 𝓓_{K'}(ℝ, ℝ) := ⟨A_lm, hA_cont⟩
  have hcomp : submersionPushforwardFun μ f hf hmaps hsub ∘ TestFunction.ofSupportedIn hK₀ =
      TestFunction.ofSupportedIn hK'Ω' ∘ A := by
    funext φ
    ext t
    rfl
  rw [hcomp]
  exact (TestFunction.continuous_ofSupportedIn hK'Ω').comp A.continuous

/-- Fiber-integration pushforward `𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω', ℝ)` of compactly supported smooth test
functions along a real-valued smooth submersion `f : E → ℝ` on an open subset `Ω ⊆ E` equipped
with an additive Haar measure `μ`. -/
noncomputable def submersionPushforwardCLM (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) :
    𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω', ℝ) :=
  TestFunction.mkCLM ℝ
    (submersionPushforwardFun μ f hf hmaps hsub)
    (submersionPushforwardFun_add μ f hf hmaps hsub)
    (submersionPushforwardFun_smul μ f hf hmaps hsub)
    (continuous_submersionPushforwardFun_comp μ f hf hmaps hsub)

/-- Topological support of the fiber-integration pushforward `submersionPushforwardCLM` lies in
`f '' tsupport φ`. -/
theorem tsupport_submersionPushforwardCLM_subset (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) (φ : 𝓓(Ω, ℝ)) :
    tsupport (submersionPushforwardCLM μ f hf hmaps hsub φ : ℝ → ℝ) ⊆
      f '' tsupport (φ : E → ℝ) :=
  (submersionPushforwardFun_spec μ f hf hmaps hsub φ).1

/-- The fiber-integration pushforward vanishes outside `f '' tsupport φ`. -/
theorem submersionPushforwardCLM_apply_eq_zero_of_notMem_image
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) (φ : 𝓓(Ω, ℝ)) {t : ℝ}
    (ht : t ∉ f '' tsupport (φ : E → ℝ)) :
    submersionPushforwardCLM μ f hf hmaps hsub φ t = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem ↦
    ht (tsupport_submersionPushforwardCLM_subset μ hf hmaps hsub φ hmem)

/-- Uniqueness characterization of `TestFunction.submersionPushforwardCLM`: any test function
`g : 𝓓(Ω', ℝ)` pairing identically with smooth compactly supported functions `u` equals
`submersionPushforwardCLM μ f hf hmaps hsub φ`. -/
theorem eq_submersionPushforwardCLM_of_integral_mul_eq
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) (φ : 𝓓(Ω, ℝ)) (g : 𝓓(Ω', ℝ))
    (hg : ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      ∫ t, g t * u t = ∫ x, φ x * u (f x) ∂μ) :
    g = submersionPushforwardCLM μ f hf hmaps hsub φ :=
  submersionPushforwardFun_unique μ f hf hmaps hsub φ g hg

/-- **Fiber-integration (coarea) identity for locally integrable vector-valued functions**:
for any Banach-space-valued function `u : ℝ → F` locally integrable on `Ω'` with respect to
Lebesgue measure and any test function `φ : 𝓓(Ω, ℝ)`,
`∫ x, φ x • u (f x) ∂μ = ∫ t, submersionPushforwardCLM μ f hf hmaps hsub φ t • u t`. -/
theorem integral_smul_comp_eq_submersionPushforwardCLM
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) {u : ℝ → F}
    (hu : LocallyIntegrableOn u Ω' volume) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, φ x • u (f x) ∂μ =
      ∫ t, submersionPushforwardCLM μ f hf hmaps hsub φ t • u t := by
  obtain ⟨C, s, ψ, hψ_supp, hψ_tsupp, hψ_sum⟩ := exists_subordinate_chart_sum hf hsub φ
  let g := chartFiberSum μ hf hmaps C ψ hψ_supp φ.hasCompactSupport φ.tsupport_subset hψ_tsupp
  have hg_eq : g = submersionPushforwardCLM μ f hf hmaps hsub φ := by
    refine eq_submersionPushforwardCLM_of_integral_mul_eq μ hf hmaps hsub φ g fun v hv _ ↦ ?_
    exact (chartFiberSum_integral_eq μ hf hmaps φ C ψ hψ_supp φ.hasCompactSupport
      φ.tsupport_subset hψ_tsupp hψ_sum
      ((hv.continuous.locallyIntegrable (μ := volume)).locallyIntegrableOn Ω')).symm
  rw [← hg_eq]
  exact chartFiberSum_integral_eq μ hf hmaps φ C ψ hψ_supp φ.hasCompactSupport
    φ.tsupport_subset hψ_tsupp hψ_sum hu

end GlobalPushforward

end TestFunction

namespace MeasureTheory

/-- Composition with a real-valued smooth submersion preserves local integrability. -/
theorem LocallyIntegrableOn.comp_submersion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : Type*} [NormedAddCommGroup F]
    {Ω : Set E} {Ω' : Set ℝ} {u : ℝ → F}
    (hu : LocallyIntegrableOn u Ω' volume) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hΩ : IsOpen Ω) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (hmaps : MapsTo f Ω Ω')
    (hsub : ∀ x ∈ Ω, fderiv ℝ f x ≠ 0) :
    LocallyIntegrableOn (fun x ↦ u (f x)) Ω μ :=
  TestFunction.locallyIntegrableOn_comp_submersion_aux hu μ hΩ hf hmaps hsub

end MeasureTheory

end
