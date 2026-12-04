/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.QuasilinearParabolic.BochnerSobolev
public import Mathlib.Analysis.Distribution.TestFunction

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Kernel
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.Trace.Kernel
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Space-Time IBP Trace-Vanishing, Weak Closure, and Internal Witnesses

Companion module to `PaperLib.Analysis.PDE.QuasilinearParabolic.BochnerSobolev` providing under
standard Lean axioms:

1. **Distributional Gauss--Green integration by parts and trace vanishing**:
   proves that distributional integration-by-parts across an open neighborhood `U` containing
   `Ω ∪ Γ_D` forces zero boundary trace on `Γ_D`, both at the spatial `W^{1,2}(Ω)` level and
   for space-time functions in $L^2((0, T); H^1(\Omega))$.
2. **Weak $L^2(Q_T)$ Closure of the Spatial Weak Gradient**:
   proves that weak $L^2(Q_T)$ limits of sequences whose distributional spatial IBP residuals
   vanish retain their space-time weak gradient.

## Main declarations

* `PaperLib.PDE.mem_scalarMixedDirichletSubmodule_of_ibp_open`: spatial IBP trace-vanishing
  theorem.
* `PaperLib.PDE.memBochnerL2V_of_div_ibp`, `PaperLib.PDE.memBochnerL2V_of_div_ibp_union`:
  space-time divergence-IBP trace-vanishing theorems into $L^2((0, T); V)$.
* `PaperLib.PDE.hasSpaceTimeWeakGrad_of_tendsto_weak`,
  `PaperLib.PDE.hasSpaceTimeWeakGrad_of_tendsto_weak_seq`: weak $L^2(Q_T)$ closure of the spatial
  weak gradient graph.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer New York, 2010, doi:10.1007/978-0-387-70914-7.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*,
  American Mathematical Society, 2008, doi:10.1090/gsm/096.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  doi:10.1142/3302.
* T. Roubíček, *Nonlinear Partial Differential Equations with Applications*, 2nd ed.,
  Springer Basel, 2012, doi:10.1007/978-3-0348-0513-1.
* R. E. Showalter, *Monotone Operators in Banach Space and Nonlinear Partial Differential
  Equations*, American Mathematical Society, 2013, doi:10.1090/surv/049.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace PaperLib.PDE

open TauCeti TauCeti.PDE

/-! ### Private Trace Localization and Zero-Extension Helpers -/

section TraceHelpers

private lemma memLp_indicator_of_memLp_restrict {E F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace E] {μ : Measure E} {Ω U : Set E} (hΩ : MeasurableSet Ω)
    {f : E → F} (hf : MemLp f 2 (μ.restrict Ω)) :
    MemLp (Ω.indicator f) 2 (μ.restrict U) :=
  ((memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hf).restrict U

private lemma lineDeriv_cont_and_cpt_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (v : E) :
    Continuous (fun x ↦ lineDeriv ℝ φ x v) ∧
      HasCompactSupport (fun x ↦ lineDeriv ℝ φ x v) := by
  have heq : (fun x ↦ lineDeriv ℝ φ x v) = fun x ↦ fderiv ℝ φ x v :=
    funext fun x ↦ (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv
  rw [heq]
  exact ⟨(hφ.continuous_fderiv (by simp)).clm_apply continuous_const,
    hφc.fderiv_apply (𝕜 := ℝ) v⟩

private lemma memLp_lineDeriv_restrict_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (v : E) (S : Set E) :
    MemLp (fun x ↦ lineDeriv ℝ φ x v) 2 (volume.restrict S) :=
  let ⟨hc, hcp⟩ := lineDeriv_cont_and_cpt_aux hφ hφc v
  (hc.memLp_of_hasCompactSupport (p := 2) hcp).restrict S

private lemma ae_of_ae_restrict_top {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    {μ : Measure α} {p : α → Prop}
    (h : ∀ᵐ x ∂μ.restrict ((⊤ : Opens α) : Set α), p x) :
    ∀ᵐ x ∂μ, p x := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma restrictL_mem_w1p0Submodule_of_ae_zero_compl
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω' : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ' : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × E))))
    (W : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2)
    (hW0 : ∀ᵐ z ∂volume, z ∉ (Ω' : Set (WithLp 2 (ℝ × E))) → W1p.value W z = 0) :
    W1p.restrictL le_top W ∈ w1p0Submodule volume Ω' 2 := by
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, M, hchart, ⟨hψ₀, hψ₀c, hψ₀Ω⟩, hψ, hsum⟩ :=
    hΩ'.exists_lipschitzChart_cutoffs hb
  choose hψ hM hψM hgM hs using hψ
  refine (W1p.mem_w1p0Submodule_iff_forall_lipschitzChartTrace_eq_zero ENNReal.ofNat_ne_top hchart
    hψ₀ hψ₀c hψ₀Ω hψ hM (fun i x _ ↦ hψM i x) (fun i x _ ↦ hgM i x) hs
    (fun x hx ↦ hsum x (subset_closure hx)) (W1p.restrictL le_top W)).mpr fun i ↦ ?_
  rw [W1p.lipschitzChartTrace_apply, ← W1p.mem_w1p0Submodule_iff_normalEpigraphTrace_eq_zero,
    ← W1p.normalEpigraphEquivL_mem_w1p0Submodule_iff (p := 2) ENNReal.ofNat_ne_top
      (hchart i).lipschitzWith]
  let Wψ : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 :=
    W1p.contDiffSMul (ψ i) (hψ i) (hM i) (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) W
  have hpre_top : ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) =
      (e i).symm ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) := by simp
  let We : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 :=
    W1p.compAffineIsometryEquivL (e i).symm hpre_top Wψ
  let φC : C(E, ℝ) := ⟨φ i, (hchart i).lipschitzWith.continuous⟩
  have hlip_φC : LipschitzWith L (φC : E → ℝ) := (hchart i).lipschitzWith
  let Φ := graphFlattening (φC : E → ℝ) φC.continuous
  have hmp_Φ : MeasurePreserving Φ.symm volume volume :=
    measurePreserving_graphFlattening_symm (φC : E → ℝ) φC.continuous
  have hlip_symm : LipschitzWith (1 + L) Φ.symm := lipschitzWith_graphFlattening_symm hlip_φC
  have hpre_top_Φ : ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) =
      Φ.symm ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) := by simp
  let Wflat : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 :=
    W1p.compMeasurePreservingL (M := 1 + L) hmp_Φ hpre_top_Φ
      hlip_symm.locallyLipschitz.locallyLipschitzOn
      (fun _ _ ↦ by simpa using norm_fderiv_le_of_lipschitz ℝ hlip_symm) We
  have hpre_H : Φ.symm ⁻¹' (normalEpigraph φC : Set (WithLp 2 (ℝ × E))) =
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
    rw [← Homeomorph.image_eq_preimage_symm, coe_normalEpigraph, graphFlattening_image_lt]
    ext z; exact (mem_normalHalfSpace 0 z).symm
  have hflat_ae : ∀ᵐ y ∂volume, W1p.value Wflat y = W1p.value We (Φ.symm y) :=
    ae_of_ae_restrict_top <|
      W1p.value_compMeasurePreservingL_ae (p := 2) (M := 1 + L) (U := ⊤) (V := ⊤)
        hmp_Φ hpre_top_Φ hlip_symm.locallyLipschitz.locallyLipschitzOn
        (fun _ _ ↦ by simpa using norm_fderiv_le_of_lipschitz ℝ hlip_symm) We
  have hWe_ae : ∀ᵐ y ∂volume,
      W1p.value We (Φ.symm y) = W1p.value Wψ ((e i).symm (Φ.symm y)) :=
    hmp_Φ.quasiMeasurePreserving.ae <| ae_of_ae_restrict_top <|
      W1p.value_compAffineIsometryEquivL_ae (e i).symm hpre_top Wψ
  have hWψ_ae : ∀ᵐ y ∂volume, W1p.value Wψ ((e i).symm (Φ.symm y)) =
      ψ i ((e i).symm (Φ.symm y)) • W1p.value W ((e i).symm (Φ.symm y)) :=
    hmp_Φ.quasiMeasurePreserving.ae <|
      (e i).symm.measurePreserving.quasiMeasurePreserving.ae <| ae_of_ae_restrict_top <|
        W1p.value_contDiffSMul_ae (hψ i) (hM i) (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) W
  have hflat_eq : W1p.normalEpigraphEquivL (φ := φC) (hchart i).lipschitzWith
      (W1p.lipschitzChartLocalizeL (hchart i) (ψ i) (hψ i) (hM i)
        (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) (W1p.restrictL le_top W)) =
      W1p.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤) Wflat := by
    refine W1p.ext_value (Lp.ext ?_)
    have hmp_H : MeasurePreserving Φ.symm (volume.restrict (normalHalfSpace (E := E) 0))
        (volume.restrict (normalEpigraph φC)) := by
      have h1 := hmp_Φ.restrict_preimage (normalEpigraph φC).isOpen.measurableSet
      rwa [hpre_H] at h1
    have hres_W' := hmp_Φ.quasiMeasurePreserving.ae
      ((e i).symm.measurePreserving.quasiMeasurePreserving.ae
        ((ae_restrict_iff' Ω'.isOpen.measurableSet).mp (W1p.value_restrictL_ae le_top W)))
    filter_upwards [W1p.value_normalEpigraphEquivL_ae (φ := φC) (hchart i).lipschitzWith
        (W1p.lipschitzChartLocalizeL (hchart i) (ψ i) (hψ i) (hM i)
          (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) (W1p.restrictL le_top W)),
      hmp_H.quasiMeasurePreserving.ae
        (W1p.value_lipschitzChartLocalizeL_ae (hchart i) (hψ i) (hM i)
          (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) (W1p.restrictL le_top W)),
      ae_restrict_of_ae hres_W', W1p.value_restrictL_ae le_top Wflat,
      ae_restrict_of_ae hflat_ae, ae_restrict_of_ae hWe_ae, ae_restrict_of_ae hWψ_ae,
      ae_restrict_mem (normalHalfSpace (E := E) 0).isOpen.measurableSet]
      with y hy1 hy2 hyW hyr hyfl hyWe hyWψ hyH
    have hyΦ : Φ.symm y ∈ (normalEpigraph φC : Set (WithLp 2 (ℝ × E))) := by
      rw [← hpre_H] at hyH; exact hyH
    refine (hy1.trans hy2).trans (Eq.trans ?_ (hyr.trans (hyfl.trans (hyWe.trans hyWψ))).symm)
    by_cases hyΩ : (e i).symm (Φ.symm y) ∈ (Ω' : Set (WithLp 2 (ℝ × E)))
    · rw [indicator_of_mem hyΩ, hyW hyΩ, smul_eq_mul]
    · rw [indicator_of_notMem hyΩ]
      have hnot_cyl : (e i).symm (Φ.symm y) ∉ tsupport (ψ i) := fun hts ↦
        hyΩ (chartEpigraph_inter_tsupport_subset (hchart i) (hs i)
          ⟨mem_chartEpigraph.mpr (by
            simpa only [φC, ContinuousMap.coe_mk, AffineIsometryEquiv.apply_symm_apply] using
              (mem_normalEpigraph φC (Φ.symm y)).mp hyΦ), hts⟩)
      rw [image_eq_zero_of_notMem_tsupport hnot_cyl, zero_smul]
  rw [hflat_eq]
  refine W1p.restrictL_mem_w1p0Submodule_normalHalfSpace ENNReal.ofNat_ne_top 0 Wflat ?_
  have hW0' := hmp_Φ.quasiMeasurePreserving.ae
    ((e i).symm.measurePreserving.quasiMeasurePreserving.ae hW0)
  filter_upwards [hflat_ae, hWe_ae, hWψ_ae, hW0'] with y hy1 hy2 hy3 hy0 hy_not
  rw [hy1, hy2, hy3]
  by_cases hts : (e i).symm (Φ.symm y) ∈ tsupport (ψ i)
  · by_cases hyΩ : (e i).symm (Φ.symm y) ∈ (Ω' : Set (WithLp 2 (ℝ × E)))
    · exfalso
      have hcyl : Φ.symm y ∈ (normalEpigraph φC : Set (WithLp 2 (ℝ × E))) :=
        (mem_normalEpigraph φC (Φ.symm y)).mpr (by
          simpa [φC] using ((hchart i).mem_iff (hs i hts)).mp hyΩ)
      exact hy_not (show y ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) by
        rw [← hpre_H]; exact hcyl)
    · rw [hy0 hyΩ, smul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hts, zero_smul]

private lemma denseRange_restrictL_ofTestFunctionₗ_top_euclid {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    DenseRange fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) ↦
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ) := by
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨euclideanSplitEquiv hd '' (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hpreΩ : (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      e.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (euclideanSplitEquiv hd).toEquiv.image_eq_preimage_symm _
  have hpreΩ' : (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      e ⁻¹' (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
    rw [hpreΩ]; ext x; simp
  obtain ⟨T', hT'⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (Ω := Ω') (p := 2)
    hLD.choose_spec.1 hLD.choose_spec.2
  have hpre_top : ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) =
      e ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) : Set _) := by
    simp
  let T : W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2 :=
    (W1p.compAffineIsometryEquivL e hpre_top).comp
      (T'.comp (W1p.compAffineIsometryEquivL e.symm hpreΩ))
  have hmp_Ω : MeasurePreserving e (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))) := by
    have h1 := e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
    rwa [← hpreΩ'] at h1
  have hsurj :
      Function.Surjective (W1p.restrictL (p := 2) (mu := volume) (le_top : Ω ≤ ⊤)) := by
    intro u
    let u' := W1p.compAffineIsometryEquivL e.symm hpreΩ u
    refine ⟨T u, W1p.ext_value (Lp.ext ?_)⟩
    have hres' : W1p.restrictL (le_top : Ω' ≤ ⊤) (T' u') = u' := congrArg (· u') hT'.1
    have hval_T' : W1p.value (T' u') =ᵐ[volume.restrict (Ω' : Set _)] W1p.value u' :=
      (W1p.value_restrictL_ae (le_top : Ω' ≤ ⊤) (T' u')).symm.trans
        (Filter.EventuallyEq.of_eq (congrArg (fun w ↦ (W1p.value w : _ → ℝ)) hres'))
    have hTu_ae := ae_of_ae_restrict_top <|
      W1p.value_compAffineIsometryEquivL_ae e hpre_top (T' u')
    filter_upwards [W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (T u),
      ae_restrict_of_ae hTu_ae,
      hmp_Ω.quasiMeasurePreserving.ae hval_T',
      hmp_Ω.quasiMeasurePreserving.ae
        (W1p.value_compAffineIsometryEquivL_ae e.symm hpreΩ u)] with x hx1 hx2 hx3 hx4
    rw [hx1]
    change W1p.value ((W1p.compAffineIsometryEquivL e hpre_top) (T' u')) x = _
    rw [hx2, hx3, hx4, AffineIsometryEquiv.symm_apply_apply]
  exact hsurj.denseRange.comp (W1p.denseRange_ofTestFunctionₗ_top ENNReal.ofNat_ne_top)
    (W1p.restrictL le_top).continuous

private lemma frontierTraceEuclidL_contDiffSMul_ae {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (u : W1p volume Ω 2) :
    frontierTraceEuclidL hd hΩ (W1p.contDiffSMul ψ hψ hM hψM hgM u) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ψ x * frontierTraceEuclidL hd hΩ u x := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hB : MemLp ψ ∞ σ := memLp_top_of_bound hψ.continuous.aestronglyMeasurable M <| by
    rw [show σ = (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) from euclideanSurfaceMeasure_def _]
    exact (ae_restrict_mem isClosed_frontier.measurableSet).mono fun x hx ↦
      closure_minimal (fun y hy ↦ (Real.norm_eq_abs _).trans_le (hψM y hy))
        (isClosed_le hψ.continuous.norm continuous_const) (frontier_subset_closure hx)
  let T : Lp ℝ 2 σ →L[ℝ] Lp ℝ 2 σ :=
    (ContinuousLinearMap.lsmul ℝ ℝ).holderL σ ∞ 2 2 (hB.toLp ψ)
  have hT (f : Lp ℝ 2 σ) : T f =ᵐ[σ] fun x ↦ ψ x * f x := by
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) (hB.toLp ψ) f,
      hB.coeFn_toLp] with x hx hψx
    simpa only [T, ContinuousLinearMap.holderL_apply_apply, hψx,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hx
  have heq : frontierTraceEuclidL hd hΩ (W1p.contDiffSMul ψ hψ hM hψM hgM u) =
      T (frontierTraceEuclidL hd hΩ u) := by
    refine (denseRange_restrictL_ofTestFunctionₗ_top_euclid hd hΩ).induction_on u
      (isClosed_eq ?_ ?_) fun φ ↦ ?_
    · exact ((frontierTraceEuclidL hd hΩ).continuous.comp
        (W1p.contDiffSMulL ψ hψ hM hψM hgM).continuous).congr fun v ↦
          congrArg _ (W1p.contDiffSMulL_apply hψ hM hψM hgM v)
    · exact T.continuous.comp (frontierTraceEuclidL hd hΩ).continuous
    have hφ := frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ φ.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)
    have hψφ := frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ
      (hψ.continuous.mul φ.continuous).continuousOn
      (Filter.EventuallyEq.trans (W1p.value_contDiffSMul_ae hψ hM hψM hgM _)
        (Filter.EventuallyEq.rfl.smul (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)))
    exact Lp.ext <| hψφ.trans ((hT _).trans (Filter.EventuallyEq.rfl.mul hφ)).symm
  exact (Filter.EventuallyEq.of_eq
    (congrArg (fun f : Lp ℝ 2 σ ↦ (f : _ → ℝ)) heq)).trans (hT _)

private lemma mem_scalarMixedDirichletSubmodule_of_extendByZero {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩU : Ω ≤ U) (hΓU : ΓD ⊆ U) (w : W1p volume Ω 2) (wU : W1p volume U 2)
    (hwU_eq : W1p.value wU =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))]
      (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator (W1p.value w)) :
    w ∈ scalarMixedDirichletSubmodule hd hΩ ΓD := by
  let E := EuclideanSpace ℝ (Fin d)
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let e_split := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨euclideanSplitEquiv hd '' (Ω : Set E),
      (euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hpreΩ : (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      e_split.symm ⁻¹' (Ω : Set E) := (euclideanSplitEquiv hd).toEquiv.image_eq_preimage_symm _
  have hpre_top : ((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) : Set _) =
      e_split.symm ⁻¹' ((⊤ : Opens E) : Set E) := by simp
  have htr_cutoff : ∀ (χ : E → ℝ),
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
      ∀ᵐ y ∂euclideanSurfaceMeasure (Ω : Set E),
        χ y * frontierTraceEuclidL hd hΩ w y = 0 := by
    intro χ hχ hχc hχU
    obtain ⟨M, hM0, hχM, hgχM⟩ :=
      (hχ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hχc
    let W_loc : W1p volume (⊤ : Opens E) 2 :=
      W1p.localizeL (le_top : U ≤ ⊤) χ hχ hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hgχM x)
        (fun _ hx ↦ hχU hx.2) wU
    have hU_ae : ∀ᵐ z ∂volume, W1p.value W_loc z =
        (U : Set E).indicator (fun x ↦ χ x • W1p.value wU x) z :=
      ae_of_ae_restrict_top <|
        W1p.value_localizeL_ae (le_top : U ≤ ⊤) hχ hM0
          (fun x _ ↦ hχM x) (fun x _ ↦ hgχM x) (fun _ hx ↦ hχU hx.2) wU
    have hW0 : ∀ᵐ z ∂volume, z ∉ (Ω : Set E) → W1p.value W_loc z = 0 := by
      filter_upwards [hU_ae, (ae_restrict_iff' U.isOpen.measurableSet).mp hwU_eq]
        with z hz1 hz2 hz_not
      rw [hz1]
      by_cases hzU : z ∈ (U : Set E)
      · rw [indicator_of_mem hzU, hz2 hzU, indicator_of_notMem hz_not, smul_zero]
      · rw [indicator_of_notMem hzU]
    let W_loc' : W1p volume (⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) 2 :=
      W1p.compAffineIsometryEquivL e_split.symm hpre_top W_loc
    have hcomp_top : ∀ᵐ z ∂volume, W1p.value W_loc' z = W1p.value W_loc (e_split.symm z) :=
      ae_of_ae_restrict_top <|
        W1p.value_compAffineIsometryEquivL_ae e_split.symm hpre_top W_loc
    have hW0' : ∀ᵐ z ∂volume, z ∉ (Ω' : Set _) → W1p.value W_loc' z = 0 := by
      filter_upwards [hcomp_top, e_split.symm.measurePreserving.quasiMeasurePreserving.ae hW0]
        with z hz1 hz0 hz_not
      rw [hz1]; exact hz0 (by rwa [hpreΩ] at hz_not)
    have hmem0' : W1p.restrictL le_top W_loc' ∈ w1p0Submodule volume Ω' 2 :=
      restrictL_mem_w1p0Submodule_of_ae_zero_compl hLD.choose_spec.1 hLD.choose_spec.2 W_loc' hW0'
    have hres_eq : W1p.contDiffSMul χ hχ hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hgχM x) w =
        W1p.restrictL le_top W_loc := by
      refine W1p.ext_value (Lp.ext ?_)
      filter_upwards
        [W1p.value_contDiffSMul_ae hχ hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hgχM x) w,
        W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) W_loc,
        ae_restrict_of_ae hU_ae,
        ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hΩU) hwU_eq,
        ae_restrict_mem Ω.isOpen.measurableSet] with z hcs hres hloc hwUz hzΩ
      rw [hcs, hres, hloc, indicator_of_mem (hΩU hzΩ), hwUz, indicator_of_mem hzΩ]
    have hcomp_res : W1p.compAffineIsometryEquivL e_split.symm hpreΩ
        (W1p.restrictL le_top W_loc) = W1p.restrictL le_top W_loc' := by
      refine W1p.ext_value (Lp.ext ?_)
      have hmp_Ω : MeasurePreserving e_split.symm (volume.restrict (Ω' : Set _))
          (volume.restrict (Ω : Set E)) := by
        have h1 := e_split.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
        rwa [← hpreΩ] at h1
      filter_upwards [W1p.value_compAffineIsometryEquivL_ae e_split.symm hpreΩ
          (W1p.restrictL le_top W_loc),
        hmp_Ω.quasiMeasurePreserving.ae (W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) W_loc),
        W1p.value_restrictL_ae (le_top : Ω' ≤ ⊤) W_loc',
        ae_restrict_of_ae hcomp_top] with z h1 h2 h3 h4
      exact (h1.trans h2).trans (h3.trans h4).symm
    have hmem0 : W1p.contDiffSMul χ hχ hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hgχM x) w ∈
        w1p0Submodule volume Ω 2 := by
      rw [hres_eq]
      exact (W1p.compAffineIsometryEquivL_mem_w1p0Submodule_iff e_split.symm hpreΩ).mp
        (hcomp_res.symm ▸ hmem0')
    have htr0 : frontierTraceEuclidL hd hΩ
        (W1p.contDiffSMul χ hχ hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hgχM x) w) = 0 :=
      (mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hΩ _).mp hmem0
    filter_upwards [frontierTraceEuclidL_contDiffSMul_ae hd hΩ hχ hM0
        (fun x _ ↦ hχM x) (fun x _ ↦ hgχM x) w,
      Lp.eq_zero_iff_ae_eq_zero.mp htr0] with y hy1 hy0
    rw [← hy1, hy0, Pi.zero_apply]
  have : LocallyCompactSpace (U : Set E) := U.isOpen.locallyCompactSpace
  let ex : CompactExhaustion (U : Set E) := CompactExhaustion.choice _
  have hcut : ∀ m : ℕ, ∃ χ : E → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ y ∈ (Subtype.val '' ex m : Set E), χ y = 1 := fun m ↦ by
    have hKm : IsCompact (Subtype.val '' ex m : Set E) :=
      (ex.isCompact m).image continuous_subtype_val
    obtain ⟨χ, hχ, -, h1, hχc, hχU⟩ := hKm.exists_contDiff_cutoff U.isOpen
      (by rintro _ ⟨x, -, rfl⟩; exact x.2)
    exact ⟨χ, hχ, hχc, hχU, fun y hy ↦ interior_subset (h1 hy)⟩
  choose χ hχ hχc hχU hχ_one using hcut
  have htr_U : ∀ᵐ y ∂euclideanSurfaceMeasure (Ω : Set E),
      y ∈ (U : Set E) → frontierTraceEuclidL hd hΩ w y = 0 := by
    filter_upwards [ae_all_iff.mpr fun m ↦ htr_cutoff (χ m) (hχ m) (hχc m) (hχU m)]
      with y hy hyU
    obtain ⟨m, hm⟩ := ex.exists_mem ⟨y, hyU⟩
    simpa [hχ_one m y ⟨⟨y, hyU⟩, hm, rfl⟩] using hy m
  rw [mem_scalarMixedDirichletSubmodule_iff, Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [partialBoundaryTraceL_ae_eq hd hΩ ΓD w,
    ae_restrict_of_ae htr_U,
    ae_restrict_of_ae_restrict_of_subset hΓU
      (ae_restrict_mem U.isOpen.measurableSet)] with x hx1 hx2 hxU
  rw [hx1, hx2 hxU]; rfl

end TraceHelpers

/-! ### Section 1: IBP Trace-Vanishing Theorems -/

section TraceVanishing

variable {d : ℕ}

/-- **Spatial IBP trace-vanishing theorem**: on a bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`),
if `U` is an open set with `Ω ≤ U` and `ΓD ⊆ U`, and `w ∈ W^{1,2}(Ω)` satisfies the
distributional integration-by-parts identity against every test function supported in `U`, then
`w ∈ H¹(Ω, Γ_D)`. -/
theorem mem_scalarMixedDirichletSubmodule_of_ibp_open {hd : 0 < d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩU : Ω ≤ U) (hΓU : ΓD ⊆ U) (w : W1p volume Ω 2)
    (hibp : ∀ (ψ : 𝓓(U, ℝ)) (v : EuclideanSpace ℝ (Fin d)),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v * W1p.value w x +
          ψ x * ⟪W1p.gradient w x, v⟫_ℝ) = 0) :
    w ∈ scalarMixedDirichletSubmodule hd hΩ ΓD := by
  let E := EuclideanSpace ℝ (Fin d)
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hu_ext : MemLp ((Ω : Set E).indicator (W1p.value w)) 2 (volume.restrict (U : Set E)) :=
    memLp_indicator_of_memLp_restrict hΩm (Lp.memLp (W1p.value w))
  have hg_ext : MemLp ((Ω : Set E).indicator (W1p.gradient w)) 2 (volume.restrict (U : Set E)) :=
    memLp_indicator_of_memLp_restrict hΩm (Lp.memLp (W1p.gradient w))
  have hweak_U : HasWeakFDerivOn volume U ((Ω : Set E).indicator (W1p.value w))
      (fun x ↦ innerSL ℝ ((Ω : Set E).indicator (W1p.gradient w) x)) := by
    have hv_loc : LocallyIntegrableOn ((Ω : Set E).indicator (W1p.value w)) U volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict (hu_ext.locallyIntegrable one_le_two)
    refine hasWeakFDerivOn_iff.mpr fun v ↦ hasWeakLineDerivOn_iff_testFunction.mpr ?_
    have hgv_loc : LocallyIntegrableOn
        (fun x ↦ innerSL ℝ ((Ω : Set E).indicator (W1p.gradient w) x) v) U volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hg_ext.inner_const v).locallyIntegrable one_le_two |>.congr
          (Eventually.of_forall fun x ↦ by dsimp only; rw [innerSL_apply_apply, real_inner_comm]))
    refine ⟨inferInstance, hv_loc, hgv_loc, fun ψ ↦ ?_⟩
    have h1 : ∫ x, lineDeriv ℝ (ψ : E → ℝ) x v • (Ω : Set E).indicator (W1p.value w) x =
        ∫ x in (Ω : Set E), lineDeriv ℝ (ψ : E → ℝ) x v * W1p.value w x := by
      rw [← integral_indicator hΩm]; congr 1; funext x
      by_cases hx : x ∈ (Ω : Set E) <;> simp [hx, smul_eq_mul]
    have h2 :
        ∫ x, (ψ : E → ℝ) x • innerSL ℝ ((Ω : Set E).indicator (W1p.gradient w) x) v =
        ∫ x in (Ω : Set E), (ψ : E → ℝ) x * ⟪W1p.gradient w x, v⟫_ℝ := by
      rw [← integral_indicator hΩm]; congr 1; funext x
      by_cases hx : x ∈ (Ω : Set E) <;>
        simp [hx, smul_eq_mul, innerSL_apply_apply, real_inner_comm]
    have hint1 : Integrable (fun x ↦ lineDeriv ℝ (ψ : E → ℝ) x v * W1p.value w x)
        (volume.restrict (Ω : Set E)) :=
      (memLp_lineDeriv_restrict_aux ψ.contDiff ψ.hasCompactSupport v _).integrable_mul
        (Lp.memLp (W1p.value w))
    have hint2 : Integrable (fun x ↦ (ψ : E → ℝ) x * ⟪W1p.gradient w x, v⟫_ℝ)
        (volume.restrict (Ω : Set E)) :=
      ((ψ.continuous.memLp_of_hasCompactSupport (p := 2) ψ.hasCompactSupport).restrict
        _).integrable_mul ((Lp.memLp (W1p.gradient w)).inner_const v)
    have hibp_sum := hibp ψ v
    rw [integral_add hint1 hint2] at hibp_sum
    rw [h1, h2]; linarith
  let wU : W1p volume U 2 := W1p.mk (hu_ext.toLp _) (hg_ext.toLp _)
    ((hweak_U.congr_ae hu_ext.coeFn_toLp.symm).congr_ae_deriv
      (hg_ext.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]))
  exact mem_scalarMixedDirichletSubmodule_of_extendByZero hd hΩ hΩU hΓU w wU
    (by rw [W1p.value_mk]; exact hu_ext.coeFn_toLp)

/-- **Space-time Gauss--Green / integration-by-parts trace-vanishing theorem**:
if `HasSpaceTimeWeakGrad T Ω u g`, `U` is an open set with `Ω ≤ U` and `ΓD ⊆ U`, and for
every smooth compactly supported vector field `Φ : ℝ × ℝ^d → ℝ^d` with
`tsupport Φ ⊆ (0, T) × U`, one has `∬_{Q_T} (u * div_x Φ + ⟪g, Φ⟫) = 0`, then
`u ∈ L²((0, T); V)`. -/
theorem memBochnerL2V_of_div_ibp {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩU : Ω ≤ U) (hΓU : ΓD ⊆ U) {T : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : HasSpaceTimeWeakGrad T Ω u g)
    (hibp : ∀ (Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ Ioo 0 T ×ˢ (U : Set (EuclideanSpace ℝ (Fin d))) →
      ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (u p * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            ((fderiv ℝ (fun x ↦ Φ (p.1, x)) p.2 : _ →L[ℝ] _) : _ →ₗ[ℝ] _) +
          ⟪g p, Φ p⟫_ℝ) = 0) :
    MemBochnerL2V hd hΩ ΓD T u := by
  let QΩ : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hQΩ_meas : MeasurableSet QΩ := (isOpen_Ioo.prod Ω.isOpen).measurableSet
  let u_ext : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := QΩ.indicator u
  let g_ext : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := QΩ.indicator g
  have hU_grad : HasSpaceTimeWeakGrad T U u_ext g_ext := by
    refine hasSpaceTimeWeakGrad_def.mpr
      ⟨memLp_indicator_of_memLp_restrict hQΩ_meas h.memLp_u,
        memLp_indicator_of_memLp_restrict hQΩ_meas h.memLp_g, fun φ hφ hφc hφs v ↦ ?_⟩
    let Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun p ↦ φ p • v
    have hΦ_key := hibp Φ (hφ.smul contDiff_const) hφc.smul_right
      ((tsupport_smul_subset_left _ _).trans hφs)
    have hsub : QΩ ⊆ Ioo 0 T ×ˢ (U : Set (EuclideanSpace ℝ (Fin d))) :=
      prod_mono Subset.rfl hΩU
    have hset : ∫ p in Ioo 0 T ×ˢ (U : Set (EuclideanSpace ℝ (Fin d))),
        (lineDeriv ℝ φ p (0, v) * u_ext p + φ p * ⟪g_ext p, v⟫_ℝ) =
        ∫ p in QΩ, (lineDeriv ℝ φ p (0, v) * u p + φ p * ⟪g p, v⟫_ℝ) := by
      have heq : (fun p ↦ lineDeriv ℝ φ p (0, v) * u_ext p + φ p * ⟪g_ext p, v⟫_ℝ) =
          QΩ.indicator (fun p ↦ lineDeriv ℝ φ p (0, v) * u p + φ p * ⟪g p, v⟫_ℝ) := by
        funext p
        by_cases hp : p ∈ QΩ <;> simp [u_ext, g_ext, hp]
      rw [heq, setIntegral_indicator hQΩ_meas, inter_eq_self_of_subset_right hsub]
    rw [hset]
    refine Eq.trans ?_ hΦ_key
    congr 1; funext p
    have hdiff_x : DifferentiableAt ℝ (fun x ↦ φ (p.1, x)) p.2 :=
      ((hφ.differentiable (by simp) p).hasFDerivAt.comp p.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).differentiableAt
    have hdiv : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        ((fderiv ℝ (fun x ↦ Φ (p.1, x)) p.2 : _ →L[ℝ] _) : _ →ₗ[ℝ] _) =
        lineDeriv ℝ φ p (0, v) := by
      change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        ((fderiv ℝ (fun x ↦ φ (p.1, x) • v) p.2 : _ →L[ℝ] _) : _ →ₗ[ℝ] _) = _
      rw [TauCeti.trace_fderiv_smul_const hdiff_x v]
      have hfd : HasFDerivAt (fun x ↦ φ (p.1, x))
          ((fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ _)) p.2 :=
        (hφ.differentiable (by simp) p).hasFDerivAt.comp p.2
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
      rw [hfd.fderiv, (hφ.differentiable (by simp) p).lineDeriv_eq_fderiv]; rfl
    dsimp only [Φ]; rw [hdiv, real_inner_smul_right]; ring
  obtain ⟨-, -, hslice⟩ := hasSpaceTimeWeakGrad_iff_ae_w1p.mp h
  obtain ⟨-, -, hsliceU⟩ := hasSpaceTimeWeakGrad_iff_ae_w1p.mp hU_grad
  refine memBochnerL2V_iff.mpr ⟨g, h, ?_⟩
  filter_upwards [hslice, hsliceU, ae_restrict_mem isOpen_Ioo.measurableSet] with t htw htwU htI
  rcases htw with ⟨w, hwv, hwg⟩
  rcases htwU with ⟨wU, hwUv, -⟩
  have hwU_eq : W1p.value wU =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))]
      (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator (W1p.value w) := by
    filter_upwards [hwUv,
      ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).mp hwv)] with x hxU hxΩ
    rw [hxU]
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
    · have hp : (t, x) ∈ QΩ := ⟨htI, hx⟩
      rw [indicator_of_mem hx, hxΩ hx]; exact indicator_of_mem hp u
    · have hp : (t, x) ∉ QΩ := fun hmem ↦ hx hmem.2
      rw [indicator_of_notMem hx]; exact indicator_of_notMem hp u
  exact ⟨w,
    mem_scalarMixedDirichletSubmodule_of_extendByZero hd hΩ hΩU hΓU w wU hwU_eq, hwv, hwg⟩

/-- Specialization of `memBochnerL2V_of_div_ibp` when `Ω ∪ ΓD` is itself open. -/
theorem memBochnerL2V_of_div_ibp_union {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∪ ΓD)) {T : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : HasSpaceTimeWeakGrad T Ω u g)
    (hibp : ∀ (Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ Ioo 0 T ×ˢ ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∪ ΓD) →
      ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (u p * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            ((fderiv ℝ (fun x ↦ Φ (p.1, x)) p.2 : _ →L[ℝ] _) : _ →ₗ[ℝ] _) +
          ⟪g p, Φ p⟫_ℝ) = 0) :
    MemBochnerL2V hd hΩ ΓD T u :=
  memBochnerL2V_of_div_ibp hΩ (U := ⟨_, hopen⟩) subset_union_left subset_union_right h hibp

end TraceVanishing

/-! ### Section 2: Weak `L²(Q_T)` Closure of the Spatial Weak Gradient -/

section WeakClosure

variable {d : ℕ}

/-- **Weak `L²(Q_T)` closure of the spatial weak gradient**: if `u ∈ L²(Q_T)`,
`g ∈ L²(Q_T; ℝ^d)`, `u_seq m → u` and `g_seq m → g` weakly in `L²(Q_T)`, and the
distributional IBP residuals `∬_{Q_T} (∂_v φ · u_seq m + φ · ⟪g_seq m, v⟫) → 0` for
every test function `φ ∈ C_c^∞(Q_T)` and direction `v ∈ ℝ^d`, then
`HasSpaceTimeWeakGrad T Ω u g`. -/
theorem hasSpaceTimeWeakGrad_of_tendsto_weak {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {u_seq : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g_seq : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_m : ∀ m, MemLp (u_seq m) 2
      (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (hg_m : ∀ m, MemLp (g_seq m) 2
      (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (hu_weak : ∀ (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      MemLp ψ 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      Tendsto (fun m ↦ ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ψ p * u_seq m p) atTop
        (𝓝 (∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))), ψ p * u p)))
    (hg_weak : ∀ (Ψ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemLp Ψ 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      Tendsto (fun m ↦ ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪g_seq m p, Ψ p⟫_ℝ) atTop
        (𝓝 (∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪g p, Ψ p⟫_ℝ)))
    (hres : ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
      ∀ v : EuclideanSpace ℝ (Fin d),
        Tendsto (fun m ↦ ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (lineDeriv ℝ φ p (0, v) * u_seq m p + φ p * ⟪g_seq m p, v⟫_ℝ))
          atTop (𝓝 0)) :
    HasSpaceTimeWeakGrad T Ω u g := by
  refine hasSpaceTimeWeakGrad_def.mpr ⟨hu, hg, fun φ hφ hφc hφs v ↦ ?_⟩
  have h1 := hu_weak (fun p ↦ lineDeriv ℝ φ p (0, v))
    (memLp_lineDeriv_restrict_aux hφ hφc (0, v) _)
  have hφv_mem : MemLp (fun p ↦ φ p • v) 2
      (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
    ((hφ.continuous.smul continuous_const).memLp_of_hasCompactSupport (p := 2) hφc.smul_right
      ).restrict _
  have h2 : Tendsto (fun m ↦ ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        φ p * ⟪g_seq m p, v⟫_ℝ) atTop
      (𝓝 (∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        φ p * ⟪g p, v⟫_ℝ)) := by
    simpa only [real_inner_smul_right] using hg_weak (fun p ↦ φ p • v) hφv_mem
  have hint_u : ∀ w, MemLp w 2
      (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      Integrable (fun p ↦ lineDeriv ℝ φ p (0, v) * w p)
        (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) := fun _ hw ↦
    (memLp_lineDeriv_restrict_aux hφ hφc (0, v) _).integrable_mul hw
  have hint_g : ∀ h', MemLp h' 2
      (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      Integrable (fun p ↦ φ p * ⟪h' p, v⟫_ℝ)
        (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) := fun _ hh ↦
    ((hφ.continuous.memLp_of_hasCompactSupport (p := 2) hφc).restrict _).integrable_mul
      (hh.inner_const v)
  have hsum : Tendsto (fun m ↦ ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (lineDeriv ℝ φ p (0, v) * u_seq m p + φ p * ⟪g_seq m p, v⟫_ℝ)) atTop
      (𝓝 (∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (lineDeriv ℝ φ p (0, v) * u p + φ p * ⟪g p, v⟫_ℝ))) := by
    have hadd := h1.add h2
    rw [← integral_add (hint_u u hu) (hint_g g hg)] at hadd
    refine hadd.congr fun m ↦ ?_
    rw [integral_add (hint_u (u_seq m) (hu_m m)) (hint_g (g_seq m) (hg_m m))]
  exact tendsto_nhds_unique hsum (hres φ hφ hφc hφs v)

/-- **Weak `L²(Q_T)` sequential closure**: if `HasSpaceTimeWeakGrad T Ω (u_seq m) (g_seq m)` for
every `m`, `u_seq m → u` weakly in `L²(Q_T)`, and `g_seq m → g` weakly in `L²(Q_T; ℝ^d)`,
then `HasSpaceTimeWeakGrad T Ω u g`. -/
theorem hasSpaceTimeWeakGrad_of_tendsto_weak_seq {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {u_seq : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g_seq : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ∀ m, HasSpaceTimeWeakGrad T Ω (u_seq m) (g_seq m))
    (hu_weak : ∀ (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      MemLp ψ 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      Tendsto (fun m ↦ ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ψ p * u_seq m p) atTop
        (𝓝 (∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))), ψ p * u p)))
    (hg_weak : ∀ (Ψ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemLp Ψ 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) →
      Tendsto (fun m ↦ ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪g_seq m p, Ψ p⟫_ℝ) atTop
        (𝓝 (∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪g p, Ψ p⟫_ℝ))) :
    HasSpaceTimeWeakGrad T Ω u g :=
  hasSpaceTimeWeakGrad_of_tendsto_weak hu hg (fun m ↦ (hm m).memLp_u) (fun m ↦ (hm m).memLp_g)
    hu_weak hg_weak fun φ hφ hφc hφs v ↦ by
      simp_rw [(hm _).integral_eq_zero hφ hφc hφs v]; exact tendsto_const_nhds

end WeakClosure

/-! ### Section 3: Non-Vacuity Witnesses and Sharpness Counterexamples -/

section Witnesses

variable {d : ℕ}

/-- **Positive witness 1 (`MemBochnerL2H1`)**: on `(0, 1) × B(0, 1) ⊆ ℝ × ℝ^d` (`0 < d`),
the bilinear function `u(t, x) = t * x 0` satisfies `HasSpaceTimeWeakGrad` with spatial gradient
`g(t, x) = t • e₀`. -/
private theorem hasSpaceTimeWeakGrad_linear_witness (hd : 0 < d) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 1, isOpen_ball⟩
    let i₀ : Fin d := ⟨0, hd⟩
    HasSpaceTimeWeakGrad 1 Ω (fun p ↦ p.1 * p.2 i₀)
      (fun p ↦ p.1 • EuclideanSpace.single i₀ (1 : ℝ)) := by
  intro Ω i₀
  have hfin : volume (Ioo (0 : ℝ) 1 ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d)))) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top
  have : IsFiniteMeasure
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  have hu : MemLp (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.1 * p.2 i₀) 2
      (volume.restrict (Ioo 0 1 ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
    have hcont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.1 * p.2 i₀ :=
      continuous_fst.mul ((PiLp.continuous_apply 2 _ i₀).comp continuous_snd)
    refine MemLp.mono' (memLp_const (1 : ℝ)) hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (isOpen_Ioo.prod isOpen_ball).measurableSet]
      with p ⟨ht, hx⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
    have hx1 : |p.2 i₀| ≤ 1 := by
      simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le p.2 i₀).trans (mem_ball_zero_iff.mp hx).le
    nlinarith [ht.2, abs_nonneg (p.2 i₀)]
  have hg : MemLp
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.1 • EuclideanSpace.single i₀ (1 : ℝ)) 2
      (volume.restrict (Ioo 0 1 ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
    have hcont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        p.1 • EuclideanSpace.single i₀ (1 : ℝ) :=
      continuous_fst.smul continuous_const
    refine MemLp.mono' (memLp_const (1 : ℝ)) hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (isOpen_Ioo.prod isOpen_ball).measurableSet] with p hp
    rw [norm_smul, Real.norm_of_nonneg hp.1.1.le]; simp [hp.1.2.le]
  obtain ⟨w₀, hw₀v, hw₀g⟩ := W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (Omega := Ω) (p := 2) isBounded_ball (EuclideanSpace.proj (𝕜 := ℝ) i₀)
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (EuclideanSpace.proj (𝕜 := ℝ) i₀) = EuclideanSpace.single i₀ (1 : ℝ) := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
    ext x; simp [EuclideanSpace.inner_single_left]
  rw [hdual] at hw₀g
  refine hasSpaceTimeWeakGrad_iff_ae_w1p.mpr ⟨hu, hg, Eventually.of_forall fun t ↦ ?_⟩
  refine ⟨t • w₀, ?_, ?_⟩
  · filter_upwards [W1p.value_smul_ae t w₀, hw₀v] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]; rfl
  · have hgs : ⇑(W1p.gradient (t • w₀)) =ᵐ[volume.restrict (Ω : Set _)]
        t • ⇑(W1p.gradient w₀) := by
      rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
      exact Lp.coeFn_smul t (W1p.gradient w₀)
    filter_upwards [hgs, hw₀g] with x h1 h2
    rw [h1, Pi.smul_apply, h2]

/-- **Positive witness 2 (`MemBochnerL2V`, nonzero)**: on `(0, 1) × B(0, 1) ⊆ ℝ × ℝ^d`
(`2 ≤ d`), for any boundary set `ΓD`, there exists a smooth compactly supported product
`u(t, x) = η(t) ψ(x)` belonging to `MemBochnerL2V` and not a.e. zero. -/
private theorem exists_memBochnerL2V_nonzero_witness (hd : 2 ≤ d)
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 1, isOpen_ball⟩
    let hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      (isBoundedCkHolderDomain_ball hd le_rfl le_rfl zero_le_one one_pos 0).isBoundedLipschitzDomain
    ∃ u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      MemBochnerL2V (by omega) hΩ ΓD 1 u ∧
      ¬ (u =ᵐ[volume.restrict (Ioo 0 1 ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))] 0) := by
  intro Ω hΩ
  let η : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let ψ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hψ_sub : tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ Ω := by
    rw [ψ.tsupport_eq]; exact closedBall_subset_ball (by norm_num)
  let ψD : 𝓓(Ω, ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ_sub⟩
  let u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ η p.1 * ψ p.2
  let g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ η p.1 • ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) p.2
  have hu_cpt : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact
      (η.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact) fun p hp ↦ by
        rw [Function.mem_support] at hp
        exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
          subset_tsupport _ (right_ne_zero_of_mul hp)⟩
  have hu_mem : MemLp u 2
      (volume.restrict (Ioo 0 1 ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
    ((η.continuous.comp continuous_fst).mul
      (ψ.continuous.comp continuous_snd)).memLp_of_hasCompactSupport (p := 2) hu_cpt |>.restrict _
  have hg_cont : Continuous fun x ↦ ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp
      ((ψ.contDiff (n := ⊤)).continuous_fderiv (by simp))
  have hg_cpt : HasCompactSupport fun x ↦ ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x :=
    (ψ.hasCompactSupport.fderiv ℝ).comp_left (map_zero _)
  have hg_mem : MemLp g 2
      (volume.restrict (Ioo 0 1 ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
    have hgc : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
      (η.hasCompactSupport.isCompact.prod hg_cpt.isCompact) fun p hp ↦ by
        rw [Function.mem_support] at hp
        exact ⟨subset_tsupport _ (fun h ↦ hp (by simp [g, h])),
          subset_tsupport _ (fun h ↦ hp (by simp [g, h]))⟩
    exact ((η.continuous.comp continuous_fst).smul
      (hg_cont.comp continuous_snd)).memLp_of_hasCompactSupport (p := 2) hgc |>.restrict _
  let w₀ : W1p volume Ω 2 := W1p.ofTestFunctionₗ volume Ω 2 ψD
  have hw₀V : w₀ ∈ scalarMixedDirichletSubmodule (by omega) hΩ ΓD :=
    w1p0Submodule_le_scalarMixedDirichletSubmodule (by omega) hΩ ΓD
      (W1p.ofTestFunctionₗ_mem_w1p0Submodule ψD)
  have hslice : ∀ t : ℝ,
      W1p.value (η t • w₀) =ᵐ[volume.restrict (Ω : Set _)] (fun x ↦ u (t, x)) ∧
      W1p.gradient (η t • w₀) =ᵐ[volume.restrict (Ω : Set _)]
        (fun x ↦ g (t, x)) := fun t ↦ by
    refine ⟨?_, ?_⟩
    · filter_upwards [W1p.value_smul_ae (η t) w₀, W1p.value_ofTestFunctionₗ_ae (p := 2) ψD]
        with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]; rfl
    · have hgs : ⇑(W1p.gradient (η t • w₀)) =ᵐ[volume.restrict (Ω : Set _)]
          η t • ⇑(W1p.gradient w₀) := by
        rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
        exact Lp.coeFn_smul (η t) (W1p.gradient w₀)
      have hgw₀ : ⇑(W1p.gradient w₀) =ᵐ[volume.restrict (Ω : Set _)]
          fun x ↦ ∇ (ψD : EuclideanSpace ℝ (Fin d) → ℝ) x := by
        rw [show w₀ = W1p.ofTestFunctionₗ volume Ω 2 ψD from rfl,
          W1p.gradient_ofTestFunctionₗ (p := 2)]
        exact gradientTestFunctionLp_apply_ae (mu := volume) 2 ψD
      filter_upwards [hgs, hgw₀] with x h1 h2
      rw [h1, Pi.smul_apply, h2]; rfl
  have hgrad : HasSpaceTimeWeakGrad 1 Ω u g :=
    hasSpaceTimeWeakGrad_iff_ae_w1p.mpr ⟨hu_mem, hg_mem,
      Eventually.of_forall fun t ↦ ⟨η t • w₀, (hslice t).1, (hslice t).2⟩⟩
  refine ⟨u, memBochnerL2V_iff.mpr ⟨g, hgrad, Eventually.of_forall fun t ↦
    ⟨η t • w₀, Submodule.smul_mem _ (η t) hw₀V, (hslice t).1, (hslice t).2⟩⟩,
    fun h0 ↦ ?_⟩
  let B : Set (ℝ × EuclideanSpace ℝ (Fin d)) := ball (1 / 2 : ℝ) (1 / 8) ×ˢ ball 0 (1 / 4)
  have hB_sub : B ⊆ Ioo 0 1 ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    rw [Real.ball_eq_Ioo] at ht
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ball_subset_ball (by norm_num) hx⟩
  have hB_pos : 0 < volume B := (isOpen_ball.prod isOpen_ball).measure_pos volume
    ⟨(1 / 2, 0), mem_ball_self (by norm_num), mem_ball_self (by norm_num)⟩
  have hB_one : ∀ p ∈ B, u p = 1 := fun p ⟨ht, hx⟩ ↦ by
    dsimp only [u]
    rw [η.one_of_mem_closedBall (ball_subset_closedBall ht),
      ψ.one_of_mem_closedBall (ball_subset_closedBall hx), mul_one]
  have h0B : ∀ᵐ p ∂volume.restrict B, u p = 0 :=
    ae_restrict_of_ae_restrict_of_subset hB_sub h0
  have hB0 : volume B = 0 := by
    have hae : ∀ᵐ _ ∂volume.restrict B, False := by
      filter_upwards [h0B, ae_restrict_mem (isOpen_ball.prod isOpen_ball).measurableSet]
        with p hp hpB
      exact one_ne_zero ((hB_one p hpB).symm.trans hp)
    have hnull : (volume.restrict B) univ = 0 := by simpa using ae_iff.mp hae
    rwa [Measure.restrict_apply_univ] at hnull
  exact hB_pos.ne' hB0

/-- **Negative witness 1 (discontinuity fails `MemBochnerL2H1`)**: on
`(0, 1) × B(0, 1) ⊆ ℝ × ℝ^d` (`0 < d`), the spatial step function
`u(t, x) = if 0 < x 0 then 1 else 0` does not lie in `MemBochnerL2H1`. -/
private theorem not_memBochnerL2H1_step_witness (hd : 0 < d) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 1, isOpen_ball⟩
    let i₀ : Fin d := ⟨0, hd⟩
    ¬ MemBochnerL2H1 1 Ω (fun p ↦ if 0 < p.2 i₀ then (1 : ℝ) else 0) := by
  intro Ω i₀ hH1
  obtain ⟨g, hg⟩ := memBochnerL2H1_iff.mp hH1
  obtain ⟨-, -, hslice⟩ := hasSpaceTimeWeakGrad_iff_ae_w1p.mp hg
  have hne_Ioo : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot :=
    ae_neBot.mpr (by
      rw [ne_eq, Measure.restrict_eq_zero]
      exact (isOpen_Ioo.measure_pos volume ⟨1 / 2, by norm_num, by norm_num⟩).ne')
  obtain ⟨t, w, hwv, _⟩ := hslice.exists
  let Ωpos : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨(Ω : Set _) ∩ {x | 0 < x i₀},
      Ω.isOpen.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i₀))⟩
  let Ωneg : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨(Ω : Set _) ∩ {x | x i₀ < 0},
      Ω.isOpen.inter (isOpen_lt (PiLp.continuous_apply 2 _ i₀) continuous_const)⟩
  have hpos_le : Ωpos ≤ Ω := Set.inter_subset_left
  have hneg_le : Ωneg ≤ Ω := Set.inter_subset_left
  have hpos_grad : ∀ᵐ x ∂volume.restrict (Ωpos : Set (EuclideanSpace ℝ (Fin d))),
      W1p.gradient w x = 0 := by
    have hw_one : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) =ᵐ[
        volume.restrict (Ωpos : Set (EuclideanSpace ℝ (Fin d)))] W1p.value w := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr hpos_le) hwv,
        ae_restrict_mem Ωpos.isOpen.measurableSet] with x hx hxpos
      rw [hx]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hxpos.2 h).symm
    have hweak1 : HasWeakFDerivOn volume Ωpos (W1p.value w) 0 :=
      (hasWeakFDerivOn_iff.mpr fun _ ↦ hasWeakLineDerivOn_const (1 : ℝ)).congr_ae hw_one
    filter_upwards [((W1p.hasWeakFDerivOn w).mono hpos_le).ae_eq hweak1] with x hx
    ext i
    have hi := congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
      f (EuclideanSpace.single i (1 : ℝ))) hx
    simpa [EuclideanSpace.inner_single_right] using hi
  have hneg_grad : ∀ᵐ x ∂volume.restrict (Ωneg : Set (EuclideanSpace ℝ (Fin d))),
      W1p.gradient w x = 0 := by
    have hw_zero : ∀ᵐ x ∂volume.restrict (Ωneg : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value w x = 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr hneg_le) hwv,
        ae_restrict_mem Ωneg.isOpen.measurableSet] with x hx hxneg
      rw [hx]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hxneg.2.le)
    exact W1p.gradient_ae_eq_zero_of_value_ae_eq_zero hneg_le hw_zero
  have hhyp_null : volume {x : EuclideanSpace ℝ (Fin d) | x i₀ = 0} = 0 := by
    have hsub : {x : EuclideanSpace ℝ (Fin d) | x i₀ = 0} =
        ((LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) i₀).toLinearMap :
          Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) := rfl
    rw [hsub]
    refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
    have hmem : EuclideanSpace.single i₀ (1 : ℝ) ∈
        LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) i₀).toLinearMap := by rw [htop]; trivial
    simp [LinearMap.mem_ker] at hmem
  have hgrad0 : W1p.gradient w = 0 := by
    refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
    change ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.gradient w x = 0
    rw [ae_restrict_iff' Ω.isOpen.measurableSet]
    have hpos' := (ae_restrict_iff' Ωpos.isOpen.measurableSet).mp hpos_grad
    have hneg' := (ae_restrict_iff' Ωneg.isOpen.measurableSet).mp hneg_grad
    have hne0 : ∀ᵐ (x : EuclideanSpace ℝ (Fin d)) ∂volume, x i₀ ≠ 0 := by
      rw [ae_iff]; simpa only [not_not] using hhyp_null
    filter_upwards [hpos', hneg', hne0] with x hp hn hnz hxΩ
    rcases lt_or_gt_of_ne hnz with hlt | hgt
    · exact hn ⟨hxΩ, hlt⟩
    · exact hp ⟨hxΩ, hgt⟩
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero
    (convex_ball 0 1).isPreconnected hgrad0
  have hpos_ne : (ae (volume.restrict (Ωpos : Set (EuclideanSpace ℝ (Fin d))))).NeBot :=
    ae_neBot.mpr (by
      rw [ne_eq, Measure.restrict_eq_zero]
      refine (Ωpos.isOpen.measure_pos volume
        ⟨(1 / 2 : ℝ) • EuclideanSpace.single i₀ 1, ?_, ?_⟩).ne'
      · change (1 / 2 : ℝ) • EuclideanSpace.single i₀ 1 ∈ ball 0 1
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]; simp; norm_num
      · simp)
  have hneg_ne : (ae (volume.restrict (Ωneg : Set (EuclideanSpace ℝ (Fin d))))).NeBot :=
    ae_neBot.mpr (by
      rw [ne_eq, Measure.restrict_eq_zero]
      refine (Ωneg.isOpen.measure_pos volume
        ⟨(-1 / 2 : ℝ) • EuclideanSpace.single i₀ 1, ?_, ?_⟩).ne'
      · change (-1 / 2 : ℝ) • EuclideanSpace.single i₀ 1 ∈ ball 0 1
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]; simp; norm_num
      · simp; norm_num)
  have hc1 : c = 1 := by
    have hae : ∀ᵐ _x ∂volume.restrict (Ωpos : Set (EuclideanSpace ℝ (Fin d))), c = 1 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr hpos_le) hc,
        ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hpos_le) hwv,
        ae_restrict_mem Ωpos.isOpen.measurableSet] with x hcx hwx hxpos
      rw [← hcx, hwx]; exact ite_eq_left_iff.mpr fun h ↦ absurd hxpos.2 h
    exact hae.exists.choose_spec
  have hc0 : c = 0 := by
    have hae : ∀ᵐ _x ∂volume.restrict (Ωneg : Set (EuclideanSpace ℝ (Fin d))), c = 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr hneg_le) hc,
        ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hneg_le) hwv,
        ae_restrict_mem Ωneg.isOpen.measurableSet] with x hcx hwx hxneg
      rw [← hcx, hwx]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hxneg.2.le)
    exact hae.exists.choose_spec
  exact one_ne_zero (hc1.symm.trans hc0)

/-- **Negative witness 2 (nonzero constant fails `MemBochnerL2V`)**: on any bounded Lipschitz
domain `Ω ⊆ ℝ^d` (`0 < d`) with `0 < T` and `0 < euclideanSurfaceMeasure Ω ΓD`, a nonzero
constant function `c ≠ 0` does not lie in `MemBochnerL2V hd hΩ ΓD T`. -/
private theorem not_memBochnerL2V_const_witness (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {T c : ℝ} (hT : 0 < T) (hc : c ≠ 0) :
    ¬ MemBochnerL2V hd hΩ ΓD T (fun _ ↦ c) := by
  intro hV
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  have hne_Ioo : (ae (volume.restrict (Ioo (0 : ℝ) T))).NeBot :=
    ae_neBot.mpr (by
      rw [ne_eq, Measure.restrict_eq_zero]
      exact (isOpen_Ioo.measure_pos volume ⟨T / 2, half_pos hT, half_lt_self hT⟩).ne')
  obtain ⟨_, ht⟩ := hV.ae_mem.exists
  have hmem : constW1p hfin c ∈ scalarMixedDirichletSubmodule hd hΩ ΓD :=
    ht (constW1p hfin c) (value_constW1p_ae hfin c)
  rw [mem_scalarMixedDirichletSubmodule_iff] at hmem
  have htr : (partialBoundaryTraceL hd hΩ ΓD (constW1p hfin c) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓD] fun _ ↦ c :=
    (partialBoundaryTraceL_ae_eq hd hΩ ΓD (constW1p hfin c)).trans
      (ae_restrict_of_ae (frontierTraceEuclidL_constW1p_ae hd hΩ hfin c))
  have hc0 : (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓD] 0 :=
    htr.symm.trans (hmem ▸ Lp.coeFn_zero ℝ 2 _)
  have hne_Γ :
      (ae ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓD)).NeBot :=
    ae_neBot.mpr (by rw [ne_eq, Measure.restrict_eq_zero]; exact hΓ.ne')
  exact hc hc0.exists.choose_spec

end Witnesses

end PaperLib.PDE
