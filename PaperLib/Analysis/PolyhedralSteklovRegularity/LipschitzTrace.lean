/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.HalfSpaceExtension
public import PaperLib.Analysis.PolyhedralSteklovRegularity.LipschitzForwardTrace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.LipschitzDomain.Localization
import TauCeti.Analysis.Sobolev.Trace.Epigraph.Basic
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Gagliardo `H^{1/2}(∂Ω) → H¹(Ω)` trace-extension theorem on bounded Lipschitz domains

This module completes the proof of the Gagliardo trace-extension theorem
`TauCeti.gagliardo_lipschitz_trace_extension` on any bounded Lipschitz domain
`Ω ⊆ WithLp 2 (ℝ × E)` with `Nontrivial E`:

1. **Lower measure bound**: in each Lipschitz boundary chart, tangential Lebesgue measure on the
   chart parameter set is dominated by the tangential pushforward of boundary surface measure
   (`TauCeti.volume_restrict_le_map_snd_frontierSurfaceMeasure`).
2. **Chart pullback**: multiplying a boundary function `g ∈ H^{1/2}(∂Ω)` by a smooth chart cutoff
   `ψ` and pulling back via the Lipschitz graph parametrization `y ↦ e⁻¹(φ(y), y)` defines a
   bounded linear map `H^{1/2}(∂Ω) → H^{1/2}(E)`.
3. **Chart lifting and trace matching**: composing the chart pullback with
   `TauCeti.halfSpaceExtension`, inverse graph flattening, rigid transport, and a smooth second
   cutoff `η` equal to `1` near `tsupport ψ` yields a local `H¹(Ω)` extension whose boundary trace
   is `ψ g` (verified by approximating via vertical shifts `ε → 0⁺` and using
   `TauCeti.W1p.frontierTrace_ae_eq_of_continuousOn`).
4. **Global assembly**: summing over a boundary partition of unity, extending linearly off
   `H^{1/2}(∂Ω)` via a linear projection, and combining with `TauCeti.exists_forward_trace_bound`
   proves `TauCeti.gagliardo_lipschitz_trace_extension_proof`.

## Main declarations

* `TauCeti.volume_restrict_le_map_snd_frontierSurfaceMeasure`: lower domination of tangential
  Lebesgue measure by pushed-forward boundary surface measure in a Lipschitz chart.
* `TauCeti.gagliardo_lipschitz_trace_extension_proof`: full proof under standard Lean axioms of
  the Gagliardo
  `H¹(Ω) ↔ H^{1/2}(∂Ω)` trace-extension theorem.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set TopologicalSpace Filter Topology
open scoped ENNReal NNReal ContDiff Gradient Distributions

open PaperLib

namespace TauCeti

open PaperLib.Analysis.Convolution

private theorem measurable_lintegral_prod_right_aux
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure β} [IsFiniteMeasure μ]
    {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun x ↦ ∫⁻ y, F (x, y) ∂μ) :=
  hF.lintegral_prod_right'

private theorem measurable_lintegral_prod_right_of_isFinite
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure β}
    (hfin : μ Set.univ < ⊤) {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun x ↦ ∫⁻ y, F (x, y) ∂μ) :=
  @measurable_lintegral_prod_right_aux α β _ _ μ ⟨hfin⟩ F hF

section ChartMeasures

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In a Lipschitz boundary chart, tangential Lebesgue measure on the chart parameter set is
dominated by the pushforward of boundary surface measure under the tangential projection. -/
theorem volume_restrict_le_map_snd_frontierSurfaceMeasure
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : Ω.IsLipschitzChartWith L e φ a b) :
    (volume : Measure E).restrict (normalGraphEmbedding φ ⁻¹' normalCylinder a b) ≤
      ((frontierSurfaceMeasure Ω).restrict
        (frontier Ω ∩ e ⁻¹' normalCylinder a b)).map (fun x ↦ (e x).snd) := by
  let V : Set E := normalGraphEmbedding φ ⁻¹' normalCylinder a b
  let P : Set (WithLp 2 (ℝ × E)) := frontier Ω ∩ e ⁻¹' normalCylinder a b
  let γ : E → WithLp 2 (ℝ × E) := fun y ↦ e.symm (normalGraphEmbedding φ y)
  have hμP : (frontierSurfaceMeasure Ω).restrict P =
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict P :=
    Measure.restrict_restrict_of_subset inter_subset_left
  rw [hμP]
  refine Measure.le_iff.2 fun S hS ↦ ?_
  have hm : Measurable (fun x : WithLp 2 (ℝ × E) ↦ (e x).snd) := e.measurable_snd_apply
  rw [Measure.restrict_apply hS, Measure.map_apply hm hS, Measure.restrict_apply (hm hS)]
  calc
    volume (S ∩ V)
      ≤ μHE[finrank ℝ E] (normalGraphEmbedding φ '' (S ∩ V)) :=
        volume_le_euclideanHausdorffMeasure_normalGraphEmbedding_image φ (S ∩ V)
    _ = μHE[finrank ℝ E] (γ '' (S ∩ V)) := by
        rw [← e.symm.isometry.euclideanHausdorffMeasure_image, image_image]
    _ ≤ μHE[finrank ℝ E] ((fun x ↦ (e x).snd) ⁻¹' S ∩ P) := by
        refine measure_mono ?_
        rintro _ ⟨y, ⟨hyS, hyV⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · simpa [γ] using hyS
        · dsimp only [P]
          rw [← h.image_boundaryParametrization]
          exact ⟨y, hyV, rfl⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem boundaryParametrization_snd_apply
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : Ω.IsLipschitzChartWith L e φ a b) {x : WithLp 2 (ℝ × E)}
    (hx : x ∈ frontier Ω ∩ e ⁻¹' normalCylinder a b) :
    e.symm (normalGraphEmbedding φ (e x).snd) = x := by
  rw [← h.image_boundaryParametrization] at hx
  obtain ⟨y, -, rfl⟩ := hx
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem snd_mem_normalGraphEmbedding_preimage
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : Ω.IsLipschitzChartWith L e φ a b) {x : WithLp 2 (ℝ × E)}
    (hx : x ∈ frontier Ω ∩ e ⁻¹' normalCylinder a b) :
    (e x).snd ∈ normalGraphEmbedding φ ⁻¹' normalCylinder a b := by
  rw [← h.image_boundaryParametrization] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  simpa using hy

private theorem ae_comp_boundaryParametrization_of_ae_frontierSurfaceMeasure
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : Ω.IsLipschitzChartWith L e φ a b) {p : WithLp 2 (ℝ × E) → Prop}
    (hp : ∀ᵐ x ∂frontierSurfaceMeasure Ω, p x) :
    ∀ᵐ y ∂(volume : Measure E).restrict (normalGraphEmbedding φ ⁻¹' normalCylinder a b),
      p (e.symm (normalGraphEmbedding φ y)) := by
  have hμP : (frontierSurfaceMeasure Ω).restrict (frontier Ω ∩ e ⁻¹' normalCylinder a b) =
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier Ω ∩ e ⁻¹' normalCylinder a b) :=
    Measure.restrict_restrict_of_subset inter_subset_left
  have hp' : ∀ᵐ x ∂(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier Ω ∩ e ⁻¹' normalCylinder a b), p x := by
    rw [← hμP]
    exact ae_restrict_of_ae hp
  have hp_P : ∀ᵐ x ∂(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier Ω ∩ e ⁻¹' normalCylinder a b), p (e.symm (normalGraphEmbedding φ (e x).snd)) := by
    filter_upwards [hp',
      ae_restrict_mem (measurableSet_frontier_inter_preimage_normalCylinder Ω e a b)] with x hpx hxP
    rwa [boundaryParametrization_snd_apply h hxP]
  exact h.ae_restrict_frontier_inter_iff.1 hp_P

omit [MeasurableSpace E] [BorelSpace E] in
private theorem abs_sub_le_of_norm_gradient_le
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hgM : ∀ x, ‖∇ ψ x‖ ≤ M) (x y : WithLp 2 (ℝ × E)) :
    |ψ x - ψ y| ≤ M * ‖x - y‖ := by
  have hdiff : ∀ z ∈ (Set.univ : Set (WithLp 2 (ℝ × E))), DifferentiableAt ℝ ψ z := fun z _ ↦
    (hψ.differentiable (by simp)).differentiableAt
  have hfd : ∀ z ∈ (Set.univ : Set (WithLp 2 (ℝ × E))), ‖fderiv ℝ ψ z‖ ≤ M := fun z _ ↦ by
    have h1 := hgM z
    rwa [_root_.gradient, LinearIsometryEquiv.norm_map] at h1
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hfd (mem_univ y) (mem_univ x)

private theorem lintegral_comp_boundaryParametrization_sq_le
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : Ω.IsLipschitzChartWith L e φ a b)
    (g : Lp ℝ 2 (frontierSurfaceMeasure Ω)) :
    let g₀ : WithLp 2 (ℝ × E) → ℝ := (Lp.aestronglyMeasurable g).mk g
    ∫⁻ y in normalGraphEmbedding φ ⁻¹' normalCylinder a b,
        ENNReal.ofReal ((g₀ (e.symm (normalGraphEmbedding φ y))) ^ 2) ≤
      ENNReal.ofReal (‖g‖ ^ 2) := by
  intro g₀
  let V : Set E := normalGraphEmbedding φ ⁻¹' normalCylinder a b
  let P : Set (WithLp 2 (ℝ × E)) := frontier Ω ∩ e ⁻¹' normalCylinder a b
  let γ : E → WithLp 2 (ℝ × E) := fun y ↦ e.symm (normalGraphEmbedding φ y)
  let σ : Measure (WithLp 2 (ℝ × E)) := frontierSurfaceMeasure Ω
  have hP_meas : MeasurableSet P := measurableSet_frontier_inter_preimage_normalCylinder Ω e a b
  have hg₀_meas : Measurable g₀ := (Lp.aestronglyMeasurable g).measurable_mk
  have hg₀_ae : (g : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σ] g₀ := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hγ_meas : Measurable γ := h.lipschitzWith_boundaryParametrization.continuous.measurable
  calc
    ∫⁻ y in V, ENNReal.ofReal ((g₀ (γ y)) ^ 2)
      ≤ ∫⁻ y, ENNReal.ofReal ((g₀ (γ y)) ^ 2) ∂((σ.restrict P).map (fun x ↦ (e x).snd)) :=
        lintegral_mono' (volume_restrict_le_map_snd_frontierSurfaceMeasure h) le_rfl
    _ = ∫⁻ x in P, ENNReal.ofReal ((g₀ (γ (e x).snd)) ^ 2) ∂σ :=
        lintegral_map (((hg₀_meas.comp hγ_meas).pow_const 2).ennreal_ofReal) e.measurable_snd_apply
    _ = ∫⁻ x in P, ENNReal.ofReal ((g₀ x) ^ 2) ∂σ := by
        refine setLIntegral_congr_fun hP_meas fun x hxP ↦ ?_
        dsimp only [γ]
        rw [boundaryParametrization_snd_apply h hxP]
    _ ≤ ∫⁻ x, ENNReal.ofReal ((g₀ x) ^ 2) ∂σ :=
        (lintegral_mono_set (subset_univ P)).trans_eq (setLIntegral_univ _)
    _ = ENNReal.ofReal (‖g‖ ^ 2) := by
        rw [← lintegral_ofReal_norm_sq_eq_ofReal_norm_sq g]
        refine lintegral_congr_ae ?_
        filter_upwards [hg₀_ae] with x hx
        rw [Real.norm_eq_abs, sq_abs, hx]

private def chartPullbackRaw
    {Ω : Set (WithLp 2 (ℝ × E))} {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)}
    {φ : E → ℝ} {a b : ℝ} (ψ : WithLp 2 (ℝ × E) → ℝ)
    (g : Lp ℝ 2 (frontierSurfaceMeasure Ω)) : E → ℝ :=
  (normalGraphEmbedding φ ⁻¹' normalCylinder a b).indicator fun y ↦
    ψ (e.symm (normalGraphEmbedding φ y)) *
      (Lp.aestronglyMeasurable g).mk g (e.symm (normalGraphEmbedding φ y))

private theorem measurable_chartPullbackRaw
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : Ω.IsLipschitzChartWith L e φ a b) {ψ : WithLp 2 (ℝ × E) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (g : Lp ℝ 2 (frontierSurfaceMeasure Ω)) :
    Measurable (chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g) := by
  have hγ_meas : Measurable (fun y : E ↦ e.symm (normalGraphEmbedding φ y)) :=
    h.lipschitzWith_boundaryParametrization.continuous.measurable
  exact ((hψ.continuous.measurable.comp hγ_meas).mul
    ((Lp.aestronglyMeasurable g).measurable_mk.comp hγ_meas)).indicator
      h.measurableSet_normalGraphEmbedding_preimage_normalCylinder

private theorem chartPullbackRaw_ae_eq
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : Ω.IsLipschitzChartWith L e φ a b) (ψ : WithLp 2 (ℝ × E) → ℝ)
    (g : Lp ℝ 2 (frontierSurfaceMeasure Ω)) :
    chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g =ᵐ[volume]
      (normalGraphEmbedding φ ⁻¹' normalCylinder a b).indicator fun y ↦
        ψ (e.symm (normalGraphEmbedding φ y)) * g (e.symm (normalGraphEmbedding φ y)) := by
  let V : Set E := normalGraphEmbedding φ ⁻¹' normalCylinder a b
  have hV_meas : MeasurableSet V := h.measurableSet_normalGraphEmbedding_preimage_normalCylinder
  have hae : ∀ᵐ y ∂(volume : Measure E).restrict V,
      (Lp.aestronglyMeasurable g).mk g (e.symm (normalGraphEmbedding φ y)) =
        g (e.symm (normalGraphEmbedding φ y)) :=
    ae_comp_boundaryParametrization_of_ae_frontierSurfaceMeasure h
      (Lp.aestronglyMeasurable g).ae_eq_mk.symm
  filter_upwards [(ae_restrict_iff' hV_meas).1 hae] with y hy
  by_cases hyV : y ∈ normalGraphEmbedding φ ⁻¹' normalCylinder a b
  · rw [chartPullbackRaw, indicator_of_mem hyV, indicator_of_mem hyV, hy hyV]
  · rw [chartPullbackRaw, indicator_of_notMem hyV, indicator_of_notMem hyV]

private theorem lintegral_chartPullbackRaw_sq_le
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : Ω.IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hψM : ∀ x, |ψ x| ≤ M)
    (g : Lp ℝ 2 (frontierSurfaceMeasure Ω)) :
    ∫⁻ y : E, ENNReal.ofReal
        (‖chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g y‖ ^ 2) ≤
      ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (‖g‖ ^ 2) := by
  let V : Set E := normalGraphEmbedding φ ⁻¹' normalCylinder a b
  let γ : E → WithLp 2 (ℝ × E) := fun y ↦ e.symm (normalGraphEmbedding φ y)
  let g₀ : WithLp 2 (ℝ × E) → ℝ := (Lp.aestronglyMeasurable g).mk g
  have hV_meas : MeasurableSet V := h.measurableSet_normalGraphEmbedding_preimage_normalCylinder
  calc
    ∫⁻ y : E, ENNReal.ofReal (‖chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g y‖ ^ 2)
      = ∫⁻ y in V, ENNReal.ofReal ((ψ (γ y) * g₀ (γ y)) ^ 2) := by
        rw [← lintegral_indicator hV_meas]
        refine lintegral_congr fun y ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        by_cases hy : y ∈ V
        · rw [indicator_of_mem hy]
          dsimp only [chartPullbackRaw, V, γ, g₀] at hy ⊢
          rw [indicator_of_mem hy]
        · rw [indicator_of_notMem hy]
          dsimp only [chartPullbackRaw, V] at hy ⊢
          rw [indicator_of_notMem hy]
          simp
    _ ≤ ∫⁻ y in V, ENNReal.ofReal (M ^ 2) * ENNReal.ofReal ((g₀ (γ y)) ^ 2) := by
        refine lintegral_mono fun y ↦ ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg M)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_pow]
        have hψ2 : (ψ (γ y)) ^ 2 ≤ M ^ 2 := by
          have habs := abs_le.1 (hψM (γ y))
          exact sq_le_sq' (by linarith) habs.2
        exact mul_le_mul_of_nonneg_right hψ2 (sq_nonneg _)
    _ = ENNReal.ofReal (M ^ 2) * ∫⁻ y in V, ENNReal.ofReal ((g₀ (γ y)) ^ 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (‖g‖ ^ 2) :=
        mul_le_mul' le_rfl (lintegral_comp_boundaryParametrization_sq_le h g)

private theorem memLp_chartPullbackRaw
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : Ω.IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x, |ψ x| ≤ M) (g : Lp ℝ 2 (frontierSurfaceMeasure Ω)) :
    MemLp (chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g) 2 (volume : Measure E) :=
  memLp_two_of_lintegral_ofReal_norm_sq_lt_top
    (measurable_chartPullbackRaw h hψ g).aestronglyMeasurable
    (lt_of_le_of_lt (lintegral_chartPullbackRaw_sq_le h hψM g)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))

end ChartMeasures

/-! ### Chart pullback, lifting, trace matching, and global extension -/

section Extension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

private theorem flatSlobodeckijEnergy_chartPullbackRaw_VV_le
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hfin : frontierSurfaceMeasure Ω Set.univ < ⊤)
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : Ω.IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g : Lp ℝ 2 (frontierSurfaceMeasure Ω),
      ∫⁻ y₁ in normalGraphEmbedding φ ⁻¹' normalCylinder a b,
        ∫⁻ y₂ in normalGraphEmbedding φ ⁻¹' normalCylinder a b,
          ENNReal.ofReal
            ((chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g y₁ -
                chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g y₂) ^ 2 /
              ‖y₁ - y₂‖ ^ ((finrank ℝ E : ℝ) + 1)) ≤
        ENNReal.ofReal C₁ * boundarySlobodeckijEnergy Ω (1 / 2) (by norm_num) (by norm_num) g +
          ENNReal.ofReal C₂ * ENNReal.ofReal (‖g‖ ^ 2) := by
  let d : ℕ := finrank ℝ E
  let α : ℝ := (d : ℝ) + 1
  let V : Set E := normalGraphEmbedding φ ⁻¹' normalCylinder a b
  let P : Set (WithLp 2 (ℝ × E)) := frontier Ω ∩ e ⁻¹' normalCylinder a b
  let γ : E → WithLp 2 (ℝ × E) := fun y ↦ e.symm (normalGraphEmbedding φ y)
  let σ : Measure (WithLp 2 (ℝ × E)) := frontierSurfaceMeasure Ω
  have hd : 1 ≤ d := Module.finrank_pos (R := ℝ) (M := E)
  have hb_pos : 0 < b := ((isLipschitzChartWith_iff ..).1 h).2.1
  have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hV_meas : MeasurableSet V := h.measurableSet_normalGraphEmbedding_preimage_normalCylinder
  have hP_meas : MeasurableSet P := measurableSet_frontier_inter_preimage_normalCylinder Ω e a b
  have hγ_meas : Measurable γ := h.lipschitzWith_boundaryParametrization.continuous.measurable
  have hγ_inj : Function.Injective γ := e.symm.injective.comp (injective_normalGraphEmbedding φ)
  have hvol_lt : volume (ball (0 : E) 1) < ⊤ := measure_ball_lt_top
  let C₁ : ℝ := 2 * M ^ 2 * ((L : ℝ) + 1) ^ α
  let C₂ : ℝ := 2 * (M * ((L : ℝ) + 1)) ^ 2 * (2 ^ d * (2 * b)) * (volume (ball (0 : E) 1)).toReal
  refine ⟨C₁, C₂, by positivity, by positivity, fun g ↦ ?_⟩
  let g₀ : WithLp 2 (ℝ × E) → ℝ := (Lp.aestronglyMeasurable g).mk g
  have hg₀_meas : Measurable g₀ := (Lp.aestronglyMeasurable g).measurable_mk
  have hg₀_ae : (g : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σ] g₀ := (Lp.aestronglyMeasurable g).ae_eq_mk
  let K_σ : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal ((g₀ p.1 - g₀ p.2) ^ 2 / ‖p.1 - p.2‖ ^ α)
  have hKσ_meas : Measurable K_σ :=
    (((hg₀_meas.comp measurable_fst).sub (hg₀_meas.comp measurable_snd)).pow_const 2
      |>.div ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const α)
      |>.ennreal_ofReal)
  let A_σ : WithLp 2 (ℝ × E) → ℝ≥0∞ := fun x₁ ↦ ∫⁻ x₂, K_σ (x₁, x₂) ∂σ
  have hAσ_meas : Measurable A_σ := measurable_lintegral_prod_right_of_isFinite hfin hKσ_meas
  have hinner : ∀ y₁ ∈ V,
      ∫⁻ y₂ in V,
          ENNReal.ofReal
            ((chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g y₁ -
                chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g y₂) ^ 2 /
              ‖y₁ - y₂‖ ^ α) ≤
        ENNReal.ofReal C₁ * A_σ (γ y₁) + ENNReal.ofReal C₂ * ENNReal.ofReal ((g₀ (γ y₁)) ^ 2) := by
    intro y₁ hy₁
    have hpt : ∀ y₂ ∈ V,
        ENNReal.ofReal
          ((chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g y₁ -
              chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g y₂) ^ 2 /
            ‖y₁ - y₂‖ ^ α) ≤
          ENNReal.ofReal C₁ * K_σ (γ y₁, γ y₂) +
            ENNReal.ofReal (2 * (M * ((L : ℝ) + 1)) ^ 2 * (g₀ (γ y₁)) ^ 2) *
              ENNReal.ofReal ((‖y₂ - y₁‖ ^ (d - 1))⁻¹) := by
      intro y₂ hy₂
      have hf1 : chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g y₁ =
          ψ (γ y₁) * g₀ (γ y₁) := indicator_of_mem hy₁ _
      have hf2 : chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g y₂ =
          ψ (γ y₂) * g₀ (γ y₂) := indicator_of_mem hy₂ _
      rw [hf1, hf2]
      have hdiff_sq : (ψ (γ y₁) * g₀ (γ y₁) - ψ (γ y₂) * g₀ (γ y₂)) ^ 2 ≤
          2 * M ^ 2 * (g₀ (γ y₁) - g₀ (γ y₂)) ^ 2 +
            2 * (M * ((L : ℝ) + 1)) ^ 2 * (g₀ (γ y₁)) ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
        have hdecomp : ψ (γ y₁) * g₀ (γ y₁) - ψ (γ y₂) * g₀ (γ y₂) =
            ψ (γ y₂) * (g₀ (γ y₁) - g₀ (γ y₂)) + (ψ (γ y₁) - ψ (γ y₂)) * g₀ (γ y₁) := by ring
        rw [hdecomp]
        have h1 : (ψ (γ y₂) * (g₀ (γ y₁) - g₀ (γ y₂)) +
            (ψ (γ y₁) - ψ (γ y₂)) * g₀ (γ y₁)) ^ 2 ≤
            2 * (ψ (γ y₂) * (g₀ (γ y₁) - g₀ (γ y₂))) ^ 2 +
              2 * ((ψ (γ y₁) - ψ (γ y₂)) * g₀ (γ y₁)) ^ 2 := by
          nlinarith [sq_nonneg (ψ (γ y₂) * (g₀ (γ y₁) - g₀ (γ y₂)) -
            (ψ (γ y₁) - ψ (γ y₂)) * g₀ (γ y₁))]
        have hψ2 : (ψ (γ y₂)) ^ 2 ≤ M ^ 2 := by
          have habs := abs_le.1 (hψM (γ y₂))
          exact sq_le_sq' (by linarith) habs.2
        have hlip_γ : ‖γ y₁ - γ y₂‖ ≤ ((L : ℝ) + 1) * ‖y₁ - y₂‖ := by
          have hl := h.lipschitzWith_boundaryParametrization.dist_le_mul y₁ y₂
          simpa only [dist_eq_norm, NNReal.coe_add, NNReal.coe_one] using hl
        have hlip_ψ : |ψ (γ y₁) - ψ (γ y₂)| ≤ M * ((L : ℝ) + 1) * ‖y₁ - y₂‖ := by
          calc
            |ψ (γ y₁) - ψ (γ y₂)| ≤ M * ‖γ y₁ - γ y₂‖ :=
              abs_sub_le_of_norm_gradient_le hψ hgM (γ y₁) (γ y₂)
            _ ≤ M * (((L : ℝ) + 1) * ‖y₁ - y₂‖) := mul_le_mul_of_nonneg_left hlip_γ hM
            _ = M * ((L : ℝ) + 1) * ‖y₁ - y₂‖ := by ring
        have hψdiff2 : (ψ (γ y₁) - ψ (γ y₂)) ^ 2 ≤
            (M * ((L : ℝ) + 1) * ‖y₁ - y₂‖) ^ 2 := by
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (ψ (γ y₁) - ψ (γ y₂))]) hlip_ψ
        nlinarith [sq_nonneg (g₀ (γ y₁) - g₀ (γ y₂)), sq_nonneg (g₀ (γ y₁))]
      have hterm1 : (g₀ (γ y₁) - g₀ (γ y₂)) ^ 2 / ‖y₁ - y₂‖ ^ α ≤
          ((L : ℝ) + 1) ^ α * ((g₀ (γ y₁) - g₀ (γ y₂)) ^ 2 / ‖γ y₁ - γ y₂‖ ^ α) := by
        by_cases heq : y₁ = y₂
        · simp [heq]
        · have hy_pos : 0 < ‖y₁ - y₂‖ := norm_pos_iff.2 (sub_ne_zero.2 heq)
          have hγ_pos : 0 < ‖γ y₁ - γ y₂‖ :=
            norm_pos_iff.2 (sub_ne_zero.2 fun h0 ↦ heq (hγ_inj h0))
          have hlip_γ : ‖γ y₁ - γ y₂‖ ≤ ((L : ℝ) + 1) * ‖y₁ - y₂‖ := by
            have hl := h.lipschitzWith_boundaryParametrization.dist_le_mul y₁ y₂
            simpa only [dist_eq_norm, NNReal.coe_add, NNReal.coe_one] using hl
          have hpow : ‖γ y₁ - γ y₂‖ ^ α ≤ ((L : ℝ) + 1) ^ α * ‖y₁ - y₂‖ ^ α :=
            (Real.rpow_le_rpow (norm_nonneg _) hlip_γ (by positivity)).trans_eq
              (Real.mul_rpow hL1_pos.le (norm_nonneg _))
          have hinv : (‖y₁ - y₂‖ ^ α)⁻¹ ≤ ((L : ℝ) + 1) ^ α * (‖γ y₁ - γ y₂‖ ^ α)⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hγ_pos α),
              inv_mul_le_iff₀ (Real.rpow_pos_of_pos hy_pos α)]
            simpa only [mul_comm] using hpow
          calc
            (g₀ (γ y₁) - g₀ (γ y₂)) ^ 2 / ‖y₁ - y₂‖ ^ α
              = (g₀ (γ y₁) - g₀ (γ y₂)) ^ 2 * (‖y₁ - y₂‖ ^ α)⁻¹ := div_eq_mul_inv _ _
            _ ≤ (g₀ (γ y₁) - g₀ (γ y₂)) ^ 2 * (((L : ℝ) + 1) ^ α * (‖γ y₁ - γ y₂‖ ^ α)⁻¹) :=
                mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
            _ = ((L : ℝ) + 1) ^ α * ((g₀ (γ y₁) - g₀ (γ y₂)) ^ 2 / ‖γ y₁ - γ y₂‖ ^ α) := by
                rw [div_eq_mul_inv]; ring
      have hterm2 : ‖y₁ - y₂‖ ^ 2 / ‖y₁ - y₂‖ ^ α ≤ (‖y₂ - y₁‖ ^ (d - 1))⁻¹ := by
        rw [norm_sub_rev y₂ y₁]
        by_cases heq : y₁ = y₂
        · simp [heq]
        · have hy_pos : 0 < ‖y₁ - y₂‖ := norm_pos_iff.2 (sub_ne_zero.2 heq)
          have hrpow : ‖y₁ - y₂‖ ^ α = ‖y₁ - y₂‖ ^ (d + 1) := by
            rw [show α = ((d + 1 : ℕ) : ℝ) by simp [α], Real.rpow_natCast]
          have hsplit : ‖y₁ - y₂‖ ^ (d + 1) = ‖y₁ - y₂‖ ^ (d - 1) * ‖y₁ - y₂‖ ^ 2 := by
            rw [← pow_add, show (d - 1) + 2 = d + 1 by omega]
          rw [hrpow, hsplit, div_eq_mul_inv, mul_inv]
          have hne : ‖y₁ - y₂‖ ^ 2 ≠ 0 := by positivity
          field_simp [hne]
          rfl
      have hreal : (ψ (γ y₁) * g₀ (γ y₁) - ψ (γ y₂) * g₀ (γ y₂)) ^ 2 / ‖y₁ - y₂‖ ^ α ≤
          C₁ * ((g₀ (γ y₁) - g₀ (γ y₂)) ^ 2 / ‖γ y₁ - γ y₂‖ ^ α) +
            2 * (M * ((L : ℝ) + 1)) ^ 2 * (g₀ (γ y₁)) ^ 2 * (‖y₂ - y₁‖ ^ (d - 1))⁻¹ := by
        have hden : 0 ≤ ‖y₁ - y₂‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α
        calc
          (ψ (γ y₁) * g₀ (γ y₁) - ψ (γ y₂) * g₀ (γ y₂)) ^ 2 / ‖y₁ - y₂‖ ^ α
            ≤ (2 * M ^ 2 * (g₀ (γ y₁) - g₀ (γ y₂)) ^ 2 +
                2 * (M * ((L : ℝ) + 1)) ^ 2 * (g₀ (γ y₁)) ^ 2 * ‖y₁ - y₂‖ ^ 2) /
                ‖y₁ - y₂‖ ^ α := div_le_div_of_nonneg_right hdiff_sq hden
          _ = 2 * M ^ 2 * ((g₀ (γ y₁) - g₀ (γ y₂)) ^ 2 / ‖y₁ - y₂‖ ^ α) +
                2 * (M * ((L : ℝ) + 1)) ^ 2 * (g₀ (γ y₁)) ^ 2 *
                  (‖y₁ - y₂‖ ^ 2 / ‖y₁ - y₂‖ ^ α) := by rw [add_div]; ring
          _ ≤ 2 * M ^ 2 * (((L : ℝ) + 1) ^ α *
                  ((g₀ (γ y₁) - g₀ (γ y₂)) ^ 2 / ‖γ y₁ - γ y₂‖ ^ α)) +
                2 * (M * ((L : ℝ) + 1)) ^ 2 * (g₀ (γ y₁)) ^ 2 * (‖y₂ - y₁‖ ^ (d - 1))⁻¹ := by
              refine add_le_add (mul_le_mul_of_nonneg_left hterm1 (by positivity))
                (mul_le_mul_of_nonneg_left hterm2 (by positivity))
          _ = C₁ * ((g₀ (γ y₁) - g₀ (γ y₂)) ^ 2 / ‖γ y₁ - γ y₂‖ ^ α) +
                2 * (M * ((L : ℝ) + 1)) ^ 2 * (g₀ (γ y₁)) ^ 2 * (‖y₂ - y₁‖ ^ (d - 1))⁻¹ := by
              simp only [C₁]; ring
      calc
        ENNReal.ofReal ((ψ (γ y₁) * g₀ (γ y₁) - ψ (γ y₂) * g₀ (γ y₂)) ^ 2 / ‖y₁ - y₂‖ ^ α)
          ≤ ENNReal.ofReal (C₁ * ((g₀ (γ y₁) - g₀ (γ y₂)) ^ 2 / ‖γ y₁ - γ y₂‖ ^ α) +
              2 * (M * ((L : ℝ) + 1)) ^ 2 * (g₀ (γ y₁)) ^ 2 * (‖y₂ - y₁‖ ^ (d - 1))⁻¹) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal C₁ * K_σ (γ y₁, γ y₂) +
              ENNReal.ofReal (2 * (M * ((L : ℝ) + 1)) ^ 2 * (g₀ (γ y₁)) ^ 2) *
                ENNReal.ofReal ((‖y₂ - y₁‖ ^ (d - 1))⁻¹) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (p := C₁) (by positivity),
              ENNReal.ofReal_mul (p := 2 * (M * ((L : ℝ) + 1)) ^ 2 * (g₀ (γ y₁)) ^ 2)
                (by positivity)]
    have hK₁_meas : Measurable (fun y₂ : E ↦ ENNReal.ofReal C₁ * K_σ (γ y₁, γ y₂)) :=
      measurable_const.mul (hKσ_meas.comp (measurable_const.prodMk hγ_meas))
    have hI₁ : ∫⁻ y₂ in V, ENNReal.ofReal C₁ * K_σ (γ y₁, γ y₂) ≤
        ENNReal.ofReal C₁ * A_σ (γ y₁) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul' le_rfl ?_
      calc
        ∫⁻ y₂ in V, K_σ (γ y₁, γ y₂)
          ≤ ∫⁻ y₂, K_σ (γ y₁, γ y₂) ∂((σ.restrict P).map (fun x ↦ (e x).snd)) :=
            lintegral_mono' (volume_restrict_le_map_snd_frontierSurfaceMeasure h) le_rfl
        _ = ∫⁻ x₂ in P, K_σ (γ y₁, γ (e x₂).snd) ∂σ :=
            lintegral_map (hKσ_meas.comp (measurable_const.prodMk hγ_meas)) e.measurable_snd_apply
        _ = ∫⁻ x₂ in P, K_σ (γ y₁, x₂) ∂σ := by
            refine setLIntegral_congr_fun hP_meas fun x₂ hx₂ ↦ ?_
            dsimp only [γ]
            rw [boundaryParametrization_snd_apply h hx₂]
        _ ≤ A_σ (γ y₁) := (lintegral_mono_set (subset_univ P)).trans_eq (setLIntegral_univ _)
    have hI₂ : ∫⁻ y₂ in V,
          ENNReal.ofReal (2 * (M * ((L : ℝ) + 1)) ^ 2 * (g₀ (γ y₁)) ^ 2) *
            ENNReal.ofReal ((‖y₂ - y₁‖ ^ (d - 1))⁻¹) ≤
        ENNReal.ofReal C₂ * ENNReal.ofReal ((g₀ (γ y₁)) ^ 2) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hV_sub_ball : V ⊆ (fun y₂ : E ↦ y₂ - y₁) ⁻¹' ball (0 : E) (2 * b) := by
        intro y₂ hy₂
        have h1 : ‖y₁‖ < b := by
          simpa [normalGraphEmbedding_snd] using (mem_normalCylinder.1 hy₁).2.2
        have h2 : ‖y₂‖ < b := by
          simpa [normalGraphEmbedding_snd] using (mem_normalCylinder.1 hy₂).2.2
        rw [mem_preimage, mem_ball_zero_iff]
        exact (norm_sub_le y₂ y₁).trans_lt (by linarith)
      have hball_le : ∫⁻ y₂ in V, ENNReal.ofReal ((‖y₂ - y₁‖ ^ (d - 1))⁻¹) ≤
          ENNReal.ofReal (2 ^ d * (2 * b)) * volume (ball (0 : E) 1) := by
        calc
          ∫⁻ y₂ in V, ENNReal.ofReal ((‖y₂ - y₁‖ ^ (d - 1))⁻¹)
            ≤ ∫⁻ y₂ in (fun y₂ : E ↦ y₂ - y₁) ⁻¹' ball (0 : E) (2 * b),
                ENNReal.ofReal ((‖y₂ - y₁‖ ^ (d - 1))⁻¹) := lintegral_mono_set hV_sub_ball
          _ = ∫⁻ h in ball (0 : E) (2 * b), ENNReal.ofReal ((‖h‖ ^ (d - 1))⁻¹) :=
              (measurePreserving_sub_right (volume : Measure E) y₁).setLIntegral_comp_preimage_emb
                (measurableEmbedding_subRight y₁)
                (fun h : E ↦ ENNReal.ofReal ((‖h‖ ^ (d - 1))⁻¹)) (ball (0 : E) (2 * b))
          _ ≤ ENNReal.ofReal (2 ^ d * (2 * b)) * volume (ball (0 : E) 1) :=
              lintegral_ball_inv_pow_pred_le (R := 2 * b) (by positivity)
      calc
        ENNReal.ofReal (2 * (M * ((L : ℝ) + 1)) ^ 2 * (g₀ (γ y₁)) ^ 2) *
            ∫⁻ y₂ in V, ENNReal.ofReal ((‖y₂ - y₁‖ ^ (d - 1))⁻¹)
          ≤ ENNReal.ofReal (2 * (M * ((L : ℝ) + 1)) ^ 2 * (g₀ (γ y₁)) ^ 2) *
              (ENNReal.ofReal (2 ^ d * (2 * b)) * volume (ball (0 : E) 1)) :=
            mul_le_mul' le_rfl hball_le
        _ = ENNReal.ofReal C₂ * ENNReal.ofReal ((g₀ (γ y₁)) ^ 2) := by
            rw [← ENNReal.ofReal_toReal hvol_lt.ne,
              ENNReal.ofReal_mul (by positivity), mul_right_comm, ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    calc
      ∫⁻ y₂ in V,
          ENNReal.ofReal
            ((chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g y₁ -
                chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g y₂) ^ 2 /
              ‖y₁ - y₂‖ ^ α)
        ≤ ∫⁻ y₂ in V, (ENNReal.ofReal C₁ * K_σ (γ y₁, γ y₂) +
            ENNReal.ofReal (2 * (M * ((L : ℝ) + 1)) ^ 2 * (g₀ (γ y₁)) ^ 2) *
              ENNReal.ofReal ((‖y₂ - y₁‖ ^ (d - 1))⁻¹)) :=
          setLIntegral_mono_ae' hV_meas (Filter.Eventually.of_forall hpt)
      _ = (∫⁻ y₂ in V, ENNReal.ofReal C₁ * K_σ (γ y₁, γ y₂)) +
            ∫⁻ y₂ in V, ENNReal.ofReal (2 * (M * ((L : ℝ) + 1)) ^ 2 * (g₀ (γ y₁)) ^ 2) *
              ENNReal.ofReal ((‖y₂ - y₁‖ ^ (d - 1))⁻¹) :=
          lintegral_add_left hK₁_meas _
      _ ≤ ENNReal.ofReal C₁ * A_σ (γ y₁) + ENNReal.ofReal C₂ * ENNReal.ofReal ((g₀ (γ y₁)) ^ 2) :=
          add_le_add hI₁ hI₂
  have houter₁ : ∫⁻ y₁ in V, ENNReal.ofReal C₁ * A_σ (γ y₁) ≤
      ENNReal.ofReal C₁ * boundarySlobodeckijEnergy Ω (1 / 2) (by norm_num) (by norm_num) g := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul' le_rfl ?_
    calc
      ∫⁻ y₁ in V, A_σ (γ y₁)
        ≤ ∫⁻ y₁, A_σ (γ y₁) ∂((σ.restrict P).map (fun x ↦ (e x).snd)) :=
          lintegral_mono' (volume_restrict_le_map_snd_frontierSurfaceMeasure h) le_rfl
      _ = ∫⁻ x₁ in P, A_σ (γ (e x₁).snd) ∂σ :=
          lintegral_map (hAσ_meas.comp hγ_meas) e.measurable_snd_apply
      _ = ∫⁻ x₁ in P, A_σ x₁ ∂σ := by
          refine setLIntegral_congr_fun hP_meas fun x₁ hx₁ ↦ ?_
          dsimp only [γ]
          rw [boundaryParametrization_snd_apply h hx₁]
      _ ≤ ∫⁻ x₁, A_σ x₁ ∂σ := (lintegral_mono_set (subset_univ P)).trans_eq (setLIntegral_univ _)
      _ = boundarySlobodeckijEnergy Ω (1 / 2) (by norm_num) (by norm_num) g := by
          rw [boundarySlobodeckijEnergy_congr_ae hg₀_ae, boundarySlobodeckijEnergy_def]
          simp only [A_σ, K_σ, α, d, σ]
          norm_num
  have houter₂ : ∫⁻ y₁ in V, ENNReal.ofReal C₂ * ENNReal.ofReal ((g₀ (γ y₁)) ^ 2) ≤
      ENNReal.ofReal C₂ * ENNReal.ofReal (‖g‖ ^ 2) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (lintegral_comp_boundaryParametrization_sq_le h g)
  calc
    ∫⁻ y₁ in V, ∫⁻ y₂ in V,
        ENNReal.ofReal
          ((chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g y₁ -
              chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g y₂) ^ 2 /
            ‖y₁ - y₂‖ ^ α)
      ≤ ∫⁻ y₁ in V, (ENNReal.ofReal C₁ * A_σ (γ y₁) +
          ENNReal.ofReal C₂ * ENNReal.ofReal ((g₀ (γ y₁)) ^ 2)) :=
        setLIntegral_mono_ae' hV_meas (Filter.Eventually.of_forall hinner)
    _ = (∫⁻ y₁ in V, ENNReal.ofReal C₁ * A_σ (γ y₁)) +
          ∫⁻ y₁ in V, ENNReal.ofReal C₂ * ENNReal.ofReal ((g₀ (γ y₁)) ^ 2) :=
        lintegral_add_left (measurable_const.mul (hAσ_meas.comp hγ_meas)) _
    _ ≤ ENNReal.ofReal C₁ * boundarySlobodeckijEnergy Ω (1 / 2) (by norm_num) (by norm_num) g +
          ENNReal.ofReal C₂ * ENNReal.ofReal (‖g‖ ^ 2) :=
        add_le_add houter₁ houter₂

private theorem flatSlobodeckijEnergy_chartPullbackRaw_le
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hfin : frontierSurfaceMeasure Ω Set.univ < ⊤)
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : Ω.IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) :
    ∃ C_E : ℝ, 0 ≤ C_E ∧ ∀ g : Lp ℝ 2 (frontierSurfaceMeasure Ω),
      flatSlobodeckijEnergy (chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g) ≤
        ENNReal.ofReal C_E *
          (ENNReal.ofReal (‖g‖ ^ 2) +
            boundarySlobodeckijEnergy Ω (1 / 2) (by norm_num) (by norm_num) g) := by
  let d : ℕ := finrank ℝ E
  let α : ℝ := (d : ℝ) + 1
  let V : Set E := normalGraphEmbedding φ ⁻¹' normalCylinder a b
  let γ : E → WithLp 2 (ℝ × E) := fun y ↦ e.symm (normalGraphEmbedding φ y)
  have hV_open : IsOpen V :=
    (isOpen_normalCylinder a b).preimage h.lipschitzWith.normalGraphEmbedding.continuous
  have hV_meas : MeasurableSet V := hV_open.measurableSet
  have hγ_cont : Continuous γ := h.lipschitzWith_boundaryParametrization.continuous
  let K_E : Set E := γ ⁻¹' tsupport ψ
  have hKE_sub_V : K_E ⊆ V := fun y hy ↦ by
    have hmem : γ y ∈ e ⁻¹' normalCylinder a b := hs hy
    simpa [V, γ] using hmem
  have hV_sub_ball : V ⊆ ball (0 : E) b := fun y hy ↦ by
    simpa [mem_ball, dist_zero_right, normalGraphEmbedding_snd] using (mem_normalCylinder.1 hy).2.2
  have hKE_cpt : IsCompact K_E :=
    isCompact_of_isClosed_isBounded ((isClosed_tsupport ψ).preimage hγ_cont)
      (isBounded_ball.subset (hKE_sub_V.trans hV_sub_ball))
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_dist_of_isCompact_subset_isOpen hKE_cpt hV_open hKE_sub_V
  obtain ⟨C₁, C₂, hC₁, hC₂, hVV⟩ :=
    flatSlobodeckijEnergy_chartPullbackRaw_VV_le hfin h hψ hM hψM hgM
  have hvol_lt : volume (ball (0 : E) 1) < ⊤ := measure_ball_lt_top
  let C₃ : ℝ := 2 ^ (d + 1) * (δ / 2)⁻¹ * (volume (ball (0 : E) 1)).toReal * M ^ 2
  have hC₃ : 0 ≤ C₃ := by positivity
  let C_E : ℝ := max C₁ (C₂ + 2 * C₃)
  refine ⟨C_E, le_trans hC₁ (le_max_left _ _), fun g ↦ ?_⟩
  let f : E → ℝ := chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g
  have hf_meas : Measurable f := measurable_chartPullbackRaw h hψ g
  let F : E × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal ((f p.1 - f p.2) ^ 2 / ‖p.1 - p.2‖ ^ α)
  have hF_meas : Measurable F :=
    (((hf_meas.comp measurable_fst).sub (hf_meas.comp measurable_snd)).pow_const 2
      |>.div ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const α)
      |>.ennreal_ofReal)
  have hF_symm : ∀ y₁ y₂ : E, F (y₂, y₁) = F (y₁, y₂) := fun y₁ y₂ ↦ by
    simp only [F, norm_sub_rev y₂ y₁]
    congr 2
    ring
  have hsplit : ∫⁻ y₁ : E, ∫⁻ y₂ : E, F (y₁, y₂) =
      (∫⁻ y₁ in V, ∫⁻ y₂ in V, F (y₁, y₂)) +
      (∫⁻ y₁ in V, ∫⁻ y₂ in Vᶜ, F (y₁, y₂)) +
      (∫⁻ y₁ in Vᶜ, ∫⁻ y₂ in V, F (y₁, y₂)) +
      (∫⁻ y₁ in Vᶜ, ∫⁻ y₂ in Vᶜ, F (y₁, y₂)) := by
    have hinner_split : ∀ y₁ : E,
        ∫⁻ y₂ : E, F (y₁, y₂) =
          (∫⁻ y₂ in V, F (y₁, y₂)) + (∫⁻ y₂ in Vᶜ, F (y₁, y₂)) := fun y₁ ↦
      (lintegral_add_compl (fun y₂ ↦ F (y₁, y₂)) hV_meas).symm
    simp_rw [hinner_split]
    rw [← lintegral_add_compl _ hV_meas,
      lintegral_add_left (hF_meas.lintegral_prod_right'),
      lintegral_add_left (hF_meas.lintegral_prod_right')]
    ring
  have hVcVc : ∫⁻ y₁ in Vᶜ, ∫⁻ y₂ in Vᶜ, F (y₁, y₂) = 0 := by
    refine (setLIntegral_congr_fun hV_meas.compl fun y₁ hy₁ ↦ ?_).trans lintegral_zero
    refine (setLIntegral_congr_fun hV_meas.compl fun y₂ hy₂ ↦ ?_).trans lintegral_zero
    have h1 : f y₁ = 0 := indicator_of_notMem hy₁ _
    have h2 : f y₂ = 0 := indicator_of_notMem hy₂ _
    simp [F, h1, h2]
  have hVVc : ∫⁻ y₁ in V, ∫⁻ y₂ in Vᶜ, F (y₁, y₂) ≤
      ENNReal.ofReal C₃ * ENNReal.ofReal (‖g‖ ^ 2) := by
    have hinner : ∀ y₁ ∈ V,
        ∫⁻ y₂ in Vᶜ, F (y₁, y₂) ≤
          ENNReal.ofReal (2 ^ (d + 1) * (δ / 2)⁻¹) * volume (ball (0 : E) 1) *
            ENNReal.ofReal ((f y₁) ^ 2) := by
      intro y₁ _
      by_cases hy₁K : y₁ ∈ K_E
      · have hVc_sub : Vᶜ ⊆ (fun y₂ : E ↦ y₂ - y₁) ⁻¹' {h : E | δ / 2 < ‖h‖} := by
          intro y₂ hy₂
          have hdist : δ ≤ ‖y₂ - y₁‖ := by
            rw [norm_sub_rev, ← dist_eq_norm]
            exact hsep y₁ hy₁K y₂ hy₂
          change δ / 2 < ‖y₂ - y₁‖
          linarith
        calc
          ∫⁻ y₂ in Vᶜ, F (y₁, y₂)
            = ∫⁻ y₂ in Vᶜ, ENNReal.ofReal ((f y₁) ^ 2) *
                ENNReal.ofReal ((‖y₂ - y₁‖ ^ (d + 1))⁻¹) := by
              refine setLIntegral_congr_fun hV_meas.compl fun y₂ hy₂ ↦ ?_
              have h2 : f y₂ = 0 := indicator_of_notMem hy₂ _
              simp only [F, h2, sub_zero]
              rw [norm_sub_rev y₂ y₁, show α = ((d + 1 : ℕ) : ℝ) by simp [α],
                Real.rpow_natCast, div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _)]
          _ = ENNReal.ofReal ((f y₁) ^ 2) *
                ∫⁻ y₂ in Vᶜ, ENNReal.ofReal ((‖y₂ - y₁‖ ^ (d + 1))⁻¹) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal ((f y₁) ^ 2) *
                ∫⁻ y₂ in (fun y₂ : E ↦ y₂ - y₁) ⁻¹' {h : E | δ / 2 < ‖h‖},
                  ENNReal.ofReal ((‖y₂ - y₁‖ ^ (d + 1))⁻¹) :=
              mul_le_mul' le_rfl (lintegral_mono_set hVc_sub)
          _ = ENNReal.ofReal ((f y₁) ^ 2) *
                ∫⁻ h in {h : E | δ / 2 < ‖h‖}, ENNReal.ofReal ((‖h‖ ^ (d + 1))⁻¹) := by
              rw [(measurePreserving_sub_right (volume : Measure E) y₁)
                |>.setLIntegral_comp_preimage_emb (measurableEmbedding_subRight y₁)
                (fun h : E ↦ ENNReal.ofReal ((‖h‖ ^ (d + 1))⁻¹)) {h : E | δ / 2 < ‖h‖}]
          _ ≤ ENNReal.ofReal ((f y₁) ^ 2) *
                (ENNReal.ofReal (2 ^ (d + 1) * (δ / 2)⁻¹) * volume (ball (0 : E) 1)) :=
              mul_le_mul' le_rfl (lintegral_exterior_inv_pow_succ_le (a := δ / 2) (half_pos hδ))
          _ = ENNReal.ofReal (2 ^ (d + 1) * (δ / 2)⁻¹) * volume (ball (0 : E) 1) *
                ENNReal.ofReal ((f y₁) ^ 2) := by ring
      · have hψ0 : ψ (γ y₁) = 0 := image_eq_zero_of_notMem_tsupport hy₁K
        have hf1 : f y₁ = 0 := by
          by_cases hy₁V : y₁ ∈ V <;> simp [f, chartPullbackRaw, V, γ, hy₁V, hψ0]
        have hzero : ∫⁻ y₂ in Vᶜ, F (y₁, y₂) = 0 := by
          refine (setLIntegral_congr_fun hV_meas.compl fun y₂ hy₂ ↦ ?_).trans lintegral_zero
          have h2 : f y₂ = 0 := indicator_of_notMem hy₂ _
          simp [F, hf1, h2]
        rw [hzero]
        exact bot_le
    calc
      ∫⁻ y₁ in V, ∫⁻ y₂ in Vᶜ, F (y₁, y₂)
        ≤ ∫⁻ y₁ in V, ENNReal.ofReal (2 ^ (d + 1) * (δ / 2)⁻¹) * volume (ball (0 : E) 1) *
            ENNReal.ofReal ((f y₁) ^ 2) :=
          setLIntegral_mono_ae' hV_meas (Filter.Eventually.of_forall hinner)
      _ = ENNReal.ofReal (2 ^ (d + 1) * (δ / 2)⁻¹) * volume (ball (0 : E) 1) *
            ∫⁻ y₁ in V, ENNReal.ofReal ((f y₁) ^ 2) :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_lt.ne)
      _ ≤ ENNReal.ofReal (2 ^ (d + 1) * (δ / 2)⁻¹) * volume (ball (0 : E) 1) *
            (ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (‖g‖ ^ 2)) := by
          refine mul_le_mul' le_rfl ?_
          have hle := lintegral_chartPullbackRaw_sq_le h hψM g
          refine ((lintegral_mono_set (subset_univ V)).trans_eq (setLIntegral_univ _)).trans ?_
          simpa only [f, Real.norm_eq_abs, sq_abs] using hle
      _ = ENNReal.ofReal C₃ * ENNReal.ofReal (‖g‖ ^ 2) := by
          rw [← ENNReal.ofReal_toReal hvol_lt.ne, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hVcV : ∫⁻ y₁ in Vᶜ, ∫⁻ y₂ in V, F (y₁, y₂) = ∫⁻ y₁ in V, ∫⁻ y₂ in Vᶜ, F (y₁, y₂) := by
    rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    refine lintegral_congr fun y₂ ↦ lintegral_congr fun y₁ ↦ (hF_symm y₁ y₂).symm
  rw [flatSlobodeckijEnergy_def]
  change ∫⁻ y₁ : E, ∫⁻ y₂ : E, F (y₁, y₂) ≤ _
  rw [hsplit, hVcVc, add_zero, hVcV]
  calc
    (∫⁻ y₁ in V, ∫⁻ y₂ in V, F (y₁, y₂)) +
      (∫⁻ y₁ in V, ∫⁻ y₂ in Vᶜ, F (y₁, y₂)) +
      (∫⁻ y₁ in V, ∫⁻ y₂ in Vᶜ, F (y₁, y₂))
      ≤ (ENNReal.ofReal C₁ * boundarySlobodeckijEnergy Ω (1 / 2) (by norm_num) (by norm_num) g +
          ENNReal.ofReal C₂ * ENNReal.ofReal (‖g‖ ^ 2)) +
          ENNReal.ofReal C₃ * ENNReal.ofReal (‖g‖ ^ 2) +
          ENNReal.ofReal C₃ * ENNReal.ofReal (‖g‖ ^ 2) :=
        add_le_add (add_le_add (hVV g) hVVc) hVVc
    _ = ENNReal.ofReal (C₂ + 2 * C₃) * ENNReal.ofReal (‖g‖ ^ 2) +
          ENNReal.ofReal C₁ *
            boundarySlobodeckijEnergy Ω (1 / 2) (by norm_num) (by norm_num) g := by
        rw [ENNReal.ofReal_add hC₂ (by positivity),
          ENNReal.ofReal_mul (p := (2 : ℝ)) (by positivity), ENNReal.ofReal_ofNat]
        ring
    _ ≤ ENNReal.ofReal C_E * ENNReal.ofReal (‖g‖ ^ 2) +
          ENNReal.ofReal C_E *
            boundarySlobodeckijEnergy Ω (1 / 2) (by norm_num) (by norm_num) g :=
        add_le_add
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
    _ = ENNReal.ofReal C_E *
          (ENNReal.ofReal (‖g‖ ^ 2) +
            boundarySlobodeckijEnergy Ω (1 / 2) (by norm_num) (by norm_num) g) := by
        rw [mul_add]

private def chartPullback
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hfin : frontierSurfaceMeasure Ω Set.univ < ⊤)
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : Ω.IsLipschitzChartWith L e φ a b)
    (ψ : WithLp 2 (ℝ × E) → ℝ) {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) :
    boundaryHHalfSubmodule hfin →ₗ[ℝ] flatHHalfSubmodule E where
  toFun g :=
    ⟨(memLp_chartPullbackRaw h hψ hψM g.1).toLp
        (chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g.1), by
      rw [mem_flatHHalfSubmodule_iff,
        flatSlobodeckijEnergy_congr_ae (memLp_chartPullbackRaw h hψ hψM g.1).coeFn_toLp]
      obtain ⟨C_E, _, hE⟩ := flatSlobodeckijEnergy_chartPullbackRaw_le hfin h hψ hM hψM hgM hs
      exact ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
            memBoundaryHsScale_iff.1 ((mem_boundaryHHalfSubmodule_iff hfin g.1).1 g.2)⟩))
        (hE g.1)⟩
  map_add' g₁ g₂ := by
    apply Subtype.ext
    apply Lp.ext
    simp only [Submodule.coe_add]
    let V : Set E := normalGraphEmbedding φ ⁻¹' normalCylinder a b
    have hV_meas : MeasurableSet V := h.measurableSet_normalGraphEmbedding_preimage_normalCylinder
    have hadd_ae : ∀ᵐ y ∂(volume : Measure E).restrict V,
        ((g₁.1 + g₂.1 : Lp ℝ 2 (frontierSurfaceMeasure Ω)) : WithLp 2 (ℝ × E) → ℝ)
            (e.symm (normalGraphEmbedding φ y)) =
          g₁.1 (e.symm (normalGraphEmbedding φ y)) + g₂.1 (e.symm (normalGraphEmbedding φ y)) :=
      ae_comp_boundaryParametrization_of_ae_frontierSurfaceMeasure h (Lp.coeFn_add g₁.1 g₂.1)
    filter_upwards [(memLp_chartPullbackRaw h hψ hψM (g₁.1 + g₂.1)).coeFn_toLp,
      Lp.coeFn_add ((memLp_chartPullbackRaw h hψ hψM g₁.1).toLp _)
        ((memLp_chartPullbackRaw h hψ hψM g₂.1).toLp _),
      (memLp_chartPullbackRaw h hψ hψM g₁.1).coeFn_toLp,
      (memLp_chartPullbackRaw h hψ hψM g₂.1).coeFn_toLp,
      chartPullbackRaw_ae_eq h ψ (g₁.1 + g₂.1),
      chartPullbackRaw_ae_eq h ψ g₁.1,
      chartPullbackRaw_ae_eq h ψ g₂.1,
      (ae_restrict_iff' hV_meas).1 hadd_ae] with y h12 hadd h1 h2 hr12 hr1 hr2 hsum
    rw [h12, hr12, hadd, Pi.add_apply, h1, h2, hr1, hr2]
    by_cases hyV : y ∈ V
    · have hyV' : y ∈ normalGraphEmbedding φ ⁻¹' normalCylinder a b := hyV
      simp only [indicator_of_mem hyV']
      rw [hsum hyV, mul_add]
    · have hyV' : y ∉ normalGraphEmbedding φ ⁻¹' normalCylinder a b := hyV
      simp only [indicator_of_notMem hyV', add_zero]
  map_smul' c g := by
    apply Subtype.ext
    apply Lp.ext
    simp only [RingHom.id_apply, Submodule.coe_smul]
    let V : Set E := normalGraphEmbedding φ ⁻¹' normalCylinder a b
    have hV_meas : MeasurableSet V := h.measurableSet_normalGraphEmbedding_preimage_normalCylinder
    have hsmul_ae : ∀ᵐ y ∂(volume : Measure E).restrict V,
        ((c • g.1 : Lp ℝ 2 (frontierSurfaceMeasure Ω)) : WithLp 2 (ℝ × E) → ℝ)
            (e.symm (normalGraphEmbedding φ y)) =
          c * g.1 (e.symm (normalGraphEmbedding φ y)) :=
      ae_comp_boundaryParametrization_of_ae_frontierSurfaceMeasure h (Lp.coeFn_smul c g.1)
    filter_upwards [(memLp_chartPullbackRaw h hψ hψM (c • g.1)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_chartPullbackRaw h hψ hψM g.1).toLp _),
      (memLp_chartPullbackRaw h hψ hψM g.1).coeFn_toLp,
      chartPullbackRaw_ae_eq h ψ (c • g.1),
      chartPullbackRaw_ae_eq h ψ g.1,
      (ae_restrict_iff' hV_meas).1 hsmul_ae] with y hcg hsmul hg hrcg hrg hsc
    rw [hcg, hrcg, hsmul, Pi.smul_apply, smul_eq_mul, hg, hrg]
    by_cases hyV : y ∈ V
    · have hyV' : y ∈ normalGraphEmbedding φ ⁻¹' normalCylinder a b := hyV
      simp only [indicator_of_mem hyV']
      rw [hsc hyV]
      ring
    · have hyV' : y ∉ normalGraphEmbedding φ ⁻¹' normalCylinder a b := hyV
      simp only [indicator_of_notMem hyV', mul_zero]

private theorem chartPullback_coe_ae
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hfin : frontierSurfaceMeasure Ω Set.univ < ⊤)
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : Ω.IsLipschitzChartWith L e φ a b)
    (ψ : WithLp 2 (ℝ × E) → ℝ) {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    (g : boundaryHHalfSubmodule hfin) :
    ((chartPullback hfin h ψ hψ hM hψM hgM hs g).1 : E → ℝ) =ᵐ[volume]
      chartPullbackRaw (e := e) (φ := φ) (a := a) (b := b) ψ g.1 :=
  (memLp_chartPullbackRaw h hψ hψM g.1).coeFn_toLp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem coe_chartEpigraph_eq_preimage
    (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) {φ : E → ℝ} (hφ : Continuous φ) :
    (chartEpigraph e hφ : Set (WithLp 2 (ℝ × E))) =
      e ⁻¹' (normalEpigraph ⟨φ, hφ⟩ : Set (WithLp 2 (ℝ × E))) := by
  ext x
  simp [mem_chartEpigraph, mem_normalEpigraph]

private def chartLiftL
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (η : WithLp 2 (ℝ × E) → ℝ) (hη : ContDiff ℝ ∞ η) {N : ℝ} (hN : 0 ≤ N)
    (hηN : ∀ x, |η x| ≤ N) (hgηN : ∀ x, ‖∇ η x‖ ≤ N)
    (hη_ts : tsupport η ⊆ e ⁻¹' normalCylinder a b) :
    W1p volume (normalHalfSpace (E := E) 0) 2 →L[ℝ] W1p volume Ω 2 :=
  let V_epi := chartEpigraph e h.lipschitzWith.continuous
  (W1p.localizeL (inf_le_left : Ω ⊓ V_epi ≤ Ω) η hη hN (fun x _ ↦ hηN x) (fun x _ ↦ hgηN x)
      (fun _ hx ↦ ⟨hx.1, inter_tsupport_subset_chartEpigraph h hη_ts hx⟩)).comp <|
    (W1p.restrictL (inf_le_right : Ω ⊓ V_epi ≤ V_epi)).comp <|
      (W1p.compAffineIsometryEquivL e
        (coe_chartEpigraph_eq_preimage e h.lipschitzWith.continuous)).comp
        (W1p.normalEpigraphEquivL (p := 2) (φ := ⟨φ, h.lipschitzWith.continuous⟩)
          h.lipschitzWith).symm.toContinuousLinearMap

omit [Nontrivial E] in
private theorem norm_chartLiftL_le
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {η : WithLp 2 (ℝ × E) → ℝ} (hη : ContDiff ℝ ∞ η) {N : ℝ} (hN : 0 ≤ N)
    (hηN : ∀ x, |η x| ≤ N) (hgηN : ∀ x, ‖∇ η x‖ ≤ N)
    (hη_ts : tsupport η ⊆ e ⁻¹' normalCylinder a b)
    (v : W1p volume (normalHalfSpace (E := E) 0) 2) :
    ‖chartLiftL h η hη hN hηN hgηN hη_ts v‖ ≤ 2 * N * (1 + (L : ℝ)) * ‖v‖ := by
  let V_epi := chartEpigraph e h.lipschitzWith.continuous
  let v₁ := (W1p.normalEpigraphEquivL (p := 2) (φ := ⟨φ, h.lipschitzWith.continuous⟩)
    h.lipschitzWith).symm v
  let v₂ := W1p.compAffineIsometryEquivL e
    (coe_chartEpigraph_eq_preimage e h.lipschitzWith.continuous) v₁
  let v₃ := W1p.restrictL (inf_le_right : Ω ⊓ V_epi ≤ V_epi) v₂
  calc
    ‖chartLiftL h η hη hN hηN hgηN hη_ts v‖
      ≤ 2 * N * ‖v₃‖ := W1p.norm_localizeL_le _ _ _ _ _ _ v₃
    _ ≤ 2 * N * ‖v₂‖ := mul_le_mul_of_nonneg_left (W1p.norm_restrictL_le _ v₂) (by positivity)
    _ ≤ 2 * N * ‖v₁‖ :=
        mul_le_mul_of_nonneg_left (W1p.norm_compAffineIsometryEquivL_le _ _ v₁) (by positivity)
    _ ≤ 2 * N * ((1 + (L : ℝ)) * ‖v‖) :=
        mul_le_mul_of_nonneg_left
          (W1p.norm_normalEpigraphEquivL_symm_le (p := 2)
            (φ := ⟨φ, h.lipschitzWith.continuous⟩) h.lipschitzWith v)
          (by positivity)
    _ = 2 * N * (1 + (L : ℝ)) * ‖v‖ := by ring

omit [Nontrivial E] in
private theorem value_chartLiftL_ae
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {η : WithLp 2 (ℝ × E) → ℝ} (hη : ContDiff ℝ ∞ η) {N : ℝ} (hN : 0 ≤ N)
    (hηN : ∀ x, |η x| ≤ N) (hgηN : ∀ x, ‖∇ η x‖ ≤ N)
    (hη_ts : tsupport η ⊆ e ⁻¹' normalCylinder a b)
    (v : W1p volume (normalHalfSpace (E := E) 0) 2) :
    W1p.value (chartLiftL h η hη hN hηN hgηN hη_ts v) =ᵐ[
        volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (chartEpigraph e h.lipschitzWith.continuous : Set (WithLp 2 (ℝ × E))).indicator
        (fun x ↦ η x * W1p.value v (graphFlattening φ h.lipschitzWith.continuous (e x))) := by
  let hφ_c : Continuous φ := h.lipschitzWith.continuous
  let V_epi := chartEpigraph e hφ_c
  let v₁ := (W1p.normalEpigraphEquivL (p := 2) (φ := ⟨φ, hφ_c⟩) h.lipschitzWith).symm v
  let v₂ := W1p.compAffineIsometryEquivL e (coe_chartEpigraph_eq_preimage e hφ_c) v₁
  let v₃ := W1p.restrictL (inf_le_right : Ω ⊓ V_epi ≤ V_epi) v₂
  have hv₁ := (ae_restrict_iff' (normalEpigraph ⟨φ, hφ_c⟩).isOpen.measurableSet).1
    (W1p.value_normalEpigraphEquivL_symm_ae (p := 2) (φ := ⟨φ, hφ_c⟩) h.lipschitzWith v)
  have hv₂ := (ae_restrict_iff' V_epi.isOpen.measurableSet).1
    (W1p.value_compAffineIsometryEquivL_ae e (coe_chartEpigraph_eq_preimage e hφ_c) v₁)
  have hv₃ := (ae_restrict_iff' (Ω ⊓ V_epi).isOpen.measurableSet).1
    (W1p.value_restrictL_ae (inf_le_right : Ω ⊓ V_epi ≤ V_epi) v₂)
  have hw := W1p.value_localizeL_ae (inf_le_left : Ω ⊓ V_epi ≤ Ω) hη hN
    (fun x _ ↦ hηN x) (fun x _ ↦ hgηN x)
    (fun _ hx ↦ ⟨hx.1, inter_tsupport_subset_chartEpigraph h hη_ts hx⟩) v₃
  have hlift_eq : chartLiftL h η hη hN hηN hgηN hη_ts v =
      W1p.localizeL (inf_le_left : Ω ⊓ V_epi ≤ Ω) η hη hN
        (fun x _ ↦ hηN x) (fun x _ ↦ hgηN x)
        (fun _ hx ↦ ⟨hx.1, inter_tsupport_subset_chartEpigraph h hη_ts hx⟩) v₃ := rfl
  filter_upwards [hw,
    ae_restrict_of_ae hv₃,
    ae_restrict_of_ae hv₂,
    ae_restrict_of_ae (e.measurePreserving.quasiMeasurePreserving.ae hv₁),
    ae_restrict_mem Ω.isOpen.measurableSet] with x hwx hv₃x hv₂x hv₁x hxΩ
  rw [hlift_eq, hwx]
  by_cases hxV : x ∈ (V_epi : Set (WithLp 2 (ℝ × E)))
  · have hxU : x ∈ (Ω ⊓ V_epi : Opens (WithLp 2 (ℝ × E))) := ⟨hxΩ, hxV⟩
    have hex : e x ∈ (normalEpigraph ⟨φ, hφ_c⟩ : Set (WithLp 2 (ℝ × E))) :=
      (coe_chartEpigraph_eq_preimage e hφ_c).subset hxV
    rw [indicator_of_mem hxU, indicator_of_mem hxV, hv₃x hxU, hv₂x hxV, hv₁x hex, smul_eq_mul]
    rfl
  · have hxU : x ∉ (Ω ⊓ V_epi : Opens (WithLp 2 (ℝ × E))) := fun hU ↦ hxV hU.2
    rw [indicator_of_notMem hxU, indicator_of_notMem hxV]

private theorem frontierTrace_chartLiftL_halfSpaceExtension_ae
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hfin : frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))) Set.univ < ⊤)
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    {η : WithLp 2 (ℝ × E) → ℝ} {N : ℝ} (hη : ContDiff ℝ ∞ η) (hN : 0 ≤ N)
    (hηN : ∀ x, |η x| ≤ N) (hgηN : ∀ x, ‖∇ η x‖ ≤ N)
    (hη_one : ∀ x ∈ tsupport ψ, η x = 1)
    (hη_ts : tsupport η ⊆ e ⁻¹' normalCylinder a b)
    (g : boundaryHHalfSubmodule hfin) :
    (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
      (chartLiftL h η hη hN hηN hgηN hη_ts
        (halfSpaceExtension (chartPullback hfin h ψ hψ hM hψM hgM hs g))) :
        WithLp 2 (ℝ × E) → ℝ) =ᵐ[frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ ψ x * g.1 x := by
  let σ : Measure (WithLp 2 (ℝ × E)) := frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))
  let P : Set (WithLp 2 (ℝ × E)) :=
    frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b
  let hφ_c : Continuous φ := h.lipschitzWith.continuous
  let V_epi := chartEpigraph e hφ_c
  let f : flatHHalfSubmodule E := chartPullback hfin h ψ hψ hM hψM hgM hs g
  let v : W1p volume (normalHalfSpace (E := E) 0) 2 := halfSpaceExtension f
  let T_lift : W1p volume (normalHalfSpace (E := E) 0) 2 →L[ℝ] Lp ℝ 2 σ :=
    (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb).comp
      (chartLiftL h η hη hN hηN hgηN hη_ts)
  let u_ε : ℝ → W1p volume (normalHalfSpace (E := E) 0) 2 := fun ε ↦
    if hε : 0 < ε then W1p.translate (mapsTo_add_normalShift hε) v else v
  have hlim1 : Tendsto (fun ε ↦ T_lift (u_ε ε)) (𝓝[>] (0 : ℝ)) (𝓝 (T_lift v)) :=
    T_lift.continuous.continuousAt.tendsto.comp (tendsto_translate_halfSpace_nhdsWithin v)
  have hψg_mem : MemLp (fun x ↦ ψ x * g.1 x) 2 σ := by
    refine (Lp.memLp g.1).norm.const_mul M |>.mono'
      (hψ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g.1))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hψM x) (abs_nonneg _)
  let ψg : Lp ℝ 2 σ := hψg_mem.toLp (fun x ↦ ψ x * g.1 x)
  have hηψ : ∀ x : WithLp 2 (ℝ × E), η x * ψ x = ψ x := fun x ↦ by
    by_cases hx : x ∈ tsupport ψ
    · rw [hη_one x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hP_meas : MeasurableSet P :=
    measurableSet_frontier_inter_preimage_normalCylinder (Ω : Set _) e a b
  have hμP : σ.restrict P =
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict P :=
    Measure.restrict_restrict_of_subset inter_subset_left
  let s_ε : ℝ → Lp ℝ 2 (volume : Measure E) := fun ε ↦
    (memLp_halfSpaceMollifierRaw_slice f.1 ε).toLp
      (fun y : E ↦ halfSpaceMollifierRaw (f.1 : E → ℝ) (WithLp.toLp 2 (ε, y)))
  have hbound : ∀ ε : ℝ, 0 < ε →
      ‖T_lift (u_ε ε) - ψg‖ ≤
        N * Real.sqrt (((L : ℝ) + 1) ^ finrank ℝ E) * ‖s_ε ε - f.1‖ := by
    intro ε hε
    have hu_eq : u_ε ε = W1p.translate (mapsTo_add_normalShift hε) v := by simp [u_ε, hε]
    let q_ε : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun x ↦
      WithLp.toLp 2 (max 0 ((e x).fst - φ (e x).snd) + ε, (e x).snd)
    let F_ε : WithLp 2 (ℝ × E) → ℝ := fun x ↦
      η x * halfSpaceMollifierRaw (f.1 : E → ℝ) (q_ε x)
    have hq_cont : Continuous q_ε :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp <|
        ((continuous_const.max
          (((WithLp.continuous_fst 2 ℝ E).comp e.continuous).sub
            (hφ_c.comp ((WithLp.continuous_snd 2 ℝ E).comp e.continuous)))).add
          continuous_const).prodMk ((WithLp.continuous_snd 2 ℝ E).comp e.continuous)
    have hq_mem : ∀ x : WithLp 2 (ℝ × E),
        q_ε x ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := fun x ↦ by
      change q_ε x ∈ normalHalfSpace (E := E) 0
      rw [mem_normalHalfSpace]
      have hmax : (0 : ℝ) ≤ max 0 ((e x).fst - φ (e x).snd) := le_max_left _ _
      simpa only [q_ε, WithLp.toLp_fst] using add_pos_of_nonneg_of_pos hmax hε
    have hF_cont : Continuous F_ε :=
      hη.continuous.mul ((continuousOn_halfSpaceMollifierRaw f.1).comp_continuous hq_cont hq_mem)
    have hval_u : W1p.value (u_ε ε) =ᵐ[
        volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
        fun z ↦ halfSpaceMollifierRaw (f.1 : E → ℝ) (z + WithLp.toLp 2 (ε, (0 : E))) := by
      rw [hu_eq]
      have hraw := (ae_restrict_iff' (normalHalfSpace 0).isOpen.measurableSet).1
        (value_halfSpaceExtension_ae f)
      have hshift := (measurePreserving_add_right (volume : Measure (WithLp 2 (ℝ × E)))
        (WithLp.toLp 2 (ε, (0 : E)))).quasiMeasurePreserving.ae hraw
      filter_upwards [W1p.value_translate_ae (mapsTo_add_normalShift hε) v,
        ae_restrict_of_ae hshift,
        ae_restrict_mem (normalHalfSpace 0).isOpen.measurableSet] with z htr hsh hz
      rw [htr, hsh (mapsTo_add_normalShift hε hz)]
    have hval_lift : W1p.value (chartLiftL h η hη hN hηN hgηN hη_ts (u_ε ε)) =ᵐ[
        volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] F_ε := by
      have hΦ_mp : MeasurePreserving
          (fun x : WithLp 2 (ℝ × E) ↦ graphFlattening φ hφ_c (e x)) volume volume :=
        (measurePreserving_graphFlattening φ hφ_c).comp e.measurePreserving
      have hval_u' := (ae_restrict_iff' (normalHalfSpace 0).isOpen.measurableSet).1 hval_u
      filter_upwards [value_chartLiftL_ae h hη hN hηN hgηN hη_ts (u_ε ε),
        ae_restrict_of_ae (hΦ_mp.quasiMeasurePreserving.ae hval_u'),
        ae_restrict_mem Ω.isOpen.measurableSet] with x hlift hux hxΩ
      rw [hlift]
      by_cases hxV : x ∈ (V_epi : Set (WithLp 2 (ℝ × E)))
      · have hpos : 0 < (e x).fst - φ (e x).snd := sub_pos.2 (mem_chartEpigraph.1 hxV)
        have hΦ_mem : graphFlattening φ hφ_c (e x) ∈
            (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
          simpa [mem_normalHalfSpace] using hpos
        have hsum_q : graphFlattening φ hφ_c (e x) + WithLp.toLp 2 (ε, (0 : E)) = q_ε x := by
          apply (WithLp.ext_iff 2).2
          ext <;> simp [q_ε, max_eq_right hpos.le]
        rw [indicator_of_mem hxV, hux hΦ_mem, hsum_q]
      · have hxη : x ∉ tsupport η := fun hts ↦
          hxV (inter_tsupport_subset_chartEpigraph h hη_ts ⟨hxΩ, hts⟩)
        rw [indicator_of_notMem hxV]
        simp only [F_ε, image_eq_zero_of_notMem_tsupport hxη, zero_mul]
    have htr_ae : (T_lift (u_ε ε) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σ] F_ε :=
      W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top hΩ hb
        hF_cont.continuousOn hval_lift
    let r_ε : E → ℝ :=
      (Lp.aestronglyMeasurable (s_ε ε - f.1)).mk
        ((s_ε ε - f.1 : Lp ℝ 2 (volume : Measure E)) : E → ℝ)
    have hr_meas : Measurable r_ε := (Lp.aestronglyMeasurable (s_ε ε - f.1)).measurable_mk
    have hr_ae : ((s_ε ε - f.1 : Lp ℝ 2 (volume : Measure E)) : E → ℝ) =ᵐ[volume] r_ε :=
      (Lp.aestronglyMeasurable (s_ε ε - f.1)).ae_eq_mk
    have hf_raw_ae : (f.1 : E → ℝ) =ᵐ[volume]
        (normalGraphEmbedding φ ⁻¹' normalCylinder a b).indicator
          (fun y ↦ ψ (e.symm (normalGraphEmbedding φ y)) *
            g.1 (e.symm (normalGraphEmbedding φ y))) :=
      (chartPullback_coe_ae hfin h ψ hψ hM hψM hgM hs g).trans
        (chartPullbackRaw_ae_eq h ψ g.1)
    have hslice_P : ∀ᵐ x ∂σ.restrict P,
        halfSpaceMollifierRaw (f.1 : E → ℝ) (WithLp.toLp 2 (ε, (e x).snd)) -
            ψ x * g.1 x = r_ε (e x).snd := by
      have hcomb_E : ∀ᵐ y ∂(volume : Measure E),
          halfSpaceMollifierRaw (f.1 : E → ℝ) (WithLp.toLp 2 (ε, y)) -
            (normalGraphEmbedding φ ⁻¹' normalCylinder a b).indicator
              (fun y ↦ ψ (e.symm (normalGraphEmbedding φ y)) *
                g.1 (e.symm (normalGraphEmbedding φ y))) y = r_ε y := by
        filter_upwards [(memLp_halfSpaceMollifierRaw_slice f.1 ε).coeFn_toLp,
          Lp.coeFn_sub (s_ε ε) f.1, hr_ae, hf_raw_ae] with y hs_y hsub_y hr_y hf_y
        rw [← hs_y, ← hf_y, ← Pi.sub_apply, ← hsub_y, hr_y]
      have hP_ae := h.ae_restrict_frontier_inter_iff.2 (ae_restrict_of_ae hcomb_E)
      rw [hμP]
      filter_upwards [hP_ae, ae_restrict_mem hP_meas] with x hx hxP
      have hyV := snd_mem_normalGraphEmbedding_preimage h hxP
      have hγx := boundaryParametrization_snd_apply h hxP
      simpa only [indicator_of_mem hyV, hγx] using hx
    have hdiff_ae : ∀ᵐ x ∂σ,
        (T_lift (u_ε ε) - ψg) x ^ 2 ≤
          P.indicator (fun x ↦ N ^ 2 * (r_ε (e x).snd) ^ 2) x := by
      filter_upwards [Lp.coeFn_sub (T_lift (u_ε ε)) ψg, htr_ae, hψg_mem.coeFn_toLp,
        (ae_restrict_iff' hP_meas).1 hslice_P,
        ae_restrict_mem isClosed_frontier.measurableSet] with x hsub htr hψgx hPeq hxF
      rw [hsub, Pi.sub_apply, htr, hψgx]
      by_cases hxP : x ∈ P
      · rw [indicator_of_mem hxP]
        have hfst : (e x).fst = φ (e x).snd := by
          have hγx := boundaryParametrization_snd_apply h hxP
          have hex : e x = normalGraphEmbedding φ (e x).snd := (e.symm_apply_eq.1 hγx).symm
          simpa using congrArg (fun z : WithLp 2 (ℝ × E) ↦ z.fst) hex
        have hq_eq : q_ε x = WithLp.toLp 2 (ε, (e x).snd) := by
          simp [q_ε, hfst]
        have hF_sub : F_ε x - ψ x * g.1 x = η x * r_ε (e x).snd := by
          rw [← hPeq hxP, mul_sub]
          simp only [F_ε, hq_eq]
          rw [← mul_assoc, hηψ x]
        rw [hF_sub, mul_pow]
        have hη2 : (η x) ^ 2 ≤ N ^ 2 := by
          have habs := abs_le.1 (hηN x)
          exact sq_le_sq' (by linarith) habs.2
        exact mul_le_mul_of_nonneg_right hη2 (sq_nonneg _)
      · rw [indicator_of_notMem hxP]
        have hxU : x ∉ e ⁻¹' normalCylinder a b := fun hU ↦ hxP ⟨hxF, hU⟩
        have hxη : η x = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦ hxU (hη_ts hts)
        have hxψ : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦ hxU (hs hts)
        simp [F_ε, hxη, hxψ]
    have hsq_enn : ENNReal.ofReal (‖T_lift (u_ε ε) - ψg‖ ^ 2) ≤
        ENNReal.ofReal (N ^ 2 * ((L : ℝ) + 1) ^ finrank ℝ E * ‖s_ε ε - f.1‖ ^ 2) := by
      rw [← lintegral_ofReal_norm_sq_eq_ofReal_norm_sq (T_lift (u_ε ε) - ψg)]
      calc
        ∫⁻ x, ENNReal.ofReal (‖(T_lift (u_ε ε) - ψg) x‖ ^ 2) ∂σ
          ≤ ∫⁻ x, ENNReal.ofReal (P.indicator (fun x ↦ N ^ 2 * (r_ε (e x).snd) ^ 2) x) ∂σ := by
            refine lintegral_mono_ae ?_
            filter_upwards [hdiff_ae] with x hx
            rw [Real.norm_eq_abs, sq_abs]
            exact ENNReal.ofReal_le_ofReal hx
        _ = ∫⁻ x in P, ENNReal.ofReal (N ^ 2 * (r_ε (e x).snd) ^ 2) ∂σ := by
            rw [← lintegral_indicator hP_meas]
            refine lintegral_congr fun x ↦ ?_
            by_cases hx : x ∈ P <;> simp [hx]
        _ = ENNReal.ofReal (N ^ 2) * ∫⁻ x in P, ENNReal.ofReal ((r_ε (e x).snd) ^ 2) ∂σ := by
            simp_rw [ENNReal.ofReal_mul (sq_nonneg N)]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (N ^ 2) *
              ∫⁻ y : E, ENNReal.ofReal ((r_ε y) ^ 2) ∂((μHE[finrank ℝ E] : Measure _).restrict P
                |>.map (fun x ↦ (e x).snd)) := by
            rw [hμP, lintegral_map ((hr_meas.pow_const 2).ennreal_ofReal) e.measurable_snd_apply]
        _ ≤ ENNReal.ofReal (N ^ 2) *
              ∫⁻ y : E, ENNReal.ofReal ((r_ε y) ^ 2)
                ∂((((L + 1 : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ E) • (volume : Measure E)) :=
            mul_le_mul' le_rfl
              (lintegral_mono' h.map_snd_euclideanHausdorffMeasure_frontier_inter_le le_rfl)
        _ = ENNReal.ofReal (N ^ 2) *
              ((((L + 1 : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ E) *
                ∫⁻ y : E, ENNReal.ofReal ((r_ε y) ^ 2)) := by
            rw [lintegral_smul_measure, smul_eq_mul]
        _ = ENNReal.ofReal (N ^ 2) *
              (ENNReal.ofReal (((L : ℝ) + 1) ^ finrank ℝ E) *
                ENNReal.ofReal (‖s_ε ε - f.1‖ ^ 2)) := by
            have hLpow : (((L + 1 : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ E) =
                ENNReal.ofReal (((L : ℝ) + 1) ^ finrank ℝ E) := by
              rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add L.coe_nonneg zero_le_one,
                ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_one, ENNReal.coe_add, ENNReal.coe_one]
            rw [hLpow, ← lintegral_ofReal_norm_sq_eq_ofReal_norm_sq (s_ε ε - f.1)]
            congr 2
            refine lintegral_congr_ae ?_
            filter_upwards [hr_ae] with y hy
            rw [Real.norm_eq_abs, sq_abs, hy]
        _ = ENNReal.ofReal (N ^ 2 * ((L : ℝ) + 1) ^ finrank ℝ E * ‖s_ε ε - f.1‖ ^ 2) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg N),
              ← ENNReal.ofReal_mul (by positivity)]
    have hsq_real : ‖T_lift (u_ε ε) - ψg‖ ^ 2 ≤
        N ^ 2 * ((L : ℝ) + 1) ^ finrank ℝ E * ‖s_ε ε - f.1‖ ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hsq_enn
    calc
      ‖T_lift (u_ε ε) - ψg‖ = Real.sqrt (‖T_lift (u_ε ε) - ψg‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (N ^ 2 * ((L : ℝ) + 1) ^ finrank ℝ E * ‖s_ε ε - f.1‖ ^ 2) :=
        Real.sqrt_le_sqrt hsq_real
      _ = N * Real.sqrt (((L : ℝ) + 1) ^ finrank ℝ E) * ‖s_ε ε - f.1‖ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg N),
          Real.sqrt_sq hN, Real.sqrt_sq (norm_nonneg _)]
  have hlim2 : Tendsto (fun ε ↦ T_lift (u_ε ε)) (𝓝[>] (0 : ℝ)) (𝓝 ψg) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hs_tend : Tendsto (fun ε ↦ ‖s_ε ε - f.1‖) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_halfSpaceMollifierRaw_slice_Lp f.1)
    have hmul_tend : Tendsto
        (fun ε ↦ N * Real.sqrt (((L : ℝ) + 1) ^ finrank ℝ E) * ‖s_ε ε - f.1‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hs_tend.const_mul (N * Real.sqrt (((L : ℝ) + 1) ^ finrank ℝ E))
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmul_tend
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact hbound ε hε
  have hEq : T_lift v = ψg := tendsto_nhds_unique hlim1 hlim2
  change (T_lift v : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σ] fun x ↦ ψ x * g.1 x
  rw [hEq]
  exact hψg_mem.coeFn_toLp

private theorem exists_chart_extension
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hfin : frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))) Set.univ < ⊤)
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) :
    ∃ (E_i : boundaryHHalfSubmodule hfin →ₗ[ℝ] W1p volume Ω 2) (C_i : ℝ),
      0 ≤ C_i ∧
      (∀ g : boundaryHHalfSubmodule hfin,
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (E_i g) :
          WithLp 2 (ℝ × E) → ℝ) =ᵐ[frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))]
          fun x ↦ ψ x * g.1 x) ∧
      (∀ g : boundaryHHalfSubmodule hfin,
        ‖E_i g‖ ≤ C_i * boundaryHsScaleNorm (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
          (by norm_num) (by norm_num) g.1) := by
  have hU_open : IsOpen (e ⁻¹' normalCylinder a b) :=
    (isOpen_normalCylinder a b).preimage e.continuous
  have hU_bdd : Bornology.IsBounded (e ⁻¹' normalCylinder a b) := by
    have heq : e ⁻¹' normalCylinder a b = e.symm '' normalCylinder a b := by
      ext x
      simp [mem_image, e.symm_apply_eq]
    rw [heq]
    exact e.symm.isometry.lipschitzWith.isBounded_image (isBounded_normalCylinder a b)
  have hK_cpt : IsCompact (tsupport ψ) :=
    isCompact_of_isClosed_isBounded (isClosed_tsupport ψ) (hU_bdd.subset hs)
  obtain ⟨η, N, hη, _, hη_one_int, _, hη_ts, hN, hηN, hgηN⟩ :=
    hK_cpt.exists_contDiff_cutoff_with_bounds hU_open hs
  have hη_one : ∀ x ∈ tsupport ψ, η x = 1 := fun x hx ↦ interior_subset (hη_one_int hx)
  obtain ⟨C_E, hC_E, hE_bound⟩ :=
    flatSlobodeckijEnergy_chartPullbackRaw_le hfin h hψ hM hψM hgM hs
  let pb : boundaryHHalfSubmodule hfin →ₗ[ℝ] flatHHalfSubmodule E :=
    chartPullback hfin h ψ hψ hM hψM hgM hs
  let lift : W1p volume (normalHalfSpace (E := E) 0) 2 →L[ℝ] W1p volume Ω 2 :=
    chartLiftL h η hη hN hηN hgηN hη_ts
  let E_i : boundaryHHalfSubmodule hfin →ₗ[ℝ] W1p volume Ω 2 :=
    lift.toLinearMap.comp (halfSpaceExtension.comp pb)
  let C_pb : ℝ := M ^ 2 + C_E
  have hC_pb : 0 ≤ C_pb := by positivity
  let C_i : ℝ := 2 * N * (1 + (L : ℝ)) * Real.sqrt (halfSpaceExtensionConst E * C_pb)
  refine ⟨E_i, C_i, by positivity, fun g ↦ ?_, fun g ↦ ?_⟩
  · exact frontierTrace_chartLiftL_halfSpaceExtension_ae hΩ hb hfin h hψ hM hψM hgM hs
      hη hN hηN hgηN hη_one hη_ts g
  · let f : flatHHalfSubmodule E := pb g
    have hL2_enn : ENNReal.ofReal (‖f.1‖ ^ 2) ≤
        ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (‖g.1‖ ^ 2) := by
      rw [← lintegral_ofReal_norm_sq_eq_ofReal_norm_sq f.1]
      refine (lintegral_congr_ae ?_).le.trans (lintegral_chartPullbackRaw_sq_le h hψM g.1)
      filter_upwards [chartPullback_coe_ae hfin h ψ hψ hM hψM hgM hs g] with y hy
      rw [hy]
    have hL2_real : ‖f.1‖ ^ 2 ≤ M ^ 2 * ‖g.1‖ ^ 2 := by
      rw [← ENNReal.ofReal_mul (sq_nonneg M)] at hL2_enn
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hL2_enn
    have hflat_le : flatSlobodeckijEnergy (f.1 : E → ℝ) ≤
        ENNReal.ofReal C_E *
          (ENNReal.ofReal (‖g.1‖ ^ 2) +
            boundarySlobodeckijEnergy (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
              (by norm_num) (by norm_num) g.1) := by
      rw [flatSlobodeckijEnergy_congr_ae (chartPullback_coe_ae hfin h ψ hψ hM hψM hgM hs g)]
      exact hE_bound g.1
    have hbdry_fin :
        boundarySlobodeckijEnergy (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
          (by norm_num) (by norm_num) g.1 ≠ ⊤ :=
      memBoundaryHsScale_iff.1 ((mem_boundaryHHalfSubmodule_iff hfin g.1).1 g.2)
    have hflat_real : (flatSlobodeckijEnergy (f.1 : E → ℝ)).toReal ≤
        C_E * (‖g.1‖ ^ 2 +
          (boundarySlobodeckijEnergy (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
            (by norm_num) (by norm_num) g.1).toReal) := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hbdry_fin⟩)) hflat_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_E,
        ENNReal.toReal_add ENNReal.ofReal_ne_top hbdry_fin,
        ENNReal.toReal_ofReal (sq_nonneg _)] at h1
    have hpb_sum : ‖f.1‖ ^ 2 + (flatSlobodeckijEnergy (f.1 : E → ℝ)).toReal ≤
        C_pb * (‖g.1‖ ^ 2 +
          (boundarySlobodeckijEnergy (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
            (by norm_num) (by norm_num) g.1).toReal) := by
      have hbdry_nonneg : 0 ≤
          (boundarySlobodeckijEnergy (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
            (by norm_num) (by norm_num) g.1).toReal :=
        ENNReal.toReal_nonneg
      simp only [C_pb]
      nlinarith
    have hhe_sq : ‖halfSpaceExtension f‖ ^ 2 ≤
        halfSpaceExtensionConst E * C_pb *
          (‖g.1‖ ^ 2 +
            (boundarySlobodeckijEnergy (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
              (by norm_num) (by norm_num) g.1).toReal) := by
      calc
        ‖halfSpaceExtension f‖ ^ 2
          ≤ halfSpaceExtensionConst E *
              (‖f.1‖ ^ 2 + (flatSlobodeckijEnergy (f.1 : E → ℝ)).toReal) :=
            norm_halfSpaceExtension_sq_le f
        _ ≤ halfSpaceExtensionConst E *
              (C_pb * (‖g.1‖ ^ 2 +
                (boundarySlobodeckijEnergy (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
                  (by norm_num) (by norm_num) g.1).toReal)) :=
            mul_le_mul_of_nonneg_left hpb_sum (halfSpaceExtensionConst_pos (E := E)).le
        _ = halfSpaceExtensionConst E * C_pb *
              (‖g.1‖ ^ 2 +
                (boundarySlobodeckijEnergy (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
                  (by norm_num) (by norm_num) g.1).toReal) := by
            ring
    have hhe : ‖halfSpaceExtension f‖ ≤
        Real.sqrt (halfSpaceExtensionConst E * C_pb) *
          boundaryHsScaleNorm (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
            (by norm_num) (by norm_num) g.1 := by
      rw [boundaryHsScaleNorm_def]
      calc
        ‖halfSpaceExtension f‖ = Real.sqrt (‖halfSpaceExtension f‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (halfSpaceExtensionConst E * C_pb *
              (‖g.1‖ ^ 2 +
                (boundarySlobodeckijEnergy (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
                  (by norm_num) (by norm_num) g.1).toReal)) :=
          Real.sqrt_le_sqrt hhe_sq
        _ = Real.sqrt (halfSpaceExtensionConst E * C_pb) *
              Real.sqrt (‖g.1‖ ^ 2 +
                (boundarySlobodeckijEnergy (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
                  (by norm_num) (by norm_num) g.1).toReal) :=
          Real.sqrt_mul (mul_nonneg (halfSpaceExtensionConst_pos (E := E)).le hC_pb) _
    calc
      ‖E_i g‖ = ‖lift (halfSpaceExtension f)‖ := rfl
      _ ≤ 2 * N * (1 + (L : ℝ)) * ‖halfSpaceExtension f‖ :=
          norm_chartLiftL_le h hη hN hηN hgηN hη_ts (halfSpaceExtension f)
      _ ≤ 2 * N * (1 + (L : ℝ)) * (Real.sqrt (halfSpaceExtensionConst E * C_pb) *
            boundaryHsScaleNorm (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
              (by norm_num) (by norm_num) g.1) :=
          mul_le_mul_of_nonneg_left hhe (by positivity)
      _ = C_i * boundaryHsScaleNorm (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
            (by norm_num) (by norm_num) g.1 := by
          simp only [C_i]; ring

/-- **Gagliardo `H^{1/2}(∂Ω)` trace-extension theorem on bounded Lipschitz domains.** -/
theorem gagliardo_lipschitz_trace_extension_proof
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ (EΩ : Lp ℝ 2 (frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))) →ₗ[ℝ]
          W1p volume Ω 2) (Ctr Cext : ℝ),
      0 < Ctr ∧ 0 < Cext ∧
      (∀ u : W1p volume Ω 2,
        MemBoundaryHsScale (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2) (by norm_num) (by norm_num)
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u) ∧
        boundaryHsScaleNorm (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2) (by norm_num) (by norm_num)
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u) ≤ Ctr * ‖u‖) ∧
      (∀ g : Lp ℝ 2 (frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))),
        MemBoundaryHsScale (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2) (by norm_num) (by norm_num) g →
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (EΩ g) = g ∧
          ‖EΩ g‖ ≤ Cext * boundaryHsScaleNorm (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
            (by norm_num) (by norm_num) g) := by
  have hfin : frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))) Set.univ < ⊤ :=
    frontierSurfaceMeasure_univ_lt_top hΩ hb
  obtain ⟨Ctr, hCtr_pos, htr⟩ := exists_forward_trace_bound hΩ hb
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, M, hchart, ⟨-, -, hψ₀Ω⟩, hψ, hsum⟩ :=
    hΩ.exists_lipschitzChart_cutoffs hb
  choose hψ_cd hM hψM hgM hs using hψ
  have hsumF : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), ∑ i : t, ψ i x = 1 := by
    intro x hx
    have hx₀ : ψ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hxs ↦
      (Ω.isOpen.frontier_eq ▸ hx).2 (hψ₀Ω hxs)
    rw [← hsum x (frontier_subset_closure hx), hx₀, zero_add]
  choose E_i C_i hC_nonneg htrace_i hnorm_i using fun i : t ↦
    exists_chart_extension hΩ hb hfin (hchart i) (hψ_cd i) (hM i) (hψM i) (hgM i) (hs i)
  let E₀ : boundaryHHalfSubmodule hfin →ₗ[ℝ] W1p volume Ω 2 := ∑ i : t, E_i i
  obtain ⟨Q, hQ⟩ := (boundaryHHalfSubmodule hfin).exists_isCompl
  let EΩ : Lp ℝ 2 (frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))) →ₗ[ℝ] W1p volume Ω 2 :=
    E₀.comp (Submodule.projectionOnto (boundaryHHalfSubmodule hfin) Q hQ)
  let Cext : ℝ := (∑ i : t, C_i i) + 1
  have hCext_pos : 0 < Cext := by
    have hsum_nonneg : 0 ≤ ∑ i : t, C_i i := Finset.sum_nonneg fun i _ ↦ hC_nonneg i
    linarith
  refine ⟨EΩ, Ctr, Cext, hCtr_pos, hCext_pos, htr, fun g hg ↦ ?_⟩
  let g' : boundaryHHalfSubmodule hfin := ⟨g, (mem_boundaryHHalfSubmodule_iff hfin g).2 hg⟩
  have hEΩ_eq : EΩ g = ∑ i : t, E_i i g' := by
    change E₀ (Submodule.projectionOnto (boundaryHHalfSubmodule hfin) Q hQ (g' : _)) = _
    rw [Submodule.projectionOnto_apply_left hQ g']
    exact LinearMap.sum_apply (Finset.univ : Finset t) E_i g'
  constructor
  · rw [hEΩ_eq, map_sum]
    apply Lp.ext
    filter_upwards [Lp.coeFn_finsetSum (Finset.univ : Finset t)
        (fun i : t ↦ W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (E_i i g')),
      ae_all_iff.2 (fun i : t ↦ htrace_i i g'),
      ae_restrict_mem isClosed_frontier.measurableSet] with x hx hi hxF
    rw [hx, Finset.sum_apply]
    simp only [hi, ← Finset.sum_mul, hsumF x hxF, one_mul]
    rfl
  · let b := boundaryHsScaleNorm (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
      (by norm_num) (by norm_num) g
    have hnorm_nonneg : 0 ≤ b := boundaryHsScaleNorm_nonneg _ _ _ _ _
    rw [hEΩ_eq]
    calc
      ‖∑ i : t, E_i i g'‖ ≤ ∑ i : t, ‖E_i i g'‖ := norm_sum_le _ _
      _ ≤ ∑ i : t, C_i i * b :=
          Finset.sum_le_sum fun i _ ↦ hnorm_i i g'
      _ = (∑ i : t, C_i i) * b :=
          (Finset.sum_mul Finset.univ C_i b).symm
      _ ≤ Cext * b :=
          mul_le_mul_of_nonneg_right (by simp only [Cext]; linarith) hnorm_nonneg

end Extension

end TauCeti
