/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.ConvexExhaustion
public import PaperLib.Analysis.PolyhedralSteklovRegularity.HalfSpaceShift
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Local simultaneous-chart collar and trace convergence

This module establishes local simultaneous-chart collar `L²` convergence and chart trace
convergence in `L²(E)` along a smooth convex exhaustion, together with dominated-convergence
helpers for weighted `L²(B)` pairings.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal ContDiff Distributions InnerProductSpace Gradient

namespace TauCeti

/-! ### Section 1: Local simultaneous-chart collar and trace convergence -/

section LocalSimultaneousChart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A cutoff supported inside `iso⁻¹(normalCylinder (height / 2) radius)` is supported inside both
the limit chart cylinder and every shifted approximating chart cylinder (`k ≥ startIdx`). -/
theorem tsupport_subset_chart_and_shifted
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} {ex : SmoothConvexExhaustion Ω r R}
    {x₀ : WithLp 2 (ℝ × E)} (C : SimultaneousChart Ω ex x₀)
    {η : WithLp 2 (ℝ × E) → ℝ}
    (hη_supp : tsupport η ⊆ C.iso ⁻¹' normalCylinder (C.height / 2) C.radius) :
    tsupport η ⊆ C.iso ⁻¹' normalCylinder C.height C.radius ∧
      ∀ k, C.startIdx ≤ k →
        tsupport η ⊆ (C.shiftedIso k) ⁻¹' normalCylinder (3 * C.height / 4) C.radius := by
  refine ⟨hη_supp.trans (preimage_mono (normalCylinder_mono (by linarith [C.heightPos]) le_rfl)),
    fun k hk x hx ↦ ?_⟩
  have hx' := mem_normalCylinder.1 (hη_supp hx)
  have hfst : |(C.iso x).fst| < C.height / 2 := abs_lt.2 ⟨hx'.1, hx'.2.1⟩
  have hsnd : ‖(C.iso x).snd‖ < C.radius := hx'.2.2
  have h0 : |C.approxGraph k 0| < C.height / 4 :=
    C.absApproxGraphLt k hk 0 (Metric.mem_ball_self C.radiusPos)
  rw [mem_preimage, mem_normalCylinder, C.shiftedIsoFst k x, C.shiftedIsoSnd k x]
  have htri : |(C.iso x).fst - C.approxGraph k 0| ≤
      |(C.iso x).fst| + |C.approxGraph k 0| := abs_sub _ _
  have habs : |(C.iso x).fst - C.approxGraph k 0| < 3 * C.height / 4 := by linarith
  exact ⟨(abs_lt.1 habs).1, (abs_lt.1 habs).2, hsnd⟩

/-- Clamped nonnegative vertical graph shift `s_k(y) = min(max(approxGraph k y - graph y, 0),
max(gapBound k, 0))` for a simultaneous chart. -/
private def chartGapShift
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} {ex : SmoothConvexExhaustion Ω r R}
    {x₀ : WithLp 2 (ℝ × E)} (C : SimultaneousChart Ω ex x₀) (k : ℕ) (y : E) : ℝ :=
  min (max (C.approxGraph k y - C.graph y) 0) (max (C.gapBound k) 0)

private theorem continuous_chartGapShift
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} {ex : SmoothConvexExhaustion Ω r R}
    {x₀ : WithLp 2 (ℝ × E)} (C : SimultaneousChart Ω ex x₀) {k : ℕ} (hk : C.startIdx ≤ k) :
    Continuous (chartGapShift C k) :=
  (((C.approxChart k hk).lipschitzWith.continuous.sub
    C.chart.lipschitzWith.continuous).max continuous_const).min continuous_const

private theorem chartGapShift_bounds
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} {ex : SmoothConvexExhaustion Ω r R}
    {x₀ : WithLp 2 (ℝ × E)} (C : SimultaneousChart Ω ex x₀) (k : ℕ) (y : E) :
    0 ≤ chartGapShift C k y ∧ chartGapShift C k y ≤ max (C.gapBound k) 0 :=
  ⟨le_min (le_max_right _ _) (le_max_right _ _), min_le_right _ _⟩

private theorem chartGapShift_eq_of_mem_ball
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} {ex : SmoothConvexExhaustion Ω r R}
    {x₀ : WithLp 2 (ℝ × E)} (C : SimultaneousChart Ω ex x₀) {k : ℕ} (hk : C.startIdx ≤ k)
    {y : E} (hy : y ∈ Metric.ball (0 : E) C.radius) :
    chartGapShift C k y = C.approxGraph k y - C.graph y := by
  have h0 : 0 ≤ C.approxGraph k y - C.graph y := sub_nonneg.2 (C.graphLeApprox k hk y hy)
  have h1 : C.approxGraph k y - C.graph y ≤ C.gapBound k :=
    sub_le_iff_le_add'.2 (C.approxLeGraphAdd k hk y hy)
  dsimp only [chartGapShift]
  rw [max_eq_left h0, min_eq_left (h1.trans (le_max_left _ _))]

/-- Flattened `W^{1,2}(H)` localization of a limit function `U` on a simultaneous chart. -/
private def chartFlatLimit
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} {ex : SmoothConvexExhaustion Ω r R}
    {x₀ : WithLp 2 (ℝ × E)} (C : SimultaneousChart Ω ex x₀)
    {η : WithLp 2 (ℝ × E) → ℝ} (hη : ContDiff ℝ ∞ η)
    {M : ℝ} (hM : 0 ≤ M) (hηM : ∀ x, |η x| ≤ M) (hgM : ∀ x, ‖∇ η x‖ ≤ M)
    (hη_supp : tsupport η ⊆ C.iso ⁻¹' normalCylinder (C.height / 2) C.radius)
    (U : W1p volume Ω 2) : W1p volume (normalHalfSpace (E := E) 0) 2 :=
  W1p.normalEpigraphEquivL C.chart.lipschitzWith
    (W1p.lipschitzChartLocalizeL C.chart η hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgM x)
      (tsupport_subset_chart_and_shifted C hη_supp).1 U)

/-- Flattened `W^{1,2}(H)` localization of the `k`-th approximating function `u k`. -/
private def chartFlatApprox
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} {ex : SmoothConvexExhaustion Ω r R}
    {x₀ : WithLp 2 (ℝ × E)} (C : SimultaneousChart Ω ex x₀)
    {η : WithLp 2 (ℝ × E) → ℝ} (hη : ContDiff ℝ ∞ η)
    {M : ℝ} (hM : 0 ≤ M) (hηM : ∀ x, |η x| ≤ M) (hgM : ∀ x, ‖∇ η x‖ ≤ M)
    (hη_supp : tsupport η ⊆ C.iso ⁻¹' normalCylinder (C.height / 2) C.radius)
    {k : ℕ} (hk : C.startIdx ≤ k) (uk : W1p volume (ex.domain k) 2) :
    W1p volume (normalHalfSpace (E := E) 0) 2 :=
  W1p.normalEpigraphEquivL (C.shiftedChart k hk).lipschitzWith
    (W1p.lipschitzChartLocalizeL (C.shiftedChart k hk) η hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgM x)
      ((tsupport_subset_chart_and_shifted C hη_supp).2 k hk) uk)

private theorem chartFlatLimit_trace
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} {ex : SmoothConvexExhaustion Ω r R}
    {x₀ : WithLp 2 (ℝ × E)} (C : SimultaneousChart Ω ex x₀)
    {η : WithLp 2 (ℝ × E) → ℝ} (hη : ContDiff ℝ ∞ η)
    {M : ℝ} (hM : 0 ≤ M) (hηM : ∀ x, |η x| ≤ M) (hgM : ∀ x, ‖∇ η x‖ ≤ M)
    (hη_supp : tsupport η ⊆ C.iso ⁻¹' normalCylinder (C.height / 2) C.radius)
    (U : W1p volume Ω 2) :
    W1p.lipschitzChartTrace ENNReal.ofNat_ne_top C.chart η hη hM
      (fun x _ ↦ hηM x) (fun x _ ↦ hgM x)
      (tsupport_subset_chart_and_shifted C hη_supp).1 U =
    W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (chartFlatLimit C hη hM hηM hgM hη_supp U) :=
  (W1p.lipschitzChartTrace_apply ..).trans (W1p.normalEpigraphTrace_apply ..)

private theorem chartFlatApprox_trace
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} {ex : SmoothConvexExhaustion Ω r R}
    {x₀ : WithLp 2 (ℝ × E)} (C : SimultaneousChart Ω ex x₀)
    {η : WithLp 2 (ℝ × E) → ℝ} (hη : ContDiff ℝ ∞ η)
    {M : ℝ} (hM : 0 ≤ M) (hηM : ∀ x, |η x| ≤ M) (hgM : ∀ x, ‖∇ η x‖ ≤ M)
    (hη_supp : tsupport η ⊆ C.iso ⁻¹' normalCylinder (C.height / 2) C.radius)
    {k : ℕ} (hk : C.startIdx ≤ k) (uk : W1p volume (ex.domain k) 2) :
    W1p.lipschitzChartTrace ENNReal.ofNat_ne_top (C.shiftedChart k hk) η hη hM
      (fun x _ ↦ hηM x) (fun x _ ↦ hgM x)
      ((tsupport_subset_chart_and_shifted C hη_supp).2 k hk) uk =
    W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
      (chartFlatApprox C hη hM hηM hgM hη_supp hk uk) :=
  (W1p.lipschitzChartTrace_apply ..).trans (W1p.normalEpigraphTrace_apply ..)

/-- A.e. identification and collar-integral equality between `vk - V ∘ S_k` on the half-space and
`η * (u_k - U)` on `ex.domain k`. -/
private theorem local_simultaneousChart_diff_ae_and_collar_eq
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} {ex : SmoothConvexExhaustion Ω r R}
    {x₀ : WithLp 2 (ℝ × E)} (C : SimultaneousChart Ω ex x₀)
    {η : WithLp 2 (ℝ × E) → ℝ} (hη : ContDiff ℝ ∞ η)
    {M : ℝ} (hM : 0 ≤ M) (hηM : ∀ x, |η x| ≤ M) (hgM : ∀ x, ‖∇ η x‖ ≤ M)
    (hη_supp : tsupport η ⊆ C.iso ⁻¹' normalCylinder (C.height / 2) C.radius)
    {u : ∀ k, W1p volume (ex.domain k) 2} {U : W1p volume Ω 2}
    {k : ℕ} (hk : C.startIdx ≤ k) :
    let V := chartFlatLimit C hη hM hηM hgM hη_supp U
    let vk := chartFlatApprox C hη hM hηM hgM hη_supp hk (u k)
    let Pk := (graphFlattening (C.approxGraph k)
      (C.approxChart k hk).lipschitzWith.continuous).symm.trans C.iso.symm.toHomeomorph
    let Sk := (graphFlattening (chartGapShift C k) (continuous_chartGapShift C hk)).symm
    ((fun z ↦ W1p.value vk z - W1p.value V (Sk z))
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      fun z ↦ (ex.domain k : Set (WithLp 2 (ℝ × E))).indicator
        (fun x ↦ η x * (W1p.value (u k) x - W1p.value U x)) (Pk z)) ∧
    (∫ x in (ex.domain k : Set (WithLp 2 (ℝ × E))),
        (η x * (W1p.value (u k) x - W1p.value U x)) ^ 2 =
      ∫ z in (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
        (W1p.value vk z - W1p.value V (Sk z)) ^ 2) := by
  intro V vk Pk Sk
  have hsupp := tsupport_subset_chart_and_shifted C hη_supp
  let X := WithLp 2 (ℝ × E)
  let H : Set X := (normalHalfSpace (E := E) 0 : Set X)
  let P : X ≃ₜ X := (graphFlattening C.graph C.chart.lipschitzWith.continuous).symm.trans
    C.iso.symm.toHomeomorph
  have hPk_mp : MeasurePreserving Pk volume volume :=
    C.iso.symm.measurePreserving.comp
      (measurePreserving_graphFlattening_symm (C.approxGraph k)
        (C.approxChart k hk).lipschitzWith.continuous)
  have hPk_eq : ∀ z : X,
      (C.shiftedIso k).symm
        ((graphFlattening (C.shiftedGraph k) (C.shiftedChart k hk).lipschitzWith.continuous).symm z)
        = Pk z := fun z ↦ by
    simp only [Pk, Homeomorph.trans_apply, AffineIsometryEquiv.coe_toHomeomorph,
      graphFlattening_symm_apply, C.shiftedIsoSymmEq, C.shiftedGraphEq]
    congr 1
    apply WithLp.ofLp_injective
    ext
    · change z.fst + (C.approxGraph k z.snd - C.approxGraph k 0) + C.approxGraph k 0 =
        z.fst + C.approxGraph k z.snd
      ring
    · rfl
  have hV_ae : W1p.value V =ᵐ[volume.restrict H]
      fun z ↦ (Ω : Set X).indicator (fun x ↦ η x * W1p.value U x) (P z) := by
    have h1 := W1p.value_normalEpigraphEquivL_ae C.chart.lipschitzWith
      (W1p.lipschitzChartLocalizeL C.chart η hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) hsupp.1 U)
    have h2 := W1p.value_lipschitzChartLocalizeL_ae C.chart hη hM (fun x _ ↦ hηM x)
      (fun x _ ↦ hgM x) hsupp.1 U
    have hfl_mp : MeasurePreserving
        (graphFlattening C.graph C.chart.lipschitzWith.continuous).symm
        (volume.restrict H)
        (volume.restrict (normalEpigraph ⟨C.graph, C.chart.lipschitzWith.continuous⟩ : Set X)) := by
      have hpre : ((graphFlattening C.graph C.chart.lipschitzWith.continuous).symm ⁻¹'
          (normalEpigraph ⟨C.graph, C.chart.lipschitzWith.continuous⟩ : Set X)) = H := by
        ext z
        simp only [mem_preimage, SetLike.mem_coe, mem_normalEpigraph, graphFlattening_symm_apply,
          H, mem_normalHalfSpace]
        change C.graph z.snd < z.fst + C.graph z.snd ↔ 0 < z.fst
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [← hpre]
      exact (measurePreserving_graphFlattening_symm C.graph
        C.chart.lipschitzWith.continuous).restrict_preimage
          (normalEpigraph ⟨C.graph, C.chart.lipschitzWith.continuous⟩).isOpen.measurableSet
    filter_upwards [h1, hfl_mp.quasiMeasurePreserving.ae h2] with z hz1 hz2
    dsimp only [V, chartFlatLimit]
    simpa only [P, Homeomorph.trans_apply, AffineIsometryEquiv.coe_toHomeomorph, smul_eq_mul]
      using hz1.trans hz2
  have hvk_ae : W1p.value vk =ᵐ[volume.restrict H]
      fun z ↦ (ex.domain k : Set X).indicator (fun x ↦ η x * W1p.value (u k) x) (Pk z) := by
    have h1 := W1p.value_normalEpigraphEquivL_ae (C.shiftedChart k hk).lipschitzWith
      (W1p.lipschitzChartLocalizeL (C.shiftedChart k hk) η hη hM
        (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) (hsupp.2 k hk) (u k))
    have h2 := W1p.value_lipschitzChartLocalizeL_ae (C.shiftedChart k hk) hη hM
      (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) (hsupp.2 k hk) (u k)
    have hfl_mp : MeasurePreserving
        (graphFlattening (C.shiftedGraph k) (C.shiftedChart k hk).lipschitzWith.continuous).symm
        (volume.restrict H)
        (volume.restrict (normalEpigraph
          ⟨C.shiftedGraph k, (C.shiftedChart k hk).lipschitzWith.continuous⟩ : Set X)) := by
      have hpre : ((graphFlattening (C.shiftedGraph k)
          (C.shiftedChart k hk).lipschitzWith.continuous).symm ⁻¹'
          (normalEpigraph ⟨C.shiftedGraph k,
            (C.shiftedChart k hk).lipschitzWith.continuous⟩ : Set X)) = H := by
        ext z
        simp only [mem_preimage, SetLike.mem_coe, mem_normalEpigraph, graphFlattening_symm_apply,
          H, mem_normalHalfSpace]
        change C.shiftedGraph k z.snd < z.fst + C.shiftedGraph k z.snd ↔ 0 < z.fst
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [← hpre]
      exact (measurePreserving_graphFlattening_symm (C.shiftedGraph k)
        (C.shiftedChart k hk).lipschitzWith.continuous).restrict_preimage
          (normalEpigraph ⟨C.shiftedGraph k,
            (C.shiftedChart k hk).lipschitzWith.continuous⟩).isOpen.measurableSet
    filter_upwards [h1, hfl_mp.quasiMeasurePreserving.ae h2] with z hz1 hz2
    dsimp only [vk, chartFlatApprox]
    have hcomb := hz1.trans hz2
    simpa only [hPk_eq z, smul_eq_mul] using hcomb
  have hPSk_of_ball : ∀ {z : X}, z.snd ∈ Metric.ball (0 : E) C.radius → P (Sk z) = Pk z :=
    fun {z} hball ↦ by
      have hgs : chartGapShift C k z.snd = C.approxGraph k z.snd - C.graph z.snd :=
        chartGapShift_eq_of_mem_ball C hk hball
      dsimp only [P, Sk, Pk]
      rw [Homeomorph.trans_apply, Homeomorph.trans_apply, AffineIsometryEquiv.coe_toHomeomorph,
        graphFlattening_symm_apply, graphFlattening_symm_apply, graphFlattening_symm_apply]
      congr 1
      apply WithLp.ofLp_injective
      ext
      · change z.fst + chartGapShift C k z.snd + C.graph z.snd = z.fst + C.approxGraph k z.snd
        rw [hgs]; ring
      · rfl
  have hdiff_ae : (fun z ↦ W1p.value vk z - W1p.value V (Sk z)) =ᵐ[volume.restrict H]
      fun z ↦ (ex.domain k : Set X).indicator
        (fun x ↦ η x * (W1p.value (u k) x - W1p.value U x)) (Pk z) := by
    have hV_shift : (fun z ↦ W1p.value V (Sk z)) =ᵐ[volume.restrict H]
        fun z ↦ (Ω : Set X).indicator (fun x ↦ η x * W1p.value U x) (P (Sk z)) :=
      ae_of_ae_map Sk.continuous.measurable.aemeasurable
        (hV_ae.filter_mono (ae_mono (map_graphFlattening_symm_restrict_le
          (continuous_chartGapShift C hk) fun y ↦ (chartGapShift_bounds C k y).1)))
    filter_upwards [hvk_ae, hV_shift,
      ae_restrict_mem (normalHalfSpace (E := E) 0).isOpen.measurableSet] with z h1 h2 hzH
    rw [h1, h2]
    by_cases hmem : Pk z ∈ tsupport η
    · have hcyl : C.iso (Pk z) ∈ normalCylinder (C.height / 2) C.radius := hη_supp hmem
      have hball : z.snd ∈ Metric.ball (0 : E) C.radius := by
        have h2' : ‖(C.iso (Pk z)).snd‖ < C.radius := (mem_normalCylinder.1 hcyl).2.2
        have hsnd : (C.iso (Pk z)).snd = z.snd := by
          simp [Pk, graphFlattening_symm_apply, WithLp.toLp_snd]
        rw [Metric.mem_ball, dist_zero_right, ← hsnd]
        exact h2'
      have hPSk : P (Sk z) = Pk z := hPSk_of_ball hball
      have hcyl_full : C.iso (Pk z) ∈ normalCylinder C.height C.radius :=
        normalCylinder_mono (by linarith [C.heightPos]) le_rfl hcyl
      have hdom : Pk z ∈ (ex.domain k : Set X) := by
        rw [(C.approxChart k hk).mem_iff hcyl_full]
        have hfst : (C.iso (Pk z)).fst = z.fst + C.approxGraph k z.snd := by
          simp [Pk, graphFlattening_symm_apply, WithLp.toLp_fst]
        have hsnd : (C.iso (Pk z)).snd = z.snd := by
          simp [Pk, graphFlattening_symm_apply, WithLp.toLp_snd]
        have hzfst : (0 : ℝ) < z.fst := (mem_normalHalfSpace (E := E) 0 z).1 hzH
        rw [hfst, hsnd]; linarith
      have hΩmem : Pk z ∈ (Ω : Set X) := ex.subsetDomain k hdom
      rw [hPSk, indicator_of_mem hdom, indicator_of_mem hΩmem, indicator_of_mem hdom, mul_sub]
    · have hη0 : η (Pk z) = 0 := image_eq_zero_of_notMem_tsupport hmem
      have hη0' : η (P (Sk z)) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem'
        have hcyl' : C.iso (P (Sk z)) ∈ normalCylinder (C.height / 2) C.radius := hη_supp hmem'
        have hball : z.snd ∈ Metric.ball (0 : E) C.radius := by
          have h2' : ‖(C.iso (P (Sk z))).snd‖ < C.radius := (mem_normalCylinder.1 hcyl').2.2
          have hsnd : (C.iso (P (Sk z))).snd = z.snd := by
            dsimp only [P, Sk]
            rw [Homeomorph.trans_apply, AffineIsometryEquiv.coe_toHomeomorph,
              C.iso.apply_symm_apply, graphFlattening_symm_apply, graphFlattening_symm_apply]
            rfl
          rw [Metric.mem_ball, dist_zero_right, ← hsnd]
          exact h2'
        exact hmem (hPSk_of_ball hball ▸ hmem')
      by_cases hdom : Pk z ∈ (ex.domain k : Set X)
      · rw [indicator_of_mem hdom, indicator_of_mem hdom, hη0, zero_mul, zero_mul]
        by_cases hΩ' : P (Sk z) ∈ (Ω : Set X)
        · rw [indicator_of_mem hΩ', hη0', zero_mul, sub_zero]
        · rw [indicator_of_notMem hΩ', sub_zero]
      · rw [indicator_of_notMem hdom, indicator_of_notMem hdom]
        by_cases hΩ' : P (Sk z) ∈ (Ω : Set X)
        · rw [indicator_of_mem hΩ', hη0', zero_mul, sub_zero]
        · rw [indicator_of_notMem hΩ', sub_zero]
  refine ⟨hdiff_ae, ?_⟩
  have hRHS : ∫ z in H, (W1p.value vk z - W1p.value V (Sk z)) ^ 2 =
      ∫ z in H, ((ex.domain k : Set X).indicator
        (fun x ↦ η x * (W1p.value (u k) x - W1p.value U x)) (Pk z)) ^ 2 :=
    integral_congr_ae (hdiff_ae.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz])
  rw [hRHS]
  have hind : ∀ z : X,
      ((ex.domain k : Set X).indicator
          (fun x ↦ η x * (W1p.value (u k) x - W1p.value U x)) (Pk z)) ^ 2 =
        (ex.domain k : Set X).indicator
          (fun x ↦ (η x * (W1p.value (u k) x - W1p.value U x)) ^ 2) (Pk z) := fun z ↦ by
    by_cases hx : Pk z ∈ (ex.domain k : Set X) <;> simp [hx]
  simp_rw [hind]
  rw [← integral_indicator (normalHalfSpace (E := E) 0).isOpen.measurableSet,
    ← integral_indicator (ex.domain k).isOpen.measurableSet]
  rw [← hPk_mp.integral_comp Pk.measurableEmbedding
    ((ex.domain k : Set X).indicator
      (fun x ↦ (η x * (W1p.value (u k) x - W1p.value U x)) ^ 2))]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  by_cases hzH : z ∈ H
  · rw [indicator_of_mem hzH]
  · rw [indicator_of_notMem hzH]
    by_cases hmem : Pk z ∈ tsupport η
    · have hcyl : C.iso (Pk z) ∈ normalCylinder C.height C.radius := hsupp.1 hmem
      have hnotdom : Pk z ∉ (ex.domain k : Set X) := by
        rw [(C.approxChart k hk).mem_iff hcyl]
        intro hlt
        apply hzH
        rw [SetLike.mem_coe, mem_normalHalfSpace]
        have hfst : (C.iso (Pk z)).fst = z.fst + C.approxGraph k z.snd := by
          simp [Pk, graphFlattening_symm_apply, WithLp.toLp_fst]
        have hsnd : (C.iso (Pk z)).snd = z.snd := by
          simp [Pk, graphFlattening_symm_apply, WithLp.toLp_snd]
        rw [hfst, hsnd] at hlt
        change 0 < z.fst
        linarith
      dsimp only
      rw [indicator_of_notMem hnotdom]
    · have hη0 : η (Pk z) = 0 := image_eq_zero_of_notMem_tsupport hmem
      dsimp only
      by_cases hdom : Pk z ∈ (ex.domain k : Set X)
      · rw [indicator_of_mem hdom, hη0, zero_mul, zero_pow two_ne_zero]
      · rw [indicator_of_notMem hdom]

/-- Convergence to `0` of the shifted half-space `L²` difference `∫_H (vk - V ∘ S_k)²`. -/
private theorem local_simultaneousChart_shift_diff_tendsto
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} {ex : SmoothConvexExhaustion Ω r R}
    {x₀ : WithLp 2 (ℝ × E)} (C : SimultaneousChart Ω ex x₀)
    {η : WithLp 2 (ℝ × E) → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    {M : ℝ} (hM : 0 ≤ M) (hηM : ∀ x, |η x| ≤ M) (hgM : ∀ x, ‖∇ η x‖ ≤ M)
    (hη_supp : tsupport η ⊆ C.iso ⁻¹' normalCylinder (C.height / 2) C.radius)
    {u : ∀ k, W1p volume (ex.domain k) 2} {U : W1p volume Ω 2} {B : ℝ}
    (hB_nn : 0 ≤ B) (hu_bd : ∀ k, ‖u k‖ ≤ B)
    (hu_cpt : ∀ K : Set (WithLp 2 (ℝ × E)), IsCompact K →
      K ⊆ (Ω : Set (WithLp 2 (ℝ × E))) →
      Tendsto (fun k ↦ ∫ x in K, (W1p.value (u k) x - W1p.value U x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ if hk : C.startIdx ≤ k then
        ∫ z in (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
          (W1p.value (chartFlatApprox C hη hM hηM hgM hη_supp hk (u k)) z -
            W1p.value (chartFlatLimit C hη hM hηM hgM hη_supp U)
              ((graphFlattening (chartGapShift C k)
                (continuous_chartGapShift C hk)).symm z)) ^ 2
      else 0) atTop (𝓝 0) := by
  have hsupp := tsupport_subset_chart_and_shifted C hη_supp
  let X := WithLp 2 (ℝ × E)
  let H : Set X := (normalHalfSpace (E := E) 0 : Set X)
  let V : W1p volume (normalHalfSpace (E := E) 0) 2 :=
    chartFlatLimit C hη hM hηM hgM hη_supp U
  let vk : ∀ k, C.startIdx ≤ k → W1p volume (normalHalfSpace (E := E) 0) 2 := fun k hk ↦
    chartFlatApprox C hη hM hηM hgM hη_supp hk (u k)
  let C1 : ℝ := (1 + (C.lipConst : ℝ)) * (2 * M * B)
  have hC1_nn : 0 ≤ C1 := by positivity
  have hvk_norm : ∀ k (hk : C.startIdx ≤ k), ‖vk k hk‖ ≤ C1 := fun k hk ↦ by
    calc ‖vk k hk‖
        ≤ (1 + (C.lipConst : ℝ)) *
            ‖W1p.lipschitzChartLocalizeL (C.shiftedChart k hk) η hη hM
              (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) (hsupp.2 k hk) (u k)‖ :=
          W1p.norm_normalEpigraphEquivL_le (C.shiftedChart k hk).lipschitzWith _
      _ ≤ (1 + (C.lipConst : ℝ)) * (2 * M * ‖u k‖) :=
          mul_le_mul_of_nonneg_left (W1p.norm_lipschitzChartLocalizeL_le _ _ _ _ _ _ _)
            (by positivity)
      _ ≤ C1 := by
          dsimp only [C1]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hu_bd k) (by positivity)) (by positivity)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let D0 : ℝ := 8 * C1 ^ 2 + 8 * ‖V‖ ^ 2 + 1
  have hD0_pos : 0 < D0 := by positivity
  let δ : ℝ := ε / (4 * D0)
  have hδ : 0 < δ := by positivity
  let Kδ : Set X := tsupport η ∩ C.iso ⁻¹' {w : X | C.graph w.snd + δ ≤ w.fst}
  have hKδ_closed : IsClosed {w : X | C.graph w.snd + δ ≤ w.fst} :=
    isClosed_le ((C.chart.lipschitzWith.continuous.comp
      (WithLp.sndL 2 ℝ ℝ E).continuous).add continuous_const)
      (WithLp.fstL 2 ℝ ℝ E).continuous
  have hKδ_cpt : IsCompact Kδ :=
    hη_cpt.of_isClosed_subset ((isClosed_tsupport η).inter
      (hKδ_closed.preimage C.iso.continuous)) inter_subset_left
  have hKδ_sub : Kδ ⊆ (Ω : Set X) := fun x hx ↦ by
    have hcyl : C.iso x ∈ normalCylinder C.height C.radius := hsupp.1 hx.1
    rw [C.chart.toIsLipschitzChart.mem_iff hcyl]
    have hge : C.graph (C.iso x).snd + δ ≤ (C.iso x).fst := hx.2
    linarith
  have hgap_ev : ∀ᶠ k in atTop, max (C.gapBound k) 0 < δ := by
    have h1 : Tendsto (fun k ↦ max (C.gapBound k) 0) atTop (𝓝 (max 0 0)) :=
      C.tendstoGap.max tendsto_const_nhds
    rw [max_self] at h1
    exact h1.eventually (Iio_mem_nhds hδ)
  have hK_ev : ∀ᶠ k in atTop,
      M ^ 2 * ∫ x in Kδ, (W1p.value (u k) x - W1p.value U x) ^ 2 < ε / 2 := by
    have h1 : Tendsto (fun k ↦ M ^ 2 * ∫ x in Kδ, (W1p.value (u k) x - W1p.value U x) ^ 2)
        atTop (𝓝 (M ^ 2 * 0)) :=
      (hu_cpt Kδ hKδ_cpt hKδ_sub).const_mul (M ^ 2)
    rw [mul_zero] at h1
    exact h1.eventually (Iio_mem_nhds (half_pos hε))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((eventually_ge_atTop C.startIdx).and
      ((ex.eventually_subset_domain hKδ_cpt hKδ_sub).and (hgap_ev.and hK_ev)))
  refine ⟨N, fun k hkN ↦ ?_⟩
  obtain ⟨hk, hKδ_dom, hgap_k, hK_k⟩ := hN k hkN
  rw [dite_eq_left hk, Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  let Aδ : Set X := {z | 0 < z.fst ∧ z.fst ≤ δ}
  let Bδ : Set X := {z | δ < z.fst}
  have hA_meas : MeasurableSet Aδ :=
    (measurableSet_lt measurable_const (WithLp.fstL 2 ℝ ℝ E).continuous.measurable).inter
      (measurableSet_le (WithLp.fstL 2 ℝ ℝ E).continuous.measurable measurable_const)
  have hB_meas : MeasurableSet Bδ :=
    measurableSet_lt measurable_const (WithLp.fstL 2 ℝ ℝ E).continuous.measurable
  have hH_union : H = Aδ ∪ Bδ := by
    ext z
    have hmemH : z ∈ H ↔ 0 < z.fst := mem_normalHalfSpace (E := E) 0 z
    rw [hmemH]
    simp only [mem_union, Aδ, Bδ, mem_ofPred_eq]
    constructor
    · intro hpos
      by_cases hle : z.fst ≤ δ
      · exact Or.inl ⟨hpos, hle⟩
      · exact Or.inr (lt_of_not_ge hle)
    · rintro (⟨hpos, _⟩ | hgt)
      · exact hpos
      · exact lt_trans hδ hgt
  have hA_sub_H : Aδ ⊆ H := hH_union ▸ subset_union_left
  have hB_sub_H : Bδ ⊆ H := hH_union ▸ subset_union_right
  have hH_disj : Disjoint Aδ Bδ := Set.disjoint_left.2 fun z hA hB ↦ not_lt.2 hA.2 hB
  let Sk := (graphFlattening (chartGapShift C k) (continuous_chartGapShift C hk)).symm
  let Pk := (graphFlattening (C.approxGraph k)
    (C.approxChart k hk).lipschitzWith.continuous).symm.trans C.iso.symm.toHomeomorph
  have hPk_mp : MeasurePreserving Pk volume volume :=
    C.iso.symm.measurePreserving.comp
      (measurePreserving_graphFlattening_symm (C.approxGraph k)
        (C.approxChart k hk).lipschitzWith.continuous)
  let Pk_L2 := halfSpaceShiftL (continuous_chartGapShift C hk)
    (fun y ↦ (chartGapShift_bounds C k y).1)
  have hint_diff : Integrable (fun z ↦ (W1p.value (vk k hk) z - W1p.value V (Sk z)) ^ 2)
      (volume.restrict H) := by
    have hmem : MemLp (fun z ↦ W1p.value (vk k hk) z - W1p.value V (Sk z)) 2
        (volume.restrict H) := by
      refine (Lp.memLp (W1p.value (vk k hk) - Pk_L2 (W1p.value V))).ae_eq ?_
      filter_upwards [Lp.coeFn_sub (W1p.value (vk k hk)) (Pk_L2 (W1p.value V)),
        halfSpaceShiftL_ae (continuous_chartGapShift C hk)
          (fun y ↦ (chartGapShift_bounds C k y).1) (W1p.value V)] with z h1 h2
      rw [h1, Pi.sub_apply, h2]
    exact hmem.integrable_sq
  have hsplit : ∫ z in H, (W1p.value (vk k hk) z - W1p.value V (Sk z)) ^ 2 =
      (∫ z in Aδ, (W1p.value (vk k hk) z - W1p.value V (Sk z)) ^ 2) +
        ∫ z in Bδ, (W1p.value (vk k hk) z - W1p.value V (Sk z)) ^ 2 := by
    rw [hH_union, setIntegral_union hH_disj hB_meas
      (hint_diff.mono_measure (Measure.restrict_mono hA_sub_H le_rfl))
      (hint_diff.mono_measure (Measure.restrict_mono hB_sub_H le_rfl))]
  have hA_bound : ∫ z in Aδ, (W1p.value (vk k hk) z - W1p.value V (Sk z)) ^ 2 ≤
      8 * δ * C1 ^ 2 + 16 * δ * ‖V‖ ^ 2 := by
    have hv_int : Integrable (fun z ↦ (W1p.value (vk k hk) z) ^ 2) (volume.restrict Aδ) :=
      ((Lp.memLp (W1p.value (vk k hk))).integrable_sq).mono_measure
        (Measure.restrict_mono hA_sub_H le_rfl)
    have hV_int : Integrable (fun z ↦ (W1p.value V (Sk z)) ^ 2) (volume.restrict Aδ) := by
      have hmem : MemLp (fun z ↦ W1p.value V (Sk z)) 2 (volume.restrict H) :=
        (Lp.memLp (Pk_L2 (W1p.value V))).ae_eq
          (halfSpaceShiftL_ae (continuous_chartGapShift C hk)
            (fun y ↦ (chartGapShift_bounds C k y).1) (W1p.value V))
      exact hmem.integrable_sq.mono_measure (Measure.restrict_mono hA_sub_H le_rfl)
    have hpt : ∀ z : X, (W1p.value (vk k hk) z - W1p.value V (Sk z)) ^ 2 ≤
        2 * (W1p.value (vk k hk) z) ^ 2 + 2 * (W1p.value V (Sk z)) ^ 2 := fun z ↦ by
      nlinarith [sq_nonneg (W1p.value (vk k hk) z + W1p.value V (Sk z))]
    have h1 : ∫ z in Aδ, (W1p.value (vk k hk) z) ^ 2 ≤ 4 * δ * C1 ^ 2 := by
      calc ∫ z in Aδ, (W1p.value (vk k hk) z) ^ 2
          ≤ 4 * δ * ‖vk k hk‖ ^ 2 := setIntegral_halfSpace_strip_sq_le hδ (vk k hk)
        _ ≤ 4 * δ * C1 ^ 2 := by
            have hsq := pow_le_pow_left₀ (norm_nonneg _) (hvk_norm k hk) 2
            nlinarith
    have h2 : ∫ z in Aδ, (W1p.value V (Sk z)) ^ 2 ≤ 8 * δ * ‖V‖ ^ 2 := by
      let A2 : Set X := {w | 0 < w.fst ∧ w.fst ≤ 2 * δ}
      have hA2_sub : Sk '' Aδ ⊆ A2 := by
        rintro _ ⟨z, hz, rfl⟩
        refine ⟨?_, ?_⟩
        · simp only [Sk, graphFlattening_symm_apply, WithLp.toLp_fst]
          linarith [hz.1, (chartGapShift_bounds C k z.snd).1]
        · simp only [Sk, graphFlattening_symm_apply, WithLp.toLp_fst]
          linarith [hz.2, (chartGapShift_bounds C k z.snd).2, hgap_k]
      have hSk_mp := measurePreserving_graphFlattening_symm
        (chartGapShift C k) (continuous_chartGapShift C hk)
      have hA2_sub_H : A2 ⊆ (normalHalfSpace (E := E) 0 : Set X) := fun w hw ↦
        (mem_normalHalfSpace (E := E) 0 w).2 hw.1
      have hA2_int : Integrable (fun w ↦ (W1p.value V w) ^ 2) (volume.restrict A2) :=
        ((Lp.memLp (W1p.value V)).integrable_sq).mono_measure
          (Measure.restrict_mono hA2_sub_H le_rfl)
      have hchg : ∫ z in Aδ, (W1p.value V (Sk z)) ^ 2 =
          ∫ w in Sk '' Aδ, (W1p.value V w) ^ 2 := by
        rw [← integral_indicator hA_meas,
          ← integral_indicator (Sk.measurableEmbedding.measurableSet_image.2 hA_meas)]
        rw [← hSk_mp.integral_comp Sk.measurableEmbedding
          ((Sk '' Aδ).indicator fun w ↦ (W1p.value V w) ^ 2)]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        change Aδ.indicator (fun z ↦ (W1p.value V (Sk z)) ^ 2) z =
          (Sk '' Aδ).indicator (fun w ↦ (W1p.value V w) ^ 2) (Sk z)
        by_cases hz : z ∈ Aδ
        · rw [indicator_of_mem hz, indicator_of_mem (mem_image_of_mem Sk hz)]
        · rw [indicator_of_notMem hz,
            indicator_of_notMem (fun h ↦ hz ((Sk.injective.mem_set_image).1 h))]
      calc ∫ z in Aδ, (W1p.value V (Sk z)) ^ 2
          = ∫ w in Sk '' Aδ, (W1p.value V w) ^ 2 := hchg
        _ ≤ ∫ w in A2, (W1p.value V w) ^ 2 :=
            setIntegral_mono_set hA2_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (Eventually.of_forall hA2_sub)
        _ ≤ 4 * (2 * δ) * ‖V‖ ^ 2 := setIntegral_halfSpace_strip_sq_le (by linarith) V
        _ = 8 * δ * ‖V‖ ^ 2 := by ring
    calc ∫ z in Aδ, (W1p.value (vk k hk) z - W1p.value V (Sk z)) ^ 2
        ≤ ∫ z in Aδ, (2 * (W1p.value (vk k hk) z) ^ 2 + 2 * (W1p.value V (Sk z)) ^ 2) :=
          integral_mono (hint_diff.mono_measure (Measure.restrict_mono hA_sub_H le_rfl))
            ((hv_int.const_mul 2).add (hV_int.const_mul 2)) hpt
      _ = 2 * (∫ z in Aδ, (W1p.value (vk k hk) z) ^ 2) +
            2 * (∫ z in Aδ, (W1p.value V (Sk z)) ^ 2) := by
          rw [integral_add (hv_int.const_mul 2) (hV_int.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 8 * δ * C1 ^ 2 + 16 * δ * ‖V‖ ^ 2 := by linarith
  have hB_bound : ∫ z in Bδ, (W1p.value (vk k hk) z - W1p.value V (Sk z)) ^ 2 ≤
      M ^ 2 * ∫ x in Kδ, (W1p.value (u k) x - W1p.value U x) ^ 2 := by
    have hdiff_k :=
      (local_simultaneousChart_diff_ae_and_collar_eq (u := u) (U := U) C hη hM hηM hgM hη_supp hk).1
    have hB_ae : (fun z ↦ (W1p.value (vk k hk) z - W1p.value V (Sk z)) ^ 2)
        =ᵐ[volume.restrict Bδ]
        fun z ↦ ((ex.domain k : Set X).indicator
          (fun x ↦ η x * (W1p.value (u k) x - W1p.value U x)) (Pk z)) ^ 2 :=
      (hdiff_k.filter_mono (ae_mono (Measure.restrict_mono hB_sub_H le_rfl))).mono
        fun _ hz ↦ by dsimp only at hz ⊢; exact congrArg (· ^ 2) hz
    have hK_mem : MemLp (fun x ↦ W1p.value (u k) x - W1p.value U x) 2 (volume.restrict Kδ) :=
      ((Lp.memLp (W1p.value (u k))).mono_measure (Measure.restrict_mono hKδ_dom le_rfl)).sub
        ((Lp.memLp (W1p.value U)).mono_measure (Measure.restrict_mono hKδ_sub le_rfl))
    have hK_int : IntegrableOn (fun x ↦ M ^ 2 * (W1p.value (u k) x - W1p.value U x) ^ 2)
        Kδ volume := hK_mem.integrable_sq.const_mul (M ^ 2)
    have hB_int : IntegrableOn (fun z ↦ ((ex.domain k : Set X).indicator
        (fun x ↦ η x * (W1p.value (u k) x - W1p.value U x)) (Pk z)) ^ 2) Bδ volume :=
      (hint_diff.mono_measure (Measure.restrict_mono hB_sub_H le_rfl)).congr hB_ae
    rw [integral_congr_ae hB_ae, ← integral_indicator hB_meas, ← integral_const_mul,
      ← integral_indicator hKδ_cpt.measurableSet,
      ← hPk_mp.integral_comp Pk.measurableEmbedding
        (Kδ.indicator fun x ↦ M ^ 2 * (W1p.value (u k) x - W1p.value U x) ^ 2)]
    refine integral_mono (hB_int.integrable_indicator hB_meas)
      (hPk_mp.integrable_comp_of_integrable
        (hK_int.integrable_indicator hKδ_cpt.measurableSet)) fun z ↦ ?_
    by_cases hzB : z ∈ Bδ
    · rw [indicator_of_mem hzB]
      by_cases hmem : Pk z ∈ tsupport η
      · have hcyl : C.iso (Pk z) ∈ normalCylinder (C.height / 2) C.radius := hη_supp hmem
        have hball : z.snd ∈ Metric.ball (0 : E) C.radius := by
          have h2' : ‖(C.iso (Pk z)).snd‖ < C.radius := (mem_normalCylinder.1 hcyl).2.2
          have hsnd : (C.iso (Pk z)).snd = z.snd := by
            simp [Pk, graphFlattening_symm_apply, WithLp.toLp_snd]
          rw [Metric.mem_ball, dist_zero_right, ← hsnd]
          exact h2'
        have hKmem : Pk z ∈ Kδ := by
          refine ⟨hmem, ?_⟩
          change C.graph (C.iso (Pk z)).snd + δ ≤ (C.iso (Pk z)).fst
          have hfst : (C.iso (Pk z)).fst = z.fst + C.approxGraph k z.snd := by
            simp [Pk, graphFlattening_symm_apply, WithLp.toLp_fst]
          have hsnd : (C.iso (Pk z)).snd = z.snd := by
            simp [Pk, graphFlattening_symm_apply, WithLp.toLp_snd]
          rw [hfst, hsnd]
          linarith [C.graphLeApprox k hk z.snd hball, show δ < z.fst from hzB]
        rw [indicator_of_mem hKmem]
        by_cases hdom : Pk z ∈ (ex.domain k : Set X)
        · rw [indicator_of_mem hdom, mul_pow]
          have hηsq : (η (Pk z)) ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hηM _) 2
          exact mul_le_mul_of_nonneg_right hηsq (sq_nonneg _)
        · rw [indicator_of_notMem hdom, zero_pow two_ne_zero]
          exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      · have hη0 : η (Pk z) = 0 := image_eq_zero_of_notMem_tsupport hmem
        have hLHS0 : ((ex.domain k : Set X).indicator
            (fun x ↦ η x * (W1p.value (u k) x - W1p.value U x)) (Pk z)) ^ 2 = 0 := by
          by_cases hdom : Pk z ∈ (ex.domain k : Set X)
          · simp [hdom, hη0]
          · simp [hdom]
        rw [hLHS0]
        exact indicator_nonneg (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) _
    · rw [indicator_of_notMem hzB]
      exact indicator_nonneg (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) _
  have hA_lt : 8 * δ * C1 ^ 2 + 16 * δ * ‖V‖ ^ 2 < ε / 2 := by
    have h2eq : 2 * δ * D0 = ε / 2 := by
      dsimp only [δ]; field_simp [hD0_pos.ne']; ring
    have hstr : 8 * δ * C1 ^ 2 + 16 * δ * ‖V‖ ^ 2 < 2 * δ * D0 := by
      dsimp only [D0]; nlinarith [sq_nonneg C1, sq_nonneg ‖V‖]
    linarith
  linarith

/-- `L²(H)` convergence of the flattened localizations `vk - V` on a single `SimultaneousChart`. -/
private theorem local_simultaneousChart_flat_val_tendsto
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} {ex : SmoothConvexExhaustion Ω r R}
    {x₀ : WithLp 2 (ℝ × E)} (C : SimultaneousChart Ω ex x₀)
    {η : WithLp 2 (ℝ × E) → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    {M : ℝ} (hM : 0 ≤ M) (hηM : ∀ x, |η x| ≤ M) (hgM : ∀ x, ‖∇ η x‖ ≤ M)
    (hη_supp : tsupport η ⊆ C.iso ⁻¹' normalCylinder (C.height / 2) C.radius)
    {u : ∀ k, W1p volume (ex.domain k) 2} {U : W1p volume Ω 2} {B : ℝ}
    (hB_nn : 0 ≤ B) (hu_bd : ∀ k, ‖u k‖ ≤ B)
    (hu_cpt : ∀ K : Set (WithLp 2 (ℝ × E)), IsCompact K →
      K ⊆ (Ω : Set (WithLp 2 (ℝ × E))) →
      Tendsto (fun k ↦ ∫ x in K, (W1p.value (u k) x - W1p.value U x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ if hk : C.startIdx ≤ k then
        ‖W1p.value (chartFlatApprox C hη hM hηM hgM hη_supp hk (u k)) -
          W1p.value (chartFlatLimit C hη hM hηM hgM hη_supp U)‖ ^ 2 else 0)
      atTop (𝓝 0) := by
  let X := WithLp 2 (ℝ × E)
  let H : Set X := (normalHalfSpace (E := E) 0 : Set X)
  let V := chartFlatLimit C hη hM hηM hgM hη_supp U
  let vk : ∀ k, C.startIdx ≤ k → W1p volume (normalHalfSpace (E := E) 0) 2 := fun k hk ↦
    chartFlatApprox C hη hM hηM hgM hη_supp hk (u k)
  have hshift_diff_tendsto :=
    local_simultaneousChart_shift_diff_tendsto C hη hη_cpt hM hηM hgM hη_supp hB_nn hu_bd hu_cpt
  refine squeeze_zero_norm' (a := fun k ↦ if hk : C.startIdx ≤ k then
      2 * (∫ z in H, (W1p.value (vk k hk) z -
        W1p.value V ((graphFlattening (chartGapShift C k)
          (continuous_chartGapShift C hk)).symm z)) ^ 2) +
      2 * (max (C.gapBound k) 0) ^ 2 * ‖W1p.gradient V‖ ^ 2 else 0) ?_ ?_
  · filter_upwards [eventually_ge_atTop C.startIdx] with k hk
    rw [dite_eq_left hk, dite_eq_left hk, Real.norm_of_nonneg (sq_nonneg _)]
    let Sk := (graphFlattening (chartGapShift C k) (continuous_chartGapShift C hk)).symm
    let Pk_L2 := halfSpaceShiftL (continuous_chartGapShift C hk)
      (fun y ↦ (chartGapShift_bounds C k y).1)
    have h1 : ‖W1p.value (vk k hk) - W1p.value V‖ ≤
        ‖W1p.value (vk k hk) - Pk_L2 (W1p.value V)‖ +
          ‖Pk_L2 (W1p.value V) - W1p.value V‖ := by
      have hsub : W1p.value (vk k hk) - W1p.value V =
          (W1p.value (vk k hk) - Pk_L2 (W1p.value V)) +
            (Pk_L2 (W1p.value V) - W1p.value V) := by abel
      rw [hsub]
      exact norm_add_le _ _
    have hsq : ‖W1p.value (vk k hk) - W1p.value V‖ ^ 2 ≤
        2 * ‖W1p.value (vk k hk) - Pk_L2 (W1p.value V)‖ ^ 2 +
          2 * ‖Pk_L2 (W1p.value V) - W1p.value V‖ ^ 2 := by
      nlinarith [sq_nonneg (‖W1p.value (vk k hk) - Pk_L2 (W1p.value V)‖ -
        ‖Pk_L2 (W1p.value V) - W1p.value V‖), norm_nonneg (W1p.value (vk k hk) - W1p.value V)]
    have heq1 : ‖W1p.value (vk k hk) - Pk_L2 (W1p.value V)‖ ^ 2 =
        ∫ z in H, (W1p.value (vk k hk) z - W1p.value V (Sk z)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (W1p.value (vk k hk)) (Pk_L2 (W1p.value V)),
        halfSpaceShiftL_ae (continuous_chartGapShift C hk)
          (fun y ↦ (chartGapShift_bounds C k y).1) (W1p.value V)] with z h1' h2'
      rw [h1', Pi.sub_apply, h2', RCLike.inner_apply, conj_trivial, sq]
    have heq2 : ‖Pk_L2 (W1p.value V) - W1p.value V‖ ^ 2 =
        ∫ z in H, (W1p.value V (Sk z) - W1p.value V z) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Pk_L2 (W1p.value V)) (W1p.value V),
        halfSpaceShiftL_ae (continuous_chartGapShift C hk)
          (fun y ↦ (chartGapShift_bounds C k y).1) (W1p.value V)] with z h1' h2'
      rw [h1', Pi.sub_apply, h2', RCLike.inner_apply, conj_trivial, sq]
    have hvar := integral_halfSpace_varyingShift_sq_le (continuous_chartGapShift C hk)
      (le_max_right _ _) (chartGapShift_bounds C k) V
    linarith
  · have h2nd : Tendsto (fun k ↦ 2 * (max (C.gapBound k) 0) ^ 2 * ‖W1p.gradient V‖ ^ 2)
        atTop (𝓝 0) := by
      have hgap : Tendsto (fun k ↦ max (C.gapBound k) 0) atTop (𝓝 0) := by
        simpa only [max_self] using C.tendstoGap.max (tendsto_const_nhds (x := (0 : ℝ)))
      simpa using (((hgap.pow 2).const_mul 2).mul_const (‖W1p.gradient V‖ ^ 2))
    have hsum : Tendsto (fun k ↦
        2 * (if hk : C.startIdx ≤ k then
          ∫ z in H, (W1p.value (vk k hk) z -
            W1p.value V ((graphFlattening (chartGapShift C k)
              (continuous_chartGapShift C hk)).symm z)) ^ 2 else 0) +
        2 * (max (C.gapBound k) 0) ^ 2 * ‖W1p.gradient V‖ ^ 2) atTop (𝓝 0) := by
      simpa using (hshift_diff_tendsto.const_mul 2).add h2nd
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop C.startIdx] with k hk
    simp only [hk, ↓reduceDIte]

/-- Local collar `L²` convergence and local chart trace convergence in `L²(E)` on a single
`SimultaneousChart`. -/
theorem local_simultaneousChart_collar_and_trace_tendsto
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} {ex : SmoothConvexExhaustion Ω r R}
    {x₀ : WithLp 2 (ℝ × E)} (C : SimultaneousChart Ω ex x₀)
    {η : WithLp 2 (ℝ × E) → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    {M : ℝ} (hM : 0 ≤ M) (hηM : ∀ x, |η x| ≤ M) (hgM : ∀ x, ‖∇ η x‖ ≤ M)
    (hη_supp : tsupport η ⊆ C.iso ⁻¹' normalCylinder (C.height / 2) C.radius)
    {u : ∀ k, W1p volume (ex.domain k) 2} {U : W1p volume Ω 2} {B : ℝ}
    (hB_nn : 0 ≤ B) (hu_bd : ∀ k, ‖u k‖ ≤ B)
    (hu_cpt : ∀ K : Set (WithLp 2 (ℝ × E)), IsCompact K →
      K ⊆ (Ω : Set (WithLp 2 (ℝ × E))) →
      Tendsto (fun k ↦ ∫ x in K, (W1p.value (u k) x - W1p.value U x) ^ 2) atTop (𝓝 0)) :
    let hsupp := tsupport_subset_chart_and_shifted C hη_supp
    Tendsto (fun k ↦ ∫ x in (ex.domain k : Set (WithLp 2 (ℝ × E))),
        (η x * (W1p.value (u k) x - W1p.value U x)) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ if hk : C.startIdx ≤ k then
        W1p.lipschitzChartTrace ENNReal.ofNat_ne_top (C.shiftedChart k hk) η hη hM
          (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) (hsupp.2 k hk) (u k) else 0)
      atTop (𝓝 (W1p.lipschitzChartTrace ENNReal.ofNat_ne_top C.chart η hη hM
        (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) hsupp.1 U)) := by
  intro hsupp
  let V := chartFlatLimit C hη hM hηM hgM hη_supp U
  let vk : ∀ k, C.startIdx ≤ k → W1p volume (normalHalfSpace (E := E) 0) 2 := fun k hk ↦
    chartFlatApprox C hη hM hηM hgM hη_supp hk (u k)
  let C1 : ℝ := (1 + (C.lipConst : ℝ)) * (2 * M * B)
  have hvk_norm : ∀ k (hk : C.startIdx ≤ k), ‖vk k hk‖ ≤ C1 := fun k hk ↦ by
    calc ‖vk k hk‖
        ≤ (1 + (C.lipConst : ℝ)) *
            ‖W1p.lipschitzChartLocalizeL (C.shiftedChart k hk) η hη hM
              (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) (hsupp.2 k hk) (u k)‖ :=
          W1p.norm_normalEpigraphEquivL_le (C.shiftedChart k hk).lipschitzWith _
      _ ≤ (1 + (C.lipConst : ℝ)) * (2 * M * ‖u k‖) :=
          mul_le_mul_of_nonneg_left (W1p.norm_lipschitzChartLocalizeL_le _ _ _ _ _ _ _)
            (by positivity)
      _ ≤ C1 := by
          dsimp only [C1]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hu_bd k) (by positivity)) (by positivity)
  have hshift_diff_tendsto :=
    local_simultaneousChart_shift_diff_tendsto C hη hη_cpt hM hηM hgM hη_supp hB_nn hu_bd hu_cpt
  refine ⟨?_, ?_⟩
  · refine hshift_diff_tendsto.congr' ?_
    filter_upwards [eventually_ge_atTop C.startIdx] with k hk
    rw [dite_eq_left hk]
    exact (local_simultaneousChart_diff_ae_and_collar_eq C hη hM hηM hgM hη_supp hk).2.symm
  · have hval_tendsto :=
      local_simultaneousChart_flat_val_tendsto C hη hη_cpt hM hηM hgM hη_supp hB_nn hu_bd hu_cpt
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tr : Tendsto (fun k ↦
        ‖(if hk : C.startIdx ≤ k then
            W1p.lipschitzChartTrace ENNReal.ofNat_ne_top (C.shiftedChart k hk) η hη hM
              (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) (hsupp.2 k hk) (u k) else 0) -
          W1p.lipschitzChartTrace ENNReal.ofNat_ne_top C.chart η hη hM
            (fun x _ ↦ hηM x) (fun x _ ↦ hgM x) hsupp.1 U‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun k ↦
          2 * √(if hk : C.startIdx ≤ k then ‖W1p.value (vk k hk) - W1p.value V‖ ^ 2 else 0) *
            (C1 + ‖V‖)) ?_ ?_
      · filter_upwards [eventually_ge_atTop C.startIdx] with k hk
        rw [dite_eq_left hk, dite_eq_left hk, Real.norm_of_nonneg (sq_nonneg _),
          Real.sqrt_sq (norm_nonneg _),
          chartFlatApprox_trace C hη hM hηM hgM hη_supp hk (u k),
          chartFlatLimit_trace C hη hM hηM hgM hη_supp U, ← map_sub]
        have hmult := norm_halfSpaceTrace_sq_le_mul (vk k hk - V)
        have hval_sub : ‖W1p.value (vk k hk - V)‖ = ‖W1p.value (vk k hk) - W1p.value V‖ := by
          rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
        have hgrad_bd : ‖W1p.gradient (vk k hk - V)‖ ≤ C1 + ‖V‖ := by
          calc ‖W1p.gradient (vk k hk - V)‖
              ≤ ‖vk k hk - V‖ := W1p.norm_gradient_le _
            _ ≤ ‖vk k hk‖ + ‖V‖ := norm_sub_le _ _
            _ ≤ C1 + ‖V‖ := by linarith [hvk_norm k hk]
        rw [hval_sub] at hmult
        exact hmult.trans (mul_le_mul_of_nonneg_left hgrad_bd (by positivity))
      · have h0 : 2 * √(0 : ℝ) * (C1 + ‖V‖) = 0 := by simp
        have hlim := (hval_tendsto.sqrt.const_mul 2).mul_const (C1 + ‖V‖)
        rw [h0] at hlim
        exact hlim
    have hsqrt := hsq_tr.sqrt
    simp only [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

end LocalSimultaneousChart


/-! ### Section 2: Dominated convergence helpers for weighted `L²(B)` pairings -/

section WeightedL2Limits

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Product of an a.e.-bounded measurable function and an `L²` function is integrable on any
finite measure space (without requiring a typeclass `IsFiniteMeasure` instance). -/
theorem integrable_mul_of_memLp_two_of_ae_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ univ < ⊤) {g f : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg_meas : AEStronglyMeasurable g μ) (hg_bd : ∀ᵐ x ∂μ, |g x| ≤ C)
    (hf : MemLp f 2 μ) : Integrable (fun x ↦ g x * f x) μ := by
  have h1 : Integrable (fun _ : α ↦ (1 : ℝ)) μ := integrable_const_iff.2 (Or.inr ⟨hμ⟩)
  have hsq : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
    hf.integrable_sq.congr (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
  refine ((h1.add hsq).const_mul C).mono' (hg_meas.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hg_bd] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  have hnf : |f x| ≤ 1 + ‖f x‖ ^ 2 := by
    rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|f x| - 1)]
  calc |g x| * |f x| ≤ C * |f x| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    _ ≤ C * (1 + ‖f x‖ ^ 2) := mul_le_mul_of_nonneg_left hnf hC

/-- If `g_k → g` a.e. on a bounded ball `B` with uniform a.e. bound `|g_k y| ≤ Cg`, and `T_k → T`
in `L²(E)`, then `∫_B g_k * T_k → ∫_B g * T`. -/
theorem tendsto_integral_ball_mul_lp {r : ℝ}
    {g : ℕ → E → ℝ} {g₀ : E → ℝ} {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg_meas : ∀ k, AEStronglyMeasurable (g k) (volume.restrict (Metric.ball (0 : E) r)))
    (hg_bd : ∀ k, ∀ᵐ y ∂volume.restrict (Metric.ball (0 : E) r), |g k y| ≤ Cg)
    (hg_lim : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : E) r),
      Tendsto (fun k ↦ g k y) atTop (𝓝 (g₀ y)))
    {T : ℕ → Lp ℝ 2 (volume : Measure E)} {T₀ : Lp ℝ 2 (volume : Measure E)}
    (hT : Tendsto T atTop (𝓝 T₀)) :
    Tendsto (fun k ↦ ∫ y in Metric.ball (0 : E) r, g k y * T k y) atTop
      (𝓝 (∫ y in Metric.ball (0 : E) r, g₀ y * T₀ y)) := by
  let B := Metric.ball (0 : E) r
  let μ := volume.restrict B
  have hB_fin : volume B < ⊤ := measure_ball_lt_top
  have hμ_fin : μ univ < ⊤ := by simpa [μ] using hB_fin
  have hT₀_mem : MemLp (T₀ : E → ℝ) 2 μ := (Lp.memLp T₀).mono_measure Measure.restrict_le_self
  have hT₀_int : Integrable (fun y ↦ |T₀ y|) μ := by
    have h := integrable_mul_of_memLp_two_of_ae_le hμ_fin zero_le_one
      (aestronglyMeasurable_const (b := (1 : ℝ)))
      (Eventually.of_forall fun _ ↦ by simp only [abs_one, le_refl]) hT₀_mem.norm
    refine h.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [one_mul, Real.norm_eq_abs]
  have hterm2 : Tendsto (fun k ↦ ∫ y in B, g k y * T₀ y) atTop
      (𝓝 (∫ y in B, g₀ y * T₀ y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ Cg * |T₀ y|)
      (fun k ↦ (hg_meas k).mul (Lp.aestronglyMeasurable T₀).restrict)
      (hT₀_int.const_mul Cg)
      (fun k ↦ by
        filter_upwards [hg_bd k] with y hy
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right hy (abs_nonneg _))
      (hg_lim.mono fun y hy ↦ hy.mul_const _)
  have hterm1 : Tendsto (fun k ↦ ∫ y in B, g k y * (T k y - T₀ y)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k ↦ Cg * √(volume.real B) * ‖T k - T₀‖) (fun k ↦ ?_) ?_
    · have hdiff_mem : MemLp (fun y ↦ T k y - T₀ y) 2 μ :=
        ((Lp.memLp (T k - T₀)).mono_measure Measure.restrict_le_self).ae_eq
          ((Lp.coeFn_sub (T k) T₀).filter_mono (ae_mono Measure.restrict_le_self))
      have h1_int : Integrable (fun y ↦ |T k y - T₀ y|) μ := by
        have h := integrable_mul_of_memLp_two_of_ae_le hμ_fin zero_le_one
          (aestronglyMeasurable_const (b := (1 : ℝ)))
          (Eventually.of_forall fun _ ↦ by simp only [abs_one, le_refl]) hdiff_mem.norm
        refine h.congr (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [one_mul, Real.norm_eq_abs]
      have hcs : ∫ y in B, |T k y - T₀ y| ≤ √(volume.real B) * ‖T k - T₀‖ := by
        have hind_mem : MemLp (B.indicator (fun _ : E ↦ (1 : ℝ))) 2 (volume : Measure E) :=
          memLp_indicator_const 2 (measurableSet_ball (x := (0 : E)) (ε := r)).nullMeasurableSet
            (1 : ℝ) (Or.inr hB_fin.ne)
        let f1 : Lp ℝ 2 (volume : Measure E) := hind_mem.toLp (B.indicator fun _ ↦ (1 : ℝ))
        let f2 : Lp ℝ 2 (volume : Measure E) :=
          (Lp.memLp (T k - T₀)).norm.toLp (fun y ↦ ‖(T k - T₀ : Lp ℝ 2 volume) y‖)
        have hinner : ∫ y in B, |T k y - T₀ y| = ⟪f1, f2⟫_ℝ := by
          rw [L2.inner_def, ← integral_indicator measurableSet_ball]
          refine integral_congr_ae ?_
          filter_upwards [hind_mem.coeFn_toLp, (Lp.memLp (T k - T₀)).norm.coeFn_toLp,
            Lp.coeFn_sub (T k) T₀] with y h1 h2 h3
          rw [h1, h2, RCLike.inner_apply, conj_trivial]
          by_cases hy : y ∈ B
          · rw [indicator_of_mem hy, indicator_of_mem hy, mul_one, h3, Pi.sub_apply,
              Real.norm_eq_abs]
          · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
        have hf1 : ‖f1‖ = √(volume.real B) := by
          have hsq : ‖f1‖ ^ 2 = volume.real B := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            have heq : ∫ y, ⟪f1 y, f1 y⟫_ℝ = ∫ y, B.indicator (fun _ : E ↦ (1 : ℝ)) y := by
              refine integral_congr_ae ?_
              filter_upwards [hind_mem.coeFn_toLp] with y hy
              rw [hy, RCLike.inner_apply, conj_trivial]
              by_cases hmem : y ∈ B <;> simp [hmem]
            rw [heq, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
          rw [← Real.sqrt_sq (norm_nonneg f1), hsq]
        have hf2 : ‖f2‖ = ‖T k - T₀‖ := by
          rw [Lp.norm_toLp, Lp.norm_def,
            eLpNorm_norm (f := ((T k - T₀ : Lp ℝ 2 volume) : E → ℝ))]
          exact Lp.aestronglyMeasurable _
        rw [hinner]
        calc ⟪f1, f2⟫_ℝ ≤ ‖f1‖ * ‖f2‖ := real_inner_le_norm f1 f2
          _ = √(volume.real B) * ‖T k - T₀‖ := by rw [hf1, hf2]
      calc ‖∫ y in B, g k y * (T k y - T₀ y)‖
          ≤ ∫ y in B, ‖g k y * (T k y - T₀ y)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in B, Cg * |T k y - T₀ y| := by
            refine integral_mono_ae ?_ (h1_int.const_mul Cg) ?_
            · exact (integrable_mul_of_memLp_two_of_ae_le hμ_fin hCg (hg_meas k) (hg_bd k)
                hdiff_mem).norm
            · filter_upwards [hg_bd k] with y hy
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
        _ = Cg * ∫ y in B, |T k y - T₀ y| := integral_const_mul _ _
        _ ≤ Cg * (√(volume.real B) * ‖T k - T₀‖) := mul_le_mul_of_nonneg_left hcs hCg
        _ = Cg * √(volume.real B) * ‖T k - T₀‖ := by ring
    · have h0 := tendsto_iff_norm_sub_tendsto_zero.1 hT
      simpa using h0.const_mul (Cg * √(volume.real B))
  have hsum := hterm1.add hterm2
  rw [zero_add] at hsum
  refine hsum.congr fun k ↦ ?_
  have hTk_mem : MemLp (T k : E → ℝ) 2 μ := (Lp.memLp (T k)).mono_measure Measure.restrict_le_self
  have h1 : Integrable (fun y ↦ g k y * (T k y - T₀ y)) μ :=
    integrable_mul_of_memLp_two_of_ae_le hμ_fin hCg (hg_meas k) (hg_bd k) (hTk_mem.sub hT₀_mem)
  have h2 : Integrable (fun y ↦ g k y * T₀ y) μ :=
    integrable_mul_of_memLp_two_of_ae_le hμ_fin hCg (hg_meas k) (hg_bd k) hT₀_mem
  rw [← integral_add h1 h2]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)

/-- If `g_k → g` a.e. on a bounded ball `B` with uniform a.e. bound `‖g_k y‖ ≤ Cg`, and `T_k → T`
in `L²(E)`, then `∫_B g_k * T_k² → ∫_B g * T²`. -/
theorem tendsto_integral_ball_mul_lp_sq {r : ℝ}
    {g : ℕ → E → ℝ} {g₀ : E → ℝ} {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg_meas : ∀ k, AEStronglyMeasurable (g k) (volume.restrict (Metric.ball (0 : E) r)))
    (hg_bd : ∀ k, ∀ᵐ y ∂volume.restrict (Metric.ball (0 : E) r), |g k y| ≤ Cg)
    (hg_lim : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : E) r),
      Tendsto (fun k ↦ g k y) atTop (𝓝 (g₀ y)))
    {T : ℕ → Lp ℝ 2 (volume : Measure E)} {T₀ : Lp ℝ 2 (volume : Measure E)}
    (hT : Tendsto T atTop (𝓝 T₀)) :
    Tendsto (fun k ↦ ∫ y in Metric.ball (0 : E) r, g k y * (T k y) ^ 2) atTop
      (𝓝 (∫ y in Metric.ball (0 : E) r, g₀ y * (T₀ y) ^ 2)) := by
  let B := Metric.ball (0 : E) r
  let μ := volume.restrict B
  have hT₀_sq : Integrable (fun y ↦ (T₀ y) ^ 2) μ :=
    ((Lp.memLp T₀).integrable_sq).mono_measure Measure.restrict_le_self
  have hterm2 : Tendsto (fun k ↦ ∫ y in B, g k y * (T₀ y) ^ 2) atTop
      (𝓝 (∫ y in B, g₀ y * (T₀ y) ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ Cg * (T₀ y) ^ 2)
      (fun k ↦ (hg_meas k).mul (((Lp.aestronglyMeasurable T₀).pow 2).restrict))
      (hT₀_sq.const_mul Cg)
      (fun k ↦ by
        filter_upwards [hg_bd k] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (T₀ y))]
        exact mul_le_mul_of_nonneg_right hy (sq_nonneg _))
      (hg_lim.mono fun y hy ↦ hy.mul_const _)
  have hterm1 : Tendsto (fun k ↦ ∫ y in B, g k y * ((T k y) ^ 2 - (T₀ y) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k ↦ Cg * ‖T k - T₀‖ * ‖T k + T₀‖) (fun k ↦ ?_) ?_
    · have hdiff_int : Integrable (fun y ↦ |T k y - T₀ y| * |T k y + T₀ y|) volume :=
        (Lp.memLp (T k - T₀)).norm.integrable_mul (Lp.memLp (T k + T₀)).norm |>.congr (by
          filter_upwards [Lp.coeFn_sub (T k) T₀, Lp.coeFn_add (T k) T₀] with y h1 h2
          dsimp only [Pi.mul_apply]
          rw [h1, h2, Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs])
      have hcs : ∫ y in B, |T k y - T₀ y| * |T k y + T₀ y| ≤ ‖T k - T₀‖ * ‖T k + T₀‖ := by
        let f1 : Lp ℝ 2 (volume : Measure E) := (Lp.memLp (T k - T₀)).norm.toLp
          (fun y ↦ ‖(T k - T₀ : Lp ℝ 2 volume) y‖)
        let f2 : Lp ℝ 2 (volume : Measure E) := (Lp.memLp (T k + T₀)).norm.toLp
          (fun y ↦ ‖(T k + T₀ : Lp ℝ 2 volume) y‖)
        have hinner : ∫ y, |T k y - T₀ y| * |T k y + T₀ y| = ⟪f1, f2⟫_ℝ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(Lp.memLp (T k - T₀)).norm.coeFn_toLp,
            (Lp.memLp (T k + T₀)).norm.coeFn_toLp,
            Lp.coeFn_sub (T k) T₀, Lp.coeFn_add (T k) T₀] with y h1 h2 h3 h4
          rw [h1, h2, h3, h4, Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs,
            RCLike.inner_apply, conj_trivial, mul_comm]
        have hf1 : ‖f1‖ = ‖T k - T₀‖ := by
          rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (f := ((T k - T₀ : Lp ℝ 2 volume) : E → ℝ))]
          exact Lp.aestronglyMeasurable _
        have hf2 : ‖f2‖ = ‖T k + T₀‖ := by
          rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (f := ((T k + T₀ : Lp ℝ 2 volume) : E → ℝ))]
          exact Lp.aestronglyMeasurable _
        calc ∫ y in B, |T k y - T₀ y| * |T k y + T₀ y|
            ≤ ∫ y, |T k y - T₀ y| * |T k y + T₀ y| :=
              setIntegral_le_integral hdiff_int
                (Eventually.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = ⟪f1, f2⟫_ℝ := hinner
          _ ≤ ‖f1‖ * ‖f2‖ := real_inner_le_norm f1 f2
          _ = ‖T k - T₀‖ * ‖T k + T₀‖ := by rw [hf1, hf2]
      have hsq_diff_int : Integrable (fun y ↦ g k y * ((T k y) ^ 2 - (T₀ y) ^ 2)) μ := by
        refine (hdiff_int.integrableOn.const_mul Cg).mono'
          ((hg_meas k).mul ((((Lp.aestronglyMeasurable (T k)).pow 2).sub
            ((Lp.aestronglyMeasurable T₀).pow 2)).restrict)) ?_
        filter_upwards [hg_bd k] with y hy
        rw [Real.norm_eq_abs, abs_mul,
          show (T k y) ^ 2 - (T₀ y) ^ 2 = (T k y - T₀ y) * (T k y + T₀ y) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right hy (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      calc ‖∫ y in B, g k y * ((T k y) ^ 2 - (T₀ y) ^ 2)‖
          ≤ ∫ y in B, ‖g k y * ((T k y) ^ 2 - (T₀ y) ^ 2)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in B, Cg * (|T k y - T₀ y| * |T k y + T₀ y|) := by
            refine integral_mono_ae hsq_diff_int.norm (hdiff_int.integrableOn.const_mul Cg) ?_
            filter_upwards [hg_bd k] with y hy
            rw [Real.norm_eq_abs, abs_mul,
              show (T k y) ^ 2 - (T₀ y) ^ 2 = (T k y - T₀ y) * (T k y + T₀ y) by ring, abs_mul]
            exact mul_le_mul_of_nonneg_right hy (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = Cg * ∫ y in B, |T k y - T₀ y| * |T k y + T₀ y| := integral_const_mul _ _
        _ ≤ Cg * (‖T k - T₀‖ * ‖T k + T₀‖) := mul_le_mul_of_nonneg_left hcs hCg
        _ = Cg * ‖T k - T₀‖ * ‖T k + T₀‖ := by ring
    · have h1 : Tendsto (fun k ↦ ‖T k - T₀‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 hT
      have h2 : Tendsto (fun k ↦ ‖T k + T₀‖) atTop (𝓝 ‖T₀ + T₀‖) := (hT.add tendsto_const_nhds).norm
      simpa using ((h1.const_mul Cg).mul h2)
  have hsum := hterm1.add hterm2
  rw [zero_add] at hsum
  refine hsum.congr fun k ↦ ?_
  have h1 : Integrable (fun y ↦ g k y * ((T k y) ^ 2 - (T₀ y) ^ 2)) μ := by
    have hTk_sq : Integrable (fun y ↦ (T k y) ^ 2) μ :=
      ((Lp.memLp (T k)).integrable_sq).mono_measure Measure.restrict_le_self
    refine ((hTk_sq.add hT₀_sq).const_mul Cg).mono'
      ((hg_meas k).mul ((((Lp.aestronglyMeasurable (T k)).pow 2).sub
        ((Lp.aestronglyMeasurable T₀).pow 2)).restrict)) ?_
    filter_upwards [hg_bd k] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    have habs : |(T k y) ^ 2 - (T₀ y) ^ 2| ≤ (T k y) ^ 2 + (T₀ y) ^ 2 := by
      have := abs_sub ((T k y) ^ 2) ((T₀ y) ^ 2)
      rwa [abs_of_nonneg (sq_nonneg (T k y)), abs_of_nonneg (sq_nonneg (T₀ y))] at this
    exact mul_le_mul hy habs (abs_nonneg _) hCg
  have h2 : Integrable (fun y ↦ g k y * (T₀ y) ^ 2) μ := by
    refine (hT₀_sq.const_mul Cg).mono'
      ((hg_meas k).mul (((Lp.aestronglyMeasurable T₀).pow 2).restrict)) ?_
    filter_upwards [hg_bd k] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (T₀ y))]
    exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)
  rw [← integral_add h1 h2]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)

end WeightedL2Limits

end TauCeti
