/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.SavareConeBridge
public import PaperLib.Analysis.PolyhedralSteklovRegularity.SavareEnergyShift

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Savar\'e's Boundary-Chart Cone Shift Bound

Lipschitz boundary chart inward-cone geometry, the boundary-strip trace estimate for localized
shift differences, and Savar\'e's `O(\|f\|^2 \|h\|)` inward-cone gradient-shift estimate for
`varSteklovSourceSol`.

## Main declarations
* `TauCeti.savare_boundary_chart_cone_shift_bound`: `O(\|f\|^2 \|h\|)` inward-cone gradient-shift
  bound for `varSteklovSourceSol` in a Lipschitz boundary chart.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

open PaperLib (frontierSurfaceMeasure)

namespace TauCeti

section BoundaryShift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Lipschitz boundary chart inward-cone geometry and boundary-strip trace estimate -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma inwardCone_margin_le
    (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (L : ℝ≥0)
    {h : WithLp 2 (ℝ × E)} (hh : h ∈ inwardCone e L) :
    let h₀ := e.linearIsometryEquiv h
    ‖h₀.snd‖ ≤ h₀.fst - (L : ℝ) * ‖h₀.snd‖ ∧
      ‖h‖ ≤ ((L : ℝ) + 2) * (h₀.fst - (L : ℝ) * ‖h₀.snd‖) := by
  intro h₀
  have hcone : ((L : ℝ) + 1) * ‖h₀.snd‖ ≤ h₀.fst := mem_inwardCone.1 hh
  have hc1 : ‖h₀.snd‖ ≤ h₀.fst - (L : ℝ) * ‖h₀.snd‖ := by linarith
  have hnorm_h : ‖h‖ ≤ h₀.fst + ‖h₀.snd‖ := by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 h₀
    have h1 : ‖h‖ = ‖h₀‖ := (e.linearIsometryEquiv.norm_map h).symm
    have hfst_nn : 0 ≤ h₀.fst := by nlinarith [norm_nonneg h₀.snd, L.coe_nonneg]
    rw [h1]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hsq, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg h₀.snd]
  exact ⟨hc1, by nlinarith [L.coe_nonneg]⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma chart_map_add_smul
    (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (x h : WithLp 2 (ℝ × E)) (t : ℝ) :
    e (x + t • h) = e x + t • e.linearIsometryEquiv h := by
  have h1 := e.map_vadd x (t • h)
  simp only [vadd_eq_add, map_smul] at h1
  rw [add_comm x (t • h), h1, add_comm]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_fst_snd_le_norm (q : WithLp 2 (ℝ × E)) :
    |q.fst| ≤ ‖q‖ ∧ ‖q.snd‖ ≤ ‖q‖ := by
  have hsq := WithLp.prod_norm_sq_eq_of_L2 q
  constructor
  · refine le_of_sq_le_sq ?_ (norm_nonneg q)
    rw [sq_abs]
    have h1 : q.fst ^ 2 = ‖q.fst‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ‖q.snd‖]
  · refine le_of_sq_le_sq ?_ (norm_nonneg q)
    nlinarith [sq_nonneg ‖q.fst‖]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma chart_inward_cone_mapsTo_segment
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b a₁ b₁ δ : ℝ}
    (hchart : Ω.IsLipschitzChartWith L e φ a b)
    (ha_m : a₁ + δ ≤ a) (hb_m : b₁ + δ ≤ b)
    {h : WithLp 2 (ℝ × E)} (hh_cone : h ∈ inwardCone e L) (hh_ball : ‖h‖ < δ) :
    ∀ x ∈ Ω ∩ e ⁻¹' normalCylinder a₁ b₁, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω := by
  intro x ⟨hxΩ, hxC⟩ t ⟨ht0, ht1⟩
  let h₀ := e.linearIsometryEquiv h
  have hh₀_norm : ‖h₀‖ = ‖h‖ := e.linearIsometryEquiv.norm_map h
  have hcoords := norm_fst_snd_le_norm h₀
  rw [hh₀_norm] at hcoords
  have hxC_mem := mem_normalCylinder.1 hxC
  have hxtC : e (x + t • h) ∈ normalCylinder a b := by
    rw [chart_map_add_smul, mem_normalCylinder]
    simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul]
    have htfst : |t * h₀.fst| < δ := by
      rw [abs_mul, abs_of_nonneg ht0]
      nlinarith [hcoords.1, abs_nonneg h₀.fst]
    have htsnd : ‖t • h₀.snd‖ < δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      nlinarith [hcoords.2, norm_nonneg h₀.snd]
    have hnorm_add : ‖(e x).snd + t • h₀.snd‖ < b :=
      (norm_add_le _ _).trans_lt (by linarith [hxC_mem.2.2])
    exact ⟨by linarith [neg_abs_le (t * h₀.fst), hxC_mem.1],
      by linarith [le_abs_self (t * h₀.fst), hxC_mem.2.1], hnorm_add⟩
  have hxC_ab : e x ∈ normalCylinder a b :=
    normalCylinder_mono (by linarith [norm_nonneg h]) (by linarith [norm_nonneg h]) hxC
  have hx_above : φ (e x).snd < (e x).fst := (hchart.toIsLipschitzChart.mem_iff hxC_ab).1 hxΩ
  have hlip : φ ((e x).snd + t • h₀.snd) - φ (e x).snd ≤ (L : ℝ) * (t * ‖h₀.snd‖) := by
    have hd := hchart.lipschitzWith.dist_le_mul ((e x).snd + t • h₀.snd) (e x).snd
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht0] at hd
    exact (le_abs_self _).trans hd
  have hcone : ((L : ℝ) + 1) * ‖h₀.snd‖ ≤ h₀.fst := mem_inwardCone.1 hh_cone
  rw [hchart.toIsLipschitzChart.mem_iff hxtC, chart_map_add_smul]
  simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul]
  nlinarith [norm_nonneg h₀.snd]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma chart_boundary_strip_mem
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b a₁ b₁ δ : ℝ}
    (hchart : Ω.IsLipschitzChartWith L e φ a b)
    (ha_m : a₁ + δ ≤ a) (hb_m : b₁ + δ ≤ b)
    {h : WithLp 2 (ℝ × E)} (hh_cone : h ∈ inwardCone e L) (hh_pos : 0 < ‖h‖) (hh_ball : ‖h‖ < δ)
    {y : E} (hy : normalGraphEmbedding φ y ∈ normalCylinder a₁ b₁)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    let z := e.symm (normalGraphEmbedding φ y) + s • h
    z ∈ Ω ∧ z - h ∉ Ω := by
  intro z
  let h₀ := e.linearIsometryEquiv h
  have hh₀_norm : ‖h₀‖ = ‖h‖ := e.linearIsometryEquiv.norm_map h
  have hcoords := norm_fst_snd_le_norm h₀
  rw [hh₀_norm] at hcoords
  have hmargin := inwardCone_margin_le e L hh_cone
  have hc_pos : 0 < h₀.fst - (L : ℝ) * ‖h₀.snd‖ := by
    by_contra hc_le
    push Not at hc_le
    have hzero : ‖h‖ ≤ 0 := hmargin.2.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc_le)
    linarith
  have hy_mem := mem_normalCylinder.1 hy
  simp only [normalGraphEmbedding_fst, normalGraphEmbedding_snd] at hy_mem
  have hzC : e z ∈ normalCylinder a b := by
    dsimp only [z]
    rw [chart_map_add_smul, e.apply_symm_apply, mem_normalCylinder]
    simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul,
      normalGraphEmbedding_fst, normalGraphEmbedding_snd]
    have hsfst : |s * h₀.fst| < δ := by
      rw [abs_mul, abs_of_pos hs0]
      nlinarith [hcoords.1, abs_nonneg h₀.fst]
    have hssnd : ‖s • h₀.snd‖ < δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
      nlinarith [hcoords.2, norm_nonneg h₀.snd]
    exact ⟨by linarith [neg_abs_le (s * h₀.fst), hy_mem.1],
      by linarith [le_abs_self (s * h₀.fst), hy_mem.2.1],
      (norm_add_le _ _).trans_lt (by linarith [hy_mem.2.2])⟩
  have hzmh_eq : z - h = e.symm (normalGraphEmbedding φ y) + (s - 1) • h := by
    dsimp only [z]
    rw [sub_smul, one_smul]
    abel
  have hzmhC : e (z - h) ∈ normalCylinder a b := by
    rw [hzmh_eq, chart_map_add_smul, e.apply_symm_apply, mem_normalCylinder]
    simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul,
      normalGraphEmbedding_fst, normalGraphEmbedding_snd]
    have hs1_pos : 0 < 1 - s := sub_pos.2 hs1
    have hsfst : |(s - 1) * h₀.fst| < δ := by
      rw [abs_mul, show |s - 1| = 1 - s by rw [abs_sub_comm, abs_of_pos hs1_pos]]
      nlinarith [hcoords.1, abs_nonneg h₀.fst]
    have hssnd : ‖(s - 1) • h₀.snd‖ < δ := by
      rw [norm_smul, Real.norm_eq_abs,
        show |s - 1| = 1 - s by rw [abs_sub_comm, abs_of_pos hs1_pos]]
      nlinarith [hcoords.2, norm_nonneg h₀.snd]
    exact ⟨by linarith [neg_abs_le ((s - 1) * h₀.fst), hy_mem.1],
      by linarith [le_abs_self ((s - 1) * h₀.fst), hy_mem.2.1],
      (norm_add_le _ _).trans_lt (by linarith [hy_mem.2.2])⟩
  constructor
  · rw [hchart.toIsLipschitzChart.mem_iff hzC]
    dsimp only [z]
    rw [chart_map_add_smul, e.apply_symm_apply]
    simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul,
      normalGraphEmbedding_fst, normalGraphEmbedding_snd]
    have hlip : φ (y + s • h₀.snd) - φ y ≤ (L : ℝ) * (s * ‖h₀.snd‖) := by
      have hd := hchart.lipschitzWith.dist_le_mul (y + s • h₀.snd) y
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs0] at hd
      exact (le_abs_self _).trans hd
    nlinarith
  · rw [hchart.toIsLipschitzChart.mem_iff hzmhC, hzmh_eq, chart_map_add_smul, e.apply_symm_apply]
    simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul,
      normalGraphEmbedding_fst, normalGraphEmbedding_snd, not_lt]
    have hs1_pos : 0 < 1 - s := sub_pos.2 hs1
    have hlip : φ y - φ (y + (s - 1) • h₀.snd) ≤ (L : ℝ) * ((1 - s) * ‖h₀.snd‖) := by
      have hd := hchart.lipschitzWith.dist_le_mul y (y + (s - 1) • h₀.snd)
      rw [Real.dist_eq, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        show |s - 1| = 1 - s by rw [abs_sub_comm, abs_of_pos hs1_pos]] at hd
      exact (le_abs_self _).trans hd
    nlinarith

/-- Continuity of the weighted gradient quadratic functional
`u ↦ ∫ z in S, η z * ‖W1p.gradient u z‖ ^ 2` on `W^{1,2}(\Omega)`. -/
private lemma continuous_setIntegral_mul_norm_gradient_sq
    {Ω : Opens (WithLp 2 (ℝ × E))} {S : Set (WithLp 2 (ℝ × E))} (hS : MeasurableSet S)
    (hSΩ : S ⊆ (Ω : Set (WithLp 2 (ℝ × E))))
    {η : WithLp 2 (ℝ × E) → ℝ} (hη : Continuous η) {M : ℝ} (hηM : ∀ x, |η x| ≤ M) :
    Continuous fun u : W1p volume Ω 2 ↦ ∫ z in S, η z * ‖W1p.gradient u z‖ ^ 2 := by
  let X := WithLp 2 (ℝ × E)
  let w : X → ℝ := S.indicator η
  have hw : MemLp w ⊤ (volume.restrict (Ω : Set X)) := by
    refine memLp_top_of_bound (hη.aestronglyMeasurable.indicator hS) M
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [w]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, Real.norm_eq_abs]; exact hηM x
    · rw [indicator_of_notMem hx, norm_zero]
      exact (abs_nonneg (η x)).trans (hηM x)
  let B := (((ContinuousLinearMap.id ℝ ℝ).smulRight (innerSL ℝ (E := X))).comp_memLp' hw).toLp _
  let Q : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
    (lpBilinearMap (volume.restrict (Ω : Set X)) B).bilinearComp
      (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
      (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
  have hQ_cont : Continuous fun u : W1p volume Ω 2 ↦ Q u u :=
    Q.isBoundedBilinearMap.continuous.comp (continuous_id.prodMk continuous_id)
  refine hQ_cont.congr fun u ↦ ?_
  rw [ContinuousLinearMap.bilinearComp_apply, W1p.gradientL_apply, lpBilinearMap_apply]
  have hcongr : (fun z ↦ B z (W1p.gradient u z) (W1p.gradient u z))
      =ᵐ[volume.restrict (Ω : Set X)]
      S.indicator (fun z ↦ η z * ‖W1p.gradient u z‖ ^ 2) := by
    filter_upwards [MemLp.coeFn_toLp
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (innerSL ℝ (E := X))).comp_memLp' hw)] with z hz
    rw [hz]
    simp only [Function.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_self_eq_norm_sq, w]
    by_cases hzS : z ∈ S <;> simp [hzS]
  rw [integral_congr_ae hcongr, integral_indicator hS, Measure.restrict_restrict_of_subset hSΩ]

/-- **Boundary-strip trace estimate** for `localizedShiftDiffL` in a Lipschitz boundary chart:
for every `u ∈ H^1(\Omega)` and nonzero inward-cone shift `h ∈ inwardCone e L ∩ ball 0 δ`,
`‖γ_Ω(δ_h u)‖_{L^2(∂Ω)}^2 ≤ A₀ ‖h‖ (∫_{Σ_h} η ‖∇u‖^2 + M ‖h‖ ‖∇u‖^2)`,
where `A₀ = (L + 1)^{dim E} (L + 2)`. -/
private theorem norm_frontierTrace_localizedShiftDiffL_sq_le
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b a₁ b₁ δ : ℝ}
    (hchart : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha_m : a₁ + δ ≤ a) (hb_m : b₁ + δ ≤ b)
    {η : WithLp 2 (ℝ × E) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη01 : ∀ x, η x ∈ Icc (0 : ℝ) 1) {M : ℝ} (hM : 0 ≤ M)
    (hηM : ∀ x, |η x| ≤ M) (hgηM : ∀ x, ‖∇ η x‖ ≤ M)
    (hsupp : tsupport η ⊆ e ⁻¹' normalCylinder a₁ b₁)
    {h : WithLp 2 (ℝ × E)} (hh_cone : h ∈ inwardCone e L) (hh_pos : 0 < ‖h‖) (hh_ball : ‖h‖ < δ) :
    let U : Opens (WithLp 2 (ℝ × E)) :=
      ⟨(Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a₁ b₁,
        Ω.isOpen.inter ((isOpen_normalCylinder a₁ b₁).preimage e.continuous)⟩
    let hU : U ≤ Ω := fun _ hx ↦ hx.1
    let hUO : MapsTo (· + h) (U : Set (WithLp 2 (ℝ × E))) (Ω : Set (WithLp 2 (ℝ × E))) :=
      fun x hx ↦ by
        simpa using chart_inward_cone_mapsTo_segment hchart ha_m hb_m hh_cone hh_ball x hx 1
          ⟨zero_le_one, le_rfl⟩
    let hsuppU : (Ω : Set (WithLp 2 (ℝ × E))) ∩ tsupport η ⊆ U :=
      fun _ hx ↦ ⟨hx.1, hsupp hx.2⟩
    let strip : Set (WithLp 2 (ℝ × E)) := (Ω : Set (WithLp 2 (ℝ × E))) \
      ((· + h) '' (Ω : Set (WithLp 2 (ℝ × E))))
    let A₀ : ℝ := ((L : ℝ) + 1) ^ (Module.finrank ℝ E) * ((L : ℝ) + 2)
    ∀ u : W1p volume Ω 2,
      ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
        (localizedShiftDiffL hU hUO η hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgηM x) hsuppU u)‖ ^ 2 ≤
        A₀ * ‖h‖ * ((∫ z in strip, η z * ‖W1p.gradient u z‖ ^ 2) +
          M * ‖h‖ * ‖W1p.gradient u‖ ^ 2) := by
  let X := WithLp 2 (ℝ × E)
  intro U hU hUO hsuppU strip A₀
  have hstrip_meas : MeasurableSet strip :=
    Ω.isOpen.measurableSet.diff
      ((measurableEmbedding_addRight h).measurableSet_image.2 Ω.isOpen.measurableSet)
  let δOp : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 :=
    localizedShiftDiffL hU hUO η hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgηM x) hsuppU
  let LHS : W1p volume Ω 2 → ℝ := fun u ↦
    ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (δOp u)‖ ^ 2
  let RHS : W1p volume Ω 2 → ℝ := fun u ↦
    A₀ * ‖h‖ * ((∫ z in strip, η z * ‖W1p.gradient u z‖ ^ 2) + M * ‖h‖ * ‖W1p.gradient u‖ ^ 2)
  have hLHS_cont : Continuous LHS :=
    (((W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb).comp δOp).continuous.norm).pow 2
  have hRHS_cont : Continuous RHS := by
    have h1 := continuous_setIntegral_mul_norm_gradient_sq
      hstrip_meas sdiff_subset hη.continuous hηM
    have h2 : Continuous fun u : W1p volume Ω 2 ↦ M * ‖h‖ * ‖W1p.gradient u‖ ^ 2 := by
      have h2' : Continuous fun u : W1p volume Ω 2 ↦
          M * ‖h‖ * ‖W1p.gradientL (mu := volume) (Omega := Ω) (p := 2) u‖ ^ 2 :=
        continuous_const.mul
          ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous.norm.pow 2)
      exact h2'.congr fun u ↦ by rw [W1p.gradientL_apply]
    exact continuous_const.mul (h1.add h2)
  have hclosed : IsClosed {u : W1p volume Ω 2 | LHS u ≤ RHS u} :=
    isClosed_le hLHS_cont hRHS_cont
  -- Extend from restrictions of whole-space test functions by density.
  have hdense := W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := 2) ENNReal.ofNat_ne_top hΩ hb
  intro u
  have hu_mem : u ∈ closure (range fun φ₀ : 𝓓((⊤ : Opens X), ℝ) ↦
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ₀)) := by
    rw [hdense.closure_range]
    exact mem_univ u
  refine closure_minimal ?_ hclosed hu_mem
  rintro _ ⟨φ₀, rfl⟩
  let u₀ : W1p volume Ω 2 := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ₀)
  change LHS u₀ ≤ RHS u₀
  have hu₀_val : W1p.value u₀ =ᵐ[volume.restrict (Ω : Set X)] (φ₀ : X → ℝ) :=
    W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω ≤ ⊤) φ₀
  have hu₀_grad : W1p.gradient u₀ =ᵐ[volume.restrict (Ω : Set X)] fun x ↦ ∇ (φ₀ : X → ℝ) x := by
    refine (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _).trans ?_
    refine ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 (le_top : Ω ≤ ⊤)) ?_
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 2 φ₀
  have hδu₀_val : W1p.value (δOp u₀) =ᵐ[volume.restrict (Ω : Set X)]
      fun x ↦ η x * ((φ₀ : X → ℝ) (x + h) - (φ₀ : X → ℝ) x) := by
    filter_upwards [value_localizedShiftDiffL_ae hU hUO hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgηM x)
      hsuppU u₀, ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1
        (ae_comp_add_right_of_mapsTo hUO hu₀_val)),
      hu₀_val, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hx1 hx2 hxΩ
    rw [hx]
    by_cases hxU : x ∈ (U : Set X)
    · rw [indicator_of_mem hxU, hx1 hxU, hx2]
    · have hnot : x ∉ tsupport η := fun hts ↦ hxU (hsuppU ⟨hxΩ, hts⟩)
      rw [indicator_of_notMem hxU, image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  have htr_ae : (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (δOp u₀) : X → ℝ)
      =ᵐ[(μHE[Module.finrank ℝ E] : Measure X).restrict (frontier (Ω : Set X))]
      fun x ↦ η x * ((φ₀ : X → ℝ) (x + h) - (φ₀ : X → ℝ) x) :=
    W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb
      (hη.continuous.mul ((φ₀.continuous.comp (continuous_id.add continuous_const)).sub
        φ₀.continuous)).continuousOn hδu₀_val
  -- Geometry parameters in chart coordinates.
  let h₀ := e.linearIsometryEquiv h
  let c : ℝ := h₀.fst - (L : ℝ) * ‖h₀.snd‖
  have hmargin := inwardCone_margin_le e L hh_cone
  have hc_pos : 0 < c := by
    by_contra hc_le
    push Not at hc_le
    have hzero : ‖h‖ ≤ 0 := hmargin.2.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc_le)
    linarith
  have hc_inv_le : c⁻¹ ≤ ((L : ℝ) + 2) / ‖h‖ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hc_pos hh_pos, one_mul, mul_comm]
    exact hmargin.2.trans_eq (mul_comm _ _)
  have hchart₁ : (Ω : Set X).IsLipschitzChartWith L e φ a₁ b₁ :=
    hchart.mono_radii ha₁ hb₁ (by linarith) (by linarith)
  let G₁ : Set E := normalGraphEmbedding φ ⁻¹' normalCylinder a₁ b₁
  have hG₁_meas : MeasurableSet G₁ :=
    hchart₁.measurableSet_normalGraphEmbedding_preimage_normalCylinder
  let xb : E → X := fun y ↦ e.symm (normalGraphEmbedding φ y)
  have hxb_cont : Continuous xb :=
    e.symm.continuous.comp hchart.lipschitzWith.normalGraphEmbedding.continuous
  let H : X → ℝ≥0∞ := strip.indicator fun z ↦
    ENNReal.ofReal ((η z + M * ‖h‖) * ‖∇ (φ₀ : X → ℝ) z‖ ^ 2)
  have hnorm_grad_cont : Continuous fun z : X ↦ ‖∇ (φ₀ : X → ℝ) z‖ := by
    have h1 : Continuous fun z : X ↦ ‖fderiv ℝ (φ₀ : X → ℝ) z‖ :=
      ((φ₀.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).norm
    exact h1.congr fun z ↦ by rw [_root_.gradient, LinearIsometryEquiv.norm_map]
  have hH_meas : Measurable H :=
    (ENNReal.measurable_ofReal.comp (((hη.continuous.add continuous_const).mul
      (hnorm_grad_cont.pow 2)).measurable)).indicator hstrip_meas
  -- Step A: Push boundary integral into tangential parameter space `G₁`.
  have hstepA :
      ENNReal.ofReal (LHS u₀) ≤
        ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ (Module.finrank ℝ E) *
          ∫⁻ y in G₁,
            ENNReal.ofReal
              ((η (xb y) * ((φ₀ : X → ℝ) (xb y + h) - (φ₀ : X → ℝ) (xb y))) ^ 2) := by
    have hlhs_lint : ENNReal.ofReal (LHS u₀) =
        ∫⁻ x in frontier (Ω : Set X),
          ENNReal.ofReal ((η x * ((φ₀ : X → ℝ) (x + h) - (φ₀ : X → ℝ) x)) ^ 2)
          ∂(μHE[Module.finrank ℝ E] : Measure X) := by
      dsimp only [LHS]
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp_rw [real_inner_self_eq_norm_sq]
      rw [ofReal_integral_eq_lintegral_ofReal
          ((memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).1 (Lp.memLp _))
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr_ae (htr_ae.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, Real.norm_eq_abs, sq_abs]
    rw [hlhs_lint]
    let patch : Set X := frontier (Ω : Set X) ∩ e ⁻¹' normalCylinder a₁ b₁
    have hpatch_meas : MeasurableSet patch :=
      measurableSet_frontier_inter_preimage_normalCylinder (Ω : Set X) e a₁ b₁
    have hrestrict_patch :
        ∫⁻ x in frontier (Ω : Set X),
          ENNReal.ofReal ((η x * ((φ₀ : X → ℝ) (x + h) - (φ₀ : X → ℝ) x)) ^ 2)
          ∂(μHE[Module.finrank ℝ E] : Measure X) =
        ∫⁻ x in patch,
          ENNReal.ofReal ((η x * ((φ₀ : X → ℝ) (x + h) - (φ₀ : X → ℝ) x)) ^ 2)
          ∂(μHE[Module.finrank ℝ E] : Measure X) := by
      rw [← Measure.restrict_restrict_of_subset (inter_subset_left : patch ⊆ frontier (Ω : Set X)),
        ← lintegral_indicator hpatch_meas]
      refine setLIntegral_congr_fun isClosed_frontier.measurableSet fun x hxF ↦ ?_
      by_cases hxC : x ∈ e ⁻¹' normalCylinder a₁ b₁
      · have hxP : x ∈ patch := ⟨hxF, hxC⟩
        rw [indicator_of_mem hxP]
      · have hxnotP : x ∉ patch := fun hmem ↦ hxC hmem.2
        have hnot : x ∉ tsupport η := fun hts ↦ hxC (hsupp hts)
        rw [indicator_of_notMem hxnotP, image_eq_zero_of_notMem_tsupport hnot, zero_mul,
          zero_pow two_ne_zero, ENNReal.ofReal_zero]
    rw [hrestrict_patch]
    let F_bd : E → ℝ≥0∞ := G₁.indicator fun y ↦
      ENNReal.ofReal ((η (xb y) * ((φ₀ : X → ℝ) (xb y + h) - (φ₀ : X → ℝ) (xb y))) ^ 2)
    have hF_bd_meas : Measurable F_bd :=
      (ENNReal.measurable_ofReal.comp
        ((((hη.continuous.comp hxb_cont).mul
          ((φ₀.continuous.comp (hxb_cont.add continuous_const)).sub
            (φ₀.continuous.comp hxb_cont))).pow 2).measurable)).indicator hG₁_meas
    have hrew : ∫⁻ x in patch,
        ENNReal.ofReal ((η x * ((φ₀ : X → ℝ) (x + h) - (φ₀ : X → ℝ) x)) ^ 2)
        ∂(μHE[Module.finrank ℝ E] : Measure X) =
        ∫⁻ x in patch, F_bd (e x).snd ∂(μHE[Module.finrank ℝ E] : Measure X) := by
      refine setLIntegral_congr_fun hpatch_meas fun x ⟨hxF, hxC⟩ ↦ ?_
      have hfst := hchart₁.toIsLipschitzChart.fst_apply_eq_of_mem_frontier hxF hxC
      have hgraph : normalGraphEmbedding φ (e x).snd = e x :=
        (WithLp.ext_iff 2).2 <| Prod.ext
          ((normalGraphEmbedding_fst φ (e x).snd).trans hfst.symm)
          (normalGraphEmbedding_snd φ (e x).snd)
      have hyG : (e x).snd ∈ G₁ := by simpa [G₁, hgraph] using hxC
      have hxb_eq : xb (e x).snd = x := by
        dsimp only [xb]
        rw [hgraph, e.symm_apply_apply]
      rw [show F_bd (e x).snd = _ from indicator_of_mem hyG _, hxb_eq]
    rw [hrew, ← lintegral_map hF_bd_meas e.measurable_snd_apply]
    calc
      ∫⁻ y, F_bd y ∂(((μHE[Module.finrank ℝ E] : Measure X).restrict patch).map
          (fun x ↦ (e x).snd))
          ≤ ∫⁻ y, F_bd y ∂((((L + 1 : ℝ≥0) : ℝ≥0∞) ^ (Module.finrank ℝ E)) • volume) :=
            lintegral_mono' hchart₁.map_snd_euclideanHausdorffMeasure_frontier_inter_le le_rfl
      _ = ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ (Module.finrank ℝ E) * ∫⁻ y, F_bd y := by
            rw [lintegral_smul_measure, smul_eq_mul]
      _ = ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ (Module.finrank ℝ E) *
            ∫⁻ y in G₁, ENNReal.ofReal
              ((η (xb y) * ((φ₀ : X → ℝ) (xb y + h) - (φ₀ : X → ℝ) (xb y))) ^ 2) := by
            rw [lintegral_indicator hG₁_meas]
  -- Step B: 1D segment bound into `(y, s) ∈ G₁ × (0, 1)` and pushforward into `strip`.
  have hstepB :
      ∫⁻ y in G₁,
          ENNReal.ofReal ((η (xb y) * ((φ₀ : X → ℝ) (xb y + h) - (φ₀ : X → ℝ) (xb y))) ^ 2) ≤
        ENNReal.ofReal (‖h‖ ^ 2 * c⁻¹) * ∫⁻ z in strip,
          ENNReal.ofReal ((η z + M * ‖h‖) * ‖∇ (φ₀ : X → ℝ) z‖ ^ 2) := by
    have hpt_seg : ∀ y ∈ G₁,
        ENNReal.ofReal ((η (xb y) * ((φ₀ : X → ℝ) (xb y + h) - (φ₀ : X → ℝ) (xb y))) ^ 2) ≤
          ENNReal.ofReal (‖h‖ ^ 2) * ∫⁻ s in Ioo (0 : ℝ) 1, H (xb y + s • h) := by
      intro y hy
      have hseg1 := (φ₀.contDiff.of_le (by simp)).enorm_sub_rpow_le_lintegral_fderiv_apply
        (r := 2) (by norm_num) (xb y) h
      rw [← restrict_Ioo_eq_restrict_Icc] at hseg1
      have hmul_lhs :
          ENNReal.ofReal ((η (xb y) * ((φ₀ : X → ℝ) (xb y + h) - (φ₀ : X → ℝ) (xb y))) ^ 2) =
            ENNReal.ofReal ((η (xb y)) ^ 2) *
              ‖(φ₀ : X → ℝ) (xb y + h) - (φ₀ : X → ℝ) (xb y)‖ₑ ^ (2 : ℝ) := by
        rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
      rw [hmul_lhs]
      calc
        ENNReal.ofReal ((η (xb y)) ^ 2) *
            ‖(φ₀ : X → ℝ) (xb y + h) - (φ₀ : X → ℝ) (xb y)‖ₑ ^ (2 : ℝ)
            ≤ ENNReal.ofReal ((η (xb y)) ^ 2) *
                ∫⁻ s in Ioo (0 : ℝ) 1, ‖fderiv ℝ (φ₀ : X → ℝ) (xb y + s • h) h‖ₑ ^ (2 : ℝ) :=
              mul_le_mul_of_nonneg_left hseg1 zero_le
        _ = ∫⁻ s in Ioo (0 : ℝ) 1,
              ENNReal.ofReal ((η (xb y)) ^ 2) *
                ‖fderiv ℝ (φ₀ : X → ℝ) (xb y + s • h) h‖ₑ ^ (2 : ℝ) :=
              (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ ≤ ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (‖h‖ ^ 2) * H (xb y + s • h) := by
              refine setLIntegral_mono' measurableSet_Ioo fun s ⟨hs0, hs1⟩ ↦ ?_
              have hzstrip : xb y + s • h ∈ strip := by
                have hmem := chart_boundary_strip_mem hchart ha_m hb_m hh_cone hh_pos hh_ball hy
                  hs0 hs1
                refine ⟨hmem.1, ?_⟩
                rintro ⟨w, hwΩ, hweq⟩
                have hw' : xb y + s • h - h = w := by rw [← hweq, add_sub_cancel_right]
                exact hmem.2 (hw' ▸ hwΩ)
              rw [show H (xb y + s • h) =
                    ENNReal.ofReal ((η (xb y + s • h) + M * ‖h‖) *
                      ‖∇ (φ₀ : X → ℝ) (xb y + s • h)‖ ^ 2) from indicator_of_mem hzstrip _,
                Real.eNorm_eq_ofReal_abs,
                ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
                Real.rpow_two, sq_abs, ← ENNReal.ofReal_mul (sq_nonneg _),
                ← ENNReal.ofReal_mul (sq_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hη_le : (η (xb y)) ^ 2 ≤ η (xb y + s • h) + M * ‖h‖ := by
                have h1 : (η (xb y)) ^ 2 ≤ η (xb y) := by
                  nlinarith [(hη01 (xb y)).1, (hη01 (xb y)).2]
                have h2 : |η (xb y) - η (xb y + s • h)| ≤ M * ‖h‖ := by
                  have hmv := abs_sub_le_of_norm_gradient_le hη hgηM (xb y + s • h) (xb y)
                  rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
                    abs_of_pos hs0] at hmv
                  exact hmv.trans (mul_le_mul_of_nonneg_left
                    (by nlinarith [hs1, norm_nonneg h]) hM)
                linarith [le_abs_self (η (xb y) - η (xb y + s • h))]
              have hfderiv_le : (fderiv ℝ (φ₀ : X → ℝ) (xb y + s • h) h) ^ 2 ≤
                  ‖h‖ ^ 2 * ‖∇ (φ₀ : X → ℝ) (xb y + s • h)‖ ^ 2 := by
                have h1 : fderiv ℝ (φ₀ : X → ℝ) (xb y + s • h) h =
                    ⟪∇ (φ₀ : X → ℝ) (xb y + s • h), h⟫_ℝ := by
                  rw [inner_gradient_left]
                rw [h1]
                have hcs := abs_real_inner_le_norm (∇ (φ₀ : X → ℝ) (xb y + s • h)) h
                have hsq' : ⟪∇ (φ₀ : X → ℝ) (xb y + s • h), h⟫_ℝ ^ 2 ≤
                    (‖∇ (φ₀ : X → ℝ) (xb y + s • h)‖ * ‖h‖) ^ 2 :=
                  sq_le_sq.2 (by
                    rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg h))]
                    exact hcs)
                linarith [hsq', mul_pow ‖∇ (φ₀ : X → ℝ) (xb y + s • h)‖ ‖h‖ 2]
              have hprod : (η (xb y)) ^ 2 * (fderiv ℝ (φ₀ : X → ℝ) (xb y + s • h) h) ^ 2 ≤
                  (η (xb y + s • h) + M * ‖h‖) *
                    (‖h‖ ^ 2 * ‖∇ (φ₀ : X → ℝ) (xb y + s • h)‖ ^ 2) :=
                mul_le_mul hη_le hfderiv_le (sq_nonneg _)
                  (add_nonneg (hη01 _).1 (by positivity))
              linarith
        _ = ENNReal.ofReal (‖h‖ ^ 2) * ∫⁻ s in Ioo (0 : ℝ) 1, H (xb y + s • h) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    -- Apply Tonelli, tangential translation `w = y + s • h₀.snd`, 1D lower-Lipschitz bound,
    -- and volume preservation of `e.symm ∘ WithLp.toLp 2`.
    have hH_comp_meas : Measurable fun p : E × ℝ ↦ H (xb p.1 + p.2 • h) :=
      hH_meas.comp ((hxb_cont.comp continuous_fst).add (continuous_snd.smul continuous_const)
        |>.measurable)
    have hpush :
        (∫⁻ y : E, ∫⁻ s in Ioo (0 : ℝ) 1, H (xb y + s • h)) ≤
          ENNReal.ofReal c⁻¹ * ∫⁻ z : X, H z := by
      have hcoord : ∀ (y : E) (s : ℝ),
          xb y + s • h = e.symm (WithLp.toLp 2 (φ y + s * h₀.fst, y + s • h₀.snd)) := by
        intro y s
        apply e.injective
        rw [chart_map_add_smul, e.apply_symm_apply, e.apply_symm_apply]
        apply (WithLp.ext_iff 2).2
        ext <;> simp [h₀]
      have hswap1 : (∫⁻ y : E, ∫⁻ s in Ioo (0 : ℝ) 1, H (xb y + s • h)) =
          ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ y : E, H (xb y + s • h) :=
        lintegral_lintegral_swap hH_comp_meas.aemeasurable
      rw [hswap1]
      have htrans_s : ∀ s : ℝ,
          (∫⁻ y : E, H (xb y + s • h)) =
            ∫⁻ w : E, H (e.symm (WithLp.toLp 2 (φ (w - s • h₀.snd) + s * h₀.fst, w))) := by
        intro s
        simp_rw [hcoord]
        rw [← lintegral_sub_right_eq_self _ (s • h₀.snd)]
        refine lintegral_congr fun w ↦ ?_
        simp only [sub_add_cancel]
      simp_rw [htrans_s]
      have hmeas_ws : Measurable fun p : ℝ × E ↦
          H (e.symm (WithLp.toLp 2 (φ (p.2 - p.1 • h₀.snd) + p.1 * h₀.fst, p.2))) := by
        refine hH_meas.comp (e.symm.continuous.measurable.comp
          ((WithLp.prod_continuous_toLp 2 ℝ E).measurable.comp ?_))
        refine Measurable.prodMk ?_ measurable_snd
        exact (hchart.lipschitzWith.continuous.measurable.comp
          (measurable_snd.sub ((measurable_fst.smul_const h₀.snd)))).add
          (measurable_fst.mul_const h₀.fst)
      rw [lintegral_lintegral_swap hmeas_ws.aemeasurable]
      have h1d : ∀ w : E,
          (∫⁻ s in Ioo (0 : ℝ) 1,
              H (e.symm (WithLp.toLp 2 (φ (w - s • h₀.snd) + s * h₀.fst, w)))) ≤
            ENNReal.ofReal c⁻¹ * ∫⁻ t : ℝ, H (e.symm (WithLp.toLp 2 (t, w))) := by
        intro w
        let gw : ℝ → ℝ := fun s ↦ φ (w - s • h₀.snd) + s * h₀.fst
        have hgw_meas : Measurable gw :=
          (hchart.lipschitzWith.continuous.comp
            (continuous_const.sub (continuous_id.smul continuous_const))).add
            (continuous_id.mul continuous_const) |>.measurable
        have hgw_mono : ∀ s₁ ∈ Ioo (0 : ℝ) 1, ∀ s₂ ∈ Ioo (0 : ℝ) 1, s₁ ≤ s₂ →
            c * (s₂ - s₁) ≤ gw s₂ - gw s₁ := by
          intro s₁ _ s₂ _ hle
          have hlip : φ (w - s₁ • h₀.snd) - φ (w - s₂ • h₀.snd) ≤
              (L : ℝ) * ((s₂ - s₁) * ‖h₀.snd‖) := by
            have hd := hchart.lipschitzWith.dist_le_mul (w - s₁ • h₀.snd) (w - s₂ • h₀.snd)
            rw [Real.dist_eq, dist_eq_norm,
              show (w - s₁ • h₀.snd) - (w - s₂ • h₀.snd) = (s₂ - s₁) • h₀.snd by
                rw [sub_smul]; abel,
              norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hle)] at hd
            exact (le_abs_self _).trans hd
          dsimp only [gw, c]
          linarith
        have hHw_meas : Measurable fun t : ℝ ↦ H (e.symm (WithLp.toLp 2 (t, w))) :=
          hH_meas.comp (e.symm.continuous.measurable.comp
            ((WithLp.prod_continuous_toLp 2 ℝ E).measurable.comp
              (measurable_id.prodMk measurable_const)))
        exact lintegral_Ioo_comp_le_of_mul_sub_le hgw_meas hc_pos hgw_mono hHw_meas
      have hmeas_tw : Measurable fun p : ℝ × E ↦ H (e.symm (WithLp.toLp 2 p)) :=
        hH_meas.comp (e.symm.continuous.measurable.comp
          (WithLp.prod_continuous_toLp 2 ℝ E).measurable)
      calc
        ∫⁻ w : E, ∫⁻ s in Ioo (0 : ℝ) 1,
            H (e.symm (WithLp.toLp 2 (φ (w - s • h₀.snd) + s * h₀.fst, w)))
            ≤ ∫⁻ w : E, ENNReal.ofReal c⁻¹ * ∫⁻ t : ℝ, H (e.symm (WithLp.toLp 2 (t, w))) :=
              lintegral_mono h1d
        _ = ENNReal.ofReal c⁻¹ * ∫⁻ w : E, ∫⁻ t : ℝ, H (e.symm (WithLp.toLp 2 (t, w))) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal c⁻¹ * ∫⁻ t : ℝ, ∫⁻ w : E, H (e.symm (WithLp.toLp 2 (t, w))) := by
              congr 1
              exact (lintegral_lintegral_swap hmeas_tw.aemeasurable).symm
        _ = ENNReal.ofReal c⁻¹ * ∫⁻ p : ℝ × E, H (e.symm (WithLp.toLp 2 p)) := by
              congr 1
              rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_tw.aemeasurable]
        _ = ENNReal.ofReal c⁻¹ * ∫⁻ z : X, H z := by
              congr 1
              have hmp : MeasurePreserving
                  (fun p : ℝ × E ↦ e.symm (WithLp.toLp 2 p)) volume volume :=
                e.symm.measurePreserving.comp (WithLp.volume_preserving_toLp (U := ℝ) (V := E))
              exact hmp.lintegral_comp hH_meas
    calc
      ∫⁻ y in G₁,
          ENNReal.ofReal ((η (xb y) * ((φ₀ : X → ℝ) (xb y + h) - (φ₀ : X → ℝ) (xb y))) ^ 2)
          ≤ ∫⁻ y in G₁, ENNReal.ofReal (‖h‖ ^ 2) * ∫⁻ s in Ioo (0 : ℝ) 1, H (xb y + s • h) :=
            setLIntegral_mono' hG₁_meas hpt_seg
      _ = ENNReal.ofReal (‖h‖ ^ 2) * ∫⁻ y in G₁, ∫⁻ s in Ioo (0 : ℝ) 1, H (xb y + s • h) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (‖h‖ ^ 2) * ∫⁻ y : E, ∫⁻ s in Ioo (0 : ℝ) 1, H (xb y + s • h) :=
            mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral G₁ _) zero_le
      _ ≤ ENNReal.ofReal (‖h‖ ^ 2) * (ENNReal.ofReal c⁻¹ * ∫⁻ z : X, H z) :=
            mul_le_mul_of_nonneg_left hpush zero_le
      _ = ENNReal.ofReal (‖h‖ ^ 2 * c⁻¹) *
            ∫⁻ z in strip, ENNReal.ofReal ((η z + M * ‖h‖) * ‖∇ (φ₀ : X → ℝ) z‖ ^ 2) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), lintegral_indicator hstrip_meas]
  -- Step C: Combine Steps A and B and identify `∇ φ₀ = W1p.gradient u₀` a.e. on `Ω`.
  have hgrad_strip_int : IntegrableOn (fun z ↦ ‖W1p.gradient u₀ z‖ ^ 2) strip volume :=
    IntegrableOn.mono_set ((Lp.memLp (W1p.gradient u₀)).integrable_norm_pow two_ne_zero)
      sdiff_subset
  have hηg_u₀_int : IntegrableOn (fun z ↦ η z * ‖W1p.gradient u₀ z‖ ^ 2) strip volume := by
    refine hgrad_strip_int.mono'
      (hη.continuous.aestronglyMeasurable.mul hgrad_strip_int.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hη01 z).1 (sq_nonneg _))]
    nlinarith [(hη01 z).1, (hη01 z).2, sq_nonneg ‖W1p.gradient u₀ z‖]
  have hrhs_nn : 0 ≤ RHS u₀ := by
    dsimp only [RHS, A₀]
    have h1 : 0 ≤ ∫ z in strip, η z * ‖W1p.gradient u₀ z‖ ^ 2 :=
      setIntegral_nonneg hstrip_meas fun z _ ↦ mul_nonneg (hη01 z).1 (sq_nonneg _)
    positivity
  refine (ENNReal.ofReal_le_ofReal_iff hrhs_nn).1 ?_
  have hconst_le : ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ (Module.finrank ℝ E) * ENNReal.ofReal (‖h‖ ^ 2 * c⁻¹) ≤
      ENNReal.ofReal (A₀ * ‖h‖) := by
    rw [show ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ (Module.finrank ℝ E) =
          ENNReal.ofReal (((L : ℝ) + 1) ^ (Module.finrank ℝ E)) by
        rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_add, NNReal.coe_one,
          ENNReal.ofReal_pow (by positivity)],
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖h‖ ^ 2 * c⁻¹ ≤ ((L : ℝ) + 2) * ‖h‖ := by
      calc
        ‖h‖ ^ 2 * c⁻¹ ≤ ‖h‖ ^ 2 * (((L : ℝ) + 2) / ‖h‖) :=
          mul_le_mul_of_nonneg_left hc_inv_le (sq_nonneg _)
        _ = ((L : ℝ) + 2) * ‖h‖ := by field_simp [hh_pos.ne']
    dsimp only [A₀]
    nlinarith [mul_le_mul_of_nonneg_left h1
      (pow_nonneg (show (0 : ℝ) ≤ (L : ℝ) + 1 by positivity) (Module.finrank ℝ E))]
  have hstrip_le :
      ∫⁻ z in strip, ENNReal.ofReal ((η z + M * ‖h‖) * ‖∇ (φ₀ : X → ℝ) z‖ ^ 2) ≤
        ENNReal.ofReal ((∫ z in strip, η z * ‖W1p.gradient u₀ z‖ ^ 2) +
          M * ‖h‖ * ‖W1p.gradient u₀‖ ^ 2) := by
    have hcongr_u₀ :
        ∫⁻ z in strip, ENNReal.ofReal ((η z + M * ‖h‖) * ‖∇ (φ₀ : X → ℝ) z‖ ^ 2) =
          ∫⁻ z in strip, ENNReal.ofReal ((η z + M * ‖h‖) * ‖W1p.gradient u₀ z‖ ^ 2) := by
      refine lintegral_congr_ae
        ((hu₀_grad.filter_mono (ae_mono (Measure.restrict_mono_set volume sdiff_subset))).mono
          fun z hz ↦ by dsimp only at hz ⊢; rw [hz])
    rw [hcongr_u₀]
    have hsplit_int :
        IntegrableOn (fun z ↦ (η z + M * ‖h‖) * ‖W1p.gradient u₀ z‖ ^ 2) strip volume := by
      have h1 := hηg_u₀_int.add (hgrad_strip_int.const_mul (M * ‖h‖))
      exact h1.congr (Eventually.of_forall fun z ↦ by dsimp only [Pi.add_apply]; ring)
    rw [← ofReal_integral_eq_lintegral_ofReal hsplit_int
      (Eventually.of_forall fun z ↦ mul_nonneg (add_nonneg (hη01 z).1 (by positivity))
        (sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hadd_eq : ∫ z in strip, (η z + M * ‖h‖) * ‖W1p.gradient u₀ z‖ ^ 2 =
        (∫ z in strip, η z * ‖W1p.gradient u₀ z‖ ^ 2) +
          M * ‖h‖ * ∫ z in strip, ‖W1p.gradient u₀ z‖ ^ 2 := by
      have hfun : (fun z ↦ (η z + M * ‖h‖) * ‖W1p.gradient u₀ z‖ ^ 2) =
          fun z ↦ η z * ‖W1p.gradient u₀ z‖ ^ 2 + M * ‖h‖ * ‖W1p.gradient u₀ z‖ ^ 2 :=
        funext fun z ↦ by ring
      rw [hfun, integral_add hηg_u₀_int (hgrad_strip_int.const_mul (M * ‖h‖)),
        integral_const_mul]
    rw [hadd_eq]
    have hstrip_le : ∫ z in strip, ‖W1p.gradient u₀ z‖ ^ 2 ≤ ‖W1p.gradient u₀‖ ^ 2 := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u₀]
      exact setIntegral_mono_set ((Lp.memLp (W1p.gradient u₀)).integrable_norm_pow two_ne_zero)
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall sdiff_subset)
    nlinarith [mul_le_mul_of_nonneg_left hstrip_le (mul_nonneg hM (norm_nonneg h))]
  calc
    ENNReal.ofReal (LHS u₀)
        ≤ ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ (Module.finrank ℝ E) *
            (ENNReal.ofReal (‖h‖ ^ 2 * c⁻¹) *
              ∫⁻ z in strip, ENNReal.ofReal ((η z + M * ‖h‖) * ‖∇ (φ₀ : X → ℝ) z‖ ^ 2)) :=
          hstepA.trans (mul_le_mul_of_nonneg_left hstepB zero_le)
    _ = (((L + 1 : ℝ≥0) : ℝ≥0∞) ^ (Module.finrank ℝ E) * ENNReal.ofReal (‖h‖ ^ 2 * c⁻¹)) *
          ∫⁻ z in strip, ENNReal.ofReal ((η z + M * ‖h‖) * ‖∇ (φ₀ : X → ℝ) z‖ ^ 2) := by ring
    _ ≤ ENNReal.ofReal (A₀ * ‖h‖) *
          ENNReal.ofReal ((∫ z in strip, η z * ‖W1p.gradient u₀ z‖ ^ 2) +
            M * ‖h‖ * ‖W1p.gradient u₀‖ ^ 2) :=
          mul_le_mul' hconst_le hstrip_le
    _ = ENNReal.ofReal (RHS u₀) := by
          rw [← ENNReal.ofReal_mul (by dsimp only [A₀]; positivity)]

/-! ### Main boundary-chart and interior shift bounds for `varSteklovSourceSol` -/

/-- **Savar\'e's boundary-chart inward-cone shift bound**: for a Lipschitz boundary chart
`(e, \varphi, a, b)` with shrunk radii `a_1 + \delta \le a`, `b_1 + \delta \le b` and smooth cutoff
`\eta \equiv 1` on `V` supported in `e^{-1}(\mathrm{normalCylinder}(a_1, b_1))`, there exists
`C_{\mathrm{bd}} \ge 0` (independent of `f` and `h`) such that every measurable representative `g`
of `\nabla(\mathrm{varSteklovSourceSol}\,f)` satisfies
`\int_{\Omega \cap V} \|g(x + h) - g(x)\|^2\,dx \le C_{\mathrm{bd}} \|f\|^2 \|h\|`
for all `h \in \mathrm{inwardCone}(e, L) \cap B(0, \delta)`. -/
theorem savare_boundary_chart_cone_shift_bound
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ)
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b a₁ b₁ δ : ℝ}
    (hchart : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (hδ : 0 < δ) (ha_m : a₁ + δ ≤ a) (hb_m : b₁ + δ ≤ b)
    {V : Set (WithLp 2 (ℝ × E))} {η : WithLp 2 (ℝ × E) → ℝ} {M : ℝ}
    (hη : ContDiff ℝ ∞ η) (hη01 : ∀ x, η x ∈ Icc (0 : ℝ) 1) (hM : 0 ≤ M)
    (hηM : ∀ x, |η x| ≤ M) (hgηM : ∀ x, ‖∇ η x‖ ≤ M)
    (hsupp : tsupport η ⊆ e ⁻¹' normalCylinder a₁ b₁)
    (hηV : ∀ x ∈ V, η x = 1) :
    ∃ C_bd : ℝ, 0 ≤ C_bd ∧
      ∀ (f : Lp ℝ 2 (frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))))
        {g : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)},
        Measurable g →
        g =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
          W1p.gradient (varSteklovSourceSol hΩ hb hcoeff f) →
        ∀ h ∈ inwardCone e L ∩ ball (0 : WithLp 2 (ℝ × E)) δ,
          ∫⁻ x in ((Ω : Set (WithLp 2 (ℝ × E))) ∩ V),
            ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2) ≤
            ENNReal.ofReal (C_bd * ‖f‖ ^ 2 * ‖h‖) := by
  let X := WithLp 2 (ℝ × E)
  rcases (isEllipticSteklovCoeff_iff Ω α β α₀ Mα Lα β₀ Mβ).1 hcoeff with
    ⟨hα₀, hα₀Mα, hLα_nn, hβ₀, hβ₀Mβ, -, -, -, -, -⟩
  have hMα_nn : 0 ≤ Mα := hα₀.le.trans hα₀Mα
  have hMβ_nn : 0 ≤ Mβ := hβ₀.le.trans hβ₀Mβ
  set A₀ : ℝ := ((L : ℝ) + 1) ^ (Module.finrank ℝ E) * ((L : ℝ) + 2)
  have hA₀_pos : 0 < A₀ := by positivity
  set C_sol : ℝ := ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb‖ / min α₀ β₀
  have hC_sol_nn : 0 ≤ C_sol := div_nonneg (norm_nonneg _) (lt_min hα₀ hβ₀).le
  set C_bd : ℝ := (2 / α₀) * (A₀ / α₀ +
    ((Lα + 5 * Mα * M + 2 * Mβ + α₀ * M) + (α₀ + Mα) * M ^ 2 * δ) * C_sol ^ 2)
  have hC_bd_nn : 0 ≤ C_bd := by positivity
  refine ⟨C_bd, hC_bd_nn, fun f g _ hg_ae h ⟨hh_cone, hh_ball⟩ ↦ ?_⟩
  have hh_lt : ‖h‖ < δ := by simpa [mem_ball_zero_iff] using hh_ball
  rcases eq_or_ne h 0 with rfl | hh_ne
  · simp only [add_zero, sub_self, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero,
      lintegral_zero, mul_zero, le_refl]
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.2 hh_ne
  let u := varSteklovSourceSol hΩ hb hcoeff f
  let U : Opens X := ⟨(Ω : Set X) ∩ e ⁻¹' normalCylinder a₁ b₁,
    Ω.isOpen.inter ((isOpen_normalCylinder a₁ b₁).preimage e.continuous)⟩
  have hU : U ≤ Ω := fun _ hx ↦ hx.1
  have hseg : ∀ x ∈ (U : Set X), ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ (Ω : Set X) :=
    chart_inward_cone_mapsTo_segment hchart ha_m hb_m hh_cone hh_lt
  have hUO : MapsTo (· + h) (U : Set X) (Ω : Set X) :=
    fun x hx ↦ by simpa using hseg x hx 1 ⟨zero_le_one, le_rfl⟩
  have hsuppU : (Ω : Set X) ∩ tsupport η ⊆ U := fun _ hx ↦ ⟨hx.1, hsupp hx.2⟩
  have hΩV_sub : (Ω : Set X) ∩ V ⊆ (U : Set X) := fun x ⟨hxΩ, hxV⟩ ↦
    ⟨hxΩ, hsupp (subset_tsupport η (by simp [Function.mem_support, hηV x hxV]))⟩
  let δu := localizedShiftDiffL hU hUO η hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgηM x) hsuppU u
  let strip : Set X := (Ω : Set X) \ ((· + h) '' (Ω : Set X))
  let I_U : ℝ :=
    ∫ x in (U : Set X), (η x) ^ 2 * ‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2
  let I_strip : ℝ := ∫ z in strip, η z * ‖W1p.gradient u z‖ ^ 2
  have henergy :
      (α₀ / 2) * I_U + α₀ * I_strip ≤
        -2 * varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top u δu +
          (Lα + 5 * Mα * M + 2 * Mβ) * ‖h‖ * ‖u‖ ^ 2 +
          (α₀ + Mα) * M ^ 2 * ‖h‖ ^ 2 * ‖u‖ ^ 2 :=
    varSteklovFormL_shift_energy_bound hΩ hb hcoeff hU hseg hη hη01 hM hηM hgηM hsuppU u
  have htrace :
      ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb δu‖ ^ 2 ≤
        A₀ * ‖h‖ * (I_strip + M * ‖h‖ * ‖W1p.gradient u‖ ^ 2) :=
    norm_frontierTrace_localizedShiftDiffL_sq_le hΩ hb hchart ha₁ hb₁ ha_m hb_m
      hη hη01 hM hηM hgηM hsupp hh_cone hh_pos hh_lt u
  -- Cancel the boundary-strip term `α₀ ∫_{strip} η ‖∇u‖^2` via Young's inequality on
  -- `-2 ⟪f, γ_Ω δu⟫`.
  have hvar : varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top u δu =
      ⟪f, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb δu⟫_ℝ :=
    varSteklovSourceSol_spec hΩ hb hcoeff f δu
  have hyoung :
      -2 * varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top u δu ≤
        (A₀ / α₀) * ‖h‖ * ‖f‖ ^ 2 +
          α₀ * (I_strip + M * ‖h‖ * ‖W1p.gradient u‖ ^ 2) := by
    rw [hvar]
    let tr := ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb δu‖
    have hcs : -2 * ⟪f, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb δu⟫_ℝ ≤
        2 * ‖f‖ * tr := by
      have h1 := abs_real_inner_le_norm f (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb δu)
      have h2 := neg_abs_le ⟪f, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb δu⟫_ℝ
      linarith only [h1, h2]
    have hε_pos : 0 < α₀ / (A₀ * ‖h‖) := div_pos hα₀ (mul_pos hA₀_pos hh_pos)
    have ham : 2 * ‖f‖ * tr ≤ (A₀ * ‖h‖ / α₀) * ‖f‖ ^ 2 + (α₀ / (A₀ * ‖h‖)) * tr ^ 2 := by
      have hsq : 0 ≤ (A₀ * ‖h‖ * ‖f‖ - α₀ * tr) ^ 2 := sq_nonneg _
      have hexp : (A₀ * ‖h‖ * ‖f‖ - α₀ * tr) ^ 2 =
          (A₀ * ‖h‖) ^ 2 * ‖f‖ ^ 2 + α₀ ^ 2 * tr ^ 2 - 2 * (A₀ * ‖h‖) * α₀ * ‖f‖ * tr := by ring
      have hmul : 2 * (A₀ * ‖h‖) * α₀ * ‖f‖ * tr ≤
          (A₀ * ‖h‖) ^ 2 * ‖f‖ ^ 2 + α₀ ^ 2 * tr ^ 2 := by linarith only [hsq, hexp]
      have hdiv := div_le_div_of_nonneg_right hmul (mul_pos (mul_pos hA₀_pos hh_pos) hα₀).le
      field_simp [hA₀_pos.ne', hh_pos.ne', hα₀.ne'] at hdiv ⊢
      linarith only [hdiv]
    have htr_term : (α₀ / (A₀ * ‖h‖)) * tr ^ 2 ≤
        α₀ * (I_strip + M * ‖h‖ * ‖W1p.gradient u‖ ^ 2) := by
      calc
        (α₀ / (A₀ * ‖h‖)) * tr ^ 2
            ≤ (α₀ / (A₀ * ‖h‖)) * (A₀ * ‖h‖ * (I_strip + M * ‖h‖ * ‖W1p.gradient u‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left htrace hε_pos.le
        _ = α₀ * (I_strip + M * ‖h‖ * ‖W1p.gradient u‖ ^ 2) := by
              field_simp [hA₀_pos.ne', hh_pos.ne']
    have heq1 : A₀ * ‖h‖ / α₀ * ‖f‖ ^ 2 = (A₀ / α₀) * ‖h‖ * ‖f‖ ^ 2 := by ring
    linarith only [hcs, ham, htr_term, heq1]
  have hu_le : ‖u‖ ^ 2 ≤ C_sol ^ 2 * ‖f‖ ^ 2 := by
    have h1 : ‖u‖ ≤ C_sol * ‖f‖ := norm_varSteklovSourceSol_le hΩ hb hcoeff f
    have h2 : ‖u‖ ^ 2 ≤ (C_sol * ‖f‖) ^ 2 :=
      sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)])
    simpa [mul_pow] using h2
  have hgrad_le_u : ‖W1p.gradient u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hnorm := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
    linarith only [hnorm, sq_nonneg ‖W1p.value u‖]
  have hU_bound : I_U ≤ C_bd * ‖f‖ ^ 2 * ‖h‖ := by
    have hstep1 :
        (α₀ / 2) * I_U ≤
          (A₀ / α₀) * ‖h‖ * ‖f‖ ^ 2 +
            (Lα + 5 * Mα * M + 2 * Mβ + α₀ * M) * ‖h‖ * ‖u‖ ^ 2 +
            (α₀ + Mα) * M ^ 2 * ‖h‖ ^ 2 * ‖u‖ ^ 2 := by
      have hαM : α₀ * M * ‖h‖ * ‖W1p.gradient u‖ ^ 2 ≤ α₀ * M * ‖h‖ * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hgrad_le_u (by positivity)
      have heq_a : α₀ * (I_strip + M * ‖h‖ * ‖W1p.gradient u‖ ^ 2) =
          α₀ * I_strip + α₀ * M * ‖h‖ * ‖W1p.gradient u‖ ^ 2 := by ring
      have heq_b : (Lα + 5 * Mα * M + 2 * Mβ + α₀ * M) * ‖h‖ * ‖u‖ ^ 2 =
          (Lα + 5 * Mα * M + 2 * Mβ) * ‖h‖ * ‖u‖ ^ 2 + α₀ * M * ‖h‖ * ‖u‖ ^ 2 := by ring
      linarith only [henergy, hyoung, hαM, heq_a, heq_b]
    have hh2_le : ‖h‖ ^ 2 ≤ δ * ‖h‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hh_lt.le hh_pos.le
    have h1 : (α₀ + Mα) * M ^ 2 * ‖h‖ ^ 2 * ‖u‖ ^ 2 ≤
        (α₀ + Mα) * M ^ 2 * δ * ‖h‖ * ‖u‖ ^ 2 := by
      have h1a := mul_le_mul_of_nonneg_left hh2_le (by positivity : 0 ≤ (α₀ + Mα) * M ^ 2)
      have h1b := mul_le_mul_of_nonneg_right h1a (sq_nonneg ‖u‖)
      simpa only [mul_assoc] using h1b
    have h2 : ((Lα + 5 * Mα * M + 2 * Mβ + α₀ * M) + (α₀ + Mα) * M ^ 2 * δ) * ‖h‖ * ‖u‖ ^ 2 ≤
        ((Lα + 5 * Mα * M + 2 * Mβ + α₀ * M) + (α₀ + Mα) * M ^ 2 * δ) * ‖h‖ *
          (C_sol ^ 2 * ‖f‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hu_le (by positivity)
    have hstep2 :
        (α₀ / 2) * I_U ≤
          (A₀ / α₀ + ((Lα + 5 * Mα * M + 2 * Mβ + α₀ * M) +
            (α₀ + Mα) * M ^ 2 * δ) * C_sol ^ 2) * ‖f‖ ^ 2 * ‖h‖ := by
      have heq_c : ((Lα + 5 * Mα * M + 2 * Mβ + α₀ * M) + (α₀ + Mα) * M ^ 2 * δ) * ‖h‖ * ‖u‖ ^ 2 =
          (Lα + 5 * Mα * M + 2 * Mβ + α₀ * M) * ‖h‖ * ‖u‖ ^ 2 +
            (α₀ + Mα) * M ^ 2 * δ * ‖h‖ * ‖u‖ ^ 2 := by ring
      have heq_d : (A₀ / α₀) * ‖h‖ * ‖f‖ ^ 2 +
            ((Lα + 5 * Mα * M + 2 * Mβ + α₀ * M) + (α₀ + Mα) * M ^ 2 * δ) * ‖h‖ *
              (C_sol ^ 2 * ‖f‖ ^ 2) =
          (A₀ / α₀ + ((Lα + 5 * Mα * M + 2 * Mβ + α₀ * M) +
            (α₀ + Mα) * M ^ 2 * δ) * C_sol ^ 2) * ‖f‖ ^ 2 * ‖h‖ := by ring
      linarith only [hstep1, h1, h2, heq_c, heq_d]
    have hmul := mul_le_mul_of_nonneg_left hstep2 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hα₀.le)
    have hleft : (2 / α₀) * ((α₀ / 2) * I_U) = I_U := by field_simp [hα₀.ne']
    have hright : (2 / α₀) * ((A₀ / α₀ + ((Lα + 5 * Mα * M + 2 * Mβ + α₀ * M) +
        (α₀ + Mα) * M ^ 2 * δ) * C_sol ^ 2) * ‖f‖ ^ 2 * ‖h‖) = C_bd * ‖f‖ ^ 2 * ‖h‖ := by
      rw [show C_bd = (2 / α₀) * (A₀ / α₀ + ((Lα + 5 * Mα * M + 2 * Mβ + α₀ * M) +
        (α₀ + Mα) * M ^ 2 * δ) * C_sol ^ 2) from rfl]
      ring
    linarith only [hmul, hleft, hright]
  -- Transfer from `W1p.gradient u` on `U` to the measurable representative `g` on `Ω ∩ V`.
  have hηg_diff_int : IntegrableOn
      (fun x ↦ (η x) ^ 2 * ‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2) (U : Set X) volume := by
    have hmem : MemLp (fun x ↦ W1p.gradient u (x + h) - W1p.gradient u x) 2
        (volume.restrict (U : Set X)) :=
      ((Lp.memLp (W1p.gradient u)).comp_add_right_restrict_of_mapsTo hUO).sub
        ((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono_set volume
          (SetLike.coe_subset_coe.2 hU)))
    have hdiff_int := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
    refine hdiff_int.mono'
      (((hη.continuous.pow 2).aestronglyMeasurable).mul hdiff_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hsq1 : (η x) ^ 2 ≤ 1 := by
      rw [sq]
      exact (mul_le_mul (hη01 x).2 (hη01 x).2 (hη01 x).1 zero_le_one).trans_eq (one_mul 1)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq1
      (sq_nonneg ‖W1p.gradient u (x + h) - W1p.gradient u x‖)
  have hcongr_ΩV :
      ∀ᵐ x ∂volume.restrict ((Ω : Set X) ∩ V),
        ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2) ≤
          ENNReal.ofReal ((η x) ^ 2 * ‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2) := by
    have h1 := (ae_comp_add_right_of_mapsTo hUO hg_ae).filter_mono
      (ae_mono (Measure.restrict_mono_set volume hΩV_sub))
    have h2 := hg_ae.filter_mono (ae_mono (Measure.restrict_mono_set volume
      (inter_subset_left : (Ω : Set X) ∩ V ⊆ (Ω : Set X))))
    have h3 : ∀ᵐ x ∂volume.restrict ((Ω : Set X) ∩ V), η x = 1 := by
      have hm : MeasurableSet {x : X | ¬ η x = 1} :=
        (isClosed_eq hη.continuous continuous_const).measurableSet.compl
      rw [ae_iff, Measure.restrict_apply hm]
      have hemp : {x : X | ¬ η x = 1} ∩ ((Ω : Set X) ∩ V) = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hne, -, hxV⟩
        exact hne (hηV x hxV)
      rw [hemp, measure_empty]
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, one_pow, one_mul]
  calc
    ∫⁻ x in ((Ω : Set X) ∩ V), ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2)
        ≤ ∫⁻ x in ((Ω : Set X) ∩ V),
            ENNReal.ofReal ((η x) ^ 2 * ‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2) :=
          lintegral_mono_ae hcongr_ΩV
    _ ≤ ∫⁻ x in (U : Set X),
          ENNReal.ofReal ((η x) ^ 2 * ‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2) :=
          lintegral_mono_set hΩV_sub
    _ = ENNReal.ofReal (∫ x in (U : Set X),
          (η x) ^ 2 * ‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hηg_diff_int
            (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).symm
    _ ≤ ENNReal.ofReal (C_bd * ‖f‖ ^ 2 * ‖h‖) := ENNReal.ofReal_le_ofReal hU_bound

end BoundaryShift

end TauCeti
