/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ComplexHessian.MixedMongeAmpere

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.LeviForm
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Chern–Levine–Nirenberg Inequality and Smooth Plurisubharmonic Mollification

Standard Lean axioms for positive Radon measure comparison, $C^3$ plurisubharmonic mollification
and $C^2$ Hessian approximation on compact subsets, and the Chern–Levine–Nirenberg (CLN) mass
inequality for polarized complex Monge–Ampère forms on `EuclideanSpace ℂ (Fin n)`:

1. **Positive measure domination from compactly supported integrals**:
   `Complex.measure_restrict_le_of_integral_cc_le`.
2. **Smooth plurisubharmonic mollification and $C^2$ Hessian approximation**:
   `Complex.exists_c3_psh_tendstoUniformlyOn` and `Complex.exists_c3_psh_near_c2`.
3. **Loewner Hessian bounds and continuity of polarized Levi determinants**:
   `Complex.leviMatrix_posSemidef_bounds_of_contDiff_hasCompactSupport` and
   `Complex.continuousOn_polarizedDet_leviMatrix`.
4. **Chern–Levine–Nirenberg (CLN) mass inequality**:
   `Complex.exists_cln_bound_polarizedDet`.

## Main declarations

* `Complex.measure_restrict_le_of_integral_cc_le`
* `Complex.exists_c3_psh_tendstoUniformlyOn`, `Complex.exists_c3_psh_near_c2`
* `Complex.leviMatrix_posSemidef_bounds_of_contDiff_hasCompactSupport`,
  `Complex.continuousOn_polarizedDet_leviMatrix`, `Complex.exists_cln_bound_polarizedDet`
-/

public section

noncomputable section

open Bornology Filter Function Matrix MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators CompactlySupported ComplexOrder ContDiff Convolution ENNReal
  InnerProductSpace Real Topology

namespace Complex

section MeasureComparison

variable {n : ℕ}

/-- Two Borel measures on `ℂⁿ` finite on compact subsets of an open set `U` whose integrals on `U`
against every nonnegative `χ : C_c(ℂⁿ, ℝ)` supported in `U` satisfy `∫ χ ∂μ ≤ ∫ χ ∂ν` satisfy
`μ.restrict U ≤ ν.restrict U`. -/
theorem measure_restrict_le_of_integral_cc_le {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {μ ν : Measure (EuclideanSpace ℂ (Fin n))}
    (hμ_fin : ∀ K : Set (EuclideanSpace ℂ (Fin n)), IsCompact K → K ⊆ U → μ K < ⊤)
    (hν_fin : ∀ K : Set (EuclideanSpace ℂ (Fin n)), IsCompact K → K ⊆ U → ν K < ⊤)
    (hle : ∀ χ : C_c(EuclideanSpace ℂ (Fin n), ℝ), (∀ z, 0 ≤ χ z) → tsupport χ ⊆ U →
      ∫ z in U, χ z ∂μ ≤ ∫ z in U, χ z ∂ν) :
    μ.restrict U ≤ ν.restrict U := by
  let _ : LocallyCompactSpace U := hU.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have hme : MeasurableEmbedding ((↑) : U → EuclideanSpace ℂ (Fin n)) :=
    MeasurableEmbedding.subtype_coe hU.measurableSet
  have hcomap : ∀ (η : Measure (EuclideanSpace ℂ (Fin n))) (s : Set U), MeasurableSet s →
      η.comap ((↑) : U → EuclideanSpace ℂ (Fin n)) s = η (Subtype.val '' s) := fun η s hs ↦
    Measure.comap_apply _ Subtype.val_injective (fun _ h ↦ hme.measurableSet_image.mpr h) η hs
  have hlf : ∀ {η : Measure (EuclideanSpace ℂ (Fin n))},
      (∀ K, IsCompact K → K ⊆ U → η K < ⊤) →
      IsLocallyFiniteMeasure (η.comap ((↑) : U → EuclideanSpace ℂ (Fin n))) := fun {η} hfin ↦
    ⟨fun x ↦ by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x.1 x.2
      refine ⟨Subtype.val ⁻¹' closedBall x.1 (r / 2),
        continuous_subtype_val.continuousAt.preimage_mem_nhds
          (closedBall_mem_nhds x.1 (half_pos hr)), ?_⟩
      rw [hcomap η _ (isClosed_closedBall.preimage continuous_subtype_val).measurableSet]
      exact (measure_mono (image_preimage_subset _ _)).trans_lt (hfin _ (isCompact_closedBall _ _)
        ((closedBall_subset_ball (half_lt_self hr)).trans hball))⟩
  let _ : IsLocallyFiniteMeasure (μ.comap ((↑) : U → EuclideanSpace ℂ (Fin n))) := hlf hμ_fin
  let _ : IsLocallyFiniteMeasure (ν.comap ((↑) : U → EuclideanSpace ℂ (Fin n))) := hlf hν_fin
  have hle_compact : ∀ K' : Set U, IsCompact K' →
      μ.comap ((↑) : U → EuclideanSpace ℂ (Fin n)) K' ≤
        ν.comap ((↑) : U → EuclideanSpace ℂ (Fin n)) K' := by
    intro K' hK'
    rw [Set.measure_eq_iInf_isOpen K' (ν.comap ((↑) : U → EuclideanSpace ℂ (Fin n)))]
    refine le_iInf fun V' ↦ le_iInf fun hKV' ↦ le_iInf fun hV'o ↦ ?_
    set K : Set (EuclideanSpace ℂ (Fin n)) := Subtype.val '' K'
    set V : Set (EuclideanSpace ℂ (Fin n)) := Subtype.val '' V'
    have hK : IsCompact K := hK'.image continuous_subtype_val
    have hVo : IsOpen V := hU.isOpenEmbedding_subtypeVal.isOpenMap V' hV'o
    have hVU : V ⊆ U := Subtype.coe_image_subset U V'
    obtain ⟨χ, hχ1, hχcomp, hχsub, hχrange⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK hVo (image_mono hKV')
    let φ : C_c(EuclideanSpace ℂ (Fin n), ℝ) := ⟨χ, hχcomp⟩
    have hφ_int : ∀ {η : Measure (EuclideanSpace ℂ (Fin n))},
        (∀ L, IsCompact L → L ⊆ U → η L < ⊤) → Integrable φ (η.restrict U) := fun {η} hη ↦ by
      refine ⟨φ.continuous.aestronglyMeasurable, ?_⟩
      have hpt : ∀ z, ‖φ z‖ₑ ≤
          (tsupport φ).indicator (1 : EuclideanSpace ℂ (Fin n) → ℝ≥0∞) z := fun z ↦ by
        by_cases hz : z ∈ tsupport φ
        · rw [indicator_of_mem hz, Pi.one_apply, show φ z = χ z from rfl,
            Real.eNorm_eq_ofReal (hχrange z).1]
          exact ENNReal.ofReal_le_one.mpr (hχrange z).2
        · rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz, eNorm_zero]
      have hts_le : ∫⁻ z in U, ‖φ z‖ₑ ∂η ≤ η (tsupport φ) := by
        calc ∫⁻ z in U, ‖φ z‖ₑ ∂η
            ≤ ∫⁻ z in univ, ‖φ z‖ₑ ∂η := lintegral_mono_set (subset_univ U)
          _ = ∫⁻ z, ‖φ z‖ₑ ∂η := by rw [Measure.restrict_univ]
          _ ≤ ∫⁻ z, (tsupport φ).indicator (1 : EuclideanSpace ℂ (Fin n) → ℝ≥0∞) z ∂η :=
              lintegral_mono hpt
          _ = η (tsupport φ) := by
              rw [lintegral_indicator (isClosed_tsupport ⇑φ).measurableSet]
              simp
      exact hts_le.trans_lt (hη _ φ.hasCompactSupport (hχsub.trans hVU))
    have hK_le : μ K ≤ ∫⁻ z in U, ENNReal.ofReal (φ z) ∂μ :=
      (by simp : μ K = ∫⁻ _ in K, (1 : ℝ≥0∞) ∂μ).trans_le ((setLIntegral_mono' hK.measurableSet
        fun z hz ↦ by rw [show φ z = 1 from hχ1 hz, ENNReal.ofReal_one]).trans
        (lintegral_mono_set (Subtype.coe_image_subset U K')))
    have hV_ge : ∫⁻ z in U, ENNReal.ofReal (φ z) ∂ν ≤ ν V := by
      have hpt : ∀ z, ENNReal.ofReal (φ z) ≤
          V.indicator (1 : EuclideanSpace ℂ (Fin n) → ℝ≥0∞) z := fun z ↦ by
        by_cases hz : z ∈ V
        · rw [indicator_of_mem hz, Pi.one_apply]; exact ENNReal.ofReal_le_one.mpr (hχrange z).2
        · rw [indicator_of_notMem hz,
            show φ z = 0 from image_eq_zero_of_notMem_tsupport fun h ↦ hz (hχsub h),
            ENNReal.ofReal_zero]
      exact (lintegral_mono_set (subset_univ U)).trans ((lintegral_mono hpt).trans_eq
        (by simp [lintegral_indicator hVo.measurableSet]))
    have hlint₁ := (ofReal_integral_eq_lintegral_ofReal (hφ_int hμ_fin)
      (Eventually.of_forall fun z ↦ (hχrange z).1) (μ := μ.restrict U)).symm
    have hlint₂ := (ofReal_integral_eq_lintegral_ofReal (hφ_int hν_fin)
      (Eventually.of_forall fun z ↦ (hχrange z).1) (μ := ν.restrict U)).symm
    rw [hcomap μ K' hK'.measurableSet, hcomap ν V' hV'o.measurableSet]
    exact (hlint₁ ▸ hK_le).trans
      ((ENNReal.ofReal_le_ofReal (hle φ (fun z ↦ (hχrange z).1) (hχsub.trans hVU))).trans
        (hlint₂ ▸ hV_ge))
  have hcomap_le : μ.comap ((↑) : U → EuclideanSpace ℂ (Fin n)) ≤
      ν.comap ((↑) : U → EuclideanSpace ℂ (Fin n)) := by
    refine Measure.le_iff'.mpr fun s ↦ ?_
    rw [Set.measure_eq_iInf_isOpen s (μ.comap _), Set.measure_eq_iInf_isOpen s (ν.comap _)]
    refine iInf₂_mono fun V' _ ↦ iInf_mono fun hV'o ↦ ?_
    rw [Measure.Regular.innerRegular.measure_eq_iSup hV'o,
      Measure.Regular.innerRegular.measure_eq_iSup hV'o]
    exact iSup₂_mono fun K' _ ↦ iSup_mono fun hK'c ↦ hle_compact K' hK'c
  rw [← map_comap_subtype_coe hU.measurableSet μ, ← map_comap_subtype_coe hU.measurableSet ν]
  exact Measure.le_iff.mpr fun s hs ↦ by
    rw [Measure.map_apply continuous_subtype_val.measurable hs,
      Measure.map_apply continuous_subtype_val.measurable hs]
    exact hcomap_le _

end MeasureComparison

section PlurisubharmonicMollification

variable {n : ℕ}

private lemma isPlurisubharmonicOn_bump_conv
    {Ω K : Set (EuclideanSpace ℂ (Fin n))} {u : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω) (_hK : IsCompact K)
    {δ : ℝ} (hK_sub : cthickening δ K ⊆ Ω) {g : EuclideanSpace ℂ (Fin n) → ℝ}
    (hg_int : Integrable g volume) (hg_eq : EqOn g u (cthickening δ K))
    {r : ℝ} (hr : 0 < r) (hr_lt : r < δ / 2) :
    let b : ContDiffBump (0 : EuclideanSpace ℂ (Fin n)) :=
      ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    let uSm : EuclideanSpace ℂ (Fin n) → ℝ :=
      b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
    ContDiff ℝ ∞ uSm ∧
      IsPlurisubharmonicOn (fun z ↦ (uSm z : EReal)) (thickening (δ / 2) K) ∧
      ∀ z ∈ thickening (δ / 2) K, uSm z = ∫ y, b.normed volume y * u (z - y) := by
  intro b uSm
  have huSm_cd : ContDiff ℝ ∞ uSm :=
    b.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      b.contDiff_normed hg_int.locallyIntegrable
  have hb_zero : ∀ y, y ∉ ball (0 : EuclideanSpace ℂ (Fin n)) r → b.normed volume y = 0 :=
    fun y hy ↦ by
      by_contra hne
      exact hy (b.support_normed_eq (μ := volume) ▸ Function.mem_support.mpr hne)
  have huSm_eq : ∀ z ∈ thickening (δ / 2) K, uSm z = ∫ y, b.normed volume y * u (z - y) := by
    intro z hz
    simp only [uSm, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℂ (Fin n)) r
    · have hzy : z - y ∈ cthickening δ K := by
        rw [mem_thickening_iff] at hz
        obtain ⟨k, hk, hzk⟩ := hz
        refine thickening_subset_cthickening δ K (mem_thickening_iff.mpr ⟨k, hk, ?_⟩)
        have h1 : dist (z - y) k ≤ dist (z - y) z + dist z k := dist_triangle _ _ _
        have h2 : dist (z - y) z = ‖y‖ := by simp
        have h3 : ‖y‖ < r := by simpa [mem_ball_zero_iff] using hy
        linarith
      simp [hg_eq hzy]
    · simp [hb_zero y hy]
  refine ⟨huSm_cd, ?_, huSm_eq⟩
  refine (isPlurisubharmonicOn_coe_iff huSm_cd.continuous.continuousOn).2 fun z hz v hD ↦ ?_
  have hslice_mem : ∀ y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) r,
      ∀ ζ ∈ closedBall (0 : ℂ) 1, z - y + ζ • v ∈ cthickening δ K := by
    intro y hy ζ hζ
    have hzv : z + ζ • v ∈ thickening (δ / 2) K := hD ⟨ζ, hζ, rfl⟩
    rw [mem_thickening_iff] at hzv
    obtain ⟨k, hk, hdist⟩ := hzv
    refine thickening_subset_cthickening δ K (mem_thickening_iff.mpr ⟨k, hk, ?_⟩)
    have h1 : dist (z - y + ζ • v) k ≤ dist (z - y + ζ • v) (z + ζ • v) + dist (z + ζ • v) k :=
      dist_triangle _ _ _
    have h2 : dist (z - y + ζ • v) (z + ζ • v) = ‖y‖ := by
      rw [dist_eq_norm]
      have : z - y + ζ • v - (z + ζ • v) = -y := by abel
      rw [this, norm_neg]
    have h3 : ‖y‖ ≤ r := by simpa [mem_closedBall_zero_iff] using hy
    linarith
  let F : EuclideanSpace ℂ (Fin n) → ℝ → ℝ := fun y θ ↦
    b.normed volume y * g (z - y + circleMap 0 1 θ • v)
  let S : Set (EuclideanSpace ℂ (Fin n) × ℝ) :=
    closedBall (0 : EuclideanSpace ℂ (Fin n)) r ×ˢ Icc (0 : ℝ) (2 * π)
  have hF_cont_on : ContinuousOn (Function.uncurry F) S := by
    have hmap : ContinuousOn (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
        z - p.1 + circleMap 0 1 p.2 • v) S := by fun_prop
    have hmaps : MapsTo (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
        z - p.1 + circleMap 0 1 p.2 • v) S (cthickening δ K) := by
      rintro ⟨y, θ⟩ ⟨hy, _⟩; exact hslice_mem y hy (circleMap 0 1 θ) (by simp)
    have huF : ContinuousOn (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
        b.normed volume p.1 * u (z - p.1 + circleMap 0 1 p.2 • v)) S :=
      (b.continuous_normed.comp continuous_fst).continuousOn.mul
        ((hu_cont.mono hK_sub).comp hmap hmaps)
    exact huF.congr fun p hp ↦ by simp [F, Function.uncurry, hg_eq (hmaps hp)]
  have hS_comp : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) (2 * π))
  have hF_int : Integrable (Function.uncurry F)
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).prod ν) := by
    have hF_ind : Integrable (Set.indicator S (Function.uncurry F))
        ((volume : Measure (EuclideanSpace ℂ (Fin n))).prod ν) :=
      (hF_cont_on.integrableOn_compact hS_comp).integrable_indicator hS_comp.measurableSet
    refine hF_ind.congr ?_
    have hprod_eq : (volume : Measure (EuclideanSpace ℂ (Fin n))).prod ν =
        ((volume : Measure (EuclideanSpace ℂ (Fin n))).prod (volume : Measure ℝ)).restrict
          (univ ×ˢ Ioc (0 : ℝ) (2 * π)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hprod_eq]
    refine ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Ioc) fun p hp ↦ ?_
    by_cases hpS : p ∈ S
    · exact Set.indicator_of_mem hpS _
    · rw [Set.indicator_of_notMem hpS]
      have hy : p.1 ∉ ball (0 : EuclideanSpace ℂ (Fin n)) r := fun hyb ↦
        hpS ⟨ball_subset_closedBall hyb, Ioc_subset_Icc_self hp.2⟩
      simp [F, Function.uncurry, hb_zero p.1 hy]
  have hpoint : ∀ y, b.normed volume y * g (z - y) ≤
      (2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π), F y θ := fun y ↦ by
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℂ (Fin n)) r
    · have hy_cl : y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) r := ball_subset_closedBall hy
      have hsubD : (fun ζ : ℂ ↦ (z - y) + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ Ω := by
        rintro _ ⟨ζ, hζ, rfl⟩; exact hK_sub (hslice_mem y hy_cl ζ hζ)
      have hzmy : z - y ∈ Ω := by simpa using hsubD ⟨0, mem_closedBall_self zero_le_one, rfl⟩
      have hpsh_y := hu_psh.le_circleAverage hu_cont hzmy hsubD
      have hzy_ct : z - y ∈ cthickening δ K := by
        simpa using hslice_mem y hy_cl 0 (mem_closedBall_self zero_le_one)
      have hcircle_eq : b.normed volume y * Real.circleAverage (fun ζ ↦ u (z - y + ζ • v)) 0 1 =
          (2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π), F y θ := by
        rw [Real.circleAverage_def, smul_eq_mul,
          intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
        rw [← mul_assoc, mul_comm (b.normed volume y), mul_assoc, ← integral_const_mul]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
        have hmem := hslice_mem y hy_cl (circleMap 0 1 θ) (by simp)
        simp [F, hg_eq hmem]
      rw [← hcircle_eq, hg_eq hzy_ct]
      exact mul_le_mul_of_nonneg_left hpsh_y (b.nonneg_normed y)
    · simp [F, hb_zero y hy]
  have hLHS_int : Integrable (fun y ↦ b.normed volume y * g (z - y)) volume := by
    have hcont : ContinuousOn (fun y ↦ b.normed volume y * u (z - y))
        (closedBall (0 : EuclideanSpace ℂ (Fin n)) r) := by
      have hmaps : MapsTo (fun y ↦ z - y) (closedBall (0 : EuclideanSpace ℂ (Fin n)) r)
          (cthickening δ K) := fun y hy ↦ by
        simpa using hslice_mem y hy 0 (mem_closedBall_self zero_le_one)
      exact b.continuous_normed.continuousOn.mul
        ((hu_cont.mono hK_sub).comp (continuous_const.sub continuous_id).continuousOn hmaps)
    refine ((hcont.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      isClosed_closedBall.measurableSet).congr (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) r
    · rw [Set.indicator_of_mem hy]
      have hzy : z - y ∈ cthickening δ K := by
        simpa using hslice_mem y hy 0 (mem_closedBall_self zero_le_one)
      simp [hg_eq hzy]
    · rw [Set.indicator_of_notMem hy]
      simp [hb_zero y (fun hb ↦ hy (ball_subset_closedBall hb))]
  have hRHS_int : Integrable (fun y ↦ (2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π), F y θ) volume :=
    (hF_int.integral_prod_left).const_mul (2 * π)⁻¹
  have hle := integral_mono hLHS_int hRHS_int hpoint
  have hswap : ∫ y, (2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π), F y θ =
      Real.circleAverage (fun ζ ↦ uSm (z + ζ • v)) 0 1 := by
    rw [integral_const_mul, MeasureTheory.integral_integral_swap hF_int, Real.circleAverage_def,
      smul_eq_mul, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    simp only [uSm, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, F]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [show z + circleMap 0 1 θ • v - y = z - y + circleMap 0 1 θ • v by abel]
  have huSm_z : uSm z = ∫ y, b.normed volume y * g (z - y) := by
    simp [uSm, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  linarith

/-- Every continuous plurisubharmonic function `u` on an open set `Ω ⊆ ℂⁿ` admits, near any
compact subset `K ⊆ Ω`, an open neighborhood `V` (`K ⊆ V ⊆ Ω`) and a sequence `φ : ℕ → ℂⁿ → ℝ`
of `C³` plurisubharmonic functions on `V` converging locally uniformly to `u` on `V`. -/
theorem exists_c3_psh_tendstoUniformlyOn
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω)
    {K : Set (EuclideanSpace ℂ (Fin n))} (hK : IsCompact K) (hK_sub : K ⊆ Ω) :
    ∃ (V : Set (EuclideanSpace ℂ (Fin n))) (φ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ Ω ∧
      (∀ k, ContDiffOn ℝ 3 (φ k) V ∧ IsPlurisubharmonicOn (fun z ↦ (φ k z : EReal)) V) ∧
      TendstoLocallyUniformlyOn φ u atTop V := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hK.exists_thickening_subset_open hΩ hK_sub
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hct_sub : cthickening δ K ⊆ Ω :=
    (cthickening_subset_thickening' hδ₀_pos (half_lt_self hδ₀_pos) K).trans hδ₀_sub
  let V : Set (EuclideanSpace ℂ (Fin n)) := thickening (δ / 2) K
  have hV_open : IsOpen V := isOpen_thickening
  have hKV : K ⊆ V := self_subset_thickening (half_pos hδ_pos) K
  have hV_sub : V ⊆ Ω :=
    (thickening_mono (half_lt_self hδ_pos).le K).trans
      ((thickening_subset_cthickening δ K).trans hct_sub)
  let ε : ℕ → ℝ := fun k ↦ (δ / 4) / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ div_pos (by positivity) (by positivity)
  have hε_lt : ∀ k, ε k < δ / 2 := fun k ↦ by
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hle : ε k ≤ δ / 4 := div_le_self (by positivity) h1
    linarith
  let uExt : EuclideanSpace ℂ (Fin n) → ℝ := Set.indicator (cthickening δ K) u
  have huExt_int : Integrable uExt volume :=
    ((hu_cont.mono hct_sub).integrableOn_compact hK.cthickening).integrable_indicator
      isClosed_cthickening.measurableSet
  have huExt_eq : EqOn uExt u (cthickening δ K) := fun z hz ↦ Set.indicator_of_mem hz u
  let b : ∀ k, ContDiffBump (0 : EuclideanSpace ℂ (Fin n)) := fun k ↦
    ⟨ε k / 2, ε k, half_pos (hε_pos k), half_lt_self (hε_pos k)⟩
  let φ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ := fun k ↦
    (b k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uExt
  have hmoll : ∀ k, ContDiff ℝ ∞ (φ k) ∧
      IsPlurisubharmonicOn (fun z ↦ (φ k z : EReal)) V ∧
      ∀ z ∈ V, φ k z = ∫ y, (b k).normed volume y * u (z - y) := fun k ↦
    isPlurisubharmonicOn_bump_conv hu_cont hu_psh hK hct_sub huExt_int huExt_eq
      (hε_pos k) (hε_lt k)
  refine ⟨V, φ, hV_open, hKV, hV_sub,
    fun k ↦ ⟨((hmoll k).1.of_le (by simp)).contDiffOn, (hmoll k).2.1⟩, ?_⟩
  refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have hu_uc : UniformContinuousOn u (cthickening δ K) :=
    hK.cthickening.uniformContinuousOn_of_continuous (hu_cont.mono hct_sub)
  obtain ⟨r, hr_pos, hr_uc⟩ := Metric.uniformContinuousOn_iff.mp hu_uc (η / 2) (half_pos hη)
  have htend_ε : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  filter_upwards [htend_ε (Iio_mem_nhds hr_pos)] with k hk z hz
  have hz_ct : z ∈ cthickening δ K :=
    (thickening_mono (half_lt_self hδ_pos).le K).trans (thickening_subset_cthickening δ K) hz
  have hshift_ct : ∀ y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) (ε k),
      z - y ∈ cthickening δ K := fun y hy ↦ by
    rw [mem_thickening_iff] at hz
    obtain ⟨x₀, hx₀, hzx₀⟩ := hz
    refine thickening_subset_cthickening δ K (mem_thickening_iff.mpr ⟨x₀, hx₀, ?_⟩)
    have h1 : dist (z - y) x₀ ≤ dist (z - y) z + dist z x₀ := dist_triangle _ _ _
    have h2 : dist (z - y) z = ‖y‖ := by simp
    have h3 : ‖y‖ ≤ ε k := by simpa [mem_closedBall_zero_iff] using hy
    linarith [hε_lt k]
  have hdiff : φ k z - u z = ∫ y, (b k).normed volume y * (u (z - y) - u z) := by
    rw [(hmoll k).2.2 z hz]
    have hconst : u z = ∫ y, (b k).normed volume y * u z := by
      rw [integral_mul_const, (b k).integral_normed, one_mul]
    conv_lhs => rw [hconst]
    rw [← integral_sub]
    · exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    · have hcont : ContinuousOn (fun y ↦ (b k).normed volume y * u (z - y))
          (closedBall (0 : EuclideanSpace ℂ (Fin n)) (ε k)) :=
        (b k).continuous_normed.continuousOn.mul
          ((hu_cont.mono hct_sub).comp (continuous_const.sub continuous_id).continuousOn hshift_ct)
      refine ((hcont.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
        isClosed_closedBall.measurableSet).congr (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) (ε k)
      · exact Set.indicator_of_mem hy _
      · rw [Set.indicator_of_notMem hy]
        have h0 : (b k).normed volume y = 0 := by
          by_contra hne
          exact hy (ball_subset_closedBall ((b k).support_normed_eq (μ := volume) ▸
            Function.mem_support.mpr hne))
        simp [h0]
    · exact (b k).integrable_normed.mul_const (u z)
  rw [Real.dist_eq, abs_sub_comm, ← Real.norm_eq_abs, hdiff]
  have hbound : ‖∫ y, (b k).normed volume y * (u (z - y) - u z)‖ ≤ η / 2 := by
    calc ‖∫ y, (b k).normed volume y * (u (z - y) - u z)‖
        ≤ ∫ y, ‖(b k).normed volume y * (u (z - y) - u z)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, (b k).normed volume y * (η / 2) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((b k).integrable_normed.mul_const (η / 2)) (Eventually.of_forall fun y ↦ ?_)
          by_cases hy : y ∈ ball (0 : EuclideanSpace ℂ (Fin n)) (ε k)
          · dsimp only
            rw [norm_mul, Real.norm_of_nonneg ((b k).nonneg_normed y)]
            refine mul_le_mul_of_nonneg_left ?_ ((b k).nonneg_normed y)
            have hdist : dist (z - y) z < r := by
              have hny : ‖y‖ < ε k := by simpa [mem_ball_zero_iff] using hy
              simpa using hny.trans hk
            exact (hr_uc (z - y) (hshift_ct y (ball_subset_closedBall hy)) z hz_ct hdist).le
          · have h0 : (b k).normed volume y = 0 := by
              by_contra hne
              exact hy ((b k).support_normed_eq (μ := volume) ▸ Function.mem_support.mpr hne)
            dsimp only; simp [h0]
      _ = η / 2 := by rw [integral_mul_const, (b k).integral_normed, one_mul]
  linarith

private def secondFDerivToComplexHessian (n : ℕ)
    (B : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ) : ℝ :=
  (Matrix.of fun i j : Fin n ↦
    (((B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        B (I • EuclideanSpace.single i 1) (I • EuclideanSpace.single j 1)) / 4 : ℝ) : ℂ) +
      (((B (I • EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        B (EuclideanSpace.single i 1) (I • EuclideanSpace.single j 1)) / 4 : ℝ) : ℂ) * I).det.re

private lemma secondFDerivToComplexHessian_continuous (n : ℕ) :
    Continuous (secondFDerivToComplexHessian n) := by
  let entry (i j : Fin n)
      (B : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ) : ℂ :=
    (((B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        B (I • EuclideanSpace.single i 1) (I • EuclideanSpace.single j 1)) / 4 : ℝ) : ℂ) +
      (((B (I • EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        B (EuclideanSpace.single i 1) (I • EuclideanSpace.single j 1)) / 4 : ℝ) : ℂ) * I
  have heval (u v : EuclideanSpace ℂ (Fin n)) :
      Continuous (fun B : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ ↦
        B u v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ) u).continuous
  have hentry (i j : Fin n) : Continuous (entry i j) :=
    (Complex.continuous_ofReal.comp
      (((heval _ _).add (heval _ _)).div_const 4)).add
      ((Complex.continuous_ofReal.comp
        (((heval _ _).sub (heval _ _)).div_const 4)).mul continuous_const)
  exact Complex.continuous_re.comp (continuous_id.matrix_det.comp (continuous_pi fun i ↦
    continuous_pi fun j ↦ hentry i j))

private lemma complexHessianOp_eq_secondFDerivToComplexHessian (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    complexHessianOp n φ z = secondFDerivToComplexHessian n (fderiv ℝ (fderiv ℝ φ) z) := by
  rw [complexHessianOp_def, hermitianElemSymm_self]
  congr 2
  ext i j
  apply Complex.ext <;>
    simp [leviMatrix_apply, TauCeti.re_leviForm_apply, TauCeti.im_leviForm_apply]

/-- Every `C²` plurisubharmonic function `φ` on an open set `U ⊆ ℂⁿ` can be approximated on any
compact subset `K ⊆ U` simultaneously in `C⁰` and in the complex Monge–Ampère density
`complexHessianOp n` within any `ε > 0` by a `C³` plurisubharmonic function `ψ` on an open
neighborhood `V` (`K ⊆ V ⊆ U`). -/
theorem exists_c3_psh_near_c2 {U K : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hφ_c2 : ContDiffOn ℝ 2 φ U)
    (hφ_psh : IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Set (EuclideanSpace ℂ (Fin n))) (ψ : EuclideanSpace ℂ (Fin n) → ℝ),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      ContDiffOn ℝ 3 ψ V ∧ IsPlurisubharmonicOn (fun z ↦ (ψ z : EReal)) V ∧
      (∀ z ∈ K, |ψ z - φ z| < ε) ∧
      (∀ z ∈ K, |complexHessianOp n ψ z - complexHessianOp n φ z| < ε) := by
  classical
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hK.exists_thickening_subset_open hU hKU
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hct_sub : cthickening δ K ⊆ U :=
    (cthickening_subset_thickening' hδ₀_pos (half_lt_self hδ₀_pos) K).trans hδ₀_sub
  obtain ⟨η, hη_cd, _, hη_one, hη_cpt, hη_ts⟩ :=
    hK.cthickening.exists_contDiff_cutoff hU hct_sub
  let φExt : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ if z ∈ U then η z * φ z else 0
  have hφExt_eq : φExt = fun z ↦ η z • φ z := funext fun z ↦ by
    by_cases hz : z ∈ U
    · simp [φExt, hz]
    · have h0 : η z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hη_ts h)
      simp [φExt, hz, h0]
  have hφExt_c2 : ContDiff ℝ 2 φExt := by
    rw [hφExt_eq]
    exact hφ_c2.contDiff_smul_of_tsupport_subset hU ((hη_cd.of_le (by simp)).contDiffOn) hη_ts
  have hφExt_cpt : HasCompactSupport φExt := by
    rw [hφExt_eq]
    exact hη_cpt.smul_right
  have hφExt_int : Integrable φExt volume :=
    hφExt_c2.continuous.integrable_of_hasCompactSupport hφExt_cpt
  have hφExt_eqOn : EqOn φExt φ (cthickening δ K) := fun z hz ↦ by
    have hzU : z ∈ U := hct_sub hz
    have hηz : η z = 1 := interior_subset (hη_one hz)
    simp [φExt, hzU, hηz]
  have hφExt_ev : ∀ z ∈ K, φExt =ᶠ[𝓝 z] φ := fun z hz ↦ by
    have hmem : cthickening δ K ∈ 𝓝 z :=
      mem_of_superset (Metric.ball_mem_nhds z hδ_pos)
        (fun w hw ↦ thickening_subset_cthickening δ K
          (mem_thickening_iff.mpr ⟨z, hz, mem_ball.mp hw⟩))
    exact eventually_of_mem hmem fun _ hw ↦ hφExt_eqOn hw
  have hφExt_hess_eq : ∀ z ∈ K, complexHessianOp n φExt z = complexHessianOp n φ z :=
    fun z hz ↦ complexHessianOp_congr_of_eventuallyEq n (hφExt_ev z hz)
  let D2 : EuclideanSpace ℂ (Fin n) →
      (EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ) :=
    fderiv ℝ (fderiv ℝ φExt)
  have hD2_cont : Continuous D2 := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ φExt) := hφExt_c2.fderiv_right (by norm_num)
    exact h1.continuous_fderiv one_ne_zero
  have hD2_cpt : HasCompactSupport D2 := (hφExt_cpt.fderiv ℝ).fderiv ℝ
  obtain ⟨M₀, hM₀⟩ := hD2_cont.norm.bddAbove_range_of_hasCompactSupport hD2_cpt.norm
  let M : ℝ := max 0 M₀
  have hM_bound : ∀ z, ‖D2 z‖ ≤ M := fun z ↦ (hM₀ ⟨z, rfl⟩).trans (le_max_right 0 M₀)
  let S : Set (EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ) :=
    closedBall 0 (M + 1)
  have hS_comp : IsCompact S := isCompact_closedBall _ _
  have hΦ_uc : UniformContinuousOn (secondFDerivToComplexHessian n) S :=
    hS_comp.uniformContinuousOn_of_continuous
      (secondFDerivToComplexHessian_continuous n).continuousOn
  obtain ⟨δ₂, hδ₂_pos, hδ₂_uc⟩ := Metric.uniformContinuousOn_iff.mp hΦ_uc ε hε
  let η₂ : ℝ := min (1 / 2) (δ₂ / 2)
  have hη₂_pos : 0 < η₂ := lt_min (by norm_num) (half_pos hδ₂_pos)
  have hφExt_uc : UniformContinuous φExt :=
    hφExt_c2.continuous.uniformContinuous_of_tendsto_cocompact hφExt_cpt.is_zero_at_infty
  have hD2_uc : UniformContinuous D2 :=
    hD2_cont.uniformContinuous_of_tendsto_cocompact hD2_cpt.is_zero_at_infty
  obtain ⟨r₁, hr₁_pos, hr₁_uc⟩ := Metric.uniformContinuous_iff.mp hφExt_uc (ε / 2) (half_pos hε)
  obtain ⟨r₂, hr₂_pos, hr₂_uc⟩ := Metric.uniformContinuous_iff.mp hD2_uc η₂ hη₂_pos
  let r : ℝ := min (δ / 4) (min r₁ r₂)
  have hr_pos : 0 < r := lt_min (by positivity) (lt_min hr₁_pos hr₂_pos)
  have hr_lt : r < δ / 2 := (min_le_left _ _).trans_lt (by linarith)
  let V : Set (EuclideanSpace ℂ (Fin n)) := thickening (δ / 2) K
  have hV_open : IsOpen V := isOpen_thickening
  have hKV : K ⊆ V := self_subset_thickening (half_pos hδ_pos) K
  have hV_sub : V ⊆ U := (thickening_subset_cthickening (δ / 2) K).trans
    ((cthickening_mono (by linarith) K).trans hct_sub)
  let b : ContDiffBump (0 : EuclideanSpace ℂ (Fin n)) :=
    ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  let ψ : EuclideanSpace ℂ (Fin n) → ℝ :=
    b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φExt
  obtain ⟨hψ_cd, hψ_psh, _⟩ :=
    isPlurisubharmonicOn_bump_conv hφ_c2.continuousOn hφ_psh hK hct_sub hφExt_int hφExt_eqOn
      hr_pos hr_lt
  have hD2_eq : ∀ z, fderiv ℝ (fderiv ℝ ψ) z =
      (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D2) z := by
    let E := EuclideanSpace ℂ (Fin n)
    let L₀ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    have hL₂ : (L₀.precompR E).precompR E = (ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) := by
      refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun B ↦
        ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
      simp [L₀]
    have hfd1 : fderiv ℝ ψ = b.normed volume ⋆[L₀.precompR E, volume] fderiv ℝ φExt := by
      funext x
      exact (hφExt_cpt.hasFDerivAt_convolution_right L₀ b.integrable_normed.locallyIntegrable
        (hφExt_c2.of_le (by norm_num)) x).fderiv
    intro z
    rw [hfd1, ← hL₂]
    exact ((hφExt_cpt.fderiv ℝ).hasFDerivAt_convolution_right (L₀.precompR E)
      b.integrable_normed.locallyIntegrable (hφExt_c2.fderiv_right (by norm_num)) z).fderiv
  refine ⟨V, ψ, hV_open, hKV, hV_sub, (hψ_cd.of_le (by simp)).contDiffOn, hψ_psh, ?_, ?_⟩
  · intro z hz
    have hball : ∀ x ∈ ball z b.rOut, dist (φExt x) (φExt z) ≤ ε / 2 := fun x hx ↦
      (hr₁_uc ((mem_ball.mp hx).trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le
    have hdist := b.dist_normed_convolution_le (μ := volume)
      hφExt_c2.continuous.aestronglyMeasurable hball
    change dist (ψ z) (φExt z) ≤ ε / 2 at hdist
    have hz_ct : z ∈ cthickening δ K :=
      thickening_subset_cthickening δ K (self_subset_thickening hδ_pos K hz)
    rw [Real.dist_eq, hφExt_eqOn hz_ct] at hdist
    exact hdist.trans_lt (half_lt_self hε)
  · intro z hz
    have hball : ∀ x ∈ ball z b.rOut, dist (D2 x) (D2 z) ≤ η₂ := fun x hx ↦
      (hr₂_uc ((mem_ball.mp hx).trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le
    have hdist := b.dist_normed_convolution_le (μ := volume) hD2_cont.aestronglyMeasurable hball
    rw [← hD2_eq z] at hdist
    have hD2_S : D2 z ∈ S := by
      simpa [S, mem_closedBall_zero_iff] using (hM_bound z).trans (by linarith)
    have hψ_S : fderiv ℝ (fderiv ℝ ψ) z ∈ S := by
      have htri : ‖fderiv ℝ (fderiv ℝ ψ) z‖ ≤ ‖fderiv ℝ (fderiv ℝ ψ) z - D2 z‖ + ‖D2 z‖ :=
        calc ‖fderiv ℝ (fderiv ℝ ψ) z‖
            = ‖(fderiv ℝ (fderiv ℝ ψ) z - D2 z) + D2 z‖ := by rw [sub_add_cancel]
          _ ≤ ‖fderiv ℝ (fderiv ℝ ψ) z - D2 z‖ + ‖D2 z‖ := norm_add_le _ _
      have hd : ‖fderiv ℝ (fderiv ℝ ψ) z - D2 z‖ ≤ 1 / 2 := by
        rw [dist_eq_norm] at hdist
        exact hdist.trans (min_le_left _ _)
      simpa [S, mem_closedBall_zero_iff] using htri.trans (by linarith [hM_bound z])
    have hlt : dist (fderiv ℝ (fderiv ℝ ψ) z) (D2 z) < δ₂ :=
      hdist.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₂_pos))
    have hres := hδ₂_uc (fderiv ℝ (fderiv ℝ ψ) z) hψ_S (D2 z) hD2_S hlt
    rw [Real.dist_eq, ← complexHessianOp_eq_secondFDerivToComplexHessian ψ z,
      ← complexHessianOp_eq_secondFDerivToComplexHessian φExt z, hφExt_hess_eq z hz] at hres
    exact hres

end PlurisubharmonicMollification

section ChernLevineNirenberg

variable {n : ℕ}

/-- Any compactly supported `C²` real function `η` on `ℂⁿ` has uniformly bounded Levi matrix in the
Hermitian Loewner order: `∃ C ≥ 0, -C I ≤ L_η(z) ≤ C I` everywhere. -/
theorem leviMatrix_posSemidef_bounds_of_contDiff_hasCompactSupport
    {η : EuclideanSpace ℂ (Fin n) → ℝ} (hη_cd : ContDiff ℝ 2 η)
    (hη_cpt : HasCompactSupport η) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : EuclideanSpace ℂ (Fin n),
        ((C : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - leviMatrix η z).PosSemidef ∧
        ((C : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + leviMatrix η z).PosSemidef := by
  let D2 := fderiv ℝ (fderiv ℝ η)
  have hD2_cont : Continuous D2 :=
    (hη_cd.fderiv_right (by norm_num)).continuous_fderiv one_ne_zero
  have hD2_cpt : HasCompactSupport D2 := (hη_cpt.fderiv ℝ).fderiv ℝ
  obtain ⟨M₀, hM₀⟩ := hD2_cont.norm.bddAbove_range_of_hasCompactSupport hD2_cpt.norm
  let C : ℝ := max 0 (M₀ / 2)
  refine ⟨C, le_max_left _ _, fun z ↦ ?_⟩
  have hη_at : ContDiffAt ℝ 2 η z := hη_cd.contDiffAt
  have hH : (leviMatrix η z).IsHermitian := isHermitian_leviMatrix hη_at
  have h1H : ((C : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      RCLike.star_def, map_mul, Complex.conj_ofReal]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hbound : ∀ v : EuclideanSpace ℂ (Fin n),
      |(TauCeti.leviForm η z v v).re| ≤ C * ‖v‖ ^ 2 := fun v ↦ by
    have h1 := ContinuousLinearMap.abs_re_leviForm_toBilinForm_apply_self_le (D2 z) v
    rw [← TauCeti.leviForm_def] at h1
    have hM : ‖D2 z‖ ≤ 2 * C := by
      have : ‖D2 z‖ ≤ M₀ := hM₀ ⟨z, rfl⟩
      linarith [le_max_right 0 (M₀ / 2)]
    calc |(TauCeti.leviForm η z v v).re|
        ≤ ‖D2 z‖ * ‖v‖ ^ 2 / 2 := h1
      _ ≤ (2 * C) * ‖v‖ ^ 2 / 2 := by gcongr
      _ = C * ‖v‖ ^ 2 := by ring
  have hdot1 : ∀ x : Fin n → ℂ,
      star x ⬝ᵥ (((C : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x) =
        ((C * ‖WithLp.toLp 2 x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    have h := dotProduct_leviMatrix_mulVec (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2) z x x
    rw [leviMatrix_norm_sq, TauCeti.leviForm_norm_sq, innerₛₗ_apply_apply,
      inner_self_eq_norm_sq_to_K] at h
    rw [Matrix.smul_mulVec, dotProduct_smul, h, smul_eq_mul]
    push_cast; rfl
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨h1H.sub hH, fun x ↦ ?_⟩,
    Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨h1H.add hH, fun x ↦ ?_⟩⟩
  · let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 x
    rw [Matrix.sub_mulVec, dotProduct_sub, hdot1 x, dotProduct_leviMatrix_mulVec, Complex.le_def]
    have him := TauCeti.leviForm_apply_self hη_at w
    have hre := (abs_le.mp (hbound w)).2
    refine ⟨by simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re]; linarith, ?_⟩
    simp only [Complex.zero_im, Complex.sub_im, Complex.ofReal_im]
    rw [him]
    simp
  · let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 x
    rw [Matrix.add_mulVec, dotProduct_add, hdot1 x, dotProduct_leviMatrix_mulVec, Complex.le_def]
    have him := TauCeti.leviForm_apply_self hη_at w
    have hre := (abs_le.mp (hbound w)).1
    refine ⟨by simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re]; linarith, ?_⟩
    simp only [Complex.zero_im, Complex.add_im, Complex.ofReal_im]
    rw [him]
    simp

private lemma continuousOn_leviMatrix_apply {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {φ : EuclideanSpace ℂ (Fin n) → ℝ} (hφ : ContDiffOn ℝ 2 φ U) (i j : Fin n) :
    ContinuousOn (fun z ↦ leviMatrix φ z i j) U := by
  have hcont2 := (hφ.fderiv_of_isOpen hU (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl
  have heval (a b : EuclideanSpace ℂ (Fin n)) :
      ContinuousOn (fun z ↦ fderiv ℝ (fderiv ℝ φ) z a b) U :=
    ((ContinuousLinearMap.apply ℝ ℝ b).continuous.comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ) a).continuous
      ).comp_continuousOn hcont2
  have heq : (fun z ↦ leviMatrix φ z i j) = fun z ↦
      (((fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (fderiv ℝ φ) z (I • EuclideanSpace.single i 1)
          (I • EuclideanSpace.single j 1)) / 4 : ℝ) : ℂ) +
      (((fderiv ℝ (fderiv ℝ φ) z (I • EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.single i 1)
          (I • EuclideanSpace.single j 1)) / 4 : ℝ) : ℂ) * I := by
    ext z; apply Complex.ext <;>
      simp [leviMatrix_apply, TauCeti.re_leviForm_apply, TauCeti.im_leviForm_apply]
  rw [heq]
  exact (Complex.continuous_ofReal.comp_continuousOn
      (((heval _ _).add (heval _ _)).div_const 4)).add
    ((Complex.continuous_ofReal.comp_continuousOn
      (((heval _ _).sub (heval _ _)).div_const 4)).mul continuousOn_const)

/-- Continuity on open `U ⊆ ℂⁿ` of the polarized Levi determinant
`z ↦ polarizedDet (leviMatrix v z)` when `v r ∈ C²(U)` for all `r : Fin n`. -/
theorem continuousOn_polarizedDet_leviMatrix {U : Set (EuclideanSpace ℂ (Fin n))}
    (hU : IsOpen U) {v : Fin n → EuclideanSpace ℂ (Fin n) → ℝ}
    (hv : ∀ r, ContDiffOn ℝ 2 (v r) U) :
    ContinuousOn (fun z ↦ polarizedDet (fun r ↦ leviMatrix (v r) z)) U := by
  have hsum : ∀ {ι : Type} (s : Finset ι) (F : ι → EuclideanSpace ℂ (Fin n) → ℂ),
      (∀ i ∈ s, ContinuousOn (F i) U) → ContinuousOn (fun z ↦ ∑ i ∈ s, F i z) U := by
    intro ι s F hF
    rw [show (fun z ↦ ∑ i ∈ s, F i z) = ∑ i ∈ s, F i from funext fun z ↦ by simp]
    exact Finset.sum_induction F (fun g ↦ ContinuousOn g U) (fun _ _ ha hb ↦ ha.add hb)
      (show ContinuousOn (0 : EuclideanSpace ℂ (Fin n) → ℂ) U from continuousOn_const) hF
  have hprod : ∀ {ι : Type} (s : Finset ι) (F : ι → EuclideanSpace ℂ (Fin n) → ℂ),
      (∀ i ∈ s, ContinuousOn (F i) U) → ContinuousOn (fun z ↦ ∏ i ∈ s, F i z) U := by
    intro ι s F hF
    rw [show (fun z ↦ ∏ i ∈ s, F i z) = ∏ i ∈ s, F i from funext fun z ↦ by simp]
    exact Finset.prod_induction F (fun g ↦ ContinuousOn g U) (fun _ _ ha hb ↦ ha.mul hb)
      (show ContinuousOn (1 : EuclideanSpace ℂ (Fin n) → ℂ) U from continuousOn_const) hF
  simp only [polarizedDet_def]
  refine hsum Finset.univ _ fun σ _ ↦ hsum Finset.univ _ fun τ _ ↦ ?_
  refine continuousOn_const.mul (hprod Finset.univ _ fun r _ ↦ ?_)
  exact continuousOn_leviMatrix_apply hU (hv r) (σ r) (τ r)

private lemma integrableOn_of_continuousOn_support_subset {F : Type*} [NormedAddCommGroup F]
    {U K : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {g : EuclideanSpace ℂ (Fin n) → F} (hg : ContinuousOn g U)
    (hsupp : ∀ z ∉ K, g z = 0) : IntegrableOn g U volume := by
  have hind : Integrable (Set.indicator K g) volume :=
    ((hg.mono hKU).integrableOn_compact hK).integrable_indicator hK.measurableSet
  refine hind.integrableOn.congr_fun (fun z _ ↦ ?_) hU.measurableSet
  by_cases hz : z ∈ K
  · exact Set.indicator_of_mem hz g
  · rw [Set.indicator_of_notMem hz, hsupp z hz]

private lemma sSup_abs_image_nonneg {f : EuclideanSpace ℂ (Fin n) → ℝ}
    {L : Set (EuclideanSpace ℂ (Fin n))} (hL : IsCompact L) (hf : ContinuousOn f L) :
    0 ≤ sSup ((fun z ↦ |f z|) '' L) := by
  rcases L.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  · exact (abs_nonneg (f z₀)).trans
      (le_csSup (hL.image_of_continuousOn hf.abs).bddAbove (mem_image_of_mem _ hz₀))

private lemma leviMatrix_eq_zero_of_notMem_tsupport {η : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∉ tsupport η) : leviMatrix η z = 0 := by
  have h0 : η =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
  ext i j
  rw [leviMatrix_apply, TauCeti.leviForm_congr_of_eventuallyEq h0]
  apply Complex.ext <;> simp [TauCeti.re_leviForm_apply, TauCeti.im_leviForm_apply]

private lemma exists_cln_bound_polarizedDet_aux :
    ∀ (k : ℕ) {U K L : Set (EuclideanSpace ℂ (Fin n))},
      IsOpen U → IsCompact K → IsCompact L → K ⊆ interior L → L ⊆ U →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (S : Finset (Fin n)), S.card ≤ k →
          ∀ (v : Fin n → EuclideanSpace ℂ (Fin n) → ℝ),
            (∀ r ∈ S, ContDiffOn ℝ 3 (v r) U ∧
              IsPlurisubharmonicOn (fun z ↦ (v r z : EReal)) U) →
            (∀ r, r ∉ S → ∀ z, v r z = ‖z‖ ^ 2) →
            ∫ z in K, (polarizedDet (fun r ↦ leviMatrix (v r) z)).re ∂volume ≤
              C * ∏ r ∈ S, sSup ((fun z ↦ |v r z|) '' L)
  | 0, _U, K, _L, _hU, hK, _hL, _hKL, _hLU => by
    refine ⟨(Nat.factorial n : ℝ) * volume.real K, mul_nonneg (Nat.cast_nonneg _)
      MeasureTheory.measureReal_nonneg, fun S hS v _ hv_out ↦ ?_⟩
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    subst hS_empty
    have hdet : ∀ z, (polarizedDet (fun r ↦ leviMatrix (v r) z)).re = (Nat.factorial n : ℝ) :=
      fun z ↦ by
        have hlev : (fun r ↦ leviMatrix (v r) z) = fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℂ) := by
          ext r i j
          rw [show v r = fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2 from
            funext (hv_out r (Finset.notMem_empty r)), leviMatrix_norm_sq]
        rw [hlev, polarizedDet_one]; simp
    simp_rw [hdet]
    rw [setIntegral_const, smul_eq_mul, Finset.prod_empty, mul_one, mul_comm]
  | k + 1, U, K, L, hU, hK, hL, hKL, hLU => by
    by_cases hKe : K = ∅
    · subst hKe; exact ⟨0, le_rfl, fun _ _ _ _ _ ↦ by simp⟩
    obtain ⟨η, hη_cd, hη_range, hη_one, hη_cpt, hη_ts⟩ :=
      hK.exists_contDiff_cutoff isOpen_interior hKL
    let K' : Set (EuclideanSpace ℂ (Fin n)) := tsupport η
    have hK'_comp : IsCompact K' := hη_cpt
    have hK'_intL : K' ⊆ interior L := hη_ts
    have hK'_U : K' ⊆ U := hK'_intL.trans (interior_subset.trans hLU)
    have hKK' : K ⊆ K' := fun z hz ↦ subset_tsupport η (by
      have h1 : η z = 1 := interior_subset (hη_one hz)
      simp [Function.mem_support, h1])
    obtain ⟨C', hC'_nn, ih⟩ :=
      exists_cln_bound_polarizedDet_aux k hU hK'_comp hL hK'_intL hLU
    obtain ⟨C_η, hC_η_nn, hη_psd⟩ :=
      leviMatrix_posSemidef_bounds_of_contDiff_hasCompactSupport
        (hη_cd.of_le (by norm_num)) hη_cpt
    refine ⟨max C' (C_η * C'), le_max_of_le_left hC'_nn, fun S hS v hv_in hv_out ↦ ?_⟩
    have hv_c3 : ∀ r, ContDiffOn ℝ 3 (v r) U := fun r ↦ by
      by_cases hr : r ∈ S
      · exact (hv_in r hr).1
      · rw [show v r = fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2 from funext (hv_out r hr)]
        exact (contDiff_norm_sq ℂ).contDiffOn
    have hv_c2 : ∀ r, ContDiffOn ℝ 2 (v r) U := fun r ↦ (hv_c3 r).of_le (by norm_num)
    have hv_psd : ∀ r, ∀ z ∈ U, (leviMatrix (v r) z).PosSemidef := fun r z hz ↦ by
      by_cases hr : r ∈ S
      · exact posSemidef_leviMatrix_of_isPlurisubharmonicOn hU (hv_c2 r) (hv_in r hr).2 hz
      · rw [show v r = fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2 from funext (hv_out r hr),
          leviMatrix_norm_sq]
        exact Matrix.PosSemidef.one
    have hdet_nn : ∀ z ∈ U, 0 ≤ (polarizedDet (fun r ↦ leviMatrix (v r) z)).re := fun z hz ↦
      polarizedDet_re_nonneg_of_posSemidef fun r ↦ hv_psd r z hz
    have hsupp_nonneg : 0 ≤ ∏ r ∈ S, sSup ((fun z ↦ |v r z|) '' L) :=
      Finset.prod_nonneg fun r _ ↦ sSup_abs_image_nonneg hL (((hv_c2 r).continuousOn).mono hLU)
    have hdet_cont : ContinuousOn (fun z ↦ polarizedDet (fun r ↦ leviMatrix (v r) z)) U :=
      continuousOn_polarizedDet_leviMatrix hU hv_c2
    by_cases hSk : S.card ≤ k
    · have h1 : ∫ z in K, (polarizedDet (fun r ↦ leviMatrix (v r) z)).re ∂volume ≤
          ∫ z in K', (polarizedDet (fun r ↦ leviMatrix (v r) z)).re ∂volume :=
        setIntegral_mono_set
          ((Complex.continuous_re.comp_continuousOn (hdet_cont.mono hK'_U)).integrableOn_compact
            hK'_comp)
          (ae_restrict_of_forall_mem hK'_comp.measurableSet fun z hz ↦ hdet_nn z (hK'_U hz))
          (Eventually.of_forall fun _ hz ↦ hKK' hz)
      exact h1.trans ((ih S hSk v hv_in hv_out).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hsupp_nonneg))
    · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨r₀, hr₀⟩ := hSne
      have hSerase : (S.erase r₀).card ≤ k := by
        have := Finset.card_erase_lt_of_mem hr₀; omega
      let v' : Fin n → EuclideanSpace ℂ (Fin n) → ℝ :=
        Function.update v r₀ (fun w ↦ ‖w‖ ^ 2)
      have hv'_in : ∀ r ∈ S.erase r₀, ContDiffOn ℝ 3 (v' r) U ∧
          IsPlurisubharmonicOn (fun z ↦ (v' r z : EReal)) U := fun r hr ↦ by
        dsimp only [v']
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
        exact hv_in r (Finset.mem_of_mem_erase hr)
      have hv'_out : ∀ r, r ∉ S.erase r₀ → ∀ z, v' r z = ‖z‖ ^ 2 := fun r hr z ↦ by
        dsimp only [v']
        by_cases hrr : r = r₀
        · subst hrr; simp
        · rw [Function.update_of_ne hrr]
          exact hv_out r (fun hrS ↦ hr (Finset.mem_erase.mpr ⟨hrr, hrS⟩)) z
      have hη_nn : ∀ z, 0 ≤ η z := fun z ↦ (hη_range (mem_range_self z)).1
      have hint_η : IntegrableOn
          (fun z ↦ η z * (polarizedDet (fun r ↦ leviMatrix (v r) z)).re) U volume :=
        integrableOn_of_continuousOn_support_subset hU hK'_comp hK'_U
          (hη_cd.continuous.continuousOn.mul (Complex.continuous_re.comp_continuousOn hdet_cont))
          fun z hz ↦ by rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      have hstep1 : ∫ z in K, (polarizedDet (fun r ↦ leviMatrix (v r) z)).re ∂volume ≤
          ∫ z in U, η z * (polarizedDet (fun r ↦ leviMatrix (v r) z)).re ∂volume := by
        calc ∫ z in K, (polarizedDet (fun r ↦ leviMatrix (v r) z)).re ∂volume
            = ∫ z in K, η z * (polarizedDet (fun r ↦ leviMatrix (v r) z)).re ∂volume := by
              refine setIntegral_congr_fun hK.measurableSet fun z hz ↦ ?_
              rw [show η z = 1 from interior_subset (hη_one hz), one_mul]
          _ ≤ ∫ z in U, η z * (polarizedDet (fun r ↦ leviMatrix (v r) z)).re ∂volume :=
              setIntegral_mono_set hint_η (ae_restrict_of_forall_mem hU.measurableSet
                fun z hz ↦ mul_nonneg (hη_nn z) (hdet_nn z hz))
                (Eventually.of_forall fun _ hz ↦ hK'_U (hKK' hz))
      have hint_ηC : IntegrableOn
          (fun z ↦ (η z : ℂ) * polarizedDet (fun r ↦ leviMatrix (v r) z)) U volume :=
        integrableOn_of_continuousOn_support_subset hU hK'_comp hK'_U
          ((Complex.continuous_ofReal.comp hη_cd.continuous).continuousOn.mul hdet_cont)
          fun z hz ↦ by rw [image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero, zero_mul]
      have hswap_C := integral_polarizedDet_leviMatrix_eq_swap hU r₀ (hv_c2 r₀)
        (fun r _ ↦ hv_c3 r) (hη_cd.of_le (by norm_num)) hη_cpt
        (hη_ts.trans (interior_subset.trans hLU))
      have hint_swapC : IntegrableOn (fun z ↦ (v r₀ z : ℂ) *
          polarizedDet (Function.update (fun r ↦ leviMatrix (v r) z) r₀ (leviMatrix η z)))
          U volume := by
        refine integrableOn_of_continuousOn_support_subset hU hK'_comp hK'_U ?_ fun z hz ↦ by
          rw [leviMatrix_eq_zero_of_notMem_tsupport hz, polarizedDet_update_zero, mul_zero]
        refine (Complex.continuous_ofReal.comp_continuousOn (hv_c2 r₀).continuousOn).mul ?_
        have heq : (fun z ↦ polarizedDet
            (Function.update (fun r ↦ leviMatrix (v r) z) r₀ (leviMatrix η z))) =
            fun z ↦ polarizedDet (fun r ↦ leviMatrix (Function.update v r₀ η r) z) := by
          ext z; congr 1; ext r i j
          by_cases hrr : r = r₀ <;> simp [hrr]
        rw [heq]
        exact continuousOn_polarizedDet_leviMatrix hU fun r ↦ by
          by_cases hrr : r = r₀
          · subst hrr; simpa using (hη_cd.of_le (by norm_num)).contDiffOn
          · simpa [hrr] using hv_c2 r
      have hre_eq : ∫ z in U, η z * (polarizedDet (fun r ↦ leviMatrix (v r) z)).re ∂volume =
          ∫ z in K', v r₀ z *
            (polarizedDet (Function.update (fun r ↦ leviMatrix (v r) z) r₀
              (leviMatrix η z))).re ∂volume := by
        have h1 : ∫ z in U, η z * (polarizedDet (fun r ↦ leviMatrix (v r) z)).re ∂volume =
            (∫ z in U, (η z : ℂ) * polarizedDet (fun r ↦ leviMatrix (v r) z) ∂volume).re := by
          have hre := integral_re hint_ηC
          simp only [RCLike.re_to_complex] at hre
          rw [← hre]
          exact setIntegral_congr_fun hU.measurableSet
            fun z _ ↦ by simp only [Complex.re_ofReal_mul]
        have h2 : (∫ z in U, (v r₀ z : ℂ) *
              polarizedDet (Function.update (fun r ↦ leviMatrix (v r) z) r₀
                (leviMatrix η z)) ∂volume).re =
            ∫ z in U, v r₀ z *
              (polarizedDet (Function.update (fun r ↦ leviMatrix (v r) z) r₀
                (leviMatrix η z))).re ∂volume := by
          have hre := integral_re hint_swapC
          simp only [RCLike.re_to_complex] at hre
          rw [← hre]
          exact setIntegral_congr_fun hU.measurableSet
            fun z _ ↦ by simp only [Complex.re_ofReal_mul]
        rw [h1, hswap_C, h2]
        exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          (f := fun z ↦ v r₀ z * (polarizedDet (Function.update (fun r ↦ leviMatrix (v r) z) r₀
            (leviMatrix η z))).re)
          hU.measurableSet.nullMeasurableSet hK'_U
          (Eventually.of_forall fun z ⟨_, hzK'⟩ ↦ by
            rw [leviMatrix_eq_zero_of_notMem_tsupport hzK', polarizedDet_update_zero,
              Complex.zero_re, mul_zero])
      let S₀ := sSup ((fun z ↦ |v r₀ z|) '' L)
      have hS₀_nn : 0 ≤ S₀ := sSup_abs_image_nonneg hL (((hv_c2 r₀).continuousOn).mono hLU)
      have hpt_K' : ∀ z ∈ K', v r₀ z *
          (polarizedDet (Function.update (fun r ↦ leviMatrix (v r) z) r₀
            (leviMatrix η z))).re ≤
          (S₀ * C_η) * (polarizedDet (fun r ↦ leviMatrix (v' r) z)).re := fun z hz ↦ by
        have hzU : z ∈ U := hK'_U hz
        have hzL : z ∈ L := interior_subset (hK'_intL hz)
        have hv₀_le : |v r₀ z| ≤ S₀ :=
          le_csSup (hL.image_of_continuousOn (((hv_c2 r₀).continuousOn).mono hLU).abs).bddAbove
            (mem_image_of_mem _ hzL)
        have hdet_le := abs_polarizedDet_re_update_le r₀
          (fun r _ ↦ hv_psd r z hzU) hC_η_nn (hη_psd z).1 (hη_psd z).2
        have hupd : Function.update (fun r ↦ leviMatrix (v r) z) r₀ 1 =
            fun r ↦ leviMatrix (v' r) z := by
          ext r i j
          by_cases hrr : r = r₀
          · subst hrr
            have hv'r : v' r = fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2 := by
              ext w; simp [v']
            rw [Function.update_self, hv'r, leviMatrix_norm_sq]
          · simp [v', hrr]
        rw [hupd] at hdet_le
        calc v r₀ z * (polarizedDet (Function.update (fun r ↦ leviMatrix (v r) z) r₀
                (leviMatrix η z))).re
            ≤ |v r₀ z| * |(polarizedDet (Function.update (fun r ↦ leviMatrix (v r) z) r₀
                (leviMatrix η z))).re| :=
              (le_abs_self _).trans (abs_mul _ _).le
          _ ≤ S₀ * (C_η * (polarizedDet (fun r ↦ leviMatrix (v' r) z)).re) :=
              mul_le_mul hv₀_le hdet_le (abs_nonneg _) hS₀_nn
          _ = (S₀ * C_η) * (polarizedDet (fun r ↦ leviMatrix (v' r) z)).re := by ring
      have hint_lhs : IntegrableOn (fun z ↦ v r₀ z *
          (polarizedDet (Function.update (fun r ↦ leviMatrix (v r) z) r₀
            (leviMatrix η z))).re) K' volume :=
        (Complex.reCLM.integrable_comp (hint_swapC.mono_set hK'_U)).congr
          (Eventually.of_forall fun z ↦ by dsimp [Complex.reCLM]; rw [Complex.re_ofReal_mul])
      have hint_rhs : IntegrableOn
          (fun z ↦ (S₀ * C_η) * (polarizedDet (fun r ↦ leviMatrix (v' r) z)).re) K' volume := by
        have hv'_c2 : ∀ r, ContDiffOn ℝ 2 (v' r) U := fun r ↦ by
          dsimp only [v']
          by_cases hrr : r = r₀
          · subst hrr
            rw [Function.update_self]
            exact (contDiff_norm_sq ℂ).contDiffOn
          · rw [Function.update_of_ne hrr]
            exact hv_c2 r
        exact ((Complex.continuous_re.comp_continuousOn
          (continuousOn_polarizedDet_leviMatrix hU hv'_c2)).mono hK'_U).integrableOn_compact
          hK'_comp |>.const_mul (S₀ * C_η)
      have hstep2 : ∫ z in K', v r₀ z *
          (polarizedDet (Function.update (fun r ↦ leviMatrix (v r) z) r₀
            (leviMatrix η z))).re ∂volume ≤
          (S₀ * C_η) * ∫ z in K', (polarizedDet (fun r ↦ leviMatrix (v' r) z)).re ∂volume := by
        calc ∫ z in K', v r₀ z *
                (polarizedDet (Function.update (fun r ↦ leviMatrix (v r) z) r₀
                  (leviMatrix η z))).re ∂volume
            ≤ ∫ z in K', (S₀ * C_η) *
                (polarizedDet (fun r ↦ leviMatrix (v' r) z)).re ∂volume :=
              setIntegral_mono_on hint_lhs hint_rhs hK'_comp.measurableSet hpt_K'
          _ = (S₀ * C_η) * ∫ z in K', (polarizedDet (fun r ↦ leviMatrix (v' r) z)).re ∂volume :=
              integral_const_mul _ _
      have hih := ih (S.erase r₀) hSerase v' hv'_in hv'_out
      have hprod_eq : ∏ r ∈ S.erase r₀, sSup ((fun z ↦ |v' r z|) '' L) =
          ∏ r ∈ S.erase r₀, sSup ((fun z ↦ |v r z|) '' L) :=
        Finset.prod_congr rfl fun r hr ↦ by
          dsimp only [v']
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
      calc ∫ z in K, (polarizedDet (fun r ↦ leviMatrix (v r) z)).re ∂volume
          ≤ ∫ z in K', v r₀ z * (polarizedDet (Function.update (fun r ↦ leviMatrix (v r) z) r₀
              (leviMatrix η z))).re ∂volume := hre_eq ▸ hstep1
        _ ≤ (S₀ * C_η) * ∫ z in K', (polarizedDet (fun r ↦ leviMatrix (v' r) z)).re ∂volume :=
            hstep2
        _ ≤ (S₀ * C_η) * (C' * ∏ r ∈ S.erase r₀, sSup ((fun z ↦ |v' r z|) '' L)) :=
            mul_le_mul_of_nonneg_left hih (mul_nonneg hS₀_nn hC_η_nn)
        _ = (C_η * C') * (S₀ * ∏ r ∈ S.erase r₀, sSup ((fun z ↦ |v r z|) '' L)) := by
            rw [hprod_eq]; ring
        _ = (C_η * C') * ∏ r ∈ S, sSup ((fun z ↦ |v r z|) '' L) := by
            have hmul : S₀ * ∏ r ∈ S.erase r₀, sSup ((fun z ↦ |v r z|) '' L) =
                ∏ r ∈ S, sSup ((fun z ↦ |v r z|) '' L) := by
              dsimp only [S₀]
              exact Finset.mul_prod_erase S (fun r ↦ sSup ((fun z ↦ |v r z|) '' L)) hr₀
            rw [hmul]
        _ ≤ max C' (C_η * C') * ∏ r ∈ S, sSup ((fun z ↦ |v r z|) '' L) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hsupp_nonneg

/-- **Chern–Levine–Nirenberg (CLN) mass inequality** for polarized complex Monge–Ampère forms:
for open `U ⊆ ℂⁿ` and compact `K ⊆ interior L ⊆ L ⊆ U`, there exists `C ≥ 0` bounding
`∫_K Re D_pol(L_{v_0}, ..., L_{v_{n-1}}) dV` by `C * ∏_{r ∈ S} sup_L |v_r|` uniformly over all
subsets `S : Finset (Fin n)` and all `v` with `v_r ∈ C³(U) ∩ PSH(U)` for `r ∈ S` and
`v_r(z) = ‖z‖²` for `r ∉ S`. -/
theorem exists_cln_bound_polarizedDet {U K L : Set (EuclideanSpace ℂ (Fin n))}
    (hU : IsOpen U) (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ interior L) (hLU : L ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : Finset (Fin n)) (v : Fin n → EuclideanSpace ℂ (Fin n) → ℝ),
        (∀ r ∈ S, ContDiffOn ℝ 3 (v r) U ∧
          IsPlurisubharmonicOn (fun z ↦ (v r z : EReal)) U) →
        (∀ r, r ∉ S → ∀ z, v r z = ‖z‖ ^ 2) →
        ∫ z in K, (polarizedDet (fun r ↦ leviMatrix (v r) z)).re ∂volume ≤
          C * ∏ r ∈ S, sSup ((fun z ↦ |v r z|) '' L) := by
  obtain ⟨C, hC, h⟩ := exists_cln_bound_polarizedDet_aux n hU hK hL hKL hLU
  exact ⟨C, hC, fun S v hv_in hv_out ↦
    h S ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n)) v hv_in hv_out⟩

end ChernLevineNirenberg

end Complex
