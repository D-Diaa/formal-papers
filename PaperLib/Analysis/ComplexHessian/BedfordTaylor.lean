/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ComplexHessian.Minkowski
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bedford–Taylor Pluripotential Monge–Ampère Measures and Solutions

Standard Lean axioms for the canonical Bedford–Taylor complex Monge–Ampère Borel measure
$(dd^c u)^n$ of continuous plurisubharmonic functions on open subsets of
`EuclideanSpace ℂ (Fin n)` with Lebesgue measure `MeasureTheory.volume` and smooth density
$2^n \det(\partial\bar\partial \varphi) = 2^n H_n[\varphi]$:

1. **Bedford–Taylor measure characterization and canonical operator**:
   `Complex.IsBedfordTaylorMeasureOn Ω u μ` characterizes a Borel measure `μ` supported on `Ω`
   and finite on compact subsets of `Ω` whose integrals against every `χ : C_c(ℂⁿ, ℝ)` with
   `tsupport χ ⊆ U` (`U ⊆ Ω` open) are the limits of
   `∫ z in U, χ z * (2 ^ n * complexHessianOp n (φ k) z) ∂volume` along every locally uniformly
   convergent sequence `φ k ∈ C²(U) ∩ PSH(U)` converging locally uniformly on `U` to `u`.
   `Complex.bedfordTaylorMeasure Ω u` selects this canonical Borel measure when it exists (and
   falls back to the classical density measure otherwise).
2. **Uniqueness, smooth consistency, open-subset locality, and $n = 0$ base case (under standard
   Lean axioms)**:
   bump-function mollification of continuous PSH functions (`exists_c2_psh_tendstoUniformlyOn`)
   combined with Urysohn compact-cutoff uniqueness (`measure_restrict_eq_of_integral_cc_eq`) proves
   that `IsBedfordTaylorMeasureOn Ω u μ` uniquely determines `μ`, agrees with
   `(volume.withDensity (fun z ↦ ENNReal.ofReal (2 ^ n * complexHessianOp n u z))).restrict Ω`
   whenever `u ∈ C²(Ω) ∩ PSH(Ω)`, is local under `EqOn u₁ u₂ U` on open `U ⊆ Ω₁ ∩ Ω₂`, and
   evaluates unconditionally at complex dimension `n = 0` to `volume.restrict Ω`.
3. **Canonical pluripotential Monge–Ampère sub/super/solutions**:
   `Complex.IsPluripotentialMASub`, `Complex.IsPluripotentialMASuper`, and
   `Complex.IsPluripotentialMASol` are defined directly on `(Ω, f, u)` via
   `Complex.bedfordTaylorMeasure Ω u` with zero uninterpreted operator parameters, together with
   classical ball comparison (`Complex.smooth_ball_comparison`) and density-comparison helpers.

## Main declarations

* `Complex.IsBedfordTaylorMeasureOn`, `Complex.isBedfordTaylorMeasureOn_iff`,
  `Complex.IsBedfordTaylorMeasureOn.eq`, `Complex.IsBedfordTaylorMeasureOn.restrict_eq_of_eqOn`,
  `Complex.IsBedfordTaylorMeasureOn.eq_withDensity_of_contDiffOn`,
  `Complex.isBedfordTaylorMeasureOn_zero_dim`, `Complex.not_isBedfordTaylorMeasureOn_zero`.
* `Complex.bedfordTaylorMeasure`,
  `Complex.isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists`,
  `Complex.bedfordTaylorMeasure_of_not_exists`,
  `Complex.bedfordTaylorMeasure_eq_of_isBedfordTaylorMeasureOn`,
  `Complex.bedfordTaylorMeasure_eq_withDensity_of_contDiffOn`,
  `Complex.bedfordTaylorMeasure_zero_dim`.
* `Complex.IsPluripotentialMASub`, `Complex.IsPluripotentialMASuper`,
  `Complex.IsPluripotentialMASol`, `Complex.isPluripotentialMASol_iff_sub_and_super`,
  `Complex.isPluripotentialMASol_norm_sq_sub_one`, `Complex.not_isPluripotentialMASol_zero_two_pow`,
  `Complex.exists_isPluripotentialMASol_ball_const`.
* `Complex.measure_restrict_eq_of_integral_cc_eq`, `Complex.withDensity_restrict_le_of_leOn`,
  `Complex.withDensity_restrict_eq_of_eqOn`, `Complex.leOn_of_withDensity_restrict_le`,
  `Complex.measure_restrict_eq_of_eq_on_closedBall_subset`,
  `Complex.complexHessianOp_congr_of_eventuallyEq`, `Complex.continuousOn_complexHessianOp_self`,
  `Complex.complexHessianOp_self_nonneg_of_isPlurisubharmonicOn`,
  `Complex.isPlurisubharmonicOn_norm_sq_sub_const`, `Complex.smooth_ball_comparison`.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function Matrix MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators CompactlySupported ComplexOrder ContDiff Convolution ENNReal
  InnerProductSpace Real Topology

namespace Complex

section MeasureUniquenessAndMollification

variable {n : ℕ}

/-- Two Borel measures on `ℂⁿ` that are finite on compact subsets of an open set `U` and have equal
integrals on `U` against every `χ : C_c(ℂⁿ, ℝ)` with `tsupport χ ⊆ U` have equal restrictions to
`U`. -/
theorem measure_restrict_eq_of_integral_cc_eq {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {μ ν : Measure (EuclideanSpace ℂ (Fin n))}
    (hμ_fin : ∀ K : Set (EuclideanSpace ℂ (Fin n)), IsCompact K → K ⊆ U → μ K < ⊤)
    (hν_fin : ∀ K : Set (EuclideanSpace ℂ (Fin n)), IsCompact K → K ⊆ U → ν K < ⊤)
    (heq : ∀ χ : C_c(EuclideanSpace ℂ (Fin n), ℝ), tsupport χ ⊆ U →
      ∫ z in U, χ z ∂μ = ∫ z in U, χ z ∂ν) :
    μ.restrict U = ν.restrict U := by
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
  have hle_compact : ∀ {η₁ η₂ : Measure (EuclideanSpace ℂ (Fin n))},
      (∀ K, IsCompact K → K ⊆ U → η₁ K < ⊤) → (∀ K, IsCompact K → K ⊆ U → η₂ K < ⊤) →
      (∀ φ : C_c(EuclideanSpace ℂ (Fin n), ℝ), tsupport φ ⊆ U →
        ∫ z in U, φ z ∂η₁ = ∫ z in U, φ z ∂η₂) →
      ∀ K' : Set U, IsCompact K' →
        η₁.comap ((↑) : U → EuclideanSpace ℂ (Fin n)) K' ≤
          η₂.comap ((↑) : U → EuclideanSpace ℂ (Fin n)) K' := by
    intro η₁ η₂ h₁ h₂ hint K' hK'
    let _ : IsLocallyFiniteMeasure (η₂.comap ((↑) : U → EuclideanSpace ℂ (Fin n))) := hlf h₂
    rw [Set.measure_eq_iInf_isOpen K' (η₂.comap ((↑) : U → EuclideanSpace ℂ (Fin n)))]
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
      have hpt : ∀ z, ‖φ z‖ₑ ≤ (tsupport φ).indicator (1 : EuclideanSpace ℂ (Fin n) → ℝ≥0∞) z :=
        fun z ↦ by
          by_cases hz : z ∈ tsupport φ
          · rw [indicator_of_mem hz, Pi.one_apply, show φ z = χ z from rfl,
              Real.eNorm_eq_ofReal (hχrange z).1]
            exact ENNReal.ofReal_le_one.mpr (hχrange z).2
          · rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz, eNorm_zero]
      exact ((lintegral_mono_set (subset_univ U)).trans ((lintegral_mono hpt).trans_eq
        (by simp [lintegral_indicator (isClosed_tsupport _).measurableSet]))).trans_lt
        (hη _ φ.hasCompactSupport (hχsub.trans hVU))
    have hK_le : η₁ K ≤ ∫⁻ z in U, ENNReal.ofReal (φ z) ∂η₁ :=
      (by simp : η₁ K = ∫⁻ _ in K, (1 : ℝ≥0∞) ∂η₁).trans_le ((setLIntegral_mono' hK.measurableSet
        fun z hz ↦ by rw [show φ z = 1 from hχ1 hz, ENNReal.ofReal_one]).trans
        (lintegral_mono_set (Subtype.coe_image_subset U K')))
    have hV_ge : ∫⁻ z in U, ENNReal.ofReal (φ z) ∂η₂ ≤ η₂ V := by
      have hpt : ∀ z, ENNReal.ofReal (φ z) ≤
          V.indicator (1 : EuclideanSpace ℂ (Fin n) → ℝ≥0∞) z := fun z ↦ by
        by_cases hz : z ∈ V
        · rw [indicator_of_mem hz, Pi.one_apply]; exact ENNReal.ofReal_le_one.mpr (hχrange z).2
        · rw [indicator_of_notMem hz,
            show φ z = 0 from image_eq_zero_of_notMem_tsupport fun h ↦ hz (hχsub h),
            ENNReal.ofReal_zero]
      exact (lintegral_mono_set (subset_univ U)).trans ((lintegral_mono hpt).trans_eq
        (by simp [lintegral_indicator hVo.measurableSet]))
    have hlint₁ := (ofReal_integral_eq_lintegral_ofReal (hφ_int h₁)
      (Eventually.of_forall fun z ↦ (hχrange z).1) (μ := η₁.restrict U)).symm
    have hlint₂ := (ofReal_integral_eq_lintegral_ofReal (hφ_int h₂)
      (Eventually.of_forall fun z ↦ (hχrange z).1) (μ := η₂.restrict U)).symm
    rw [hcomap η₁ K' hK'.measurableSet, hcomap η₂ V' hV'o.measurableSet]
    exact (hlint₁ ▸ hK_le).trans ((congrArg ENNReal.ofReal (hint φ (hχsub.trans hVU))).trans_le
      (hlint₂ ▸ hV_ge))
  let _ : IsLocallyFiniteMeasure (μ.comap ((↑) : U → EuclideanSpace ℂ (Fin n))) := hlf hμ_fin
  let _ : IsLocallyFiniteMeasure (ν.comap ((↑) : U → EuclideanSpace ℂ (Fin n))) := hlf hν_fin
  have hcomap_eq : μ.comap ((↑) : U → EuclideanSpace ℂ (Fin n)) =
      ν.comap ((↑) : U → EuclideanSpace ℂ (Fin n)) := by
    apply Measure.OuterRegular.ext_isOpen
    intro V' hV'o
    rw [Measure.Regular.innerRegular.measure_eq_iSup hV'o,
      Measure.Regular.innerRegular.measure_eq_iSup hV'o]
    exact le_antisymm
      (iSup₂_le fun K' hK' ↦ iSup_le fun hK'c ↦ (hle_compact hμ_fin hν_fin heq K' hK'c).trans
        (le_iSup₂_of_le K' hK' (le_iSup_of_le hK'c le_rfl)))
      (iSup₂_le fun K' hK' ↦ iSup_le fun hK'c ↦
        (hle_compact hν_fin hμ_fin (fun φ hφ ↦ (heq φ hφ).symm) K' hK'c).trans
          (le_iSup₂_of_le K' hK' (le_iSup_of_le hK'c le_rfl)))
  rw [← map_comap_subtype_coe hU.measurableSet μ, ← map_comap_subtype_coe hU.measurableSet ν,
    hcomap_eq]

private lemma isPlurisubharmonicOn_mollified_thickening
    {Ω : Set (EuclideanSpace ℂ (Fin n))} {u : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u Ω) (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω)
    {K : Set (EuclideanSpace ℂ (Fin n))} (hK : IsCompact K)
    {δ : ℝ} (hK_sub : cthickening δ K ⊆ Ω)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < δ / 2) :
    let uExt : EuclideanSpace ℂ (Fin n) → ℝ := Set.indicator (cthickening δ K) u
    let φ : ContDiffBump (0 : EuclideanSpace ℂ (Fin n)) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
    let uSm : EuclideanSpace ℂ (Fin n) → ℝ :=
      φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uExt
    ContDiff ℝ 2 uSm ∧
      IsPlurisubharmonicOn (fun z ↦ (uSm z : EReal)) (thickening (δ / 2) K) ∧
      ∀ z ∈ thickening (δ / 2) K,
        uSm z = ∫ y, φ.normed volume y * u (z - y) := by
  intro uExt φ uSm
  have hct_comp : IsCompact (cthickening δ K) := hK.cthickening
  have huExt_int : Integrable uExt volume :=
    ((hu_cont.mono hK_sub).integrableOn_compact hct_comp).integrable_indicator
      isClosed_cthickening.measurableSet
  have huSm_cd : ContDiff ℝ 2 uSm :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      φ.contDiff_normed huExt_int.locallyIntegrable
  have hφ_zero_of_not_ball : ∀ y, y ∉ ball (0 : EuclideanSpace ℂ (Fin n)) ε →
      φ.normed volume y = 0 := fun y hy ↦ by
    by_contra hne
    exact hy (φ.support_normed_eq (μ := volume) ▸ Function.mem_support.mpr hne)
  have huSm_eq : ∀ z ∈ thickening (δ / 2) K, uSm z = ∫ y, φ.normed volume y * u (z - y) := by
    intro z hz
    simp only [uSm, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℂ (Fin n)) ε
    · have hzy : z - y ∈ cthickening δ K := by
        rw [mem_thickening_iff] at hz
        obtain ⟨k, hk, hzk⟩ := hz
        refine thickening_subset_cthickening δ K (mem_thickening_iff.mpr ⟨k, hk, ?_⟩)
        have h1 : dist (z - y) k ≤ dist (z - y) z + dist z k := dist_triangle _ _ _
        have h2 : dist (z - y) z = ‖y‖ := by simp
        have h3 : ‖y‖ < ε := by simpa [mem_ball_zero_iff] using hy
        linarith
      simp [uExt, Set.indicator_of_mem hzy]
    · simp [hφ_zero_of_not_ball y hy]
  refine ⟨huSm_cd, ?_, huSm_eq⟩
  refine (isPlurisubharmonicOn_coe_iff huSm_cd.continuous.continuousOn).2 fun z hz v hD ↦ ?_
  have hslice_mem : ∀ y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) ε,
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
    have h3 : ‖y‖ ≤ ε := by simpa [mem_closedBall_zero_iff] using hy
    linarith
  let F : EuclideanSpace ℂ (Fin n) → ℝ → ℝ := fun y θ ↦
    φ.normed volume y * uExt (z - y + circleMap 0 1 θ • v)
  have hF_cont_on : ContinuousOn (Function.uncurry F)
      ((closedBall (0 : EuclideanSpace ℂ (Fin n)) ε) ×ˢ Icc (0 : ℝ) (2 * π)) := by
    have hmap : ContinuousOn (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
        z - p.1 + circleMap 0 1 p.2 • v)
        ((closedBall (0 : EuclideanSpace ℂ (Fin n)) ε) ×ˢ Icc (0 : ℝ) (2 * π)) := by
      fun_prop
    have hmaps : MapsTo (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
        z - p.1 + circleMap 0 1 p.2 • v)
        ((closedBall (0 : EuclideanSpace ℂ (Fin n)) ε) ×ˢ Icc (0 : ℝ) (2 * π))
        (cthickening δ K) := by
      rintro ⟨y, θ⟩ ⟨hy, _⟩
      exact hslice_mem y hy (circleMap 0 1 θ) (by simp)
    have huF : ContinuousOn (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
        φ.normed volume p.1 * u (z - p.1 + circleMap 0 1 p.2 • v))
        ((closedBall (0 : EuclideanSpace ℂ (Fin n)) ε) ×ˢ Icc (0 : ℝ) (2 * π)) :=
      (φ.continuous_normed.comp continuous_fst).continuousOn.mul
        ((hu_cont.mono hK_sub).comp hmap hmaps)
    refine huF.congr fun p hp ↦ ?_
    simp [F, Function.uncurry, uExt, Set.indicator_of_mem (hmaps hp)]
  let S : Set (EuclideanSpace ℂ (Fin n) × ℝ) :=
    closedBall (0 : EuclideanSpace ℂ (Fin n)) ε ×ˢ Icc (0 : ℝ) (2 * π)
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
      have hy : p.1 ∉ ball (0 : EuclideanSpace ℂ (Fin n)) ε := fun hyb ↦
        hpS ⟨ball_subset_closedBall hyb, Ioc_subset_Icc_self hp.2⟩
      simp [F, Function.uncurry, hφ_zero_of_not_ball p.1 hy]
  have hpoint : ∀ y, φ.normed volume y * uExt (z - y) ≤
      (2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π), F y θ := by
    intro y
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℂ (Fin n)) ε
    · have hy_cl : y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) ε := ball_subset_closedBall hy
      have hsubD : (fun ζ : ℂ ↦ (z - y) + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ Ω := by
        rintro _ ⟨ζ, hζ, rfl⟩
        exact hK_sub (hslice_mem y hy_cl ζ hζ)
      have hzmy : z - y ∈ Ω := by
        simpa using hsubD ⟨0, mem_closedBall_self zero_le_one, rfl⟩
      have hpsh_y := hu_psh.le_circleAverage hu_cont hzmy hsubD
      have hzy_ct : z - y ∈ cthickening δ K := by
        simpa using hslice_mem y hy_cl 0 (mem_closedBall_self zero_le_one)
      have hcircle_eq : φ.normed volume y * Real.circleAverage (fun ζ ↦ u (z - y + ζ • v)) 0 1 =
          (2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π), F y θ := by
        rw [Real.circleAverage_def, smul_eq_mul,
          intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
        rw [← mul_assoc, mul_comm (φ.normed volume y), mul_assoc, ← integral_const_mul]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
        have hmem := hslice_mem y hy_cl (circleMap 0 1 θ) (by simp)
        simp [F, uExt, Set.indicator_of_mem hmem]
      rw [← hcircle_eq, show uExt (z - y) = u (z - y) from Set.indicator_of_mem hzy_ct u]
      exact mul_le_mul_of_nonneg_left hpsh_y (φ.nonneg_normed y)
    · simp [F, hφ_zero_of_not_ball y hy]
  have hLHS_int : Integrable (fun y ↦ φ.normed volume y * uExt (z - y)) volume := by
    have hcont : ContinuousOn (fun y ↦ φ.normed volume y * uExt (z - y))
        (closedBall (0 : EuclideanSpace ℂ (Fin n)) ε) := by
      have hmaps : MapsTo (fun y ↦ z - y) (closedBall (0 : EuclideanSpace ℂ (Fin n)) ε)
          (cthickening δ K) := fun y hy ↦ by
        simpa using hslice_mem y hy 0 (mem_closedBall_self zero_le_one)
      have h1 : ContinuousOn (fun y ↦ φ.normed volume y * u (z - y))
          (closedBall (0 : EuclideanSpace ℂ (Fin n)) ε) :=
        φ.continuous_normed.continuousOn.mul
          ((hu_cont.mono hK_sub).comp (continuous_const.sub continuous_id).continuousOn hmaps)
      exact h1.congr fun y hy ↦ by simp [uExt, Set.indicator_of_mem (hmaps hy)]
    refine ((hcont.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      isClosed_closedBall.measurableSet).congr (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) ε
    · exact Set.indicator_of_mem hy _
    · rw [Set.indicator_of_notMem hy]
      simp [hφ_zero_of_not_ball y (fun hb ↦ hy (ball_subset_closedBall hb))]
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
    have : z + circleMap 0 1 θ • v - y = z - y + circleMap 0 1 θ • v := by abel
    rw [this]
  have huSm_z : uSm z = ∫ y, φ.normed volume y * uExt (z - y) := by
    simp [uSm, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  linarith

/-- Every continuous plurisubharmonic function `u` on an open set `Ω ⊆ ℂⁿ` admits, near any
compact subset `K ⊆ Ω`, a `δ > 0` with `thickening δ K ⊆ Ω` and a sequence `φ : ℕ → ℂⁿ → ℝ` of
`C²` plurisubharmonic functions on `thickening δ K` converging uniformly to `u` on
`thickening δ K`. -/
private lemma exists_c2_psh_tendstoUniformlyOn
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω)
    {K : Set (EuclideanSpace ℂ (Fin n))} (hK : IsCompact K) (hK_sub : K ⊆ Ω) :
    ∃ (V : Set (EuclideanSpace ℂ (Fin n))) (φ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ Ω ∧
      (∀ k, ContDiffOn ℝ 2 (φ k) V ∧ IsPlurisubharmonicOn (fun z ↦ (φ k z : EReal)) V) ∧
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
  let b : ∀ k, ContDiffBump (0 : EuclideanSpace ℂ (Fin n)) := fun k ↦
    ⟨ε k / 2, ε k, half_pos (hε_pos k), half_lt_self (hε_pos k)⟩
  let φ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ := fun k ↦
    (b k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uExt
  have hmoll : ∀ k, ContDiff ℝ 2 (φ k) ∧
      IsPlurisubharmonicOn (fun z ↦ (φ k z : EReal)) V ∧
      ∀ z ∈ V, φ k z = ∫ y, (b k).normed volume y * u (z - y) := fun k ↦
    isPlurisubharmonicOn_mollified_thickening hu_cont hu_psh hK hct_sub (hε_pos k) (hε_lt k)
  refine ⟨V, φ, hV_open, hKV, hV_sub, fun k ↦ ⟨(hmoll k).1.contDiffOn, (hmoll k).2.1⟩, ?_⟩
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
              have hεr : ε k < r := hk
              simpa using hny.trans hεr
            exact (hr_uc (z - y) (hshift_ct y (ball_subset_closedBall hy)) z hz_ct hdist).le
          · have h0 : (b k).normed volume y = 0 := by
              by_contra hne
              exact hy ((b k).support_normed_eq (μ := volume) ▸ Function.mem_support.mpr hne)
            dsimp only; simp [h0]
      _ = η / 2 := by rw [integral_mul_const, (b k).integral_normed, one_mul]
  linarith

end MeasureUniquenessAndMollification

section Helpers

variable {n : ℕ}

/-- Monotonicity of `volume.withDensity (ENNReal.ofReal ∘ ·)` restricted to measurable `U`. -/
theorem withDensity_restrict_le_of_leOn {U : Set (EuclideanSpace ℂ (Fin n))} (hU : MeasurableSet U)
    {g h : EuclideanSpace ℂ (Fin n) → ℝ} (hle : ∀ z ∈ U, g z ≤ h z) :
    ((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
      (fun z ↦ ENNReal.ofReal (g z))).restrict U ≤
      (volume.withDensity (fun z ↦ ENNReal.ofReal (h z))).restrict U :=
  Measure.le_iff.mpr fun s hs ↦ by
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs, withDensity_apply _ (hs.inter hU),
      withDensity_apply _ (hs.inter hU)]
    exact setLIntegral_mono' (hs.inter hU) fun z hz ↦ ENNReal.ofReal_le_ofReal (hle z hz.2)

/-- Congruence of `volume.withDensity (ENNReal.ofReal ∘ ·)` restricted to measurable `U`. -/
theorem withDensity_restrict_eq_of_eqOn {U : Set (EuclideanSpace ℂ (Fin n))} (hU : MeasurableSet U)
    {g h : EuclideanSpace ℂ (Fin n) → ℝ} (heq : EqOn g h U) :
    ((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
      (fun z ↦ ENNReal.ofReal (g z))).restrict U =
      (volume.withDensity (fun z ↦ ENNReal.ofReal (h z))).restrict U :=
  le_antisymm (withDensity_restrict_le_of_leOn hU fun _ hz ↦ (heq hz).le)
    (withDensity_restrict_le_of_leOn hU fun _ hz ↦ (heq hz).ge)

/-- Pointwise comparison of continuous densities on open `U ⊆ ℂⁿ` from measure comparison. -/
theorem leOn_of_withDensity_restrict_le {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {g h : EuclideanSpace ℂ (Fin n) → ℝ} (hg_cont : ContinuousOn g U) (hh_cont : ContinuousOn h U)
    (hh_nn : ∀ z ∈ U, 0 ≤ h z)
    (hle : ((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
      (fun z ↦ ENNReal.ofReal (g z))).restrict U ≤
      (volume.withDensity (fun z ↦ ENNReal.ofReal (h z))).restrict U) :
    ∀ z ∈ U, g z ≤ h z := fun z₁ hz₁ ↦ by
  by_contra hlt; push Not at hlt
  let c : ℝ := (g z₁ - h z₁) / 2
  have hc : 0 < c := half_pos (sub_pos.mpr hlt)
  have hga := hg_cont.continuousAt (hU.mem_nhds hz₁)
  have hha := hh_cont.continuousAt (hU.mem_nhds hz₁)
  have h1 : ∀ᶠ z in 𝓝 z₁, c < g z - h z :=
    (hga.sub hha).eventually (lt_mem_nhds (by change c < g z₁ - h z₁; dsimp only [c]; linarith))
  have h2 : ∀ᶠ z in 𝓝 z₁, h z < h z₁ + 1 := hha.eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hδspec⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hU.eventually_mem hz₁).and (h1.and h2))
  have hfin_h : ∫⁻ z in ball z₁ δ, ENNReal.ofReal (h z) ∂volume < ⊤ := lt_of_le_of_lt
    (by rw [← setLIntegral_const]; exact setLIntegral_mono' isOpen_ball.measurableSet fun z hz ↦
      ENNReal.ofReal_le_ofReal (hδspec z hz).2.2.le)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top isBounded_ball.measure_lt_top)
  have hsum_le : (∫⁻ z in ball z₁ δ, ENNReal.ofReal (h z) ∂volume) +
      ENNReal.ofReal c * volume (ball z₁ δ) ≤ ∫⁻ z in ball z₁ δ, ENNReal.ofReal (g z) ∂volume := by
    rw [← setLIntegral_const, ← lintegral_add_right _ measurable_const]
    exact setLIntegral_mono' isOpen_ball.measurableSet fun z hz ↦ by
      rw [← ENNReal.ofReal_add (hh_nn z (hδspec z hz).1) hc.le]
      exact ENNReal.ofReal_le_ofReal (by linarith [(hδspec z hz).2.1])
  have hmeas_le := Measure.le_iff'.mp hle (ball z₁ δ)
  rw [Measure.restrict_apply isOpen_ball.measurableSet,
    Measure.restrict_apply isOpen_ball.measurableSet,
    inter_eq_left.mpr fun z hz ↦ (hδspec z hz).1, withDensity_apply _ isOpen_ball.measurableSet,
    withDensity_apply _ isOpen_ball.measurableSet] at hmeas_le
  exact not_lt_of_ge hmeas_le (lt_of_lt_of_le (ENNReal.lt_add_right hfin_h.ne
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne'
      (isOpen_ball.measure_pos volume (nonempty_ball.mpr hδ)).ne').ne') hsum_le)

/-- Local-to-global measure equality on open `Ω ⊆ ℂⁿ` from equality on closed balls in `Ω`. -/
theorem measure_restrict_eq_of_eq_on_closedBall_subset
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) {μ ν : Measure (EuclideanSpace ℂ (Fin n))}
    (hball : ∀ z₀, ∀ r > 0, closedBall z₀ r ⊆ Ω → μ.restrict (ball z₀ r) = ν.restrict (ball z₀ r)) :
    μ.restrict Ω = ν.restrict Ω := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨z_base, hz_base⟩; · simp
  let 𝓑 : Set (Set (EuclideanSpace ℂ (Fin n))) :=
    {U | ∃ z₀, ∃ r > 0, closedBall z₀ r ⊆ Ω ∧ U = ball z₀ r}
  have h𝓑_open : ∀ U ∈ 𝓑, IsOpen U := by rintro _ ⟨_, _, _, _, rfl⟩; exact isOpen_ball
  have h𝓑_union : ⋃₀ 𝓑 = Ω := Subset.antisymm
    (sUnion_subset fun _ ⟨_, _, _, hcl, hU⟩ ↦ hU ▸ ball_subset_closedBall.trans hcl) fun z hz ↦ by
      obtain ⟨R, hR, hRball⟩ := Metric.isOpen_iff.mp hΩ z hz
      exact ⟨ball z (R / 2), ⟨z, R / 2, half_pos hR,
        (closedBall_subset_ball (half_lt_self hR)).trans hRball, rfl⟩, mem_ball_self (half_pos hR)⟩
  obtain ⟨𝒞, h𝒞_count, h𝒞_sub, h𝒞_union⟩ := TopologicalSpace.isOpen_sUnion_countable 𝓑 h𝓑_open
  rw [h𝓑_union] at h𝒞_union
  obtain ⟨U, hU_range⟩ := h𝒞_count.exists_eq_range (nonempty_iff_ne_empty.mpr fun h ↦ by
    rw [h, sUnion_empty] at h𝒞_union; exact (h𝒞_union ▸ hz_base : z_base ∈ (∅ : Set _)))
  have hD_meas (k) : MeasurableSet (disjointed U k) := (MeasurableSet.disjointed fun j ↦
    (h𝓑_open (U j) (h𝒞_sub (hU_range ▸ mem_range_self j))).measurableSet) k
  have hdisj (s : Set (EuclideanSpace ℂ (Fin n))) :
      Pairwise (Function.onFun Disjoint fun k ↦ s ∩ disjointed U k) :=
    fun _ _ hij ↦ (disjoint_disjointed U hij).mono inter_subset_right inter_subset_right
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    ← show ⋃ k, disjointed U k = Ω by rw [iUnion_disjointed, ← sUnion_range, ← hU_range, h𝒞_union],
    inter_iUnion, measure_iUnion (hdisj s) fun k ↦ hs.inter (hD_meas k),
    measure_iUnion (hdisj s) fun k ↦ hs.inter (hD_meas k)]
  refine tsum_congr fun k ↦ ?_
  obtain ⟨z₀, r, hr, hcl, hUk⟩ := h𝒞_sub (hU_range ▸ mem_range_self k)
  have hEq (m : Measure (EuclideanSpace ℂ (Fin n))) :
      m (s ∩ disjointed U k) = (m.restrict (U k)) (s ∩ disjointed U k) := by
    rw [Measure.restrict_apply (hs.inter (hD_meas k)),
      inter_eq_left.mpr (inter_subset_right.trans (disjointed_subset U k))]
  rw [hEq μ, hEq ν, hUk, hball z₀ r hr hcl]

/-- Locality of `Complex.complexHessianOp` under filter equality at `𝓝 z`. -/
theorem complexHessianOp_congr_of_eventuallyEq (m : ℕ) {φ ψ : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (h : φ =ᶠ[𝓝 z] ψ) :
    complexHessianOp m φ z = complexHessianOp m ψ z := by
  rw [complexHessianOp_def, complexHessianOp_def, show leviMatrix φ z = leviMatrix ψ z from
    Matrix.ext fun i j ↦ by simp only [leviMatrix_apply, TauCeti.leviForm_congr_of_eventuallyEq h]]

/-- Continuity of `z ↦ complexHessianOp n u z` on open `Ω ⊆ ℂⁿ` for `u ∈ C²(Ω)`. -/
theorem continuousOn_complexHessianOp_self {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (complexHessianOp n u) Ω := by
  have hu2 := (hu.fderiv_of_isOpen hΩ (by norm_num)).continuousOn_fderiv_of_isOpen hΩ le_rfl
  let v : Fin n ⊕ Fin n → EuclideanSpace ℂ (Fin n) :=
    Sum.elim (fun i ↦ EuclideanSpace.single i 1) (fun i ↦ EuclideanSpace.single i Complex.I)
  have hH (a b) : ContinuousOn (fun z ↦ realHessianMatrix u z a b) Ω := by
    rw [show (fun z ↦ realHessianMatrix u z a b) = fun z ↦ fderiv ℝ (fderiv ℝ u) z (v a) (v b) from
      funext fun z ↦ by rw [realHessianMatrix_def]; rfl]
    exact ((ContinuousLinearMap.apply ℝ ℝ (v b)).continuous.comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ) (v a)).continuous
      ).comp_continuousOn hu2
  have hM : ContinuousOn (fun z ↦ realSymmToHermitian (realHessianMatrix u z)) Ω :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
      rw [show (fun z ↦ realSymmToHermitian (realHessianMatrix u z) i j) =
          fun z ↦ ((realSymmToHermitian (realHessianMatrix u z) i j).re : ℂ) +
            ((realSymmToHermitian (realHessianMatrix u z) i j).im : ℂ) * Complex.I
        from funext fun z ↦ (Complex.re_add_im _).symm]
      refine (Complex.continuous_ofReal.comp_continuousOn ?_).add
        ((Complex.continuous_ofReal.comp_continuousOn ?_).mul continuousOn_const)
      · simp_rw [realSymmToHermitian_apply_re]
        exact ((hH (Sum.inl i) (Sum.inl j)).add (hH (Sum.inr i) (Sum.inr j))).div_const 2
      · simp_rw [realSymmToHermitian_apply_im]
        exact ((hH (Sum.inr i) (Sum.inl j)).sub (hH (Sum.inl i) (Sum.inr j))).div_const 2
  rw [show complexHessianOp n u =
      fun z ↦ ((2 : ℝ) ^ n)⁻¹ * (realSymmToHermitian (realHessianMatrix u z)).det.re from funext
    fun z ↦ by rw [realSymmToHermitian_realHessianMatrix, Matrix.det_smul, Fintype.card_fin,
      show (2 : ℂ) ^ n = (((2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
      ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, complexHessianOp_def,
      hermitianElemSymm_self]]
  exact continuousOn_const.mul
    (Complex.continuous_re.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn hM))

/-- Nonnegativity of `complexHessianOp n u` on open `Ω ⊆ ℂⁿ` for `u ∈ C²(Ω) ∩ PSH(Ω)`. -/
theorem complexHessianOp_self_nonneg_of_isPlurisubharmonicOn
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) {u : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u Ω) (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω) :
    ∀ z ∈ Ω, 0 ≤ complexHessianOp n u z := fun z hz ↦ by
  rw [complexHessianOp_def, hermitianElemSymm_self]
  exact det_re_nonneg_of_posSemidef
    (posSemidef_leviMatrix_of_isPlurisubharmonicOn hΩ hu_c2 hu_psh hz)

/-- Plurisubharmonicity of `z ↦ ‖z‖ ^ 2 - c` on every open set `Ω ⊆ ℂⁿ`. -/
theorem isPlurisubharmonicOn_norm_sq_sub_const (c : ℝ)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) :
    IsPlurisubharmonicOn (fun z : EuclideanSpace ℂ (Fin n) ↦ ((‖z‖ ^ 2 - c : ℝ) : EReal)) Ω := by
  rw [isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hΩ
    ((contDiff_norm_sq ℂ).sub contDiff_const).contDiffOn]
  intro z _ v
  have h := dotProduct_leviMatrix_mulVec (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2 - c) z
    v.ofLp v.ofLp
  rw [leviMatrix_norm_sq_sub_const, Matrix.one_mulVec,
    show (WithLp.toLp 2 v.ofLp : EuclideanSpace ℂ (Fin n)) = v from rfl] at h
  rw [← h]; simp only [dotProduct, Pi.star_apply, RCLike.star_def, re_sum, conj_mul',
    ← ofReal_pow, ofReal_re]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Classical comparison principle on Euclidean balls `ball z₀ r ⊆ ℂⁿ` (`1 ≤ n`) for `C²`
functions `u, v` with `u` plurisubharmonic on `ball z₀ r` and `H_n[v] ≤ H_n[u]`. -/
theorem smooth_ball_comparison (hn : 1 ≤ n) {z₀ : EuclideanSpace ℂ (Fin n)} {r : ℝ}
    (hr : 0 < r) {u v : EuclideanSpace ℂ (Fin n) → ℝ} (hu_c2 : ContDiffOn ℝ 2 u (ball z₀ r))
    (hv_c2 : ContDiffOn ℝ 2 v (ball z₀ r))
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) (ball z₀ r))
    (hu_cont : ContinuousOn u (closedBall z₀ r)) (hv_cont : ContinuousOn v (closedBall z₀ r))
    (hle : ∀ z ∈ ball z₀ r, complexHessianOp n v z ≤ complexHessianOp n u z)
    (hsph : ∀ z ∈ sphere z₀ r, u z ≤ v z) : ∀ z ∈ ball z₀ r, u z ≤ v z := fun z₁ hz₁ ↦ by
  by_contra hlt; push Not at hlt
  let ε : ℝ := (u z₁ - v z₁) / (2 * r ^ 2)
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  let q : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ ε * (‖z - z₀‖ ^ 2 - r ^ 2)
  let ψ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ u z + q z
  obtain ⟨z_max, hz_max_cl, hz_max⟩ := (isCompact_closedBall z₀ r).exists_isMaxOn
    (nonempty_closedBall.mpr hr.le) ((hu_cont.add (continuous_const.mul
      (((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).sub
        continuous_const)).continuousOn).sub hv_cont)
  have hz_max_ball : z_max ∈ ball z₀ r := by
    have hq1 : -(u z₁ - v z₁) / 2 ≤ q z₁ := by
      dsimp only [q, ε]
      rw [show -(u z₁ - v z₁) / 2 = (u z₁ - v z₁) / (2 * r ^ 2) * (-r ^ 2) by field_simp]
      exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (z₁ - z₀)]) hε.le
    have hmax_pos : 0 < (ψ - v) z_max := lt_of_lt_of_le
      (by change u z₁ + q z₁ - v z₁ > 0; linarith) (hz_max (ball_subset_closedBall hz₁))
    refine mem_ball.mpr (lt_iff_le_and_ne.mpr ⟨mem_closedBall.mp hz_max_cl, fun heq ↦ ?_⟩)
    have hq0 : q z_max = 0 := by
      dsimp only [q]
      rw [show ‖z_max - z₀‖ = r by simpa [dist_eq_norm] using heq, sub_self, mul_zero]
    exact not_le_of_gt hmax_pos (show u z_max + q z_max - v z_max ≤ 0 by
      rw [hq0]; linarith [hsph z_max (mem_sphere.mpr heq)])
  have hq_c2 : ContDiffAt ℝ 2 q z_max := (contDiff_const.mul
    (((contDiff_norm_sq ℂ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const)).contDiffAt
  have hu_at := hu_c2.contDiffAt (isOpen_ball.mem_nhds hz_max_ball)
  have hv_at := hv_c2.contDiffAt (isOpen_ball.mem_nhds hz_max_ball)
  have hψ_at : ContDiffAt ℝ 2 ψ z_max := hu_at.add hq_c2
  have hdiff_psd : (leviMatrix v z_max - leviMatrix ψ z_max).PosSemidef := by
    have hneg : leviMatrix (-ψ) z_max = -leviMatrix ψ z_max :=
      Matrix.ext fun i j ↦ by simp [leviMatrix_apply, TauCeti.leviForm_neg]
    rw [show leviMatrix v z_max - leviMatrix ψ z_max = leviMatrix (fun z ↦ v z - ψ z) z_max by
        rw [sub_eq_add_neg, ← hneg, show (-ψ) = fun z ↦ -ψ z from rfl,
          ← leviMatrix_add hv_at hψ_at.neg]; rfl,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_leviMatrix (hv_at.sub hψ_at), fun x ↦ ?_⟩
    rw [Complex.le_def, dotProduct_leviMatrix_mulVec,
      show (fun z ↦ v z - ψ z) = -(fun z ↦ ψ z - v z) by ext y; simp, TauCeti.leviForm_neg]
    exact ⟨by simpa using neg_nonneg.mpr (TauCeti.re_leviForm_nonpos_of_isLocalMax (hψ_at.sub hv_at)
      (eventually_of_mem (isOpen_ball.mem_nhds hz_max_ball) fun z hz ↦
        hz_max (ball_subset_closedBall hz)) (WithLp.toLp 2 x)),
      by simp [TauCeti.leviForm_apply_self (hψ_at.sub hv_at) (WithLp.toLp 2 x)]⟩
  have hlevi_ψ : leviMatrix ψ z_max = leviMatrix u z_max + (ε : ℂ) • 1 := by
    change leviMatrix (u + q) z_max = _
    rw [leviMatrix_add hu_at hq_c2, show q = ε • (fun z ↦ (fun y ↦ ‖y‖ ^ 2) (z + (-z₀)) + (-r ^ 2))
      by ext z; simp [q, sub_eq_add_neg], leviMatrix_smul, leviMatrix_add_const,
      leviMatrix_comp_add_right (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖y‖ ^ 2) (-z₀) z_max,
      leviMatrix_norm_sq]
  have hu_psd := posSemidef_leviMatrix_of_isPlurisubharmonicOn isOpen_ball hu_c2 hu_psh hz_max_ball
  have hε_pd : ((ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by simp [Complex.lt_def, hε])
  have hstrict_det : (leviMatrix u z_max).det.re < (leviMatrix ψ z_max).det.re := by
    rw [hlevi_ψ]; by_contra hge; push Not at hge
    have hmink := rpow_det_re_add_ge (by omega : 0 < n) hu_psd hε_pd.posSemidef
    have hε_pos := Real.rpow_pos_of_pos (det_re_pos_of_posDef hε_pd) (1 / (n : ℝ))
    linarith [Real.rpow_le_rpow (det_re_nonneg_of_posSemidef (hu_psd.add hε_pd.posSemidef)) hge
      (z := 1 / (n : ℝ)) (by positivity)]
  have hmono := hermitianElemSymm_le_add_posSemidef hn le_rfl le_rfl
    (isHermitianGarding_of_posSemidef n (hlevi_ψ ▸ hu_psd.add hε_pd.posSemidef)) hdiff_psd
  rw [show leviMatrix ψ z_max + (leviMatrix v z_max - leviMatrix ψ z_max) = leviMatrix v z_max by
    abel, hermitianElemSymm_self, hermitianElemSymm_self] at hmono
  have hle_max := hle z_max hz_max_ball
  rw [complexHessianOp_def, complexHessianOp_def, hermitianElemSymm_self,
    hermitianElemSymm_self] at hle_max
  linarith

end Helpers

section BedfordTaylorMeasure

variable {n : ℕ}

/-- **Bedford–Taylor Monge–Ampère measure characterization**: `μ` is a Bedford–Taylor Monge–Ampère
measure for `u` on `Ω ⊆ ℂⁿ` if `μ` is supported on `Ω`, finite on compact subsets of `Ω`, and
for every open subset `U ⊆ Ω`, every locally uniformly convergent sequence
`φ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ` of `C²` plurisubharmonic functions on `U` converging
locally uniformly on `U` to `u`, and every `χ : C_c(ℂⁿ, ℝ)` with `tsupport χ ⊆ U`, the classical
Monge–Ampère integrals `∫ z in U, χ z * (2 ^ n * complexHessianOp n (φ k) z) ∂volume` converge to
`∫ z in U, χ z ∂μ`. -/
def IsBedfordTaylorMeasureOn (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (u : EuclideanSpace ℂ (Fin n) → ℝ) (μ : Measure (EuclideanSpace ℂ (Fin n))) : Prop :=
  μ.restrict Ω = μ ∧
    (∀ K : Set (EuclideanSpace ℂ (Fin n)), IsCompact K → K ⊆ Ω → μ K < ⊤) ∧
    ∀ U : Set (EuclideanSpace ℂ (Fin n)), IsOpen U → U ⊆ Ω →
      ∀ φ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ,
        (∀ k, ContDiffOn ℝ 2 (φ k) U ∧ IsPlurisubharmonicOn (fun z ↦ (φ k z : EReal)) U) →
        TendstoLocallyUniformlyOn φ u atTop U →
        ∀ χ : C_c(EuclideanSpace ℂ (Fin n), ℝ), tsupport χ ⊆ U →
          Tendsto (fun k ↦ ∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume)
            atTop (𝓝 (∫ z in U, χ z ∂μ))

@[simp, grind =]
theorem isBedfordTaylorMeasureOn_iff {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {u : EuclideanSpace ℂ (Fin n) → ℝ} {μ : Measure (EuclideanSpace ℂ (Fin n))} :
    IsBedfordTaylorMeasureOn Ω u μ ↔
      μ.restrict Ω = μ ∧
        (∀ K : Set (EuclideanSpace ℂ (Fin n)), IsCompact K → K ⊆ Ω → μ K < ⊤) ∧
        ∀ U : Set (EuclideanSpace ℂ (Fin n)), IsOpen U → U ⊆ Ω →
          ∀ φ : ℕ → EuclideanSpace ℂ (Fin n) → ℝ,
            (∀ k, ContDiffOn ℝ 2 (φ k) U ∧ IsPlurisubharmonicOn (fun z ↦ (φ k z : EReal)) U) →
            TendstoLocallyUniformlyOn φ u atTop U →
            ∀ χ : C_c(EuclideanSpace ℂ (Fin n), ℝ), tsupport χ ⊆ U →
              Tendsto (fun k ↦ ∫ z in U, χ z * ((2 : ℝ) ^ n * complexHessianOp n (φ k) z) ∂volume)
                atTop (𝓝 (∫ z in U, χ z ∂μ)) := Iff.rfl

/-- **Open-subset locality of Bedford–Taylor measures**: if `u₁, u₂` are continuous and
plurisubharmonic on open sets `Ω₁, Ω₂ ⊆ ℂⁿ` and agree on an open subset `U ⊆ Ω₁ ∩ Ω₂`, then any
Bedford–Taylor measures `μ₁` for `(Ω₁, u₁)` and `μ₂` for `(Ω₂, u₂)` satisfy
`μ₁.restrict U = μ₂.restrict U`. -/
theorem IsBedfordTaylorMeasureOn.restrict_eq_of_eqOn
    {Ω₁ Ω₂ U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) (hU₁ : U ⊆ Ω₁) (hU₂ : U ⊆ Ω₂)
    {u₁ u₂ : EuclideanSpace ℂ (Fin n) → ℝ} (hu₁_cont : ContinuousOn u₁ U)
    (hu₁_psh : IsPlurisubharmonicOn (fun z ↦ (u₁ z : EReal)) U) (hEq : EqOn u₁ u₂ U)
    {μ₁ μ₂ : Measure (EuclideanSpace ℂ (Fin n))}
    (hμ₁ : IsBedfordTaylorMeasureOn Ω₁ u₁ μ₁) (hμ₂ : IsBedfordTaylorMeasureOn Ω₂ u₂ μ₂) :
    μ₁.restrict U = μ₂.restrict U := by
  refine measure_restrict_eq_of_integral_cc_eq hU
    (fun K hK hKU ↦ hμ₁.2.1 K hK (hKU.trans hU₁))
    (fun K hK hKU ↦ hμ₂.2.1 K hK (hKU.trans hU₂)) fun χ hχU ↦ ?_
  obtain ⟨V, φ, hV_open, hKV, hVU, hφ_reg, hφ_lim₁⟩ :=
    exists_c2_psh_tendstoUniformlyOn hU hu₁_cont hu₁_psh χ.hasCompactSupport hχU
  have hφ_lim₂ : TendstoLocallyUniformlyOn φ u₂ atTop V :=
    hφ_lim₁.congr_right (hEq.mono hVU)
  have ht₁ := hμ₁.2.2 V hV_open (hVU.trans hU₁) φ hφ_reg hφ_lim₁ χ hKV
  have ht₂ := hμ₂.2.2 V hV_open (hVU.trans hU₂) φ hφ_reg hφ_lim₂ χ hKV
  have hlim_eq : ∫ z in V, χ z ∂μ₁ = ∫ z in V, χ z ∂μ₂ := tendsto_nhds_unique ht₁ ht₂
  have hsub_int : ∀ (η : Measure (EuclideanSpace ℂ (Fin n))),
      ∫ z in V, χ z ∂η = ∫ z in U, χ z ∂η := fun η ↦
    (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hU.measurableSet.nullMeasurableSet hVU
      (Eventually.of_forall fun z ⟨_, hzV⟩ ↦
        image_eq_zero_of_notMem_tsupport fun hts ↦ hzV (hKV hts))).symm
  rwa [hsub_int μ₁, hsub_int μ₂] at hlim_eq

/-- **Uniqueness of Bedford–Taylor measures**: for every continuous plurisubharmonic function `u`
on an open set `Ω ⊆ ℂⁿ`, `IsBedfordTaylorMeasureOn Ω u μ` uniquely determines `μ`. -/
theorem IsBedfordTaylorMeasureOn.eq {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω)
    {μ₁ μ₂ : Measure (EuclideanSpace ℂ (Fin n))}
    (hμ₁ : IsBedfordTaylorMeasureOn Ω u μ₁) (hμ₂ : IsBedfordTaylorMeasureOn Ω u μ₂) :
    μ₁ = μ₂ := by
  rw [← hμ₁.1, ← hμ₂.1]
  exact hμ₁.restrict_eq_of_eqOn hΩ Subset.rfl Subset.rfl hu_cont hu_psh (eqOn_refl u Ω) hμ₂

/-- **Classical $C^2$ consistency of Bedford–Taylor measures**: if `u ∈ C²(Ω) ∩ PSH(Ω)` on an open
set `Ω ⊆ ℂⁿ` and `IsBedfordTaylorMeasureOn Ω u μ`, then `μ` equals the classical smooth density
measure `(volume.withDensity (fun z ↦ ENNReal.ofReal (2 ^ n * complexHessianOp n u z))).restrict Ω`.
-/
theorem IsBedfordTaylorMeasureOn.eq_withDensity_of_contDiffOn
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_c2 : ContDiffOn ℝ 2 u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω)
    {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsBedfordTaylorMeasureOn Ω u μ) :
    μ = (volume.withDensity
      (fun z ↦ ENNReal.ofReal ((2 : ℝ) ^ n * complexHessianOp n u z))).restrict Ω := by
  set ν : Measure (EuclideanSpace ℂ (Fin n)) :=
    (volume.withDensity
      (fun z ↦ ENNReal.ofReal ((2 : ℝ) ^ n * complexHessianOp n u z))).restrict Ω
  have hd_cont : ContinuousOn (fun z ↦ (2 : ℝ) ^ n * complexHessianOp n u z) Ω :=
    continuousOn_const.mul (continuousOn_complexHessianOp_self hΩ hu_c2)
  have hd_nn : ∀ z ∈ Ω, 0 ≤ (2 : ℝ) ^ n * complexHessianOp n u z := fun z hz ↦
    mul_nonneg (by positivity) (complexHessianOp_self_nonneg_of_isPlurisubharmonicOn hΩ hu_c2
      hu_psh z hz)
  have hν_fin : ∀ K : Set (EuclideanSpace ℂ (Fin n)), IsCompact K → K ⊆ Ω → ν K < ⊤ := by
    intro K hK hKΩ
    dsimp only [ν]
    rw [Measure.restrict_apply hK.measurableSet, inter_eq_left.mpr hKΩ,
      withDensity_apply _ hK.measurableSet]
    obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hd_cont.mono hKΩ)
    set M : ℝ := max M₀ 0
    have hle : ∫⁻ z in K, ENNReal.ofReal ((2 : ℝ) ^ n * complexHessianOp n u z) ∂volume ≤
        ∫⁻ _z in K, ENNReal.ofReal M ∂volume := by
      refine setLIntegral_mono' hK.measurableSet fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
      exact (le_abs_self _).trans ((hM₀ z hz).trans (le_max_left M₀ 0))
    rw [setLIntegral_const] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)
  have hν_eq : ν = ν.restrict Ω := by
    dsimp only [ν]
    rw [Measure.restrict_restrict hΩ.measurableSet, inter_self]
  rw [← hμ.1, hν_eq]
  refine measure_restrict_eq_of_integral_cc_eq hΩ hμ.2.1 hν_fin fun χ hχΩ ↦ ?_
  have hconst_lim : TendstoLocallyUniformlyOn (fun _ : ℕ ↦ u) u atTop Ω :=
    (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      Eventually.of_forall fun _ _ _ ↦ by simpa using hε).tendstoLocallyUniformlyOn
  have ht := hμ.2.2 Ω hΩ Subset.rfl (fun _ ↦ u) (fun _ ↦ ⟨hu_c2, hu_psh⟩) hconst_lim χ hχΩ
  have hval : ∫ z in Ω, χ z * ((2 : ℝ) ^ n * complexHessianOp n u z) ∂volume = ∫ z in Ω, χ z ∂μ :=
    tendsto_nhds_unique tendsto_const_nhds ht
  rw [← hval]
  dsimp only [ν]
  rw [Measure.restrict_restrict hΩ.measurableSet, inter_self]
  have hf_meas : AEMeasurable (fun z ↦ ENNReal.ofReal ((2 : ℝ) ^ n * complexHessianOp n u z))
      (volume.restrict Ω) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hd_cont).aemeasurable hΩ.measurableSet
  have hf_top : ∀ᵐ z ∂(volume.restrict Ω),
      ENNReal.ofReal ((2 : ℝ) ^ n * complexHessianOp n u z) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hf_meas hf_top χ hΩ.measurableSet]
  refine setIntegral_congr_fun hΩ.measurableSet fun z hz ↦ ?_
  rw [ENNReal.toReal_ofReal (hd_nn z hz), smul_eq_mul, mul_comm]

/-- **Base case (under standard Lean axioms) ($n = 0$)**: on `EuclideanSpace ℂ (Fin 0)`,
`(dd^c u)^0 = volume.restrict Ω` satisfies `IsBedfordTaylorMeasureOn Ω u (volume.restrict Ω)` for
every measurable set `Ω` and every function `u`. -/
theorem isBedfordTaylorMeasureOn_zero_dim {Ω : Set (EuclideanSpace ℂ (Fin 0))}
    (hΩ : MeasurableSet Ω) (u : EuclideanSpace ℂ (Fin 0) → ℝ) :
    IsBedfordTaylorMeasureOn Ω u (volume.restrict Ω) := by
  refine ⟨by rw [Measure.restrict_restrict hΩ, inter_self], fun K hK _ ↦ ?_,
      fun U hU hUΩ φ _ _ χ _ ↦ ?_⟩
  · exact (Measure.restrict_apply_le Ω K).trans_lt hK.measure_lt_top
  · simp only [pow_zero, complexHessianOp_zero_deg, mul_one]
    have hrest : (volume.restrict Ω).restrict U = volume.restrict U := by
      rw [Measure.restrict_restrict hU.measurableSet, inter_eq_left.mpr hUΩ]
    rw [show (∫ z in U, χ z ∂volume.restrict Ω) = ∫ z in U, χ z ∂volume by rw [hrest]]
    exact tendsto_const_nhds

/-- On any nonempty open set `Ω ⊆ ℂⁿ`, the identically zero measure `0` is not a Bedford–Taylor
Monge–Ampère measure for `z ↦ ‖z‖ ^ 2`. -/
theorem not_isBedfordTaylorMeasureOn_zero {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) :
    ¬ IsBedfordTaylorMeasureOn Ω (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2) 0 := by
  intro h0
  have heq := h0.eq_withDensity_of_contDiffOn hΩ (contDiff_norm_sq ℂ).contDiffOn
    (by simpa using isPlurisubharmonicOn_norm_sq_sub_const 0 hΩ)
  have hpos : 0 < ((volume.withDensity
      (fun z : EuclideanSpace ℂ (Fin n) ↦
        ENNReal.ofReal ((2 : ℝ) ^ n *
          complexHessianOp n (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2) z))).restrict Ω) Ω := by
    rw [Measure.restrict_apply_self, withDensity_apply _ hΩ.measurableSet]
    simp only [complexHessianOp_norm_sq, Nat.choose_self, Nat.cast_one, mul_one, setLIntegral_const]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (hΩ.measure_pos volume hne).ne'
  rw [← heq] at hpos
  simp at hpos

/-- **Canonical Bedford–Taylor Monge–Ampère measure** $(dd^c u)^n$ of a function `u` on a subset
`Ω ⊆ EuclideanSpace ℂ (Fin n)`, defined as the unique measure satisfying
`IsBedfordTaylorMeasureOn Ω u` when such a measure exists and falling back to the classical
density `(volume.withDensity (fun z ↦ ENNReal.ofReal (2 ^ n * complexHessianOp n u z))).restrict Ω`
otherwise. -/
def bedfordTaylorMeasure (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (u : EuclideanSpace ℂ (Fin n) → ℝ) : Measure (EuclideanSpace ℂ (Fin n)) :=
  @dite _ (∃ μ, IsBedfordTaylorMeasureOn Ω u μ) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h)
    (fun _ ↦ (volume.withDensity
      (fun z ↦ ENNReal.ofReal ((2 : ℝ) ^ n * complexHessianOp n u z))).restrict Ω)

/-- Whenever a Bedford–Taylor measure exists for `u` on `Ω`, `bedfordTaylorMeasure Ω u` satisfies
`IsBedfordTaylorMeasureOn Ω u (bedfordTaylorMeasure Ω u)`. -/
theorem isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
    {Ω : Set (EuclideanSpace ℂ (Fin n))} {u : EuclideanSpace ℂ (Fin n) → ℝ}
    (h : ∃ μ, IsBedfordTaylorMeasureOn Ω u μ) :
    IsBedfordTaylorMeasureOn Ω u (bedfordTaylorMeasure Ω u) := by
  classical
  simp only [bedfordTaylorMeasure, h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- When no measure satisfies `IsBedfordTaylorMeasureOn Ω u`, `bedfordTaylorMeasure Ω u` falls back
to the classical smooth density measure restricted to `Ω`. -/
theorem bedfordTaylorMeasure_of_not_exists
    {Ω : Set (EuclideanSpace ℂ (Fin n))} {u : EuclideanSpace ℂ (Fin n) → ℝ}
    (h : ¬ ∃ μ, IsBedfordTaylorMeasureOn Ω u μ) :
    bedfordTaylorMeasure Ω u = (volume.withDensity
      (fun z ↦ ENNReal.ofReal ((2 : ℝ) ^ n * complexHessianOp n u z))).restrict Ω := by
  classical
  simp only [bedfordTaylorMeasure, h, ↓reduceDIte]

/-- If `μ` satisfies `IsBedfordTaylorMeasureOn Ω u μ` for continuous plurisubharmonic `u` on open
`Ω`, then `bedfordTaylorMeasure Ω u = μ`. -/
theorem bedfordTaylorMeasure_eq_of_isBedfordTaylorMeasureOn
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω)
    {μ : Measure (EuclideanSpace ℂ (Fin n))} (hμ : IsBedfordTaylorMeasureOn Ω u μ) :
    bedfordTaylorMeasure Ω u = μ :=
  (isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists ⟨μ, hμ⟩).eq hΩ hu_cont hu_psh hμ

/-- **Smooth $C^2$ formula for `bedfordTaylorMeasure` (under standard Lean axioms)**: if `u ∈ C²(Ω)
  ∩ PSH(Ω)` on an
open set `Ω ⊆ ℂⁿ`, then `bedfordTaylorMeasure Ω u` equals the classical smooth density measure
`(volume.withDensity (fun z ↦ ENNReal.ofReal (2 ^ n * complexHessianOp n u z))).restrict Ω`
unconditionally under standard Lean axioms (without invoking general Bedford–Taylor existence). -/
theorem bedfordTaylorMeasure_eq_withDensity_of_contDiffOn
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_c2 : ContDiffOn ℝ 2 u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω) :
    bedfordTaylorMeasure Ω u = (volume.withDensity
      (fun z ↦ ENNReal.ofReal ((2 : ℝ) ^ n * complexHessianOp n u z))).restrict Ω := by
  by_cases hex : ∃ μ, IsBedfordTaylorMeasureOn Ω u μ
  · exact (isBedfordTaylorMeasureOn_bedfordTaylorMeasure_of_exists
      hex).eq_withDensity_of_contDiffOn hΩ hu_c2 hu_psh
  · exact bedfordTaylorMeasure_of_not_exists hex

/-- **Evaluation (under standard Lean axioms) at complex dimension $n = 0$**: for every `Ω ⊆ ℂ⁰` and
  `u : ℂ⁰ → ℝ`,
`bedfordTaylorMeasure Ω u = volume.restrict Ω`. -/
@[simp]
theorem bedfordTaylorMeasure_zero_dim (Ω : Set (EuclideanSpace ℂ (Fin 0)))
    (u : EuclideanSpace ℂ (Fin 0) → ℝ) :
    bedfordTaylorMeasure Ω u = volume.restrict Ω := by
  have hu_eq : u = fun _ ↦ u 0 := funext fun z ↦ congrArg u (Subsingleton.elim z 0)
  exact bedfordTaylorMeasure_eq_of_isBedfordTaylorMeasureOn (isOpen_discrete Ω)
    (hu_eq ▸ continuousOn_const) (hu_eq ▸ isPlurisubharmonicOn_coe_const (u 0) Ω)
    (isBedfordTaylorMeasureOn_zero_dim (isOpen_discrete Ω).measurableSet u)

end BedfordTaylorMeasure

section PluripotentialSolutions

variable {n : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
  (f : EuclideanSpace ℂ (Fin n) → ℝ → ℝ) (u : EuclideanSpace ℂ (Fin n) → ℝ)

/-- Continuous plurisubharmonic pluripotential subsolution of $(dd^c u)^n = f(z, u)\,dV$ on `Ω`:
`u` is continuous and plurisubharmonic on `Ω`, and
`(volume.withDensity (fun z ↦ ENNReal.ofReal (f z (u z)))).restrict Ω` is at most
`(bedfordTaylorMeasure Ω u).restrict Ω`. -/
def IsPluripotentialMASub : Prop :=
  ContinuousOn u Ω ∧ IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω ∧
    ((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
      (fun z ↦ ENNReal.ofReal (f z (u z)))).restrict Ω ≤
        (bedfordTaylorMeasure Ω u).restrict Ω

@[simp, grind =]
theorem isPluripotentialMASub_iff : IsPluripotentialMASub Ω f u ↔
    ContinuousOn u Ω ∧ IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω ∧
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
        (fun z ↦ ENNReal.ofReal (f z (u z)))).restrict Ω ≤
        (bedfordTaylorMeasure Ω u).restrict Ω := Iff.rfl

/-- Continuous plurisubharmonic pluripotential supersolution of $(dd^c u)^n = f(z, u)\,dV$ on `Ω`:
`u` is continuous and plurisubharmonic on `Ω`, and
`(bedfordTaylorMeasure Ω u).restrict Ω` is at most
`(volume.withDensity (fun z ↦ ENNReal.ofReal (f z (u z)))).restrict Ω`. -/
def IsPluripotentialMASuper : Prop :=
  ContinuousOn u Ω ∧ IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω ∧
    (bedfordTaylorMeasure Ω u).restrict Ω ≤
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
        (fun z ↦ ENNReal.ofReal (f z (u z)))).restrict Ω

@[simp, grind =]
theorem isPluripotentialMASuper_iff : IsPluripotentialMASuper Ω f u ↔
    ContinuousOn u Ω ∧ IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω ∧
      (bedfordTaylorMeasure Ω u).restrict Ω ≤
        ((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
          (fun z ↦ ENNReal.ofReal (f z (u z)))).restrict Ω := Iff.rfl

/-- Continuous plurisubharmonic pluripotential solution of $(dd^c u)^n = f(z, u)\,dV$ on `Ω`:
`u` is continuous and plurisubharmonic on `Ω`, and
`(bedfordTaylorMeasure Ω u).restrict Ω` equals
`(volume.withDensity (fun z ↦ ENNReal.ofReal (f z (u z)))).restrict Ω`. -/
def IsPluripotentialMASol : Prop :=
  ContinuousOn u Ω ∧ IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω ∧
    (bedfordTaylorMeasure Ω u).restrict Ω =
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
        (fun z ↦ ENNReal.ofReal (f z (u z)))).restrict Ω

@[simp, grind =]
theorem isPluripotentialMASol_iff : IsPluripotentialMASol Ω f u ↔
    ContinuousOn u Ω ∧ IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω ∧
      (bedfordTaylorMeasure Ω u).restrict Ω =
        ((volume : Measure (EuclideanSpace ℂ (Fin n))).withDensity
          (fun z ↦ ENNReal.ofReal (f z (u z)))).restrict Ω := Iff.rfl

/-- A function is a pluripotential solution iff it is both a subsolution and a supersolution. -/
theorem isPluripotentialMASol_iff_sub_and_super : IsPluripotentialMASol Ω f u ↔
    IsPluripotentialMASub Ω f u ∧ IsPluripotentialMASuper Ω f u :=
  ⟨fun ⟨hc, hp, he⟩ ↦ ⟨⟨hc, hp, he.ge⟩, ⟨hc, hp, he.le⟩⟩,
    fun ⟨⟨hc, hp, h1⟩, ⟨_, _, h2⟩⟩ ↦ ⟨hc, hp, le_antisymm h2 h1⟩⟩

/-- On any open set `Ω ⊆ ℂⁿ`, `u(z) = ‖z‖ ^ 2 - 1` solves `(dd^c u)^n = 2 ^ n dV` in the
pluripotential sense (standard Lean axioms only). -/
theorem isPluripotentialMASol_norm_sq_sub_one {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) :
    IsPluripotentialMASol Ω (fun _ _ ↦ (2 : ℝ) ^ n)
      (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2 - 1) := by
  have hu_c2 : ContDiffOn ℝ 2 (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2 - 1) Ω :=
    ((contDiff_norm_sq ℂ).sub contDiff_const).contDiffOn
  have hu_psh := isPlurisubharmonicOn_norm_sq_sub_const 1 hΩ
  refine ⟨hu_c2.continuousOn, hu_psh, ?_⟩
  rw [bedfordTaylorMeasure_eq_withDensity_of_contDiffOn hΩ hu_c2 hu_psh,
    Measure.restrict_restrict hΩ.measurableSet, inter_self]
  refine withDensity_restrict_eq_of_eqOn hΩ.measurableSet fun z _ ↦ ?_
  have heq : (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2 - 1) =
      fun w ↦ ‖w‖ ^ 2 + (-1 : ℝ) := by ext w; ring
  rw [heq, complexHessianOp_add_const, complexHessianOp_norm_sq, Nat.choose_self, Nat.cast_one,
    mul_one]

/-- On any nonempty open set `Ω ⊆ ℂⁿ` (`1 ≤ n`), the zero function is not a pluripotential
Monge–Ampère solution of `(dd^c u)^n = 2 ^ n dV`. -/
theorem not_isPluripotentialMASol_zero_two_pow (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ¬ IsPluripotentialMASol Ω (fun _ _ ↦ (2 : ℝ) ^ n) (0 : EuclideanSpace ℂ (Fin n) → ℝ) := by
  rintro ⟨_, _, heq⟩
  have h0_c2 : ContDiffOn ℝ 2 (0 : EuclideanSpace ℂ (Fin n) → ℝ) Ω := contDiffOn_const
  have h0_psh : IsPlurisubharmonicOn
      (fun z : EuclideanSpace ℂ (Fin n) ↦ (((0 : EuclideanSpace ℂ (Fin n) → ℝ) z : ℝ) : EReal)) Ω :=
    isPlurisubharmonicOn_coe_const 0 Ω
  rw [bedfordTaylorMeasure_eq_withDensity_of_contDiffOn hΩ h0_c2 h0_psh,
    Measure.restrict_restrict hΩ.measurableSet, inter_self] at heq
  have hval := congrArg (fun μ : Measure (EuclideanSpace ℂ (Fin n)) ↦ μ Ω) heq
  simp only [Measure.restrict_apply_self, withDensity_apply _ hΩ.measurableSet,
    complexHessianOp_zero hn, mul_zero, ENNReal.ofReal_zero, lintegral_zero, setLIntegral_const]
    at hval
  exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (hΩ.measure_pos volume hne).ne').ne hval

/-- Standard Lean axioms solvability of `(dd^c u)^n = c dV` with homogeneous Dirichlet boundary data
  `u = 0`
on `sphere z₀ r` for every constant `c ≥ 0` on Euclidean balls `ball z₀ r ⊆ ℂⁿ` (`1 ≤ n`). -/
theorem exists_isPluripotentialMASol_ball_const (hn : 1 ≤ n) (z₀ : EuclideanSpace ℂ (Fin n))
    (r : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ u : EuclideanSpace ℂ (Fin n) → ℝ,
      ContinuousOn u (closedBall z₀ r) ∧
      IsPluripotentialMASol (ball z₀ r) (fun _ _ ↦ c) u ∧
      EqOn u 0 (sphere z₀ r) := by
  let α : ℝ := (c / (2 : ℝ) ^ n) ^ (1 / (n : ℝ))
  have hα_nn : 0 ≤ α := Real.rpow_nonneg (div_nonneg hc (by positivity)) _
  let u : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ α * (‖z - z₀‖ ^ 2 - r ^ 2)
  have hu_cd : ContDiff ℝ 2 u :=
    contDiff_const.mul
      (((contDiff_norm_sq ℂ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const)
  have hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) (ball z₀ r) := by
    rw [isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_ball hu_cd.contDiffOn]
    intro z _ v
    have h := dotProduct_leviMatrix_mulVec u z v.ofLp v.ofLp
    have hlevi : leviMatrix u z = (α : ℂ) • 1 := by
      rw [show u = α • (fun w ↦ (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖y‖ ^ 2) (w + (-z₀)) + (-r ^ 2))
        by ext w; simp [u, sub_eq_add_neg], leviMatrix_smul, leviMatrix_add_const,
        leviMatrix_comp_add_right (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖y‖ ^ 2) (-z₀) z,
        leviMatrix_norm_sq]
    rw [hlevi, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      show (WithLp.toLp 2 v.ofLp : EuclideanSpace ℂ (Fin n)) = v from rfl] at h
    rw [← h]
    simp only [smul_eq_mul, re_ofReal_mul, dotProduct, Pi.star_apply, RCLike.star_def, re_sum,
      conj_mul', ← ofReal_pow, ofReal_re]
    exact mul_nonneg hα_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨u, hu_cd.continuous.continuousOn, ⟨hu_cd.continuous.continuousOn, hu_psh, ?_⟩,
    fun z hz ↦ ?_⟩
  · rw [bedfordTaylorMeasure_eq_withDensity_of_contDiffOn isOpen_ball hu_cd.contDiffOn hu_psh,
      Measure.restrict_restrict isOpen_ball.measurableSet, inter_self]
    refine withDensity_restrict_eq_of_eqOn isOpen_ball.measurableSet fun z _ ↦ ?_
    have hma : complexHessianOp n u z = α ^ n := by
      have hlevi : leviMatrix u z = (α : ℂ) • 1 := by
        rw [show u = α • (fun w ↦ (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖y‖ ^ 2) (w + (-z₀)) +
            (-r ^ 2)) by ext w; simp [u, sub_eq_add_neg], leviMatrix_smul, leviMatrix_add_const,
          leviMatrix_comp_add_right (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖y‖ ^ 2) (-z₀) z,
          leviMatrix_norm_sq]
      rw [complexHessianOp_def, hlevi, hermitianElemSymm_smul, hermitianElemSymm_one_matrix,
        Nat.choose_self, Nat.cast_one, mul_one]
    have hα_pow : α ^ n = c / (2 : ℝ) ^ n := by
      dsimp only [α]
      rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (div_nonneg hc (by positivity)),
        one_div_mul_cancel (by positivity : (n : ℝ) ≠ 0), Real.rpow_one]
    rw [hma, hα_pow, mul_div_cancel₀ _ (by positivity)]
  · dsimp only [u, Pi.zero_apply]
    rw [show ‖z - z₀‖ = r by simpa [dist_eq_norm] using mem_sphere.mp hz, sub_self, mul_zero]

end PluripotentialSolutions

end Complex
