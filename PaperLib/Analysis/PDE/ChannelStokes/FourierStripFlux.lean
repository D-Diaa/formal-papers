module

public import PaperLib.Analysis.PDE.ChannelStokes.FourierStripReconstruction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin

/-!
# Vanishing Cross-Sectional Fourier Integral Characterization on the Channel Strip

This module builds on `FourierStripReconstruction` to prove:

* `integral_stripRealFourierLI_eq_zero_of_flux_zero`: if `u ∈ W^{1,2}(S)` has vanishing vertical
  cross-sectional flux `crossSectionFluxStripL a u = 0` for all `a : ℝ`, then almost every
  horizontal Fourier mode has vanishing vertical integral `∫ y in (-1)..1, u^∧(ξ)(y) dy = 0`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped ComplexConjugate ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace TauCeti.PDE.ChannelStokes

open PaperLib.Analysis.PDE.ChannelStokes

section FluxCharacterization

private abbrev μY : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)

private abbrev μStrip : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))

private lemma neg_one_le_one : (-1 : ℝ) ≤ 1 := by norm_num

private def proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)

private lemma lp_norm_sq_eq_integral' {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
    Nat.cast_ofNat, show (2 : ℝ)⁻¹ * 2 = 1 from by norm_num, Real.rpow_one]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    ((Lp.aestronglyMeasurable f).norm.pow 2)]
  congr 1
  refine lintegral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [ENNReal.rpow_two, ← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma setIntegral_channelSlice_eq_iterated_x {c d : ℝ} (hcd : c ≤ d)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : IntegrableOn g (channelSlice c d : Set (EuclideanSpace ℝ (Fin 2))) volume) :
    ∫ p in (channelSlice c d : Set _), g p =
      ∫ x in c..d, ∫ y in (-1 : ℝ)..1, g (pt2D x y) := by
  let prodToE2 : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hprodToE2_apply (q : ℝ × ℝ) : prodToE2 q = pt2D q.1 q.2 := by
    ext i; fin_cases i <;> simp [prodToE2, pt2D_def]
  have hmp0 : MeasurePreserving prodToE2 (volume.prod volume) volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      (volume_preserving_finTwoArrow ℝ).symm
  have hpre : prodToE2 ⁻¹' (channelSlice c d : Set (EuclideanSpace ℝ (Fin 2))) =
      Ioo c d ×ˢ Ioo (-1 : ℝ) 1 := by
    ext ⟨x, y⟩; rw [mem_preimage, hprodToE2_apply]
    simp [pt2D_def, mem_channelSlice_iff, mem_prod, and_assoc]
  have hmp : MeasurePreserving prodToE2
      ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo (-1 : ℝ) 1)))
      (volume.restrict (channelSlice c d : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [Measure.prod_restrict]
    simpa only [hpre] using hmp0.restrict_preimage (measurableSet_channelSlice c d)
  have hprod : Integrable (fun q : ℝ × ℝ ↦ g (pt2D q.1 q.2))
      ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
    simpa only [Function.comp_def, hprodToE2_apply] using hmp.integrable_comp_of_integrable hg
  have hy (x : ℝ) :
      ∫ y in (-1 : ℝ)..1, g (pt2D x y) = ∫ y in Ioo (-1 : ℝ) 1, g (pt2D x y) := by
    rw [intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo]
  have hbase : ∫ p in (channelSlice c d : Set _), g p =
      ∫ q : ℝ × ℝ, g (pt2D q.1 q.2)
        ∂((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
    rw [← hmp.integral_comp']; simp_rw [hprodToE2_apply]
  rw [hbase, integral_prod _ hprod, intervalIntegral.integral_of_le hcd,
    integral_Ioc_eq_integral_Ioo]
  simp_rw [hy]

private lemma qmp_proj1 :
    QuasiMeasurePreserving (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) μStrip μY := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) =
      Prod.snd ∘ (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
        MeasurableEquiv.finTwoArrow := funext fun _ ↦ rfl
  rw [heq]
  have h1' : MeasurePreserving
      (MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
      (volume.prod μY) μStrip := by
    have hbase : MeasurePreserving
        (MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
        (volume.prod volume) volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
        (volume_preserving_finTwoArrow ℝ).symm
    have hpre : (MeasurableEquiv.finTwoArrow.symm.trans
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) ⁻¹' (channelStrip : Set _) =
        univ ×ˢ Ioo (-1 : ℝ) 1 := by
      ext ⟨x, y⟩; simp [mem_channelStrip_iff]
    rw [show (volume.prod μY : Measure (ℝ × ℝ)) =
      (volume.prod volume).restrict (univ ×ˢ Ioo (-1 : ℝ) 1) from by
        rw [← Measure.prod_restrict, Measure.restrict_univ]]
    simpa only [hpre] using hbase.restrict_preimage measurableSet_channelStrip
  exact (Measure.quasiMeasurePreserving_snd (α := ℝ) (μ := volume)).comp
    (h1'.symm _).quasiMeasurePreserving

/-- If `u ∈ W^{1,2}(S)` has vanishing vertical cross-sectional flux
`crossSectionFluxStripL a u = 0` for all `a : ℝ`, then almost every horizontal Fourier mode has
vanishing vertical integral `∫ y in (-1)..1, u^∧(ξ)(y) dy = 0`. -/
theorem integral_stripRealFourierLI_eq_zero_of_flux_zero (u : Wkp volume channelStrip 2 1)
    (hflux : ∀ a : ℝ, crossSectionFluxStripL a u = 0) :
    ∀ᵐ ξ : ℝ ∂volume,
      ∫ y in (-1 : ℝ)..1, (stripRealFourierLI (Wkp.value 1 u) ξ : ℝ → ℂ) y = 0 := by
  have hzero_x (χ : ℝ → ℝ) (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ) :
      ∫ p in (channelStrip : Set (EuclideanSpace ℝ (Fin 2))),
        χ (p 0) * (Wkp.value 1 u : _ → ℝ) p = 0 := by
    obtain ⟨R, hR_pos, hR⟩ : ∃ R : ℝ, 0 < R ∧ tsupport χ ⊆ Ioo (-R) R := by
      obtain ⟨r, hr⟩ := hχ_supp.isCompact.isBounded.subset_ball 0
      refine ⟨max r 1, by positivity, ?_⟩
      intro x hx
      have hdist : dist x 0 < r := hr hx
      rw [Real.dist_eq, sub_zero, abs_lt] at hdist
      exact ⟨by linarith [le_max_left r 1, hdist.1], by linarith [le_max_left r 1, hdist.2]⟩
    have hset_eq : ∫ p in (channelStrip : Set (EuclideanSpace ℝ (Fin 2))),
          χ (p 0) * (Wkp.value 1 u : _ → ℝ) p =
        ∫ p in (channelSlice (-R) R : Set (EuclideanSpace ℝ (Fin 2))),
          χ (p 0) * (Wkp.value 1 u : _ → ℝ) p := by
      have hind : ∫ p in (channelStrip : Set (EuclideanSpace ℝ (Fin 2))),
            χ (p 0) * (Wkp.value 1 u : _ → ℝ) p =
          ∫ p in (channelStrip : Set (EuclideanSpace ℝ (Fin 2))),
            (channelSlice (-R) R : Set (EuclideanSpace ℝ (Fin 2))).indicator
              (fun p ↦ χ (p 0) * (Wkp.value 1 u : _ → ℝ) p) p := by
        refine setIntegral_congr_fun measurableSet_channelStrip fun p hpS ↦ ?_
        by_cases hpSlice : p ∈ (channelSlice (-R) R : Set (EuclideanSpace ℝ (Fin 2)))
        · simp [hpSlice]
        · rw [indicator_of_notMem hpSlice]
          rw [SetLike.mem_coe, mem_channelStrip_iff] at hpS
          rw [SetLike.mem_coe, mem_channelSlice_iff] at hpSlice
          have hnot : p 0 ∉ tsupport χ :=
            fun hm ↦ hpSlice ⟨(hR hm).1, (hR hm).2, hpS.1, hpS.2⟩
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
      rw [hind, setIntegral_indicator (measurableSet_channelSlice (-R) R),
        inter_eq_self_of_subset_right (channelSlice_subset_channelStrip (-R) R)]
    rw [hset_eq]
    let uS := Wkp.restrictL (channelSlice_le_channelStrip (-R - 1) (R + 1)) 1 u
    have hdense :=
      Wkp.dense_contDiffOn_representatives (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) 1 uS
    rw [Metric.mem_closure_iff] at hdense
    have hseq : ∀ n : ℕ, ∃ w : Wkp volume (channelSlice (-R - 1) (R + 1)) 2 1,
        (∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
          ContDiffOn ℝ ∞ f (channelSlice (-R - 1) (R + 1)) ∧
          (Wkp.value 1 w : _ → ℝ) =ᵐ[volume.restrict (channelSlice (-R - 1) (R + 1) : Set _)]
            f) ∧
        dist uS w < 1 / ((n : ℝ) + 1) :=
      fun n ↦ hdense (1 / ((n : ℝ) + 1)) (by positivity)
    choose w hw_cd hw_dist using hseq
    have hsub_RR : channelSlice (-R) R ≤ channelSlice (-R - 1) (R + 1) :=
      channelSlice_mono (by linarith) (by linarith)
    have hχ_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Icc (-R) R, |χ x| ≤ B := by
      obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
        hχ_cd.continuous.continuousOn
      exact ⟨max B 0, le_max_right _ _, fun x hx ↦ (Real.norm_eq_abs _ ▸ hB x hx).trans
        (le_max_left _ _)⟩
    obtain ⟨B, hB_nn, hB_le⟩ := hχ_bd
    let μRR := volume.restrict (channelSlice (-R) R : Set (EuclideanSpace ℝ (Fin 2)))
    have hfin_RR : IsFiniteMeasure μRR :=
      isFiniteMeasure_restrict.2 (isBounded_channelSlice (-R) R).measure_lt_top.ne
    have hχ_mem : MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦ χ (p 0)) 2 μRR :=
      MemLp.of_bound
        ((hχ_cd.continuous.comp proj0.continuous).aestronglyMeasurable)
        B ((ae_restrict_iff' (measurableSet_channelSlice (-R) R)).2
          (.of_forall fun p hp ↦ by
            rw [SetLike.mem_coe, mem_channelSlice_iff] at hp
            exact (Real.norm_eq_abs _).symm ▸ hB_le (p 0) ⟨hp.1.le, hp.2.1.le⟩))
    let χ_lp : Lp ℝ 2 μRR := hχ_mem.toLp _
    let L_int : Wkp volume (channelSlice (-R - 1) (R + 1)) 2 1 →L[ℝ] ℝ :=
      (innerSL ℝ χ_lp).comp ((Wkp.valueL 1).comp (Wkp.restrictL hsub_RR 1))
    have hL_eq (v : Wkp volume (channelSlice (-R - 1) (R + 1)) 2 1) :
        L_int v = ∫ p in (channelSlice (-R) R : Set _),
          χ (p 0) * (Wkp.value 1 (Wkp.restrictL hsub_RR 1 v) : _ → ℝ) p := by
      dsimp only [L_int, ContinuousLinearMap.comp_apply]
      rw [Wkp.valueL_apply, innerSL_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hχ_mem.coeFn_toLp] with p hp
      rw [RCLike.inner_apply, conj_trivial, hp, mul_comm]
    have hflux_bd (x : ℝ) (hx1 : -R ≤ x) (hx2 : x ≤ R)
        (v : Wkp volume (channelSlice (-R - 1) (R + 1)) 2 1) :
        |crossSectionFluxSliceL x (Wkp.restrictL
            (channelSlice_mono (by linarith : x - 1 / 2 ≥ -R - 1)
              (by linarith : x + 1 / 2 ≤ R + 1)) 1 v)| ≤
          ‖crossSectionFluxSliceL 0‖ * ‖v‖ := by
      have hsub_x : channelSlice (x - 1 / 2) (x + 1 / 2) ≤ channelSlice (-R - 1) (R + 1) :=
        channelSlice_mono (by linarith) (by linarith)
      have hUV : (channelSlice (0 - 1 / 2) (0 + 1 / 2) : Set (EuclideanSpace ℝ (Fin 2))) =
          (· + horizShift x) ⁻¹' (channelSlice (x - 1 / 2) (x + 1 / 2) : Set _) := by
        convert preimage_add_horizShift_channelSlice x (0 - 1 / 2) (0 + 1 / 2) using 2
        congr 2 <;> ring
      have htr := crossSectionFluxSliceL_translate_zero hUV le_rfl (Wkp.restrictL hsub_x 1 v)
      rw [Wkp.restrictL_self] at htr
      rw [← htr]
      calc |crossSectionFluxSliceL 0 (wkpTranslateLIE hUV 1 (Wkp.restrictL hsub_x 1 v))|
          ≤ ‖crossSectionFluxSliceL 0‖ *
              ‖wkpTranslateLIE hUV 1 (Wkp.restrictL hsub_x 1 v)‖ :=
            (crossSectionFluxSliceL 0).le_opNorm _
        _ = ‖crossSectionFluxSliceL 0‖ * ‖Wkp.restrictL hsub_x 1 v‖ := by
            rw [LinearIsometryEquiv.norm_map]
        _ ≤ ‖crossSectionFluxSliceL 0‖ * ‖v‖ := by
            gcongr; exact Wkp.norm_restrictL_le hsub_x 1 v
    have hL_lim : Tendsto (fun n : ℕ ↦ L_int (w n)) atTop (𝓝 (L_int uS)) :=
      L_int.continuous.continuousAt.tendsto.comp
        (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
          (fun n ↦ (dist_comm (w n) uS ▸ hw_dist n).le)
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))))
    have hflux_uS (x : ℝ) (hx1 : -R ≤ x) (hx2 : x ≤ R) :
        crossSectionFluxSliceL x (Wkp.restrictL
          (channelSlice_mono (by linarith : x - 1 / 2 ≥ -R - 1)
            (by linarith : x + 1 / 2 ≤ R + 1)) 1 uS) = 0 := by
      have hsub_x : channelSlice (x - 1 / 2) (x + 1 / 2) ≤ channelSlice (-R - 1) (R + 1) :=
        channelSlice_mono (by linarith) (by linarith)
      have heq : Wkp.restrictL hsub_x 1 uS =
          Wkp.restrictL (channelSlice_le_channelStrip (x - 1 / 2) (x + 1 / 2)) 1 u :=
        Wkp.restrictL_restrictL (channelSlice_le_channelStrip (-R - 1) (R + 1)) hsub_x 1 u
      rw [heq, ← ContinuousLinearMap.comp_apply, ← crossSectionFluxStripL_def]
      exact hflux x
    have hL_wn (n : ℕ) : |L_int (w n)| ≤
        B * ‖crossSectionFluxSliceL 0‖ * (1 / ((n : ℝ) + 1)) * (2 * R) := by
      rcases hw_cd n with ⟨f, hf_cd, hwf⟩
      have hae_f : (fun p : EuclideanSpace ℝ (Fin 2) ↦ χ (p 0) * f p) =ᵐ[μRR]
          fun p ↦ (χ_lp : _ → ℝ) p *
            (Wkp.value 1 (Wkp.restrictL hsub_RR 1 (w n)) : _ → ℝ) p := by
        filter_upwards [hχ_mem.coeFn_toLp,
          Wkp.value_restrictL_ae hsub_RR 1 (w n),
          ae_restrict_of_ae_restrict_of_subset hsub_RR hwf] with p h1 h2 h3
        rw [h1, h2, h3]
      have hint_lp : IntegrableOn (fun p ↦ (χ_lp : _ → ℝ) p *
            (Wkp.value 1 (Wkp.restrictL hsub_RR 1 (w n)) : _ → ℝ) p)
          (channelSlice (-R) R : Set _) volume :=
        (Lp.memLp χ_lp).integrable_mul (Lp.memLp _)
      have hint_g : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ χ (p 0) * f p)
          (channelSlice (-R) R : Set _) volume := hint_lp.congr_fun_ae hae_f.symm
      have hL_eq_f : L_int (w n) = ∫ p in (channelSlice (-R) R : Set _), χ (p 0) * f p := by
        rw [hL_eq (w n)]
        refine integral_congr_ae ?_
        filter_upwards [hχ_mem.coeFn_toLp,
          Wkp.value_restrictL_ae hsub_RR 1 (w n),
          ae_restrict_of_ae_restrict_of_subset hsub_RR hwf] with p h1 h2 h3
        rw [← h1, h2, h3]
      have hiter := setIntegral_channelSlice_eq_iterated_x (by linarith : -R ≤ R) hint_g
      have hsub_int : ∀ x ∈ Icc (-R) R,
          |χ x * ∫ y in (-1 : ℝ)..1, f (pt2D x y)| ≤
            B * ‖crossSectionFluxSliceL 0‖ * (1 / ((n : ℝ) + 1)) := by
        intro x hx
        have hx' := mem_Icc.1 hx
        have hsub_x : channelSlice (x - 1 / 2) (x + 1 / 2) ≤ channelSlice (-R - 1) (R + 1) :=
          channelSlice_mono (by linarith [hx'.1]) (by linarith [hx'.2])
        have hfx : ∫ y in (-1 : ℝ)..1, f (pt2D x y) =
            crossSectionFluxSliceL x (Wkp.restrictL hsub_x 1 (w n - uS)) := by
          have heq1 := (crossSectionFluxSliceL_eq_intervalIntegral x (Wkp.restrictL hsub_x 1 (w n))
            (hf_cd.mono hsub_x) ((Wkp.value_restrictL_ae hsub_x 1 (w n)).trans
              (ae_restrict_of_ae_restrict_of_subset hsub_x hwf))).2
          rw [map_sub, map_sub, hflux_uS x hx'.1 hx'.2, sub_zero, heq1]
        rw [hfx, abs_mul, mul_assoc]
        refine mul_le_mul (hB_le x hx) ?_ (abs_nonneg _) hB_nn
        refine (hflux_bd x hx'.1 hx'.2 (w n - uS)).trans ?_
        gcongr
        rw [← dist_eq_norm, dist_comm]
        exact (hw_dist n).le
      rw [hL_eq_f, hiter]
      simp_rw [pt2D_zero]
      have heq_iter : ∫ x in (-R)..R, ∫ y in (-1 : ℝ)..1, χ x * f (pt2D x y) =
          ∫ x in (-R)..R, χ x * ∫ y in (-1 : ℝ)..1, f (pt2D x y) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        exact intervalIntegral.integral_const_mul (χ x) (fun y ↦ f (pt2D x y))
      rw [heq_iter, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := B * ‖crossSectionFluxSliceL 0‖ * (1 / ((n : ℝ) + 1)))
          fun x hx ↦ ?_).trans_eq ?_
      · rw [uIoc_of_le (by linarith : -R ≤ R)] at hx
        simpa only [Real.norm_eq_abs] using hsub_int x (Ioc_subset_Icc_self hx)
      · rw [abs_of_nonneg (by linarith : 0 ≤ R - -R)]
        ring
    have hL_zero : Tendsto (fun n : ℕ ↦ L_int (w n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ hL_wn n) ?_
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using ((tendsto_const_nhds.mul h0).mul tendsto_const_nhds)
    have huS_eq : L_int uS =
        ∫ p in (channelSlice (-R) R : Set _), χ (p 0) * (Wkp.value 1 u : _ → ℝ) p := by
      rw [hL_eq uS]
      refine integral_congr_ae ?_
      have hres_eq : Wkp.restrictL hsub_RR 1 uS =
          Wkp.restrictL (channelSlice_le_channelStrip (-R) R) 1 u :=
        Wkp.restrictL_restrictL (channelSlice_le_channelStrip (-R - 1) (R + 1)) hsub_RR 1 u
      rw [hres_eq]
      filter_upwards [Wkp.value_restrictL_ae (channelSlice_le_channelStrip (-R) R) 1 u] with p hp
      rw [hp]
    rw [← huS_eq]
    exact tendsto_nhds_unique hL_lim hL_zero
  have hfin_μY : IsFiniteMeasure μY :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  let oneCross : CrossSectionL2 :=
    (memLp_const (μ := μY) (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ))
  let H : ℝ → ℂ := fun ξ ↦ ⟪oneCross, stripRealFourierLI (Wkp.value 1 u) ξ⟫_ℂ
  have hH_ae : H =ᵐ[volume] fun ξ ↦
      ∫ y in (-1 : ℝ)..1, (stripRealFourierLI (Wkp.value 1 u) ξ : ℝ → ℂ) y := by
    refine Eventually.of_forall fun ξ ↦ ?_
    dsimp only [H]
    rw [L2.inner_def, intervalIntegral.integral_of_le neg_one_le_one,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_const (μ := μY) (1 : ℂ))] with y hy
    rw [RCLike.inner_apply', hy, map_one, one_mul]
  have hH_mem : MemLp H 2 volume :=
    (innerSL ℂ oneCross).comp_memLp' (Lp.memLp _)
  have hH_zero : H =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_forall_schwartz_bochnerFourier_mul_eq_zero
      (hH_mem.locallyIntegrable one_le_two) fun Φ ↦ ?_
    have hΦ_mem : MemLp (Φ : ℝ → ℂ) 2 volume := Φ.memLp 2 volume
    have hfn_bd (n : ℕ) : ∀ᵐ x ∂volume,
        ‖((cutoffXFn n x : ℝ) : ℂ) * Φ x‖ ≤ ‖Φ x‖ := .of_forall fun x ↦ by
      rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutoffXFn_nonneg n x)]
      exact cutoffXFn_le_one n x
    have hfn_2 (n : ℕ) : MemLp (fun x : ℝ ↦ ((cutoffXFn n x : ℝ) : ℂ) * Φ x) 2 volume :=
      hΦ_mem.norm.mono'
        ((Complex.ofRealCLM.contDiff.comp
          (contDiff_cutoffXFn n)).continuous.aestronglyMeasurable.mul
          Φ.continuous.aestronglyMeasurable)
        (hfn_bd n)
    have hΦ_cut (n : ℕ) :
        ∫ ξ : ℝ,
          star (bochnerFourier (fun x ↦ ((cutoffXFn n x : ℝ) : ℂ) * Φ x) ξ) * H ξ = 0 := by
      let f_re : ℝ → ℝ := fun x ↦ cutoffXFn n x * (Φ x).re
      let f_im : ℝ → ℝ := fun x ↦ cutoffXFn n x * (Φ x).im
      have hre_cd : ContDiff ℝ ∞ f_re :=
        (contDiff_cutoffXFn n).mul (Complex.reCLM.contDiff.comp (Φ.smooth ⊤))
      have him_cd : ContDiff ℝ ∞ f_im :=
        (contDiff_cutoffXFn n).mul (Complex.imCLM.contDiff.comp (Φ.smooth ⊤))
      have hsupp_gen (g : ℝ → ℝ) (hg : ∀ x, |x| ≥ (n : ℝ) + 1 → g x = 0) :
          HasCompactSupport g := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := -(n + 1 : ℝ)) (b := n + 1)) fun x hx ↦ ?_
        by_contra hnot
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        have habs : (n : ℝ) + 1 ≤ |x| := by
          rcases hnot with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        exact hx (hg x habs)
      have hre_supp : HasCompactSupport f_re :=
        hsupp_gen f_re fun x hx ↦ by simp [f_re, cutoffXFn_eq_zero hx]
      have him_supp : HasCompactSupport f_im :=
        hsupp_gen f_im fun x hx ↦ by simp [f_im, cutoffXFn_eq_zero hx]
      let fn : ℝ → ℂ := fun x ↦ ((cutoffXFn n x : ℝ) : ℂ) * Φ x
      have hfn_int : Integrable fn volume :=
        (Φ.integrable).bdd_mul
          ((Complex.ofRealCLM.contDiff.comp
            (contDiff_cutoffXFn n)).continuous.aestronglyMeasurable)
          (.of_forall fun x ↦ by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutoffXFn_nonneg n x)]
            exact cutoffXFn_le_one n x)
      have hpl := inner_stripFourierEquiv_integrableProd
        (realStripToComplexLI (Wkp.value 1 u)) hfn_int (hfn_2 n) oneCross
      have hL_eq : ∫ ξ : ℝ, star (bochnerFourier fn ξ) * H ξ =
          ∫ ξ : ℝ, star (bochnerFourier fn ξ) *
            ⟪oneCross, stripFourierEquiv (realStripToComplexLI (Wkp.value 1 u)) ξ⟫_ℂ := by
        simp_rw [H, stripRealFourierLI_def]
      rw [hL_eq, hpl]
      have hone :
          (fun p : EuclideanSpace ℝ (Fin 2) ↦ (oneCross : ℝ → ℂ) (p 1)) =ᵐ[μStrip]
          fun _ ↦ (1 : ℂ) :=
        qmp_proj1.ae (MemLp.coeFn_toLp (memLp_const (μ := μY) (1 : ℂ)))
      have hrhs_ae : (fun p : EuclideanSpace ℝ (Fin 2) ↦
            star (fn (p 0) * (oneCross : ℝ → ℂ) (p 1)) *
              (realStripToComplexLI (Wkp.value 1 u) : _ → ℂ) p) =ᵐ[μStrip]
          fun p ↦ ((f_re (p 0) * (Wkp.value 1 u : _ → ℝ) p : ℝ) : ℂ) -
            Complex.I * ((f_im (p 0) * (Wkp.value 1 u : _ → ℝ) p : ℝ) : ℂ) := by
        filter_upwards [hone, coeFn_realStripToComplexLI (Wkp.value 1 u)] with p hp1 hp2
        rw [hp1, mul_one, hp2]
        have hstar : star (fn (p 0)) = (f_re (p 0) : ℂ) - Complex.I * (f_im (p 0) : ℂ) := by
          apply Complex.ext
          · simp [fn, f_re, Complex.mul_re]
          · simp [fn, f_im, Complex.mul_im]
        rw [hstar]
        simp only [Complex.ofReal_mul]
        ring
      have hmem_fn : MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦
            fn (p 0) * (oneCross : ℝ → ℂ) (p 1)) 2 μStrip := by
        refine (Lp.memLp (stripSectionEquiv.symm
          (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) oneCross).comp_memLp'
            (hfn_2 n)).toLp (fun x ↦ fn x • oneCross)))).ae_eq ?_
        exact stripSectionEquiv_symm_smul (hfn_2 n) oneCross
      have hmem_fn1 : MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦ fn (p 0)) 2 μStrip :=
        hmem_fn.ae_eq (by filter_upwards [hone] with p hp; rw [hp, mul_one])
      have hmem_re : MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦ f_re (p 0)) 2 μStrip :=
        (Complex.reCLM.comp_memLp' hmem_fn1).ae_eq (.of_forall fun p ↦ by simp [fn, f_re])
      have hmem_im : MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦ f_im (p 0)) 2 μStrip :=
        (Complex.imCLM.comp_memLp' hmem_fn1).ae_eq (.of_forall fun p ↦ by simp [fn, f_im])
      have hint_re_r : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦
            f_re (p 0) * (Wkp.value 1 u : _ → ℝ) p) μStrip :=
        hmem_re.integrable_mul (Lp.memLp (Wkp.value 1 u))
      have hint_im_r : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦
            f_im (p 0) * (Wkp.value 1 u : _ → ℝ) p) μStrip :=
        hmem_im.integrable_mul (Lp.memLp (Wkp.value 1 u))
      have hint_re : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦
            ((f_re (p 0) * (Wkp.value 1 u : _ → ℝ) p : ℝ) : ℂ)) μStrip :=
        Complex.ofRealCLM.integrable_comp hint_re_r
      have hint_im : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦
            Complex.I * ((f_im (p 0) * (Wkp.value 1 u : _ → ℝ) p : ℝ) : ℂ)) μStrip :=
        (Complex.ofRealCLM.integrable_comp hint_im_r).const_mul Complex.I
      rw [integral_congr_ae hrhs_ae, integral_sub hint_re hint_im,
        MeasureTheory.integral_const_mul,
        show (fun p : EuclideanSpace ℝ (Fin 2) ↦
          ((f_re (p 0) * (Wkp.value 1 u : _ → ℝ) p : ℝ) : ℂ)) =
          fun p ↦ Complex.ofRealCLM (f_re (p 0) * (Wkp.value 1 u : _ → ℝ) p) from rfl,
        show (fun p : EuclideanSpace ℝ (Fin 2) ↦
          ((f_im (p 0) * (Wkp.value 1 u : _ → ℝ) p : ℝ) : ℂ)) =
          fun p ↦ Complex.ofRealCLM (f_im (p 0) * (Wkp.value 1 u : _ → ℝ) p) from rfl,
        Complex.ofRealCLM.integral_comp_comm hint_re_r,
        Complex.ofRealCLM.integral_comp_comm hint_im_r,
        Complex.ofRealCLM_apply, Complex.ofRealCLM_apply,
        hzero_x f_re hre_cd hre_supp, hzero_x f_im him_cd him_supp]
      simp
    let H_lp : Lp ℂ 2 volume := hH_mem.toLp H
    let Φ_lp : Lp ℂ 2 volume := hΦ_mem.toLp (Φ : ℝ → ℂ)
    have hlim : Tendsto (fun n : ℕ ↦
        (hfn_2 n).toLp (fun x ↦ ((cutoffXFn n x : ℝ) : ℂ) * Φ x)) atTop (𝓝 Φ_lp) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq_tend : Tendsto (fun n : ℕ ↦
          ‖(hfn_2 n).toLp (fun x ↦ ((cutoffXFn n x : ℝ) : ℂ) * Φ x) - Φ_lp‖ ^ 2)
          atTop (𝓝 0) := by
        have h_eq (n : ℕ) :
            ‖(hfn_2 n).toLp (fun x ↦ ((cutoffXFn n x : ℝ) : ℂ) * Φ x) - Φ_lp‖ ^ 2 =
              ∫ x : ℝ, ‖(((cutoffXFn n x : ℝ) : ℂ) - 1) * Φ x‖ ^ 2 := by
          rw [lp_norm_sq_eq_integral']
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub
              ((hfn_2 n).toLp (fun x ↦ ((cutoffXFn n x : ℝ) : ℂ) * Φ x)) Φ_lp,
            (hfn_2 n).coeFn_toLp, hΦ_mem.coeFn_toLp] with x hs h1 h2
          dsimp only [Φ_lp] at hs ⊢
          rw [hs, Pi.sub_apply, h1, h2]
          congr 2; ring
        simp_rw [h_eq]
        rw [← MeasureTheory.integral_zero (μ := (volume : Measure ℝ)) (G := ℝ)]
        refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ 4 * ‖Φ x‖ ^ 2)
          (fun n ↦ ((((Complex.ofRealCLM.contDiff.comp (contDiff_cutoffXFn n)).continuous.sub
            continuous_const).aestronglyMeasurable.mul
            Φ.continuous.aestronglyMeasurable).norm).pow 2)
          ((hΦ_mem.integrable_norm_pow two_ne_zero).const_mul 4)
          (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
        · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
          have h1 : ‖(((cutoffXFn n x : ℝ) : ℂ) - 1)‖ ≤ 2 := by
            calc ‖(((cutoffXFn n x : ℝ) : ℂ) - 1)‖
                ≤ ‖((cutoffXFn n x : ℝ) : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := add_le_add (by
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutoffXFn_nonneg n x)]
                  exact cutoffXFn_le_one n x) (by simp)
              _ = 2 := by norm_num
          have h2 : ‖(((cutoffXFn n x : ℝ) : ℂ) - 1)‖ ^ 2 ≤ 4 := by
            calc ‖(((cutoffXFn n x : ℝ) : ℂ) - 1)‖ ^ 2 ≤ 2 ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) h1 2
              _ = 4 := by norm_num
          exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        · have hcut : Tendsto (fun n : ℕ ↦ cutoffXFn n x) atTop (𝓝 1) := by
            obtain ⟨N, hN⟩ := exists_nat_ge |x|
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop N] with n hn
            exact (cutoffXFn_eq_one (hN.trans (Nat.cast_le.2 hn))).symm
          have hsub : Tendsto (fun n : ℕ ↦ (((cutoffXFn n x : ℝ) : ℂ) - 1) * Φ x) atTop
              (𝓝 ((((1 : ℝ) : ℂ) - 1) * Φ x)) :=
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp hcut).sub
              tendsto_const_nhds).mul tendsto_const_nhds
          simpa using (hsub.norm.pow 2)
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    have hbf_lim : Tendsto (fun n : ℕ ↦
        Lp.bochnerPlancherelEquiv ℝ ℂ ((hfn_2 n).toLp
          (fun x ↦ ((cutoffXFn n x : ℝ) : ℂ) * Φ x))) atTop
        (𝓝 (Lp.bochnerPlancherelEquiv ℝ ℂ Φ_lp)) :=
      (Lp.bochnerPlancherelEquiv ℝ ℂ).continuous.continuousAt.tendsto.comp hlim
    have hinner_lim : Tendsto (fun n : ℕ ↦
        ⟪Lp.bochnerPlancherelEquiv ℝ ℂ ((hfn_2 n).toLp
            (fun x ↦ ((cutoffXFn n x : ℝ) : ℂ) * Φ x)), H_lp⟫_ℂ) atTop
        (𝓝 ⟪Lp.bochnerPlancherelEquiv ℝ ℂ Φ_lp, H_lp⟫_ℂ) :=
      ((innerSL ℂ).flip H_lp).continuous.continuousAt.tendsto.comp hbf_lim
    have hinner_eq (n : ℕ) :
        ⟪Lp.bochnerPlancherelEquiv ℝ ℂ ((hfn_2 n).toLp
            (fun x ↦ ((cutoffXFn n x : ℝ) : ℂ) * Φ x)), H_lp⟫_ℂ = 0 := by
      rw [← hΦ_cut n, L2.inner_def]
      refine integral_congr_ae ?_
      have hfn_int : Integrable (fun x : ℝ ↦ ((cutoffXFn n x : ℝ) : ℂ) * Φ x) volume :=
        (Φ.integrable).bdd_mul
          ((Complex.ofRealCLM.contDiff.comp
            (contDiff_cutoffXFn n)).continuous.aestronglyMeasurable)
          (.of_forall fun x ↦ by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutoffXFn_nonneg n x)]
            exact cutoffXFn_le_one n x)
      filter_upwards [hfn_int.coeFn_bochnerPlancherelEquiv_toLp (hfn_2 n), hH_mem.coeFn_toLp]
        with ξ h1 h2
      rw [h1, h2, RCLike.inner_apply', Complex.star_def]
    have hinner_Φ : ⟪Lp.bochnerPlancherelEquiv ℝ ℂ Φ_lp, H_lp⟫_ℂ =
        ∫ ξ : ℝ, star (bochnerFourier (Φ : ℝ → ℂ) ξ) * H ξ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Φ.integrable.coeFn_bochnerPlancherelEquiv_toLp hΦ_mem,
        hH_mem.coeFn_toLp] with ξ h1 h2
      rw [h1, h2, RCLike.inner_apply', Complex.star_def]
    rw [← hinner_Φ]
    exact tendsto_nhds_unique hinner_lim (tendsto_const_nhds.congr fun n ↦ (hinner_eq n).symm)
  filter_upwards [hH_ae, hH_zero] with ξ h1 h2
  exact h1.symm.trans h2

end FluxCharacterization

end TauCeti.PDE.ChannelStokes
