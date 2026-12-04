module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Quasiconformal
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import PaperLib.Analysis.CoronaCauchyBeltrami.SobolevArea
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.Sobolev.Local.Examples
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Integral.Lebesgue.Subsequence

/-!
# Absolute Continuity on Lines and Circles for Planar `W^{1,1}_{loc}` Maps

This module establishes the Cartesian and circular absolute continuity properties (ACL) and
almost-everywhere slice derivative identifications for continuous planar maps in `W^{1,1}_{loc}`:

1. **Polar / circular Hausdorff integration bridge**: expresses one-dimensional Hausdorff
   integrals (`μHE[1]`) over planar circles `Metric.sphere z₀ r` (`0 < r`) via the `circleMap`
   parametrization on `(0, 2π)` (both lower Lebesgue integrals and Bochner integrals, plus the
   integrability equivalence).
2. **Cartesian ACL and slice derivatives**: shows that any continuous `W^{1,1}_{loc}` map (or
   continuous map admitting a weak Fréchet derivative `D`) on an open planar domain `Ω ⊆ ℂ`
   satisfies `Complex.IsACLOn Ω f`, and on every closed axis-parallel rectangle
   `closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω` its horizontal and vertical slice derivatives agree a.e.
   with `D z 1` and `D z I`.
3. **Circular ACL and angular derivatives**: shows that on any closed disc `closedBall z₀ R₀ ⊆ Ω`
   (and for all `r > 0` outside a null set when `Ω = Set.univ`), for almost every radius `r`,
   `θ ↦ f (circleMap z₀ r θ)` is absolutely continuous on `[0, 2π]` with a.e. derivative
   `D (circleMap z₀ r θ) (deriv (circleMap z₀ r) θ)`.
4. **Positive and negative witnesses**: verifies the results on `Complex.affineBeltramiMap c` and
   `z ↦ (‖z‖ : ℂ)`, and shows that the discontinuous real-axis step function fails `MemWkpLoc 1`
   and circular absolute continuity on every circle centred at the origin.

## Main declarations

- `PaperLib.Complex.setLIntegral_sphere_eq_lintegral_circleMap`,
  `PaperLib.Complex.integrableOn_sphere_iff_circleMap`,
  `PaperLib.Complex.setIntegral_sphere_eq_integral_circleMap`: one-dimensional Hausdorff
  integration over planar circles `Metric.sphere z₀ r` via `circleMap z₀ r`.
- `PaperLib.Complex.isACLOn_of_hasWeakFDerivOn`, `PaperLib.Complex.isACLOn_of_memWkpLoc`:
  Cartesian ACL (`Complex.IsACLOn Ω f`) for continuous maps in `W^{1,1}_{loc}` on open planar
  domains.
- `PaperLib.Complex.ae_cartesian_deriv_of_hasWeakFDerivOn`: almost-everywhere identification of
  horizontal and vertical slice derivatives with `D · 1` and `D · I`.
- `PaperLib.Complex.ae_circle_ac_of_hasWeakFDerivOn`,
  `PaperLib.Complex.ae_circle_ac_univ_of_hasWeakFDerivOn`: circular absolute continuity and
  angular derivative identification for almost every radius.
- `PaperLib.Complex.memWkpLoc_one_affineBeltramiMap`,
  `PaperLib.Complex.ae_circle_ac_affineBeltramiMap`, `PaperLib.Complex.isACLOn_ofReal_norm`,
  `PaperLib.Complex.not_memWkpLoc_one_step`, `PaperLib.Complex.not_circle_ac_step`: positive and
  negative witnesses.

## References

- J. Väisälä, *Lectures on n-Dimensional Quasiconformal Mappings*, Lecture Notes in Mathematics
  229, Springer, Berlin–Heidelberg, 1971, doi:10.1007/bfb0061216.
- O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, Grundlehren der
  mathematischen Wissenschaften 126, Springer, 1973, doi:10.1007/978-3-642-65513-5.
- M. Marcus and V. J. Mizel, *Absolute continuity on tracks and mappings of Sobolev spaces*,
  Arch. Rational Mech. Anal. 45 (1972), no. 4, 294–320, doi:10.1007/bf00251378.
- J. Kauhanen, P. Koskela, and J. Malý, *Mappings of finite distortion: condition N*, Michigan
  Math. J. 49 (2001), no. 1, 169–181, doi:10.1307/mmj/1008719040.
-/

public section

noncomputable section

open scoped Convolution ENNReal NNReal Topology
open Complex Filter MeasureTheory Metric Set TopologicalSpace

namespace PaperLib.Complex

/-! ### Part 1: Polar / circular Hausdorff integration bridge -/

private lemma circleMap_image_Ioo_ae_eq_sphere (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    (circleMap z₀ r '' Ioo 0 (2 * Real.pi) : Set ℂ) =ᵐ[μHE[1]] sphere z₀ r := by
  refine ae_eq_set.2 ⟨?_, ?_⟩
  · have hempty : circleMap z₀ r '' Ioo 0 (2 * Real.pi) \ sphere z₀ r = ∅ := by
      ext z
      simp only [Set.mem_sdiff, mem_image, mem_empty_iff_false, iff_false, not_and, not_not]
      rintro ⟨θ, -, rfl⟩
      exact circleMap_mem_sphere z₀ hr.le θ
    rw [hempty, measure_empty]
  · have hsub : sphere z₀ r \ (circleMap z₀ r '' Ioo 0 (2 * Real.pi)) ⊆ {circleMap z₀ r 0} := by
      rintro z ⟨hzs, hzimg⟩
      have hzs' : z ∈ sphere z₀ |r| := by rwa [abs_of_pos hr]
      rw [← image_circleMap_Ioc z₀ r] at hzs'
      obtain ⟨θ, hθ, rfl⟩ := hzs'
      rcases eq_or_lt_of_le hθ.2 with h2pi | hlt
      · rw [h2pi, show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi from (zero_add _).symm,
          periodic_circleMap z₀ r 0]
        exact mem_singleton _
      · exact False.elim (hzimg ⟨θ, ⟨hθ.1, hlt⟩, rfl⟩)
    have hsing : μHE[1] ({circleMap z₀ r 0} : Set ℂ) = 0 := by
      rw [Measure.euclideanHausdorffMeasure_one]
      exact (Measure.nullSingletonClass_hausdorff ℂ zero_lt_one).measure_singleton _
    exact measure_mono_null hsub hsing

private lemma injective_fderiv_circleMap (z₀ : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    Function.Injective (fderiv ℝ (circleMap z₀ r) θ) := by
  intro a b hab
  have h1 : fderiv ℝ (circleMap z₀ r) θ a = a • deriv (circleMap z₀ r) θ := by
    rw [← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
  have h2 : fderiv ℝ (circleMap z₀ r) θ b = b • deriv (circleMap z₀ r) θ := by
    rw [← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
  rw [h1, h2] at hab
  exact smul_left_injective ℝ (deriv_circleMap_ne_zero hr.ne') hab

private lemma normDet_fderiv_circleMap (z₀ : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (fderiv ℝ (circleMap z₀ r) θ).normDet = r := by
  rw [LinearMap.normDet_eq_norm_apply_one, ContinuousLinearMap.coe_coe,
    fderiv_apply_one_eq_deriv, deriv_circleMap, norm_mul, norm_I, mul_one,
    norm_circleMap_zero, abs_of_pos hr]

/-- Nonnegative surface integration on the planar circle `Metric.sphere z₀ r` (`0 < r`) against
one-dimensional normalized Hausdorff measure `μHE[1]`, parameterized by `circleMap z₀ r` over
`Set.Ioo 0 (2 * Real.pi)`. -/
theorem setLIntegral_sphere_eq_lintegral_circleMap (z₀ : ℂ) {r : ℝ} (hr : 0 < r)
    (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in sphere z₀ r, g z ∂μHE[1] =
      ∫⁻ θ in Ioo 0 (2 * Real.pi), ENNReal.ofReal r * g (circleMap z₀ r θ) ∂volume := by
  rw [setLIntegral_congr (circleMap_image_Ioo_ae_eq_sphere z₀ hr).symm]
  have hinj : InjOn (circleMap z₀ r) (Ioo 0 (2 * Real.pi)) :=
    (injOn_circleMap_of_abs_sub_le' hr.ne' (sub_zero _).le).mono Ioo_subset_Ico_self
  have h := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul measurableSet_Ioo
    (fun θ _ ↦ (hasDerivAt_circleMap z₀ r θ).differentiableAt)
    (fun θ _ ↦ injective_fderiv_circleMap z₀ hr θ) hinj g
  rw [Module.finrank_self] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  rw [normDet_fderiv_circleMap z₀ hr θ]

/-- Integrability on `Metric.sphere z₀ r` (`0 < r`) against `μHE[1]` is equivalent to
interval integrability of `θ ↦ g (circleMap z₀ r θ)` on `0..2 * Real.pi`. -/
theorem integrableOn_sphere_iff_circleMap {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (z₀ : ℂ) {r : ℝ} (hr : 0 < r) (g : ℂ → F) :
    IntegrableOn g (sphere z₀ r) μHE[1] ↔
      IntervalIntegrable (fun θ : ℝ ↦ g (circleMap z₀ r θ)) volume 0 (2 * Real.pi) := by
  rw [IntegrableOn, Measure.restrict_congr_set (circleMap_image_Ioo_ae_eq_sphere z₀ hr).symm]
  have hinj : InjOn (circleMap z₀ r) (Ioo 0 (2 * Real.pi)) :=
    (injOn_circleMap_of_abs_sub_le' hr.ne' (sub_zero _).le).mono Ioo_subset_Ico_self
  have h := TauCeti.integrableOn_image_iff_integrableOn_normDet_fderiv_smul measurableSet_Ioo
    (fun θ _ ↦ (hasDerivAt_circleMap z₀ r θ).differentiableAt)
    (fun θ _ ↦ injective_fderiv_circleMap z₀ hr θ) hinj g
  rw [Module.finrank_self] at h
  rw [show Integrable g (μHE[1].restrict (circleMap z₀ r '' Ioo 0 (2 * Real.pi))) ↔
      IntegrableOn g (circleMap z₀ r '' Ioo 0 (2 * Real.pi)) μHE[1] from Iff.rfl, h]
  have hcong : IntegrableOn (fun θ ↦ (fderiv ℝ (circleMap z₀ r) θ).normDet • g (circleMap z₀ r θ))
      (Ioo 0 (2 * Real.pi)) ↔
      IntegrableOn (fun θ ↦ r • g (circleMap z₀ r θ)) (Ioo 0 (2 * Real.pi)) :=
    integrableOn_congr_fun (fun θ _ ↦ by rw [normDet_fderiv_circleMap z₀ hr θ]) measurableSet_Ioo
  rw [hcong, IntegrableOn,
    show (fun θ ↦ r • g (circleMap z₀ r θ)) = r • fun θ ↦ g (circleMap z₀ r θ) from rfl,
    integrable_smul_iff hr.ne', Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).symm

/-- Bochner surface integration on the planar circle `Metric.sphere z₀ r` (`0 < r`) against
one-dimensional normalized Hausdorff measure `μHE[1]`, parameterized by `circleMap z₀ r` over
`0..2 * Real.pi`. -/
theorem setIntegral_sphere_eq_integral_circleMap {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (z₀ : ℂ) {r : ℝ} (hr : 0 < r) (g : ℂ → F) :
    ∫ z in sphere z₀ r, g z ∂μHE[1] =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), r • g (circleMap z₀ r θ) := by
  rw [setIntegral_congr_set (circleMap_image_Ioo_ae_eq_sphere z₀ hr).symm]
  have hinj : InjOn (circleMap z₀ r) (Ioo 0 (2 * Real.pi)) :=
    (injOn_circleMap_of_abs_sub_le' hr.ne' (sub_zero _).le).mono Ioo_subset_Ico_self
  have h := TauCeti.integral_image_eq_integral_normDet_fderiv_smul measurableSet_Ioo
    (fun θ _ ↦ (hasDerivAt_circleMap z₀ r θ).differentiableAt)
    (fun θ _ ↦ injective_fderiv_circleMap z₀ hr θ) hinj g
  rw [Module.finrank_self] at h
  rw [h, intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by
    rw [normDet_fderiv_circleMap z₀ hr θ]

/-! ### Part 2: Local mollification and 1D slice primitives -/

private lemma exists_smooth_approx_of_hasWeakFDerivOn
    {Ω K : Set ℂ} {f : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}
    (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω)
    (hweak : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f D)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ (W : Set ℂ) (u : ℕ → ℂ → ℂ),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ Ω ∧
      (∀ n, ContDiff ℝ 1 (u n)) ∧
      TendstoUniformlyOn u f atTop W ∧
      IntegrableOn D W volume ∧
      Tendsto (fun n ↦ ∫⁻ z in W, ‖fderiv ℝ (u n) z - D z‖ₑ ∂volume) atTop (𝓝 0) := by
  obtain ⟨V, hVo, hKV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hK hΩ hKΩ
  obtain ⟨W, hWo, hKW, hWV, hWc⟩ := exists_open_between_and_isCompact_closure hK hVo hKV
  let V_op : Opens ℂ := ⟨V, hVo⟩
  let W_op : Opens ℂ := ⟨W, hWo⟩
  obtain ⟨φ, hφ_tend, hφ_sub⟩ :=
    ContDiffBump.exists_seq_sub_tsupport_subset (μ := (volume : Measure ℂ))
      (W := W_op) (Ω := V_op) hWc hWV
  let f_ext : ℂ → ℂ := V.indicator f
  let D_ext : ℂ → ℂ →L[ℝ] ℂ := V.indicator D
  let u : ℕ → ℂ → ℂ := fun n ↦
    f_ext ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip, volume]
      (φ n).normed volume
  have hf_V : IntegrableOn f V volume :=
    ((hf.mono hVΩ).integrableOn_compact hVc).mono_set subset_closure
  have hf_ext : Integrable f_ext volume :=
    (integrable_indicator_iff hVo.measurableSet).2 hf_V
  have hD_V : IntegrableOn D V volume :=
    (hweak.locallyIntegrableOn_deriv.integrableOn_compact_subset hVΩ hVc).mono_set subset_closure
  have hD_ext : Integrable D_ext volume :=
    (integrable_indicator_iff hVo.measurableSet).2 hD_V
  have hW_V : W ⊆ V := subset_closure.trans hWV
  have hW_Ω : W ⊆ Ω := hW_V.trans (subset_closure.trans hVΩ)
  have hu_cd : ∀ n, ContDiff ℝ 1 (u n) := fun n ↦ by
    have hflip : u n = (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f_ext :=
      convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)
    rw [hflip]
    exact (φ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((φ n).contDiff_normed (n := (1 : ℕ∞)))
      hf_ext.locallyIntegrable
  have hu_unif : TendstoUniformlyOn u f atTop W := by
    obtain ⟨δ, hδ, hδV⟩ := hWc.exists_cthickening_subset_open hVo hWV
    have hthick_sub : thickening δ W ⊆ cthickening δ (closure W) := fun z hz ↦ by
      obtain ⟨w, hwW, hzw⟩ := mem_thickening_iff.1 hz
      exact mem_cthickening_of_dist_le z w δ (closure W) (subset_closure hwW) hzw.le
    have hthick_V : thickening δ W ⊆ V := hthick_sub.trans hδV
    have huc_f : UniformContinuousOn f (cthickening δ (closure W)) :=
      hWc.cthickening.uniformContinuousOn_of_continuous
        (hf.mono (hδV.trans (subset_closure.trans hVΩ)))
    have huc_ext : UniformContinuousOn f_ext (thickening δ W) :=
      (huc_f.mono hthick_sub).congr fun z hz ↦ (indicator_of_mem (hthick_V hz) f).symm
    have htend_ext : TendstoUniformlyOn u f_ext atTop W := by
      have hu_eq : u = fun n ↦
          (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f_ext :=
        funext fun _ ↦ convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)
      rw [hu_eq]
      exact ContDiffBump.tendstoUniformlyOn_normed_convolution hφ_tend hδ huc_ext
        hf_ext.aestronglyMeasurable
    exact htend_ext.congr_right fun z hz ↦ indicator_of_mem (hW_V hz) f
  have hweak_V : TauCeti.HasWeakFDerivOn volume V_op f D :=
    hweak.mono (subset_closure.trans hVΩ)
  have hu_deriv : Tendsto (fun n ↦ ∫⁻ z in W, ‖fderiv ℝ (u n) z - D z‖ₑ ∂volume) atTop (𝓝 0) := by
    have hconv_D : Tendsto (fun n ↦ ∫⁻ z,
        ‖((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D_ext) z -
          D_ext z‖ₑ ∂volume) atTop (𝓝 0) :=
      TauCeti.tendsto_lintegral_enorm_normed_convolution_sub hφ_tend hD_ext
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconv_D
      (.of_forall fun _ ↦ zero_le) (.of_forall fun n ↦ ?_)
    have hball_V : ∀ z ∈ W, closedBall z (φ n).rOut ⊆ V := by
      intro z hz w hw
      have hzw : z - w ∈ tsupport ((φ n).normed volume) := by
        rw [(φ n).tsupport_normed_eq, mem_closedBall, dist_zero_right, norm_sub_rev, ← dist_eq_norm]
        exact mem_closedBall.1 hw
      simpa [V_op] using hφ_sub n z hz (z - w) hzw
    have hcongr : ∫⁻ z in W, ‖fderiv ℝ (u n) z - D z‖ₑ ∂volume =
        ∫⁻ z in W, ‖((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D_ext) z -
          D_ext z‖ₑ ∂volume := by
      refine setLIntegral_congr_fun hWo.measurableSet fun z hz ↦ ?_
      have hfd : fderiv ℝ (u n) z =
          (D_ext ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
            ℝ →L[ℝ] (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ →L[ℝ] ℂ).flip, volume] (φ n).normed volume) z :=
        hweak_V.fderiv_indicator_convolution_normed
          (memLp_one_iff_integrable.2 hf_V) (memLp_one_iff_integrable.2 hD_V)
          le_rfl le_rfl (φ n) z (hball_V z hz)
      have hflip_D :
          (D_ext ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
            ℝ →L[ℝ] (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ →L[ℝ] ℂ).flip, volume] (φ n).normed volume) z =
          ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D_ext) z :=
        congrFun (convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)) z
      rw [hfd, hflip_D, show D z = D_ext z from (indicator_of_mem (hW_V hz) D).symm]
    rw [hcongr]
    exact setLIntegral_le_lintegral _ _
  exact ⟨W, u, hWo, hKW, hW_Ω, hu_cd, hu_unif, hD_V.mono_set hW_V, hu_deriv⟩

private lemma slice_integral_eq_of_sum_lt_top
    {W : Set ℂ} {u : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}
    {γ γ' : ℝ → ℂ} {a b M : ℝ}
    (hW : IsOpen W) (hab : a ≤ b)
    (hu_cd : ∀ k, ContDiffOn ℝ 1 (u k) W)
    (hγ_maps : MapsTo γ (Icc a b) W)
    (hγ_deriv : ∀ s, HasDerivAt γ (γ' s) s)
    (hγ'_cont : Continuous γ')
    (hγ'_bd : ∀ s ∈ Icc a b, ‖γ' s‖ ≤ M)
    (hu_tend : ∀ t ∈ Icc a b, Tendsto (fun k ↦ u k (γ t)) atTop (𝓝 (f (γ t))))
    (hD_int : Integrable (fun s ↦ D (γ s)) (volume.restrict (Icc a b)))
    (hsum_lt : ∫⁻ s in Icc a b, ∑' k : ℕ, ‖fderiv ℝ (u k) (γ s) - D (γ s)‖ₑ ∂volume ≠ ⊤) :
    IntervalIntegrable (fun s ↦ D (γ s) (γ' s)) volume a b ∧
      ∀ t ∈ Icc a b, f (γ t) - f (γ a) = ∫ s in a..t, D (γ s) (γ' s) := by
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.2 fun s ↦
    (hγ_deriv s).continuousAt
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hγ'_bd a (left_mem_Icc.2 hab))
  have hg_int : IntervalIntegrable (fun s ↦ D (γ s) (γ' s)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have hmeas : AEStronglyMeasurable (fun s ↦ D (γ s) (γ' s)) (volume.restrict (Icc a b)) :=
      (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hD_int.aestronglyMeasurable.prodMk hγ'_cont.aestronglyMeasurable)
    refine (hD_int.norm.const_mul M).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (D (γ s)).le_opNorm_of_le (hγ'_bd s hs) |>.trans_eq (mul_comm _ _)
  refine ⟨hg_int, fun t ht ↦ ?_⟩
  have hsum_swap : ∑' k : ℕ, ∫⁻ s in Icc a b,
      ‖fderiv ℝ (u k) (γ s) - D (γ s)‖ₑ ∂volume ≠ ⊤ := by
    have haemeas_k : ∀ k : ℕ, AEMeasurable
        (fun s : ℝ ↦ ‖fderiv ℝ (u k) (γ s) - D (γ s)‖ₑ) (volume.restrict (Icc a b)) := fun k ↦
      (((measurable_fderiv ℝ (u k)).comp hγ_cont.measurable).aestronglyMeasurable.sub
        hD_int.aestronglyMeasurable).eNorm
    rwa [← lintegral_tsum haemeas_k]
  have htail_zero : Tendsto (fun k : ℕ ↦ ∫⁻ s in Icc a b,
      ‖fderiv ℝ (u k) (γ s) - D (γ s)‖ₑ ∂volume) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum_swap
  have hftc : ∀ k : ℕ, u k (γ t) - u k (γ a) = ∫ s in a..t, fderiv ℝ (u k) (γ s) (γ' s) := by
    intro k
    have hsub_at : uIcc a t ⊆ Icc a b := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have hhas : ∀ s ∈ uIcc a t,
        HasDerivAt (fun r : ℝ ↦ u k (γ r)) (fderiv ℝ (u k) (γ s) (γ' s)) s := fun s hs ↦
      (((hu_cd k).differentiableOn one_ne_zero).differentiableAt
        (hW.mem_nhds (hγ_maps (hsub_at hs)))).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
    have hcont_d : ContinuousOn (fun s : ℝ ↦ fderiv ℝ (u k) (γ s) (γ' s)) (uIcc a t) :=
      (((hu_cd k).continuousOn_fderiv_of_isOpen hW le_rfl).comp hγ_cont.continuousOn
        (fun _ hs ↦ hγ_maps (hsub_at hs))).clm_apply hγ'_cont.continuousOn
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hhas hcont_d.intervalIntegrable).symm
  have hrhs_tend : Tendsto (fun k : ℕ ↦ ∫ s in a..t, fderiv ℝ (u k) (γ s) (γ' s)) atTop
      (𝓝 (∫ s in a..t, D (γ s) (γ' s))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htend_mul : Tendsto (fun k : ℕ ↦ M * (∫⁻ s in Icc a b,
        ‖fderiv ℝ (u k) (γ s) - D (γ s)‖ₑ ∂volume).toReal) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((ENNReal.tendsto_toReal (by simp)).comp htail_zero)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) htend_mul
    have hsub_at : uIcc a t ⊆ Icc a b := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have hcont_k : ContinuousOn (fun s : ℝ ↦ fderiv ℝ (u k) (γ s) (γ' s)) (uIcc a t) :=
      (((hu_cd k).continuousOn_fderiv_of_isOpen hW le_rfl).comp hγ_cont.continuousOn
        (fun _ hs ↦ hγ_maps (hsub_at hs))).clm_apply hγ'_cont.continuousOn
    have hg_sub : IntervalIntegrable (fun s : ℝ ↦ D (γ s) (γ' s)) volume a t :=
      hg_int.mono_set (by rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
    rw [← intervalIntegral.integral_sub hcont_k.intervalIntegrable hg_sub]
    have hmeas_diff : AEStronglyMeasurable
        (fun s : ℝ ↦ fderiv ℝ (u k) (γ s) (γ' s) - D (γ s) (γ' s))
        (volume.restrict (Ioc a t)) :=
      (hcont_k.intervalIntegrable.sub hg_sub).aestronglyMeasurable_restrict_uIoc
        |> fun h ↦ by rwa [uIoc_of_le ht.1] at h
    calc ‖∫ s in a..t, (fderiv ℝ (u k) (γ s) (γ' s) - D (γ s) (γ' s))‖
        ≤ ∫ s in a..t, ‖fderiv ℝ (u k) (γ s) (γ' s) - D (γ s) (γ' s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ = ∫ s in Ioc a t, ‖fderiv ℝ (u k) (γ s) (γ' s) - D (γ s) (γ' s)‖ :=
          intervalIntegral.integral_of_le ht.1
      _ = (∫⁻ s in Ioc a t, ‖fderiv ℝ (u k) (γ s) (γ' s) - D (γ s) (γ' s)‖ₑ ∂volume).toReal :=
          integral_norm_eq_lintegral_eNorm hmeas_diff
      _ ≤ (ENNReal.ofReal M *
            ∫⁻ s in Icc a b, ‖fderiv ℝ (u k) (γ s) - D (γ s)‖ₑ ∂volume).toReal := by
          have hk_fin : ∫⁻ s in Icc a b, ‖fderiv ℝ (u k) (γ s) - D (γ s)‖ₑ ∂volume ≠ ⊤ :=
            ne_top_of_le_ne_top hsum_swap (le_tsum
              (fun j ↦ ∫⁻ s in Icc a b, ‖fderiv ℝ (u j) (γ s) - D (γ s)‖ₑ ∂volume) k)
          refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk_fin) ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_).trans
            (lintegral_mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
          have hsIcc : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hM_nn, ← sub_apply]
          exact ENNReal.ofReal_le_ofReal
            (((fderiv ℝ (u k) (γ s) - D (γ s)).le_opNorm_of_le (hγ'_bd s hsIcc)).trans_eq
              (mul_comm _ _))
      _ = M * (∫⁻ s in Icc a b, ‖fderiv ℝ (u k) (γ s) - D (γ s)‖ₑ ∂volume).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nn]
  have hlhs_tend : Tendsto (fun k : ℕ ↦ u k (γ t) - u k (γ a)) atTop (𝓝 (f (γ t) - f (γ a))) :=
    (hu_tend t ht).sub (hu_tend a (left_mem_Icc.2 hab))
  exact tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun k ↦ (hftc k).symm)

private lemma ae_deriv_eq_of_eq_add_intervalIntegral {g g' : ℝ → ℂ} {a b : ℝ}
    (hg' : IntervalIntegrable g' volume a b)
    (heq : ∀ t ∈ Icc a b, g t - g a = ∫ s in a..t, g' s) :
    ∀ᵐ t : ℝ ∂volume.restrict (Icc a b), deriv g t = g' t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hg'.ae_hasDerivAt_integral, volume.ae_ne a, volume.ae_ne b]
    with t ht hta htb hmem
  have hmem_u : t ∈ uIcc a b := Icc_subset_uIcc hmem
  have ha_lt : a < t := lt_of_le_of_ne hmem.1 (Ne.symm hta)
  have ht_lt : t < b := lt_of_le_of_ne hmem.2 htb
  have hd : HasDerivAt (fun s ↦ g a + ∫ x in a..s, g' x) (g' t) t :=
    (ht hmem_u a left_mem_uIcc).const_add (g a)
  have hcongr : (fun s ↦ g a + ∫ x in a..s, g' x) =ᶠ[𝓝 t] g := by
    filter_upwards [Icc_mem_nhds ha_lt ht_lt] with s hs
    rw [← heq s hs]
    abel
  exact (hd.congr_of_eventuallyEq hcongr.symm).deriv

/-! ### Part 3: Cartesian ACL and slice derivatives -/

/-- Every continuous map on an open planar domain `Ω ⊆ ℂ` admitting a weak Fréchet derivative `D`
is absolutely continuous on lines (`Complex.IsACLOn Ω f`). -/
theorem isACLOn_of_hasWeakFDerivOn {Ω : Set ℂ} {f : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}
    (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω)
    (hweak : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f D) :
    IsACLOn Ω f := by
  intro a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  obtain ⟨W, u, hWo, hRW, _, hu_cd, hu_unif, hDW, hu_deriv⟩ :=
    exists_smooth_approx_of_hasWeakFDerivOn hΩ hf hweak
      (isCompact_closedComplexRect a₁ b₁ a₂ b₂) hrect
  have hW_acl : IsACLOn W f := isACLOn_of_tendstoUniformlyOn_contDiff hWo
    (fun n ↦ (hu_cd n).contDiffOn)
    (fun _ _ _ _ _ _ hrect' ↦ hu_unif.mono hrect')
    (fun _ _ _ _ _ _ hrect' ↦ hDW.mono_set hrect')
    (fun _ _ _ _ _ _ hrect' ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hu_deriv (.of_forall fun _ ↦ zero_le)
      (.of_forall fun n ↦ lintegral_mono_set hrect'))
  exact hW_acl a₁ b₁ a₂ b₂ ha₁ ha₂ hRW

/-- **Cartesian ACL for continuous planar `W^{1,1}_{loc}` maps**: every continuous map in
`TauCeti.MemWkpLoc 1 Ω 1 f` on an open planar set `Ω ⊆ ℂ` satisfies `Complex.IsACLOn Ω f`. -/
theorem isACLOn_of_memWkpLoc {Ω : Set ℂ} {f : ℂ → ℂ} (hΩ : IsOpen Ω)
    (hf : ContinuousOn f Ω) (hw : TauCeti.MemWkpLoc 1 Ω 1 f) :
    IsACLOn Ω f := by
  obtain ⟨D, hweak, -⟩ :=
    TauCeti.MemWkpLoc.exists_weakFDeriv_of_isOpen (Ω := ⟨Ω, hΩ⟩) hw
  exact isACLOn_of_hasWeakFDerivOn hΩ hf hweak

/-- **Cartesian slice derivative identification**: for a continuous map `f` on an open set `Ω ⊆ ℂ`
with weak Fréchet derivative `D`, on every closed axis-parallel rectangle
`closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω` (`a₁ ≤ b₁`, `a₂ ≤ b₂`), for a.e. `y ∈ Icc a₂ b₂` the
horizontal slice derivative equals `D (x + y * I) 1` for a.e. `x ∈ Icc a₁ b₁`, and for a.e.
`x ∈ Icc a₁ b₁` the vertical slice derivative equals `D (x + y * I) I` for a.e. `y ∈ Icc a₂ b₂`. -/
theorem ae_cartesian_deriv_of_hasWeakFDerivOn {Ω : Set ℂ} {f : ℂ → ℂ}
    {D : ℂ → ℂ →L[ℝ] ℂ} (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω)
    (hweak : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f D)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hrect : closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω) :
    (∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
      ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
        deriv (fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * I)) x =
          D ((x : ℂ) + (y : ℂ) * I) 1) ∧
    (∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
      ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
        deriv (fun t : ℝ ↦ f ((x : ℂ) + (t : ℂ) * I)) y =
          D ((x : ℂ) + (y : ℂ) * I) I) := by
  set R : Set ℂ := closedComplexRect a₁ b₁ a₂ b₂
  obtain ⟨W, u, hWo, hRW, _, hu_cd, hu_unif, hDW, hu_deriv⟩ :=
    exists_smooth_approx_of_hasWeakFDerivOn hΩ hf hweak
      (isCompact_closedComplexRect a₁ b₁ a₂ b₂) hrect
  have hDR : IntegrableOn D R volume := hDW.mono_set hRW
  have hder_R : Tendsto (fun n ↦ ∫⁻ z in R, ‖fderiv ℝ (u n) z - D z‖ₑ ∂volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu_deriv
      (.of_forall fun _ ↦ zero_le) (.of_forall fun n ↦ lintegral_mono_set hRW)
  have haemeas_u : ∀ n, AEMeasurable (fun z ↦ ‖fderiv ℝ (u n) z - D z‖ₑ) (volume.restrict R) :=
    fun n ↦ ((measurable_fderiv ℝ (u n)).aestronglyMeasurable.sub
      hDR.aestronglyMeasurable).eNorm
  obtain ⟨nk, hnk_mono, hnk_sum⟩ :=
    TauCeti.exists_strictMono_lintegral_tsum_ne_top_of_tendsto_lintegral haemeas_u hder_R
  have hnk_top : Tendsto nk atTop atTop := hnk_mono.tendsto_atTop
  have hmp_R : MeasurePreserving _root_.Complex.measurableEquivRealProd.symm
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂)))
      (volume.restrict R) := by
    have hpre : _root_.Complex.measurableEquivRealProd.symm ⁻¹' R = Icc a₁ b₁ ×ˢ Icc a₂ b₂ := by
      ext ⟨x, y⟩; rfl
    rw [Measure.prod_restrict, ← hpre]
    exact _root_.Complex.volume_preserving_equiv_real_prod.symm.restrict_preimage_emb
      _root_.Complex.measurableEquivRealProd.symm.measurableEmbedding R
  have hsymm_eq : ∀ x y : ℝ,
      _root_.Complex.measurableEquivRealProd.symm (x, y) = (x : ℂ) + (y : ℂ) * I :=
    fun x y ↦ _root_.Complex.ext (by simp) (by simp)
  have hD_prod : Integrable (fun p : ℝ × ℝ ↦ D ((p.1 : ℂ) + (p.2 : ℂ) * I))
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) := by
    have h1 := (hmp_R.integrable_comp_emb
      _root_.Complex.measurableEquivRealProd.symm.measurableEmbedding).2 hDR
    exact h1.congr (Eventually.of_forall fun ⟨x, y⟩ ↦ by simp [hsymm_eq])
  have haemeas_sum : AEMeasurable
      (fun p : ℝ × ℝ ↦ ∑' k : ℕ,
        ‖fderiv ℝ (u (nk k)) ((p.1 : ℂ) + (p.2 : ℂ) * I) -
          D ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ₑ)
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) := by
    refine AEMeasurable.tsum fun k ↦ ?_
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ fderiv ℝ (u (nk k)) ((p.1 : ℂ) + (p.2 : ℂ) * I)) :=
      (measurable_fderiv ℝ (u (nk k))).comp
        ((continuous_ofReal.comp continuous_fst).add
          ((continuous_ofReal.comp continuous_snd).mul continuous_const)).measurable
    exact (hm1.aestronglyMeasurable.sub hD_prod.aestronglyMeasurable).eNorm
  have hsum_prod_lt :
      ∫⁻ p, ∑' k : ℕ, ‖fderiv ℝ (u (nk k)) ((p.1 : ℂ) + (p.2 : ℂ) * I) -
        D ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ₑ
        ∂((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) < ⊤ := by
    have h1 := hmp_R.lintegral_comp_emb
      _root_.Complex.measurableEquivRealProd.symm.measurableEmbedding
      (fun z ↦ ∑' k : ℕ, ‖fderiv ℝ (u (nk k)) z - D z‖ₑ)
    have h2 :
        (fun p : ℝ × ℝ ↦ ∑' k : ℕ,
          ‖fderiv ℝ (u (nk k)) (_root_.Complex.measurableEquivRealProd.symm p) -
            D (_root_.Complex.measurableEquivRealProd.symm p)‖ₑ) =
        fun p : ℝ × ℝ ↦ ∑' k : ℕ,
          ‖fderiv ℝ (u (nk k)) ((p.1 : ℂ) + (p.2 : ℂ) * I) -
            D ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ₑ := by
      funext ⟨x, y⟩; simp [hsymm_eq]
    rw [← h2, h1]
    exact hnk_sum.lt_top
  constructor
  · have hsum_y : ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
        ∫⁻ x in Icc a₁ b₁, ∑' k : ℕ,
          ‖fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) -
            D ((x : ℂ) + (y : ℂ) * I)‖ₑ ∂volume ≠ ⊤ := by
      rw [lintegral_prod_symm _ haemeas_sum] at hsum_prod_lt
      exact (ae_lt_top' (AEMeasurable.lintegral_prod_left' haemeas_sum) hsum_prod_lt.ne).mono
        fun _ hy ↦ hy.ne
    filter_upwards [hD_prod.prod_left_ae, hsum_y, ae_restrict_mem measurableSet_Icc]
      with y hDy hsumy hyIcc
    let γ : ℝ → ℂ := fun x ↦ (x : ℂ) + (y : ℂ) * I
    have hγ_maps : MapsTo γ (Icc a₁ b₁) W := fun x hx ↦
      hRW ⟨by simpa [γ] using hx, by simpa [γ] using hyIcc⟩
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ 1 s := fun s ↦
      (_root_.Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((y : ℂ) * I)
    obtain ⟨hg_int, heq⟩ := slice_integral_eq_of_sum_lt_top (M := 1) hWo ha₁
      (fun k ↦ (hu_cd (nk k)).contDiffOn) hγ_maps hγ_deriv continuous_const
      (fun _ _ ↦ (norm_one (α := ℂ)).le)
      (fun t ht ↦ (hu_unif.tendsto_at (hγ_maps ht)).comp hnk_top) hDy hsumy
    exact ae_deriv_eq_of_eq_add_intervalIntegral hg_int heq
  · have hsum_x : ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
        ∫⁻ y in Icc a₂ b₂, ∑' k : ℕ,
          ‖fderiv ℝ (u (nk k)) ((x : ℂ) + (y : ℂ) * I) -
            D ((x : ℂ) + (y : ℂ) * I)‖ₑ ∂volume ≠ ⊤ := by
      rw [lintegral_prod _ haemeas_sum] at hsum_prod_lt
      exact (ae_lt_top' (AEMeasurable.lintegral_prod_right' haemeas_sum) hsum_prod_lt.ne).mono
        fun _ hx ↦ hx.ne
    filter_upwards [hD_prod.prod_right_ae, hsum_x, ae_restrict_mem measurableSet_Icc]
      with x hDx hsumx hxIcc
    let γ : ℝ → ℂ := fun y ↦ (x : ℂ) + (y : ℂ) * I
    have hγ_maps : MapsTo γ (Icc a₂ b₂) W := fun y hy ↦
      hRW ⟨by simpa [γ] using hxIcc, by simpa [γ] using hy⟩
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ I s := fun s ↦ by
      simpa [γ] using ((_root_.Complex.ofRealCLM.hasDerivAt (x := s)).mul_const I).const_add (x : ℂ)
    obtain ⟨hg_int, heq⟩ := slice_integral_eq_of_sum_lt_top (M := 1) hWo ha₂
      (fun k ↦ (hu_cd (nk k)).contDiffOn) hγ_maps hγ_deriv continuous_const
      (fun _ _ ↦ norm_I.le) (fun t ht ↦ (hu_unif.tendsto_at (hγ_maps ht)).comp hnk_top)
      hDx hsumx
    exact ae_deriv_eq_of_eq_add_intervalIntegral hg_int heq

/-! ### Part 4: Circular ACL and angular derivatives -/

/-- **Circular ACL and angular derivatives on a disc**: for a continuous map `f` on an open
planar domain `Ω ⊆ ℂ` with weak Fréchet derivative `D` and any closed disc
`Metric.closedBall z₀ R₀ ⊆ Ω`, for almost every radius `r ∈ Set.Ioo 0 R₀`, the circle
restriction `θ ↦ f (circleMap z₀ r θ)` is absolutely continuous on `[0, 2π]` and its derivative
agrees almost everywhere on `[0, 2π]` with `D (circleMap z₀ r θ) (deriv (circleMap z₀ r) θ)`. -/
theorem ae_circle_ac_of_hasWeakFDerivOn {Ω : Set ℂ} {f : ℂ → ℂ}
    {D : ℂ → ℂ →L[ℝ] ℂ} (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω)
    (hweak : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f D)
    {z₀ : ℂ} {R₀ : ℝ} (hball : closedBall z₀ R₀ ⊆ Ω) :
    ∀ᵐ r : ℝ ∂volume.restrict (Ioo 0 R₀),
      AbsolutelyContinuousOnInterval (fun θ : ℝ ↦ f (circleMap z₀ r θ)) 0 (2 * Real.pi) ∧
      ∀ᵐ θ : ℝ ∂volume.restrict (Icc 0 (2 * Real.pi)),
        deriv (fun t : ℝ ↦ f (circleMap z₀ r t)) θ =
          D (circleMap z₀ r θ) (deriv (circleMap z₀ r) θ) := by
  obtain ⟨W, u, hWo, hKW, _, hu_cd, hu_unif, hDW, hu_deriv⟩ :=
    exists_smooth_approx_of_hasWeakFDerivOn hΩ hf hweak (isCompact_closedBall z₀ R₀) hball
  have hBW : ball z₀ R₀ ⊆ W := ball_subset_closedBall.trans hKW
  have hDB : IntegrableOn D (ball z₀ R₀) volume := hDW.mono_set hBW
  have hder_B : Tendsto (fun n ↦ ∫⁻ z in ball z₀ R₀, ‖fderiv ℝ (u n) z - D z‖ₑ ∂volume)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu_deriv
      (.of_forall fun _ ↦ zero_le) (.of_forall fun n ↦ lintegral_mono_set hBW)
  have haemeas_u : ∀ n,
      AEMeasurable (fun z ↦ ‖fderiv ℝ (u n) z - D z‖ₑ) (volume.restrict (ball z₀ R₀)) :=
    fun n ↦ ((measurable_fderiv ℝ (u n)).aestronglyMeasurable.sub
      hDB.aestronglyMeasurable).eNorm
  obtain ⟨nk, hnk_mono, hnk_sum⟩ :=
    TauCeti.exists_strictMono_lintegral_tsum_ne_top_of_tendsto_lintegral haemeas_u hder_B
  have hnk_top : Tendsto nk atTop atTop := hnk_mono.tendsto_atTop
  have hD_aesm : AEStronglyMeasurable D (volume.restrict (ball z₀ R₀)) := hDB.aestronglyMeasurable
  let D' : ℂ → ℂ →L[ℝ] ℂ := hD_aesm.mk D
  have hD'_sm : StronglyMeasurable D' := hD_aesm.stronglyMeasurable_mk
  have hD'_meas : Measurable D' := hD'_sm.measurable
  have hDD' : D =ᵐ[volume.restrict (ball z₀ R₀)] D' := hD_aesm.ae_eq_mk
  let M : Set ℂ := toMeasurable volume {z ∈ ball z₀ R₀ | D z ≠ D' z}
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM_null : volume M = 0 := by
    rw [measure_toMeasurable]
    have h1 := (ae_restrict_iff' isOpen_ball.measurableSet).1 hDD'
    simpa [ae_iff] using h1
  let G' : ℂ → ℝ≥0∞ := fun z ↦ ∑' k : ℕ, ‖fderiv ℝ (u (nk k)) z - D' z‖ₑ
  let H' : ℂ → ℝ≥0∞ := fun z ↦ ‖D' z‖ₑ
  have hG'_meas : Measurable G' :=
    Measurable.tsum fun k ↦ ((measurable_fderiv ℝ (u (nk k))).sub hD'_meas).eNorm
  have hH'_meas : Measurable H' := hD'_meas.eNorm
  have hG'_int : ∫⁻ z in ball z₀ R₀, G' z ∂volume < ⊤ := by
    have hcongr : ∫⁻ z in ball z₀ R₀, G' z ∂volume =
        ∫⁻ z in ball z₀ R₀, ∑' k : ℕ, ‖fderiv ℝ (u (nk k)) z - D z‖ₑ ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [hDD'] with z hz
      exact tsum_congr fun k ↦ by rw [hz]
    rw [hcongr]
    exact hnk_sum.lt_top
  have hH'_int : ∫⁻ z in ball z₀ R₀, H' z ∂volume < ⊤ :=
    (hDB.congr hDD').2
  have hcirc_cont : Continuous (fun p : ℝ × ℝ ↦ circleMap z₀ p.1 p.2) := by
    simp only [circleMap]
    fun_prop
  let Φ : ℝ → ℝ≥0∞ := fun r ↦
    ∫⁻ θ in Ioo 0 (2 * Real.pi), ENNReal.ofReal r * G' (circleMap z₀ r θ) ∂volume
  let Ψ : ℝ → ℝ≥0∞ := fun r ↦
    ∫⁻ θ in Ioo 0 (2 * Real.pi), ENNReal.ofReal r * H' (circleMap z₀ r θ) ∂volume
  have hΦ_meas : Measurable Φ :=
    ((ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hG'_meas.comp hcirc_cont.measurable)).lintegral_prod_right'
  have hΨ_meas : Measurable Ψ :=
    ((ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hH'_meas.comp hcirc_cont.measurable)).lintegral_prod_right'
  have hΦ_int : ∫⁻ r in Ioo 0 R₀, Φ r ∂volume ≠ ⊤ := by
    have hpolar := TauCeti.setLIntegral_ball_eq_lintegral_Ioo_setLIntegral_sphere z₀ R₀ hG'_meas
    simp only [_root_.Complex.finrank_real_complex, Nat.reduceSub] at hpolar
    have hrew : ∫⁻ r in Ioo 0 R₀, Φ r ∂volume =
        ∫⁻ r in Ioo 0 R₀, ∫⁻ z in sphere z₀ r, G' z ∂μHE[1] :=
      setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦
        (setLIntegral_sphere_eq_lintegral_circleMap z₀ hr.1 G').symm
    rw [hrew, ← hpolar]
    exact hG'_int.ne
  have hΨ_int : ∫⁻ r in Ioo 0 R₀, Ψ r ∂volume ≠ ⊤ := by
    have hpolar := TauCeti.setLIntegral_ball_eq_lintegral_Ioo_setLIntegral_sphere z₀ R₀ hH'_meas
    simp only [_root_.Complex.finrank_real_complex, Nat.reduceSub] at hpolar
    have hrew : ∫⁻ r in Ioo 0 R₀, Ψ r ∂volume =
        ∫⁻ r in Ioo 0 R₀, ∫⁻ z in sphere z₀ r, H' z ∂μHE[1] :=
      setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦
        (setLIntegral_sphere_eq_lintegral_circleMap z₀ hr.1 H').symm
    rw [hrew, ← hpolar]
    exact hH'_int.ne
  have hM_sphere : ∀ᵐ r : ℝ ∂volume.restrict (Ioo 0 R₀), μHE[1] (M ∩ sphere z₀ r) = 0 := by
    have h1 := TauCeti.ae_euclideanHausdorffMeasure_inter_sphere_eq_zero z₀ hM_null
    rw [_root_.Complex.finrank_real_complex] at h1
    exact ae_restrict_of_ae h1
  filter_upwards [ae_lt_top hΦ_meas hΦ_int, ae_lt_top hΨ_meas hΨ_int, hM_sphere,
    ae_restrict_mem measurableSet_Ioo] with r hrΦ hrΨ hrM hrIoo
  have hDD'_circ_Ioo : ∀ᵐ θ : ℝ ∂volume.restrict (Ioo 0 (2 * Real.pi)),
      D (circleMap z₀ r θ) = D' (circleMap z₀ r θ) := by
    have h0 := setLIntegral_sphere_eq_lintegral_circleMap z₀ hrIoo.1 (M.indicator (1 : ℂ → ℝ≥0∞))
    have h1 : ∫⁻ z in sphere z₀ r, M.indicator (1 : ℂ → ℝ≥0∞) z ∂μHE[1] = 0 := by
      rw [setLIntegral_indicator hM_meas]
      simpa [inter_comm] using hrM
    rw [h1, eq_comm] at h0
    have hm : Measurable fun θ : ℝ ↦
        ENNReal.ofReal r * M.indicator (1 : ℂ → ℝ≥0∞) (circleMap z₀ r θ) :=
      measurable_const.mul ((measurable_one.indicator hM_meas).comp
        (continuous_circleMap z₀ r).measurable)
    have h0' := (lintegral_eq_zero_iff hm).1 h0
    filter_upwards [h0', ae_restrict_mem measurableSet_Ioo] with θ hθ _
    have hr_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hrIoo.1).ne'
    have hind0 : M.indicator (1 : ℂ → ℝ≥0∞) (circleMap z₀ r θ) = 0 := by
      simpa [hr_ne] using hθ
    have hnotM : circleMap z₀ r θ ∉ M := fun hmM ↦ by
      simp [indicator_of_mem hmM] at hind0
    by_contra hne
    apply hnotM
    refine subset_toMeasurable _ _ ⟨?_, hne⟩
    exact sphere_subset_ball hrIoo.2 (circleMap_mem_sphere z₀ hrIoo.1.le θ)
  have hDD'_circ_Icc : ∀ᵐ θ : ℝ ∂volume.restrict (Icc 0 (2 * Real.pi)),
      D (circleMap z₀ r θ) = D' (circleMap z₀ r θ) := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hsum_circ : ∫⁻ θ in Icc 0 (2 * Real.pi),
      ∑' k : ℕ, ‖fderiv ℝ (u (nk k)) (circleMap z₀ r θ) -
        D (circleMap z₀ r θ)‖ₑ ∂volume ≠ ⊤ := by
    have hmul_eq : Φ r = ENNReal.ofReal r *
        ∫⁻ θ in Ioo 0 (2 * Real.pi), G' (circleMap z₀ r θ) ∂volume :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [hmul_eq] at hrΦ
    have hG'_Ioo : ∫⁻ θ in Ioo 0 (2 * Real.pi), G' (circleMap z₀ r θ) ∂volume < ⊤ := by
      by_contra hge
      rw [not_lt, top_le_iff] at hge
      rw [hge, ENNReal.mul_top (ENNReal.ofReal_pos.2 hrIoo.1).ne'] at hrΦ
      exact lt_irrefl ⊤ hrΦ
    have hG'_Icc : ∫⁻ θ in Icc 0 (2 * Real.pi), G' (circleMap z₀ r θ) ∂volume < ⊤ := by
      rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hcongr : ∫⁻ θ in Icc 0 (2 * Real.pi),
        ∑' k : ℕ, ‖fderiv ℝ (u (nk k)) (circleMap z₀ r θ) - D (circleMap z₀ r θ)‖ₑ ∂volume =
        ∫⁻ θ in Icc 0 (2 * Real.pi), G' (circleMap z₀ r θ) ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [hDD'_circ_Icc] with θ hθ
      exact tsum_congr fun k ↦ by simp [hθ]
    rw [hcongr]
    exact hG'_Icc.ne
  have hD_circ : Integrable (fun θ : ℝ ↦ D (circleMap z₀ r θ))
      (volume.restrict (Icc 0 (2 * Real.pi))) := by
    have hmul_eq : Ψ r = ENNReal.ofReal r *
        ∫⁻ θ in Ioo 0 (2 * Real.pi), H' (circleMap z₀ r θ) ∂volume :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [hmul_eq] at hrΨ
    have hH'_Ioo : ∫⁻ θ in Ioo 0 (2 * Real.pi), H' (circleMap z₀ r θ) ∂volume < ⊤ := by
      by_contra hge
      rw [not_lt, top_le_iff] at hge
      rw [hge, ENNReal.mul_top (ENNReal.ofReal_pos.2 hrIoo.1).ne'] at hrΨ
      exact lt_irrefl ⊤ hrΨ
    have hH'_Icc : ∫⁻ θ in Icc 0 (2 * Real.pi), H' (circleMap z₀ r θ) ∂volume < ⊤ := by
      rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hD'_circ : Integrable (fun θ : ℝ ↦ D' (circleMap z₀ r θ))
        (volume.restrict (Icc 0 (2 * Real.pi))) :=
      ⟨(hD'_sm.comp_measurable (continuous_circleMap z₀ r).measurable).aestronglyMeasurable,
        hH'_Icc⟩
    exact hD'_circ.congr (Filter.EventuallyEq.symm hDD'_circ_Icc)
  have hγ_maps : MapsTo (circleMap z₀ r) (Icc 0 (2 * Real.pi)) W := fun θ _ ↦
    hKW (sphere_subset_closedBall.trans (closedBall_subset_closedBall hrIoo.2.le)
      (circleMap_mem_sphere z₀ hrIoo.1.le θ))
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt (circleMap z₀ r) (deriv (circleMap z₀ r) θ) θ :=
    fun θ ↦ by rw [deriv_circleMap]; exact hasDerivAt_circleMap z₀ r θ
  have hγ'_cont : Continuous (deriv (circleMap z₀ r)) := by
    rw [funext (deriv_circleMap z₀ r)]
    exact (continuous_circleMap 0 r).mul continuous_const
  have hγ'_bd : ∀ θ ∈ Icc 0 (2 * Real.pi), ‖deriv (circleMap z₀ r) θ‖ ≤ r := fun θ _ ↦ by
    rw [deriv_circleMap, norm_mul, norm_I, mul_one, norm_circleMap_zero, abs_of_pos hrIoo.1]
  obtain ⟨hg_int, heq⟩ := slice_integral_eq_of_sum_lt_top (M := r) hWo Real.two_pi_pos.le
    (fun k ↦ (hu_cd (nk k)).contDiffOn) hγ_maps hγ_deriv hγ'_cont hγ'_bd
    (fun θ hθ ↦ (hu_unif.tendsto_at (hγ_maps hθ)).comp hnk_top) hD_circ hsum_circ
  refine ⟨absolutelyContinuousOnInterval_of_eq_add_intervalIntegral Real.two_pi_pos.le hg_int
      fun t ht ↦ ?_,
    ae_deriv_eq_of_eq_add_intervalIntegral hg_int heq⟩
  linear_combination heq t ht

/-- **Global circular ACL and angular derivatives**: for a continuous map `f : ℂ → ℂ` with weak
Fréchet derivative `D` on `ℂ` and any centre `z₀ : ℂ`, for almost every radius `r ∈ Set.Ioi 0`,
`θ ↦ f (circleMap z₀ r θ)` is absolutely continuous on `[0, 2π]` and its derivative agrees almost
everywhere on `[0, 2π]` with `D (circleMap z₀ r θ) (deriv (circleMap z₀ r) θ)`. -/
theorem ae_circle_ac_univ_of_hasWeakFDerivOn {f : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}
    (hf : Continuous f) (hweak : TauCeti.HasWeakFDerivOn volume ⊤ f D) (z₀ : ℂ) :
    ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
      AbsolutelyContinuousOnInterval (fun θ : ℝ ↦ f (circleMap z₀ r θ)) 0 (2 * Real.pi) ∧
      ∀ᵐ θ : ℝ ∂volume.restrict (Icc 0 (2 * Real.pi)),
        deriv (fun t : ℝ ↦ f (circleMap z₀ r t)) θ =
          D (circleMap z₀ r θ) (deriv (circleMap z₀ r) θ) := by
  have hN : ∀ N : ℕ, ∀ᵐ r : ℝ ∂volume, r ∈ Ioo 0 ((N : ℝ) + 1) →
      AbsolutelyContinuousOnInterval (fun θ : ℝ ↦ f (circleMap z₀ r θ)) 0 (2 * Real.pi) ∧
      ∀ᵐ θ : ℝ ∂volume.restrict (Icc 0 (2 * Real.pi)),
        deriv (fun t : ℝ ↦ f (circleMap z₀ r t)) θ =
          D (circleMap z₀ r θ) (deriv (circleMap z₀ r) θ) := fun N ↦ by
    rw [← ae_restrict_iff' measurableSet_Ioo]
    exact ae_circle_ac_of_hasWeakFDerivOn isOpen_univ hf.continuousOn hweak (subset_univ _)
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.2 hN] with r hr hr_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt r
  exact hr N ⟨hr_pos, hN_gt.trans (lt_add_one (N : ℝ))⟩

/-! ### Part 5: Positive and negative witnesses -/

/-- Positive non-holomorphic witness: for every `c : ℂ`, `Complex.affineBeltramiMap c` belongs to
`TauCeti.MemWkpLoc 1 Set.univ 1` (and hence satisfies `Complex.IsACLOn Set.univ`). -/
theorem memWkpLoc_one_affineBeltramiMap (c : ℂ) :
    TauCeti.MemWkpLoc 1 Set.univ 1 (affineBeltramiMap c) :=
  (contDiff_affineBeltramiMap c).contDiffOn.memWkpLoc (Ω := ⊤) (subset_univ _)

/-- Positive circular ACL witness: for every `c z₀ : ℂ`, `Complex.affineBeltramiMap c` is
absolutely continuous on `[0, 2π]` along `circleMap z₀ r` with matching angular derivative for
almost every `r > 0`. -/
theorem ae_circle_ac_affineBeltramiMap (c z₀ : ℂ) :
    ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
      AbsolutelyContinuousOnInterval
        (fun θ : ℝ ↦ affineBeltramiMap c (circleMap z₀ r θ)) 0 (2 * Real.pi) ∧
      ∀ᵐ θ : ℝ ∂volume.restrict (Icc 0 (2 * Real.pi)),
        deriv (fun t : ℝ ↦ affineBeltramiMap c (circleMap z₀ r t)) θ =
          fderiv ℝ (affineBeltramiMap c) (circleMap z₀ r θ) (deriv (circleMap z₀ r) θ) := by
  have hcd := contDiff_affineBeltramiMap c
  have hweak : TauCeti.HasWeakFDerivOn volume ⊤ (affineBeltramiMap c)
      (fderiv ℝ (affineBeltramiMap c)) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hcd.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      fun z _ ↦ differentiable_affineBeltramiMap c z
  exact ae_circle_ac_univ_of_hasWeakFDerivOn hcd.continuous hweak z₀

/-- Positive non-`C¹` witness: the continuous Lipschitz map `z ↦ (‖z‖ : ℂ)` lies in
`TauCeti.MemWkpLoc 1 Set.univ 1`, satisfies `Complex.IsACLOn Set.univ`, and is not
`ℝ`-differentiable at `0`. -/
theorem isACLOn_ofReal_norm :
    IsACLOn Set.univ (fun z : ℂ ↦ (‖z‖ : ℂ)) ∧
      ¬ DifferentiableAt ℝ (fun z : ℂ ↦ (‖z‖ : ℂ)) 0 := by
  have hw : TauCeti.MemWkpLoc 1 Set.univ 1 (fun z : ℂ ↦ (‖z‖ : ℂ)) :=
    (TauCeti.memWkpLoc_one_norm (p := 1) (U := Set.univ)).clm_comp _root_.Complex.ofRealCLM
  refine ⟨isACLOn_of_memWkpLoc isOpen_univ (continuous_ofReal.comp continuous_norm).continuousOn hw,
    fun hd ↦ ?_⟩
  have hd_abs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have h1 := _root_.Complex.reCLM.hasFDerivAt.comp (0 : ℂ) hd.hasFDerivAt
    have hc := HasFDerivAt.comp (0 : ℝ) (f := ⇑_root_.Complex.ofRealCLM) h1
      (_root_.Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ)))
    refine hc.differentiableAt.congr_of_eventuallyEq (Eventually.of_forall fun x : ℝ ↦ ?_)
    simp [_root_.Complex.ofRealCLM_apply]
  exact not_differentiableAt_abs_zero hd_abs

/-- Negative witness: the discontinuous real-axis step function fails `TauCeti.MemWkpLoc 1`,
although it is locally `L¹` and classically `ℝ`-differentiable almost everywhere. -/
theorem not_memWkpLoc_one_step :
    ¬ TauCeti.MemWkpLoc 1 Set.univ 1 (fun z : ℂ ↦ if z.re ≤ 0 then (0 : ℂ) else 1) := by
  intro hw
  have hw_re := hw.clm_comp _root_.Complex.reCLM
  obtain ⟨D, hweak, -⟩ := TauCeti.MemWkpLoc.exists_weakFDeriv_of_isOpen (Ω := ⊤) hw_re
  have hfun : (fun z : ℂ ↦ _root_.Complex.reCLM (if z.re ≤ 0 then (0 : ℂ) else 1)) =
      ({z : ℂ | 0 < z.re}.indicator fun _ ↦ (1 : ℝ)) := by
    ext z
    by_cases hz : 0 < z.re
    · have hle : ¬ z.re ≤ 0 := not_le.2 hz
      simp [hle, indicator_of_mem (show z ∈ {w : ℂ | 0 < w.re} from hz)]
    · have hle : z.re ≤ 0 := not_lt.1 hz
      simp [hle]
  rw [hfun] at hweak
  exact TauCeti.not_hasWeakFDerivOn_indicator_re_pos (Ω := ⊤) (z₀ := 0) trivial rfl D hweak

/-- Negative circular ACL witness: on every circle `Metric.sphere 0 r` (`0 < r`), the
real-axis step function fails `AbsolutelyContinuousOnInterval` along `circleMap 0 r`. -/
theorem not_circle_ac_step {r : ℝ} (hr : 0 < r) :
    ¬ AbsolutelyContinuousOnInterval
      (fun θ : ℝ ↦ if (circleMap 0 r θ).re ≤ 0 then (0 : ℂ) else 1) 0 (2 * Real.pi) := by
  intro hac
  have hc : ContinuousOn
      (fun θ : ℝ ↦ ((if (circleMap 0 r θ).re ≤ 0 then (0 : ℂ) else 1).re))
      (Icc 0 (2 * Real.pi)) := by
    refine continuous_re.comp_continuousOn ?_
    simpa [uIcc_of_le Real.two_pi_pos.le] using hac.continuousOn
  have hpre := isPreconnected_Icc.image _ hc
  have h0 : (1 : ℝ) ∈
      (fun θ : ℝ ↦ ((if (circleMap 0 r θ).re ≤ 0 then (0 : ℂ) else 1).re)) ''
        Icc 0 (2 * Real.pi) := by
    refine ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, ?_⟩
    have hre0 : ¬ (circleMap 0 r 0).re ≤ 0 := by
      simpa [circleMap_zero_re] using hr
    simp [hre0]
  have h1 : (0 : ℝ) ∈
      (fun θ : ℝ ↦ ((if (circleMap 0 r θ).re ≤ 0 then (0 : ℂ) else 1).re)) ''
        Icc 0 (2 * Real.pi) := by
    refine ⟨Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, ?_⟩
    have hre1 : (circleMap 0 r Real.pi).re ≤ 0 := by
      simpa [circleMap_zero_re] using hr.le
    simp [hre1]
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases hpre.Icc_subset h1 h0 hhalf with ⟨θ, -, hθ⟩
  by_cases hle : (circleMap 0 r θ).re ≤ 0 <;>
    simp only [hle, ↓reduceIte, zero_re, one_re] at hθ <;> norm_num at hθ

end PaperLib.Complex
