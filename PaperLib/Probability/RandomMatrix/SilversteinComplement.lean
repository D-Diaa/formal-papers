module

public import PaperLib.Probability.FreeConvolution.Multiplicative
public import PaperLib.Probability.SpikedSampleCovariance.GeneralizedMarchenkoPastur
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.ResolventTransform

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform

/-!
# Free Multiplicative Convolution and Silverstein Complementary Intervals

This module bridges the generalized Marchenko–Pastur law with Voiculescu's free multiplicative
convolution and develops the Silverstein–Choi real inverse theory on complementary intervals of the
companion spectral support.

## Main declarations

- `ProbabilityTheory.generalizedMarchenkoPasturMeasure_eq_freeMultConv`: identification of
  `generalizedMarchenkoPasturMeasure φ ν` with `freeMultConv (marchenkoPasturMeasure φ) ν`.
- `ProbabilityTheory.support_generalizedCompanionMPMeasure_union_singleton_zero` and
  `ProbabilityTheory.resolventTransform_generalizedCompanionMPMeasure_eq_of_notMem_support`:
  equality of zero-augmented supports and off-support Stieltjes relation.
- `ProbabilityTheory.silversteinSingularitySet`,
  `ProbabilityTheory.silversteinRealSingularitySet`,
  `ProbabilityTheory.silversteinZTransform`, `ProbabilityTheory.silversteinRealZ`,
  `ProbabilityTheory.silversteinRealZDeriv`, `ProbabilityTheory.silversteinVarphi`: the
  Silverstein singularity sets, complex and real `z`-transforms, derivative formula, and alignment
  ratio, with `hasDerivAt_silversteinZTransform` and `hasDerivAt_silversteinRealZ`.
- `ProbabilityTheory.silversteinChoi_mem_compl_support`,
  `ProbabilityTheory.silversteinChoi_mem_compl_support_gmp`,
  `ProbabilityTheory.silversteinChoi_compl_support_of_deriv_pos`,
  `ProbabilityTheory.silversteinChoi_bijOn_component`: Silverstein–Choi characterization of
  complementary spectral intervals (`Theorem 4.1` and `Theorem 4.2(a)–(b)` of Silverstein–Choi).
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace ProbabilityTheory

section FreeMultConvIdentification

private theorem eq_dirac_zero_of_ae_nonneg_integral_eq_zero {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hnn : ∀ᵐ t ∂ν, 0 ≤ t) (hint : Integrable (fun t : ℝ ↦ t) ν)
    (h0 : ∫ t : ℝ, t ∂ν = 0) : ν = Measure.dirac 0 := by
  have hcompl : ν ({(0 : ℝ)}ᶜ) = 0 :=
    ae_iff.mp (((integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0).mono fun t ht ↦ by simpa)
  ext s hs
  by_cases hmem : (0 : ℝ) ∈ s
  · rw [Measure.dirac_apply_of_mem hmem]
    have hsc : ν sᶜ = 0 := measure_mono_null
      (show sᶜ ⊆ ({(0 : ℝ)}ᶜ) from fun t ht h0' ↦ ht ((mem_singleton_iff.mp h0') ▸ hmem)) hcompl
    have hu : ν s + ν sᶜ = 1 := by rw [measure_add_measure_compl hs, measure_univ]
    rwa [hsc, add_zero] at hu
  · rw [Measure.dirac_apply' _ hs, indicator_of_notMem hmem]
    exact measure_mono_null
      (show s ⊆ ({(0 : ℝ)}ᶜ) from fun t ht h0' ↦ hmem ((mem_singleton_iff.mp h0') ▸ ht)) hcompl

/-- For `0 ≤ φ`, `marchenkoPasturMeasure φ` is a compactly supported nonnegative probability
measure. -/
theorem isCompactNonnegProbMeasure_marchenkoPasturMeasure {φ : ℝ} (hφ : 0 ≤ φ) :
    IsCompactNonnegProbMeasure (marchenkoPasturMeasure φ) :=
  let hsub := support_marchenkoPasturMeasure_subset φ
  isCompactNonnegProbMeasure_iff.mpr ⟨isProbabilityMeasure_marchenkoPasturMeasure hφ,
    isCompact_Icc.of_isClosed_subset Measure.isClosed_support hsub, hsub.trans Icc_subset_Ici_self⟩

private theorem resolventTransform_eq_neg_div_one_add_psi {μ : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) {z : ℂ} (hz0 : z ≠ 0) (hz : upperSupportEdge μ < ‖z‖) :
    resolventTransform μ z = -(1 + psiTransform μ z⁻¹) / z := by
  rw [resolventTransform_apply, show ∫ x : ℝ, resolvent z x ∂μ = -∫ x : ℝ, (z - (x : ℂ))⁻¹ ∂μ by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, ← neg_sub z (x : ℂ),
        inv_neg])]
  exact mul_left_cancel₀ hz0 <| by
    rw [mul_neg, mul_integral_sub_inv_eq_one_add_psiTransform_inv hμ hz0 hz]; field_simp [hz0]

/-- Explicit Voiculescu `S`-transform of `generalizedMarchenkoPasturMeasure φ ν`: for `0 < φ`,
`IsCompactNonnegProbMeasure ν`, and `∫ t, t ∂ν ≠ 0`,
`sTransform (generalizedMarchenkoPasturMeasure φ ν) =ᶠ[𝓝 0] fun w ↦ (1 + φ * w)⁻¹ *
  sTransform ν w`. -/
theorem sTransform_generalizedMarchenkoPasturMeasure {φ : ℝ} (hφ : 0 < φ) {ν : Measure ℝ}
    (hν : IsCompactNonnegProbMeasure ν) (hn₁ : ∫ t : ℝ, t ∂ν ≠ 0) :
    sTransform (generalizedMarchenkoPasturMeasure φ ν) =ᶠ[𝓝 0]
      fun w : ℂ ↦ (1 + (φ : ℂ) * w)⁻¹ * sTransform ν w := by
  set μ := generalizedMarchenkoPasturMeasure φ ν
  have hμ := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hφ hν
  have hφC : (φ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hφ.ne'
  let S : ℂ → ℂ := fun w ↦ (1 + (φ : ℂ) * w)⁻¹ * sTransform ν w
  let g : ℂ → ℂ := fun w ↦ (w / (1 + w)) * S w
  let q : ℂ → ℂ := fun w ↦ (1 + w)⁻¹ * S w
  have hS_an : AnalyticAt ℂ S 0 :=
    ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).inv
      (by norm_num)).mul (analyticAt_sTransform hν hn₁)
  have hg_an : AnalyticAt ℂ g 0 :=
    (analyticAt_id.div (analyticAt_const.add analyticAt_id) (by norm_num)).mul hS_an
  have hq_an : AnalyticAt ℂ q 0 :=
    ((analyticAt_const.add analyticAt_id).inv (by norm_num)).mul hS_an
  have hg_deriv : HasDerivAt g (q 0) 0 :=
    ((hasDerivAt_id (0 : ℂ)).mul hq_an.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by dsimp only [g, q, Pi.mul_apply, id_eq]; ring)
      |>.congr_deriv (by simp)
  have hq0 : q 0 = (((∫ t : ℝ, t ∂ν : ℝ) : ℂ))⁻¹ := by simp [q, S, sTransform_zero]
  have hq0_ne : q 0 ≠ 0 := hq0 ▸ inv_ne_zero (ofReal_ne_zero.mpr hn₁)
  let u : ℝ → ℂ := fun y ↦ ((y : ℂ) * I)⁻¹
  let ψ : ℝ → ℂ := fun y ↦ psiTransform μ (u y)
  have hu_tend : Tendsto u atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_inv_atTop_zero.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ by
      simp [u, abs_of_pos hy])
  have hu_within : Tendsto u atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend <|
      (eventually_gt_atTop (0 : ℝ)).mono fun _ hy ↦
        inv_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hy.ne') I_ne_zero)
  have hψ_tend : Tendsto ψ atTop (𝓝 0) := by
    have ht := (analyticAt_psiTransform hμ).continuousAt.tendsto
    rw [psiTransform_zero] at ht; exact ht.comp hu_tend
  have hm_tend : Tendsto (fun y : ℝ ↦ generalizedCompanionMPStieltjes φ ν ((y : ℂ) * I))
      atTop (𝓝 0) := by
    have h0 := hu_tend.neg.mul (tendsto_neg_I_mul_generalizedCompanionMPStieltjes_atTop hφ.le hν)
    rw [neg_zero, zero_mul] at h0
    refine h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
    have hz0 : ((y : ℂ) * I) ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hy.ne') I_ne_zero
    dsimp only [u]; rw [← mul_assoc]; simp only [neg_mul_neg]; rw [inv_mul_cancel₀ hz0, one_mul]
  have hψ_eq_u : ∀ᶠ y : ℝ in atTop, g (ψ y) = u y := by
    have hinv := (by simpa using hm_tend.neg : Tendsto
      (fun y : ℝ ↦ -generalizedCompanionMPStieltjes φ ν ((y : ℂ) * I)) atTop (𝓝 0)).eventually
      (psiInvTransform_psiTransform hν hn₁)
    have h1w : ∀ᶠ y : ℝ in atTop, 1 + ψ y ≠ 0 :=
      (by simpa using tendsto_const_nhds.add hψ_tend :
        Tendsto (fun y ↦ 1 + ψ y) atTop (𝓝 1)).eventually (isOpen_ne.mem_nhds one_ne_zero)
    have h1φ : ∀ᶠ y : ℝ in atTop, 1 + (φ : ℂ) * ψ y ≠ 0 :=
      (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hψ_tend) :
        Tendsto (fun y ↦ 1 + (φ : ℂ) * ψ y) atTop (𝓝 1)).eventually
        (isOpen_ne.mem_nhds one_ne_zero)
    filter_upwards [eventually_gt_atTop (max (0 : ℝ) (upperSupportEdge μ)),
      hinv, h1w, h1φ] with y hy hpi h1w_y h1φ_y
    have hy0 : 0 < y := (le_max_left _ _).trans_lt hy
    set z : ℂ := (y : ℂ) * I
    have hz_im : 0 < z.im := by simpa [z] using hy0
    have hz0 : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hy0.ne') I_ne_zero
    set m := generalizedCompanionMPStieltjes φ ν z
    have hm0 : m ≠ 0 := fun h ↦
      (im_generalizedCompanionMPStieltjes_pos hφ.le hν hz_im).ne' (congrArg Complex.im h)
    have hrel := resolventTransform_generalizedCompanionMPMeasure_eq_add_div hφ hν hz_im
    rw [resolventTransform_generalizedCompanionMPMeasure hφ.le hν hz_im,
      resolventTransform_eq_neg_div_one_add_psi hμ hz0
        (by simpa [z, abs_of_pos hy0] using (le_max_right _ _).trans_lt hy)] at hrel
    have hzm : z * m = -(1 + (φ : ℂ) * ψ y) := by
      change z * m = -(1 + (φ : ℂ) * psiTransform μ z⁻¹)
      rw [show m = (φ : ℂ) * (-(1 + psiTransform μ z⁻¹) / z) + ((φ : ℂ) - 1) / z from hrel]
      field_simp [hz0]; ring
    have hm_fix : -1 = z * m - (φ : ℂ) * ∫ t : ℝ, (t : ℂ) * m / (1 + (t : ℂ) * m) ∂ν := by
      have hmul := congrArg (· * m) (neg_inv_generalizedCompanionMPStieltjes_eq hφ.le hν hz_im)
      change -m⁻¹ * m = (z - (φ : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂ν) * m at hmul
      rw [neg_mul, inv_mul_cancel₀ hm0, sub_mul, mul_assoc (φ : ℂ), ← integral_mul_const] at hmul
      exact hmul.trans (by congr 2; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring))
    have hpsi_ν : psiTransform ν (-m) = ψ y := by
      have hint_eq : ∫ t : ℝ, (t : ℂ) * m / (1 + (t : ℂ) * m) ∂ν = -psiTransform ν (-m) := by
        rw [psiTransform_apply, ← integral_neg]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
      rw [hint_eq, hzm] at hm_fix; exact mul_left_cancel₀ hφC (by linear_combination -hm_fix)
    have hpi_s := psiInvTransform_eq_div_mul_sTransform ν (w := ψ y)
      fun h ↦ h1w_y (by linear_combination h)
    rw [hpsi_ν] at hpi
    rw [hpi] at hpi_s
    have hm_eq : -m = (1 + (φ : ℂ) * ψ y) * u y := mul_left_cancel₀ hz0 <| by
      rw [mul_neg, hzm, neg_neg]; simp only [u, z]; field_simp [hy0.ne']
    rw [hm_eq] at hpi_s
    dsimp only [g, S]
    rw [show ψ y / (1 + ψ y) * ((1 + (φ : ℂ) * ψ y)⁻¹ * sTransform ν (ψ y)) =
      (ψ y / (1 + ψ y) * sTransform ν (ψ y)) * (1 + (φ : ℂ) * ψ y)⁻¹ by ring, ← hpi_s]
    field_simp [h1φ_y]
  have hψ_ne0 : ∀ᶠ y : ℝ in atTop, ψ y ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hψ_eq_u] with y hy heq h0
    rw [h0, show g 0 = 0 by simp [g]] at heq
    exact inv_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hy.ne') I_ne_zero) heq.symm
  have hψ_within : Tendsto ψ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ψ hψ_tend hψ_ne0
  have hm1_eq : ∫ x : ℝ, x ∂μ = ∫ t : ℝ, t ∂ν := by
    have h1 : Tendsto (fun y : ℝ ↦ ψ y / u y) atTop (𝓝 ((∫ x : ℝ, x ∂μ : ℝ) : ℂ)) :=
      (((hasStrictDerivAt_psiTransform_zero hμ).hasDerivAt.tendsto_slope_zero).comp
        hu_within).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y _ ↦ by
          simp [ψ, μ, psiTransform_zero, div_eq_inv_mul])
    have h2 : Tendsto (fun y : ℝ ↦ g (ψ y) / ψ y) atTop (𝓝 (q 0)) :=
      (hg_deriv.tendsto_slope_zero.comp hψ_within).congr'
        (hψ_ne0.mono fun y _ ↦ by simp [show g 0 = 0 by simp [g], div_eq_inv_mul])
    have h3 : Tendsto (fun y : ℝ ↦ ψ y / u y) atTop (𝓝 (q 0)⁻¹) :=
      (h2.inv₀ hq0_ne).congr' (hψ_eq_u.mono fun y heq ↦ by rw [heq, inv_div])
    exact Complex.ofReal_injective <| by simpa [hq0] using tendsto_nhds_unique h1 h3
  rw [sTransform_eventuallyEq_iff_psiTransform_comp hμ (hm1_eq ▸ hn₁) hS_an.continuousAt]
  have hcomp_an : AnalyticAt ℂ (fun w : ℂ ↦ psiTransform μ (g w)) 0 :=
    (analyticAt_psiTransform hμ).comp_of_eq hg_an (by simp [g])
  change ∀ᶠ w : ℂ in 𝓝 0, psiTransform μ (g w) = id w
  rw [← hcomp_an.frequently_eq_iff_eventually_eq analyticAt_id, Filter.frequently_iff]
  intro s hs
  obtain ⟨y, hys, hy_eq⟩ := ((hψ_within.eventually hs).and hψ_eq_u).exists
  exact ⟨ψ y, hys, by dsimp only [id_eq]; rw [hy_eq]⟩

/-- Explicit Voiculescu `S`-transform of `marchenkoPasturMeasure φ` for `0 < φ`:
`sTransform (marchenkoPasturMeasure φ) =ᶠ[𝓝 0] fun w ↦ (1 + (φ : ℂ) * w)⁻¹`. -/
theorem sTransform_marchenkoPasturMeasure {φ : ℝ} (hφ : 0 < φ) :
    sTransform (marchenkoPasturMeasure φ) =ᶠ[𝓝 0] fun w : ℂ ↦ (1 + (φ : ℂ) * w)⁻¹ := by
  have hmp : generalizedMarchenkoPasturMeasure φ (Measure.dirac 1) = marchenkoPasturMeasure φ := by
    rw [generalizedMarchenkoPasturMeasure_dirac hφ zero_le_one]; simp
  rw [← hmp]
  filter_upwards [sTransform_generalizedMarchenkoPasturMeasure hφ
    (isCompactNonnegProbMeasure_dirac zero_le_one) (by simp), sTransform_dirac_one] with w h1 h2
  rw [h1, h2, mul_one]

/-- **Free multiplicative convolution identification**: for `0 < φ` and any compactly supported
nonnegative probability measure `ν`, `generalizedMarchenkoPasturMeasure φ ν` equals the free
multiplicative convolution `freeMultConv (marchenkoPasturMeasure φ) ν`. -/
theorem generalizedMarchenkoPasturMeasure_eq_freeMultConv {φ : ℝ} (hφ : 0 < φ) {ν : Measure ℝ}
    (hν : IsCompactNonnegProbMeasure ν) :
    generalizedMarchenkoPasturMeasure φ ν = freeMultConv (marchenkoPasturMeasure φ) ν := by
  have hmp := isCompactNonnegProbMeasure_marchenkoPasturMeasure hφ.le
  by_cases hn0 : ∫ t : ℝ, t ∂ν = 0
  · have := hν.isProbabilityMeasure
    rw [eq_dirac_zero_of_ae_nonneg_integral_eq_zero
      (hν.ae_mem_Icc_upperSupportEdge.mono fun _ ht ↦ ht.1)
      (hν.integrable_of_continuousOn continuousOn_id) hn0,
      generalizedMarchenkoPasturMeasure_dirac_zero hφ, freeMultConv_dirac_zero hmp]
  · have hm1_mp : ∫ x : ℝ, x ∂(marchenkoPasturMeasure φ) ≠ 0 := by
      rw [integral_id_marchenkoPasturMeasure hφ.le]; exact one_ne_zero
    have hm1_conv : ∫ x : ℝ, x ∂(freeMultConv (marchenkoPasturMeasure φ) ν) ≠ 0 := by
      rw [integral_id_freeMultConv hmp hν, integral_id_marchenkoPasturMeasure hφ.le, one_mul]
      exact hn0
    symm
    refine eq_of_sTransform_eventuallyEq (isCompactNonnegProbMeasure_freeMultConv hmp hν)
      (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hφ hν) hm1_conv ?_
    filter_upwards [sTransform_freeMultConv hmp hν hm1_mp hn0,
      sTransform_marchenkoPasturMeasure hφ,
      sTransform_generalizedMarchenkoPasturMeasure hφ hν hn0] with w h1 h2 h3
    rw [h1, h2, h3]

end FreeMultConvIdentification

section CompanionResolventIdentities

/-- **Equality of zero-augmented supports**: for `0 < φ` and `IsCompactNonnegProbMeasure ν`,
`insert 0 (generalizedCompanionMPMeasure φ ν).support =
  insert 0 (generalizedMarchenkoPasturMeasure φ ν).support`. -/
theorem support_generalizedCompanionMPMeasure_union_singleton_zero {φ : ℝ} (hφ : 0 < φ)
    {ν : Measure ℝ} (hν : IsCompactNonnegProbMeasure ν) :
    insert (0 : ℝ) (generalizedCompanionMPMeasure φ ν).support =
      insert (0 : ℝ) (generalizedMarchenkoPasturMeasure φ ν).support := by
  set μ := generalizedMarchenkoPasturMeasure φ ν
  set μt := generalizedCompanionMPMeasure φ ν
  have hφ_pos : ENNReal.ofReal φ⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hφ)).ne'
  have heq_set : ∀ U : Set ℝ, MeasurableSet U → U ⊆ ({(0 : ℝ)}ᶜ) →
      μ U = ENNReal.ofReal φ⁻¹ * μt U := fun U hUm hU ↦ by
    have h0U : (0 : ℝ) ∉ U := fun h ↦ hU h rfl
    rcases le_or_gt 1 φ with h1 | h1
    · dsimp only [μ, μt]
      rw [generalizedMarchenkoPasturMeasure_of_one_le h1 hν, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hUm, indicator_of_notMem h0U, mul_zero,
        zero_add]
    · dsimp only [μ, μt]
      rw [generalizedMarchenkoPasturMeasure_of_lt_one hφ h1 hν, smul_apply, add_apply,
        smul_apply, smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hUm, indicator_of_notMem h0U,
        mul_zero, add_zero, Measure.restrict_apply hUm, Set.inter_eq_left.mpr hU]
  have hpos_iff : ∀ V, IsOpen V → (0 < μt (V ∩ {(0 : ℝ)}ᶜ) ↔ 0 < μ (V ∩ {(0 : ℝ)}ᶜ)) :=
      fun V hVo ↦ by
    rw [heq_set _ (hVo.measurableSet.inter (measurableSet_singleton 0).compl) inter_subset_right]
    simp [pos_iff_ne_zero, hφ_pos]
  have hstep : ∀ {μ₁ μ₂ : Measure ℝ}, (∀ V, IsOpen V →
      (0 < μ₁ (V ∩ {(0 : ℝ)}ᶜ) ↔ 0 < μ₂ (V ∩ {(0 : ℝ)}ᶜ))) →
      ∀ x : ℝ, x ≠ 0 → x ∈ μ₁.support → x ∈ μ₂.support := fun h x hx0 h1 ↦ by
    rw [Measure.mem_support_iff_forall] at h1 ⊢; intro U hU
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    exact ((h V hVo).mp (h1 _ ((hVo.inter isOpen_compl_singleton).mem_nhds ⟨hxV, hx0⟩))).trans_le
      (measure_mono (inter_subset_left.trans hVU))
  ext x; rcases eq_or_ne x 0 with rfl | hx0
  · simp [mem_insert_iff]
  · simp only [mem_insert_iff, hx0, false_or]
    exact ⟨hstep hpos_iff x hx0, hstep (fun V hV ↦ (hpos_iff V hV).symm) x hx0⟩

/-- **Off-support companion-to-generalized-MP resolvent identity**: for `0 < φ`,
`IsCompactNonnegProbMeasure ν`, and `z : ℂ` outside
`((↑) : ℝ → ℂ) '' ((generalizedMarchenkoPasturMeasure φ ν).support ∪ {0})`,
`resolventTransform (generalizedCompanionMPMeasure φ ν) z =
  ((φ : ℂ) - 1) / z + (φ : ℂ) * resolventTransform (generalizedMarchenkoPasturMeasure φ ν) z`. -/
theorem resolventTransform_generalizedCompanionMPMeasure_eq_of_notMem_support {φ : ℝ} (hφ : 0 < φ)
    {ν : Measure ℝ} (hν : IsCompactNonnegProbMeasure ν) {z : ℂ}
    (hz : z ∉ ((↑) : ℝ → ℂ) '' ((generalizedMarchenkoPasturMeasure φ ν).support ∪ {0})) :
    resolventTransform (generalizedCompanionMPMeasure φ ν) z =
      ((φ : ℂ) - 1) / z +
        (φ : ℂ) * resolventTransform (generalizedMarchenkoPasturMeasure φ ν) z := by
  set μ := generalizedMarchenkoPasturMeasure φ ν
  set μt := generalizedCompanionMPMeasure φ ν
  have hz0 : z ≠ 0 := fun h ↦ hz ⟨0, Or.inr rfl, by simp [h]⟩
  have hz_μt : z ∉ algebraMap ℝ ℂ '' μt.support := fun ⟨x, hx, hxz⟩ ↦ by
    have hmem := mem_insert_of_mem 0 hx
    rw [support_generalizedCompanionMPMeasure_union_singleton_zero hφ hν] at hmem
    rcases mem_insert_iff.mp hmem with rfl | hxμ
    · exact hz0 (by simpa [Complex.coe_algebraMap] using hxz.symm)
    · exact hz ⟨x, Or.inl hxμ, by simpa [Complex.coe_algebraMap] using hxz⟩
  have hz_d0 : z ∉ algebraMap ℝ ℂ '' (Measure.dirac (0 : ℝ)).support := fun ⟨x, hx, hxz⟩ ↦ by
    have hx0 : x = 0 := by_contra fun hne ↦ absurd (by simp : (Measure.dirac (0 : ℝ)) {0}ᶜ = 0)
      ((Measure.mem_support_iff_forall x).mp hx _ (isOpen_compl_singleton.mem_nhds hne)).ne'
    subst hx0; exact hz0 (by simpa [Complex.coe_algebraMap] using hxz.symm)
  have := isProbabilityMeasure_generalizedCompanionMPMeasure hφ.le hν
  have hint_d := integrable_resolvent hz_d0
  have hint_μt := integrable_resolvent hz_μt
  have hres_d0 : resolventTransform (Measure.dirac (0 : ℝ)) z = -z⁻¹ := by
    rw [resolventTransform_dirac]; simp [resolvent, Ring.inverse_eq_inv']
  rcases le_or_gt 1 φ with h1 | h1
  · have hres : resolventTransform μ z =
        ((1 - φ⁻¹ : ℝ) : ℂ) * (-z⁻¹) + ((φ⁻¹ : ℝ) : ℂ) * resolventTransform μt z := by
      dsimp only [μ, μt]
      rw [generalizedMarchenkoPasturMeasure_of_one_le h1 hν, resolventTransform_apply,
        integral_add_measure (hint_d.smul_measure ENNReal.ofReal_ne_top)
          (hint_μt.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)),
        ENNReal.toReal_ofReal (inv_nonneg.mpr hφ.le), ← resolventTransform_apply,
        ← resolventTransform_apply, hres_d0, real_smul, real_smul]
    rw [hres]; push_cast; field_simp [hφ.ne', hz0]; ring
  · have hatom := one_sub_le_generalizedCompanionMPMeasure_real_singleton_zero hφ.le hν
    have hsplit : resolventTransform μt z =
        resolventTransform (μt.restrict ({0}ᶜ)) z + (μt.real {0} : ℂ) * (-z⁻¹) := by
      conv_lhs => rw [resolventTransform_apply,
        ← Measure.restrict_add_restrict_compl (μ := μt) (measurableSet_singleton 0)]
      rw [integral_add_measure hint_μt.restrict hint_μt.restrict, integral_singleton,
        ← resolventTransform_apply, real_smul, add_comm,
        show resolvent (R := ℝ) z (0 : ℝ) = -z⁻¹ by simp [resolvent, Ring.inverse_eq_inv']]
    have hres : resolventTransform μ z = ((φ⁻¹ : ℝ) : ℂ) *
        (resolventTransform (μt.restrict ({0}ᶜ)) z +
          ((μt.real {0} - (1 - φ) : ℝ) : ℂ) * (-z⁻¹)) := by
      dsimp only [μ, μt]
      rw [generalizedMarchenkoPasturMeasure_of_lt_one hφ h1 hν, resolventTransform_apply,
        integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hφ.le), real_smul,
        integral_add_measure hint_μt.restrict (hint_d.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hatom), real_smul,
        ← resolventTransform_apply, ← resolventTransform_apply, hres_d0]
    rw [hres, hsplit]; push_cast; field_simp [hφ.ne', hz0]; ring

/-- For a finite Borel measure `μ` on `ℝ` and `x₀ ∉ μ.support`, `x ↦ (x - x₀)⁻¹` is integrable
under `μ`. -/
theorem integrable_sub_inv_of_notMem_support {μ : Measure ℝ} [IsFiniteMeasure μ] {x₀ : ℝ}
    (hx : x₀ ∉ μ.support) : Integrable (fun x : ℝ ↦ (x - x₀)⁻¹) μ :=
  (integrable_resolvent (A := ℝ) (μ := μ) (by simpa using hx)).congr
    (ae_of_all _ fun x ↦ by simp [resolvent, Ring.inverse_eq_inv'])

/-- For a finite Borel measure `μ` on `ℝ` and `x₀ ∉ μ.support`, `x ↦ (x - x₀)⁻¹ ^ 2` is
integrable under `μ`. -/
theorem integrable_sq_sub_inv_of_notMem_support {μ : Measure ℝ} [IsFiniteMeasure μ] {x₀ : ℝ}
    (hx : x₀ ∉ μ.support) : Integrable (fun x : ℝ ↦ (x - x₀)⁻¹ ^ 2) μ := by
  by_cases hne : μ.support.Nonempty
  · have hpos := (Measure.isClosed_support.notMem_iff_infDist_pos hne).mp hx
    refine Integrable.of_bound (by fun_prop) ((Metric.infDist x₀ μ.support)⁻¹ ^ 2) ?_
    filter_upwards [ae_iff.mpr (Measure.measure_compl_support (μ := μ))] with x hxm
    have hle : Metric.infDist x₀ μ.support ≤ |x - x₀| := by
      simpa [dist_eq_norm, Real.norm_eq_abs, abs_sub_comm] using
        Metric.infDist_le_dist_of_mem (x := x₀) hxm
    rw [Real.norm_eq_abs, abs_pow, abs_inv]
    exact pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ (hpos.trans_le hle) hpos).mpr hle) 2
  · rw [Set.not_nonempty_iff_eq_empty, Measure.support_eq_empty_iff] at hne
    rw [hne]; exact integrable_zero_measure

/-- Real resolvent transform evaluated at a real number as the cast real integral
`∫ x, (x - x₀)⁻¹ ∂μ`. -/
theorem resolventTransform_eq_ofReal_integral (μ : Measure ℝ) (x₀ : ℝ) :
    resolventTransform μ (x₀ : ℂ) = ((∫ x : ℝ, (x - x₀)⁻¹ ∂μ : ℝ) : ℂ) := by
  rw [resolventTransform_apply]
  trans ∫ x : ℝ, (((x - x₀)⁻¹ : ℝ) : ℂ) ∂μ
  · exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [resolvent, Ring.inverse_eq_inv'])
  · exact integral_ofReal (𝕜 := ℂ)

/-- Real-valued resolvent integral `u ↦ ∫ x, (x - u)⁻¹ ∂μ` at `x₀ ∉ μ.support` has derivative
`∫ x, (x - x₀)⁻¹ ^ 2 ∂μ`. -/
theorem hasDerivAt_integral_sub_inv {μ : Measure ℝ} [IsFiniteMeasure μ] {x₀ : ℝ}
    (hx : x₀ ∉ μ.support) :
    HasDerivAt (fun u : ℝ ↦ ∫ x : ℝ, (x - u)⁻¹ ∂μ) (∫ x : ℝ, (x - x₀)⁻¹ ^ 2 ∂μ) x₀ :=
  (hasDerivAt_resolventTransform (A := ℝ) (μ := μ) x₀ (by simpa using hx)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by
      rw [resolventTransform_apply]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [resolvent, Ring.inverse_eq_inv']))
    |>.congr_deriv (integral_congr_ae (ae_of_all _ fun _ ↦ by
      simp [resolvent, Ring.inverse_eq_inv']))

/-- For a nonzero finite Borel measure `μ` on `ℝ` and `x₀ ∉ μ.support`,
`0 < ∫ x, (x - x₀)⁻¹ ^ 2 ∂μ`. -/
theorem integral_sq_sub_inv_pos_of_notMem_support {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {x₀ : ℝ} (hx : x₀ ∉ μ.support) : 0 < ∫ x : ℝ, (x - x₀)⁻¹ ^ 2 ∂μ := by
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun h0 ↦ ?_
  have hae : ∀ᵐ x ∂μ, (x - x₀)⁻¹ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (integrable_sq_sub_inv_of_notMem_support hx)).mp h0.symm
  have hcompl : μ ({x₀}ᶜ) = 0 := ae_iff.mp <| hae.mono fun x hxm ↦ by
    simp [sub_eq_zero.mp (inv_eq_zero.mp (sq_eq_zero_iff.mp hxm))]
  have hsing : μ {x₀} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr hx) Measure.measure_compl_support
  exact hμ <| Measure.measure_univ_eq_zero.mp <| le_antisymm
    ((measure_mono fun _ _ ↦ em _).trans ((measure_union_le {x₀} {x₀}ᶜ).trans
      (by rw [hsing, hcompl, zero_add]))) zero_le

end CompanionResolventIdentities

section SilversteinTransforms

/-- Complex Silverstein singularity set `{0} ∪ {s : ℂ | ∃ t ∈ ν.support, 1 + t * s = 0}`. -/
def silversteinSingularitySet (ν : Measure ℝ) : Set ℂ :=
  insert 0 {s : ℂ | ∃ t ∈ ν.support, 1 + (t : ℂ) * s = 0}

/-- Definitional formula for `silversteinSingularitySet`. -/
theorem silversteinSingularitySet_def (ν : Measure ℝ) :
    silversteinSingularitySet ν = insert 0 {s : ℂ | ∃ t ∈ ν.support, 1 + (t : ℂ) * s = 0} :=
  (rfl)

/-- Membership characterization for `silversteinSingularitySet`. -/
@[simp, grind =]
theorem mem_silversteinSingularitySet {ν : Measure ℝ} {s : ℂ} :
    s ∈ silversteinSingularitySet ν ↔ s = 0 ∨ ∃ t ∈ ν.support, 1 + (t : ℂ) * s = 0 :=
  Iff.rfl

/-- Real Silverstein singularity set `{0} ∪ {s : ℝ | ∃ t ∈ ν.support, 1 + t * s = 0}`. -/
def silversteinRealSingularitySet (ν : Measure ℝ) : Set ℝ :=
  insert 0 {s : ℝ | ∃ t ∈ ν.support, 1 + t * s = 0}

/-- Definitional formula for `silversteinRealSingularitySet`. -/
theorem silversteinRealSingularitySet_def (ν : Measure ℝ) :
    silversteinRealSingularitySet ν = insert 0 {s : ℝ | ∃ t ∈ ν.support, 1 + t * s = 0} :=
  (rfl)

/-- Membership characterization for `silversteinRealSingularitySet`. -/
@[simp, grind =]
theorem mem_silversteinRealSingularitySet {ν : Measure ℝ} {s : ℝ} :
    s ∈ silversteinRealSingularitySet ν ↔ s = 0 ∨ ∃ t ∈ ν.support, 1 + t * s = 0 :=
  Iff.rfl

/-- A real number `s` belongs to `silversteinRealSingularitySet ν` iff `(s : ℂ)` belongs to
`silversteinSingularitySet ν`. -/
@[grind =]
theorem ofReal_mem_silversteinSingularitySet_iff {ν : Measure ℝ} {s : ℝ} :
    (s : ℂ) ∈ silversteinSingularitySet ν ↔ s ∈ silversteinRealSingularitySet ν := by
  simp only [mem_silversteinSingularitySet, mem_silversteinRealSingularitySet, ofReal_eq_zero]
  exact ⟨by rintro (rfl | ⟨t, ht, h⟩); exacts [Or.inl rfl, Or.inr ⟨t, ht, by exact_mod_cast h⟩],
    by rintro (rfl | ⟨t, ht, h⟩); exacts [Or.inl rfl, Or.inr ⟨t, ht, by exact_mod_cast h⟩]⟩

/-- Characterization of the complex singularity complement: `s ∉ silversteinSingularitySet ν` iff
`s ≠ 0` and `-s⁻¹ ∉ ((↑) : ℝ → ℂ) '' ν.support`. -/
theorem notMem_silversteinSingularitySet_iff {ν : Measure ℝ} {s : ℂ} :
    s ∉ silversteinSingularitySet ν ↔ s ≠ 0 ∧ -s⁻¹ ∉ ((↑) : ℝ → ℂ) '' ν.support := by
  rw [mem_silversteinSingularitySet, not_or]
  refine ⟨fun ⟨hs0, hno⟩ ↦ ⟨hs0, fun ⟨t, ht, hteq⟩ ↦ hno ⟨t, ht, by
      rw [hteq]; field_simp [hs0]; norm_num⟩⟩,
    fun ⟨hs0, hno⟩ ↦ ⟨hs0, fun ⟨t, ht, hteq⟩ ↦ hno ⟨t, ht, mul_right_cancel₀ hs0 (by
      rw [neg_mul, inv_mul_cancel₀ hs0]; linear_combination hteq)⟩⟩⟩

/-- Characterization of the real singularity complement: `s ∉ silversteinRealSingularitySet ν` iff
`s ≠ 0` and `-s⁻¹ ∉ ν.support`. -/
theorem notMem_silversteinRealSingularitySet_iff {ν : Measure ℝ} {s : ℝ} :
    s ∉ silversteinRealSingularitySet ν ↔ s ≠ 0 ∧ -s⁻¹ ∉ ν.support := by
  rw [mem_silversteinRealSingularitySet, not_or]
  refine ⟨fun ⟨hs0, hno⟩ ↦ ⟨hs0, fun ht ↦ hno ⟨-s⁻¹, ht, by field_simp [hs0]; norm_num⟩⟩,
    fun ⟨hs0, hno⟩ ↦ ⟨hs0, fun ⟨t, ht, hteq⟩ ↦ hno ((show t = -s⁻¹ from mul_right_cancel₀ hs0 (by
      rw [neg_mul, inv_mul_cancel₀ hs0]; linear_combination hteq)) ▸ ht)⟩⟩

/-- The complement `(silversteinSingularitySet ν)ᶜ` is open in `ℂ`. -/
theorem isOpen_compl_silversteinSingularitySet (ν : Measure ℝ) :
    IsOpen (silversteinSingularitySet ν)ᶜ := by
  have hcl : IsClosed (((↑) : ℝ → ℂ) '' ν.support) :=
    Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ (Measure.isClosed_support (μ := ν))
  have heq : (silversteinSingularitySet ν)ᶜ =
      ({(0 : ℂ)}ᶜ) ∩ (fun s : ℂ ↦ -s⁻¹) ⁻¹' (((↑) : ℝ → ℂ) '' ν.support)ᶜ := by
    ext s; simp only [mem_compl_iff, notMem_silversteinSingularitySet_iff, mem_inter_iff,
      mem_singleton_iff, mem_preimage]
  rw [heq]
  exact ((continuousOn_id.inv₀ fun _ h ↦ h).neg).isOpen_inter_preimage
    isOpen_compl_singleton hcl.isOpen_compl

/-- The complement `(silversteinRealSingularitySet ν)ᶜ` is open in `ℝ`. -/
theorem isOpen_compl_silversteinRealSingularitySet (ν : Measure ℝ) :
    IsOpen (silversteinRealSingularitySet ν)ᶜ := by
  rw [show (silversteinRealSingularitySet ν)ᶜ = ((↑) : ℝ → ℂ) ⁻¹' (silversteinSingularitySet ν)ᶜ
    from by ext s; exact ofReal_mem_silversteinSingularitySet_iff.not.symm]
  exact (isOpen_compl_silversteinSingularitySet ν).preimage Complex.continuous_ofReal

/-- Complex Silverstein `z`-transform
`z(s) = -s⁻¹ + φ ∫ t / (1 + t s) dν(t)`. -/
noncomputable def silversteinZTransform (φ : ℝ) (ν : Measure ℝ) (s : ℂ) : ℂ :=
  -s⁻¹ + (φ : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * s) ∂ν

/-- Unapplied definitional equation for `silversteinZTransform`. -/
theorem silversteinZTransform_def (φ : ℝ) (ν : Measure ℝ) :
    silversteinZTransform φ ν =
      fun s : ℂ ↦ -s⁻¹ + (φ : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * s) ∂ν := (rfl)

/-- Pointwise evaluation formula for `silversteinZTransform`. -/
@[simp]
theorem silversteinZTransform_apply (φ : ℝ) (ν : Measure ℝ) (s : ℂ) :
    silversteinZTransform φ ν s =
      -s⁻¹ + (φ : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * s) ∂ν := (rfl)

/-- Real Silverstein `z`-transform
`z(s) = -s⁻¹ + φ ∫ t / (1 + t s) dν(t)`. -/
noncomputable def silversteinRealZ (φ : ℝ) (ν : Measure ℝ) (s : ℝ) : ℝ :=
  -s⁻¹ + φ * ∫ t : ℝ, t / (1 + t * s) ∂ν

/-- Unapplied definitional equation for `silversteinRealZ`. -/
theorem silversteinRealZ_def (φ : ℝ) (ν : Measure ℝ) :
    silversteinRealZ φ ν = fun s : ℝ ↦ -s⁻¹ + φ * ∫ t : ℝ, t / (1 + t * s) ∂ν := (rfl)

/-- Pointwise evaluation formula for `silversteinRealZ`. -/
@[simp]
theorem silversteinRealZ_apply (φ : ℝ) (ν : Measure ℝ) (s : ℝ) :
    silversteinRealZ φ ν s = -s⁻¹ + φ * ∫ t : ℝ, t / (1 + t * s) ∂ν := (rfl)

/-- Formal derivative `z'(s) = s⁻¹ ^ 2 - φ ∫ (t / (1 + t s)) ^ 2 dν(t)` of the Silverstein
`z`-transform. -/
noncomputable def silversteinRealZDeriv (φ : ℝ) (ν : Measure ℝ) (s : ℝ) : ℝ :=
  s⁻¹ ^ 2 - φ * ∫ t : ℝ, (t / (1 + t * s)) ^ 2 ∂ν

/-- Unapplied definitional equation for `silversteinRealZDeriv`. -/
theorem silversteinRealZDeriv_def (φ : ℝ) (ν : Measure ℝ) :
    silversteinRealZDeriv φ ν =
      fun s : ℝ ↦ s⁻¹ ^ 2 - φ * ∫ t : ℝ, (t / (1 + t * s)) ^ 2 ∂ν := (rfl)

/-- Pointwise evaluation formula for `silversteinRealZDeriv`. -/
@[simp]
theorem silversteinRealZDeriv_apply (φ : ℝ) (ν : Measure ℝ) (s : ℝ) :
    silversteinRealZDeriv φ ν s = s⁻¹ ^ 2 - φ * ∫ t : ℝ, (t / (1 + t * s)) ^ 2 ∂ν := (rfl)

/-- Silverstein alignment ratio `-(s * z'(s)) / z(s)`. -/
noncomputable def silversteinVarphi (φ : ℝ) (ν : Measure ℝ) (s : ℝ) : ℝ :=
  -(s * silversteinRealZDeriv φ ν s) / silversteinRealZ φ ν s

/-- Unapplied definitional equation for `silversteinVarphi`. -/
theorem silversteinVarphi_def (φ : ℝ) (ν : Measure ℝ) :
    silversteinVarphi φ ν =
      fun s : ℝ ↦ -(s * silversteinRealZDeriv φ ν s) / silversteinRealZ φ ν s := (rfl)

/-- Factorization identity for `silversteinVarphi` in terms of `silversteinRealZDeriv` and
`silversteinRealZ`. -/
theorem silversteinVarphi_eq (φ : ℝ) (ν : Measure ℝ) (s : ℝ) :
    silversteinVarphi φ ν s = -(s * silversteinRealZDeriv φ ν s) / silversteinRealZ φ ν s := (rfl)

/-- Expanded pointwise evaluation formula for `silversteinVarphi`. -/
@[simp]
theorem silversteinVarphi_apply (φ : ℝ) (ν : Measure ℝ) (s : ℝ) :
    silversteinVarphi φ ν s =
      -(s * (s⁻¹ ^ 2 - φ * ∫ t : ℝ, (t / (1 + t * s)) ^ 2 ∂ν)) /
        (-s⁻¹ + φ * ∫ t : ℝ, t / (1 + t * s) ∂ν) := (rfl)

/-- Evaluation of `silversteinZTransform` on real arguments agrees with `silversteinRealZ`. -/
theorem silversteinZTransform_ofReal (φ : ℝ) (ν : Measure ℝ) (s : ℝ) :
    silversteinZTransform φ ν (s : ℂ) = (silversteinRealZ φ ν s : ℂ) := by
  rw [silversteinZTransform_apply, silversteinRealZ_apply]
  have hint : ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * (s : ℂ)) ∂ν =
      ((∫ t : ℝ, t / (1 + t * s) ∂ν : ℝ) : ℂ) :=
    (integral_congr_ae (ae_of_all _ fun t ↦ by push_cast; rfl)).trans (integral_ofReal (𝕜 := ℂ))
  rw [hint]; push_cast; rfl

private theorem integral_ofReal_silversteinKernel_sq (ν : Measure ℝ) (s : ℝ) :
    ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * (s : ℂ))) ^ 2 ∂ν =
      ((∫ t : ℝ, (t / (1 + t * s)) ^ 2 ∂ν : ℝ) : ℂ) :=
  (integral_congr_ae (ae_of_all _ fun t ↦ by push_cast; rfl)).trans (integral_ofReal (𝕜 := ℂ))

private theorem exists_ball_bound_silversteinKernel {ν : Measure ℝ} (hν : ν.support.Nonempty)
    {s : ℂ} (hs : s ∉ silversteinSingularitySet ν) :
    ∃ r > 0, ∃ C > 0, ∀ w ∈ Metric.ball s r,
      w ≠ 0 ∧ ∀ t ∈ ν.support,
        1 + (t : ℂ) * w ≠ 0 ∧ ‖(t : ℂ) / (1 + (t : ℂ) * w)‖ ≤ C := by
  obtain ⟨hs0, hs_supp⟩ := notMem_silversteinSingularitySet_iff.mp hs
  have hcl : IsClosed (((↑) : ℝ → ℂ) '' ν.support) :=
    Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ (Measure.isClosed_support (μ := ν))
  set δ := Metric.infDist (-s⁻¹) (((↑) : ℝ → ℂ) '' ν.support)
  have hδ : 0 < δ := (hcl.notMem_iff_infDist_pos (hν.image _)).mp hs_supp
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp
    ((continuousAt_id.inv₀ hs0).neg : ContinuousAt (fun w : ℂ ↦ -w⁻¹) s) (δ / 2) (half_pos hδ)
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  refine ⟨min r₁ (‖s‖ / 2), lt_min hr₁_pos (half_pos hsn),
    (2 / ‖s‖) * (1 + 4 / (‖s‖ * δ)), by positivity, fun w hw ↦ ?_⟩
  have hwnorm : ‖s‖ / 2 ≤ ‖w‖ := by
    have := norm_sub_norm_le s w; rw [← dist_eq_norm, dist_comm] at this
    linarith [(Metric.mem_ball.mp hw).trans_le (min_le_right _ _)]
  have hw0 : w ≠ 0 := norm_pos_iff.mp ((half_pos hsn).trans_le hwnorm)
  refine ⟨hw0, fun t ht ↦ ?_⟩
  have hwt : δ / 2 ≤ ‖(t : ℂ) + w⁻¹‖ := by
    have htri := dist_triangle (-s⁻¹) (-w⁻¹) (t : ℂ)
    rw [dist_comm (-s⁻¹) (-w⁻¹), show dist (-w⁻¹) (t : ℂ) = ‖(t : ℂ) + w⁻¹‖ by
      rw [dist_comm, dist_eq_norm, sub_neg_eq_add]] at htri
    have hhr₁ : dist (-w⁻¹) (-s⁻¹) < δ / 2 :=
      hr₁ ((Metric.mem_ball.mp hw).trans_le (min_le_left _ _))
    linarith [hhr₁,
      Metric.infDist_le_dist_of_mem (s := ((↑) : ℝ → ℂ) '' ν.support) (x := -s⁻¹) ⟨t, ht, rfl⟩]
  have h1tw_norm : (‖s‖ / 2) * (δ / 2) ≤ ‖1 + (t : ℂ) * w‖ := by
    rw [show 1 + (t : ℂ) * w = w * ((t : ℂ) + w⁻¹) by field_simp [hw0]; ring, norm_mul]
    exact mul_le_mul hwnorm hwt (by positivity) (by positivity)
  have h1tw : 1 + (t : ℂ) * w ≠ 0 :=
    norm_pos_iff.mp ((mul_pos (half_pos hsn) (half_pos hδ)).trans_le h1tw_norm)
  refine ⟨h1tw, ?_⟩
  rw [show (t : ℂ) / (1 + (t : ℂ) * w) = w⁻¹ * (1 - (1 + (t : ℂ) * w)⁻¹) by
    field_simp [hw0, h1tw]; ring, norm_mul, norm_inv]
  exact mul_le_mul ((inv_anti₀ (by positivity) hwnorm).trans_eq (by ring))
    ((norm_sub_le 1 _).trans <| by
      rw [norm_one, norm_inv]
      exact add_le_add le_rfl
        ((inv_anti₀ (mul_pos (half_pos hsn) (half_pos hδ)) h1tw_norm).trans_eq (by ring)))
    (norm_nonneg _) (by positivity)

private theorem integrable_silversteinKernel_of_notMem {ν : Measure ℝ} [IsFiniteMeasure ν]
    {s : ℂ} (hs : s ∉ silversteinSingularitySet ν) :
    Integrable (fun t : ℝ ↦ (t : ℂ) / (1 + (t : ℂ) * s)) ν := by
  by_cases hne : ν.support.Nonempty
  · obtain ⟨r, hr_pos, C, _, hbd⟩ := exists_ball_bound_silversteinKernel hne hs
    exact ⟨(by fun_prop : Measurable _).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded ((ae_iff.mpr (Measure.measure_compl_support (μ := ν))).mono
        fun t ht ↦ ((hbd s (Metric.mem_ball_self hr_pos)).2 t ht).2)⟩
  · rw [Set.not_nonempty_iff_eq_empty, Measure.support_eq_empty_iff] at hne
    rw [hne]; exact integrable_zero_measure

private theorem hasDerivAt_integral_silversteinKernel {ν : Measure ℝ} [IsFiniteMeasure ν]
    {s : ℂ} (hs : s ∉ silversteinSingularitySet ν) :
    HasDerivAt (fun w : ℂ ↦ ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w) ∂ν)
      (∫ t : ℝ, -((t : ℂ) / (1 + (t : ℂ) * s)) ^ 2 ∂ν) s := by
  by_cases hne : ν.support.Nonempty
  · obtain ⟨r, hr_pos, C, _, hbd⟩ := exists_ball_bound_silversteinKernel hne hs
    let F' : ℂ → ℝ → ℂ := fun w t ↦ -((t : ℂ) / (1 + (t : ℂ) * w)) ^ 2
    have hbound : ∀ᵐ (t : ℝ) ∂ν, ∀ w ∈ Metric.ball s r, ‖F' w t‖ ≤ C ^ 2 :=
      (ae_iff.mpr (Measure.measure_compl_support (μ := ν))).mono fun t ht w hw ↦ by
        simpa only [F', norm_neg, norm_pow] using
          pow_le_pow_left₀ (norm_nonneg _) ((hbd w hw).2 t ht).2 2
    have hderiv : ∀ᵐ (t : ℝ) ∂ν, ∀ w ∈ Metric.ball s r,
        HasDerivAt (fun w : ℂ ↦ (t : ℂ) / (1 + (t : ℂ) * w)) (F' w t) w :=
      (ae_iff.mpr (Measure.measure_compl_support (μ := ν))).mono fun t ht w hw ↦ by
        have h1tw := ((hbd w hw).2 t ht).1
        exact (((hasDerivAt_const w (t : ℂ)).div ((hasDerivAt_const w (1 : ℂ)).add
          ((hasDerivAt_id w).const_mul (t : ℂ))) h1tw)).congr_deriv <| by
            dsimp only [F']; simp only [Pi.add_apply, id_eq]; field_simp [h1tw]; ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F')
      (Metric.ball_mem_nhds s hr_pos)
      (Eventually.of_forall fun _ ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
      (integrable_silversteinKernel_of_notMem hs) (by fun_prop : Measurable _).aestronglyMeasurable
      hbound (integrable_const (C ^ 2)) hderiv).2
  · rw [Set.not_nonempty_iff_eq_empty, Measure.support_eq_empty_iff] at hne
    rw [hne]; simpa using hasDerivAt_const s (0 : ℂ)

/-- Complex differentiability of `silversteinZTransform φ ν` off `silversteinSingularitySet ν`. -/
theorem hasDerivAt_silversteinZTransform {φ : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν] {s : ℂ}
    (hs : s ∉ silversteinSingularitySet ν) :
    HasDerivAt (silversteinZTransform φ ν)
      (s⁻¹ ^ 2 - (φ : ℂ) * ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * s)) ^ 2 ∂ν) s := by
  have h1 : HasDerivAt (fun w : ℂ ↦ -w⁻¹) (s⁻¹ ^ 2) s :=
    (((hasDerivAt_id s).inv (notMem_silversteinSingularitySet_iff.mp hs).1).neg).congr_deriv
      (by simp only [id_eq]; rw [neg_div, neg_neg, one_div, inv_pow])
  refine (h1.add ((hasDerivAt_integral_silversteinKernel hs).const_mul (φ : ℂ)))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp) |>.congr_deriv ?_
  rw [integral_neg, mul_neg, ← sub_eq_add_neg]

/-- Real differentiability of `silversteinRealZ φ ν` off `silversteinRealSingularitySet ν`, with
derivative `silversteinRealZDeriv φ ν s`. -/
theorem hasDerivAt_silversteinRealZ {φ : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν] {s : ℝ}
    (hs : s ∉ silversteinRealSingularitySet ν) :
    HasDerivAt (silversteinRealZ φ ν) (silversteinRealZDeriv φ ν s) s := by
  have hsC : (s : ℂ) ∉ silversteinSingularitySet ν :=
    mt ofReal_mem_silversteinSingularitySet_iff.mp hs
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_silversteinZTransform (φ := φ) hsC).comp_ofReal)
  have hfun : (Complex.reCLM ∘ fun y : ℝ ↦ silversteinZTransform φ ν (y : ℂ)) =
      silversteinRealZ φ ν := funext fun w ↦ by
    change (silversteinZTransform φ ν (w : ℂ)).re = silversteinRealZ φ ν w
    rw [silversteinZTransform_ofReal, ofReal_re]
  have hval : Complex.reCLM ((s : ℂ)⁻¹ ^ 2 - (φ : ℂ) *
        ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * (s : ℂ))) ^ 2 ∂ν) = silversteinRealZDeriv φ ν s := by
    rw [integral_ofReal_silversteinKernel_sq]
    change (((s : ℂ)⁻¹ ^ 2 - (φ : ℂ) * ((∫ t : ℝ, (t / (1 + t * s)) ^ 2 ∂ν : ℝ) : ℂ)).re) = _
    rw [← ofReal_inv, ← ofReal_pow, ← ofReal_mul, ← ofReal_sub, ofReal_re,
      silversteinRealZDeriv_apply]
  rwa [hfun, hval] at hre

/-- Imaginary part identity for `silversteinZTransform` off the singularity set:
`(silversteinZTransform φ ν s).im = s.im * ((normSq s)⁻¹ - φ * ∫ t^2 / normSq (1 + t * s) dν)`. -/
theorem im_silversteinZTransform_eq {φ : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν] {s : ℂ}
    (hs : s ∉ silversteinSingularitySet ν) :
    (silversteinZTransform φ ν s).im =
      s.im * ((Complex.normSq s)⁻¹ - φ * ∫ t : ℝ, t ^ 2 / Complex.normSq (1 + (t : ℂ) * s) ∂ν) := by
  have hswap : (∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * s) ∂ν).im =
      ∫ t : ℝ, ((t : ℂ) / (1 + (t : ℂ) * s)).im ∂ν := by
    simpa using (Complex.imCLM.integral_comp_comm (integrable_silversteinKernel_of_notMem hs)).symm
  have hpt : (fun t : ℝ ↦ ((t : ℂ) / (1 + (t : ℂ) * s)).im) =
      fun t : ℝ ↦ -(s.im * (t ^ 2 / Complex.normSq (1 + (t : ℂ) * s))) := funext fun t ↦ by
    simp only [div_im, ofReal_re, ofReal_im, zero_div, zero_sub, add_re, one_re, mul_re,
      zero_mul, sub_zero, add_im, one_im, mul_im, zero_add]; ring
  rw [silversteinZTransform_apply, add_im, neg_im, inv_im, mul_im, ofReal_re, ofReal_im,
    zero_mul, add_zero, hswap, hpt, integral_neg, integral_const_mul]
  ring

end SilversteinTransforms

section SilversteinChoiTheorems

private theorem tendsto_ofReal_add_I_nhdsWithin (u : ℝ) :
    Tendsto (fun η : ℝ ↦ (u : ℂ) + (η : ℂ) * I) (𝓝[>] 0) (𝓝 (u : ℂ)) := by
  have h0 : Tendsto (fun η : ℝ ↦ (u : ℂ) + (η : ℂ) * I) (𝓝[>] (0 : ℝ))
      (𝓝 ((u : ℂ) + ((0 : ℝ) : ℂ) * I)) :=
    tendsto_const_nhds.add
      (((Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul
        tendsto_const_nhds)
  simpa using h0

private theorem tendsto_resolventTransform_ofReal_nhdsWithin {μ : Measure ℝ} [IsFiniteMeasure μ]
    {u : ℝ} (hu : u ∉ μ.support) :
    Tendsto (fun η : ℝ ↦ resolventTransform μ ((u : ℂ) + (η : ℂ) * I))
      (𝓝[>] 0) (𝓝 ((∫ x : ℝ, (x - u)⁻¹ ∂μ : ℝ) : ℂ)) := by
  have huC : (u : ℂ) ∉ algebraMap ℝ ℂ '' μ.support := fun ⟨x, hxm, hxu⟩ ↦
    hu ((Complex.ofReal_injective (by simpa [Complex.coe_algebraMap] using hxu)) ▸ hxm)
  rw [← resolventTransform_eq_ofReal_integral]
  exact (hasDerivAt_resolventTransform (A := ℂ) (μ := μ) (u : ℂ) huC).continuousAt.tendsto.comp
    (tendsto_ofReal_add_I_nhdsWithin u)

private theorem lintegral_inv_sq_eq_top {a b t δ c : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (htab : Icc t (t + δ) ⊆ Ioo a b) :
    ∫⁻ v in Ioo a b, ENNReal.ofReal (c / (v - t) ^ 2) ∂volume = ⊤ := by
  by_contra hne
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
  let N : ℕ := max n 1
  have hn_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by positivity)
  let η : ℝ := min δ (c / N)
  have hη_pos : 0 < η := lt_min hδ (div_pos hc hn_pos)
  have hsub : Ioo t (t + η) ⊆ Ioo a b :=
    (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc_right (by linarith [min_le_left δ (c / N)]))).trans htab
  have hlow : (N : ℝ≥0∞) ≤ ∫⁻ v in Ioo a b, ENNReal.ofReal (c / (v - t) ^ 2) ∂volume := calc
    (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := by simp
    _ ≤ ENNReal.ofReal (c / η) := ENNReal.ofReal_le_ofReal <| (le_div_iff₀ hη_pos).mpr <|
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hn_pos.le).trans_eq
          (mul_div_cancel₀ _ hn_pos.ne')
    _ = ENNReal.ofReal (c / η ^ 2) * volume (Ioo t (t + η)) := by
        rw [Real.volume_Ioo, add_sub_cancel_left, ← ENNReal.ofReal_mul (by positivity),
          show c / η ^ 2 * η = c / η by field_simp [hη_pos.ne']]
    _ = ∫⁻ _ in Ioo t (t + η), ENNReal.ofReal (c / η ^ 2) ∂volume := (setLIntegral_const _ _).symm
    _ ≤ _ := (setLIntegral_mono' measurableSet_Ioo fun v hv ↦ ENNReal.ofReal_le_ofReal <|
        div_le_div_of_nonneg_left hc.le (sq_pos_of_pos (sub_pos.mpr hv.1))
          (pow_le_pow_left₀ (sub_pos.mpr hv.1).le (by linarith [hv.2]) 2)).trans
        (lintegral_mono_set hsub)
  exact not_le_of_gt (hn.trans_le (Nat.cast_le.mpr (le_max_left n 1))) hlow

private theorem companion_notMem_sing_and_realZ_eq {φ : ℝ} (hφ : 0 < φ) {ν : Measure ℝ}
    (hν : IsCompactNonnegProbMeasure ν) {x₀ : ℝ}
    (hx : x₀ ∉ (generalizedCompanionMPMeasure φ ν).support) :
    let s : ℝ := ∫ x : ℝ, (x - x₀)⁻¹ ∂(generalizedCompanionMPMeasure φ ν)
    s ∉ silversteinRealSingularitySet ν ∧ silversteinRealZ φ ν s = x₀ := by
  set μt := generalizedCompanionMPMeasure φ ν
  have := hν.isProbabilityMeasure
  have := isProbabilityMeasure_generalizedCompanionMPMeasure hφ.le hν
  let mReal : ℝ → ℝ := fun u ↦ ∫ x : ℝ, (x - u)⁻¹ ∂μt
  change mReal x₀ ∉ silversteinRealSingularitySet ν ∧ silversteinRealZ φ ν (mReal x₀) = x₀
  have hm_tend : ∀ u : ℝ, u ∉ μt.support →
      Tendsto (fun η : ℝ ↦ generalizedCompanionMPStieltjes φ ν ((u : ℂ) + (η : ℂ) * I))
        (𝓝[>] 0) (𝓝 ((mReal u : ℝ) : ℂ)) := fun u hu ↦
    (tendsto_resolventTransform_ofReal_nhdsWithin hu).congr'
      (eventually_of_mem self_mem_nhdsWithin fun η (hη : 0 < η) ↦
        resolventTransform_generalizedCompanionMPMeasure hφ.le hν (by simpa using hη))
  have hs0 : mReal x₀ ≠ 0 := fun h0 ↦ by
    let f : ℝ → ℝ := fun η ↦ ‖generalizedCompanionMPStieltjes φ ν ((x₀ : ℂ) + (η : ℂ) * I)‖
    have hf0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by simpa [f, h0] using (hm_tend x₀ hx).norm
    have hbd_ev : ∀ᶠ η : ℝ in 𝓝[>] 0, f η * upperSupportEdge ν ≤ 1 / 2 ∧ η < 1 :=
      ((by simpa using hf0.mul_const (upperSupportEdge ν) :
        Tendsto (fun η ↦ f η * upperSupportEdge ν) (𝓝[>] 0) (𝓝 0)).eventually
          (Iic_mem_nhds (by norm_num))).and (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))
    have h1_tend : Tendsto (fun η ↦ f η * (|x₀| + 1 + φ * (2 * upperSupportEdge ν)))
        (𝓝[>] 0) (𝓝 0) := by simpa using hf0.mul_const _
    have h_ge : ∀ᶠ η : ℝ in 𝓝[>] 0,
        (1 : ℝ) ≤ f η * (|x₀| + 1 + φ * (2 * upperSupportEdge ν)) := by
      filter_upwards [self_mem_nhdsWithin, hbd_ev] with η (hη : 0 < η) ⟨hm_bd, hη1⟩
      set z : ℂ := (x₀ : ℂ) + (η : ℂ) * I; have hz_im : 0 < z.im := by simpa [z] using hη
      set m := generalizedCompanionMPStieltjes φ ν z
      have hm_ne : m ≠ 0 := fun hm ↦
        (im_generalizedCompanionMPStieltjes_pos hφ.le hν hz_im).ne' (congrArg Complex.im hm)
      have hbd_ae : ∀ᵐ t : ℝ ∂ν, ‖(t : ℂ) / (1 + (t : ℂ) * m)‖ ≤ 2 * upperSupportEdge ν :=
        hν.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ by
          have h1 := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * m))
          rw [norm_one, sub_neg_eq_add, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
            abs_of_nonneg ht.1] at h1
          have hden : (1 / 2 : ℝ) ≤ ‖1 + (t : ℂ) * m‖ := by
            linarith [((mul_le_mul_of_nonneg_right ht.2 (norm_nonneg m)).trans_eq
              (mul_comm _ _)).trans hm_bd]
          rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact (div_le_div₀ hν.upperSupportEdge_nonneg ht.2 (by norm_num : (0 : ℝ) < 1 / 2)
            hden).trans_eq (by ring)
      have hint_bd : ‖∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * m) ∂ν‖ ≤ 2 * upperSupportEdge ν :=
        (norm_integral_le_of_norm_le_const hbd_ae).trans_eq (by rw [probReal_univ, mul_one])
      have hinv_bd : ‖m⁻¹‖ ≤ |x₀| + 1 + φ * (2 * upperSupportEdge ν) := by
        rw [← norm_neg m⁻¹, neg_inv_generalizedCompanionMPStieltjes_eq hφ.le hν hz_im]
        have hz_bd : ‖z‖ ≤ |x₀| + 1 := (norm_add_le _ _).trans <| by
          simp [abs_of_pos hη]; linarith
        refine (norm_sub_le _ _).trans (add_le_add hz_bd ?_)
        rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hφ]
        exact mul_le_mul_of_nonneg_left hint_bd hφ.le
      calc (1 : ℝ) = ‖m‖ * ‖m⁻¹‖ := by rw [norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hm_ne)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hinv_bd (norm_nonneg _)
    linarith [ge_of_tendsto h1_tend h_ge]
  have hnot_supp : -(mReal x₀)⁻¹ ∉ ν.support := fun ht₀ ↦ by
    set t₀ := -(mReal x₀)⁻¹; have ht₀_ne : t₀ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hs0)
    obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ :=
      Metric.isOpen_iff.mp (Measure.isClosed_support (μ := μt)).isOpen_compl x₀ hx
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.continuousAt_iff.mp
      ((hasDerivAt_integral_sub_inv hx).continuousAt.const_mul (mReal x₀))
      (mReal x₀ * mReal x₀ / 2) (half_pos (mul_self_pos.mpr hs0))
    set r := min (ε₀ / 2) (ε₁ / 2); have hr_pos : 0 < r := lt_min (half_pos hε₀_pos)
      (half_pos hε₁_pos)
    have hball_sub : Icc (x₀ - r) (x₀ + r) ⊆ Metric.ball x₀ ε₀ := fun u hu ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : r < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀_pos)
      constructor <;> linarith [hu.1, hu.2]
    have hm_sign : ∀ u ∈ Icc (x₀ - r) (x₀ + r), 0 < mReal x₀ * mReal u ∧ mReal u ≠ 0 :=
        fun u hu ↦ by
      have hud : dist u x₀ < ε₁ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : r < ε₁ := (min_le_right _ _).trans_lt (half_lt_self hε₁_pos)
        constructor <;> linarith [hu.1, hu.2]
      have hdist := hε₁ hud; rw [Real.dist_eq, abs_lt] at hdist
      have hpos : 0 < mReal x₀ * mReal u := by linarith [hdist.1]
      exact ⟨hpos, fun h0 ↦ by simp [h0] at hpos⟩
    have hm_mono : StrictMonoOn mReal (Icc (x₀ - r) (x₀ + r)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun u hu ↦ (hasDerivAt_integral_sub_inv (hε₀_ball (hball_sub hu))).continuousAt
          |>.continuousWithinAt)
        fun u hu ↦ by
          have hub := hε₀_ball (hball_sub (interior_subset hu))
          rw [(hasDerivAt_integral_sub_inv hub).deriv]
          exact integral_sq_sub_inv_pos_of_notMem_support (IsProbabilityMeasure.ne_zero (μ := μt))
            hub
    let w : ℝ → ℝ := fun u ↦ -(mReal u)⁻¹
    have hw_cont : ContinuousOn w (Icc (x₀ - r) (x₀ + r)) := fun u hu ↦
      ((hasDerivAt_integral_sub_inv (hε₀_ball (hball_sub hu))).continuousAt.inv₀
        (hm_sign u hu).2).neg.continuousWithinAt
    have hmem_l : x₀ - r ∈ Icc (x₀ - r) (x₀ + r) := ⟨le_rfl, by linarith⟩
    have hmem_0 : x₀ ∈ Icc (x₀ - r) (x₀ + r) := ⟨by linarith, by linarith⟩
    have hmem_r : x₀ + r ∈ Icc (x₀ - r) (x₀ + r) := ⟨by linarith, le_rfl⟩
    have hw_lt_a : w (x₀ - r) < t₀ := by
      have hdiff : t₀ - w (x₀ - r) = (mReal x₀ - mReal (x₀ - r)) / (mReal (x₀ - r) * mReal x₀) :=
        by dsimp only [w, t₀]; field_simp [(hm_sign _ hmem_l).2, hs0]; ring
      linarith [div_pos (sub_pos.mpr (hm_mono hmem_l hmem_0 (by linarith)))
        (mul_comm (mReal (x₀ - r)) (mReal x₀) ▸ (hm_sign _ hmem_l).1)]
    have ht₀_lt_b : t₀ < w (x₀ + r) := by
      have hdiff : w (x₀ + r) - t₀ = (mReal (x₀ + r) - mReal x₀) / (mReal x₀ * mReal (x₀ + r)) :=
        by dsimp only [w, t₀]; field_simp [(hm_sign _ hmem_r).2, hs0]; ring
      linarith [div_pos (sub_pos.mpr (hm_mono hmem_0 hmem_r (by linarith))) (hm_sign _ hmem_r).1]
    set a := w (x₀ - r); set b := w (x₀ + r)
    have hfatou : ∀ u ∈ Icc (x₀ - r) (x₀ + r),
        ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2 / (w u - t) ^ 2) ∂ν ≤ ENNReal.ofReal φ⁻¹ := fun u hu ↦ by
      let η : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
      let wn : ℕ → ℂ :=
        fun n ↦ -(generalizedCompanionMPStieltjes φ ν ((u : ℂ) + (η n : ℂ) * I))⁻¹
      have hη_tend : Tendsto η atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within η
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Eventually.of_forall fun _ ↦ inv_pos.mpr (by positivity))
      have hwn_tend : Tendsto wn atTop (𝓝 ((w u : ℝ) : ℂ)) := by
        simpa only [w, ofReal_neg, ofReal_inv, Function.comp_apply] using
          (((hm_tend u (hε₀_ball (hball_sub hu))).comp hη_tend).inv₀
            (ofReal_ne_zero.mpr (hm_sign u hu).2)).neg
      have hbd_n : ∀ n : ℕ,
          ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2 / Complex.normSq (wn n - (t : ℂ))) ∂ν ≤
            ENNReal.ofReal φ⁻¹ := fun n ↦ by
        have hηn : 0 < η n := inv_pos.mpr (by positivity)
        set z : ℂ := (u : ℂ) + (η n : ℂ) * I; have hz_im : 0 < z.im := by simpa [z] using hηn
        set m := generalizedCompanionMPStieltjes φ ν z
        have hm_im : 0 < m.im := im_generalizedCompanionMPStieltjes_pos hφ.le hν hz_im
        have hm_ne : m ≠ 0 := fun h ↦ hm_im.ne' (congrArg Complex.im h)
        have hm_sing : m ∉ silversteinSingularitySet ν := fun hmem ↦ by
          rcases mem_silversteinSingularitySet.mp hmem with h0 | ⟨t, _, ht⟩
          · exact hm_im.ne' (congrArg Complex.im h0)
          · have him := congrArg Complex.im ht
            simp only [add_im, one_im, zero_add, mul_im, ofReal_re, ofReal_im, zero_mul,
              add_zero, zero_im] at him
            have ht0 : t = 0 := (mul_eq_zero.mp him).resolve_right hm_im.ne'
            simp [ht0] at ht
        have hz_eq : silversteinZTransform φ ν m = z := by
          rw [silversteinZTransform_apply]
          linear_combination neg_inv_generalizedCompanionMPStieltjes_eq hφ.le hν hz_im
        have him := im_silversteinZTransform_eq (φ := φ) hm_sing
        rw [hz_eq, show z.im = η n by simp [z]] at him
        have hwn_im : 0 < (wn n).im := by
          rw [show wn n = -m⁻¹ from rfl, neg_im, inv_im]
          simp only [neg_div, neg_neg]; exact div_pos hm_im (Complex.normSq_pos.mpr hm_ne)
        have hwn_ns : 0 < Complex.normSq (wn n) :=
          Complex.normSq_pos.mpr fun h ↦ hwn_im.ne' (congrArg Complex.im h)
        have hint_eq : ∫ t : ℝ, t ^ 2 / Complex.normSq (1 + (t : ℂ) * m) ∂ν =
            Complex.normSq (wn n) * ∫ t : ℝ, t ^ 2 / Complex.normSq (wn n - (t : ℂ)) ∂ν := by
          rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          dsimp only
          have h1tm : 1 + (t : ℂ) * m = (wn n - (t : ℂ)) / wn n := by
            rw [show wn n = -m⁻¹ from rfl]; field_simp [hm_ne]; ring
          rw [h1tm, Complex.normSq_div]; field_simp [hwn_ns.ne']
        have hint_wn : Integrable (fun t : ℝ ↦ t ^ 2 / Complex.normSq (wn n - (t : ℂ))) ν :=
          hν.integrable_of_continuousOn <| Continuous.continuousOn <| (continuous_pow 2).div
            (Complex.continuous_normSq.comp (continuous_const.sub Complex.continuous_ofReal))
            fun t ht ↦ hwn_im.ne' <| by
              simpa using congrArg Complex.im (Complex.normSq_eq_zero.mp ht)
        have hle_φ : ∫ t : ℝ, t ^ 2 / Complex.normSq (wn n - (t : ℂ)) ∂ν ≤ φ⁻¹ := by
          rw [show Complex.normSq m = (Complex.normSq (wn n))⁻¹ from by
            rw [show wn n = -m⁻¹ from rfl, Complex.normSq_neg, Complex.normSq_inv, inv_inv],
            inv_inv, hint_eq] at him
          have h1 : Complex.normSq (wn n) *
              (φ * ∫ t : ℝ, t ^ 2 / Complex.normSq (wn n - (t : ℂ)) ∂ν) ≤
              Complex.normSq (wn n) * 1 := by nlinarith
          rw [← one_div, le_div_iff₀ hφ]; linarith [le_of_mul_le_mul_left h1 hwn_ns]
        rw [← ofReal_integral_eq_lintegral_ofReal hint_wn
          (ae_of_all _ fun _ ↦ div_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))]
        exact ENNReal.ofReal_le_ofReal hle_φ
      have hpt_lim : ∀ t : ℝ, ENNReal.ofReal (t ^ 2 / (w u - t) ^ 2) ≤
          liminf (fun n ↦ ENNReal.ofReal (t ^ 2 / Complex.normSq (wn n - (t : ℂ)))) atTop :=
          fun t ↦ by
        by_cases hwt : w u = t
        · simp [hwt]
        · have hns : Complex.normSq (((w u : ℝ) : ℂ) - (t : ℂ)) = (w u - t) ^ 2 := by
            rw [← ofReal_sub, Complex.normSq_ofReal, sq]
          have hlim_t : Tendsto (fun n ↦ ENNReal.ofReal (t ^ 2 / Complex.normSq (wn n - (t : ℂ))))
              atTop (𝓝 (ENNReal.ofReal (t ^ 2 / (w u - t) ^ 2))) :=
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp <| hns ▸ tendsto_const_nhds.div
              (Complex.continuous_normSq.continuousAt.tendsto.comp
                (hwn_tend.sub tendsto_const_nhds))
              (hns.symm ▸ pow_ne_zero 2 (sub_ne_zero.mpr hwt))
          rw [hlim_t.liminf_eq]
      exact (lintegral_mono hpt_lim).trans <| (lintegral_liminf_le fun n ↦ by fun_prop).trans <|
        liminf_le_of_frequently_le (Frequently.of_forall hbd_n)
    have hlhs_le :
        ∫⁻ t : ℝ, ∫⁻ v in Ioo a b, ENNReal.ofReal (t ^ 2 / (v - t) ^ 2) ∂volume ∂ν < ⊤ := by
      rw [← lintegral_lintegral_swap (by fun_prop)]
      refine (setLIntegral_mono' measurableSet_Ioo fun v hv ↦ ?_).trans_lt (by
        rw [setLIntegral_const, Real.volume_Ioo]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top :
          ∫⁻ _ in Ioo a b, ENNReal.ofReal φ⁻¹ ∂volume < ⊤)
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo (by linarith : x₀ - r ≤ x₀ + r) hw_cont hv
      exact hfatou u (Ioo_subset_Icc_self hu)
    set δ := min ((t₀ - a) / 3) (min ((b - t₀) / 3) (|t₀| / 3))
    have hδ_pos : 0 < δ := lt_min (div_pos (sub_pos.mpr hw_lt_a) (by norm_num))
      (lt_min (div_pos (sub_pos.mpr ht₀_lt_b) (by norm_num))
        (div_pos (abs_pos.mpr ht₀_ne) (by norm_num)))
    have hU_pos : 0 < ν (Ioo (t₀ - δ) (t₀ + δ)) :=
      (Measure.mem_support_iff_forall t₀).mp ht₀ _ (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    have hlhs_top :
        ∫⁻ t : ℝ, ∫⁻ v in Ioo a b, ENNReal.ofReal (t ^ 2 / (v - t) ^ 2) ∂volume ∂ν = ⊤ := by
      rw [eq_top_iff]
      calc ⊤ = ⊤ * ν (Ioo (t₀ - δ) (t₀ + δ)) := (ENNReal.top_mul hU_pos.ne').symm
        _ = ∫⁻ _ in Ioo (t₀ - δ) (t₀ + δ), (⊤ : ℝ≥0∞) ∂ν := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ t in Ioo (t₀ - δ) (t₀ + δ),
              ∫⁻ v in Ioo a b, ENNReal.ofReal (t ^ 2 / (v - t) ^ 2) ∂volume ∂ν := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ le_of_eq ?_
            have ht_ne : t ≠ 0 := fun h0 ↦ by
              rw [h0] at ht
              have hle_abs : δ ≤ |t₀| / 3 := (min_le_right _ _).trans (min_le_right _ _)
              rcases le_or_gt 0 t₀ with h | h
              · rw [abs_of_nonneg h] at hle_abs; linarith [ht.1]
              · rw [abs_of_neg h] at hle_abs; linarith [ht.2]
            have h1 : δ ≤ (t₀ - a) / 3 := min_le_left _ _
            have h2 : δ ≤ (b - t₀) / 3 := (min_le_right _ _).trans (min_le_left _ _)
            exact (lintegral_inv_sq_eq_top (sq_pos_of_ne_zero ht_ne) hδ_pos fun v hv ↦
              ⟨by linarith [ht.1, hv.1, h1], by linarith [ht.2, hv.2, h2]⟩).symm
        _ ≤ _ := setLIntegral_le_lintegral _ _
    exact lt_irrefl ⊤ (hlhs_top ▸ hlhs_le)
  have hs_not : mReal x₀ ∉ silversteinRealSingularitySet ν :=
    notMem_silversteinRealSingularitySet_iff.mpr ⟨hs0, hnot_supp⟩
  refine ⟨hs_not, ?_⟩
  have hZ_cont := (hasDerivAt_silversteinZTransform (φ := φ)
    (mt ofReal_mem_silversteinSingularitySet_iff.mp hs_not)).continuousAt
  have hZ_eq : Tendsto (fun η : ℝ ↦ (x₀ : ℂ) + (η : ℂ) * I) (𝓝[>] 0)
      (𝓝 (silversteinZTransform φ ν (mReal x₀ : ℂ))) := by
    refine (hZ_cont.tendsto.comp (hm_tend x₀ hx)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    have hz_im : 0 < ((x₀ : ℂ) + (η : ℂ) * I).im := by simpa using hη
    dsimp only [Function.comp_apply]; rw [silversteinZTransform_apply]
    linear_combination neg_inv_generalizedCompanionMPStieltjes_eq hφ.le hν hz_im
  have heqC := tendsto_nhds_unique hZ_eq (tendsto_ofReal_add_I_nhdsWithin x₀)
  rw [silversteinZTransform_ofReal] at heqC
  exact Complex.ofReal_injective heqC

/-- **Silverstein–Choi Theorem 4.1**: if `0 < φ`, `IsCompactNonnegProbMeasure ν`, and
`x₀ ∉ (generalizedCompanionMPMeasure φ ν).support`, then `s := ∫ (x - x₀)⁻¹ dμt` lies outside
`silversteinRealSingularitySet ν`, `silversteinRealZ φ ν s = x₀`, and
`0 < silversteinRealZDeriv φ ν s`. -/
theorem silversteinChoi_mem_compl_support {φ : ℝ} (hφ : 0 < φ) {ν : Measure ℝ}
    (hν : IsCompactNonnegProbMeasure ν) {x₀ : ℝ}
    (hx : x₀ ∉ (generalizedCompanionMPMeasure φ ν).support) :
    let s : ℝ := ∫ x : ℝ, (x - x₀)⁻¹ ∂(generalizedCompanionMPMeasure φ ν)
    s ∉ silversteinRealSingularitySet ν ∧
      silversteinRealZ φ ν s = x₀ ∧ 0 < silversteinRealZDeriv φ ν s := by
  set μt := generalizedCompanionMPMeasure φ ν
  have := hν.isProbabilityMeasure
  have := isProbabilityMeasure_generalizedCompanionMPMeasure hφ.le hν
  obtain ⟨hs_not, hs_eq⟩ := companion_notMem_sing_and_realZ_eq hφ hν hx
  refine ⟨hs_not, hs_eq, ?_⟩
  obtain ⟨ε, hε_pos, hball⟩ :=
    Metric.isOpen_iff.mp (Measure.isClosed_support (μ := μt)).isOpen_compl x₀ hx
  have hcomp_deriv :=
    (hasDerivAt_silversteinRealZ (φ := φ) hs_not).comp x₀ (hasDerivAt_integral_sub_inv hx)
  have heq_id : (silversteinRealZ φ ν ∘ fun u : ℝ ↦ ∫ x : ℝ, (x - u)⁻¹ ∂μt) =ᶠ[𝓝 x₀] id := by
    filter_upwards [Metric.ball_mem_nhds x₀ hε_pos] with u hu
    exact (companion_notMem_sing_and_realZ_eq hφ hν (hball hu)).2
  have h1 : silversteinRealZDeriv φ ν (∫ x : ℝ, (x - x₀)⁻¹ ∂μt) *
      ∫ x : ℝ, (x - x₀)⁻¹ ^ 2 ∂μt = 1 :=
    (hcomp_deriv.congr_of_eventuallyEq heq_id.symm).unique (hasDerivAt_id x₀)
  have hm'_pos : 0 < ∫ x : ℝ, (x - x₀)⁻¹ ^ 2 ∂μt :=
    integral_sq_sub_inv_pos_of_notMem_support (IsProbabilityMeasure.ne_zero (μ := μt)) hx
  nlinarith

/-- **Silverstein–Choi Theorem 4.1 (generalized MP form)**: for `0 < φ`,
`IsCompactNonnegProbMeasure ν`, and `x₀ ∉ (generalizedMarchenkoPasturMeasure φ ν).support ∪ {0}`,
`s := (φ - 1) / x₀ + φ * ∫ (x - x₀)⁻¹ dμ` satisfies `s ∉ silversteinRealSingularitySet ν`,
`silversteinRealZ φ ν s = x₀`, and `0 < silversteinRealZDeriv φ ν s`. -/
theorem silversteinChoi_mem_compl_support_gmp {φ : ℝ} (hφ : 0 < φ) {ν : Measure ℝ}
    (hν : IsCompactNonnegProbMeasure ν) {x₀ : ℝ}
    (hx : x₀ ∉ (generalizedMarchenkoPasturMeasure φ ν).support ∪ {0}) :
    let s : ℝ :=
      (φ - 1) / x₀ + φ * ∫ x : ℝ, (x - x₀)⁻¹ ∂(generalizedMarchenkoPasturMeasure φ ν)
    s ∉ silversteinRealSingularitySet ν ∧
      silversteinRealZ φ ν s = x₀ ∧ 0 < silversteinRealZDeriv φ ν s := by
  have hx_μt : x₀ ∉ (generalizedCompanionMPMeasure φ ν).support := fun hmem ↦ by
    have h1 := mem_insert_of_mem 0 hmem
    rw [support_generalizedCompanionMPMeasure_union_singleton_zero hφ hν] at h1
    rcases mem_insert_iff.mp h1 with rfl | hxμ <;> exact hx (by simp_all)
  have hxC : (x₀ : ℂ) ∉
      ((↑) : ℝ → ℂ) '' ((generalizedMarchenkoPasturMeasure φ ν).support ∪ {0}) :=
    fun ⟨_, hy, hyx⟩ ↦ hx (Complex.ofReal_injective hyx ▸ hy)
  have hres := resolventTransform_generalizedCompanionMPMeasure_eq_of_notMem_support hφ hν hxC
  rw [resolventTransform_eq_ofReal_integral, resolventTransform_eq_ofReal_integral] at hres
  have hs_eq : ∫ x : ℝ, (x - x₀)⁻¹ ∂(generalizedCompanionMPMeasure φ ν) =
      (φ - 1) / x₀ + φ * ∫ x : ℝ, (x - x₀)⁻¹ ∂(generalizedMarchenkoPasturMeasure φ ν) :=
    Complex.ofReal_injective (by
      simpa only [ofReal_add, ofReal_div, ofReal_sub, ofReal_one, ofReal_mul] using hres)
  simpa only [← hs_eq] using silversteinChoi_mem_compl_support hφ hν hx_μt

/-- Continuity of `silversteinRealZDeriv φ ν` on `(silversteinRealSingularitySet ν)ᶜ`. -/
theorem continuousAt_silversteinRealZDeriv {φ : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν] {s : ℝ}
    (hs : s ∉ silversteinRealSingularitySet ν) : ContinuousAt (silversteinRealZDeriv φ ν) s := by
  have hdiff : DifferentiableOn ℂ (silversteinZTransform φ ν) (silversteinSingularitySet ν)ᶜ :=
    fun w hw ↦ (hasDerivAt_silversteinZTransform hw).differentiableAt.differentiableWithinAt
  have hcontC : ContinuousAt (deriv (silversteinZTransform φ ν)) (s : ℂ) :=
    ((hdiff.analyticOnNhd (isOpen_compl_silversteinSingularitySet ν)).deriv (s : ℂ)
      (mt ofReal_mem_silversteinSingularitySet_iff.mp hs)).continuousAt
  refine (Complex.continuous_re.continuousAt.comp
    (hcontC.comp Complex.continuous_ofReal.continuousAt)).congr ?_
  filter_upwards [(isOpen_compl_silversteinRealSingularitySet ν).mem_nhds hs] with u hu
  dsimp only [Function.comp_apply]
  rw [(hasDerivAt_silversteinZTransform (φ := φ)
    (mt ofReal_mem_silversteinSingularitySet_iff.mp hu)).deriv,
    integral_ofReal_silversteinKernel_sq, ← ofReal_inv, ← ofReal_pow, ← ofReal_mul, ← ofReal_sub,
    ofReal_re, silversteinRealZDeriv_apply]

/-- **Silverstein–Choi Theorem 4.2(a)**: if `0 < φ`, `IsCompactNonnegProbMeasure ν`,
`s₀ ∉ silversteinRealSingularitySet ν`, and `0 < silversteinRealZDeriv φ ν s₀`, then
`x₀ := silversteinRealZ φ ν s₀` lies outside `(generalizedCompanionMPMeasure φ ν).support` and
`∫ x, (x - x₀)⁻¹ ∂(generalizedCompanionMPMeasure φ ν) = s₀`. -/
theorem silversteinChoi_compl_support_of_deriv_pos {φ : ℝ} (hφ : 0 < φ) {ν : Measure ℝ}
    (hν : IsCompactNonnegProbMeasure ν) {s₀ : ℝ} (hs : s₀ ∉ silversteinRealSingularitySet ν)
    (hd : 0 < silversteinRealZDeriv φ ν s₀) :
    let x₀ : ℝ := silversteinRealZ φ ν s₀
    x₀ ∉ (generalizedCompanionMPMeasure φ ν).support ∧
      ∫ x : ℝ, (x - x₀)⁻¹ ∂(generalizedCompanionMPMeasure φ ν) = s₀ := by
  set μt := generalizedCompanionMPMeasure φ ν
  have := hν.isProbabilityMeasure
  have := isProbabilityMeasure_generalizedCompanionMPMeasure hφ.le hν
  set x₀ : ℝ := silversteinRealZ φ ν s₀; set Z := silversteinZTransform φ ν
  have hsC : (s₀ : ℂ) ∉ silversteinSingularitySet ν :=
    mt ofReal_mem_silversteinSingularitySet_iff.mp hs
  have hZ_an : AnalyticAt ℂ Z (s₀ : ℂ) := DifferentiableOn.analyticOnNhd
    (fun w hw ↦ (hasDerivAt_silversteinZTransform hw).differentiableAt.differentiableWithinAt)
    (isOpen_compl_silversteinSingularitySet ν) _ hsC
  have hZ_deriv_eq : deriv Z (s₀ : ℂ) = (silversteinRealZDeriv φ ν s₀ : ℂ) := by
    rw [(hasDerivAt_silversteinZTransform (φ := φ) hsC).deriv,
      integral_ofReal_silversteinKernel_sq, silversteinRealZDeriv_apply]; push_cast; rfl
  have hZ_strict : HasStrictDerivAt Z (silversteinRealZDeriv φ ν s₀ : ℂ) (s₀ : ℂ) :=
    hZ_deriv_eq ▸ hZ_an.hasStrictDerivAt
  have hdC : (silversteinRealZDeriv φ ν s₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd.ne'
  let g := hZ_strict.localInverse Z (silversteinRealZDeriv φ ν s₀ : ℂ) (s₀ : ℂ) hdC
  have hg_strict : HasStrictDerivAt g (silversteinRealZDeriv φ ν s₀ : ℂ)⁻¹ (x₀ : ℂ) := by
    simpa only [x₀, ← silversteinZTransform_ofReal] using hZ_strict.to_localInverse hdC
  have hg_left : ∀ᶠ w in 𝓝 (s₀ : ℂ), g (Z w) = w := hZ_strict.eventually_left_inverse hdC
  have hg_right : ∀ᶠ z in 𝓝 (x₀ : ℂ), Z (g z) = z := by
    simpa only [x₀, ← silversteinZTransform_ofReal] using hZ_strict.eventually_right_inverse hdC
  have hg0 : g (x₀ : ℂ) = (s₀ : ℂ) := by
    simpa only [x₀, Z, silversteinZTransform_ofReal] using hg_left.self_of_nhds
  have hreal_strict :
      HasStrictDerivAt (silversteinRealZ φ ν) (silversteinRealZDeriv φ ν s₀) s₀ := by
    have hfun : (fun w : ℝ ↦ Complex.reCLM (Z (w : ℂ))) = silversteinRealZ φ ν :=
      funext fun w ↦ by dsimp only [Z]; rw [Complex.reCLM_apply, silversteinZTransform_ofReal,
        ofReal_re]
    have h1 := (Complex.reCLM.hasStrictFDerivAt.comp s₀
      ((hZ_strict.hasStrictFDerivAt.restrictScalars ℝ).comp s₀
        Complex.ofRealCLM.hasStrictFDerivAt)).hasStrictDerivAt
    rw [hfun] at h1
    refine h1.congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
      ofReal_one, one_smul, ofReal_re]
  let gR :=
    hreal_strict.localInverse (silversteinRealZ φ ν) (silversteinRealZDeriv φ ν s₀) s₀ hd.ne'
  have hg_im_zero : ∀ᶠ u : ℝ in 𝓝 x₀, (g (u : ℂ)).im = 0 := by
    have hgR0 : gR x₀ = s₀ := (hreal_strict.eventually_left_inverse hd.ne').self_of_nhds
    have hcomp : Tendsto (fun u : ℝ ↦ (gR u : ℂ)) (𝓝 x₀) (𝓝 (s₀ : ℂ)) := by
      change Tendsto (Complex.ofReal ∘ gR) (𝓝 x₀) (𝓝 (s₀ : ℂ)); rw [← hgR0]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hreal_strict.to_localInverse hd.ne').hasDerivAt.continuousAt.tendsto
    filter_upwards [hcomp.eventually hg_left, hreal_strict.eventually_right_inverse hd.ne'] with
      u hu1 hu2
    rw [show (u : ℂ) = Z (gR u : ℂ) from by
      dsimp only [Z]; rw [silversteinZTransform_ofReal, hu2], hu1, ofReal_im]
  let K : ℂ → ℝ := fun w ↦
    (Complex.normSq w)⁻¹ - φ * ∫ t : ℝ, t ^ 2 / Complex.normSq (1 + (t : ℂ) * w) ∂ν
  have hK_cont : ContinuousAt K (s₀ : ℂ) := by
    have hν_ne : ν.support.Nonempty := Set.nonempty_iff_ne_empty.mpr <|
      Measure.support_eq_empty_iff.not.mpr (IsProbabilityMeasure.ne_zero (μ := ν))
    obtain ⟨r₀, hr₀, C, _, hbd⟩ := exists_ball_bound_silversteinKernel hν_ne hsC
    have hF_int : ContinuousAt (fun w : ℂ ↦ ∫ t : ℝ, t ^ 2 / Complex.normSq (1 + (t : ℂ) * w) ∂ν)
        (s₀ : ℂ) := continuousAt_of_dominated (bound := fun _ ↦ C ^ 2)
      (Eventually.of_forall fun w ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds (s₀ : ℂ) hr₀) fun w hw ↦
        (ae_iff.mpr (Measure.measure_compl_support (μ := ν))).mono fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _)
            (Complex.normSq_nonneg _)), show t ^ 2 / Complex.normSq (1 + (t : ℂ) * w) =
              ‖(t : ℂ) / (1 + (t : ℂ) * w)‖ ^ 2 by
            rw [norm_div, div_pow, norm_real, Real.norm_eq_abs, sq_abs, Complex.sq_norm]]
          exact pow_le_pow_left₀ (norm_nonneg _) ((hbd w hw).2 t ht).2 2)
      (integrable_const (C ^ 2))
      ((ae_iff.mpr (Measure.measure_compl_support (μ := ν))).mono fun t ht ↦
        continuousAt_const.div (Complex.continuous_normSq.continuousAt.comp
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id)))
          (Complex.normSq_pos.mpr ((hbd _ (Metric.mem_ball_self hr₀)).2 t ht).1).ne')
    exact (Complex.continuous_normSq.continuousAt.inv₀
      (Complex.normSq_pos.mpr (notMem_silversteinSingularitySet_iff.mp hsC).1).ne').sub
      (continuousAt_const.mul hF_int)
  have hK0 : K (s₀ : ℂ) = silversteinRealZDeriv φ ν s₀ := by
    dsimp only [K]; rw [silversteinRealZDeriv_apply, Complex.normSq_ofReal, ← sq, inv_pow]
    congr 2; exact integral_congr_ae (ae_of_all _ fun t ↦ by
      have hden : (1 : ℂ) + (t : ℂ) * (s₀ : ℂ) = ((1 + t * s₀ : ℝ) : ℂ) := by push_cast; rfl
      dsimp only; rw [hden, Complex.normSq_ofReal, ← sq, div_pow])
  have hg_nhds : ∀ᶠ z in 𝓝 (x₀ : ℂ),
      g z ∉ silversteinSingularitySet ν ∧ Z (g z) = z ∧ 0 < K (g z) := by
    have hg_cont := hg_strict.hasDerivAt.continuousAt
    have hK_ev : ∀ᶠ w in 𝓝 (s₀ : ℂ), 0 < K w :=
      hK_cont.tendsto.eventually (isOpen_Ioi.mem_nhds (hK0 ▸ hd))
    have hs_ev : ∀ᶠ w in 𝓝 (s₀ : ℂ), w ∉ silversteinSingularitySet ν :=
      (isOpen_compl_silversteinSingularitySet ν).mem_nhds hsC
    rw [← hg0] at hK_ev hs_ev
    exact (hg_cont.tendsto.eventually hs_ev).and (hg_right.and (hg_cont.tendsto.eventually hK_ev))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.nhds_basis_ball.eventually_iff.mp hg_nhds
  obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.nhds_basis_ball.eventually_iff.mp hg_im_zero
  have hlip_ev : ∀ᶠ p : ℂ × ℂ in 𝓝 (x₀ : ℂ) ×ˢ 𝓝 (x₀ : ℂ),
      ‖g p.1 - g p.2 - (p.1 - p.2) * (silversteinRealZDeriv φ ν s₀ : ℂ)⁻¹‖ ≤ ‖p.1 - p.2‖ := by
    rw [← nhds_prod_eq]; simpa [one_mul] using hg_strict.hasStrictFDerivAt.isLittleO.bound one_pos
  obtain ⟨δ₁, hδ₁, hball₁⟩ := (Metric.nhds_basis_ball.prod_self).eventually_iff.mp hlip_ev
  set δ : ℝ := min δ₁ (min δ₂ δ₃); have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  let r : ℝ := δ / 4; have hr : r = δ / 4 := rfl; have hr_pos : 0 < r := by positivity
  set L : ℝ := max 1 (1 + ‖(silversteinRealZDeriv φ ν s₀ : ℂ)⁻¹‖)
  have hres_eq : ∀ z ∈ Metric.ball (x₀ : ℂ) δ₂, 0 < z.im → resolventTransform μt z = g z := by
    intro z hz hzim; obtain ⟨hgs, hZgz, hKz⟩ := hball₂ hz
    have him : z.im = (g z).im * K (g z) := by
      conv_lhs => rw [← hZgz]; dsimp only [Z, K]; exact im_silversteinZTransform_eq hgs
    have hm_im : 0 < (g z).im := by nlinarith
    have hfix : -(g z)⁻¹ = z - (φ : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * g z) ∂ν := by
      have h1 := hZgz; dsimp only [Z] at h1; rw [silversteinZTransform_apply] at h1
      linear_combination h1
    rw [resolventTransform_generalizedCompanionMPMeasure hφ.le hν hzim]
    exact (eq_generalizedCompanionMPStieltjes_of_fixedPoint hφ.le hν hzim hm_im hfix).symm
  have hx₀_supp : x₀ ∉ μt.support := fun hxmem ↦ by
    set C₁ : ℝ := max L ((2 / δ) ^ 2)
    have hbd_res : ∀ η ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Icc (x₀ - r) (x₀ + r),
        |(resolventTransform μt ((u : ℂ) + (η : ℂ) * I)).im| ≤ C₁ * η := fun η hη u hu ↦ by
      set z : ℂ := (u : ℂ) + (η : ℂ) * I; have hzim : 0 < z.im := by simpa [z] using hη.1
      by_cases hη_lt : η < δ / 2
      · have hux : |u - x₀| ≤ r := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hu_dist : dist u x₀ < δ := by rw [Real.dist_eq]; linarith [hr, hδ]
        have hu_ball₁ : (u : ℂ) ∈ Metric.ball (x₀ : ℂ) δ₁ := by
          rw [Metric.mem_ball, Complex.dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs,
            ← Real.dist_eq]; exact hu_dist.trans_le (min_le_left _ _)
        have hz_dist : dist z (x₀ : ℂ) < δ := (dist_triangle z (u : ℂ) (x₀ : ℂ)).trans_lt <| by
          simpa [z, Complex.dist_eq, ← ofReal_sub, abs_of_pos hη.1] using
            show η + |u - x₀| < δ by linarith [hr]
        have hlip := hball₁ (mk_mem_prod (hz_dist.trans_le (min_le_left _ _)) hu_ball₁)
        have hdiff_le : ‖g z - g (u : ℂ)‖ ≤ L * ‖z - (u : ℂ)‖ := by
          have h1 := norm_add_le (g z - g (u : ℂ) -
            (z - (u : ℂ)) * (silversteinRealZDeriv φ ν s₀ : ℂ)⁻¹)
            ((z - (u : ℂ)) * (silversteinRealZDeriv φ ν s₀ : ℂ)⁻¹)
          rw [sub_add_cancel, norm_mul] at h1
          exact (h1.trans (by linarith [hlip])).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
        rw [hres_eq z (hz_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hzim,
          show (g z).im = (g z - g (u : ℂ)).im by
            rw [sub_im, hball₃ (hu_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))),
              sub_zero]]
        exact (Complex.abs_im_le_norm _).trans <| hdiff_le.trans <| by
          rw [show ‖z - (u : ℂ)‖ = η by simp [z, abs_of_pos hη.1]]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hη.1.le
      · push Not at hη_lt
        have hnorm := norm_resolventTransform_le (μ := μt) (z := z) hzim.ne'
        rw [probReal_univ, mul_one, show |z.im| = η by rw [abs_of_pos hzim]; simp [z]] at hnorm
        have hinv_le : η⁻¹ ≤ (2 / δ) ^ 2 * η := by
          rw [inv_le_iff_one_le_mul₀ hη.1]
          calc (1 : ℝ) = (2 / δ) ^ 2 * (δ / 2) ^ 2 := by field_simp [hδ.ne']
            _ ≤ (2 / δ) ^ 2 * (η * η) := by
                rw [← sq]; exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) hη_lt 2) (by positivity)
            _ = (2 / δ) ^ 2 * η * η := by ring
        exact (Complex.abs_im_le_norm _).trans <| hnorm.trans <| hinv_le.trans <|
          mul_le_mul_of_nonneg_right (le_max_right _ _) hη.1.le
    exact ((Measure.mem_support_iff_forall x₀).mp hxmem _
      (isOpen_Ioo.mem_nhds ⟨by linarith [hr_pos], by linarith [hr_pos]⟩)).ne'
      (measure_Ioo_eq_zero_of_im_resolventTransform_le_mul (by linarith [hr_pos] : x₀ - r < x₀ + r)
        ⟨C₁, lt_max_of_lt_left (lt_max_of_lt_left one_pos), hbd_res⟩)
  refine ⟨hx₀_supp, ?_⟩
  have h2 : Tendsto (fun η : ℝ ↦ resolventTransform μt ((x₀ : ℂ) + (η : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (s₀ : ℂ)) := by
    have hzt := tendsto_ofReal_add_I_nhdsWithin x₀
    refine ((hg0 ▸ hg_strict.hasDerivAt.continuousAt.tendsto).comp hzt).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hzt.eventually (Metric.ball_mem_nhds (x₀ : ℂ) hδ₂)]
      with η (hη : 0 < η) hball
    exact (hres_eq _ hball (by simpa using hη)).symm
  exact Complex.ofReal_injective <|
    tendsto_nhds_unique (tendsto_resolventTransform_ofReal_nhdsWithin hx₀_supp) h2

private theorem open_ordConnected_eq_interval {I : Set ℝ} (hIo : IsOpen I) (hIc : I.OrdConnected)
    (hIne : I.Nonempty) (hInu : I ≠ univ) :
    (∃ a : ℝ, I = Ioi a) ∨ (∃ b : ℝ, I = Iio b) ∨ ∃ a b : ℝ, a < b ∧ I = Ioo a b := by
  have h_lr : ∀ x ∈ I, (∃ l ∈ I, l < x) ∧ ∃ r ∈ I, x < r := fun x hx ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hIo x hx
    exact ⟨⟨x - ε / 2, hball (by rw [Metric.mem_ball, Real.dist_eq,
        show (x - ε / 2) - x = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]; linarith),
        by linarith⟩,
      ⟨x + ε / 2, hball (by rw [Metric.mem_ball, Real.dist_eq,
        show (x + ε / 2) - x = ε / 2 by ring, abs_of_pos (half_pos hε)]; linarith), by linarith⟩⟩
  by_cases hbb : BddBelow I <;> by_cases hba : BddAbove I
  · have ⟨x₀, hx₀⟩ := hIne; refine Or.inr (Or.inr ⟨sInf I, sSup I, ?_, ?_⟩)
    · obtain ⟨⟨l, hl, hlx⟩, ⟨r, hr, hxr⟩⟩ := h_lr x₀ hx₀
      exact (csInf_le hbb hl).trans_lt (hlx.trans (hxr.trans_le (le_csSup hba hr)))
    · ext x; refine ⟨fun hx ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ?_⟩
      · obtain ⟨⟨l, hl, hlx⟩, ⟨r, hr, hxr⟩⟩ := h_lr x hx
        exact ⟨(csInf_le hbb hl).trans_lt hlx, hxr.trans_le (le_csSup hba hr)⟩
      · obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt hIne hx1
        obtain ⟨v, hv, hxv⟩ := exists_lt_of_lt_csSup hIne hx2; exact hIc.out hu hv ⟨hux.le, hxv.le⟩
  · refine Or.inl ⟨sInf I, ?_⟩; ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨⟨l, hl, hlx⟩, _⟩ := h_lr x hx; exact (csInf_le hbb hl).trans_lt hlx
    · obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt hIne hx
      obtain ⟨v, hv, hxv⟩ := not_bddAbove_iff.mp hba x; exact hIc.out hu hv ⟨hux.le, hxv.le⟩
  · refine Or.inr (Or.inl ⟨sSup I, ?_⟩); ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨_, ⟨r, hr, hxr⟩⟩ := h_lr x hx; exact hxr.trans_le (le_csSup hba hr)
    · obtain ⟨u, hu, hux⟩ := not_bddBelow_iff.mp hbb x
      obtain ⟨v, hv, hxv⟩ := exists_lt_of_lt_csSup hIne hx; exact hIc.out hu hv ⟨hux.le, hxv.le⟩
  · exfalso; apply hInu; ext x; simp only [mem_univ, iff_true]
    obtain ⟨u, hu, hux⟩ := not_bddBelow_iff.mp hbb x
    obtain ⟨v, hv, hxv⟩ := not_bddAbove_iff.mp hba x; exact hIc.out hu hv ⟨hux.le, hxv.le⟩

/-- **Silverstein–Choi Theorem 4.2(b)**: any connected component `I` of
`{s : ℝ | s ∉ silversteinRealSingularitySet ν ∧ 0 < silversteinRealZDeriv φ ν s}` is an open
interval on which `silversteinRealZ φ ν` is strictly increasing, mapping bijectively onto a
connected component of `(generalizedCompanionMPMeasure φ ν).supportᶜ` with inverse
`x ↦ ∫ t, (t - x)⁻¹ ∂(generalizedCompanionMPMeasure φ ν)`. -/
theorem silversteinChoi_bijOn_component {φ : ℝ} (hφ : 0 < φ) {ν : Measure ℝ}
    (hν : IsCompactNonnegProbMeasure ν) {s₀ : ℝ} (hs₀ : s₀ ∉ silversteinRealSingularitySet ν)
    (hd₀ : 0 < silversteinRealZDeriv φ ν s₀) :
    let U : Set ℝ := {s : ℝ | s ∉ silversteinRealSingularitySet ν ∧
      0 < silversteinRealZDeriv φ ν s}
    let I : Set ℝ := connectedComponentIn U s₀
    let m : ℝ → ℝ := fun x ↦ ∫ t : ℝ, (t - x)⁻¹ ∂(generalizedCompanionMPMeasure φ ν)
    IsOpen I ∧
      ((∃ a : ℝ, I = Ioi a) ∨ (∃ b : ℝ, I = Iio b) ∨ ∃ a b : ℝ, a < b ∧ I = Ioo a b) ∧
      StrictMonoOn (silversteinRealZ φ ν) I ∧
      silversteinRealZ φ ν '' I =
        connectedComponentIn (generalizedCompanionMPMeasure φ ν).supportᶜ
          (silversteinRealZ φ ν s₀) ∧
      BijOn (silversteinRealZ φ ν) I (silversteinRealZ φ ν '' I) ∧
      InvOn m (silversteinRealZ φ ν) I (silversteinRealZ φ ν '' I) ∧
      MapsTo m (silversteinRealZ φ ν '' I) I := by
  set μt := generalizedCompanionMPMeasure φ ν
  set U : Set ℝ := {s : ℝ | s ∉ silversteinRealSingularitySet ν ∧
    0 < silversteinRealZDeriv φ ν s}
  set I : Set ℝ := connectedComponentIn U s₀
  set m : ℝ → ℝ := fun x ↦ ∫ t : ℝ, (t - x)⁻¹ ∂μt
  have := hν.isProbabilityMeasure
  have := isProbabilityMeasure_generalizedCompanionMPMeasure hφ.le hν
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun s hs ↦
    Filter.inter_mem ((isOpen_compl_silversteinRealSingularitySet ν).mem_nhds hs.1)
      ((continuousAt_silversteinRealZDeriv hs.1).tendsto.eventually (isOpen_Ioi.mem_nhds hs.2))
  have hI_open : IsOpen I := hU_open.connectedComponentIn
  have hI_conn : IsConnected I := isConnected_connectedComponentIn_iff.mpr ⟨hs₀, hd₀⟩
  have hI_int := open_ordConnected_eq_interval hI_open hI_conn.isPreconnected.ordConnected
    hI_conn.nonempty fun huniv ↦ (connectedComponentIn_subset U s₀ (huniv ▸ mem_univ 0)).1 (by simp)
  have hZ_cont : ContinuousOn (silversteinRealZ φ ν) I := fun s hs ↦
    (hasDerivAt_silversteinRealZ (connectedComponentIn_subset U s₀ hs).1).continuousAt
      |>.continuousWithinAt
  have hZ_mono : StrictMonoOn (silversteinRealZ φ ν) I :=
    strictMonoOn_of_deriv_pos hI_conn.isPreconnected.ordConnected.convex hZ_cont fun s hs ↦ by
      have hsU := connectedComponentIn_subset U s₀ (interior_subset hs)
      rw [(hasDerivAt_silversteinRealZ hsU.1).deriv]; exact hsU.2
  set J : Set ℝ := connectedComponentIn μt.supportᶜ (silversteinRealZ φ ν s₀)
  have hZI_sub : silversteinRealZ φ ν '' I ⊆ J := by
    refine (hI_conn.image _ hZ_cont).isPreconnected.subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn ⟨hs₀, hd₀⟩)) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hsU := connectedComponentIn_subset U s₀ hs
    exact (silversteinChoi_compl_support_of_deriv_pos hφ hν hsU.1 hsU.2).1
  have hmJ_sub : m '' J ⊆ I := by
    have h42 := silversteinChoi_compl_support_of_deriv_pos hφ hν hs₀ hd₀
    have hm_cont : ContinuousOn m J := fun x hx ↦
      (hasDerivAt_integral_sub_inv (connectedComponentIn_subset _ _ hx)).continuousAt
        |>.continuousWithinAt
    refine ((isConnected_connectedComponentIn_iff.mpr h42.1).image m
      hm_cont).isPreconnected.subset_connectedComponentIn
      ⟨silversteinRealZ φ ν s₀, mem_connectedComponentIn h42.1, h42.2⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have h41 := silversteinChoi_mem_compl_support hφ hν (connectedComponentIn_subset _ _ hx)
    exact ⟨h41.1, h41.2.2⟩
  have h_eq : silversteinRealZ φ ν '' I = J := Subset.antisymm hZI_sub fun x hx ↦
    ⟨m x, hmJ_sub (mem_image_of_mem m hx),
      (silversteinChoi_mem_compl_support hφ hν (connectedComponentIn_subset _ _ hx)).2.1⟩
  refine ⟨hI_open, hI_int, hZ_mono, h_eq, hZ_mono.injOn.bijOn_image, ⟨fun s hs ↦ ?_, fun x hx ↦ ?_⟩,
    fun x hx ↦ hmJ_sub (mem_image_of_mem m (h_eq ▸ hx))⟩
  · have hsU := connectedComponentIn_subset U s₀ hs
    exact (silversteinChoi_compl_support_of_deriv_pos hφ hν hsU.1 hsU.2).2
  · exact (silversteinChoi_mem_compl_support hφ hν
      (connectedComponentIn_subset _ _ (h_eq ▸ hx))).2.1

end SilversteinChoiTheorems

end ProbabilityTheory
