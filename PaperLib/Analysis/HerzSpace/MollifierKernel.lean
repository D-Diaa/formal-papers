module

public import PaperLib.Analysis.HerzSpace.Basic
public import PaperLib.Analysis.HerzSpace.LocalIntegration
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.MeanInequalities

/-!
# Mollifier Kernel and Uniform Bounds in Herz Spaces

This module defines the `L¹`-normalized dilated mollifier `herzMollifier` and proves its
fundamental support, regularity, normalization, and uniform operator norm bounds on homogeneous
and inhomogeneous dyadic Herz spaces.

See `PaperLib.Analysis.HerzSpace.Mollification` for compact-support inclusion/density
(`thm:herz-density`) and strong mollification convergence (`thm:herz-mollification` part 2).

## Main declarations

* `MeasureTheory.herzMollifier`, `MeasureTheory.herzMollifier_def`,
  `MeasureTheory.herzMollifier_apply`: `L¹`-normalized dilation `ε⁻¹ ^ finrank ℝ E * J (ε⁻¹ • x)`.
* `MeasureTheory.tsupport_herzMollifier_subset`, `MeasureTheory.HasCompactSupport.herzMollifier`,
  `MeasureTheory.Continuous.herzMollifier`, `MeasureTheory.ContDiff.herzMollifier`,
  `MeasureTheory.herzMollifier_nonneg`, `MeasureTheory.integral_herzMollifier_eq_one`,
  `MeasureTheory.eLpNorm_herzMollifier_one`: basic properties of `herzMollifier`.
* `MeasureTheory.eHomHerzNorm_mollifier_le`, `MeasureTheory.eInhomHerzNorm_mollifier_le`,
  `MeasureTheory.eInhomHerzNorm_mollifier_le_of_pos`: uniform operator bounds for convolution
  with `herzMollifier J ε` (`0 < ε` in the homogeneous case; `0 < ε < 1 / 4` in the
  inhomogeneous case), and boundedness for every `0 < ε` in the inhomogeneous case.
-/

@[expose] public section

open ContinuousLinearMap Filter MeasureTheory Metric Module Set
open scoped Convolution ENNReal NNReal Topology

namespace MeasureTheory

section MollifierKernel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F]

/-- The `L¹`-normalized dilation of a kernel `J : E → ℝ` at scale `ε : ℝ`:
`herzMollifier J ε x = ε⁻¹ ^ Module.finrank ℝ E * J (ε⁻¹ • x)`. -/
noncomputable def herzMollifier (J : E → ℝ) (ε : ℝ) (x : E) : ℝ :=
  ε⁻¹ ^ Module.finrank ℝ E * J (ε⁻¹ • x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem herzMollifier_def (J : E → ℝ) (ε : ℝ) (x : E) :
    herzMollifier J ε x = ε⁻¹ ^ Module.finrank ℝ E * J (ε⁻¹ • x) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp, grind =]
theorem herzMollifier_apply (J : E → ℝ) (ε : ℝ) (x : E) :
    herzMollifier J ε x = ε⁻¹ ^ Module.finrank ℝ E * J (ε⁻¹ • x) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tsupport_herzMollifier_subset {J : E → ℝ}
    (hJ_supp : tsupport J ⊆ Metric.closedBall 0 1) {ε : ℝ} (hε : 0 < ε) :
    tsupport (herzMollifier J ε) ⊆ Metric.closedBall 0 ε := by
  have hcomp : tsupport (herzMollifier J ε) ⊆ (fun x : E ↦ ε⁻¹ • x) ⁻¹' tsupport J := by
    refine Subset.trans ?_ (tsupport_comp_subset_preimage J (continuous_const_smul ε⁻¹))
    exact closure_mono fun x hx ↦ by
      simp only [Function.mem_support, herzMollifier_apply, mul_ne_zero_iff] at hx
      exact hx.2
  intro x hx
  have hx1 := hJ_supp (hcomp hx)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    at hx1
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖x‖ = ε * (ε⁻¹ * ‖x‖) := by field_simp [hε.ne']
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hx1 hε.le
    _ = ε := mul_one ε

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem HasCompactSupport.herzMollifier {J : E → ℝ} (hJ_cpt : HasCompactSupport J)
    {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (herzMollifier J ε) := by
  have h1 : HasCompactSupport (fun x : E ↦ J (ε⁻¹ • x)) :=
    hJ_cpt.comp_smul (inv_ne_zero hε.ne')
  exact h1.mul_left

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Continuous.herzMollifier {J : E → ℝ} (hJ_cont : Continuous J) (ε : ℝ) :
    Continuous (herzMollifier J ε) :=
  continuous_const.mul (hJ_cont.comp (continuous_const_smul ε⁻¹))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ContDiff.herzMollifier {J : E → ℝ} (hJ_smooth : ContDiff ℝ (⊤ : ℕ∞) J) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (herzMollifier J ε) :=
  contDiff_const.mul (hJ_smooth.comp (contDiff_const_smul ε⁻¹))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem herzMollifier_nonneg {J : E → ℝ} (hJ_nonneg : ∀ x, 0 ≤ J x)
    {ε : ℝ} (hε : 0 < ε) (x : E) : 0 ≤ herzMollifier J ε x :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr hε.le) _) (hJ_nonneg _)

theorem integral_herzMollifier_eq_one {J : E → ℝ} (hJ_int : ∫ x, J x ∂μ = 1)
    {ε : ℝ} (hε : 0 < ε) : ∫ x, herzMollifier J ε x ∂μ = 1 := by
  simp only [herzMollifier_def, integral_const_mul]
  rw [Measure.integral_comp_smul _ J ε⁻¹]
  have hpos : 0 < ε⁻¹ ^ Module.finrank ℝ E := pow_pos (inv_pos.mpr hε) _
  rw [abs_of_pos (inv_pos.mpr hpos), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne',
    one_mul, hJ_int]

theorem eLpNorm_herzMollifier_one {J : E → ℝ} (hJ_cont : Continuous J)
    (hJ_cpt : HasCompactSupport J) (hJ_nonneg : ∀ x, 0 ≤ J x)
    (hJ_int : ∫ x, J x ∂μ = 1) {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (herzMollifier J ε) 1 μ = 1 := by
  have hint : Integrable (herzMollifier J ε) μ :=
    (hJ_cont.herzMollifier ε).integrable_of_hasCompactSupport (hJ_cpt.herzMollifier hε)
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
  have heq : (∫⁻ x, ‖herzMollifier J ε x‖ₑ ∂μ) = ENNReal.ofReal (∫ x, herzMollifier J ε x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall (herzMollifier_nonneg hJ_nonneg hε))]
    refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
    exact Real.eNorm_of_nonneg (herzMollifier_nonneg hJ_nonneg hε x)
  rw [heq, integral_herzMollifier_eq_one hJ_int hε, ENNReal.ofReal_one]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma sub_mem_herzShell_union_of_ge {k : ℤ} {ε : ℝ} (hε : 0 < ε)
    (hge : 2 * ε ≤ (2 : ℝ) ^ (k - 1)) {x t : E} (hx : x ∈ herzShell E k)
    (ht : t ∈ Metric.closedBall (0 : E) ε) :
    x - t ∈ herzShell E (k - 1) ∪ herzShell E k ∪ herzShell E (k + 1) := by
  rw [mem_herzShell_iff, dist_zero_right] at hx
  rw [Metric.mem_closedBall, dist_zero_right] at ht
  have h1 : (2 : ℝ) ^ (k - 1 - 1) ≤ ‖x - t‖ := by
    have hpow : (2 : ℝ) ^ (k - 1 - 1) = (2 : ℝ) ^ (k - 1) / 2 := by
      rw [zpow_sub₀ two_ne_zero, zpow_one]
    have hlo : (2 : ℝ) ^ (k - 1) - ε ≤ ‖x - t‖ := by
      linarith [norm_sub_norm_le x t, hx.1, ht]
    linarith
  have h2 : ‖x - t‖ < (2 : ℝ) ^ (k + 1) := by
    have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k + (2 : ℝ) ^ k := by
      rw [zpow_add₀ two_ne_zero, zpow_one]; ring
    have hlt_k : ε < (2 : ℝ) ^ k := by
      have hpow' : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two (by omega)
      linarith
    have hhi : ‖x - t‖ ≤ ‖x‖ + ‖t‖ := norm_sub_le x t
    linarith [hx.2, ht]
  by_cases hlt1 : ‖x - t‖ < (2 : ℝ) ^ (k - 1)
  · left; left; rw [mem_herzShell_iff, dist_zero_right]; exact ⟨h1, hlt1⟩
  · push Not at hlt1
    by_cases hlt2 : ‖x - t‖ < (2 : ℝ) ^ k
    · left; right; rw [mem_herzShell_iff, dist_zero_right]; exact ⟨hlt1, hlt2⟩
    · push Not at hlt2
      right; rw [mem_herzShell_iff, dist_zero_right]
      exact ⟨by simpa only [add_sub_cancel_right] using hlt2, h2⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma convolution_eq_convolution_indicator_of_mem [NormedSpace ℝ F]
    {ϕ : E → ℝ} {g : E → F} {s U : Set E}
    (hU : ∀ x ∈ s, ∀ t ∈ tsupport ϕ, x - t ∈ U) {x : E} (hx : x ∈ s) :
    (ϕ ⋆[lsmul ℝ ℝ, μ] g) x = (ϕ ⋆[lsmul ℝ ℝ, μ] (U.indicator g)) x := by
  simp only [convolution_def]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ tsupport ϕ
  · simp [Set.indicator_of_mem (hU x hx t ht)]
  · have hϕ0 : ϕ t = 0 := image_eq_zero_of_notMem_tsupport ht
    simp [hϕ0]

private lemma eLpNorm_convolution_restrict_le [NormedSpace ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ϕ : E → ℝ} (hϕ_meas : AEStronglyMeasurable ϕ μ)
    {g : E → F} (hg_meas : AEStronglyMeasurable g μ)
    {s U : Set E} (hs : MeasurableSet s) (hU_meas : MeasurableSet U)
    (hU : ∀ x ∈ s, ∀ t ∈ tsupport ϕ, x - t ∈ U) :
    eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] g) p (μ.restrict s) ≤
      eLpNorm ϕ 1 μ * eLpNorm g p (μ.restrict U) := by
  have hcongr : ϕ ⋆[lsmul ℝ ℝ, μ] g =ᵐ[μ.restrict s]
      ϕ ⋆[lsmul ℝ ℝ, μ] (U.indicator g) := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact convolution_eq_convolution_indicator_of_mem hU hx
  calc eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] g) p (μ.restrict s)
    _ = eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] (U.indicator g)) p (μ.restrict s) :=
        eLpNorm_congr_ae hcongr
    _ ≤ eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] (U.indicator g)) p μ :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ ‖(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ * eLpNorm ϕ 1 μ * eLpNorm (U.indicator g) p μ :=
        eLpNorm_convolution_le (lsmul ℝ ℝ) hϕ_meas (hg_meas.indicator hU_meas) hp
    _ ≤ 1 * eLpNorm ϕ 1 μ * eLpNorm g p (μ.restrict U) := by
        have hL : ‖(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ ≤ 1 := by
          rw [eNorm_eq_nnNorm, ENNReal.coe_le_one_iff]
          exact_mod_cast (ContinuousLinearMap.opNorm_lsmul_le (𝕜 := ℝ) (E := F))
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hU_meas.nullMeasurableSet]
        exact mul_le_mul_left (mul_le_mul_left hL _) _
    _ = eLpNorm ϕ 1 μ * eLpNorm g p (μ.restrict U) := by rw [one_mul]

private lemma eLpNorm_convolution_restrict_top_one [NormedSpace ℝ F]
    (p : ℝ≥0∞) {ϕ : E → ℝ} (hϕ_meas : AEStronglyMeasurable ϕ μ)
    {g : E → F} (hg_meas : AEStronglyMeasurable g μ)
    {s U : Set E} (hs : MeasurableSet s) (hU_meas : MeasurableSet U)
    (hU : ∀ x ∈ s, ∀ t ∈ tsupport ϕ, x - t ∈ U) :
    eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] g) p (μ.restrict s) ≤
      μ s ^ (1 / p.toReal) * eLpNorm ϕ (∞ : ℝ≥0∞) μ *
        ∫⁻ x in U, ‖g x‖ₑ ∂μ := by
  have hcongr : ϕ ⋆[lsmul ℝ ℝ, μ] g =ᵐ[μ.restrict s]
      ϕ ⋆[lsmul ℝ ℝ, μ] (U.indicator g) := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact convolution_eq_convolution_indicator_of_mem hU hx
  have hinf : eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] (U.indicator g)) (∞ : ℝ≥0∞) μ ≤
      eLpNorm ϕ (∞ : ℝ≥0∞) μ * ∫⁻ x in U, ‖g x‖ₑ ∂μ := by
    have hL : ‖(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ ≤ 1 := by
      rw [eNorm_eq_nnNorm, ENNReal.coe_le_one_iff]
      exact_mod_cast (ContinuousLinearMap.opNorm_lsmul_le (𝕜 := ℝ) (E := F))
    rw [eLpNorm_exponent_top (hϕ_meas.convolution (lsmul ℝ ℝ) (hg_meas.indicator hU_meas)),
      eLpNorm_exponent_top hϕ_meas]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)
    have hpt : ‖(ϕ ⋆[lsmul ℝ ℝ, μ] (U.indicator g)) x‖ₑ ≤
        ∫⁻ t, ‖(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ * ‖ϕ t‖ₑ * ‖U.indicator g (x - t)‖ₑ ∂μ :=
      enorm_convolution_le_lintegral (lsmul ℝ ℝ) μ x
    have hae : ∀ᵐ t ∂μ, ‖(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ * ‖ϕ t‖ₑ * ‖U.indicator g (x - t)‖ₑ ≤
        eLpNormEssSup ϕ μ * ‖U.indicator g (x - t)‖ₑ := by
      filter_upwards [ae_le_eLpNormEssSup (f := ϕ) (μ := μ)] with t ht
      calc ‖(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ * ‖ϕ t‖ₑ * ‖U.indicator g (x - t)‖ₑ
        _ ≤ 1 * eLpNormEssSup ϕ μ * ‖U.indicator g (x - t)‖ₑ :=
            mul_le_mul_left (mul_le_mul hL ht zero_le zero_le) _
        _ = eLpNormEssSup ϕ μ * ‖U.indicator g (x - t)‖ₑ := by rw [one_mul]
    have hqmp : QuasiMeasurePreserving (fun t : E ↦ x - t) μ μ :=
      quasiMeasurePreserving_sub_left_of_right_invariant μ x
    have hmeas_t : AEMeasurable (fun t ↦ ‖U.indicator g (x - t)‖ₑ) μ :=
      ((hg_meas.indicator hU_meas).comp_quasiMeasurePreserving hqmp).eNorm
    refine hpt.trans ((lintegral_mono_ae hae).trans ?_)
    rw [lintegral_const_mul'' _ hmeas_t]
    refine mul_le_mul_right ?_ _
    have hsub : (∫⁻ t, ‖U.indicator g (x - t)‖ₑ ∂μ) = ∫⁻ y, ‖U.indicator g y‖ₑ ∂μ := by
      let u1 : ℝˣ := Units.mk0 (-1 : ℝ) (by norm_num)
      have hmap_neg : Measure.map (MeasurableEquiv.smul u1 (α := E)) μ = μ := by
        change Measure.map (fun t : E ↦ (-1 : ℝ) • t) μ = μ
        rw [Measure.map_addHaar_smul μ (by norm_num : (-1 : ℝ) ≠ 0)]
        simp
      have hneg (h : E → ℝ≥0∞) : (∫⁻ t, h (-t) ∂μ) = ∫⁻ t, h t ∂μ := by
        have h1 := lintegral_map_equiv h (MeasurableEquiv.smul u1 (α := E)) (μ := μ)
        rw [hmap_neg] at h1
        refine (lintegral_congr fun t ↦ ?_).trans h1.symm
        change h (-t) = h (u1 • t)
        simp [u1]
      have heq : (fun t ↦ ‖U.indicator g (x - t)‖ₑ) = fun t ↦ ‖U.indicator g (-t + x)‖ₑ := by
        ext t; simp [sub_eq_add_neg, add_comm]
      rw [heq, hneg (fun t ↦ ‖U.indicator g (t + x)‖ₑ),
        lintegral_add_right_eq_self (fun y ↦ ‖U.indicator g y‖ₑ) x]
    rw [hsub, ← lintegral_indicator hU_meas]
    exact (lintegral_congr fun y ↦ by by_cases hy : y ∈ U <;> simp [hy]).le
  have hmeas_conv : AEStronglyMeasurable (ϕ ⋆[lsmul ℝ ℝ, μ] (U.indicator g)) (μ.restrict s) :=
    (hϕ_meas.convolution (lsmul ℝ ℝ) (hg_meas.indicator hU_meas)).restrict
  calc eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] g) p (μ.restrict s)
    _ = eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] (U.indicator g)) p (μ.restrict s) :=
        eLpNorm_congr_ae hcongr
    _ ≤ μ s ^ (1 / p.toReal) *
          eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] (U.indicator g)) (∞ : ℝ≥0∞) (μ.restrict s) := by
        have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (le_top : p ≤ ∞) hmeas_conv
        rw [Measure.restrict_apply_univ] at h
        have h1 : (1 / p.toReal - 1 / (∞ : ℝ≥0∞).toReal : ℝ) = 1 / p.toReal := by simp
        rw [h1] at h
        exact h.trans_eq (mul_comm _ _)
    _ ≤ μ s ^ (1 / p.toReal) * eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] (U.indicator g)) (∞ : ℝ≥0∞) μ :=
        mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _
    _ ≤ μ s ^ (1 / p.toReal) * (eLpNorm ϕ (∞ : ℝ≥0∞) μ * ∫⁻ x in U, ‖g x‖ₑ ∂μ) :=
        mul_le_mul_right hinf _
    _ = μ s ^ (1 / p.toReal) * eLpNorm ϕ (∞ : ℝ≥0∞) μ * ∫⁻ x in U, ‖g x‖ₑ ∂μ := by
        rw [mul_assoc]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_dyadic_interval_of_pos {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℤ, (2 : ℝ) ^ (k₀ - 1) < 2 * ε ∧ 2 * ε ≤ (2 : ℝ) ^ k₀ := by
  obtain ⟨m, hm1, hm2⟩ := exists_mem_Ioc_zpow (by positivity : 0 < 2 * ε) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨m + 1, ?_, ?_⟩
  · simpa only [add_sub_cancel_right] using hm1
  · exact hm2

private lemma eLpNorm_herzMollifier_top_le {J : E → ℝ} (hJ_cont : Continuous J)
    {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (herzMollifier J ε) (∞ : ℝ≥0∞) μ ≤
      ENNReal.ofReal (ε⁻¹ ^ Module.finrank ℝ E) * eLpNorm J (∞ : ℝ≥0∞) μ := by
  have hbound : ∀ᵐ x ∂μ, ‖herzMollifier J ε x‖ₑ ≤
      ENNReal.ofReal (ε⁻¹ ^ Module.finrank ℝ E) * eLpNorm J (∞ : ℝ≥0∞) μ := by
    have hqmp : QuasiMeasurePreserving (fun x : E ↦ ε⁻¹ • x) μ μ :=
      Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hε.ne')
    filter_upwards [hqmp.ae (ae_le_eLpNormEssSup (f := J) (μ := μ))] with x hx
    rw [herzMollifier_apply, eNorm_mul, Real.eNorm_of_nonneg (pow_nonneg (inv_nonneg.mpr hε.le) _),
      eLpNorm_exponent_top hJ_cont.aestronglyMeasurable]
    exact mul_le_mul_right hx _
  rw [eLpNorm_exponent_top (hJ_cont.herzMollifier ε).aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_eNorm_bound hbound

private lemma setLIntegral_herzBall_le_mul_eHomHerzNorm (hn : 1 ≤ Module.finrank ℝ E)
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hα_hi : HerzLocIntegrableCond (Module.finrank ℝ E) α p q) :
    ∃ C : ℝ≥0∞, C < (∞ : ℝ≥0∞) ∧
      ∀ (k₀ : ℤ) (g : E → F), AEStronglyMeasurable g μ →
        ∫⁻ x in herzBall E (k₀ + 1), ‖g x‖ₑ ∂μ ≤
          C * ENNReal.ofReal ((2 : ℝ) ^
            ((k₀ : ℝ) * ((Module.finrank ℝ E : ℝ) * (1 - 1 / p.toReal) - α))) *
            eHomHerzNorm μ α p q g := by
  let : Nontrivial E := nontrivial_of_finrank_pos hn
  have hzero_null : μ ({0} : Set E) = 0 := measure_singleton 0
  let n : ℕ := Module.finrank ℝ E
  let ω_inv : ℝ≥0∞ := μ (Metric.ball (0 : E) 1) ^ (1 - 1 / p.toReal)
  have h1p_nonneg : 0 ≤ 1 - 1 / p.toReal := by
    rcases eq_or_ne p (∞ : ℝ≥0∞) with rfl | hp_top
    · simp
    · have hp1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
      exact sub_nonneg.mpr (div_le_one_of_le₀ hp1 (zero_le_one.trans hp1))
  have hω_lt : ω_inv < (∞ : ℝ≥0∞) :=
    ENNReal.rpow_lt_top_of_nonneg h1p_nonneg measure_ball_lt_top.ne
  let β : ℝ := (n : ℝ) * (1 - 1 / p.toReal) - α
  let C_seq : ℝ≥0∞ :=
    if 0 < β then
      if q = 1 then ENNReal.ofReal ((2 : ℝ) ^ β)
      else if q = (∞ : ℝ≥0∞) then
        ENNReal.ofReal ((2 : ℝ) ^ β) * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-β)))⁻¹
      else
        (ENNReal.ofReal ((2 : ℝ) ^ (β * q.toReal.conjExponent)) *
          (1 - ENNReal.ofReal ((2 : ℝ) ^ (-(β * q.toReal.conjExponent))))⁻¹) ^
          (1 / q.toReal.conjExponent)
    else 1
  have hC_seq_lt : C_seq < (∞ : ℝ≥0∞) := by
    dsimp [C_seq]
    split_ifs with hβ hq1 hq_top
    · exact ENNReal.ofReal_lt_top
    · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      have hlt1 : ENNReal.ofReal ((2 : ℝ) ^ (-β)) < 1 :=
        ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hβ))
      exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt1)
    · have hq_gt : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
      have hqr_gt : 1 < q.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq_gt
      have hc_pos : 0 < q.toReal.conjExponent :=
        (Real.HolderConjugate.conjExponent hqr_gt).symm.pos
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_).ne
      have hlt1 : ENNReal.ofReal ((2 : ℝ) ^ (-(β * q.toReal.conjExponent))) < 1 :=
        ENNReal.ofReal_lt_one.mpr
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (mul_pos hβ hc_pos)))
      exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt1)
    · exact ENNReal.one_lt_top
  refine ⟨ω_inv * C_seq, ENNReal.mul_lt_top hω_lt hC_seq_lt, fun k₀ g hg ↦ ?_⟩
  have hsub : herzBall E (k₀ + 1) ⊆
      ({0} : Set E) ∪ ⋃ k : ℤ, if k ≤ k₀ + 1 then herzShell E k else ∅ := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      have hx_c : x ∈ ({0} : Set E)ᶜ := hx0
      rw [← iUnion_herzShell_eq_compl_zero] at hx_c
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx_c
      refine mem_iUnion.mpr ⟨k, ?_⟩
      have hk1 : k ≤ k₀ + 1 := by
        by_contra hnot; push Not at hnot
        have hxB := mem_herzBall_iff.mp hx
        rw [mem_herzShell_iff] at hk
        have hpow : (2 : ℝ) ^ (k₀ + 1) ≤ (2 : ℝ) ^ (k - 1) :=
          zpow_le_zpow_right₀ one_le_two (by omega)
        linarith [hxB, hk.1, hpow]
      simpa [hk1] using hk
  let u : ℤ → ℝ≥0∞ := fun k ↦
    if k ≤ k₀ + 1 then ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * β)) else 0
  let v : ℤ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm g p (μ.restrict (herzShell E k))
  have hterm (k : ℤ) :
      ∫⁻ x in (if k ≤ k₀ + 1 then herzShell E k else ∅), ‖g x‖ₑ ∂μ ≤ ω_inv * (u k * v k) := by
    by_cases hk : k ≤ k₀ + 1
    · simp only [hk, ↓reduceIte, u, v]
      have h1 : ∫⁻ x in herzShell E k, ‖g x‖ₑ ∂μ ≤
          μ (herzShell E k) ^ (1 - 1 / p.toReal) * eLpNorm g p (μ.restrict (herzShell E k)) := by
        have ha : ∫⁻ x in herzShell E k, ‖g x‖ₑ ∂μ = eLpNorm g 1 (μ.restrict (herzShell E k)) := by
          rw [eLpNorm_one_eq_lintegral_eNorm hg.restrict]
        have hb := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hg.restrict
          (μ := μ.restrict (herzShell E k))
        rw [Measure.restrict_apply_univ, ENNReal.toReal_one, one_div_one] at hb
        exact ha ▸ hb.trans_eq (mul_comm _ _)
      have hm : μ (herzShell E k) ^ (1 - 1 / p.toReal) ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) * (1 - 1 / p.toReal)))) * ω_inv := by
        calc μ (herzShell E k) ^ (1 - 1 / p.toReal)
          _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ (k * (n : ℤ))) * μ (Metric.ball 0 1)) ^
                (1 - 1 / p.toReal) := ENNReal.rpow_le_rpow (measure_herzShell_le μ k) h1p_nonneg
          _ = ENNReal.ofReal ((2 : ℝ) ^ (k * (n : ℤ))) ^ (1 - 1 / p.toReal) * ω_inv :=
              ENNReal.mul_rpow_of_nonneg _ _ h1p_nonneg
          _ = _ := by
              congr 1
              rw [ENNReal.ofReal_rpow_of_pos (zpow_pos two_pos _), ← Real.rpow_intCast,
                ← Real.rpow_mul two_pos.le]
              push_cast; rw [mul_assoc]
      have hpow : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) * (1 - 1 / p.toReal)))) =
          ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * β)) * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
        congr 2; dsimp [β]; ring
      calc ∫⁻ x in herzShell E k, ‖g x‖ₑ ∂μ
        _ ≤ μ (herzShell E k) ^ (1 - 1 / p.toReal) *
              eLpNorm g p (μ.restrict (herzShell E k)) := h1
        _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) * (1 - 1 / p.toReal)))) * ω_inv) *
              eLpNorm g p (μ.restrict (herzShell E k)) := mul_le_mul_left hm _
        _ = ω_inv * (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * β)) *
              (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
                eLpNorm g p (μ.restrict (herzShell E k)))) := by rw [hpow]; ring
    · simp [hk, u]
  have hsum_tsum (r : ℝ) (hr : 0 < r) :
      ∑' k : ℤ, (if k ≤ k₀ + 1 then ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * r)) else 0) =
        ENNReal.ofReal ((2 : ℝ) ^ (((k₀ : ℝ) + 1) * r)) *
          (1 - ENNReal.ofReal ((2 : ℝ) ^ (-r)))⁻¹ := by
    let e : ℕ ≃ ↑{k : ℤ | k ≤ k₀ + 1} :=
      { toFun := fun m ↦ ⟨k₀ + 1 - m, by change k₀ + 1 - (m : ℤ) ≤ k₀ + 1; omega⟩
        invFun := fun k ↦ (k₀ + 1 - k.1).toNat
        left_inv := fun m ↦ by dsimp; omega
        right_inv := fun k ↦ by ext; dsimp; have hk : k.1 ≤ k₀ + 1 := k.2; omega }
    have hsupp : Function.support
        (fun k : ℤ ↦ if k ≤ k₀ + 1 then ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * r)) else 0) ⊆
        {k : ℤ | k ≤ k₀ + 1} := fun k hk ↦ by
      by_contra hnot
      have hnot' : ¬ k ≤ k₀ + 1 := hnot
      exact hk (by dsimp only; rw [ite_eq_right]; exact fun h ↦ absurd h hnot')
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    have h1 : ∑' x : ↑{k : ℤ | k ≤ k₀ + 1},
        (if (x : ℤ) ≤ k₀ + 1 then ENNReal.ofReal ((2 : ℝ) ^ ((x : ℝ) * r)) else 0) =
        ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((((k₀ + 1 : ℤ) - m : ℤ) : ℝ) * r)) := by
      have he := Equiv.tsum_eq e (fun x : ↑{k : ℤ | k ≤ k₀ + 1} ↦
        if (x : ℤ) ≤ k₀ + 1 then ENNReal.ofReal ((2 : ℝ) ^ ((x : ℝ) * r)) else 0)
      rw [← he]
      refine tsum_congr fun m ↦ ?_
      simp [e, show k₀ + 1 - (m : ℤ) ≤ k₀ + 1 by omega]
    rw [h1]
    have hfac (m : ℕ) : ENNReal.ofReal ((2 : ℝ) ^ ((((k₀ + 1 : ℤ) - m : ℤ) : ℝ) * r)) =
        ENNReal.ofReal ((2 : ℝ) ^ (((k₀ : ℝ) + 1) * r)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-r))) ^ m := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      congr 2; push_cast; ring
    simp_rw [hfac, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsum : ∑' k : ℤ, u k * v k ≤
      C_seq * ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * β)) * eHomHerzNorm μ α p q g := by
    by_cases hβ : 0 < β
    · have hC : C_seq =
          if q = 1 then ENNReal.ofReal ((2 : ℝ) ^ β)
          else if q = (∞ : ℝ≥0∞) then
            ENNReal.ofReal ((2 : ℝ) ^ β) * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-β)))⁻¹
          else
            (ENNReal.ofReal ((2 : ℝ) ^ (β * q.toReal.conjExponent)) *
              (1 - ENNReal.ofReal ((2 : ℝ) ^ (-(β * q.toReal.conjExponent))))⁻¹) ^
              (1 / q.toReal.conjExponent) := by
        dsimp [C_seq]; simp only [hβ, ↓reduceIte]
      rcases eq_or_ne q 1 with rfl | hq1
      · simp only [hC, ↓reduceIte, eHomHerzNorm_eq_eFamLpNorm,
          eFamLpNorm_eq_tsum one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.rpow_one,
          one_div_one, ← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun k ↦ ?_
        have hu_le : u k ≤
            ENNReal.ofReal ((2 : ℝ) ^ β) * ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * β)) := by
          dsimp [u]; split_ifs with hk
          · rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
            refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
            have hk' : (k : ℝ) ≤ (k₀ : ℝ) + 1 := by exact_mod_cast hk
            linarith [mul_le_mul_of_nonneg_right hk' hβ.le]
          · exact zero_le
        exact mul_le_mul_left hu_le (v k)
      rcases eq_or_ne q (∞ : ℝ≥0∞) with rfl | hq_top
      · simp only [hC, ENNReal.top_ne_one, ↓reduceIte, eHomHerzNorm_eq_eFamLpNorm,
          eFamLpNorm_exponent_top]
        calc ∑' k : ℤ, u k * v k
          _ ≤ ∑' k : ℤ, u k * ⨆ j : ℤ, v j := tsum_le_tsum fun k ↦ mul_le_mul_right (le_iSup v k) _
          _ = (∑' k : ℤ, u k) * ⨆ j : ℤ, v j := ENNReal.tsum_mul_right
          _ = ENNReal.ofReal ((2 : ℝ) ^ β) * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-β)))⁻¹ *
                ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * β)) * ⨆ j : ℤ, v j := by
              rw [hsum_tsum β hβ]
              have hpow : ENNReal.ofReal ((2 : ℝ) ^ (((k₀ : ℝ) + 1) * β)) =
                  ENNReal.ofReal ((2 : ℝ) ^ β) * ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * β)) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
                congr 2; ring
              rw [hpow]; ring
      · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
        have hq_gt : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
        have hqr_gt : 1 < q.toReal := by
          simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq_gt
        have hhc : q.toReal.conjExponent.HolderConjugate q.toReal :=
          (Real.HolderConjugate.conjExponent hqr_gt).symm
        have hc_pos : 0 < q.toReal.conjExponent := hhc.pos
        have hholder := ENNReal.inner_le_Lp_mul_Lq_tsum u v hhc
        rw [← eFamLpNorm_eq_tsum hq0 hq_top, ← eHomHerzNorm_eq_eFamLpNorm] at hholder
        refine hholder.trans (mul_le_mul_left ?_ _)
        have hu_pow : (∑' k : ℤ, u k ^ q.toReal.conjExponent) =
            ENNReal.ofReal ((2 : ℝ) ^ (β * q.toReal.conjExponent)) *
              (1 - ENNReal.ofReal ((2 : ℝ) ^ (-(β * q.toReal.conjExponent))))⁻¹ *
              ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * (β * q.toReal.conjExponent))) := by
          have heq : (fun k : ℤ ↦ u k ^ q.toReal.conjExponent) = fun k : ℤ ↦
              if k ≤ k₀ + 1 then
                ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (β * q.toReal.conjExponent)))
              else 0 := by
            ext k; dsimp [u]; split_ifs
            · rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
                ← Real.rpow_mul two_pos.le, mul_assoc]
            · exact ENNReal.zero_rpow_of_pos hc_pos
          rw [heq, hsum_tsum (β * q.toReal.conjExponent) (mul_pos hβ hc_pos)]
          have hpow : ENNReal.ofReal ((2 : ℝ) ^ (((k₀ : ℝ) + 1) * (β * q.toReal.conjExponent))) =
              ENNReal.ofReal ((2 : ℝ) ^ (β * q.toReal.conjExponent)) *
                ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * (β * q.toReal.conjExponent))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
            congr 2; ring
          rw [hpow]; ring
        rw [hu_pow, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        have hC' : C_seq =
            (ENNReal.ofReal ((2 : ℝ) ^ (β * q.toReal.conjExponent)) *
              (1 - ENNReal.ofReal ((2 : ℝ) ^ (-(β * q.toReal.conjExponent))))⁻¹) ^
              (1 / q.toReal.conjExponent) := by
          dsimp [C_seq]; simp only [hβ, hq1, hq_top, ↓reduceIte]
        rw [← hC']
        rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
          ← Real.rpow_mul two_pos.le]
        have hc0 : q.toReal.conjExponent ≠ 0 := hc_pos.ne'
        have hexp : (k₀ : ℝ) * (β * q.toReal.conjExponent) * (1 / q.toReal.conjExponent) =
            (k₀ : ℝ) * β := by field_simp [hc0]
        rw [hexp]
    · have hcond_eq : α = (n : ℝ) * (1 - 1 / p.toReal) ∧ q = 1 := by
        rcases hα_hi with hlt | heq
        · exfalso; exact hβ (sub_pos.mpr hlt)
        · exact heq
      have hβ0 : β = 0 := by dsimp [β]; linarith [hcond_eq.1]
      have hq1 : q = 1 := hcond_eq.2
      have hC : C_seq = 1 := by dsimp [C_seq]; simp only [hβ, ↓reduceIte]
      rw [hC, hβ0, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul, one_mul]
      calc ∑' k : ℤ, u k * v k
        _ ≤ ∑' k : ℤ, v k := tsum_le_tsum fun k ↦ by dsimp [u]; split_ifs <;> simp [hβ0]
        _ = eHomHerzNorm μ α p q g := by
            rw [hq1, eHomHerzNorm_eq_eFamLpNorm,
              eFamLpNorm_eq_tsum one_ne_zero ENNReal.one_ne_top]
            simp [v]
  calc ∫⁻ x in herzBall E (k₀ + 1), ‖g x‖ₑ ∂μ
    _ ≤ ∫⁻ x in ({0} : Set E) ∪ ⋃ k : ℤ, (if k ≤ k₀ + 1 then herzShell E k else ∅),
          ‖g x‖ₑ ∂μ := lintegral_mono_set hsub
    _ ≤ ∫⁻ x in ({0} : Set E), ‖g x‖ₑ ∂μ +
          ∫⁻ x in ⋃ k : ℤ, (if k ≤ k₀ + 1 then herzShell E k else ∅), ‖g x‖ₑ ∂μ :=
        lintegral_union_le _ _ _
    _ = ∫⁻ x in ⋃ k : ℤ, (if k ≤ k₀ + 1 then herzShell E k else ∅), ‖g x‖ₑ ∂μ := by
        rw [setLIntegral_measure_zero ({0} : Set E) _ hzero_null, zero_add]
    _ ≤ ∑' k : ℤ, ∫⁻ x in (if k ≤ k₀ + 1 then herzShell E k else ∅), ‖g x‖ₑ ∂μ :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℤ, ω_inv * (u k * v k) := tsum_le_tsum hterm
    _ = ω_inv * ∑' k : ℤ, u k * v k := ENNReal.tsum_mul_left
    _ ≤ ω_inv * (C_seq * ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * β)) * eHomHerzNorm μ α p q g) :=
        mul_le_mul_right hsum _
    _ = ω_inv * C_seq * ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * β)) * eHomHerzNorm μ α p q g := by
        ring

/-- Uniform homogeneous Herz operator bound for `herzMollifier J ε` for all `0 < ε` when
`-(Module.finrank ℝ E : ℝ) / p.toReal < α` and `HerzLocIntegrableCond (Module.finrank ℝ E) α p q`
(`1 ≤ p ≤ ∞`, `1 ≤ q ≤ ∞`, `1 ≤ Module.finrank ℝ E`). -/
theorem eHomHerzNorm_mollifier_le [NormedSpace ℝ F] (hn : 1 ≤ Module.finrank ℝ E)
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hα_lo : -(Module.finrank ℝ E : ℝ) / p.toReal < α)
    (hα_hi : HerzLocIntegrableCond (Module.finrank ℝ E) α p q)
    {J : E → ℝ} (hJ_cont : Continuous J) (hJ_cpt : HasCompactSupport J)
    (hJ_supp : tsupport J ⊆ Metric.closedBall 0 1) (hJ_nonneg : ∀ x, 0 ≤ J x)
    (hJ_int : ∫ x, J x ∂μ = 1) :
    ∃ C : ℝ≥0, ∀ {ε : ℝ}, 0 < ε → ∀ {f : E → F},
      AEStronglyMeasurable f μ →
        eHomHerzNorm μ α p q (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] f) ≤
          C * eHomHerzNorm μ α p q f := by
  have : Nontrivial E := nontrivial_of_finrank_pos hn
  obtain ⟨C_ball, hC_ball_lt, hball_bound⟩ :=
    setLIntegral_herzBall_le_mul_eHomHerzNorm (μ := μ) (F := F) hn hp hq hα_hi
  let n : ℕ := Module.finrank ℝ E
  let ω : ℝ≥0∞ := μ (Metric.ball (0 : E) 1)
  have hω_lt : ω < (∞ : ℝ≥0∞) := measure_ball_lt_top
  let θ : ℝ := α + (n : ℝ) / p.toReal
  have hθ : 0 < θ := by
    have hα' : -((n : ℝ) / p.toReal) < α := by simpa only [neg_div] using hα_lo
    dsimp [θ]; linarith
  let C_J : ℝ≥0∞ := eLpNorm J (∞ : ℝ≥0∞) μ
  have hC_J_lt : C_J < (∞ : ℝ≥0∞) :=
    (hJ_cont.memLp_of_hasCompactSupport hJ_cpt).eLpNorm_lt_top
  let c1 : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ |α|)
  let C_far : ℝ≥0∞ := 3 * c1
  have hC_far_lt : C_far < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  let C_geom : ℝ≥0∞ :=
    if q = (∞ : ℝ≥0∞) then (1 - ENNReal.ofReal ((2 : ℝ) ^ (-θ)))⁻¹
    else ((1 - ENNReal.ofReal ((2 : ℝ) ^ (-(θ * q.toReal))))⁻¹) ^ (1 / q.toReal)
  have hC_geom_lt : C_geom < (∞ : ℝ≥0∞) := by
    dsimp [C_geom]
    split_ifs with hq_top
    · have hlt1 : ENNReal.ofReal ((2 : ℝ) ^ (-θ)) < 1 :=
        ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hθ))
      exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt1)
    · have hqr : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
      have hlt1 : ENNReal.ofReal ((2 : ℝ) ^ (-(θ * q.toReal))) < 1 :=
        ENNReal.ofReal_lt_one.mpr
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (mul_pos hθ hqr)))
      exact (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt1)).ne
  let C_near : ℝ≥0∞ :=
    ω ^ (1 / p.toReal) * C_J * C_ball * ENNReal.ofReal ((2 : ℝ) ^ (2 * (n : ℝ))) * C_geom
  have hC_near_lt : C_near < (∞ : ℝ≥0∞) := by
    refine ENNReal.mul_lt_top ?_ hC_geom_lt
    refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    refine ENNReal.mul_lt_top ?_ hC_ball_lt
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hω_lt.ne) hC_J_lt
  let C_tot : ℝ≥0∞ := C_far + C_near
  have hC_tot_lt : C_tot < (∞ : ℝ≥0∞) := ENNReal.add_lt_top.mpr ⟨hC_far_lt, hC_near_lt⟩
  refine ⟨C_tot.toNNReal, fun {ε} hε {f} hf ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC_tot_lt.ne]
  obtain ⟨k₀, hk₀_lt, hk₀_le⟩ := exists_dyadic_interval_of_pos hε
  let ϕ : E → ℝ := herzMollifier J ε
  have hϕ_meas : AEStronglyMeasurable ϕ μ := (hJ_cont.herzMollifier ε).aestronglyMeasurable
  have hϕ_one : eLpNorm ϕ 1 μ = 1 := eLpNorm_herzMollifier_one hJ_cont hJ_cpt hJ_nonneg hJ_int hε
  have hϕ_supp : tsupport ϕ ⊆ Metric.closedBall 0 ε := tsupport_herzMollifier_subset hJ_supp hε
  let w : ℤ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm f p (μ.restrict (herzShell E k))
  let wConv : ℤ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
      eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] f) p (μ.restrict (herzShell E k))
  have hfar (k : ℤ) (hk : k₀ < k) :
      wConv k ≤ c1 * w (k - 1) + c1 * w k + c1 * w (k + 1) := by
    have hge : 2 * ε ≤ (2 : ℝ) ^ (k - 1) :=
      hk₀_le.trans (zpow_le_zpow_right₀ one_le_two (by omega))
    let U : Set E := herzShell E (k - 1) ∪ herzShell E k ∪ herzShell E (k + 1)
    have hU_meas : MeasurableSet U :=
      ((measurableSet_herzShell _).union (measurableSet_herzShell _)).union
        (measurableSet_herzShell _)
    have hU : ∀ x ∈ herzShell E k, ∀ t ∈ tsupport ϕ, x - t ∈ U := fun x hx t ht ↦
      sub_mem_herzShell_union_of_ge hε hge hx (hϕ_supp ht)
    have hconv := eLpNorm_convolution_restrict_le hp hϕ_meas hf (measurableSet_herzShell k)
      hU_meas hU
    rw [hϕ_one, one_mul] at hconv
    have hU_le : eLpNorm f p (μ.restrict U) ≤
        eLpNorm f p (μ.restrict (herzShell E (k - 1))) +
          eLpNorm f p (μ.restrict (herzShell E k)) +
          eLpNorm f p (μ.restrict (herzShell E (k + 1))) := by
      have hsub1 : (herzShell E (k - 1) ∪ herzShell E k).indicator f =
          (herzShell E (k - 1)).indicator f + (herzShell E k).indicator f := by
        ext x
        have hdisj : Disjoint (herzShell E (k - 1)) (herzShell E k) :=
          pairwiseDisjoint_herzShell trivial trivial (by omega)
        by_cases hx1 : x ∈ herzShell E (k - 1)
        · have hx2 : x ∉ herzShell E k := Set.disjoint_left.mp hdisj hx1
          simp [hx1, hx2]
        · by_cases hx2 : x ∈ herzShell E k <;> simp [hx1, hx2]
      have hsub2 : U.indicator f =
          (herzShell E (k - 1) ∪ herzShell E k).indicator f +
            (herzShell E (k + 1)).indicator f := by
        ext x
        have hdisj1 : Disjoint (herzShell E (k - 1)) (herzShell E (k + 1)) :=
          pairwiseDisjoint_herzShell trivial trivial (by omega)
        have hdisj2 : Disjoint (herzShell E k) (herzShell E (k + 1)) :=
          pairwiseDisjoint_herzShell trivial trivial (by omega)
        by_cases hx12 : x ∈ herzShell E (k - 1) ∪ herzShell E k
        · have hx3 : x ∉ herzShell E (k + 1) := by
            rcases hx12 with h1 | h2
            · exact Set.disjoint_left.mp hdisj1 h1
            · exact Set.disjoint_left.mp hdisj2 h2
          have hxU : x ∈ U := Or.inl hx12
          simp [hxU, hx12, hx3]
        · by_cases hx3 : x ∈ herzShell E (k + 1)
          · have hxU : x ∈ U := Or.inr hx3
            simp [hxU, hx12, hx3]
          · have hxU : x ∉ U := by rintro (h | h) <;> contradiction
            simp [hxU, hx12, hx3]
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hU_meas.nullMeasurableSet,
        ← eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_herzShell _).nullMeasurableSet,
        ← eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_herzShell _).nullMeasurableSet,
        ← eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_herzShell _).nullMeasurableSet,
        hsub2, hsub1]
      exact (eLpNorm_add_le hp).trans (add_le_add_left (eLpNorm_add_le hp) _)
    have hpow_le (d : ℤ) (hd : |d| ≤ 1) :
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) ≤
          c1 * ENNReal.ofReal ((2 : ℝ) ^ (((k + d : ℤ) : ℝ) * α)) := by
      dsimp [c1]
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      push_cast
      have hd_abs : -(1 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 1 := by exact_mod_cast abs_le.mp hd
      nlinarith [neg_abs_le α, le_abs_self α]
    calc wConv k
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            (eLpNorm f p (μ.restrict (herzShell E (k - 1))) +
              eLpNorm f p (μ.restrict (herzShell E k)) +
              eLpNorm f p (μ.restrict (herzShell E (k + 1)))) :=
          mul_le_mul_right (hconv.trans hU_le) _
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
              eLpNorm f p (μ.restrict (herzShell E (k - 1))) +
            ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
              eLpNorm f p (μ.restrict (herzShell E k)) +
            ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
              eLpNorm f p (μ.restrict (herzShell E (k + 1))) := by ring
      _ ≤ c1 * w (k - 1) + c1 * w k + c1 * w (k + 1) := by
          have h1 : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) ≤
              c1 * ENNReal.ofReal ((2 : ℝ) ^ (((k - 1 : ℤ) : ℝ) * α)) := by
            simpa only [sub_eq_add_neg] using hpow_le (-1) (by decide)
          have h2 : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) ≤
              c1 * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) :=
            le_mul_of_one_le_left zero_le
              (ENNReal.one_le_ofReal.mpr (Real.one_le_rpow one_le_two (abs_nonneg α)))
          have h3 := hpow_le 1 (by decide)
          dsimp [w]
          refine add_le_add (add_le_add ?_ ?_) ?_
          · rw [← mul_assoc]; exact mul_le_mul_left h1 _
          · rw [← mul_assoc]; exact mul_le_mul_left h2 _
          · rw [← mul_assoc]; exact mul_le_mul_left h3 _
  have hnear (k : ℤ) (hk : k ≤ k₀) :
      wConv k ≤
        ω ^ (1 / p.toReal) * C_J * C_ball * ENNReal.ofReal ((2 : ℝ) ^ (2 * (n : ℝ))) *
          ENNReal.ofReal ((2 : ℝ) ^ (((k - k₀ : ℤ) : ℝ) * θ)) * eHomHerzNorm μ α p q f := by
    have hU : ∀ x ∈ herzShell E k, ∀ t ∈ tsupport ϕ, x - t ∈ herzBall E (k₀ + 1) := by
      intro x hx t ht
      have ht' := hϕ_supp ht
      rw [mem_herzShell_iff, dist_zero_right] at hx
      rw [Metric.mem_closedBall, dist_zero_right] at ht'
      rw [mem_herzBall_iff, dist_zero_right]
      have hk_le' : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k₀ := zpow_le_zpow_right₀ one_le_two hk
      have hk1_eq : (2 : ℝ) ^ (k₀ + 1) = (2 : ℝ) ^ k₀ + (2 : ℝ) ^ k₀ := by
        rw [zpow_add₀ two_ne_zero, zpow_one]; ring
      have heps_lt : ε < (2 : ℝ) ^ k₀ := by linarith
      exact (norm_sub_le x t).trans_lt (by linarith [hx.2, ht'])
    have hconv := eLpNorm_convolution_restrict_top_one p hϕ_meas hf (measurableSet_herzShell k)
      (measurableSet_herzBall (k₀ + 1)) hU
    have hm : μ (herzShell E k) ^ (1 / p.toReal) ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) / p.toReal))) * ω ^ (1 / p.toReal) := by
      calc μ (herzShell E k) ^ (1 / p.toReal)
        _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ (k * (n : ℤ))) * ω) ^ (1 / p.toReal) :=
            ENNReal.rpow_le_rpow (measure_herzShell_le μ k) (by positivity)
        _ = ENNReal.ofReal ((2 : ℝ) ^ (k * (n : ℤ))) ^ (1 / p.toReal) * ω ^ (1 / p.toReal) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ = _ := by
            congr 1
            rw [ENNReal.ofReal_rpow_of_pos (zpow_pos two_pos _), ← Real.rpow_intCast,
              ← Real.rpow_mul two_pos.le]
            push_cast; rw [mul_assoc, mul_one_div]
    have htop_ϕ : eLpNorm ϕ (∞ : ℝ≥0∞) μ ≤
        ENNReal.ofReal (ε⁻¹ ^ n) * C_J := eLpNorm_herzMollifier_top_le hJ_cont hε
    have hball := hball_bound k₀ f hf
    have heps_le : ENNReal.ofReal (ε⁻¹ ^ n) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (n : ℝ))) *
          ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * (n : ℝ))) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hinv_le : ε⁻¹ < (2 : ℝ) ^ (2 - k₀ : ℤ) := by
        have hpow : (2 : ℝ) ^ (k₀ - 2) < ε := by
          have : (2 : ℝ) ^ (k₀ - 2) = (2 : ℝ) ^ (k₀ - 1) / 2 := by
            rw [show (k₀ - 2 : ℤ) = (k₀ - 1) - 1 by ring, zpow_sub₀ two_ne_zero, zpow_one]
          linarith [hk₀_lt]
        rw [inv_lt_comm₀ hε (zpow_pos two_pos _), ← zpow_neg, neg_sub]
        exact hpow
      have hpow_le : ε⁻¹ ^ n ≤ ((2 : ℝ) ^ (2 - k₀ : ℤ)) ^ n :=
        pow_le_pow_left₀ (inv_nonneg.mpr hε.le) hinv_le.le n
      refine hpow_le.trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_intCast (2 : ℝ) (2 - k₀),
        ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      congr 2; push_cast; ring
    have hpow_tot :
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
          ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) / p.toReal))) *
          ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * (n : ℝ))) *
          ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * ((n : ℝ) * (1 - 1 / p.toReal) - α))) =
        ENNReal.ofReal ((2 : ℝ) ^ (((k - k₀ : ℤ) : ℝ) * θ)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 2; push_cast; dsimp [θ]; ring
    calc wConv k
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            (μ (herzShell E k) ^ (1 / p.toReal) * eLpNorm ϕ (∞ : ℝ≥0∞) μ *
              ∫⁻ x in herzBall E (k₀ + 1), ‖f x‖ₑ ∂μ) := mul_le_mul_right hconv _
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            ((ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) / p.toReal))) * ω ^ (1 / p.toReal)) *
              (ENNReal.ofReal (ε⁻¹ ^ n) * C_J) *
              (C_ball * ENNReal.ofReal ((2 : ℝ) ^
                ((k₀ : ℝ) * ((n : ℝ) * (1 - 1 / p.toReal) - α))) * eHomHerzNorm μ α p q f)) := by
          refine mul_le_mul_right (mul_le_mul (mul_le_mul hm htop_ϕ zero_le zero_le)
            hball zero_le zero_le) _
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            ((ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) / p.toReal))) * ω ^ (1 / p.toReal)) *
              ((ENNReal.ofReal ((2 : ℝ) ^ (2 * (n : ℝ))) *
                ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * (n : ℝ)))) * C_J) *
              (C_ball * ENNReal.ofReal ((2 : ℝ) ^
                ((k₀ : ℝ) * ((n : ℝ) * (1 - 1 / p.toReal) - α))) * eHomHerzNorm μ α p q f)) := by
          refine mul_le_mul_right (mul_le_mul_left (mul_le_mul_right
            (mul_le_mul_left heps_le _) _) _) _
      _ = ω ^ (1 / p.toReal) * C_J * C_ball * ENNReal.ofReal ((2 : ℝ) ^ (2 * (n : ℝ))) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
              ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((n : ℝ) / p.toReal))) *
              ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * (n : ℝ))) *
              ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * ((n : ℝ) * (1 - 1 / p.toReal) - α)))) *
            eHomHerzNorm μ α p q f := by ring
      _ = _ := by rw [hpow_tot]
  let wNear : ℤ → ℝ≥0∞ := fun k ↦ if k ≤ k₀ then wConv k else 0
  let wFar : ℤ → ℝ≥0∞ := fun k ↦ if k₀ < k then wConv k else 0
  have hw_split (k : ℤ) : wConv k ≤ wNear k + wFar k := by
    by_cases hk : k ≤ k₀
    · have hnot : ¬ k₀ < k := not_lt.mpr hk
      simp only [wNear, wFar, hk, hnot, ↓reduceIte, add_zero, le_rfl]
    · have hk' : k₀ < k := lt_of_not_ge hk
      simp only [wNear, wFar, hk, hk', ↓reduceIte, zero_add, le_rfl]
  have hw_far_bound : eFamLpNorm q wFar ≤ C_far * eHomHerzNorm μ α p q f := by
    have hle1 : eFamLpNorm q wFar ≤
        eFamLpNorm q (fun k ↦ c1 * w (k - 1) + c1 * w k + c1 * w (k + 1)) := by
      refine eFamLpNorm_mono fun k ↦ ?_
      dsimp [wFar]; split_ifs with hk
      · exact hfar k hk
      · exact zero_le
    have hw_norm : eFamLpNorm q w = eHomHerzNorm μ α p q f := by
      simp [w, eHomHerzNorm_eq_eFamLpNorm]
    have hs1 : eFamLpNorm q (fun k : ℤ ↦ w (k - 1)) = eHomHerzNorm μ α p q f := by
      rw [← hw_norm]
      exact eFamLpNorm_comp_equiv (Equiv.subRight (1 : ℤ)) q w
    have hs2 : eFamLpNorm q (fun k : ℤ ↦ w (k + 1)) = eHomHerzNorm μ α p q f := by
      rw [← hw_norm]
      exact eFamLpNorm_comp_equiv (Equiv.addRight (1 : ℤ)) q w
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    let s1 : ℤ → ℝ≥0∞ := fun k ↦ c1 * w (k - 1)
    let s2 : ℤ → ℝ≥0∞ := fun k ↦ c1 * w k
    let s3 : ℤ → ℝ≥0∞ := fun k ↦ c1 * w (k + 1)
    have hs1' : eFamLpNorm q s1 = c1 * eHomHerzNorm μ α p q f := by
      dsimp [s1]; rw [eFamLpNorm_const_mul, ite_eq_right hq0, hs1]
    have hs2' : eFamLpNorm q s2 = c1 * eHomHerzNorm μ α p q f := by
      dsimp [s2]; rw [eFamLpNorm_const_mul, ite_eq_right hq0, hw_norm]
    have hs3' : eFamLpNorm q s3 = c1 * eHomHerzNorm μ α p q f := by
      dsimp [s3]; rw [eFamLpNorm_const_mul, ite_eq_right hq0, hs2]
    calc eFamLpNorm q wFar
      _ ≤ eFamLpNorm q (fun k ↦ s1 k + s2 k + s3 k) := hle1
      _ ≤ eFamLpNorm q (fun k ↦ s1 k + s2 k) + eFamLpNorm q s3 := eFamLpNorm_add_le hq _ _
      _ ≤ (eFamLpNorm q s1 + eFamLpNorm q s2) + eFamLpNorm q s3 :=
          add_le_add_left (eFamLpNorm_add_le hq _ _) _
      _ = C_far * eHomHerzNorm μ α p q f := by rw [hs1', hs2', hs3']; dsimp [C_far]; ring
  have hw_near_bound : eFamLpNorm q wNear ≤ C_near * eHomHerzNorm μ α p q f := by
    let A : ℝ≥0∞ :=
      ω ^ (1 / p.toReal) * C_J * C_ball * ENNReal.ofReal ((2 : ℝ) ^ (2 * (n : ℝ))) *
        eHomHerzNorm μ α p q f
    let gseq : ℤ → ℝ≥0∞ := fun k ↦
      if k ≤ k₀ then A * ENNReal.ofReal ((2 : ℝ) ^ (((k - k₀ : ℤ) : ℝ) * θ)) else 0
    have hle_g : eFamLpNorm q wNear ≤ eFamLpNorm q gseq := by
      refine eFamLpNorm_mono fun k ↦ ?_
      dsimp [wNear, gseq, A]; split_ifs with hk
      · exact (hnear k hk).trans_eq (by ring)
      · exact le_rfl
    have hg_eq : eFamLpNorm q gseq ≤ A * C_geom := by
      let e : ℕ ≃ {k : ℤ // k ≤ k₀} :=
        { toFun := fun m ↦ ⟨k₀ - m, by omega⟩
          invFun := fun k ↦ (k₀ - k.1).toNat
          left_inv := fun m ↦ by dsimp; omega
          right_inv := fun k ↦ by ext; dsimp; have := k.2; omega }
      rcases eq_or_ne q (∞ : ℝ≥0∞) with rfl | hq_top
      · rw [eFamLpNorm_exponent_top]
        have hC_geom_eq : C_geom = (1 - ENNReal.ofReal ((2 : ℝ) ^ (-θ)))⁻¹ := by
          dsimp [C_geom]
        rw [hC_geom_eq]
        have h1_le : 1 ≤ (1 - ENNReal.ofReal ((2 : ℝ) ^ (-θ)))⁻¹ := by
          rw [ENNReal.one_le_inv]
          exact tsub_le_self
        calc ⨆ k : ℤ, gseq k
          _ ≤ A := iSup_le fun k ↦ by
              dsimp [gseq]; split_ifs with hk
              · refine mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr ?_)
                have hk_r : ((k - k₀ : ℤ) : ℝ) ≤ 0 := by
                  push_cast; exact sub_nonpos.mpr (by exact_mod_cast hk)
                exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two
                  (mul_nonpos_of_nonpos_of_nonneg hk_r hθ.le)
              · exact zero_le
          _ ≤ A * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-θ)))⁻¹ := le_mul_of_one_le_right zero_le h1_le
      · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
        have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
        rw [eFamLpNorm_eq_tsum hq0 hq_top]
        have hsupp : Function.support (fun k : ℤ ↦ gseq k ^ q.toReal) ⊆ {k : ℤ | k ≤ k₀} := by
          intro k hk
          by_contra hnot
          have hnot' : ¬ k ≤ k₀ := hnot
          exact hk (by dsimp [gseq]; simp [hnot', ENNReal.zero_rpow_of_pos hqr])
        have hsub_t : (∑' x : {k : ℤ // k ≤ k₀}, gseq x.1 ^ q.toReal) =
            ∑' k : ℤ, gseq k ^ q.toReal :=
          tsum_subtype_eq_of_support_subset hsupp
        have htsum_eq : (∑' k : ℤ, gseq k ^ q.toReal) =
            ∑' m : ℕ, A ^ q.toReal * (ENNReal.ofReal ((2 : ℝ) ^ (-(θ * q.toReal)))) ^ m := by
          rw [← hsub_t, ← Equiv.tsum_eq e]
          refine tsum_congr fun m ↦ ?_
          have hm_le : k₀ - (m : ℤ) ≤ k₀ := by omega
          simp only [e, Equiv.coe_fn_mk, gseq, hm_le, ↓reduceIte,
            ENNReal.mul_rpow_of_nonneg _ _ hqr.le]
          congr 1
          rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
            ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le]
          congr 2; push_cast; ring
        rw [htsum_eq, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hqr.ne', ENNReal.rpow_one]
        dsimp [C_geom]; simp only [hq_top, ↓reduceIte, le_rfl]
    calc eFamLpNorm q wNear
      _ ≤ eFamLpNorm q gseq := hle_g
      _ ≤ A * C_geom := hg_eq
      _ = C_near * eHomHerzNorm μ α p q f := by dsimp [A, C_near]; ring
  rw [eHomHerzNorm_eq_eFamLpNorm]
  calc eFamLpNorm q wConv
    _ ≤ eFamLpNorm q (fun k ↦ wNear k + wFar k) := eFamLpNorm_mono hw_split
    _ ≤ eFamLpNorm q wNear + eFamLpNorm q wFar := eFamLpNorm_add_le hq _ _
    _ ≤ C_near * eHomHerzNorm μ α p q f + C_far * eHomHerzNorm μ α p q f :=
        add_le_add hw_near_bound hw_far_bound
    _ = C_tot * eHomHerzNorm μ α p q f := by dsimp [C_tot]; ring

private lemma eInhomHerzNorm_mollifier_shell_le [NormedSpace ℝ F]
    {α : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {ϕ : E → ℝ} (hϕ_meas : AEStronglyMeasurable ϕ μ)
    (hϕ_one : eLpNorm ϕ 1 μ = 1) {ε : ℝ} (hε : 0 < ε)
    (hϕ_supp : tsupport ϕ ⊆ Metric.closedBall 0 ε) {f : E → F} (hf : AEStronglyMeasurable f μ)
    (k : ℕ) (hge : 2 * ε ≤ (2 : ℝ) ^ (k : ℤ)) :
    ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
        eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] f) p (μ.restrict (herzShell E ((k : ℤ) + 1))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ |α|) * (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
        eLpNorm f p (μ.restrict (if k = 0 then herzBall E 0 else herzShell E (k : ℤ)))) +
      ENNReal.ofReal ((2 : ℝ) ^ |α|) * (ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
        eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + 1)))) +
      ENNReal.ofReal ((2 : ℝ) ^ |α|) * (ENNReal.ofReal ((2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * α)) *
        eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + 2)))) := by
  let c1 : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ |α|)
  let kZ : ℤ := (k : ℤ) + 1
  have hge' : 2 * ε ≤ (2 : ℝ) ^ (kZ - 1) := by simpa [kZ] using hge
  let S0 : Set E := if k = 0 then herzBall E 0 else herzShell E (k : ℤ)
  have hS0_meas : MeasurableSet S0 := by
    dsimp [S0]; split_ifs
    · exact measurableSet_herzBall 0
    · exact measurableSet_herzShell _
  have hS0_eq : ∀ x ∈ herzShell E kZ, ∀ t ∈ tsupport ϕ,
      x - t ∈ S0 ∪ herzShell E kZ ∪ herzShell E (kZ + 1) := by
    intro x hx t ht
    rcases sub_mem_herzShell_union_of_ge hε hge' hx (hϕ_supp ht) with (h1 | h2) | h3
    · left; left
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [↓reduceIte, S0]
        rw [mem_herzShell_iff, dist_zero_right] at h1
        rw [mem_herzBall_iff, zpow_zero, dist_zero_right]
        simpa [kZ] using h1.2
      · simp only [hk0, ↓reduceIte, S0]
        simpa [kZ] using h1
    · left; right; exact h2
    · right; exact h3
  let U : Set E := S0 ∪ herzShell E kZ ∪ herzShell E (kZ + 1)
  have hU_meas : MeasurableSet U :=
    (hS0_meas.union (measurableSet_herzShell _)).union (measurableSet_herzShell _)
  have hconv := eLpNorm_convolution_restrict_le hp hϕ_meas hf (measurableSet_herzShell kZ)
    hU_meas hS0_eq
  rw [hϕ_one, one_mul] at hconv
  have hdisj01 : Disjoint S0 (herzShell E kZ) := by
    dsimp [S0]; split_ifs
    · rw [Set.disjoint_left]; intro x hx1 hx2
      rw [mem_herzBall_iff, zpow_zero, dist_zero_right] at hx1
      rw [mem_herzShell_iff, dist_zero_right] at hx2
      have hkZ : kZ - 1 = 0 := by omega
      rw [hkZ, zpow_zero] at hx2; linarith [hx1, hx2.1]
    · exact pairwiseDisjoint_herzShell trivial trivial (by omega)
  have hdisj02 : Disjoint S0 (herzShell E (kZ + 1)) := by
    dsimp [S0]; split_ifs
    · rw [Set.disjoint_left]; intro x hx1 hx2
      rw [mem_herzBall_iff, zpow_zero, dist_zero_right] at hx1
      rw [mem_herzShell_iff, dist_zero_right] at hx2
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (kZ + 1 - 1) := one_le_zpow₀ one_le_two (by omega)
      linarith [hx1, hx2.1]
    · exact pairwiseDisjoint_herzShell trivial trivial (by omega)
  have hdisj12 : Disjoint (herzShell E kZ) (herzShell E (kZ + 1)) :=
    pairwiseDisjoint_herzShell trivial trivial (by omega)
  have hU_le : eLpNorm f p (μ.restrict U) ≤
      eLpNorm f p (μ.restrict S0) + eLpNorm f p (μ.restrict (herzShell E kZ)) +
        eLpNorm f p (μ.restrict (herzShell E (kZ + 1))) := by
    have hsub1 : (S0 ∪ herzShell E kZ).indicator f =
        S0.indicator f + (herzShell E kZ).indicator f := by
      ext x; by_cases hx1 : x ∈ S0
      · simp [hx1, Set.disjoint_left.mp hdisj01 hx1]
      · by_cases hx2 : x ∈ herzShell E kZ <;> simp [hx1, hx2]
    have hsub2 : U.indicator f =
        (S0 ∪ herzShell E kZ).indicator f + (herzShell E (kZ + 1)).indicator f := by
      ext x; by_cases hx12 : x ∈ S0 ∪ herzShell E kZ
      · have hx3 : x ∉ herzShell E (kZ + 1) := by
          rcases hx12 with h1 | h2
          · exact Set.disjoint_left.mp hdisj02 h1
          · exact Set.disjoint_left.mp hdisj12 h2
        simp [U, hx12, hx3]
      · by_cases hx3 : x ∈ herzShell E (kZ + 1)
        · simp [U, hx12, hx3]
        · have hxU : x ∉ U := by rintro (h | h) <;> contradiction
          simp [hxU, hx12, hx3]
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hU_meas.nullMeasurableSet,
      ← eLpNorm_indicator_eq_eLpNorm_restrict hS0_meas.nullMeasurableSet,
      ← eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_herzShell _).nullMeasurableSet,
      ← eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_herzShell _).nullMeasurableSet,
      hsub2, hsub1]
    exact (eLpNorm_add_le hp).trans (add_le_add_left (eLpNorm_add_le hp) _)
  have hpow_le (d : ℤ) (hd : |d| ≤ 1) :
      ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) ≤
        c1 * ENNReal.ofReal ((2 : ℝ) ^ ((((k + 1 : ℕ) : ℝ) + (d : ℝ)) * α)) := by
    dsimp [c1]
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have hd_abs : -(1 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 1 := by exact_mod_cast abs_le.mp hd
    nlinarith [neg_abs_le α, le_abs_self α]
  calc ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
        eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] f) p (μ.restrict (herzShell E kZ))
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
          (eLpNorm f p (μ.restrict S0) + eLpNorm f p (μ.restrict (herzShell E kZ)) +
            eLpNorm f p (μ.restrict (herzShell E (kZ + 1)))) :=
        mul_le_mul_right (hconv.trans hU_le) _
    _ = ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) * eLpNorm f p (μ.restrict S0) +
          ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
            eLpNorm f p (μ.restrict (herzShell E kZ)) +
          ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
            eLpNorm f p (μ.restrict (herzShell E (kZ + 1))) := by ring
    _ ≤ _ := by
        have h1 : ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) ≤
            c1 * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) := by
          simpa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hpow_le (-1) (by decide)
        have h2 : ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) ≤
            c1 * ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) :=
          le_mul_of_one_le_left zero_le
            (ENNReal.one_le_ofReal.mpr (Real.one_le_rpow one_le_two (abs_nonneg α)))
        have h3 : ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) ≤
            c1 * ENNReal.ofReal ((2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * α)) := by
          have h3' := hpow_le 1 (by decide)
          have heq_r : (((k + 1 : ℕ) : ℝ) + ((1 : ℤ) : ℝ)) = ((k + 2 : ℕ) : ℝ) := by
            push_cast; ring
          rwa [heq_r] at h3'
        refine add_le_add (add_le_add ?_ ?_) ?_
        · rw [← mul_assoc]; exact mul_le_mul_left h1 _
        · rw [← mul_assoc]; exact mul_le_mul_left h2 _
        · rw [← mul_assoc]; exact mul_le_mul_left h3 _

/-- Uniform inhomogeneous Herz operator bound for `herzMollifier J ε` when `0 < ε < 1 / 4`,
`α : ℝ`, `1 ≤ p ≤ ∞`, and `1 ≤ q ≤ ∞`. Unconditional in `α` and dimension. -/
theorem eInhomHerzNorm_mollifier_le [NormedSpace ℝ F]
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {J : E → ℝ} (hJ_cont : Continuous J) (hJ_cpt : HasCompactSupport J)
    (hJ_supp : tsupport J ⊆ Metric.closedBall 0 1) (hJ_nonneg : ∀ x, 0 ≤ J x)
    (hJ_int : ∫ x, J x ∂μ = 1) :
    ∃ C : ℝ≥0, ∀ {ε : ℝ}, 0 < ε → ε < 1 / 4 → ∀ {f : E → F},
      AEStronglyMeasurable f μ →
        eInhomHerzNorm μ α p q (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] f) ≤
          C * eInhomHerzNorm μ α p q f := by
  let c1 : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ |α|)
  let C_inhom : ℝ≥0∞ := 1 + c1 * ENNReal.ofReal ((2 : ℝ) ^ |α|) + 3 * c1
  have hC_lt : C_inhom < (∞ : ℝ≥0∞) := by
    dsimp [C_inhom, c1]
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ?_⟩, ?_⟩
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    · exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  refine ⟨C_inhom.toNNReal, fun {ε} hε hε4 {f} hf ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC_lt.ne]
  let ϕ : E → ℝ := herzMollifier J ε
  have hϕ_meas : AEStronglyMeasurable ϕ μ := (hJ_cont.herzMollifier ε).aestronglyMeasurable
  have hϕ_one : eLpNorm ϕ 1 μ = 1 := eLpNorm_herzMollifier_one hJ_cont hJ_cpt hJ_nonneg hJ_int hε
  have hϕ_supp : tsupport ϕ ⊆ Metric.closedBall 0 ε := tsupport_herzMollifier_subset hJ_supp hε
  have hball0 : eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] f) p (μ.restrict (herzBall E 0)) ≤
      eLpNorm f p (μ.restrict (herzBall E 0)) +
        eLpNorm f p (μ.restrict (herzShell E 1)) := by
    have hU : ∀ x ∈ herzBall E 0, ∀ t ∈ tsupport ϕ, x - t ∈ herzBall E 0 ∪ herzShell E 1 := by
      intro x hx t ht
      have ht' := hϕ_supp ht
      rw [mem_herzBall_iff, zpow_zero, dist_zero_right] at hx
      rw [Metric.mem_closedBall, dist_zero_right] at ht'
      have hlt2 : ‖x - t‖ < 2 := by linarith [norm_sub_le x t, hx, ht', hε4]
      by_cases hlt1 : ‖x - t‖ < 1
      · left; rw [mem_herzBall_iff, zpow_zero, dist_zero_right]; exact hlt1
      · right; rw [mem_herzShell_iff, dist_zero_right]; norm_num; exact ⟨not_lt.mp hlt1, hlt2⟩
    have hU_meas : MeasurableSet (herzBall E 0 ∪ herzShell E 1) :=
      (measurableSet_herzBall 0).union (measurableSet_herzShell 1)
    have hconv := eLpNorm_convolution_restrict_le hp hϕ_meas hf (measurableSet_herzBall 0)
      hU_meas hU
    rw [hϕ_one, one_mul] at hconv
    have hdisj : Disjoint (herzBall E 0) (herzShell E 1) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [mem_herzBall_iff, zpow_zero, dist_zero_right] at hx1
      rw [mem_herzShell_iff, dist_zero_right] at hx2
      norm_num at hx2
      linarith [hx1, hx2.1]
    have hind : (herzBall E 0 ∪ herzShell E 1).indicator f =
        (herzBall E 0).indicator f + (herzShell E 1).indicator f := by
      ext x; by_cases hx1 : x ∈ herzBall E 0
      · simp [hx1, Set.disjoint_left.mp hdisj hx1]
      · by_cases hx2 : x ∈ herzShell E 1 <;> simp [hx1, hx2]
    refine hconv.trans ?_
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hU_meas.nullMeasurableSet,
      ← eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_herzBall 0).nullMeasurableSet,
      ← eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_herzShell 1).nullMeasurableSet, hind]
    exact eLpNorm_add_le hp
  let u : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
    eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + 1)))
  let u0 : ℝ≥0∞ := eLpNorm f p (μ.restrict (herzBall E 0))
  have hball_bound : u0 + eLpNorm f p (μ.restrict (herzShell E 1)) ≤
      u0 + ENNReal.ofReal ((2 : ℝ) ^ (-α)) * u 0 := by
    refine add_le_add_right ?_ _
    dsimp [u]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
    simp
  have h_le_c1 : ENNReal.ofReal ((2 : ℝ) ^ (-α)) ≤ c1 :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_abs α))
  have hfam_u : eFamLpNorm q u ≤ eInhomHerzNorm μ α p q f := by
    rw [eInhomHerzNorm_eq_add_eFamLpNorm]
    exact le_add_self
  have h0_le : u0 ≤ eInhomHerzNorm μ α p q f := by
    rw [eInhomHerzNorm_eq_add_eFamLpNorm]
    exact le_self_add
  have hu0_le : u 0 ≤ eFamLpNorm q u := le_eFamLpNorm (zero_lt_one.trans_le hq) u 0
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hshift : eFamLpNorm q (fun k : ℕ ↦ u (k + 1)) ≤ eFamLpNorm q u :=
    eFamLpNorm_comp_injective_le (fun _ _ h ↦ Nat.succ.inj h) q u
  have hprev : eFamLpNorm q (fun k : ℕ ↦
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
          eLpNorm f p (μ.restrict (if k = 0 then herzBall E 0 else herzShell E (k : ℤ)))) ≤
      u0 + eFamLpNorm q u := by
    let a0 : ℕ → ℝ≥0∞ := fun k ↦ if k = 0 then u0 else 0
    let a1 : ℕ → ℝ≥0∞ := fun k ↦ if k = 0 then 0 else u (k - 1)
    have hpt (k : ℕ) :
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            eLpNorm f p (μ.restrict (if k = 0 then herzBall E 0 else herzShell E (k : ℤ))) =
          a0 k + a1 k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [a0, a1, u0]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        simp [a0, a1, u]
    simp_rw [hpt]
    refine (eFamLpNorm_add_le hq a0 a1).trans (add_le_add ?_ ?_)
    · rcases eq_or_ne q (∞ : ℝ≥0∞) with rfl | hq_top
      · rw [eFamLpNorm_exponent_top]
        exact iSup_le fun k ↦ by dsimp [a0]; split_ifs <;> simp
      · rw [eFamLpNorm_eq_tsum hq0 hq_top]
        have hpow : (fun k : ℕ ↦ a0 k ^ q.toReal) =
            fun k : ℕ ↦ if k = 0 then u0 ^ q.toReal else 0 := by
          ext k; dsimp [a0]; split_ifs
          · rfl
          · exact ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hq0 hq_top)
        have hts : (∑' k : ℕ, if k = (0 : ℕ) then u0 ^ q.toReal else (0 : ℝ≥0∞)) = u0 ^ q.toReal :=
          tsum_ite_eq (0 : ℕ) (fun _ ↦ _)
        rw [hpow, hts, ← ENNReal.rpow_mul,
          mul_one_div_cancel (ENNReal.toReal_pos hq0 hq_top).ne', ENNReal.rpow_one]
    · refine eFamLpNorm_support_subset_le Nat.succ_injective ?_ (fun m ↦ by simp [a1])
      intro k hk; rcases k with _ | m
      · simp [a1]
      · exact (hk ⟨m, rfl⟩).elim
  rw [eInhomHerzNorm_eq_add_eFamLpNorm]
  have h1_ball : eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] f) p (μ.restrict (herzBall E 0)) ≤
      (1 + c1 * ENNReal.ofReal ((2 : ℝ) ^ |α|)) * eInhomHerzNorm μ α p q f := by
    calc eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] f) p (μ.restrict (herzBall E 0))
      _ ≤ u0 + eLpNorm f p (μ.restrict (herzShell E 1)) := hball0
      _ ≤ u0 + ENNReal.ofReal ((2 : ℝ) ^ (-α)) * u 0 := hball_bound
      _ ≤ eInhomHerzNorm μ α p q f +
            c1 * ENNReal.ofReal ((2 : ℝ) ^ |α|) * eInhomHerzNorm μ α p q f := by
          refine add_le_add h0_le ?_
          have h1 : ENNReal.ofReal ((2 : ℝ) ^ (-α)) ≤ c1 * ENNReal.ofReal ((2 : ℝ) ^ |α|) := by
            refine h_le_c1.trans (le_mul_of_one_le_right zero_le ?_)
            exact ENNReal.one_le_ofReal.mpr (Real.one_le_rpow one_le_two (abs_nonneg α))
          exact mul_le_mul h1 (hu0_le.trans hfam_u) zero_le zero_le
      _ = (1 + c1 * ENNReal.ofReal ((2 : ℝ) ^ |α|)) * eInhomHerzNorm μ α p q f := by ring
  have h2_tail : eFamLpNorm q (fun k : ℕ ↦
        ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
          eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] f) p (μ.restrict (herzShell E ((k : ℤ) + 1)))) ≤
      3 * c1 * eInhomHerzNorm μ α p q f := by
    have hshell (k : ℕ) :
        ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
            eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] f) p (μ.restrict (herzShell E ((k : ℤ) + 1))) ≤
          c1 * (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
            eLpNorm f p (μ.restrict (if k = 0 then herzBall E 0 else herzShell E (k : ℤ)))) +
          c1 * u k + c1 * u (k + 1) :=
      eInhomHerzNorm_mollifier_shell_le hp hϕ_meas hϕ_one hε hϕ_supp hf k
        (le_trans (by linarith) (one_le_zpow₀ one_le_two (Int.natCast_nonneg k)))
    refine (eFamLpNorm_mono hshell).trans ?_
    let s0 : ℕ → ℝ≥0∞ := fun k ↦ c1 * (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
      eLpNorm f p (μ.restrict (if k = 0 then herzBall E 0 else herzShell E (k : ℤ))))
    let s1 : ℕ → ℝ≥0∞ := fun k ↦ c1 * u k
    let s2 : ℕ → ℝ≥0∞ := fun k ↦ c1 * u (k + 1)
    have htri : eFamLpNorm q (fun k ↦ s0 k + s1 k + s2 k) ≤
        eFamLpNorm q s0 + eFamLpNorm q s1 + eFamLpNorm q s2 :=
      (eFamLpNorm_add_le hq (fun k ↦ s0 k + s1 k) s2).trans
        (add_le_add_left (eFamLpNorm_add_le hq s0 s1) _)
    have hs0 : eFamLpNorm q s0 ≤ c1 * (u0 + eFamLpNorm q u) := by
      dsimp [s0]; rw [eFamLpNorm_const_mul, ite_eq_right hq0]; exact mul_le_mul_right hprev _
    have hs1 : eFamLpNorm q s1 ≤ c1 * eFamLpNorm q u := by
      dsimp [s1]; rw [eFamLpNorm_const_mul, ite_eq_right hq0]
    have hs2 : eFamLpNorm q s2 ≤ c1 * eFamLpNorm q u := by
      dsimp [s2]; rw [eFamLpNorm_const_mul, ite_eq_right hq0]; exact mul_le_mul_right hshift _
    have htot : u0 + eFamLpNorm q u ≤ eInhomHerzNorm μ α p q f := by
      rw [eInhomHerzNorm_eq_add_eFamLpNorm]
    calc eFamLpNorm q (fun k ↦ s0 k + s1 k + s2 k)
      _ ≤ eFamLpNorm q s0 + eFamLpNorm q s1 + eFamLpNorm q s2 := htri
      _ ≤ c1 * (u0 + eFamLpNorm q u) + c1 * eFamLpNorm q u + c1 * eFamLpNorm q u :=
          add_le_add (add_le_add hs0 hs1) hs2
      _ ≤ c1 * eInhomHerzNorm μ α p q f + c1 * eInhomHerzNorm μ α p q f +
            c1 * eInhomHerzNorm μ α p q f :=
          add_le_add (add_le_add (mul_le_mul_right htot _) (mul_le_mul_right hfam_u _))
            (mul_le_mul_right hfam_u _)
      _ = 3 * c1 * eInhomHerzNorm μ α p q f := by ring
  calc eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] f) p (μ.restrict (herzBall E 0)) + _
    _ ≤ (1 + c1 * ENNReal.ofReal ((2 : ℝ) ^ |α|)) * eInhomHerzNorm μ α p q f +
          3 * c1 * eInhomHerzNorm μ α p q f := add_le_add h1_ball h2_tail
    _ = C_inhom * eInhomHerzNorm μ α p q f := by dsimp [C_inhom]; ring

/-- For every `0 < ε`, convolution with `herzMollifier J ε` is bounded on `K_p^{α, q}(μ)`
(`α : ℝ`, `1 ≤ p ≤ ∞`, `1 ≤ q ≤ ∞`), with an `ε`-dependent constant. -/
theorem eInhomHerzNorm_mollifier_le_of_pos [NormedSpace ℝ F]
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {J : E → ℝ} (hJ_cont : Continuous J) (hJ_cpt : HasCompactSupport J)
    (hJ_supp : tsupport J ⊆ Metric.closedBall 0 1) (hJ_nonneg : ∀ x, 0 ≤ J x)
    (hJ_int : ∫ x, J x ∂μ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ {f : E → F}, AEStronglyMeasurable f μ →
      eInhomHerzNorm μ α p q (herzMollifier J ε ⋆[lsmul ℝ ℝ, μ] f) ≤
        C * eInhomHerzNorm μ α p q f := by
  have hlim : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  obtain ⟨m, hm⟩ := (hlim.eventually_ge_atTop (2 * ε)).exists
  let N : ℕ := max m 1
  have hN_ge1 : 1 ≤ N := le_max_right m 1
  have hN_eps : 2 * ε ≤ (2 : ℝ) ^ N := hm.trans (pow_le_pow_right₀ one_le_two (le_max_left m 1))
  let c1 : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ |α|)
  let C_ball : ℝ≥0∞ :=
    1 + ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal ((2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * α)))
  let C_near : ℝ≥0∞ :=
    ∑ k ∈ Finset.range N, ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) * C_ball
  let C_tot : ℝ≥0∞ := C_ball + C_near + 3 * c1
  have hC_ball_lt : C_ball < (∞ : ℝ≥0∞) := by
    dsimp [C_ball]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.one_lt_top, ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩
  have hC_near_lt : C_near < (∞ : ℝ≥0∞) := by
    dsimp [C_near]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC_ball_lt
  have hC_tot_lt : C_tot < (∞ : ℝ≥0∞) :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hC_ball_lt, hC_near_lt⟩,
      ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top⟩
  refine ⟨C_tot.toNNReal, fun {f} hf ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC_tot_lt.ne]
  let ϕ : E → ℝ := herzMollifier J ε
  have hϕ_meas : AEStronglyMeasurable ϕ μ := (hJ_cont.herzMollifier ε).aestronglyMeasurable
  have hϕ_one : eLpNorm ϕ 1 μ = 1 := eLpNorm_herzMollifier_one hJ_cont hJ_cpt hJ_nonneg hJ_int hε
  have hϕ_supp : tsupport ϕ ⊆ Metric.closedBall 0 ε := tsupport_herzMollifier_subset hJ_supp hε
  let u : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
    eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + 1)))
  have hfam_u : eFamLpNorm q u ≤ eInhomHerzNorm μ α p q f := by
    rw [eInhomHerzNorm_eq_add_eFamLpNorm]
    exact le_add_self
  have h0_le : eLpNorm f p (μ.restrict (herzBall E 0)) ≤ eInhomHerzNorm μ α p q f := by
    rw [eInhomHerzNorm_eq_add_eFamLpNorm]
    exact le_self_add
  have hf_ballN1 :
      eLpNorm f p (μ.restrict (herzBall E ((N : ℤ) + 1))) ≤ C_ball * eInhomHerzNorm μ α p q f := by
    let gsum : E → F := (herzBall E 0).indicator f +
      ∑ k ∈ Finset.range (N + 1), (herzShell E ((k : ℤ) + 1)).indicator f
    have hpt : ∀ y : E, ‖((herzBall E ((N : ℤ) + 1)).indicator f) y‖ₑ ≤ ‖gsum y‖ₑ := by
      intro y
      by_cases hy : y ∈ herzBall E ((N : ℤ) + 1)
      · have hy_u : ∃ m : ℕ, y ∈ inhomHerzShell E m :=
          mem_iUnion.mp (iUnion_inhomHerzShell_eq_univ (E := E) ▸ mem_univ y)
        rcases hy_u with ⟨m, hm⟩
        rcases m with _ | k
        · have hdisj (k : ℕ) : y ∉ herzShell E ((k : ℤ) + 1) :=
            Set.disjoint_left.mp (pairwiseDisjoint_inhomHerzShell (E := E) trivial trivial
              (Nat.zero_ne_add_one k)) hm
          have hsum0 : (∑ k ∈ Finset.range (N + 1),
              (herzShell E ((k : ℤ) + 1)).indicator f) y = 0 := by
            rw [Finset.sum_apply]
            exact Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hdisj k) f
          have hgs : gsum y = f y := by
            dsimp [gsum]
            rw [inhomHerzShell_zero] at hm
            rw [Set.indicator_of_mem hm f, hsum0, add_zero]
          rw [Set.indicator_of_mem hy f, hgs]
        · have hk_lt : k < N + 1 := by
            rw [inhomHerzShell_succ, mem_herzShell_iff, dist_zero_right] at hm
            rw [mem_herzBall_iff, dist_zero_right] at hy
            have hpow : (2 : ℝ) ^ (k : ℤ) < (2 : ℝ) ^ ((N : ℤ) + 1) := by
              have h1 : (2 : ℝ) ^ (((k : ℤ) + 1) - 1) = (2 : ℝ) ^ (k : ℤ) := by
                simp only [add_sub_cancel_right]
              linarith [hm.1, hy]
            exact_mod_cast (zpow_lt_zpow_iff_right₀ one_lt_two).mp hpow
          have h0 : y ∉ herzBall E 0 :=
            Set.disjoint_left.mp (pairwiseDisjoint_inhomHerzShell (E := E) trivial trivial
              (Nat.add_one_ne_zero k)) hm
          have hsumk : (∑ j ∈ Finset.range (N + 1),
              (herzShell E ((j : ℤ) + 1)).indicator f) y = f y := by
            rw [Finset.sum_apply, Finset.sum_eq_single k]
            · exact Set.indicator_of_mem hm f
            · intro j _ hj
              have hdisj : y ∉ herzShell E ((j : ℤ) + 1) :=
                Set.disjoint_left.mp (pairwiseDisjoint_inhomHerzShell (E := E) trivial trivial
                  (by omega : k + 1 ≠ j + 1)) hm
              exact Set.indicator_of_notMem hdisj f
            · intro hk_mem; exact absurd (Finset.mem_range.mpr hk_lt) hk_mem
          have hgs : gsum y = f y := by
            dsimp [gsum]
            rw [Set.indicator_of_notMem h0 f, zero_add, hsumk]
          rw [Set.indicator_of_mem hy f, hgs]
      · simp [Set.indicator_of_notMem hy f]
    have heLp_sum (s : Finset ℕ) (g : ℕ → E → F) :
        eLpNorm (∑ k ∈ s, g k) p μ ≤ ∑ k ∈ s, eLpNorm (g k) p μ := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk]
        exact (eLpNorm_add_le hp).trans (add_le_add le_rfl ih)
    have hterm (k : ℕ) : eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + 1))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * α))) * eInhomHerzNorm μ α p q f := by
      have hmul : ENNReal.ofReal ((2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * α))) * u k =
          eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + 1))) := by
        dsimp [u]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
          neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      rw [← hmul]
      exact mul_le_mul_right ((le_eFamLpNorm (zero_lt_one.trans_le hq) u k).trans hfam_u) _
    calc eLpNorm f p (μ.restrict (herzBall E ((N : ℤ) + 1)))
      _ = eLpNorm ((herzBall E ((N : ℤ) + 1)).indicator f) p μ :=
          (eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_herzBall _).nullMeasurableSet).symm
      _ ≤ eLpNorm gsum p μ :=
          eLpNorm_mono_eNorm_ae (hf.indicator (measurableSet_herzBall _)) (.of_forall hpt)
      _ ≤ eLpNorm ((herzBall E 0).indicator f) p μ +
            eLpNorm (∑ k ∈ Finset.range (N + 1), (herzShell E ((k : ℤ) + 1)).indicator f) p μ :=
          eLpNorm_add_le hp
      _ ≤ eLpNorm f p (μ.restrict (herzBall E 0)) +
            ∑ k ∈ Finset.range (N + 1), eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + 1))) := by
          refine add_le_add ?_ ?_
          · rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_herzBall 0).nullMeasurableSet]
          · refine (heLp_sum _ _).trans_eq ?_
            refine Finset.sum_congr rfl fun k _ ↦
              eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_herzShell _).nullMeasurableSet
      _ ≤ 1 * eInhomHerzNorm μ α p q f +
            ∑ k ∈ Finset.range (N + 1),
              ENNReal.ofReal ((2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * α))) * eInhomHerzNorm μ α p q f :=
          add_le_add (by simpa using h0_le) (Finset.sum_le_sum fun k _ ↦ hterm k)
      _ = C_ball * eInhomHerzNorm μ α p q f := by
          dsimp [C_ball]; rw [add_mul, Finset.sum_mul]
  have hconv_ballN {s : Set E} (hs_meas : MeasurableSet s) (hs_sub : s ⊆ herzBall E (N : ℤ)) :
      eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] f) p (μ.restrict s) ≤ C_ball * eInhomHerzNorm μ α p q f := by
    have hU : ∀ x ∈ s, ∀ t ∈ tsupport ϕ, x - t ∈ herzBall E ((N : ℤ) + 1) := by
      intro x hx t ht
      have hxN := mem_herzBall_iff.mp (hs_sub hx)
      have ht' := Metric.mem_closedBall.mp (hϕ_supp ht)
      rw [dist_zero_right] at hxN ht'
      have hpow : (2 : ℝ) ^ ((N : ℤ) + 1) = (2 : ℝ) ^ (N : ℤ) + (2 : ℝ) ^ (N : ℤ) := by
        rw [zpow_add₀ two_ne_zero, zpow_one]; ring
      have h2N : (2 : ℝ) ^ N = (2 : ℝ) ^ (N : ℤ) := (zpow_natCast 2 N).symm
      rw [mem_herzBall_iff, dist_zero_right]
      linarith [norm_sub_le x t]
    have hconv := eLpNorm_convolution_restrict_le hp hϕ_meas hf hs_meas
      (measurableSet_herzBall _) hU
    rw [hϕ_one, one_mul] at hconv
    exact hconv.trans hf_ballN1
  have h1_ball : eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] f) p (μ.restrict (herzBall E 0)) ≤
      C_ball * eInhomHerzNorm μ α p q f :=
    hconv_ballN (measurableSet_herzBall 0) (herzBall_mono (Int.natCast_nonneg N))
  let w : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
    eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] f) p (μ.restrict (herzShell E ((k : ℤ) + 1)))
  let wNear : ℕ → ℝ≥0∞ := fun k ↦ if k < N then w k else 0
  let wFar : ℕ → ℝ≥0∞ := fun k ↦ if N ≤ k then w k else 0
  have hw_split (k : ℕ) : w k ≤ wNear k + wFar k := by
    by_cases hk : k < N
    · have hnot : ¬ N ≤ k := not_le.mpr hk
      simp [wNear, wFar, hk, hnot]
    · have hk' : N ≤ k := not_lt.mp hk
      simp [wNear, wFar, hk, hk']
  have hw_near_bound : eFamLpNorm q wNear ≤ C_near * eInhomHerzNorm μ α p q f := by
    let gnear : ℕ → ℕ → ℝ≥0∞ := fun m k ↦
      if k = m then ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
        (C_ball * eInhomHerzNorm μ α p q f) else 0
    have hpt_near (k : ℕ) : wNear k ≤ (∑ m ∈ Finset.range N, gnear m) k := by
      rw [Finset.sum_apply]
      by_cases hk : k < N
      · refine le_trans ?_ (Finset.single_le_sum (f := fun m ↦ gnear m k) (fun _ _ ↦ zero_le)
          (Finset.mem_range.mpr hk))
        dsimp [wNear, w, gnear]
        simp only [hk, ↓reduceIte]
        exact mul_le_mul_right (hconv_ballN (measurableSet_herzShell _)
          ((herzShell_subset_herzBall _).trans (herzBall_mono (by omega)))) _
      · simp [wNear, hk]
    have heFam_sum (s : Finset ℕ) (g : ℕ → ℕ → ℝ≥0∞) :
        eFamLpNorm q (∑ m ∈ s, g m) ≤ ∑ m ∈ s, eFamLpNorm q (g m) := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        change eFamLpNorm q (fun _ : ℕ ↦ (0 : ℝ≥0∞)) ≤ 0
        simp [eFamLpNorm_eq_eLpNorm_count]
      | @insert m s hm ih =>
        rw [Finset.sum_insert hm, Finset.sum_insert hm]
        exact (eFamLpNorm_add_le hq _ _).trans (add_le_add le_rfl ih)
    have heFam_single (m : ℕ) (a : ℝ≥0∞) :
        eFamLpNorm q (fun k : ℕ ↦ if k = m then a else 0) ≤ a := by
      have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
      rcases eq_or_ne q (∞ : ℝ≥0∞) with rfl | hq_top
      · rw [eFamLpNorm_exponent_top]
        exact iSup_le fun k ↦ by split_ifs <;> simp
      · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
        rw [eFamLpNorm_eq_tsum hq0 hq_top]
        have hpow : (fun k : ℕ ↦ (if k = m then a else 0) ^ q.toReal) =
            fun k : ℕ ↦ if k = m then a ^ q.toReal else 0 := by
          ext k; split_ifs
          · rfl
          · exact ENNReal.zero_rpow_of_pos hqr
        rw [hpow, tsum_ite_eq m (fun _ ↦ a ^ q.toReal), ← ENNReal.rpow_mul,
          mul_one_div_cancel hqr.ne', ENNReal.rpow_one]
    calc eFamLpNorm q wNear
      _ ≤ eFamLpNorm q (∑ m ∈ Finset.range N, gnear m) := eFamLpNorm_mono hpt_near
      _ ≤ ∑ m ∈ Finset.range N, eFamLpNorm q (gnear m) := heFam_sum _ _
      _ ≤ ∑ m ∈ Finset.range N, ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)) *
            (C_ball * eInhomHerzNorm μ α p q f) :=
          Finset.sum_le_sum fun m _ ↦ heFam_single m _
      _ = C_near * eInhomHerzNorm μ α p q f := by
          dsimp [C_near]; simp_rw [← mul_assoc, Finset.sum_mul]
  have hw_far_bound : eFamLpNorm q wFar ≤ 3 * c1 * eInhomHerzNorm μ α p q f := by
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    let s0 : ℕ → ℝ≥0∞ := fun k ↦ c1 * (if k = 0 then 0 else u (k - 1))
    let s1 : ℕ → ℝ≥0∞ := fun k ↦ c1 * u k
    let s2 : ℕ → ℝ≥0∞ := fun k ↦ c1 * u (k + 1)
    have hle : eFamLpNorm q wFar ≤ eFamLpNorm q (fun k ↦ s0 k + s1 k + s2 k) := by
      refine eFamLpNorm_mono fun k ↦ ?_
      dsimp [wFar]; split_ifs with hk
      · have hk0 : k ≠ 0 := by omega
        have hge : 2 * ε ≤ (2 : ℝ) ^ (k : ℤ) := by
          rw [← zpow_natCast] at hN_eps
          exact hN_eps.trans (zpow_le_zpow_right₀ one_le_two (by exact_mod_cast hk))
        have hsh := eInhomHerzNorm_mollifier_shell_le (α := α) hp hϕ_meas hϕ_one hε hϕ_supp hf
          k hge
        have hif : (if k = 0 then herzBall E 0 else herzShell E (k : ℤ)) =
            herzShell E (((k - 1 : ℕ) : ℤ) + 1) := by
          simp [hk0]; congr 1; omega
        have hk_cast : (k : ℝ) = (((k - 1 + 1 : ℕ) : ℝ)) := by
          rw [Nat.sub_add_cancel (hN_ge1.trans hk)]
        change w k ≤ s0 k + s1 k + s2 k
        dsimp [w, s0, s1, s2, u]
        simp only [hk0, ↓reduceIte]
        rw [hif, hk_cast] at hsh
        exact hsh
      · exact zero_le
    have hprev : eFamLpNorm q (fun k : ℕ ↦ if k = 0 then 0 else u (k - 1)) ≤ eFamLpNorm q u := by
      refine eFamLpNorm_support_subset_le Nat.succ_injective ?_ (fun m ↦ by simp)
      intro k hk; rcases k with _ | m
      · rfl
      · exact (hk ⟨m, rfl⟩).elim
    have hs0 : eFamLpNorm q s0 ≤ c1 * eFamLpNorm q u := by
      dsimp [s0]; rw [eFamLpNorm_const_mul, ite_eq_right hq0]; exact mul_le_mul_right hprev _
    have hs1 : eFamLpNorm q s1 = c1 * eFamLpNorm q u := by
      dsimp [s1]; rw [eFamLpNorm_const_mul, ite_eq_right hq0]
    have hs2 : eFamLpNorm q s2 ≤ c1 * eFamLpNorm q u := by
      dsimp [s2]; rw [eFamLpNorm_const_mul, ite_eq_right hq0]
      exact mul_le_mul_right (eFamLpNorm_comp_injective_le (fun _ _ h ↦ Nat.succ.inj h) q u) _
    calc eFamLpNorm q wFar
      _ ≤ eFamLpNorm q (fun k ↦ s0 k + s1 k + s2 k) := hle
      _ ≤ eFamLpNorm q (fun k ↦ s0 k + s1 k) + eFamLpNorm q s2 := eFamLpNorm_add_le hq _ _
      _ ≤ eFamLpNorm q s0 + eFamLpNorm q s1 + eFamLpNorm q s2 :=
          add_le_add_left (eFamLpNorm_add_le hq s0 s1) _
      _ ≤ c1 * eFamLpNorm q u + c1 * eFamLpNorm q u + c1 * eFamLpNorm q u :=
          add_le_add (add_le_add hs0 hs1.le) hs2
      _ ≤ c1 * eInhomHerzNorm μ α p q f + c1 * eInhomHerzNorm μ α p q f +
            c1 * eInhomHerzNorm μ α p q f :=
          add_le_add (add_le_add (mul_le_mul_right hfam_u _) (mul_le_mul_right hfam_u _))
            (mul_le_mul_right hfam_u _)
      _ = 3 * c1 * eInhomHerzNorm μ α p q f := by ring
  have h2_tail : eFamLpNorm q w ≤ (C_near + 3 * c1) * eInhomHerzNorm μ α p q f := by
    calc eFamLpNorm q w
      _ ≤ eFamLpNorm q (fun k ↦ wNear k + wFar k) := eFamLpNorm_mono hw_split
      _ ≤ eFamLpNorm q wNear + eFamLpNorm q wFar := eFamLpNorm_add_le hq _ _
      _ ≤ C_near * eInhomHerzNorm μ α p q f + 3 * c1 * eInhomHerzNorm μ α p q f :=
          add_le_add hw_near_bound hw_far_bound
      _ = (C_near + 3 * c1) * eInhomHerzNorm μ α p q f := by ring
  rw [eInhomHerzNorm_eq_add_eFamLpNorm]
  calc eLpNorm (ϕ ⋆[lsmul ℝ ℝ, μ] f) p (μ.restrict (herzBall E 0)) + eFamLpNorm q w
    _ ≤ C_ball * eInhomHerzNorm μ α p q f + (C_near + 3 * c1) * eInhomHerzNorm μ α p q f :=
        add_le_add h1_ball h2_tail
    _ = C_tot * eInhomHerzNorm μ α p q f := by dsimp [C_tot]; ring

end MollifierKernel

end MeasureTheory
