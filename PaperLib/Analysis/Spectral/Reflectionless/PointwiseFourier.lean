module

public import PaperLib.Analysis.Spectral.Reflectionless.AveragedFourier
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Sharp Pointwise Fourier Decay and Lower Bounds from Pole Expansions

Sharp `L¹` Poisson smoothing error bounds, inverse-square-root pointwise Fourier decay
`‖measureFourier μ t‖ = O(|t|^{-1/2})`, and matching sharpness lower bounds
`limsup_{|t| → ∞} √|t| ‖measureFourier μ t‖ ≥ √(π⁻¹ ∑ (β_{k,-}² + β_{k,+}²)) > 0`
for compactly supported Borel probability measures on `ℝ` admitting an endpoint-residue pole
expansion.

## Main declarations

- `Reflectionless.l1_poissonSmooth_error_le_of_poleExpansion`: sharp `L¹` Poisson smoothing error
  bound `‖w - u_y‖_{L¹} ≤ (16 / π) √y ∑ (β_{k,-} + β_{k,+})`.
- `Reflectionless.norm_measureFourier_le_of_poleExpansion`: pointwise inverse-square-root Fourier
  decay bound `‖measureFourier μ t‖ ≤ (16 / (π (1 - e⁻¹))) (∑ (β_{k,-} + β_{k,+})) |t|^{-1/2}`.
- `Reflectionless.limsup_sqrt_mul_norm_measureFourier_ge_of_avg`: general sharpness lower bound
  deducing `limsup_{|t| → ∞} √|t| ‖measureFourier μ t‖ ≥ √L` from logarithmic time-averaged decay.
- `Reflectionless.limsup_sqrt_mul_norm_measureFourier_ge_of_poleExpansion`: positive sharpness
  lower bound for any probability measure admitting a summable endpoint-residue pole expansion.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace Reflectionless

section PointwiseSmoothingAndDecay

private lemma integrable_and_integral_div_sqrt_abs_mul_sqrt_sq_add_sq {y : ℝ} (hy : 0 < y) (e : ℝ) :
    Integrable (fun x : ℝ ↦ y / (Real.sqrt |x - e| * Real.sqrt ((x - e) ^ 2 + y ^ 2))) volume ∧
      ∫ x : ℝ, y / (Real.sqrt |x - e| * Real.sqrt ((x - e) ^ 2 + y ^ 2)) ≤ 8 * Real.sqrt y := by
  let f : ℝ → ℝ := fun s ↦ y / (Real.sqrt |s| * Real.sqrt (s ^ 2 + y ^ 2))
  have hf_meas : Measurable f := by
    have h1 : Measurable fun s : ℝ ↦ Real.sqrt |s| :=
      Real.continuous_sqrt.measurable.comp continuous_abs.measurable
    have h2 : Measurable fun s : ℝ ↦ Real.sqrt (s ^ 2 + y ^ 2) :=
      Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).add measurable_const)
    exact measurable_const.div (h1.mul h2)
  have hf_even : ∀ s : ℝ, f (-s) = f s := fun s ↦ by simp [f]
  have hf_nn : ∀ s : ℝ, 0 ≤ f s := fun s ↦ by dsimp only [f]; positivity
  have hint_rpow_lo : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) volume 0 y :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hdom_lo : IntegrableOn (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) (Ioc 0 y) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mp hint_rpow_lo
  have hval_lo : ∫ s in Ioc 0 y, s ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt y := by
    rw [← intervalIntegral.integral_of_le hy.le, integral_rpow (Or.inl (by norm_num)),
      Real.zero_rpow (by norm_num), sub_zero, Real.sqrt_eq_rpow]
    norm_num; ring
  have hpt_lo : ∀ s ∈ Ioc 0 y, f s ≤ s ^ (-(1 / 2 : ℝ)) := fun s ⟨hs0, _⟩ ↦ by
    dsimp only [f]
    rw [abs_of_pos hs0, Real.sqrt_eq_rpow, Real.rpow_neg hs0.le, ← one_div]
    have hsq : y ≤ Real.sqrt (s ^ 2 + y ^ 2) := by
      calc y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy.le).symm
        _ ≤ Real.sqrt (s ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    rw [div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hs0 _) (Real.sqrt_pos.mpr (by positivity)))
      (Real.rpow_pos_of_pos hs0 _)]
    nlinarith [Real.rpow_pos_of_pos hs0 (1 / 2 : ℝ)]
  have hf_int_lo : IntegrableOn f (Ioc 0 y) volume :=
    hdom_lo.mono' hf_meas.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn s)]; exact hpt_lo s hs)
  have hf_le_lo : ∫ s in Ioc 0 y, f s ≤ 2 * Real.sqrt y :=
    (setIntegral_mono_on hf_int_lo hdom_lo measurableSet_Ioc hpt_lo).trans_eq hval_lo
  have hdom_hi : IntegrableOn (fun s : ℝ ↦ y * s ^ (-(3 / 2 : ℝ))) (Ioi y) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hy).const_mul y
  have hval_hi : ∫ s in Ioi y, y * s ^ (-(3 / 2 : ℝ)) = 2 * Real.sqrt y := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hy,
      show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hy.le, ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have hmul : y * (Real.sqrt y)⁻¹ = Real.sqrt y := by
      calc y * (Real.sqrt y)⁻¹ = Real.sqrt y * Real.sqrt y * (Real.sqrt y)⁻¹ := by
            rw [Real.mul_self_sqrt hy.le]
        _ = Real.sqrt y := by rw [mul_assoc, mul_inv_cancel₀ hsq, mul_one]
    calc y * (-(Real.sqrt y)⁻¹ / -(1 / 2 : ℝ)) = 2 * (y * (Real.sqrt y)⁻¹) := by ring
      _ = 2 * Real.sqrt y := by rw [hmul]
  have hpt_hi : ∀ s ∈ Ioi y, f s ≤ y * s ^ (-(3 / 2 : ℝ)) := fun s (hs : y < s) ↦ by
    have hs0 : 0 < s := hy.trans hs
    dsimp only [f]
    rw [abs_of_pos hs0]
    have hsq : s ≤ Real.sqrt (s ^ 2 + y ^ 2) := by
      calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs0.le).symm
        _ ≤ Real.sqrt (s ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hpow : Real.sqrt s * s = s ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hs0.ne']; norm_num
    rw [Real.rpow_neg hs0.le, ← div_eq_mul_inv,
      div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hs0) (Real.sqrt_pos.mpr (by positivity)))
        (Real.rpow_pos_of_pos hs0 _)]
    rw [← hpow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)) hy.le
  have hf_int_hi : IntegrableOn f (Ioi y) volume :=
    hdom_hi.mono' hf_meas.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn s)]; exact hpt_hi s hs)
  have hf_le_hi : ∫ s in Ioi y, f s ≤ 2 * Real.sqrt y :=
    (setIntegral_mono_on hf_int_hi hdom_hi measurableSet_Ioi hpt_hi).trans_eq hval_hi
  have hunion_pos : Ioc 0 y ∪ Ioi y = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hy.le
  have hdisj_pos : Disjoint (Ioc 0 y) (Ioi y) :=
    disjoint_left.mpr fun s hs1 hs2 ↦ not_lt_of_ge hs1.2 hs2
  have hf_int_pos : IntegrableOn f (Ioi 0) volume := by
    rw [← hunion_pos]; exact hf_int_lo.union hf_int_hi
  have hf_le_pos : ∫ s in Ioi (0 : ℝ), f s ≤ 4 * Real.sqrt y := by
    rw [← hunion_pos, setIntegral_union hdisj_pos measurableSet_Ioi hf_int_lo hf_int_hi]
    linarith
  have hpre : (fun s : ℝ ↦ -s) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext s; simp
  have hf_int_neg : IntegrableOn f (Iio 0) volume := by
    have h1 := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := f) (s := Ioi 0)).mpr hf_int_pos
    rw [hpre] at h1
    exact h1.congr_fun (fun s _ ↦ hf_even s) measurableSet_Iio
  have hf_eq_neg : ∫ s in Iio (0 : ℝ), f s = ∫ s in Ioi (0 : ℝ), f s := by
    have hchg := integral_comp_neg_Ioi (0 : ℝ) f
    rw [neg_zero, integral_Iic_eq_integral_Iio] at hchg
    rw [← hchg]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ hf_even s
  have hf_int_all : Integrable f volume := by
    rw [← integrableOn_univ]
    have hcompl : (Ioi (0 : ℝ))ᶜ = Iic (0 : ℝ) := compl_Ioi
    have h1 : IntegrableOn f (Iic 0) volume := hf_int_neg.congr_set_ae Iio_ae_eq_Iic.symm
    have h2 : (Ioi (0 : ℝ)) ∪ Iic 0 = univ := by rw [← hcompl, union_compl_self]
    rw [← h2]; exact hf_int_pos.union h1
  have hf_le_all : ∫ s : ℝ, f s ≤ 8 * Real.sqrt y := by
    rw [← integral_add_compl measurableSet_Ioi hf_int_all, compl_Ioi,
      setIntegral_congr_set Iio_ae_eq_Iic.symm, hf_eq_neg]
    linarith
  exact ⟨hf_int_all.comp_sub_right e, (integral_sub_right_eq_self f e).le.trans hf_le_all⟩

private lemma sqrt_tsum_le_tsum_sqrt {ι : Type*} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hsum : Summable a) (hsum_sqrt : Summable fun i ↦ Real.sqrt (a i)) :
    Real.sqrt (∑' i, a i) ≤ ∑' i, Real.sqrt (a i) := by
  have hfin : ∀ F : Finset ι, Real.sqrt (∑ i ∈ F, a i) ≤ ∑ i ∈ F, Real.sqrt (a i) := by
    intro F
    classical
    induction F using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have h1 : 0 ≤ a i := ha i
      have h2 : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg fun j _ ↦ ha j
      have hsq : Real.sqrt (a i + ∑ j ∈ s, a j) ≤ Real.sqrt (a i) + Real.sqrt (∑ j ∈ s, a j) := by
        refine le_of_sq_le_sq ?_ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        rw [Real.sq_sqrt (add_nonneg h1 h2), add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
        nlinarith [Real.sqrt_nonneg (a i), Real.sqrt_nonneg (∑ j ∈ s, a j)]
      linarith
  exact le_of_tendsto ((Real.continuous_sqrt.tendsto _).comp hsum.hasSum)
    (Eventually.of_forall fun F ↦
      (hfin F).trans (hsum_sqrt.sum_le_tsum F fun _ _ ↦ Real.sqrt_nonneg _))

private lemma re_inv_complex_shift_add_inv_sub {x e y : ℝ} (hne : x ≠ e) :
    (((x : ℂ) + Complex.I * (y : ℂ) - (e : ℂ))⁻¹).re + (e - x)⁻¹ =
      y ^ 2 / ((e - x) * ((x - e) ^ 2 + y ^ 2)) := by
  have hne1 : e - x ≠ 0 := sub_ne_zero.mpr hne.symm
  have hden : (x - e) ^ 2 + y ^ 2 ≠ 0 := by
    have hpos : 0 < (x - e) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    positivity
  have hre : (((x : ℂ) + Complex.I * (y : ℂ) - (e : ℂ))⁻¹).re =
      (x - e) / ((x - e) ^ 2 + y ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add, one_mul]
    ring
  rw [hre]
  field_simp [hne1, hden]
  ring

private lemma im_cauchy_eq_pi_mul_poissonSmooth (μ : Measure ℝ) [IsFiniteMeasure μ]
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    (∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹ ∂μ).im =
      Real.pi * poissonSmooth μ y x := by
  have hne : ∀ E : ℝ, (E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)) ≠ 0 := fun E h ↦ by
    have him := congrArg Complex.im h; simp at him; linarith
  have hint : Integrable (fun E : ℝ ↦ ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹) μ :=
    (integrable_const y⁻¹).mono'
      ((Complex.continuous_ofReal.sub continuous_const).inv₀ hne).aestronglyMeasurable
      (.of_forall fun E ↦ by
        rw [norm_cauchy_integrand_eq]
        exact inv_anti₀ hy (calc y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy.le).symm
          _ ≤ Real.sqrt ((x - E) ^ 2 + y ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))))
  rw [show (∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹ ∂μ).im =
        ∫ E : ℝ, (((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹).im ∂μ by
      simpa only [RCLike.im_to_complex] using (integral_im hint).symm,
    poissonSmooth_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun E ↦ ?_)
  dsimp only
  rw [Complex.inv_im, Complex.normSq_apply, poissonKernel_def]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, one_mul]
  have hden : 0 < (x - E) ^ 2 + y ^ 2 := by positivity
  have hnormsq : (E - x) * (E - x) + -y * -y = (x - E) ^ 2 + y ^ 2 := by ring
  rw [hnormsq]
  field_simp [Real.pi_ne_zero, hden.ne']

private lemma ae_summable_and_integrable_tsum_nonneg {F : ℤ → ℝ → ℝ}
    (hnn : ∀ k x, 0 ≤ F k x) (hF_int : ∀ k, Integrable (F k) volume)
    (hsum_int : Summable fun k : ℤ ↦ ∫ x : ℝ, F k x) :
    (∀ᵐ x : ℝ ∂volume, Summable fun k : ℤ ↦ F k x) ∧
      Integrable (fun x : ℝ ↦ ∑' k : ℤ, F k x) volume := by
  have hlint_eq : ∀ k : ℤ, ∫⁻ x : ℝ, ENNReal.ofReal (F k x) ∂volume =
      ENNReal.ofReal (∫ x : ℝ, F k x) := fun k ↦
    (ofReal_integral_eq_lintegral_ofReal (hF_int k) (.of_forall (hnn k))).symm
  have hlint_sum : ∫⁻ x : ℝ, ∑' k : ℤ, ENNReal.ofReal (F k x) ∂volume < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hF_int k).aemeasurable.ennreal_ofReal]
    simp_rw [hlint_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg (hnn k)) hsum_int]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ x : ℝ ∂volume, ∑' k : ℤ, ENNReal.ofReal (F k x) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun k ↦ (hF_int k).aemeasurable.ennreal_ofReal) hlint_sum.ne
  have hae_sum : ∀ᵐ x : ℝ ∂volume, Summable fun k : ℤ ↦ F k x := by
    filter_upwards [hae_fin] with x hx
    have hnnreal : Summable fun k : ℤ ↦ (F k x).toNNReal := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable]
      simpa only [ENNReal.ofReal] using hx.ne
    exact (NNReal.summable_coe.mpr hnnreal).congr fun k ↦ Real.coe_toNNReal _ (hnn k x)
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ ∑' k : ℤ, F k x) volume :=
    AEMeasurable.aestronglyMeasurable <| AEMeasurable.tsum fun k ↦ (hF_int k).aemeasurable
  refine ⟨hae_sum, hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ tsum_nonneg fun k ↦ hnn k x)]
  refine (lintegral_mono_ae ?_).trans_lt hlint_sum
  filter_upwards [hae_sum] with x hx
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hnn k x) hx]

/-- **Sharp `L¹` Poisson smoothing error**: for any absolutely continuous probability measure
`μ = w(E) dE` admitting an endpoint-residue pole expansion on `ℂ⁺` and matching boundary density
formula a.e. where `w(x) > 0`, with summable `ℓ¹` endpoint weights `∑_{k ∈ K₀} (β_{k,-} + β_{k,+})`,
the Poisson smoothing error satisfies `‖w - u_y‖_{L¹} ≤ (16 / π) √y ∑_{k ∈ K₀} (β_{k,-} + β_{k,+})`
for all `y > 0`. -/
theorem l1_poissonSmooth_error_le_of_poleExpansion {b₀ a₀ : ℝ} {K : Set ℤ}
    [DecidablePred (· ∈ gapIndexSet K)] {a b : ℤ → ℝ}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_nonneg : ∀ x, 0 ≤ w x)
    (hμw : μ = volume.withDensity fun E ↦ ENNReal.ofReal (w E))
    {βL βR : ℤ → ℝ}
    (hβL : ∀ k ∈ gapIndexSet K, 0 ≤ βL k) (hβR : ∀ k ∈ gapIndexSet K, 0 ≤ βR k)
    (hsum : Summable fun k : ℤ ↦ if k ∈ gapIndexSet K then βL k + βR k else 0)
    (hpf : ∀ z : ℂ, 0 < z.im →
      (∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ) ^ 2 =
        ∑' k : ℤ, if k ∈ gapIndexSet K then
          (βL k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)) -
            (βR k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ))
        else 0)
    (hdens : ∀ᵐ x : ℝ ∂volume, w x = 0 ∨
      Real.pi ^ 2 * w x ^ 2 =
        ∑' k : ℤ, if k ∈ gapIndexSet K then
          βL k ^ 2 / (gapEndpointL b₀ a₀ a k - x) + βR k ^ 2 / (x - gapEndpointR b₀ a₀ b k)
        else 0)
    {y : ℝ} (hy : 0 < y) :
    ∫ x : ℝ, |w x - poissonSmooth μ y x| ≤
      (16 / Real.pi) * Real.sqrt y *
        ∑' k : ℤ, if k ∈ gapIndexSet K then βL k + βR k else 0 := by
  let S₁ : ℝ := ∑' k : ℤ, if k ∈ gapIndexSet K then βL k + βR k else 0
  have hwt_nn : ∀ k : ℤ, 0 ≤ (if k ∈ gapIndexSet K then βL k + βR k else 0) := fun k ↦ by
    split_ifs with hk
    · exact add_nonneg (hβL k hk) (hβR k hk)
    · exact le_rfl
  have hsum_sq : Summable fun k : ℤ ↦ if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0 := by
    refine Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) (fun k ↦ ?_)
      (hsum.mul_left S₁)
    split_ifs with hk
    · have hle : βL k + βR k ≤ S₁ := by simpa [hk] using hsum.le_tsum k fun j _ ↦ hwt_nn j
      have hL := hβL k hk; have hR := hβR k hk
      nlinarith
    · simp
  have hw_lint : ∫⁻ E : ℝ, ENNReal.ofReal (w E) ∂volume = 1 := by
    have h1 : μ univ = 1 := measure_univ
    rw [hμw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1
  have hw_int : Integrable w volume := by
    refine ⟨hw_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hw_nonneg), hw_lint]
    exact ENNReal.one_lt_top
  have hw_integral : ∫ x : ℝ, w x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hw_nonneg) hw_meas.aestronglyMeasurable,
      hw_lint, ENNReal.toReal_one]
  let ker : ℝ → ℝ → ℝ := fun e x ↦ y / (Real.sqrt |x - e| * Real.sqrt ((x - e) ^ 2 + y ^ 2))
  let majTerm : ℤ → ℝ → ℝ := fun k x ↦
    if k ∈ gapIndexSet K then
      Real.pi⁻¹ * (βL k * ker (gapEndpointL b₀ a₀ a k) x + βR k * ker (gapEndpointR b₀ a₀ b k) x)
    else 0
  have hker_nn : ∀ e x, 0 ≤ ker e x := fun e x ↦ by dsimp only [ker]; positivity
  have hmaj_nn : ∀ k x, 0 ≤ majTerm k x := fun k x ↦ by
    dsimp only [majTerm]; split_ifs with hk
    · exact mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
        (add_nonneg (mul_nonneg (hβL k hk) (hker_nn _ _)) (mul_nonneg (hβR k hk) (hker_nn _ _)))
    · exact le_rfl
  have hmaj_int : ∀ k : ℤ, Integrable (majTerm k) volume := fun k ↦ by
    dsimp only [majTerm]; split_ifs
    · exact (((integrable_and_integral_div_sqrt_abs_mul_sqrt_sq_add_sq hy _).1.const_mul _).add
        ((integrable_and_integral_div_sqrt_abs_mul_sqrt_sq_add_sq hy _).1.const_mul _)).const_mul _
    · exact integrable_zero _ _ _
  have hmaj_int_le : ∀ k : ℤ, ∫ x : ℝ, majTerm k x ≤
      (8 / Real.pi) * Real.sqrt y * (if k ∈ gapIndexSet K then βL k + βR k else 0) := fun k ↦ by
    dsimp only [majTerm]; split_ifs with hk
    · have hL := integrable_and_integral_div_sqrt_abs_mul_sqrt_sq_add_sq hy (gapEndpointL b₀ a₀ a k)
      have hR := integrable_and_integral_div_sqrt_abs_mul_sqrt_sq_add_sq hy (gapEndpointR b₀ a₀ b k)
      rw [integral_const_mul, integral_add (hL.1.const_mul _) (hR.1.const_mul _),
        integral_const_mul, integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left hL.2 (hβL k hk)
      have h2 := mul_le_mul_of_nonneg_left hR.2 (hβR k hk)
      have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (inv_nonneg.mpr Real.pi_pos.le)
      linarith [show Real.pi⁻¹ * (βL k * (8 * Real.sqrt y) + βR k * (8 * Real.sqrt y)) =
        (8 / Real.pi) * Real.sqrt y * (βL k + βR k) by ring]
    · simp
  have hsum_maj_raw : Summable fun k : ℤ ↦ ∫ x : ℝ, majTerm k x :=
    Summable.of_nonneg_of_le (fun k ↦ integral_nonneg (hmaj_nn k)) hmaj_int_le
      (hsum.mul_left ((8 / Real.pi) * Real.sqrt y))
  have hsum_maj_int : Summable fun k : ℤ ↦ ∫ x : ℝ, ‖majTerm k x‖ :=
    hsum_maj_raw.congr fun k ↦ integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hmaj_nn k x)])
  obtain ⟨hsum_maj_ae, hmaj_tsum_int⟩ :=
    ae_summable_and_integrable_tsum_nonneg hmaj_nn hmaj_int hsum_maj_raw
  let endPts : Set ℝ := (⋃ k : ℤ, {gapEndpointL b₀ a₀ a k}) ∪ (⋃ k : ℤ, {gapEndpointR b₀ a₀ b k})
  have hend_null : volume endPts = 0 :=
    measure_union_null (measure_iUnion_null fun _ ↦ Real.volume_singleton)
      (measure_iUnion_null fun _ ↦ Real.volume_singleton)
  have hpt_ae : ∀ᵐ x : ℝ ∂volume,
      max (w x - poissonSmooth μ y x) 0 ≤ ∑' k : ℤ, majTerm k x := by
    filter_upwards [hdens, compl_mem_ae_iff.mpr hend_null, hsum_maj_ae] with x hdx hx_end hsum_mx
    by_cases hle : w x ≤ poissonSmooth μ y x
    · rw [max_eq_right (sub_nonpos.mpr hle)]
      exact tsum_nonneg fun k ↦ hmaj_nn k x
    · push Not at hle
      have hu_nn : 0 ≤ poissonSmooth μ y x := poissonSmooth_nonneg μ hy.le x
      have hw_pos : 0 < w x := hu_nn.trans_lt hle
      have hdens_eq : Real.pi ^ 2 * w x ^ 2 = ∑' k : ℤ, if k ∈ gapIndexSet K then
          βL k ^ 2 / (gapEndpointL b₀ a₀ a k - x) + βR k ^ 2 / (x - gapEndpointR b₀ a₀ b k)
          else 0 := hdx.resolve_left hw_pos.ne'
      have hx_neL : ∀ k : ℤ, x ≠ gapEndpointL b₀ a₀ a k := fun k hk ↦
        hx_end (Or.inl (mem_iUnion.mpr ⟨k, hk⟩))
      have hx_neR : ∀ k : ℤ, x ≠ gapEndpointR b₀ a₀ b k := fun k hk ↦
        hx_end (Or.inr (mem_iUnion.mpr ⟨k, hk⟩))
      let F : ℂ := ∫ E : ℝ, ((E : ℂ) - ((x : ℂ) + Complex.I * (y : ℂ)))⁻¹ ∂μ
      have hF_im : F.im = Real.pi * poissonSmooth μ y x := im_cauchy_eq_pi_mul_poissonSmooth μ hy x
      have hsq_le : Real.pi ^ 2 * (w x - poissonSmooth μ y x) ^ 2 ≤
          Real.pi ^ 2 * w x ^ 2 + (F ^ 2).re := by
        have hre2 : (F ^ 2).re = F.re * F.re - F.im * F.im := by rw [sq, Complex.mul_re]
        have him2 : F.im * F.im = Real.pi ^ 2 * poissonSmooth μ y x ^ 2 := by rw [hF_im]; ring
        have h1 : (w x - poissonSmooth μ y x) ^ 2 ≤ w x ^ 2 - poissonSmooth μ y x ^ 2 := by
          nlinarith
        nlinarith [Real.pi_pos, sq_nonneg F.re]
      let termC : ℤ → ℂ := fun k ↦
        if k ∈ gapIndexSet K then
          (βL k : ℂ) ^ 2 / (((x : ℂ) + Complex.I * (y : ℂ)) - (gapEndpointL b₀ a₀ a k : ℂ)) -
            (βR k : ℂ) ^ 2 / (((x : ℂ) + Complex.I * (y : ℂ)) - (gapEndpointR b₀ a₀ b k : ℂ))
        else 0
      have hsum_termC : Summable termC := by
        refine Summable.of_norm_bounded (hsum_sq.mul_left y⁻¹) fun k ↦ ?_
        dsimp only [termC]; split_ifs with hk
        · refine (norm_sub_le _ _).trans ?_
          simp only [div_eq_mul_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            sq_abs, norm_inv_complex_shift_eq]
          rw [mul_add, mul_comm y⁻¹, mul_comm y⁻¹]
          refine add_le_add (mul_le_mul_of_nonneg_left (inv_anti₀ hy ?_) (sq_nonneg _))
            (mul_le_mul_of_nonneg_left (inv_anti₀ hy ?_) (sq_nonneg _))
          · calc y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy.le).symm
              _ ≤ Real.sqrt ((x - gapEndpointL b₀ a₀ a k) ^ 2 + y ^ 2) :=
                Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
          · calc y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy.le).symm
              _ ≤ Real.sqrt ((x - gapEndpointR b₀ a₀ b k) ^ 2 + y ^ 2) :=
                Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
        · simp
      have hFre : (F ^ 2).re = ∑' k : ℤ, (termC k).re := by
        have hpf_x := hpf ((x : ℂ) + Complex.I * (y : ℂ)) (by simp [hy])
        change (F ^ 2).re = _
        rw [hpf_x]
        exact Complex.reCLM.map_tsum hsum_termC
      let densTerm : ℤ → ℝ := fun k ↦ if k ∈ gapIndexSet K then
        βL k ^ 2 / (gapEndpointL b₀ a₀ a k - x) + βR k ^ 2 / (x - gapEndpointR b₀ a₀ b k) else 0
      let diffTerm : ℤ → ℝ := fun k ↦ densTerm k + (termC k).re
      let bdSq : ℤ → ℝ := fun k ↦
        if k ∈ gapIndexSet K then
          βL k ^ 2 * ker (gapEndpointL b₀ a₀ a k) x ^ 2 +
            βR k ^ 2 * ker (gapEndpointR b₀ a₀ b k) x ^ 2
        else 0
      have hdiff_le : ∀ k : ℤ, |diffTerm k| ≤ bdSq k := fun k ↦ by
        dsimp only [diffTerm, densTerm, termC, bdSq]
        split_ifs with hk
        · have hre_c : (((βL k : ℂ) ^ 2 /
              (((x : ℂ) + Complex.I * (y : ℂ)) - (gapEndpointL b₀ a₀ a k : ℂ)) -
              (βR k : ℂ) ^ 2 /
                (((x : ℂ) + Complex.I * (y : ℂ)) - (gapEndpointR b₀ a₀ b k : ℂ)))).re =
              βL k ^ 2 * (((x : ℂ) + Complex.I * (y : ℂ) - (gapEndpointL b₀ a₀ a k : ℂ))⁻¹).re -
              βR k ^ 2 * (((x : ℂ) + Complex.I * (y : ℂ) - (gapEndpointR b₀ a₀ b k : ℂ))⁻¹).re := by
            simp only [div_eq_mul_inv, Complex.sub_re, Complex.mul_re, ← Complex.ofReal_pow,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          rw [hre_c]
          have hL_id := re_inv_complex_shift_add_inv_sub (y := y) (hx_neL k)
          have hR_id := re_inv_complex_shift_add_inv_sub (y := y) (hx_neR k)
          have h1 : βL k ^ 2 / (gapEndpointL b₀ a₀ a k - x) +
              βL k ^ 2 *
                (((x : ℂ) + Complex.I * (y : ℂ) - (gapEndpointL b₀ a₀ a k : ℂ))⁻¹).re =
              βL k ^ 2 * (y ^ 2 / ((gapEndpointL b₀ a₀ a k - x) *
                ((x - gapEndpointL b₀ a₀ a k) ^ 2 + y ^ 2))) := by
            rw [div_eq_mul_inv, ← mul_add, add_comm, hL_id]
          have h2 : βR k ^ 2 / (x - gapEndpointR b₀ a₀ b k) -
              βR k ^ 2 *
                (((x : ℂ) + Complex.I * (y : ℂ) - (gapEndpointR b₀ a₀ b k : ℂ))⁻¹).re =
              -(βR k ^ 2 * (y ^ 2 / ((gapEndpointR b₀ a₀ b k - x) *
                ((x - gapEndpointR b₀ a₀ b k) ^ 2 + y ^ 2)))) := by
            have hneg : (x - gapEndpointR b₀ a₀ b k)⁻¹ = -((gapEndpointR b₀ a₀ b k - x)⁻¹) := by
              rw [← inv_neg, neg_sub]
            rw [div_eq_mul_inv, hneg]
            linear_combination -(βR k ^ 2) * hR_id
          have hcomb : βL k ^ 2 / (gapEndpointL b₀ a₀ a k - x) +
                βR k ^ 2 / (x - gapEndpointR b₀ a₀ b k) +
                (βL k ^ 2 *
                    (((x : ℂ) + Complex.I * (y : ℂ) - (gapEndpointL b₀ a₀ a k : ℂ))⁻¹).re -
                  βR k ^ 2 *
                    (((x : ℂ) + Complex.I * (y : ℂ) - (gapEndpointR b₀ a₀ b k : ℂ))⁻¹).re) =
              βL k ^ 2 * (y ^ 2 / ((gapEndpointL b₀ a₀ a k - x) *
                  ((x - gapEndpointL b₀ a₀ a k) ^ 2 + y ^ 2))) +
              -(βR k ^ 2 * (y ^ 2 / ((gapEndpointR b₀ a₀ b k - x) *
                  ((x - gapEndpointR b₀ a₀ b k) ^ 2 + y ^ 2)))) := by linarith
          rw [hcomb]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_div,
              abs_of_nonneg (sq_nonneg _), abs_mul, abs_sub_comm,
              abs_of_pos (by positivity : 0 < (x - gapEndpointL b₀ a₀ a k) ^ 2 + y ^ 2)]
            dsimp only [ker]
            rw [div_pow, mul_pow, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (by positivity)]
          · rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _), abs_div,
              abs_of_nonneg (sq_nonneg _), abs_mul, abs_sub_comm,
              abs_of_pos (by positivity : 0 < (x - gapEndpointR b₀ a₀ b k) ^ 2 + y ^ 2)]
            dsimp only [ker]
            rw [div_pow, mul_pow, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (by positivity)]
        · simp
      have hbdSq_le : ∀ k : ℤ, bdSq k ≤ (Real.pi * majTerm k x) ^ 2 := fun k ↦ by
        dsimp only [bdSq, majTerm]
        split_ifs with hk
        · rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul, add_sq, mul_pow, mul_pow]
          have h1 : 0 ≤ βL k * ker (gapEndpointL b₀ a₀ a k) x :=
            mul_nonneg (hβL k hk) (hker_nn _ _)
          have h2 : 0 ≤ βR k * ker (gapEndpointR b₀ a₀ b k) x :=
            mul_nonneg (hβR k hk) (hker_nn _ _)
          nlinarith
        · simp
      have hsum_sq_m : Summable fun k : ℤ ↦ (Real.pi * majTerm k x) ^ 2 := by
        let M : ℝ := ∑' k : ℤ, majTerm k x
        refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
          (hsum_mx.mul_left (Real.pi ^ 2 * M))
        have hmk_le : majTerm k x ≤ M := hsum_mx.le_tsum k fun j _ ↦ hmaj_nn j x
        have hmk_nn : 0 ≤ majTerm k x := hmaj_nn k x
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg Real.pi)
      have hsum_bdSq : Summable bdSq :=
        Summable.of_nonneg_of_le (fun k ↦ by dsimp only [bdSq]; split_ifs <;> positivity)
          hbdSq_le hsum_sq_m
      have hsum_diff : Summable diffTerm :=
        Summable.of_norm_bounded hsum_bdSq fun k ↦ by simpa [Real.norm_eq_abs] using hdiff_le k
      have hsum_re : Summable fun k : ℤ ↦ (termC k).re := Complex.reCLM.summable hsum_termC
      have hsum_dens : Summable densTerm :=
        (hsum_diff.sub hsum_re).congr fun k ↦ by dsimp only [diffTerm]; ring
      have hsum_eq : Real.pi ^ 2 * w x ^ 2 + (F ^ 2).re = ∑' k : ℤ, diffTerm k := by
        rw [hdens_eq, hFre, ← hsum_dens.tsum_add hsum_re]
      have htsum_le : ∑' k : ℤ, diffTerm k ≤ ∑' k : ℤ, (Real.pi * majTerm k x) ^ 2 :=
        hsum_diff.tsum_le_tsum
          (fun k ↦ (le_abs_self _).trans ((hdiff_le k).trans (hbdSq_le k))) hsum_sq_m
      have hsq_final : (Real.pi * (w x - poissonSmooth μ y x)) ^ 2 ≤
          ∑' k : ℤ, (Real.pi * majTerm k x) ^ 2 := by
        rw [mul_pow]; linarith
      have hsqrt_le := Real.sqrt_le_sqrt hsq_final
      rw [Real.sqrt_sq (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hle.le))] at hsqrt_le
      have hsubadd := sqrt_tsum_le_tsum_sqrt (a := fun k : ℤ ↦ (Real.pi * majTerm k x) ^ 2)
        (fun _ ↦ sq_nonneg _) hsum_sq_m
        (by simpa only [Real.sqrt_sq (mul_nonneg Real.pi_pos.le (hmaj_nn _ x))] using
          hsum_mx.mul_left Real.pi)
      simp only [Real.sqrt_sq (mul_nonneg Real.pi_pos.le (hmaj_nn _ x)), tsum_mul_left] at hsubadd
      rw [max_eq_left (sub_nonneg.mpr hle.le)]
      exact le_of_mul_le_mul_left (hsqrt_le.trans hsubadd) Real.pi_pos
  have hsub_int : Integrable (fun x : ℝ ↦ w x - poissonSmooth μ y x) volume :=
    hw_int.sub (integrable_poissonSmooth μ hy)
  have hpos_int : Integrable (fun x : ℝ ↦ max (w x - poissonSmooth μ y x) 0) volume :=
    hsub_int.sup (integrable_zero _ _ _)
  have hpos_le : ∫ x : ℝ, max (w x - poissonSmooth μ y x) 0 ≤ (8 / Real.pi) * Real.sqrt y * S₁ := by
    calc ∫ x : ℝ, max (w x - poissonSmooth μ y x) 0
        ≤ ∫ x : ℝ, ∑' k : ℤ, majTerm k x := integral_mono_ae hpos_int hmaj_tsum_int hpt_ae
      _ = ∑' k : ℤ, ∫ x : ℝ, majTerm k x :=
          (integral_tsum_of_summable_integral_norm hmaj_int hsum_maj_int).symm
      _ ≤ ∑' k : ℤ, (8 / Real.pi) * Real.sqrt y *
            (if k ∈ gapIndexSet K then βL k + βR k else 0) :=
          hsum_maj_raw.tsum_le_tsum hmaj_int_le (hsum.mul_left ((8 / Real.pi) * Real.sqrt y))
      _ = (8 / Real.pi) * Real.sqrt y * S₁ := tsum_mul_left
  have hsub_zero : ∫ x : ℝ, (w x - poissonSmooth μ y x) = 0 := by
    rw [integral_sub hw_int (integrable_poissonSmooth μ hy), hw_integral,
      integral_poissonSmooth μ hy]
    simp
  have habs_eq : (fun x : ℝ ↦ |w x - poissonSmooth μ y x|) =
      fun x : ℝ ↦ 2 * max (w x - poissonSmooth μ y x) 0 - (w x - poissonSmooth μ y x) := by
    ext x
    rcases le_total (w x - poissonSmooth μ y x) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h]; ring
    · rw [abs_of_nonneg h, max_eq_left h]; ring
  rw [habs_eq, integral_sub (hpos_int.const_mul 2) hsub_int, integral_const_mul, hsub_zero,
    sub_zero]
  calc 2 * ∫ x : ℝ, max (w x - poissonSmooth μ y x) 0
      ≤ 2 * ((8 / Real.pi) * Real.sqrt y * S₁) := by linarith
    _ = (16 / Real.pi) * Real.sqrt y * S₁ := by ring

/-- **Sharp `O(|t|^{-1/2})` pointwise Fourier decay**: under the hypotheses of
`l1_poissonSmooth_error_le_of_poleExpansion`, for every `t : ℝ` with `1 ≤ |t|`,
`‖measureFourier μ t‖ ≤ (16 / (π (1 - e⁻¹))) (∑_{k ∈ K₀} (β_{k,-} + β_{k,+})) |t|^{-1/2}`. -/
theorem norm_measureFourier_le_of_poleExpansion {b₀ a₀ : ℝ} {K : Set ℤ}
    [DecidablePred (· ∈ gapIndexSet K)] {a b : ℤ → ℝ}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_nonneg : ∀ x, 0 ≤ w x)
    (hμw : μ = volume.withDensity fun E ↦ ENNReal.ofReal (w E))
    {βL βR : ℤ → ℝ}
    (hβL : ∀ k ∈ gapIndexSet K, 0 ≤ βL k) (hβR : ∀ k ∈ gapIndexSet K, 0 ≤ βR k)
    (hsum : Summable fun k : ℤ ↦ if k ∈ gapIndexSet K then βL k + βR k else 0)
    (hpf : ∀ z : ℂ, 0 < z.im →
      (∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ) ^ 2 =
        ∑' k : ℤ, if k ∈ gapIndexSet K then
          (βL k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)) -
            (βR k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ))
        else 0)
    (hdens : ∀ᵐ x : ℝ ∂volume, w x = 0 ∨
      Real.pi ^ 2 * w x ^ 2 =
        ∑' k : ℤ, if k ∈ gapIndexSet K then
          βL k ^ 2 / (gapEndpointL b₀ a₀ a k - x) + βR k ^ 2 / (x - gapEndpointR b₀ a₀ b k)
        else 0)
    {t : ℝ} (ht : 1 ≤ |t|) :
    ‖measureFourier μ t‖ ≤
      (16 / (Real.pi * (1 - Real.exp (-1)))) *
        (∑' k : ℤ, if k ∈ gapIndexSet K then βL k + βR k else 0) * |t| ^ (-(1 / 2 : ℝ)) := by
  have hw_int : Integrable w volume := by
    have h1 : μ univ = 1 := measure_univ
    rw [hμw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    refine ⟨hw_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hw_nonneg), h1]
    exact ENNReal.one_lt_top
  have ht_pos : 0 < |t| := lt_of_lt_of_le one_pos ht
  have hc_pos : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have h1 := norm_measureFourier_le_of_poissonSmooth_l1_inv hw_int hw_nonneg hμw ht
  have h2 := l1_poissonSmooth_error_le_of_poleExpansion (b₀ := b₀) (a₀ := a₀) (a := a) (b := b)
    μ hw_meas hw_nonneg hμw hβL hβR hsum hpf hdens (inv_pos.mpr ht_pos)
  have hsqrt : Real.sqrt |t|⁻¹ = |t| ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_inv, Real.sqrt_eq_rpow, Real.rpow_neg ht_pos.le]
  calc ‖measureFourier μ t‖
      ≤ (1 - Real.exp (-1))⁻¹ * ∫ x : ℝ, |w x - poissonSmooth μ |t|⁻¹ x| := h1
    _ ≤ (1 - Real.exp (-1))⁻¹ * ((16 / Real.pi) * Real.sqrt |t|⁻¹ *
          ∑' k : ℤ, if k ∈ gapIndexSet K then βL k + βR k else 0) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_pos.le)
    _ = (16 / (Real.pi * (1 - Real.exp (-1)))) *
          (∑' k : ℤ, if k ∈ gapIndexSet K then βL k + βR k else 0) * |t| ^ (-(1 / 2 : ℝ)) := by
        rw [hsqrt]; field_simp [Real.pi_ne_zero, hc_pos.ne']

end PointwiseSmoothingAndDecay

section SharpnessLowerBound

/-- **Sharpness lower bound from averaged logarithmic decay**: if a finite Borel measure `μ` on `ℝ`
satisfies `(log T)⁻¹ ∫_0^T ‖measureFourier μ t‖² dt → L` with `0 ≤ L`, then
`limsup_{|t| → ∞} √|t| ‖measureFourier μ t‖ ≥ √L`, given both in elementary `∀ M < √L, ∀ T₀, ∃ t`
form (for `t ≥ T₀` and for `|t| ≥ T₀`) and as an `EReal` `Filter.limsup` inequality. -/
theorem limsup_sqrt_mul_norm_measureFourier_ge_of_avg (μ : Measure ℝ) [IsFiniteMeasure μ]
    {L : ℝ} (hL : 0 ≤ L)
    (havg : Tendsto (fun T : ℝ ↦ (Real.log T)⁻¹ * ∫ t in (0 : ℝ)..T, ‖measureFourier μ t‖ ^ 2)
      atTop (𝓝 L)) :
    (∀ M < Real.sqrt L, ∀ T₀ : ℝ, ∃ t : ℝ, T₀ ≤ t ∧ M < Real.sqrt t * ‖measureFourier μ t‖) ∧
      (∀ M < Real.sqrt L, ∀ T₀ : ℝ, ∃ t : ℝ, T₀ ≤ |t| ∧ M < Real.sqrt |t| * ‖measureFourier μ t‖) ∧
      ((Real.sqrt L : ℝ) : EReal) ≤
        Filter.limsup (fun t : ℝ ↦ ((Real.sqrt |t| * ‖measureFourier μ t‖ : ℝ) : EReal))
          (Filter.comap abs atTop) := by
  have hpos_form :
      ∀ M < Real.sqrt L, ∀ T₀ : ℝ, ∃ t : ℝ, T₀ ≤ t ∧ M < Real.sqrt t * ‖measureFourier μ t‖ := by
    intro M hM T₀
    by_cases hM0 : M < 0
    · exact ⟨max T₀ 0, le_max_left _ _,
        hM0.trans_le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))⟩
    · push Not at hM0
      have hMsq_lt : M ^ 2 < L := by
        calc M ^ 2 < Real.sqrt L ^ 2 := pow_lt_pow_left₀ hM hM0 (by norm_num)
          _ = L := Real.sq_sqrt hL
      by_contra hno
      push Not at hno
      let T₁ : ℝ := max T₀ 1
      have hT₁_ge1 : 1 ≤ T₁ := le_max_right _ _
      have hT₁_pos : 0 < T₁ := lt_of_lt_of_le one_pos hT₁_ge1
      have hcont_f : Continuous fun t : ℝ ↦ ‖measureFourier μ t‖ ^ 2 :=
        (continuous_measureFourier μ).norm.pow 2
      let C₀ : ℝ := ∫ t in (0 : ℝ)..T₁, ‖measureFourier μ t‖ ^ 2
      have hub : ∀ T ≥ T₁, (Real.log T)⁻¹ * ∫ t in (0 : ℝ)..T, ‖measureFourier μ t‖ ^ 2 ≤
          (Real.log T)⁻¹ * C₀ + M ^ 2 := by
        intro T hT
        have hT_pos : 0 < T := hT₁_pos.trans_le hT
        have hsplit : ∫ t in (0 : ℝ)..T, ‖measureFourier μ t‖ ^ 2 =
            C₀ + ∫ t in T₁..T, ‖measureFourier μ t‖ ^ 2 :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hcont_f.intervalIntegrable 0 T₁) (hcont_f.intervalIntegrable T₁ T)).symm
        have hpt : ∀ t ∈ Icc T₁ T, ‖measureFourier μ t‖ ^ 2 ≤ M ^ 2 * t⁻¹ := fun t ht ↦ by
          have ht_pos : 0 < t := hT₁_pos.trans_le ht.1
          have hbd := hno t ((le_max_left T₀ 1).trans ht.1)
          have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hbd 2
          rw [mul_pow, Real.sq_sqrt ht_pos.le] at hsq
          have hmul := mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr ht_pos.le)
          rwa [mul_assoc, mul_comm (‖measureFourier μ t‖ ^ 2), ← mul_assoc,
            mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
        have hint_inv : IntervalIntegrable (fun t : ℝ ↦ M ^ 2 * t⁻¹) volume T₁ T :=
          ((continuousOn_inv₀.mono fun t ht ↦ by
            rw [uIcc_of_le hT] at ht
            exact (hT₁_pos.trans_le ht.1).ne').const_mul _).intervalIntegrable
        have htail : ∫ t in T₁..T, ‖measureFourier μ t‖ ^ 2 ≤ M ^ 2 * Real.log T := by
          calc ∫ t in T₁..T, ‖measureFourier μ t‖ ^ 2
              ≤ ∫ t in T₁..T, M ^ 2 * t⁻¹ :=
                intervalIntegral.integral_mono_on hT (hcont_f.intervalIntegrable T₁ T) hint_inv hpt
            _ = M ^ 2 * ∫ t in T₁..T, t⁻¹ := intervalIntegral.integral_const_mul _ _
            _ = M ^ 2 * Real.log (T / T₁) := by rw [integral_inv_of_pos hT₁_pos hT_pos]
            _ ≤ M ^ 2 * Real.log T :=
                mul_le_mul_of_nonneg_left
                  (Real.log_le_log (div_pos hT_pos hT₁_pos) (div_le_self hT_pos.le hT₁_ge1))
                  (sq_nonneg _)
        by_cases hT1 : T = 1
        · subst hT1
          simp only [Real.log_one, inv_zero, zero_mul, zero_add]; exact sq_nonneg M
        · have hlogT_pos : 0 < Real.log T :=
            Real.log_pos (lt_of_le_of_ne (hT₁_ge1.trans hT) (Ne.symm hT1))
          rw [hsplit, mul_add]
          have htail_div : (Real.log T)⁻¹ * ∫ t in T₁..T, ‖measureFourier μ t‖ ^ 2 ≤ M ^ 2 := by
            calc (Real.log T)⁻¹ * ∫ t in T₁..T, ‖measureFourier μ t‖ ^ 2
                ≤ (Real.log T)⁻¹ * (M ^ 2 * Real.log T) :=
                  mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr hlogT_pos.le)
              _ = M ^ 2 := by rw [← mul_assoc, mul_comm _ (M ^ 2), mul_assoc,
                  inv_mul_cancel₀ hlogT_pos.ne', mul_one]
          linarith
      have hlim_rhs : Tendsto (fun T : ℝ ↦ (Real.log T)⁻¹ * C₀ + M ^ 2) atTop (𝓝 (M ^ 2)) := by
        simpa using ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).mul_const C₀).add
          (tendsto_const_nhds (x := M ^ 2))
      have hle : L ≤ M ^ 2 :=
        le_of_tendsto_of_tendsto havg hlim_rhs ((eventually_ge_atTop T₁).mono hub)
      linarith
  have habs_form : ∀ M < Real.sqrt L, ∀ T₀ : ℝ,
      ∃ t : ℝ, T₀ ≤ |t| ∧ M < Real.sqrt |t| * ‖measureFourier μ t‖ := by
    intro M hM T₀
    obtain ⟨t, ht, hlt⟩ := hpos_form M hM (max T₀ 0)
    have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans ht
    exact ⟨t, by rw [abs_of_nonneg ht0]; exact (le_max_left T₀ 0).trans ht,
      by rwa [abs_of_nonneg ht0]⟩
  refine ⟨hpos_form, habs_form, ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨M, hSM, hML⟩ : ∃ M : ℝ,
      Filter.limsup (fun t : ℝ ↦ ((Real.sqrt |t| * ‖measureFourier μ t‖ : ℝ) : EReal))
        (Filter.comap abs atTop) < (M : EReal) ∧ M < Real.sqrt L := by
    generalize hS_eq :
      Filter.limsup (fun t : ℝ ↦ ((Real.sqrt |t| * ‖measureFourier μ t‖ : ℝ) : EReal))
        (Filter.comap abs atTop) = S at hlt ⊢
    cases S with
    | bot => exact ⟨Real.sqrt L - 1, EReal.bot_lt_coe _, by linarith⟩
    | coe r =>
      have hr : r < Real.sqrt L := EReal.coe_lt_coe_iff.mp hlt
      exact ⟨(r + Real.sqrt L) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
    | top => exact absurd hlt (not_lt_of_ge le_top)
  have hev := Filter.eventually_lt_of_limsup_lt hSM
  rw [Filter.eventually_comap] at hev
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨t, ht_ge, ht_gt⟩ := habs_form M hML T₀
  exact not_lt_of_gt ht_gt (EReal.coe_lt_coe_iff.mp (hT₀ |t| ht_ge t rfl))

/-- **Sharpness lower bound for measures with an endpoint-residue pole expansion**:
`limsup_{|t| → ∞} √|t| ‖measureFourier μ t‖ ≥ √(π⁻¹) √(∑_{k ∈ K₀} (β_{k,-}² + β_{k,+}²)) > 0`. -/
theorem limsup_sqrt_mul_norm_measureFourier_ge_of_poleExpansion
    {b₀ a₀ : ℝ} {K : Set ℤ} [DecidablePred (· ∈ gapIndexSet K)] {a b : ℤ → ℝ}
    (hcfg : IsGapConfig b₀ a₀ K a b) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc b₀ a₀)ᶜ = 0) {βL βR : ℤ → ℝ}
    (hsum_sq : Summable fun k : ℤ ↦ if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0)
    (hpf : ∀ z : ℂ, 0 < z.im →
      (∫ E : ℝ, ((E : ℂ) - z)⁻¹ ∂μ) ^ 2 =
        ∑' k : ℤ, if k ∈ gapIndexSet K then
          (βL k : ℂ) ^ 2 / (z - (gapEndpointL b₀ a₀ a k : ℂ)) -
            (βR k : ℂ) ^ 2 / (z - (gapEndpointR b₀ a₀ b k : ℂ))
        else 0) :
    ((Real.sqrt Real.pi⁻¹ *
        Real.sqrt (∑' k : ℤ, if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0) : ℝ) : EReal) ≤
      Filter.limsup (fun t : ℝ ↦ ((Real.sqrt |t| * ‖measureFourier μ t‖ : ℝ) : EReal))
        (Filter.comap abs atTop) ∧
      0 < Real.sqrt Real.pi⁻¹ *
        Real.sqrt (∑' k : ℤ, if k ∈ gapIndexSet K then βL k ^ 2 + βR k ^ 2 else 0) := by
  obtain ⟨havg, hpos⟩ := tendsto_integral_norm_sq_measureFourier_div_log_of_poleExpansion
    hcfg μ hsupp hsum_sq hpf
  have hge := (limsup_sqrt_mul_norm_measureFourier_ge_of_avg μ hpos.le havg).2.2
  rw [Real.sqrt_mul (inv_nonneg.mpr Real.pi_pos.le)] at hge
  refine ⟨hge, ?_⟩
  rw [← Real.sqrt_mul (inv_nonneg.mpr Real.pi_pos.le)]
  exact Real.sqrt_pos.mpr hpos

end SharpnessLowerBound

end Reflectionless
