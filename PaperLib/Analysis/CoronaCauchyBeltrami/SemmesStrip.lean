module

public import PaperLib.Analysis.CoronaCauchyBeltrami.SemmesKernel
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Horizontal Strip Integrals and Zero-Jump Cauchy–Pompeiu Bounds

This module provides horizontal strip change-of-variables and kernel regularity lemmas together
with the zero averaged jump theorem for the planar Cauchy–Pompeiu transform across `ℝ`:

1. **Strip change-of-variables and kernel Lipschitz helpers**: `semmesHorizStrip`,
   `setIntegral_semmesHorizStrip_eq`, `semmesBeurlingKernelOp`,
   `norm_semmesBeurlingKernelOp_sub_le`, `continuousOn_semmesBeurlingKernelOp`,
   `setIntegral_norm_le_sqrt_mul_lpNorm`, and `tendsto_setIntegral_im_lt_zero`.
2. **Zero averaged jump across `ℝ`** (`Complex.tendsto_avg_jump_planarCauchyPompeiu`): for any
   `h ∈ L¹(volume)` whose planar Cauchy–Pompeiu transform is continuous off `ℝ` with integrable
   Cauchy kernel at every `z₀ ∉ ℝ`, the vertical-averaged `L¹([-A, A])` jump tends to `0` as
   `η → 0⁺`.
-/

public section

open MeasureTheory Set Filter Metric TopologicalSpace ComplexConjugate
open scoped ENNReal NNReal Topology ContDiff

namespace Complex

open PaperLib.Complex

/-! ### 1. Elementary Strip Integral, Kernel Lipschitz, and Cauchy–Schwarz Helpers -/

section Helpers

/-- Concavity inequality `√b - √a ≤ √(b - a)` for `0 ≤ a ≤ b`. -/
private lemma sqrt_sub_sqrt_le_sqrt_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.sqrt b - Real.sqrt a ≤ Real.sqrt (b - a) := by
  rw [sub_le_iff_le_add]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hsq : b ≤ (Real.sqrt (b - a) + Real.sqrt a) ^ 2 := by
    have h1 := Real.sq_sqrt hba
    have h2 := Real.sq_sqrt ha
    nlinarith [Real.sqrt_nonneg (b - a), Real.sqrt_nonneg a]
  calc Real.sqrt b ≤ Real.sqrt ((Real.sqrt (b - a) + Real.sqrt a) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (b - a) + Real.sqrt a := Real.sqrt_sq (by positivity)

/-- Inverse-square Lipschitz bound `‖a⁻² - b⁻²‖ ≤ (2 / d³) * ‖a - b‖` for `‖a‖, ‖b‖ ≥ d > 0`. -/
private lemma norm_inv_sq_sub_inv_sq_le {a b : ℂ} {d : ℝ} (hd : 0 < d)
    (ha : d ≤ ‖a‖) (hb : d ≤ ‖b‖) :
    ‖(a ^ 2)⁻¹ - (b ^ 2)⁻¹‖ ≤ (2 / d ^ 3) * ‖a - b‖ := by
  have ha0 : a ≠ 0 := norm_pos_iff.mp (hd.trans_le ha)
  have hb0 : b ≠ 0 := norm_pos_iff.mp (hd.trans_le hb)
  have h1 : (a ^ 2)⁻¹ - (b ^ 2)⁻¹ = (a⁻¹ - b⁻¹) * (a⁻¹ + b⁻¹) := by
    field_simp [ha0, hb0]; ring
  have h2 : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by
    field_simp [ha0, hb0]
  rw [h1, norm_mul, h2, norm_div, norm_mul, norm_sub_rev b a]
  have hia : ‖a⁻¹‖ ≤ d⁻¹ := by rw [norm_inv]; exact inv_anti₀ hd ha
  have hib : ‖b⁻¹‖ ≤ d⁻¹ := by rw [norm_inv]; exact inv_anti₀ hd hb
  have hsum : ‖a⁻¹ + b⁻¹‖ ≤ 2 * d⁻¹ := (norm_add_le _ _).trans (by linarith)
  have hprod : d ^ 2 ≤ ‖a‖ * ‖b‖ := by nlinarith
  have hq : ‖a - b‖ / (‖a‖ * ‖b‖) ≤ ‖a - b‖ / d ^ 2 :=
    div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hprod
  calc (‖a - b‖ / (‖a‖ * ‖b‖)) * ‖a⁻¹ + b⁻¹‖
      ≤ (‖a - b‖ / d ^ 2) * (2 * d⁻¹) := mul_le_mul hq hsum (norm_nonneg _) (by positivity)
    _ = (2 / d ^ 3) * ‖a - b‖ := by field_simp [hd.ne']

/-- Two-dimensional horizontal strip `{z : ℂ | z.re ∈ [-A, A] ∧ σ * z.im ∈ [η, 2η]}`. -/
@[expose] def semmesHorizStrip (A σ η : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Icc (-A) A ∧ σ * z.im ∈ Icc η (2 * η)}

/-- Definitional unfolding of `semmesHorizStrip`. -/
lemma semmesHorizStrip_def (A σ η : ℝ) :
    semmesHorizStrip A σ η = {z : ℂ | z.re ∈ Icc (-A) A ∧ σ * z.im ∈ Icc η (2 * η)} := rfl

/-- Membership characterization for `semmesHorizStrip`. -/
@[grind =]
lemma mem_semmesHorizStrip_iff {A σ η : ℝ} {z : ℂ} :
    z ∈ semmesHorizStrip A σ η ↔ z.re ∈ Icc (-A) A ∧ σ * z.im ∈ Icc η (2 * η) := Iff.rfl

/-- Measurability of `semmesHorizStrip`. -/
theorem measurableSet_semmesHorizStrip (A σ η : ℝ) : MeasurableSet (semmesHorizStrip A σ η) := by
  have h1 : MeasurableSet {z : ℂ | z.re ∈ Icc (-A) A} :=
    Complex.continuous_re.measurable measurableSet_Icc
  have h2 : MeasurableSet {z : ℂ | σ * z.im ∈ Icc η (2 * η)} :=
    (measurable_const.mul Complex.continuous_im.measurable) measurableSet_Icc
  exact h1.inter h2

/-- Preimage formula for the upper strip `σ = 1`. -/
theorem semmesHorizStrip_eq_preimage_pos (A η : ℝ) :
    semmesHorizStrip A 1 η = equivRealProdCLM ⁻¹' (Icc (-A) A ×ˢ Icc η (2 * η)) := by
  ext z
  simp only [semmesHorizStrip, mem_ofPred_eq, mem_preimage, mem_prod, mem_Icc, one_mul,
    equivRealProdCLM_apply]

/-- Preimage formula for the lower strip `σ = -1`. -/
theorem semmesHorizStrip_eq_preimage_neg (A η : ℝ) :
    semmesHorizStrip A (-1) η = equivRealProdCLM ⁻¹' (Icc (-A) A ×ˢ Icc (-(2 * η)) (-η)) := by
  ext z
  simp only [semmesHorizStrip, mem_ofPred_eq, mem_preimage, mem_prod, mem_Icc, neg_one_mul,
    equivRealProdCLM_apply]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩

/-- Two-dimensional Lebesgue measure of `semmesHorizStrip`. -/
theorem volume_semmesHorizStrip {A σ η : ℝ} (hA : 0 < A) (hσ : σ = 1 ∨ σ = -1) :
    volume (semmesHorizStrip A σ η) = ENNReal.ofReal (2 * A * η) := by
  have hcoe : (equivRealProdCLM : ℂ → ℝ × ℝ) = measurableEquivRealProd := rfl
  rcases hσ with rfl | rfl
  · rw [semmesHorizStrip_eq_preimage_pos, hcoe,
      volume_preserving_equiv_real_prod.measure_preimage
        (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  · rw [semmesHorizStrip_eq_preimage_neg, hcoe,
      volume_preserving_equiv_real_prod.measure_preimage
        (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring

/-- Iterated integral over `semmesHorizStrip A σ η` via `equivRealProdCLM`. -/
theorem setIntegral_semmesHorizStrip_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A σ η : ℝ} (hσ : σ = 1 ∨ σ = -1) {f : ℂ → E}
    (hf : IntegrableOn f (semmesHorizStrip A σ η) volume) :
    ∫ ε in Icc η (2 * η), ∫ x in Icc (-A) A, f ((x : ℂ) + ((σ * ε : ℝ) : ℂ) * I) =
      ∫ z in semmesHorizStrip A σ η, f z := by
  have hemp : ∀ (a b c d : ℝ) (hfi : IntegrableOn f
      (equivRealProdCLM ⁻¹' (Icc a b ×ˢ Icc c d)) volume),
      ∫ z in equivRealProdCLM ⁻¹' (Icc a b ×ˢ Icc c d), f z =
        ∫ y in Icc c d, ∫ x in Icc a b, f ((x : ℂ) + (y : ℂ) * I) := by
    intro a b c d hfi
    have hmp : MeasurePreserving measurableEquivRealProd.symm (volume.prod volume) volume := by
      rw [← Measure.volume_eq_prod]; exact volume_preserving_equiv_real_prod.symm
    have hpre : measurableEquivRealProd.symm ⁻¹' (equivRealProdCLM ⁻¹' (Icc a b ×ˢ Icc c d)) =
        Icc a b ×ˢ Icc c d := by
      ext p; simp [measurableEquivRealProd]
    have hfi' : IntegrableOn (f ∘ measurableEquivRealProd.symm) (Icc a b ×ˢ Icc c d)
        (volume.prod volume) := by
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage
        measurableEquivRealProd.symm.measurableEmbedding).mpr hfi
    have heq := hmp.setIntegral_preimage_emb measurableEquivRealProd.symm.measurableEmbedding f
      (equivRealProdCLM ⁻¹' (Icc a b ×ˢ Icc c d))
    rw [hpre] at heq
    rw [← heq]
    rw [IntegrableOn, ← Measure.prod_restrict] at hfi'
    rw [← Measure.prod_restrict]
    have hprod := integral_prod_symm (f ∘ measurableEquivRealProd.symm) hfi'
    change ∫ (z : ℝ × ℝ), (f ∘ measurableEquivRealProd.symm) z ∂_ = _
    rw [hprod]
    congr 1; ext y; congr 1; ext x
    simp [measurableEquivRealProd, equivRealProdCLM_symm_apply]
  rcases hσ with rfl | rfl
  · rw [semmesHorizStrip_eq_preimage_pos] at hf ⊢
    rw [hemp (-A) A η (2 * η) hf]
    congr 1; ext ε; congr 1; ext x; simp
  · rw [semmesHorizStrip_eq_preimage_neg] at hf ⊢
    rw [hemp (-A) A (-(2 * η)) (-η) hf]
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun y : ℝ ↦ ∫ x in Icc (-A) A, f ((x : ℂ) + (y : ℂ) * I)) (Icc (-(2 * η)) (-η))
    have hpre_neg : (fun y : ℝ ↦ -y) ⁻¹' Icc (-(2 * η)) (-η) = Icc η (2 * η) := by
      ext y; simp only [mem_preimage, mem_Icc]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hpre_neg] at hneg
    rw [← hneg]
    congr 1; ext ε; congr 1; ext x; simp

/-- Cauchy–Schwarz `L¹`-to-`L²` bound on a finite-measure set `S ⊆ ℂ`. -/
theorem setIntegral_norm_le_sqrt_mul_lpNorm {u : ℂ → ℂ} (hu : MemLp u 2 volume)
    {S : Set ℂ} (hSm : MeasurableSet S) (hSfin : volume S ≠ (∞ : ℝ≥0∞)) :
    ∫ z in S, ‖u z‖ ≤ Real.sqrt (volume S).toReal * ‖hu.toLp u‖ := by
  have h1_mem : MemLp (S.indicator (fun _ : ℂ ↦ (1 : ℝ))) (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact memLp_indicator_const 2 hSm.nullMeasurableSet (1 : ℝ) (.inr hSfin)
  have hu_mem : MemLp (fun z : ℂ ↦ ‖u z‖) (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact hu.norm
  have hpq : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) hpq
    (Eventually.of_forall fun z ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) z)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) h1_mem hu_mem
  have hlhs : ∫ z in S, ‖u z‖ = ∫ z : ℂ, S.indicator (fun _ : ℂ ↦ (1 : ℝ)) z * ‖u z‖ := by
    rw [← integral_indicator hSm]
    congr 1; ext z; by_cases hz : z ∈ S <;> simp [hz]
  have hS_sq : (∫ z : ℂ, S.indicator (fun _ : ℂ ↦ (1 : ℝ)) z ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      Real.sqrt (volume S).toReal := by
    have heq : (fun z : ℂ ↦ S.indicator (fun _ : ℂ ↦ (1 : ℝ)) z ^ (2 : ℝ)) =
        S.indicator (fun _ : ℂ ↦ (1 : ℝ)) := funext fun z ↦ by
      by_cases hz : z ∈ S <;> simp [hz]
    rw [heq, integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, ← Real.sqrt_eq_rpow]
  have hu_lp : (∫ z : ℂ, ‖u z‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖hu.toLp u‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hu.coeFn_toLp,
      hu.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)]
  rw [hlhs]
  calc ∫ z : ℂ, S.indicator (fun _ : ℂ ↦ (1 : ℝ)) z * ‖u z‖
      ≤ (∫ z : ℂ, S.indicator (fun _ : ℂ ↦ (1 : ℝ)) z ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫ z : ℂ, ‖u z‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hcs
    _ = Real.sqrt (volume S).toReal * ‖hu.toLp u‖ := by rw [hS_sq, hu_lp]

/-- For any `f ∈ L¹(volume)` on `ℂ`, the integral over `{z | |z.im| < (n + 1)⁻¹}` vanishes as
`n → ∞`. -/
theorem tendsto_setIntegral_im_lt_zero {f : ℂ → ℝ} (hf : Integrable f volume)
    (hf_nn : ∀ z : ℂ, 0 ≤ f z) :
    Tendsto (fun n : ℕ ↦ ∫ z in {z : ℂ | |z.im| < ((n : ℝ) + 1)⁻¹}, f z) atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ, MeasurableSet {z : ℂ | |z.im| < ((n : ℝ) + 1)⁻¹} := fun n ↦
    (continuous_abs.comp Complex.continuous_im).measurable measurableSet_Iio
  have hrewrite : (fun n : ℕ ↦ ∫ z in {z : ℂ | |z.im| < ((n : ℝ) + 1)⁻¹}, f z) =
      fun n : ℕ ↦ ∫ z : ℂ, ({z : ℂ | |z.im| < ((n : ℝ) + 1)⁻¹}).indicator f z :=
    funext fun n ↦ (integral_indicator (hmeas n)).symm
  rw [hrewrite]
  have ht := tendsto_integral_of_dominated_convergence (bound := f)
    (fun n ↦ hf.aestronglyMeasurable.indicator (hmeas n))
    hf
    (fun n ↦ Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ hf_nn _) _)]
      exact indicator_le_self' (fun _ _ ↦ hf_nn _) z)
    (by
      filter_upwards [ae_im_ne_zero] with z hzim
      have hpos : 0 < |z.im| := abs_pos.mpr hzim
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt |z.im|⁻¹
      filter_upwards [eventually_ge_atTop N] with n hn
      have hlt : ((n : ℝ) + 1)⁻¹ < |z.im| := by
        have h1 : |z.im|⁻¹ < (n : ℝ) + 1 :=
          hN.trans_le (le_trans (Nat.cast_le.mpr hn) (by linarith))
        rw [inv_lt_comm₀ (by positivity) hpos]
        exact h1
      have hnot : z ∉ {z : ℂ | |z.im| < ((n : ℝ) + 1)⁻¹} := by
        simp only [mem_ofPred_eq, not_lt]; exact hlt.le
      rw [indicator_of_notMem hnot])
  simpa using ht

/-- Classical Beurling kernel operator restricted to a measurable set `S`. -/
@[expose] noncomputable def semmesBeurlingKernelOp (ν : ℂ → ℂ) (S : Set ℂ) (z : ℂ) : ℂ :=
  -(Real.pi : ℂ)⁻¹ * ∫ w : ℂ, ((z - w) ^ 2)⁻¹ * S.indicator ν w

/-- Pointwise formula for `semmesBeurlingKernelOp`. -/
@[grind =]
lemma semmesBeurlingKernelOp_apply (ν : ℂ → ℂ) (S : Set ℂ) (z : ℂ) :
    semmesBeurlingKernelOp ν S z =
      -(Real.pi : ℂ)⁻¹ * ∫ w : ℂ, ((z - w) ^ 2)⁻¹ * S.indicator ν w := rfl

/-- Integrability of the separated Beurling kernel integrand. -/
theorem integrable_semmesBeurlingKernelOp_integrand {ν : ℂ → ℂ} {S : Set ℂ} (hSm : MeasurableSet S)
    (hν_int : Integrable ν volume) {z : ℂ} {d : ℝ} (hd : 0 < d)
    (hsep : ∀ w ∈ S, d ≤ ‖z - w‖) :
    Integrable (fun w : ℂ ↦ ((z - w) ^ 2)⁻¹ * S.indicator ν w) volume := by
  have hf := hν_int.indicator hSm
  refine (hf.norm.const_mul (d⁻¹ ^ 2)).mono'
    ((((measurable_const.sub measurable_id).pow_const 2).inv).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) (Eventually.of_forall fun w ↦ ?_)
  by_cases hw : w ∈ S
  · rw [norm_mul, norm_inv, norm_pow]
    have hle : d ≤ ‖z - w‖ := hsep w hw
    have hsq : d ^ 2 ≤ ‖z - w‖ ^ 2 := by gcongr
    have hinv : (‖z - w‖ ^ 2)⁻¹ ≤ d⁻¹ ^ 2 := by
      rw [inv_pow]; exact inv_anti₀ (by positivity) hsq
    exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
  · simp [hw]

/-- Lipschitz estimate for `semmesBeurlingKernelOp` away from `S`. -/
theorem norm_semmesBeurlingKernelOp_sub_le {ν : ℂ → ℂ} {S : Set ℂ} (hSm : MeasurableSet S)
    (hν_int : Integrable ν volume) {z₁ z₂ : ℂ} {d : ℝ} (hd : 0 < d)
    (hsep₁ : ∀ w ∈ S, d ≤ ‖z₁ - w‖) (hsep₂ : ∀ w ∈ S, d ≤ ‖z₂ - w‖) :
    ‖semmesBeurlingKernelOp ν S z₁ - semmesBeurlingKernelOp ν S z₂‖ ≤
      Real.pi⁻¹ * (2 / d ^ 3) * (∫ w : ℂ, ‖ν w‖) * ‖z₁ - z₂‖ := by
  have hi1 := integrable_semmesBeurlingKernelOp_integrand hSm hν_int hd hsep₁
  have hi2 := integrable_semmesBeurlingKernelOp_integrand hSm hν_int hd hsep₂
  have hdiff : semmesBeurlingKernelOp ν S z₁ - semmesBeurlingKernelOp ν S z₂ =
      -(Real.pi : ℂ)⁻¹ *
        ∫ w : ℂ, (((z₁ - w) ^ 2)⁻¹ - ((z₂ - w) ^ 2)⁻¹) * S.indicator ν w := by
    simp only [semmesBeurlingKernelOp, ← mul_sub, ← integral_sub hi1 hi2]
    congr 2; ext w; ring
  rw [hdiff, norm_mul, norm_neg, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hint_le : ‖∫ w : ℂ, (((z₁ - w) ^ 2)⁻¹ - ((z₂ - w) ^ 2)⁻¹) * S.indicator ν w‖ ≤
      (2 / d ^ 3) * ‖z₁ - z₂‖ * ∫ w : ℂ, ‖ν w‖ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hν_int.norm.const_mul _) (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw, norm_mul]
      have hlip := norm_inv_sq_sub_inv_sq_le hd (hsep₁ w hw) (hsep₂ w hw)
      have hsub_eq : (z₁ - w) - (z₂ - w) = z₁ - z₂ := by ring
      rw [hsub_eq] at hlip
      exact mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
    · rw [indicator_of_notMem hw, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) (norm_nonneg _)
  calc Real.pi⁻¹ * ‖∫ w : ℂ, (((z₁ - w) ^ 2)⁻¹ - ((z₂ - w) ^ 2)⁻¹) * S.indicator ν w‖
      ≤ Real.pi⁻¹ * ((2 / d ^ 3) * ‖z₁ - z₂‖ * ∫ w : ℂ, ‖ν w‖) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = Real.pi⁻¹ * (2 / d ^ 3) * (∫ w : ℂ, ‖ν w‖) * ‖z₁ - z₂‖ := by ring

/-- Continuity of `semmesBeurlingKernelOp` on sets separated from `S`. -/
theorem continuousOn_semmesBeurlingKernelOp {ν : ℂ → ℂ} {S U : Set ℂ} (hSm : MeasurableSet S)
    (hν_int : Integrable ν volume) {d : ℝ} (hd : 0 < d)
    (hsep : ∀ z ∈ U, ∀ w ∈ S, d ≤ ‖z - w‖) :
    ContinuousOn (semmesBeurlingKernelOp ν S) U := by
  set C : ℝ := Real.pi⁻¹ * (2 / d ^ 3) * ∫ w : ℂ, ‖ν w‖
  have hC_nn : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  refine ⟨ε / (C + 1), by positivity, fun z' hz' hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hbd := norm_semmesBeurlingKernelOp_sub_le hSm hν_int hd (hsep z' hz') (hsep z hz)
  calc ‖semmesBeurlingKernelOp ν S z' - semmesBeurlingKernelOp ν S z‖
      ≤ C * ‖z' - z‖ := hbd
    _ ≤ (C + 1) * ‖z' - z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
    _ = ε := by field_simp [(by linarith : C + 1 ≠ 0)]

end Helpers

/-! ### 2. Zero Averaged Jump of the Planar Cauchy–Pompeiu Transform Across `ℝ` -/

section CauchyPompeiuJump

/-- AM–GM horizontal line estimate for the product of off-axis Cauchy kernels: for every
`w : ℂ` and `ε > 0` with `ε ≠ |w.im|`,
`∫⁻ x : ℝ, 2ε / (‖x + iε - w‖ * ‖x - iε - w‖) ≤ π * 2ε / √|ε² - w.im²|`. -/
private lemma lintegral_inv_norm_prod_le (w : ℂ) {ε : ℝ} (hε : 0 < ε) (hne : ε ≠ |w.im|) :
    ∫⁻ x : ℝ, ENNReal.ofReal
      (2 * ε / (‖(x : ℂ) + (ε : ℂ) * I - w‖ * ‖(x : ℂ) - (ε : ℂ) * I - w‖)) ≤
      ENNReal.ofReal (Real.pi * (2 * ε / Real.sqrt |ε ^ 2 - w.im ^ 2|)) := by
  have h1ne : ε ≠ w.im := fun h ↦ by
    apply hne; rw [h, abs_of_pos (by linarith)]
  have h2ne : -ε ≠ w.im := fun h ↦ by
    apply hne; rw [← h, abs_neg, abs_of_pos hε]
  have hp1 : 0 < |ε - w.im| := abs_pos.mpr (sub_ne_zero.mpr h1ne)
  have hp2 : 0 < |ε + w.im| := by
    have : -ε - w.im ≠ 0 := sub_ne_zero.mpr h2ne
    have heq : |-ε - w.im| = |ε + w.im| := by
      rw [show -ε - w.im = -(ε + w.im) by ring, abs_neg]
    rw [← heq]; exact abs_pos.mpr this
  let t : ℝ := Real.sqrt (|ε - w.im| / |ε + w.im|)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hp1 hp2)
  have hI1 := integrable_and_integral_norm_sub_sq_inv w h1ne
  have hI2 := integrable_and_integral_norm_sub_sq_inv w h2ne
  have hmaj : ∀ x : ℝ,
      2 * ε / (‖(x : ℂ) + (ε : ℂ) * I - w‖ * ‖(x : ℂ) - (ε : ℂ) * I - w‖) ≤
        ε * (t * (‖(x : ℂ) + (ε : ℂ) * I - w‖ ^ 2)⁻¹ +
          t⁻¹ * (‖(x : ℂ) + ((-ε : ℝ) : ℂ) * I - w‖ ^ 2)⁻¹) := fun x ↦ by
    set a := ‖(x : ℂ) + (ε : ℂ) * I - w‖⁻¹
    set b := ‖(x : ℂ) - (ε : ℂ) * I - w‖⁻¹
    have hb_eq : ‖(x : ℂ) - (ε : ℂ) * I - w‖ = ‖(x : ℂ) + ((-ε : ℝ) : ℂ) * I - w‖ := by
      congr 1; simp [sub_eq_add_neg]
    have hLHS : 2 * ε / (‖(x : ℂ) + (ε : ℂ) * I - w‖ * ‖(x : ℂ) - (ε : ℂ) * I - w‖) =
        2 * ε * (a * b) := by
      simp only [a, b, div_eq_mul_inv, mul_inv]
    have hamgm : 2 * (a * b) ≤ t * a ^ 2 + t⁻¹ * b ^ 2 := by
      have hsq : 0 ≤ (t * a - b) ^ 2 := sq_nonneg _
      have hmul : 2 * t * (a * b) ≤ t ^ 2 * a ^ 2 + b ^ 2 := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hmul ht_pos.le
      calc 2 * (a * b) = (2 * t * (a * b)) / t := by field_simp [ht_pos.ne']
        _ ≤ (t ^ 2 * a ^ 2 + b ^ 2) / t := hdiv
        _ = t * a ^ 2 + t⁻¹ * b ^ 2 := by field_simp [ht_pos.ne']
    have ha2 : a ^ 2 = (‖(x : ℂ) + (ε : ℂ) * I - w‖ ^ 2)⁻¹ := by simp [a, inv_pow]
    have hb2 : b ^ 2 = (‖(x : ℂ) + ((-ε : ℝ) : ℂ) * I - w‖ ^ 2)⁻¹ := by
      rw [← hb_eq]; simp [b, inv_pow]
    rw [hLHS, ← ha2, ← hb2]
    nlinarith
  have hRHS_int : Integrable (fun x : ℝ ↦
      ε * (t * (‖(x : ℂ) + (ε : ℂ) * I - w‖ ^ 2)⁻¹ +
        t⁻¹ * (‖(x : ℂ) + ((-ε : ℝ) : ℂ) * I - w‖ ^ 2)⁻¹)) volume :=
    ((hI1.1.const_mul t).add (hI2.1.const_mul t⁻¹)).const_mul ε
  have hRHS_val : ∫ x : ℝ,
      ε * (t * (‖(x : ℂ) + (ε : ℂ) * I - w‖ ^ 2)⁻¹ +
        t⁻¹ * (‖(x : ℂ) + ((-ε : ℝ) : ℂ) * I - w‖ ^ 2)⁻¹) =
      Real.pi * (2 * ε / Real.sqrt |ε ^ 2 - w.im ^ 2|) := by
    rw [integral_const_mul, integral_add (hI1.1.const_mul t) (hI2.1.const_mul t⁻¹),
      integral_const_mul, integral_const_mul, hI1.2, hI2.2]
    have habs_eq : |-ε - w.im| = |ε + w.im| := by
      rw [show -ε - w.im = -(ε + w.im) by ring, abs_neg]
    rw [habs_eq]
    have ht_eq : t = Real.sqrt |ε - w.im| / Real.sqrt |ε + w.im| :=
      Real.sqrt_div (abs_nonneg _) _
    set s1 : ℝ := Real.sqrt |ε - w.im|
    set s2 : ℝ := Real.sqrt |ε + w.im|
    have hs1 : s1 ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
    have hs2 : s2 ≠ 0 := (Real.sqrt_pos.mpr hp2).ne'
    have hsq1 : |ε - w.im| = s1 ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
    have hsq2 : |ε + w.im| = s2 ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
    have hprod_sqrt : Real.sqrt |ε ^ 2 - w.im ^ 2| = s1 * s2 := by
      rw [← Real.sqrt_mul (abs_nonneg _), ← abs_mul]
      congr 2; ring
    have ht_s : t = s1 / s2 := ht_eq
    rw [hprod_sqrt, ht_s, hsq1, hsq2]
    field_simp [hs1, hs2]
    ring
  calc ∫⁻ x : ℝ, ENNReal.ofReal
        (2 * ε / (‖(x : ℂ) + (ε : ℂ) * I - w‖ * ‖(x : ℂ) - (ε : ℂ) * I - w‖))
      ≤ ∫⁻ x : ℝ, ENNReal.ofReal (ε * (t * (‖(x : ℂ) + (ε : ℂ) * I - w‖ ^ 2)⁻¹ +
          t⁻¹ * (‖(x : ℂ) + ((-ε : ℝ) : ℂ) * I - w‖ ^ 2)⁻¹)) :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hmaj x)
    _ = ENNReal.ofReal (∫ x : ℝ, ε * (t * (‖(x : ℂ) + (ε : ℂ) * I - w‖ ^ 2)⁻¹ +
          t⁻¹ * (‖(x : ℂ) + ((-ε : ℝ) : ℂ) * I - w‖ ^ 2)⁻¹)) :=
        (ofReal_integral_eq_lintegral_ofReal hRHS_int
          (Eventually.of_forall fun x ↦ by positivity)).symm
    _ = ENNReal.ofReal (Real.pi * (2 * ε / Real.sqrt |ε ^ 2 - w.im ^ 2|)) := by rw [hRHS_val]

/-- Uniform vertical average bound: `∫⁻ ε in [η, 2η], 2ε / √|ε² - r²| ≤ 4√3 η` for all `r ≥ 0`
and `η > 0`. -/
private lemma lintegral_eps_sqrt_bound (r η : ℝ) (hr : 0 ≤ r) (hη : 0 < η) :
    ∫⁻ ε in Icc η (2 * η), ENNReal.ofReal (2 * ε / Real.sqrt |ε ^ 2 - r ^ 2|) ≤
      ENNReal.ofReal (4 * Real.sqrt 3 * η) := by
  let g : ℝ → ℝ≥0∞ := fun ε ↦ ENNReal.ofReal (2 * ε / Real.sqrt |ε ^ 2 - r ^ 2|)
  have hgm : Measurable g := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (measurable_const.mul measurable_id).div
      (Real.continuous_sqrt.measurable.comp
        (continuous_abs.measurable.comp ((measurable_id.pow_const 2).sub measurable_const)))
  -- Split `Icc η (2η)` into left (`< r`) and right (`> r`), ignoring the null singleton `{r}`.
  have hsplit : ∫⁻ ε in Icc η (2 * η), g ε ≤
      (∫⁻ ε in Icc η (2 * η) ∩ Iio r, g ε) + (∫⁻ ε in Icc η (2 * η) ∩ Ioi r, g ε) := by
    have hae : (Icc η (2 * η) : Set ℝ) ≤ᵐ[volume]
        (Icc η (2 * η) ∩ Iio r) ∪ (Icc η (2 * η) ∩ Ioi r) := by
      have hdiff : ((Icc η (2 * η)) \ ((Icc η (2 * η) ∩ Iio r) ∪ (Icc η (2 * η) ∩ Ioi r))) ⊆
          {r} := by
        intro x ⟨hx, hnot⟩
        simp only [mem_union, mem_inter_iff, mem_Iio, mem_Ioi, not_or, not_and] at hnot
        have hle : ¬ x < r := hnot.1 hx
        have hge : ¬ r < x := hnot.2 hx
        exact mem_singleton_iff.mpr (le_antisymm (not_lt.mp hge) (not_lt.mp hle))
      exact ae_subset.mpr (measure_mono_null hdiff Real.volume_singleton)
    have hle_m : volume.restrict (Icc η (2 * η)) ≤
        volume.restrict (Icc η (2 * η) ∩ Iio r) + volume.restrict (Icc η (2 * η) ∩ Ioi r) :=
      (Measure.restrict_mono_ae hae).trans (Measure.restrict_union_le _ _)
    calc ∫⁻ ε in Icc η (2 * η), g ε
        ≤ ∫⁻ ε, g ε ∂(volume.restrict (Icc η (2 * η) ∩ Iio r) +
            volume.restrict (Icc η (2 * η) ∩ Ioi r)) := lintegral_mono' hle_m le_rfl
      _ = (∫⁻ ε in Icc η (2 * η) ∩ Iio r, g ε) + (∫⁻ ε in Icc η (2 * η) ∩ Ioi r, g ε) :=
          lintegral_add_measure _ _ _
  -- Left half: `Icc η (2η) ∩ Iio r`.
  have hleft : ∫⁻ ε in Icc η (2 * η) ∩ Iio r, g ε ≤ ENNReal.ofReal (2 * Real.sqrt 3 * η) := by
    by_cases hηr : r ≤ η
    · have hempty : Icc η (2 * η) ∩ Iio r = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_empty_iff_false, iff_false, not_and]
        intro ⟨hx, _⟩; linarith
      rw [hempty, setLIntegral_empty]; exact bot_le
    · push Not at hηr
      set b : ℝ := min (2 * η) r
      have hηb : η < b := lt_min (by linarith) hηr
      have hb_le : b ≤ r := min_le_right _ _
      have hb_le2 : b ≤ 2 * η := min_le_left _ _
      have hsub_ae : (Icc η (2 * η) ∩ Iio r : Set ℝ) ≤ᵐ[volume] Ico η b := by
        have hdiff : (Icc η (2 * η) ∩ Iio r) \ Ico η b ⊆ {2 * η} := by
          intro x ⟨⟨⟨hx1, hx2⟩, hxr⟩, hnot⟩
          simp only [mem_Ico, not_and, not_lt] at hnot
          have hge : b ≤ x := hnot hx1
          have : 2 * η ≤ x := by
            rw [mem_Iio] at hxr
            rcases min_cases (2 * η) r with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
          exact mem_singleton_iff.mpr (le_antisymm hx2 this)
        exact ae_subset.mpr (measure_mono_null hdiff Real.volume_singleton)
      let bn : ℕ → ℝ := fun n ↦ b - (b - η) / ((n : ℝ) + 2)
      have hbn_mono : Monotone bn := fun m n hmn ↦ by
        simp only [bn]
        have h1 : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by gcongr
        have h2 : (b - η) / ((n : ℝ) + 2) ≤ (b - η) / ((m : ℝ) + 2) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) h1
        linarith
      have hbn_ge : ∀ n : ℕ, η ≤ bn n := fun n ↦ by
        simp only [bn]
        have h1 : (b - η) / ((n : ℝ) + 2) ≤ b - η :=
          div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      have hbn_lt : ∀ n : ℕ, bn n < b := fun n ↦ by
        simp only [bn]
        have : 0 < (b - η) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
        linarith
      have hunion : Ico η b = ⋃ n : ℕ, Icc η (bn n) := by
        ext x; simp only [mem_Ico, mem_iUnion, mem_Icc]
        constructor
        · rintro ⟨hx1, hx2⟩
          obtain ⟨n, hn⟩ := exists_nat_gt ((b - η) / (b - x))
          refine ⟨n, hx1, ?_⟩
          have hbx : 0 < b - x := sub_pos.mpr hx2
          have h1 : (b - η) / (b - x) < (n : ℝ) + 2 := by linarith
          have h2 : (b - η) / ((n : ℝ) + 2) < b - x := by
            rw [div_lt_iff₀ (by positivity)]
            have h3 := (div_lt_iff₀ hbx).mp h1
            nlinarith
          simp only [bn]; linarith
        · rintro ⟨n, hx1, hx2⟩; exact ⟨hx1, hx2.trans_lt (hbn_lt n)⟩
      have hstep : ∀ n : ℕ, ∫⁻ ε in Icc η (bn n), g ε ≤ ENNReal.ofReal (2 * Real.sqrt 3 * η) := by
        intro n
        set c := bn n
        have hηc : η ≤ c := hbn_ge n
        have hcr : c < r := (hbn_lt n).trans_le hb_le
        let F : ℝ → ℝ := fun ε ↦ -2 * Real.sqrt (r ^ 2 - ε ^ 2)
        have hderiv : ∀ ε ∈ uIcc η c,
            HasDerivAt F (2 * ε / Real.sqrt (r ^ 2 - ε ^ 2)) ε := by
          intro ε hεm
          rw [uIcc_of_le hηc] at hεm
          have hpos : 0 < r ^ 2 - ε ^ 2 := by nlinarith [hεm.1, hεm.2]
          have hd1 : HasDerivAt (fun t : ℝ ↦ r ^ 2 - t ^ 2) (-(2 * ε)) ε := by
            have := (hasDerivAt_pow 2 ε).const_sub (r ^ 2)
            simpa [pow_one] using this
          have hd2 := (hd1.sqrt hpos.ne').const_mul (-2)
          convert hd2 using 1
          have hsne : Real.sqrt (r ^ 2 - ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          field_simp [hsne]
        have hcont : ContinuousOn (fun ε : ℝ ↦ 2 * ε / Real.sqrt (r ^ 2 - ε ^ 2)) (Icc η c) := by
          refine ContinuousOn.div (continuousOn_const.mul continuousOn_id)
            (Real.continuous_sqrt.comp_continuousOn
              (continuousOn_const.sub (continuousOn_id.pow 2))) (fun ε hεm ↦ ?_)
          have hpos : 0 < r ^ 2 - ε ^ 2 := by nlinarith [hεm.1, hεm.2]
          exact (Real.sqrt_pos.mpr hpos).ne'
        have hint : IntervalIntegrable (fun ε : ℝ ↦ 2 * ε / Real.sqrt (r ^ 2 - ε ^ 2))
            volume η c :=
          hcont.intervalIntegrable_of_Icc hηc
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
        have hftc_eq : ∫ ε in Icc η c, 2 * ε / Real.sqrt (r ^ 2 - ε ^ 2) =
            2 * (Real.sqrt (r ^ 2 - η ^ 2) - Real.sqrt (r ^ 2 - c ^ 2)) := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hηc, hftc]
          simp only [F]; ring
        have hcong : ∫⁻ ε in Icc η c, g ε =
            ∫⁻ ε in Icc η c, ENNReal.ofReal (2 * ε / Real.sqrt (r ^ 2 - ε ^ 2)) := by
          refine setLIntegral_congr_fun measurableSet_Icc fun ε hεm ↦ ?_
          have hneg : ε ^ 2 - r ^ 2 ≤ 0 := by nlinarith [hεm.1, hεm.2]
          simp only [g, abs_of_nonpos hneg, neg_sub]
        rw [hcong, ← ofReal_integral_eq_lintegral_ofReal
          (hcont.integrableOn_compact isCompact_Icc)
          (ae_restrict_of_forall_mem measurableSet_Icc fun ε hεm ↦ by
            have : 0 ≤ ε := hη.le.trans hεm.1; positivity),
          hftc_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        have hdiff_le : Real.sqrt (r ^ 2 - η ^ 2) - Real.sqrt (r ^ 2 - c ^ 2) ≤
            Real.sqrt (c ^ 2 - η ^ 2) := by
          have h := sqrt_sub_sqrt_le_sqrt_sub (a := r ^ 2 - c ^ 2) (b := r ^ 2 - η ^ 2)
            (by nlinarith) (by nlinarith)
          simpa [sub_sub_sub_cancel_left] using h
        have hc2 : c ^ 2 - η ^ 2 ≤ 3 * η ^ 2 := by
          have hc2η : c ≤ 2 * η := (hbn_lt n).le.trans hb_le2
          nlinarith
        have hsq3 : Real.sqrt (c ^ 2 - η ^ 2) ≤ Real.sqrt 3 * η := by
          calc Real.sqrt (c ^ 2 - η ^ 2) ≤ Real.sqrt (3 * η ^ 2) := Real.sqrt_le_sqrt hc2
            _ = Real.sqrt 3 * Real.sqrt (η ^ 2) := Real.sqrt_mul (by norm_num) _
            _ = Real.sqrt 3 * η := by rw [Real.sqrt_sq hη.le]
        linarith
      calc ∫⁻ ε in Icc η (2 * η) ∩ Iio r, g ε
          ≤ ∫⁻ ε in Ico η b, g ε := lintegral_mono' (Measure.restrict_mono_ae hsub_ae) le_rfl
        _ = ∫⁻ ε, (⋃ n : ℕ, Icc η (bn n)).indicator g ε := by
            rw [← lintegral_indicator measurableSet_Ico, hunion]
        _ = ∫⁻ ε, ⨆ n : ℕ, (Icc η (bn n)).indicator g ε := by
            congr 1; ext ε
            by_cases hmem : ε ∈ ⋃ n : ℕ, Icc η (bn n)
            · rw [indicator_of_mem hmem]
              obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
              refine le_antisymm ?_ (iSup_le fun n ↦ indicator_le_self _ g ε)
              exact le_iSup_of_le k (by rw [indicator_of_mem hk])
            · rw [indicator_of_notMem hmem]
              exact (le_antisymm (iSup_le fun n ↦ by
                rw [indicator_of_notMem (fun hn ↦ hmem (mem_iUnion.mpr ⟨n, hn⟩))]; exact bot_le)
                bot_le).symm
        _ = ⨆ n : ℕ, ∫⁻ ε, (Icc η (bn n)).indicator g ε := by
            refine lintegral_iSup (fun n ↦ hgm.indicator measurableSet_Icc) ?_
            intro m n hmn ε
            dsimp only
            by_cases hm : ε ∈ Icc η (bn m)
            · have hn : ε ∈ Icc η (bn n) := ⟨hm.1, hm.2.trans (hbn_mono hmn)⟩
              rw [indicator_of_mem hm, indicator_of_mem hn]
            · rw [indicator_of_notMem hm]; exact bot_le
        _ = ⨆ n : ℕ, ∫⁻ ε in Icc η (bn n), g ε := by
            congr 1; ext n; exact lintegral_indicator measurableSet_Icc g
        _ ≤ ENNReal.ofReal (2 * Real.sqrt 3 * η) := iSup_le hstep
  -- Right half: `Icc η (2η) ∩ Ioi r`.
  have hright : ∫⁻ ε in Icc η (2 * η) ∩ Ioi r, g ε ≤ ENNReal.ofReal (2 * Real.sqrt 3 * η) := by
    by_cases hr2 : 2 * η ≤ r
    · have hempty : Icc η (2 * η) ∩ Ioi r = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
        intro ⟨_, hx2⟩; linarith
      rw [hempty, setLIntegral_empty]; exact bot_le
    · push Not at hr2
      set a : ℝ := max η r
      have ha2 : a < 2 * η := max_lt (by linarith) hr2
      have hra : r ≤ a := le_max_right _ _
      have hηa : η ≤ a := le_max_left _ _
      have hsub_ae : (Icc η (2 * η) ∩ Ioi r : Set ℝ) ≤ᵐ[volume] Ioc a (2 * η) := by
        have hdiff : (Icc η (2 * η) ∩ Ioi r) \ Ioc a (2 * η) ⊆ {η} := by
          intro x ⟨⟨⟨hx1, hx2⟩, hxr⟩, hnot⟩
          simp only [mem_Ioc, not_and] at hnot
          rw [mem_Ioi] at hxr
          have hle : x ≤ a := by
            by_contra hlt; push Not at hlt; exact hnot hlt hx2
          rcases max_cases η r with ⟨hm, _⟩ | ⟨hm, _⟩
          · exact mem_singleton_iff.mpr (le_antisymm (by linarith) hx1)
          · exfalso; linarith
        exact ae_subset.mpr (measure_mono_null hdiff Real.volume_singleton)
      let an : ℕ → ℝ := fun n ↦ a + (2 * η - a) / ((n : ℝ) + 2)
      have han_anti : Antitone an := fun m n hmn ↦ by
        simp only [an]
        have h1 : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by gcongr
        have h2 : (2 * η - a) / ((n : ℝ) + 2) ≤ (2 * η - a) / ((m : ℝ) + 2) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) h1
        linarith
      have han_gt : ∀ n : ℕ, a < an n := fun n ↦ by
        simp only [an]
        have : 0 < (2 * η - a) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
        linarith
      have han_le : ∀ n : ℕ, an n ≤ 2 * η := fun n ↦ by
        simp only [an]
        have h1 : (2 * η - a) / ((n : ℝ) + 2) ≤ 2 * η - a :=
          div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      have hunion : Ioc a (2 * η) = ⋃ n : ℕ, Icc (an n) (2 * η) := by
        ext x; simp only [mem_Ioc, mem_iUnion, mem_Icc]
        constructor
        · rintro ⟨hx1, hx2⟩
          obtain ⟨n, hn⟩ := exists_nat_gt ((2 * η - a) / (x - a))
          refine ⟨n, ?_, hx2⟩
          have hxa : 0 < x - a := sub_pos.mpr hx1
          have h1 : (2 * η - a) / (x - a) < (n : ℝ) + 2 := by linarith
          have h2 : (2 * η - a) / ((n : ℝ) + 2) < x - a := by
            rw [div_lt_iff₀ (by positivity)]
            have h3 := (div_lt_iff₀ hxa).mp h1
            nlinarith
          simp only [an]; linarith
        · rintro ⟨n, hx1, hx2⟩; exact ⟨(han_gt n).trans_le hx1, hx2⟩
      have hstep : ∀ n : ℕ, ∫⁻ ε in Icc (an n) (2 * η), g ε ≤
          ENNReal.ofReal (2 * Real.sqrt 3 * η) := by
        intro n
        set c := an n
        have hrc : r < c := hra.trans_lt (han_gt n)
        have hηc : η ≤ c := hηa.trans (han_gt n).le
        have hc2η : c ≤ 2 * η := han_le n
        let F : ℝ → ℝ := fun ε ↦ 2 * Real.sqrt (ε ^ 2 - r ^ 2)
        have hderiv : ∀ ε ∈ uIcc c (2 * η),
            HasDerivAt F (2 * ε / Real.sqrt (ε ^ 2 - r ^ 2)) ε := by
          intro ε hεm
          rw [uIcc_of_le hc2η] at hεm
          have hpos : 0 < ε ^ 2 - r ^ 2 := by nlinarith [hεm.1, hεm.2]
          have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - r ^ 2) (2 * ε) ε := by
            have := (hasDerivAt_pow 2 ε).sub_const (r ^ 2)
            simpa [pow_one] using this
          have hd2 := (hd1.sqrt hpos.ne').const_mul 2
          convert hd2 using 1
          have hsne : Real.sqrt (ε ^ 2 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          field_simp [hsne]
        have hcont : ContinuousOn (fun ε : ℝ ↦ 2 * ε / Real.sqrt (ε ^ 2 - r ^ 2))
            (Icc c (2 * η)) := by
          refine ContinuousOn.div (continuousOn_const.mul continuousOn_id)
            (Real.continuous_sqrt.comp_continuousOn
              ((continuousOn_id.pow 2).sub continuousOn_const)) (fun ε hεm ↦ ?_)
          have hpos : 0 < ε ^ 2 - r ^ 2 := by nlinarith [hεm.1, hεm.2]
          exact (Real.sqrt_pos.mpr hpos).ne'
        have hint : IntervalIntegrable (fun ε : ℝ ↦ 2 * ε / Real.sqrt (ε ^ 2 - r ^ 2))
            volume c (2 * η) :=
          hcont.intervalIntegrable_of_Icc hc2η
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
        have hftc_eq : ∫ ε in Icc c (2 * η), 2 * ε / Real.sqrt (ε ^ 2 - r ^ 2) =
            2 * (Real.sqrt ((2 * η) ^ 2 - r ^ 2) - Real.sqrt (c ^ 2 - r ^ 2)) := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc2η, hftc]
          simp only [F]; ring
        have hcong : ∫⁻ ε in Icc c (2 * η), g ε =
            ∫⁻ ε in Icc c (2 * η), ENNReal.ofReal (2 * ε / Real.sqrt (ε ^ 2 - r ^ 2)) := by
          refine setLIntegral_congr_fun measurableSet_Icc fun ε hεm ↦ ?_
          have hnn : 0 ≤ ε ^ 2 - r ^ 2 := by nlinarith [hεm.1, hεm.2]
          simp only [g, abs_of_nonneg hnn]
        rw [hcong, ← ofReal_integral_eq_lintegral_ofReal
          (hcont.integrableOn_compact isCompact_Icc)
          (ae_restrict_of_forall_mem measurableSet_Icc fun ε hεm ↦ by
            have : 0 ≤ ε := (hη.le.trans hηc).trans hεm.1; positivity),
          hftc_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        have hdiff_le : Real.sqrt ((2 * η) ^ 2 - r ^ 2) - Real.sqrt (c ^ 2 - r ^ 2) ≤
            Real.sqrt ((2 * η) ^ 2 - c ^ 2) := by
          have h := sqrt_sub_sqrt_le_sqrt_sub (a := c ^ 2 - r ^ 2) (b := (2 * η) ^ 2 - r ^ 2)
            (by nlinarith) (by nlinarith)
          simpa [sub_sub_sub_cancel_right] using h
        have hc2 : (2 * η) ^ 2 - c ^ 2 ≤ 3 * η ^ 2 := by nlinarith
        have hsq3 : Real.sqrt ((2 * η) ^ 2 - c ^ 2) ≤ Real.sqrt 3 * η := by
          calc Real.sqrt ((2 * η) ^ 2 - c ^ 2) ≤ Real.sqrt (3 * η ^ 2) := Real.sqrt_le_sqrt hc2
            _ = Real.sqrt 3 * Real.sqrt (η ^ 2) := Real.sqrt_mul (by norm_num) _
            _ = Real.sqrt 3 * η := by rw [Real.sqrt_sq hη.le]
        linarith
      calc ∫⁻ ε in Icc η (2 * η) ∩ Ioi r, g ε
          ≤ ∫⁻ ε in Ioc a (2 * η), g ε := lintegral_mono' (Measure.restrict_mono_ae hsub_ae) le_rfl
        _ = ∫⁻ ε, (⋃ n : ℕ, Icc (an n) (2 * η)).indicator g ε := by
            rw [← lintegral_indicator measurableSet_Ioc, hunion]
        _ = ∫⁻ ε, ⨆ n : ℕ, (Icc (an n) (2 * η)).indicator g ε := by
            congr 1; ext ε
            by_cases hmem : ε ∈ ⋃ n : ℕ, Icc (an n) (2 * η)
            · rw [indicator_of_mem hmem]
              obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
              refine le_antisymm ?_ (iSup_le fun n ↦ indicator_le_self _ g ε)
              exact le_iSup_of_le k (by rw [indicator_of_mem hk])
            · rw [indicator_of_notMem hmem]
              exact (le_antisymm (iSup_le fun n ↦ by
                rw [indicator_of_notMem (fun hn ↦ hmem (mem_iUnion.mpr ⟨n, hn⟩))]; exact bot_le)
                bot_le).symm
        _ = ⨆ n : ℕ, ∫⁻ ε, (Icc (an n) (2 * η)).indicator g ε := by
            refine lintegral_iSup (fun n ↦ hgm.indicator measurableSet_Icc) ?_
            intro m n hmn ε
            dsimp only
            by_cases hm : ε ∈ Icc (an m) (2 * η)
            · have hn : ε ∈ Icc (an n) (2 * η) := ⟨(han_anti hmn).trans hm.1, hm.2⟩
              rw [indicator_of_mem hm, indicator_of_mem hn]
            · rw [indicator_of_notMem hm]; exact bot_le
        _ = ⨆ n : ℕ, ∫⁻ ε in Icc (an n) (2 * η), g ε := by
            congr 1; ext n; exact lintegral_indicator measurableSet_Icc g
        _ ≤ ENNReal.ofReal (2 * Real.sqrt 3 * η) := iSup_le hstep
  calc ∫⁻ ε in Icc η (2 * η), g ε
      ≤ (∫⁻ ε in Icc η (2 * η) ∩ Iio r, g ε) + (∫⁻ ε in Icc η (2 * η) ∩ Ioi r, g ε) := hsplit
    _ ≤ ENNReal.ofReal (2 * Real.sqrt 3 * η) + ENNReal.ofReal (2 * Real.sqrt 3 * η) :=
        add_le_add hleft hright
    _ = ENNReal.ofReal (4 * Real.sqrt 3 * η) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Far-field vertical average bound: when `4 * η ≤ r`,
`∫⁻ ε in [η, 2η], 2ε / √|ε² - r²| ≤ 8 η² / r`. -/
private lemma lintegral_eps_sqrt_far_bound {r η : ℝ} (hη : 0 < η) (hfar : 4 * η ≤ r) :
    ∫⁻ ε in Icc η (2 * η), ENNReal.ofReal (2 * ε / Real.sqrt |ε ^ 2 - r ^ 2|) ≤
      ENNReal.ofReal (8 * η ^ 2 / r) := by
  have hr_pos : 0 < r := by linarith
  have hpt : ∀ ε ∈ Icc η (2 * η),
      ENNReal.ofReal (2 * ε / Real.sqrt |ε ^ 2 - r ^ 2|) ≤ ENNReal.ofReal (8 * η / r) := by
    intro ε ⟨hε1, hε2⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : (r / 2) ^ 2 ≤ r ^ 2 - ε ^ 2 := by nlinarith
    have hneg : ε ^ 2 - r ^ 2 ≤ 0 := by nlinarith
    have hsqrt : r / 2 ≤ Real.sqrt |ε ^ 2 - r ^ 2| := by
      rw [abs_of_nonpos hneg, neg_sub]
      calc r / 2 = Real.sqrt ((r / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (r ^ 2 - ε ^ 2) := Real.sqrt_le_sqrt hsq
    calc 2 * ε / Real.sqrt |ε ^ 2 - r ^ 2|
        ≤ (4 * η) / (r / 2) := div_le_div₀ (by positivity) (by linarith) (by positivity) hsqrt
      _ = 8 * η / r := by field_simp [hr_pos.ne']; ring
  calc ∫⁻ ε in Icc η (2 * η), ENNReal.ofReal (2 * ε / Real.sqrt |ε ^ 2 - r ^ 2|)
      ≤ ∫⁻ _ in Icc η (2 * η), ENNReal.ofReal (8 * η / r) :=
        setLIntegral_mono' measurableSet_Icc hpt
    _ = ENNReal.ofReal (8 * η / r) * volume (Icc η (2 * η)) := setLIntegral_const _ _
    _ = ENNReal.ofReal (8 * η ^ 2 / r) := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- **Zero averaged jump of the planar Cauchy–Pompeiu transform across `ℝ`**: if `h ∈ L¹(volume)`
has `planarCauchyPompeiu h` continuous off `ℝ` and integrable Cauchy kernel at every `z₀ ∉ ℝ`,
then the vertical-averaged `L¹([-A, A])` jump of `planarCauchyPompeiu h` across `ℝ` tends to `0`
as `η → 0⁺`. -/
theorem tendsto_avg_jump_planarCauchyPompeiu {h : ℂ → ℂ} (hh : Integrable h volume)
    (hcont : ContinuousOn (planarCauchyPompeiu h) {z : ℂ | z.im ≠ 0})
    (hint : ∀ z₀ : ℂ, z₀.im ≠ 0 → Integrable (fun w : ℂ ↦ h w / (w - z₀)) volume) (A : ℝ) :
    Tendsto
      (fun η : ℝ ↦ η⁻¹ * ∫ ε in Icc η (2 * η), ∫ x in Icc (-A) A,
        ‖planarCauchyPompeiu h ((x : ℂ) + (ε : ℂ) * I) -
          planarCauchyPompeiu h ((x : ℂ) - (ε : ℂ) * I)‖)
      (𝓝[>] 0) (𝓝 0) := by
  let K : ℝ → ℝ → ℂ → ℝ≥0∞ := fun ε x w ↦
    ENNReal.ofReal (2 * ε / (‖(x : ℂ) + (ε : ℂ) * I - w‖ * ‖(x : ℂ) - (ε : ℂ) * I - w‖))
  have hKm_prod : Measurable (fun p : (ℝ × ℝ) × ℂ ↦ K p.1.1 p.1.2 p.2) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have h1 : Measurable (fun p : (ℝ × ℝ) × ℂ ↦ 2 * p.1.1) :=
      measurable_const.mul (measurable_fst.comp measurable_fst)
    have h2 : Measurable (fun p : (ℝ × ℝ) × ℂ ↦
        ‖(p.1.2 : ℂ) + (p.1.1 : ℂ) * I - p.2‖) :=
      (((Complex.continuous_ofReal.measurable.comp (measurable_snd.comp measurable_fst)).add
        ((Complex.continuous_ofReal.measurable.comp
          (measurable_fst.comp measurable_fst)).mul measurable_const)).sub
        measurable_snd).norm
    have h3 : Measurable (fun p : (ℝ × ℝ) × ℂ ↦
        ‖(p.1.2 : ℂ) - (p.1.1 : ℂ) * I - p.2‖) :=
      (((Complex.continuous_ofReal.measurable.comp (measurable_snd.comp measurable_fst)).sub
        ((Complex.continuous_ofReal.measurable.comp
          (measurable_fst.comp measurable_fst)).mul measurable_const)).sub
        measurable_snd).norm
    exact h1.div (h2.mul h3)
  have hjump_pt : ∀ (ε x : ℝ), 0 < ε →
      ENNReal.ofReal ‖planarCauchyPompeiu h ((x : ℂ) + (ε : ℂ) * I) -
        planarCauchyPompeiu h ((x : ℂ) - (ε : ℂ) * I)‖ ≤
        ENNReal.ofReal Real.pi⁻¹ * ∫⁻ w : ℂ, ‖h w‖ₑ * K ε x w := by
    intro ε x hε
    set z₁ : ℂ := (x : ℂ) + (ε : ℂ) * I
    set z₂ : ℂ := (x : ℂ) - (ε : ℂ) * I
    have hz₁_im : z₁.im ≠ 0 := by simp [z₁, hε.ne']
    have hz₂_im : z₂.im ≠ 0 := by simp [z₂, hε.ne']
    have hi1 := hint z₁ hz₁_im
    have hi2 := hint z₂ hz₂_im
    have hdiff : planarCauchyPompeiu h z₁ - planarCauchyPompeiu h z₂ =
        -(Real.pi : ℂ)⁻¹ * ∫ w : ℂ, (h w / (w - z₁) - h w / (w - z₂)) := by
      rw [planarCauchyPompeiu_apply, planarCauchyPompeiu_apply, ← mul_sub, ← integral_sub hi1 hi2]
    have hnorm_le : ‖planarCauchyPompeiu h z₁ - planarCauchyPompeiu h z₂‖ ≤
        Real.pi⁻¹ * ∫ w : ℂ, ‖h w / (w - z₁) - h w / (w - z₂)‖ := by
      rw [hdiff, norm_mul, norm_neg, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    calc ENNReal.ofReal ‖planarCauchyPompeiu h z₁ - planarCauchyPompeiu h z₂‖
        ≤ ENNReal.ofReal (Real.pi⁻¹ * ∫ w : ℂ, ‖h w / (w - z₁) - h w / (w - z₂)‖) :=
          ENNReal.ofReal_le_ofReal hnorm_le
      _ = ENNReal.ofReal Real.pi⁻¹ *
            ENNReal.ofReal (∫ w : ℂ, ‖h w / (w - z₁) - h w / (w - z₂)‖) :=
          ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal Real.pi⁻¹ * ∫⁻ w : ℂ, ‖h w / (w - z₁) - h w / (w - z₂)‖ₑ := by
          have hisub : Integrable (fun w : ℂ ↦ h w / (w - z₁) - h w / (w - z₂)) volume :=
            hi1.sub hi2
          rw [ofReal_integral_norm_eq_lintegral_eNorm hisub]
      _ ≤ ENNReal.ofReal Real.pi⁻¹ * ∫⁻ w : ℂ, ‖h w‖ₑ * K ε x w := by
          refine mul_le_mul_right ?_ _
          refine lintegral_mono_ae ?_
          have hne1 : ∀ᵐ w : ℂ ∂volume, w ≠ z₁ := by simp [ae_iff]
          have hne2 : ∀ᵐ w : ℂ ∂volume, w ≠ z₂ := by simp [ae_iff]
          filter_upwards [hne1, hne2] with w hw1 hw2
          have hd1 : w - z₁ ≠ 0 := sub_ne_zero.mpr hw1
          have hd2 : w - z₂ ≠ 0 := sub_ne_zero.mpr hw2
          have halg : h w / (w - z₁) - h w / (w - z₂) =
              h w * (2 * (ε : ℂ) * I) / ((w - z₁) * (w - z₂)) := by
            have hsub : z₁ - z₂ = 2 * (ε : ℂ) * I := by simp only [z₁, z₂]; ring
            field_simp [hd1, hd2]
            rw [show w - z₂ - (w - z₁) = z₁ - z₂ by ring, hsub]
            ring
          rw [← ofReal_norm, halg, norm_div, norm_mul, norm_mul, norm_mul,
            norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg hε.le, norm_sub_rev w z₁, norm_sub_rev w z₂,
            mul_div_assoc, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  have hbound : ∀ {δ η : ℝ}, 0 < δ → 0 < η → 4 * η ≤ δ →
      η⁻¹ * ∫ ε in Icc η (2 * η), ∫ x in Icc (-A) A,
          ‖planarCauchyPompeiu h ((x : ℂ) + (ε : ℂ) * I) -
            planarCauchyPompeiu h ((x : ℂ) - (ε : ℂ) * I)‖ ≤
        4 * Real.sqrt 3 * (∫ w in {w : ℂ | |w.im| < δ}, ‖h w‖) +
          (8 * η / δ) * (∫ w : ℂ, ‖h w‖) := by
    intro δ η hδ hη h4η
    let F : ℝ × ℝ → ℝ := fun p ↦
      ‖planarCauchyPompeiu h ((p.2 : ℂ) + (p.1 : ℂ) * I) -
        planarCauchyPompeiu h ((p.2 : ℂ) - (p.1 : ℂ) * I)‖
    have hF_cont : ContinuousOn F (Icc η (2 * η) ×ˢ Icc (-A) A) := by
      have hp1 : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 : ℂ) + (p.1 : ℂ) * I)
          (Icc η (2 * η) ×ˢ Icc (-A) A) :=
        ((Complex.continuous_ofReal.comp continuous_snd).add
          ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).continuousOn
      have hp2 : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 : ℂ) - (p.1 : ℂ) * I)
          (Icc η (2 * η) ×ˢ Icc (-A) A) :=
        ((Complex.continuous_ofReal.comp continuous_snd).sub
          ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).continuousOn
      have hm1 : MapsTo (fun p : ℝ × ℝ ↦ (p.2 : ℂ) + (p.1 : ℂ) * I)
          (Icc η (2 * η) ×ˢ Icc (-A) A) {z : ℂ | z.im ≠ 0} := fun p hp ↦ by
        simp only [mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im,
          mul_one, mul_zero, add_zero, zero_add]
        linarith [hp.1.1]
      have hm2 : MapsTo (fun p : ℝ × ℝ ↦ (p.2 : ℂ) - (p.1 : ℂ) * I)
          (Icc η (2 * η) ×ˢ Icc (-A) A) {z : ℂ | z.im ≠ 0} := fun p hp ↦ by
        simp only [mem_ofPred_eq, sub_im, ofReal_im, mul_im, ofReal_re, I_re, I_im,
          mul_one, mul_zero, add_zero, zero_sub, neg_ne_zero]
        linarith [hp.1.1]
      exact ((hcont.comp hp1 hm1).sub (hcont.comp hp2 hm2)).norm
    have hF_int : IntegrableOn F (Icc η (2 * η) ×ˢ Icc (-A) A) (volume.prod volume) :=
      hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hF_ofReal : ENNReal.ofReal
        (∫ ε in Icc η (2 * η), ∫ x in Icc (-A) A, F (ε, x)) =
        ∫⁻ ε in Icc η (2 * η), ∫⁻ x in Icc (-A) A, ENNReal.ofReal (F (ε, x)) := by
      rw [← setIntegral_prod F hF_int,
        ofReal_integral_eq_lintegral_ofReal hF_int (Eventually.of_forall fun _ ↦ norm_nonneg _),
        ← Measure.prod_restrict, lintegral_prod]
      exact (ENNReal.measurable_ofReal.comp_aemeasurable
        (by rw [Measure.prod_restrict]; exact hF_int.aestronglyMeasurable.aemeasurable))
    have hI_le : ENNReal.ofReal (∫ ε in Icc η (2 * η), ∫ x in Icc (-A) A, F (ε, x)) ≤
        ENNReal.ofReal Real.pi⁻¹ *
          ∫⁻ w : ℂ, ‖h w‖ₑ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w := by
      rw [hF_ofReal]
      calc ∫⁻ ε in Icc η (2 * η), ∫⁻ x in Icc (-A) A, ENNReal.ofReal (F (ε, x))
          ≤ ∫⁻ ε in Icc η (2 * η), ∫⁻ x in Icc (-A) A,
              (ENNReal.ofReal Real.pi⁻¹ * ∫⁻ w : ℂ, ‖h w‖ₑ * K ε x w) := by
            refine setLIntegral_mono' measurableSet_Icc fun ε hεm ↦ ?_
            refine setLIntegral_mono' measurableSet_Icc fun x _ ↦ ?_
            exact hjump_pt ε x (hη.trans_le hεm.1)
        _ = ENNReal.ofReal Real.pi⁻¹ *
              ∫⁻ ε in Icc η (2 * η), ∫⁻ x in Icc (-A) A, ∫⁻ w : ℂ, ‖h w‖ₑ * K ε x w := by
            simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ = ENNReal.ofReal Real.pi⁻¹ *
              ∫⁻ w : ℂ, ∫⁻ ε in Icc η (2 * η), ∫⁻ x in Icc (-A) A, ‖h w‖ₑ * K ε x w := by
            congr 1
            have hsw1 : ∀ ε : ℝ,
                ∫⁻ x in Icc (-A) A, ∫⁻ w : ℂ, ‖h w‖ₑ * K ε x w =
                  ∫⁻ w : ℂ, ∫⁻ x in Icc (-A) A, ‖h w‖ₑ * K ε x w := fun ε ↦ by
              refine lintegral_lintegral_swap ?_
              have hmK : Measurable (fun p : ℝ × ℂ ↦ K ε p.1 p.2) :=
                hKm_prod.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
              exact (hh.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
                Measure.quasiMeasurePreserving_snd).mul hmK.aemeasurable
            simp_rw [hsw1]
            refine lintegral_lintegral_swap ?_
            change AEMeasurable (fun p : ℝ × ℂ ↦ ∫⁻ x in Icc (-A) A, ‖h p.2‖ₑ * K p.1 x p.2) _
            refine AEMeasurable.lintegral_prod_right'
              (f := fun q : (ℝ × ℂ) × ℝ ↦ ‖h q.1.2‖ₑ * K q.1.1 q.2 q.1.2) ?_
            have hq1 : QuasiMeasurePreserving (fun p : (ℝ × ℂ) × ℝ ↦ p.1.2)
                (((volume.restrict (Icc η (2 * η))).prod volume).prod
                  (volume.restrict (Icc (-A) A))) volume :=
              Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst
            have hmK' : Measurable (fun p : (ℝ × ℂ) × ℝ ↦ K p.1.1 p.2 p.1.2) :=
              hKm_prod.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
                (measurable_snd.comp measurable_fst))
            exact (hh.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving hq1).mul
              hmK'.aemeasurable
        _ ≤ ENNReal.ofReal Real.pi⁻¹ *
              ∫⁻ w : ℂ, ‖h w‖ₑ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w := by
            gcongr with w
            calc ∫⁻ ε in Icc η (2 * η), ∫⁻ x in Icc (-A) A, ‖h w‖ₑ * K ε x w
                = ∫⁻ ε in Icc η (2 * η), ‖h w‖ₑ * ∫⁻ x in Icc (-A) A, K ε x w := by
                  congr 1; ext ε
                  exact lintegral_const_mul' _ _ (eNorm_lt_top.ne)
              _ = ‖h w‖ₑ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x in Icc (-A) A, K ε x w :=
                  lintegral_const_mul' _ _ (eNorm_lt_top.ne)
              _ ≤ ‖h w‖ₑ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w := by
                  gcongr with ε
                  exact Measure.restrict_le_self
    have hK_all : ∀ w : ℂ,
        ENNReal.ofReal Real.pi⁻¹ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w ≤
          ENNReal.ofReal (4 * Real.sqrt 3 * η) := fun w ↦ by
      have hε_ne : ∀ᵐ ε : ℝ ∂volume.restrict (Icc η (2 * η)), ε ≠ |w.im| :=
        ae_restrict_of_ae (by simp [ae_iff])
      have h1 : ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w ≤
          ∫⁻ ε in Icc η (2 * η),
            ENNReal.ofReal (Real.pi * (2 * ε / Real.sqrt |ε ^ 2 - w.im ^ 2|)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, hε_ne] with ε hεm hne
        exact lintegral_inv_norm_prod_le w (hη.trans_le hεm.1) hne
      have h2 : ∫⁻ ε in Icc η (2 * η),
            ENNReal.ofReal (Real.pi * (2 * ε / Real.sqrt |ε ^ 2 - w.im ^ 2|)) =
          ENNReal.ofReal Real.pi *
            ∫⁻ ε in Icc η (2 * η), ENNReal.ofReal (2 * ε / Real.sqrt |ε ^ 2 - |w.im| ^ 2|) := by
        simp_rw [sq_abs, ENNReal.ofReal_mul Real.pi_pos.le]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      calc ENNReal.ofReal Real.pi⁻¹ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w
          ≤ ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal Real.pi *
              ∫⁻ ε in Icc η (2 * η), ENNReal.ofReal (2 * ε / Real.sqrt |ε ^ 2 - |w.im| ^ 2|)) := by
            rw [← h2]; gcongr
        _ = ∫⁻ ε in Icc η (2 * η), ENNReal.ofReal (2 * ε / Real.sqrt |ε ^ 2 - |w.im| ^ 2|) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ Real.pi_pos.ne',
              ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (4 * Real.sqrt 3 * η) :=
            lintegral_eps_sqrt_bound |w.im| η (abs_nonneg _) hη
    have hK_far : ∀ w : ℂ, δ ≤ |w.im| →
        ENNReal.ofReal Real.pi⁻¹ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w ≤
          ENNReal.ofReal (8 * η ^ 2 / δ) := fun w hδw ↦ by
      have hε_ne : ∀ᵐ ε : ℝ ∂volume.restrict (Icc η (2 * η)), ε ≠ |w.im| :=
        ae_restrict_of_ae (by simp [ae_iff])
      have h1 : ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w ≤
          ∫⁻ ε in Icc η (2 * η),
            ENNReal.ofReal (Real.pi * (2 * ε / Real.sqrt |ε ^ 2 - w.im ^ 2|)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, hε_ne] with ε hεm hne
        exact lintegral_inv_norm_prod_le w (hη.trans_le hεm.1) hne
      have h2 : ∫⁻ ε in Icc η (2 * η),
            ENNReal.ofReal (Real.pi * (2 * ε / Real.sqrt |ε ^ 2 - w.im ^ 2|)) =
          ENNReal.ofReal Real.pi *
            ∫⁻ ε in Icc η (2 * η), ENNReal.ofReal (2 * ε / Real.sqrt |ε ^ 2 - |w.im| ^ 2|) := by
        simp_rw [sq_abs, ENNReal.ofReal_mul Real.pi_pos.le]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      calc ENNReal.ofReal Real.pi⁻¹ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w
          ≤ ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal Real.pi *
              ∫⁻ ε in Icc η (2 * η), ENNReal.ofReal (2 * ε / Real.sqrt |ε ^ 2 - |w.im| ^ 2|)) := by
            rw [← h2]; gcongr
        _ = ∫⁻ ε in Icc η (2 * η), ENNReal.ofReal (2 * ε / Real.sqrt |ε ^ 2 - |w.im| ^ 2|) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ Real.pi_pos.ne',
              ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (8 * η ^ 2 / |w.im|) :=
            lintegral_eps_sqrt_far_bound hη (h4η.trans hδw)
        _ ≤ ENNReal.ofReal (8 * η ^ 2 / δ) :=
            ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) hδ hδw)
    let S_near : Set ℂ := {w : ℂ | |w.im| < δ}
    have hS_meas : MeasurableSet S_near :=
      (continuous_abs.comp Complex.continuous_im).measurable measurableSet_Iio
    have hsplit_w :
        ENNReal.ofReal Real.pi⁻¹ *
            ∫⁻ w : ℂ, ‖h w‖ₑ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w ≤
          ENNReal.ofReal (4 * Real.sqrt 3 * η * ∫ w in S_near, ‖h w‖) +
            ENNReal.ofReal (8 * η ^ 2 / δ * ∫ w : ℂ, ‖h w‖) := by
      have hpull : ENNReal.ofReal Real.pi⁻¹ *
            ∫⁻ w : ℂ, ‖h w‖ₑ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w =
          ∫⁻ w : ℂ, ‖h w‖ₑ *
            (ENNReal.ofReal Real.pi⁻¹ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; ext w; ring
      rw [hpull, ← lintegral_add_compl _ hS_meas]
      refine add_le_add ?_ ?_
      · calc ∫⁻ w in S_near, ‖h w‖ₑ *
                (ENNReal.ofReal Real.pi⁻¹ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w)
            ≤ ∫⁻ w in S_near, ‖h w‖ₑ * ENNReal.ofReal (4 * Real.sqrt 3 * η) :=
              setLIntegral_mono' hS_meas fun w _ ↦ mul_le_mul_right (hK_all w) _
          _ = ENNReal.ofReal (4 * Real.sqrt 3 * η) * ∫⁻ w in S_near, ‖h w‖ₑ := by
              simp_rw [mul_comm (‖h _‖ₑ)]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal (4 * Real.sqrt 3 * η * ∫ w in S_near, ‖h w‖) := by
              rw [← ofReal_integral_norm_eq_lintegral_eNorm hh.integrableOn,
                ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.sqrt 3 * η)]
      · calc ∫⁻ w in S_nearᶜ, ‖h w‖ₑ *
                (ENNReal.ofReal Real.pi⁻¹ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w)
            ≤ ∫⁻ w in S_nearᶜ, ‖h w‖ₑ * ENNReal.ofReal (8 * η ^ 2 / δ) :=
              setLIntegral_mono' hS_meas.compl fun w hw ↦
                mul_le_mul_right (hK_far w (not_lt.mp hw)) _
          _ ≤ ∫⁻ w : ℂ, ‖h w‖ₑ * ENNReal.ofReal (8 * η ^ 2 / δ) :=
              setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (8 * η ^ 2 / δ) * ∫⁻ w : ℂ, ‖h w‖ₑ := by
              simp_rw [mul_comm (‖h _‖ₑ)]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal (8 * η ^ 2 / δ * ∫ w : ℂ, ‖h w‖) := by
              rw [← ofReal_integral_norm_eq_lintegral_eNorm hh,
                ← ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * η ^ 2 / δ)]
    have hcomb := hI_le.trans hsplit_w
    rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))] at hcomb
    have hreal : ∫ ε in Icc η (2 * η), ∫ x in Icc (-A) A, F (ε, x) ≤
        4 * Real.sqrt 3 * η * (∫ w in S_near, ‖h w‖) + (8 * η ^ 2 / δ) * (∫ w : ℂ, ‖h w‖) := by
      have hnn_r : 0 ≤ 4 * Real.sqrt 3 * η * (∫ w in S_near, ‖h w‖) +
          (8 * η ^ 2 / δ) * (∫ w : ℂ, ‖h w‖) :=
        add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))
          (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))
      exact (ENNReal.ofReal_le_ofReal_iff hnn_r).mp hcomb
    calc η⁻¹ * ∫ ε in Icc η (2 * η), ∫ x in Icc (-A) A, F (ε, x)
        ≤ η⁻¹ * (4 * Real.sqrt 3 * η * (∫ w in S_near, ‖h w‖) +
            (8 * η ^ 2 / δ) * (∫ w : ℂ, ‖h w‖)) :=
          mul_le_mul_of_nonneg_left hreal (by positivity)
      _ = 4 * Real.sqrt 3 * (∫ w in S_near, ‖h w‖) + (8 * η / δ) * (∫ w : ℂ, ‖h w‖) := by
          field_simp [hη.ne']
  rw [Metric.tendsto_nhds]
  intro ε₀ hε₀
  have hdec := tendsto_setIntegral_im_lt_zero hh.norm (fun _ ↦ norm_nonneg _)
  have hdec_mul : Tendsto (fun n : ℕ ↦ 4 * Real.sqrt 3 *
      ∫ w in {w : ℂ | |w.im| < ((n : ℝ) + 1)⁻¹}, ‖h w‖) atTop (𝓝 0) := by
    simpa using hdec.const_mul (4 * Real.sqrt 3)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdec_mul) (ε₀ / 2) (half_pos hε₀)
  set δ : ℝ := ((N : ℝ) + 1)⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hnear : 4 * Real.sqrt 3 * ∫ w in {w : ℂ | |w.im| < δ}, ‖h w‖ < ε₀ / 2 := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))] at h
    exact h
  set M : ℝ := ∫ w : ℂ, ‖h w‖
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  set η₀ : ℝ := min (δ / 4) (ε₀ * δ / (16 * (M + 1)))
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hη₀_pos] with η ⟨hη_pos, hη_lt⟩
  have h4η : 4 * η ≤ δ := by
    have := hη_lt.le.trans (min_le_left _ _)
    linarith
  have hfar : (8 * η / δ) * M < ε₀ / 2 := by
    have hlt2 : η < ε₀ * δ / (16 * (M + 1)) := hη_lt.trans_le (min_le_right _ _)
    have h1 : 8 * η / δ < ε₀ / (2 * (M + 1)) := by
      have : 8 * η < ε₀ * δ / (2 * (M + 1)) := by
        have h16 : 16 * (M + 1) = 8 * (2 * (M + 1)) := by ring
        rw [h16] at hlt2
        have hpos : 0 < 2 * (M + 1) := by linarith
        rw [lt_div_iff₀ (by positivity)] at hlt2
        rw [lt_div_iff₀ hpos]
        nlinarith
      rw [div_lt_iff₀ hδ_pos]
      have : ε₀ / (2 * (M + 1)) * δ = ε₀ * δ / (2 * (M + 1)) := by ring
      linarith
    calc (8 * η / δ) * M ≤ (8 * η / δ) * (M + 1) := by
          nlinarith [div_nonneg (by linarith : 0 ≤ 8 * η) hδ_pos.le]
      _ < (ε₀ / (2 * (M + 1))) * (M + 1) := mul_lt_mul_of_pos_right h1 (by linarith)
      _ = ε₀ / 2 := by field_simp [(by linarith : M + 1 ≠ 0)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _))]
  exact (hbound hδ_pos hη_pos h4η).trans_lt (by linarith)

end CauchyPompeiuJump

end Complex
