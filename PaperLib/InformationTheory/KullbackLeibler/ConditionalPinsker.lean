module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import PaperLib.InformationTheory.KullbackLeibler.SubSigma

/-!
# Conditional Pinsker Inequality and Georgii's Sub-σ-Algebra Approximation Lemma

Sub-σ-algebra conditional Pinsker inequality and telescoping $L^1$-density approximation along
monotone filtrations of sub-σ-algebras (Georgii's Lemma 7.5), built directly on
`Mathlib.InformationTheory.KullbackLeibler` and
`PaperLib.InformationTheory.KullbackLeibler.SubSigma`.

Given finite measures `ν, μ` on `(α, m₀)` and nested sub-σ-algebras `m₁ ≤ m₂ ≤ m₀`, the trimmed
Radon–Nikodym densities `fᵢ = trimDensity hmᵢ ν μ = d(ν|_{mᵢ})/d(μ|_{mᵢ})` satisfy the tower
property `μ[f₂ | m₁] =ᵐ[μ] f₁`, support domination (`f₁ = 0 → f₂ = 0` `μ`-a.e.), and the exact
relative-entropy difference identity
`(klDiv (ν.trim hm₂) (μ.trim hm₂)).toReal - (klDiv (ν.trim hm₁) (μ.trim hm₁)).toReal =
  ∫ x, f₁ x * klFun (f₂ x / f₁ x) ∂μ`.
Combining this with the sharp scalar inequality `3 * (u - 1) ^ 2 ≤ (2 * u + 4) * klFun u` (`u ≥ 0`)
and Cauchy–Schwarz yields the conditional Pinsker inequality, which telescopes along any finite
monotone chain `m : Fin (k + 1) → MeasurableSpace α` to give Georgii's quantitative
$L^1$-approximation and uniform bounded test-function bounds.

## Main declarations

* Scalar inequality: `InformationTheory.three_mul_sq_sub_one_le_klFun`,
  `InformationTheory.three_mul_sq_sub_one_eq_klFun_iff`,
  `InformationTheory.three_mul_sq_sub_le_perspective_klFun`.
* Trimmed density API: `InformationTheory.trimDensity`, `InformationTheory.trimDensity_def`,
  `InformationTheory.trimDensity_apply`, `InformationTheory.trimDensity_nonneg`,
  `InformationTheory.measurable_trimDensity_trim`,
  `InformationTheory.stronglyMeasurable_trimDensity_trim`,
  `InformationTheory.measurable_trimDensity`, `InformationTheory.stronglyMeasurable_trimDensity`,
  `InformationTheory.trimDensity_le_refl`, `InformationTheory.trimDensity_self`,
  `InformationTheory.integrable_trimDensity_trim`, `InformationTheory.integrable_trimDensity`,
  `InformationTheory.setIntegral_trimDensity`, `InformationTheory.integral_trimDensity`,
  `InformationTheory.integral_trimDensity_eq_one`,
  `InformationTheory.integrable_mul_trimDensity_iff`, `InformationTheory.integral_mul_trimDensity`.
* Tower & support: `InformationTheory.absolutelyContinuous_trim_of_le`,
  `InformationTheory.klDiv_trim_ne_top_of_le`, `InformationTheory.condExp_trimDensity`,
  `InformationTheory.ae_trimDensity_eq_zero_of_le`.
* Relative entropy difference identity: `InformationTheory.integrable_trimDensity_mul_klFun_div`,
  `InformationTheory.toReal_klDiv_trim_sub_toReal_klDiv_trim`,
  `InformationTheory.klDiv_trim_eq_add_lintegral_klFun`,
  `InformationTheory.klDiv_trim_eq_iff_trimDensity_ae_eq`.
* Conditional Pinsker inequality: `InformationTheory.sq_integral_abs_trimDensity_sub_le_mul`,
  `InformationTheory.sq_integral_abs_trimDensity_sub_le`.
* Telescoping & Georgii's Lemma 7.5:
  `InformationTheory.sum_sq_integral_abs_trimDensity_sub_le_mul`,
  `InformationTheory.sum_sq_integral_abs_trimDensity_sub_le`,
  `InformationTheory.sum_sq_integral_abs_trimDensity_sub_le_klDiv`,
  `InformationTheory.exists_integral_abs_trimDensity_sub_le_sqrt`,
  `InformationTheory.exists_integral_abs_trimDensity_sub_le_sqrt_klDiv`,
  `InformationTheory.abs_integral_sub_integral_mul_trimDensity_le`,
  `InformationTheory.exists_forall_abs_integral_sub_le_sqrt_klDiv`.
* Witnesses: `InformationTheory.conditionalPinsker_eq_zero_self`,
  `InformationTheory.exists_boolProd_conditionalPinsker_strict_pos`.
-/

public section

open MeasureTheory Real Filter Set Function
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Scalar Kullback–Csiszár–Georgii inequality -/

section ScalarBound

private noncomputable def pinskerGap (u : ℝ) : ℝ :=
  klFun u - (3 / 2) * (u - 4 + 9 * (u + 2)⁻¹)

private noncomputable def pinskerGapDeriv (u : ℝ) : ℝ :=
  log u - (3 / 2) * (1 - 9 * ((u + 2) ^ 2)⁻¹)

private lemma hasDerivAt_pinskerGap {u : ℝ} (hu0 : u ≠ 0) (hu2 : u + 2 ≠ 0) :
    HasDerivAt pinskerGap (pinskerGapDeriv u) u := by
  have hinv := ((hasDerivAt_id u).add_const (2 : ℝ)).fun_inv hu2
  have hinner := ((hasDerivAt_id u).sub_const (4 : ℝ)).fun_add (hinv.const_mul (9 : ℝ))
  exact ((hasDerivAt_klFun hu0).fun_sub (hinner.const_mul (3 / 2 : ℝ))).congr_deriv
    (by dsimp only [pinskerGapDeriv, id_eq]; ring)

private lemma hasDerivAt_pinskerGapDeriv {u : ℝ} (hu0 : u ≠ 0) (hu2 : u + 2 ≠ 0) :
    HasDerivAt pinskerGapDeriv ((u - 1) ^ 2 * (u + 8) / (u * (u + 2) ^ 3)) u := by
  have hsq : HasDerivAt (fun x : ℝ ↦ (x + 2) ^ 2) (2 * (u + 2)) u := by
    simpa [pow_one] using ((hasDerivAt_id u).add_const (2 : ℝ)).fun_pow 2
  have hsub := ((hasDerivAt_const u (1 : ℝ)).fun_sub
    ((hsq.fun_inv (pow_ne_zero 2 hu2)).const_mul (9 : ℝ))).const_mul (3 / 2 : ℝ)
  exact ((hasDerivAt_log hu0).fun_sub hsub).congr_deriv (by field_simp [hu0, hu2]; ring)

private lemma three_mul_sq_sub_one_lt_klFun {u : ℝ} (hu : 0 ≤ u) (hne : u ≠ 1) :
    3 * (u - 1) ^ 2 < (2 * u + 4) * klFun u := by
  have hgap : 0 < pinskerGap u := by
    rcases eq_or_lt_of_le hu with rfl | hpos
    · norm_num [pinskerGap, klFun_zero]
    have hd1 : pinskerGapDeriv 1 = 0 := by norm_num [pinskerGapDeriv]
    have h1 : pinskerGap 1 = 0 := by norm_num [pinskerGap, klFun_one]
    have hdc : ContinuousOn pinskerGapDeriv (Ioi 0) := fun x hx ↦
      (hasDerivAt_pinskerGapDeriv hx.ne'
        (by linarith [mem_Ioi.mp hx])).continuousAt.continuousWithinAt
    have hgc : ContinuousOn pinskerGap (Ioi 0) := fun x hx ↦
      (hasDerivAt_pinskerGap hx.ne'
        (by linarith [mem_Ioi.mp hx])).continuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdm : StrictMonoOn pinskerGapDeriv (Ioc 0 1) :=
        strictMonoOn_of_deriv_pos (convex_Ioc 0 1) (hdc.mono Ioc_subset_Ioi_self) fun x hx ↦ by
          rw [interior_Ioc] at hx; have hx0 := hx.1
          have hsq : 0 < (x - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne)
          rw [(hasDerivAt_pinskerGapDeriv hx0.ne' (by linarith)).deriv]; positivity
      have ha : StrictAntiOn pinskerGap (Ioc 0 1) :=
        strictAntiOn_of_deriv_neg (convex_Ioc 0 1) (hgc.mono Ioc_subset_Ioi_self) fun x hx ↦ by
          rw [interior_Ioc] at hx; have hx0 := hx.1
          rw [(hasDerivAt_pinskerGap hx0.ne' (by linarith)).deriv, ← hd1]
          exact hdm ⟨hx0, hx.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hx.2
      exact h1 ▸ ha ⟨hpos, hlt.le⟩ ⟨zero_lt_one, le_rfl⟩ hlt
    · have hdm : StrictMonoOn pinskerGapDeriv (Ici 1) :=
        strictMonoOn_of_deriv_pos (convex_Ici 1)
          (hdc.mono (Ici_subset_Ioi.mpr zero_lt_one)) fun x hx ↦ by
          rw [interior_Ici] at hx; have hx1 := mem_Ioi.mp hx
          have hsq : 0 < (x - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx1.ne')
          rw [(hasDerivAt_pinskerGapDeriv (by linarith) (by linarith)).deriv]; positivity
      have hm : StrictMonoOn pinskerGap (Ici 1) :=
        strictMonoOn_of_deriv_pos (convex_Ici 1)
          (hgc.mono (Ici_subset_Ioi.mpr zero_lt_one)) fun x hx ↦ by
          rw [interior_Ici] at hx; have hx1 := mem_Ioi.mp hx
          rw [(hasDerivAt_pinskerGap (by linarith) (by linarith)).deriv, ← hd1]
          exact hdm le_rfl hx1.le hx1
      exact h1 ▸ hm le_rfl hgt.le hgt
  have hu2 : u + 2 ≠ 0 := by linarith
  have heq : pinskerGap u = klFun u - 3 * (u - 1) ^ 2 / (2 * u + 4) := by
    dsimp only [pinskerGap]; have h2 : (2 * u + 4 : ℝ) ≠ 0 := by linarith
    field_simp [hu2, h2]; ring
  rw [heq, sub_pos, div_lt_iff₀ (by linarith : 0 < 2 * u + 4)] at hgap
  linarith

/-- **Scalar Kullback–Csiszár–Georgii elementary inequality**: for all `u ≥ 0`,
`3 * (u - 1) ^ 2 ≤ (2 * u + 4) * klFun u`, where `klFun u = u * log u + 1 - u`. -/
theorem three_mul_sq_sub_one_le_klFun {u : ℝ} (hu : 0 ≤ u) :
    3 * (u - 1) ^ 2 ≤ (2 * u + 4) * klFun u := by
  by_cases h1 : u = 1
  · simp [h1, klFun_one]
  · exact (three_mul_sq_sub_one_lt_klFun hu h1).le

/-- **Equality criterion for the scalar Pinsker inequality**: for `u ≥ 0`,
`3 * (u - 1) ^ 2 = (2 * u + 4) * klFun u` if and only if `u = 1`. -/
theorem three_mul_sq_sub_one_eq_klFun_iff {u : ℝ} (hu : 0 ≤ u) :
    3 * (u - 1) ^ 2 = (2 * u + 4) * klFun u ↔ u = 1 :=
  ⟨fun heq ↦ by_contra fun hne ↦ (three_mul_sq_sub_one_lt_klFun hu hne).ne heq,
    fun h1 ↦ by simp [h1, klFun_one]⟩

/-- **Homogeneous perspective form of the scalar Pinsker inequality**: for `a, b ≥ 0` with
`b = 0 → a = 0`, `3 * (a - b) ^ 2 ≤ (2 * a + 4 * b) * (b * klFun (a / b))`. -/
theorem three_mul_sq_sub_le_perspective_klFun {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h0 : b = 0 → a = 0) :
    3 * (a - b) ^ 2 ≤ (2 * a + 4 * b) * (b * klFun (a / b)) := by
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · simp [h0 rfl]
  have h := mul_le_mul_of_nonneg_left (three_mul_sq_sub_one_le_klFun (div_nonneg ha hb))
    (sq_nonneg b)
  have hne : b ≠ 0 := hbpos.ne'
  have hlhs : b ^ 2 * (3 * (a / b - 1) ^ 2) = 3 * (a - b) ^ 2 := by field_simp [hne]
  have hrhs : b ^ 2 * ((2 * (a / b) + 4) * klFun (a / b)) =
      (2 * a + 4 * b) * (b * klFun (a / b)) := by field_simp [hne]
  linarith

end ScalarBound

/-! ### Elementary Cauchy–Schwarz helper via quadratic discriminant -/

private lemma sq_integral_le_mul_of_sq_le_ae {α : Type*} {m₀ : MeasurableSpace α}
    {μ : @Measure α m₀} {w u v : α → ℝ}
    (hw : Integrable w μ) (hu : Integrable u μ) (hv : Integrable v μ)
    (hu_nn : ∀ᵐ x ∂μ, 0 ≤ u x) (hv_nn : ∀ᵐ x ∂μ, 0 ≤ v x)
    (hsq : ∀ᵐ x ∂μ, (w x) ^ 2 ≤ u x * v x) :
    (∫ x, w x ∂μ) ^ 2 ≤ (∫ x, u x ∂μ) * (∫ x, v x ∂μ) := by
  have hdisc : discrim (∫ x, u x ∂μ) (-2 * ∫ x, w x ∂μ) (∫ x, v x ∂μ) ≤ 0 := by
    refine discrim_le_zero fun t ↦ ?_
    have hpt : ∀ᵐ x ∂μ, 0 ≤ (t * t) * u x + (-2 * t) * w x + v x := by
      filter_upwards [hu_nn, hv_nn, hsq] with x hux hvx hx
      rcases eq_or_lt_of_le hux with h0 | hpos
      · have hw0 : w x = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by rw [← h0, zero_mul] at hx; exact hx) (sq_nonneg _))
        simp [← h0, hw0, hvx]
      · exact nonneg_of_mul_nonneg_right
          (show 0 ≤ u x * ((t * t) * u x + (-2 * t) * w x + v x) by
            nlinarith [sq_nonneg (t * u x - w x)]) hpos
    have h1 : Integrable (fun x ↦ (t * t) * u x) μ := hu.const_mul (t * t)
    have h2 : Integrable (fun x ↦ (-2 * t) * w x) μ := hw.const_mul (-2 * t)
    have h12 : Integrable (fun x ↦ (t * t) * u x + (-2 * t) * w x) μ := h1.add h2
    have hint := integral_nonneg_of_ae hpt
    rw [integral_add h12 hv, integral_add h1 h2, integral_const_mul, integral_const_mul] at hint
    linarith
  rw [discrim] at hdisc; linarith

/-! ### Trimmed Radon–Nikodym density API -/

section TrimDensity

variable {α : Type*} {m₀ : MeasurableSpace α}

/-- The real-valued Radon–Nikodym density `d(ν|_m)/d(μ|_m)` of `ν` with respect to `μ` on a
sub-σ-algebra `m ≤ m₀`. -/
noncomputable def trimDensity {m : MeasurableSpace α} (hm : m ≤ m₀) (ν μ : @Measure α m₀) :
    α → ℝ :=
  fun x ↦ ((@Measure.rnDeriv α m (ν.trim hm) (μ.trim hm)) x).toReal

/-- Definitional unfolding of `trimDensity`. -/
theorem trimDensity_def {m : MeasurableSpace α} (hm : m ≤ m₀) (ν μ : @Measure α m₀) :
    trimDensity hm ν μ = fun x ↦ ((@Measure.rnDeriv α m (ν.trim hm) (μ.trim hm)) x).toReal := by
  rfl

@[simp, grind =]
theorem trimDensity_apply {m : MeasurableSpace α} (hm : m ≤ m₀) (ν μ : @Measure α m₀) (x : α) :
    trimDensity hm ν μ x = ((@Measure.rnDeriv α m (ν.trim hm) (μ.trim hm)) x).toReal := by
  rfl

/-- `trimDensity` is nonnegative everywhere. -/
theorem trimDensity_nonneg {m : MeasurableSpace α} (hm : m ≤ m₀) (ν μ : @Measure α m₀) (x : α) :
    0 ≤ trimDensity hm ν μ x := ENNReal.toReal_nonneg

/-- `trimDensity hm ν μ` is measurable with respect to the sub-σ-algebra `m`. -/
theorem measurable_trimDensity_trim {m : MeasurableSpace α} (hm : m ≤ m₀) (ν μ : @Measure α m₀) :
    @Measurable α ℝ m _ (trimDensity hm ν μ) :=
  (@Measure.measurable_rnDeriv α m (ν.trim hm) (μ.trim hm)).ennreal_toReal

/-- `trimDensity hm ν μ` is strongly measurable with respect to `m`. -/
theorem stronglyMeasurable_trimDensity_trim {m : MeasurableSpace α} (hm : m ≤ m₀)
    (ν μ : @Measure α m₀) : StronglyMeasurable[m] (trimDensity hm ν μ) :=
  (measurable_trimDensity_trim hm ν μ).stronglyMeasurable

/-- `trimDensity hm ν μ` is measurable with respect to the ambient σ-algebra `m₀`. -/
theorem measurable_trimDensity {m : MeasurableSpace α} (hm : m ≤ m₀) (ν μ : @Measure α m₀) :
    @Measurable α ℝ m₀ _ (trimDensity hm ν μ) :=
  (measurable_trimDensity_trim hm ν μ).mono hm le_rfl

/-- `trimDensity hm ν μ` is strongly measurable with respect to `m₀`. -/
theorem stronglyMeasurable_trimDensity {m : MeasurableSpace α} (hm : m ≤ m₀)
    (ν μ : @Measure α m₀) : StronglyMeasurable[m₀] (trimDensity hm ν μ) :=
  (measurable_trimDensity hm ν μ).stronglyMeasurable

/-- On the full σ-algebra `m₀`, `trimDensity le_rfl ν μ` agrees with `(ν.rnDeriv μ ·).toReal`. -/
theorem trimDensity_le_refl (ν μ : @Measure α m₀) (x : α) :
    trimDensity (le_refl m₀) ν μ x = (ν.rnDeriv μ x).toReal := by
  simp only [trimDensity_apply, trim_eq_self]

/-- The trimmed density of a finite measure with respect to itself is `1` almost everywhere. -/
theorem trimDensity_self {m : MeasurableSpace α} (hm : m ≤ m₀) (μ : @Measure α m₀)
    [IsFiniteMeasure μ] : trimDensity hm μ μ =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
  have hfin : @IsFiniteMeasure α m (μ.trim hm) := isFiniteMeasure_trim hm
  refine ae_of_ae_trim hm ?_
  filter_upwards [@Measure.rnDeriv_self α m (μ.trim hm) hfin.toSigmaFinite] with x hx
  simp [trimDensity_apply, hx]

/-- `trimDensity hm ν μ` is integrable with respect to `μ.trim hm`. -/
theorem integrable_trimDensity_trim {m : MeasurableSpace α} (hm : m ≤ m₀) (ν μ : @Measure α m₀)
    [IsFiniteMeasure ν] : Integrable (trimDensity hm ν μ) (μ.trim hm) := by
  have _ : @IsFiniteMeasure α m (ν.trim hm) := isFiniteMeasure_trim hm
  exact @Measure.integrable_toReal_rnDeriv α m (ν.trim hm) (μ.trim hm) _

/-- `trimDensity hm ν μ` is integrable with respect to `μ`. -/
theorem integrable_trimDensity {m : MeasurableSpace α} (hm : m ≤ m₀) (ν μ : @Measure α m₀)
    [IsFiniteMeasure ν] : Integrable (trimDensity hm ν μ) μ :=
  integrable_of_integrable_trim hm (integrable_trimDensity_trim hm ν μ)

/-- Set integral of `trimDensity hm ν μ` over an `m`-measurable set `s` equals `ν.real s`. -/
theorem setIntegral_trimDensity {m : MeasurableSpace α} (hm : m ≤ m₀) {ν μ : @Measure α m₀}
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (hνμ : ν.trim hm ≪ μ.trim hm)
    {s : Set α} (hs : MeasurableSet[m] s) :
    ∫ x in s, trimDensity hm ν μ x ∂μ = ν.real s := by
  have _ : @IsFiniteMeasure α m (ν.trim hm) := isFiniteMeasure_trim hm
  have _ : @IsFiniteMeasure α m (μ.trim hm) := isFiniteMeasure_trim hm
  rw [setIntegral_trim hm (stronglyMeasurable_trimDensity_trim hm ν μ) hs, trimDensity_def,
    @Measure.setIntegral_toReal_rnDeriv α m (ν.trim hm) (μ.trim hm) _ _ hνμ s]
  simp only [Measure.real, trim_measurableSet_eq hm hs]

/-- Integral of `trimDensity hm ν μ` against `μ` equals `ν.real Set.univ`. -/
theorem integral_trimDensity {m : MeasurableSpace α} (hm : m ≤ m₀) {ν μ : @Measure α m₀}
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (hνμ : ν.trim hm ≪ μ.trim hm) :
    ∫ x, trimDensity hm ν μ x ∂μ = ν.real Set.univ := by
  rw [← setIntegral_univ]; exact setIntegral_trimDensity hm hνμ (@MeasurableSet.univ α m)

/-- For a probability measure `ν` with `ν.trim hm ≪ μ.trim hm`, `∫ x, trimDensity hm ν μ x ∂μ = 1`.
-/
theorem integral_trimDensity_eq_one {m : MeasurableSpace α} (hm : m ≤ m₀) {ν μ : @Measure α m₀}
    [IsProbabilityMeasure ν] [IsFiniteMeasure μ] (hνμ : ν.trim hm ≪ μ.trim hm) :
    ∫ x, trimDensity hm ν μ x ∂μ = 1 := by
  rw [integral_trimDensity hm hνμ, probReal_univ]

/-- Change of integrability for an `m`-measurable function multiplied by `trimDensity hm ν μ`. -/
theorem integrable_mul_trimDensity_iff {m : MeasurableSpace α} (hm : m ≤ m₀) {ν μ : @Measure α m₀}
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (hνμ : ν.trim hm ≪ μ.trim hm)
    {g : α → ℝ} (hg : @Measurable α ℝ m _ g) :
    Integrable (fun x ↦ g x * trimDensity hm ν μ x) μ ↔ Integrable g (ν.trim hm) := by
  have _ : @IsFiniteMeasure α m (ν.trim hm) := isFiniteMeasure_trim hm
  have _ : @IsFiniteMeasure α m (μ.trim hm) := isFiniteMeasure_trim hm
  have hsm : StronglyMeasurable[m] (fun x ↦ g x * trimDensity hm ν μ x) :=
    (hg.mul (measurable_trimDensity_trim hm ν μ)).stronglyMeasurable
  exact ⟨fun h ↦ (@integrable_toReal_rnDeriv_mul_iff α m (ν.trim hm) (μ.trim hm) _ _ hνμ g).mp
      ((h.trim hm hsm).congr (ae_of_all _ fun _ ↦ mul_comm _ _)),
    fun h ↦ integrable_of_integrable_trim hm
      (((@integrable_toReal_rnDeriv_mul_iff α m (ν.trim hm) (μ.trim hm) _ _ hνμ g).mpr h).congr
        (ae_of_all _ fun _ ↦ mul_comm _ _))⟩

/-- Change-of-measure formula: `∫ x, g x * trimDensity hm ν μ x ∂μ = ∫ x, g x ∂ν` for any
`m`-measurable `g : α → ℝ` when `ν.trim hm ≪ μ.trim hm`. -/
theorem integral_mul_trimDensity {m : MeasurableSpace α} (hm : m ≤ m₀) {ν μ : @Measure α m₀}
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (hνμ : ν.trim hm ≪ μ.trim hm)
    {g : α → ℝ} (hg : @Measurable α ℝ m _ g) :
    ∫ x, g x * trimDensity hm ν μ x ∂μ = ∫ x, g x ∂ν := by
  have _ : @IsFiniteMeasure α m (ν.trim hm) := isFiniteMeasure_trim hm
  have _ : @IsFiniteMeasure α m (μ.trim hm) := isFiniteMeasure_trim hm
  have hsm : StronglyMeasurable[m] (fun x ↦ g x * trimDensity hm ν μ x) :=
    (hg.mul (measurable_trimDensity_trim hm ν μ)).stronglyMeasurable
  rw [integral_trim hm hsm]
  have hcomm : (fun x ↦ g x * trimDensity hm ν μ x) =
      fun x ↦ ((@Measure.rnDeriv α m (ν.trim hm) (μ.trim hm)) x).toReal * g x :=
    funext fun _ ↦ mul_comm _ _
  rw [hcomm, @integral_toReal_rnDeriv_mul α m (ν.trim hm) (μ.trim hm) _ _ hνμ g,
    ← integral_trim hm hg.stronglyMeasurable]

/-! ### Tower property, conditional expectation, and support domination -/

/-- Absolute continuity of trimmed measures is inherited by coarser sub-σ-algebras `m₁ ≤ m₂ ≤ m₀`.
-/
theorem absolutelyContinuous_trim_of_le {m₁ m₂ : MeasurableSpace α} (hm₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ m₀) {ν μ : @Measure α m₀} (hνμ : ν.trim hm₂ ≪ μ.trim hm₂) :
    ν.trim (hm₁₂.trans hm₂) ≪ μ.trim (hm₁₂.trans hm₂) := by
  rw [← trim_trim (μ := ν) (hm₁₂ := hm₁₂) (hm₂ := hm₂),
    ← trim_trim (μ := μ) (hm₁₂ := hm₁₂) (hm₂ := hm₂)]
  exact hνμ.trim hm₁₂

/-- Finiteness of trimmed relative entropy is inherited by coarser sub-σ-algebras `m₁ ≤ m₂ ≤ m₀`. -/
theorem klDiv_trim_ne_top_of_le {m₁ m₂ : MeasurableSpace α} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀)
    {ν μ : @Measure α m₀} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hfin : klDiv (ν.trim hm₂) (μ.trim hm₂) ≠ ∞) :
    klDiv (ν.trim (hm₁₂.trans hm₂)) (μ.trim (hm₁₂.trans hm₂)) ≠ ∞ :=
  ne_top_of_le_ne_top hfin (klDiv_trim_mono hm₁₂ hm₂ ν μ)

/-- **Tower / martingale property** of trimmed Radon–Nikodym densities: for `m₁ ≤ m₂ ≤ m₀` and
`ν.trim hm₂ ≪ μ.trim hm₂`, `μ[trimDensity hm₂ ν μ | m₁] =ᵐ[μ] trimDensity (hm₁₂.trans hm₂) ν μ`. -/
theorem condExp_trimDensity {m₁ m₂ : MeasurableSpace α} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀)
    {ν μ : @Measure α m₀} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hνμ : ν.trim hm₂ ≪ μ.trim hm₂) :
    μ[trimDensity hm₂ ν μ | m₁] =ᵐ[μ] trimDensity (hm₁₂.trans hm₂) ν μ := by
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  have _ : @SigmaFinite α m₁ (μ.trim hm₁) := (isFiniteMeasure_trim hm₁).toSigmaFinite
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm₁ (integrable_trimDensity hm₂ ν μ)
    (fun s _ _ ↦ (integrable_trimDensity hm₁ ν μ).integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_trimDensity_trim hm₁ ν μ).aestronglyMeasurable).symm
  rw [setIntegral_trimDensity hm₁ (absolutelyContinuous_trim_of_le hm₁₂ hm₂ hνμ) hs,
    setIntegral_trimDensity hm₂ hνμ (hm₁₂ s hs)]

/-- **Support domination**: for `m₁ ≤ m₂ ≤ m₀` and `ν.trim hm₂ ≪ μ.trim hm₂`, `μ`-almost
everywhere `trimDensity (hm₁₂.trans hm₂) ν μ x = 0` implies `trimDensity hm₂ ν μ x = 0`. -/
theorem ae_trimDensity_eq_zero_of_le {m₁ m₂ : MeasurableSpace α} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀)
    {ν μ : @Measure α m₀} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hνμ : ν.trim hm₂ ≪ μ.trim hm₂) :
    ∀ᵐ x ∂μ, trimDensity (hm₁₂.trans hm₂) ν μ x = 0 → trimDensity hm₂ ν μ x = 0 := by
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  let s : Set α := {x | trimDensity hm₁ ν μ x = 0}
  have hs₁ : MeasurableSet[m₁] s :=
    (measurable_trimDensity_trim hm₁ ν μ) (measurableSet_singleton (0 : ℝ))
  have hs₀ : @MeasurableSet α m₀ s := hm₁ s hs₁
  have hint_zero : ∫ x in s, trimDensity hm₂ ν μ x ∂μ = 0 := by
    calc ∫ x in s, trimDensity hm₂ ν μ x ∂μ
        = ν.real s := setIntegral_trimDensity hm₂ hνμ (hm₁₂ s hs₁)
      _ = ∫ x in s, trimDensity hm₁ ν μ x ∂μ :=
          (setIntegral_trimDensity hm₁ (absolutelyContinuous_trim_of_le hm₁₂ hm₂ hνμ) hs₁).symm
      _ = ∫ _ in s, (0 : ℝ) ∂μ := setIntegral_congr_fun hs₀ fun x hx ↦ hx
      _ = 0 := integral_zero _ _
  have hae_res : ∀ᵐ x ∂(μ.restrict s), trimDensity hm₂ ν μ x = 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ trimDensity_nonneg hm₂ ν μ x)
      (integrable_trimDensity hm₂ ν μ).integrableOn).mp hint_zero
  exact (ae_restrict_iff' (μ := μ) hs₀).mp hae_res

end TrimDensity

/-! ### Relative entropy difference identity -/

section RelativeEntropyDifference

variable {α : Type*} {m₀ : MeasurableSpace α}

private lemma trimDensity_mul_klFun_div_nonneg {m₁ m₂ : MeasurableSpace α} (hm₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ m₀) (ν μ : @Measure α m₀) (x : α) :
    0 ≤ trimDensity (hm₁₂.trans hm₂) ν μ x *
      klFun (trimDensity hm₂ ν μ x / trimDensity (hm₁₂.trans hm₂) ν μ x) :=
  mul_nonneg (trimDensity_nonneg _ ν μ x)
    (klFun_nonneg (div_nonneg (trimDensity_nonneg _ ν μ x) (trimDensity_nonneg _ ν μ x)))

private lemma trimDensity_mul_klFun_div_ae_eq {m₁ m₂ : MeasurableSpace α} (hm₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ m₀) {ν μ : @Measure α m₀} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hνμ : ν.trim hm₂ ≪ μ.trim hm₂) :
    (fun x ↦ trimDensity (hm₁₂.trans hm₂) ν μ x *
      klFun (trimDensity hm₂ ν μ x / trimDensity (hm₁₂.trans hm₂) ν μ x)) =ᵐ[μ]
      fun x ↦ trimDensity hm₂ ν μ x * log (trimDensity hm₂ ν μ x) -
        trimDensity hm₂ ν μ x * log (trimDensity (hm₁₂.trans hm₂) ν μ x) +
        trimDensity (hm₁₂.trans hm₂) ν μ x - trimDensity hm₂ ν μ x := by
  filter_upwards [ae_trimDensity_eq_zero_of_le hm₁₂ hm₂ hνμ] with x hx
  set f₁ := trimDensity (hm₁₂.trans hm₂) ν μ x; set f₂ := trimDensity hm₂ ν μ x
  by_cases h1 : f₁ = 0
  · simp [h1, hx h1]
  · by_cases h2 : f₂ = 0
    · simp [h2, klFun_zero]
    · rw [klFun_apply, Real.log_div h2 h1]; field_simp [h1]

private lemma integrable_trimDensity_mul_log_pair {m₁ m₂ : MeasurableSpace α} (hm₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ m₀) {ν μ : @Measure α m₀} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hfin : klDiv (ν.trim hm₂) (μ.trim hm₂) ≠ ∞) :
    Integrable (fun x ↦ trimDensity hm₂ ν μ x * log (trimDensity hm₂ ν μ x)) μ ∧
      Integrable (fun x ↦ trimDensity hm₂ ν μ x * log (trimDensity (hm₁₂.trans hm₂) ν μ x)) μ := by
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  obtain ⟨hνμ₂, hllr₂⟩ := klDiv_ne_top_iff.mp hfin
  obtain ⟨_, hllr₁⟩ := klDiv_ne_top_iff.mp (klDiv_trim_ne_top_of_le hm₁₂ hm₂ hfin)
  have hg₁ : @Measurable α ℝ m₁ _ (fun x ↦ log (trimDensity hm₁ ν μ x)) :=
    (measurable_trimDensity_trim hm₁ ν μ).log
  have hg₂ : @Measurable α ℝ m₂ _ (fun x ↦ log (trimDensity hm₂ ν μ x)) :=
    (measurable_trimDensity_trim hm₂ ν μ).log
  have htr : (ν.trim hm₂).trim hm₁₂ = ν.trim hm₁ := trim_trim
  exact ⟨((integrable_mul_trimDensity_iff hm₂ hνμ₂ hg₂).mpr hllr₂).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _),
    ((integrable_mul_trimDensity_iff hm₂ hνμ₂ (hg₁.mono hm₁₂ le_rfl)).mpr
      (integrable_of_integrable_trim hm₁₂ (htr ▸ hllr₁))).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)⟩

private lemma integral_trimDensity_mul_log_eq {m₁ m₂ : MeasurableSpace α} (hm₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ m₀) {ν μ : @Measure α m₀} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hνμ : ν.trim hm₂ ≪ μ.trim hm₂) :
    ∫ x, trimDensity hm₂ ν μ x * log (trimDensity (hm₁₂.trans hm₂) ν μ x) ∂μ =
      ∫ x, llr (ν.trim (hm₁₂.trans hm₂)) (μ.trim (hm₁₂.trans hm₂)) x
        ∂(ν.trim (hm₁₂.trans hm₂)) := by
  have hg : @Measurable α ℝ m₁ _ (fun x ↦ log (trimDensity (hm₁₂.trans hm₂) ν μ x)) :=
    (measurable_trimDensity_trim (hm₁₂.trans hm₂) ν μ).log
  rw [integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _),
    integral_mul_trimDensity hm₂ hνμ (hg.mono hm₁₂ le_rfl),
    integral_trim (hm₁₂.trans hm₂) hg.stronglyMeasurable]; rfl

/-- Integrability of `x ↦ f₁ x * klFun (f₂ x / f₁ x)` against `μ` when
`klDiv (ν.trim hm₂) (μ.trim hm₂) ≠ ∞`. -/
theorem integrable_trimDensity_mul_klFun_div {m₁ m₂ : MeasurableSpace α} (hm₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ m₀) {ν μ : @Measure α m₀} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hfin : klDiv (ν.trim hm₂) (μ.trim hm₂) ≠ ∞) :
    Integrable (fun x ↦ trimDensity (hm₁₂.trans hm₂) ν μ x *
      klFun (trimDensity hm₂ ν μ x / trimDensity (hm₁₂.trans hm₂) ν μ x)) μ := by
  obtain ⟨hνμ₂, _⟩ := klDiv_ne_top_iff.mp hfin
  obtain ⟨h22, h21⟩ := integrable_trimDensity_mul_log_pair hm₁₂ hm₂ hfin
  exact (((h22.sub h21).add (integrable_trimDensity (hm₁₂.trans hm₂) ν μ)).sub
    (integrable_trimDensity hm₂ ν μ)).congr (trimDensity_mul_klFun_div_ae_eq hm₁₂ hm₂ hνμ₂).symm

/-- **Relative entropy difference identity (Pythagorean / chain rule for sub-σ-algebras)**:
for finite measures `ν, μ`, nested sub-σ-algebras `m₁ ≤ m₂ ≤ m₀`, and
`klDiv (ν.trim hm₂) (μ.trim hm₂) ≠ ∞`,
`(klDiv (ν.trim hm₂) (μ.trim hm₂)).toReal - (klDiv (ν.trim (hm₁₂.trans hm₂))
  (μ.trim (hm₁₂.trans hm₂))).toReal = ∫ x, f₁ x * klFun (f₂ x / f₁ x) ∂μ`. -/
theorem toReal_klDiv_trim_sub_toReal_klDiv_trim {m₁ m₂ : MeasurableSpace α} (hm₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ m₀) {ν μ : @Measure α m₀} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hfin : klDiv (ν.trim hm₂) (μ.trim hm₂) ≠ ∞) :
    (klDiv (ν.trim hm₂) (μ.trim hm₂)).toReal -
        (klDiv (ν.trim (hm₁₂.trans hm₂)) (μ.trim (hm₁₂.trans hm₂))).toReal =
      ∫ x, trimDensity (hm₁₂.trans hm₂) ν μ x *
        klFun (trimDensity hm₂ ν μ x / trimDensity (hm₁₂.trans hm₂) ν μ x) ∂μ := by
  have _ : @IsFiniteMeasure α m₂ (ν.trim hm₂) := isFiniteMeasure_trim hm₂
  have _ : @IsFiniteMeasure α m₂ (μ.trim hm₂) := isFiniteMeasure_trim hm₂
  have _ : @IsFiniteMeasure α m₁ (ν.trim (hm₁₂.trans hm₂)) := isFiniteMeasure_trim _
  have _ : @IsFiniteMeasure α m₁ (μ.trim (hm₁₂.trans hm₂)) := isFiniteMeasure_trim _
  obtain ⟨hνμ₂, hllr₂⟩ := klDiv_ne_top_iff.mp hfin
  obtain ⟨hνμ₁, hllr₁⟩ := klDiv_ne_top_iff.mp (klDiv_trim_ne_top_of_le hm₁₂ hm₂ hfin)
  obtain ⟨h22_int, h21_int⟩ := integrable_trimDensity_mul_log_pair hm₁₂ hm₂ hfin
  have hf₁ := integrable_trimDensity (hm₁₂.trans hm₂) ν μ
  have hf₂ := integrable_trimDensity hm₂ ν μ
  have h12 : Integrable (fun x ↦ trimDensity hm₂ ν μ x * log (trimDensity hm₂ ν μ x) -
      trimDensity hm₂ ν μ x * log (trimDensity (hm₁₂.trans hm₂) ν μ x)) μ := h22_int.sub h21_int
  have h123 : Integrable (fun x ↦ trimDensity hm₂ ν μ x * log (trimDensity hm₂ ν μ x) -
      trimDensity hm₂ ν μ x * log (trimDensity (hm₁₂.trans hm₂) ν μ x) +
      trimDensity (hm₁₂.trans hm₂) ν μ x) μ := h12.add hf₁
  have hrhs : ∫ x, trimDensity (hm₁₂.trans hm₂) ν μ x *
      klFun (trimDensity hm₂ ν μ x / trimDensity (hm₁₂.trans hm₂) ν μ x) ∂μ =
      ∫ x, llr (ν.trim hm₂) (μ.trim hm₂) x ∂(ν.trim hm₂) -
        ∫ x, llr (ν.trim (hm₁₂.trans hm₂)) (μ.trim (hm₁₂.trans hm₂)) x
          ∂(ν.trim (hm₁₂.trans hm₂)) := by
    rw [integral_congr_ae (trimDensity_mul_klFun_div_ae_eq hm₁₂ hm₂ hνμ₂),
      integral_sub h123 hf₂, integral_add h12 hf₁, integral_sub h22_int h21_int,
      integral_trimDensity_mul_log_eq le_rfl hm₂ hνμ₂,
      integral_trimDensity_mul_log_eq hm₁₂ hm₂ hνμ₂,
      integral_trimDensity (hm₁₂.trans hm₂) hνμ₁, integral_trimDensity hm₂ hνμ₂]; ring
  rw [hrhs, @toReal_klDiv α m₂ (ν.trim hm₂) (μ.trim hm₂) _ _ hνμ₂ hllr₂,
    @toReal_klDiv α m₁ (ν.trim (hm₁₂.trans hm₂)) (μ.trim (hm₁₂.trans hm₂)) _ _ hνμ₁ hllr₁]
  simp only [Measure.real, trim_measurableSet_eq hm₂ (@MeasurableSet.univ α m₂),
    trim_measurableSet_eq (hm₁₂.trans hm₂) (@MeasurableSet.univ α m₁)]; ring

/-- Extended-nonnegative Lebesgue-integral form of the relative-entropy difference identity for
nested sub-σ-algebras `m₁ ≤ m₂ ≤ m₀` when `klDiv (ν.trim hm₂) (μ.trim hm₂) ≠ ∞`. -/
theorem klDiv_trim_eq_add_lintegral_klFun {m₁ m₂ : MeasurableSpace α} (hm₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ m₀) {ν μ : @Measure α m₀} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hfin : klDiv (ν.trim hm₂) (μ.trim hm₂) ≠ ∞) :
    klDiv (ν.trim hm₂) (μ.trim hm₂) =
      klDiv (ν.trim (hm₁₂.trans hm₂)) (μ.trim (hm₁₂.trans hm₂)) +
        ∫⁻ x, ENNReal.ofReal (trimDensity (hm₁₂.trans hm₂) ν μ x *
          klFun (trimDensity hm₂ ν μ x / trimDensity (hm₁₂.trans hm₂) ν μ x)) ∂μ := by
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  have hfin₁ := klDiv_trim_ne_top_of_le hm₁₂ hm₂ hfin
  have hle := ENNReal.toReal_mono hfin (klDiv_trim_mono hm₁₂ hm₂ ν μ)
  calc klDiv (ν.trim hm₂) (μ.trim hm₂)
      = ENNReal.ofReal (klDiv (ν.trim hm₂) (μ.trim hm₂)).toReal := (ENNReal.ofReal_toReal hfin).symm
    _ = ENNReal.ofReal ((klDiv (ν.trim hm₁) (μ.trim hm₁)).toReal +
          ((klDiv (ν.trim hm₂) (μ.trim hm₂)).toReal -
            (klDiv (ν.trim hm₁) (μ.trim hm₁)).toReal)) := by congr 1; ring
    _ = ENNReal.ofReal (klDiv (ν.trim hm₁) (μ.trim hm₁)).toReal +
          ENNReal.ofReal ((klDiv (ν.trim hm₂) (μ.trim hm₂)).toReal -
            (klDiv (ν.trim hm₁) (μ.trim hm₁)).toReal) :=
        ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.mpr hle)
    _ = klDiv (ν.trim hm₁) (μ.trim hm₁) +
          ∫⁻ x, ENNReal.ofReal (trimDensity hm₁ ν μ x *
            klFun (trimDensity hm₂ ν μ x / trimDensity hm₁ ν μ x)) ∂μ := by
        rw [ENNReal.ofReal_toReal hfin₁, toReal_klDiv_trim_sub_toReal_klDiv_trim hm₁₂ hm₂ hfin,
          ofReal_integral_eq_lintegral_ofReal (integrable_trimDensity_mul_klFun_div hm₁₂ hm₂ hfin)
            (ae_of_all _ (trimDensity_mul_klFun_div_nonneg hm₁₂ hm₂ ν μ))]

/-- Equality characterization for sub-σ-algebra monotonicity: when
`klDiv (ν.trim hm₂) (μ.trim hm₂) ≠ ∞`, relative entropy is unchanged between `m₁` and `m₂` if and
only if the trimmed densities agree `μ`-almost everywhere. -/
theorem klDiv_trim_eq_iff_trimDensity_ae_eq {m₁ m₂ : MeasurableSpace α} (hm₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ m₀) {ν μ : @Measure α m₀} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hfin : klDiv (ν.trim hm₂) (μ.trim hm₂) ≠ ∞) :
    klDiv (ν.trim hm₂) (μ.trim hm₂) = klDiv (ν.trim (hm₁₂.trans hm₂)) (μ.trim (hm₁₂.trans hm₂)) ↔
      trimDensity hm₂ ν μ =ᵐ[μ] trimDensity (hm₁₂.trans hm₂) ν μ := by
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  have hfin₁ := klDiv_trim_ne_top_of_le hm₁₂ hm₂ hfin
  obtain ⟨hνμ₂, _⟩ := klDiv_ne_top_iff.mp hfin
  constructor
  · intro heq
    have hint_zero : ∫ x, trimDensity hm₁ ν μ x *
        klFun (trimDensity hm₂ ν μ x / trimDensity hm₁ ν μ x) ∂μ = 0 := by
      rw [← toReal_klDiv_trim_sub_toReal_klDiv_trim hm₁₂ hm₂ hfin, heq, sub_self]
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ (trimDensity_mul_klFun_div_nonneg hm₁₂ hm₂ ν μ))
      (integrable_trimDensity_mul_klFun_div hm₁₂ hm₂ hfin)).mp hint_zero
    filter_upwards [hae0, ae_trimDensity_eq_zero_of_le hm₁₂ hm₂ hνμ₂] with x hx hsupp
    dsimp only [Pi.zero_apply] at hx
    rcases mul_eq_zero.mp hx with h1 | hkl
    · rw [h1, hsupp h1]
    · by_cases h1 : trimDensity hm₁ ν μ x = 0
      · rw [h1, hsupp h1]
      · exact (div_eq_one_iff_eq h1).mp ((klFun_eq_zero_iff (div_nonneg
          (trimDensity_nonneg hm₂ ν μ x) (trimDensity_nonneg hm₁ ν μ x))).mp hkl)
  · intro hae
    have hint_zero : ∫ x, trimDensity hm₁ ν μ x *
        klFun (trimDensity hm₂ ν μ x / trimDensity hm₁ ν μ x) ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with x hx
      dsimp only [Pi.zero_apply]; rw [hx]
      by_cases h1 : trimDensity hm₁ ν μ x = 0
      · rw [h1, zero_mul]
      · rw [div_self h1, klFun_one, mul_zero]
    have hsub := toReal_klDiv_trim_sub_toReal_klDiv_trim hm₁₂ hm₂ hfin
    rw [hint_zero, sub_eq_zero] at hsub
    exact (ENNReal.toReal_eq_toReal_iff' hfin hfin₁).mp hsub

end RelativeEntropyDifference

/-! ### Conditional Pinsker inequality -/

section ConditionalPinsker

variable {α : Type*} {m₀ : MeasurableSpace α}

/-- **Conditional Pinsker inequality (finite-measure form)**: for finite measures `ν, μ`, nested
sub-σ-algebras `m₁ ≤ m₂ ≤ m₀`, and `klDiv (ν.trim hm₂) (μ.trim hm₂) ≠ ∞`,
`(∫ x, |f₂ x - f₁ x| ∂μ) ^ 2 ≤ 2 * ν.real Set.univ * (D(ν|_{m₂} ‖ μ|_{m₂}) - D(ν|_{m₁} ‖ μ|_{m₁}))`.
-/
theorem sq_integral_abs_trimDensity_sub_le_mul {m₁ m₂ : MeasurableSpace α} (hm₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ m₀) {ν μ : @Measure α m₀} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hfin : klDiv (ν.trim hm₂) (μ.trim hm₂) ≠ ∞) :
    (∫ x, |trimDensity hm₂ ν μ x - trimDensity (hm₁₂.trans hm₂) ν μ x| ∂μ) ^ 2 ≤
      2 * ν.real Set.univ * ((klDiv (ν.trim hm₂) (μ.trim hm₂)).toReal -
        (klDiv (ν.trim (hm₁₂.trans hm₂)) (μ.trim (hm₁₂.trans hm₂))).toReal) := by
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  obtain ⟨hνμ₂, _⟩ := klDiv_ne_top_iff.mp hfin
  let w : α → ℝ := fun x ↦ |trimDensity hm₂ ν μ x - trimDensity hm₁ ν μ x|
  let u : α → ℝ := fun x ↦ (2 * trimDensity hm₂ ν μ x + 4 * trimDensity hm₁ ν μ x) / 3
  let v : α → ℝ := fun x ↦ trimDensity hm₁ ν μ x *
    klFun (trimDensity hm₂ ν μ x / trimDensity hm₁ ν μ x)
  have hf₂ := integrable_trimDensity hm₂ ν μ; have hf₁ := integrable_trimDensity hm₁ ν μ
  have hsq : ∀ᵐ x ∂μ, (w x) ^ 2 ≤ u x * v x := by
    filter_upwards [ae_trimDensity_eq_zero_of_le hm₁₂ hm₂ hνμ₂] with x hx
    have hsc := three_mul_sq_sub_le_perspective_klFun
      (trimDensity_nonneg hm₂ ν μ x) (trimDensity_nonneg hm₁ ν μ x) hx
    dsimp only [w, u, v]; rw [sq_abs]; linarith
  have hcs := @sq_integral_le_mul_of_sq_le_ae α m₀ μ w u v
    (hf₂.sub hf₁).abs (((hf₂.const_mul 2).add (hf₁.const_mul 4)).div_const 3)
    (integrable_trimDensity_mul_klFun_div hm₁₂ hm₂ hfin)
    (ae_of_all _ fun x ↦ by
      dsimp only [u]; linarith [trimDensity_nonneg hm₂ ν μ x, trimDensity_nonneg hm₁ ν μ x])
    (ae_of_all _ (trimDensity_mul_klFun_div_nonneg hm₁₂ hm₂ ν μ)) hsq
  have hint_u : ∫ x, u x ∂μ = 2 * ν.real Set.univ := by
    dsimp only [u]
    rw [integral_div, integral_add (hf₂.const_mul 2) (hf₁.const_mul 4), integral_const_mul,
      integral_const_mul, integral_trimDensity hm₂ hνμ₂,
      integral_trimDensity hm₁ (absolutelyContinuous_trim_of_le hm₁₂ hm₂ hνμ₂)]; ring
  rw [hint_u, (toReal_klDiv_trim_sub_toReal_klDiv_trim hm₁₂ hm₂ hfin).symm] at hcs
  exact hcs

/-- **Conditional Pinsker inequality** (probability-measure form): for probability measures `ν, μ`
and nested sub-σ-algebras `m₁ ≤ m₂ ≤ m₀` with `klDiv (ν.trim hm₂) (μ.trim hm₂) ≠ ∞`,
`(∫ x, |f₂ x - f₁ x| ∂μ) ^ 2 ≤ 2 * ((klDiv (ν.trim hm₂) (μ.trim hm₂)).toReal -
  (klDiv (ν.trim (hm₁₂.trans hm₂)) (μ.trim (hm₁₂.trans hm₂))).toReal)`. -/
theorem sq_integral_abs_trimDensity_sub_le {m₁ m₂ : MeasurableSpace α} (hm₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ m₀) {ν μ : @Measure α m₀} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hfin : klDiv (ν.trim hm₂) (μ.trim hm₂) ≠ ∞) :
    (∫ x, |trimDensity hm₂ ν μ x - trimDensity (hm₁₂.trans hm₂) ν μ x| ∂μ) ^ 2 ≤
      2 * ((klDiv (ν.trim hm₂) (μ.trim hm₂)).toReal -
        (klDiv (ν.trim (hm₁₂.trans hm₂)) (μ.trim (hm₁₂.trans hm₂))).toReal) := by
  simpa [probReal_univ] using sq_integral_abs_trimDensity_sub_le_mul hm₁₂ hm₂ hfin

end ConditionalPinsker

/-! ### Telescoping, filtration pigeonhole approximation, and test-function bounds -/

section Telescoping

variable {α : Type*} {m₀ : MeasurableSpace α}

private lemma sum_fin_sub_telescope {k : ℕ} (a : Fin (k + 1) → ℝ) :
    ∑ j : Fin k, (a j.succ - a j.castSucc) = a (Fin.last k) - a 0 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
    rw [ih (fun i ↦ a i.castSucc)]; simp only [Fin.castSucc_zero, Fin.succ_last]; ring

/-- **Telescoping conditional Pinsker inequality (finite-measure form)**: along a monotone chain
`m : Fin (k + 1) → MeasurableSpace α` with `klDiv (ν.trim (hm (Fin.last k))) (μ.trim _) ≠ ∞`. -/
theorem sum_sq_integral_abs_trimDensity_sub_le_mul {k : ℕ}
    (m : Fin (k + 1) → MeasurableSpace α) (hm_mono : Monotone m) (hm : ∀ i, m i ≤ m₀)
    {ν μ : @Measure α m₀} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hfin : klDiv (ν.trim (hm (Fin.last k))) (μ.trim (hm (Fin.last k))) ≠ ∞) :
    ∑ j : Fin k, (∫ x, |trimDensity (hm j.succ) ν μ x -
        trimDensity (hm j.castSucc) ν μ x| ∂μ) ^ 2 ≤
      2 * ν.real Set.univ *
        ((klDiv (ν.trim (hm (Fin.last k))) (μ.trim (hm (Fin.last k)))).toReal -
         (klDiv (ν.trim (hm 0)) (μ.trim (hm 0))).toReal) := by
  calc ∑ j : Fin k, (∫ x, |trimDensity (hm j.succ) ν μ x -
          trimDensity (hm j.castSucc) ν μ x| ∂μ) ^ 2
      ≤ ∑ j : Fin k, 2 * ν.real Set.univ *
          ((klDiv (ν.trim (hm j.succ)) (μ.trim (hm j.succ))).toReal -
           (klDiv (ν.trim (hm j.castSucc)) (μ.trim (hm j.castSucc))).toReal) :=
        Finset.sum_le_sum fun j _ ↦
          sq_integral_abs_trimDensity_sub_le_mul (hm_mono (Fin.castSucc_le_succ j)) (hm j.succ)
            (klDiv_trim_ne_top_of_le (hm_mono (Fin.le_last j.succ)) (hm (Fin.last k)) hfin)
    _ = 2 * ν.real Set.univ * ∑ j : Fin k,
          ((klDiv (ν.trim (hm j.succ)) (μ.trim (hm j.succ))).toReal -
           (klDiv (ν.trim (hm j.castSucc)) (μ.trim (hm j.castSucc))).toReal) :=
        (Finset.mul_sum _ _ _).symm
    _ = 2 * ν.real Set.univ *
          ((klDiv (ν.trim (hm (Fin.last k))) (μ.trim (hm (Fin.last k)))).toReal -
           (klDiv (ν.trim (hm 0)) (μ.trim (hm 0))).toReal) := by
        rw [sum_fin_sub_telescope (fun i ↦ (klDiv (ν.trim (hm i)) (μ.trim (hm i))).toReal)]

/-- **Telescoping conditional Pinsker inequality** (probability-measure form): along any monotone
chain `m : Fin (k + 1) → MeasurableSpace α` with finite top-level relative entropy, the sum of
squared $L^1(\mu)$ increments is at most twice the relative-entropy difference across the chain. -/
theorem sum_sq_integral_abs_trimDensity_sub_le {k : ℕ}
    (m : Fin (k + 1) → MeasurableSpace α) (hm_mono : Monotone m) (hm : ∀ i, m i ≤ m₀)
    {ν μ : @Measure α m₀} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hfin : klDiv (ν.trim (hm (Fin.last k))) (μ.trim (hm (Fin.last k))) ≠ ∞) :
    ∑ j : Fin k, (∫ x, |trimDensity (hm j.succ) ν μ x -
        trimDensity (hm j.castSucc) ν μ x| ∂μ) ^ 2 ≤
      2 * ((klDiv (ν.trim (hm (Fin.last k))) (μ.trim (hm (Fin.last k)))).toReal -
           (klDiv (ν.trim (hm 0)) (μ.trim (hm 0))).toReal) := by
  simpa [probReal_univ] using sum_sq_integral_abs_trimDensity_sub_le_mul m hm_mono hm hfin

/-- **Upper-bounded telescoping conditional Pinsker inequality** in terms of `klDiv ν μ ≠ ∞`. -/
theorem sum_sq_integral_abs_trimDensity_sub_le_klDiv {k : ℕ}
    (m : Fin (k + 1) → MeasurableSpace α) (hm_mono : Monotone m) (hm : ∀ i, m i ≤ m₀)
    {ν μ : @Measure α m₀} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hfin : klDiv ν μ ≠ ∞) :
    ∑ j : Fin k, (∫ x, |trimDensity (hm j.succ) ν μ x -
        trimDensity (hm j.castSucc) ν μ x| ∂μ) ^ 2 ≤
      2 * (klDiv ν μ).toReal := by
  have hle_top := klDiv_trim_le ν μ (hm (Fin.last k))
  refine (sum_sq_integral_abs_trimDensity_sub_le m hm_mono hm
    (ne_top_of_le_ne_top hfin hle_top)).trans ?_
  linarith [ENNReal.toReal_mono hfin hle_top,
    ENNReal.toReal_nonneg (a := klDiv (ν.trim (hm 0)) (μ.trim (hm 0)))]

private lemma exists_le_sqrt_div_of_sum_sq_le {k : ℕ} (hk : 0 < k) {c : Fin k → ℝ}
    {B : ℝ} (hsum : ∑ j : Fin k, (c j) ^ 2 ≤ B) :
    ∃ j : Fin k, c j ≤ Real.sqrt (B / k) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  by_contra h; push Not at h
  have hlt : ∑ _j : Fin k, (B / (k : ℝ)) < ∑ j : Fin k, (c j) ^ 2 :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun j _ ↦ by
      by_cases hB : 0 ≤ B / k
      · have h1 : (Real.sqrt (B / k)) ^ 2 < (c j) ^ 2 := by
          nlinarith [h j, Real.sqrt_nonneg (B / k)]
        rwa [Real.sq_sqrt hB] at h1
      · exact lt_of_lt_of_le (not_le.mp hB) (sq_nonneg _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hkpos.ne'] at hlt; linarith

/-- **Georgii's filtration pigeonhole approximation** (entropy-difference form): along any monotone
chain `m : Fin (k + 1) → MeasurableSpace α` with `0 < k` and finite top-level relative entropy,
some step `j : Fin k` has $L^1(\mu)$ density increment at most
`Real.sqrt (2 * (D_k - D_0) / k)`. -/
theorem exists_integral_abs_trimDensity_sub_le_sqrt {k : ℕ} (hk : 0 < k)
    (m : Fin (k + 1) → MeasurableSpace α) (hm_mono : Monotone m) (hm : ∀ i, m i ≤ m₀)
    {ν μ : @Measure α m₀} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hfin : klDiv (ν.trim (hm (Fin.last k))) (μ.trim (hm (Fin.last k))) ≠ ∞) :
    ∃ j : Fin k,
      ∫ x, |trimDensity (hm j.succ) ν μ x - trimDensity (hm j.castSucc) ν μ x| ∂μ ≤
        Real.sqrt (2 * ((klDiv (ν.trim (hm (Fin.last k))) (μ.trim (hm (Fin.last k)))).toReal -
          (klDiv (ν.trim (hm 0)) (μ.trim (hm 0))).toReal) / k) :=
  exists_le_sqrt_div_of_sum_sq_le hk (sum_sq_integral_abs_trimDensity_sub_le m hm_mono hm hfin)

/-- **Georgii's filtration pigeonhole approximation** (full relative-entropy form): when
`klDiv ν μ ≠ ∞` and `0 < k`, some step `j : Fin k` has $L^1(\mu)$ density increment at most
`Real.sqrt (2 * (klDiv ν μ).toReal / k)`. -/
theorem exists_integral_abs_trimDensity_sub_le_sqrt_klDiv {k : ℕ} (hk : 0 < k)
    (m : Fin (k + 1) → MeasurableSpace α) (hm_mono : Monotone m) (hm : ∀ i, m i ≤ m₀)
    {ν μ : @Measure α m₀} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hfin : klDiv ν μ ≠ ∞) :
    ∃ j : Fin k,
      ∫ x, |trimDensity (hm j.succ) ν μ x - trimDensity (hm j.castSucc) ν μ x| ∂μ ≤
        Real.sqrt (2 * (klDiv ν μ).toReal / k) :=
  exists_le_sqrt_div_of_sum_sq_le hk
    (sum_sq_integral_abs_trimDensity_sub_le_klDiv m hm_mono hm hfin)

/-- **Bounded test-function difference bound**: for `m₁ ≤ m₂ ≤ m₀`, finite measures `ν, μ` with
`ν.trim hm₂ ≪ μ.trim hm₂`, and any `m₂`-measurable `g : α → ℝ` bounded by `|g x| ≤ M`,
`|∫ x, g x ∂ν - ∫ x, g x * trimDensity (hm₁₂.trans hm₂) ν μ x ∂μ| ≤
  M * ∫ x, |trimDensity hm₂ ν μ x - trimDensity (hm₁₂.trans hm₂) ν μ x| ∂μ`. -/
theorem abs_integral_sub_integral_mul_trimDensity_le {m₁ m₂ : MeasurableSpace α} (hm₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ m₀) {ν μ : @Measure α m₀} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hνμ : ν.trim hm₂ ≪ μ.trim hm₂) {g : α → ℝ} (hg : @Measurable α ℝ m₂ _ g)
    {M : ℝ} (hgM : ∀ x, |g x| ≤ M) :
    |∫ x, g x ∂ν - ∫ x, g x * trimDensity (hm₁₂.trans hm₂) ν μ x ∂μ| ≤
      M * ∫ x, |trimDensity hm₂ ν μ x - trimDensity (hm₁₂.trans hm₂) ν μ x| ∂μ := by
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  have hf₂ := integrable_trimDensity hm₂ ν μ; have hf₁ := integrable_trimDensity hm₁ ν μ
  have hgm₀ : @Measurable α ℝ m₀ _ g := hg.mono hm₂ le_rfl
  have hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ M := ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hgM x
  have hint₂ := hf₂.bdd_mul hgm₀.aestronglyMeasurable hb
  have hint₁ := hf₁.bdd_mul hgm₀.aestronglyMeasurable hb
  rw [← integral_mul_trimDensity hm₂ hνμ hg, ← integral_sub hint₂ hint₁]
  calc |∫ x, (g x * trimDensity hm₂ ν μ x - g x * trimDensity hm₁ ν μ x) ∂μ|
      ≤ ∫ x, |g x * trimDensity hm₂ ν μ x - g x * trimDensity hm₁ ν μ x| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, M * |trimDensity hm₂ ν μ x - trimDensity hm₁ ν μ x| ∂μ :=
        integral_mono (hint₂.sub hint₁).abs ((hf₂.sub hf₁).abs.const_mul M) fun x ↦ by
          rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_right (hgM x) (abs_nonneg _)
    _ = M * ∫ x, |trimDensity hm₂ ν μ x - trimDensity hm₁ ν μ x| ∂μ := integral_const_mul M _

/-- **Uniform test-function approximation along a filtration**: given `klDiv ν μ ≠ ∞` and a
monotone chain `m : Fin (k + 1) → MeasurableSpace α` with `0 < k`, there exists a single level
`j : Fin k` controlling `|∫ g dν - ∫ g * f_j dμ|` uniformly for all `m j.succ`-measurable
`g : α → ℝ` bounded by `M`. -/
theorem exists_forall_abs_integral_sub_le_sqrt_klDiv {k : ℕ} (hk : 0 < k)
    (m : Fin (k + 1) → MeasurableSpace α) (hm_mono : Monotone m) (hm : ∀ i, m i ≤ m₀)
    {ν μ : @Measure α m₀} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hfin : klDiv ν μ ≠ ∞) :
    ∃ j : Fin k, ∀ (g : α → ℝ), @Measurable α ℝ (m j.succ) _ g → ∀ (M : ℝ),
      (∀ x, |g x| ≤ M) →
        |∫ x, g x ∂ν - ∫ x, g x * trimDensity (hm j.castSucc) ν μ x ∂μ| ≤
          M * Real.sqrt (2 * (klDiv ν μ).toReal / k) := by
  obtain ⟨j, hj⟩ := exists_integral_abs_trimDensity_sub_le_sqrt_klDiv hk m hm_mono hm hfin
  have hne : Nonempty α := by
    by_contra h; have : IsEmpty α := not_nonempty_iff.mp h
    have h1 : ν Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at h1; exact zero_ne_one h1
  refine ⟨j, fun g hg M hgM ↦ ?_⟩
  have hνμ_j := (klDiv_ne_top_iff.mp hfin).1.trim (hm j.succ)
  exact (abs_integral_sub_integral_mul_trimDensity_le (hm_mono (Fin.castSucc_le_succ j))
    (hm j.succ) hνμ_j hg hgM).trans
    (mul_le_mul_of_nonneg_left hj ((abs_nonneg _).trans (hgM hne.some)))

end Telescoping

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Equality / zero witness**: when `ν = μ`, both sides of the conditional Pinsker inequality
`sq_integral_abs_trimDensity_sub_le` vanish identically. -/
theorem conditionalPinsker_eq_zero_self {α : Type*} {m₀ m₁ m₂ : MeasurableSpace α}
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) (μ : @Measure α m₀) [IsProbabilityMeasure μ] :
    (∫ x, |trimDensity hm₂ μ μ x - trimDensity (hm₁₂.trans hm₂) μ μ x| ∂μ) ^ 2 = 0 ∧
      2 * ((klDiv (μ.trim hm₂) (μ.trim hm₂)).toReal -
        (klDiv (μ.trim (hm₁₂.trans hm₂)) (μ.trim (hm₁₂.trans hm₂))).toReal) = 0 := by
  have hm₁ : m₁ ≤ m₀ := hm₁₂.trans hm₂
  have _ : @IsFiniteMeasure α m₂ (μ.trim hm₂) := isFiniteMeasure_trim hm₂
  have _ : @IsFiniteMeasure α m₁ (μ.trim hm₁) := isFiniteMeasure_trim hm₁
  have hzero : ∫ x, |trimDensity hm₂ μ μ x - trimDensity hm₁ μ μ x| ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [trimDensity_self hm₂ μ, trimDensity_self hm₁ μ] with x h2 h1
    dsimp only [Pi.zero_apply]; rw [h2, h1, sub_self, abs_zero]
  refine ⟨by rw [hzero, zero_pow two_ne_zero], ?_⟩
  rw [@klDiv_self α m₂ (μ.trim hm₂) _, @klDiv_self α m₁ (μ.trim hm₁) _]; simp

private lemma klDiv_trim_eq_of_eq {α : Type*} {m m₀ : MeasurableSpace α} (hm : m ≤ m₀)
    (heq : m = m₀) (ν μ : @Measure α m₀) : klDiv (ν.trim hm) (μ.trim hm) = klDiv ν μ := by
  subst heq; simp [trim_eq_self]

private lemma trimDensity_eq_of_eq {α : Type*} {m m₀ : MeasurableSpace α} (hm : m ≤ m₀)
    (heq : m = m₀) (ν μ : @Measure α m₀) (x : α) :
    trimDensity hm ν μ x = (ν.rnDeriv μ x).toReal := by
  subst heq; exact trimDensity_le_refl ν μ x

/-- **Nontrivial strict-positivity witness on `Bool × Bool`**: taking
`m₁ = MeasurableSpace.comap Prod.fst ⊤ < m₂ = ⊤`, `μ` uniform (`1/4` on each atom), and `ν`
uniform diagonal (`1/2` on `(false, false)` and `(true, true)`), both measures are probabilities
with identical first marginals, `klDiv (ν.trim hm₂) (μ.trim hm₂) = log 2 < ∞`, the squared
conditional `L¹`-increment is `1 > 0`, and the relative entropy difference is `log 2 > 0`. -/
theorem exists_boolProd_conditionalPinsker_strict_pos :
    ∃ (ν μ : Measure (Bool × Bool)) (m₁ m₂ : MeasurableSpace (Bool × Bool))
      (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ Prod.instMeasurableSpace),
      m₁ = MeasurableSpace.comap Prod.fst ⊤ ∧ m₂ = ⊤ ∧ m₁ < m₂ ∧
      IsProbabilityMeasure ν ∧ IsProbabilityMeasure μ ∧
      klDiv (ν.trim hm₂) (μ.trim hm₂) ≠ ∞ ∧
      (∫ x, |trimDensity hm₂ ν μ x - trimDensity (hm₁₂.trans hm₂) ν μ x| ∂μ) ^ 2 = 1 ∧
      (klDiv (ν.trim hm₂) (μ.trim hm₂)).toReal -
        (klDiv (ν.trim (hm₁₂.trans hm₂)) (μ.trim (hm₁₂.trans hm₂))).toReal = Real.log 2 ∧
      0 < (∫ x, |trimDensity hm₂ ν μ x - trimDensity (hm₁₂.trans hm₂) ν μ x| ∂μ) ^ 2 ∧
      0 < 2 * ((klDiv (ν.trim hm₂) (μ.trim hm₂)).toReal -
        (klDiv (ν.trim (hm₁₂.trans hm₂)) (μ.trim (hm₁₂.trans hm₂))).toReal) := by
  let μ : Measure (Bool × Bool) :=
    (4⁻¹ : ℝ≥0) • Measure.dirac (false, false) + (4⁻¹ : ℝ≥0) • Measure.dirac (false, true) +
    (4⁻¹ : ℝ≥0) • Measure.dirac (true, false) + (4⁻¹ : ℝ≥0) • Measure.dirac (true, true)
  let ν : Measure (Bool × Bool) :=
    (2⁻¹ : ℝ≥0) • Measure.dirac (false, false) + (2⁻¹ : ℝ≥0) • Measure.dirac (true, true)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, ENNReal.smul_def, mul_one]
    rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add]
    exact_mod_cast (by norm_num : (4⁻¹ : ℝ≥0) + 4⁻¹ + 4⁻¹ + 4⁻¹ = 1)⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, measure_univ, smul_eq_mul, ENNReal.smul_def, mul_one]
    rw [← ENNReal.coe_add]; exact_mod_cast (by norm_num : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1)⟩
  have hμ_sing : ∀ p : Bool × Bool, μ {p} = (4⁻¹ : ℝ≥0∞) := fun ⟨a, b⟩ ↦ by
    cases a <;> cases b <;> simp [μ, ENNReal.smul_def]
  have hνμ : ν ≪ μ := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have : s = ∅ := Set.eq_empty_of_forall_notMem fun p hp ↦ by
      have h0 : μ {p} = 0 :=
        le_antisymm (hs ▸ measure_mono (Set.singleton_subset_iff.mpr hp)) bot_le
      rw [hμ_sing p] at h0; simp at h0
    simp [this]
  have hrn : ∀ p : Bool × Bool, (ν.rnDeriv μ p).toReal = if p.1 = p.2 then 2 else 0 :=
    fun ⟨a, b⟩ ↦ by
      rw [Measure.rnDeriv_eq_measure_singleton_div (by rw [hμ_sing]; simp) (measure_ne_top μ _),
        hμ_sing]
      cases a <;> cases b <;> simp [ν, ENNReal.smul_def, ENNReal.toReal_div] <;> norm_num
  have hμ_real : ∀ p : Bool × Bool, μ.real {p} = 1 / 4 := fun p ↦ by
    simp only [Measure.real, hμ_sing, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
  have hkl_full : (klDiv ν μ).toReal = Real.log 2 := by
    rw [toReal_klDiv_eq_integral_klFun hνμ, integral_fintype Integrable.of_finite]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul, hμ_real, hrn, klFun_apply]
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Real.log_zero, zero_mul]; ring
  have hpre_eq : ∀ t : Set Bool, ν (Prod.fst ⁻¹' t) = μ (Prod.fst ⁻¹' t) := fun t ↦ by
    have hhalf : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
      rw [show (4⁻¹ : ℝ≥0∞) = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) by simp,
        show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by simp, ← ENNReal.coe_add]
      exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by norm_num)
    have h1 : (4⁻¹ : ℝ≥0∞) + 4⁻¹ + 4⁻¹ + 4⁻¹ = 2⁻¹ + 2⁻¹ := by rw [hhalf, add_assoc, hhalf]
    simp only [ν, μ, add_apply, smul_apply, smul_eq_mul, ENNReal.smul_def,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator, Set.mem_preimage]
    by_cases hf : false ∈ t <;> by_cases ht : true ∈ t
    · simp [hf, ht, h1]
    · simp [hf, ht, hhalf]
    · simp [hf, ht, hhalf]
    · simp [hf, ht]
  have hdisc : ∀ s : Set (Bool × Bool), MeasurableSet s := fun _ ↦ .of_discrete
  let m₁ : MeasurableSpace (Bool × Bool) := MeasurableSpace.comap Prod.fst ⊤
  let m₂ : MeasurableSpace (Bool × Bool) := ⊤
  have hm₁₂ : m₁ ≤ m₂ := le_top
  have hm₂ : m₂ ≤ Prod.instMeasurableSpace := fun s _ ↦ hdisc s
  have hm₂_eq : m₂ = Prod.instMeasurableSpace := by
    ext s; exact ⟨fun _ ↦ hdisc s, fun _ ↦ trivial⟩
  have hlt : m₁ < m₂ := lt_of_le_of_ne hm₁₂ fun heq ↦ by
    have hmem : @MeasurableSet (Bool × Bool) m₁ {(false, false)} := by rw [heq]; exact trivial
    rcases hmem with ⟨t, -, ht⟩
    have hft : (false, true) ∈ Prod.fst ⁻¹' t := show (false, false) ∈ Prod.fst ⁻¹' t by
      rw [ht]; rfl
    rw [ht] at hft; exact Bool.false_ne_true (congrArg Prod.snd hft).symm
  have htrim_eq : ν.trim (hm₁₂.trans hm₂) = μ.trim (hm₁₂.trans hm₂) := by
    refine @Measure.ext (Bool × Bool) m₁ _ _ fun s hs ↦ ?_
    rw [trim_measurableSet_eq (hm₁₂.trans hm₂) hs, trim_measurableSet_eq (hm₁₂.trans hm₂) hs]
    rcases hs with ⟨t, -, rfl⟩
    exact hpre_eq t
  have hfin₂ : klDiv (ν.trim hm₂) (μ.trim hm₂) ≠ ∞ := by
    rw [klDiv_trim_eq_of_eq hm₂ hm₂_eq]; exact klDiv_ne_top hνμ Integrable.of_finite
  have hf₁_ae : trimDensity (hm₁₂.trans hm₂) ν μ =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [trimDensity_self (hm₁₂.trans hm₂) μ] with p hp
    rw [trimDensity_apply, htrim_eq]; exact hp
  have hint_abs : ∫ x, |trimDensity hm₂ ν μ x - trimDensity (hm₁₂.trans hm₂) ν μ x| ∂μ = 1 := by
    have hcongr : ∫ x, |trimDensity hm₂ ν μ x - trimDensity (hm₁₂.trans hm₂) ν μ x| ∂μ =
        ∫ x, |(ν.rnDeriv μ x).toReal - 1| ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hf₁_ae] with p hp; rw [trimDensity_eq_of_eq hm₂ hm₂_eq ν μ p, hp]
    rw [hcongr, integral_fintype Integrable.of_finite]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul, hμ_real, hrn]; norm_num
  have hkl₁ : (klDiv (ν.trim (hm₁₂.trans hm₂)) (μ.trim (hm₁₂.trans hm₂))).toReal = 0 := by
    have _ : @IsFiniteMeasure (Bool × Bool) m₁ (μ.trim (hm₁₂.trans hm₂)) :=
      isFiniteMeasure_trim (hm₁₂.trans hm₂)
    rw [htrim_eq, @klDiv_self (Bool × Bool) m₁ (μ.trim (hm₁₂.trans hm₂)) _]; simp
  have hkl₂ : (klDiv (ν.trim hm₂) (μ.trim hm₂)).toReal = Real.log 2 := by
    rw [klDiv_trim_eq_of_eq hm₂ hm₂_eq, hkl_full]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨ν, μ, m₁, m₂, hm₁₂, hm₂, rfl, rfl, hlt, hν_prob, hμ_prob, hfin₂,
    by rw [hint_abs, one_pow], by rw [hkl₂, hkl₁, sub_zero],
    by rw [hint_abs, one_pow]; exact zero_lt_one, by rw [hkl₂, hkl₁, sub_zero]; linarith⟩

end Witnesses

end InformationTheory
