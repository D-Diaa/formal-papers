module

public import PaperLib.Probability.LevyProcess.Basic
public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.Distributions.Stable.LevyMeasure
public import TauCeti.Probability.Distributions.Stable.PDF

import PaperLib.Probability.LevyProcess.ParametricSubordinator
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Stable.Laplace
import TauCeti.Probability.Distributions.Stable.LaplaceIntegral

/-!
# Spectrally Positive `α`-Stable and Tempered `α`-Stable Lévy Measures

Explicit parametric families of infinite-variation spectrally positive Lévy measures, their
variation classifications, characteristic exponents, and Fourier-inversion density existence:

- **Spectrally positive `α`-stable Lévy measure** (`0 < α < 2`, `σ > 0`): power-law Lévy measure
  `σ x^{-(α + 1)} dx`, proportionality to `TauCeti.Probability.stableLevyMeasure α 1`, finite
  variation for `0 < α < 1` vs. infinite variation for `1 ≤ α < 2`, continuous bounded density via
  `TauCeti.Probability.stablePDFReal`, and superlinear Laplace exponent growth `ψ(w) / w → ∞`.
- **Tempered `α`-stable spectrally positive Lévy measure** (`0 < α < 2`, `σ > 0`, `λ > 0`):
  exponentially tilted power-law Lévy measure `σ exp (-λ x) x^{-(α + 1)} dx`, infinite variation
  for `1 ≤ α < 2`, compensated characteristic exponent with high-frequency real-part decay, and
  continuous bounded probability density existence via
  `MeasureTheory.Measure.eq_withDensity_charFunDensity`.

## Main declarations

- `alphaStableLevyDensity`, `alphaStableLevyMeasure`,
  `alphaStableLevyMeasure_eq_smul_stableLevyMeasure`,
  `isSpectrallyPositiveLevyMeasure_alphaStableLevyMeasure`,
  `isFiniteVariationLevyMeasure_alphaStableLevyMeasure_of_lt_one`,
  `not_isFiniteVariationLevyMeasure_alphaStableLevyMeasure`,
  `stableMeasure_one_hasContinuousBoundedDensity`, `tendsto_cgf_stableMeasure_one_div_atTop`.
- `temperedStableLevyDensity`, `temperedStableLevyMeasure`,
  `isSpectrallyPositiveLevyMeasure_temperedStableLevyMeasure`,
  `not_isFiniteVariationLevyMeasure_temperedStableLevyMeasure`, `temperedStableCharExp`,
  `integrable_temperedStableCharKernel`, `re_temperedStableCharExp_eq`,
  `re_temperedStableCharExp_le`, `integrable_charFun_of_exp_rpow_decay`,
  `hasPDF_of_charFun_exp_rpow_decay`, `hasPDF_of_charFun_temperedStable`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory
  (isSpectrallyPositiveLevyMeasure_withDensity isSubordinatorLevyMeasure_withDensity
    not_isFiniteVariationLevyMeasure_of_lintegral_Ioo_eq_top)

section AlphaStable

/-- Spectrally positive `α`-stable Lévy density `σ / x ^ (α + 1)` on `0 < α < 2`, `σ > 0`,
`x > 0` (zero elsewhere). -/
def alphaStableLevyDensity (α σ x : ℝ) : ℝ :=
  if 0 < α ∧ α < 2 ∧ 0 < σ ∧ 0 < x then σ / x ^ (α + 1) else 0

theorem alphaStableLevyDensity_def (α σ x : ℝ) :
    alphaStableLevyDensity α σ x =
      if 0 < α ∧ α < 2 ∧ 0 < σ ∧ 0 < x then σ / x ^ (α + 1) else 0 := rfl

@[simp, grind =] theorem alphaStableLevyDensity_of_pos {α σ x : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hσ : 0 < σ) (hx : 0 < x) : alphaStableLevyDensity α σ x = σ / x ^ (α + 1) :=
  ite_eq_left ⟨hα0, hα2, hσ, hx⟩

@[simp, grind =] theorem alphaStableLevyDensity_of_nonpos {α σ x : ℝ} (hx : x ≤ 0) :
    alphaStableLevyDensity α σ x = 0 :=
  ite_eq_right fun h ↦ not_lt_of_ge hx h.2.2.2

/-- Nonnegativity of `alphaStableLevyDensity` for all parameters and points. -/
theorem alphaStableLevyDensity_nonneg (α σ x : ℝ) : 0 ≤ alphaStableLevyDensity α σ x := by
  rw [alphaStableLevyDensity_def]; split_ifs with h
  · exact div_nonneg h.2.2.1.le (Real.rpow_nonneg h.2.2.2.le _)
  · exact le_rfl

/-- Measurability of `alphaStableLevyDensity α σ`. -/
@[fun_prop] theorem measurable_alphaStableLevyDensity (α σ : ℝ) :
    Measurable (alphaStableLevyDensity α σ) := by
  by_cases hp : 0 < α ∧ α < 2 ∧ 0 < σ
  · have heq : alphaStableLevyDensity α σ = fun x ↦ if 0 < x then σ / x ^ (α + 1) else 0 := by
      ext x; exact if_ctx_congr (by simp [hp]) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [heq]; exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  · have heq : alphaStableLevyDensity α σ = fun _ ↦ 0 := by
      ext x; exact ite_eq_right fun h ↦ hp ⟨h.1, h.2.1, h.2.2.1⟩
    rw [heq]; exact measurable_const

/-- Spectrally positive `α`-stable Lévy measure
`volume.withDensity (ENNReal.ofReal ∘ alphaStableLevyDensity α σ)`. -/
def alphaStableLevyMeasure (α σ : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (alphaStableLevyDensity α σ x)

theorem alphaStableLevyMeasure_def (α σ : ℝ) :
    alphaStableLevyMeasure α σ =
      volume.withDensity fun x ↦ ENNReal.ofReal (alphaStableLevyDensity α σ x) := rfl

/-- Every spectrally positive `α`-stable Lévy measure is `σ`-finite. -/
instance instSigmaFiniteAlphaStableLevyMeasure (α σ : ℝ) :
    SigmaFinite (alphaStableLevyMeasure α σ) := by
  rw [alphaStableLevyMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- Exact proportionality of `alphaStableLevyMeasure α σ` to
`TauCeti.Probability.stableLevyMeasure α 1`. -/
theorem alphaStableLevyMeasure_eq_smul_stableLevyMeasure {α σ : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hσ : 0 < σ) :
    alphaStableLevyMeasure α σ =
      ENNReal.ofReal (σ * Real.pi / (2 * Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2))) •
        TauCeti.Probability.stableLevyMeasure α 1 := by
  have hsin_pos : 0 < Real.sin (Real.pi * α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hΓ_pos : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  have hc_nn : 0 ≤ σ * Real.pi / (2 * Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2)) := by
    positivity
  rw [alphaStableLevyMeasure_def, TauCeti.Probability.stableLevyMeasure_def,
    ← withDensity_smul _
      (TauCeti.Probability.measurable_stableLevyDensity_apply α 1).ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hc_nn]
  congr 1
  by_cases hx : 0 < x
  · rw [alphaStableLevyDensity_of_pos hα0 hα2 hσ hx,
      TauCeti.Probability.stableLevyDensity_of_ne_zero ⟨hα0, hα2⟩ (by norm_num) hx.ne',
      ite_eq_left hx, abs_of_pos hx, Real.rpow_neg hx.le, ← div_eq_mul_inv]
    have hpow : x ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have hsin' : Real.sin (Real.pi * α / 2) ≠ 0 := hsin_pos.ne'
    have hΓ' : Real.Gamma (1 + α) ≠ 0 := hΓ_pos.ne'
    have hpi' : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hrhs : σ * Real.pi / (2 * Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2)) *
        (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi * (1 + 1) / x ^ (α + 1)) =
        σ / x ^ (α + 1) := by
      field_simp [hΓ', hsin', hpi', hpow]; ring
    exact hrhs.symm
  · rw [alphaStableLevyDensity_of_nonpos (not_lt.mp hx)]
    rcases eq_or_lt_of_le (not_lt.mp hx) with rfl | hneg
    · simp
    · rw [TauCeti.Probability.stableLevyDensity_of_ne_zero ⟨hα0, hα2⟩ (by norm_num) hneg.ne,
        ite_eq_right hx]
      ring

/-- For `0 < α < 2` and `σ > 0`, `alphaStableLevyMeasure α σ` is a spectrally positive Lévy
measure. -/
theorem isSpectrallyPositiveLevyMeasure_alphaStableLevyMeasure {α σ : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hσ : 0 < σ) :
    IsSpectrallyPositiveLevyMeasure (alphaStableLevyMeasure α σ) := by
  rw [alphaStableLevyMeasure_def]
  refine isSpectrallyPositiveLevyMeasure_withDensity (measurable_alphaStableLevyDensity α σ)
    (fun _ hx ↦ alphaStableLevyDensity_of_nonpos hx) ?_ ?_
  · have hpow : IntegrableOn (fun x : ℝ ↦ σ * x ^ (1 - α)) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith)).const_mul σ
    refine hpow.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    rw [alphaStableLevyDensity_of_pos hα0 hα2 hσ hx.1, div_eq_mul_inv, ← Real.rpow_neg hx.1.le,
      ← mul_assoc, mul_comm (x ^ 2) σ, mul_assoc, ← Real.rpow_natCast x 2, ← Real.rpow_add hx.1]
    ring_nf
  · have hpow : IntegrableOn (fun x : ℝ ↦ σ * x ^ (-(α + 1))) (Ici 1) :=
      ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
        ((integrableOn_Ioi_rpow_iff one_pos).mpr (by linarith))).const_mul σ
    refine hpow.congr_fun (fun x hx ↦ ?_) measurableSet_Ici
    have hxpos : 0 < x := zero_lt_one.trans_le hx
    rw [alphaStableLevyDensity_of_pos hα0 hα2 hσ hxpos, div_eq_mul_inv, ← Real.rpow_neg hxpos.le]

/-- Sharpness witness: for `0 < α < 1` and `σ > 0`, `alphaStableLevyMeasure α σ` is a subordinator
Lévy measure and hence has finite variation. -/
theorem isFiniteVariationLevyMeasure_alphaStableLevyMeasure_of_lt_one {α σ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hσ : 0 < σ) :
    IsFiniteVariationLevyMeasure (alphaStableLevyMeasure α σ) := by
  have hsub : IsSubordinatorLevyMeasure (alphaStableLevyMeasure α σ) := by
    rw [alphaStableLevyMeasure_def]
    refine isSubordinatorLevyMeasure_withDensity (measurable_alphaStableLevyDensity α σ)
      (alphaStableLevyDensity_nonneg α σ) (fun _ hx ↦ alphaStableLevyDensity_of_nonpos hx) ?_ ?_
    · have hpow : IntegrableOn (fun x : ℝ ↦ σ * x ^ (-α)) (Ioo 0 1) :=
        ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith)).const_mul σ
      refine hpow.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      rw [alphaStableLevyDensity_of_pos hα0 (by linarith) hσ hx.1, div_eq_mul_inv,
        ← Real.rpow_neg hx.1.le, ← mul_assoc, mul_comm x σ, mul_assoc,
        ← Real.rpow_one_add' hx.1.le (by linarith), show (1 : ℝ) + -(α + 1) = -α by ring]
    · have hpow : IntegrableOn (fun x : ℝ ↦ σ * x ^ (-(α + 1))) (Ici 1) :=
        ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
          ((integrableOn_Ioi_rpow_iff one_pos).mpr (by linarith))).const_mul σ
      refine hpow.congr_fun (fun x hx ↦ ?_) measurableSet_Ici
      have hxpos : 0 < x := zero_lt_one.trans_le hx
      rw [alphaStableLevyDensity_of_pos hα0 (by linarith) hσ hxpos, div_eq_mul_inv,
        ← Real.rpow_neg hxpos.le]
  exact (isSubordinatorLevyMeasure_iff_finiteVariation.mp hsub).2

/-- For `1 ≤ α < 2` and `σ > 0`, the small-jump first moment of `alphaStableLevyMeasure α σ`
diverges. -/
theorem lintegral_Ioo_alphaStableLevyMeasure_eq_top {α σ : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2)
    (hσ : 0 < σ) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal x ∂alphaStableLevyMeasure α σ = ∞ := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  rw [alphaStableLevyMeasure_def, setLIntegral_withDensity_eq_setLIntegral_mul _
    (measurable_alphaStableLevyDensity α σ).ennreal_ofReal ENNReal.measurable_ofReal
    measurableSet_Ioo]
  have hcongr : ∫⁻ x in Ioo (0 : ℝ) 1,
        ((fun x ↦ ENNReal.ofReal (alphaStableLevyDensity α σ x)) * ENNReal.ofReal) x =
      ENNReal.ofReal σ * ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-α)) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    simp only [Pi.mul_apply]
    rw [alphaStableLevyDensity_of_pos hα0 hα2 hσ hx.1,
      ← ENNReal.ofReal_mul (div_nonneg hσ.le (Real.rpow_nonneg hx.1.le _)),
      ← ENNReal.ofReal_mul hσ.le]
    congr 1
    rw [div_eq_mul_inv, ← Real.rpow_neg hx.1.le, mul_assoc, ← Real.rpow_add_one hx.1.ne']
    ring_nf
  rw [hcongr]
  have hinf : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-α)) = ∞ := by
    by_contra hne
    have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-α)) (Ioo 0 1) := by
      refine ⟨by fun_prop, ?_⟩
      rw [HasFiniteIntegral]
      exact (setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦
        Real.eNorm_eq_ofReal (Real.rpow_nonneg hx.1.le _)).trans_lt (lt_top_iff_ne_top.mpr hne)
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos] at hint
    linarith
  rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hσ).ne']

/-- For `1 ≤ α < 2` and `σ > 0`, `alphaStableLevyMeasure α σ` has infinite variation. -/
theorem not_isFiniteVariationLevyMeasure_alphaStableLevyMeasure {α σ : ℝ}
    (hα1 : 1 ≤ α) (hα2 : α < 2) (hσ : 0 < σ) :
    ¬ IsFiniteVariationLevyMeasure (alphaStableLevyMeasure α σ) :=
  not_isFiniteVariationLevyMeasure_of_lintegral_Ioo_eq_top
    (lintegral_Ioo_alphaStableLevyMeasure_eq_top hα1 hα2 hσ)

/-- Every totally positively skewed `α`-stable law `stableMeasure α 1 s m` with `0 < α < 2` and
positive scale `s > 0` admits the continuous bounded probability density
`TauCeti.Probability.stablePDFReal α 1 s m`. -/
theorem stableMeasure_one_hasContinuousBoundedDensity {α : ℝ} (hα : α ∈ Ioo 0 2)
    {s : ℝ≥0} (hs : 0 < s) (m : ℝ) :
    TauCeti.Probability.stableMeasure α 1 s m =
        volume.withDensity (fun x ↦ ENNReal.ofReal (TauCeti.Probability.stablePDFReal α 1 s m x)) ∧
      Continuous (TauCeti.Probability.stablePDFReal α 1 s m) ∧
      ∃ M : ℝ, ∀ x : ℝ, 0 ≤ TauCeti.Probability.stablePDFReal α 1 s m x ∧
        TauCeti.Probability.stablePDFReal α 1 s m x ≤ M :=
  ⟨TauCeti.Probability.stableMeasure_eq_withDensity_ofReal α 1 hs m,
    TauCeti.Probability.continuous_stablePDFReal α 1 s m,
    Real.Gamma α⁻¹ / (Real.pi * α * s), fun x ↦
      ⟨TauCeti.Probability.stablePDFReal_nonneg α 1 s m x,
        TauCeti.Probability.stablePDFReal_le hα.1.le 1 s m x⟩⟩

/-- **Superlinear Laplace exponent growth** for totally positively skewed `α`-stable laws with
`1 ≤ α < 2` and positive scale `s > 0`: `cgf id (stableMeasure α 1 s m) (-w) / w → ∞` as
`w → ∞`. -/
theorem tendsto_cgf_stableMeasure_one_div_atTop {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2)
    {s : ℝ≥0} (hs : 0 < s) (m : ℝ) :
    Tendsto (fun w : ℝ ↦ cgf id (TauCeti.Probability.stableMeasure α 1 s m) (-w) / w)
      atTop atTop := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  have hs_pos : (0 : ℝ) < s := NNReal.coe_pos.mpr hs
  rcases hα1.eq_or_lt with rfl | hα1_lt
  · have hlim : Tendsto (fun w : ℝ ↦ -m + (2 / Real.pi) * (s : ℝ) * Real.log ((s : ℝ) * w))
        atTop atTop :=
      tendsto_atTop_add_const_left _ (-m)
        ((Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hs_pos)).const_mul_atTop
          (by positivity))
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
    rw [TauCeti.Probability.cgf_id_stableMeasure_eq_integral ⟨by norm_num, by norm_num⟩
        (by norm_num) s m (by linarith),
      TauCeti.Probability.integral_exp_mul_sub_one_sub_mul_sin_stableLevyMeasure_one
        (by norm_num) (by nlinarith [hs_pos]),
      abs_of_neg (by nlinarith [hs_pos]), show -((s : ℝ) * -w) = (s : ℝ) * w by ring]
    field_simp [hw.ne']
  · have hcos_neg : Real.cos (Real.pi * α / 2) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hc_pos : 0 < -(s : ℝ) ^ α / Real.cos (Real.pi * α / 2) :=
      div_pos_of_neg_of_neg (neg_lt_zero.mpr (Real.rpow_pos_of_pos hs_pos α)) hcos_neg
    have hlim : Tendsto (fun w : ℝ ↦
        (-m + (s : ℝ) * Real.tan (Real.pi * α / 2)) +
          (-(s : ℝ) ^ α / Real.cos (Real.pi * α / 2)) * w ^ (α - 1)) atTop atTop :=
      tendsto_atTop_add_const_left _ _
        ((tendsto_rpow_atTop (sub_pos.mpr hα1_lt)).const_mul_atTop hc_pos)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
    rw [TauCeti.Probability.cgf_id_stableMeasure_eq_integral ⟨hα0, hα2⟩
        (by norm_num) s m (by linarith),
      TauCeti.Probability.integral_exp_mul_sub_one_sub_mul_sin_stableLevyMeasure_of_ne_one
        ⟨hα0, hα2⟩ hα1_lt.ne' (by norm_num) (by nlinarith [hs_pos]),
      abs_of_neg (by nlinarith [hs_pos]),
      show -((s : ℝ) * -w) = (s : ℝ) * w by ring, Real.mul_rpow hs_pos.le hw.le,
      Real.rpow_sub_one hw.ne']
    field_simp [hw.ne', hcos_neg.ne]; ring

end AlphaStable

section TemperedStable

/-- Tempered spectrally positive `α`-stable Lévy density `σ exp (-(lam * x)) / x ^ (α + 1)` on
`0 < α < 2`, `σ > 0`, `lam > 0`, `x > 0` (zero elsewhere). -/
def temperedStableLevyDensity (α σ lam x : ℝ) : ℝ :=
  if 0 < α ∧ α < 2 ∧ 0 < σ ∧ 0 < lam ∧ 0 < x then
    σ * Real.exp (-(lam * x)) / x ^ (α + 1)
  else 0

theorem temperedStableLevyDensity_def (α σ lam x : ℝ) :
    temperedStableLevyDensity α σ lam x =
      if 0 < α ∧ α < 2 ∧ 0 < σ ∧ 0 < lam ∧ 0 < x then
        σ * Real.exp (-(lam * x)) / x ^ (α + 1)
      else 0 := rfl

@[simp, grind =] theorem temperedStableLevyDensity_of_pos {α σ lam x : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) (hσ : 0 < σ) (hlam : 0 < lam) (hx : 0 < x) :
    temperedStableLevyDensity α σ lam x = σ * Real.exp (-(lam * x)) / x ^ (α + 1) :=
  ite_eq_left ⟨hα0, hα2, hσ, hlam, hx⟩

@[simp, grind =] theorem temperedStableLevyDensity_of_nonpos {α σ lam x : ℝ} (hx : x ≤ 0) :
    temperedStableLevyDensity α σ lam x = 0 :=
  ite_eq_right fun h ↦ not_lt_of_ge hx h.2.2.2.2

/-- Nonnegativity of `temperedStableLevyDensity` for all parameters and points. -/
theorem temperedStableLevyDensity_nonneg (α σ lam x : ℝ) :
    0 ≤ temperedStableLevyDensity α σ lam x := by
  rw [temperedStableLevyDensity_def]; split_ifs with h
  · exact div_nonneg (mul_nonneg h.2.2.1.le (Real.exp_nonneg _)) (Real.rpow_nonneg h.2.2.2.2.le _)
  · exact le_rfl

/-- Measurability of `temperedStableLevyDensity α σ lam`. -/
@[fun_prop] theorem measurable_temperedStableLevyDensity (α σ lam : ℝ) :
    Measurable (temperedStableLevyDensity α σ lam) := by
  by_cases hp : 0 < α ∧ α < 2 ∧ 0 < σ ∧ 0 < lam
  · have heq : temperedStableLevyDensity α σ lam =
        fun x ↦ if 0 < x then σ * Real.exp (-(lam * x)) / x ^ (α + 1) else 0 := by
      ext x; exact if_ctx_congr (by simp [hp]) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [heq]; exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  · have heq : temperedStableLevyDensity α σ lam = fun _ ↦ 0 := by
      ext x; exact ite_eq_right fun h ↦ hp ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    rw [heq]; exact measurable_const

/-- Tempered spectrally positive `α`-stable Lévy measure
`volume.withDensity (ENNReal.ofReal ∘ temperedStableLevyDensity α σ lam)`. -/
def temperedStableLevyMeasure (α σ lam : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (temperedStableLevyDensity α σ lam x)

theorem temperedStableLevyMeasure_def (α σ lam : ℝ) :
    temperedStableLevyMeasure α σ lam =
      volume.withDensity fun x ↦ ENNReal.ofReal (temperedStableLevyDensity α σ lam x) := rfl

/-- Every tempered spectrally positive `α`-stable Lévy measure is `σ`-finite. -/
instance instSigmaFiniteTemperedStableLevyMeasure (α σ lam : ℝ) :
    SigmaFinite (temperedStableLevyMeasure α σ lam) := by
  rw [temperedStableLevyMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- For `0 < α < 2`, `σ > 0`, and `lam > 0`, `temperedStableLevyMeasure α σ lam` is a spectrally
positive Lévy measure. -/
theorem isSpectrallyPositiveLevyMeasure_temperedStableLevyMeasure {α σ lam : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hσ : 0 < σ) (hlam : 0 < lam) :
    IsSpectrallyPositiveLevyMeasure (temperedStableLevyMeasure α σ lam) := by
  rw [temperedStableLevyMeasure_def]
  refine isSpectrallyPositiveLevyMeasure_withDensity
    (measurable_temperedStableLevyDensity α σ lam)
    (fun _ hx ↦ temperedStableLevyDensity_of_nonpos hx) ?_ ?_
  · have hpow : IntegrableOn (fun x : ℝ ↦ σ * x ^ (1 - α)) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith)).const_mul σ
    refine hpow.mono'
      (((by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).mul
        (measurable_temperedStableLevyDensity α σ lam)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [temperedStableLevyDensity_of_pos hα0 hα2 hσ hlam hx.1,
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg x)
        (div_nonneg (mul_nonneg hσ.le (Real.exp_nonneg _)) (Real.rpow_nonneg hx.1.le _)))]
    have heq : x ^ 2 * (σ * Real.exp (-(lam * x)) / x ^ (α + 1)) =
        (σ * x ^ (1 - α)) * Real.exp (-(lam * x)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hx.1.le]
      have hx2 : x ^ 2 * x ^ (-(α + 1)) = x ^ (1 - α) := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx.1]; congr 1; push_cast; ring
      calc x ^ 2 * (σ * Real.exp (-(lam * x)) * x ^ (-(α + 1)))
          = σ * (x ^ 2 * x ^ (-(α + 1))) * Real.exp (-(lam * x)) := by ring
        _ = (σ * x ^ (1 - α)) * Real.exp (-(lam * x)) := by rw [hx2]
    rw [heq]
    exact mul_le_of_le_one_right (mul_nonneg hσ.le (Real.rpow_nonneg hx.1.le _))
      (Real.exp_le_one_iff.mpr (by nlinarith [hx.1.le]))
  · have hexp : IntegrableOn (fun x : ℝ ↦ σ * Real.exp (-(lam * x))) (Ici 1) := by
      have h0 : IntegrableOn (fun x : ℝ ↦ σ * Real.exp (-lam * x)) (Ici 1) :=
        ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
          (integrableOn_exp_mul_Ioi (by linarith) 1)).const_mul σ
      exact h0.congr_fun (fun x _ ↦ by ring_nf) measurableSet_Ici
    refine hexp.mono' (measurable_temperedStableLevyDensity α σ lam).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx1 : (1 : ℝ) ≤ x := hx
    rw [temperedStableLevyDensity_of_pos hα0 hα2 hσ hlam (zero_lt_one.trans_le hx1),
      Real.norm_of_nonneg (div_nonneg (mul_nonneg hσ.le (Real.exp_nonneg _))
        (Real.rpow_nonneg (zero_le_one.trans hx1) _))]
    exact div_le_self (mul_nonneg hσ.le (Real.exp_nonneg _)) (Real.one_le_rpow hx1 (by linarith))

/-- For `1 ≤ α < 2`, `σ > 0`, and `lam > 0`, the small-jump first moment of
`temperedStableLevyMeasure α σ lam` diverges. -/
theorem lintegral_Ioo_temperedStableLevyMeasure_eq_top {α σ lam : ℝ}
    (hα1 : 1 ≤ α) (hα2 : α < 2) (hσ : 0 < σ) (hlam : 0 < lam) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal x ∂temperedStableLevyMeasure α σ lam = ∞ := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  have hle : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal x
        ∂alphaStableLevyMeasure α (σ * Real.exp (-lam)) ≤
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal x ∂temperedStableLevyMeasure α σ lam := by
    rw [alphaStableLevyMeasure_def, temperedStableLevyMeasure_def,
      setLIntegral_withDensity_eq_setLIntegral_mul _
        (measurable_alphaStableLevyDensity α _).ennreal_ofReal ENNReal.measurable_ofReal
        measurableSet_Ioo,
      setLIntegral_withDensity_eq_setLIntegral_mul _
        (measurable_temperedStableLevyDensity α σ lam).ennreal_ofReal ENNReal.measurable_ofReal
        measurableSet_Ioo]
    refine setLIntegral_mono_ae (by fun_prop) <| (ae_restrict_iff' measurableSet_Ioo).mp ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Ioo (0 : ℝ) 1)
    change ENNReal.ofReal (alphaStableLevyDensity α (σ * Real.exp (-lam)) x) * ENNReal.ofReal x ≤
      ENNReal.ofReal (temperedStableLevyDensity α σ lam x) * ENNReal.ofReal x
    rw [alphaStableLevyDensity_of_pos hα0 hα2 (mul_pos hσ (Real.exp_pos _)) hx.1,
      temperedStableLevyDensity_of_pos hα0 hα2 hσ hlam hx.1]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hx.2])) hσ.le)
      (Real.rpow_nonneg hx.1.le _)
  rw [lintegral_Ioo_alphaStableLevyMeasure_eq_top hα1 hα2 (mul_pos hσ (Real.exp_pos _))] at hle
  exact top_unique hle

/-- For `1 ≤ α < 2`, `σ > 0`, and `lam > 0`, `temperedStableLevyMeasure α σ lam` has infinite
variation. -/
theorem not_isFiniteVariationLevyMeasure_temperedStableLevyMeasure {α σ lam : ℝ}
    (hα1 : 1 ≤ α) (hα2 : α < 2) (hσ : 0 < σ) (hlam : 0 < lam) :
    ¬ IsFiniteVariationLevyMeasure (temperedStableLevyMeasure α σ lam) :=
  not_isFiniteVariationLevyMeasure_of_lintegral_Ioo_eq_top
    (lintegral_Ioo_temperedStableLevyMeasure_eq_top hα1 hα2 hσ hlam)

/-- Mean-zero compensated Lévy–Khintchine characteristic exponent
`∫ x > 0, (exp (i t x) - 1 - i t x) d(temperedStableLevyMeasure α σ lam)` of the tempered
spectrally positive `α`-stable Lévy measure. -/
def temperedStableCharExp (α σ lam t : ℝ) : ℂ :=
  ∫ x in Ioi (0 : ℝ),
    (Complex.exp ((t * x : ℝ) * Complex.I) - 1 - (t * x : ℝ) * Complex.I)
      ∂temperedStableLevyMeasure α σ lam

theorem temperedStableCharExp_def (α σ lam t : ℝ) :
    temperedStableCharExp α σ lam t =
      ∫ x in Ioi (0 : ℝ),
        (Complex.exp ((t * x : ℝ) * Complex.I) - 1 - (t * x : ℝ) * Complex.I)
          ∂temperedStableLevyMeasure α σ lam := rfl

/-- The compensated characteristic kernel `x ↦ exp (i t x) - 1 - i t x` is integrable on `(0, ∞)`
against `temperedStableLevyMeasure α σ lam` for all `0 < α < 2`, `σ > 0`, `lam > 0`. -/
theorem integrable_temperedStableCharKernel {α σ lam : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hσ : 0 < σ) (hlam : 0 < lam) (t : ℝ) :
    Integrable
      (fun x : ℝ ↦ Complex.exp ((t * x : ℝ) * Complex.I) - 1 - (t * x : ℝ) * Complex.I)
      ((temperedStableLevyMeasure α σ lam).restrict (Ioi 0)) := by
  rw [temperedStableLevyMeasure_def, restrict_withDensity measurableSet_Ioi,
    integrable_withDensity_iff_integrable_smul'
      (measurable_temperedStableLevyDensity α σ lam).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (temperedStableLevyDensity_nonneg α σ lam _)]
  have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
    ext x; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun hx ↦ if h1 : x < 1 then Or.inl ⟨hx, h1⟩ else Or.inr (not_lt.mp h1),
      fun h ↦ h.elim And.left (zero_lt_one.trans_le)⟩
  change IntegrableOn
    (fun x : ℝ ↦ temperedStableLevyDensity α σ lam x •
      (Complex.exp ((t * x : ℝ) * Complex.I) - 1 - (t * x : ℝ) * Complex.I)) (Ioi 0) volume
  rw [hsplit, integrableOn_union]
  constructor
  · have hpow : IntegrableOn (fun x : ℝ ↦ (t ^ 2 * Real.exp |t| * σ) * x ^ (1 - α)) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith)).const_mul _
    refine hpow.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [norm_smul, Real.norm_of_nonneg (temperedStableLevyDensity_nonneg α σ lam x),
      temperedStableLevyDensity_of_pos hα0 hα2 hσ hlam hx.1]
    have hrem : ‖Complex.exp ((t * x : ℝ) * Complex.I) - 1 - (t * x : ℝ) * Complex.I‖ ≤
        (|t| * x) ^ 2 * Real.exp (|t| * x) := by
      have h0 := Complex.norm_exp_sub_sum_le_norm_mul_exp ((t * x : ℝ) * Complex.I) 2
      simpa [Finset.sum_range_succ, sub_add_eq_sub_sub, norm_mul, abs_mul, abs_of_pos hx.1] using h0
    have he1 : Real.exp (|t| * x) ≤ Real.exp |t| :=
      Real.exp_le_exp.mpr (by nlinarith [abs_nonneg t, hx.2])
    have he2 : Real.exp (-(lam * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
    have hpow_eq : x ^ 2 / x ^ (α + 1) = x ^ (1 - α) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hx.1.le, ← Real.rpow_natCast x 2,
        ← Real.rpow_add hx.1]; congr 1; push_cast; ring
    have hpre : 0 ≤ σ * 1 / x ^ (α + 1) :=
      div_nonneg (mul_nonneg hσ.le zero_le_one) (Real.rpow_nonneg hx.1.le _)
    calc σ * Real.exp (-(lam * x)) / x ^ (α + 1) *
          ‖Complex.exp ((t * x : ℝ) * Complex.I) - 1 - (t * x : ℝ) * Complex.I‖
        ≤ (σ * 1 / x ^ (α + 1)) * ((|t| * x) ^ 2 * Real.exp |t|) :=
          mul_le_mul (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left he2 hσ.le) (Real.rpow_nonneg hx.1.le _))
            (hrem.trans (mul_le_mul_of_nonneg_left he1 (sq_nonneg _))) (norm_nonneg _) hpre
      _ = (t ^ 2 * Real.exp |t| * σ) * (x ^ 2 / x ^ (α + 1)) := by
          rw [mul_pow, sq_abs]; ring
      _ = (t ^ 2 * Real.exp |t| * σ) * x ^ (1 - α) := by rw [hpow_eq]
  · have hexp0 :
        IntegrableOn (fun x : ℝ ↦ (2 + |t| * x) * (σ * Real.exp (-(lam * x)))) (Ici 1) := by
      have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-lam * x)) (Ioi 1) :=
        integrableOn_exp_mul_Ioi (by linarith) 1
      have h2 : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-lam * x)) (Ioi 1) := by
        have hg := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := 1) (b := lam)
          (by norm_num) one_pos hlam
        simpa only [Real.rpow_one, neg_mul] using hg.mono_set (Ioi_subset_Ioi zero_le_one)
      have hsum : IntegrableOn (fun x : ℝ ↦ (2 * σ) * Real.exp (-lam * x) +
          (|t| * σ) * (x * Real.exp (-lam * x))) (Ici 1) :=
        (integrableOn_Ici_iff_integrableOn_Ioi).mpr
          ((h1.const_mul (2 * σ)).add (h2.const_mul (|t| * σ)))
      exact hsum.congr_fun (fun x _ ↦ by rw [← neg_mul]; ring) measurableSet_Ici
    refine hexp0.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx1 : (1 : ℝ) ≤ x := hx
    have hxpos : 0 < x := zero_lt_one.trans_le hx1
    rw [norm_smul, Real.norm_of_nonneg (temperedStableLevyDensity_nonneg α σ lam x),
      temperedStableLevyDensity_of_pos hα0 hα2 hσ hlam hxpos]
    have hker : ‖Complex.exp ((t * x : ℝ) * Complex.I) - 1 - (t * x : ℝ) * Complex.I‖ ≤
        2 + |t| * x := by
      have hce : ‖Complex.exp ((t * x : ℝ) * Complex.I)‖ = 1 := by rw [Complex.norm_exp]; simp
      calc ‖Complex.exp ((t * x : ℝ) * Complex.I) - 1 - (t * x : ℝ) * Complex.I‖
          ≤ ‖Complex.exp ((t * x : ℝ) * Complex.I)‖ + ‖(1 : ℂ)‖ + ‖(t * x : ℝ) * Complex.I‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ = 2 + |t| * x := by
            rw [hce, norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_eq_abs, abs_mul, abs_of_pos hxpos]; ring
    have hden : σ * Real.exp (-(lam * x)) / x ^ (α + 1) ≤ σ * Real.exp (-(lam * x)) :=
      div_le_self (mul_nonneg hσ.le (Real.exp_nonneg _)) (Real.one_le_rpow hx1 (by linarith))
    calc σ * Real.exp (-(lam * x)) / x ^ (α + 1) *
          ‖Complex.exp ((t * x : ℝ) * Complex.I) - 1 - (t * x : ℝ) * Complex.I‖
        ≤ (σ * Real.exp (-(lam * x))) * (2 + |t| * x) :=
          mul_le_mul hden hker (norm_nonneg _) (mul_nonneg hσ.le (Real.exp_nonneg _))
      _ = (2 + |t| * x) * (σ * Real.exp (-(lam * x))) := mul_comm _ _

/-- Explicit real-part identity for `temperedStableCharExp`. -/
theorem re_temperedStableCharExp_eq {α σ lam : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hσ : 0 < σ) (hlam : 0 < lam) (t : ℝ) :
    (temperedStableCharExp α σ lam t).re =
      -∫ x in Ioi (0 : ℝ), (1 - Real.cos (t * x)) * (σ * Real.exp (-(lam * x)) / x ^ (α + 1)) := by
  have hint := integrable_temperedStableCharKernel hα0 hα2 hσ hlam t
  rw [temperedStableCharExp_def, ← RCLike.re_to_complex, ← integral_re hint]
  simp only [RCLike.re_to_complex]
  rw [temperedStableLevyMeasure_def, restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_temperedStableLevyDensity α σ lam).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (temperedStableLevyDensity_nonneg α σ lam x),
    temperedStableLevyDensity_of_pos hα0 hα2 hσ hlam hx, smul_eq_mul]
  simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
    sub_zero]
  ring

/-- **High-frequency real-part decay** of `temperedStableCharExp`: for `|t| ≥ lam`,
`Re ψ(t) ≤ -(σ exp (-π) / (2 π^α)) |t|^α`. -/
theorem re_temperedStableCharExp_le {α σ lam t : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hσ : 0 < σ) (hlam : 0 < lam) (ht : lam ≤ |t|) :
    (temperedStableCharExp α σ lam t).re ≤
      -(σ * Real.exp (-Real.pi) / (2 * Real.pi ^ α)) * |t| ^ α := by
  have ht_pos : 0 < |t| := hlam.trans_le ht
  have hint_full : IntegrableOn
      (fun x : ℝ ↦ (1 - Real.cos (t * x)) * (σ * Real.exp (-(lam * x)) / x ^ (α + 1))) (Ioi 0) := by
    have hre := (integrable_temperedStableCharKernel hα0 hα2 hσ hlam t).re
    rw [temperedStableLevyMeasure_def, restrict_withDensity measurableSet_Ioi,
      integrable_withDensity_iff_integrable_smul'
        (measurable_temperedStableLevyDensity α σ lam).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hre
    change IntegrableOn _ (Ioi 0) volume at hre
    refine hre.neg.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    simp only [Pi.neg_apply, smul_eq_mul]
    change -((ENNReal.ofReal (temperedStableLevyDensity α σ lam x)).toReal *
        RCLike.re (Complex.exp ((t * x : ℝ) * Complex.I) - 1 - (t * x : ℝ) * Complex.I)) =
      (1 - Real.cos (t * x)) * (σ * Real.exp (-(lam * x)) / x ^ (α + 1))
    rw [ENNReal.toReal_ofReal (temperedStableLevyDensity_nonneg α σ lam x),
      temperedStableLevyDensity_of_pos hα0 hα2 hσ hlam hx]
    simp only [RCLike.re_to_complex, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_zero]
    ring
  rw [re_temperedStableCharExp_eq hα0 hα2 hσ hlam t, neg_mul, neg_le_neg_iff]
  let a : ℝ := Real.pi / (2 * |t|)
  let b : ℝ := Real.pi / |t|
  have hab_sub : Icc a b ⊆ Ioi (0 : ℝ) := fun x hx ↦
    lt_of_lt_of_le (by positivity : (0 : ℝ) < a) hx.1
  have hab_le : a ≤ b := div_le_div_of_nonneg_left Real.pi_pos.le ht_pos (by linarith)
  have hlow : ∀ x ∈ Icc a b,
      σ * Real.exp (-Real.pi) / (Real.pi / |t|) ^ (α + 1) ≤
        (1 - Real.cos (t * x)) * (σ * Real.exp (-(lam * x)) / x ^ (α + 1)) := by
    intro x hx
    have hx_pos : 0 < x := hab_sub hx
    have htx_lo : Real.pi / 2 ≤ |t| * x := by
      have := mul_le_mul_of_nonneg_left hx.1 ht_pos.le
      have heq : |t| * a = Real.pi / 2 := by dsimp [a]; field_simp [ht_pos.ne']
      linarith
    have htx_hi : |t| * x ≤ Real.pi := by
      have := mul_le_mul_of_nonneg_left hx.2 ht_pos.le
      have heq : |t| * b = Real.pi := by dsimp [b]; field_simp [ht_pos.ne']
      linarith
    have hcos_nonpos : Real.cos (t * x) ≤ 0 := by
      have habs : Real.cos (t * x) = Real.cos (|t| * x) := by
        rcases le_or_gt 0 t with h0 | h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_neg h0, neg_mul, Real.cos_neg]
      rw [habs]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le htx_lo (by linarith [Real.pi_pos])
    have hexp_ge : Real.exp (-Real.pi) ≤ Real.exp (-(lam * x)) :=
      Real.exp_le_exp.mpr (by nlinarith [ht, hx_pos])
    have hpow_le : x ^ (α + 1) ≤ (Real.pi / |t|) ^ (α + 1) :=
      Real.rpow_le_rpow hx_pos.le hx.2 (by linarith)
    calc σ * Real.exp (-Real.pi) / (Real.pi / |t|) ^ (α + 1)
        ≤ 1 * (σ * Real.exp (-(lam * x)) / x ^ (α + 1)) := by
          rw [one_mul]
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp_ge hσ.le)
            (Real.rpow_pos_of_pos hx_pos _) hpow_le
      _ ≤ (1 - Real.cos (t * x)) * (σ * Real.exp (-(lam * x)) / x ^ (α + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith)
            (div_nonneg (mul_nonneg hσ.le (Real.exp_nonneg _)) (Real.rpow_nonneg hx_pos.le _))
  have hmono1 : ∫ x in Icc a b, (σ * Real.exp (-Real.pi) / (Real.pi / |t|) ^ (α + 1)) ≤
      ∫ x in Icc a b, (1 - Real.cos (t * x)) * (σ * Real.exp (-(lam * x)) / x ^ (α + 1)) :=
    setIntegral_mono_on (integrableOn_const (by simp)) (hint_full.mono_set hab_sub)
      measurableSet_Icc hlow
  have hmono2 : ∫ x in Icc a b,
        (1 - Real.cos (t * x)) * (σ * Real.exp (-(lam * x)) / x ^ (α + 1)) ≤
      ∫ x in Ioi (0 : ℝ),
        (1 - Real.cos (t * x)) * (σ * Real.exp (-(lam * x)) / x ^ (α + 1)) :=
    setIntegral_mono_set hint_full
      ((ae_restrict_iff' measurableSet_Ioi).mpr <| ae_of_all _ fun x hx ↦
        mul_nonneg (by linarith [Real.cos_le_one (t * x)])
          (div_nonneg (mul_nonneg hσ.le (Real.exp_nonneg _)) (Real.rpow_nonneg hx.le _)))
      (Eventually.of_forall hab_sub)
  refine le_trans ?_ (hmono1.trans hmono2)
  rw [setIntegral_const, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab_le),
    smul_eq_mul, Real.div_rpow Real.pi_pos.le ht_pos.le, Real.rpow_add_one Real.pi_pos.ne',
    Real.rpow_add_one ht_pos.ne']
  dsimp [a, b]
  have hpi_pow : Real.pi ^ α ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos α).ne'
  have ht_pow : |t| ^ α ≠ 0 := (Real.rpow_pos_of_pos ht_pos α).ne'
  field_simp [Real.pi_pos.ne', ht_pos.ne', hpi_pow, ht_pow]
  ring_nf; exact le_rfl

/-- Any finite measure `μ` on `ℝ` whose characteristic function decays as `C * exp (-c |t|^α)` for
large `|t|` (`α > 0`, `c > 0`, `C ≥ 0`, `R ≥ 0`) has integrable characteristic function. -/
theorem integrable_charFun_of_exp_rpow_decay {μ : Measure ℝ} [IsFiniteMeasure μ]
    {α c C R : ℝ} (hα : 0 < α) (hc : 0 < c) (hR : 0 ≤ R)
    (hdecay : ∀ t : ℝ, R ≤ |t| → ‖charFun μ t‖ ≤ C * Real.exp (-c * |t| ^ α)) :
    Integrable (charFun μ) := by
  have h1 : IntegrableOn (charFun μ) (Icc (-R) R) :=
    MeasureTheory.continuous_charFun.continuousOn.integrableOn_Icc
  have htail : Integrable (fun t : ℝ ↦ C * Real.exp (-c * |t| ^ α)) := by
    have h0 := (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff hα (q := 0)).mpr (by norm_num)
    simp only [Real.rpow_zero, one_mul] at h0
    have hscale : 0 < c ^ α⁻¹ := Real.rpow_pos_of_pos hc _
    refine ((h0.comp_mul_left' hscale.ne').const_mul C).congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [abs_mul, abs_of_pos hscale, Real.mul_rpow hscale.le (abs_nonneg t),
      ← Real.rpow_mul hc.le, inv_mul_cancel₀ hα.ne', Real.rpow_one, neg_mul]
  have h2 : IntegrableOn (charFun μ) (Icc (-R) R)ᶜ := by
    refine htail.integrableOn.mono' MeasureTheory.continuous_charFun.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
    have hge : R ≤ |t| := by
      rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact hdecay t hge
  rw [← integrableOn_univ, ← union_compl_self (Icc (-R) R)]
  exact h1.union h2

/-- **Fourier density existence from stretched-exponential characteristic-function decay**: any
finite measure `μ` on `ℝ` with `‖charFun μ t‖ ≤ C * exp (-c |t|^α)` for `|t| ≥ R` (`α > 0`,
`c > 0`, `R ≥ 0`) admits the continuous bounded density `μ.charFunDensity`. -/
theorem hasPDF_of_charFun_exp_rpow_decay {μ : Measure ℝ} [IsFiniteMeasure μ]
    {α c C R : ℝ} (hα : 0 < α) (hc : 0 < c) (hR : 0 ≤ R)
    (hdecay : ∀ t : ℝ, R ≤ |t| → ‖charFun μ t‖ ≤ C * Real.exp (-c * |t| ^ α)) :
    μ = volume.withDensity (fun x ↦ ENNReal.ofReal (μ.charFunDensity x)) ∧
      Continuous μ.charFunDensity ∧
      ∃ M : ℝ, ∀ x : ℝ, 0 ≤ μ.charFunDensity x ∧ μ.charFunDensity x ≤ M :=
  ⟨Measure.eq_withDensity_charFunDensity
      (integrable_charFun_of_exp_rpow_decay hα hc hR hdecay),
    Measure.continuous_charFunDensity,
    (2 * Real.pi)⁻¹ * ∫ t, ‖charFun μ t‖, fun x ↦
      ⟨Measure.charFunDensity_nonneg x, Measure.charFunDensity_le μ x⟩⟩

/-- **Fourier density existence for tempered `α`-stable distributions**: if a finite measure `μ` on
`ℝ` has characteristic function `exp (i d t + s * temperedStableCharExp α σ lam t)` with
`0 < α < 2`, `σ > 0`, `lam > 0`, `s > 0`, then `charFun μ` is integrable and `μ` admits the
continuous bounded probability density `μ.charFunDensity` given by the inverse Fourier transform. -/
theorem hasPDF_of_charFun_temperedStable {μ : Measure ℝ} [IsFiniteMeasure μ]
    {α σ lam s d : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hσ : 0 < σ) (hlam : 0 < lam) (hs : 0 < s)
    (hcf : ∀ t : ℝ, charFun μ t =
      Complex.exp ((d * t : ℝ) * Complex.I + s * temperedStableCharExp α σ lam t)) :
    Integrable (charFun μ) ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (μ.charFunDensity x)) ∧
      Continuous μ.charFunDensity ∧
      ∃ M : ℝ, ∀ x : ℝ, 0 ≤ μ.charFunDensity x ∧ μ.charFunDensity x ≤ M := by
  let c : ℝ := s * (σ * Real.exp (-Real.pi) / (2 * Real.pi ^ α))
  have hc : 0 < c := by positivity
  have hdecay : ∀ t : ℝ, lam ≤ |t| → ‖charFun μ t‖ ≤ 1 * Real.exp (-c * |t| ^ α) := by
    intro t ht
    rw [one_mul, hcf t, Complex.norm_exp]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, zero_add]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left (re_temperedStableCharExp_le hα0 hα2 hσ hlam ht) hs.le
    linarith [show -c * |t| ^ α = s * (-(σ * Real.exp (-Real.pi) / (2 * Real.pi ^ α)) * |t| ^ α) by
      dsimp [c]; ring]
  exact ⟨integrable_charFun_of_exp_rpow_decay hα0 hc hlam.le hdecay,
    hasPDF_of_charFun_exp_rpow_decay hα0 hc hlam.le hdecay⟩

end TemperedStable

end ProbabilityTheory
