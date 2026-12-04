module

public import PaperLib.Probability.Ergodic.ExtendedSubadditive
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Extended Logarithmic Integral and Szegő Geometric Mean

For a measure `μ` on a measurable space `α` and a weight function `w : α → ℝ`, the classical
Szegő geometric mean $\exp\bigl(\int \log w\,d\mu\bigr)$ requires integrating the extended-real
logarithm `MeasureTheory.erealLog ∘ w : α → EReal` (which takes value `⊥` on `(-∞, 0]`) without
succumbing to real-logarithm totalization (`Real.log 0 = 0`, `Real.log (-x) = Real.log x`).

This module develops the extended logarithmic integral and Szegő geometric mean under standard Lean
axioms:

- `MeasureTheory.extendedLogIntegral`: the extended Lebesgue integral of `erealLog ∘ w` in `EReal`,
  defined as the difference of the `ℝ≥0∞` lower Lebesgue integrals of the positive part
  `ENNReal.ofReal (Real.posLog (max (w x) 0))` and negative part
  `if w x ≤ 0 then ⊤ else ENNReal.ofReal (max (-Real.log (w x)) 0)`.
- `MeasureTheory.szegoGeometricMean`: the Szegő geometric mean
  `(EReal.exp (extendedLogIntegral μ w)).toReal : ℝ`.
- Finiteness and Bochner-integral identification (`MeasureTheory.bot_lt_extendedLogIntegral_iff`,
  `MeasureTheory.extendedLogIntegral_eq_coe_integral`,
  `MeasureTheory.szegoGeometricMean_eq_exp_integral`): for `0 ≤ᵐ[μ] w` with `Integrable w μ`,
  `⊥ < extendedLogIntegral μ w` holds if and only if `0 < w x` `μ`-almost everywhere and
  `Real.log ∘ w` is `μ`-integrable, in which case `extendedLogIntegral μ w` agrees with the
  Bochner integral `∫ x, Real.log (w x) ∂μ`.
- Monotonicity, evaluation on constants, and multiplicativity
  (`MeasureTheory.extendedLogIntegral_mono_ae`, `MeasureTheory.szegoGeometricMean_mono_ae`,
  `MeasureTheory.extendedLogIntegral_const`, `MeasureTheory.szegoGeometricMean_const`,
  `MeasureTheory.extendedLogIntegral_mul`, `MeasureTheory.szegoGeometricMean_mul`,
  `MeasureTheory.extendedLogIntegral_const_mul`, `MeasureTheory.szegoGeometricMean_const_mul`).
- Extended Jensen inequality (`MeasureTheory.szegoGeometricMean_le_integral`,
  `MeasureTheory.extendedLogIntegral_le_erealLog_integral`), right-continuity under positive
  shifts `w + η` as `η → 0⁺` (`MeasureTheory.tendsto_extendedLogIntegral_add_pos`,
  `MeasureTheory.tendsto_szegoGeometricMean_add_pos`), and multiplicative product bounds
  (`MeasureTheory.szegoGeometricMean_mul_le_integral`,
  `MeasureTheory.szegoGeometricMean_le_of_mul`).
- Non-atomic Lebesgue probability witnesses on `[0, 1]` exhibiting strict Jensen inequality for a
  finite negative logarithmic integral and separating `szegoGeometricMean` from the totalized
  expression `Real.exp (∫ x, Real.log (w x) ∂μ)` on weights vanishing on a set of positive measure.

## Main declarations

- `MeasureTheory.extendedLogIntegral`, `MeasureTheory.extendedLogIntegral_def`
- `MeasureTheory.szegoGeometricMean`, `MeasureTheory.szegoGeometricMean_def`
- `MeasureTheory.extendedLogIntegral_congr_ae`, `MeasureTheory.szegoGeometricMean_congr_ae`
- `MeasureTheory.extendedLogIntegral_lt_top_of_integrable_posPart`,
  `MeasureTheory.extendedLogIntegral_lt_top_of_integrable`
- `MeasureTheory.bot_lt_extendedLogIntegral_iff`,
  `MeasureTheory.extendedLogIntegral_eq_coe_integral`,
  `MeasureTheory.szegoGeometricMean_eq_exp_integral`
- `MeasureTheory.szegoGeometricMean_eq_zero_of_eq_bot`,
  `MeasureTheory.szegoGeometricMean_nonneg`, `MeasureTheory.szegoGeometricMean_pos_iff`,
  `MeasureTheory.szegoGeometricMean_pos_iff_integrable_log`
- `MeasureTheory.extendedLogIntegral_mono_ae`, `MeasureTheory.szegoGeometricMean_mono_ae`
- `MeasureTheory.extendedLogIntegral_const`, `MeasureTheory.szegoGeometricMean_const`,
  `MeasureTheory.extendedLogIntegral_mul`, `MeasureTheory.szegoGeometricMean_mul`,
  `MeasureTheory.extendedLogIntegral_const_mul`, `MeasureTheory.szegoGeometricMean_const_mul`
- `MeasureTheory.szegoGeometricMean_le_integral`,
  `MeasureTheory.extendedLogIntegral_le_erealLog_integral`
- `MeasureTheory.tendsto_extendedLogIntegral_add_pos`,
  `MeasureTheory.tendsto_szegoGeometricMean_add_pos`
- `MeasureTheory.szegoGeometricMean_mul_le_integral`,
  `MeasureTheory.szegoGeometricMean_le_of_mul`,
  `MeasureTheory.szegoGeometricMean_le_of_mul_of_nonneg`
- `MeasureTheory.exists_pos_ae_neg_extendedLogIntegral_strict_jensen`,
  `MeasureTheory.exists_vanishing_szegoGeometricMean_ne_exp_integral_log`
-/

public section

open Filter Function Set
open scoped ENNReal Topology

namespace MeasureTheory

section Basic

variable {α : Type*} [MeasurableSpace α]

private noncomputable def posLogIntegrand (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.posLog (max t 0))

private noncomputable def negLogIntegrand (t : ℝ) : ℝ≥0∞ :=
  if t ≤ 0 then ⊤ else ENNReal.ofReal (max (-Real.log t) 0)

private noncomputable def posLogLintegral (μ : Measure α) (w : α → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, posLogIntegrand (w x) ∂μ

private noncomputable def negLogLintegral (μ : Measure α) (w : α → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, negLogIntegrand (w x) ∂μ

/-- Extended Lebesgue integral in `EReal` of the extended-real logarithm `erealLog ∘ w` with
respect to `μ`, defined as the difference between the positive-part lower Lebesgue integral
`∫⁻ x, ENNReal.ofReal (Real.posLog (max (w x) 0)) ∂μ` and the negative-part lower Lebesgue integral
`∫⁻ x, (if w x ≤ 0 then ⊤ else ENNReal.ofReal (max (-Real.log (w x)) 0)) ∂μ`. -/
noncomputable def extendedLogIntegral (μ : Measure α) (w : α → ℝ) : EReal :=
  ((∫⁻ x, ENNReal.ofReal (Real.posLog (max (w x) 0)) ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ x, (if w x ≤ 0 then (⊤ : ℝ≥0∞)
      else ENNReal.ofReal (max (-Real.log (w x)) 0)) ∂μ : ℝ≥0∞) : EReal)

/-- Definitional expansion of `extendedLogIntegral`. -/
lemma extendedLogIntegral_def (μ : Measure α) (w : α → ℝ) :
    extendedLogIntegral μ w =
      ((∫⁻ x, ENNReal.ofReal (Real.posLog (max (w x) 0)) ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ x, (if w x ≤ 0 then (⊤ : ℝ≥0∞)
          else ENNReal.ofReal (max (-Real.log (w x)) 0)) ∂μ : ℝ≥0∞) : EReal) := by
  rfl

private lemma extendedLogIntegral_eq_sub (μ : Measure α) (w : α → ℝ) :
    extendedLogIntegral μ w = (posLogLintegral μ w : EReal) - (negLogLintegral μ w : EReal) :=
  rfl

/-- The Szegő geometric mean `(EReal.exp (extendedLogIntegral μ w)).toReal` of `w : α → ℝ` with
respect to `μ`. -/
noncomputable def szegoGeometricMean (μ : Measure α) (w : α → ℝ) : ℝ :=
  (EReal.exp (extendedLogIntegral μ w)).toReal

/-- Definitional expansion of `szegoGeometricMean`. -/
lemma szegoGeometricMean_def (μ : Measure α) (w : α → ℝ) :
    szegoGeometricMean μ w = (EReal.exp (extendedLogIntegral μ w)).toReal := by
  rfl

private lemma continuous_posLog_max_zero : Continuous (fun t : ℝ ↦ Real.posLog (max t 0)) :=
  Real.continuous_posLog.comp (continuous_id.max continuous_const)

private lemma measurable_posLogIntegrand : Measurable posLogIntegrand :=
  ENNReal.measurable_ofReal.comp continuous_posLog_max_zero.measurable

private lemma measurable_negLogIntegrand : Measurable negLogIntegrand :=
  Measurable.ite measurableSet_Iic measurable_const
    (ENNReal.measurable_ofReal.comp ((Real.measurable_log.neg).max measurable_const))

private lemma posLog_max_zero_le (t : ℝ) : Real.posLog (max t 0) ≤ max t 0 := by
  calc Real.posLog (max t 0) ≤ |max t 0| := Real.posLog_le_abs (max t 0)
    _ = max t 0 := abs_of_nonneg (le_max_right t 0)

private lemma posLogIntegrand_mono {a b : ℝ} (hab : a ≤ b) :
    posLogIntegrand a ≤ posLogIntegrand b := by
  refine ENNReal.ofReal_le_ofReal ?_
  exact Real.posLog_le_posLog (by linarith [le_max_right a 0]) (max_le_max_right 0 hab)

private lemma negLogIntegrand_anti {a b : ℝ} (hab : a ≤ b) :
    negLogIntegrand b ≤ negLogIntegrand a := by
  unfold negLogIntegrand
  by_cases ha : a ≤ 0
  · simp [ha]
  · have ha_pos : 0 < a := lt_of_not_ge ha
    have hb_pos : 0 < b := ha_pos.trans_le hab
    simp only [ha, hb_pos.not_ge, ↓reduceIte]
    refine ENNReal.ofReal_le_ofReal (max_le_max_right 0 ?_)
    exact neg_le_neg (Real.log_le_log ha_pos hab)

private lemma ereal_sub_mono {p₁ p₂ n₁ n₂ : ℝ≥0∞} (hp : p₁ ≤ p₂) (hn : n₂ ≤ n₁) :
    (p₁ : EReal) - (n₁ : EReal) ≤ (p₂ : EReal) - (n₂ : EReal) := by
  by_cases hn1 : n₁ = ⊤
  · subst hn1
    simp
  · have hn2 : n₂ ≠ ⊤ := ne_top_of_le_ne_top hn1 hn
    by_cases hp2 : p₂ = ⊤
    · subst hp2
      rw [EReal.coe_ennreal_top, EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hn2)]
      exact le_top
    · have hp1 : p₁ ≠ ⊤ := ne_top_of_le_ne_top hp2 hp
      rw [← EReal.coe_ennreal_toReal hp1, ← EReal.coe_ennreal_toReal hp2,
        ← EReal.coe_ennreal_toReal hn1, ← EReal.coe_ennreal_toReal hn2,
        ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact sub_le_sub (ENNReal.toReal_mono hp2 hp) (ENNReal.toReal_mono hn1 hn)

/-- Under the zero measure, `extendedLogIntegral` vanishes identically. -/
@[simp, grind =]
theorem extendedLogIntegral_measure_zero (w : α → ℝ) :
    extendedLogIntegral (0 : Measure α) w = 0 := by
  simp [extendedLogIntegral]

/-- Under the zero measure, `szegoGeometricMean` equals `1`. -/
@[simp, grind =]
theorem szegoGeometricMean_measure_zero (w : α → ℝ) :
    szegoGeometricMean (0 : Measure α) w = 1 := by
  simp [szegoGeometricMean]

/-- For the constant unit weight `1`, `extendedLogIntegral` vanishes on any measure. -/
@[simp, grind =]
theorem extendedLogIntegral_one (μ : Measure α) :
    extendedLogIntegral μ (fun _ ↦ (1 : ℝ)) = 0 := by
  have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
  simp [extendedLogIntegral, h1]

/-- For the constant unit weight `1`, `szegoGeometricMean` equals `1` on any measure. -/
@[simp, grind =]
theorem szegoGeometricMean_one (μ : Measure α) :
    szegoGeometricMean μ (fun _ ↦ (1 : ℝ)) = 1 := by
  simp [szegoGeometricMean]

/-- On any nonzero measure, the identically zero weight has `extendedLogIntegral` equal to `⊥`. -/
@[simp, grind =]
theorem extendedLogIntegral_zero (μ : Measure α) [NeZero μ] :
    extendedLogIntegral μ (fun _ ↦ (0 : ℝ)) = ⊥ := by
  have hμ : μ univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (NeZero.ne μ)
  simp [extendedLogIntegral, lintegral_const, ENNReal.top_mul hμ]

/-- On any nonzero measure, the identically zero weight has `szegoGeometricMean` equal to `0`. -/
@[simp, grind =]
theorem szegoGeometricMean_zero (μ : Measure α) [NeZero μ] :
    szegoGeometricMean μ (fun _ ↦ (0 : ℝ)) = 0 := by
  simp [szegoGeometricMean]

/-- `extendedLogIntegral` respects `μ`-almost-everywhere equality of weights. -/
theorem extendedLogIntegral_congr_ae {μ : Measure α} {w₁ w₂ : α → ℝ} (h : w₁ =ᵐ[μ] w₂) :
    extendedLogIntegral μ w₁ = extendedLogIntegral μ w₂ := by
  rw [extendedLogIntegral_eq_sub, extendedLogIntegral_eq_sub]
  have hp : posLogLintegral μ w₁ = posLogLintegral μ w₂ :=
    lintegral_congr_ae (h.mono fun x hx ↦ by simp [posLogIntegrand, hx])
  have hn : negLogLintegral μ w₁ = negLogLintegral μ w₂ :=
    lintegral_congr_ae (h.mono fun x hx ↦ by simp [negLogIntegrand, hx])
  rw [hp, hn]

/-- `szegoGeometricMean` respects `μ`-almost-everywhere equality of weights. -/
theorem szegoGeometricMean_congr_ae {μ : Measure α} {w₁ w₂ : α → ℝ} (h : w₁ =ᵐ[μ] w₂) :
    szegoGeometricMean μ w₁ = szegoGeometricMean μ w₂ := by
  rw [szegoGeometricMean_def, szegoGeometricMean_def, extendedLogIntegral_congr_ae h]

private lemma posLogLintegral_lt_top_of_integrable_posPart {μ : Measure α} {w : α → ℝ}
    (hw : Integrable (fun x ↦ max (w x) 0) μ) :
    posLogLintegral μ w < ⊤ := by
  calc posLogLintegral μ w
      ≤ ∫⁻ x, ENNReal.ofReal (max (w x) 0) ∂μ :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (posLog_max_zero_le (w x))
    _ < ⊤ :=
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ le_max_right _ _)).mp
          hw.hasFiniteIntegral

/-- If the positive part `fun x ↦ max (w x) 0` is `μ`-integrable, then
`extendedLogIntegral μ w < ⊤`. -/
theorem extendedLogIntegral_lt_top_of_integrable_posPart {μ : Measure α} {w : α → ℝ}
    (hw : Integrable (fun x ↦ max (w x) 0) μ) :
    extendedLogIntegral μ w < ⊤ := by
  have hp_ne : (posLogLintegral μ w : EReal) ≠ ⊤ :=
    EReal.coe_ennreal_eq_top_iff.not.mpr (posLogLintegral_lt_top_of_integrable_posPart hw).ne
  have hle : extendedLogIntegral μ w ≤ (posLogLintegral μ w : EReal) := by
    simpa [extendedLogIntegral_eq_sub] using
      ereal_sub_mono (le_refl (posLogLintegral μ w)) (zero_le (a := negLogLintegral μ w))
  exact hle.trans_lt hp_ne.lt_top

/-- If `w` is `μ`-integrable, then `extendedLogIntegral μ w < ⊤`. -/
theorem extendedLogIntegral_lt_top_of_integrable {μ : Measure α} {w : α → ℝ}
    (hw : Integrable w μ) :
    extendedLogIntegral μ w < ⊤ :=
  extendedLogIntegral_lt_top_of_integrable_posPart (hw.sup (integrable_zero α ℝ μ))

/-- Whenever `extendedLogIntegral μ w < ⊤`, `ENNReal.ofReal (szegoGeometricMean μ w)` recovers
`EReal.exp (extendedLogIntegral μ w)`. -/
theorem ofReal_szegoGeometricMean {μ : Measure α} {w : α → ℝ}
    (hlt : extendedLogIntegral μ w < ⊤) :
    ENNReal.ofReal (szegoGeometricMean μ w) = EReal.exp (extendedLogIntegral μ w) :=
  ENNReal.ofReal_toReal (EReal.exp_lt_top_iff.mpr hlt).ne

/-- When `extendedLogIntegral μ w = ⊥`, `szegoGeometricMean μ w = 0`. -/
theorem szegoGeometricMean_eq_zero_of_eq_bot {μ : Measure α} {w : α → ℝ}
    (hbot : extendedLogIntegral μ w = ⊥) :
    szegoGeometricMean μ w = 0 := by
  simp [szegoGeometricMean, hbot]

/-- The Szegő geometric mean is always nonnegative. -/
theorem szegoGeometricMean_nonneg (μ : Measure α) (w : α → ℝ) :
    0 ≤ szegoGeometricMean μ w :=
  ENNReal.toReal_nonneg

/-- For a `μ`-integrable weight `w`, `0 < szegoGeometricMean μ w` holds if and only if
`⊥ < extendedLogIntegral μ w`. -/
theorem szegoGeometricMean_pos_iff {μ : Measure α} {w : α → ℝ} (hw : Integrable w μ) :
    0 < szegoGeometricMean μ w ↔ ⊥ < extendedLogIntegral μ w := by
  have hlt : EReal.exp (extendedLogIntegral μ w) < ⊤ :=
    EReal.exp_lt_top_iff.mpr (extendedLogIntegral_lt_top_of_integrable hw)
  rw [szegoGeometricMean_def, ENNReal.toReal_pos_iff, and_iff_left hlt, EReal.zero_lt_exp_iff]

/-- For a `μ`-integrable weight `w`, `1 ≤ szegoGeometricMean μ w` holds if and only if
`0 ≤ extendedLogIntegral μ w`. -/
theorem one_le_szegoGeometricMean_iff {μ : Measure α} {w : α → ℝ} (hw : Integrable w μ) :
    1 ≤ szegoGeometricMean μ w ↔ 0 ≤ extendedLogIntegral μ w := by
  have hlt := extendedLogIntegral_lt_top_of_integrable hw
  rw [← ENNReal.ofReal_le_ofReal_iff (szegoGeometricMean_nonneg μ w), ENNReal.ofReal_one,
    ofReal_szegoGeometricMean hlt, EReal.one_le_exp_iff]

end Basic

section FinitenessAndBochner

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {w : α → ℝ}

private lemma bot_lt_sub_iff_of_lt_top {p n : ℝ≥0∞} (hp : p < ⊤) :
    ⊥ < (p : EReal) - (n : EReal) ↔ n < ⊤ := by
  constructor
  · intro h
    by_contra hn
    rw [not_lt_top_iff] at hn
    subst hn
    simp at h
  · intro hn
    rw [← EReal.coe_ennreal_toReal hp.ne, ← EReal.coe_ennreal_toReal hn.ne, ← EReal.coe_sub]
    exact EReal.bot_lt_coe _

private lemma norm_log_eq_posLog_add_negLog {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal ‖Real.log t‖ = posLogIntegrand t + negLogIntegrand t := by
  have hmax : max t 0 = t := max_eq_left ht.le
  simp only [posLogIntegrand, negLogIntegrand, ht.not_ge, ↓reduceIte, hmax, Real.norm_eq_abs,
    Real.posLog_apply]
  rw [← ENNReal.ofReal_add (le_max_left 0 _) (le_max_right _ 0)]
  congr 1
  by_cases hlog : 0 ≤ Real.log t
  · rw [abs_of_nonneg hlog, max_eq_right hlog, max_eq_right (by linarith), add_zero]
  · have hle : Real.log t ≤ 0 := le_of_not_ge hlog
    rw [abs_of_nonpos hle, max_eq_left hle, max_eq_left (by linarith), zero_add]

/-- For a `μ`-integrable, `μ`-almost-everywhere nonnegative weight `w`,
`⊥ < extendedLogIntegral μ w` holds if and only if `0 < w x` for `μ`-almost every `x` and
`fun x ↦ Real.log (w x)` is `μ`-integrable. -/
theorem bot_lt_extendedLogIntegral_iff (hw : Integrable w μ) (hnonneg : 0 ≤ᵐ[μ] w) :
    ⊥ < extendedLogIntegral μ w ↔
      (∀ᵐ x ∂μ, 0 < w x) ∧ Integrable (fun x ↦ Real.log (w x)) μ := by
  let w₀ : α → ℝ := fun x ↦ max (hw.aemeasurable.mk w x) 0
  have hw₀_meas : Measurable w₀ := hw.aemeasurable.measurable_mk.max measurable_const
  have hw_ae : w =ᵐ[μ] w₀ := by
    filter_upwards [hw.aemeasurable.ae_eq_mk, hnonneg] with x hmk hx
    have hx0 : 0 ≤ w x := hx
    dsimp [w₀]
    rw [← hmk, max_eq_left hx0]
  have hw₀_int : Integrable w₀ μ := hw.congr hw_ae
  have hpos_iff : (∀ᵐ x ∂μ, 0 < w x) ↔ (∀ᵐ x ∂μ, 0 < w₀ x) :=
    eventually_congr (hw_ae.mono fun x hx ↦ by rw [hx])
  have hlog_iff : Integrable (fun x ↦ Real.log (w x)) μ ↔
      Integrable (fun x ↦ Real.log (w₀ x)) μ :=
    integrable_congr (hw_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [extendedLogIntegral_congr_ae hw_ae, hpos_iff, hlog_iff, extendedLogIntegral_eq_sub,
    bot_lt_sub_iff_of_lt_top (posLogLintegral_lt_top_of_integrable_posPart
      (hw₀_int.sup (integrable_zero α ℝ μ)))]
  constructor
  · intro hn_lt
    have hae_pos : ∀ᵐ x ∂μ, 0 < w₀ x := by
      rw [ae_iff]
      have hsub : {x | ¬ 0 < w₀ x} = w₀ ⁻¹' Iic 0 := by ext x; simp
      rw [hsub]
      by_contra hmeas_ne
      have hmeas_set : MeasurableSet (w₀ ⁻¹' Iic 0) := hw₀_meas measurableSet_Iic
      have htop : negLogLintegral μ w₀ = ⊤ := by
        refine top_unique ?_
        calc (⊤ : ℝ≥0∞)
            = ⊤ * μ (w₀ ⁻¹' Iic 0) := (ENNReal.top_mul hmeas_ne).symm
          _ = ∫⁻ _ in w₀ ⁻¹' Iic 0, (⊤ : ℝ≥0∞) ∂μ := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ x in w₀ ⁻¹' Iic 0, negLogIntegrand (w₀ x) ∂μ :=
                setLIntegral_mono' hmeas_set fun x hx ↦ by
                  have hx0 : w₀ x ≤ 0 := mem_preimage.mp hx
                  simp [negLogIntegrand, hx0]
          _ ≤ negLogLintegral μ w₀ := setLIntegral_le_lintegral _ _
      exact hn_lt.ne htop
    refine ⟨hae_pos, (Real.measurable_log.comp hw₀_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hae_norm : (fun x ↦ ENNReal.ofReal ‖Real.log (w₀ x)‖) =ᵐ[μ]
        fun x ↦ posLogIntegrand (w₀ x) + negLogIntegrand (w₀ x) :=
      hae_pos.mono fun x hx ↦ norm_log_eq_posLog_add_negLog hx
    have hmp : Measurable (fun x ↦ posLogIntegrand (w₀ x)) :=
      measurable_posLogIntegrand.comp hw₀_meas
    rw [lintegral_congr_ae hae_norm, lintegral_add_left hmp]
    exact ENNReal.add_lt_top.mpr
      ⟨posLogLintegral_lt_top_of_integrable_posPart (hw₀_int.sup (integrable_zero α ℝ μ)), hn_lt⟩
  · rintro ⟨hae_pos, hlog_int⟩
    have hae_le : (fun x ↦ negLogIntegrand (w₀ x)) ≤ᵐ[μ]
        fun x ↦ ENNReal.ofReal ‖Real.log (w₀ x)‖ := by
      filter_upwards [hae_pos] with x hx
      rw [norm_log_eq_posLog_add_negLog hx]
      exact le_add_self
    exact (lintegral_mono_ae hae_le).trans_lt
      ((hasFiniteIntegral_iff_norm _).mp hlog_int.hasFiniteIntegral)

/-- For a `μ`-integrable, `μ`-almost-everywhere nonnegative weight `w`,
`0 < szegoGeometricMean μ w` holds if and only if `0 < w x` `μ`-almost everywhere and
`fun x ↦ Real.log (w x)` is `μ`-integrable. -/
theorem szegoGeometricMean_pos_iff_integrable_log (hw : Integrable w μ) (hnonneg : 0 ≤ᵐ[μ] w) :
    0 < szegoGeometricMean μ w ↔
      (∀ᵐ x ∂μ, 0 < w x) ∧ Integrable (fun x ↦ Real.log (w x)) μ :=
  (szegoGeometricMean_pos_iff hw).trans (bot_lt_extendedLogIntegral_iff hw hnonneg)

/-- Whenever `0 < w x` `μ`-almost everywhere and `fun x ↦ Real.log (w x)` is `μ`-integrable,
`extendedLogIntegral μ w` equals `((∫ x, Real.log (w x) ∂μ : ℝ) : EReal)`. -/
theorem extendedLogIntegral_eq_coe_integral (hpos : ∀ᵐ x ∂μ, 0 < w x)
    (hlog : Integrable (fun x ↦ Real.log (w x)) μ) :
    extendedLogIntegral μ w = ((∫ x, Real.log (w x) ∂μ : ℝ) : EReal) := by
  let f : α → ℝ := fun x ↦ Real.log (w x)
  let g₁ : α → ℝ := fun x ↦ max (f x) 0
  let g₂ : α → ℝ := fun x ↦ max (-f x) 0
  have hg₁_int : Integrable g₁ μ := hlog.sup (integrable_zero α ℝ μ)
  have hg₂_int : Integrable g₂ μ := hlog.neg.sup (integrable_zero α ℝ μ)
  have hp_ae : (fun x ↦ posLogIntegrand (w x)) =ᵐ[μ] fun x ↦ ENNReal.ofReal (g₁ x) := by
    filter_upwards [hpos] with x hx
    simp [posLogIntegrand, Real.posLog_apply, max_eq_left hx.le, g₁, f, max_comm]
  have hn_ae : (fun x ↦ negLogIntegrand (w x)) =ᵐ[μ] fun x ↦ ENNReal.ofReal (g₂ x) := by
    filter_upwards [hpos] with x hx
    simp [negLogIntegrand, hx.not_ge, g₂, f]
  have hp_eq : posLogLintegral μ w = ENNReal.ofReal (∫ x, g₁ x ∂μ) := by
    rw [posLogLintegral, lintegral_congr_ae hp_ae,
      ← ofReal_integral_eq_lintegral_ofReal hg₁_int (Eventually.of_forall fun _ ↦ le_max_right _ _)]
  have hn_eq : negLogLintegral μ w = ENNReal.ofReal (∫ x, g₂ x ∂μ) := by
    rw [negLogLintegral, lintegral_congr_ae hn_ae,
      ← ofReal_integral_eq_lintegral_ofReal hg₂_int (Eventually.of_forall fun _ ↦ le_max_right _ _)]
  have hg₁_nonneg : 0 ≤ ∫ x, g₁ x ∂μ := integral_nonneg fun _ ↦ le_max_right _ _
  have hg₂_nonneg : 0 ≤ ∫ x, g₂ x ∂μ := integral_nonneg fun _ ↦ le_max_right _ _
  rw [extendedLogIntegral_eq_sub, hp_eq, hn_eq, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    max_eq_left hg₁_nonneg, max_eq_left hg₂_nonneg, ← EReal.coe_sub, ← integral_sub hg₁_int hg₂_int]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp [g₁, g₂, f]
  by_cases hfx : 0 ≤ Real.log (w x)
  · rw [max_eq_left hfx, max_eq_right (by linarith), sub_zero]
  · have hle : Real.log (w x) ≤ 0 := le_of_not_ge hfx
    rw [max_eq_right hle, max_eq_left (by linarith), zero_sub, neg_neg]

/-- Whenever `0 < w x` `μ`-almost everywhere and `fun x ↦ Real.log (w x)` is `μ`-integrable,
`szegoGeometricMean μ w = Real.exp (∫ x, Real.log (w x) ∂μ)`. -/
theorem szegoGeometricMean_eq_exp_integral (hpos : ∀ᵐ x ∂μ, 0 < w x)
    (hlog : Integrable (fun x ↦ Real.log (w x)) μ) :
    szegoGeometricMean μ w = Real.exp (∫ x, Real.log (w x) ∂μ) := by
  rw [szegoGeometricMean_def, extendedLogIntegral_eq_coe_integral hpos hlog, EReal.exp_coe,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]

end FinitenessAndBochner

section MonotonicityConstAndMul

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `extendedLogIntegral` is monotone with respect to `μ`-almost-everywhere pointwise inequality. -/
@[gcongr]
theorem extendedLogIntegral_mono_ae {w₁ w₂ : α → ℝ} (hle : w₁ ≤ᵐ[μ] w₂) :
    extendedLogIntegral μ w₁ ≤ extendedLogIntegral μ w₂ := by
  rw [extendedLogIntegral_eq_sub, extendedLogIntegral_eq_sub]
  exact ereal_sub_mono
    (lintegral_mono_ae (hle.mono fun _ hx ↦ posLogIntegrand_mono hx))
    (lintegral_mono_ae (hle.mono fun _ hx ↦ negLogIntegrand_anti hx))

/-- `szegoGeometricMean` is monotone with respect to `μ`-almost-everywhere pointwise inequality
whenever the upper weight is `μ`-integrable. -/
@[gcongr]
theorem szegoGeometricMean_mono_ae {w₁ w₂ : α → ℝ} (hle : w₁ ≤ᵐ[μ] w₂) (hw₂ : Integrable w₂ μ) :
    szegoGeometricMean μ w₁ ≤ szegoGeometricMean μ w₂ := by
  have hlt : EReal.exp (extendedLogIntegral μ w₂) < ⊤ :=
    EReal.exp_lt_top_iff.mpr (extendedLogIntegral_lt_top_of_integrable hw₂)
  exact ENNReal.toReal_mono hlt.ne (EReal.exp_monotone (extendedLogIntegral_mono_ae hle))

/-- On a probability space, `extendedLogIntegral` of `c > 0` equals `(Real.log c : EReal)`. -/
theorem extendedLogIntegral_const_of_pos [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c) :
    extendedLogIntegral μ (fun _ ↦ c) = (Real.log c : EReal) := by
  rw [extendedLogIntegral_eq_coe_integral (Eventually.of_forall fun _ ↦ hc) (integrable_const _),
    integral_const, probReal_univ, one_smul]

/-- On a probability space, `extendedLogIntegral` of a nonpositive constant `c ≤ 0` equals `⊥`. -/
theorem extendedLogIntegral_const_of_nonpos [IsProbabilityMeasure μ] {c : ℝ} (hc : c ≤ 0) :
    extendedLogIntegral μ (fun _ ↦ c) = ⊥ := by
  simp [extendedLogIntegral, hc, lintegral_const]

/-- On a probability space, `extendedLogIntegral` of any constant `c : ℝ` equals `erealLog c`. -/
theorem extendedLogIntegral_const [IsProbabilityMeasure μ] (c : ℝ) :
    extendedLogIntegral μ (fun _ ↦ c) = erealLog c := by
  by_cases hc : c ≤ 0
  · rw [extendedLogIntegral_const_of_nonpos hc, erealLog_of_nonpos hc]
  · have hc_pos : 0 < c := lt_of_not_ge hc
    rw [extendedLogIntegral_const_of_pos hc_pos, erealLog_of_pos hc_pos]

/-- On a probability space, `szegoGeometricMean` of any constant `c : ℝ` equals `max c 0`. -/
theorem szegoGeometricMean_const [IsProbabilityMeasure μ] (c : ℝ) :
    szegoGeometricMean μ (fun _ ↦ c) = max c 0 := by
  rw [szegoGeometricMean_def, extendedLogIntegral_const]
  by_cases hc : c ≤ 0
  · rw [erealLog_of_nonpos hc, max_eq_right hc]
    simp
  · have hc_pos : 0 < c := lt_of_not_ge hc
    rw [erealLog_of_pos hc_pos, max_eq_left hc_pos.le, EReal.exp_coe, Real.exp_log hc_pos,
      ENNReal.toReal_ofReal hc_pos.le]

/-- On a probability space, `szegoGeometricMean` of a nonnegative constant `c ≥ 0` equals `c`. -/
theorem szegoGeometricMean_const_of_nonneg [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c) :
    szegoGeometricMean μ (fun _ ↦ c) = c := by
  rw [szegoGeometricMean_const, max_eq_left hc]

/-- On a probability space, `szegoGeometricMean` of a positive constant `c > 0` equals `c`. -/
theorem szegoGeometricMean_const_of_pos [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c) :
    szegoGeometricMean μ (fun _ ↦ c) = c :=
  szegoGeometricMean_const_of_nonneg hc.le

/-- On a probability space, `szegoGeometricMean` of a nonpositive constant `c ≤ 0` equals `0`. -/
theorem szegoGeometricMean_const_of_nonpos [IsProbabilityMeasure μ] {c : ℝ} (hc : c ≤ 0) :
    szegoGeometricMean μ (fun _ ↦ c) = 0 := by
  rw [szegoGeometricMean_const, max_eq_right hc]

private lemma integrable_posLog_max_zero_of_integrable {u : α → ℝ} (hu : Integrable u μ) :
    Integrable (fun x ↦ Real.posLog (max (u x) 0)) μ := by
  have hu_max : Integrable (fun x ↦ max (u x) 0) μ := hu.sup (integrable_zero α ℝ μ)
  refine hu_max.mono'
    (continuous_posLog_max_zero.comp_aestronglyMeasurable hu.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg]
  exact posLog_max_zero_le (u x)

private lemma integrable_log_left_of_integrable_log_mul {u w : α → ℝ}
    (hu_nonneg : 0 ≤ᵐ[μ] u) (hw_nonneg : 0 ≤ᵐ[μ] w)
    (hu : Integrable u μ) (hw : Integrable w μ)
    (hpos_mul : ∀ᵐ x ∂μ, 0 < u x * w x)
    (hlog_mul : Integrable (fun x ↦ Real.log (u x * w x)) μ) :
    (∀ᵐ x ∂μ, 0 < u x) ∧ Integrable (fun x ↦ Real.log (u x)) μ := by
  have hpos_uw : ∀ᵐ x ∂μ, 0 < u x ∧ 0 < w x := by
    filter_upwards [hu_nonneg, hw_nonneg, hpos_mul] with x hu0 hw0 hmul
    have hu_ne : u x ≠ 0 := fun h ↦ by simp [h] at hmul
    have hw_ne : w x ≠ 0 := fun h ↦ by simp [h] at hmul
    exact ⟨lt_of_le_of_ne hu0 hu_ne.symm, lt_of_le_of_ne hw0 hw_ne.symm⟩
  have hpos_u : ∀ᵐ x ∂μ, 0 < u x := hpos_uw.mono fun _ h ↦ h.1
  have hdom : Integrable (fun x ↦
      ‖Real.log (u x * w x)‖ + Real.posLog (max (w x) 0) + Real.posLog (max (u x) 0)) μ :=
    (hlog_mul.norm.add (integrable_posLog_max_zero_of_integrable hw)).add
      (integrable_posLog_max_zero_of_integrable hu)
  have hmeas_log_u : AEStronglyMeasurable (fun x ↦ Real.log (u x)) μ :=
    (Real.measurable_log.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable
  refine ⟨hpos_u, hdom.mono' hmeas_log_u ?_⟩
  filter_upwards [hpos_uw] with x ⟨hux, hwx⟩
  have hlog_eq : Real.log (u x * w x) = Real.log (u x) + Real.log (w x) :=
    Real.log_mul hux.ne' hwx.ne'
  have hup_u : Real.log (u x) ≤ Real.posLog (max (u x) 0) := by
    rw [max_eq_left hux.le, Real.posLog_apply]
    exact le_max_right 0 _
  have hup_w : Real.log (w x) ≤ Real.posLog (max (w x) 0) := by
    rw [max_eq_left hwx.le, Real.posLog_apply]
    exact le_max_right 0 _
  have hpos_u0 : 0 ≤ Real.posLog (max (u x) 0) := Real.posLog_nonneg
  have hpos_w0 : 0 ≤ Real.posLog (max (w x) 0) := Real.posLog_nonneg
  have habs_mul : -‖Real.log (u x * w x)‖ ≤ Real.log (u x * w x) := by
    rw [Real.norm_eq_abs]
    exact neg_abs_le _
  have hnorm_mul : 0 ≤ ‖Real.log (u x * w x)‖ := norm_nonneg _
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- Additivity of `extendedLogIntegral` on products of `μ`-almost-everywhere nonnegative
integrable weights whose product is also `μ`-integrable. -/
theorem extendedLogIntegral_mul {u w : α → ℝ} (hu_nonneg : 0 ≤ᵐ[μ] u) (hw_nonneg : 0 ≤ᵐ[μ] w)
    (hu : Integrable u μ) (hw : Integrable w μ) (huw : Integrable (fun x ↦ u x * w x) μ) :
    extendedLogIntegral μ (fun x ↦ u x * w x) =
      extendedLogIntegral μ u + extendedLogIntegral μ w := by
  have huw_nonneg : 0 ≤ᵐ[μ] fun x ↦ u x * w x := by
    filter_upwards [hu_nonneg, hw_nonneg] with x hux hwx using mul_nonneg hux hwx
  by_cases hbot_u : extendedLogIntegral μ u = ⊥
  · have hbot_uw : extendedLogIntegral μ (fun x ↦ u x * w x) = ⊥ := by
      by_contra hne
      have hgt : ⊥ < extendedLogIntegral μ (fun x ↦ u x * w x) := bot_lt_iff_ne_bot.mpr hne
      obtain ⟨hpos_mul, hlog_mul⟩ := (bot_lt_extendedLogIntegral_iff huw huw_nonneg).mp hgt
      have hu_gt : ⊥ < extendedLogIntegral μ u :=
        (bot_lt_extendedLogIntegral_iff hu hu_nonneg).mpr
          (integrable_log_left_of_integrable_log_mul hu_nonneg hw_nonneg hu hw hpos_mul hlog_mul)
      exact hu_gt.ne' hbot_u
    rw [hbot_uw, hbot_u, EReal.bot_add]
  · by_cases hbot_w : extendedLogIntegral μ w = ⊥
    · have hbot_uw : extendedLogIntegral μ (fun x ↦ u x * w x) = ⊥ := by
        by_contra hne
        have hgt : ⊥ < extendedLogIntegral μ (fun x ↦ u x * w x) := bot_lt_iff_ne_bot.mpr hne
        have huw_comm : (fun x ↦ w x * u x) = fun x ↦ u x * w x := by ext x; ring
        have huw' : Integrable (fun x ↦ w x * u x) μ := huw_comm.symm ▸ huw
        have hgt' : ⊥ < extendedLogIntegral μ (fun x ↦ w x * u x) := by rwa [huw_comm]
        have hwu_nonneg : 0 ≤ᵐ[μ] fun x ↦ w x * u x := by
          filter_upwards [hu_nonneg, hw_nonneg] with x hux hwx using mul_nonneg hwx hux
        obtain ⟨hpos_mul, hlog_mul⟩ := (bot_lt_extendedLogIntegral_iff huw' hwu_nonneg).mp hgt'
        have hw_gt : ⊥ < extendedLogIntegral μ w :=
          (bot_lt_extendedLogIntegral_iff hw hw_nonneg).mpr
            (integrable_log_left_of_integrable_log_mul hw_nonneg hu_nonneg hw hu hpos_mul hlog_mul)
        exact hw_gt.ne' hbot_w
      rw [hbot_uw, hbot_w, EReal.add_bot]
    · obtain ⟨hu_pos, hu_log⟩ :=
        (bot_lt_extendedLogIntegral_iff hu hu_nonneg).mp (bot_lt_iff_ne_bot.mpr hbot_u)
      obtain ⟨hw_pos, hw_log⟩ :=
        (bot_lt_extendedLogIntegral_iff hw hw_nonneg).mp (bot_lt_iff_ne_bot.mpr hbot_w)
      have huw_pos : ∀ᵐ x ∂μ, 0 < u x * w x := by
        filter_upwards [hu_pos, hw_pos] with x hux hwx using mul_pos hux hwx
      have hlog_ae : (fun x ↦ Real.log (u x * w x)) =ᵐ[μ]
          fun x ↦ Real.log (u x) + Real.log (w x) := by
        filter_upwards [hu_pos, hw_pos] with x hux hwx using Real.log_mul hux.ne' hwx.ne'
      have huw_log : Integrable (fun x ↦ Real.log (u x * w x)) μ :=
        (hu_log.add hw_log).congr hlog_ae.symm
      rw [extendedLogIntegral_eq_coe_integral hu_pos hu_log,
        extendedLogIntegral_eq_coe_integral hw_pos hw_log,
        extendedLogIntegral_eq_coe_integral huw_pos huw_log, ← EReal.coe_add,
        integral_congr_ae hlog_ae, integral_add hu_log hw_log]

/-- Multiplicativity of `szegoGeometricMean` on products of `μ`-almost-everywhere nonnegative
integrable weights whose product is also `μ`-integrable. -/
theorem szegoGeometricMean_mul {u w : α → ℝ} (hu_nonneg : 0 ≤ᵐ[μ] u) (hw_nonneg : 0 ≤ᵐ[μ] w)
    (hu : Integrable u μ) (hw : Integrable w μ) (huw : Integrable (fun x ↦ u x * w x) μ) :
    szegoGeometricMean μ (fun x ↦ u x * w x) =
      szegoGeometricMean μ u * szegoGeometricMean μ w := by
  rw [szegoGeometricMean_def, extendedLogIntegral_mul hu_nonneg hw_nonneg hu hw huw,
    EReal.exp_add, ENNReal.toReal_mul, ← szegoGeometricMean_def, ← szegoGeometricMean_def]

/-- On a probability space, scaling an almost-everywhere nonnegative integrable weight by `c > 0`
adds `(Real.log c : EReal)` to `extendedLogIntegral`. -/
theorem extendedLogIntegral_const_mul [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c)
    {w : α → ℝ} (hw : Integrable w μ) (hnonneg : 0 ≤ᵐ[μ] w) :
    extendedLogIntegral μ (fun x ↦ c * w x) =
      (Real.log c : EReal) + extendedLogIntegral μ w := by
  rw [extendedLogIntegral_mul (Eventually.of_forall fun _ ↦ hc.le) hnonneg
    (integrable_const c) hw (hw.const_mul c), extendedLogIntegral_const_of_pos hc]

/-- On a probability space, `szegoGeometricMean` is positively homogeneous of degree `1` on
almost-everywhere nonnegative integrable weights. -/
theorem szegoGeometricMean_const_mul [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c)
    {w : α → ℝ} (hw : Integrable w μ) (hnonneg : 0 ≤ᵐ[μ] w) :
    szegoGeometricMean μ (fun x ↦ c * w x) = c * szegoGeometricMean μ w := by
  rw [szegoGeometricMean_mul (Eventually.of_forall fun _ ↦ hc) hnonneg
    (integrable_const c) hw (hw.const_mul c), szegoGeometricMean_const_of_nonneg hc]

end MonotonicityConstAndMul

section JensenAndProductBounds

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Extended Jensen Inequality for the Szegő Geometric Mean.** On a probability space, for every
`μ`-integrable, `μ`-almost-everywhere nonnegative weight `w`,
`szegoGeometricMean μ w ≤ ∫ x, w x ∂μ`. -/
theorem szegoGeometricMean_le_integral [IsProbabilityMeasure μ] {w : α → ℝ}
    (hw : Integrable w μ) (hnonneg : 0 ≤ᵐ[μ] w) :
    szegoGeometricMean μ w ≤ ∫ x, w x ∂μ := by
  by_cases hbot : extendedLogIntegral μ w = ⊥
  · rw [szegoGeometricMean_eq_zero_of_eq_bot hbot]
    exact integral_nonneg_of_ae hnonneg
  · obtain ⟨hpos, hlog⟩ :=
      (bot_lt_extendedLogIntegral_iff hw hnonneg).mp (bot_lt_iff_ne_bot.mpr hbot)
    have hexp_ae : (Real.exp ∘ fun x ↦ Real.log (w x)) =ᵐ[μ] w :=
      hpos.mono fun x hx ↦ Real.exp_log hx
    rw [szegoGeometricMean_eq_exp_integral hpos hlog]
    calc Real.exp (∫ x, Real.log (w x) ∂μ)
        ≤ ∫ x, (Real.exp ∘ fun y ↦ Real.log (w y)) x ∂μ :=
          ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn
            isClosed_univ (Eventually.of_forall fun _ ↦ mem_univ _) hlog
            (hw.congr hexp_ae.symm)
      _ = ∫ x, w x ∂μ := integral_congr_ae hexp_ae

/-- Logarithmic form of the extended Jensen inequality in `EReal`: on a probability space, for
every `μ`-integrable, `μ`-almost-everywhere nonnegative weight `w`,
`extendedLogIntegral μ w ≤ erealLog (∫ x, w x ∂μ)`. -/
theorem extendedLogIntegral_le_erealLog_integral [IsProbabilityMeasure μ] {w : α → ℝ}
    (hw : Integrable w μ) (hnonneg : 0 ≤ᵐ[μ] w) :
    extendedLogIntegral μ w ≤ erealLog (∫ x, w x ∂μ) := by
  have hjensen := szegoGeometricMean_le_integral hw hnonneg
  by_cases hbot : extendedLogIntegral μ w = ⊥
  · rw [hbot]
    exact bot_le
  · have hpos_gm : 0 < szegoGeometricMean μ w :=
      (szegoGeometricMean_pos_iff hw).mpr (bot_lt_iff_ne_bot.mpr hbot)
    have hpos_int : 0 < ∫ x, w x ∂μ := hpos_gm.trans_le hjensen
    obtain ⟨hpos, hlog⟩ :=
      (bot_lt_extendedLogIntegral_iff hw hnonneg).mp (bot_lt_iff_ne_bot.mpr hbot)
    rw [extendedLogIntegral_eq_coe_integral hpos hlog, erealLog_of_pos hpos_int,
      EReal.coe_le_coe_iff]
    rw [szegoGeometricMean_eq_exp_integral hpos hlog] at hjensen
    calc ∫ x, Real.log (w x) ∂μ
        = Real.log (Real.exp (∫ x, Real.log (w x) ∂μ)) := (Real.log_exp _).symm
      _ ≤ Real.log (∫ x, w x ∂μ) := Real.log_le_log (Real.exp_pos _) hjensen

/-- **Multiplicative Szegő Product Inequality.** On a probability space, if `u` and `w` are
`μ`-almost-everywhere nonnegative and `μ`-integrable with `u * w` also `μ`-integrable, then
`szegoGeometricMean μ u * szegoGeometricMean μ w ≤ ∫ x, u x * w x ∂μ`. -/
theorem szegoGeometricMean_mul_le_integral [IsProbabilityMeasure μ] {u w : α → ℝ}
    (hu_nonneg : 0 ≤ᵐ[μ] u) (hw_nonneg : 0 ≤ᵐ[μ] w)
    (hu : Integrable u μ) (hw : Integrable w μ) (huw : Integrable (fun x ↦ u x * w x) μ) :
    szegoGeometricMean μ u * szegoGeometricMean μ w ≤ ∫ x, u x * w x ∂μ := by
  rw [← szegoGeometricMean_mul hu_nonneg hw_nonneg hu hw huw]
  exact szegoGeometricMean_le_integral huw
    (by filter_upwards [hu_nonneg, hw_nonneg] with _ hux hwx using mul_nonneg hux hwx)

/-- On a probability space, if `0 ≤ᵐ[μ] u`, `0 ≤ᵐ[μ] w`, `u`, `w`, and `u * w` are `μ`-integrable,
and `1 ≤ szegoGeometricMean μ u`, then `szegoGeometricMean μ w ≤ ∫ x, u x * w x ∂μ`. -/
theorem szegoGeometricMean_le_of_mul [IsProbabilityMeasure μ] {u w : α → ℝ}
    (hu_nonneg : 0 ≤ᵐ[μ] u) (hw_nonneg : 0 ≤ᵐ[μ] w)
    (hu : Integrable u μ) (hw : Integrable w μ) (huw : Integrable (fun x ↦ u x * w x) μ)
    (hu_one : 1 ≤ szegoGeometricMean μ u) :
    szegoGeometricMean μ w ≤ ∫ x, u x * w x ∂μ := by
  calc szegoGeometricMean μ w
      = 1 * szegoGeometricMean μ w := (one_mul _).symm
    _ ≤ szegoGeometricMean μ u * szegoGeometricMean μ w :=
          mul_le_mul_of_nonneg_right hu_one (szegoGeometricMean_nonneg μ w)
    _ ≤ ∫ x, u x * w x ∂μ := szegoGeometricMean_mul_le_integral hu_nonneg hw_nonneg hu hw huw

/-- Variant of `szegoGeometricMean_le_of_mul` assuming `0 ≤ extendedLogIntegral μ u`. -/
theorem szegoGeometricMean_le_of_mul_of_nonneg [IsProbabilityMeasure μ] {u w : α → ℝ}
    (hu_nonneg : 0 ≤ᵐ[μ] u) (hw_nonneg : 0 ≤ᵐ[μ] w)
    (hu : Integrable u μ) (hw : Integrable w μ) (huw : Integrable (fun x ↦ u x * w x) μ)
    (hu_zero : 0 ≤ extendedLogIntegral μ u) :
    szegoGeometricMean μ w ≤ ∫ x, u x * w x ∂μ :=
  szegoGeometricMean_le_of_mul hu_nonneg hw_nonneg hu hw huw
    ((one_le_szegoGeometricMean_iff hu).mpr hu_zero)

end JensenAndProductBounds

section ShiftContinuity

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma inv_succ_pos (k : ℕ) : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ :=
  inv_pos.mpr (by positivity)

private lemma inv_succ_le_one (k : ℕ) : (((k : ℝ) + 1)⁻¹ : ℝ) ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma inv_succ_anti : Antitone (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹ : ℝ)) := by
  intro i j hij
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)

private lemma tendsto_inv_succ_zero :
    Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma iSup_negLogIntegrand_add_inv_succ {t : ℝ} (ht : 0 ≤ t) :
    (⨆ k : ℕ, negLogIntegrand (t + ((k : ℝ) + 1)⁻¹)) = negLogIntegrand t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [zero_add, negLogIntegrand, le_refl, ↓reduceIte]
    refine ENNReal.eq_top_of_forall_nnreal_le fun b ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp b)
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_succ_pos k
    have hle_b : (b : ℝ) ≤ max (-Real.log (((k : ℝ) + 1)⁻¹)) 0 := by
      refine le_trans ?_ (le_max_left _ 0)
      rw [Real.log_inv, neg_neg, ← Real.log_exp (b : ℝ)]
      exact Real.log_le_log (Real.exp_pos _) (hk.le.trans (by linarith))
    calc (b : ℝ≥0∞)
        = ENNReal.ofReal (b : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
      _ ≤ if (((k : ℝ) + 1)⁻¹ : ℝ) ≤ 0 then ⊤
            else ENNReal.ofReal (max (-Real.log (((k : ℝ) + 1)⁻¹)) 0) := by
          simp only [hpos.not_ge, ↓reduceIte]
          exact ENNReal.ofReal_le_ofReal hle_b
      _ ≤ ⨆ m : ℕ, (if (((m : ℝ) + 1)⁻¹ : ℝ) ≤ 0 then ⊤
            else ENNReal.ofReal (max (-Real.log (((m : ℝ) + 1)⁻¹)) 0)) :=
          le_iSup (fun m : ℕ ↦ if (((m : ℝ) + 1)⁻¹ : ℝ) ≤ 0 then (⊤ : ℝ≥0∞)
            else ENNReal.ofReal (max (-Real.log (((m : ℝ) + 1)⁻¹)) 0)) k
  · have hmono : Monotone (fun k : ℕ ↦ negLogIntegrand (t + ((k : ℝ) + 1)⁻¹)) :=
      fun _ _ hij ↦ negLogIntegrand_anti (add_le_add le_rfl (inv_succ_anti hij))
    have ht_cont : Tendsto (fun k : ℕ ↦ negLogIntegrand (t + ((k : ℝ) + 1)⁻¹)) atTop
        (𝓝 (negLogIntegrand t)) := by
      have hadd : Tendsto (fun k : ℕ ↦ t + ((k : ℝ) + 1)⁻¹) atTop (𝓝 t) := by
        simpa using tendsto_const_nhds.add tendsto_inv_succ_zero
      have hcont : ContinuousAt
          (fun u : ℝ ↦ ENNReal.ofReal (max (-Real.log u) 0)) t :=
        ENNReal.continuous_ofReal.continuousAt.comp
          (((Real.continuousAt_log ht_pos.ne').neg).max continuousAt_const)
      have ht_val : negLogIntegrand t = ENNReal.ofReal (max (-Real.log t) 0) := by
        simp [negLogIntegrand, ht_pos.not_ge]
      rw [ht_val]
      refine (hcont.tendsto.comp hadd).congr' (Eventually.of_forall fun k ↦ ?_)
      have hk_pos : 0 < t + ((k : ℝ) + 1)⁻¹ := add_pos ht_pos (inv_succ_pos k)
      simp [negLogIntegrand, hk_pos.not_ge]
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) ht_cont

private lemma tendsto_nhdsGT_zero_of_monotoneOn_seq {β : Type*} [CompleteLinearOrder β]
    [TopologicalSpace β] [OrderTopology β] {Φ : ℝ → β}
    (hmono : MonotoneOn Φ (Ici 0))
    (hseq : Tendsto (fun k : ℕ ↦ Φ (((k : ℝ) + 1)⁻¹)) atTop (𝓝 (Φ 0))) :
    Tendsto Φ (𝓝[>] 0) (𝓝 (Φ 0)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun c hc ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact ha.trans_le (hmono (le_refl 0) (mem_Ioi.mp hη).le (mem_Ioi.mp hη).le)
  · obtain ⟨k, hk⟩ := (hseq.eventually (Iio_mem_nhds hc)).exists
    filter_upwards [Ioo_mem_nhdsGT (inv_succ_pos k)] with η hη
    exact (hmono hη.1.le (inv_succ_pos k).le hη.2.le).trans_lt hk

private lemma tendsto_nhdsGT_zero_of_antitoneOn_iSup {β : Type*} [CompleteLinearOrder β]
    [TopologicalSpace β] [OrderTopology β] {Ψ : ℝ → β}
    (hanti : AntitoneOn Ψ (Ici 0))
    (hsup : (⨆ k : ℕ, Ψ (((k : ℝ) + 1)⁻¹)) = Ψ 0) :
    Tendsto Ψ (𝓝[>] 0) (𝓝 (Ψ 0)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun c hc ↦ ?_⟩
  · rw [← hsup, lt_iSup_iff] at ha
    obtain ⟨k, hk⟩ := ha
    filter_upwards [Ioo_mem_nhdsGT (inv_succ_pos k)] with η hη
    exact hk.trans_le (hanti hη.1.le (inv_succ_pos k).le hη.2.le)
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact (hanti (le_refl 0) (mem_Ioi.mp hη).le (mem_Ioi.mp hη).le).trans_lt hc

/-- **Right-Continuity of `extendedLogIntegral` under Positive Shifts.** On a finite measure space,
if `w : α → ℝ` is `μ`-integrable and `μ`-almost-everywhere nonnegative, then
`extendedLogIntegral μ (fun x ↦ w x + η) → extendedLogIntegral μ w` as `η → 0⁺`. -/
theorem tendsto_extendedLogIntegral_add_pos [IsFiniteMeasure μ] {w : α → ℝ}
    (hw : Integrable w μ) (hnonneg : 0 ≤ᵐ[μ] w) :
    Tendsto (fun η : ℝ ↦ extendedLogIntegral μ (fun x ↦ w x + η))
      (𝓝[>] 0) (𝓝 (extendedLogIntegral μ w)) := by
  let w₀ : α → ℝ := fun x ↦ max (hw.aemeasurable.mk w x) 0
  have hw₀_meas : Measurable w₀ := hw.aemeasurable.measurable_mk.max measurable_const
  have hw_ae : w =ᵐ[μ] w₀ := by
    filter_upwards [hw.aemeasurable.ae_eq_mk, hnonneg] with x hmk hx
    have hx0 : 0 ≤ w x := hx
    dsimp [w₀]
    rw [← hmk, max_eq_left hx0]
  have hw₀_int : Integrable w₀ μ := hw.congr hw_ae
  have hcongr : ∀ η : ℝ,
      extendedLogIntegral μ (fun x ↦ w x + η) = extendedLogIntegral μ (fun x ↦ w₀ x + η) :=
    fun η ↦ extendedLogIntegral_congr_ae (hw_ae.mono fun _ hx ↦ by dsimp only; rw [hx])
  simp_rw [hcongr, extendedLogIntegral_congr_ae hw_ae, extendedLogIntegral_eq_sub]
  let P : ℝ → ℝ≥0∞ := fun η ↦ posLogLintegral μ (fun x ↦ w₀ x + η)
  let N : ℝ → ℝ≥0∞ := fun η ↦ negLogLintegral μ (fun x ↦ w₀ x + η)
  have h0_eq : (fun x ↦ w₀ x + 0) = w₀ := funext fun x ↦ add_zero (w₀ x)
  have hP0_eq : P 0 = posLogLintegral μ w₀ := congrArg (posLogLintegral μ) h0_eq
  have hN0_eq : N 0 = negLogLintegral μ w₀ := congrArg (negLogLintegral μ) h0_eq
  have hP_mono : MonotoneOn P (Ici 0) := fun _ _ _ _ hle ↦
    lintegral_mono fun x ↦ posLogIntegrand_mono (add_le_add (le_refl (w₀ x)) hle)
  have hP_seq : Tendsto (fun k : ℕ ↦ P (((k : ℝ) + 1)⁻¹)) atTop (𝓝 (P 0)) := by
    have hdom_int : Integrable (fun x ↦ w₀ x + 1) μ := hw₀_int.add (integrable_const 1)
    have hdom_nonneg : 0 ≤ᵐ[μ] fun x ↦ w₀ x + 1 :=
      Eventually.of_forall fun x ↦ by
        change 0 ≤ w₀ x + 1
        linarith [le_max_right (hw.aemeasurable.mk w x) 0]
    have hdom_lt : (∫⁻ x, ENNReal.ofReal (w₀ x + 1) ∂μ) < ⊤ :=
      (hasFiniteIntegral_iff_ofReal hdom_nonneg).mp hdom_int.hasFiniteIntegral
    have hmeas_k : ∀ k : ℕ, Measurable (fun x ↦ posLogIntegrand (w₀ x + ((k : ℝ) + 1)⁻¹)) :=
      fun k ↦ measurable_posLogIntegrand.comp (hw₀_meas.add_const _)
    have hbound : ∀ k : ℕ, ∀ᵐ x ∂μ,
        posLogIntegrand (w₀ x + ((k : ℝ) + 1)⁻¹) ≤ ENNReal.ofReal (w₀ x + 1) := fun k ↦
      Eventually.of_forall fun x ↦ by
        calc posLogIntegrand (w₀ x + ((k : ℝ) + 1)⁻¹)
            ≤ posLogIntegrand (w₀ x + 1) :=
              posLogIntegrand_mono (add_le_add (le_refl (w₀ x)) (inv_succ_le_one k))
          _ ≤ ENNReal.ofReal (max (w₀ x + 1) 0) :=
              ENNReal.ofReal_le_ofReal (posLog_max_zero_le _)
          _ = ENNReal.ofReal (w₀ x + 1) := by
              rw [max_eq_left (by linarith [le_max_right (hw.aemeasurable.mk w x) 0])]
    have hpt : ∀ᵐ x ∂μ,
        Tendsto (fun k : ℕ ↦ posLogIntegrand (w₀ x + ((k : ℝ) + 1)⁻¹)) atTop
          (𝓝 (posLogIntegrand (w₀ x + 0))) :=
      Eventually.of_forall fun x ↦ by
        have hcont : Continuous posLogIntegrand :=
          ENNReal.continuous_ofReal.comp continuous_posLog_max_zero
        exact hcont.continuousAt.tendsto.comp (tendsto_const_nhds.add tendsto_inv_succ_zero)
    exact tendsto_lintegral_of_dominated_convergence _ hmeas_k hbound hdom_lt.ne hpt
  have hP_lim : Tendsto P (𝓝[>] 0) (𝓝 (P 0)) :=
    tendsto_nhdsGT_zero_of_monotoneOn_seq hP_mono hP_seq
  have hN_anti : AntitoneOn N (Ici 0) := fun _ _ _ _ hle ↦
    lintegral_mono fun x ↦ negLogIntegrand_anti (add_le_add (le_refl (w₀ x)) hle)
  have hN_sup : (⨆ k : ℕ, N (((k : ℝ) + 1)⁻¹)) = N 0 := by
    have hmeas_k : ∀ k : ℕ, Measurable (fun x ↦ negLogIntegrand (w₀ x + ((k : ℝ) + 1)⁻¹)) :=
      fun k ↦ measurable_negLogIntegrand.comp (hw₀_meas.add_const _)
    have hmono_k : Monotone (fun (k : ℕ) x ↦ negLogIntegrand (w₀ x + ((k : ℝ) + 1)⁻¹)) :=
      fun _ _ hij x ↦ negLogIntegrand_anti (add_le_add (le_refl (w₀ x)) (inv_succ_anti hij))
    dsimp [N, negLogLintegral]
    rw [← lintegral_iSup hmeas_k hmono_k]
    refine lintegral_congr fun x ↦ ?_
    rw [add_zero]
    exact iSup_negLogIntegrand_add_inv_succ (le_max_right _ 0)
  have hN_lim : Tendsto N (𝓝[>] 0) (𝓝 (N 0)) :=
    tendsto_nhdsGT_zero_of_antitoneOn_iSup hN_anti hN_sup
  have hP0_lt : P 0 < ⊤ := by
    rw [hP0_eq]
    exact posLogLintegral_lt_top_of_integrable_posPart (hw₀_int.sup (integrable_zero α ℝ μ))
  have hP0_ne_top : ((P 0 : ℝ≥0∞) : EReal) ≠ ⊤ :=
    EReal.coe_ennreal_eq_top_iff.not.mpr hP0_lt.ne
  have hP0_ne_bot : ((P 0 : ℝ≥0∞) : EReal) ≠ ⊥ := EReal.coe_ennreal_ne_bot (P 0)
  have hcont_add : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
      ((P 0 : EReal), -(N 0 : EReal)) :=
    EReal.continuousAt_add (.inl hP0_ne_top) (.inl hP0_ne_bot)
  have hpair : Tendsto (fun η : ℝ ↦ ((P η : EReal), -(N η : EReal)))
      (𝓝[>] 0) (𝓝 ((P 0 : EReal), -(N 0 : EReal))) :=
    (continuous_coe_ennreal_ereal.continuousAt.tendsto.comp hP_lim).prodMk_nhds
      (continuous_neg.continuousAt.tendsto.comp
        (continuous_coe_ennreal_ereal.continuousAt.tendsto.comp hN_lim))
  have hlim := hcont_add.tendsto.comp hpair
  rw [← hP0_eq, ← hN0_eq]
  simpa only [Function.comp_def, sub_eq_add_neg] using hlim

/-- **Right-Continuity of `szegoGeometricMean` under Positive Shifts.** On a finite measure space,
if `w : α → ℝ` is `μ`-integrable and `μ`-almost-everywhere nonnegative, then
`szegoGeometricMean μ (fun x ↦ w x + η) → szegoGeometricMean μ w` as `η → 0⁺`. -/
theorem tendsto_szegoGeometricMean_add_pos [IsFiniteMeasure μ] {w : α → ℝ}
    (hw : Integrable w μ) (hnonneg : 0 ≤ᵐ[μ] w) :
    Tendsto (fun η : ℝ ↦ szegoGeometricMean μ (fun x ↦ w x + η))
      (𝓝[>] 0) (𝓝 (szegoGeometricMean μ w)) := by
  have hexp : Tendsto (fun η : ℝ ↦ EReal.exp (extendedLogIntegral μ (fun x ↦ w x + η)))
      (𝓝[>] 0) (𝓝 (EReal.exp (extendedLogIntegral μ w))) :=
    ENNReal.continuous_exp.continuousAt.tendsto.comp
      (tendsto_extendedLogIntegral_add_pos hw hnonneg)
  have hne_top : EReal.exp (extendedLogIntegral μ w) ≠ ⊤ :=
    (EReal.exp_lt_top_iff.mpr (extendedLogIntegral_lt_top_of_integrable hw)).ne
  exact (ENNReal.continuousAt_toReal hne_top).tendsto.comp hexp

end ShiftContinuity

section UnitIntervalWitnesses

private noncomputable def unitIntervalProbMeasure : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

private instance instIsProbabilityMeasureUnitInterval :
    IsProbabilityMeasure unitIntervalProbMeasure := by
  refine ⟨?_⟩
  rw [unitIntervalProbMeasure, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma measure_Ico_half_unitInterval :
    unitIntervalProbMeasure (Ico (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 2) := by
  have hinter : Ico (0 : ℝ) (1 / 2) ∩ Icc (0 : ℝ) 1 = Ico (0 : ℝ) (1 / 2) :=
    inter_eq_left.mpr fun x hx ↦ ⟨hx.1, hx.2.le.trans (by norm_num)⟩
  rw [unitIntervalProbMeasure, Measure.restrict_apply measurableSet_Ico, hinter, Real.volume_Ico,
    sub_zero]

private lemma measure_Icc_half_one_unitInterval :
    unitIntervalProbMeasure (Icc (1 / 2 : ℝ) 1) = ENNReal.ofReal (1 / 2) := by
  have hinter : Icc (1 / 2 : ℝ) 1 ∩ Icc (0 : ℝ) 1 = Icc (1 / 2 : ℝ) 1 :=
    inter_eq_left.mpr fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  rw [unitIntervalProbMeasure, Measure.restrict_apply measurableSet_Icc, hinter, Real.volume_Icc]
  norm_num

private lemma integrable_step_half (a b : ℝ) :
    Integrable (fun x : ℝ ↦ if x < 1 / 2 then a else b) unitIntervalProbMeasure := by
  have hmeas : Measurable (fun x : ℝ ↦ if x < 1 / 2 then a else b) :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable (max |a| |b|)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  split_ifs
  · exact le_max_left |a| |b|
  · exact le_max_right |a| |b|

private lemma integral_step_half (a b : ℝ) :
    (∫ x, (if x < 1 / 2 then a else b) ∂unitIntervalProbMeasure) = (a + b) / 2 := by
  let S₁ : Set ℝ := Ico 0 (1 / 2)
  let S₂ : Set ℝ := Icc (1 / 2) 1
  have hae : (fun x : ℝ ↦ if x < 1 / 2 then a else b) =ᵐ[unitIntervalProbMeasure]
      fun x ↦ S₁.indicator (fun _ ↦ a) x + S₂.indicator (fun _ ↦ b) x := by
    rw [unitIntervalProbMeasure, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun x hx ↦ ?_
    split_ifs with hlt
    · have hx1 : x ∈ S₁ := ⟨hx.1, hlt⟩
      have hx2 : x ∉ S₂ := fun h ↦ hlt.not_ge h.1
      rw [indicator_of_mem hx1, indicator_of_notMem hx2, add_zero]
    · have hx1 : x ∉ S₁ := fun h ↦ hlt h.2
      have hx2 : x ∈ S₂ := ⟨le_of_not_gt hlt, hx.2⟩
      rw [indicator_of_notMem hx1, indicator_of_mem hx2, zero_add]
  have hint1 : Integrable (S₁.indicator fun _ : ℝ ↦ a) unitIntervalProbMeasure :=
    (integrable_const a).indicator measurableSet_Ico
  have hint2 : Integrable (S₂.indicator fun _ : ℝ ↦ b) unitIntervalProbMeasure :=
    (integrable_const b).indicator measurableSet_Icc
  rw [integral_congr_ae hae, integral_add hint1 hint2,
    integral_indicator measurableSet_Ico, integral_indicator measurableSet_Icc,
    setIntegral_const, setIntegral_const, Measure.real, Measure.real,
    measure_Ico_half_unitInterval, measure_Icc_half_one_unitInterval,
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]
  ring

/-- Non-atomic witness on `[0, 1]` with Lebesgue probability measure: there exists an integrable
everywhere-positive weight `w` with finite negative `extendedLogIntegral` (`⊥ < I < 0`) and strict
Jensen inequality `0 < szegoGeometricMean μ w < ∫ x, w x ∂μ`. -/
theorem exists_pos_ae_neg_extendedLogIntegral_strict_jensen :
    ∃ (μ : Measure ℝ) (w : ℝ → ℝ),
      IsProbabilityMeasure μ ∧ Integrable w μ ∧ (∀ x, 0 < w x) ∧
        ⊥ < extendedLogIntegral μ w ∧ extendedLogIntegral μ w < 0 ∧
        0 < szegoGeometricMean μ w ∧ szegoGeometricMean μ w < ∫ x, w x ∂μ := by
  let w : ℝ → ℝ := fun x ↦ if x < 1 / 2 then (1 / 4 : ℝ) else 1
  have hw_pos : ∀ x : ℝ, 0 < w x := fun x ↦ by dsimp [w]; split_ifs <;> norm_num
  have hw_int : Integrable w unitIntervalProbMeasure := integrable_step_half (1 / 4) 1
  have hlog_eq : (fun x ↦ Real.log (w x)) =
      fun x ↦ if x < 1 / 2 then Real.log (1 / 4) else 0 := by
    ext x
    dsimp [w]
    split_ifs <;> simp
  have hlog_int : Integrable (fun x ↦ Real.log (w x)) unitIntervalProbMeasure := by
    rw [hlog_eq]
    exact integrable_step_half (Real.log (1 / 4)) 0
  have hlog_val : ∫ x, Real.log (w x) ∂unitIntervalProbMeasure = Real.log (1 / 2) := by
    rw [hlog_eq, integral_step_half, add_zero]
    have hquarter : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [hquarter, Real.log_pow]
    push_cast
    ring
  have heli : extendedLogIntegral unitIntervalProbMeasure w = (Real.log (1 / 2) : EReal) := by
    rw [extendedLogIntegral_eq_coe_integral (Eventually.of_forall hw_pos) hlog_int, hlog_val]
  have hgm : szegoGeometricMean unitIntervalProbMeasure w = 1 / 2 := by
    rw [szegoGeometricMean_eq_exp_integral (Eventually.of_forall hw_pos) hlog_int, hlog_val,
      Real.exp_log (by norm_num)]
  have hint_val : ∫ x, w x ∂unitIntervalProbMeasure = 5 / 8 := by
    dsimp [w]
    rw [integral_step_half]
    norm_num
  refine ⟨unitIntervalProbMeasure, w, inferInstance, hw_int, hw_pos, ?_, ?_, ?_, ?_⟩
  · rw [heli]
    exact EReal.bot_lt_coe _
  · rw [heli, EReal.coe_neg']
    exact Real.log_neg (by norm_num) (by norm_num)
  · rw [hgm]
    norm_num
  · rw [hgm, hint_val]
    norm_num

/-- Non-atomic totalization-separation witness on `[0, 1]` with Lebesgue probability measure:
there exists a nonnegative integrable weight `w` vanishing on `[0, 1 / 2)` for which
`extendedLogIntegral μ w = ⊥` and `szegoGeometricMean μ w = 0`, whereas the totalized expression
`Real.exp (∫ x, Real.log (w x) ∂μ)` equals `2`. -/
theorem exists_vanishing_szegoGeometricMean_ne_exp_integral_log :
    ∃ (μ : Measure ℝ) (w : ℝ → ℝ),
      IsProbabilityMeasure μ ∧ Integrable w μ ∧ (∀ x, 0 ≤ w x) ∧
        extendedLogIntegral μ w = ⊥ ∧ szegoGeometricMean μ w = 0 ∧
        Real.exp (∫ x, Real.log (w x) ∂μ) = 2 := by
  let w : ℝ → ℝ := fun x ↦ if x < 1 / 2 then (0 : ℝ) else 4
  have hw_nonneg : ∀ x : ℝ, 0 ≤ w x := fun x ↦ by dsimp [w]; split_ifs <;> norm_num
  have hw_int : Integrable w unitIntervalProbMeasure := integrable_step_half 0 4
  have hnot_pos : ¬ (∀ᵐ x ∂unitIntervalProbMeasure, 0 < w x) := by
    intro hae
    have hzero : unitIntervalProbMeasure {x | ¬ 0 < w x} = 0 := ae_iff.mp hae
    have hsub : Ico (0 : ℝ) (1 / 2) ⊆ {x | ¬ 0 < w x} := fun x hx ↦ by
      change ¬ 0 < w x
      dsimp [w]
      split_ifs with hlt
      · norm_num
      · exact (hlt hx.2).elim
    have hle : unitIntervalProbMeasure (Ico (0 : ℝ) (1 / 2)) ≤
        unitIntervalProbMeasure {x | ¬ 0 < w x} :=
      measure_mono hsub
    rw [hzero, measure_Ico_half_unitInterval] at hle
    exact absurd (nonpos_iff_eq_zero.mp hle) (by simp)
  have heli : extendedLogIntegral unitIntervalProbMeasure w = ⊥ := by
    by_contra hne
    obtain ⟨hpos, _⟩ := (bot_lt_extendedLogIntegral_iff hw_int
      (Eventually.of_forall hw_nonneg)).mp (bot_lt_iff_ne_bot.mpr hne)
    exact hnot_pos hpos
  have hgm : szegoGeometricMean unitIntervalProbMeasure w = 0 :=
    szegoGeometricMean_eq_zero_of_eq_bot heli
  have hlog_eq : (fun x ↦ Real.log (w x)) =
      fun x ↦ if x < 1 / 2 then 0 else Real.log 4 := by
    ext x
    dsimp [w]
    split_ifs <;> simp
  have hexp : Real.exp (∫ x, Real.log (w x) ∂unitIntervalProbMeasure) = 2 := by
    rw [hlog_eq, integral_step_half, zero_add]
    have hfour : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    have hhalf_log : Real.log 4 / 2 = Real.log 2 := by
      rw [hfour, Real.log_pow]
      push_cast
      ring
    rw [hhalf_log, Real.exp_log (by norm_num)]
  exact ⟨unitIntervalProbMeasure, w, inferInstance, hw_int, hw_nonneg, heli, hgm, hexp⟩

end UnitIntervalWitnesses

end MeasureTheory
