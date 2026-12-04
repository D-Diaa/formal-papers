module

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import PaperLib.MeasureTheory.Function.MaximalRearrangement

import PaperLib.MeasureTheory.Function.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# O'Neil's Lorentz–Hölder Inequality and Calderón Normability of Lorentz Spaces

For a measure space `(α, μ)` and target `E` with `ENorm`, O'Neil's Lorentz–Hölder pairing bounds
`∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ` by `eLorentzNorm f p₁ q₁ μ * eLorentzNorm g p₂ q₂ μ` across all Hölder
conjugate exponent pairs in `[1, ∞]`, while Calderón's maximal Lorentz functional
`eMaximalLorentzNorm` replaces `f*` in `eLorentzNorm` by `μ.maximalRearrangement (‖f ·‖ₑ)` to yield
an exact subadditive seminorm for `1 ≤ q ≤ ∞` equivalent to `eLorentzNorm` for `1 < p ≤ ∞`.

## Main declarations

* `MeasureTheory.eMaximalLorentzNorm`, `MeasureTheory.eMaximalLorentzNorm_def`,
  `MeasureTheory.EquimeasurableENorm.eMaximalLorentzNorm_eq`,
  `MeasureTheory.eMaximalLorentzNorm_congr_ae`.
* `MeasureTheory.lintegral_enorm_mul_le_eLorentzNorm_mul`.
* `MeasureTheory.eMaximalLorentzNorm_add_le`,
  `MeasureTheory.eLorentzNorm_le_eMaximalLorentzNorm`,
  `MeasureTheory.eMaximalLorentzNorm_le_const_mul_eLorentzNorm`.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

section Defs

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- The **Calderón maximal Lorentz functional** `‖f‖_{L^{p,q}(μ)}^{**} : ℝ≥0∞`, replacing `f*` in
`eLorentzNorm` by `μ.maximalRearrangement (‖f ·‖ₑ)`. -/
def eMaximalLorentzNorm {E : Type*} [ENorm E] (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  if p = 0 ∨ q = 0 then 0
  else if q = ∞ then
    ⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s ^ (p⁻¹).toReal * μ.maximalRearrangement (‖f ·‖ₑ) s
  else (∫⁻ s in Ioi (0 : ℝ),
    (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.maximalRearrangement (‖f ·‖ₑ) s) ^ q.toReal *
      (ENNReal.ofReal s)⁻¹) ^ (q⁻¹).toReal

private lemma eMaximalLorentzNorm_eq_rearrFunctional {E : Type*} [ENorm E]
    (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    eMaximalLorentzNorm f p q μ = lorentzRearrFunctional (μ.maximalRearrangement (‖f ·‖ₑ)) p q :=
  (rfl)

/-- Definitional unfolding of `MeasureTheory.eMaximalLorentzNorm`. -/
theorem eMaximalLorentzNorm_def {E : Type*} [ENorm E] (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    eMaximalLorentzNorm f p q μ = if p = 0 ∨ q = 0 then 0
      else if q = ∞ then
        ⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s ^ (p⁻¹).toReal * μ.maximalRearrangement (‖f ·‖ₑ) s
      else (∫⁻ s in Ioi (0 : ℝ),
        (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.maximalRearrangement (‖f ·‖ₑ) s) ^ q.toReal *
          (ENNReal.ofReal s)⁻¹) ^ (q⁻¹).toReal := (rfl)

/-- `MeasureTheory.eMaximalLorentzNorm` vanishes when the primary exponent `p` is `0`. -/
@[simp, grind =] theorem eMaximalLorentzNorm_exponent_zero_left {E : Type*} [ENorm E] (f : α → E)
    (q : ℝ≥0∞) (μ : Measure α) : eMaximalLorentzNorm f 0 q μ = 0 :=
  lorentzRearrFunctional_exponent_zero_left _ q

/-- `MeasureTheory.eMaximalLorentzNorm` vanishes when the secondary exponent `q` is `0`. -/
@[simp, grind =] theorem eMaximalLorentzNorm_exponent_zero_right {E : Type*} [ENorm E] (f : α → E)
    (p : ℝ≥0∞) (μ : Measure α) : eMaximalLorentzNorm f p 0 μ = 0 :=
  lorentzRearrFunctional_exponent_zero_right _ p

/-- Evaluation of `MeasureTheory.eMaximalLorentzNorm` at `q = ∞` for `p ≠ 0`. -/
theorem eMaximalLorentzNorm_top_right {E : Type*} [ENorm E] (f : α → E) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (μ : Measure α) : eMaximalLorentzNorm f p ∞ μ =
      ⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s ^ (p⁻¹).toReal * μ.maximalRearrangement (‖f ·‖ₑ) s :=
  lorentzRearrFunctional_top_right _ hp0

/-- Logarithmic Haar integral formula for `MeasureTheory.eMaximalLorentzNorm` when `0 < q < ∞`. -/
theorem eMaximalLorentzNorm_eq_lintegral_rpow {E : Type*} [ENorm E] (f : α → E) {p q : ℝ≥0∞}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (μ : Measure α) :
    eMaximalLorentzNorm f p q μ = (∫⁻ s in Ioi (0 : ℝ),
      (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.maximalRearrangement (‖f ·‖ₑ) s) ^ q.toReal *
        (ENNReal.ofReal s)⁻¹) ^ (q⁻¹).toReal :=
  lorentzRearrFunctional_eq_lintegral_rpow _ hp0 hq0 hqtop

private lemma eMaximalLorentzNorm_of_maximalRearrangement_eq_zero {E : Type*} [ENorm E]
    {f : α → E} (h0 : μ.maximalRearrangement (‖f ·‖ₑ) = fun _ ↦ 0) (p q : ℝ≥0∞) :
    eMaximalLorentzNorm f p q μ = 0 := by
  rw [eMaximalLorentzNorm_eq_rearrFunctional, h0, lorentzRearrFunctional_zero]

/-- Norm-equimeasurable mappings across arbitrary measure spaces have equal Calderón maximal Lorentz
functionals. -/
theorem EquimeasurableENorm.eMaximalLorentzNorm_eq {E₁ E₂ : Type*} [ENorm E₁] [ENorm E₂]
    {f : α → E₁} {g : β → E₂} (h : EquimeasurableENorm f μ g ν) (p q : ℝ≥0∞) :
    eMaximalLorentzNorm f p q μ = eMaximalLorentzNorm g p q ν := by
  have hmax : μ.maximalRearrangement (‖f ·‖ₑ) = ν.maximalRearrangement (‖g ·‖ₑ) := by
    ext t; rcases le_or_gt t 0 with ht | ht
    · rw [μ.maximalRearrangement_of_nonpos _ ht, ν.maximalRearrangement_of_nonpos _ ht]
      exact h.equimeasurable_enorm.essSup_eq
    · rw [μ.maximalRearrangement_of_pos _ ht, ν.maximalRearrangement_of_pos _ ht,
        h.decreasingRearrangement_enorm_eq]
  simp only [eMaximalLorentzNorm, hmax]

/-- Almost-everywhere equal functions have equal Calderón maximal Lorentz functionals. -/
theorem eMaximalLorentzNorm_congr_ae {E : Type*} [ENorm E] {f₁ f₂ : α → E} (h : f₁ =ᵐ[μ] f₂)
    (p q : ℝ≥0∞) : eMaximalLorentzNorm f₁ p q μ = eMaximalLorentzNorm f₂ p q μ :=
  (EquimeasurableENorm.of_ae_eq h).eMaximalLorentzNorm_eq p q

/-- `MeasureTheory.eMaximalLorentzNorm` vanishes identically on the zero measure. -/
@[simp, grind =] theorem eMaximalLorentzNorm_zero_measure {E : Type*} [ENorm E] (f : α → E)
    (p q : ℝ≥0∞) : eMaximalLorentzNorm f p q (0 : Measure α) = 0 := by
  refine eMaximalLorentzNorm_of_maximalRearrangement_eq_zero ?_ p q
  ext s; exact le_antisymm
    (((0 : Measure α).maximalRearrangement_le_essSup (‖f ·‖ₑ) s).trans_eq (by simp)) zero_le

/-- `MeasureTheory.eMaximalLorentzNorm` vanishes on the zero function. -/
@[simp, grind =] theorem eMaximalLorentzNorm_zero {E : Type*} [TopologicalSpace E]
    [ESeminormedAddMonoid E] (p q : ℝ≥0∞) (μ : Measure α) :
    eMaximalLorentzNorm (0 : α → E) p q μ = 0 := by
  refine eMaximalLorentzNorm_of_maximalRearrangement_eq_zero ?_ p q
  ext s; have hzero : (‖(0 : α → E) ·‖ₑ) = (0 : α → ℝ≥0∞) := by ext; simp
  rw [hzero, μ.maximalRearrangement_zero_fun]

end Defs

section HolderPairing

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **O'Neil's Lorentz–Hölder pairing inequality.** For Hölder conjugate exponents
`p₁.HolderConjugate p₂` and `q₁.HolderConjugate q₂` in `[1, ∞]` and `μ`-almost everywhere strongly
measurable mappings `f : α → E₁`, `g : α → E₂` into topological spaces with continuous extended
norms, `∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ eLorentzNorm f p₁ q₁ μ * eLorentzNorm g p₂ q₂ μ`. -/
theorem lintegral_enorm_mul_le_eLorentzNorm_mul
    {E₁ E₂ : Type*} [TopologicalSpace E₁] [ContinuousENorm E₁]
    [TopologicalSpace E₂] [ContinuousENorm E₂] {p₁ p₂ q₁ q₂ : ℝ≥0∞}
    [p₁.HolderConjugate p₂] [q₁.HolderConjugate q₂] {f : α → E₁} {g : α → E₂}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ eLorentzNorm f p₁ q₁ μ * eLorentzNorm g p₂ q₂ μ := by
  have hp₁0 : p₁ ≠ 0 := ENNReal.HolderConjugate.ne_zero p₁ p₂
  have hp₂0 : p₂ ≠ 0 := ENNReal.HolderConjugate.ne_zero p₂ p₁
  have hq₁0 : q₁ ≠ 0 := ENNReal.HolderConjugate.ne_zero q₁ q₂
  have hq₂0 : q₂ ≠ 0 := ENNReal.HolderConjugate.ne_zero q₂ q₁
  have hp_sum : (p₁⁻¹).toReal + (p₂⁻¹).toReal = 1 := by
    have h := congrArg ENNReal.toReal (ENNReal.HolderConjugate.inv_add_inv_eq_one p₁ p₂)
    rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hp₁0) (ENNReal.inv_ne_top.2 hp₂0),
      ENNReal.toReal_one] at h
  set F : ℝ → ℝ≥0∞ :=
    fun s ↦ ENNReal.ofReal s ^ (p₁⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s
  set G : ℝ → ℝ≥0∞ :=
    fun s ↦ ENNReal.ofReal s ^ (p₂⁻¹).toReal * μ.decreasingRearrangement (‖g ·‖ₑ) s
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.pow_const _).mul (μ.measurable_decreasingRearrangement _)
  have hG_meas : Measurable G :=
    (ENNReal.measurable_ofReal.pow_const _).mul (μ.measurable_decreasingRearrangement _)
  have hfactor : ∫⁻ s in Ioi (0 : ℝ),
      μ.decreasingRearrangement (‖f ·‖ₑ) s * μ.decreasingRearrangement (‖g ·‖ₑ) s =
      ∫⁻ s in Ioi (0 : ℝ), F s * G s * (ENNReal.ofReal s)⁻¹ :=
    setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
      have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
      have hpow : ENNReal.ofReal s ^ (p₁⁻¹).toReal * ENNReal.ofReal s ^ (p₂⁻¹).toReal =
          ENNReal.ofReal s := by
        rw [← ENNReal.rpow_add _ _ hs0 ENNReal.ofReal_ne_top, hp_sum, ENNReal.rpow_one]
      dsimp [F, G]
      calc μ.decreasingRearrangement (‖f ·‖ₑ) s * μ.decreasingRearrangement (‖g ·‖ₑ) s
          = (ENNReal.ofReal s * (ENNReal.ofReal s)⁻¹) *
              (μ.decreasingRearrangement (‖f ·‖ₑ) s * μ.decreasingRearrangement (‖g ·‖ₑ) s) := by
            rw [ENNReal.mul_inv_cancel hs0 ENNReal.ofReal_ne_top, one_mul]
        _ = (ENNReal.ofReal s ^ (p₁⁻¹).toReal * ENNReal.ofReal s ^ (p₂⁻¹).toReal) *
              (ENNReal.ofReal s)⁻¹ *
              (μ.decreasingRearrangement (‖f ·‖ₑ) s * μ.decreasingRearrangement (‖g ·‖ₑ) s) := by
            rw [hpow]
        _ = _ := by ring
  refine (lintegral_enorm_mul_le_lintegral_decreasingRearrangement_mul hf hg).trans ?_
  rw [hfactor]
  rcases eq_or_ne q₁ 1 with rfl | hq₁1
  · have hq₂top : q₂ = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q₂ 1).2 rfl; subst hq₂top
    rw [eLorentzNorm_eq_lintegral_rpow f hp₁0 one_ne_zero ENNReal.one_ne_top μ,
      eLorentzNorm_top_right g hp₂0 μ]
    simp only [ENNReal.toReal_one, inv_one, ENNReal.rpow_one]
    exact (setLIntegral_mono (by fun_prop) fun s (hs : 0 < s) ↦
      mul_right_comm (F s) (G s) _ ▸ mul_le_mul_right (le_biSup G hs) _).trans_eq
      (lintegral_mul_const _ (hF_meas.mul ENNReal.measurable_ofReal.fun_inv))
  rcases eq_or_ne q₂ 1 with rfl | hq₂1
  · have hq₁top : q₁ = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q₁ 1).2 rfl; subst hq₁top
    rw [eLorentzNorm_top_right f hp₁0 μ,
      eLorentzNorm_eq_lintegral_rpow g hp₂0 one_ne_zero ENNReal.one_ne_top μ]
    simp only [ENNReal.toReal_one, inv_one, ENNReal.rpow_one]
    exact (setLIntegral_mono (by fun_prop) fun s (hs : 0 < s) ↦
      mul_assoc (F s) (G s) _ ▸ mul_le_mul_left (le_biSup F hs) _).trans_eq
      (lintegral_const_mul _ (hG_meas.mul ENNReal.measurable_ofReal.fun_inv))
  · have hq₁top : q₁ ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q₁ q₂).2 hq₂1
    have hq₂top : q₂ ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q₂ q₁).2 hq₁1
    have hq_conj : q₁.toReal.HolderConjugate q₂.toReal := by
      have hq₁_gt : 1 < q₁ := lt_of_le_of_ne (ENNReal.HolderConjugate.one_le q₁ q₂) hq₁1.symm
      rw [Real.holderConjugate_iff]
      refine ⟨by rw [← ENNReal.toReal_one]; exact
        (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq₁top).2 hq₁_gt, ?_⟩
      have hsum := congrArg ENNReal.toReal (ENNReal.HolderConjugate.inv_add_inv_eq_one q₁ q₂)
      rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hq₁0) (ENNReal.inv_ne_top.2 hq₂0),
        ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at hsum
    rw [eLorentzNorm_eq_lintegral_rpow f hp₁0 hq₁0 hq₁top μ,
      eLorentzNorm_eq_lintegral_rpow g hp₂0 hq₂0 hq₂top μ]
    rw [← lintegral_multHaar_eq (fun s ↦ F s * G s) (hF_meas.mul hG_meas),
      ← lintegral_multHaar_eq (fun s ↦ F s ^ q₁.toReal) (hF_meas.pow_const _),
      ← lintegral_multHaar_eq (fun s ↦ G s ^ q₂.toReal) (hG_meas.pow_const _),
      ENNReal.toReal_inv q₁, ENNReal.toReal_inv q₂, ← one_div, ← one_div]
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq _ hq_conj hF_meas.aemeasurable hG_meas.aemeasurable

end HolderPairing

section CalderonNormability

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Calderón subadditivity (`1 ≤ q ≤ ∞`).** For `p ≠ 0`, `1 ≤ q`, and `μ`-almost everywhere
strongly measurable mappings `f, g : α → E` into a seminormed additive commutative group,
`eMaximalLorentzNorm (f + g) p q μ ≤ eMaximalLorentzNorm f p q μ + eMaximalLorentzNorm g p q μ`. -/
theorem eMaximalLorentzNorm_add_le {E : Type*} [SeminormedAddCommGroup E]
    {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hq1 : 1 ≤ q)
    {f g : α → E} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eMaximalLorentzNorm (f + g) p q μ ≤
      eMaximalLorentzNorm f p q μ + eMaximalLorentzNorm g p q μ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp only [eMaximalLorentzNorm, hp0, ENNReal.top_ne_zero, or_self, ↓reduceIte]
    exact iSup₂_le fun s (hs : 0 < s) ↦
      (mul_le_mul_right (μ.maximalRearrangement_enorm_add_le hf hg s) _).trans
        ((mul_add _ _ _).trans_le (add_le_add (le_iSup₂_of_le s hs le_rfl)
          (le_iSup₂_of_le s hs le_rfl)))
  · have hq_real : 1 ≤ q.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono hqtop hq1
    have hq_pos : 0 < q.toReal := zero_lt_one.trans_le hq_real
    simp only [eMaximalLorentzNorm, hp0, hq0, or_self, ↓reduceIte, hqtop]
    set F : ℝ → ℝ≥0∞ :=
      fun s ↦ ENNReal.ofReal s ^ (p⁻¹).toReal * μ.maximalRearrangement (‖f ·‖ₑ) s
    set G : ℝ → ℝ≥0∞ :=
      fun s ↦ ENNReal.ofReal s ^ (p⁻¹).toReal * μ.maximalRearrangement (‖g ·‖ₑ) s
    have hF_meas : Measurable F :=
      (ENNReal.measurable_ofReal.pow_const _).mul (μ.measurable_maximalRearrangement _)
    have hG_meas : Measurable G :=
      (ENNReal.measurable_ofReal.pow_const _).mul (μ.measurable_maximalRearrangement _)
    have hint_le : ∫⁻ s in Ioi (0 : ℝ),
        (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.maximalRearrangement (‖(f + g) ·‖ₑ) s) ^ q.toReal *
          (ENNReal.ofReal s)⁻¹ ≤
        ∫⁻ s in Ioi (0 : ℝ), (F s + G s) ^ q.toReal * (ENNReal.ofReal s)⁻¹ :=
      setLIntegral_mono (((hF_meas.add hG_meas).pow_const _).mul
        ENNReal.measurable_ofReal.fun_inv) fun s _ ↦ by
        refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ hq_pos.le) _
        dsimp [F, G]; rw [← mul_add]
        exact mul_le_mul_right (μ.maximalRearrangement_enorm_add_le hf hg s) _
    have hstep := logHaar_Lp_add_le hF_meas hG_meas hq_pos
    rw [max_eq_right (sub_nonpos.2 ((div_le_one hq_pos).2 hq_real)), Real.rpow_zero,
      ENNReal.ofReal_one, one_mul, one_div, ← ENNReal.toReal_inv q] at hstep
    exact (ENNReal.rpow_le_rpow hint_le (ENNReal.toReal_nonneg (a := q⁻¹))).trans hstep

/-- **Lower Calderón bound.** For all exponents `p, q : ℝ≥0∞` and every function `f : α → E`,
`eLorentzNorm f p q μ ≤ eMaximalLorentzNorm f p q μ`. -/
theorem eLorentzNorm_le_eMaximalLorentzNorm {E : Type*} [ENorm E]
    (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm f p q μ ≤ eMaximalLorentzNorm f p q μ := by
  rw [eLorentzNorm_def, ← lorentzRearrFunctional_def, eMaximalLorentzNorm_eq_rearrFunctional]
  exact lorentzRearrFunctional_mono
    (μ.decreasingRearrangement_le_maximalRearrangement (‖f ·‖ₑ)) p q

private lemma eMaximalLorentzNorm_top_left_le {E : Type*} [ENorm E] {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (f : α → E) (μ : Measure α) : eMaximalLorentzNorm f ∞ q μ ≤ eLorentzNorm f ∞ q μ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [eMaximalLorentzNorm_top_right f ENNReal.top_ne_zero μ,
      eLorentzNorm_top_right f ENNReal.top_ne_zero μ]
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero, one_mul]
    exact (iSup₂_le fun s _ ↦ μ.maximalRearrangement_le_essSup (‖f ·‖ₑ) s).trans
      (le_of_tendsto (μ.tendsto_decreasingRearrangement_nhdsGT_zero (‖f ·‖ₑ))
        (eventually_nhdsWithin_of_forall fun _ hs ↦
          le_biSup (μ.decreasingRearrangement (‖f ·‖ₑ)) hs))
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    have hqinv : 0 < (q⁻¹).toReal := ENNReal.toReal_inv q ▸ inv_pos.2 hq_pos
    rcases eq_or_ne (essSup (‖f ·‖ₑ) μ) 0 with hess0 | hess0
    · have hmax0 : μ.maximalRearrangement (‖f ·‖ₑ) = fun _ ↦ 0 := by
        ext s
        exact le_antisymm ((μ.maximalRearrangement_le_essSup (‖f ·‖ₑ) s).trans_eq hess0) zero_le
      rw [eMaximalLorentzNorm_of_maximalRearrangement_eq_zero hmax0]; exact zero_le
    · obtain ⟨s₀, hs₀_gt, hs₀⟩ :=
        (((tendsto_order.1 (μ.tendsto_decreasingRearrangement_nhdsGT_zero (‖f ·‖ₑ))).1 0
          (pos_iff_ne_zero.2 hess0)).and self_mem_nhdsWithin).exists
      have hc_ne : μ.decreasingRearrangement (‖f ·‖ₑ) s₀ ^ q.toReal ≠ 0 := by
        rcases eq_or_ne (μ.decreasingRearrangement (‖f ·‖ₑ) s₀) ∞ with htop | hntop
        · rw [htop, ENNReal.top_rpow_of_pos hq_pos]; exact ENNReal.top_ne_zero
        · exact (ENNReal.rpow_pos hs₀_gt hntop).ne'
      have hint_top : ∫⁻ s in Ioi (0 : ℝ),
          μ.decreasingRearrangement (‖f ·‖ₑ) s ^ q.toReal * (ENNReal.ofReal s)⁻¹ = ∞ := by
        refine top_le_iff.1 ?_
        calc (∞ : ℝ≥0∞) = ∫⁻ s in Ioo (0 : ℝ) s₀,
                μ.decreasingRearrangement (‖f ·‖ₑ) s₀ ^ q.toReal * (ENNReal.ofReal s)⁻¹ := by
              rw [lintegral_const_mul _ ENNReal.measurable_ofReal.fun_inv,
                lintegral_Ioo_ofReal_inv_eq_top hs₀, ENNReal.mul_top hc_ne]
          _ ≤ ∫⁻ s in Ioo (0 : ℝ) s₀,
                μ.decreasingRearrangement (‖f ·‖ₑ) s ^ q.toReal * (ENNReal.ofReal s)⁻¹ :=
              setLIntegral_mono (((μ.measurable_decreasingRearrangement _).pow_const _).mul
                ENNReal.measurable_ofReal.fun_inv) fun s hs ↦ mul_le_mul_left
                (ENNReal.rpow_le_rpow (μ.antitone_decreasingRearrangement _ hs.2.le) hq_pos.le) _
          _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self
      have hlor_top : eLorentzNorm f ∞ q μ = ∞ := by
        rw [eLorentzNorm_eq_lintegral_rpow f ENNReal.top_ne_zero hq0 hqtop μ]
        simp only [ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero, one_mul, hint_top,
          ENNReal.top_rpow_of_pos hqinv]
      rw [hlor_top]; exact le_top

/-- **Upper Calderón normability bound (`1 < p ≤ ∞`, `1 ≤ q ≤ ∞`).** For `1 < p`, `1 ≤ q`, and
every function `f : α → E` (without measurability or `σ`-finiteness assumptions),
`eMaximalLorentzNorm f p q μ ≤ C_p * eLorentzNorm f p q μ`, where `C_p = p / (p - 1)` for
`1 < p < ∞` and `C_∞ = 1`. -/
theorem eMaximalLorentzNorm_le_const_mul_eLorentzNorm {E : Type*} [ENorm E]
    {p q : ℝ≥0∞} (hp1 : 1 < p) (hq1 : 1 ≤ q) (f : α → E) (μ : Measure α) :
    eMaximalLorentzNorm f p q μ ≤
      (if p = ∞ then 1 else ENNReal.ofReal (p.toReal / (p.toReal - 1))) *
        eLorentzNorm f p q μ := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · simpa using eMaximalLorentzNorm_top_left_le hq1 f μ
  rw [ite_eq_right_iff.2 fun h ↦ (hptop h).elim]
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hp_real : 1 < p.toReal :=
    ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).2 hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_real
  have h_int_u : ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ (-(p⁻¹).toReal)) =
      ENNReal.ofReal (p.toReal / (p.toReal - 1)) := by
    have hs : -1 < -(p⁻¹).toReal := by
      rw [ENNReal.toReal_inv]; have := inv_lt_one_of_one_lt₀ hp_real; linarith
    rw [TauCeti.lintegral_ofReal_rpow_Ioo hs zero_le_one, Real.one_rpow]
    congr 1; rw [ENNReal.toReal_inv]
    have hdenom : -p.toReal⁻¹ + 1 = (p.toReal - 1) / p.toReal := by field_simp; ring
    rw [hdenom, one_div_div]
  have hrepr : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t ^ (p⁻¹).toReal * μ.maximalRearrangement (‖f ·‖ₑ) t =
        ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ (-(p⁻¹).toReal)) *
          (ENNReal.ofReal (u * t) ^ (p⁻¹).toReal *
            μ.decreasingRearrangement (‖f ·‖ₑ) (u * t)) := fun t ht ↦ by
    rw [μ.maximalRearrangement_eq_lintegral_Ioo_zero_one _ ht,
      ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u ⟨hu0, _⟩ ↦ ?_
    have hut : 0 < u * t := mul_pos hu0 ht
    have hscale : ENNReal.ofReal t ^ (p⁻¹).toReal =
        ENNReal.ofReal (u ^ (-(p⁻¹).toReal)) * ENNReal.ofReal (u * t) ^ (p⁻¹).toReal := by
      rw [ENNReal.ofReal_rpow_of_pos ht, ENNReal.ofReal_rpow_of_pos hut,
        ← ENNReal.ofReal_mul (by positivity)]; congr 1
      rw [Real.mul_rpow hu0.le ht.le, ← mul_assoc, ← Real.rpow_add hu0, neg_add_cancel,
        Real.rpow_zero, one_mul]
    rw [hscale, mul_assoc]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [eMaximalLorentzNorm_top_right f hp0 μ, eLorentzNorm_top_right f hp0 μ]
    refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
    rw [hrepr t ht, ← h_int_u, ← lintegral_mul_const _ (by fun_prop)]
    refine setLIntegral_mono (by fun_prop) fun u ⟨hu0, _⟩ ↦ ?_
    have hut : u * t ∈ Ioi (0 : ℝ) := mul_pos hu0 ht
    exact mul_le_mul_right
      (le_biSup (fun s ↦ ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s)
        hut) _
  · have hq_real : 1 ≤ q.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono hqtop hq1
    have hq_pos : 0 < q.toReal := zero_lt_one.trans_le hq_real
    rw [eMaximalLorentzNorm_eq_lintegral_rpow f hp0 hq0 hqtop μ,
      eLorentzNorm_eq_lintegral_rpow f hp0 hq0 hqtop μ]
    set K : ℝ → ℝ → ℝ≥0∞ := fun t u ↦ ENNReal.ofReal (u ^ (-(p⁻¹).toReal)) *
      (ENNReal.ofReal (u * t) ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) (u * t))
    have hK_meas : Measurable (Function.uncurry K) := by
      have hm_ut : Measurable fun p : ℝ × ℝ ↦ p.2 * p.1 := measurable_snd.mul measurable_fst
      exact (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul
        (((ENNReal.measurable_ofReal.comp hm_ut).pow_const _).mul
          ((μ.measurable_decreasingRearrangement _).comp hm_ut))
    have hmax_meas : Measurable fun t : ℝ ↦
        (ENNReal.ofReal t ^ (p⁻¹).toReal * μ.maximalRearrangement (‖f ·‖ₑ) t) ^ q.toReal :=
      ((ENNReal.measurable_ofReal.pow_const _).mul
        (μ.measurable_maximalRearrangement _)).pow_const _
    have hlhs_eq : ∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal t ^ (p⁻¹).toReal * μ.maximalRearrangement (‖f ·‖ₑ) t) ^ q.toReal *
          (ENNReal.ofReal t)⁻¹ =
        ∫⁻ t, (∫⁻ u in Ioo (0 : ℝ) 1, K t u) ^ q.toReal ∂TauCeti.multHaar := by
      rw [← lintegral_multHaar_eq _ hmax_meas]
      exact lintegral_congr_ae
        (TauCeti.ae_pos_multHaar.mono fun t ht ↦ by dsimp only; rw [hrepr t ht])
    rw [hlhs_eq, ENNReal.toReal_inv q, ← one_div]
    refine (TauCeti.lintegral_Lp_lintegral_le (μ := TauCeti.multHaar)
      (ν := volume.restrict (Ioo (0 : ℝ) 1)) hK_meas.aemeasurable hq_real).trans_eq ?_
    have hslice : ∀ u ∈ Ioo (0 : ℝ) 1,
        (∫⁻ t, K t u ^ q.toReal ∂TauCeti.multHaar) ^ (1 / q.toReal) =
        ENNReal.ofReal (u ^ (-(p⁻¹).toReal)) * (∫⁻ s in Ioi (0 : ℝ),
          (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ q.toReal *
            (ENNReal.ofReal s)⁻¹) ^ (1 / q.toReal) := by
      rintro u ⟨hu0, _⟩
      rw [lintegral_multHaar_eq (fun t ↦ K t u ^ q.toReal)
        ((hK_meas.comp measurable_prodMk_right).pow_const _)]
      set Φ : ℝ → ℝ≥0∞ := fun s ↦
        (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) s) ^ q.toReal
      have hΦ_meas : Measurable Φ :=
        ((ENNReal.measurable_ofReal.pow_const _).mul
          (μ.measurable_decreasingRearrangement _)).pow_const _
      have hcongr : ∫⁻ t in Ioi (0 : ℝ), K t u ^ q.toReal * (ENNReal.ofReal t)⁻¹ =
          ENNReal.ofReal (u ^ (-(p⁻¹).toReal)) ^ q.toReal *
            ∫⁻ t in Ioi (0 : ℝ), Φ (u * t) * (ENNReal.ofReal t)⁻¹ := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          dsimp [K, Φ]; rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, mul_assoc]
      rw [hcongr, setLIntegral_Ioi_comp_mul_left_mul_inv Φ hu0,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq_pos.le),
        ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
    rw [setLIntegral_congr_fun measurableSet_Ioo hslice,
      lintegral_mul_const _ (by fun_prop), h_int_u, one_div]

end CalderonNormability

end MeasureTheory
