/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Layercake
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Cumulative Prospect Theory Risk Measure

This module develops the Cumulative Prospect Theory (CPT) risk valuation functional of Tversky
and Kahneman on arbitrary probability spaces and finite discrete probability laws:

1. **CPT utility and probability weighting predicates** (`ProbabilityTheory.IsCPTUtility`,
   `ProbabilityTheory.IsCPTWeight`): continuous nonnegative gain and loss utility functions
   vanishing on the opposite half-line with appropriate monotonicity, and Lipschitz nondecreasing
   probability distortion weights on `[0, 1]` fixing `0` and `1`.
2. **Continuous and discrete CPT functionals** (`ProbabilityTheory.cptPosPart`,
   `ProbabilityTheory.cptNegPart`, `ProbabilityTheory.cptRisk`,
   `ProbabilityTheory.discreteMeasure`, `ProbabilityTheory.discreteCptRisk`): Choquet-style tail
   integrals, integrability under bounded first moments of transformed gains and losses, and
   finite-support order-statistic sums.
3. **Calculus, bridges, and counterexamples**: monotonicity (`ProbabilityTheory.cptRisk_mono`),
   conditional positive homogeneity (`ProbabilityTheory.cptRisk_smul_of_posHom`), exact reduction
   to expectation under linear utilities and identity weights
   (`ProbabilityTheory.cptRisk_eq_integral_of_id`), constant evaluation
   (`ProbabilityTheory.cptRisk_const`), uniform Lipschitz perturbation bounds
   (`ProbabilityTheory.abs_cptRisk_sub_le_of_lipschitz`), equivalence between
   `ProbabilityTheory.discreteCptRisk` and `ProbabilityTheory.cptRisk` on finite atomic measures
   (`ProbabilityTheory.discreteCptRisk_eq_cptRisk`), Tversky–Kahneman and Prelec weighting
   functions (`ProbabilityTheory.tkWeight`, `ProbabilityTheory.prelecWeight`), and finite
   non-coherence counterexamples (`Fin 2`).

## Main declarations

* `ProbabilityTheory.IsCPTUtility`, `ProbabilityTheory.IsCPTWeight`: CPT utility and weighting
  function predicates.
* `ProbabilityTheory.cptPosPart`, `ProbabilityTheory.cptNegPart`, `ProbabilityTheory.cptRisk`:
  Choquet gain integral, loss integral, and signed CPT valuation.
* `ProbabilityTheory.discreteMeasure`, `ProbabilityTheory.discreteCptRisk`: atomic finite
  probability measure and discrete finite-support CPT sum for monotone outcomes.
* `ProbabilityTheory.tkWeight`, `ProbabilityTheory.prelecWeight`: Tversky–Kahneman and Prelec
  probability weighting functions.
* `ProbabilityTheory.cptRisk_mono`, `ProbabilityTheory.cptRisk_smul_of_posHom`,
  `ProbabilityTheory.cptRisk_eq_integral_of_id`, `ProbabilityTheory.cptRisk_const`,
  `ProbabilityTheory.abs_cptRisk_sub_le_of_lipschitz`,
  `ProbabilityTheory.discreteCptRisk_eq_cptRisk`,
  `ProbabilityTheory.not_isCoherentRiskMeasure_cptRisk_fin2`: core CPT analytic identities,
  discrete-continuous bridge, and failure of translation invariance and subadditivity.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### Part 1: CPT Utility Functions, Weighting Functions, and Continuous Valuation -/

section CPTDefs

/-- A pair `(uPos, uNeg)` of gain and loss utility functions satisfies `IsCPTUtility` if both are
continuous and nonnegative on `ℝ`, `uPos` vanishes on `(-∞, 0]` and is nondecreasing, and `uNeg`
vanishes on `[0, ∞)` and is nonincreasing. -/
def IsCPTUtility (uPos uNeg : ℝ → ℝ) : Prop :=
  Continuous uPos ∧ Continuous uNeg ∧
    (∀ x : ℝ, 0 ≤ uPos x) ∧ (∀ x : ℝ, 0 ≤ uNeg x) ∧
    (∀ x : ℝ, x ≤ 0 → uPos x = 0) ∧ (∀ x : ℝ, 0 ≤ x → uNeg x = 0) ∧
    Monotone uPos ∧ Antitone uNeg

/-- Definitional equality for `ProbabilityTheory.IsCPTUtility`. -/
lemma isCPTUtility_def (uPos uNeg : ℝ → ℝ) :
    IsCPTUtility uPos uNeg = (Continuous uPos ∧ Continuous uNeg ∧
      (∀ x : ℝ, 0 ≤ uPos x) ∧ (∀ x : ℝ, 0 ≤ uNeg x) ∧
      (∀ x : ℝ, x ≤ 0 → uPos x = 0) ∧ (∀ x : ℝ, 0 ≤ x → uNeg x = 0) ∧
      Monotone uPos ∧ Antitone uNeg) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsCPTUtility`. -/
@[simp, grind =]
lemma isCPTUtility_iff {uPos uNeg : ℝ → ℝ} :
    IsCPTUtility uPos uNeg ↔ Continuous uPos ∧ Continuous uNeg ∧
      (∀ x : ℝ, 0 ≤ uPos x) ∧ (∀ x : ℝ, 0 ≤ uNeg x) ∧
      (∀ x : ℝ, x ≤ 0 → uPos x = 0) ∧ (∀ x : ℝ, 0 ≤ x → uNeg x = 0) ∧
      Monotone uPos ∧ Antitone uNeg := by
  rfl

/-- Constructor for `IsCPTUtility` from half-line monotonicity (`MonotoneOn` on `(0, ∞)` and
`AntitoneOn` on `(-∞, 0)`). -/
lemma isCPTUtility_of_halfline {uPos uNeg : ℝ → ℝ}
    (hcP : Continuous uPos) (hcN : Continuous uNeg)
    (hnnP : ∀ x : ℝ, 0 ≤ uPos x) (hnnN : ∀ x : ℝ, 0 ≤ uNeg x)
    (hzP : ∀ x : ℝ, x ≤ 0 → uPos x = 0) (hzN : ∀ x : ℝ, 0 ≤ x → uNeg x = 0)
    (hmP : MonotoneOn uPos (Set.Ioi 0)) (hmN : AntitoneOn uNeg (Set.Iio 0)) :
    IsCPTUtility uPos uNeg := by
  refine ⟨hcP, hcN, hnnP, hnnN, hzP, hzN, fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · by_cases hy : y ≤ 0
    · rw [hzP x (hxy.trans hy), hzP y hy]
    · have hy0 : 0 < y := not_le.mp hy
      by_cases hx : x ≤ 0
      · rw [hzP x hx]; exact hnnP y
      · exact hmP (not_le.mp hx) hy0 hxy
  · by_cases hx : 0 ≤ x
    · rw [hzN x hx, hzN y (hx.trans hxy)]
    · have hx0 : x < 0 := not_le.mp hx
      by_cases hy : 0 ≤ y
      · rw [hzN y hy]; exact hnnN x
      · exact hmN hx0 (not_le.mp hy) hxy

lemma IsCPTUtility.continuous_pos {uPos uNeg : ℝ → ℝ} (h : IsCPTUtility uPos uNeg) :
    Continuous uPos := h.1

lemma IsCPTUtility.continuous_neg {uPos uNeg : ℝ → ℝ} (h : IsCPTUtility uPos uNeg) :
    Continuous uNeg := h.2.1

lemma IsCPTUtility.nonneg_pos {uPos uNeg : ℝ → ℝ} (h : IsCPTUtility uPos uNeg) (x : ℝ) :
    0 ≤ uPos x := h.2.2.1 x

lemma IsCPTUtility.nonneg_neg {uPos uNeg : ℝ → ℝ} (h : IsCPTUtility uPos uNeg) (x : ℝ) :
    0 ≤ uNeg x := h.2.2.2.1 x

lemma IsCPTUtility.eq_zero_of_nonpos {uPos uNeg : ℝ → ℝ} (h : IsCPTUtility uPos uNeg)
    {x : ℝ} (hx : x ≤ 0) : uPos x = 0 := h.2.2.2.2.1 x hx

lemma IsCPTUtility.eq_zero_of_nonneg {uPos uNeg : ℝ → ℝ} (h : IsCPTUtility uPos uNeg)
    {x : ℝ} (hx : 0 ≤ x) : uNeg x = 0 := h.2.2.2.2.2.1 x hx

lemma IsCPTUtility.monotone_pos {uPos uNeg : ℝ → ℝ} (h : IsCPTUtility uPos uNeg) :
    Monotone uPos := h.2.2.2.2.2.2.1

lemma IsCPTUtility.antitone_neg {uPos uNeg : ℝ → ℝ} (h : IsCPTUtility uPos uNeg) :
    Antitone uNeg := h.2.2.2.2.2.2.2

/-- A probability weighting function `w : ℝ → ℝ` satisfies `IsCPTWeight` if it maps `[0, 1]` into
`[0, 1]`, is nondecreasing and Lipschitz continuous on `[0, 1]`, and fixes `0` and `1`. -/
def IsCPTWeight (w : ℝ → ℝ) : Prop :=
  (∀ p ∈ Set.Icc (0 : ℝ) 1, w p ∈ Set.Icc (0 : ℝ) 1) ∧
    MonotoneOn w (Set.Icc (0 : ℝ) 1) ∧
    (∃ K : ℝ≥0, LipschitzOnWith K w (Set.Icc (0 : ℝ) 1)) ∧
    w 0 = 0 ∧ w 1 = 1

/-- Definitional equality for `ProbabilityTheory.IsCPTWeight`. -/
lemma isCPTWeight_def (w : ℝ → ℝ) :
    IsCPTWeight w = ((∀ p ∈ Set.Icc (0 : ℝ) 1, w p ∈ Set.Icc (0 : ℝ) 1) ∧
      MonotoneOn w (Set.Icc (0 : ℝ) 1) ∧
      (∃ K : ℝ≥0, LipschitzOnWith K w (Set.Icc (0 : ℝ) 1)) ∧
      w 0 = 0 ∧ w 1 = 1) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsCPTWeight`. -/
@[simp, grind =]
lemma isCPTWeight_iff {w : ℝ → ℝ} :
    IsCPTWeight w ↔ (∀ p ∈ Set.Icc (0 : ℝ) 1, w p ∈ Set.Icc (0 : ℝ) 1) ∧
      MonotoneOn w (Set.Icc (0 : ℝ) 1) ∧
      (∃ K : ℝ≥0, LipschitzOnWith K w (Set.Icc (0 : ℝ) 1)) ∧
      w 0 = 0 ∧ w 1 = 1 := by
  rfl

lemma IsCPTWeight.mapsTo {w : ℝ → ℝ} (hw : IsCPTWeight w) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : w p ∈ Set.Icc (0 : ℝ) 1 := hw.1 p hp

lemma IsCPTWeight.nonneg {w : ℝ → ℝ} (hw : IsCPTWeight w) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ w p := (hw.1 p hp).1

lemma IsCPTWeight.le_one {w : ℝ → ℝ} (hw : IsCPTWeight w) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : w p ≤ 1 := (hw.1 p hp).2

lemma IsCPTWeight.monotoneOn {w : ℝ → ℝ} (hw : IsCPTWeight w) :
    MonotoneOn w (Set.Icc (0 : ℝ) 1) := hw.2.1

lemma IsCPTWeight.exists_lipschitzOnWith {w : ℝ → ℝ} (hw : IsCPTWeight w) :
    ∃ K : ℝ≥0, LipschitzOnWith K w (Set.Icc (0 : ℝ) 1) := hw.2.2.1

lemma IsCPTWeight.map_zero {w : ℝ → ℝ} (hw : IsCPTWeight w) : w 0 = 0 := hw.2.2.2.1

lemma IsCPTWeight.map_one {w : ℝ → ℝ} (hw : IsCPTWeight w) : w 1 = 1 := hw.2.2.2.2

/-- Linear bound `w p ≤ K * p` on `[0, 1]` for a CPT weighting function with Lipschitz constant
`K`. -/
lemma IsCPTWeight.le_mul {w : ℝ → ℝ} (hw : IsCPTWeight w) {K : ℝ≥0}
    (hK : LipschitzOnWith K w (Set.Icc (0 : ℝ) 1)) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    w p ≤ (K : ℝ) * p := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hdist := hK.dist_le_mul p hp 0 h0
  rw [Real.dist_eq, Real.dist_eq, hw.map_zero, sub_zero, sub_zero,
    abs_of_nonneg (hw.nonneg hp), abs_of_nonneg hp.1] at hdist
  exact hdist

/-- Positive (gain) Choquet integral $\int_0^\infty w^+(\mathbb{P}(u^+(Y) > z))\,dz$. -/
def cptPosPart {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (uPos wPos : ℝ → ℝ) (Y : Ω → ℝ) : ℝ :=
  ∫ z in Set.Ioi (0 : ℝ), wPos (P.real {ω | z < uPos (Y ω)})

lemma cptPosPart_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (uPos wPos : ℝ → ℝ) :
    cptPosPart P uPos wPos =
      fun Y ↦ ∫ z in Set.Ioi (0 : ℝ), wPos (P.real {ω | z < uPos (Y ω)}) := by
  rfl

@[simp, grind =]
lemma cptPosPart_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (uPos wPos : ℝ → ℝ) (Y : Ω → ℝ) :
    cptPosPart P uPos wPos Y =
      ∫ z in Set.Ioi (0 : ℝ), wPos (P.real {ω | z < uPos (Y ω)}) := by
  rfl

/-- Negative (loss) Choquet integral $\int_0^\infty w^-(\mathbb{P}(u^-(Y) > z))\,dz$. -/
def cptNegPart {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (uNeg wNeg : ℝ → ℝ) (Y : Ω → ℝ) : ℝ :=
  ∫ z in Set.Ioi (0 : ℝ), wNeg (P.real {ω | z < uNeg (Y ω)})

lemma cptNegPart_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (uNeg wNeg : ℝ → ℝ) :
    cptNegPart P uNeg wNeg =
      fun Y ↦ ∫ z in Set.Ioi (0 : ℝ), wNeg (P.real {ω | z < uNeg (Y ω)}) := by
  rfl

@[simp, grind =]
lemma cptNegPart_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (uNeg wNeg : ℝ → ℝ) (Y : Ω → ℝ) :
    cptNegPart P uNeg wNeg Y =
      ∫ z in Set.Ioi (0 : ℝ), wNeg (P.real {ω | z < uNeg (Y ω)}) := by
  rfl

/-- The **Cumulative Prospect Theory (CPT) valuation** of a random variable `Y : Ω → ℝ`:
$\rho_{\mathrm{cpt}}(Y) = \int_0^\infty w^+(\mathbb{P}(u^+(Y) > z))\,dz
  - \int_0^\infty w^-(\mathbb{P}(u^-(Y) > z))\,dz$. -/
def cptRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (uPos uNeg wPos wNeg : ℝ → ℝ) (Y : Ω → ℝ) : ℝ :=
  cptPosPart P uPos wPos Y - cptNegPart P uNeg wNeg Y

lemma cptRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (uPos uNeg wPos wNeg : ℝ → ℝ) :
    cptRisk P uPos uNeg wPos wNeg =
      fun Y ↦ cptPosPart P uPos wPos Y - cptNegPart P uNeg wNeg Y := by
  rfl

@[simp, grind =]
lemma cptRisk_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (uPos uNeg wPos wNeg : ℝ → ℝ) (Y : Ω → ℝ) :
    cptRisk P uPos uNeg wPos wNeg Y =
      cptPosPart P uPos wPos Y - cptNegPart P uNeg wNeg Y := by
  rfl

/-- Standard piecewise-linear positive-part and negative-part utilities `u⁺(x) = max x 0`,
`u⁻(x) = max (-x) 0` satisfy `IsCPTUtility`. -/
theorem isCPTUtility_posPart_negPart :
    IsCPTUtility (fun x : ℝ ↦ max x 0) (fun x : ℝ ↦ max (-x) 0) :=
  ⟨continuous_id.max continuous_const, continuous_neg.max continuous_const,
    fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _,
    fun _ hx ↦ max_eq_right hx, fun _ hx ↦ max_eq_right (neg_nonpos.mpr hx),
    fun _ _ h ↦ max_le_max_right 0 h, fun _ _ h ↦ max_le_max_right 0 (neg_le_neg h)⟩

/-- The identity weighting function `id : ℝ → ℝ` satisfies `IsCPTWeight`. -/
theorem isCPTWeight_id : IsCPTWeight (id : ℝ → ℝ) :=
  ⟨fun _ hp ↦ hp, monotone_id.monotoneOn _,
    ⟨1, (LipschitzWith.id (α := ℝ)).lipschitzOnWith⟩,
    rfl, rfl⟩

end CPTDefs

/-! ### Part 2: Integrability and Analytic Properties of CPT Valuation -/

section CPTCalculus

private lemma measureReal_gt_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ) (z : ℝ) :
    P.real {ω | z < f ω} ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono (measure_ne_top P Set.univ)
      (measure_mono (Set.subset_univ _))).trans_eq (by simp [measure_univ])⟩

private lemma antitone_measureReal_gt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ) :
    Antitone (fun z : ℝ ↦ P.real {ω | z < f ω}) := fun z₁ z₂ hle ↦ by
  dsimp only
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono fun _ h ↦ lt_of_le_of_lt hle h)

private lemma integrableOn_measureReal_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf_int : Integrable f P) (hf_nn : ∀ ω, 0 ≤ f ω) :
    IntegrableOn (fun z : ℝ ↦ P.real {ω | z < f ω}) (Set.Ioi (0 : ℝ)) := by
  have hmeas : Measurable (fun z : ℝ ↦ P.real {ω | z < f ω}) :=
    (antitone_measureReal_gt P f).measurable
  have hle : ∫⁻ z in Set.Ioi (0 : ℝ), ‖P.real {ω | z < f ω}‖ₑ ∂volume < ∞ := by
    have heq : (fun z : ℝ ↦ ‖P.real {ω | z < f ω}‖ₑ) = fun z : ℝ ↦ P {ω | z < f ω} := by
      ext z
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg measureReal_nonneg,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rw [heq, ← MeasureTheory.lintegral_eq_lintegral_meas_lt P
      (ae_of_all P hf_nn) hf_int.aemeasurable]
    exact Integrable.lintegral_lt_top hf_int
  exact ⟨hmeas.aestronglyMeasurable, hle⟩

/-- **Well-definedness (integrability) of the CPT tail integrand**: whenever `P` is a probability
measure, `w` satisfies `IsCPTWeight w`, and `f : Ω → ℝ` is nonnegative and `P`-integrable, the
distorted survival function `z ↦ w (P.real {ω | z < f ω})` is integrable on `(0, ∞)`. -/
theorem integrableOn_cptTailWeight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {w : ℝ → ℝ} (hw : IsCPTWeight w)
    {f : Ω → ℝ} (hf_int : Integrable f P) (hf_nn : ∀ ω, 0 ≤ f ω) :
    IntegrableOn (fun z : ℝ ↦ w (P.real {ω | z < f ω})) (Set.Ioi (0 : ℝ)) := by
  obtain ⟨K, hK⟩ := hw.exists_lipschitzOnWith
  have hanti : Antitone (fun z : ℝ ↦ w (P.real {ω | z < f ω})) := fun z₁ z₂ hle ↦
    hw.monotoneOn (measureReal_gt_mem_Icc P f z₂) (measureReal_gt_mem_Icc P f z₁)
      (antitone_measureReal_gt P f hle)
  have htail := integrableOn_measureReal_gt hf_int hf_nn
  refine (htail.const_mul (K : ℝ)).mono' hanti.measurable.aestronglyMeasurable ?_
  filter_upwards with z
  have hz_mem := measureReal_gt_mem_Icc P f z
  rw [Real.norm_of_nonneg (hw.nonneg hz_mem)]
  exact hw.le_mul hK hz_mem

private lemma cptPosPart_mono_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {uPos uNeg wPos : ℝ → ℝ}
    (hu : IsCPTUtility uPos uNeg) (hw : IsCPTWeight wPos)
    {Y₁ Y₂ : Ω → ℝ} (hY₁ : Integrable (uPos ∘ Y₁) P) (hY₂ : Integrable (uPos ∘ Y₂) P)
    (hle : Y₁ ≤ᵐ[P] Y₂) :
    cptPosPart P uPos wPos Y₁ ≤ cptPosPart P uPos wPos Y₂ := by
  refine setIntegral_mono_on
    (integrableOn_cptTailWeight hw hY₁ fun ω ↦ hu.nonneg_pos (Y₁ ω))
    (integrableOn_cptTailWeight hw hY₂ fun ω ↦ hu.nonneg_pos (Y₂ ω))
    measurableSet_Ioi fun z _ ↦ ?_
  refine hw.monotoneOn (measureReal_gt_mem_Icc P _ z) (measureReal_gt_mem_Icc P _ z) ?_
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono_ae (hle.mono fun ω hω hz ↦ lt_of_lt_of_le hz (hu.monotone_pos hω)))

private lemma cptNegPart_anti_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {uPos uNeg wNeg : ℝ → ℝ}
    (hu : IsCPTUtility uPos uNeg) (hw : IsCPTWeight wNeg)
    {Y₁ Y₂ : Ω → ℝ} (hY₁ : Integrable (uNeg ∘ Y₁) P) (hY₂ : Integrable (uNeg ∘ Y₂) P)
    (hle : Y₁ ≤ᵐ[P] Y₂) :
    cptNegPart P uNeg wNeg Y₂ ≤ cptNegPart P uNeg wNeg Y₁ := by
  refine setIntegral_mono_on
    (integrableOn_cptTailWeight hw hY₂ fun ω ↦ hu.nonneg_neg (Y₂ ω))
    (integrableOn_cptTailWeight hw hY₁ fun ω ↦ hu.nonneg_neg (Y₁ ω))
    measurableSet_Ioi fun z _ ↦ ?_
  refine hw.monotoneOn (measureReal_gt_mem_Icc P _ z) (measureReal_gt_mem_Icc P _ z) ?_
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono_ae (hle.mono fun ω hω hz ↦ lt_of_lt_of_le hz (hu.antitone_neg hω)))

/-- **Monotonicity of CPT valuation**: if `Y₁ ≤ᵐ[P] Y₂` and both transformed gains and losses are
`P`-integrable, then `cptRisk P uPos uNeg wPos wNeg Y₁ ≤ cptRisk P uPos uNeg wPos wNeg Y₂`. -/
theorem cptRisk_mono {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {uPos uNeg wPos wNeg : ℝ → ℝ}
    (hu : IsCPTUtility uPos uNeg) (hwP : IsCPTWeight wPos) (hwN : IsCPTWeight wNeg)
    {Y₁ Y₂ : Ω → ℝ}
    (hY₁P : Integrable (uPos ∘ Y₁) P) (hY₁N : Integrable (uNeg ∘ Y₁) P)
    (hY₂P : Integrable (uPos ∘ Y₂) P) (hY₂N : Integrable (uNeg ∘ Y₂) P)
    (hle : Y₁ ≤ᵐ[P] Y₂) :
    cptRisk P uPos uNeg wPos wNeg Y₁ ≤ cptRisk P uPos uNeg wPos wNeg Y₂ :=
  sub_le_sub (cptPosPart_mono_ae hu hwP hY₁P hY₂P hle)
    (cptNegPart_anti_ae hu hwN hY₁N hY₂N hle)

/-- **Congruence under almost-everywhere equality** for `cptRisk`. -/
theorem cptRisk_congr_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (uPos uNeg wPos wNeg : ℝ → ℝ)
    {Y₁ Y₂ : Ω → ℝ} (hae : Y₁ =ᵐ[P] Y₂) :
    cptRisk P uPos uNeg wPos wNeg Y₁ = cptRisk P uPos uNeg wPos wNeg Y₂ := by
  have hmeas_eq : ∀ (f : ℝ → ℝ) (z : ℝ),
      P.real {ω | z < f (Y₁ ω)} = P.real {ω | z < f (Y₂ ω)} := fun f z ↦ by
    rw [measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal (measure_congr (hae.mono fun ω hω ↦ by simp [hω]))
  simp only [cptRisk_apply, cptPosPart_apply, cptNegPart_apply]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by rw [hmeas_eq uPos z]
  · exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by rw [hmeas_eq uNeg z]

private lemma cptPart_smul_of_posHom {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {u w : ℝ → ℝ} (Y : Ω → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hu_hom : ∀ x : ℝ, u (m * x) = m * u x) (hw0 : w 0 = 0) :
    ∫ z in Set.Ioi (0 : ℝ), w (P.real {ω | z < u (m * Y ω)}) =
      m * ∫ z in Set.Ioi (0 : ℝ), w (P.real {ω | z < u (Y ω)}) := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · simp only [zero_mul]
    have heq : ∀ z ∈ Set.Ioi (0 : ℝ), w (P.real {ω | z < u 0}) = 0 := fun z hz ↦ by
      have h0 : u 0 = 0 := by simpa using hu_hom 0
      rw [h0]
      have hemp : {ω : Ω | z < (0 : ℝ)} = ∅ := by ext ω; simp [hz.le]
      rw [hemp, measureReal_empty, hw0]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_zero]
  · have hscale :
        ∫ z in Set.Ioi (0 : ℝ), w (P.real {ω | z < u (m * Y ω)}) =
          ∫ z in Set.Ioi (0 : ℝ), w (P.real {ω | m⁻¹ * z < u (Y ω)}) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      have hset : {ω | z < u (m * Y ω)} = {ω | m⁻¹ * z < u (Y ω)} := by
        ext ω; simp only [Set.mem_ofPred_eq, hu_hom, inv_mul_lt_iff₀ hm_pos]
      rw [hset]
    rw [hscale, MeasureTheory.integral_comp_mul_left_Ioi
      (fun t ↦ w (P.real {ω | t < u (Y ω)})) 0 (inv_pos.mpr hm_pos)]
    simp [smul_eq_mul]

/-- **Conditional positive homogeneity of CPT valuation**: when `uPos` and `uNeg` are positively
homogeneous (`u(m * x) = m * u(x)` for `m ≥ 0`), `cptRisk` satisfies
`cptRisk ... (fun ω ↦ m * Y ω) = m * cptRisk ... Y`. -/
theorem cptRisk_smul_of_posHom {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {uPos uNeg wPos wNeg : ℝ → ℝ}
    (hwP0 : wPos 0 = 0) (hwN0 : wNeg 0 = 0)
    (Y : Ω → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (huP_hom : ∀ x : ℝ, uPos (m * x) = m * uPos x)
    (huN_hom : ∀ x : ℝ, uNeg (m * x) = m * uNeg x) :
    cptRisk P uPos uNeg wPos wNeg (fun ω ↦ m * Y ω) =
      m * cptRisk P uPos uNeg wPos wNeg Y := by
  simp only [cptRisk_apply, cptPosPart_apply, cptNegPart_apply]
  rw [cptPart_smul_of_posHom P Y hm huP_hom hwP0,
    cptPart_smul_of_posHom P Y hm huN_hom hwN0, mul_sub]

/-- **Reduction of CPT valuation to expectation**: for linear utilities `u⁺(x) = max x 0`,
`u⁻(x) = max (-x) 0` and identity weights `w⁺ = w⁻ = id`, `cptRisk` equals the Lebesgue integral
`∫ ω, Y ω ∂P` for every `P`-integrable random variable `Y`. -/
theorem cptRisk_eq_integral_of_id {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : Integrable Y P) :
    cptRisk P (fun x ↦ max x 0) (fun x ↦ max (-x) 0) id id Y = ∫ ω, Y ω ∂P := by
  have hYp : Integrable (fun ω ↦ max (Y ω) 0) P := hY.pos_part
  have hYn : Integrable (fun ω ↦ max (-Y ω) 0) P := hY.neg_part
  have hp_eq : cptPosPart P (fun x ↦ max x 0) id Y = ∫ ω, max (Y ω) 0 ∂P :=
    (hYp.integral_eq_integral_meas_lt (ae_of_all P fun ω ↦ le_max_right (Y ω) 0)).symm
  have hn_eq : cptNegPart P (fun x ↦ max (-x) 0) id Y = ∫ ω, max (-Y ω) 0 ∂P :=
    (hYn.integral_eq_integral_meas_lt (ae_of_all P fun ω ↦ le_max_right (-Y ω) 0)).symm
  rw [cptRisk_apply, hp_eq, hn_eq, ← integral_sub hYp hYn]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  by_cases h : 0 ≤ Y ω
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · have hlt : Y ω ≤ 0 := (not_le.mp h).le
    simp [max_eq_right hlt, max_eq_left (neg_nonneg.mpr hlt)]

private lemma setIntegral_weight_const {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {w : ℝ → ℝ} (hw : IsCPTWeight w)
    {v : ℝ} (hv : 0 ≤ v) :
    ∫ z in Set.Ioi (0 : ℝ), w (P.real {_ω : Ω | z < v}) = v := by
  have hne_ae : ∀ᵐ z : ℝ ∂volume, z ≠ v :=
    ae_iff.mpr (by simp [Real.volume_singleton (a := v)])
  have h_ae :
      (fun z : ℝ ↦ w (P.real {_ω : Ω | z < v})) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        (Set.Ioc (0 : ℝ) v).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hne_ae] with z hz hne
    change 0 < z at hz
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hset : {_ω : Ω | z < v} = Set.univ := by ext; simp [hlt]
      have hmem : z ∈ Set.Ioc (0 : ℝ) v := ⟨hz, hlt.le⟩
      rw [hset, measureReal_def, measure_univ, ENNReal.toReal_one, hw.map_one,
        Set.indicator_of_mem hmem]
    · have hset : {_ω : Ω | z < v} = ∅ := by ext; simp [hgt.le]
      have hmem : z ∉ Set.Ioc (0 : ℝ) v := fun h ↦ hgt.not_ge h.2
      rw [hset, measureReal_empty, hw.map_zero, Set.indicator_of_notMem hmem]
  rw [setIntegral_congr_ae measurableSet_Ioi ((ae_restrict_iff' measurableSet_Ioi).mp h_ae)]
  rw [setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioc_of_le hv, sub_zero]

/-- **Evaluation of `cptRisk` on a constant random variable**: for every `c : ℝ`,
`cptRisk P uPos uNeg wPos wNeg (fun _ ↦ c) = uPos c - uNeg c`. -/
theorem cptRisk_const {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {uPos uNeg wPos wNeg : ℝ → ℝ}
    (hu : IsCPTUtility uPos uNeg) (hwP : IsCPTWeight wPos) (hwN : IsCPTWeight wNeg) (c : ℝ) :
    cptRisk P uPos uNeg wPos wNeg (fun _ ↦ c) = uPos c - uNeg c := by
  rw [cptRisk_apply, cptPosPart_apply, cptNegPart_apply,
    setIntegral_weight_const P hwP (hu.nonneg_pos c),
    setIntegral_weight_const P hwN (hu.nonneg_neg c)]

private lemma setIntegral_Ioi_comp_sub (h : ℝ → ℝ) (δ : ℝ) :
    ∫ z in Set.Ioi δ, h (z - δ) = ∫ z in Set.Ioi (0 : ℝ), h z := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  rw [← MeasureTheory.integral_add_right_eq_self
    (fun z : ℝ ↦ (Set.Ioi δ).indicator (fun t ↦ h (t - δ)) z) δ]
  congr 1; ext z
  by_cases hz : 0 < z
  · have hmem : z + δ ∈ Set.Ioi δ := by simpa [Set.mem_Ioi] using hz
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_Ioi.mpr hz), add_sub_cancel_right]
  · have hmem : z + δ ∉ Set.Ioi δ := by simpa [Set.mem_Ioi] using hz
    rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hz]

private lemma integrableOn_Ioi_comp_sub {h : ℝ → ℝ} {δ : ℝ}
    (hh : IntegrableOn h (Set.Ioi (0 : ℝ))) :
    IntegrableOn (fun z : ℝ ↦ h (z - δ)) (Set.Ioi δ) := by
  have hh' : Integrable ((Set.Ioi (0 : ℝ)).indicator h) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hh
  have heq : (Set.Ioi δ).indicator (fun z : ℝ ↦ h (z - δ)) =
      fun z : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator h (z + (-δ)) := by
    ext z
    by_cases hz : δ < z
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hz),
        Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : 0 < z + -δ)), sub_eq_add_neg]
    · rw [Set.indicator_of_notMem (show z ∉ Set.Ioi δ from hz),
        Set.indicator_of_notMem (show z + -δ ∉ Set.Ioi (0 : ℝ) from by simp [hz])]
  exact (integrable_indicator_iff measurableSet_Ioi).mp (by rw [heq]; exact hh'.comp_add_right (-δ))

private lemma setIntegral_tailWeight_shift_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {w : ℝ → ℝ} (hw : IsCPTWeight w)
    {f g : Ω → ℝ} (hf_int : Integrable f P) (hg_int : Integrable g P)
    (hf_nn : ∀ ω, 0 ≤ f ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    {δ : ℝ} (hδ : 0 ≤ δ) (hfg : ∀ ω, f ω ≤ g ω + δ) :
    ∫ z in Set.Ioi (0 : ℝ), w (P.real {ω | z < f ω}) ≤
      (∫ z in Set.Ioi (0 : ℝ), w (P.real {ω | z < g ω})) + δ := by
  have hf_on := integrableOn_cptTailWeight hw hf_int hf_nn
  have hg_on := integrableOn_cptTailWeight hw hg_int hg_nn
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · have hmono : ∫ z in Set.Ioi (0 : ℝ), w (P.real {ω | z < f ω}) ≤
        ∫ z in Set.Ioi (0 : ℝ), w (P.real {ω | z < g ω}) := by
      refine setIntegral_mono_on hf_on hg_on measurableSet_Ioi fun z _ ↦ ?_
      refine hw.monotoneOn (measureReal_gt_mem_Icc P f z) (measureReal_gt_mem_Icc P g z) ?_
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top P _)
        (measure_mono fun ω hz ↦ lt_of_lt_of_le hz (by simpa using hfg ω))
    simpa using hmono
  · have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) δ ∪ Set.Ioi δ :=
      (Set.Ioc_union_Ioi_eq_Ioi hδ).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) δ) (Set.Ioi δ) := Set.Ioc_disjoint_Ioi le_rfl
    have hf_ioc : IntegrableOn (fun z : ℝ ↦ w (P.real {ω | z < f ω})) (Set.Ioc (0 : ℝ) δ) :=
      hf_on.mono_set Set.Ioc_subset_Ioi_self
    have hf_ioi : IntegrableOn (fun z : ℝ ↦ w (P.real {ω | z < f ω})) (Set.Ioi δ) :=
      hf_on.mono_set (Set.Ioi_subset_Ioi hδ)
    have h1 : ∫ z in Set.Ioc (0 : ℝ) δ, w (P.real {ω | z < f ω}) ≤ δ := by
      have hle : ∫ z in Set.Ioc (0 : ℝ) δ, w (P.real {ω | z < f ω}) ≤
          ∫ _ in Set.Ioc (0 : ℝ) δ, (1 : ℝ) :=
        setIntegral_mono_on hf_ioc (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc fun z _ ↦ hw.le_one (measureReal_gt_mem_Icc P f z)
      simpa [setIntegral_const, Real.volume_real_Ioc_of_le hδ] using hle
    have hshift_eq :
        ∫ z in Set.Ioi δ, w (P.real {ω | z - δ < g ω}) =
          ∫ z in Set.Ioi (0 : ℝ), w (P.real {ω | z < g ω}) :=
      setIntegral_Ioi_comp_sub (fun t ↦ w (P.real {ω | t < g ω})) δ
    have hg_shift_on : IntegrableOn (fun z : ℝ ↦ w (P.real {ω | z - δ < g ω})) (Set.Ioi δ) :=
      integrableOn_Ioi_comp_sub hg_on
    have h2 : ∫ z in Set.Ioi δ, w (P.real {ω | z < f ω}) ≤
        ∫ z in Set.Ioi (0 : ℝ), w (P.real {ω | z < g ω}) := by
      rw [← hshift_eq]
      refine setIntegral_mono_on hf_ioi hg_shift_on measurableSet_Ioi fun z _ ↦ ?_
      refine hw.monotoneOn (measureReal_gt_mem_Icc P f z) (measureReal_gt_mem_Icc P g (z - δ)) ?_
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top P _)
        (measure_mono fun ω hz ↦ sub_lt_iff_lt_add.mpr (lt_of_lt_of_le hz (hfg ω)))
    have hu : ∫ z in Set.Ioi (0 : ℝ), w (P.real {ω | z < f ω}) =
        (∫ z in Set.Ioc (0 : ℝ) δ, w (P.real {ω | z < f ω})) +
          ∫ z in Set.Ioi δ, w (P.real {ω | z < f ω}) := by
      rw [hsplit]
      exact setIntegral_union hdisj measurableSet_Ioi hf_ioc hf_ioi
    calc ∫ z in Set.Ioi (0 : ℝ), w (P.real {ω | z < f ω})
        = (∫ z in Set.Ioc (0 : ℝ) δ, w (P.real {ω | z < f ω})) +
            ∫ z in Set.Ioi δ, w (P.real {ω | z < f ω}) := hu
      _ ≤ δ + ∫ z in Set.Ioi (0 : ℝ), w (P.real {ω | z < g ω}) := add_le_add h1 h2
      _ = (∫ z in Set.Ioi (0 : ℝ), w (P.real {ω | z < g ω})) + δ := add_comm δ _

/-- **Uniform Lipschitz perturbation bound for `cptRisk`**: if `uPos` is `LP`-Lipschitz and
`uNeg` is `LN`-Lipschitz on `ℝ`, and `|Y₁ ω - Y₂ ω| ≤ ε` everywhere (`0 ≤ ε`), then
`|cptRisk P uPos uNeg wPos wNeg Y₁ - cptRisk P uPos uNeg wPos wNeg Y₂| ≤ (LP + LN) * ε`. -/
theorem abs_cptRisk_sub_le_of_lipschitz {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {uPos uNeg wPos wNeg : ℝ → ℝ}
    (hu : IsCPTUtility uPos uNeg) (hwP : IsCPTWeight wPos) (hwN : IsCPTWeight wNeg)
    {LP LN : ℝ≥0} (hLP : LipschitzWith LP uPos) (hLN : LipschitzWith LN uNeg)
    {Y₁ Y₂ : Ω → ℝ}
    (hY₁P : Integrable (uPos ∘ Y₁) P) (hY₁N : Integrable (uNeg ∘ Y₁) P)
    (hY₂P : Integrable (uPos ∘ Y₂) P) (hY₂N : Integrable (uNeg ∘ Y₂) P)
    {ε : ℝ} (hε : 0 ≤ ε) (hdiff : ∀ ω, |Y₁ ω - Y₂ ω| ≤ ε) :
    |cptRisk P uPos uNeg wPos wNeg Y₁ - cptRisk P uPos uNeg wPos wNeg Y₂| ≤
      ((LP : ℝ) + (LN : ℝ)) * ε := by
  have huP_le : ∀ {f g : Ω → ℝ}, (∀ ω, |f ω - g ω| ≤ ε) →
      ∀ ω, uPos (f ω) ≤ uPos (g ω) + (LP : ℝ) * ε := fun {f g} hfg ω ↦ by
    have hd := hLP.dist_le_mul (f ω) (g ω)
    rw [Real.dist_eq, Real.dist_eq] at hd
    linarith [(le_abs_self _).trans (hd.trans (mul_le_mul_of_nonneg_left (hfg ω) LP.coe_nonneg))]
  have huN_le : ∀ {f g : Ω → ℝ}, (∀ ω, |f ω - g ω| ≤ ε) →
      ∀ ω, uNeg (f ω) ≤ uNeg (g ω) + (LN : ℝ) * ε := fun {f g} hfg ω ↦ by
    have hd := hLN.dist_le_mul (f ω) (g ω)
    rw [Real.dist_eq, Real.dist_eq] at hd
    linarith [(le_abs_self _).trans (hd.trans (mul_le_mul_of_nonneg_left (hfg ω) LN.coe_nonneg))]
  have hdiff_symm : ∀ ω, |Y₂ ω - Y₁ ω| ≤ ε := fun ω ↦ by rw [abs_sub_comm]; exact hdiff ω
  have hP12 := setIntegral_tailWeight_shift_le hwP hY₁P hY₂P
    (fun ω ↦ hu.nonneg_pos (Y₁ ω)) (fun ω ↦ hu.nonneg_pos (Y₂ ω))
    (mul_nonneg LP.coe_nonneg hε) (huP_le hdiff)
  have hP21 := setIntegral_tailWeight_shift_le hwP hY₂P hY₁P
    (fun ω ↦ hu.nonneg_pos (Y₂ ω)) (fun ω ↦ hu.nonneg_pos (Y₁ ω))
    (mul_nonneg LP.coe_nonneg hε) (huP_le hdiff_symm)
  have hN12 := setIntegral_tailWeight_shift_le hwN hY₁N hY₂N
    (fun ω ↦ hu.nonneg_neg (Y₁ ω)) (fun ω ↦ hu.nonneg_neg (Y₂ ω))
    (mul_nonneg LN.coe_nonneg hε) (huN_le hdiff)
  have hN21 := setIntegral_tailWeight_shift_le hwN hY₂N hY₁N
    (fun ω ↦ hu.nonneg_neg (Y₂ ω)) (fun ω ↦ hu.nonneg_neg (Y₁ ω))
    (mul_nonneg LN.coe_nonneg hε) (huN_le hdiff_symm)
  dsimp only [Function.comp_def] at hP12 hP21 hN12 hN21
  simp only [cptRisk_apply, cptPosPart_apply, cptNegPart_apply]
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · calc (∫ z in Set.Ioi (0 : ℝ), wPos (P.real {ω | z < uPos (Y₁ ω)})) -
          (∫ z in Set.Ioi (0 : ℝ), wNeg (P.real {ω | z < uNeg (Y₁ ω)})) -
          ((∫ z in Set.Ioi (0 : ℝ), wPos (P.real {ω | z < uPos (Y₂ ω)})) -
            (∫ z in Set.Ioi (0 : ℝ), wNeg (P.real {ω | z < uNeg (Y₂ ω)})))
        = ((∫ z in Set.Ioi (0 : ℝ), wPos (P.real {ω | z < uPos (Y₁ ω)})) -
            (∫ z in Set.Ioi (0 : ℝ), wPos (P.real {ω | z < uPos (Y₂ ω)}))) +
          ((∫ z in Set.Ioi (0 : ℝ), wNeg (P.real {ω | z < uNeg (Y₂ ω)})) -
            (∫ z in Set.Ioi (0 : ℝ), wNeg (P.real {ω | z < uNeg (Y₁ ω)}))) := by ring
      _ ≤ (LP : ℝ) * ε + (LN : ℝ) * ε :=
        add_le_add (sub_le_iff_le_add'.mpr hP12) (sub_le_iff_le_add'.mpr hN21)
      _ = ((LP : ℝ) + (LN : ℝ)) * ε := (add_mul _ _ _).symm
  · calc (∫ z in Set.Ioi (0 : ℝ), wPos (P.real {ω | z < uPos (Y₂ ω)})) -
          (∫ z in Set.Ioi (0 : ℝ), wNeg (P.real {ω | z < uNeg (Y₂ ω)})) -
          ((∫ z in Set.Ioi (0 : ℝ), wPos (P.real {ω | z < uPos (Y₁ ω)})) -
            (∫ z in Set.Ioi (0 : ℝ), wNeg (P.real {ω | z < uNeg (Y₁ ω)})))
        = ((∫ z in Set.Ioi (0 : ℝ), wPos (P.real {ω | z < uPos (Y₂ ω)})) -
            (∫ z in Set.Ioi (0 : ℝ), wPos (P.real {ω | z < uPos (Y₁ ω)}))) +
          ((∫ z in Set.Ioi (0 : ℝ), wNeg (P.real {ω | z < uNeg (Y₁ ω)})) -
            (∫ z in Set.Ioi (0 : ℝ), wNeg (P.real {ω | z < uNeg (Y₂ ω)}))) := by ring
      _ ≤ (LP : ℝ) * ε + (LN : ℝ) * ε :=
        add_le_add (sub_le_iff_le_add'.mpr hP21) (sub_le_iff_le_add'.mpr hN12)
      _ = ((LP : ℝ) + (LN : ℝ)) * ε := (add_mul _ _ _).symm

end CPTCalculus

/-! ### Part 3: Discrete CPT Formula, Classical Weights, and Non-Coherence -/

section DiscreteCPT

/-- **Discrete CPT valuation** for ordered outcomes `y : Fin K → ℝ` with probability weights
`p : Fin K → ℝ`:
$\rho_{\mathrm{cpt}}(y, p)
  = \sum_{i} u^+(y_i)\bigl(w^+(\sum_{j \ge i} p_j) - w^+(\sum_{j > i} p_j)\bigr)
  - \sum_{i} u^-(y_i)\bigl(w^-(\sum_{j \le i} p_j) - w^-(\sum_{j < i} p_j)\bigr)$. -/
def discreteCptRisk {K : ℕ} (uPos uNeg wPos wNeg : ℝ → ℝ) (y p : Fin K → ℝ) : ℝ :=
  (∑ i : Fin K, uPos (y i) *
      (wPos (∑ j : Fin K, if i ≤ j then p j else 0) -
        wPos (∑ j : Fin K, if i < j then p j else 0))) -
    (∑ i : Fin K, uNeg (y i) *
      (wNeg (∑ j : Fin K, if j ≤ i then p j else 0) -
        wNeg (∑ j : Fin K, if j < i then p j else 0)))

lemma discreteCptRisk_def {K : ℕ} (uPos uNeg wPos wNeg : ℝ → ℝ) (y p : Fin K → ℝ) :
    discreteCptRisk uPos uNeg wPos wNeg y p =
      (∑ i : Fin K, uPos (y i) *
          (wPos (∑ j : Fin K, if i ≤ j then p j else 0) -
            wPos (∑ j : Fin K, if i < j then p j else 0))) -
        (∑ i : Fin K, uNeg (y i) *
          (wNeg (∑ j : Fin K, if j ≤ i then p j else 0) -
            wNeg (∑ j : Fin K, if j < i then p j else 0))) := by
  rfl

@[simp, grind =]
lemma discreteCptRisk_apply {K : ℕ} (uPos uNeg wPos wNeg : ℝ → ℝ) (y p : Fin K → ℝ) :
    discreteCptRisk uPos uNeg wPos wNeg y p =
      (∑ i : Fin K, uPos (y i) *
          (wPos (∑ j : Fin K, if i ≤ j then p j else 0) -
            wPos (∑ j : Fin K, if i < j then p j else 0))) -
        (∑ i : Fin K, uNeg (y i) *
          (wNeg (∑ j : Fin K, if j ≤ i then p j else 0) -
            wNeg (∑ j : Fin K, if j < i then p j else 0))) := by
  rfl

/-- Split-index representation of `discreteCptRisk`: whenever `l ≤ K` separates nonpositive and
nonnegative entries of `y` (`i.1 < l → y i ≤ 0` and `l ≤ i.1 → 0 ≤ y i`), the gain sum restricts
to `l ≤ i.1` and the loss sum restricts to `i.1 < l`. -/
theorem discreteCptRisk_eq_split {K : ℕ} {uPos uNeg : ℝ → ℝ} (hu : IsCPTUtility uPos uNeg)
    (wPos wNeg : ℝ → ℝ) {y : Fin K → ℝ} {l : ℕ}
    (hneg : ∀ i : Fin K, i.1 < l → y i ≤ 0) (hpos : ∀ i : Fin K, l ≤ i.1 → 0 ≤ y i)
    (p : Fin K → ℝ) :
    discreteCptRisk uPos uNeg wPos wNeg y p =
      (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ l ≤ i.1), uPos (y i) *
          (wPos (∑ j : Fin K, if i ≤ j then p j else 0) -
            wPos (∑ j : Fin K, if i < j then p j else 0))) -
        (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.1 < l), uNeg (y i) *
          (wNeg (∑ j : Fin K, if j ≤ i then p j else 0) -
            wNeg (∑ j : Fin K, if j < i then p j else 0))) := by
  rw [discreteCptRisk_apply]
  congr 1
  · symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rfl
    · rw [hu.eq_zero_of_nonpos (hneg i (not_le.mp hi)), zero_mul]
  · symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rfl
    · rw [hu.eq_zero_of_nonneg (hpos i (not_lt.mp hi)), zero_mul]

/-- Atomic probability measure `∑ i : Fin K, ENNReal.ofReal (p i) • Measure.dirac (y i)` on `ℝ`. -/
def discreteMeasure {K : ℕ} (y p : Fin K → ℝ) : Measure ℝ :=
  ∑ i : Fin K, ENNReal.ofReal (p i) • Measure.dirac (y i)

lemma discreteMeasure_def {K : ℕ} (y p : Fin K → ℝ) :
    discreteMeasure y p = ∑ i : Fin K, ENNReal.ofReal (p i) • Measure.dirac (y i) := by
  rfl

@[simp, grind =]
lemma discreteMeasure_apply {K : ℕ} (y p : Fin K → ℝ) (s : Set ℝ) :
    discreteMeasure y p s = ∑ i : Fin K, ENNReal.ofReal (p i) * s.indicator 1 (y i) := by
  simp [discreteMeasure]

/-- Whenever `IsProbDist p`, `discreteMeasure y p` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_discreteMeasure {K : ℕ} (y : Fin K → ℝ)
    {p : Fin K → ℝ} (hp : IsProbDist p) :
    IsProbabilityMeasure (discreteMeasure y p) := by
  refine ⟨?_⟩
  rw [discreteMeasure_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hp.nonneg i, hp.sum_eq_one, ENNReal.ofReal_one]

private lemma discreteMeasure_real_set {K : ℕ} (y : Fin K → ℝ)
    {p : Fin K → ℝ} (hp : IsProbDist p) (s : Set ℝ) :
    (discreteMeasure y p).real s =
      ∑ i : Fin K, by classical exact if y i ∈ s then p i else 0 := by
  classical
  rw [measureReal_def, discreteMeasure_apply]
  have hsum : ∑ i : Fin K, ENNReal.ofReal (p i) * s.indicator (1 : ℝ → ℝ≥0∞) (y i) =
      ∑ i : Fin K, ENNReal.ofReal (if y i ∈ s then p i else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : y i ∈ s <;> simp [hi]
  rw [hsum, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by split_ifs; exacts [hp.nonneg i, le_rfl],
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [hp.nonneg i, le_rfl])]

private lemma sum_by_parts_fin {K : ℕ} (a c : ℕ → ℝ) (ha0 : a 0 = 0) (hcK : c K = 0) :
    ∑ i : Fin K, (a (i.1 + 1) - a i.1) * c i.1 =
      ∑ i : Fin K, a (i.1 + 1) * (c i.1 - c (i.1 + 1)) := by
  induction K with
  | zero => simp
  | succ n _ =>
    have hsplit1 : ∑ i : Fin (n + 1), (a (i.1 + 1) - a i.1) * c i.1 =
        (∑ i : Fin (n + 1), a (i.1 + 1) * c i.1) - ∑ i : Fin (n + 1), a i.1 * c i.1 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsplit2 : ∑ i : Fin (n + 1), a (i.1 + 1) * (c i.1 - c (i.1 + 1)) =
        (∑ i : Fin (n + 1), a (i.1 + 1) * c i.1) -
          ∑ i : Fin (n + 1), a (i.1 + 1) * c (i.1 + 1) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit1, hsplit2]
    congr 1
    have hL : ∑ i : Fin (n + 1), a i.1 * c i.1 =
        ∑ i : Fin n, a (i.1 + 1) * c (i.1 + 1) := by
      rw [Fin.sum_univ_succ]; simp [ha0]
    have hR : ∑ i : Fin (n + 1), a (i.1 + 1) * c (i.1 + 1) =
        ∑ i : Fin n, a (i.1 + 1) * c (i.1 + 1) := by
      rw [Fin.sum_univ_castSucc]; simp [hcK]
    rw [hL, hR]

private lemma discrete_choquet_integral_eq {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (v : Fin K → ℝ) (p : Fin K → ℝ) (hp : IsProbDist p)
    (hμ : ∀ z : ℝ, 0 < z → μ.real {x | z < g x} = ∑ i : Fin K, if z < v i then p i else 0)
    (hv_mono : Monotone v) (hv_nn : ∀ i : Fin K, 0 ≤ v i)
    {w : ℝ → ℝ} (hw : IsCPTWeight w) :
    ∫ z in Set.Ioi (0 : ℝ), w (μ.real {x | z < g x}) =
      ∑ i : Fin K, v i *
        (w (∑ j : Fin K, if i ≤ j then p j else 0) -
          w (∑ j : Fin K, if i < j then p j else 0)) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · exfalso; have h1 := hp.sum_eq_one; simp at h1
  · let F : ℝ → ℝ := fun z ↦ w (μ.real {x | z < g x})
    let a : ℕ → ℝ := fun k ↦ if hk : k = 0 then 0 else
      if hlt : k ≤ K then v ⟨k - 1, by omega⟩ else v ⟨K - 1, by omega⟩
    let c : ℕ → ℝ := fun k ↦ w (∑ j : Fin K, if k ≤ j.1 then p j else 0)
    have ha0 : a 0 = 0 := by simp [a]
    have ha_succ : ∀ i : Fin K, a (i.1 + 1) = v i := fun i ↦ by
      simp [a, Nat.succ_le_of_lt i.2]
    have hc_le : ∀ i : Fin K, c i.1 = w (∑ j : Fin K, if i ≤ j then p j else 0) := fun i ↦ by
      simp only [c, Fin.le_def]
    have hc_lt : ∀ i : Fin K,
        c (i.1 + 1) = w (∑ j : Fin K, if i < j then p j else 0) := fun i ↦ by
      simp only [c, Fin.lt_def, Nat.succ_le_iff]
    have hcK : c K = 0 := by
      have hemp : (∑ j : Fin K, if K ≤ j.1 then p j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr j.2)
      simp only [c, hemp, hw.map_zero]
    have ha_mono : ∀ k, k < K → a k ≤ a (k + 1) := fun k hk ↦ by
      by_cases hk0 : k = 0
      · subst hk0; rw [ha0, ha_succ ⟨0, hK_pos⟩]; exact hv_nn _
      · have hk1 : k + 1 ≤ K := hk
        simp only [a, hk0, ↓reduceDIte, hk.le, hk1, Nat.add_sub_cancel, Nat.succ_ne_zero]
        exact hv_mono (Fin.mk_le_mk.mpr (by omega))
    have ha_mono_le : ∀ {i j : ℕ}, i ≤ j → j ≤ K → a i ≤ a j := fun {i j} hij hjK ↦ by
      induction hij with
      | refl => exact le_rfl
      | step hle ih => exact (ih (Nat.le_of_succ_le hjK)).trans (ha_mono _ hjK)
    have haK_nn : 0 ≤ a K := ha0 ▸ ha_mono_le (Nat.zero_le K) le_rfl
    have hF_anti : Antitone F := fun z₁ z₂ hle ↦
      hw.monotoneOn (measureReal_gt_mem_Icc μ g z₂) (measureReal_gt_mem_Icc μ g z₁)
        (antitone_measureReal_gt μ g hle)
    have hF_zero : ∀ z : ℝ, a K < z → F z = 0 := fun z hz ↦ by
      have hz0 : 0 < z := haK_nn.trans_lt hz
      have haK_eq : a K = v ⟨K - 1, by omega⟩ := by simp [a, Nat.ne_of_gt hK_pos]
      have hnone : ∀ j : Fin K, ¬ (z < v j) := fun j hlt ↦ by
        have hj : v j ≤ a K := by
          rw [haK_eq]
          exact hv_mono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.2))
        linarith
      have hsum0 : μ.real {x | z < g x} = 0 := by
        rw [hμ z hz0]
        exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hnone j)
      simp only [F, hsum0, hw.map_zero]
    have hF_ioc : IntegrableOn F (Set.Ioc (0 : ℝ) (a K)) := by
      refine ⟨hF_anti.measurable.aestronglyMeasurable, ?_⟩
      refine MeasureTheory.HasFiniteIntegral.of_bounded (C := 1) ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (hw.nonneg (measureReal_gt_mem_Icc μ g z))]
      exact hw.le_one (measureReal_gt_mem_Icc μ g z)
    have hIoi_eq : ∫ z in Set.Ioi (0 : ℝ), F z = ∫ z in Set.Ioc (0 : ℝ) (a K), F z := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi
        Set.Ioc_subset_Ioi_self ?_
      refine ae_of_all _ fun z hz ↦ ?_
      have hgt : a K < z := by
        simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at hz
        exact hz.2 hz.1
      exact hF_zero z hgt
    rw [hIoi_eq, ← intervalIntegral.integral_of_le haK_nn]
    conv_lhs => rw [← ha0]
    have h_ii : ∀ k < K, IntervalIntegrable F volume (a k) (a (k + 1)) := fun k hk ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (ha_mono k hk)]
      exact hF_ioc.mono_set (Set.Ioc_subset_Ioc (ha0 ▸ ha_mono_le (Nat.zero_le k) hk.le)
        (ha_mono_le hk le_rfl))
    rw [← intervalIntegral.sum_integral_adjacent_intervals h_ii]
    have hterm : ∀ k ∈ Finset.range K,
        ∫ z in a k..a (k + 1), F z = (a (k + 1) - a k) * c k := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      have hle : a k ≤ a (k + 1) := ha_mono k hk
      have hk0 : 0 ≤ a k := ha0 ▸ ha_mono_le (Nat.zero_le k) hk.le
      rw [intervalIntegral.integral_of_le hle]
      have hae : F =ᵐ[volume.restrict (Set.Ioc (a k) (a (k + 1)))] fun _ ↦ c k := by
        have hne_ae : ∀ᵐ z : ℝ ∂volume, z ≠ a (k + 1) :=
          ae_iff.mpr (by simp [Real.volume_singleton (a := a (k + 1))])
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae hne_ae] with z hz hne
        have hz_lt : z < a (k + 1) := lt_of_le_of_ne hz.2 hne
        have hz_pos : 0 < z := hk0.trans_lt hz.1
        have hsum : μ.real {x | z < g x} = ∑ j : Fin K, if k ≤ j.1 then p j else 0 := by
          rw [hμ z hz_pos]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hkj : k ≤ j.1
          · have hzv : z < v j := hz_lt.trans_le
              (by rw [← ha_succ j]; exact ha_mono_le (Nat.succ_le_succ hkj) j.2)
            simp [hkj, hzv]
          · have hnot : ¬ (z < v j) := by
              have hjle : v j ≤ a k := by
                rw [← ha_succ j]; exact ha_mono_le (Nat.lt_iff_add_one_le.mp (not_le.mp hkj)) hk.le
              linarith [hz.1]
            simp [hkj, hnot]
        simp only [F, c, hsum]
      rw [setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp hae),
        setIntegral_const, Real.volume_real_Ioc_of_le hle, smul_eq_mul]
    rw [Finset.sum_congr rfl hterm, ← Fin.sum_univ_eq_sum_range (fun k ↦ (a (k + 1) - a k) * c k),
      sum_by_parts_fin a c ha0 hcK]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ha_succ i, hc_le i, hc_lt i]

/-- **Equivalence of discrete and continuous CPT functionals** on an atomic finite probability
measure: whenever `y : Fin K → ℝ` is monotone (`y 0 ≤ ... ≤ y (K - 1)`) and `IsProbDist p`,
`discreteCptRisk uPos uNeg wPos wNeg y p` equals
`cptRisk (discreteMeasure y p) uPos uNeg wPos wNeg id`. -/
theorem discreteCptRisk_eq_cptRisk {K : ℕ} {uPos uNeg wPos wNeg : ℝ → ℝ}
    (hu : IsCPTUtility uPos uNeg) (hwP : IsCPTWeight wPos) (hwN : IsCPTWeight wNeg)
    {y p : Fin K → ℝ} (hy : Monotone y) (hp : IsProbDist p) :
    discreteCptRisk uPos uNeg wPos wNeg y p =
      cptRisk (discreteMeasure y p) uPos uNeg wPos wNeg id := by
  have : IsProbabilityMeasure (discreteMeasure y p) := isProbabilityMeasure_discreteMeasure y hp
  have hpos : cptPosPart (discreteMeasure y p) uPos wPos id =
      ∑ i : Fin K, uPos (y i) *
        (wPos (∑ j : Fin K, if i ≤ j then p j else 0) -
          wPos (∑ j : Fin K, if i < j then p j else 0)) := by
    rw [cptPosPart_apply]
    refine discrete_choquet_integral_eq (fun i ↦ uPos (y i)) p hp (fun z _ ↦ ?_)
      (hu.monotone_pos.comp hy) (fun i ↦ hu.nonneg_pos (y i)) hwP
    simpa [Set.mem_ofPred_eq] using discreteMeasure_real_set y hp {x | z < uPos x}
  have hneg : cptNegPart (discreteMeasure y p) uNeg wNeg id =
      ∑ i : Fin K, uNeg (y i) *
        (wNeg (∑ j : Fin K, if j ≤ i then p j else 0) -
          wNeg (∑ j : Fin K, if j < i then p j else 0)) := by
    rw [cptNegPart_apply]
    change ∫ z in Set.Ioi (0 : ℝ), wNeg ((discreteMeasure y p).real {x | z < uNeg x}) = _
    let v' : Fin K → ℝ := fun k ↦ uNeg (y k.rev)
    let p' : Fin K → ℝ := fun k ↦ p k.rev
    have hp' : IsProbDist p' := hp.comp_equiv Fin.revPerm
    have hv'_mono : Monotone v' := fun i j hij ↦
      hu.antitone_neg (hy (Fin.rev_le_rev.mpr hij))
    have hμ' : ∀ z : ℝ, 0 < z → (discreteMeasure y p).real {x | z < uNeg x} =
        ∑ k : Fin K, if z < v' k then p' k else 0 := fun z _ ↦ by
      rw [discreteMeasure_real_set y hp]
      simpa [v', p', Set.mem_ofPred_eq] using
        (Equiv.sum_comp Fin.revPerm (fun i : Fin K ↦ if z < uNeg (y i) then p i else 0)).symm
    have hch := discrete_choquet_integral_eq v' p' hp' hμ' hv'_mono
      (fun k ↦ hu.nonneg_neg (y k.rev)) hwN
    rw [hch]
    refine (Equiv.sum_comp Fin.revPerm fun k : Fin K ↦
      uNeg (y k.rev) * (wNeg (∑ j : Fin K, if k ≤ j then p j.rev else 0) -
        wNeg (∑ j : Fin K, if k < j then p j.rev else 0))).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    congr 2
    · rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin K ↦ if j ≤ i then p j else 0)]
      refine congrArg wNeg (Finset.sum_congr rfl fun j _ ↦ ?_)
      simp only [Fin.revPerm_apply]
      by_cases h1 : i.rev ≤ j <;> by_cases h2 : j.rev ≤ i
      · simp [h1, h2]
      · exact absurd (by simpa using Fin.rev_le_rev.mpr h1) h2
      · exact absurd (by simpa using Fin.rev_le_rev.mpr h2) h1
      · simp [h1, h2]
    · rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin K ↦ if j < i then p j else 0)]
      refine congrArg wNeg (Finset.sum_congr rfl fun j _ ↦ ?_)
      simp only [Fin.revPerm_apply]
      by_cases h1 : i.rev < j <;> by_cases h2 : j.rev < i
      · simp [h1, h2]
      · exact absurd (by simpa using Fin.rev_lt_rev.mpr h1) h2
      · exact absurd (by simpa using Fin.rev_lt_rev.mpr h2) h1
      · simp [h1, h2]
  rw [cptRisk_apply, hpos, hneg, discreteCptRisk_apply]

/-- **Endpoint-separated split formula** for `discreteCptRisk`: when `0 < l < K` and `l`
separates nonpositive (`i.1 < l → y i ≤ 0`) from nonnegative (`l ≤ i.1 → 0 ≤ y i`) outcomes,
the top positive term simplifies using `wPos 0 = 0` and the bottom negative term simplifies using
`wNeg 0 = 0`. -/
theorem discreteCptRisk_eq_split_endpoints {K : ℕ} {uPos uNeg wPos wNeg : ℝ → ℝ}
    (hu : IsCPTUtility uPos uNeg) (hwP0 : wPos 0 = 0) (hwN0 : wNeg 0 = 0)
    {y : Fin K → ℝ} {l : ℕ} (hl0 : 0 < l) (hlK : l < K)
    (hneg : ∀ i : Fin K, i.1 < l → y i ≤ 0) (hpos : ∀ i : Fin K, l ≤ i.1 → 0 ≤ y i)
    (p : Fin K → ℝ) :
    discreteCptRisk uPos uNeg wPos wNeg y p =
      ((∑ i ∈ (Finset.univ.filter (fun i : Fin K ↦ l ≤ i.1 ∧ i.1 + 1 < K)),
          uPos (y i) * (wPos (∑ j : Fin K, if i ≤ j then p j else 0) -
            wPos (∑ j : Fin K, if i < j then p j else 0))) +
        uPos (y ⟨K - 1, Nat.sub_lt (hl0.trans hlK) zero_lt_one⟩) *
          wPos (p ⟨K - 1, Nat.sub_lt (hl0.trans hlK) zero_lt_one⟩)) -
      (uNeg (y ⟨0, hl0.trans hlK⟩) * wNeg (p ⟨0, hl0.trans hlK⟩) +
        ∑ i ∈ (Finset.univ.filter (fun i : Fin K ↦ 0 < i.1 ∧ i.1 < l)),
          uNeg (y i) * (wNeg (∑ j : Fin K, if j ≤ i then p j else 0) -
            wNeg (∑ j : Fin K, if j < i then p j else 0))) := by
  rw [discreteCptRisk_eq_split hu wPos wNeg hneg hpos p]
  let topIdx : Fin K := ⟨K - 1, Nat.sub_lt (hl0.trans hlK) zero_lt_one⟩
  let botIdx : Fin K := ⟨0, hl0.trans hlK⟩
  have htop_val : topIdx.1 = K - 1 := rfl
  have hbot_val : botIdx.1 = 0 := rfl
  have htop_mem : topIdx ∈ Finset.univ.filter (fun i : Fin K ↦ l ≤ i.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, htop_val]; omega
  have hbot_mem : botIdx ∈ Finset.univ.filter (fun i : Fin K ↦ i.1 < l) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbot_val]; exact hl0
  have hP_erase :
      (Finset.univ.filter (fun i : Fin K ↦ l ≤ i.1)).erase topIdx =
        Finset.univ.filter (fun i : Fin K ↦ l ≤ i.1 ∧ i.1 + 1 < K) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff, htop_val]
    omega
  have hN_erase :
      (Finset.univ.filter (fun i : Fin K ↦ i.1 < l)).erase botIdx =
        Finset.univ.filter (fun i : Fin K ↦ 0 < i.1 ∧ i.1 < l) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff, hbot_val]
    omega
  have hP_top :
      uPos (y topIdx) * (wPos (∑ j : Fin K, if topIdx ≤ j then p j else 0) -
          wPos (∑ j : Fin K, if topIdx < j then p j else 0)) =
        uPos (y topIdx) * wPos (p topIdx) := by
    have h1 : (∑ j : Fin K, if topIdx ≤ j then p j else 0) = p topIdx := by
      rw [Finset.sum_eq_single topIdx]
      · simp
      · intro b _ hb
        have hnot : ¬ (topIdx ≤ b) := fun h ↦ hb (by
          have hval : topIdx.1 ≤ b.1 := h
          rw [htop_val] at hval
          exact Fin.ext (by rw [htop_val]; omega))
        simp [hnot]
      · simp
    have h2 : (∑ j : Fin K, if topIdx < j then p j else 0) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by
        have hnot : ¬ (topIdx < b) := fun h ↦ by
          have hval : topIdx.1 < b.1 := h
          rw [htop_val] at hval
          omega
        simp [hnot]
    rw [h1, h2, hwP0, sub_zero]
  have hN_bot :
      uNeg (y botIdx) * (wNeg (∑ j : Fin K, if j ≤ botIdx then p j else 0) -
          wNeg (∑ j : Fin K, if j < botIdx then p j else 0)) =
        uNeg (y botIdx) * wNeg (p botIdx) := by
    have h1 : (∑ j : Fin K, if j ≤ botIdx then p j else 0) = p botIdx := by
      rw [Finset.sum_eq_single botIdx]
      · simp
      · intro b _ hb
        have hnot : ¬ (b ≤ botIdx) := fun h ↦ hb (by
          have hval : b.1 ≤ botIdx.1 := h
          rw [hbot_val] at hval
          exact Fin.ext (by rw [hbot_val]; omega))
        simp [hnot]
      · simp
    have h2 : (∑ j : Fin K, if j < botIdx then p j else 0) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by
        have hnot : ¬ (b < botIdx) := fun h ↦ by
          have hval : b.1 < botIdx.1 := h
          rw [hbot_val] at hval
          omega
        simp [hnot]
    rw [h1, h2, hwN0, sub_zero]
  rw [← Finset.add_sum_erase _ _ htop_mem, hP_erase, hP_top, add_comm (uPos (y topIdx) * _),
    ← Finset.add_sum_erase _ _ hbot_mem, hN_erase, hN_bot]

/-- Tversky–Kahneman probability weighting function
`w(κ) = κ ^ η / (κ ^ η + (1 - κ) ^ η) ^ (1 / η)`. -/
def tkWeight (η κ : ℝ) : ℝ :=
  κ ^ η / (κ ^ η + (1 - κ) ^ η) ^ (1 / η)

lemma tkWeight_def (η : ℝ) :
    tkWeight η = fun κ ↦ κ ^ η / (κ ^ η + (1 - κ) ^ η) ^ (1 / η) := by
  rfl

@[simp, grind =]
lemma tkWeight_apply (η κ : ℝ) :
    tkWeight η κ = κ ^ η / (κ ^ η + (1 - κ) ^ η) ^ (1 / η) := by
  rfl

/-- At `κ = 0`, `tkWeight η 0 = 0` for `η ≠ 0`. -/
theorem tkWeight_zero {η : ℝ} (hη : η ≠ 0) : tkWeight η 0 = 0 := by
  simp [tkWeight, Real.zero_rpow hη]

/-- At `κ = 1`, `tkWeight η 1 = 1` for `η ≠ 0`. -/
theorem tkWeight_one {η : ℝ} (hη : η ≠ 0) : tkWeight η 1 = 1 := by
  simp [tkWeight, Real.zero_rpow hη]

/-- At exponent `η = 1`, `tkWeight 1 κ = κ` for every `κ : ℝ`. -/
theorem tkWeight_one_param (κ : ℝ) : tkWeight 1 κ = κ := by
  simp [tkWeight]

/-- For `η ∈ (0, 1]` and `κ ∈ [0, 1]`, `tkWeight η κ ∈ [0, 1]`. -/
theorem tkWeight_mem_Icc {η κ : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    tkWeight η κ ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : 0 ≤ κ ^ η := Real.rpow_nonneg hκ0 η
  have h2 : 0 ≤ (1 - κ) ^ η := Real.rpow_nonneg (sub_nonneg.mpr hκ1) η
  have hden_nn : 0 ≤ (κ ^ η + (1 - κ) ^ η) ^ (1 / η) := Real.rpow_nonneg (add_nonneg h1 h2) _
  refine ⟨div_nonneg h1 hden_nn, ?_⟩
  have hk_le : κ ≤ κ ^ η := by
    rcases eq_or_lt_of_le hκ0 with rfl | hpos
    · simp [Real.zero_rpow hη0.ne']
    · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hκ1 hη1
  have h1k_le : 1 - κ ≤ (1 - κ) ^ η := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hκ1) with h0 | hpos
    · rw [← h0, Real.zero_rpow hη0.ne']
    · simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hpos (by linarith : 1 - κ ≤ 1) hη1
  have hsum_ge : 1 ≤ κ ^ η + (1 - κ) ^ η := by linarith
  have hden_ge : 1 ≤ (κ ^ η + (1 - κ) ^ η) ^ (1 / η) :=
    Real.one_le_rpow hsum_ge (one_div_nonneg.mpr hη0.le)
  have hnum_le : κ ^ η ≤ 1 := Real.rpow_le_one hκ0 hκ1 hη0.le
  exact (div_le_one (zero_lt_one.trans_le hden_ge)).mpr (hnum_le.trans hden_ge)

/-- Prelec probability weighting function `w(κ) = exp(-(-log κ)^η)` for `κ > 0`, extended by `0`
for `κ ≤ 0`. -/
def prelecWeight (η κ : ℝ) : ℝ :=
  if κ ≤ 0 then 0 else Real.exp (- (-Real.log κ) ^ η)

lemma prelecWeight_def (η : ℝ) :
    prelecWeight η = fun κ ↦ if κ ≤ 0 then 0 else Real.exp (- (-Real.log κ) ^ η) := by
  rfl

@[simp, grind =]
lemma prelecWeight_apply (η κ : ℝ) :
    prelecWeight η κ = if κ ≤ 0 then 0 else Real.exp (- (-Real.log κ) ^ η) := by
  rfl

/-- At `κ = 0`, `prelecWeight η 0 = 0`. -/
theorem prelecWeight_zero (η : ℝ) : prelecWeight η 0 = 0 := by
  simp [prelecWeight]

/-- At `κ = 1`, `prelecWeight η 1 = 1` for `η ≠ 0`. -/
theorem prelecWeight_one {η : ℝ} (hη : η ≠ 0) : prelecWeight η 1 = 1 := by
  simp [prelecWeight, Real.zero_rpow hη]

/-- At `η = 1`, `prelecWeight 1 κ = κ` for every `κ ≥ 0`. -/
theorem prelecWeight_one_param {κ : ℝ} (hκ : 0 ≤ κ) : prelecWeight 1 κ = κ := by
  rcases eq_or_lt_of_le hκ with rfl | hpos
  · simp
  · simp [prelecWeight, not_le.mpr hpos, Real.exp_log hpos]

/-- For `κ ∈ [0, 1]` and `η ∈ ℝ`, `prelecWeight η κ ∈ [0, 1]`. -/
theorem prelecWeight_mem_Icc (η : ℝ) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    prelecWeight η κ ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h0 : κ ≤ 0
  · simp [prelecWeight, h0]
  · have hpos : 0 < κ := not_le.mp h0
    simp only [prelecWeight, h0, ↓reduceIte]
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    exact neg_nonpos.mpr (Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hκ0 hκ1)) η)

/-- For `0 ≤ η`, `prelecWeight η` is monotone on `[0, 1]`. -/
theorem monotoneOn_prelecWeight {η : ℝ} (hη : 0 ≤ η) :
    MonotoneOn (prelecWeight η) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  by_cases hx0 : x ≤ 0
  · simp only [prelecWeight, hx0, ↓reduceIte]
    exact (prelecWeight_mem_Icc η hy.1 hy.2).1
  · have hy0 : ¬ y ≤ 0 := fun h ↦ hx0 (hxy.trans h)
    have hx_pos : 0 < x := not_le.mp hx0
    have hy_pos : 0 < y := not_le.mp hy0
    simp only [prelecWeight, hx0, hy0, ↓reduceIte, Real.exp_le_exp, neg_le_neg_iff]
    refine Real.rpow_le_rpow (neg_nonneg.mpr (Real.log_nonpos hy.1 hy.2)) ?_ hη
    exact neg_le_neg (Real.log_le_log hx_pos hxy)

private lemma isCPTWeight_sq : IsCPTWeight (fun p : ℝ ↦ p ^ 2) := by
  refine ⟨fun p hp ↦ ⟨sq_nonneg p, by nlinarith [hp.1, hp.2]⟩,
    fun x hx y hy hxy ↦ by nlinarith [hx.1, hy.1], ⟨2, ?_⟩, by norm_num, by norm_num⟩
  intro x hx y hy
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  have hbound : |x ^ 2 - y ^ 2| ≤ 2 * |x - y| := by
    have hfac : x ^ 2 - y ^ 2 = (x + y) * (x - y) := by ring
    rw [hfac, abs_mul]
    have hxy_abs : |x + y| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    exact mul_le_mul_of_nonneg_right hxy_abs (abs_nonneg _)
  have hle : ENNReal.ofReal |x ^ 2 - y ^ 2| ≤ ENNReal.ofReal (2 * |x - y|) :=
    ENNReal.ofReal_le_ofReal hbound
  simpa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] using hle

/-- **Failure of coherence for CPT valuation on `Fin 2`**: even with `IsCPTUtility`
(`u⁺(x) = max x 0`, `u⁻(x) = max (-x) 0`) and `IsCPTWeight` (`w⁺(p) = w⁻(p) = p ^ 2`), the CPT
valuation on `Fin 2` with the uniform probability distribution is not a coherent risk measure
(it violates both translation invariance and subadditivity). -/
theorem not_isCoherentRiskMeasure_cptRisk_fin2 :
    let P : Measure (Fin 2) :=
      ∑ i : Fin 2, ENNReal.ofReal ((1 / 2 : ℝ)) • Measure.dirac i
    let w : ℝ → ℝ := fun p ↦ p ^ 2
    IsProbabilityMeasure P ∧ IsCPTWeight w ∧
      ¬ IsCoherentRiskMeasure (1 : Fin 2 → ℝ)
        (cptRisk P (fun x ↦ max x 0) (fun x ↦ max (-x) 0) w w) := by
  let P : Measure (Fin 2) := ∑ i : Fin 2, ENNReal.ofReal ((1 / 2 : ℝ)) • Measure.dirac i
  let w : ℝ → ℝ := fun p ↦ p ^ 2
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, Fin.sum_univ_two, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hPreal : ∀ s : Set (Fin 2),
      P.real s = ∑ i : Fin 2, by classical exact if i ∈ s then (1 / 2 : ℝ) else 0 := by
    intro s
    classical
    rw [measureReal_def]
    have hsum : P s = ∑ i : Fin 2, ENNReal.ofReal (if i ∈ s then (1 / 2 : ℝ) else 0) := by
      simp only [P, Fin.sum_univ_two, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
      by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s <;> simp [h0, h1]
    rw [hsum, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by split_ifs <;> norm_num,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num)]
  refine ⟨hP, isCPTWeight_sq, fun hcoh ↦ ?_⟩
  let X : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let Y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hp : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
    ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hX_eq : cptRisk P (fun x ↦ max x 0) (fun x ↦ max (-x) 0) w w X =
      discreteCptRisk (fun x ↦ max x 0) (fun x ↦ max (-x) 0) w w X (fun _ ↦ 1 / 2) := by
    have hpos : cptPosPart P (fun x ↦ max x 0) w X =
        ∑ i : Fin 2, max (X i) 0 *
          (w (∑ j : Fin 2, if i ≤ j then (1 / 2 : ℝ) else 0) -
            w (∑ j : Fin 2, if i < j then (1 / 2 : ℝ) else 0)) := by
      rw [cptPosPart_apply]
      refine discrete_choquet_integral_eq (fun i ↦ max (X i) 0) (fun _ ↦ 1 / 2) hp
        (fun z _ ↦ by simpa [Set.mem_ofPred_eq] using hPreal {i | z < max (X i) 0})
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [X])
        (fun i ↦ le_max_right _ _) isCPTWeight_sq
    have hneg : cptNegPart P (fun x ↦ max (-x) 0) w X = 0 := by
      rw [cptNegPart_apply]
      have hzero : ∀ z ∈ Set.Ioi (0 : ℝ), w (P.real {i | z < max (-X i) 0}) = 0 := fun z hz ↦ by
        have h0 : ∀ i : Fin 2, ¬ (z < max (-X i) 0) := fun i ↦ by
          fin_cases i <;> simp [X, hz.le]
        have hemp : {i : Fin 2 | z < max (-X i) 0} = ∅ := by
          ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact h0 i
        rw [hemp, measureReal_empty]; norm_num [w]
      rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero]
    rw [cptRisk_apply, hpos, hneg, discreteCptRisk_apply]
    have hsum0 : (∑ i : Fin 2, max (-X i) 0 *
        (w (∑ j : Fin 2, if j ≤ i then (1 / 2 : ℝ) else 0) -
          w (∑ j : Fin 2, if j < i then (1 / 2 : ℝ) else 0))) = 0 := by
      simp [Fin.sum_univ_two, X]
    rw [hsum0]
  have hY_eq : cptRisk P (fun x ↦ max x 0) (fun x ↦ max (-x) 0) w w Y =
      cptRisk P (fun x ↦ max x 0) (fun x ↦ max (-x) 0) w w X := by
    have hmap : ∀ (f : ℝ → ℝ) (z : ℝ),
        P.real {i | z < f (Y i)} = P.real {i | z < f (X i)} := fun f z ↦ by
      rw [hPreal, hPreal, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Set.mem_ofPred_eq, Y, X]
      by_cases h0 : z < f 0 <;> by_cases h1 : z < f 1 <;> simp [h0, h1, add_comm]
    simp only [cptRisk_apply, cptPosPart_apply, cptNegPart_apply]
    congr 1
    · exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
        simp only [hmap (fun x ↦ max x 0) z]
    · exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
        simp only [hmap (fun x ↦ max (-x) 0) z]
  have hX_val : cptRisk P (fun x ↦ max x 0) (fun x ↦ max (-x) 0) w w X = 1 / 4 := by
    rw [hX_eq]
    simp [discreteCptRisk_apply, Fin.sum_univ_two, X, w]
    norm_num
  have hXY_eq : X + Y = fun _ ↦ (1 : ℝ) := by
    ext i; fin_cases i <;> simp [X, Y]
  have hXY_val : cptRisk P (fun x ↦ max x 0) (fun x ↦ max (-x) 0) w w (X + Y) = 1 := by
    rw [hXY_eq, cptRisk_const P isCPTUtility_posPart_negPart isCPTWeight_sq isCPTWeight_sq 1]
    norm_num
  have hsub := hcoh.map_add_le X Y
  rw [hXY_val, hY_eq, hX_val] at hsub
  norm_num at hsub

end DiscreteCPT

end ProbabilityTheory
