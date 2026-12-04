module

public import PaperLib.Probability.Gaussian.Isoperimetry.MinkowskiContent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Logarithmic Cheeger Constant

The logarithmic Cheeger (log-isoperimetric) constant of a measure on a pseudo-extended metric
space, extending `PaperLib.Probability.Gaussian.Isoperimetry.MinkowskiContent`.

For a measure `μ` on a pseudo-extended metric measurable space `E`, the logarithmic Cheeger
constant is defined as the infimum of the log-isoperimetric quotient
`lowerMinkowskiContent μ A / (μ A * ENNReal.ofReal (√(Real.log (μ.real Set.univ / μ.real A))))`
over measurable sets `A` satisfying `0 < μ A` and `2 * μ A ≤ μ Set.univ`. For probability measures
this reduces to sets with `0 < μ A ≤ 1 / 2`, where `Real.log (μ.real A)⁻¹ ≥ Real.log 2 > 0`.

## Main declarations

- **Definition and characterizations (`MeasureTheory.Measure`)**: `logCheegerConstant`,
  `logCheegerConstant_def`, `logCheegerConstant_le_div`, `le_logCheegerConstant_iff`,
  `logCheegerConstant_le_div_prob`, `le_logCheegerConstant_iff_prob`,
  `logCheegerConstant_eq_iInf_isoperimetricProfile`.
- **Comparison with Cheeger quotients (`MeasureTheory.Measure`)**:
  `cheegerConstant_le_lowerMinkowskiContent_div_of_two_mul_le`,
  `mul_logCheegerConstant_le_lowerMinkowskiContent_div`.
- **Invariance and scaling (`MeasureTheory.Isometry`, `MeasureTheory.Measure`)**:
  `Isometry.logCheegerConstant_map`, `Measure.logCheegerConstant_map_add_const`,
  `Measure.logCheegerConstant_smul_measure`.
- **Boundary and Gaussian witnesses (`MeasureTheory.Measure`, `ProbabilityTheory`)**:
  `Measure.logCheegerConstant_zero`, `Measure.logCheegerConstant_dirac`,
  `ProbabilityTheory.logCheegerConstant_stdGaussian_le`,
  `ProbabilityTheory.logCheegerConstant_stdGaussian_finOne_le`,
  `ProbabilityTheory.logCheegerConstant_stdGaussian_finOne_lt_top`.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open PaperLib.MeasureTheory.Measure
  (lowerMinkowskiContent isoperimetricProfile cheegerConstant lowerMinkowskiContent_smul_measure
    isoperimetricProfile_le le_isoperimetricProfile cheegerConstant_le_div)
open PaperLib.MeasureTheory.Isometry (lowerMinkowskiContent_preimage)
open PaperLib.ProbabilityTheory
  (stdGaussian_setOf_inner_lt stdGaussian_real_setOf_inner_lt
    lowerMinkowskiContent_stdGaussian_setOf_inner_lt)
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Definition and Characterizations -/

namespace Measure

section LogCheeger

variable {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E]

/-- The **logarithmic Cheeger constant** (log-isoperimetric constant) of `μ : Measure E`, defined
as the infimum over measurable sets `A` with `0 < μ A`, `2 * μ A ≤ μ Set.univ`, and
`μ Set.univ ≠ ⊤` of
`lowerMinkowskiContent μ A / (μ A * ENNReal.ofReal (√(Real.log (μ.real Set.univ / μ.real A))))`.
-/
def logCheegerConstant (μ : Measure E) : ℝ≥0∞ :=
  ⨅ (A : Set E) (_ : MeasurableSet A) (_ : 0 < μ A) (_ : 2 * μ A ≤ μ Set.univ)
      (_ : μ Set.univ ≠ ⊤),
    lowerMinkowskiContent μ A /
      (μ A * ENNReal.ofReal (Real.sqrt (Real.log (μ.real Set.univ / μ.real A))))

/-- Definitional unfolding of `Measure.logCheegerConstant`. -/
theorem logCheegerConstant_def (μ : Measure E) :
    μ.logCheegerConstant =
      ⨅ (A : Set E) (_ : MeasurableSet A) (_ : 0 < μ A) (_ : 2 * μ A ≤ μ Set.univ)
          (_ : μ Set.univ ≠ ⊤),
        lowerMinkowskiContent μ A /
          (μ A * ENNReal.ofReal (Real.sqrt (Real.log (μ.real Set.univ / μ.real A)))) := by
  rfl

/-- Any measurable set `A` with `0 < μ A`, `2 * μ A ≤ μ Set.univ`, and `μ Set.univ ≠ ⊤` bounds
`μ.logCheegerConstant` from above by its log-isoperimetric quotient. -/
theorem logCheegerConstant_le_div (μ : Measure E) {A : Set E} (hAm : MeasurableSet A)
    (hA0 : 0 < μ A) (hA2 : 2 * μ A ≤ μ Set.univ) (hμ : μ Set.univ ≠ ⊤) :
    μ.logCheegerConstant ≤
      lowerMinkowskiContent μ A /
        (μ A * ENNReal.ofReal (Real.sqrt (Real.log (μ.real Set.univ / μ.real A)))) :=
  iInf₂_le_of_le A hAm (iInf₂_le_of_le hA0 hA2 (iInf_le _ hμ))

/-- Lower-bound characterization of `Measure.logCheegerConstant`. -/
theorem le_logCheegerConstant_iff (μ : Measure E) {c : ℝ≥0∞} :
    c ≤ μ.logCheegerConstant ↔
      ∀ A : Set E, MeasurableSet A → 0 < μ A → 2 * μ A ≤ μ Set.univ → μ Set.univ ≠ ⊤ →
        c ≤ lowerMinkowskiContent μ A /
          (μ A * ENNReal.ofReal (Real.sqrt (Real.log (μ.real Set.univ / μ.real A)))) := by
  simp only [logCheegerConstant_def, le_iInf_iff]

omit [PseudoEMetricSpace E] in
private lemma two_mul_le_univ_iff_le_half (μ : Measure E) [IsProbabilityMeasure μ] (A : Set E) :
    2 * μ A ≤ μ Set.univ ↔ μ A ≤ 1 / 2 := by
  rw [measure_univ, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    mul_comm]

/-- For a probability measure `μ`, any measurable set `A` with `0 < μ A ≤ 1 / 2` bounds
`μ.logCheegerConstant` from above by
`lowerMinkowskiContent μ A / (μ A * ENNReal.ofReal (Real.sqrt (Real.log (μ.real A)⁻¹)))`. -/
theorem logCheegerConstant_le_div_prob (μ : Measure E) [IsProbabilityMeasure μ] {A : Set E}
    (hAm : MeasurableSet A) (hA0 : 0 < μ A) (hA2 : μ A ≤ 1 / 2) :
    μ.logCheegerConstant ≤
      lowerMinkowskiContent μ A /
        (μ A * ENNReal.ofReal (Real.sqrt (Real.log (μ.real A)⁻¹))) := by
  have h := logCheegerConstant_le_div μ hAm hA0 ((two_mul_le_univ_iff_le_half μ A).mpr hA2)
    (measure_ne_top μ Set.univ)
  simpa only [probReal_univ, one_div] using h

/-- Lower-bound characterization of `Measure.logCheegerConstant` for a probability measure. -/
theorem le_logCheegerConstant_iff_prob (μ : Measure E) [IsProbabilityMeasure μ] {c : ℝ≥0∞} :
    c ≤ μ.logCheegerConstant ↔
      ∀ A : Set E, MeasurableSet A → 0 < μ A → μ A ≤ 1 / 2 →
        c ≤ lowerMinkowskiContent μ A /
          (μ A * ENNReal.ofReal (Real.sqrt (Real.log (μ.real A)⁻¹))) := by
  rw [le_logCheegerConstant_iff]
  constructor
  · intro h A hAm hA0 hA2
    simpa only [probReal_univ, one_div] using
      h A hAm hA0 ((two_mul_le_univ_iff_le_half μ A).mpr hA2) (measure_ne_top μ Set.univ)
  · intro h A hAm hA0 hA2 _
    simpa only [probReal_univ, one_div] using
      h A hAm hA0 ((two_mul_le_univ_iff_le_half μ A).mp hA2)

/-- For a probability measure `μ`, the logarithmic Cheeger constant equals the infimum of
`isoperimetricProfile μ v / ENNReal.ofReal (v * Real.sqrt (Real.log v⁻¹))` over
`v ∈ Set.Ioc (0 : ℝ) (1 / 2)`. -/
theorem logCheegerConstant_eq_iInf_isoperimetricProfile (μ : Measure E) [IsProbabilityMeasure μ] :
    μ.logCheegerConstant =
      ⨅ v ∈ Set.Ioc (0 : ℝ) (1 / 2),
        isoperimetricProfile μ v / ENNReal.ofReal (v * Real.sqrt (Real.log v⁻¹)) := by
  have hhalf_eq : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ from one_div 2, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat, ← one_div]
  have hden_eq {A : Set E} (hA0 : 0 < μ A) :
      μ A * ENNReal.ofReal (Real.sqrt (Real.log (μ.real A)⁻¹)) =
        ENNReal.ofReal (μ.real A * Real.sqrt (Real.log (μ.real A)⁻¹)) := by
    rw [← ofReal_measureReal (measure_ne_top μ A), ← ENNReal.ofReal_mul measureReal_nonneg]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun v hv ↦ ?_
    have hv_inv : (2 : ℝ) ≤ v⁻¹ := by
      rw [le_inv_comm₀ zero_lt_two hv.1]; simpa only [one_div] using hv.2
    have hlog_pos : 0 < Real.log v⁻¹ :=
      lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log zero_lt_two hv_inv)
    have hden_pos : 0 < v * Real.sqrt (Real.log v⁻¹) :=
      mul_pos hv.1 (Real.sqrt_pos.mpr hlog_pos)
    have hd0 : ENNReal.ofReal (v * Real.sqrt (Real.log v⁻¹)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hden_pos).ne'
    rw [ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl ENNReal.ofReal_ne_top)]
    refine le_isoperimetricProfile μ fun A hAm hAv ↦ ?_
    rw [← ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl ENNReal.ofReal_ne_top)]
    have hA_eq : μ A = ENNReal.ofReal v := hAv ▸ (ofReal_measureReal (measure_ne_top μ A)).symm
    have hA0 : 0 < μ A := hA_eq ▸ ENNReal.ofReal_pos.mpr hv.1
    have hA2 : μ A ≤ 1 / 2 := by rw [hA_eq, hhalf_eq]; exact ENNReal.ofReal_le_ofReal hv.2
    have hstep := logCheegerConstant_le_div_prob μ hAm hA0 hA2
    rw [hden_eq hA0, hAv] at hstep
    exact hstep
  · rw [le_logCheegerConstant_iff_prob]
    intro A hAm hA0 hA2
    have hv_pos : 0 < μ.real A := ENNReal.toReal_pos hA0.ne' (measure_ne_top μ A)
    have hv_le : μ.real A ≤ 1 / 2 := by
      rw [Measure.real_def]
      have hle := ENNReal.toReal_mono (by norm_num) hA2
      simpa [ENNReal.toReal_div] using hle
    calc
      (⨅ v ∈ Set.Ioc (0 : ℝ) (1 / 2),
          isoperimetricProfile μ v / ENNReal.ofReal (v * Real.sqrt (Real.log v⁻¹)))
          ≤ isoperimetricProfile μ (μ.real A) /
              ENNReal.ofReal (μ.real A * Real.sqrt (Real.log (μ.real A)⁻¹)) :=
        iInf₂_le (μ.real A) ⟨hv_pos, hv_le⟩
      _ ≤ lowerMinkowskiContent μ A /
            (μ A * ENNReal.ofReal (Real.sqrt (Real.log (μ.real A)⁻¹))) := by
        rw [hden_eq hA0]; exact ENNReal.div_le_div_right (isoperimetricProfile_le μ hAm rfl) _

/-! ### 2. Comparison with Cheeger Quotients -/

/-- For any measurable set `A` with `0 < μ A`, `2 * μ A ≤ μ Set.univ`, and `μ Set.univ ≠ ⊤`, the
Cheeger constant is bounded above by `lowerMinkowskiContent μ A / μ A`. -/
theorem cheegerConstant_le_lowerMinkowskiContent_div_of_two_mul_le (μ : Measure E) {A : Set E}
    (hAm : MeasurableSet A) (hA0 : 0 < μ A) (hA2 : 2 * μ A ≤ μ Set.univ)
    (hμ : μ Set.univ ≠ ⊤) :
    cheegerConstant μ ≤ lowerMinkowskiContent μ A / μ A := by
  have hA_ne_top : μ A ≠ ⊤ := ne_top_of_le_ne_top hμ (measure_mono (Set.subset_univ A))
  have hadd : μ A + μ A ≤ μ Set.univ := by simpa only [two_mul] using hA2
  have hA_lt : μ A < μ Set.univ :=
    lt_of_lt_of_le (by simpa only [add_zero] using ENNReal.add_lt_add_left hA_ne_top hA0) hadd
  have hle_sub : μ A ≤ μ Set.univ - μ A := ENNReal.le_sub_of_add_le_right hA_ne_top hadd
  simpa only [min_eq_left hle_sub] using cheegerConstant_le_div μ hAm hA0 hA_lt

/-- For a finite measure `μ` and any measurable set `A` with `0 < μ A` and `2 * μ A ≤ μ Set.univ`,
`ENNReal.ofReal (Real.sqrt (Real.log 2)) * μ.logCheegerConstant ≤ lowerMinkowskiContent μ A / μ A`.
-/
theorem mul_logCheegerConstant_le_lowerMinkowskiContent_div (μ : Measure E) [IsFiniteMeasure μ]
    {A : Set E} (hAm : MeasurableSet A) (hA0 : 0 < μ A) (hA2 : 2 * μ A ≤ μ Set.univ) :
    ENNReal.ofReal (Real.sqrt (Real.log 2)) * μ.logCheegerConstant ≤
      lowerMinkowskiContent μ A / μ A := by
  have hA_real_pos : 0 < μ.real A := ENNReal.toReal_pos hA0.ne' (measure_ne_top μ A)
  have htwo_real : 2 * μ.real A ≤ μ.real Set.univ := by
    have hfin : 2 * μ A ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ A)
    have hmono := ENNReal.toReal_mono (measure_ne_top μ Set.univ) hA2
    simpa [Measure.real_def, ENNReal.toReal_mul] using hmono
  have hratio_ge : (2 : ℝ) ≤ μ.real Set.univ / μ.real A :=
    (le_div_iff₀ hA_real_pos).mpr htwo_real
  have hlog_ge : Real.log 2 ≤ Real.log (μ.real Set.univ / μ.real A) :=
    Real.log_le_log zero_lt_two hratio_ge
  have hsqrt_ge : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log (μ.real Set.univ / μ.real A)) :=
    Real.sqrt_le_sqrt hlog_ge
  have hs_le : ENNReal.ofReal (Real.sqrt (Real.log 2)) ≤
      ENNReal.ofReal (Real.sqrt (Real.log (μ.real Set.univ / μ.real A))) :=
    ENNReal.ofReal_le_ofReal hsqrt_ge
  have hs_pos : 0 < ENNReal.ofReal (Real.sqrt (Real.log (μ.real Set.univ / μ.real A))) :=
    ENNReal.ofReal_pos.mpr (lt_of_lt_of_le (Real.sqrt_pos.mpr (Real.log_pos one_lt_two)) hsqrt_ge)
  have hdiv : μ.logCheegerConstant ≤
      (lowerMinkowskiContent μ A / μ A) /
        ENNReal.ofReal (Real.sqrt (Real.log (μ.real Set.univ / μ.real A))) := by
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc,
      ← ENNReal.mul_inv (Or.inl hs_pos.ne') (Or.inl ENNReal.ofReal_ne_top),
      mul_comm _ (μ A), ← ENNReal.div_eq_inv_mul]
    exact logCheegerConstant_le_div μ hAm hA0 hA2 (measure_ne_top μ Set.univ)
  have hmul : μ.logCheegerConstant *
      ENNReal.ofReal (Real.sqrt (Real.log (μ.real Set.univ / μ.real A))) ≤
        lowerMinkowskiContent μ A / μ A :=
    (ENNReal.le_div_iff_mul_le (Or.inl hs_pos.ne') (Or.inl ENNReal.ofReal_ne_top)).mp hdiv
  calc
    ENNReal.ofReal (Real.sqrt (Real.log 2)) * μ.logCheegerConstant
        ≤ ENNReal.ofReal (Real.sqrt (Real.log (μ.real Set.univ / μ.real A))) *
            μ.logCheegerConstant :=
      mul_le_mul_left hs_le μ.logCheegerConstant
    _ = μ.logCheegerConstant *
          ENNReal.ofReal (Real.sqrt (Real.log (μ.real Set.univ / μ.real A))) :=
      mul_comm _ _
    _ ≤ lowerMinkowskiContent μ A / μ A := hmul

/-! ### 3. Scaling Invariance -/

/-- Scaling a measure by a positive finite constant `c` preserves its logarithmic Cheeger constant.
-/
theorem logCheegerConstant_smul_measure (μ : Measure E) {c : ℝ≥0∞} (hc0 : 0 < c) (hc : c ≠ ⊤) :
    (c • μ).logCheegerConstant = μ.logCheegerConstant := by
  have hc_real_ne : c.toReal ≠ 0 := (ENNReal.toReal_pos hc0.ne' hc).ne'
  have hcond_fin : (c • μ) Set.univ ≠ ⊤ ↔ μ Set.univ ≠ ⊤ := by
    rw [smul_apply, smul_eq_mul]
    exact ⟨fun h hμ ↦ h (by rw [hμ, ENNReal.mul_top hc0.ne']),
      fun hμ ↦ ENNReal.mul_ne_top hc hμ⟩
  have hratio : ∀ A : Set E, μ Set.univ ≠ ⊤ →
      (c • μ).real Set.univ / (c • μ).real A = μ.real Set.univ / μ.real A := by
    intro A _
    simp only [Measure.real_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul]
    exact mul_div_mul_left _ _ hc_real_ne
  have hcond_pos : ∀ A : Set E, 0 < (c • μ) A ↔ 0 < μ A := fun A ↦ by
    rw [smul_apply, smul_eq_mul, ENNReal.mul_pos_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hc0, h⟩⟩
  have hcond_le : ∀ A : Set E, 2 * (c • μ) A ≤ (c • μ) Set.univ ↔ 2 * μ A ≤ μ Set.univ :=
    fun A ↦ by
      rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm,
        ENNReal.mul_le_mul_iff_right hc0.ne' hc]
  have hquot : ∀ A : Set E, μ Set.univ ≠ ⊤ →
      lowerMinkowskiContent (c • μ) A /
          ((c • μ) A * ENNReal.ofReal (Real.sqrt (Real.log ((c • μ).real Set.univ /
            (c • μ).real A)))) =
        lowerMinkowskiContent μ A /
          (μ A * ENNReal.ofReal (Real.sqrt (Real.log (μ.real Set.univ / μ.real A)))) := by
    intro A hμ
    rw [lowerMinkowskiContent_smul_measure μ hc A, smul_apply, smul_eq_mul, hratio A hμ,
      mul_assoc, ENNReal.mul_div_mul_left _ _ hc0.ne' hc]
  refine le_antisymm ?_ ?_
  · rw [le_logCheegerConstant_iff]
    intro A hAm hA0 hA2 hμ
    rw [← hquot A hμ]
    exact logCheegerConstant_le_div (c • μ) hAm ((hcond_pos A).mpr hA0) ((hcond_le A).mpr hA2)
      (hcond_fin.mpr hμ)
  · rw [le_logCheegerConstant_iff]
    intro A hAm hA0 hA2 hμ
    have hμ' := hcond_fin.mp hμ
    rw [hquot A hμ']
    exact logCheegerConstant_le_div μ hAm ((hcond_pos A).mp hA0) ((hcond_le A).mp hA2) hμ'

end LogCheeger

end Measure

/-! ### 4. Isometry and Translation Invariance -/

namespace Isometry

variable {E F : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [PseudoEMetricSpace F] [MeasurableSpace F] [BorelSpace F]

private lemma logCheegerConstant_le_map (e : E ≃ᵢ F) (μ : Measure E) :
    μ.logCheegerConstant ≤ (μ.map e).logCheegerConstant := by
  let em : E ≃ᵐ F := e.toHomeomorph.toMeasurableEquiv
  have huniv : (μ.map e) Set.univ = μ Set.univ := by
    change (μ.map em) Set.univ = _; rw [MeasurableEquiv.map_apply, Set.preimage_univ]
  rw [Measure.le_logCheegerConstant_iff]
  intro B hBm hB0 hB2 hBfin
  have hmapB : (μ.map e) B = μ (e ⁻¹' B) := MeasurableEquiv.map_apply em B
  have hreal_univ : (μ.map e).real Set.univ = μ.real Set.univ := by
    simp only [Measure.real_def, huniv]
  have hrealB : (μ.map e).real B = μ.real (e ⁻¹' B) := by
    simp only [Measure.real_def, hmapB]
  calc
    μ.logCheegerConstant
        ≤ lowerMinkowskiContent μ (e ⁻¹' B) /
            (μ (e ⁻¹' B) *
              ENNReal.ofReal (Real.sqrt (Real.log (μ.real Set.univ / μ.real (e ⁻¹' B))))) :=
      Measure.logCheegerConstant_le_div μ (hBm.preimage e.continuous.measurable)
        (hmapB ▸ hB0) (hmapB ▸ huniv ▸ hB2) (huniv ▸ hBfin)
    _ = lowerMinkowskiContent (μ.map e) B /
          ((μ.map e) B *
            ENNReal.ofReal (Real.sqrt (Real.log ((μ.map e).real Set.univ / (μ.map e).real B)))) :=
      by rw [lowerMinkowskiContent_preimage e μ B, hmapB, hreal_univ, hrealB]

/-- The logarithmic Cheeger constant is invariant under pushing forward along a surjective
isometry `e : E ≃ᵢ F`. -/
theorem logCheegerConstant_map (e : E ≃ᵢ F) (μ : Measure E) :
    (μ.map e).logCheegerConstant = μ.logCheegerConstant := by
  refine le_antisymm ?_ (logCheegerConstant_le_map e μ)
  have hle := logCheegerConstant_le_map e.symm (μ.map e)
  rwa [show (μ.map e).map e.symm = μ from by
    simpa using e.toHomeomorph.toMeasurableEquiv.map_symm_map (μ := μ)] at hle

end Isometry

namespace Measure

section Translation

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Translating a measure on a normed additive commutative group preserves its logarithmic Cheeger
constant. -/
theorem logCheegerConstant_map_add_const (μ : Measure E) (a : E) :
    (μ.map (· + a)).logCheegerConstant = μ.logCheegerConstant :=
  Isometry.logCheegerConstant_map (IsometryEquiv.addRight a) μ

end Translation

/-! ### 5. Boundary Witnesses: Zero and Dirac Measures -/

section BoundaryWitnesses

variable {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E]

/-- The zero measure has infinite logarithmic Cheeger constant (vacuous infimum). -/
@[simp] theorem logCheegerConstant_zero : (0 : Measure E).logCheegerConstant = ⊤ := by
  refine top_unique ?_
  rw [le_logCheegerConstant_iff]
  intro A _ hA0 _ _
  simp at hA0

/-- Any Dirac mass has infinite logarithmic Cheeger constant, since every measurable set has
measure `0` or `1` and therefore cannot satisfy `0 < δ_{x₀}(A)` and `2 * δ_{x₀}(A) ≤ 1`. -/
@[simp] theorem logCheegerConstant_dirac (x₀ : E) :
    (Measure.dirac x₀).logCheegerConstant = ⊤ := by
  refine top_unique ?_
  rw [le_logCheegerConstant_iff]
  intro A hAm hA0 hA2 _
  rw [Measure.dirac_apply' x₀ hAm] at hA0 hA2
  rw [measure_univ] at hA2
  by_cases hx : x₀ ∈ A
  · simp [Set.indicator_of_mem hx] at hA2
  · simp [Set.indicator_of_notMem hx] at hA0

end BoundaryWitnesses

end Measure

end MeasureTheory

/-! ### 6. Standard Gaussian Witnesses -/

namespace ProbabilityTheory

section GaussianWitnesses

private lemma gaussianPDFReal_zero_div_half_sqrt_log_two :
    gaussianPDFReal 0 1 0 / ((1 / 2 : ℝ) * Real.sqrt (Real.log 2)) =
      Real.sqrt (2 / (Real.pi * Real.log 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpdf : gaussianPDFReal 0 1 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
    simp
  rw [hpdf]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_log_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2
  have hlhs_nonneg : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ / ((1 / 2 : ℝ) * Real.sqrt (Real.log 2)) :=
    by positivity
  rw [← Real.sqrt_sq hlhs_nonneg]
  congr 1
  rw [div_pow, inv_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hlog2.le]
  field_simp

/-- For any nontrivial finite-dimensional real inner product space `E`, testing the logarithmic
Cheeger constant of `stdGaussian E` on a half-space through the origin yields the explicit upper
bound `ENNReal.ofReal (Real.sqrt (2 / (Real.pi * Real.log 2)))`. -/
theorem logCheegerConstant_stdGaussian_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] :
    (stdGaussian E).logCheegerConstant ≤
      ENNReal.ofReal (Real.sqrt (2 / (Real.pi * Real.log 2))) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let ν : E := ‖v‖⁻¹ • v
  have hν : ‖ν‖ = 1 := by
    simp [ν, norm_smul, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let H : Set E := {x : E | ⟪x, ν⟫_ℝ < 0}
  have hHm : MeasurableSet H := measurableSet_lt (by fun_prop) measurable_const
  have hH_real : (stdGaussian E).real H = 1 / 2 := by
    rw [stdGaussian_real_setOf_inner_lt hν 0,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  have hH_meas : stdGaussian E H = 1 / 2 := by
    rw [stdGaussian_setOf_inner_lt hν 0,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero,
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ from one_div 2, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat, ← one_div]
  have hH0 : 0 < stdGaussian E H := by rw [hH_meas]; exact ENNReal.div_pos one_ne_zero (by norm_num)
  have hH2 : stdGaussian E H ≤ 1 / 2 := hH_meas.le
  calc
    (stdGaussian E).logCheegerConstant
        ≤ lowerMinkowskiContent (stdGaussian E) H /
            (stdGaussian E H *
              ENNReal.ofReal (Real.sqrt (Real.log ((stdGaussian E).real H)⁻¹))) :=
      Measure.logCheegerConstant_le_div_prob (stdGaussian E) hHm hH0 hH2
    _ = ENNReal.ofReal (gaussianPDFReal 0 1 0) /
          (ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (Real.sqrt (Real.log 2))) := by
      rw [lowerMinkowskiContent_stdGaussian_setOf_inner_lt hν 0, hH_meas, hH_real]
      have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ from one_div 2, ENNReal.ofReal_inv_of_pos two_pos,
          ENNReal.ofReal_ofNat, ← one_div]
      rw [hhalf, one_div, inv_inv]
    _ = ENNReal.ofReal (Real.sqrt (2 / (Real.pi * Real.log 2))) := by
      have hden_pos : 0 < (1 / 2 : ℝ) * Real.sqrt (Real.log 2) :=
        mul_pos (by norm_num) (Real.sqrt_pos.mpr (Real.log_pos one_lt_two))
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_div_of_pos hden_pos,
        gaussianPDFReal_zero_div_half_sqrt_log_two]

/-- **Concrete upper-bound witness**: on `EuclideanSpace ℝ (Fin 1)`, the standard Gaussian
logarithmic Cheeger constant is at most `ENNReal.ofReal (√(2 / (Real.pi * Real.log 2)))`. -/
theorem logCheegerConstant_stdGaussian_finOne_le :
    (stdGaussian (EuclideanSpace ℝ (Fin 1))).logCheegerConstant ≤
      ENNReal.ofReal (Real.sqrt (2 / (Real.pi * Real.log 2))) :=
  logCheegerConstant_stdGaussian_le (EuclideanSpace ℝ (Fin 1))

/-- On `EuclideanSpace ℝ (Fin 1)`, the standard Gaussian logarithmic Cheeger constant is finite. -/
theorem logCheegerConstant_stdGaussian_finOne_lt_top :
    (stdGaussian (EuclideanSpace ℝ (Fin 1))).logCheegerConstant < ⊤ :=
  lt_of_le_of_lt logCheegerConstant_stdGaussian_finOne_le ENNReal.ofReal_lt_top

end GaussianWitnesses

end ProbabilityTheory
