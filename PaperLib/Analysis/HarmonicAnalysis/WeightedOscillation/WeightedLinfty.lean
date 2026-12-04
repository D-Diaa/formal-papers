/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.WeightedOscillation.Defs

/-!
# Weighted $L^\infty$ Spaces and Embedding into Weighted $\mathrm{BMO}$

Defines the weighted $L^\infty(w)$ seminorm (`weightedLinftySeminorm`) and function space
(`MemWeightedLinfty`), proves their seminorm and linear-closure API (including subadditivity and
closure under addition), and establishes the embedding $L^\infty(w) \subseteq \mathrm{BMO}(w)$ with
factor `2`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

section WeightedLinfty

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
  {w w₁ w₂ : X → ℝ≥0∞} {f g : X → F} {a : ℝ≥0∞}

/-- The **weighted $L^\infty(w)$ seminorm** `essSup (fun x ↦ ‖f x‖ₑ / w x) μ`. -/
noncomputable def weightedLinftySeminorm (w : X → ℝ≥0∞) (f : X → F) (μ : Measure X) : ℝ≥0∞ :=
  essSup (fun x ↦ ‖f x‖ₑ / w x) μ

/-- Definitional unfolding of `PaperLib.MeasureTheory.weightedLinftySeminorm`. -/
theorem weightedLinftySeminorm_def (w : X → ℝ≥0∞) (f : X → F) (μ : Measure X) :
    weightedLinftySeminorm w f μ = essSup (fun x ↦ ‖f x‖ₑ / w x) μ := by rfl

theorem weightedLinftySeminorm_le_iff :
    weightedLinftySeminorm w f μ ≤ a ↔ ∀ᵐ x ∂μ, ‖f x‖ₑ / w x ≤ a :=
  ⟨fun h ↦ (ENNReal.ae_le_essSup _).mono fun _ hx ↦ hx.trans h, fun h ↦ essSup_le_of_ae_le _ h⟩

theorem weightedLinftySeminorm_le (h : ∀ᵐ x ∂μ, ‖f x‖ₑ / w x ≤ a) :
    weightedLinftySeminorm w f μ ≤ a :=
  weightedLinftySeminorm_le_iff.2 h

theorem weightedLinftySeminorm_congr_ae (h : f =ᵐ[μ] g) :
    weightedLinftySeminorm w f μ = weightedLinftySeminorm w g μ :=
  essSup_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

theorem weightedLinftySeminorm_congr_weight_ae (hw : w₁ =ᵐ[μ] w₂) :
    weightedLinftySeminorm w₁ f μ = weightedLinftySeminorm w₂ f μ :=
  essSup_congr_ae (hw.mono fun x hx ↦ by dsimp only; rw [hx])

@[simp] theorem weightedLinftySeminorm_zero (w : X → ℝ≥0∞) (μ : Measure X) :
    weightedLinftySeminorm w (0 : X → F) μ = 0 :=
  nonpos_iff_eq_zero.mp (weightedLinftySeminorm_le (.of_forall fun _ ↦ by simp))

@[simp] theorem weightedLinftySeminorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] (w : X → ℝ≥0∞) (k : 𝕜) (f : X → F) (μ : Measure X) :
    weightedLinftySeminorm w (k • f) μ = ‖k‖ₑ * weightedLinftySeminorm w f μ := by
  simp_rw [weightedLinftySeminorm_def, Pi.smul_apply, eNorm_smul, mul_div_assoc]
  exact ENNReal.essSup_const_mul

@[simp] theorem weightedLinftySeminorm_neg (w : X → ℝ≥0∞) (f : X → F) (μ : Measure X) :
    weightedLinftySeminorm w (-f) μ = weightedLinftySeminorm w f μ := by
  simp [weightedLinftySeminorm_def]

/-- Subadditivity (triangle inequality) for `weightedLinftySeminorm`. -/
theorem weightedLinftySeminorm_add_le (w : X → ℝ≥0∞) (f g : X → F) (μ : Measure X) :
    weightedLinftySeminorm w (f + g) μ ≤
      weightedLinftySeminorm w f μ + weightedLinftySeminorm w g μ := by
  refine weightedLinftySeminorm_le ?_
  filter_upwards [ENNReal.ae_le_essSup (fun x ↦ ‖f x‖ₑ / w x) (μ := μ),
    ENNReal.ae_le_essSup (fun x ↦ ‖g x‖ₑ / w x) (μ := μ)] with x hfx hgx
  calc ‖(f + g) x‖ₑ / w x
    _ ≤ (‖f x‖ₑ + ‖g x‖ₑ) / w x := ENNReal.div_le_div_right (eNorm_add_le (f x) (g x)) _
    _ = ‖f x‖ₑ / w x + ‖g x‖ₑ / w x := ENNReal.add_div
    _ ≤ weightedLinftySeminorm w f μ + weightedLinftySeminorm w g μ := add_le_add hfx hgx

/-- Triangle inequality for subtraction in `weightedLinftySeminorm`. -/
theorem weightedLinftySeminorm_sub_le (w : X → ℝ≥0∞) (f g : X → F) (μ : Measure X) :
    weightedLinftySeminorm w (f - g) μ ≤
      weightedLinftySeminorm w f μ + weightedLinftySeminorm w g μ := by
  rw [sub_eq_add_neg]
  exact (weightedLinftySeminorm_add_le w f (-g) μ).trans_eq (by simp)

theorem weightedLinftySeminorm_const_one (f : X → F) (μ : Measure X) :
    weightedLinftySeminorm (fun _ ↦ (1 : ℝ≥0∞)) f μ = eLpNormEssSup f μ := by
  simp [weightedLinftySeminorm_def, eLpNormEssSup_eq_essSup_eNorm]

/-- A function `f : X → F` belongs to **weighted $L^\infty(w)$** (`MemWeightedLinfty`). -/
def MemWeightedLinfty (w : X → ℝ≥0∞) (f : X → F) (μ : Measure X) : Prop :=
  AEStronglyMeasurable f μ ∧ weightedLinftySeminorm w f μ < ∞

/-- Definitional unfolding of `PaperLib.MeasureTheory.MemWeightedLinfty`. -/
theorem memWeightedLinfty_def (w : X → ℝ≥0∞) (f : X → F) (μ : Measure X) :
    MemWeightedLinfty w f μ =
      (AEStronglyMeasurable f μ ∧ weightedLinftySeminorm w f μ < ∞) := by rfl

theorem memWeightedLinfty_iff :
    MemWeightedLinfty w f μ ↔ AEStronglyMeasurable f μ ∧ weightedLinftySeminorm w f μ < ∞ :=
  Iff.rfl

theorem MemWeightedLinfty.aestronglyMeasurable (hf : MemWeightedLinfty w f μ) :
    AEStronglyMeasurable f μ := hf.1

theorem MemWeightedLinfty.seminorm_lt_top (hf : MemWeightedLinfty w f μ) :
    weightedLinftySeminorm w f μ < ∞ := hf.2

theorem MemWeightedLinfty.congr_ae (hf : MemWeightedLinfty w f μ) (h : f =ᵐ[μ] g) :
    MemWeightedLinfty w g μ := ⟨hf.1.congr h, weightedLinftySeminorm_congr_ae h ▸ hf.2⟩

theorem MemWeightedLinfty.congr_weight_ae (hf : MemWeightedLinfty w₁ f μ) (hw : w₁ =ᵐ[μ] w₂) :
    MemWeightedLinfty w₂ f μ := ⟨hf.1, weightedLinftySeminorm_congr_weight_ae (f := f) hw ▸ hf.2⟩

theorem memWeightedLinfty_zero (w : X → ℝ≥0∞) : MemWeightedLinfty w (0 : X → F) μ :=
  ⟨aestronglyMeasurable_zero, by rw [weightedLinftySeminorm_zero]; exact ENNReal.zero_lt_top⟩

theorem MemWeightedLinfty.add (hf : MemWeightedLinfty w f μ) (hg : MemWeightedLinfty w g μ) :
    MemWeightedLinfty w (f + g) μ :=
  ⟨hf.1.add hg.1,
    (weightedLinftySeminorm_add_le w f g μ).trans_lt (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)⟩

theorem MemWeightedLinfty.const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] (hf : MemWeightedLinfty w f μ) (k : 𝕜) : MemWeightedLinfty w (k • f) μ :=
  ⟨hf.1.const_smul k, by
    rw [weightedLinftySeminorm_const_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hf.2⟩

theorem MemWeightedLinfty.neg (hf : MemWeightedLinfty w f μ) : MemWeightedLinfty w (-f) μ :=
  ⟨hf.1.neg, by simp [hf.2]⟩

theorem MemWeightedLinfty.sub (hf : MemWeightedLinfty w f μ) (hg : MemWeightedLinfty w g μ) :
    MemWeightedLinfty w (f - g) μ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end WeightedLinfty

section WeightedLinftyBMO

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X}

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] [NormedSpace ℝ F] in
private lemma ae_enorm_le_mul_weight_of_setLIntegral_lt_top {S : Set X} (hS : MeasurableSet S)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ) {f : X → F} {M : ℝ≥0∞} (hM : M < ∞)
    (hle : ∀ᵐ x ∂μ, ‖f x‖ₑ / w x ≤ M) (hfin : (μ.withDensity w) S < ∞) :
    ∀ᵐ x ∂μ.restrict S, ‖f x‖ₑ ≤ M * w x := by
  have hw_fin := ae_lt_top' hw.restrict (ne_of_lt (by rwa [← withDensity_apply w hS]))
  filter_upwards [ae_restrict_of_ae hle, hw_fin] with x hdiv hxtop
  rcases eq_or_ne (w x) 0 with hx0 | hx0
  · simp [hx0, show ‖f x‖ₑ = 0 from by_contra fun hne ↦ by
      rw [hx0, ENNReal.div_zero hne] at hdiv; exact hM.not_ge hdiv]
  · exact (ENNReal.div_le_iff hx0 hxtop.ne).mp hdiv

/-- **Weighted $L^\infty(w)$ controls weighted $\mathrm{BMO}(w)$**. -/
theorem weightedBMOSeminorm_le_two_mul_weightedLinftySeminorm {w : X → ℝ≥0∞}
    (hw : AEMeasurable w μ) (f : X → F) :
    weightedBMOSeminorm w f μ ≤ 2 * weightedLinftySeminorm w f μ := by
  let M := weightedLinftySeminorm w f μ; rcases eq_or_ne M ∞ with hM | hM; · simp [M, hM]
  have hle : ∀ᵐ x ∂μ, ‖f x‖ₑ / w x ≤ M := ENNReal.ae_le_essSup _
  refine weightedBMOSeminorm_le fun c r ↦ ?_; set B := ball c r
  rcases eq_or_ne ((μ.withDensity w) B) ∞ with hν_top | hν_top; · simp [hν_top]
  rcases eq_or_ne ((μ.withDensity w) B) 0 with hν0 | hν0
  · have hw0 : w =ᵐ[μ.restrict B] 0 := by
      rwa [withDensity_apply _ measurableSet_ball, lintegral_eq_zero_iff' hw.restrict] at hν0
    have hf0 : f =ᵐ[μ.restrict B] 0 := by
      filter_upwards [ae_restrict_of_ae hle, hw0] with x hx hwx; change w x = 0 at hwx
      exact eNorm_eq_zero.mp (by_contra fun hne ↦ by
        rw [hwx, ENNReal.div_zero hne] at hx; exact hM.lt_top.not_ge hx)
    have havg : ⨍ z in B, f z ∂μ = 0 := by rw [average_congr hf0]; simp
    have hsub0 : (fun x ↦ ‖f x - ⨍ z in B, f z ∂μ‖ₑ) =ᵐ[μ.restrict B] 0 :=
      hf0.mono fun x (hx : f x = 0) ↦ by simp [havg, hx]
    have hint0 : ∫⁻ x in B, ‖f x - ⨍ z in B, f z ∂μ‖ₑ ∂μ = 0 := by
      rw [lintegral_congr_ae hsub0]; simp
    rw [hint0]; simp
  · have hf_int : ∫⁻ x in B, ‖f x‖ₑ ∂μ ≤ M * (μ.withDensity w) B :=
      (lintegral_mono_ae (ae_enorm_le_mul_weight_of_setLIntegral_lt_top measurableSet_ball hw
        hM.lt_top hle hν_top.lt_top)).trans_eq <| by
        rw [lintegral_const_mul'' _ hw.restrict, withDensity_apply _ measurableSet_ball]
    have havg_int : ∫⁻ _ in B, ‖⨍ z in B, f z ∂μ‖ₑ ∂μ ≤ M * (μ.withDensity w) B := by
      rcases eq_or_ne (μ B) 0 with hB0 | hB0
      · simp [Measure.restrict_eq_zero.2 hB0]
      rcases eq_or_ne (μ B) ∞ with hB_top | hB_top
      · simp [setAverage_eq, measureReal_def, hB_top]
      · have hpos : 0 < μ.real B := ENNReal.toReal_pos hB0 hB_top
        rw [setLIntegral_const, mul_comm, setAverage_eq, eNorm_smul, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (inv_nonneg.mpr hpos.le), ENNReal.ofReal_inv_of_pos hpos, measureReal_def,
          ENNReal.ofReal_toReal hB_top, ← mul_assoc, ENNReal.mul_inv_cancel hB0 hB_top, one_mul]
        exact (eNorm_integral_le_lintegral_eNorm _).trans hf_int
    exact ENNReal.div_le_of_le_mul (((lintegral_mono fun _ ↦ eNorm_sub_le).trans_eq
      (lintegral_add_right _ measurable_const)).trans
      ((add_le_add hf_int havg_int).trans_eq (by ring)))

/-- Every function in `L^∞(w)` belongs to `BMO(w)` when `μ.withDensity w` is locally finite. -/
theorem MemWeightedLinfty.memWeightedBMO {w : X → ℝ≥0∞}
    [IsLocallyFiniteMeasure (μ.withDensity w)] (hw : AEMeasurable w μ) {f : X → F}
    (hf : MemWeightedLinfty w f μ) : MemWeightedBMO w f μ := by
  have hM := hf.2
  refine memWeightedBMO_iff.2 ⟨fun x ↦ ?_,
    (weightedBMOSeminorm_le_two_mul_weightedLinftySeminorm hw f).trans_lt
      (ENNReal.mul_lt_top (by simp) hM)⟩
  obtain ⟨U, hU, hU_fin⟩ := (μ.withDensity w).finiteAt_nhds x
  obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.mp hU
  have hV_fin : (μ.withDensity w) V < ∞ := (measure_mono hVU).trans_lt hU_fin
  refine ⟨V, hVo.mem_nhds hxV, hf.1.restrict, ?_⟩
  calc ∫⁻ y in V, ‖f y‖ₑ ∂μ
    _ ≤ ∫⁻ y in V, weightedLinftySeminorm w f μ * w y ∂μ :=
        lintegral_mono_ae (ae_enorm_le_mul_weight_of_setLIntegral_lt_top hVo.measurableSet hw hM
          (ENNReal.ae_le_essSup _) hV_fin)
    _ = weightedLinftySeminorm w f μ * (μ.withDensity w) V := by
        rw [lintegral_const_mul'' _ hw.restrict, withDensity_apply _ hVo.measurableSet]
    _ < ∞ := ENNReal.mul_lt_top hM hV_fin

end WeightedLinftyBMO

end PaperLib.MeasureTheory

end
