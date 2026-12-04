module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.MeasureTheory.Integral.Average

/-!
# Fujii–Wilson, Hruščev, and Logarithmic $A_\infty$ Constants and Basic API

This module defines the Fujii–Wilson, Hruščev, and logarithmic $A_\infty$ constants and the
`IsFujiiWilsonWeight` class on pseudometric measure spaces, establishes their basic API (congruence,
positive scalar invariance, unit lower bounds, ball positivity and finiteness), proves the
comparison `[w]_{A_∞^H} ≤ [w]_{A_p}` and Grafakos's exponential-average inequality, and exhibits
nontrivial positive and negative witnesses on `ℝ` with Lebesgue measure.

## Main declarations

* `MeasureTheory.fujiiWilsonTerm`, `MeasureTheory.fujiiWilsonConst`,
  `MeasureTheory.IsFujiiWilsonWeight`, `MeasureTheory.hruscevConst`,
  `MeasureTheory.logAinftyConst`: core constants and weight predicate, with definitional,
  congruence, scalar-invariance, unit-lower-bound, and ball-measure APIs.
* `MeasureTheory.hruscevConst_le_muckenhouptConst`,
  `MeasureTheory.ofReal_exp_setAverage_le_hruscevConst_mul`: comparison with $A_p$ and Grafakos's
  weighted exponential-average inequality.
* `MeasureTheory.exists_isFujiiWilsonWeight_real`,
  `MeasureTheory.exists_not_isFujiiWilsonWeight_real`: nontrivial positive and negative witnesses
  on `ℝ` with Lebesgue measure.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Definitions, Congruence, Ball Measure, Scalar Invariance, and Unit Lower Bounds -/

section Definitions

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The localized Fujii–Wilson quotient on a single open ball `ball x r`. -/
noncomputable def fujiiWilsonTerm (μ : Measure X) (x : X) (r : ℝ) (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  if (μ.withDensity w) (ball x r) = ∞ then ∞
  else (∫⁻ y in ball x r,
    TauCeti.uncenteredMaximalFunction μ ((ball x r).indicator w) y ∂μ) /
    (μ.withDensity w) (ball x r)

/-- Definitional unfolding of `MeasureTheory.fujiiWilsonTerm`. -/
theorem fujiiWilsonTerm_def (μ : Measure X) (x : X) (r : ℝ) (w : X → ℝ≥0∞) :
    fujiiWilsonTerm μ x r w =
      if (μ.withDensity w) (ball x r) = ∞ then ∞
      else (∫⁻ y in ball x r,
        TauCeti.uncenteredMaximalFunction μ ((ball x r).indicator w) y ∂μ) /
        (μ.withDensity w) (ball x r) := rfl

/-- The Fujii–Wilson $A_\infty(\mu)$ constant `[w]_{A_∞(μ)}` of a weight `w : X → ℝ≥0∞`, defined
as the supremum over open balls `B = ball x r` (`r > 0`) of `(∫_B M^u(w 1_B) dμ) / w(B)` (with
the value `∞` whenever `w(B) = ∞`). -/
noncomputable def fujiiWilsonConst (μ : Measure X) (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (x : X) (r : ℝ) (_ : 0 < r), fujiiWilsonTerm μ x r w

/-- Definitional unfolding of `MeasureTheory.fujiiWilsonConst`. -/
theorem fujiiWilsonConst_def (μ : Measure X) (w : X → ℝ≥0∞) :
    fujiiWilsonConst μ w =
      ⨆ (x : X) (r : ℝ) (_ : 0 < r),
        if (μ.withDensity w) (ball x r) = ∞ then ∞
        else (∫⁻ y in ball x r,
          TauCeti.uncenteredMaximalFunction μ ((ball x r).indicator w) y ∂μ) /
          (μ.withDensity w) (ball x r) := rfl

/-- Every ball term `fujiiWilsonTerm μ x r w` (`0 < r`) is at most `fujiiWilsonConst μ w`. -/
theorem fujiiWilsonTerm_le_fujiiWilsonConst (μ : Measure X) (x : X) {r : ℝ} (hr : 0 < r)
    (w : X → ℝ≥0∞) : fujiiWilsonTerm μ x r w ≤ fujiiWilsonConst μ w :=
  le_iSup_of_le x (le_iSup_of_le r (le_iSup_of_le hr le_rfl))

/-- Universal ball-term bound characterization of `MeasureTheory.fujiiWilsonConst`. -/
theorem fujiiWilsonConst_le_iff {μ : Measure X} {w : X → ℝ≥0∞} {K : ℝ≥0∞} :
    fujiiWilsonConst μ w ≤ K ↔ ∀ (x : X) {r : ℝ}, 0 < r → fujiiWilsonTerm μ x r w ≤ K :=
  ⟨fun h x _ hr ↦ (fujiiWilsonTerm_le_fujiiWilsonConst μ x hr w).trans h,
    fun h ↦ iSup₂_le fun x _ ↦ iSup_le fun hr ↦ h x hr⟩

/-- A weight `w : X → ℝ≥0∞` is a Fujii–Wilson $A_\infty(\mu)$ weight if `w` is `μ`-almost
everywhere measurable, `0 < w x < ∞` `μ`-almost everywhere, and `fujiiWilsonConst μ w < ∞`. -/
def IsFujiiWilsonWeight (μ : Measure X) (w : X → ℝ≥0∞) : Prop :=
  AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ fujiiWilsonConst μ w < ∞

/-- Definitional unfolding of `MeasureTheory.IsFujiiWilsonWeight`. -/
theorem isFujiiWilsonWeight_def (μ : Measure X) (w : X → ℝ≥0∞) :
    IsFujiiWilsonWeight μ w =
      (AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ fujiiWilsonConst μ w < ∞) := rfl

@[simp, grind =]
theorem isFujiiWilsonWeight_iff {μ : Measure X} {w : X → ℝ≥0∞} :
    IsFujiiWilsonWeight μ w ↔
      AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ fujiiWilsonConst μ w < ∞ := Iff.rfl

/-- The Hruščev $A_\infty(\mu)$ constant `[w]_{A_∞^H(μ)}` of a weight `w : X → ℝ≥0∞`, defined as
the supremum over open balls `B = ball x r` (`r > 0`) of positive finite `μ`-measure of
`(⨍_B w dμ) * exp(⨍_B (-log w) dμ)` (taking value `∞` if `log w` is not integrable on `B`). -/
noncomputable def hruscevConst (μ : Measure X) (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (x : X) (r : ℝ) (_ : 0 < r),
    if μ (ball x r) = 0 ∨ μ (ball x r) = ∞ then 0
    else @ite _ (IntegrableOn (fun y ↦ Real.log (w y).toReal) (ball x r) μ)
      (Classical.propDecidable _)
      ((⨍⁻ y in ball x r, w y ∂μ) *
        ENNReal.ofReal (Real.exp (⨍ y in ball x r, -Real.log (w y).toReal ∂μ)))
      ∞

/-- Definitional unfolding of `MeasureTheory.hruscevConst`. -/
theorem hruscevConst_def (μ : Measure X) (w : X → ℝ≥0∞) :
    hruscevConst μ w =
      ⨆ (x : X) (r : ℝ) (_ : 0 < r),
        if μ (ball x r) = 0 ∨ μ (ball x r) = ∞ then 0
        else @ite _ (IntegrableOn (fun y ↦ Real.log (w y).toReal) (ball x r) μ)
          (Classical.propDecidable _)
          ((⨍⁻ y in ball x r, w y ∂μ) *
            ENNReal.ofReal (Real.exp (⨍ y in ball x r, -Real.log (w y).toReal ∂μ)))
          ∞ := rfl

/-- The logarithmic $A_\infty(\mu)$ constant of a weight `w : X → ℝ≥0∞`, defined as the supremum
over open balls `B = ball x r` (`r > 0`, `μ B ≠ 0`) of
`(∫_B (1 + log⁺(w / w_B)) w dμ) / w(B)`. -/
noncomputable def logAinftyConst (μ : Measure X) (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (x : X) (r : ℝ) (_ : 0 < r),
    if μ (ball x r) = 0 then 0
    else if (μ.withDensity w) (ball x r) = ∞ ∨ (⨍⁻ z in ball x r, w z ∂μ) = 0 ∨
        (⨍⁻ z in ball x r, w z ∂μ) = ∞ then ∞
    else (∫⁻ y in ball x r,
        ENNReal.ofReal
          (1 + max 0 (Real.log ((w y).toReal / (⨍⁻ z in ball x r, w z ∂μ).toReal))) *
          w y ∂μ) /
      (μ.withDensity w) (ball x r)

/-- Definitional unfolding of `MeasureTheory.logAinftyConst`. -/
theorem logAinftyConst_def (μ : Measure X) (w : X → ℝ≥0∞) :
    logAinftyConst μ w =
      ⨆ (x : X) (r : ℝ) (_ : 0 < r),
        if μ (ball x r) = 0 then 0
        else if (μ.withDensity w) (ball x r) = ∞ ∨ (⨍⁻ z in ball x r, w z ∂μ) = 0 ∨
            (⨍⁻ z in ball x r, w z ∂μ) = ∞ then ∞
        else (∫⁻ y in ball x r,
            ENNReal.ofReal
              (1 + max 0 (Real.log ((w y).toReal / (⨍⁻ z in ball x r, w z ∂μ).toReal))) *
              w y ∂μ) /
          (μ.withDensity w) (ball x r) := rfl

/-- Almost-everywhere congruence of `fujiiWilsonTerm`. -/
theorem fujiiWilsonTerm_congr_ae {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞} (h : w₁ =ᵐ[μ] w₂)
    (x : X) (r : ℝ) : fujiiWilsonTerm μ x r w₁ = fujiiWilsonTerm μ x r w₂ := by
  have hdens : μ.withDensity w₁ = μ.withDensity w₂ := withDensity_congr_ae h
  rw [fujiiWilsonTerm_def, fujiiWilsonTerm_def, hdens]
  split_ifs with htop
  · rfl
  · congr 1
    refine lintegral_congr fun y ↦ ?_
    have hloc : (ball x r).indicator w₁ =ᵐ[μ] (ball x r).indicator w₂ :=
      h.mono fun z hz ↦ by by_cases hzb : z ∈ ball x r <;> simp [hzb, hz]
    rw [TauCeti.uncenteredMaximalFunction_def, TauCeti.uncenteredMaximalFunction_def]
    refine iSup_congr fun c ↦ iSup_congr fun ρ ↦ iSup_congr fun _ ↦ ?_
    exact laverage_congr ((ae_restrict_of_ae hloc).mono fun z hz ↦ by simp [hz])

/-- Almost-everywhere congruence of `fujiiWilsonConst`. -/
theorem fujiiWilsonConst_congr_ae {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞} (h : w₁ =ᵐ[μ] w₂) :
    fujiiWilsonConst μ w₁ = fujiiWilsonConst μ w₂ :=
  iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ fujiiWilsonTerm_congr_ae h x r

/-- Almost-everywhere congruence of `IsFujiiWilsonWeight`. -/
theorem IsFujiiWilsonWeight.congr_ae {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞}
    (h : IsFujiiWilsonWeight μ w₁) (heq : w₁ =ᵐ[μ] w₂) : IsFujiiWilsonWeight μ w₂ :=
  ⟨h.1.congr heq, by filter_upwards [h.2.1, heq] with x hx hxw; rwa [← hxw],
    fujiiWilsonConst_congr_ae heq ▸ h.2.2⟩

/-- Almost-everywhere congruence of `hruscevConst`. -/
theorem hruscevConst_congr_ae {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞} (h : w₁ =ᵐ[μ] w₂) :
    hruscevConst μ w₁ = hruscevConst μ w₂ := by
  rw [hruscevConst_def, hruscevConst_def]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  by_cases h0 : μ (ball x r) = 0 ∨ μ (ball x r) = ∞
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hr : w₁ =ᵐ[μ.restrict (ball x r)] w₂ := ae_restrict_of_ae h
    have hlog : (fun y ↦ Real.log (w₁ y).toReal) =ᵐ[μ.restrict (ball x r)]
        (fun y ↦ Real.log (w₂ y).toReal) :=
      hr.mono fun y hy ↦ congrArg (fun z ↦ Real.log z.toReal) hy
    have hneg : (fun y ↦ -Real.log (w₁ y).toReal) =ᵐ[μ.restrict (ball x r)]
        (fun y ↦ -Real.log (w₂ y).toReal) := hlog.mono fun y hy ↦ congrArg Neg.neg hy
    have hint : IntegrableOn (fun y ↦ Real.log (w₁ y).toReal) (ball x r) μ ↔
        IntegrableOn (fun y ↦ Real.log (w₂ y).toReal) (ball x r) μ :=
      integrable_congr hlog
    by_cases hI : IntegrableOn (fun y ↦ Real.log (w₁ y).toReal) (ball x r) μ
    · simp only [hI, hint.mp hI, ↓reduceIte]
      rw [laverage_congr hr, average_congr hneg]
    · simp only [hI, mt hint.mpr hI, ↓reduceIte]

/-- Almost-everywhere congruence of `logAinftyConst`. -/
theorem logAinftyConst_congr_ae {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞} (h : w₁ =ᵐ[μ] w₂) :
    logAinftyConst μ w₁ = logAinftyConst μ w₂ := by
  have hdens : μ.withDensity w₁ = μ.withDensity w₂ := withDensity_congr_ae h
  rw [logAinftyConst_def, logAinftyConst_def]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  have hr : w₁ =ᵐ[μ.restrict (ball x r)] w₂ := ae_restrict_of_ae h
  rw [hdens, laverage_congr hr]
  split_ifs
  · rfl
  · rfl
  · exact congrArg (· / _) (lintegral_congr_ae (hr.mono fun y hy ↦ by dsimp; rw [hy]))

/-- On any open ball `ball x r`, the localized uncentered maximal integral of an a.e.-measurable
weight `w` is bounded by `fujiiWilsonTerm μ x r w * (μ.withDensity w) (ball x r)`. -/
theorem setLIntegral_uncenteredMaximalFunction_le_fujiiWilsonTerm_mul [OpensMeasurableSpace X]
    {μ : Measure X} {w : X → ℝ≥0∞} (hw : AEMeasurable w μ) (x : X) (r : ℝ) :
    ∫⁻ y in ball x r,
        TauCeti.uncenteredMaximalFunction μ ((ball x r).indicator w) y ∂μ ≤
      fujiiWilsonTerm μ x r w * (μ.withDensity w) (ball x r) := by
  rw [fujiiWilsonTerm_def]
  by_cases htop : (μ.withDensity w) (ball x r) = ∞
  · simp only [htop, ↓reduceIte, ENNReal.top_mul_top]; exact le_top
  · simp only [htop, ↓reduceIte]
    rcases eq_or_ne ((μ.withDensity w) (ball x r)) 0 with h0 | h0
    · have hwae : ∀ᵐ z ∂μ, (ball x r).indicator w z = 0 := by
        rw [withDensity_apply _ measurableSet_ball, lintegral_eq_zero_iff' hw.restrict,
          Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball] at h0
        filter_upwards [h0] with z hz
        by_cases hzb : z ∈ ball x r <;> simp [hzb, hz]
      have hM0 : ∀ y, TauCeti.uncenteredMaximalFunction μ ((ball x r).indicator w) y = 0 := fun y ↦
        le_antisymm (TauCeti.uncenteredMaximalFunction_le fun c ρ _ ↦ by
          have h0' : (fun z ↦ ‖(ball x r).indicator w z‖ₑ) =ᵐ[μ.restrict (ball c ρ)] 0 :=
            (ae_restrict_of_ae hwae).mono fun z hz ↦ by simp [hz]
          rw [laverage_congr h0']; simp) zero_le
      simp [hM0]
    · exact (ENNReal.div_le_iff h0 htop).mp le_rfl

/-- On any open ball `ball x r` (`0 < r`), the localized uncentered maximal integral of an
a.e.-measurable weight `w` is bounded by `fujiiWilsonConst μ w * (μ.withDensity w) (ball x r)`. -/
theorem setLIntegral_uncenteredMaximalFunction_le_fujiiWilsonConst_mul [OpensMeasurableSpace X]
    {μ : Measure X} {w : X → ℝ≥0∞} (hw : AEMeasurable w μ) (x : X) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in ball x r,
        TauCeti.uncenteredMaximalFunction μ ((ball x r).indicator w) y ∂μ ≤
      fujiiWilsonConst μ w * (μ.withDensity w) (ball x r) :=
  (setLIntegral_uncenteredMaximalFunction_le_fujiiWilsonTerm_mul hw x r).trans
    (mul_le_mul_left (fujiiWilsonTerm_le_fujiiWilsonConst μ x hr w) _)

/-- Every open ball `ball x r` (`0 < r`) has finite `μ.withDensity w` mass when
`fujiiWilsonConst μ w < ∞`. -/
theorem IsFujiiWilsonWeight.withDensity_ball_lt_top {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsFujiiWilsonWeight μ w) {x : X} {r : ℝ} (hr : 0 < r) :
    (μ.withDensity w) (ball x r) < ∞ := by
  by_contra htop; rw [not_lt, top_le_iff] at htop
  have hle := fujiiWilsonTerm_le_fujiiWilsonConst μ x hr w
  rw [fujiiWilsonTerm_def] at hle
  split_ifs at hle with h
  · exact hw.2.2.ne (top_le_iff.mp hle)
  · exact h htop

/-- For a Fujii–Wilson weight `w`, every open ball of positive `μ`-measure has positive
`μ.withDensity w` mass. -/
theorem IsFujiiWilsonWeight.withDensity_ball_pos [OpensMeasurableSpace X] {μ : Measure X}
    {w : X → ℝ≥0∞} (hw : IsFujiiWilsonWeight μ w) {x : X} {r : ℝ} (hB₀ : 0 < μ (ball x r)) :
    0 < (μ.withDensity w) (ball x r) :=
  MeasureTheory.withDensity_ball_pos hw.1 (hw.2.1.mono fun _ h ↦ h.1) hB₀

/-- For a Fujii–Wilson weight `w`, `0 < w y < ∞` holds `μ`-almost everywhere on every open ball. -/
theorem IsFujiiWilsonWeight.ae_ball_pos_lt_top {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsFujiiWilsonWeight μ w) (x : X) (r : ℝ) :
    ∀ᵐ y ∂μ.restrict (ball x r), 0 < w y ∧ w y < ∞ :=
  ae_restrict_of_ae hw.2.1

/-- Positive scalar invariance of `fujiiWilsonTerm` for `0 < c < ∞`. -/
theorem fujiiWilsonTerm_const_mul [OpensMeasurableSpace X] (μ : Measure X) {c : ℝ≥0∞}
    (hc₀ : 0 < c) (hc_top : c < ∞) (x : X) (r : ℝ) (w : X → ℝ≥0∞) :
    fujiiWilsonTerm μ x r (fun y ↦ c * w y) = fujiiWilsonTerm μ x r w := by
  have hdens : (μ.withDensity fun z ↦ c * w z) (ball x r) = c * (μ.withDensity w) (ball x r) := by
    rw [withDensity_apply _ measurableSet_ball, withDensity_apply _ measurableSet_ball,
      lintegral_const_mul' _ _ hc_top.ne]
  have hM : ∀ y,
      TauCeti.uncenteredMaximalFunction μ ((ball x r).indicator fun z ↦ c * w z) y =
        c * TauCeti.uncenteredMaximalFunction μ ((ball x r).indicator w) y := fun y ↦ by
    have hc_coe : (c.toNNReal : ℝ≥0∞) = c := ENNReal.coe_toNNReal hc_top.ne
    have hsmul : (ball x r).indicator (fun z ↦ c * w z) =
        c.toNNReal • (ball x r).indicator w := by
      ext z; by_cases hz : z ∈ ball x r <;> simp [hz, ENNReal.smul_def, hc_coe]
    rw [hsmul, TauCeti.uncenteredMaximalFunction_const_smul]; simp [hc_coe]
  rw [fujiiWilsonTerm_def, fujiiWilsonTerm_def, hdens]
  have htop_iff : c * (μ.withDensity w) (ball x r) = ∞ ↔ (μ.withDensity w) (ball x r) = ∞ :=
    ⟨fun h ↦ by by_contra hfin; exact (ENNReal.mul_lt_top hc_top (lt_top_iff_ne_top.mpr hfin)).ne h,
      fun h ↦ by rw [h, ENNReal.mul_top hc₀.ne']⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (htop_iff.mp h1) h2
  · exact absurd (htop_iff.mpr h2) h1
  · simp_rw [hM]
    rw [lintegral_const_mul' _ _ hc_top.ne, ENNReal.mul_div_mul_left _ _ hc₀.ne' hc_top.ne]

/-- Positive scalar invariance of `fujiiWilsonConst` for `0 < c < ∞`. -/
theorem fujiiWilsonConst_const_mul [OpensMeasurableSpace X] (μ : Measure X) {c : ℝ≥0∞}
    (hc₀ : 0 < c) (hc_top : c < ∞) (w : X → ℝ≥0∞) :
    fujiiWilsonConst μ (fun x ↦ c * w x) = fujiiWilsonConst μ w :=
  iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦
    fujiiWilsonTerm_const_mul μ hc₀ hc_top x r w

/-- Positive scalar invariance of `hruscevConst` for `0 < c < ∞` when `0 < w < ∞` a.e. -/
theorem hruscevConst_const_mul (μ : Measure X) {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞)
    {w : X → ℝ≥0∞} (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) :
    hruscevConst μ (fun x ↦ c * w x) = hruscevConst μ w := by
  have hc_real_pos : 0 < c.toReal := ENNReal.toReal_pos hc₀.ne' hc_top.ne
  rw [hruscevConst_def, hruscevConst_def]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  by_cases h0 : μ (ball x r) = 0 ∨ μ (ball x r) = ∞
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    push Not at h0
    have hfin : IsFiniteMeasure (μ.restrict (ball x r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr h0.2⟩
    have hlog_eq : (fun y ↦ Real.log (c * w y).toReal) =ᵐ[μ.restrict (ball x r)]
        fun y ↦ Real.log c.toReal + Real.log (w y).toReal := by
      filter_upwards [ae_restrict_of_ae hw] with y ⟨hy0, hytop⟩
      rw [ENNReal.toReal_mul,
        Real.log_mul hc_real_pos.ne' (ENNReal.toReal_pos hy0.ne' hytop.ne).ne']
    have hint_iff : IntegrableOn (fun y ↦ Real.log (c * w y).toReal) (ball x r) μ ↔
        IntegrableOn (fun y ↦ Real.log (w y).toReal) (ball x r) μ := by
      rw [IntegrableOn, integrable_congr hlog_eq]
      refine ⟨fun h ↦ ?_, fun h ↦ (integrable_const _).add h⟩
      exact (h.sub (integrable_const (Real.log c.toReal))).congr
        (.of_forall fun y ↦ by dsimp; ring)
    by_cases hI : IntegrableOn (fun y ↦ Real.log (w y).toReal) (ball x r) μ
    · simp only [hint_iff.mpr hI, hI, ↓reduceIte]
      rw [TauCeti.laverage_const_mul hc_top.ne]
      have hneg_eq : (fun y ↦ -Real.log (c * w y).toReal) =ᵐ[μ.restrict (ball x r)]
          fun y ↦ (-Real.log c.toReal) + (-Real.log (w y).toReal) :=
        hlog_eq.mono fun y hy ↦ by dsimp at hy ⊢; rw [hy, neg_add]
      have hne0 : NeZero (μ.restrict (ball x r)) :=
        ⟨fun h ↦ h0.1 (by rw [← Measure.restrict_apply_univ, h]; rfl)⟩
      have havg_add :
          ⨍ y in ball x r, (-Real.log c.toReal + -Real.log (w y).toReal) ∂μ =
            (-Real.log c.toReal) + ⨍ y in ball x r, -Real.log (w y).toReal ∂μ := by
        have h1 := average_add (integrable_const (-Real.log c.toReal)) hI.neg
        rw [average_const] at h1
        exact h1
      rw [average_congr hneg_eq, havg_add, Real.exp_add, Real.exp_neg, Real.exp_log hc_real_pos,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hc_real_pos,
        ENNReal.ofReal_toReal hc_top.ne]
      rw [show (c * ⨍⁻ y in ball x r, w y ∂μ) * (c⁻¹ *
            ENNReal.ofReal (Real.exp (⨍ y in ball x r, -Real.log (w y).toReal ∂μ))) =
          (c * c⁻¹) * ((⨍⁻ y in ball x r, w y ∂μ) *
            ENNReal.ofReal (Real.exp (⨍ y in ball x r, -Real.log (w y).toReal ∂μ))) by ring,
        ENNReal.mul_inv_cancel hc₀.ne' hc_top.ne, one_mul]
    · simp only [mt hint_iff.mp hI, hI, ↓reduceIte]

/-- Positive scalar invariance of `logAinftyConst` for `0 < c < ∞`. -/
theorem logAinftyConst_const_mul [OpensMeasurableSpace X] (μ : Measure X) {c : ℝ≥0∞}
    (hc₀ : 0 < c) (hc_top : c < ∞) (w : X → ℝ≥0∞) :
    logAinftyConst μ (fun x ↦ c * w x) = logAinftyConst μ w := by
  have hc_real_pos : 0 < c.toReal := ENNReal.toReal_pos hc₀.ne' hc_top.ne
  rw [logAinftyConst_def, logAinftyConst_def]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  have hdens : (μ.withDensity fun z ↦ c * w z) (ball x r) = c * (μ.withDensity w) (ball x r) := by
    rw [withDensity_apply _ measurableSet_ball, withDensity_apply _ measurableSet_ball,
      lintegral_const_mul' _ _ hc_top.ne]
  rw [hdens, TauCeti.laverage_const_mul hc_top.ne]
  have hbad :
      (c * (μ.withDensity w) (ball x r) = ∞ ∨ c * (⨍⁻ z in ball x r, w z ∂μ) = 0 ∨
          c * (⨍⁻ z in ball x r, w z ∂μ) = ∞) ↔
        ((μ.withDensity w) (ball x r) = ∞ ∨ (⨍⁻ z in ball x r, w z ∂μ) = 0 ∨
          (⨍⁻ z in ball x r, w z ∂μ) = ∞) := by
    simp [ENNReal.mul_eq_top, mul_eq_zero, hc₀.ne', hc_top.ne]
  by_cases h0 : μ (ball x r) = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases hb : (μ.withDensity w) (ball x r) = ∞ ∨ (⨍⁻ z in ball x r, w z ∂μ) = 0 ∨
        (⨍⁻ z in ball x r, w z ∂μ) = ∞
    · simp only [hbad.mpr hb, hb, ↓reduceIte]
    · simp only [mt hbad.mp hb, hb, ↓reduceIte]
      have hrat : ∀ y, (c * w y).toReal / (c * ⨍⁻ z in ball x r, w z ∂μ).toReal =
          (w y).toReal / (⨍⁻ z in ball x r, w z ∂μ).toReal := fun y ↦ by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, mul_div_mul_left _ _ hc_real_pos.ne']
      simp_rw [hrat]
      have hpull : ∀ y,
          ENNReal.ofReal (1 + max 0 (Real.log ((w y).toReal / (⨍⁻ z in ball x r, w z ∂μ).toReal))) *
            (c * w y) =
          c * (ENNReal.ofReal (1 + max 0 (Real.log ((w y).toReal /
            (⨍⁻ z in ball x r, w z ∂μ).toReal))) * w y) := fun y ↦ by ring
      simp_rw [hpull]
      rw [lintegral_const_mul' _ _ hc_top.ne, ENNReal.mul_div_mul_left _ _ hc₀.ne' hc_top.ne]

/-- Unit lower bound `1 ≤ fujiiWilsonTerm μ x₀ r₀ w` when `μ (ball x₀ r₀) < ∞` and
`0 < (μ.withDensity w) (ball x₀ r₀)`. -/
theorem one_le_fujiiWilsonTerm [OpensMeasurableSpace X] {μ : Measure X} {w : X → ℝ≥0∞}
    {x₀ : X} {r₀ : ℝ} (hB_top : μ (ball x₀ r₀) < ∞) (hwB₀ : 0 < (μ.withDensity w) (ball x₀ r₀)) :
    1 ≤ fujiiWilsonTerm μ x₀ r₀ w := by
  rw [fujiiWilsonTerm_def]
  by_cases htop : (μ.withDensity w) (ball x₀ r₀) = ∞
  · simp [htop]
  · simp only [htop, ↓reduceIte]
    rw [ENNReal.le_div_iff_mul_le (.inl hwB₀.ne') (.inl htop), one_mul]
    have havg : ∀ y ∈ ball x₀ r₀, ⨍⁻ z in ball x₀ r₀, w z ∂μ ≤
        TauCeti.uncenteredMaximalFunction μ ((ball x₀ r₀).indicator w) y := fun y hy ↦ by
      calc ⨍⁻ z in ball x₀ r₀, w z ∂μ
        _ = ⨍⁻ z in ball x₀ r₀, ‖(ball x₀ r₀).indicator w z‖ₑ ∂μ :=
          laverage_congr ((ae_restrict_mem measurableSet_ball).mono fun z hz ↦ by simp [hz])
        _ ≤ TauCeti.uncenteredMaximalFunction μ ((ball x₀ r₀).indicator w) y :=
          TauCeti.setLAverage_le_uncenteredMaximalFunction μ _ hy
    calc (μ.withDensity w) (ball x₀ r₀)
      _ = μ (ball x₀ r₀) * ⨍⁻ z in ball x₀ r₀, w z ∂μ := by
          rw [withDensity_apply _ measurableSet_ball, measure_mul_setLAverage _ hB_top.ne]
      _ = ∫⁻ _ in ball x₀ r₀, ⨍⁻ z in ball x₀ r₀, w z ∂μ ∂μ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in ball x₀ r₀,
            TauCeti.uncenteredMaximalFunction μ ((ball x₀ r₀).indicator w) y ∂μ :=
          setLIntegral_mono_ae' measurableSet_ball (.of_forall havg)

/-- Unit lower bound `1 ≤ fujiiWilsonConst μ w` whenever some open ball `ball x₀ r₀` (`0 < r₀`)
has finite `μ`-measure and positive `μ.withDensity w` mass. -/
theorem one_le_fujiiWilsonConst [OpensMeasurableSpace X] {μ : Measure X} {w : X → ℝ≥0∞}
    {x₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀) (hB_top : μ (ball x₀ r₀) < ∞)
    (hwB₀ : 0 < (μ.withDensity w) (ball x₀ r₀)) :
    1 ≤ fujiiWilsonConst μ w :=
  (one_le_fujiiWilsonTerm hB_top hwB₀).trans (fujiiWilsonTerm_le_fujiiWilsonConst μ x₀ hr₀ w)

private lemma fujiiWilsonConst_one_le_one {μ : Measure X}
    (hball_top : ∀ (x : X) {r : ℝ}, 0 < r → μ (ball x r) < ∞) :
    fujiiWilsonConst μ (fun _ ↦ (1 : ℝ≥0∞)) ≤ 1 := by
  refine fujiiWilsonConst_le_iff.mpr fun x r hr ↦ ?_
  rw [fujiiWilsonTerm_def]
  have hfin : (μ.withDensity fun _ ↦ (1 : ℝ≥0∞)) (ball x r) < ∞ := by
    simpa using hball_top x hr
  have hdens : (μ.withDensity fun _ ↦ (1 : ℝ≥0∞)) (ball x r) = μ (ball x r) := by simp
  simp only [hfin.ne, ↓reduceIte]
  rw [hdens]
  have hM : ∀ y,
      TauCeti.uncenteredMaximalFunction μ ((ball x r).indicator fun _ ↦ (1 : ℝ≥0∞)) y ≤ 1 :=
    fun y ↦ (TauCeti.uncenteredMaximalFunction_le_eLpNormEssSup μ _ y).trans
      (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun z ↦ by
        by_cases hz : z ∈ ball x r <;> simp [hz]))
  calc (∫⁻ y in ball x r,
        TauCeti.uncenteredMaximalFunction μ
          ((ball x r).indicator fun _ ↦ (1 : ℝ≥0∞)) y ∂μ) / μ (ball x r)
    _ ≤ (∫⁻ _ in ball x r, (1 : ℝ≥0∞) ∂μ) / μ (ball x r) :=
        ENNReal.div_le_div_right (lintegral_mono hM) _
    _ = μ (ball x r) / μ (ball x r) := by simp
    _ ≤ 1 := ENNReal.div_self_le_one

/-- Every constant weight `fun _ ↦ c` (`0 < c < ∞`) has `fujiiWilsonConst μ (fun _ ↦ c) = 1`
when open balls of positive radius have finite `μ`-measure and at least one has positive measure. -/
theorem fujiiWilsonConst_const_eq_one [OpensMeasurableSpace X] {μ : Measure X}
    (hball_top : ∀ (x : X) {r : ℝ}, 0 < r → μ (ball x r) < ∞)
    (hball_pos : ∃ (x : X) (r : ℝ), 0 < r ∧ 0 < μ (ball x r))
    {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    fujiiWilsonConst μ (fun _ ↦ c) = 1 := by
  have hmul : (fun _ : X ↦ c) = fun x ↦ c * (1 : ℝ≥0∞) := by ext; rw [mul_one]
  rw [hmul, fujiiWilsonConst_const_mul μ hc₀ hc_top (fun _ ↦ 1)]
  refine le_antisymm (fujiiWilsonConst_one_le_one hball_top) ?_
  obtain ⟨x₀, r₀, hr₀, hB₀⟩ := hball_pos
  exact one_le_fujiiWilsonConst hr₀ (hball_top x₀ hr₀) (by simpa using hB₀)

/-- Every positive finite constant `c : ℝ≥0∞` (`0 < c < ∞`) defines a Fujii–Wilson weight when
open balls of positive radius have finite `μ`-measure. -/
theorem isFujiiWilsonWeight_const [OpensMeasurableSpace X] {μ : Measure X}
    (hball_top : ∀ (x : X) {r : ℝ}, 0 < r → μ (ball x r) < ∞)
    {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    IsFujiiWilsonWeight μ (fun _ ↦ c) := by
  refine ⟨aemeasurable_const, .of_forall fun _ ↦ ⟨hc₀, hc_top⟩, ?_⟩
  have hmul : (fun _ : X ↦ c) = fun x ↦ c * (1 : ℝ≥0∞) := by ext; rw [mul_one]
  rw [hmul, fujiiWilsonConst_const_mul μ hc₀ hc_top (fun _ ↦ 1)]
  exact (fujiiWilsonConst_one_le_one hball_top).trans_lt ENNReal.one_lt_top

/-- Unit lower bound `1 ≤ hruscevConst μ w` whenever some open ball `ball x₀ r₀` (`0 < r₀`) of
positive finite `μ`-measure has `0 < w < ∞` a.e. on `ball x₀ r₀`. -/
theorem one_le_hruscevConst {μ : Measure X} {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w μ)
    {x₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀) (hB₀ : 0 < μ (ball x₀ r₀)) (hB_top : μ (ball x₀ r₀) < ∞)
    (hw_pos : ∀ᵐ y ∂μ.restrict (ball x₀ r₀), 0 < w y ∧ w y < ∞) :
    1 ≤ hruscevConst μ w := by
  rw [hruscevConst_def]
  refine le_trans ?_ (le_iSup_of_le x₀ (le_iSup_of_le r₀ (le_iSup_of_le hr₀ le_rfl)))
  have h0 : ¬(μ (ball x₀ r₀) = 0 ∨ μ (ball x₀ r₀) = ∞) := by
    push Not; exact ⟨hB₀.ne', hB_top.ne⟩
  simp only [h0, ↓reduceIte]
  by_cases hI : IntegrableOn (fun y ↦ Real.log (w y).toReal) (ball x₀ r₀) μ
  · simp only [hI, ↓reduceIte]
    by_cases hw_int : ⨍⁻ y in ball x₀ r₀, w y ∂μ = ∞
    · rw [hw_int, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
      exact le_top
    · have hfin : IsFiniteMeasure (μ.restrict (ball x₀ r₀)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hB_top⟩
      have hne0 : NeZero (μ.restrict (ball x₀ r₀)) :=
        ⟨fun h ↦ hB₀.ne' (by rw [← Measure.restrict_apply_univ, h]; rfl)⟩
      have hw_int_real : IntegrableOn (fun y ↦ (w y).toReal) (ball x₀ r₀) μ := by
        refine ⟨hw_meas.restrict.ennreal_toReal.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        refine (lintegral_mono (g := w) fun y ↦ ?_).trans_lt ?_
        · rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le
        · rw [← measure_mul_setLAverage _ hB_top.ne]
          exact ENNReal.mul_lt_top hB_top (lt_top_iff_ne_top.mpr hw_int)
      have hexp_eq : (fun y ↦ Real.exp (Real.log (w y).toReal)) =ᵐ[μ.restrict (ball x₀ r₀)]
          fun y ↦ (w y).toReal :=
        hw_pos.mono fun y ⟨hy0, hytop⟩ ↦ Real.exp_log (ENNReal.toReal_pos hy0.ne' hytop.ne)
      have hjensen : Real.exp (⨍ y in ball x₀ r₀, Real.log (w y).toReal ∂μ) ≤
          ⨍ y in ball x₀ r₀, (w y).toReal ∂μ := by
        rw [← average_congr hexp_eq]
        exact convexOn_exp.map_average_le Real.continuous_exp.continuousOn isClosed_univ
          (.of_forall fun _ ↦ trivial) hI (hw_int_real.congr hexp_eq.symm)
      have havg_eq : ENNReal.ofReal (⨍ y in ball x₀ r₀, (w y).toReal ∂μ) =
          ⨍⁻ y in ball x₀ r₀, w y ∂μ := by
        rw [setAverage_eq, setLAverage_eq, smul_eq_mul, measureReal_def,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos
            (ENNReal.toReal_pos hB₀.ne' hB_top.ne),
          ENNReal.ofReal_toReal hB_top.ne, ← ENNReal.div_eq_inv_mul]
        congr 1
        rw [ofReal_integral_eq_lintegral_ofReal hw_int_real
          (.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
        exact lintegral_congr_ae (hw_pos.mono fun y ⟨_, hytop⟩ ↦ ENNReal.ofReal_toReal hytop.ne)
      have h1 : (1 : ℝ) ≤ (⨍ y in ball x₀ r₀, (w y).toReal ∂μ) *
          Real.exp (⨍ y in ball x₀ r₀, -Real.log (w y).toReal ∂μ) := by
        have hneg : ⨍ y in ball x₀ r₀, -Real.log (w y).toReal ∂μ =
            -(⨍ y in ball x₀ r₀, Real.log (w y).toReal ∂μ) := by simp
        calc (1 : ℝ)
          _ = Real.exp (⨍ y in ball x₀ r₀, Real.log (w y).toReal ∂μ) *
                Real.exp (⨍ y in ball x₀ r₀, -Real.log (w y).toReal ∂μ) := by
              rw [hneg, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ _ := mul_le_mul_of_nonneg_right hjensen (Real.exp_pos _).le
      rw [← havg_eq, ← ENNReal.ofReal_mul (average_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
      exact ENNReal.one_le_ofReal.mpr h1
  · simp [hI]

/-- Every constant weight `fun _ ↦ c` (`0 < c < ∞`) has `hruscevConst μ (fun _ ↦ c) = 1` when
some open ball of positive radius has positive finite `μ`-measure. -/
theorem hruscevConst_const_eq_one {μ : Measure X}
    (hball : ∃ (x : X) (r : ℝ), 0 < r ∧ 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    hruscevConst μ (fun _ ↦ c) = 1 := by
  have hmul : (fun _ : X ↦ c) = fun x ↦ c * (1 : ℝ≥0∞) := by ext; rw [mul_one]
  rw [hmul, hruscevConst_const_mul μ hc₀ hc_top
    (.of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩)]
  have h1 : hruscevConst μ (fun _ ↦ (1 : ℝ≥0∞)) ≤ 1 := by
    rw [hruscevConst_def]
    refine iSup₂_le fun x r ↦ iSup_le fun _ ↦ ?_
    by_cases h0 : μ (ball x r) = 0 ∨ μ (ball x r) = ∞
    · simp [h0]
    · simp only [h0, ↓reduceIte]; push Not at h0
      have hfin : IsFiniteMeasure (μ.restrict (ball x r)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr h0.2⟩
      have hI : IntegrableOn (fun _ ↦ Real.log (1 : ℝ≥0∞).toReal) (ball x r) μ := by simp
      simp [setLAverage_const h0.1 h0.2]
  obtain ⟨x₀, r₀, hr₀, hB₀, hB_top⟩ := hball
  exact le_antisymm h1 (one_le_hruscevConst aemeasurable_const hr₀ hB₀ hB_top
    (.of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩))

/-- Unit lower bound `1 ≤ logAinftyConst μ w` whenever some open ball `ball x₀ r₀` (`0 < r₀`) has
positive `μ`-measure and positive `μ.withDensity w` mass. -/
theorem one_le_logAinftyConst [OpensMeasurableSpace X] {μ : Measure X} {w : X → ℝ≥0∞}
    {x₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀) (hB₀ : 0 < μ (ball x₀ r₀))
    (hwB₀ : 0 < (μ.withDensity w) (ball x₀ r₀)) :
    1 ≤ logAinftyConst μ w := by
  rw [logAinftyConst_def]
  refine le_trans ?_ (le_iSup_of_le x₀ (le_iSup_of_le r₀ (le_iSup_of_le hr₀ le_rfl)))
  simp only [hB₀.ne', ↓reduceIte]
  by_cases hb : (μ.withDensity w) (ball x₀ r₀) = ∞ ∨ (⨍⁻ z in ball x₀ r₀, w z ∂μ) = 0 ∨
      (⨍⁻ z in ball x₀ r₀, w z ∂μ) = ∞
  · simp [hb]
  · simp only [hb, ↓reduceIte]; push Not at hb
    rw [ENNReal.le_div_iff_mul_le (.inl hwB₀.ne') (.inl hb.1), one_mul,
      withDensity_apply _ measurableSet_ball]
    refine lintegral_mono fun y ↦ le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr ?_)
    exact le_add_of_nonneg_right (le_max_left 0 _)

/-- Every constant weight `fun _ ↦ c` (`0 < c < ∞`) has `logAinftyConst μ (fun _ ↦ c) = 1` when
open balls of positive radius have finite `μ`-measure and at least one has positive measure. -/
theorem logAinftyConst_const_eq_one [OpensMeasurableSpace X] {μ : Measure X}
    (hball_top : ∀ (x : X) {r : ℝ}, 0 < r → μ (ball x r) < ∞)
    (hball_pos : ∃ (x : X) (r : ℝ), 0 < r ∧ 0 < μ (ball x r))
    {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    logAinftyConst μ (fun _ ↦ c) = 1 := by
  have hmul : (fun _ : X ↦ c) = fun x ↦ c * (1 : ℝ≥0∞) := by ext; rw [mul_one]
  rw [hmul, logAinftyConst_const_mul μ hc₀ hc_top (fun _ ↦ 1)]
  have h1 : logAinftyConst μ (fun _ ↦ (1 : ℝ≥0∞)) ≤ 1 := by
    rw [logAinftyConst_def]
    refine iSup₂_le fun x r ↦ iSup_le fun hr ↦ ?_
    by_cases h0 : μ (ball x r) = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hBtop : μ (ball x r) < ∞ := hball_top x hr
      have havg : ⨍⁻ _ in ball x r, (1 : ℝ≥0∞) ∂μ = 1 := setLAverage_const h0 hBtop.ne _
      have hdens : (μ.withDensity fun _ ↦ (1 : ℝ≥0∞)) (ball x r) = μ (ball x r) := by simp
      rw [hdens, havg]
      split_ifs with hnb
      · rcases hnb with h | h | h
        · exact absurd h hBtop.ne
        · exact absurd h one_ne_zero
        · exact absurd h ENNReal.one_ne_top
      · simp [ENNReal.div_self_le_one]
  obtain ⟨x₀, r₀, hr₀, hB₀⟩ := hball_pos
  exact le_antisymm h1 (one_le_logAinftyConst hr₀ hB₀ (by simpa using hB₀))

end Definitions

/-! ### 2. Hruščev–$A_p$ Comparison and Exponential-Average Inequality -/

section HruscevAndAp

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] in
private lemma ae_integrableOn_of_setLAverage_lt_top {μ : Measure X} {u : X → ℝ≥0∞}
    (hu_meas : AEMeasurable u μ) (hu_top : ∀ᵐ y ∂μ, u y < ∞) {B : Set X}
    (hB_top : μ B < ∞) (havg : ⨍⁻ y in B, u y ∂μ < ∞) :
    IntegrableOn (fun y ↦ (u y).toReal) B μ := by
  refine ⟨hu_meas.restrict.ennreal_toReal.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine (lintegral_mono_ae (g := u) ((ae_restrict_of_ae hu_top).mono fun y hy ↦ ?_)).trans_lt ?_
  · rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy.ne]
  · rw [← measure_mul_setLAverage _ hB_top.ne]
    exact ENNReal.mul_lt_top hB_top havg

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] in
private lemma integrableOn_log_of_ap_ball {μ : Measure X} {p : ℝ} (hp : 1 < p)
    {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞)
    {B : Set X} (hB_top : μ B < ∞) (hw_avg : ⨍⁻ y in B, w y ∂μ < ∞)
    (hσ_avg : ⨍⁻ y in B, w y ^ (-(1 / (p - 1))) ∂μ < ∞) :
    IntegrableOn (fun y ↦ Real.log (w y).toReal) B μ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw_int := ae_integrableOn_of_setLAverage_lt_top hw_meas (hw_pos.mono fun _ h ↦ h.2)
    hB_top hw_avg
  have hσ_pos : ∀ᵐ y ∂μ, 0 < w y ^ (-(1 / (p - 1))) ∧ w y ^ (-(1 / (p - 1))) < ∞ := by
    filter_upwards [hw_pos] with y ⟨hy0, hytop⟩
    rw [ENNReal.rpow_neg]
    exact ⟨ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg (by positivity) hytop.ne),
      ENNReal.inv_lt_top.mpr (ENNReal.rpow_pos hy0 hytop.ne)⟩
  have hσ_int := ae_integrableOn_of_setLAverage_lt_top (hw_meas.pow_const _)
    (hσ_pos.mono fun _ h ↦ h.2) hB_top hσ_avg
  refine (hw_int.add (hσ_int.const_mul (p - 1))).mono'
    hw_meas.restrict.ennreal_toReal.log.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae hw_pos] with y ⟨hy0, hytop⟩
  have hy_real : 0 < (w y).toReal := ENNReal.toReal_pos hy0.ne' hytop.ne
  have hσ_eq : (w y ^ (-(1 / (p - 1)))).toReal = (w y).toReal ^ (-(1 / (p - 1))) := by
    rw [ENNReal.toReal_rpow]
  rw [Real.norm_eq_abs, Pi.add_apply, hσ_eq]
  rcases le_or_gt 1 (w y).toReal with hge | hlt
  · rw [abs_of_nonneg (Real.log_nonneg hge)]
    have h1 : Real.log (w y).toReal ≤ (w y).toReal :=
      (Real.log_le_sub_one_of_pos hy_real).trans (sub_le_self _ zero_le_one)
    exact h1.trans (le_add_of_nonneg_right (mul_nonneg hp1.le (Real.rpow_nonneg hy_real.le _)))
  · rw [abs_of_neg (Real.log_neg hy_real hlt)]
    have hinv_pos : 0 < (w y).toReal ^ (-(1 / (p - 1))) := Real.rpow_pos_of_pos hy_real _
    have hneg : -Real.log (w y).toReal = (p - 1) * Real.log ((w y).toReal ^ (-(1 / (p - 1)))) := by
      rw [Real.log_rpow hy_real]; field_simp [hp1.ne']
    have hlog_le : Real.log ((w y).toReal ^ (-(1 / (p - 1)))) ≤ (w y).toReal ^ (-(1 / (p - 1))) :=
      (Real.log_le_sub_one_of_pos hinv_pos).trans (sub_le_self _ zero_le_one)
    exact (hneg ▸ mul_le_mul_of_nonneg_left hlog_le hp1.le).trans
      (le_add_of_nonneg_left ENNReal.toReal_nonneg)

/-- Hruščev $A_\infty$ comparison with Muckenhoupt $A_p$: for `1 < p`, every a.e.-measurable weight
with `0 < w < ∞` a.e. satisfies `hruscevConst μ w ≤ muckenhouptConst μ p w`. -/
theorem hruscevConst_le_muckenhouptConst {μ : Measure X} {p : ℝ} (hp : 1 < p)
    {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) :
    hruscevConst μ w ≤ muckenhouptConst μ p w := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [hruscevConst_def]
  refine iSup₂_le fun x r ↦ iSup_le fun hr ↦ ?_
  by_cases h0 : μ (ball x r) = 0 ∨ μ (ball x r) = ∞
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    push Not at h0
    let B := ball x r
    let σ : X → ℝ≥0∞ := fun y ↦ w y ^ (-(1 / (p - 1)))
    have hAp_le := mul_rpow_setLAverage_le_muckenhouptConst μ p w x hr
    by_cases hAp_top : (⨍⁻ y in B, w y ∂μ) * (⨍⁻ y in B, σ y ∂μ) ^ (p - 1) = ∞
    · exact le_top.trans (hAp_top ▸ hAp_le)
    · have hwB_pos : 0 < (μ.withDensity w) B :=
        MeasureTheory.withDensity_ball_pos hw_meas (hw_pos.mono fun _ h ↦ h.1)
          (pos_iff_ne_zero.mpr h0.1)
      have hw_avg_pos : ⨍⁻ y in B, w y ∂μ ≠ 0 := by
        rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
        exact (ENNReal.div_pos hwB_pos.ne' h0.2).ne'
      have hσ_pos_ae : ∀ᵐ y ∂μ, 0 < σ y ∧ σ y < ∞ := by
        filter_upwards [hw_pos] with y ⟨hy0, hytop⟩
        dsimp [σ]; rw [ENNReal.rpow_neg]
        exact ⟨ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg (by positivity) hytop.ne),
          ENNReal.inv_lt_top.mpr (ENNReal.rpow_pos hy0 hytop.ne)⟩
      have hσB_pos : 0 < (μ.withDensity σ) B :=
        MeasureTheory.withDensity_ball_pos (hw_meas.pow_const _) (hσ_pos_ae.mono fun _ h ↦ h.1)
          (pos_iff_ne_zero.mpr h0.1)
      have hσ_avg_pos : ⨍⁻ y in B, σ y ∂μ ≠ 0 := by
        rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
        exact (ENNReal.div_pos hσB_pos.ne' h0.2).ne'
      have hw_avg_lt : ⨍⁻ y in B, w y ∂μ < ∞ := by
        by_contra htop; rw [not_lt, top_le_iff] at htop
        have hrpow_pos : (⨍⁻ y in B, σ y ∂μ) ^ (p - 1) ≠ 0 := by
          intro hzero
          rcases (ENNReal.rpow_eq_zero_iff.mp hzero) with ⟨h, _⟩ | ⟨_, h⟩
          · exact hσ_avg_pos h
          · linarith
        rw [htop, ENNReal.top_mul hrpow_pos] at hAp_top
        exact hAp_top rfl
      have hσ_avg_lt : ⨍⁻ y in B, σ y ∂μ < ∞ := by
        by_contra htop; rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos hp1, ENNReal.mul_top hw_avg_pos] at hAp_top
        exact hAp_top rfl
      have hI : IntegrableOn (fun y ↦ Real.log (w y).toReal) B μ :=
        integrableOn_log_of_ap_ball hp hw_meas hw_pos (lt_top_iff_ne_top.mpr h0.2)
          hw_avg_lt hσ_avg_lt
      split_ifs with hI'
      · have hfin : IsFiniteMeasure (μ.restrict B) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr h0.2⟩
        have hne0 : NeZero (μ.restrict B) :=
          ⟨fun h ↦ h0.1 (by rw [← Measure.restrict_apply_univ, h]; rfl)⟩
        have hσ_int : IntegrableOn (fun y ↦ (σ y).toReal) B μ :=
          ae_integrableOn_of_setLAverage_lt_top (hw_meas.pow_const _)
            (hσ_pos_ae.mono fun _ h ↦ h.2) (lt_top_iff_ne_top.mpr h0.2) hσ_avg_lt
        have hexp_eq :
            (fun y ↦ Real.exp (-(1 / (p - 1)) * Real.log (w y).toReal)) =ᵐ[μ.restrict B]
              fun y ↦ (σ y).toReal := by
          filter_upwards [ae_restrict_of_ae hw_pos] with y ⟨hy0, hytop⟩
          have hy_real : 0 < (w y).toReal := ENNReal.toReal_pos hy0.ne' hytop.ne
          dsimp [σ]
          rw [mul_comm, ← Real.rpow_def_of_pos hy_real, ENNReal.toReal_rpow]
        have hjensen : Real.exp (⨍ y in B, -(1 / (p - 1)) * Real.log (w y).toReal ∂μ) ≤
            ⨍ y in B, (σ y).toReal ∂μ := by
          rw [← average_congr hexp_eq]
          exact convexOn_exp.map_average_le Real.continuous_exp.continuousOn isClosed_univ
            (.of_forall fun _ ↦ trivial) (hI.const_mul _) (hσ_int.congr hexp_eq.symm)
        have havg_pull : ⨍ y in B, -(1 / (p - 1)) * Real.log (w y).toReal ∂μ =
            (1 / (p - 1)) * ⨍ y in B, -Real.log (w y).toReal ∂μ := by
          have heq : (fun y ↦ -(1 / (p - 1)) * Real.log (w y).toReal) =
              fun y ↦ (1 / (p - 1)) * (-Real.log (w y).toReal) := by ext y; ring
          rw [heq]
          simpa [smul_eq_mul] using
            average_const_smul (μ := μ.restrict B) (1 / (p - 1)) (fun y ↦ -Real.log (w y).toReal)
        have hrpow_le : Real.exp (⨍ y in B, -Real.log (w y).toReal ∂μ) ≤
            (⨍ y in B, (σ y).toReal ∂μ) ^ (p - 1) := by
          have hpow := Real.rpow_le_rpow (Real.exp_pos _).le hjensen hp1.le
          rw [havg_pull, ← Real.exp_mul, show (1 / (p - 1)) *
              (⨍ y in B, -Real.log (w y).toReal ∂μ) * (p - 1) =
              ⨍ y in B, -Real.log (w y).toReal ∂μ by field_simp [hp1.ne']] at hpow
          exact hpow
        have hσ_avg_eq : ENNReal.ofReal (⨍ y in B, (σ y).toReal ∂μ) = ⨍⁻ y in B, σ y ∂μ := by
          rw [setAverage_eq, setLAverage_eq, smul_eq_mul, measureReal_def,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos
              (ENNReal.toReal_pos h0.1 h0.2),
            ENNReal.ofReal_toReal h0.2, ← ENNReal.div_eq_inv_mul]
          congr 1
          rw [ofReal_integral_eq_lintegral_ofReal hσ_int (.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
          exact lintegral_congr_ae ((ae_restrict_of_ae hσ_pos_ae).mono fun y ⟨_, hytop⟩ ↦
            ENNReal.ofReal_toReal hytop.ne)
        refine le_trans ?_ hAp_le
        gcongr
        calc ENNReal.ofReal (Real.exp (⨍ y in B, -Real.log (w y).toReal ∂μ))
          _ ≤ ENNReal.ofReal ((⨍ y in B, (σ y).toReal ∂μ) ^ (p - 1)) :=
              ENNReal.ofReal_le_ofReal hrpow_le
          _ = (ENNReal.ofReal (⨍ y in B, (σ y).toReal ∂μ)) ^ (p - 1) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (average_nonneg fun _ ↦ ENNReal.toReal_nonneg)
                hp1.le]
          _ = (⨍⁻ y in B, σ y ∂μ) ^ (p - 1) := by rw [hσ_avg_eq]
      · exact absurd hI hI'

/-- Weighted exponential-average inequality (Grafakos): for `hruscevConst μ w < ∞` and an open
ball `B = ball x r` (`0 < r`, `0 < μ B < ∞`), any `μ`-integrable real function `g` on `B`
satisfies
`ENNReal.ofReal (Real.exp (⨍ y in B, g y ∂μ)) ≤ hruscevConst μ w * (w(B))⁻¹ * ∫_B exp(g) w dμ`. -/
theorem ofReal_exp_setAverage_le_hruscevConst_mul {μ : Measure X} {w : X → ℝ≥0∞}
    (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞)
    (hH : hruscevConst μ w < ∞) {x : X} {r : ℝ} (hr : 0 < r)
    (hB₀ : 0 < μ (ball x r)) (hB_top : μ (ball x r) < ∞)
    {g : X → ℝ} (hg : IntegrableOn g (ball x r) μ) :
    ENNReal.ofReal (Real.exp (⨍ y in ball x r, g y ∂μ)) ≤
      hruscevConst μ w * ((μ.withDensity w) (ball x r))⁻¹ *
        ∫⁻ y in ball x r, ENNReal.ofReal (Real.exp (g y)) * w y ∂μ := by
  let B := ball x r
  have hterm_le :
      (if μ B = 0 ∨ μ B = ∞ then 0
       else @ite _ (IntegrableOn (fun y ↦ Real.log (w y).toReal) B μ)
         (Classical.propDecidable _)
         ((⨍⁻ y in B, w y ∂μ) *
           ENNReal.ofReal (Real.exp (⨍ y in B, -Real.log (w y).toReal ∂μ)))
         ∞) ≤ hruscevConst μ w := by
    rw [hruscevConst_def]; exact le_iSup_of_le x (le_iSup_of_le r (le_iSup_of_le hr le_rfl))
  have h0 : ¬(μ B = 0 ∨ μ B = ∞) := by push Not; exact ⟨hB₀.ne', hB_top.ne⟩
  simp only [h0, ↓reduceIte] at hterm_le
  have hI : IntegrableOn (fun y ↦ Real.log (w y).toReal) B μ := by
    by_contra hnot; simp only [hnot, ↓reduceIte, top_le_iff] at hterm_le; exact hH.ne hterm_le
  simp only [hI, ↓reduceIte] at hterm_le
  have hterm_lt : (⨍⁻ y in B, w y ∂μ) *
      ENNReal.ofReal (Real.exp (⨍ y in B, -Real.log (w y).toReal ∂μ)) < ∞ := hterm_le.trans_lt hH
  have havg_w_lt : ⨍⁻ y in B, w y ∂μ < ∞ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'] at hterm_lt
    exact lt_irrefl ∞ hterm_lt
  have hwB_pos : 0 < (μ.withDensity w) B :=
    MeasureTheory.withDensity_ball_pos hw_meas (hw_pos.mono fun _ h ↦ h.1) hB₀
  have hwB_top : (μ.withDensity w) B < ∞ := by
    rw [withDensity_apply _ measurableSet_ball, ← measure_mul_setLAverage _ hB_top.ne]
    exact ENNReal.mul_lt_top hB_top havg_w_lt
  have h1_le_H : 1 ≤ hruscevConst μ w :=
    one_le_hruscevConst hw_meas hr hB₀ hB_top (ae_restrict_of_ae hw_pos)
  by_cases hint_top : ∫⁻ y in B, ENNReal.ofReal (Real.exp (g y)) * w y ∂μ = ∞
  · rw [hint_top, ENNReal.mul_top
      (mul_ne_zero (zero_lt_one.trans_le h1_le_H).ne' (ENNReal.inv_ne_zero.mpr hwB_top.ne))]
    exact le_top
  · have hfin : IsFiniteMeasure (μ.restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hB_top⟩
    have hne0 : NeZero (μ.restrict B) :=
      ⟨fun h ↦ hB₀.ne' (by rw [← Measure.restrict_apply_univ, h]; rfl)⟩
    have hexp_int : IntegrableOn (fun y ↦ Real.exp (g y + Real.log (w y).toReal)) B μ := by
      refine ⟨((hg.aestronglyMeasurable.aemeasurable.add
        hw_meas.restrict.ennreal_toReal.log).exp).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hae : (fun y ↦ ‖Real.exp (g y + Real.log (w y).toReal)‖ₑ) =ᵐ[μ.restrict B]
          fun y ↦ ENNReal.ofReal (Real.exp (g y)) * w y := by
        filter_upwards [ae_restrict_of_ae hw_pos] with y ⟨hy0, hytop⟩
        rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le, Real.exp_add,
          Real.exp_log (ENNReal.toReal_pos hy0.ne' hytop.ne),
          ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hytop.ne]
      exact (lintegral_congr_ae hae).trans_lt (lt_top_iff_ne_top.mpr hint_top)
    have hjensen : Real.exp (⨍ y in B, (g y + Real.log (w y).toReal) ∂μ) ≤
        ⨍ y in B, Real.exp (g y + Real.log (w y).toReal) ∂μ :=
      convexOn_exp.map_average_le Real.continuous_exp.continuousOn isClosed_univ
        (.of_forall fun _ ↦ trivial) (hg.add hI) hexp_int
    have hsum_avg : ⨍ y in B, g y ∂μ =
        ⨍ y in B, (g y + Real.log (w y).toReal) ∂μ + ⨍ y in B, -Real.log (w y).toReal ∂μ := by
      have heq : g = fun y ↦ (g y + Real.log (w y).toReal) + (-Real.log (w y).toReal) := by
        ext y; ring
      nth_rw 1 [heq]; exact average_add (hg.add hI) hI.neg
    have havg_rhs : ENNReal.ofReal (⨍ y in B, Real.exp (g y + Real.log (w y).toReal) ∂μ) =
        (μ B)⁻¹ * ∫⁻ y in B, ENNReal.ofReal (Real.exp (g y)) * w y ∂μ := by
      rw [setAverage_eq, smul_eq_mul, measureReal_def, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hB₀.ne' hB_top.ne),
        ENNReal.ofReal_toReal hB_top.ne]
      congr 1
      rw [ofReal_integral_eq_lintegral_ofReal hexp_int (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      refine lintegral_congr_ae ((ae_restrict_of_ae hw_pos).mono fun y ⟨hy0, hytop⟩ ↦ ?_)
      dsimp only
      rw [Real.exp_add, Real.exp_log (ENNReal.toReal_pos hy0.ne' hytop.ne),
        ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hytop.ne]
    have hwB_eq : (μ.withDensity w) B = μ B * ⨍⁻ y in B, w y ∂μ := by
      rw [withDensity_apply _ measurableSet_ball, measure_mul_setLAverage _ hB_top.ne]
    have hw_avg_pos : ⨍⁻ y in B, w y ∂μ ≠ 0 := by
      rw [setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
      exact (ENNReal.div_pos hwB_pos.ne' hB_top.ne).ne'
    have hcancel : (⨍⁻ y in B, w y ∂μ) * (⨍⁻ y in B, w y ∂μ)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel hw_avg_pos havg_w_lt.ne
    calc ENNReal.ofReal (Real.exp (⨍ y in B, g y ∂μ))
      _ = ENNReal.ofReal (Real.exp (⨍ y in B, (g y + Real.log (w y).toReal) ∂μ)) *
            ENNReal.ofReal (Real.exp (⨍ y in B, -Real.log (w y).toReal ∂μ)) := by
          rw [hsum_avg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ ≤ ((μ B)⁻¹ * ∫⁻ y in B, ENNReal.ofReal (Real.exp (g y)) * w y ∂μ) *
            ENNReal.ofReal (Real.exp (⨍ y in B, -Real.log (w y).toReal ∂μ)) := by
          gcongr; exact (ENNReal.ofReal_le_ofReal hjensen).trans_eq havg_rhs
      _ = ((⨍⁻ y in B, w y ∂μ) *
            ENNReal.ofReal (Real.exp (⨍ y in B, -Real.log (w y).toReal ∂μ))) *
            ((μ.withDensity w) B)⁻¹ *
            ∫⁻ y in B, ENNReal.ofReal (Real.exp (g y)) * w y ∂μ := by
          rw [hwB_eq, ENNReal.mul_inv (.inl hB₀.ne') (.inl hB_top.ne)]
          calc ((μ B)⁻¹ * ∫⁻ y in B, ENNReal.ofReal (Real.exp (g y)) * w y ∂μ) *
                ENNReal.ofReal (Real.exp (⨍ y in B, -Real.log (w y).toReal ∂μ))
            _ = (((⨍⁻ y in B, w y ∂μ) * (⨍⁻ y in B, w y ∂μ)⁻¹) *
                  ENNReal.ofReal (Real.exp (⨍ y in B, -Real.log (w y).toReal ∂μ))) *
                  (μ B)⁻¹ * ∫⁻ y in B, ENNReal.ofReal (Real.exp (g y)) * w y ∂μ := by
                rw [hcancel, one_mul]; ring
            _ = _ := by ring
      _ ≤ hruscevConst μ w * ((μ.withDensity w) B)⁻¹ *
            ∫⁻ y in B, ENNReal.ofReal (Real.exp (g y)) * w y ∂μ := by gcongr

end HruscevAndAp

/-! ### 3. Nontrivial Positive and Negative Witnesses on `ℝ` -/

section Witnesses

private lemma ofReal_half : ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

private lemma ennreal_eq_of_toReal {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞)
    (h : a.toReal = b.toReal) : a = b :=
  (ENNReal.toReal_eq_toReal_iff' ha hb).mp h

private lemma setLIntegral_stepWeight_Ioo {a : ℝ} (ha : a < 0) :
    ∫⁻ x in Ioo a 1, (if 0 ≤ x then (2 : ℝ≥0∞) else 1) ∂volume = 2 + ENNReal.ofReal (-a) := by
  have hU : Ioo a 0 ∪ Ico 0 1 = Ioo a 1 := by
    ext x; simp only [mem_union, mem_Ioo, mem_Ico]
    exact ⟨fun h ↦ h.elim (fun ⟨hxa, hx0⟩ ↦ ⟨hxa, hx0.trans zero_lt_one⟩)
      (fun ⟨hx0, hx1⟩ ↦ ⟨ha.trans_le hx0, hx1⟩),
      fun ⟨hxa, hx1⟩ ↦ (lt_or_ge x 0).imp (fun hx0 ↦ ⟨hxa, hx0⟩) (fun hx0 ↦ ⟨hx0, hx1⟩)⟩
  have hD : Disjoint (Ioo a 0) (Ico 0 1) :=
    disjoint_left.mpr fun _ h1 h2 ↦ (not_le.mpr h1.2) h2.1
  rw [← hU, lintegral_union measurableSet_Ico hD,
    setLIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (1 : ℝ≥0∞))
      (fun x hx ↦ by dsimp; simp [not_le.mpr hx.2]),
    setLIntegral_congr_fun measurableSet_Ico (g := fun _ ↦ (2 : ℝ≥0∞))
      (fun x hx ↦ by dsimp; simp [hx.1]),
    setLIntegral_const, setLIntegral_const, Real.volume_Ioo, Real.volume_Ico]
  simp only [zero_sub, sub_zero, ENNReal.ofReal_one, one_mul, mul_one, add_comm]

/-- Nontrivial positive witness on `ℝ`: there exists a Fujii–Wilson $A_\infty(\mathrm{d}x)$ weight
with `1 < fujiiWilsonConst volume w`. -/
theorem exists_isFujiiWilsonWeight_real :
    ∃ w : ℝ → ℝ≥0∞, IsFujiiWilsonWeight (volume : Measure ℝ) w ∧
      1 < fujiiWilsonConst (volume : Measure ℝ) w := by
  let w : ℝ → ℝ≥0∞ := fun x ↦ if 0 ≤ x then 2 else 1
  have hw_meas : Measurable w := Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hw_pos : ∀ x, 0 < w x ∧ w x < ∞ := fun x ↦ by by_cases hx : 0 ≤ x <;> simp [w, hx]
  have hw_le2 : ∀ x, w x ≤ 2 := fun x ↦ by by_cases hx : 0 ≤ x <;> simp [w, hx]
  have h1_le : ∀ x, 1 ≤ w x := fun x ↦ by by_cases hx : 0 ≤ x <;> simp [w, hx]
  have hfw_le : fujiiWilsonConst (volume : Measure ℝ) w ≤ 2 := by
    refine fujiiWilsonConst_le_iff.mpr fun x r hr ↦ ?_
    rw [fujiiWilsonTerm_def]
    have hwB_le : (volume.withDensity w) (ball x r) ≤ 2 * volume (ball x r) := by
      rw [withDensity_apply _ measurableSet_ball]
      exact (lintegral_mono hw_le2).trans_eq (by rw [setLIntegral_const, mul_comm])
    have hwB_ge : volume (ball x r) ≤ (volume.withDensity w) (ball x r) := by
      rw [withDensity_apply _ measurableSet_ball]
      exact (by simp : volume (ball x r) = ∫⁻ _ in ball x r, (1 : ℝ≥0∞) ∂volume).trans_le
        (lintegral_mono h1_le)
    have hwB_top : (volume.withDensity w) (ball x r) < ∞ :=
      hwB_le.trans_lt (ENNReal.mul_lt_top (by norm_num) measure_ball_lt_top)
    have hwB_pos : 0 < (volume.withDensity w) (ball x r) :=
      (Metric.measure_ball_pos volume x hr).trans_le hwB_ge
    simp only [hwB_top.ne, ↓reduceIte]
    have hM : ∀ y, TauCeti.uncenteredMaximalFunction (volume : Measure ℝ)
        ((ball x r).indicator w) y ≤ 2 := fun y ↦
      (TauCeti.uncenteredMaximalFunction_le_eLpNormEssSup _ _ y).trans
        (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun z ↦ by
          by_cases hz : z ∈ ball x r <;> simp [hz, hw_le2 z]))
    calc (∫⁻ y in ball x r, TauCeti.uncenteredMaximalFunction (volume : Measure ℝ)
          ((ball x r).indicator w) y ∂volume) / (volume.withDensity w) (ball x r)
      _ ≤ (∫⁻ _ in ball x r, (2 : ℝ≥0∞) ∂volume) / (volume.withDensity w) (ball x r) :=
          ENNReal.div_le_div_right (lintegral_mono hM) _
      _ = (2 * volume (ball x r)) / (volume.withDensity w) (ball x r) := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ (2 * (volume.withDensity w) (ball x r)) / (volume.withDensity w) (ball x r) := by gcongr
      _ = 2 := ENNReal.mul_div_cancel_right hwB_pos.ne' hwB_top.ne
  refine ⟨w, ⟨hw_meas.aemeasurable, .of_forall hw_pos, hfw_le.trans_lt (by norm_num)⟩, ?_⟩
  refine lt_of_lt_of_le ?_
    (fujiiWilsonTerm_le_fujiiWilsonConst (volume : Measure ℝ) 0 zero_lt_one w)
  have hw01 : (volume.withDensity w) (ball 0 1) = 3 := by
    rw [withDensity_apply _ measurableSet_ball, Real.ball_eq_Ioo, zero_sub, zero_add,
      setLIntegral_stepWeight_Ioo (by norm_num), neg_neg, ENNReal.ofReal_one]
    norm_num
  have hwq : ∫⁻ x in ball (1 / 4 : ℝ) (3 / 4), w x ∂volume = 5 / 2 := by
    rw [Real.ball_eq_Ioo, show (1 / 4 : ℝ) - 3 / 4 = -1 / 2 by norm_num,
      show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, setLIntegral_stepWeight_Ioo (by norm_num),
      show -(-1 / 2 : ℝ) = 1 / 2 by norm_num, ofReal_half]
    exact ennreal_eq_of_toReal (by finiteness) (by finiteness)
      (by simp [ENNReal.toReal_add]; norm_num)
  rw [fujiiWilsonTerm_def, hw01]
  norm_num
  have hM1 : ∀ y ∈ Ioo (0 : ℝ) 1,
      2 ≤ TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) ((ball (0 : ℝ) 1).indicator w) y :=
    fun y hy ↦ by
      have hyB : y ∈ ball (1 / 2 : ℝ) (1 / 2) := by rw [Real.ball_eq_Ioo]; norm_num; exact hy
      have hcon : (fun z ↦ ‖(ball (0 : ℝ) 1).indicator w z‖ₑ) =ᵐ[
          volume.restrict (ball (1 / 2 : ℝ) (1 / 2))] fun _ ↦ 2 :=
        (ae_restrict_mem measurableSet_ball).mono fun z hz ↦ by
          rw [Real.ball_eq_Ioo, mem_Ioo] at hz
          have hzB : z ∈ ball (0 : ℝ) 1 := by
            rw [Real.ball_eq_Ioo, mem_Ioo]; exact ⟨by linarith, by linarith⟩
          simp [hzB, w, (by linarith : (0 : ℝ) ≤ z)]
      have havg : ⨍⁻ z in ball (1 / 2 : ℝ) (1 / 2),
          ‖(ball (0 : ℝ) 1).indicator w z‖ₑ ∂volume = 2 := by
        rw [laverage_congr hcon]
        exact setLAverage_const (Metric.measure_ball_pos volume _ (by norm_num)).ne'
          measure_ball_lt_top.ne _
      exact havg ▸ TauCeti.setLAverage_le_uncenteredMaximalFunction _ _ hyB
  have hM2 : ∀ y ∈ Ioo (-1 / 2 : ℝ) 0, (5 / 3 : ℝ≥0∞) ≤
      TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) ((ball (0 : ℝ) 1).indicator w) y :=
    fun y hy ↦ by
      have hyB : y ∈ ball (1 / 4 : ℝ) (3 / 4) := by
        rw [Real.ball_eq_Ioo, mem_Ioo]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hcon : (fun z ↦ ‖(ball (0 : ℝ) 1).indicator w z‖ₑ) =ᵐ[
          volume.restrict (ball (1 / 4 : ℝ) (3 / 4))] w :=
        (ae_restrict_mem measurableSet_ball).mono fun z hz ↦ by
          rw [Real.ball_eq_Ioo, mem_Ioo] at hz
          have hzB : z ∈ ball (0 : ℝ) 1 := by
            rw [Real.ball_eq_Ioo, mem_Ioo]; exact ⟨by linarith, by linarith⟩
          simp [hzB]
      have havg : ⨍⁻ z in ball (1 / 4 : ℝ) (3 / 4),
          ‖(ball (0 : ℝ) 1).indicator w z‖ₑ ∂volume = 5 / 3 := by
        rw [laverage_congr hcon, setLAverage_eq, hwq, Real.volume_ball]
        exact ennreal_eq_of_toReal (by finiteness) (by finiteness)
          (by simp [ENNReal.toReal_div]; norm_num)
      exact havg ▸ TauCeti.setLAverage_le_uncenteredMaximalFunction _ _ hyB
  have hM3 : ∀ y ∈ Ioo (-1 : ℝ) (-1 / 2), (3 / 2 : ℝ≥0∞) ≤
      TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) ((ball (0 : ℝ) 1).indicator w) y :=
    fun y hy ↦ by
      have hyB : y ∈ ball (0 : ℝ) 1 := by
        rw [Real.ball_eq_Ioo, zero_sub, zero_add, mem_Ioo]; exact ⟨hy.1, by linarith [hy.2]⟩
      have hcon : (fun z ↦ ‖(ball (0 : ℝ) 1).indicator w z‖ₑ) =ᵐ[
          volume.restrict (ball (0 : ℝ) 1)] w :=
        (ae_restrict_mem measurableSet_ball).mono fun z hz ↦ by simp [hz]
      have havg : ⨍⁻ z in ball (0 : ℝ) 1, ‖(ball (0 : ℝ) 1).indicator w z‖ₑ ∂volume = 3 / 2 := by
        rw [laverage_congr hcon, setLAverage_eq, ← withDensity_apply _ measurableSet_ball,
          hw01, Real.volume_ball]
        exact ennreal_eq_of_toReal (by finiteness) (by finiteness) (by simp)
      exact havg ▸ TauCeti.setLAverage_le_uncenteredMaximalFunction _ _ hyB
  let M := TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) ((ball (0 : ℝ) 1).indicator w)
  have hsub1 : Ioo (0 : ℝ) 1 ⊆ ball 0 1 := fun z hz ↦ by
    rw [Real.ball_eq_Ioo, mem_Ioo]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hsub2 : Ioo (-1 / 2 : ℝ) 0 ⊆ ball 0 1 := fun z hz ↦ by
    rw [Real.ball_eq_Ioo, mem_Ioo]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hsub3 : Ioo (-1 : ℝ) (-1 / 2) ⊆ ball 0 1 := fun z hz ↦ by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add, mem_Ioo]; exact ⟨hz.1, by linarith [hz.2]⟩
  have hsplit : ∫⁻ y in Ioo (0 : ℝ) 1 ∪ Ioo (-1 / 2 : ℝ) 0 ∪ Ioo (-1 : ℝ) (-1 / 2), M y ∂volume =
      (∫⁻ y in Ioo (0 : ℝ) 1, M y ∂volume) + (∫⁻ y in Ioo (-1 / 2 : ℝ) 0, M y ∂volume) +
        (∫⁻ y in Ioo (-1 : ℝ) (-1 / 2), M y ∂volume) := by
    have hd12 : Disjoint (Ioo (0 : ℝ) 1) (Ioo (-1 / 2 : ℝ) 0) :=
      disjoint_left.mpr fun _ h1 h2 ↦ (not_lt.mpr h1.1.le) h2.2
    have hd13 : Disjoint (Ioo (0 : ℝ) 1) (Ioo (-1 : ℝ) (-1 / 2)) :=
      disjoint_left.mpr fun _ h1 h3 ↦ (not_lt.mpr h1.1.le) (by linarith [h3.2])
    have hd23 : Disjoint (Ioo (-1 / 2 : ℝ) 0) (Ioo (-1 : ℝ) (-1 / 2)) :=
      disjoint_left.mpr fun _ h2 h3 ↦ (not_lt.mpr h2.1.le) h3.2
    rw [lintegral_union measurableSet_Ioo (Disjoint.union_left hd13 hd23),
      lintegral_union measurableSet_Ioo hd12]
  have hI1 : (2 : ℝ≥0∞) ≤ ∫⁻ y in Ioo (0 : ℝ) 1, M y ∂volume :=
    (by rw [setLIntegral_const, Real.volume_Ioo]; norm_num :
      (2 : ℝ≥0∞) = ∫⁻ _ in Ioo (0 : ℝ) 1, (2 : ℝ≥0∞) ∂volume).trans_le
      (setLIntegral_mono_ae' measurableSet_Ioo (.of_forall hM1))
  have hI2 : (5 / 6 : ℝ≥0∞) ≤ ∫⁻ y in Ioo (-1 / 2 : ℝ) 0, M y ∂volume :=
    (by rw [setLIntegral_const, Real.volume_Ioo]
        exact ennreal_eq_of_toReal (by finiteness) (by finiteness)
          (by simp [ENNReal.toReal_div]; norm_num) :
      (5 / 6 : ℝ≥0∞) = ∫⁻ _ in Ioo (-1 / 2 : ℝ) 0, (5 / 3 : ℝ≥0∞) ∂volume).trans_le
      (setLIntegral_mono_ae' measurableSet_Ioo (.of_forall hM2))
  have hI3 : (3 / 4 : ℝ≥0∞) ≤ ∫⁻ y in Ioo (-1 : ℝ) (-1 / 2), M y ∂volume :=
    (by rw [setLIntegral_const, Real.volume_Ioo]
        exact ennreal_eq_of_toReal (by finiteness) (by finiteness)
          (by simp [ENNReal.toReal_div]; norm_num) :
      (3 / 4 : ℝ≥0∞) = ∫⁻ _ in Ioo (-1 : ℝ) (-1 / 2), (3 / 2 : ℝ≥0∞) ∂volume).trans_le
      (setLIntegral_mono_ae' measurableSet_Ioo (.of_forall hM3))
  have hsum_gt : (3 : ℝ≥0∞) < 2 + 5 / 6 + 3 / 4 :=
    (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp (by
      rw [ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_div, ENNReal.toReal_div]
      norm_num)
  have hint_gt3 : 3 < ∫⁻ y in ball (0 : ℝ) 1, M y ∂volume :=
    hsum_gt.trans_le ((add_le_add (add_le_add hI1 hI2) hI3).trans
      (hsplit ▸ lintegral_mono_set (union_subset (union_subset hsub1 hsub2) hsub3)))
  rw [ENNReal.lt_div_iff_mul_lt (.inl (by norm_num)) (.inl (by norm_num)), one_mul]
  exact hint_gt3

/-- Nontrivial negative witness on `ℝ`: there exists an almost-everywhere positive, finite,
measurable weight on `ℝ` that is not a Fujii–Wilson $A_\infty(\mathrm{d}x)$ weight. -/
theorem exists_not_isFujiiWilsonWeight_real :
    ∃ w : ℝ → ℝ≥0∞, AEMeasurable w volume ∧
      (∀ᵐ x ∂(volume : Measure ℝ), 0 < w x ∧ w x < ∞) ∧
      ¬ IsFujiiWilsonWeight (volume : Measure ℝ) w := by
  let w : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp x)
  refine ⟨w, Real.continuous_exp.measurable.ennreal_ofReal.aemeasurable,
    .of_forall fun x ↦ ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos x), ENNReal.ofReal_lt_top⟩, ?_⟩
  intro hw
  obtain ⟨K, hK⟩ := exists_nat_gt (8 * (fujiiWilsonConst (volume : Measure ℝ) w).toReal)
  let r : ℝ := (2 : ℝ) ^ K + 1
  have hr_pos : 0 < r := by positivity
  have hw_ball : (volume.withDensity w) (ball 0 r) ≤ ENNReal.ofReal (Real.exp r) := by
    rw [withDensity_apply _ measurableSet_ball, Real.ball_eq_Ioo, zero_sub, zero_add,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc Real.continuous_exp)
        (.of_forall fun _ ↦ (Real.exp_pos _).le),
      ← intervalIntegral.integral_of_le (by linarith), _root_.integral_exp]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (Real.exp_pos _).le)
  have hint_upper : ∫⁻ y in ball 0 r,
      TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) ((ball 0 r).indicator w) y ∂volume ≤
      fujiiWilsonConst (volume : Measure ℝ) w * ENNReal.ofReal (Real.exp r) :=
    (setLIntegral_uncenteredMaximalFunction_le_fujiiWilsonConst_mul hw.1 0 hr_pos).trans
      (mul_le_mul_right hw_ball _)
  have hexp_diff : ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp r) ≤
      ∫⁻ z in Ioo (r - 1) r, w z ∂volume := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc Real.continuous_exp)
        (.of_forall fun _ ↦ (Real.exp_pos _).le),
      ← intervalIntegral.integral_of_le (by linarith), _root_.integral_exp]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hexp_r1 : Real.exp (r - 1) = Real.exp r * Real.exp (-1) := by
      rw [sub_eq_add_neg, Real.exp_add]
    nlinarith [Real.exp_pos r]
  let J : ℕ → Set ℝ := fun k ↦ Ioo (r - 2 ^ k) (r - 2 ^ (k - 1))
  have hJ_sub : ∀ k ∈ Finset.Icc 1 K, J k ⊆ ball 0 r := fun k hk z hz ↦ by
    rw [Finset.mem_Icc] at hk; rw [Real.ball_eq_Ioo, zero_sub, zero_add, mem_Ioo]
    exact ⟨by linarith [hz.1, pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk.2],
      by linarith [hz.2, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k - 1)]⟩
  have hJ_disj : (Finset.Icc 1 K : Set ℕ).PairwiseDisjoint J := fun k₁ _ k₂ _ hne ↦ by
    rw [Function.onFun, disjoint_left]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · intro z hz1 hz2
      have h1 : (2 : ℝ) ^ k₁ ≤ 2 ^ (k₂ - 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_pred_of_lt hlt)
      dsimp [J] at hz1 hz2; linarith [hz1.1, hz2.2]
    · intro z hz1 hz2
      have h2 : (2 : ℝ) ^ k₂ ≤ 2 ^ (k₁ - 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_pred_of_lt hlt)
      dsimp [J] at hz1 hz2; linarith [hz1.2, hz2.1]
  have hJ_lb : ∀ k ∈ Finset.Icc 1 K, (1 / 8 : ℝ≥0∞) * ENNReal.ofReal (Real.exp r) ≤
      ∫⁻ y in J k, TauCeti.uncenteredMaximalFunction (volume : Measure ℝ)
        ((ball 0 r).indicator w) y ∂volume := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have h2k_le : (2 : ℝ) ^ k ≤ r - 1 := by
      dsimp [r]; linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk.2]
    have hM_pt : ∀ y ∈ J k, ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ * ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp r) ≤
        TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) ((ball 0 r).indicator w) y :=
      fun y hy ↦ by
        let ρ : ℝ := (r - y + 1 / 2) / 2
        let c : ℝ := r - ρ
        have hball_eq : ball c ρ = Ioo (y - 1 / 2) r := by
          rw [Real.ball_eq_Ioo]; congr 1 <;> dsimp [c, ρ] <;> ring
        have h1 : (1 : ℝ) ≤ 2 ^ (k - 1) := one_le_pow₀ (by norm_num)
        have hy_mem : y ∈ ball c ρ := by
          rw [hball_eq, mem_Ioo]; exact ⟨by linarith, by linarith [hy.2]⟩
        have hsub_ball : ball c ρ ⊆ ball 0 r := by
          rw [hball_eq, Real.ball_eq_Ioo, zero_sub, zero_add]
          exact fun z hz ↦ ⟨by linarith [hz.1, hy.1, h2k_le], hz.2⟩
        have hsub_r1 : Ioo (r - 1) r ⊆ ball c ρ := by
          rw [hball_eq]; exact fun z hz ↦ ⟨by linarith [hz.1, hy.2], hz.2⟩
        have hvol_le : volume (ball c ρ) ≤ (2 : ℝ≥0∞) ^ (k + 1) := by
          rw [Real.volume_ball]
          have h2k_ge : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
          have h2ρ_le : 2 * ρ ≤ 2 ^ (k + 1) := by dsimp [ρ]; rw [pow_succ]; linarith [hy.1]
          simpa [ENNReal.ofReal_pow, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h2ρ_le
        have hint_r1 : ∫⁻ z in Ioo (r - 1) r, w z ∂volume ≤
            ∫⁻ z in ball c ρ, ‖(ball 0 r).indicator w z‖ₑ ∂volume :=
          (lintegral_mono_set hsub_r1).trans_eq
            (setLIntegral_congr_fun measurableSet_ball fun z hz ↦ by simp [hsub_ball hz])
        calc ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ * ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp r)
          _ ≤ (volume (ball c ρ))⁻¹ * ∫⁻ z in Ioo (r - 1) r, w z ∂volume := by gcongr
          _ ≤ (volume (ball c ρ))⁻¹ * ∫⁻ z in ball c ρ, ‖(ball 0 r).indicator w z‖ₑ ∂volume := by
              gcongr
          _ = ⨍⁻ z in ball c ρ, ‖(ball 0 r).indicator w z‖ₑ ∂volume := by
              rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
          _ ≤ TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) ((ball 0 r).indicator w) y :=
              TauCeti.setLAverage_le_uncenteredMaximalFunction _ _ hy_mem
    have hvol_Jk : volume (J k) = (2 : ℝ≥0∞) ^ (k - 1) := by
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk.1
      have hpow : (2 : ℝ) ^ k = 2 ^ (k - 1) * 2 := by nth_rw 1 [← hk1]; rw [pow_succ]
      rw [Real.volume_Ioo, show (r - 2 ^ (k - 1)) - (r - 2 ^ k) = 2 ^ (k - 1) by linarith]
      simp [ENNReal.ofReal_pow]
    have hcoef : (1 / 8 : ℝ≥0∞) * ENNReal.ofReal (Real.exp r) =
        (2 : ℝ≥0∞) ^ (k - 1) * (((2 : ℝ≥0∞) ^ (k + 1))⁻¹ *
          ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp r)) := by
      have hk_eq : k + 1 = (k - 1) + 2 := by omega
      have hcancel : (2 : ℝ≥0∞) ^ (k - 1) * ((2 : ℝ≥0∞) ^ (k - 1))⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top (by norm_num))
      have h8 : (1 / 8 : ℝ≥0∞) = ((2 ^ 2 : ℝ≥0∞)⁻¹) * 2⁻¹ :=
        ennreal_eq_of_toReal (by finiteness) (by finiteness) (by simp; norm_num)
      rw [ENNReal.ofReal_mul (by norm_num), hk_eq, pow_add,
        ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero))
          (Or.inl (ENNReal.pow_ne_top (by norm_num))), ofReal_half, h8]
      calc (((2 ^ 2 : ℝ≥0∞)⁻¹ * 2⁻¹) * ENNReal.ofReal (Real.exp r))
        _ = ((2 : ℝ≥0∞) ^ (k - 1) * ((2 : ℝ≥0∞) ^ (k - 1))⁻¹) *
              (((2 ^ 2 : ℝ≥0∞)⁻¹ * 2⁻¹) * ENNReal.ofReal (Real.exp r)) := by rw [hcancel, one_mul]
        _ = _ := by ring
    exact hcoef.trans_le ((by rw [setLIntegral_const, hvol_Jk, mul_comm] :
      (2 : ℝ≥0∞) ^ (k - 1) * (((2 : ℝ≥0∞) ^ (k + 1))⁻¹ *
          ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp r)) =
        ∫⁻ _ in J k, ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ *
          ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp r) ∂volume).trans_le
      (setLIntegral_mono_ae' measurableSet_Ioo (.of_forall hM_pt)))
  have hsum_lower : (K : ℝ≥0∞) * ((1 / 8 : ℝ≥0∞) * ENNReal.ofReal (Real.exp r)) ≤
      ∫⁻ y in ball 0 r, TauCeti.uncenteredMaximalFunction (volume : Measure ℝ)
        ((ball 0 r).indicator w) y ∂volume :=
    calc (K : ℝ≥0∞) * ((1 / 8 : ℝ≥0∞) * ENNReal.ofReal (Real.exp r))
      _ = ∑ _ ∈ Finset.Icc 1 K, (1 / 8 : ℝ≥0∞) * ENNReal.ofReal (Real.exp r) := by
          simp [Nat.card_Icc]
      _ ≤ ∑ k ∈ Finset.Icc 1 K, ∫⁻ y in J k, TauCeti.uncenteredMaximalFunction (volume : Measure ℝ)
            ((ball 0 r).indicator w) y ∂volume := Finset.sum_le_sum hJ_lb
      _ = ∫⁻ y in ⋃ k ∈ Finset.Icc 1 K, J k, TauCeti.uncenteredMaximalFunction (volume : Measure ℝ)
            ((ball 0 r).indicator w) y ∂volume := by
          rw [← lintegral_biUnion_finset hJ_disj (fun _ _ ↦ measurableSet_Ioo)]
      _ ≤ ∫⁻ y in ball 0 r, TauCeti.uncenteredMaximalFunction (volume : Measure ℝ)
            ((ball 0 r).indicator w) y ∂volume := lintegral_mono_set (iUnion₂_subset hJ_sub)
  have hle_real : (K : ℝ≥0∞) * (1 / 8 : ℝ≥0∞) ≤ fujiiWilsonConst (volume : Measure ℝ) w :=
    (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr (Real.exp_pos r)).ne'
      ENNReal.ofReal_ne_top).mp (by rw [mul_assoc]; exact hsum_lower.trans hint_upper)
  have hK_le := ENNReal.toReal_mono hw.2.2.ne hle_real
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    show (1 / 8 : ℝ≥0∞).toReal = 1 / 8 by norm_num] at hK_le
  linarith

end Witnesses

end MeasureTheory
