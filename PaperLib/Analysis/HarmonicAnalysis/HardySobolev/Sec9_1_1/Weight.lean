module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
public import TauCeti.Topology.Algebra.PontryaginDual

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sobolev Weights and Frequency-Side Sobolev Spaces on Locally Compact Abelian Groups

This file defines Sobolev weights `SobolevWeight G` on the Pontryagin dual `PontryaginDual G` of a
locally compact abelian group `G`, the weighted measure
`sobolevMeasure μDual w s = (1 + w ^ 2) ^ (s / 2) • μDual`, and the frequency-side Sobolev Hilbert
space `LCASobolevSpace μDual w s := Lp ℂ 2 (sobolevMeasure μDual w s)`.

## Main definitions

* `MeasureTheory.IsSobolevWeight`: predicate asserting that a function `w : PontryaginDual G → ℝ`
  is continuous, nonnegative, and subadditive up to a positive constant `C_w > 0`:
  `w (χ * χ') ≤ C_w * (w χ + w χ')`.
* `MeasureTheory.SobolevWeight`: bundled Sobolev weight on `G`.
* `MeasureTheory.sobolevFactor`: the positive weight factor `χ ↦ (1 + (w χ) ^ 2) ^ (s / 2)`.
* `MeasureTheory.sobolevMeasure`: the weighted measure on `PontryaginDual G` with density
  `ENNReal.ofReal (sobolevFactor w s χ)`.
* `MeasureTheory.LCASobolevSpace`: `Lp ℂ 2 (sobolevMeasure μDual w s)`, a Hilbert space for every
  `s : ℝ`.

## Main results

* `MeasureTheory.regular_sobolevMeasure`: `(1 + w ^ 2) ^ (s / 2) μDual` is a regular measure on
  `PontryaginDual G` whenever `μDual` is regular.
* `MeasureTheory.dense_compactlySupported_lcaSobolevSpace`: compactly supported continuous
  functions on `PontryaginDual G` are dense in `LCASobolevSpace μDual w s`.
* `MeasureTheory.separableSpace_lcaSobolevSpace`: when `G` is second-countable,
  `LCASobolevSpace μDual w s` is a separable Hilbert space.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace CompactlySupported

namespace MeasureTheory

/-! ### Sobolev weights -/

/-- A bundled Sobolev weight on `G`, i.e., a continuous nonnegative function `PontryaginDual G → ℝ`
that is subadditive up to a positive constant. -/
structure SobolevWeight (G : Type*) [CommGroup G] [TopologicalSpace G] where
  /-- The underlying real-valued weight function on `PontryaginDual G`. -/
  toFun : PontryaginDual G → ℝ
  /-- Continuity of the weight on `PontryaginDual G`. -/
  continuous_toFun : Continuous toFun
  /-- Nonnegativity of the weight at every character. -/
  nonneg' : ∀ χ, 0 ≤ toFun χ
  /-- Subadditivity up to a positive multiplicative constant. -/
  subadditive' : ∃ C : ℝ, 0 < C ∧
    ∀ χ χ' : PontryaginDual G, toFun (χ * χ') ≤ C * (toFun χ + toFun χ')

section SobolevWeight

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- A **Sobolev weight** on a topological abelian group `G` is a continuous function
`w : PontryaginDual G → ℝ` taking nonnegative values and satisfying subadditivity up to a positive
constant: `∃ C > 0, ∀ χ χ', w (χ * χ') ≤ C * (w χ + w χ')`. -/
def IsSobolevWeight (w : PontryaginDual G → ℝ) : Prop :=
  Continuous w ∧ (∀ χ, 0 ≤ w χ) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ χ χ' : PontryaginDual G, w (χ * χ') ≤ C * (w χ + w χ')

namespace SobolevWeight

instance : FunLike (SobolevWeight G) (PontryaginDual G) ℝ where
  coe := toFun
  coe_injective w₁ w₂ h := by
    cases w₁
    cases w₂
    congr

instance : ContinuousMapClass (SobolevWeight G) (PontryaginDual G) ℝ where
  map_continuous := continuous_toFun

@[ext]
theorem ext {w₁ w₂ : SobolevWeight G} (h : ∀ χ, w₁ χ = w₂ χ) : w₁ = w₂ :=
  DFunLike.ext w₁ w₂ h

@[simp]
theorem coe_mk (f : PontryaginDual G → ℝ) (hc : Continuous f) (h0 : ∀ χ, 0 ≤ f χ)
    (hsub : ∃ C : ℝ, 0 < C ∧ ∀ χ χ' : PontryaginDual G, f (χ * χ') ≤ C * (f χ + f χ')) :
    ⇑(SobolevWeight.mk f hc h0 hsub) = f :=
  rfl

theorem continuous (w : SobolevWeight G) : Continuous w :=
  w.continuous_toFun

theorem nonneg (w : SobolevWeight G) (χ : PontryaginDual G) : 0 ≤ w χ :=
  w.nonneg' χ

theorem exists_subadditive (w : SobolevWeight G) :
    ∃ C : ℝ, 0 < C ∧ ∀ χ χ' : PontryaginDual G, w (χ * χ') ≤ C * (w χ + w χ') :=
  w.subadditive'

theorem isSobolevWeight (w : SobolevWeight G) : IsSobolevWeight w :=
  ⟨w.continuous, w.nonneg, w.exists_subadditive⟩

/-- The trivial zero Sobolev weight. -/
def zero : SobolevWeight G where
  toFun := fun _ ↦ 0
  continuous_toFun := continuous_const
  nonneg' _ := le_rfl
  subadditive' := ⟨1, one_pos, fun _ _ ↦ by simp⟩

@[simp]
theorem zero_apply (χ : PontryaginDual G) : (zero : SobolevWeight G) χ = 0 :=
  rfl

/-- Any nonnegative constant defines a Sobolev weight. -/
def const (c : ℝ) (hc : 0 ≤ c) : SobolevWeight G where
  toFun := fun _ ↦ c
  continuous_toFun := continuous_const
  nonneg' _ := hc
  subadditive' := ⟨1, one_pos, fun _ _ ↦ by linarith⟩

@[simp]
theorem const_apply (c : ℝ) (hc : 0 ≤ c) (χ : PontryaginDual G) :
    (const c hc : SobolevWeight G) χ = c :=
  rfl

/-- The pointwise sum of two Sobolev weights is a Sobolev weight. -/
def add (w₁ w₂ : SobolevWeight G) : SobolevWeight G where
  toFun := fun χ ↦ w₁ χ + w₂ χ
  continuous_toFun := w₁.continuous.add w₂.continuous
  nonneg' χ := add_nonneg (w₁.nonneg χ) (w₂.nonneg χ)
  subadditive' := by
    obtain ⟨C₁, hC₁, h₁⟩ := w₁.exists_subadditive
    obtain ⟨C₂, hC₂, h₂⟩ := w₂.exists_subadditive
    refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun χ χ' ↦ ?_⟩
    have h₁' : w₁ (χ * χ') ≤ max C₁ C₂ * (w₁ χ + w₁ χ') :=
      (h₁ χ χ').trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (add_nonneg (w₁.nonneg χ) (w₁.nonneg χ')))
    have h₂' : w₂ (χ * χ') ≤ max C₁ C₂ * (w₂ χ + w₂ χ') :=
      (h₂ χ χ').trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (add_nonneg (w₂.nonneg χ) (w₂.nonneg χ')))
    linarith

@[simp]
theorem add_apply (w₁ w₂ : SobolevWeight G) (χ : PontryaginDual G) :
    (w₁.add w₂) χ = w₁ χ + w₂ χ :=
  rfl

/-- Scaling a Sobolev weight by a nonnegative constant yields a Sobolev weight. -/
def smul (a : ℝ) (ha : 0 ≤ a) (w : SobolevWeight G) : SobolevWeight G where
  toFun := fun χ ↦ a * w χ
  continuous_toFun := continuous_const.mul w.continuous
  nonneg' χ := mul_nonneg ha (w.nonneg χ)
  subadditive' := by
    obtain ⟨C, hC, hsub⟩ := w.exists_subadditive
    refine ⟨C, hC, fun χ χ' ↦ ?_⟩
    calc a * w (χ * χ') ≤ a * (C * (w χ + w χ')) := mul_le_mul_of_nonneg_left (hsub χ χ') ha
      _ = C * (a * w χ + a * w χ') := by ring

@[simp]
theorem smul_apply (a : ℝ) (ha : 0 ≤ a) (w : SobolevWeight G) (χ : PontryaginDual G) :
    (w.smul a ha) χ = a * w χ :=
  rfl

/-- Any continuous homomorphism `φ : PontryaginDual G → ℝ` (turning character multiplication into
addition) induces a Sobolev weight `χ ↦ |φ χ|` with subadditivity constant `1`. -/
def ofContinuousToAddReal (φ : PontryaginDual G → ℝ) (hcont : Continuous φ)
    (hmul : ∀ χ χ', φ (χ * χ') = φ χ + φ χ') : SobolevWeight G where
  toFun := fun χ ↦ |φ χ|
  continuous_toFun := continuous_abs.comp hcont
  nonneg' _ := abs_nonneg _
  subadditive' := ⟨1, one_pos, fun χ χ' ↦ by
    rw [one_mul, hmul]
    exact abs_add_le (φ χ) (φ χ')⟩

@[simp]
theorem ofContinuousToAddReal_apply (φ : PontryaginDual G → ℝ) (hcont : Continuous φ)
    (hmul : ∀ χ χ', φ (χ * χ') = φ χ + φ χ') (χ : PontryaginDual G) :
    ofContinuousToAddReal φ hcont hmul χ = |φ χ| :=
  rfl

end SobolevWeight

end SobolevWeight

/-! ### Sobolev weight factor and weighted measure -/

section SobolevMeasure

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The real-valued Sobolev weight factor `χ ↦ (1 + (w χ) ^ 2) ^ (s / 2)` on `PontryaginDual G`. -/
def sobolevFactor (w : PontryaginDual G → ℝ) (s : ℝ) (χ : PontryaginDual G) : ℝ :=
  (1 + (w χ) ^ 2) ^ (s / 2)

theorem sobolevFactor_def (w : PontryaginDual G → ℝ) (s : ℝ) (χ : PontryaginDual G) :
    sobolevFactor w s χ = (1 + (w χ) ^ 2) ^ (s / 2) := rfl

theorem one_le_one_add_sq (w : PontryaginDual G → ℝ) (χ : PontryaginDual G) :
    1 ≤ 1 + (w χ) ^ 2 :=
  le_add_of_nonneg_right (sq_nonneg _)

theorem one_add_sq_pos (w : PontryaginDual G → ℝ) (χ : PontryaginDual G) :
    0 < 1 + (w χ) ^ 2 :=
  lt_of_lt_of_le zero_lt_one (one_le_one_add_sq w χ)

theorem sobolevFactor_pos (w : PontryaginDual G → ℝ) (s : ℝ) (χ : PontryaginDual G) :
    0 < sobolevFactor w s χ :=
  Real.rpow_pos_of_pos (one_add_sq_pos w χ) (s / 2)

theorem sobolevFactor_nonneg (w : PontryaginDual G → ℝ) (s : ℝ) (χ : PontryaginDual G) :
    0 ≤ sobolevFactor w s χ :=
  (sobolevFactor_pos w s χ).le

theorem sobolevFactor_ne_zero (w : PontryaginDual G → ℝ) (s : ℝ) (χ : PontryaginDual G) :
    sobolevFactor w s χ ≠ 0 :=
  (sobolevFactor_pos w s χ).ne'

@[simp]
theorem sobolevFactor_zero (w : PontryaginDual G → ℝ) (χ : PontryaginDual G) :
    sobolevFactor w 0 χ = 1 := by
  simp [sobolevFactor]

theorem sobolevFactor_add (w : PontryaginDual G → ℝ) (s t : ℝ) (χ : PontryaginDual G) :
    sobolevFactor w (s + t) χ = sobolevFactor w s χ * sobolevFactor w t χ := by
  simp only [sobolevFactor, add_div]
  exact Real.rpow_add (one_add_sq_pos w χ) (s / 2) (t / 2)

theorem sobolevFactor_mul_neg (w : PontryaginDual G → ℝ) (s : ℝ) (χ : PontryaginDual G) :
    sobolevFactor w s χ * sobolevFactor w (-s) χ = 1 := by
  rw [← sobolevFactor_add, add_neg_cancel, sobolevFactor_zero]

theorem sobolevFactor_neg (w : PontryaginDual G → ℝ) (s : ℝ) (χ : PontryaginDual G) :
    sobolevFactor w (-s) χ = (sobolevFactor w s χ)⁻¹ :=
  eq_inv_of_mul_eq_one_right (sobolevFactor_mul_neg w s χ)

theorem sobolevFactor_sq (w : PontryaginDual G → ℝ) (s : ℝ) (χ : PontryaginDual G) :
    (sobolevFactor w (s / 2) χ) ^ 2 = sobolevFactor w s χ := by
  rw [sq, ← sobolevFactor_add, add_halves]

theorem sobolevFactor_mono (w : PontryaginDual G → ℝ) {s s' : ℝ} (h : s ≤ s')
    (χ : PontryaginDual G) :
    sobolevFactor w s χ ≤ sobolevFactor w s' χ :=
  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_sq w χ) (by linarith)

theorem one_le_sobolevFactor (w : PontryaginDual G → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (χ : PontryaginDual G) :
    1 ≤ sobolevFactor w s χ := by
  simpa only [sobolevFactor_zero] using sobolevFactor_mono w hs χ

theorem continuous_sobolevFactor {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ) :
    Continuous (sobolevFactor w s) :=
  (continuous_const.add (hw.pow 2)).rpow_const fun χ ↦ Or.inl (one_add_sq_pos w χ).ne'

theorem continuous_ofReal_sobolevFactor {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ) :
    Continuous (fun χ ↦ ENNReal.ofReal (sobolevFactor w s χ)) :=
  ENNReal.continuous_ofReal.comp (continuous_sobolevFactor hw s)

theorem measurable_sobolevFactor [MeasurableSpace (PontryaginDual G)]
    [OpensMeasurableSpace (PontryaginDual G)] {w : PontryaginDual G → ℝ} (hw : Continuous w)
    (s : ℝ) :
    Measurable (sobolevFactor w s) :=
  (continuous_sobolevFactor hw s).measurable

theorem measurable_ofReal_sobolevFactor [MeasurableSpace (PontryaginDual G)]
    [OpensMeasurableSpace (PontryaginDual G)] {w : PontryaginDual G → ℝ} (hw : Continuous w)
    (s : ℝ) :
    Measurable (fun χ ↦ ENNReal.ofReal (sobolevFactor w s χ)) :=
  (continuous_ofReal_sobolevFactor hw s).measurable

/-- The Sobolev weighted measure `(1 + w ^ 2) ^ (s / 2) • μDual` on `PontryaginDual G`. -/
def sobolevMeasure [MeasurableSpace (PontryaginDual G)]
    (μDual : Measure (PontryaginDual G)) (w : PontryaginDual G → ℝ) (s : ℝ) :
    Measure (PontryaginDual G) :=
  μDual.withDensity fun χ ↦ ENNReal.ofReal (sobolevFactor w s χ)

@[simp]
theorem sobolevMeasure_zero [MeasurableSpace (PontryaginDual G)]
    (μDual : Measure (PontryaginDual G)) (w : PontryaginDual G → ℝ) :
    sobolevMeasure μDual w 0 = μDual := by
  simp [sobolevMeasure]

theorem sobolevMeasure_mono [MeasurableSpace (PontryaginDual G)]
    (μDual : Measure (PontryaginDual G)) (w : PontryaginDual G → ℝ) {s s' : ℝ} (h : s ≤ s') :
    sobolevMeasure μDual w s ≤ sobolevMeasure μDual w s' :=
  withDensity_mono <| Filter.Eventually.of_forall fun χ ↦
    ENNReal.ofReal_le_ofReal (sobolevFactor_mono w h χ)

theorem le_sobolevMeasure [MeasurableSpace (PontryaginDual G)]
    (μDual : Measure (PontryaginDual G)) (w : PontryaginDual G → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    μDual ≤ sobolevMeasure μDual w s := by
  simpa only [sobolevMeasure_zero] using sobolevMeasure_mono μDual w hs

theorem ae_sobolevMeasure_iff [MeasurableSpace (PontryaginDual G)]
    [OpensMeasurableSpace (PontryaginDual G)] (μDual : Measure (PontryaginDual G))
    {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ) {p : PontryaginDual G → Prop} :
    (∀ᵐ χ ∂sobolevMeasure μDual w s, p χ) ↔ ∀ᵐ χ ∂μDual, p χ := by
  rw [sobolevMeasure, ae_withDensity_iff (measurable_ofReal_sobolevFactor hw s)]
  refine Filter.eventually_congr (.of_forall fun χ ↦ ?_)
  have hne : ENNReal.ofReal (sobolevFactor w s χ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sobolevFactor_pos w s χ)).ne'
  simp [hne]

theorem sobolevMeasure_absolutelyContinuous [MeasurableSpace (PontryaginDual G)]
    (μDual : Measure (PontryaginDual G)) (w : PontryaginDual G → ℝ) (s : ℝ) :
    sobolevMeasure μDual w s ≪ μDual :=
  withDensity_absolutelyContinuous _ _

theorem absolutelyContinuous_sobolevMeasure [MeasurableSpace (PontryaginDual G)]
    [OpensMeasurableSpace (PontryaginDual G)] (μDual : Measure (PontryaginDual G))
    {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ) :
    μDual ≪ sobolevMeasure μDual w s := by
  refine Measure.AbsolutelyContinuous.mk fun A _ hA ↦ ?_
  have hzero : ∀ᵐ χ ∂sobolevMeasure μDual w s, χ ∉ A := by
    rw [ae_iff]
    simpa using hA
  rw [ae_sobolevMeasure_iff μDual hw s, ae_iff] at hzero
  simpa using hzero

/-- A continuous strictly positive density times a finite-on-compacts measure is finite on
compacts. -/
theorem isFiniteMeasureOnCompacts_sobolevMeasure [MeasurableSpace (PontryaginDual G)]
    [BorelSpace (PontryaginDual G)] (μDual : Measure (PontryaginDual G))
    [IsFiniteMeasureOnCompacts μDual] {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ) :
    IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s) := by
  refine ⟨fun K hK ↦ ?_⟩
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  rw [sobolevMeasure, withDensity_apply _ hK_meas]
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuous_sobolevFactor hw s).continuousOn
  have hbound : ∫⁻ χ in K, ENNReal.ofReal (sobolevFactor w s χ) ∂μDual ≤
      ∫⁻ _ in K, ENNReal.ofReal M ∂μDual := by
    refine setLIntegral_mono_ae measurable_const.aemeasurable
      (.of_forall fun χ hχ ↦ ENNReal.ofReal_le_ofReal ?_)
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM χ hχ)
  refine hbound.trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

theorem isLocallyFiniteMeasure_sobolevMeasure [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    (μDual : Measure (PontryaginDual G)) [IsFiniteMeasureOnCompacts μDual]
    {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ) :
    IsLocallyFiniteMeasure (sobolevMeasure μDual w s) := by
  have _ : IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s) :=
    isFiniteMeasureOnCompacts_sobolevMeasure μDual hw s
  infer_instance

private theorem exists_lt_add_ennreal {r a b : ℝ≥0∞} (h : r < a + b) :
    ∃ x y : ℝ≥0∞, (x < a ∨ (a = 0 ∧ x = 0)) ∧ (y < b ∨ (b = 0 ∧ y = 0)) ∧ r < x + y := by
  by_cases ha : a = 0
  · rw [ha, zero_add] at h
    obtain ⟨y, hry, hyb⟩ := exists_between h
    exact ⟨0, y, Or.inr ⟨ha, rfl⟩, Or.inl hyb, by simpa using hry⟩
  · by_cases hb : b = 0
    · rw [hb, add_zero] at h
      obtain ⟨x, hrx, hxa⟩ := exists_between h
      exact ⟨x, 0, Or.inl hxa, Or.inr ⟨hb, rfl⟩, by simpa using hrx⟩
    · rcases eq_or_ne a ⊤ with rfl | ha_top
      · have hr_top : r ≠ ⊤ := h.ne_top
        exact ⟨r + 1, 0, Or.inl (ENNReal.add_lt_top.mpr ⟨h.lt_top, ENNReal.one_lt_top⟩),
          Or.inl (pos_iff_ne_zero.mpr hb), by
            rw [add_zero]
            exact ENNReal.lt_add_right hr_top one_ne_zero⟩
      · rcases eq_or_ne b ⊤ with rfl | hb_top
        · have hr_top : r ≠ ⊤ := h.ne_top
          exact ⟨0, r + 1, Or.inl (pos_iff_ne_zero.mpr ha),
            Or.inl (ENNReal.add_lt_top.mpr ⟨h.lt_top, ENNReal.one_lt_top⟩), by
              rw [zero_add]
              exact ENNReal.lt_add_right hr_top one_ne_zero⟩
        · have hdiff : 0 < (a + b) - r := tsub_pos_iff_lt.mpr h
          set ε : ℝ≥0∞ := min (min a b) (((a + b) - r) / 3)
          have hε_pos : 0 < ε :=
            lt_min (lt_min (pos_iff_ne_zero.mpr ha) (pos_iff_ne_zero.mpr hb))
              (ENNReal.div_pos hdiff.ne' (by norm_num))
          have hε_le_a : ε ≤ a := (min_le_left _ _).trans (min_le_left _ _)
          have hε_le_b : ε ≤ b := (min_le_left _ _).trans (min_le_right _ _)
          have hε_le_d : ε ≤ ((a + b) - r) / 3 := min_le_right _ _
          have hε_top : ε ≠ ⊤ := ne_top_of_le_ne_top ha_top hε_le_a
          refine ⟨a - ε, b - ε, Or.inl (ENNReal.sub_lt_self ha_top ha hε_pos.ne'),
            Or.inl (ENNReal.sub_lt_self hb_top hb hε_pos.ne'), ?_⟩
          have hr_top : r ≠ ⊤ := h.ne_top
          have hsum_top : a + b ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ha_top, hb_top⟩
          have hreal : r.toReal < (a - ε).toReal + (b - ε).toReal := by
            rw [ENNReal.toReal_sub_of_le hε_le_a ha_top,
              ENNReal.toReal_sub_of_le hε_le_b hb_top]
            have h1 : ε.toReal ≤ (((a + b) - r) / 3).toReal :=
              ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.sub_ne_top hsum_top) (by norm_num))
                hε_le_d
            rw [ENNReal.toReal_div, ENNReal.toReal_sub_of_le h.le hsum_top,
              ENNReal.toReal_add ha_top hb_top] at h1
            have hlt_r : r.toReal < a.toReal + b.toReal := by
              rw [← ENNReal.toReal_add ha_top hb_top]
              exact (ENNReal.toReal_lt_toReal hr_top hsum_top).mpr h
            have h3 : (3 : ℝ≥0∞).toReal = 3 := by norm_num
            rw [h3] at h1
            linarith
          have hx_top : a - ε ≠ ⊤ := ENNReal.sub_ne_top ha_top
          have hy_top : b - ε ≠ ⊤ := ENNReal.sub_ne_top hb_top
          rw [← ENNReal.toReal_add hx_top hy_top] at hreal
          exact (ENNReal.toReal_lt_toReal hr_top (ENNReal.add_ne_top.mpr ⟨hx_top, hy_top⟩)).mp hreal

/-- **Regularity of the weighted Sobolev measure** (Lemma 9.1.1.2): for any regular measure `μDual`
on `PontryaginDual G` and continuous `w : PontryaginDual G → ℝ`, the weighted measure
`(1 + w ^ 2) ^ (s / 2) μDual` is regular for every `s : ℝ`. -/
theorem regular_sobolevMeasure [MeasurableSpace (PontryaginDual G)]
    [BorelSpace (PontryaginDual G)] (μDual : Measure (PontryaginDual G)) [μDual.Regular]
    {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ) :
    (sobolevMeasure μDual w s).Regular := by
  have _ : IsFiniteMeasureOnCompacts (sobolevMeasure μDual w s) :=
    isFiniteMeasureOnCompacts_sobolevMeasure μDual hw s
  set f : PontryaginDual G → ℝ≥0∞ := fun χ ↦ ENNReal.ofReal (sobolevFactor w s χ)
  have hf_meas : Measurable f := measurable_ofReal_sobolevFactor hw s
  have hf_cont : Continuous f := continuous_ofReal_sobolevFactor hw s
  -- Step 1: Outer regularity via dyadic level sets of the continuous positive density `f`.
  have _ : (sobolevMeasure μDual w s).OuterRegular := by
    refine ⟨fun A hA r hr ↦ ?_⟩
    have hA_lt_top : sobolevMeasure μDual w s A < ⊤ := hr.trans_le le_top
    obtain ⟨δ, hδ_pos, hδ_sum⟩ :=
      ENNReal.exists_pos_sum_of_countable' (tsub_pos_iff_lt.mpr hr).ne' ℤ
    let V : ℤ → Set (PontryaginDual G) := fun k ↦
      {χ | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ f χ ∧ f χ < ENNReal.ofReal ((2 : ℝ) ^ (k + 1))}
    let W : ℤ → Set (PontryaginDual G) := fun k ↦
      {χ | f χ < ENNReal.ofReal ((2 : ℝ) ^ (k + 1))}
    have hW_open : ∀ k : ℤ, IsOpen (W k) := fun k ↦ isOpen_lt hf_cont continuous_const
    have hV_meas : ∀ k : ℤ, MeasurableSet (V k) := fun k ↦
      (measurableSet_le measurable_const hf_meas).inter
        (measurableSet_lt hf_meas measurable_const)
    have hV_sub_W : ∀ k : ℤ, V k ⊆ W k := fun k _ hχ ↦ hχ.2
    have hcover : Set.univ ⊆ ⋃ k : ℤ, V k := by
      intro χ _
      have hpos : 0 < sobolevFactor w s χ := sobolevFactor_pos w s χ
      let k : ℤ := ⌊Real.logb 2 (sobolevFactor w s χ)⌋
      refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩
      · refine ENNReal.ofReal_le_ofReal ?_
        have hle : (k : ℝ) ≤ Real.logb 2 (sobolevFactor w s χ) := Int.floor_le _
        calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_intCast 2 k).symm
          _ ≤ (2 : ℝ) ^ (Real.logb 2 (sobolevFactor w s χ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
          _ = sobolevFactor w s χ := Real.rpow_logb (by norm_num) (by norm_num) hpos
      · refine (ENNReal.ofReal_lt_ofReal_iff (zpow_pos (by norm_num) _)).mpr ?_
        have hlt : Real.logb 2 (sobolevFactor w s χ) < (k : ℝ) + 1 := Int.lt_floor_add_one _
        calc sobolevFactor w s χ = (2 : ℝ) ^ (Real.logb 2 (sobolevFactor w s χ)) :=
              (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
          _ < (2 : ℝ) ^ ((k : ℝ) + 1) :=
              Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
          _ = (2 : ℝ) ^ (k + 1) := by
              rw [← Real.rpow_intCast (2 : ℝ) (k + 1)]
              push_cast
              rfl
    have hA_eq : A = ⋃ k : ℤ, A ∩ V k := by
      ext χ
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun hχ ↦ let ⟨k, hk⟩ := Set.mem_iUnion.mp (hcover (Set.mem_univ χ)); ⟨k, hχ, hk⟩,
        fun ⟨_, hχ, _⟩ ↦ hχ⟩
    have hμ_fin : ∀ k : ℤ, μDual (A ∩ V k) < ⊤ := by
      intro k
      have hpos : ENNReal.ofReal ((2 : ℝ) ^ k) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (zpow_pos (by norm_num) k)).ne'
      have hmul : ENNReal.ofReal ((2 : ℝ) ^ k) * μDual (A ∩ V k) ≤
          sobolevMeasure μDual w s (A ∩ V k) := by
        rw [sobolevMeasure, withDensity_apply _ (hA.inter (hV_meas k)), ← setLIntegral_const]
        exact setLIntegral_mono_ae hf_meas.aemeasurable (.of_forall fun χ hχ ↦ hχ.2.1)
      have hlt : ENNReal.ofReal ((2 : ℝ) ^ k) * μDual (A ∩ V k) < ⊤ :=
        hmul.trans_lt ((measure_mono Set.inter_subset_left).trans_lt hA_lt_top)
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hpos] at hlt
      exact lt_irrefl ⊤ hlt
    have hexU : ∀ k : ℤ, ∃ U : Set (PontryaginDual G),
        A ∩ V k ⊆ U ∧ IsOpen U ∧ U ⊆ W k ∧
          sobolevMeasure μDual w s (U \ (A ∩ V k)) ≤ δ k := by
      intro k
      have hε_pos : δ k / ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) ≠ 0 :=
        ENNReal.div_ne_zero.mpr ⟨(hδ_pos k).ne', ENNReal.ofReal_ne_top⟩
      obtain ⟨U₀, hU₀_sub, hU₀_open, hU₀_lt⟩ :=
        (A ∩ V k).exists_isOpen_lt_add (hμ_fin k).ne hε_pos
      refine ⟨U₀ ∩ W k, Set.subset_inter hU₀_sub (Set.inter_subset_right.trans (hV_sub_W k)),
        hU₀_open.inter (hW_open k), Set.inter_subset_right, ?_⟩
      have hdiff_meas : MeasurableSet ((U₀ ∩ W k) \ (A ∩ V k)) :=
        (hU₀_open.inter (hW_open k)).measurableSet.diff (hA.inter (hV_meas k))
      rw [sobolevMeasure, withDensity_apply _ hdiff_meas]
      have hbound : ∫⁻ χ in (U₀ ∩ W k) \ (A ∩ V k), f χ ∂μDual ≤
          ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * μDual ((U₀ ∩ W k) \ (A ∩ V k)) := by
        rw [← setLIntegral_const]
        exact setLIntegral_mono_ae measurable_const.aemeasurable (.of_forall fun χ hχ ↦ hχ.1.2.le)
      have hdiff_le :
          μDual ((U₀ ∩ W k) \ (A ∩ V k)) ≤ δ k / ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) := by
        have h1 : μDual ((U₀ ∩ W k) \ (A ∩ V k)) ≤ μDual (U₀ \ (A ∩ V k)) :=
          measure_mono (Set.sdiff_subset_sdiff_left Set.inter_subset_left)
        refine h1.trans ?_
        rw [measure_sdiff hU₀_sub (hA.inter (hV_meas k)).nullMeasurableSet (hμ_fin k).ne]
        exact tsub_le_iff_left.mpr hU₀_lt.le
      refine hbound.trans ?_
      refine (mul_le_mul_right hdiff_le _).trans ?_
      rw [ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (zpow_pos (by norm_num) _)).ne'
        ENNReal.ofReal_ne_top]
    choose U hU_sub hU_open _ hU_diff using hexU
    refine ⟨⋃ k : ℤ, U k, ?_, isOpen_iUnion hU_open, ?_⟩
    · rw [hA_eq]
      exact Set.iUnion_mono hU_sub
    · have hmeas_eq : sobolevMeasure μDual w s (⋃ k : ℤ, U k) ≤
          sobolevMeasure μDual w s A + ∑' k : ℤ, δ k := by
        have hsub_u : (⋃ k : ℤ, U k) ⊆ A ∪ ⋃ k : ℤ, (U k \ (A ∩ V k)) := by
          intro χ hχ
          rcases Set.mem_iUnion.mp hχ with ⟨k, hk⟩
          by_cases hχA : χ ∈ A
          · exact Or.inl hχA
          · exact Or.inr (Set.mem_iUnion.mpr ⟨k, hk, fun h ↦ hχA h.1⟩)
        calc sobolevMeasure μDual w s (⋃ k : ℤ, U k)
            ≤ sobolevMeasure μDual w s (A ∪ ⋃ k : ℤ, (U k \ (A ∩ V k))) := measure_mono hsub_u
          _ ≤ sobolevMeasure μDual w s A +
                sobolevMeasure μDual w s (⋃ k : ℤ, (U k \ (A ∩ V k))) := measure_union_le _ _
          _ ≤ sobolevMeasure μDual w s A +
                ∑' k : ℤ, sobolevMeasure μDual w s (U k \ (A ∩ V k)) :=
              add_le_add_right (measure_iUnion_le _) _
          _ ≤ sobolevMeasure μDual w s A + ∑' k : ℤ, δ k :=
              add_le_add_right (tsum_le_tsum hU_diff) _
      refine hmeas_eq.trans_lt ?_
      exact (ENNReal.add_lt_add_left hA_lt_top.ne hδ_sum).trans_eq (add_tsub_cancel_of_le hr.le)
  -- Step 2: Inner regularity on open sets via open-superlevel dyadic step functions.
  refine ⟨fun U hU r hr ↦ ?_⟩
  rw [sobolevMeasure, withDensity_apply _ hU.measurableSet] at hr
  let step : ℕ → PontryaginDual G → ℝ≥0∞ := fun n χ ↦
    ∑ k ∈ Finset.range (n * 2 ^ n),
      (1 / (2 : ℝ≥0∞) ^ n) *
        ({χ : PontryaginDual G |
          ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < f χ}).indicator 1 χ
  have hstep_card : ∀ n χ,
      step n χ =
        (((Finset.range (n * 2 ^ n)).filter fun k ↦
            ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < f χ).card : ℝ≥0∞) /
          (2 : ℝ≥0∞) ^ n := by
    intro n χ
    classical
    simp only [step]
    rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm, one_mul, div_eq_mul_inv]
    congr 1
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Set.indicator_apply]
    simp only [Set.mem_ofPred_eq, Pi.one_apply, Nat.cast_one]
  have hstep_le : ∀ n χ, step n χ ≤ f χ := by
    intro n χ
    classical
    rw [hstep_card n χ]
    set S := (Finset.range (n * 2 ^ n)).filter fun k ↦
      ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < f χ
    by_cases hS : S.Nonempty
    · obtain ⟨k, hkS, hkmax⟩ := S.exists_max_image id hS
      have hcard : S.card ≤ k + 1 := by
        have hsub : S ⊆ Finset.range (k + 1) := fun j hj ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hkmax j hj))
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range (k + 1))
      exact (ENNReal.div_le_div_right (Nat.cast_le.mpr hcard) _).trans
        (Finset.mem_filter.mp hkS).2.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp
  have hstep_meas : ∀ n, Measurable (step n) := fun n ↦
    Finset.measurable_sum _ fun _ _ ↦
      measurable_const.mul
        (measurable_const.indicator (isOpen_lt continuous_const hf_cont).measurableSet)
  have hstep_mono : Monotone step := by
    intro m n hmn χ
    classical
    rw [hstep_card m χ, hstep_card n χ]
    set cm : ℝ≥0∞ := (2 : ℝ≥0∞) ^ m
    set cn : ℝ≥0∞ := (2 : ℝ≥0∞) ^ n
    set Sm := (Finset.range (m * 2 ^ m)).filter fun k ↦ ((k + 1 : ℕ) : ℝ≥0∞) / cm < f χ
    set Sn := (Finset.range (n * 2 ^ n)).filter fun j ↦ ((j + 1 : ℕ) : ℝ≥0∞) / cn < f χ
    by_cases hSm : Sm.Nonempty
    · obtain ⟨k, hkSm, hkmax⟩ := Sm.exists_max_image id hSm
      have hk_range : k < m * 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hkSm).1
      have hk_lt : ((k + 1 : ℕ) : ℝ≥0∞) / cm < f χ := (Finset.mem_filter.mp hkSm).2
      have hcard_m : Sm.card ≤ k + 1 := by
        have hsub : Sm ⊆ Finset.range (k + 1) := fun j hj ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hkmax j hj))
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range (k + 1))
      set d := n - m
      have hmn_eq : m + d = n := Nat.add_sub_of_le hmn
      have hpow_eq : 2 ^ m * 2 ^ d = 2 ^ n := by rw [← pow_add, hmn_eq]
      have hcn_eq : cn = cm * (2 : ℝ≥0∞) ^ d := by simp only [cm, cn, ← pow_add, hmn_eq]
      have h2d_ne0 : ((2 : ℝ≥0∞) ^ d) ≠ 0 := pow_ne_zero d (by norm_num)
      have h2d_top : ((2 : ℝ≥0∞) ^ d) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
      have hsub_n : Finset.range ((k + 1) * 2 ^ d) ⊆ Sn := by
        intro j hj
        have hj_lt : j < (k + 1) * 2 ^ d := Finset.mem_range.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · calc j < (k + 1) * 2 ^ d := hj_lt
            _ ≤ (m * 2 ^ m) * 2 ^ d := Nat.mul_le_mul_right _ hk_range
            _ = m * (2 ^ m * 2 ^ d) := mul_assoc _ _ _
            _ = m * 2 ^ n := by rw [hpow_eq]
            _ ≤ n * 2 ^ n := Nat.mul_le_mul_right _ hmn
        · have hj1_le : j + 1 ≤ (k + 1) * 2 ^ d := hj_lt
          calc ((j + 1 : ℕ) : ℝ≥0∞) / cn
              ≤ (((k + 1) * 2 ^ d : ℕ) : ℝ≥0∞) / cn :=
                ENNReal.div_le_div_right (Nat.cast_le.mpr hj1_le) cn
            _ = (((k + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ d) / (cm * (2 : ℝ≥0∞) ^ d) := by
                rw [hcn_eq]; push_cast; rfl
            _ = ((k + 1 : ℕ) : ℝ≥0∞) / cm := ENNReal.mul_div_mul_right _ _ h2d_ne0 h2d_top
            _ < f χ := hk_lt
      have hcard_n : (k + 1) * 2 ^ d ≤ Sn.card := by
        simpa [Finset.card_range] using Finset.card_le_card hsub_n
      calc (Sm.card : ℝ≥0∞) / cm
          ≤ ((k + 1 : ℕ) : ℝ≥0∞) / cm := ENNReal.div_le_div_right (Nat.cast_le.mpr hcard_m) cm
        _ = (((k + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ d) / (cm * (2 : ℝ≥0∞) ^ d) :=
            (ENNReal.mul_div_mul_right _ _ h2d_ne0 h2d_top).symm
        _ = (((k + 1) * 2 ^ d : ℕ) : ℝ≥0∞) / cn := by rw [hcn_eq]; push_cast; rfl
        _ ≤ (Sn.card : ℝ≥0∞) / cn := ENNReal.div_le_div_right (Nat.cast_le.mpr hcard_n) cn
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSm]
      simp
  have hstep_iSup : ∀ χ, ⨆ n, step n χ = f χ := by
    intro χ
    refine le_antisymm (iSup_le fun n ↦ hstep_le n χ) (le_of_forall_lt fun a ha ↦ ?_)
    have hf_fin : f χ ≠ ⊤ := ENNReal.ofReal_ne_top
    have ha_fin : a ≠ ⊤ := (ha.trans_le le_top).ne
    have hlt_real : a.toReal < sobolevFactor w s χ := by
      have h1 := (ENNReal.toReal_lt_toReal ha_fin hf_fin).mpr ha
      rwa [ENNReal.toReal_ofReal (sobolevFactor_nonneg w s χ)] at h1
    set ε : ℝ := sobolevFactor w s χ - a.toReal
    have hε : 0 < ε := sub_pos.mpr hlt_real
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt (sobolevFactor w s χ)
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (1 / ε)
    set n : ℕ := max n₁ n₂ + 1
    have hn_gt_f : sobolevFactor w s χ < (n : ℝ) :=
      hn₁.trans (by exact_mod_cast Nat.lt_succ_of_le (le_max_left n₁ n₂))
    have h2n_gt : 1 / ε < (2 : ℝ) ^ n := by
      have h1 : (n₂ : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_succ_of_le (le_max_right n₁ n₂)
      have h2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      exact hn₂.trans (h1.trans h2)
    have hinv_lt : (1 : ℝ) / (2 : ℝ) ^ n < ε := by
      rw [div_lt_iff₀ (pow_pos (by norm_num) n)]
      have := (div_lt_iff₀ hε).mp h2n_gt
      linarith
    set k : ℕ := Nat.floor (a.toReal * (2 : ℝ) ^ n) + 1
    have hk_gt : a.toReal < (k : ℝ) / (2 : ℝ) ^ n := by
      rw [lt_div_iff₀ (pow_pos (by norm_num) n)]
      dsimp [k]
      push_cast
      exact Nat.lt_floor_add_one (a.toReal * (2 : ℝ) ^ n)
    have hk_lt_f : (k : ℝ) / (2 : ℝ) ^ n < sobolevFactor w s χ := by
      have hfl : (Nat.floor (a.toReal * (2 : ℝ) ^ n) : ℝ) ≤ a.toReal * (2 : ℝ) ^ n :=
        Nat.floor_le (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (by norm_num) n))
      have hk_le : (k : ℝ) ≤ a.toReal * (2 : ℝ) ^ n + 1 := by
        dsimp [k]; push_cast; linarith
      calc (k : ℝ) / (2 : ℝ) ^ n
          ≤ (a.toReal * (2 : ℝ) ^ n + 1) / (2 : ℝ) ^ n :=
            div_le_div_of_nonneg_right hk_le (pow_nonneg (by norm_num) n)
        _ = a.toReal + 1 / (2 : ℝ) ^ n := by
            rw [add_div, mul_div_cancel_right₀ _ (pow_ne_zero n (by norm_num))]
        _ < a.toReal + ε := add_lt_add_right hinv_lt _
        _ = sobolevFactor w s χ := by ring
    have hk_le_N : k ≤ n * 2 ^ n := by
      have h1 : (k : ℝ) < (n * 2 ^ n : ℝ) := by
        calc (k : ℝ) = ((k : ℝ) / (2 : ℝ) ^ n) * (2 : ℝ) ^ n := by
              rw [div_mul_cancel₀ _ (pow_ne_zero n (by norm_num))]
          _ < (n : ℝ) * (2 : ℝ) ^ n :=
              mul_lt_mul_of_pos_right (hk_lt_f.trans hn_gt_f) (pow_pos (by norm_num) n)
      exact_mod_cast h1.le
    refine lt_iSup_iff.mpr ⟨n, ?_⟩
    classical
    rw [hstep_card n χ]
    set Sn := (Finset.range (n * 2 ^ n)).filter fun j ↦
      ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < f χ
    have hsub : Finset.range k ⊆ Sn := by
      intro j hj
      have hj_lt : j < k := Finset.mem_range.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hj_lt.trans_le hk_le_N), ?_⟩
      have hdiv_real : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n < sobolevFactor w s χ :=
        (div_le_div_of_nonneg_right (by exact_mod_cast hj_lt)
          (pow_nonneg (by norm_num) n)).trans_lt hk_lt_f
      have hcast : ((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n =
          ENNReal.ofReal (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
        rw [ENNReal.ofReal_div_of_pos (pow_pos (by norm_num) n), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      rw [hcast]
      exact (ENNReal.ofReal_lt_ofReal_iff (sobolevFactor_pos w s χ)).mpr hdiv_real
    have hcard_ge : k ≤ Sn.card := by
      simpa [Finset.card_range] using Finset.card_le_card hsub
    have ha_lt_k : a < (k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n := by
      rw [← ENNReal.ofReal_toReal ha_fin]
      have hcast : (k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n = ENNReal.ofReal ((k : ℝ) / (2 : ℝ) ^ n) := by
        rw [ENNReal.ofReal_div_of_pos (pow_pos (by norm_num) n), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      rw [hcast]
      exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (by exact_mod_cast Nat.succ_pos _)
        (pow_pos (by norm_num) n))).mpr hk_gt
    exact ha_lt_k.trans_le (ENNReal.div_le_div_right (Nat.cast_le.mpr hcard_ge) _)
  have hlint_eq : ∫⁻ χ in U, f χ ∂μDual = ⨆ n, ∫⁻ χ in U, step n χ ∂μDual := by
    rw [← lintegral_iSup hstep_meas hstep_mono]
    congr 1
    funext χ
    exact (hstep_iSup χ).symm
  rw [hlint_eq] at hr
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hr
  let O : ℕ → Set (PontryaginDual G) := fun k ↦
    U ∩ {χ : PontryaginDual G | ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < f χ}
  have hO_open : ∀ k, IsOpen (O k) := fun k ↦ hU.inter (isOpen_lt continuous_const hf_cont)
  have hstep_sum : ∫⁻ χ in U, step n χ ∂μDual =
      ∑ k ∈ Finset.range (n * 2 ^ n), (1 / (2 : ℝ≥0∞) ^ n) * μDual (O k) := by
    have hterm_meas : ∀ k ∈ Finset.range (n * 2 ^ n),
        Measurable fun χ : PontryaginDual G ↦
          (1 / (2 : ℝ≥0∞) ^ n) *
            ({χ : PontryaginDual G |
              ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < f χ}).indicator 1 χ := fun k _ ↦
      measurable_const.mul (measurable_const.indicator
        (isOpen_lt continuous_const hf_cont).measurableSet)
    calc ∫⁻ χ in U, step n χ ∂μDual
        = ∑ k ∈ Finset.range (n * 2 ^ n),
            ∫⁻ χ in U, (1 / (2 : ℝ≥0∞) ^ n) *
              ({χ : PontryaginDual G |
                ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < f χ}).indicator 1 χ ∂μDual :=
          lintegral_finsetSum _ hterm_meas
      _ = ∑ k ∈ Finset.range (n * 2 ^ n), (1 / (2 : ℝ≥0∞) ^ n) * μDual (O k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hOpen : MeasurableSet
              {χ : PontryaginDual G | ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < f χ} :=
            (isOpen_lt continuous_const hf_cont).measurableSet
          rw [lintegral_const_mul _ (measurable_one.indicator hOpen),
            lintegral_indicator hOpen]
          simp_rw [Pi.one_apply]
          rw [setLIntegral_const, one_mul, Measure.restrict_apply hOpen, Set.inter_comm]
  rw [hstep_sum] at hn
  have hex_fin : ∀ (t : Finset ℕ) (r' : ℝ≥0∞),
      r' < ∑ k ∈ t, (1 / (2 : ℝ≥0∞) ^ n) * μDual (O k) →
      ∃ K : ℕ → Set (PontryaginDual G),
        (∀ k ∈ t, K k ⊆ O k ∧ IsCompact (K k)) ∧
        r' < ∑ k ∈ t, (1 / (2 : ℝ≥0∞) ^ n) * μDual (K k) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty =>
      intro r' hr'
      simp at hr'
    | @insert a t ha ih =>
      intro r' hr'
      rw [Finset.sum_insert ha] at hr'
      obtain ⟨r₁, r₂, hr₁_or, hr₂_or, hr_sum⟩ := exists_lt_add_ennreal hr'
      have hKa : ∃ Ka : Set (PontryaginDual G),
          Ka ⊆ O a ∧ IsCompact Ka ∧ r₁ ≤ (1 / (2 : ℝ≥0∞) ^ n) * μDual Ka := by
        rcases hr₁_or with hr₁_lt | ⟨_, rfl⟩
        · have hc_ne0 : (1 / (2 : ℝ≥0∞) ^ n) ≠ 0 := by
            rw [one_div]; exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by norm_num))
          have hc_top : (1 / (2 : ℝ≥0∞) ^ n) ≠ ⊤ := by
            rw [one_div]; exact ENNReal.inv_ne_top.mpr (pow_ne_zero n (by norm_num))
          have hr₁_div : r₁ / (1 / (2 : ℝ≥0∞) ^ n) < μDual (O a) := by
            rwa [ENNReal.div_lt_iff (Or.inl hc_ne0) (Or.inl hc_top), mul_comm]
          obtain ⟨Ka, hKa_sub, hKa_comp, hKa_gt⟩ :=
            Measure.Regular.innerRegular (hO_open a) (r₁ / (1 / (2 : ℝ≥0∞) ^ n)) hr₁_div
          refine ⟨Ka, hKa_sub, hKa_comp, ?_⟩
          have hle := mul_le_mul_right hKa_gt.le (1 / (2 : ℝ≥0∞) ^ n)
          rwa [ENNReal.mul_div_cancel hc_ne0 hc_top] at hle
        · exact ⟨∅, Set.empty_subset _, isCompact_empty, bot_le⟩
      obtain ⟨Ka, hKa_sub, hKa_comp, hKa_ge⟩ := hKa
      have hKs : ∃ K : ℕ → Set (PontryaginDual G),
          (∀ k ∈ t, K k ⊆ O k ∧ IsCompact (K k)) ∧
          r₂ ≤ ∑ k ∈ t, (1 / (2 : ℝ≥0∞) ^ n) * μDual (K k) := by
        rcases hr₂_or with hr₂_lt | ⟨_, rfl⟩
        · obtain ⟨K, hK_prop, hK_gt⟩ := ih r₂ hr₂_lt
          exact ⟨K, hK_prop, hK_gt.le⟩
        · exact ⟨fun _ ↦ ∅, fun _ _ ↦ ⟨Set.empty_subset _, isCompact_empty⟩, bot_le⟩
      obtain ⟨K, hK_prop, hK_ge⟩ := hKs
      refine ⟨Function.update K a Ka, ?_, ?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hkt
        · simpa using ⟨hKa_sub, hKa_comp⟩
        · have hne : k ≠ a := fun h ↦ ha (h ▸ hkt)
          simpa [Function.update_of_ne hne] using hK_prop k hkt
      · rw [Finset.sum_insert ha, Function.update_self]
        have hsum_eq : ∑ k ∈ t, (1 / (2 : ℝ≥0∞) ^ n) * μDual (Function.update K a Ka k) =
            ∑ k ∈ t, (1 / (2 : ℝ≥0∞) ^ n) * μDual (K k) := by
          refine Finset.sum_congr rfl fun k hkt ↦ ?_
          have hne : k ≠ a := fun h ↦ ha (h ▸ hkt)
          rw [Function.update_of_ne hne]
        rw [hsum_eq]
        exact hr_sum.trans_le (add_le_add hKa_ge hK_ge)
  obtain ⟨K, hK_prop, hK_gt⟩ := hex_fin (Finset.range (n * 2 ^ n)) r hn
  let Ktot : Set (PontryaginDual G) := ⋃ k ∈ Finset.range (n * 2 ^ n), K k
  have hKtot_comp : IsCompact Ktot :=
    (Finset.finite_toSet _).isCompact_biUnion fun k hk ↦ (hK_prop k hk).2
  have hKtot_sub : Ktot ⊆ U :=
    Set.iUnion₂_subset fun k hk ↦ (hK_prop k hk).1.trans Set.inter_subset_left
  refine ⟨Ktot, hKtot_sub, hKtot_comp, ?_⟩
  rw [sobolevMeasure, withDensity_apply _ hKtot_comp.isClosed.measurableSet]
  refine hK_gt.trans_le ?_
  have hle_step :
      ∑ k ∈ Finset.range (n * 2 ^ n), (1 / (2 : ℝ≥0∞) ^ n) * μDual (K k) ≤
        ∫⁻ χ in Ktot, step n χ ∂μDual := by
    have hterm_meas : ∀ k ∈ Finset.range (n * 2 ^ n),
        Measurable fun χ : PontryaginDual G ↦
          (1 / (2 : ℝ≥0∞) ^ n) *
            ({χ : PontryaginDual G |
              ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < f χ}).indicator 1 χ := fun k _ ↦
      measurable_const.mul (measurable_const.indicator
        (isOpen_lt continuous_const hf_cont).measurableSet)
    have hsum_eq : ∫⁻ χ in Ktot, step n χ ∂μDual =
        ∑ k ∈ Finset.range (n * 2 ^ n),
          ∫⁻ χ in Ktot, (1 / (2 : ℝ≥0∞) ^ n) *
            ({χ : PontryaginDual G |
              ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < f χ}).indicator 1 χ ∂μDual :=
      lintegral_finsetSum _ hterm_meas
    rw [hsum_eq]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hOpen : MeasurableSet
        {χ : PontryaginDual G | ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < f χ} :=
      (isOpen_lt continuous_const hf_cont).measurableSet
    have hterm_eq : ∫⁻ χ in Ktot, (1 / (2 : ℝ≥0∞) ^ n) *
        ({χ : PontryaginDual G |
          ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < f χ}).indicator 1 χ ∂μDual =
        (1 / (2 : ℝ≥0∞) ^ n) *
          μDual ({χ : PontryaginDual G |
            ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < f χ} ∩ Ktot) := by
      rw [lintegral_const_mul _ (measurable_one.indicator hOpen),
        lintegral_indicator hOpen]
      simp_rw [Pi.one_apply]
      rw [setLIntegral_const, one_mul, Measure.restrict_apply hOpen]
    rw [hterm_eq]
    refine mul_le_mul_right (measure_mono ?_) _
    intro χ hχ
    exact ⟨((hK_prop k hk).1 hχ).2, Set.mem_biUnion hk hχ⟩
  exact hle_step.trans (setLIntegral_mono_ae hf_meas.aemeasurable
    (.of_forall fun χ _ ↦ hstep_le n χ))

end SobolevMeasure

/-! ### Frequency-side LCA Sobolev space `H_w^s(G, μ_G)` -/

section LCASobolevSpace

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [MeasurableSpace (PontryaginDual G)]

/-- The frequency-side Sobolev space `H_w^s(G, μ_G)` of order `s : ℝ` with respect to a weight
`w : PontryaginDual G → ℝ` and dual measure `μDual` on `PontryaginDual G`, defined as the
weighted Hilbert space `L^2(PontryaginDual G, (1 + w ^ 2) ^ (s / 2) μDual)`. -/
abbrev LCASobolevSpace (μDual : Measure (PontryaginDual G))
    (w : PontryaginDual G → ℝ) (s : ℝ) : Type _ :=
  Lp ℂ 2 (sobolevMeasure μDual w s)

variable (μDual : Measure (PontryaginDual G))

/-- Norm-squared formula in `LCASobolevSpace μDual w s`:
`‖f‖ ^ 2 = ∫ χ, ‖f χ‖ ^ 2 * (1 + (w χ) ^ 2) ^ (s / 2) ∂μDual`. -/
theorem lcaSobolevSpace_norm_sq [OpensMeasurableSpace (PontryaginDual G)]
    {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ)
    (f : LCASobolevSpace μDual w s) :
    ‖f‖ ^ 2 = ∫ χ, ‖f χ‖ ^ 2 * sobolevFactor w s χ ∂μDual := by
  have h1 : ‖f‖ ^ 2 = RCLike.re (⟪f, f⟫_ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    change ‖f‖ ^ 2 = ((‖f‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h1, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  have hinner : ∀ χ, RCLike.re ⟪f χ, f χ⟫_ℂ = ‖f χ‖ ^ 2 := fun χ ↦ by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖f χ‖ : ℂ) ^ 2).re = ‖f χ‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [hinner]
  change ∫ χ, ‖f χ‖ ^ 2 ∂(μDual.withDensity fun χ ↦ ENNReal.ofReal (sobolevFactor w s χ)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_sobolevFactor hw s)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun χ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sobolevFactor_nonneg w s χ), smul_eq_mul, mul_comm]

/-- Inner product formula in `LCASobolevSpace μDual w s`:
`⟪f, g⟫_ℂ = ∫ χ, star (f χ) * g χ * (1 + (w χ) ^ 2) ^ (s / 2) ∂μDual`. -/
theorem lcaSobolevSpace_inner_eq [OpensMeasurableSpace (PontryaginDual G)]
    {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ)
    (f g : LCASobolevSpace μDual w s) :
    ⟪f, g⟫_ℂ = ∫ χ, star (f χ) * g χ * (sobolevFactor w s χ : ℂ) ∂μDual := by
  rw [L2.inner_def]
  change ∫ χ, ⟪f χ, g χ⟫_ℂ ∂(μDual.withDensity fun χ ↦ ENNReal.ofReal (sobolevFactor w s χ)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_sobolevFactor hw s)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun χ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sobolevFactor_nonneg w s χ), Complex.real_smul,
    RCLike.inner_apply, RCLike.star_def]
  ring

/-- **Density of `C_c(PontryaginDual G, ℂ)` in `H_w^s(G, μ_G)`** (Definition 9.1.1.1 /
Lemma 9.1.1.2): compactly supported continuous functions on `PontryaginDual G` are dense in
`LCASobolevSpace μDual w s` for every `s : ℝ` and regular `μDual`. -/
theorem dense_compactlySupported_lcaSobolevSpace [IsTopologicalGroup G] [LocallyCompactSpace G]
    [BorelSpace (PontryaginDual G)] [μDual.Regular]
    {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ) :
    Dense {u : LCASobolevSpace μDual w s |
      ∃ f : PontryaginDual G → ℂ, Continuous f ∧ HasCompactSupport f ∧
        u =ᵐ[sobolevMeasure μDual w s] f} := by
  have _ : (sobolevMeasure μDual w s).Regular := regular_sobolevMeasure μDual hw s
  exact Lp.dense_setOf_continuous_hasCompactSupport (by norm_num)

/-- **Separability of `H_w^s(G, μ_G)`** (Lemma 9.1.1.2): when `G` is a second-countable locally
compact Hausdorff abelian group and `μDual` is finite on compacts, `PontryaginDual G` is
second-countable (Polish), `sobolevMeasure μDual w s` is σ-finite and regular, and
`LCASobolevSpace μDual w s` is a separable (in fact second-countable) Hilbert space. -/
theorem secondCountableTopology_lcaSobolevSpace [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [BorelSpace (PontryaginDual G)]
    [IsFiniteMeasureOnCompacts μDual] {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ) :
    SecondCountableTopology (LCASobolevSpace μDual w s) := by
  have _ : IsLocallyFiniteMeasure (sobolevMeasure μDual w s) :=
    isLocallyFiniteMeasure_sobolevMeasure μDual hw s
  have _ : SigmaFinite (sobolevMeasure μDual w s) := inferInstance
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  exact Lp.SecondCountableTopology

theorem separableSpace_lcaSobolevSpace [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [BorelSpace (PontryaginDual G)]
    [IsFiniteMeasureOnCompacts μDual] {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ) :
    TopologicalSpace.SeparableSpace (LCASobolevSpace μDual w s) := by
  have _ := secondCountableTopology_lcaSobolevSpace μDual hw s
  infer_instance

end LCASobolevSpace

end MeasureTheory
