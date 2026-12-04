module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Weight Functions, Translation Moderateness, and Beurling Weights

This module develops the measure-theoretic weight hierarchy underlying generalized grand Lebesgue
spaces and weighted continuous-window Wiener amalgam spaces in `namespace PaperLib.MeasureTheory`:

1. **Weighted measures** (`PaperLib.MeasureTheory.realWeightedMeasure`): the measure
   `μ.withDensity (fun x ↦ ENNReal.ofReal (w x))` associated with a real-valued profile `w : X → ℝ`,
   together with Lebesgue integration formulas (`lintegral_realWeightedMeasure`,
   `setLIntegral_realWeightedMeasure`), restriction compatibility, almost-everywhere congruence and
   monotonicity, and zero/unit weight normalizations (`realWeightedMeasure_zero`,
   `realWeightedMeasure_const_one`).
2. **Weight, moderateness, submultiplicative, and Beurling classes**:
   * `PaperLib.MeasureTheory.IsWeight`: measurable, locally integrable functions `w : X → ℝ`
     satisfying `0 < w x` `μ`-almost everywhere, yielding mutual absolute continuity with `μ`
     (`IsWeight.realWeightedMeasure_apply_eq_zero_iff`) and solidness of weighted `L^p` spaces
     (`MemLp.of_ae_norm_le_realWeightedMeasure`);
   * `PaperLib.MeasureTheory.IsTranslationModerate`: additive-group profiles satisfying
     `w (x + y) ≤ C * w x` `μ`-almost everywhere for some `C > 0` at every shift `y`, with
     difference and right-invariant translation bounds (`IsTranslationModerate.exists_sub_bound`,
     `IsTranslationModerate.exists_translate_bound`);
   * `PaperLib.MeasureTheory.IsSubmultiplicativeWeight` and
     `PaperLib.MeasureTheory.IsBeurlingWeight`: weights satisfying `w (x + y) ≤ w x * w y` (and
     `1 ≤ w x` for Beurling weights), including automatic translation moderateness
     (`IsSubmultiplicativeWeight.instIsTranslationModerate`) and uniform positive upper bounds on
     compact subsets of finite-dimensional real normed spaces with additive Haar measure
     (`IsSubmultiplicativeWeight.bddAbove_on_compact`).
3. **Canonical weight families and benchmark witnesses**:
   `PaperLib.MeasureTheory.constOneWeight`, `PaperLib.MeasureTheory.expNormWeight`,
   `PaperLib.MeasureTheory.expNegNormWeight`, and `PaperLib.MeasureTheory.invOneAddNormPowWeight`,
   with their weight/moderateness/Beurling instances, finite-dimensional Haar `L^1` integrability
   above the critical exponent (`integrable_expNegNormWeight`,
   `integrable_invOneAddNormPowWeight`), and real-line sharpness counterexamples
   (`not_isBeurlingWeight_expNegNormWeight_real`, `not_integrable_expNormWeight_real`).

## Main declarations

* `PaperLib.MeasureTheory.realWeightedMeasure`, `PaperLib.MeasureTheory.realWeightedMeasure_def`,
  `PaperLib.MeasureTheory.lintegral_realWeightedMeasure`,
  `PaperLib.MeasureTheory.setLIntegral_realWeightedMeasure`,
  `PaperLib.MeasureTheory.realWeightedMeasure_zero`,
  `PaperLib.MeasureTheory.realWeightedMeasure_const_one`,
  `PaperLib.MeasureTheory.realWeightedMeasure_absolutelyContinuous`.
* `PaperLib.MeasureTheory.IsWeight`, `PaperLib.MeasureTheory.isWeight_iff`,
  `PaperLib.MeasureTheory.IsTranslationModerate`,
  `PaperLib.MeasureTheory.isTranslationModerate_iff`,
  `PaperLib.MeasureTheory.IsSubmultiplicativeWeight`,
  `PaperLib.MeasureTheory.isSubmultiplicativeWeight_iff`,
  `PaperLib.MeasureTheory.IsBeurlingWeight`, `PaperLib.MeasureTheory.isBeurlingWeight_iff`.
* `PaperLib.MeasureTheory.IsWeight.ae_nonneg`,
  `PaperLib.MeasureTheory.IsWeight.realWeightedMeasure_absolutelyContinuous`,
  `PaperLib.MeasureTheory.IsWeight.absolutelyContinuous_realWeightedMeasure`,
  `PaperLib.MeasureTheory.IsWeight.realWeightedMeasure_apply_eq_zero_iff`,
  `PaperLib.MeasureTheory.MemLp.of_ae_norm_le_realWeightedMeasure`.
* `PaperLib.MeasureTheory.IsTranslationModerate.exists_sub_bound`,
  `PaperLib.MeasureTheory.IsTranslationModerate.exists_translate_bound`,
  `PaperLib.MeasureTheory.IsSubmultiplicativeWeight.instIsTranslationModerate`,
  `PaperLib.MeasureTheory.IsSubmultiplicativeWeight.bddAbove_on_compact`.
* `PaperLib.MeasureTheory.constOneWeight`, `PaperLib.MeasureTheory.expNormWeight`,
  `PaperLib.MeasureTheory.expNegNormWeight`, `PaperLib.MeasureTheory.invOneAddNormPowWeight`,
  `PaperLib.MeasureTheory.integrable_expNegNormWeight`,
  `PaperLib.MeasureTheory.isBeurlingWeight_invOneAddNormPowWeight`,
  `PaperLib.MeasureTheory.integrable_invOneAddNormPowWeight`,
  `PaperLib.MeasureTheory.not_isBeurlingWeight_expNegNormWeight_real`,
  `PaperLib.MeasureTheory.not_integrable_expNormWeight_real`.

## References

* K. Gröchenig, *Foundations of Time-Frequency Analysis*, Applied and Numerical Harmonic Analysis,
  Birkhäuser, 2001, DOI `10.1007/978-1-4612-0003-1`.
* L. Grafakos, *Classical Fourier Analysis*, Graduate Texts in Mathematics, Springer, 2014,
  DOI `10.1007/978-1-4939-1194-3`.
* H. G. Feichtinger and F. Weisz, *Wiener amalgams and pointwise summability of Fourier transforms
  and Fourier series*, Math. Proc. Cambridge Philos. Soc. 140(3) (2006), 509–536,
  DOI `10.1017/s0305004106009273`.
* E. Cordero and F. Nicola, *Metaplectic representation on Wiener amalgam spaces and applications
  to the Schrödinger equation*, J. Funct. Anal. 254(2) (2007), 506–534,
  DOI `10.1016/j.jfa.2007.09.015`.
* H. G. Feichtinger, *Wiener Amalgams over Euclidean Spaces and Some of Their Applications*, in
  *Function Spaces*, CRC Press, 2020, 123–138, DOI `10.1201/9781003066804-13`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Weighted Measures (`def:gl-weight-classes`) -/

section RealWeightedMeasure

variable {X : Type*} [MeasurableSpace X]

/-- The measure on `X` weighted by the nonnegative part of `w : X → ℝ`, defined as
`μ.withDensity (fun x ↦ ENNReal.ofReal (w x))`. -/
@[expose] noncomputable def realWeightedMeasure (μ : Measure X) (w : X → ℝ) : Measure X :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (w x))

/-- Definitional unfolding of `PaperLib.MeasureTheory.realWeightedMeasure`. -/
theorem realWeightedMeasure_def (μ : Measure X) (w : X → ℝ) :
    realWeightedMeasure μ w = μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) := rfl

@[simp, grind =]
theorem realWeightedMeasure_apply (μ : Measure X) (w : X → ℝ) {s : Set X} (hs : MeasurableSet s) :
    realWeightedMeasure μ w s = ∫⁻ x in s, ENNReal.ofReal (w x) ∂μ :=
  withDensity_apply _ hs

/-- Lebesgue integration against `realWeightedMeasure μ w` for measurable `w` multiplies the
integrand by `ENNReal.ofReal (w x)` without requiring measurability of `g`. -/
theorem lintegral_realWeightedMeasure {μ : Measure X} {w : X → ℝ} (hw : Measurable w)
    (g : X → ℝ≥0∞) :
    ∫⁻ x, g x ∂realWeightedMeasure μ w = ∫⁻ x, ENNReal.ofReal (w x) * g x ∂μ := by
  simpa only [realWeightedMeasure_def, Pi.mul_apply] using
    lintegral_withDensity_eq_lintegral_mul_non_measurable μ hw.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g

/-- Lebesgue integration against `realWeightedMeasure μ w` for `μ`-almost everywhere measurable
`w`. -/
theorem lintegral_realWeightedMeasure₀ {μ : Measure X} {w : X → ℝ} (hw : AEMeasurable w μ)
    (g : X → ℝ≥0∞) :
    ∫⁻ x, g x ∂realWeightedMeasure μ w = ∫⁻ x, ENNReal.ofReal (w x) * g x ∂μ := by
  simpa only [realWeightedMeasure_def, Pi.mul_apply] using
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ hw.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g

/-- Set Lebesgue integration against `realWeightedMeasure μ w` on a measurable set `s` for
measurable `w`. -/
theorem setLIntegral_realWeightedMeasure {μ : Measure X} {w : X → ℝ} (hw : Measurable w)
    (g : X → ℝ≥0∞) {s : Set X} (hs : MeasurableSet s) :
    ∫⁻ x in s, g x ∂realWeightedMeasure μ w = ∫⁻ x in s, ENNReal.ofReal (w x) * g x ∂μ := by
  simpa only [realWeightedMeasure_def, Pi.mul_apply] using
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable μ hw.ennreal_ofReal g hs
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)

/-- Set Lebesgue integration against `realWeightedMeasure μ w` on a measurable set `s` for
`μ.restrict s`-almost everywhere measurable `w`. -/
theorem setLIntegral_realWeightedMeasure₀ {μ : Measure X} {w : X → ℝ} {s : Set X}
    (hw : AEMeasurable w (μ.restrict s)) (g : X → ℝ≥0∞) (hs : MeasurableSet s) :
    ∫⁻ x in s, g x ∂realWeightedMeasure μ w = ∫⁻ x in s, ENNReal.ofReal (w x) * g x ∂μ := by
  simpa only [realWeightedMeasure_def, Pi.mul_apply] using
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ hw.ennreal_ofReal g hs
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)

/-- Restricting `realWeightedMeasure μ w` to a measurable set `s` commutes with weighting `μ`. -/
theorem restrict_realWeightedMeasure (μ : Measure X) (w : X → ℝ) {s : Set X}
    (hs : MeasurableSet s) :
    (realWeightedMeasure μ w).restrict s = realWeightedMeasure (μ.restrict s) w :=
  restrict_withDensity hs _

/-- `realWeightedMeasure μ` respects `μ`-almost everywhere equality of weights. -/
theorem realWeightedMeasure_congr_ae {μ : Measure X} {w₁ w₂ : X → ℝ} (h : w₁ =ᵐ[μ] w₂) :
    realWeightedMeasure μ w₁ = realWeightedMeasure μ w₂ :=
  withDensity_congr_ae (h.mono fun _ hx ↦ congrArg ENNReal.ofReal hx)

/-- `realWeightedMeasure μ` is monotone with respect to `μ`-almost everywhere pointwise order. -/
theorem realWeightedMeasure_mono {μ : Measure X} {w₁ w₂ : X → ℝ} (h : w₁ ≤ᵐ[μ] w₂) :
    realWeightedMeasure μ w₁ ≤ realWeightedMeasure μ w₂ :=
  withDensity_mono (h.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)

@[simp, grind =]
theorem realWeightedMeasure_zero (μ : Measure X) : realWeightedMeasure μ (0 : X → ℝ) = 0 := by
  simp [realWeightedMeasure_def]

@[simp, grind =]
theorem realWeightedMeasure_const_zero (μ : Measure X) :
    realWeightedMeasure μ (fun _ ↦ (0 : ℝ)) = 0 := by
  simp [realWeightedMeasure_def]

@[simp, grind =]
theorem realWeightedMeasure_zero_measure (w : X → ℝ) :
    realWeightedMeasure (0 : Measure X) w = 0 := by
  simp [realWeightedMeasure_def]

/-- Weighting a measure `μ` by the constant function `1` recovers `μ`. -/
@[simp, grind =]
theorem realWeightedMeasure_const_one (μ : Measure X) :
    realWeightedMeasure μ (fun _ ↦ (1 : ℝ)) = μ := by
  simp [realWeightedMeasure_def]

@[simp, grind =]
theorem realWeightedMeasure_one (μ : Measure X) : realWeightedMeasure μ (1 : X → ℝ) = μ := by
  simp [realWeightedMeasure_def]

/-- Any weighted measure `realWeightedMeasure μ w` is absolutely continuous with respect to `μ`. -/
theorem realWeightedMeasure_absolutelyContinuous {μ : Measure X} {w : X → ℝ} :
    realWeightedMeasure μ w ≪ μ :=
  withDensity_absolutelyContinuous μ _

/-- If `w` is `μ`-almost everywhere measurable and strictly positive `μ`-almost everywhere, then
`μ` is absolutely continuous with respect to `realWeightedMeasure μ w`. -/
theorem absolutelyContinuous_realWeightedMeasure_of_ae_pos {μ : Measure X} {w : X → ℝ}
    (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x) :
    μ ≪ realWeightedMeasure μ w :=
  withDensity_absolutelyContinuous' hw_meas.ennreal_ofReal
    (hw_pos.mono fun _ hx ↦ (ENNReal.ofReal_pos.mpr hx).ne')

end RealWeightedMeasure

/-! ### 2. Weight, Translation-Moderate, Submultiplicative, and Beurling Classes
(`def:gl-weight-classes`, `prop:gl-weight-ac`, `prop:gl-weight-beurling-compact`) -/

/-- A function `w : X → ℝ` is a *weight function* with respect to `μ` if `w` is measurable, locally
integrable with respect to `μ`, and strictly positive `μ`-almost everywhere. -/
class IsWeight {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (μ : Measure X) (w : X → ℝ) : Prop where
  /-- A weight function is measurable on `X`. -/
  measurable : Measurable w
  /-- A weight function is locally integrable on `X` with respect to `μ`. -/
  locallyIntegrable : LocallyIntegrable w μ
  /-- A weight function is strictly positive `μ`-almost everywhere. -/
  ae_pos : ∀ᵐ x ∂μ, 0 < w x

/-- Characterization of `PaperLib.MeasureTheory.IsWeight`. -/
theorem isWeight_iff {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {μ : Measure X} {w : X → ℝ} :
    IsWeight μ w ↔ Measurable w ∧ LocallyIntegrable w μ ∧ (∀ᵐ x ∂μ, 0 < w x) :=
  ⟨fun h ↦ ⟨h.measurable, h.locallyIntegrable, h.ae_pos⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- A function `w : G → ℝ` on a measurable additive group is *translation-moderate* with respect to
`μ` if for every shift `y : G` there exists `C > 0` such that `w (x + y) ≤ C * w x` for `μ`-almost
every `x : G`. -/
class IsTranslationModerate {G : Type*} [AddGroup G] [MeasurableSpace G]
    (μ : Measure G) (w : G → ℝ) : Prop where
  /-- Every right translation of `w` is `μ`-almost everywhere dominated by a positive scalar
  multiple of `w`. -/
  exists_bound : ∀ y : G, ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂μ, w (x + y) ≤ C * w x

/-- Characterization of `PaperLib.MeasureTheory.IsTranslationModerate`. -/
theorem isTranslationModerate_iff {G : Type*} [AddGroup G] [MeasurableSpace G]
    {μ : Measure G} {w : G → ℝ} :
    IsTranslationModerate μ w ↔ ∀ y : G, ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂μ, w (x + y) ≤ C * w x :=
  ⟨fun h ↦ h.exists_bound, fun h ↦ ⟨h⟩⟩

/-- A function `w : G → ℝ` on a topological measurable additive group is a *submultiplicative
weight* with respect to `μ` if `w` is a weight function and `w (x + y) ≤ w x * w y` everywhere. -/
class IsSubmultiplicativeWeight {G : Type*} [AddGroup G] [MeasurableSpace G]
    [TopologicalSpace G] (μ : Measure G) (w : G → ℝ) : Prop extends IsWeight μ w where
  /-- Pointwise submultiplicativity under group addition. -/
  map_add_le : ∀ x y : G, w (x + y) ≤ w x * w y

/-- Characterization of `PaperLib.MeasureTheory.IsSubmultiplicativeWeight`. -/
theorem isSubmultiplicativeWeight_iff {G : Type*} [AddGroup G] [MeasurableSpace G]
    [TopologicalSpace G] {μ : Measure G} {w : G → ℝ} :
    IsSubmultiplicativeWeight μ w ↔ IsWeight μ w ∧ ∀ x y : G, w (x + y) ≤ w x * w y :=
  ⟨fun h ↦ ⟨h.toIsWeight, h.map_add_le⟩, fun ⟨h₁, h₂⟩ ↦ { toIsWeight := h₁, map_add_le := h₂ }⟩

/-- A function `w : G → ℝ` on a topological measurable additive group is a *Beurling weight* with
respect to `μ` if `w` is a submultiplicative weight and `1 ≤ w x` for every `x : G`. -/
class IsBeurlingWeight {G : Type*} [AddGroup G] [MeasurableSpace G] [TopologicalSpace G]
    (μ : Measure G) (w : G → ℝ) : Prop extends IsSubmultiplicativeWeight μ w where
  /-- Uniform lower bound `1 ≤ w x` at every point of `G`. -/
  one_le : ∀ x : G, 1 ≤ w x

/-- Characterization of `PaperLib.MeasureTheory.IsBeurlingWeight`. -/
theorem isBeurlingWeight_iff {G : Type*} [AddGroup G] [MeasurableSpace G] [TopologicalSpace G]
    {μ : Measure G} {w : G → ℝ} :
    IsBeurlingWeight μ w ↔ IsSubmultiplicativeWeight μ w ∧ ∀ x : G, 1 ≤ w x :=
  ⟨fun h ↦ ⟨h.toIsSubmultiplicativeWeight, h.one_le⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsSubmultiplicativeWeight := h₁, one_le := h₂ }⟩

section WeightProperties

/-- Every weight function is nonnegative `μ`-almost everywhere. -/
theorem IsWeight.ae_nonneg {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {μ : Measure X} {w : X → ℝ} [hw : IsWeight μ w] :
    ∀ᵐ x ∂μ, 0 ≤ w x :=
  hw.ae_pos.mono fun _ hx ↦ hx.le

/-- Any weighted measure `realWeightedMeasure μ w` is absolutely continuous with respect to `μ`. -/
theorem IsWeight.realWeightedMeasure_absolutelyContinuous {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {w : X → ℝ} :
    realWeightedMeasure μ w ≪ μ :=
  PaperLib.MeasureTheory.realWeightedMeasure_absolutelyContinuous

/-- When `w` is a weight function with respect to `μ`, `μ` is absolutely continuous with respect to
`realWeightedMeasure μ w`. -/
theorem IsWeight.absolutelyContinuous_realWeightedMeasure {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] {μ : Measure X} {w : X → ℝ} [hw : IsWeight μ w] :
    μ ≪ realWeightedMeasure μ w :=
  absolutelyContinuous_realWeightedMeasure_of_ae_pos hw.measurable.aemeasurable hw.ae_pos

/-- Mutual null-set equivalence between `realWeightedMeasure μ w` and `μ` for any weight `w`. -/
theorem IsWeight.realWeightedMeasure_apply_eq_zero_iff {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] {μ : Measure X} {w : X → ℝ} [IsWeight μ w] {s : Set X} :
    realWeightedMeasure μ w s = 0 ↔ μ s = 0 :=
  ⟨fun h ↦ IsWeight.absolutelyContinuous_realWeightedMeasure h,
    fun h ↦ IsWeight.realWeightedMeasure_absolutelyContinuous h⟩

/-- Almost-everywhere properties under `realWeightedMeasure μ w` coincide with those under `μ` when
`[IsWeight μ w]`. -/
theorem IsWeight.ae_realWeightedMeasure_iff {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {μ : Measure X} {w : X → ℝ} [IsWeight μ w] {p : X → Prop} :
    (∀ᵐ x ∂realWeightedMeasure μ w, p x) ↔ ∀ᵐ x ∂μ, p x := by
  simp only [ae_iff, IsWeight.realWeightedMeasure_apply_eq_zero_iff]

/-- Almost-everywhere strong measurability under `realWeightedMeasure μ w` coincides with that under
`μ` when `[IsWeight μ w]`. -/
theorem IsWeight.aestronglyMeasurable_realWeightedMeasure_iff {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [TopologicalSpace Y] {μ : Measure X} {w : X → ℝ} [IsWeight μ w]
    {f : X → Y} :
    AEStronglyMeasurable f (realWeightedMeasure μ w) ↔ AEStronglyMeasurable f μ :=
  ⟨fun hf ↦ hf.mono_ac IsWeight.absolutelyContinuous_realWeightedMeasure,
    fun hf ↦ hf.mono_ac IsWeight.realWeightedMeasure_absolutelyContinuous⟩

/-- Extended `L^p` norm monotonicity on `realWeightedMeasure μ w` from `μ`-almost everywhere norm
domination. -/
theorem eLpNorm_mono_ae_realWeightedMeasure {X E F : Type*} [MeasurableSpace X]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {μ : Measure X} {w : X → ℝ}
    {p : ℝ≥0∞} {f : X → E} {g : X → F} (hf : AEStronglyMeasurable f μ)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    eLpNorm f p (realWeightedMeasure μ w) ≤ eLpNorm g p (realWeightedMeasure μ w) :=
  eLpNorm_mono_eNorm_ae (hf.mono_ac (withDensity_absolutelyContinuous μ _))
    ((hfg.mono fun _ hx ↦ eNorm_le_iff_norm_le.mpr hx).filter_mono
      (withDensity_absolutelyContinuous μ _).ae_le)

/-- Solidness of weighted `L^p` membership (`MemLp`) with respect to `realWeightedMeasure μ w`:
if `g` belongs to `L^p(realWeightedMeasure μ w)`, `f` is `μ`-almost everywhere strongly measurable,
and `‖f x‖ ≤ ‖g x‖` `μ`-almost everywhere, then `f` belongs to `L^p(realWeightedMeasure μ w)`. -/
theorem MemLp.of_ae_norm_le_realWeightedMeasure {X E F : Type*} [MeasurableSpace X]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {μ : Measure X} {w : X → ℝ}
    {p : ℝ≥0∞} {f : X → E} {g : X → F} (hg : MemLp g p (realWeightedMeasure μ w))
    (hf : AEStronglyMeasurable f μ) (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    MemLp f p (realWeightedMeasure μ w) :=
  (eLpNorm_mono_ae_realWeightedMeasure hf hfg).trans_lt hg

end WeightProperties

section TranslationModerateAndBeurling

/-- Every translation-moderate weight satisfies `w (x - y) ≤ C * w x` `μ`-almost everywhere for
some `C > 0`. -/
theorem IsTranslationModerate.exists_sub_bound {G : Type*} [AddGroup G] [MeasurableSpace G]
    {μ : Measure G} {w : G → ℝ} [hw : IsTranslationModerate μ w] (y : G) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂μ, w (x - y) ≤ C * w x := by
  obtain ⟨C, hC, h⟩ := hw.exists_bound (-y)
  exact ⟨C, hC, h.mono fun x hx ↦ by simpa only [sub_eq_add_neg] using hx⟩

/-- Under right translation invariance of `μ`, every translation-moderate weight satisfies
`w x ≤ C * w (x - y)` `μ`-almost everywhere for some `C > 0`. -/
theorem IsTranslationModerate.exists_translate_bound {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd G] {μ : Measure G} [μ.IsAddRightInvariant] {w : G → ℝ}
    [hw : IsTranslationModerate μ w] (y : G) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂μ, w x ≤ C * w (x - y) := by
  obtain ⟨C, hC, h⟩ := hw.exists_bound y
  have hmap : μ.map (· + -y) = μ := map_add_right_eq_self μ (-y)
  have h' : ∀ᵐ z ∂μ.map (· + -y), w (z + y) ≤ C * w z := by rwa [hmap]
  refine ⟨C, hC, (ae_of_ae_map (measurable_add_const (-y)).aemeasurable h').mono fun x hx ↦ ?_⟩
  simpa only [neg_add_cancel_right, sub_eq_add_neg] using hx

/-- Every submultiplicative weight is translation-moderate (`C = max 1 (w y)`). -/
instance IsSubmultiplicativeWeight.instIsTranslationModerate {G : Type*} [AddGroup G]
    [MeasurableSpace G] [TopologicalSpace G] (μ : Measure G) (w : G → ℝ)
    [hw : IsSubmultiplicativeWeight μ w] :
    IsTranslationModerate μ w where
  exists_bound y := by
    refine ⟨max 1 (w y), lt_of_lt_of_le zero_lt_one (le_max_left 1 (w y)), ?_⟩
    filter_upwards [IsWeight.ae_nonneg (μ := μ) (w := w)] with x hx
    calc
      w (x + y) ≤ w x * w y := hw.map_add_le x y
      _ ≤ w x * max 1 (w y) := mul_le_mul_of_nonneg_left (le_max_right 1 (w y)) hx
      _ = max 1 (w y) * w x := mul_comm _ _

/-- Every Beurling weight is strictly positive at every point (`0 < 1 ≤ w x`). -/
theorem IsBeurlingWeight.pos {G : Type*} [AddGroup G] [MeasurableSpace G] [TopologicalSpace G]
    {μ : Measure G} {w : G → ℝ} [hw : IsBeurlingWeight μ w] (x : G) :
    0 < w x :=
  lt_of_lt_of_le zero_lt_one (hw.one_le x)

/-- On a finite-dimensional real normed space equipped with its Borel `σ`-algebra and an additive
Haar measure `μ`, every submultiplicative weight `w` admits a uniform positive upper bound on every
compact subset `K`. -/
theorem IsSubmultiplicativeWeight.bddAbove_on_compact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {w : E → ℝ} [hw : IsSubmultiplicativeWeight μ w]
    {K : Set E} (hK : IsCompact K) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, w x ≤ M := by
  let B₁ : Set E := ball (0 : E) 1
  have hB₁_pos : 0 < μ B₁ := isOpen_ball.measure_pos μ (nonempty_ball.mpr zero_lt_one)
  have hB₁_lt_top : μ B₁ < ⊤ :=
    (measure_mono ball_subset_closedBall).trans_lt
      (ProperSpace.isCompact_closedBall (0 : E) 1).measure_lt_top
  let S : ℕ → Set E := fun k ↦ {y ∈ B₁ | 0 ≤ w y ∧ w y ≤ (k : ℝ) + 1}
  have hw_meas : Measurable w := hw.measurable
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    isOpen_ball.measurableSet.inter
      ((measurableSet_le measurable_const hw_meas).inter
        (measurableSet_le hw_meas measurable_const))
  have hS_mono : Monotone S := fun j k hjk y hy ↦
    ⟨hy.1, hy.2.1, hy.2.2.trans (by exact_mod_cast Nat.add_le_add_right hjk 1)⟩
  have hB₁_le : μ B₁ ≤ ⨆ k : ℕ, μ (S k) := by
    rw [← hS_mono.measure_iUnion]
    have hnull : μ {y : E | ¬ 0 ≤ w y} = 0 :=
      ae_iff.mp (IsWeight.ae_nonneg (μ := μ) (w := w))
    have hsub : B₁ ⊆ (⋃ k : ℕ, S k) ∪ {y : E | ¬ 0 ≤ w y} := fun y hy ↦ by
      by_cases h0 : 0 ≤ w y
      · exact Or.inl <| mem_iUnion.mpr
          ⟨⌊w y⌋₊, hy, h0, (Nat.lt_floor_add_one (w y)).le⟩
      · exact Or.inr h0
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero]))
  obtain ⟨k₀, hk₀_pos⟩ := lt_iSup_iff.mp (hB₁_pos.trans_le hB₁_le)
  let S₀ : Set E := S k₀
  let M₀ : ℝ := (k₀ : ℝ) + 1
  have hM₀_pos : 0 < M₀ := by positivity
  have hS₀_sub : S₀ ⊆ B₁ := fun _ hy ↦ hy.1
  have hS₀_lt_top : μ S₀ < ⊤ := (measure_mono hS₀_sub).trans_lt hB₁_lt_top
  have hS₀_real_pos : 0 < μ.real S₀ :=
    ENNReal.toReal_pos hk₀_pos.ne' hS₀_lt_top.ne
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : E)
  let R' : ℝ := max R 0
  have hKR' : K ⊆ closedBall (0 : E) R' :=
    hKR.trans (closedBall_subset_closedBall (le_max_left R 0))
  let D : Set E := closedBall (0 : E) (R' + 1)
  have hD_cpt : IsCompact D := ProperSpace.isCompact_closedBall (0 : E) (R' + 1)
  have hD_meas : MeasurableSet D := isClosed_closedBall.measurableSet
  let I : ℝ≥0∞ := ∫⁻ z in D, ENNReal.ofReal |w z| ∂μ
  have hI_lt_top : I < ⊤ := by
    have hint : ∫⁻ z in D, ‖w z‖ₑ ∂μ < ⊤ :=
      (hw.locallyIntegrable.integrableOn_isCompact hD_cpt).2
    simpa only [I, Real.eNorm_eq_ofReal_abs] using hint
  have hneg_inv : μ.IsNegInvariant := by
    refine ⟨Measure.ext fun t ht ↦ ?_⟩
    rw [Measure.neg_def, Measure.map_apply measurable_neg ht]
    have hpre : (Neg.neg ⁻¹' t) = (-1 : ℝ) • t := by ext y; simp
    rw [hpre, μ.addHaar_smul (-1 : ℝ) t, abs_pow, abs_neg, abs_one, one_pow, ENNReal.ofReal_one,
      one_mul]
  let M : ℝ := max 1 (M₀ * I.toReal / μ.real S₀)
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left 1 _), fun x hxK ↦ ?_⟩
  rcases le_or_gt (w x) 0 with hwx | hwx
  · exact hwx.trans (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).le
  · have hxR' : ‖x‖ ≤ R' := by simpa only [mem_closedBall_zero_iff] using hKR' hxK
    have hpt : ∀ y ∈ S₀, ENNReal.ofReal (w x) ≤
        ENNReal.ofReal M₀ * ENNReal.ofReal |w (x - y)| := fun y hy ↦ by
      have hwxy : w x ≤ M₀ * |w (x - y)| := by
        calc
          w x = w (y + (x - y)) := by rw [add_sub_cancel]
          _ ≤ w y * w (x - y) := hw.map_add_le y (x - y)
          _ ≤ w y * |w (x - y)| := mul_le_mul_of_nonneg_left (le_abs_self _) hy.2.1
          _ ≤ M₀ * |w (x - y)| := mul_le_mul_of_nonneg_right hy.2.2 (abs_nonneg _)
      rw [← ENNReal.ofReal_mul hM₀_pos.le]
      exact ENNReal.ofReal_le_ofReal hwxy
    have hsub_ind : ∀ y : E,
        S₀.indicator (fun y ↦ ENNReal.ofReal |w (x - y)|) y ≤
          D.indicator (fun z ↦ ENNReal.ofReal |w z|) (x - y) := fun y ↦ by
      by_cases hy : y ∈ S₀
      · have hxyD : x - y ∈ D := by
          rw [mem_closedBall_zero_iff]
          have hy1 : ‖y‖ < 1 := by simpa only [B₁, mem_ball_zero_iff] using hy.1
          exact (norm_sub_le x y).trans (add_le_add hxR' hy1.le)
        simp [hy, hxyD]
      · simp [hy]
    have hint_le : ∫⁻ y in S₀, ENNReal.ofReal |w (x - y)| ∂μ ≤ I := by
      calc
        ∫⁻ y in S₀, ENNReal.ofReal |w (x - y)| ∂μ
            = ∫⁻ y, S₀.indicator (fun y ↦ ENNReal.ofReal |w (x - y)|) y ∂μ :=
          (lintegral_indicator (hS_meas k₀) _).symm
        _ ≤ ∫⁻ y, D.indicator (fun z ↦ ENNReal.ofReal |w z|) (x - y) ∂μ :=
          lintegral_mono hsub_ind
        _ = ∫⁻ z, D.indicator (fun z ↦ ENNReal.ofReal |w z|) z ∂μ :=
          (μ.measurePreserving_sub_left x).lintegral_comp
            ((continuous_abs.measurable.comp hw_meas).ennreal_ofReal.indicator hD_meas)
        _ = I := lintegral_indicator hD_meas _
    have hmeas_sub : Measurable (fun y : E ↦ ENNReal.ofReal |w (x - y)|) :=
      (continuous_abs.measurable.comp
        (hw_meas.comp (continuous_const.sub continuous_id).measurable)).ennreal_ofReal
    have hmul_ennreal : ENNReal.ofReal (w x) * μ S₀ ≤ ENNReal.ofReal M₀ * I := by
      calc
        ENNReal.ofReal (w x) * μ S₀
            = ∫⁻ _ in S₀, ENNReal.ofReal (w x) ∂μ := (setLIntegral_const S₀ _).symm
        _ ≤ ∫⁻ y in S₀, ENNReal.ofReal M₀ * ENNReal.ofReal |w (x - y)| ∂μ :=
          setLIntegral_mono' (hS_meas k₀) hpt
        _ = ENNReal.ofReal M₀ * ∫⁻ y in S₀, ENNReal.ofReal |w (x - y)| ∂μ :=
          lintegral_const_mul _ hmeas_sub
        _ ≤ ENNReal.ofReal M₀ * I := by gcongr
    have hrhs_ne_top : ENNReal.ofReal M₀ * I ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_lt_top.ne
    have hmul_real : w x * μ.real S₀ ≤ M₀ * I.toReal := by
      have htr := ENNReal.toReal_mono hrhs_ne_top hmul_ennreal
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hwx.le, ← measureReal_def,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hM₀_pos.le] at htr
    exact ((le_div_iff₀ hS₀_real_pos).mpr hmul_real).trans (le_max_right 1 _)

end TranslationModerateAndBeurling

/-! ### 3. Concrete Weight Families and Sharpness Witnesses (`prop:gl-weight-standard`) -/

section ConcreteWeights

/-- The constant unit weight `x ↦ 1` on `E`. -/
@[expose] def constOneWeight (E : Type*) : E → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `PaperLib.MeasureTheory.constOneWeight`. -/
theorem constOneWeight_def (E : Type*) : constOneWeight E = fun _ ↦ (1 : ℝ) := rfl

@[simp, grind =]
theorem constOneWeight_apply {E : Type*} (x : E) : constOneWeight E x = 1 := rfl

@[simp, grind =]
theorem realWeightedMeasure_constOneWeight {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    realWeightedMeasure μ (constOneWeight X) = μ :=
  realWeightedMeasure_const_one μ

/-- `constOneWeight X` is a weight function on any locally finite topological measure space. -/
instance instIsWeightConstOneWeight {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    IsWeight μ (constOneWeight X) where
  measurable := measurable_const
  locallyIntegrable := locallyIntegrable_const 1
  ae_pos := .of_forall fun _ ↦ zero_lt_one

/-- `constOneWeight G` is a Beurling weight on any locally finite topological measurable additive
group. -/
instance instIsBeurlingWeightConstOneWeight {G : Type*} [AddGroup G] [MeasurableSpace G]
    [TopologicalSpace G] (μ : Measure G) [IsLocallyFiniteMeasure μ] :
    IsBeurlingWeight μ (constOneWeight G) where
  map_add_le _ _ := by simp
  one_le _ := le_rfl

/-- The exponential growth weight `x ↦ exp ‖x‖` on a seminormed additive group `E`. -/
@[expose] noncomputable def expNormWeight (E : Type*) [SeminormedAddCommGroup E] : E → ℝ :=
  fun x ↦ Real.exp ‖x‖

/-- Definitional unfolding of `PaperLib.MeasureTheory.expNormWeight`. -/
theorem expNormWeight_def (E : Type*) [SeminormedAddCommGroup E] :
    expNormWeight E = fun x ↦ Real.exp ‖x‖ := rfl

@[simp, grind =]
theorem expNormWeight_apply {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    expNormWeight E x = Real.exp ‖x‖ := rfl

/-- `expNormWeight E` is a Beurling weight for any locally finite measure on a seminormed additive
group with measurable open sets. -/
instance instIsBeurlingWeightExpNormWeight {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) [IsLocallyFiniteMeasure μ] :
    IsBeurlingWeight μ (expNormWeight E) where
  measurable := (Real.continuous_exp.comp continuous_norm).measurable
  locallyIntegrable := (Real.continuous_exp.comp continuous_norm).locallyIntegrable
  ae_pos := .of_forall fun x ↦ Real.exp_pos ‖x‖
  map_add_le x y := by
    simp only [expNormWeight_apply, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (norm_add_le x y)
  one_le x := Real.one_le_exp (norm_nonneg x)

/-- The exponential decay weight `x ↦ exp (-‖x‖)` on a seminormed additive group `E`. -/
@[expose] noncomputable def expNegNormWeight (E : Type*) [SeminormedAddCommGroup E] : E → ℝ :=
  fun x ↦ Real.exp (-‖x‖)

/-- Definitional unfolding of `PaperLib.MeasureTheory.expNegNormWeight`. -/
theorem expNegNormWeight_def (E : Type*) [SeminormedAddCommGroup E] :
    expNegNormWeight E = fun x ↦ Real.exp (-‖x‖) := rfl

@[simp, grind =]
theorem expNegNormWeight_apply {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    expNegNormWeight E x = Real.exp (-‖x‖) := rfl

/-- `expNegNormWeight E` is a weight function for any locally finite measure on a seminormed
additive group with measurable open sets. -/
instance instIsWeightExpNegNormWeight {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) [IsLocallyFiniteMeasure μ] :
    IsWeight μ (expNegNormWeight E) where
  measurable := (Real.continuous_exp.comp continuous_norm.neg).measurable
  locallyIntegrable := (Real.continuous_exp.comp continuous_norm.neg).locallyIntegrable
  ae_pos := .of_forall fun x ↦ Real.exp_pos (-‖x‖)

/-- `expNegNormWeight E` is translation-moderate with constant `exp ‖y‖` on any seminormed additive
group. -/
instance instIsTranslationModerateExpNegNormWeight {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E) :
    IsTranslationModerate μ (expNegNormWeight E) where
  exists_bound y := by
    refine ⟨Real.exp ‖y‖, Real.exp_pos ‖y‖, .of_forall fun x ↦ ?_⟩
    simp only [expNegNormWeight_apply, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htri : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (x + y) y
    linarith

/-- On a finite-dimensional real normed space with additive Haar measure `μ`, the exponential decay
weight `expNegNormWeight E` is globally integrable (`L^1(μ)`). -/
theorem integrable_expNegNormWeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    Integrable (expNegNormWeight E) μ := by
  refine ⟨(Real.continuous_exp.comp continuous_norm.neg).aestronglyMeasurable, ?_⟩
  change ∫⁻ x, ‖expNegNormWeight E x‖ₑ ∂μ < ⊤
  let d : ℕ := Module.finrank ℝ E
  let A : ℕ → Set E := fun k ↦ ball (0 : E) ((k : ℝ) + 1) \ ball (0 : E) (k : ℝ)
  have hcov : (univ : Set E) ⊆ ⋃ k : ℕ, A k := fun x _ ↦ by
    refine mem_iUnion.mpr ⟨⌊‖x‖⌋₊, ?_, ?_⟩
    · simpa only [mem_ball_zero_iff] using Nat.lt_floor_add_one ‖x‖
    · simpa only [mem_ball_zero_iff, not_lt] using Nat.floor_le (norm_nonneg x)
  have hB₁_lt_top : μ (ball (0 : E) 1) < ⊤ :=
    (measure_mono ball_subset_closedBall).trans_lt
      (ProperSpace.isCompact_closedBall (0 : E) 1).measure_lt_top
  let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ d * Real.exp (-1) ^ k
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by positivity
  have hshell : ∀ k : ℕ,
      ∫⁻ x in A k, ‖expNegNormWeight E x‖ₑ ∂μ ≤ ENNReal.ofReal (a k) * μ (ball (0 : E) 1) :=
    fun k ↦ by
      have hpt : ∀ x ∈ A k, ‖expNegNormWeight E x‖ₑ ≤ ENNReal.ofReal (Real.exp (-1) ^ k) :=
        fun x hx ↦ by
          have hkx : (k : ℝ) ≤ ‖x‖ := by simpa only [mem_ball_zero_iff, not_lt] using hx.2
          rw [expNegNormWeight_apply, Real.eNorm_eq_ofReal (Real.exp_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.exp_nat_mul]
          exact Real.exp_le_exp.mpr (by linarith)
      have hA_meas : MeasurableSet (A k) := isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
      have hμA : μ (A k) ≤ ENNReal.ofReal (((k : ℝ) + 1) ^ d) * μ (ball (0 : E) 1) :=
        (measure_mono sdiff_subset).trans_eq (μ.addHaar_ball_of_pos 0 (by positivity))
      calc
        ∫⁻ x in A k, ‖expNegNormWeight E x‖ₑ ∂μ
            ≤ ∫⁻ _ in A k, ENNReal.ofReal (Real.exp (-1) ^ k) ∂μ := setLIntegral_mono' hA_meas hpt
        _ = ENNReal.ofReal (Real.exp (-1) ^ k) * μ (A k) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (Real.exp (-1) ^ k) *
              (ENNReal.ofReal (((k : ℝ) + 1) ^ d) * μ (ball (0 : E) 1)) := by gcongr
        _ = ENNReal.ofReal (a k) * μ (ball (0 : E) 1) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm (Real.exp (-1) ^ k)]
  have ha_sum : Summable a := by
    have hr : ‖Real.exp (-1)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_lt_one_iff.mpr (by norm_num)
    have hbase : Summable (fun m : ℕ ↦ (m : ℝ) ^ d * Real.exp (-1) ^ m) :=
      summable_pow_mul_geometric_of_norm_lt_one d hr
    have hshift : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ d * Real.exp (-1) ^ (k + 1)) :=
      hbase.comp_injective (add_left_injective 1)
    have hmul := hshift.mul_left (Real.exp 1)
    refine hmul.congr fun k ↦ ?_
    simp only [Nat.cast_add, Nat.cast_one, pow_succ, a]
    have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    calc
      Real.exp 1 * (((k : ℝ) + 1) ^ d * (Real.exp (-1) ^ k * Real.exp (-1)))
          = ((k : ℝ) + 1) ^ d * Real.exp (-1) ^ k * (Real.exp 1 * Real.exp (-1)) := by ring
      _ = ((k : ℝ) + 1) ^ d * Real.exp (-1) ^ k := by rw [hexp, mul_one]
  calc
    ∫⁻ x, ‖expNegNormWeight E x‖ₑ ∂μ
        = ∫⁻ x in univ, ‖expNegNormWeight E x‖ₑ ∂μ := by rw [Measure.restrict_univ]
    _ ≤ ∫⁻ x in ⋃ k : ℕ, A k, ‖expNegNormWeight E x‖ₑ ∂μ := lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ x in A k, ‖expNegNormWeight E x‖ₑ ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (a k) * μ (ball (0 : E) 1) := tsum_le_tsum hshell
    _ = (∑' k : ℕ, ENNReal.ofReal (a k)) * μ (ball (0 : E) 1) := ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (∑' k : ℕ, a k) * μ (ball (0 : E) 1) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg ha_nonneg ha_sum]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB₁_lt_top

/-- The polynomial decay/growth weight `x ↦ (1 + ‖x‖) ^ (-α)` on a seminormed additive group `E`. -/
@[expose] noncomputable def invOneAddNormPowWeight (E : Type*) [SeminormedAddCommGroup E]
    (α : ℝ) : E → ℝ :=
  fun x ↦ (1 + ‖x‖) ^ (-α)

/-- Definitional unfolding of `PaperLib.MeasureTheory.invOneAddNormPowWeight`. -/
theorem invOneAddNormPowWeight_def (E : Type*) [SeminormedAddCommGroup E] (α : ℝ) :
    invOneAddNormPowWeight E α = fun x ↦ (1 + ‖x‖) ^ (-α) := rfl

@[simp, grind =]
theorem invOneAddNormPowWeight_apply {E : Type*} [SeminormedAddCommGroup E] (α : ℝ) (x : E) :
    invOneAddNormPowWeight E α x = (1 + ‖x‖) ^ (-α) := rfl

private lemma one_add_norm_add_le_mul {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    1 + ‖x + y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
  have htri : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have hmul : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg x) (norm_nonneg y)
  linarith

private lemma one_add_norm_pos {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    0 < 1 + ‖x‖ :=
  add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x)

/-- Pointwise translation bound `(1 + ‖x + y‖) ^ (-α) ≤ (1 + ‖y‖) ^ α * (1 + ‖x‖) ^ (-α)` for
`0 ≤ α`. -/
theorem invOneAddNormPowWeight_add_le_of_nonneg {E : Type*} [SeminormedAddCommGroup E]
    {α : ℝ} (hα : 0 ≤ α) (x y : E) :
    invOneAddNormPowWeight E α (x + y) ≤ (1 + ‖y‖) ^ α * invOneAddNormPowWeight E α x := by
  simp only [invOneAddNormPowWeight_apply]
  have hbase : 1 + ‖x‖ ≤ (1 + ‖y‖) * (1 + ‖x + y‖) := by
    have h := one_add_norm_add_le_mul (x + y) (-y)
    simpa only [add_neg_cancel_right, norm_neg, mul_comm (1 + ‖x + y‖)] using h
  have hx_pos : 0 < 1 + ‖x‖ := one_add_norm_pos x
  have hxy_pos : 0 < 1 + ‖x + y‖ := one_add_norm_pos (x + y)
  have hy_nonneg : 0 ≤ 1 + ‖y‖ := (one_add_norm_pos y).le
  have hrpow : (1 + ‖x‖) ^ α ≤ (1 + ‖y‖) ^ α * (1 + ‖x + y‖) ^ α := by
    rw [← Real.mul_rpow hy_nonneg hxy_pos.le]
    exact Real.rpow_le_rpow hx_pos.le hbase hα
  have hx_rpow : 0 < (1 + ‖x‖) ^ α := Real.rpow_pos_of_pos hx_pos α
  have hxy_rpow : 0 < (1 + ‖x + y‖) ^ α := Real.rpow_pos_of_pos hxy_pos α
  rw [Real.rpow_neg hxy_pos.le, Real.rpow_neg hx_pos.le, inv_le_iff_one_le_mul₀ hxy_rpow]
  calc
    (1 : ℝ) = (1 + ‖x‖) ^ α * ((1 + ‖x‖) ^ α)⁻¹ := (mul_inv_cancel₀ hx_rpow.ne').symm
    _ ≤ ((1 + ‖y‖) ^ α * (1 + ‖x + y‖) ^ α) * ((1 + ‖x‖) ^ α)⁻¹ :=
      mul_le_mul_of_nonneg_right hrpow (inv_nonneg.mpr hx_rpow.le)
    _ = (1 + ‖y‖) ^ α * ((1 + ‖x‖) ^ α)⁻¹ * (1 + ‖x + y‖) ^ α := by ring

/-- `invOneAddNormPowWeight E α` is a weight function for every `α : ℝ` on any locally finite
measure space over a seminormed additive group with measurable open sets. -/
instance instIsWeightInvOneAddNormPowWeight {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) [IsLocallyFiniteMeasure μ]
    (α : ℝ) :
    IsWeight μ (invOneAddNormPowWeight E α) where
  measurable :=
    ((continuous_const.add continuous_norm).rpow_const fun x ↦
      Or.inl (one_add_norm_pos x).ne').measurable
  locallyIntegrable :=
    ((continuous_const.add continuous_norm).rpow_const fun x ↦
      Or.inl (one_add_norm_pos x).ne').locallyIntegrable
  ae_pos := .of_forall fun x ↦ Real.rpow_pos_of_pos (one_add_norm_pos x) (-α)

/-- When `α ≤ 0`, `invOneAddNormPowWeight E α` is a Beurling weight. -/
theorem isBeurlingWeight_invOneAddNormPowWeight {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) [IsLocallyFiniteMeasure μ]
    {α : ℝ} (hα : α ≤ 0) :
    IsBeurlingWeight μ (invOneAddNormPowWeight E α) where
  map_add_le x y := by
    simp only [invOneAddNormPowWeight_apply]
    calc
      (1 + ‖x + y‖) ^ (-α)
          ≤ ((1 + ‖x‖) * (1 + ‖y‖)) ^ (-α) :=
        Real.rpow_le_rpow (one_add_norm_pos (x + y)).le
          (one_add_norm_add_le_mul x y) (neg_nonneg.mpr hα)
      _ = (1 + ‖x‖) ^ (-α) * (1 + ‖y‖) ^ (-α) :=
        Real.mul_rpow (one_add_norm_pos x).le (one_add_norm_pos y).le
  one_le x := by
    simp only [invOneAddNormPowWeight_apply]
    exact Real.one_le_rpow (by linarith [norm_nonneg x]) (neg_nonneg.mpr hα)

/-- `invOneAddNormPowWeight E α` is translation-moderate for every `α : ℝ`. -/
instance instIsTranslationModerateInvOneAddNormPowWeight {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E) (α : ℝ) :
    IsTranslationModerate μ (invOneAddNormPowWeight E α) where
  exists_bound y := by
    rcases le_total 0 α with hα | hα
    · exact ⟨(1 + ‖y‖) ^ α, Real.rpow_pos_of_pos (one_add_norm_pos y) α,
        .of_forall fun x ↦ invOneAddNormPowWeight_add_le_of_nonneg hα x y⟩
    · refine ⟨(1 + ‖y‖) ^ (-α), Real.rpow_pos_of_pos (one_add_norm_pos y) (-α),
        .of_forall fun x ↦ ?_⟩
      simp only [invOneAddNormPowWeight_apply]
      calc
        (1 + ‖x + y‖) ^ (-α)
            ≤ ((1 + ‖x‖) * (1 + ‖y‖)) ^ (-α) :=
          Real.rpow_le_rpow (one_add_norm_pos (x + y)).le
            (one_add_norm_add_le_mul x y) (neg_nonneg.mpr hα)
        _ = (1 + ‖y‖) ^ (-α) * (1 + ‖x‖) ^ (-α) := by
          rw [Real.mul_rpow (one_add_norm_pos x).le (one_add_norm_pos y).le, mul_comm]

/-- On a finite-dimensional real normed space `E` with additive Haar measure `μ`, the polynomial
weight `(1 + ‖x‖) ^ (-α)` is globally integrable whenever `finrank ℝ E < α`. -/
theorem integrable_invOneAddNormPowWeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : (Module.finrank ℝ E : ℝ) < α) :
    Integrable (invOneAddNormPowWeight E α) μ := by
  have hcont : Continuous (invOneAddNormPowWeight E α) :=
    (continuous_const.add continuous_norm).rpow_const fun x ↦ Or.inl (one_add_norm_pos x).ne'
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  change ∫⁻ x, ‖invOneAddNormPowWeight E α x‖ₑ ∂μ < ⊤
  let d : ℕ := Module.finrank ℝ E
  have hα_pos : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg d) hα
  let B₁ : Set E := ball (0 : E) 1
  let D : ℕ → Set E := fun k ↦ ball (0 : E) ((2 : ℝ) ^ (k + 1)) \ ball (0 : E) ((2 : ℝ) ^ k)
  have hcov : (univ : Set E) ⊆ B₁ ∪ ⋃ k : ℕ, D k := fun x _ ↦ by
    classical
    rcases lt_or_ge ‖x‖ 1 with hx1 | hx1
    · exact Or.inl (by simpa only [B₁, mem_ball_zero_iff] using hx1)
    · have hex : ∃ m : ℕ, ‖x‖ < (2 : ℝ) ^ m := by
        refine ⟨⌊‖x‖⌋₊ + 1, (Nat.lt_floor_add_one ‖x‖).trans ?_⟩
        exact_mod_cast (⌊‖x‖⌋₊ + 1).lt_two_pow_self
      let m : ℕ := Nat.find hex
      have hm_spec : ‖x‖ < (2 : ℝ) ^ m := Nat.find_spec hex
      have hm_ne : m ≠ 0 := by
        intro hm0
        rw [hm0, pow_zero] at hm_spec
        linarith
      refine Or.inr <| mem_iUnion.mpr ⟨m - 1, ?_, ?_⟩
      · simpa only [mem_ball_zero_iff, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm_ne)]
          using hm_spec
      · have hmin := Nat.find_min hex (Nat.sub_one_lt hm_ne)
        simpa only [mem_ball_zero_iff] using hmin
  have hB₁_lt_top : μ B₁ < ⊤ :=
    (measure_mono ball_subset_closedBall).trans_lt
      (ProperSpace.isCompact_closedBall (0 : E) 1).measure_lt_top
  have hB₁_int : ∫⁻ x in B₁, ‖invOneAddNormPowWeight E α x‖ₑ ∂μ ≤ μ B₁ := by
    have hpt : ∀ x ∈ B₁, ‖invOneAddNormPowWeight E α x‖ₑ ≤ 1 := fun x _ ↦ by
      rw [invOneAddNormPowWeight_apply,
        Real.eNorm_eq_ofReal (Real.rpow_nonneg (one_add_norm_pos x).le _)]
      refine ENNReal.ofReal_le_one.mpr ?_
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x])
        (neg_nonpos.mpr hα_pos.le)
    exact (setLIntegral_mono' isOpen_ball.measurableSet hpt).trans_eq
      (by simp [B₁])
  let r : ℝ := (2 : ℝ) ^ ((d : ℝ) - α)
  let a : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ d * r ^ k
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by positivity
  have hshell : ∀ k : ℕ,
      ∫⁻ x in D k, ‖invOneAddNormPowWeight E α x‖ₑ ∂μ ≤ ENNReal.ofReal (a k) * μ B₁ := fun k ↦ by
    have hD_meas : MeasurableSet (D k) := isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
    have hpt : ∀ x ∈ D k,
        ‖invOneAddNormPowWeight E α x‖ₑ ≤ ENNReal.ofReal (((2 : ℝ) ^ (-α)) ^ k) := fun x hx ↦ by
      have hxk : (2 : ℝ) ^ k ≤ ‖x‖ := by simpa only [mem_ball_zero_iff, not_lt] using hx.2
      rw [invOneAddNormPowWeight_apply,
        Real.eNorm_eq_ofReal (Real.rpow_nonneg (one_add_norm_pos x).le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        (1 + ‖x‖) ^ (-α) ≤ ((2 : ℝ) ^ k) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hα_pos.le)
        _ = ((2 : ℝ) ^ (-α)) ^ k := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm,
            Real.rpow_mul zero_le_two, Real.rpow_natCast]
    have hμD : μ (D k) ≤ ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ d) * μ B₁ :=
      (measure_mono sdiff_subset).trans_eq (μ.addHaar_ball_of_pos 0 (by positivity))
    have halg : ((2 : ℝ) ^ (-α)) ^ k * ((2 : ℝ) ^ (k + 1)) ^ d = a k := by
      have hpow_d : ((2 : ℝ) ^ (k + 1)) ^ d = (2 : ℝ) ^ d * ((2 : ℝ) ^ (d : ℝ)) ^ k := by
        rw [pow_succ, mul_pow, mul_comm, ← Real.rpow_natCast (2 : ℝ) d, Real.rpow_natCast,
          ← pow_mul, mul_comm k d, pow_mul]
      have hr_eq : (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (d : ℝ) = r := by
        rw [← Real.rpow_add zero_lt_two, neg_add_eq_sub]
      rw [hpow_d, ← mul_assoc, mul_comm (((2 : ℝ) ^ (-α)) ^ k) ((2 : ℝ) ^ d), mul_assoc,
        ← mul_pow, hr_eq]
    calc
      ∫⁻ x in D k, ‖invOneAddNormPowWeight E α x‖ₑ ∂μ
          ≤ ∫⁻ _ in D k, ENNReal.ofReal (((2 : ℝ) ^ (-α)) ^ k) ∂μ := setLIntegral_mono' hD_meas hpt
      _ = ENNReal.ofReal (((2 : ℝ) ^ (-α)) ^ k) * μ (D k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (-α)) ^ k) *
            (ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ d) * μ B₁) := by gcongr
      _ = ENNReal.ofReal (a k) * μ B₁ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), halg]
  have ha_sum : Summable a := by
    have hr_nonneg : 0 ≤ r := by positivity
    have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hα)
    exact (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left ((2 : ℝ) ^ d)
  have hsum_lt_top : (∑' k : ℕ, ∫⁻ x in D k, ‖invOneAddNormPowWeight E α x‖ₑ ∂μ) < ⊤ := by
    calc
      ∑' k : ℕ, ∫⁻ x in D k, ‖invOneAddNormPowWeight E α x‖ₑ ∂μ
          ≤ ∑' k : ℕ, ENNReal.ofReal (a k) * μ B₁ := tsum_le_tsum hshell
      _ = (∑' k : ℕ, ENNReal.ofReal (a k)) * μ B₁ := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (∑' k : ℕ, a k) * μ B₁ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg ha_nonneg ha_sum]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB₁_lt_top
  calc
    ∫⁻ x, ‖invOneAddNormPowWeight E α x‖ₑ ∂μ
        = ∫⁻ x in univ, ‖invOneAddNormPowWeight E α x‖ₑ ∂μ := by rw [Measure.restrict_univ]
    _ ≤ ∫⁻ x in B₁ ∪ ⋃ k : ℕ, D k, ‖invOneAddNormPowWeight E α x‖ₑ ∂μ := lintegral_mono_set hcov
    _ ≤ (∫⁻ x in B₁, ‖invOneAddNormPowWeight E α x‖ₑ ∂μ) +
          ∫⁻ x in ⋃ k : ℕ, D k, ‖invOneAddNormPowWeight E α x‖ₑ ∂μ := lintegral_union_le _ _ _
    _ ≤ μ B₁ + ∑' k : ℕ, ∫⁻ x in D k, ‖invOneAddNormPowWeight E α x‖ₑ ∂μ :=
      add_le_add hB₁_int (lintegral_iUnion_le _ _)
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hB₁_lt_top, hsum_lt_top⟩

/-- Negative benchmark witness on `ℝ`: the integrable weight `expNegNormWeight ℝ` (`x ↦ exp (-|x|)`)
is not a Beurling weight because `exp (-1) < 1`. -/
theorem not_isBeurlingWeight_expNegNormWeight_real :
    ¬ IsBeurlingWeight (volume : Measure ℝ) (expNegNormWeight ℝ) := by
  intro h
  have h1 : 1 ≤ expNegNormWeight ℝ 1 := h.one_le 1
  have hlt : expNegNormWeight ℝ 1 < 1 := by
    rw [expNegNormWeight_apply, norm_one]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Negative benchmark witness on `ℝ`: the Beurling weight `expNormWeight ℝ` (`x ↦ exp |x|`) is not
integrable with respect to Lebesgue measure `volume`. -/
theorem not_integrable_expNormWeight_real :
    ¬ Integrable (expNormWeight ℝ) (volume : Measure ℝ) := by
  intro hint
  have hconst : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume : Measure ℝ) :=
    hint.mono' aestronglyMeasurable_const
      (.of_forall fun x ↦ by
        rw [norm_one, expNormWeight_apply]
        exact Real.one_le_exp (norm_nonneg x))
  have hfin : IsFiniteMeasure (volume : Measure ℝ) :=
    (integrable_const_iff_isFiniteMeasure one_ne_zero).mp hconst
  exact absurd (measure_lt_top (volume : Measure ℝ) univ) (by simp)

end ConcreteWeights

end PaperLib.MeasureTheory
