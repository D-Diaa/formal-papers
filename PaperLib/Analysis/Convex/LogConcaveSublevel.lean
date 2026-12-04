module

public import PaperLib.Analysis.Convex.LogConcave
public import PaperLib.Geometry.IsotropicConvex.LogConcaveIsotropic
public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Prékopa–Leindler Inheritance, Sublevel Log-Concavity, and Universal Tail Bounds

This module develops Prékopa–Leindler inheritance for `Convex.LogConcaveOn` densities and
`MeasureTheory.IsLogConcaveMeasure`, log-concavity of sublevel and superlevel measures of convex
and concave functions, a one-dimensional symmetric survival submultiplicativity inequality and
second-moment bound, and the universal $e^{-1}$ sublevel extraction inequality at the expectation.

## Main declarations

* `Convex.logConcave_ofReal_ite_of_logConcaveOn`,
  `Convex.logConcave_ofReal_indicator_of_logConcaveOn`: extended-real `TauCeti.LogConcave` lifting
  of `Convex.LogConcaveOn` densities on convex domains.
* `MeasureTheory.Measure.HasPrekopaLeindler.withDensity_logConcaveOn_ite`,
  `MeasureTheory.Measure.HasPrekopaLeindler.restrict_withDensity_logConcaveOn`,
  `MeasureTheory.IsLogConcaveMeasure.hasPrekopaLeindler`: Prékopa–Leindler inheritance for
  log-concave densities and `IsLogConcaveMeasure`.
* `ConvexOn.logConcave_measure_sublevel_le`, `ConvexOn.logConcave_measure_sublevel_lt`,
  `ConcaveOn.logConcave_measure_superlevel_le`, `ConcaveOn.logConcave_measure_superlevel_lt`:
  log-concavity of sublevel and superlevel measures for any Prékopa–Leindler measure.
* `MeasureTheory.Measure.measureReal_abs_gt_add_le_mul`,
  `MeasureTheory.Measure.integrable_abs_of_isNegInvariant_hasPrekopaLeindler`,
  `MeasureTheory.Measure.integrable_sq_of_isNegInvariant_hasPrekopaLeindler`,
  `MeasureTheory.Measure.integral_sq_le_two_mul_integral_abs_sq`: one-dimensional symmetric
  survival submultiplicativity $S(s + t) \le S(s) S(t)$ and second-moment bound
  $\int x^2\,d\nu \le 2 (\int |x|\,d\nu)^2$.
* `ConvexOn.measureReal_sublevel_self_le`,
  `ConvexOn.exp_neg_one_le_measureReal_sublevel_integral`,
  `ConvexOn.exp_neg_one_le_measureReal_sublevel_lt_integral_add`: universal $e^{-1}$ sublevel
  bound $\nu\{f \le \int f\,d\nu\} \ge e^{-1}$ for probability measures satisfying
  Prékopa–Leindler.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Convex

section LogConcaveLift

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Extending a `LogConcaveOn s g` function by `0` outside its convex domain `s` yields a
`TauCeti.LogConcave` extended-real function. -/
theorem logConcave_ofReal_ite_of_logConcaveOn {s : Set E} [DecidablePred (· ∈ s)]
    {g : E → ℝ} (hg : LogConcaveOn s g) :
    TauCeti.LogConcave fun x : E ↦ ENNReal.ofReal (if x ∈ s then g x else 0) := by
  rw [TauCeti.logConcave_def]
  intro x y a b ha hb hab
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · have hxy : a • x + b • y ∈ s := hg.convex hx hy ha hb hab
      have hgx : 0 ≤ g x := hg.nonneg hx
      have hgy : 0 ≤ g y := hg.nonneg hy
      simp only [hx, hy, hxy, ↓reduceIte]
      rw [ENNReal.ofReal_rpow_of_nonneg hgx ha, ENNReal.ofReal_rpow_of_nonneg hgy hb,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hgx a)]
      exact ENNReal.ofReal_le_ofReal (hg.apply_ge hx hy ha hb hab)
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1
        simp [hx]
      · simp only [hy, ↓reduceIte, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hb_pos,
          mul_zero, zero_le]
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      by_cases hy : y ∈ s <;> simp [hy]
    · simp only [hx, ↓reduceIte, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos ha_pos,
        zero_mul, zero_le]

/-- The indicator of `ENNReal.ofReal (g x)` on `s` is `TauCeti.LogConcave` whenever
`Convex.LogConcaveOn s g`. -/
theorem logConcave_ofReal_indicator_of_logConcaveOn {s : Set E} {g : E → ℝ}
    (hg : LogConcaveOn s g) :
    TauCeti.LogConcave (s.indicator fun x : E ↦ ENNReal.ofReal (g x)) := by
  classical
  have hfun : (s.indicator fun x : E ↦ ENNReal.ofReal (g x)) =
      fun x : E ↦ ENNReal.ofReal (if x ∈ s then g x else 0) := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hfun]
  exact logConcave_ofReal_ite_of_logConcaveOn hg

end LogConcaveLift

end Convex

namespace MeasureTheory

namespace Measure

section PrekopaInheritance

/-- Weighting a Prékopa–Leindler measure by `ENNReal.ofReal (if x ∈ s then g x else 0)` for a
`Convex.LogConcaveOn s g` function preserves `HasPrekopaLeindler θ` (`θ ∈ [0, 1]`). -/
theorem HasPrekopaLeindler.withDensity_logConcaveOn_ite {E : Type*} [AddCommMonoid E]
    [Module ℝ E] [MeasurableSpace E] {μ : Measure E} {θ : ℝ} (hμ : μ.HasPrekopaLeindler θ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {s : Set E} [DecidablePred (· ∈ s)] {g : E → ℝ}
    (hg : Convex.LogConcaveOn s g)
    (hmeas : Measurable fun x : E ↦ ENNReal.ofReal (if x ∈ s then g x else 0)) :
    (μ.withDensity fun x : E ↦ ENNReal.ofReal (if x ∈ s then g x else 0)).HasPrekopaLeindler θ :=
  hμ.withDensity hθ₀ hθ₁ hmeas (Convex.logConcave_ofReal_ite_of_logConcaveOn hg)

/-- Restricting a Prékopa–Leindler measure to a measurable set `s` and weighting by a measurable
`Convex.LogConcaveOn s g` density preserves `HasPrekopaLeindler θ` (`θ ∈ [0, 1]`). -/
theorem HasPrekopaLeindler.restrict_withDensity_logConcaveOn {E : Type*} [AddCommMonoid E]
    [Module ℝ E] [MeasurableSpace E] {μ : Measure E} {θ : ℝ} (hμ : μ.HasPrekopaLeindler θ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {s : Set E} (hs : MeasurableSet s) {g : E → ℝ}
    (hg : Convex.LogConcaveOn s g) (hg_meas : Measurable fun x : E ↦ ENNReal.ofReal (g x)) :
    ((μ.restrict s).withDensity fun x : E ↦ ENNReal.ofReal (g x)).HasPrekopaLeindler θ := by
  rw [← withDensity_indicator hs]
  exact hμ.withDensity hθ₀ hθ₁ (hg_meas.indicator hs)
    (Convex.logConcave_ofReal_indicator_of_logConcaveOn hg)

/-- An additive Haar measure restricted to a measurable convex set `s` and weighted by a
measurable `Convex.LogConcaveOn s g` density satisfies `HasPrekopaLeindler θ` for all
`θ ∈ [0, 1]`. -/
theorem hasPrekopaLeindler_withDensity_logConcaveOn_of_isAddHaarMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} (hs : MeasurableSet s) {g : E → ℝ} (hg : Convex.LogConcaveOn s g)
    (hg_meas : Measurable fun x : E ↦ ENNReal.ofReal (g x)) {θ : ℝ} (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) :
    ((μ.restrict s).withDensity fun x : E ↦ ENNReal.ofReal (g x)).HasPrekopaLeindler θ :=
  (hasPrekopaLeindler_of_isAddHaarMeasure μ hθ₀ hθ₁).restrict_withDensity_logConcaveOn hθ₀ hθ₁ hs
    hg hg_meas

/-- Lebesgue volume restricted to a measurable convex set `s` and weighted by a measurable
`Convex.LogConcaveOn s g` density satisfies `HasPrekopaLeindler θ` for all `θ ∈ [0, 1]`. -/
theorem hasPrekopaLeindler_volume_withDensity_logConcaveOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s : Set E} (hs : MeasurableSet s) {g : E → ℝ}
    (hg : Convex.LogConcaveOn s g) (hg_meas : Measurable fun x : E ↦ ENNReal.ofReal (g x))
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ((volume.restrict s : Measure E).withDensity fun x : E ↦
      ENNReal.ofReal (g x)).HasPrekopaLeindler θ :=
  (TauCeti.hasPrekopaLeindler_volume E hθ₀ hθ₁).restrict_withDensity_logConcaveOn hθ₀ hθ₁ hs hg
    hg_meas

end PrekopaInheritance

end Measure

/-- Every log-concave probability measure satisfies `HasPrekopaLeindler θ` for all `θ ∈ [0, 1]`. -/
theorem IsLogConcaveMeasure.hasPrekopaLeindler
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} (hν : IsLogConcaveMeasure ν)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ν.HasPrekopaLeindler θ := by
  obtain ⟨_, f, hf_meas, hflc, hν_eq⟩ := (isLogConcaveMeasure_def ν).mp hν
  rw [hν_eq]
  exact (TauCeti.hasPrekopaLeindler_volume E hθ₀ hθ₁).withDensity hθ₀ hθ₁ hf_meas hflc

end MeasureTheory

namespace Convex

/-- The uniform probability measure on a compact convex body with nonempty interior satisfies
`HasPrekopaLeindler θ` for all `θ ∈ [0, 1]`. -/
theorem hasPrekopaLeindler_uniformBodyMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {K : Set E} (hKc : Convex ℝ K) (hKcomp : IsCompact K)
    (hKint : (interior K).Nonempty) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (uniformBodyMeasure K).HasPrekopaLeindler θ :=
  (isLogConcaveMeasure_uniformBodyMeasure hKc hKcomp hKint).hasPrekopaLeindler hθ₀ hθ₁

end Convex

namespace ProbabilityTheory

/-- The standard Gaussian measure on a finite-dimensional real inner product space is symmetric
under negation (`IsNegInvariant`). -/
theorem isNegInvariant_stdGaussian
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    (stdGaussian E).IsNegInvariant := by
  let negIso : E ≃ₗᵢ[ℝ] E :=
    { (-LinearMap.id : E →ₗ[ℝ] E) with
      invFun := fun x ↦ -x
      left_inv := neg_neg
      right_inv := neg_neg
      norm_map' := norm_neg }
  refine ⟨?_⟩
  have hfn : (negIso : E → E) = Neg.neg := rfl
  rw [Measure.neg_def, ← hfn]
  exact stdGaussian_map (E := E) negIso

end ProbabilityTheory

section SublevelLogConcave

private lemma logConcave_measure_family
    {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E] {ν : Measure E}
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) (A : ℝ → Set E)
    (hA_meas : ∀ t : ℝ, MeasurableSet (A t))
    (hA_conv : ∀ t₁ t₂ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      ∀ x ∈ A t₁, ∀ y ∈ A t₂, a • x + b • y ∈ A (a • t₁ + b • t₂)) :
    TauCeti.LogConcave fun t : ℝ ↦ ν (A t) := by
  rw [TauCeti.logConcave_def]
  intro t₁ t₂ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp
    · have hb1 : b ≤ 1 := by linarith
      have ha_eq : 1 - b = a := by linarith
      let f₁ : E → ℝ≥0∞ := (A t₁).indicator fun _ ↦ 1
      let g₁ : E → ℝ≥0∞ := (A t₂).indicator fun _ ↦ 1
      let h₁ : E → ℝ≥0∞ := (A (a • t₁ + b • t₂)).indicator fun _ ↦ 1
      have hpt : ∀ x y : E,
          (f₁ x).rpow (1 - b) * (g₁ y).rpow b ≤ h₁ ((1 - b) • x + b • y) := by
        intro x y
        by_cases hx : x ∈ A t₁
        · by_cases hy : y ∈ A t₂
          · have hxy : (1 - b) • x + b • y ∈ A (a • t₁ + b • t₂) := by
              rw [ha_eq]
              exact hA_conv t₁ t₂ a b ha_pos hb_pos hab x hx y hy
            simp only [f₁, g₁, h₁, indicator_of_mem hx, indicator_of_mem hy,
              indicator_of_mem hxy, ENNReal.rpow_eq_pow, ENNReal.one_rpow, mul_one, le_refl]
          · simp only [g₁, indicator_of_notMem hy, ENNReal.rpow_eq_pow,
              ENNReal.zero_rpow_of_pos hb_pos, mul_zero, zero_le]
        · have h1θ : 0 < 1 - b := ha_eq ▸ ha_pos
          simp only [f₁, indicator_of_notMem hx, ENNReal.rpow_eq_pow,
            ENNReal.zero_rpow_of_pos h1θ, zero_mul, zero_le]
      have hPL := (Measure.hasPrekopaLeindler_def _ _).mp (hν hb hb1)
        (measurable_const.indicator (hA_meas t₁))
        (measurable_const.indicator (hA_meas t₂))
        (measurable_const.indicator (hA_meas (a • t₁ + b • t₂))) hpt
      have hI₁ : ∫⁻ x, f₁ x ∂ν = ν (A t₁) := by
        dsimp [f₁]; rw [lintegral_indicator (hA_meas t₁), setLIntegral_one]
      have hI₂ : ∫⁻ y, g₁ y ∂ν = ν (A t₂) := by
        dsimp [g₁]; rw [lintegral_indicator (hA_meas t₂), setLIntegral_one]
      have hI₃ : ∫⁻ z, h₁ z ∂ν = ν (A (a • t₁ + b • t₂)) := by
        rw [show h₁ = (A (a • t₁ + b • t₂)).indicator fun _ ↦ 1 from rfl,
          lintegral_indicator (hA_meas (a • t₁ + b • t₂)), setLIntegral_one]
      rw [hI₁, hI₂, hI₃, ha_eq] at hPL
      simpa only [ENNReal.rpow_eq_pow] using hPL

/-- On any Prékopa–Leindler measure space, the non-strict sublevel measure
`t ↦ ν {x ∈ s | f x ≤ t}` of a measurable function `f` convex on a measurable set `s` is
`TauCeti.LogConcave`. -/
theorem ConvexOn.logConcave_measure_sublevel_le_on
    {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E] {ν : Measure E}
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ)
    {s : Set E} (hs : MeasurableSet s) {f : E → ℝ} (hf_meas : Measurable f)
    (hf_conv : ConvexOn ℝ s f) :
    TauCeti.LogConcave fun t : ℝ ↦ ν {x ∈ s | f x ≤ t} := by
  refine logConcave_measure_family hν (fun t ↦ {x ∈ s | f x ≤ t})
    (fun _ ↦ hs.inter (measurableSet_Iic.preimage hf_meas)) ?_
  intro t₁ t₂ a b ha hb hab x hx y hy
  refine ⟨hf_conv.1 hx.1 hy.1 ha.le hb.le hab, ?_⟩
  calc f (a • x + b • y)
      ≤ a • f x + b • f y := hf_conv.2 hx.1 hy.1 ha.le hb.le hab
    _ ≤ a • t₁ + b • t₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha.le) (mul_le_mul_of_nonneg_left hy.2 hb.le)

/-- On any Prékopa–Leindler measure space, the sublevel measure `t ↦ ν {x | f x ≤ t}` of a
globally convex measurable function `f : E → ℝ` is `TauCeti.LogConcave`. -/
theorem ConvexOn.logConcave_measure_sublevel_le
    {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E] {ν : Measure E}
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_conv : ConvexOn ℝ univ f) :
    TauCeti.LogConcave fun t : ℝ ↦ ν {x : E | f x ≤ t} := by
  simpa using hf_conv.logConcave_measure_sublevel_le_on hν MeasurableSet.univ hf_meas

/-- On any Prékopa–Leindler measure space, the strict sublevel measure `t ↦ ν {x ∈ s | f x < t}`
of a measurable function `f` convex on a measurable set `s` is `TauCeti.LogConcave`. -/
theorem ConvexOn.logConcave_measure_sublevel_lt_on
    {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E] {ν : Measure E}
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ)
    {s : Set E} (hs : MeasurableSet s) {f : E → ℝ} (hf_meas : Measurable f)
    (hf_conv : ConvexOn ℝ s f) :
    TauCeti.LogConcave fun t : ℝ ↦ ν {x ∈ s | f x < t} := by
  refine logConcave_measure_family hν (fun t ↦ {x ∈ s | f x < t})
    (fun _ ↦ hs.inter (measurableSet_Iio.preimage hf_meas)) ?_
  intro t₁ t₂ a b ha hb hab x hx y hy
  refine ⟨hf_conv.1 hx.1 hy.1 ha.le hb.le hab, ?_⟩
  calc f (a • x + b • y)
      ≤ a • f x + b • f y := hf_conv.2 hx.1 hy.1 ha.le hb.le hab
    _ < a • t₁ + b • t₂ :=
        add_lt_add (mul_lt_mul_of_pos_left hx.2 ha) (mul_lt_mul_of_pos_left hy.2 hb)

/-- On any Prékopa–Leindler measure space, the strict sublevel measure `t ↦ ν {x | f x < t}` of
a globally convex measurable function `f : E → ℝ` is `TauCeti.LogConcave`. -/
theorem ConvexOn.logConcave_measure_sublevel_lt
    {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E] {ν : Measure E}
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_conv : ConvexOn ℝ univ f) :
    TauCeti.LogConcave fun t : ℝ ↦ ν {x : E | f x < t} := by
  simpa using hf_conv.logConcave_measure_sublevel_lt_on hν MeasurableSet.univ hf_meas

/-- On any Prékopa–Leindler measure space, the non-strict superlevel measure
`t ↦ ν {x ∈ s | t ≤ g x}` of a measurable function `g` concave on a measurable set `s` is
`TauCeti.LogConcave`. -/
theorem ConcaveOn.logConcave_measure_superlevel_le_on
    {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E] {ν : Measure E}
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ)
    {s : Set E} (hs : MeasurableSet s) {g : E → ℝ} (hg_meas : Measurable g)
    (hg_conc : ConcaveOn ℝ s g) :
    TauCeti.LogConcave fun t : ℝ ↦ ν {x ∈ s | t ≤ g x} := by
  have hcomp := (hg_conc.neg.logConcave_measure_sublevel_le_on hν hs hg_meas.neg).comp_linearMap
    (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have heq : ((fun t : ℝ ↦ ν {x ∈ s | (-g) x ≤ t}) ∘ (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)) =
      fun t : ℝ ↦ ν {x ∈ s | t ≤ g x} := by
    ext t
    simp only [Function.comp_apply, LinearMap.neg_apply, LinearMap.id_apply, Pi.neg_apply,
      neg_le_neg_iff]
  rwa [heq] at hcomp

/-- On any Prékopa–Leindler measure space, the non-strict superlevel measure
`t ↦ ν {x | t ≤ g x}` of a globally concave measurable function `g : E → ℝ` is
`TauCeti.LogConcave`. -/
theorem ConcaveOn.logConcave_measure_superlevel_le
    {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E] {ν : Measure E}
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ)
    {g : E → ℝ} (hg_meas : Measurable g) (hg_conc : ConcaveOn ℝ univ g) :
    TauCeti.LogConcave fun t : ℝ ↦ ν {x : E | t ≤ g x} := by
  simpa using hg_conc.logConcave_measure_superlevel_le_on hν MeasurableSet.univ hg_meas

/-- On any Prékopa–Leindler measure space, the strict superlevel measure
`t ↦ ν {x ∈ s | t < g x}` of a measurable function `g` concave on a measurable set `s` is
`TauCeti.LogConcave`. -/
theorem ConcaveOn.logConcave_measure_superlevel_lt_on
    {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E] {ν : Measure E}
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ)
    {s : Set E} (hs : MeasurableSet s) {g : E → ℝ} (hg_meas : Measurable g)
    (hg_conc : ConcaveOn ℝ s g) :
    TauCeti.LogConcave fun t : ℝ ↦ ν {x ∈ s | t < g x} := by
  have hcomp := (hg_conc.neg.logConcave_measure_sublevel_lt_on hν hs hg_meas.neg).comp_linearMap
    (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have heq : ((fun t : ℝ ↦ ν {x ∈ s | (-g) x < t}) ∘ (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)) =
      fun t : ℝ ↦ ν {x ∈ s | t < g x} := by
    ext t
    simp only [Function.comp_apply, LinearMap.neg_apply, LinearMap.id_apply, Pi.neg_apply,
      neg_lt_neg_iff]
  rwa [heq] at hcomp

/-- On any Prékopa–Leindler measure space, the strict superlevel measure
`t ↦ ν {x | t < g x}` of a globally concave measurable function `g : E → ℝ` is
`TauCeti.LogConcave`. -/
theorem ConcaveOn.logConcave_measure_superlevel_lt
    {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E] {ν : Measure E}
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ)
    {g : E → ℝ} (hg_meas : Measurable g) (hg_conc : ConcaveOn ℝ univ g) :
    TauCeti.LogConcave fun t : ℝ ↦ ν {x : E | t < g x} := by
  simpa using hg_conc.logConcave_measure_superlevel_lt_on hν MeasurableSet.univ hg_meas

/-- Specialization of `ConvexOn.logConcave_measure_sublevel_le` to `IsLogConcaveMeasure`. -/
theorem ConvexOn.logConcave_measure_sublevel_le_of_isLogConcaveMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} (hν : IsLogConcaveMeasure ν)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_conv : ConvexOn ℝ univ f) :
    TauCeti.LogConcave fun t : ℝ ↦ ν {x : E | f x ≤ t} :=
  hf_conv.logConcave_measure_sublevel_le (fun _ h0 h1 ↦ hν.hasPrekopaLeindler h0 h1) hf_meas

/-- Specialization of `ConvexOn.logConcave_measure_sublevel_lt` to `IsLogConcaveMeasure`. -/
theorem ConvexOn.logConcave_measure_sublevel_lt_of_isLogConcaveMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} (hν : IsLogConcaveMeasure ν)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_conv : ConvexOn ℝ univ f) :
    TauCeti.LogConcave fun t : ℝ ↦ ν {x : E | f x < t} :=
  hf_conv.logConcave_measure_sublevel_lt (fun _ h0 h1 ↦ hν.hasPrekopaLeindler h0 h1) hf_meas

end SublevelLogConcave

namespace MeasureTheory

namespace Measure

section SymmetricSecondMoment

private lemma rpow_one_sub_mul_rpow_eq_self (x : ℝ≥0∞) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    x.rpow (1 - θ) * x.rpow θ = x := by
  simp only [ENNReal.rpow_eq_pow]
  rcases eq_or_ne x 0 with rfl | hx0
  · rcases eq_or_lt_of_le hθ₀ with rfl | hθ_pos
    · simp
    · simp [ENNReal.zero_rpow_of_pos hθ_pos]
  · rcases eq_or_ne x ∞ with rfl | hx_top
    · rcases eq_or_lt_of_le hθ₀ with rfl | hθ_pos
      · simp
      · rcases eq_or_lt_of_le hθ₁ with rfl | hθ_lt1
        · simp
        · simp [ENNReal.top_rpow_of_pos hθ_pos, ENNReal.top_rpow_of_pos (sub_pos.mpr hθ_lt1)]
    · rw [← ENNReal.rpow_add _ _ hx0 hx_top, sub_add_cancel, ENNReal.rpow_one]

/-- If a finite measure `ν` on `ℝ` satisfies Prékopa–Leindler for all `θ ∈ [0, 1]` and gives
positive mass to `{0}`, then `ν (Ioi 0) = 0`. -/
theorem measure_Ioi_eq_zero_of_singleton_zero_pos
    {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hPL : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) (h0 : 0 < ν {0}) :
    ν (Ioi 0) = 0 := by
  by_contra hpos
  have hIoi_cover : Ioi (0 : ℝ) = ⋃ k : ℤ, Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    refine ⟨fun hx ↦ ?_, fun ⟨k, hx1, _⟩ ↦ lt_trans (zpow_pos (by norm_num) k) hx1⟩
    let k : ℤ := ⌈Real.log x / Real.log 2⌉ - 1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : (k : ℝ) * Real.log 2 < Real.log x := (lt_div_iff₀ hlog2).mp <| by
      have := Int.ceil_lt_add_one (Real.log x / Real.log 2)
      push_cast [k]; linarith
    have hle : Real.log x ≤ ((k + 1 : ℤ) : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp <| by
      have := Int.le_ceil (Real.log x / Real.log 2)
      push_cast [k]; linarith
    refine ⟨k, ?_, ?_⟩
    · rw [← Real.rpow_intCast 2 k, Real.rpow_def_of_pos (by norm_num), mul_comm]
      exact (Real.exp_lt_exp.mpr hlt).trans_eq (Real.exp_log hx)
    · rw [← Real.rpow_intCast 2 (k + 1), Real.rpow_def_of_pos (by norm_num), mul_comm]
      exact (Real.exp_log hx).symm.trans_le (Real.exp_le_exp.mpr hle)
  have hnull : ¬ ∀ k : ℤ, ν (Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) = 0 := fun hall ↦
    hpos (by rw [hIoi_cover, measure_iUnion_null hall])
  push Not at hnull
  obtain ⟨k, hk_ne⟩ := hnull
  have hk_pos : 0 < ν (Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) := pos_iff_ne_zero.mpr hk_ne
  let I : ℕ → Set ℝ := fun m ↦ Ioc ((2 : ℝ) ^ (k - (m : ℤ))) ((2 : ℝ) ^ (k + 1 - (m : ℤ)))
  have hI_meas : ∀ m : ℕ, MeasurableSet (I m) := fun _ ↦ measurableSet_Ioc
  have hdisj : ∀ a b : ℕ, a < b → Disjoint (I a) (I b) := fun a b hab ↦
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      (hx₁.1.trans_le (hx₂.2.trans (zpow_le_zpow_right₀ (by norm_num) (by omega)))).false
  have hI_disj : Pairwise fun m₁ m₂ : ℕ ↦ Disjoint (I m₁) (I m₂) := by
    intro m₁ m₂ hm
    rcases lt_or_gt_of_ne hm with hlt | hlt
    · exact hdisj m₁ m₂ hlt
    · exact (hdisj m₂ m₁ hlt).symm
  have hI_lb : ∀ m : ℕ,
      (ν {0}).rpow (1 - (1 / 2 : ℝ) ^ m) * (ν (I 0)).rpow ((1 / 2 : ℝ) ^ m) ≤ ν (I m) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp [I]
    · let θ : ℝ := (1 / 2 : ℝ) ^ m
      have hθ₀ : 0 ≤ θ := by positivity
      have hθ₁ : θ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hθ_pos : 0 < θ := by positivity
      let f₁ : ℝ → ℝ≥0∞ := ({0} : Set ℝ).indicator fun _ ↦ 1
      let g₁ : ℝ → ℝ≥0∞ := (I 0).indicator fun _ ↦ 1
      let h₁ : ℝ → ℝ≥0∞ := (I m).indicator fun _ ↦ 1
      have hpt : ∀ x y : ℝ,
          (f₁ x).rpow (1 - θ) * (g₁ y).rpow θ ≤ h₁ ((1 - θ) • x + θ • y) := by
        intro x y
        by_cases hx : x ∈ ({0} : Set ℝ)
        · by_cases hy : y ∈ I 0
          · obtain rfl := hx
            have h2m : θ = (2 : ℝ) ^ (-(m : ℤ)) := by
              dsimp [θ]; rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
            have hy' : (2 : ℝ) ^ k < y ∧ y ≤ (2 : ℝ) ^ (k + 1) := by simpa [I] using hy
            have hxy : (1 - θ) • (0 : ℝ) + θ • y ∈ I m := by
              simp only [smul_eq_mul, mul_zero, zero_add, h2m, I, mem_Ioc]
              refine ⟨?_, ?_⟩
              · rw [show k - (m : ℤ) = -(m : ℤ) + k by ring,
                  zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                exact mul_lt_mul_of_pos_left hy'.1
                  (zpow_pos (by norm_num : (0 : ℝ) < 2) (-(m : ℤ)))
              · rw [show k + 1 - (m : ℤ) = -(m : ℤ) + (k + 1) by ring,
                  zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                exact mul_le_mul_of_nonneg_left hy'.2
                  (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(m : ℤ)))
            simp only [f₁, g₁, h₁, indicator_of_mem (mem_singleton (0 : ℝ)), indicator_of_mem hy,
              indicator_of_mem hxy, ENNReal.rpow_eq_pow, ENNReal.one_rpow, mul_one, le_refl]
          · simp only [g₁, indicator_of_notMem hy, ENNReal.rpow_eq_pow,
              ENNReal.zero_rpow_of_pos hθ_pos, mul_zero, zero_le]
        · have h1θ : 0 < 1 - θ := sub_pos.mpr <| pow_lt_one₀ (by norm_num) (by norm_num) hm_pos.ne'
          simp only [f₁, indicator_of_notMem hx, ENNReal.rpow_eq_pow,
            ENNReal.zero_rpow_of_pos h1θ, zero_mul, zero_le]
      have hPLm := (hasPrekopaLeindler_def _ _).mp (hPL hθ₀ hθ₁)
        (measurable_const.indicator (measurableSet_singleton 0))
        (measurable_const.indicator (hI_meas 0))
        (measurable_const.indicator (hI_meas m)) hpt
      have hfI : ∫⁻ x, f₁ x ∂ν = ν {0} := by
        dsimp [f₁]; rw [lintegral_indicator (measurableSet_singleton 0), setLIntegral_one]
      have hgI : ∫⁻ y, g₁ y ∂ν = ν (I 0) := by
        dsimp [g₁]; rw [lintegral_indicator (hI_meas 0), setLIntegral_one]
      have hhI : ∫⁻ z, h₁ z ∂ν = ν (I m) := by
        dsimp [h₁]; rw [lintegral_indicator (hI_meas m), setLIntegral_one]
      rwa [hfI, hgI, hhI] at hPLm
  have hpow_lim : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1_lim : Tendsto (fun m : ℕ ↦ 1 - (1 / 2 : ℝ) ^ m) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hpow_lim
  have hI0_pos : 0 < ν (I 0) := by simpa [I] using hk_pos
  have h0_real : 0 < ν.real {0} :=
    ENNReal.toReal_pos h0.ne' (measure_ne_top ν _)
  have hI0_real : 0 < ν.real (I 0) :=
    ENNReal.toReal_pos hI0_pos.ne' (measure_ne_top ν _)
  have hlim_lb : Tendsto
      (fun m : ℕ ↦ (ν {0}).rpow (1 - (1 / 2 : ℝ) ^ m) * (ν (I 0)).rpow ((1 / 2 : ℝ) ^ m))
      atTop (𝓝 (ν {0})) := by
    have hprod_real : Tendsto (fun m : ℕ ↦
        (ν.real {0}) ^ (1 - (1 / 2 : ℝ) ^ m) * (ν.real (I 0)) ^ ((1 / 2 : ℝ) ^ m))
        atTop (𝓝 (ν.real {0})) := by
      have hA := (tendsto_const_nhds (x := ν.real {0})).rpow h1_lim (Or.inl h0_real.ne')
      have hB := (tendsto_const_nhds (x := ν.real (I 0))).rpow hpow_lim (Or.inl hI0_real.ne')
      simpa only [Real.rpow_one, Real.rpow_zero, mul_one] using hA.mul hB
    have hprod_eq :
        (fun m : ℕ ↦ (ν {0}).rpow (1 - (1 / 2 : ℝ) ^ m) * (ν (I 0)).rpow ((1 / 2 : ℝ) ^ m)) =
          fun m : ℕ ↦ ENNReal.ofReal
            ((ν.real {0}) ^ (1 - (1 / 2 : ℝ) ^ m) * (ν.real (I 0)) ^ ((1 / 2 : ℝ) ^ m)) := by
      ext m
      have h1m : 0 ≤ 1 - (1 / 2 : ℝ) ^ m := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
      simp only [ENNReal.rpow_eq_pow]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg h0_real.le _),
        ← ENNReal.ofReal_rpow_of_nonneg h0_real.le h1m,
        ← ENNReal.ofReal_rpow_of_nonneg hI0_real.le (by positivity),
        measureReal_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _),
        ENNReal.ofReal_toReal (measure_ne_top ν _)]
    rw [hprod_eq, ← ENNReal.ofReal_toReal (measure_ne_top ν {0}), ← measureReal_def]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hprod_real
  have hsum_ne_top : ∑' m : ℕ, ν (I m) ≠ ∞ :=
    (measure_iUnion hI_disj hI_meas).symm ▸ measure_ne_top ν _
  have hI_lim : Tendsto (fun m : ℕ ↦ ν (I m)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum_ne_top
  exact (lt_of_lt_of_le h0
    (le_of_tendsto_of_tendsto hlim_lb hI_lim (Eventually.of_forall hI_lb))).false

/-- On `ℝ`, the upper-tail measure `t ↦ ν (Ioi t)` of any Prékopa–Leindler measure `ν` is
`TauCeti.LogConcave`. -/
theorem logConcave_measure_Ioi {ν : Measure ℝ}
    (hPL : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) :
    TauCeti.LogConcave fun t : ℝ ↦ ν (Ioi t) := by
  refine logConcave_measure_family hPL Ioi (fun _ ↦ measurableSet_Ioi) ?_
  intro t₁ t₂ a b ha hb _ x hx y hy
  simp only [mem_Ioi, smul_eq_mul] at hx hy ⊢
  exact add_lt_add (mul_lt_mul_of_pos_left hx ha) (mul_lt_mul_of_pos_left hy hb)

private lemma measure_Iio_neg_eq_Ioi {ν : Measure ℝ} [ν.IsNegInvariant] (t : ℝ) :
    ν (Iio (-t)) = ν (Ioi t) := by
  have hpre : Neg.neg ⁻¹' Ioi t = Iio (-t) := by ext x; simp
  rw [← hpre, ← Measure.map_apply measurable_neg measurableSet_Ioi, Measure.map_neg_eq_self]

private lemma measure_abs_gt_eq_two_mul_Ioi_of_nonneg {ν : Measure ℝ} [ν.IsNegInvariant] {t : ℝ}
    (ht : 0 ≤ t) :
    ν {x : ℝ | t < |x|} = 2 * ν (Ioi t) := by
  have hunion : {x : ℝ | t < |x|} = Ioi t ∪ Iio (-t) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs, lt_neg]
  have hdisj : Disjoint (Ioi t) (Iio (-t)) :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by linarith [mem_Ioi.mp hx₁, mem_Iio.mp hx₂]
  rw [hunion, measure_union hdisj measurableSet_Iio, measure_Iio_neg_eq_Ioi, two_mul]

/-- **Extended-real symmetric survival submultiplicativity**: if `ν` is a symmetric
(`IsNegInvariant`) Prékopa–Leindler probability measure on `ℝ`, then
`ν {x | s + t < |x|} ≤ ν {x | s < |x|} * ν {x | t < |x|}` for all `s, t ≥ 0`. -/
theorem measure_abs_gt_add_le_mul
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
    (hPL : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ν {x : ℝ | s + t < |x|} ≤ ν {x : ℝ | s < |x|} * ν {x : ℝ | t < |x|} := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0∞) ≤ ν {0}) with h0_eq | h0_pos
  · have hIoi0 : ν (Ioi 0) = 2⁻¹ := by
      have huniv : (univ : Set ℝ) = Ioi 0 ∪ ({0} ∪ Iio 0) := by
        ext x; simp only [mem_univ, mem_union, mem_Ioi, mem_singleton_iff, mem_Iio, true_iff]
        rcases lt_trichotomy x 0 with hlt | rfl | hgt
        · exact Or.inr (Or.inr hlt)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hgt
      have hd1 : Disjoint (Ioi (0 : ℝ)) ({0} ∪ Iio 0) :=
        Set.disjoint_left.mpr fun x hx h ↦
          h.elim (fun h' ↦ by linarith [mem_Ioi.mp hx, mem_singleton_iff.mp h'])
            (fun h' ↦ by linarith [mem_Ioi.mp hx, mem_Iio.mp h'])
      have hd2 : Disjoint ({0} : Set ℝ) (Iio 0) :=
        Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
          by linarith [mem_singleton_iff.mp hx₁, mem_Iio.mp hx₂]
      have h1 : ν univ = 1 := measure_univ
      rw [huniv, measure_union hd1 (measurableSet_singleton 0 |>.union measurableSet_Iio),
        measure_union hd2 measurableSet_Iio, ← h0_eq, zero_add] at h1
      have hIio0 : ν (Iio 0) = ν (Ioi 0) := by simpa using measure_Iio_neg_eq_Ioi (ν := ν) 0
      rw [hIio0, ← two_mul] at h1
      calc ν (Ioi 0) = 2⁻¹ * (2 * ν (Ioi 0)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
        _ = 2⁻¹ := by rw [h1, mul_one]
    rcases eq_or_lt_of_le (add_nonneg hs ht) with hst0 | hst_pos
    · have hs0 : s = 0 := by linarith
      have ht0 : t = 0 := by linarith
      subst hs0 ht0
      rw [add_zero, measure_abs_gt_eq_two_mul_Ioi_of_nonneg le_rfl, hIoi0,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    · let θ : ℝ := s / (s + t)
      have hθ₀ : 0 ≤ θ := div_nonneg hs hst_pos.le
      have hθ₁ : θ ≤ 1 := div_le_one_of_le₀ (by linarith) hst_pos.le
      have h1θ : 1 - θ = t / (s + t) := by dsimp [θ]; field_simp [hst_pos.ne']; ring
      have hcomb1 : (1 - θ) • (0 : ℝ) + θ • (s + t) = s := by
        simp only [smul_eq_mul, θ]; field_simp [hst_pos.ne']; ring
      have hcomb2 : θ • (0 : ℝ) + (1 - θ) • (s + t) = t := by
        simp only [smul_eq_mul, h1θ]; field_simp [hst_pos.ne']; ring
      have hlc := logConcave_measure_Ioi hPL
      have hs_ge := hlc.rpow_mul_rpow_le (x := 0) (y := s + t) (sub_nonneg.mpr hθ₁) hθ₀
        (sub_add_cancel 1 θ)
      have ht_ge := hlc.rpow_mul_rpow_le (x := 0) (y := s + t) hθ₀ (sub_nonneg.mpr hθ₁)
        (add_sub_cancel θ 1)
      rw [hcomb1] at hs_ge
      rw [hcomb2] at ht_ge
      have hmul := mul_le_mul' hs_ge ht_ge
      have hprod_eq :
          (ν (Ioi 0) ^ (1 - θ) * ν (Ioi (s + t)) ^ θ) *
            (ν (Ioi 0) ^ θ * ν (Ioi (s + t)) ^ (1 - θ)) =
            ν (Ioi 0) * ν (Ioi (s + t)) := by
        calc (ν (Ioi 0) ^ (1 - θ) * ν (Ioi (s + t)) ^ θ) *
              (ν (Ioi 0) ^ θ * ν (Ioi (s + t)) ^ (1 - θ))
            = (ν (Ioi 0) ^ (1 - θ) * ν (Ioi 0) ^ θ) *
                (ν (Ioi (s + t)) ^ (1 - θ) * ν (Ioi (s + t)) ^ θ) := by ring
          _ = ν (Ioi 0) * ν (Ioi (s + t)) := by
              simp only [← ENNReal.rpow_eq_pow, rpow_one_sub_mul_rpow_eq_self _ hθ₀ hθ₁]
      rw [hprod_eq, hIoi0] at hmul
      have h2_le : 2 * ν (Ioi (s + t)) ≤ (2 * ν (Ioi s)) * (2 * ν (Ioi t)) := by
        have h4 : (2 : ℝ≥0∞) * 2 = 4 := by norm_num
        calc 2 * ν (Ioi (s + t))
            = (2 * 2⁻¹) * (2 * ν (Ioi (s + t))) := by
                rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
          _ = 4 * (2⁻¹ * ν (Ioi (s + t))) := by rw [← h4]; ring
          _ ≤ 4 * (ν (Ioi s) * ν (Ioi t)) := by gcongr
          _ = (2 * ν (Ioi s)) * (2 * ν (Ioi t)) := by rw [← h4]; ring
      rwa [measure_abs_gt_eq_two_mul_Ioi_of_nonneg (add_nonneg hs ht),
        measure_abs_gt_eq_two_mul_Ioi_of_nonneg hs, measure_abs_gt_eq_two_mul_Ioi_of_nonneg ht]
  · have hIoi0 : ν (Ioi 0) = 0 := measure_Ioi_eq_zero_of_singleton_zero_pos hPL h0_pos
    have hzero : ν {x : ℝ | s + t < |x|} = 0 := by
      rw [measure_abs_gt_eq_two_mul_Ioi_of_nonneg (add_nonneg hs ht)]
      have hmono : ν (Ioi (s + t)) ≤ ν (Ioi 0) :=
        measure_mono (Ioi_subset_Ioi (add_nonneg hs ht))
      rw [hIoi0, nonpos_iff_eq_zero] at hmono
      rw [hmono, mul_zero]
    rw [hzero]
    exact bot_le

/-- **Real-valued symmetric survival submultiplicativity**: if `ν` is a symmetric
(`IsNegInvariant`) Prékopa–Leindler probability measure on `ℝ` and `S(r) = ν.real {x | r < |x|}`,
then `S(s + t) ≤ S(s) * S(t)` for all `s, t ≥ 0`. -/
theorem measureReal_abs_gt_add_le_mul
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
    (hPL : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ν.real {x : ℝ | s + t < |x|} ≤ ν.real {x : ℝ | s < |x|} * ν.real {x : ℝ | t < |x|} := by
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (measure_ne_top ν _) (measure_ne_top ν _))
    (measure_abs_gt_add_le_mul hPL hs ht)
  rwa [ENNReal.toReal_mul] at hto

/-- Extended-real second-moment bound `∫⁻ x^2 dν ≤ 2 * (∫⁻ |x| dν)^2` for any symmetric
Prékopa–Leindler probability measure on `ℝ`. -/
theorem lintegral_sq_le_two_mul_lintegral_abs_sq
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
    (hPL : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂ν ≤ 2 * (∫⁻ x : ℝ, ENNReal.ofReal |x| ∂ν) ^ 2 := by
  have hlayer : ∫⁻ t : ℝ in Ioi 0, ν {x : ℝ | t < |x|} = ∫⁻ x : ℝ, ENNReal.ofReal |x| ∂ν :=
    (lintegral_eq_lintegral_meas_lt ν (ae_of_all _ fun _ ↦ abs_nonneg _)
      continuous_abs.measurable.aemeasurable).symm
  have hanti : Antitone fun t : ℝ ↦ ν {x : ℝ | t < |x|} :=
    fun _ _ hab ↦ measure_mono fun _ hx ↦ lt_of_le_of_lt hab hx
  have hmeas_t : Measurable fun t : ℝ ↦ ν {x : ℝ | t < |x|} := hanti.measurable
  have hsq_layer :
      (∫⁻ s : ℝ in Ioi 0, ν {x : ℝ | s < |x|}) ^ 2 =
        ∫⁻ s : ℝ in Ioi 0, ∫⁻ t : ℝ in Ioi 0, ν {x : ℝ | s < |x|} * ν {x : ℝ | t < |x|} := by
    rw [sq, ← lintegral_mul_const _ hmeas_t]
    congr 1 with s
    exact (lintegral_const_mul _ hmeas_t).symm
  have hmono_dbl :
      ∫⁻ s : ℝ in Ioi 0, ∫⁻ t : ℝ in Ioi 0, ν {x : ℝ | s + t < |x|} ≤
        (∫⁻ s : ℝ in Ioi 0, ν {x : ℝ | s < |x|}) ^ 2 := by
    rw [hsq_layer]
    refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
    refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
    exact measure_abs_gt_add_le_mul hPL hs.le ht.le
  let Φ : ℝ × ℝ × ℝ → ℝ≥0∞ :=
    fun p ↦ if 0 < p.1 ∧ 0 < p.2.1 ∧ p.1 + p.2.1 < |p.2.2| then 1 else 0
  have hS_meas : MeasurableSet {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ p.1 + p.2.1 < |p.2.2|} :=
    (measurableSet_lt measurable_const measurable_fst).inter <|
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter <|
        measurableSet_lt (measurable_fst.add (measurable_fst.comp measurable_snd))
          (continuous_abs.measurable.comp (measurable_snd.comp measurable_snd))
  have hΦ_meas : Measurable Φ := Measurable.ite hS_meas measurable_const measurable_const
  have hlhs_eq :
      ∫⁻ s : ℝ in Ioi 0, ∫⁻ t : ℝ in Ioi 0, ν {x : ℝ | s + t < |x|} =
        ∫⁻ s : ℝ, ∫⁻ t : ℝ, ∫⁻ x : ℝ, Φ (s, t, x) ∂ν := by
    rw [← lintegral_indicator measurableSet_Ioi]
    congr 1 with s
    by_cases hs : 0 < s
    · simp only [mem_Ioi, hs, indicator_of_mem]
      rw [← lintegral_indicator measurableSet_Ioi]
      congr 1 with t
      by_cases ht : 0 < t
      · simp only [mem_Ioi, ht, indicator_of_mem]
        have hset : MeasurableSet {x : ℝ | s + t < |x|} :=
          measurableSet_lt measurable_const continuous_abs.measurable
        rw [← setLIntegral_one, ← lintegral_indicator hset]
        congr 1 with x
        by_cases hx : s + t < |x| <;> simp [Φ, hs, ht, hx]
      · simp only [mem_Ioi, ht, not_false_eq_true, indicator_of_notMem]
        have h0 : ∀ x : ℝ, Φ (s, t, x) = 0 := fun x ↦ by simp [Φ, ht]
        simp [h0]
    · simp only [mem_Ioi, hs, not_false_eq_true, indicator_of_notMem]
      have h0 : ∀ t x : ℝ, Φ (s, t, x) = 0 := fun t x ↦ by simp [Φ, hs]
      simp [h0]
  have hswap :
      ∫⁻ s : ℝ, ∫⁻ t : ℝ, ∫⁻ x : ℝ, Φ (s, t, x) ∂ν =
        ∫⁻ x : ℝ, (∫⁻ s : ℝ, ∫⁻ t : ℝ, Φ (s, t, x)) ∂ν := by
    calc ∫⁻ s : ℝ, ∫⁻ t : ℝ, ∫⁻ x : ℝ, Φ (s, t, x) ∂ν
        = ∫⁻ s : ℝ, ∫⁻ x : ℝ, (∫⁻ t : ℝ, Φ (s, t, x)) ∂ν := by
            congr 1 with s
            exact lintegral_lintegral_swap (μ := volume) (ν := ν) (f := fun t x ↦ Φ (s, t, x))
              (hΦ_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
      _ = ∫⁻ x : ℝ, (∫⁻ s : ℝ, ∫⁻ t : ℝ, Φ (s, t, x)) ∂ν := by
            refine lintegral_lintegral_swap (μ := volume) (ν := ν)
              (f := fun s x ↦ ∫⁻ t : ℝ, Φ (s, t, x)) ?_
            have hcomp : Measurable fun q : (ℝ × ℝ) × ℝ ↦ Φ (q.1.1, q.2, q.1.2) :=
              hΦ_meas.comp <| (measurable_fst.comp measurable_fst).prodMk
                (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
            exact (Measurable.lintegral_prod_right' hcomp).aemeasurable
  have hinner_eq : ∀ x : ℝ,
      ∫⁻ s : ℝ, ∫⁻ t : ℝ, Φ (s, t, x) = ENNReal.ofReal (x ^ 2 / 2) := fun x ↦ by
    rcases eq_or_lt_of_le (abs_nonneg x) with hx0 | hx_pos
    · have h0 : ∀ s t : ℝ, Φ (s, t, x) = 0 := fun s t ↦ by
        simp only [Φ, ite_eq_right_iff, one_ne_zero, imp_false, not_and, not_lt]
        intro hs ht; linarith
      have hx_sq : x = 0 := abs_eq_zero.mp hx0.symm
      simp_rw [h0]
      simp [hx_sq]
    · have hinner_s : ∀ s : ℝ,
          (∫⁻ t : ℝ, Φ (s, t, x)) =
            (Ioo (0 : ℝ) |x|).indicator (fun s ↦ ENNReal.ofReal (|x| - s)) s := fun s ↦ by
        by_cases hs : s ∈ Ioo (0 : ℝ) |x|
        · simp only [hs, indicator_of_mem]
          have hset : (fun t : ℝ ↦ Φ (s, t, x)) =
              (Ioo (0 : ℝ) (|x| - s)).indicator (fun _ ↦ 1) := by
            ext t
            by_cases ht : t ∈ Ioo (0 : ℝ) (|x| - s)
            · have ht1 : 0 < t := ht.1
              have ht2 : s + t < |x| := by linarith [ht.2]
              simp [Φ, hs.1, ht1, ht2, ht]
            · have hnot : ¬ (0 < s ∧ 0 < t ∧ s + t < |x|) := fun h ↦ ht ⟨h.2.1, by linarith [h.2.2]⟩
              simp [Φ, hnot, ht]
          rw [hset, lintegral_indicator measurableSet_Ioo, setLIntegral_one, Real.volume_Ioo,
            sub_zero]
        · simp only [hs, not_false_eq_true, indicator_of_notMem]
          have h0 : ∀ t : ℝ, Φ (s, t, x) = 0 := fun t ↦ by
            simp only [Φ, ite_eq_right_iff, one_ne_zero, imp_false, not_and, not_lt]
            intro hs0 ht0; by_contra hlt; exact hs ⟨hs0, by linarith⟩
          simp [h0]
      have hint_val : ∫ s : ℝ in (0 : ℝ)..|x|, (|x| - s) = x ^ 2 / 2 := by
        have hsub := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := |x|)
          (intervalIntegrable_const (c := |x|)) (continuous_id.intervalIntegrable 0 |x|)
        dsimp only [id_eq] at hsub
        rw [hsub, intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_id,
          zero_pow two_ne_zero, sub_zero, ← sq, sq_abs]
        ring
      have hint_pos : IntegrableOn (fun s : ℝ ↦ |x| - s) (Ioc 0 |x|) volume :=
        (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      have hofReal :
          ENNReal.ofReal (∫ s : ℝ in Ioc 0 |x|, (|x| - s)) =
            ∫⁻ s : ℝ in Ioc 0 |x|, ENNReal.ofReal (|x| - s) := by
        refine ofReal_integral_eq_lintegral_ofReal hint_pos ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact sub_nonneg.mpr hs.2
      calc ∫⁻ s : ℝ, ∫⁻ t : ℝ, Φ (s, t, x)
          = ∫⁻ s : ℝ, (Ioo (0 : ℝ) |x|).indicator (fun s ↦ ENNReal.ofReal (|x| - s)) s := by
              congr 1 with s; exact hinner_s s
        _ = ∫⁻ s : ℝ in Ioo 0 |x|, ENNReal.ofReal (|x| - s) :=
              lintegral_indicator measurableSet_Ioo _
        _ = ∫⁻ s : ℝ in Ioc 0 |x|, ENNReal.ofReal (|x| - s) := by
              rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        _ = ENNReal.ofReal (∫ s : ℝ in Ioc 0 |x|, (|x| - s)) := hofReal.symm
        _ = ENNReal.ofReal (∫ s : ℝ in (0 : ℝ)..|x|, (|x| - s)) := by
              rw [intervalIntegral.integral_of_le hx_pos.le]
        _ = ENNReal.ofReal (x ^ 2 / 2) := by rw [hint_val]
  have half_eq :
      ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2 / 2) ∂ν =
        2⁻¹ * ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂ν := by
    have hfun : (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 / 2)) =
        fun x : ℝ ↦ (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal (x ^ 2) := by
      ext x
      rw [div_eq_mul_inv, mul_comm, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [hfun, lintegral_const_mul _ (continuous_pow 2).measurable.ennreal_ofReal]
  have houter_eq :
      ∫⁻ x : ℝ, (∫⁻ s : ℝ, ∫⁻ t : ℝ, Φ (s, t, x)) ∂ν =
        ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2 / 2) ∂ν :=
    lintegral_congr_ae (ae_of_all _ hinner_eq)
  calc ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂ν
      = 2 * (2⁻¹ * ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂ν) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ = 2 * ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2 / 2) ∂ν := by rw [half_eq]
    _ = 2 * ∫⁻ s : ℝ in Ioi 0, ∫⁻ t : ℝ in Ioi 0, ν {x : ℝ | s + t < |x|} := by
          rw [hlhs_eq, hswap, houter_eq]
    _ ≤ 2 * (∫⁻ s : ℝ in Ioi 0, ν {x : ℝ | s < |x|}) ^ 2 := by gcongr
    _ = 2 * (∫⁻ x : ℝ, ENNReal.ofReal |x| ∂ν) ^ 2 := by rw [hlayer]

/-- Any symmetric (`IsNegInvariant`) Prékopa–Leindler probability measure on `ℝ` has finite first
absolute moment `Integrable (fun x ↦ |x|) ν`. -/
theorem integrable_abs_of_isNegInvariant_hasPrekopaLeindler
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
    (hPL : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) :
    Integrable (fun x : ℝ ↦ |x|) ν := by
  refine ⟨continuous_abs.measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm,
    show (fun x : ℝ ↦ ENNReal.ofReal ‖|x|‖) = fun x : ℝ ↦ ENNReal.ofReal |x| from
      funext fun x ↦ by simp [Real.norm_of_nonneg (abs_nonneg x)]]
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0∞) ≤ ν {0}) with _ | h0_pos
  · have hinter : (⋂ n : ℕ, {x : ℝ | (n : ℝ) < |x|}) = ∅ := by
      ext x; simp [exists_nat_ge |x|]
    have htend : Tendsto (fun n : ℕ ↦ ν {x : ℝ | (n : ℝ) < |x|}) atTop (𝓝 0) := by
      have ht := tendsto_measure_iInter_atTop (μ := ν) (s := fun n : ℕ ↦ {x : ℝ | (n : ℝ) < |x|})
        (fun n ↦ (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet)
        (fun m n hmn x hx ↦ lt_of_le_of_lt (Nat.cast_le.mpr hmn) (mem_ofPred_eq.mp hx))
        ⟨0, measure_ne_top ν _⟩
      rwa [hinter, measure_empty] at ht
    have hev : ∀ᶠ n : ℕ in atTop, ν {x : ℝ | (n : ℝ) < |x|} < 2⁻¹ :=
      htend (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 2⁻¹))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
    obtain ⟨hN_lt, hN1⟩ := hN N le_rfl
    have hpow_bd : ∀ k : ℕ, ν {x : ℝ | ((k * N : ℕ) : ℝ) < |x|} ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
      intro k
      induction k with
      | zero => simp [prob_le_one]
      | succ k ih =>
          have hsplit : (((k + 1) * N : ℕ) : ℝ) = ((k * N : ℕ) : ℝ) + (N : ℝ) := by
            push_cast; ring
          rw [hsplit, pow_succ]
          calc ν {x : ℝ | ((k * N : ℕ) : ℝ) + (N : ℝ) < |x|}
              ≤ ν {x : ℝ | ((k * N : ℕ) : ℝ) < |x|} * ν {x : ℝ | (N : ℝ) < |x|} :=
                  measure_abs_gt_add_le_mul hPL (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            _ ≤ (2⁻¹ : ℝ≥0∞) ^ k * 2⁻¹ := mul_le_mul' ih hN_lt.le
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hIoi_sub :
        Ioi (0 : ℝ) ⊆ ⋃ k : ℕ, Ico ((k * N : ℕ) : ℝ) (((k + 1) * N : ℕ) : ℝ) := by
      intro t ht
      refine mem_iUnion.mpr ⟨Nat.floor (t / (N : ℝ)), mem_Ico.mpr ⟨?_, ?_⟩⟩
      · push_cast; exact (le_div_iff₀ hN_pos).mp (Nat.floor_le (div_nonneg ht.le hN_pos.le))
      · push_cast; exact (div_lt_iff₀ hN_pos).mp (Nat.lt_floor_add_one (t / (N : ℝ)))
    rw [lintegral_eq_lintegral_meas_lt ν (ae_of_all _ fun _ ↦ abs_nonneg _)
      continuous_abs.measurable.aemeasurable]
    calc ∫⁻ t in Ioi (0 : ℝ), ν {x : ℝ | t < |x|}
        ≤ ∫⁻ t in ⋃ k : ℕ, Ico ((k * N : ℕ) : ℝ) (((k + 1) * N : ℕ) : ℝ),
            ν {x : ℝ | t < |x|} := lintegral_mono_set hIoi_sub
      _ ≤ ∑' k : ℕ, ∫⁻ t in Ico ((k * N : ℕ) : ℝ) (((k + 1) * N : ℕ) : ℝ),
            ν {x : ℝ | t < |x|} := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (N : ℝ) * (2⁻¹ : ℝ≥0∞) ^ k := by
            refine tsum_le_tsum fun k ↦ ?_
            have hmono : ∀ t ∈ Ico ((k * N : ℕ) : ℝ) (((k + 1) * N : ℕ) : ℝ),
                ν {x : ℝ | t < |x|} ≤ (2⁻¹ : ℝ≥0∞) ^ k := fun t ht ↦
              (measure_mono fun x hx ↦ lt_of_le_of_lt ht.1 hx).trans (hpow_bd k)
            calc ∫⁻ t in Ico ((k * N : ℕ) : ℝ) (((k + 1) * N : ℕ) : ℝ), ν {x : ℝ | t < |x|}
                ≤ ∫⁻ _ in Ico ((k * N : ℕ) : ℝ) (((k + 1) * N : ℕ) : ℝ), (2⁻¹ : ℝ≥0∞) ^ k :=
                    setLIntegral_mono_ae' measurableSet_Ico (ae_of_all _ hmono)
              _ = (2⁻¹ : ℝ≥0∞) ^ k * volume (Ico ((k * N : ℕ) : ℝ) (((k + 1) * N : ℕ) : ℝ)) :=
                    setLIntegral_const _ _
              _ = ENNReal.ofReal (N : ℝ) * (2⁻¹ : ℝ≥0∞) ^ k := by
                    rw [Real.volume_Ico, mul_comm]; congr 2; push_cast; ring
      _ = ENNReal.ofReal (N : ℝ) * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := ENNReal.tsum_mul_left
      _ < ∞ := by
            rw [ENNReal.tsum_geometric]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr (by norm_num))
  · have hIoi0 : ν (Ioi 0) = 0 := measure_Ioi_eq_zero_of_singleton_zero_pos hPL h0_pos
    have hIio0 : ν (Iio 0) = 0 := by simpa [hIoi0] using measure_Iio_neg_eq_Ioi (ν := ν) 0
    have hae : ∀ᵐ x ∂ν, |x| = 0 := by
      have hcompl : {x : ℝ | |x| ≠ 0} = Ioi 0 ∪ Iio 0 := by
        ext x
        simp only [mem_ofPred_eq, ne_eq, abs_eq_zero, mem_union, mem_Ioi, mem_Iio]
        exact ne_iff_lt_or_gt.trans or_comm
      rw [ae_iff, hcompl, measure_union_null hIoi0 hIio0]
    calc ∫⁻ x : ℝ, ENNReal.ofReal |x| ∂ν = ∫⁻ _ : ℝ, 0 ∂ν := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with x hx
          simp [hx]
      _ = 0 := lintegral_zero
      _ < ∞ := ENNReal.zero_lt_top

/-- Any symmetric (`IsNegInvariant`) Prékopa–Leindler probability measure on `ℝ` has finite second
moment `Integrable (fun x ↦ x ^ 2) ν`. -/
theorem integrable_sq_of_isNegInvariant_hasPrekopaLeindler
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
    (hPL : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) :
    Integrable (fun x : ℝ ↦ x ^ 2) ν := by
  have habs := integrable_abs_of_isNegInvariant_hasPrekopaLeindler hPL
  refine ⟨(continuous_pow 2).measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
  have h1 : ∫⁻ x : ℝ, ENNReal.ofReal |x| ∂ν < ∞ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ abs_nonneg _)).mp habs.2
  calc ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂ν
      ≤ 2 * (∫⁻ x : ℝ, ENNReal.ofReal |x| ∂ν) ^ 2 := lintegral_sq_le_two_mul_lintegral_abs_sq hPL
    _ < ∞ := ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top h1)

/-- **One-dimensional symmetric second-moment bound**: for every symmetric (`IsNegInvariant`)
Prékopa–Leindler probability measure `ν` on `ℝ`, `∫ x, x ^ 2 ∂ν ≤ 2 * (∫ x, |x| ∂ν) ^ 2`. -/
theorem integral_sq_le_two_mul_integral_abs_sq
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
    (hPL : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ) :
    ∫ x : ℝ, x ^ 2 ∂ν ≤ 2 * (∫ x : ℝ, |x| ∂ν) ^ 2 := by
  have habs := integrable_abs_of_isNegInvariant_hasPrekopaLeindler hPL
  have hsq := integrable_sq_of_isNegInvariant_hasPrekopaLeindler hPL
  have hle := lintegral_sq_le_two_mul_lintegral_abs_sq hPL
  have h1 : ENNReal.ofReal (∫ x : ℝ, x ^ 2 ∂ν) = ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ ↦ sq_nonneg _)
  have h2 : ENNReal.ofReal (∫ x : ℝ, |x| ∂ν) = ∫⁻ x : ℝ, ENNReal.ofReal |x| ∂ν :=
    ofReal_integral_eq_lintegral_ofReal habs (ae_of_all _ fun _ ↦ abs_nonneg _)
  have h_nn : 0 ≤ 2 * (∫ x : ℝ, |x| ∂ν) ^ 2 := by positivity
  rw [← h1, ← h2, ← ENNReal.ofReal_pow (integral_nonneg fun _ ↦ abs_nonneg _),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff h_nn).mp hle

/-- Specialization of `integral_sq_le_two_mul_integral_abs_sq` to symmetric
`IsLogConcaveMeasure` probability measures on `ℝ`. -/
theorem integral_sq_le_two_mul_integral_abs_sq_of_isLogConcaveMeasure
    {ν : Measure ℝ} [ν.IsNegInvariant] (hν : IsLogConcaveMeasure ν) :
    have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    ∫ x : ℝ, x ^ 2 ∂ν ≤ 2 * (∫ x : ℝ, |x| ∂ν) ^ 2 := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  exact integral_sq_le_two_mul_integral_abs_sq fun _ h0 h1 ↦ hν.hasPrekopaLeindler h0 h1

end SymmetricSecondMoment

end Measure

end MeasureTheory

section ExpNegOneSublevel

private lemma monotone_sublevel_real {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsFiniteMeasure ν] (f : E → ℝ) :
    Monotone fun t : ℝ ↦ ν.real {x : E | f x ≤ t} := fun _ _ hab ↦
  measureReal_mono fun _ hx ↦ le_trans hx hab

/-- **Universal uniform domination of sublevel CDFs**: for any probability measure `ν` and any
measurable function `f : E → ℝ`, letting `F(t) = ν.real {x | f x ≤ t}`, one has
`ν {x | F (f x) ≤ u} ≤ ENNReal.ofReal u` for every `u ∈ [0, 1]` (without assuming atomlessness). -/
theorem ConvexOn.measureReal_sublevel_self_le
    {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν] (f : E → ℝ)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ν {x : E | ν.real {y : E | f y ≤ f x} ≤ u} ≤ ENNReal.ofReal u := by
  let F : ℝ → ℝ := fun t ↦ ν.real {y : E | f y ≤ t}
  have hF_mono : Monotone F := monotone_sublevel_real ν f
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · rw [ENNReal.ofReal_one]
    exact prob_le_one
  · let A : Set ℝ := {t : ℝ | F t ≤ u}
    by_cases hA : A.Nonempty
    · have huniv : (⋃ n : ℕ, {y : E | f y ≤ (n : ℝ)}) = univ := by
        ext y
        simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
        exact exists_nat_ge (f y)
      have htend_meas : Tendsto (fun n : ℕ ↦ ν {y : E | f y ≤ (n : ℝ)}) atTop (𝓝 1) := by
        have ht := tendsto_measure_iUnion_atTop (μ := ν)
          (s := fun n : ℕ ↦ {y : E | f y ≤ (n : ℝ)})
          (fun m n hmn y hy ↦ by
            rw [mem_ofPred_eq] at hy ⊢
            exact le_trans hy (Nat.cast_le.mpr hmn))
        rwa [huniv, measure_univ] at ht
      have htend_real : Tendsto (fun n : ℕ ↦ F (n : ℝ)) atTop (𝓝 1) := by
        simpa [F, measureReal_def, Function.comp_def] using
          (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htend_meas
      obtain ⟨N, hN⟩ := (htend_real.eventually (Ioi_mem_nhds hu1)).exists
      have hAbdd : BddAbove A := by
        refine ⟨(N : ℝ), fun t ht ↦ ?_⟩
        by_contra hlt
        push Not at hlt
        linarith [hF_mono hlt.le, mem_ofPred_eq.mp ht, mem_Ioi.mp hN]
      let s : ℝ := sSup A
      by_cases hs : F s ≤ u
      · have hsub : {x : E | F (f x) ≤ u} ⊆ {y : E | f y ≤ s} := fun x hx ↦
          le_csSup hAbdd (mem_ofPred_eq.mp hx)
        calc ν {x : E | F (f x) ≤ u}
            ≤ ν {y : E | f y ≤ s} := measure_mono hsub
          _ = ENNReal.ofReal (F s) := by simp [F, measureReal_def]
          _ ≤ ENNReal.ofReal u := ENNReal.ofReal_le_ofReal hs
      · push Not at hs
        have hsub : {x : E | F (f x) ≤ u} ⊆ {y : E | f y < s} := by
          intro x hx
          by_contra hge
          have hge' : s ≤ f x := not_lt.mp hge
          linarith [hF_mono hge', mem_ofPred_eq.mp hx]
        have hlt_le : ∀ t < s, F t ≤ u := fun t ht ↦ by
          obtain ⟨a, ha, hta⟩ := exists_lt_of_lt_csSup hA ht
          exact (hF_mono hta.le).trans ha
        have hUnion : {y : E | f y < s} = ⋃ n : ℕ, {y : E | f y ≤ s - 1 / ((n : ℝ) + 1)} := by
          ext y
          simp only [mem_ofPred_eq, mem_iUnion]
          refine ⟨fun hy ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
          · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
            exact ⟨n, by linarith⟩
          · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith
        have htend_lt :
            Tendsto (fun n : ℕ ↦ ν {y : E | f y ≤ s - 1 / ((n : ℝ) + 1)}) atTop
              (𝓝 (ν {y : E | f y < s})) := by
          rw [hUnion]
          refine tendsto_measure_iUnion_atTop fun m n hmn y hy ↦ ?_
          rw [mem_ofPred_eq] at hy ⊢
          have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
          linarith
        have hbd : ∀ n : ℕ, ν {y : E | f y ≤ s - 1 / ((n : ℝ) + 1)} ≤ ENNReal.ofReal u :=
          fun n ↦ by
            have hFu := hlt_le _ (sub_lt_self s (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
            simpa [F, measureReal_def] using ENNReal.ofReal_le_ofReal hFu
        exact (measure_mono hsub).trans (le_of_tendsto htend_lt (Eventually.of_forall hbd))
    · have hempty : {x : E | F (f x) ≤ u} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun hx ↦ hA ⟨f x, hx⟩
      rw [hempty, measure_empty]
      exact bot_le

/-- **Universal `e⁻¹` sublevel bound**: for any probability measure `ν` on a real vector space
satisfying Prékopa–Leindler for all `θ ∈ [0, 1]` and any measurable `ν`-integrable globally convex
function `f : E → ℝ`,
`Real.exp (-1) ≤ ν.real {x | f x ≤ ∫ y, f y ∂ν}`. -/
theorem ConvexOn.exp_neg_one_le_measureReal_sublevel_integral
    {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E] {ν : Measure E}
    [IsProbabilityMeasure ν] (hPL : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f ν)
    (hf_conv : ConvexOn ℝ univ f) :
    Real.exp (-1) ≤ ν.real {x : E | f x ≤ ∫ y, f y ∂ν} := by
  let F : ℝ → ℝ := fun t ↦ ν.real {x : E | f x ≤ t}
  have hF_mono : Monotone F := monotone_sublevel_real ν f
  have hF_meas : Measurable F := hF_mono.measurable
  have hF_le1 : ∀ t : ℝ, F t ≤ 1 := fun t ↦ by
    simp [F]
  let I : Set ℝ := {t : ℝ | 0 < F t}
  have hI_conv : Convex ℝ I := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    rcases le_total t₁ t₂ with h12 | h21
    · have hle : t₁ ≤ a • t₁ + b • t₂ := by
        simp only [smul_eq_mul]
        have h : t₁ = a * t₁ + b * t₁ := by linear_combination -t₁ * hab
        nlinarith [mul_le_mul_of_nonneg_left h12 hb]
      exact lt_of_lt_of_le ht₁ (hF_mono hle)
    · have hle : t₂ ≤ a • t₁ + b • t₂ := by
        simp only [smul_eq_mul]
        have h : t₂ = a * t₂ + b * t₂ := by linear_combination -t₂ * hab
        nlinarith [mul_le_mul_of_nonneg_left h21 ha]
      exact lt_of_lt_of_le ht₂ (hF_mono hle)
  have hlc_enn := hf_conv.logConcave_measure_sublevel_le hPL hf_meas
  have hF_lc : Convex.LogConcaveOn I F := by
    rw [Convex.logConcaveOn_iff]
    refine ⟨hI_conv, fun _ ht ↦ ht, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have hpt := hlc_enn.rpow_mul_rpow_le (x := t₁) (y := t₂) ha hb hab
    have hnn1 : 0 ≤ F t₁ := (mem_ofPred_eq.mp ht₁).le
    have hnn2 : 0 ≤ F t₂ := (mem_ofPred_eq.mp ht₂).le
    have hnn3 : 0 ≤ F (a • t₁ + b • t₂) := measureReal_nonneg
    have hF_eq : ∀ t : ℝ, ν {x : E | f x ≤ t} = ENNReal.ofReal (F t) := fun t ↦ by
      simp [F, measureReal_def]
    rw [hF_eq t₁, hF_eq t₂, hF_eq (a • t₁ + b • t₂),
      ENNReal.ofReal_rpow_of_nonneg hnn1 ha, ENNReal.ofReal_rpow_of_nonneg hnn2 hb,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hnn1 a)] at hpt
    exact (ENNReal.ofReal_le_ofReal_iff hnn3).mp hpt
  have hlog_conc : ConcaveOn ℝ I (fun t ↦ Real.log (F t)) := hF_lc.concaveOn_log
  have hmem_ae : ∀ᵐ x ∂ν, f x ∈ I := by
    have h0 : ν {x : E | F (f x) ≤ 0} ≤ ENNReal.ofReal 0 :=
      ConvexOn.measureReal_sublevel_self_le f (u := 0) ⟨le_rfl, zero_le_one⟩
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h0
    rw [ae_iff]
    have hsub : {x : E | ¬ f x ∈ I} = {x : E | F (f x) ≤ 0} := by
      ext x; simp [I]
    rwa [hsub]
  let h : E → ℝ := fun x ↦ if f x ∈ I then -Real.log (F (f x)) else 0
  have hh_meas : Measurable h :=
    Measurable.ite ((measurableSet_Ioi.preimage hF_meas).preimage hf_meas)
      (Real.measurable_log.comp (hF_meas.comp hf_meas)).neg measurable_const
  have hh_nn : ∀ x : E, 0 ≤ h x := fun x ↦ by
    by_cases hx : f x ∈ I
    · simp only [h, hx, ↓reduceIte, Left.nonneg_neg_iff]
      exact Real.log_nonpos (mem_ofPred_eq.mp hx).le (hF_le1 (f x))
    · simp [h, hx]
  have hh_lintegral : ∫⁻ x : E, ENNReal.ofReal (h x) ∂ν ≤ 1 := by
    rw [lintegral_eq_lintegral_meas_lt ν (ae_of_all _ hh_nn) hh_meas.aemeasurable]
    have hbd : ∀ r ∈ Ioi (0 : ℝ), ν {x : E | r < h x} ≤ ENNReal.ofReal (Real.exp (-r)) := by
      intro r hr
      have hsub : {x : E | r < h x} ⊆ {x : E | F (f x) ≤ Real.exp (-r)} := by
        intro x hx
        have hfx_I : f x ∈ I := by
          by_contra hn
          simp only [h, hn, ↓reduceIte, mem_ofPred_eq] at hx
          exact (lt_asymm hr hx).elim
        simp only [h, hfx_I, ↓reduceIte, mem_ofPred_eq] at hx
        have hexp : Real.exp (Real.log (F (f x))) ≤ Real.exp (-r) :=
          Real.exp_le_exp.mpr (by linarith)
        rwa [Real.exp_log (mem_ofPred_eq.mp hfx_I)] at hexp
      have hexp_mem : Real.exp (-r) ∈ Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp hr])⟩
      exact (measure_mono hsub).trans (ConvexOn.measureReal_sublevel_self_le f hexp_mem)
    have hIoi_exp : ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (Real.exp (-r)) = 1 := by
      have hint_exp : IntegrableOn (fun r : ℝ ↦ Real.exp (-r)) (Ioi 0) volume := by
        simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 zero_lt_one
      rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]
    calc ∫⁻ r in Ioi (0 : ℝ), ν {x : E | r < h x}
        ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r)) :=
            setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hbd)
      _ = 1 := hIoi_exp
  have hh_int : Integrable h ν :=
    ⟨hh_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hh_nn)).mpr
        (hh_lintegral.trans_lt ENNReal.one_lt_top)⟩
  have hh_int_le : ∫ x : E, h x ∂ν ≤ 1 := by
    have hofReal : ENNReal.ofReal (∫ x : E, h x ∂ν) ≤ ENNReal.ofReal 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh_nn), ENNReal.ofReal_one]
      exact hh_lintegral
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hofReal
  have hlog_ae : (fun x : E ↦ Real.log (F (f x))) =ᵐ[ν] fun x : E ↦ -h x := by
    filter_upwards [hmem_ae] with x hx
    simp [h, hx]
  have hlog_int : Integrable (fun x : E ↦ Real.log (F (f x))) ν := hh_int.neg.congr hlog_ae.symm
  have hlog_ge : -1 ≤ ∫ x : E, Real.log (F (f x)) ∂ν := by
    rw [integral_congr_ae hlog_ae, integral_neg]
    linarith
  have hm_mem : (∫ y : E, f y ∂ν) ∈ I := PaperLib.Convex.integral_mem_real hI_conv hmem_ae hf_int
  have hlog_m : -1 ≤ Real.log (F (∫ y : E, f y ∂ν)) :=
    hlog_ge.trans (PaperLib.ConcaveOn.le_map_integral_real hlog_conc hmem_ae hf_int hlog_int)
  calc Real.exp (-1) ≤ Real.exp (Real.log (F (∫ y : E, f y ∂ν))) := Real.exp_le_exp.mpr hlog_m
    _ = F (∫ y : E, f y ∂ν) := Real.exp_log (mem_ofPred_eq.mp hm_mem)

/-- Strict-sublevel variant of the universal `e⁻¹` sublevel bound (`0 < δ`):
`Real.exp (-1) ≤ ν.real {x | f x < ∫ y, f y ∂ν + δ}`. -/
theorem ConvexOn.exp_neg_one_le_measureReal_sublevel_lt_integral_add
    {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E] {ν : Measure E}
    [IsProbabilityMeasure ν] (hPL : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f ν)
    (hf_conv : ConvexOn ℝ univ f) {δ : ℝ} (hδ : 0 < δ) :
    Real.exp (-1) ≤ ν.real {x : E | f x < ∫ y, f y ∂ν + δ} := by
  have hsub : {x : E | f x ≤ ∫ y, f y ∂ν} ⊆ {x : E | f x < ∫ y, f y ∂ν + δ} := fun x hx ↦
    (mem_ofPred_eq.mp hx).trans_lt (lt_add_of_pos_right _ hδ)
  exact (hf_conv.exp_neg_one_le_measureReal_sublevel_integral hPL hf_meas hf_int).trans
    (measureReal_mono hsub)

/-- Specialization of `ConvexOn.exp_neg_one_le_measureReal_sublevel_integral` to
`IsLogConcaveMeasure`. -/
theorem ConvexOn.exp_neg_one_le_measureReal_sublevel_integral_of_isLogConcaveMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} (hν : IsLogConcaveMeasure ν)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f ν)
    (hf_conv : ConvexOn ℝ univ f) :
    Real.exp (-1) ≤ ν.real {x : E | f x ≤ ∫ y, f y ∂ν} := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  exact hf_conv.exp_neg_one_le_measureReal_sublevel_integral
    (fun _ h0 h1 ↦ hν.hasPrekopaLeindler h0 h1) hf_meas hf_int

/-- Specialization of `ConvexOn.exp_neg_one_le_measureReal_sublevel_lt_integral_add` to
`IsLogConcaveMeasure`. -/
theorem ConvexOn.exp_neg_one_le_measureReal_sublevel_lt_integral_add_of_isLogConcaveMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} (hν : IsLogConcaveMeasure ν)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f ν)
    (hf_conv : ConvexOn ℝ univ f) {δ : ℝ} (hδ : 0 < δ) :
    Real.exp (-1) ≤ ν.real {x : E | f x < ∫ y, f y ∂ν + δ} := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  exact hf_conv.exp_neg_one_le_measureReal_sublevel_lt_integral_add
    (fun _ h0 h1 ↦ hν.hasPrekopaLeindler h0 h1) hf_meas hf_int hδ

end ExpNegOneSublevel

namespace ProbabilityTheory

section GaussianAndLaplaceWitnesses

open TauCeti.Probability

/-- Non-vacuity witness: `stdGaussian ℝ` is symmetric and log-concave, so its second moment
satisfies `∫ x : ℝ, x ^ 2 ∂(stdGaussian ℝ) ≤ 2 * (∫ x : ℝ, |x| ∂(stdGaussian ℝ)) ^ 2`. -/
theorem integral_sq_le_two_mul_integral_abs_sq_stdGaussian :
    ∫ x : ℝ, x ^ 2 ∂(stdGaussian ℝ) ≤ 2 * (∫ x : ℝ, |x| ∂(stdGaussian ℝ)) ^ 2 := by
  have : (stdGaussian ℝ).IsNegInvariant := isNegInvariant_stdGaussian ℝ
  exact Measure.integral_sq_le_two_mul_integral_abs_sq_of_isLogConcaveMeasure
    (isLogConcaveMeasure_stdGaussian ℝ)

/-- Non-vacuity witness: for `stdGaussian E` on any finite-dimensional real inner product space,
`Real.exp (-1) ≤ (stdGaussian E).real {x | ‖x‖ ≤ ∫ y, ‖y‖ ∂(stdGaussian E)}`. -/
theorem exp_neg_one_le_measureReal_norm_le_stdGaussian
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    Real.exp (-1) ≤ (stdGaussian E).real {x : E | ‖x‖ ≤ ∫ y : E, ‖y‖ ∂(stdGaussian E)} := by
  have hlc := isLogConcaveMeasure_stdGaussian E
  have hint : Integrable (fun x : E ↦ ‖x‖) (stdGaussian E) := by
    simpa only [pow_one] using hlc.integrable_norm_pow 1
  exact ConvexOn.exp_neg_one_le_measureReal_sublevel_integral_of_isLogConcaveMeasure hlc
    continuous_norm.measurable hint (convexOn_norm convex_univ)

/-- Symmetry (`IsNegInvariant`) of the centered Laplace measure `laplaceMeasure 0 b`. -/
theorem isNegInvariant_laplaceMeasure_zero (b : ℝ) : (laplaceMeasure 0 b).IsNegInvariant := by
  refine ⟨?_⟩
  rw [Measure.neg_def]
  ext s hs
  rw [Measure.map_apply measurable_neg hs, laplaceMeasure_eq_withDensity,
    withDensity_apply _ (hs.preimage measurable_neg), withDensity_apply _ hs]
  have hlhs : ∫⁻ a in Neg.neg ⁻¹' s, laplacePDF 0 b a =
      ∫⁻ a, s.indicator (laplacePDF 0 b) (-a) := by
    rw [← lintegral_indicator (hs.preimage measurable_neg)]
    congr 1 with a
    by_cases ha : -a ∈ s
    · have hpdf : laplacePDF 0 b (-a) = laplacePDF 0 b a := by
        by_cases hb : 0 < b
        · simp [laplacePDF_of_pos hb, abs_neg]
        · simp [laplacePDF_of_nonpos (not_lt.mp hb)]
      simp [ha, hpdf]
    · simp [ha]
  rw [hlhs, ← lintegral_indicator hs]
  have h1 := lintegral_map (μ := (volume : Measure ℝ))
    ((measurable_laplacePDF 0 b).indicator hs) measurable_neg
  rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at h1
  exact h1.symm

/-- The centered Laplace measure `laplaceMeasure 0 b` (`b > 0`) is a `IsLogConcaveMeasure`. -/
theorem isLogConcaveMeasure_laplaceMeasure_zero {b : ℝ} (hb : 0 < b) :
    IsLogConcaveMeasure (laplaceMeasure 0 b) := by
  rw [isLogConcaveMeasure_def]
  refine ⟨isProbabilityMeasure_laplaceMeasure hb 0, laplacePDF 0 b,
    measurable_laplacePDF 0 b, ?_, laplaceMeasure_eq_withDensity 0 b⟩
  have hfun : laplacePDF 0 b =
      fun x : ℝ ↦ ENNReal.ofReal (Real.exp (Real.log (2 * b)⁻¹ - |x| / b)) := by
    ext x
    rw [laplacePDF_of_pos hb, sub_zero, neg_div, sub_eq_add_neg, Real.exp_add,
      Real.exp_log (by positivity)]
  rw [hfun, TauCeti.logConcave_ofReal_exp_iff]
  have h1 : ConcaveOn ℝ univ (fun x : ℝ ↦ -(|x| * b⁻¹)) := by
    refine ⟨convex_univ, fun x _ y _ a b' ha hb' _ ↦ ?_⟩
    simp only [smul_eq_mul]
    calc a * -(|x| * b⁻¹) + b' * -(|y| * b⁻¹)
        = -((|a * x| + |b' * y|) * b⁻¹) := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb']; ring
      _ ≤ -(|a * x + b' * y| * b⁻¹) :=
          neg_le_neg (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity))
  have h2 : ConcaveOn ℝ univ (fun x : ℝ ↦ Real.log (2 * b)⁻¹ + -(|x| * b⁻¹)) :=
    (concaveOn_const (Real.log (2 * b)⁻¹) convex_univ).add h1
  simpa [sub_eq_add_neg, div_eq_mul_inv] using h2

/-- **Equality witness for the symmetric second-moment bound**: the symmetric standard Laplace
measure `laplaceMeasure 0 1` satisfies `∫ x, |x| = 1`, `∫ x, x ^ 2 = 2`, and attains exact
equality `∫ x, x ^ 2 = 2 * (∫ x, |x|) ^ 2`. -/
theorem laplaceMeasure_zero_one_second_moment_witness :
    let ν := laplaceMeasure 0 1
    (∫ x : ℝ, |x| ∂ν = 1) ∧
      (∫ x : ℝ, x ^ 2 ∂ν = 2) ∧
      (∫ x : ℝ, x ^ 2 ∂ν = 2 * (∫ x : ℝ, |x| ∂ν) ^ 2) := by
  dsimp only
  have h1 := integral_pow_abs_sub_laplaceMeasure zero_lt_one 0 1
  have h2 := integral_pow_abs_sub_laplaceMeasure zero_lt_one 0 2
  simp only [sub_zero, pow_one, one_pow, mul_one, Nat.factorial_one, Nat.cast_one,
    Nat.factorial_two, Nat.cast_ofNat, sq_abs] at h1 h2
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

end GaussianAndLaplaceWitnesses

end ProbabilityTheory

namespace Convex

section BallSharpnessWitness

private lemma volume_closedBall_fin_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.ofReal_pos]
  exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
    (Real.Gamma_pos_of_pos (by positivity))

private lemma measureReal_uniformBodyMeasure_closedBall {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    (uniformBodyMeasure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).real
        {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ r} = r ^ d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  have hsub : {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ r} ∩ K = Metric.closedBall 0 r := by
    ext x; simp only [K, mem_inter_iff, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.trans hr1⟩⟩
  have hvol_ratio : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) =
      ENNReal.ofReal (r ^ d) * volume K := by
    rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.ofReal_pow hr0]
  rw [measureReal_def, uniformBodyMeasure_def, smul_apply,
    Measure.restrict_apply (measurableSet_le continuous_norm.measurable measurable_const), hsub,
    hvol_ratio, smul_eq_mul, mul_left_comm,
    ENNReal.inv_mul_cancel (volume_closedBall_fin_pos hd).ne' (measure_closedBall_lt_top).ne,
    mul_one, ENNReal.toReal_ofReal (pow_nonneg hr0 d)]

/-- **Unit-ball non-vacuity and sharpness witness for the `e⁻¹` sublevel bound**: for every
dimension `d ≥ 1`, the uniform probability measure `ν_d` on the Euclidean unit ball `B_d(0, 1)` is
log-concave, has mean norm `∫ ‖x‖ dν_d = d / (d + 1)`, and attains sublevel measure
`ν_d.real {‖x‖ ≤ ∫ ‖y‖ dν_d} = (d / (d + 1)) ^ d ≥ exp (-1)`. -/
theorem uniformBodyMeasure_closedBall_sublevel_witness {d : ℕ} (hd : 1 ≤ d) :
    let ν : Measure (EuclideanSpace ℝ (Fin d)) :=
      uniformBodyMeasure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    IsLogConcaveMeasure ν ∧
      (∫ x, ‖x‖ ∂ν) = (d : ℝ) / (d + 1) ∧
      ν.real {x | ‖x‖ ≤ ∫ y, ‖y‖ ∂ν} = ((d : ℝ) / (d + 1)) ^ d ∧
      Real.exp (-1) ≤ ((d : ℝ) / (d + 1)) ^ d := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := uniformBodyMeasure K
  have hlc : IsLogConcaveMeasure ν := isLogConcaveMeasure_uniformBodyMeasure (convex_closedBall 0 1)
    (isCompact_closedBall 0 1) ⟨0, by simp [K, interior_closedBall]⟩
  have : IsProbabilityMeasure ν := hlc.isProbabilityMeasure
  have hint_norm : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) ν := by
    simpa only [pow_one] using hlc.integrable_norm_pow 1
  have hmeas_lt : ∀ r ∈ Ioc (0 : ℝ) 1, ν {x | r < ‖x‖} = ENNReal.ofReal (1 - r ^ d) := by
    intro r hr
    have hcomp_eq : {x : EuclideanSpace ℝ (Fin d) | r < ‖x‖} =
        {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ r}ᶜ := by ext x; simp
    have hle_real := measureReal_uniformBodyMeasure_closedBall hd hr.1.le hr.2
    have hprob_comp := measureReal_compl (μ := ν)
      (s := {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ r})
      (measurableSet_le continuous_norm.measurable measurable_const)
    have huniv_real : ν.real univ = 1 := by simp [measureReal_def]
    rw [huniv_real] at hprob_comp
    have hgt_real : ν.real {x | r < ‖x‖} = 1 - r ^ d := by rw [hcomp_eq, hprob_comp, ← hle_real]
    rw [← hgt_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
  have hmeas_gt1 : ∀ r : ℝ, 1 ≤ r → ν {x | r < ‖x‖} = 0 := by
    intro r hr
    have hsub : {x : EuclideanSpace ℝ (Fin d) | r < ‖x‖} ∩ K = ∅ := by
      ext x
      simp only [K, mem_inter_iff, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
        mem_empty_iff_false, iff_false, not_and, not_le]
      exact fun hrx ↦ lt_of_le_of_lt hr hrx
    dsimp [ν]
    rw [uniformBodyMeasure_def, smul_apply,
      Measure.restrict_apply (measurableSet_lt measurable_const continuous_norm.measurable), hsub,
      measure_empty, smul_zero]
  have hanti : Antitone fun r : ℝ ↦ ν {x : EuclideanSpace ℝ (Fin d) | r < ‖x‖} :=
    fun _ _ hab ↦ measure_mono fun _ hx ↦ lt_of_le_of_lt hab hx
  have hmeas_tail : Measurable fun r : ℝ ↦ ν {x : EuclideanSpace ℝ (Fin d) | r < ‖x‖} :=
    hanti.measurable
  have hlint_eq : ∫⁻ x, ENNReal.ofReal ‖x‖ ∂ν = ENNReal.ofReal ((d : ℝ) / (d + 1)) := by
    rw [lintegral_eq_lintegral_meas_lt ν (ae_of_all _ fun _ ↦ norm_nonneg _)
      continuous_norm.measurable.aemeasurable]
    have h0_Ioi : ∫⁻ r in Ioi (1 : ℝ), ν {x | r < ‖x‖} = 0 := by
      rw [setLIntegral_eq_zero_iff measurableSet_Ioi hmeas_tail]
      exact ae_of_all _ fun r hr ↦ by simp [hmeas_gt1 r (mem_Ioi.mp hr).le]
    have hIoi_eq :
        ∫⁻ r in Ioi (0 : ℝ), ν {x | r < ‖x‖} = ∫⁻ r in Ioc (0 : ℝ) 1, ν {x | r < ‖x‖} := by
      have hun : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
        ext r; simp only [mem_Ioi, mem_union]
        exact ⟨fun hr ↦ (le_or_gt r 1).imp (fun h ↦ ⟨hr, h⟩) id,
          fun h ↦ h.elim And.left (fun h ↦ lt_trans zero_lt_one h)⟩
      rw [hun, lintegral_union measurableSet_Ioi (Set.disjoint_left.mpr fun r h1 h2 ↦
        (not_le_of_gt (mem_Ioi.mp h2) (Set.mem_Ioc.mp h1).2)), h0_Ioi, add_zero]
    rw [hIoi_eq, setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ hmeas_lt r hr]
    have hint_poly : IntegrableOn (fun r : ℝ ↦ 1 - r ^ d) (Ioc 0 1) volume :=
      (continuous_const.sub (continuous_pow d)).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_poly
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr ↦
        sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2))),
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub (a := 0) (b := 1) intervalIntegrable_const
        ((continuous_pow d).intervalIntegrable 0 1),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, integral_pow,
      one_pow, zero_pow (Nat.succ_ne_zero d), sub_zero]
    congr 1; field_simp; ring
  have hmean : ∫ x, ‖x‖ ∂ν = (d : ℝ) / (d + 1) := by
    have hof : ENNReal.ofReal (∫ x, ‖x‖ ∂ν) = ENNReal.ofReal ((d : ℝ) / (d + 1)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_norm (ae_of_all _ fun _ ↦ norm_nonneg _),
        hlint_eq]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)
      (by positivity)).mp hof
  have hsub : ν.real {x | ‖x‖ ≤ ∫ y, ‖y‖ ∂ν} = ((d : ℝ) / (d + 1)) ^ d := by
    rw [hmean]
    exact measureReal_uniformBodyMeasure_closedBall hd (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith))
  have hexp : Real.exp (-1) ≤ ((d : ℝ) / (d + 1)) ^ d := by
    rw [← hsub]
    exact ConvexOn.exp_neg_one_le_measureReal_sublevel_integral_of_isLogConcaveMeasure hlc
      continuous_norm.measurable hint_norm (convexOn_norm convex_univ)
  exact ⟨hlc, hmean, hsub, hexp⟩

/-- **Asymptotic sharpness of the `e⁻¹` sublevel bound**: on Euclidean unit balls in dimension
`d → ∞`, the sublevel measure at the mean norm converges to `Real.exp (-1)`. -/
theorem tendsto_uniformBodyMeasure_closedBall_sublevel_exp_neg_one :
    Tendsto (fun d : ℕ ↦
      (uniformBodyMeasure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).real
        {x : EuclideanSpace ℝ (Fin d) |
          ‖x‖ ≤ ∫ y, ‖y‖ ∂(uniformBodyMeasure
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))})
      atTop (𝓝 (Real.exp (-1))) := by
  have htend_inv : Tendsto (fun d : ℕ ↦ (1 + 1 / (d : ℝ)) ^ d) atTop (𝓝 (Real.exp 1)) :=
    Real.tendsto_one_add_div_pow_exp 1
  have htend_recip : Tendsto (fun d : ℕ ↦ ((1 + 1 / (d : ℝ)) ^ d)⁻¹) atTop (𝓝 (Real.exp 1)⁻¹) :=
    htend_inv.inv₀ (Real.exp_pos 1).ne'
  rw [← Real.exp_neg] at htend_recip
  refine htend_recip.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hwit := (uniformBodyMeasure_closedBall_sublevel_witness hd).2.2.1
  rw [hwit, ← inv_pow]
  congr 1
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  field_simp [hd0]

end BallSharpnessWitness

end Convex
