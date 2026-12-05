module

public import PaperLib.Probability.Cdf.IntegralTransformExt
public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.Gaussian.Ehrhard.MaximumPrinciple
public import Mathlib.Probability.Independence.Basic

import PaperLib.Statistics.InferentialModel.Possibility
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Extended-Normal Quantile Calculus and Stouffer Dominance

This module develops the extended-real standard normal cumulative distribution function
`ProbabilityTheory.stdNormalCdfEReal`, pairs it with
`PaperLib.ProbabilityTheory.stdNormalQuantileEReal`
(from `PaperLib.Probability.Gaussian.Ehrhard.MaximumPrinciple`), and proves non-asymptotic Stouffer
combination dominance both along sequential filtrations of conditionally super-uniform statistics
and across finite families of mutually independent extended-real random variables:

1. **Extended normal CDF and quantile Galois calculus**: `ProbabilityTheory.stdNormalCdfEReal`
   paired with `PaperLib.ProbabilityTheory.stdNormalQuantileEReal`, with reflection symmetry,
   two-sided inversion (`ProbabilityTheory.stdNormalCdfEReal_stdNormalQuantileEReal`,
   `ProbabilityTheory.stdNormalQuantileEReal_stdNormalCdfEReal`), measurability
   (`ProbabilityTheory.measurable_stdNormalQuantileEReal`), and extended-real Galois equivalences
   (`ProbabilityTheory.stdNormalQuantileEReal_le_iff`,
   `ProbabilityTheory.stdNormalQuantileEReal_le_iff_of_mem_Icc`,
   `ProbabilityTheory.lt_stdNormalQuantileEReal_iff`).
2. **Antitone Gaussian expectation comparison and Stouffer dominance**:
   `ProbabilityTheory.ae_ne_bot_of_measureReal_le_cdf_gaussianReal`,
   `ProbabilityTheory.integral_antitone_le_integral_gaussianReal`, sequential conditional Stouffer
   dominance (`ProbabilityTheory.measureReal_sum_stdNormalQuantileEReal_le`,
   `ProbabilityTheory.measureReal_stdNormalCdfEReal_sum_stdNormalQuantileEReal_le`), independent
   block Stouffer dominance (`ProbabilityTheory.measureReal_add_indep_ereal_le`,
   `ProbabilityTheory.measureReal_finset_sum_indep_ereal_le`,
   `ProbabilityTheory.measureReal_sum_indep_ereal_le`), and Gaussian equality and `⊤`-outcome
   sharpness witnesses.

## Main declarations

* `ProbabilityTheory.stdNormalCdfEReal`,
  `ProbabilityTheory.stdNormalQuantileEReal_le_iff`,
  `ProbabilityTheory.stdNormalQuantileEReal_le_iff_of_mem_Icc`,
  `ProbabilityTheory.lt_stdNormalQuantileEReal_iff`,
  `ProbabilityTheory.stdNormalCdfEReal_stdNormalQuantileEReal`,
  `ProbabilityTheory.stdNormalQuantileEReal_stdNormalCdfEReal`,
  `ProbabilityTheory.stdNormalQuantileEReal_one_sub`,
  `ProbabilityTheory.measurable_stdNormalQuantileEReal`.
* `ProbabilityTheory.ae_ne_bot_of_measureReal_le_cdf_gaussianReal`,
  `ProbabilityTheory.integral_antitone_le_integral_gaussianReal`.
* `ProbabilityTheory.measureReal_sum_stdNormalQuantileEReal_le`,
  `ProbabilityTheory.measureReal_stdNormalCdfEReal_sum_stdNormalQuantileEReal_le`,
  `ProbabilityTheory.measureReal_add_indep_ereal_le`,
  `ProbabilityTheory.measureReal_finset_sum_indep_ereal_le`,
  `ProbabilityTheory.measureReal_sum_indep_ereal_le`.
* `ProbabilityTheory.measureReal_sum_stdNormalQuantileEReal_pi_gaussianReal_eq`,
  `ProbabilityTheory.exists_sequential_stouffer_witness_eq`,
  `ProbabilityTheory.exists_indep_ereal_top_stouffer_witness`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-! ### Extended Standard Normal CDF and Quantile -/

section ExtendedStandardNormal

/-- Extended-real standard normal cumulative distribution function `Φ : EReal → [0, 1]`,
sending `⊥ ↦ 0`, `(r : ℝ) ↦ cdf (gaussianReal 0 1) r`, and `⊤ ↦ 1`. -/
noncomputable def stdNormalCdfEReal (x : EReal) : ℝ :=
  EReal.rec 0 (cdf (gaussianReal 0 1)) 1 x

/-- Function-level unfolding of `ProbabilityTheory.stdNormalCdfEReal`. -/
theorem stdNormalCdfEReal_def : stdNormalCdfEReal = EReal.rec 0 (cdf (gaussianReal 0 1)) 1 := rfl

@[simp, grind =] theorem stdNormalCdfEReal_bot : stdNormalCdfEReal ⊥ = 0 := rfl

@[simp, grind =] theorem stdNormalCdfEReal_coe (r : ℝ) :
    stdNormalCdfEReal (r : EReal) = cdf (gaussianReal 0 1) r := rfl

@[simp, grind =] theorem stdNormalCdfEReal_top : stdNormalCdfEReal ⊤ = 1 := rfl

/-- `stdNormalCdfEReal` is everywhere nonnegative. -/
theorem stdNormalCdfEReal_nonneg (x : EReal) : 0 ≤ stdNormalCdfEReal x := by
  induction x with | bot => exact le_rfl | coe r => exact cdf_nonneg _ r | top => exact zero_le_one

/-- `stdNormalCdfEReal` is everywhere bounded above by `1`. -/
theorem stdNormalCdfEReal_le_one (x : EReal) : stdNormalCdfEReal x ≤ 1 := by
  induction x with | bot => exact zero_le_one | coe r => exact cdf_le_one _ r | top => exact le_rfl

/-- `stdNormalCdfEReal` takes values in `[0, 1]`. -/
theorem stdNormalCdfEReal_mem_Icc (x : EReal) : stdNormalCdfEReal x ∈ Set.Icc 0 1 :=
  ⟨stdNormalCdfEReal_nonneg x, stdNormalCdfEReal_le_one x⟩

/-- `stdNormalCdfEReal` is strictly increasing on `EReal`. -/
theorem strictMono_stdNormalCdfEReal : StrictMono stdNormalCdfEReal := by
  intro x y hxy
  induction x with
  | bot =>
    induction y with
    | bot => exact absurd hxy (lt_irrefl _)
    | coe r => exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero r
    | top => exact zero_lt_one
  | coe r =>
    induction y with
    | bot => exact absurd hxy not_lt_bot
    | coe s =>
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
        (EReal.coe_lt_coe_iff.mp hxy)
    | top => exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero r
  | top => exact absurd hxy not_top_lt

/-- `stdNormalCdfEReal` is monotone nondecreasing on `EReal`. -/
theorem monotone_stdNormalCdfEReal : Monotone stdNormalCdfEReal :=
  strictMono_stdNormalCdfEReal.monotone

@[simp] theorem stdNormalCdfEReal_le_stdNormalCdfEReal_iff {x y : EReal} :
    stdNormalCdfEReal x ≤ stdNormalCdfEReal y ↔ x ≤ y := strictMono_stdNormalCdfEReal.le_iff_le

@[simp] theorem stdNormalCdfEReal_lt_stdNormalCdfEReal_iff {x y : EReal} :
    stdNormalCdfEReal x < stdNormalCdfEReal y ↔ x < y := strictMono_stdNormalCdfEReal.lt_iff_lt

@[simp] theorem stdNormalCdfEReal_eq_zero_iff {x : EReal} : stdNormalCdfEReal x = 0 ↔ x = ⊥ :=
  strictMono_stdNormalCdfEReal.injective.eq_iff' stdNormalCdfEReal_bot

@[simp] theorem stdNormalCdfEReal_pos_iff {x : EReal} : 0 < stdNormalCdfEReal x ↔ ⊥ < x :=
  stdNormalCdfEReal_lt_stdNormalCdfEReal_iff (x := ⊥)

@[simp] theorem stdNormalCdfEReal_eq_one_iff {x : EReal} : stdNormalCdfEReal x = 1 ↔ x = ⊤ :=
  strictMono_stdNormalCdfEReal.injective.eq_iff' stdNormalCdfEReal_top

@[simp] theorem stdNormalCdfEReal_lt_one_iff {x : EReal} : stdNormalCdfEReal x < 1 ↔ x < ⊤ :=
  stdNormalCdfEReal_lt_stdNormalCdfEReal_iff (y := ⊤)

/-- Symmetry of the extended standard normal CDF: `Φ(-x) = 1 - Φ(x)`. -/
theorem stdNormalCdfEReal_neg (x : EReal) : stdNormalCdfEReal (-x) = 1 - stdNormalCdfEReal x := by
  induction x with
  | bot => simp
  | coe r => simpa only [← EReal.coe_neg, stdNormalCdfEReal_coe] using
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg r
  | top => simp

@[simp] theorem stdNormalCdfEReal_zero : stdNormalCdfEReal 0 = 2⁻¹ := by
  change stdNormalCdfEReal ((0 : ℝ) : EReal) = 2⁻¹
  rw [stdNormalCdfEReal_coe, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, one_div]

@[fun_prop] theorem measurable_stdNormalCdfEReal : Measurable stdNormalCdfEReal :=
  monotone_stdNormalCdfEReal.measurable

/-- `stdNormalCdfEReal x` equals `(gaussianReal 0 1).real (Real.toEReal ⁻¹' Set.Iic x)`. -/
theorem stdNormalCdfEReal_eq_measureReal (x : EReal) :
    stdNormalCdfEReal x = (gaussianReal 0 1).real (Real.toEReal ⁻¹' Set.Iic x) := by
  induction x with
  | bot => have h : Real.toEReal ⁻¹' Set.Iic (⊥ : EReal) = ∅ := by ext z; simp
           rw [stdNormalCdfEReal_bot, h, measureReal_empty]
  | coe r => rw [stdNormalCdfEReal_coe, EReal.preimage_coe_Iic, cdf_eq_real]
  | top => have h : Real.toEReal ⁻¹' Set.Iic (⊤ : EReal) = Set.univ := by ext z; simp
           rw [stdNormalCdfEReal_top, h, probReal_univ]

/-- **Galois equivalence for the extended standard normal quantile** on `(0, 1]`:
`stdNormalQuantileEReal p ≤ x ↔ p ≤ stdNormalCdfEReal x`. -/
theorem stdNormalQuantileEReal_le_iff {p : ℝ} {x : EReal} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    stdNormalQuantileEReal p ≤ x ↔ p ≤ stdNormalCdfEReal x := by
  rcases hp1.lt_or_eq with hp1_lt | rfl
  · rw [stdNormalQuantileEReal_of_mem_Ioo ⟨hp0, hp1_lt⟩, stdNormalQuantile_eq_quantile]
    induction x with
    | bot => simp [hp0.not_ge]
    | coe r => rw [EReal.coe_le_coe_iff, stdNormalCdfEReal_coe]
               exact Measure.quantile_le_iff (gaussianReal 0 1) hp0 hp1_lt
    | top => simp [hp1]
  · rw [stdNormalQuantileEReal_of_one_le le_rfl, top_le_iff]
    exact ⟨fun hx ↦ by subst hx; simp,
      fun hx ↦ stdNormalCdfEReal_eq_one_iff.mp (le_antisymm (stdNormalCdfEReal_le_one x) hx)⟩

/-- Extended Galois equivalence on the closed unit interval `[0, 1]`. -/
theorem stdNormalQuantileEReal_le_iff_of_mem_Icc {p : ℝ} {x : EReal} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    stdNormalQuantileEReal p ≤ x ↔ p ≤ stdNormalCdfEReal x := by
  rcases hp0.lt_or_eq with hp0_lt | rfl
  · exact stdNormalQuantileEReal_le_iff hp0_lt hp1
  · simp [stdNormalCdfEReal_nonneg x]

/-- Contrapositive Galois equivalence for `stdNormalQuantileEReal` on `(0, 1]`. -/
theorem lt_stdNormalQuantileEReal_iff {p : ℝ} {x : EReal} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    x < stdNormalQuantileEReal p ↔ stdNormalCdfEReal x < p := by
  simpa only [not_le] using (stdNormalQuantileEReal_le_iff (x := x) hp0 hp1).not

/-- `stdNormalQuantileEReal p ≠ ⊥` whenever `0 < p`. -/
theorem stdNormalQuantileEReal_ne_bot_of_pos {p : ℝ} (hp : 0 < p) :
    stdNormalQuantileEReal p ≠ ⊥ := by
  rcases lt_or_ge p 1 with hp1 | hp1
  · rw [stdNormalQuantileEReal_of_mem_Ioo ⟨hp, hp1⟩]; exact EReal.coe_ne_bot _
  · rw [stdNormalQuantileEReal_of_one_le hp1]; simp

/-- `stdNormalQuantileEReal p ≠ ⊤` whenever `p < 1`. -/
theorem stdNormalQuantileEReal_ne_top_of_lt_one {p : ℝ} (hp : p < 1) :
    stdNormalQuantileEReal p ≠ ⊤ := by
  rcases le_or_gt p 0 with hp0 | hp0
  · rw [stdNormalQuantileEReal_of_nonpos hp0]; simp
  · rw [stdNormalQuantileEReal_of_mem_Ioo ⟨hp0, hp⟩]; exact EReal.coe_ne_top _

@[simp] theorem stdNormalQuantileEReal_eq_bot_iff {p : ℝ} :
    stdNormalQuantileEReal p = ⊥ ↔ p ≤ 0 :=
  ⟨fun h ↦ by_contra fun hp ↦ stdNormalQuantileEReal_ne_bot_of_pos (not_le.mp hp) h,
    stdNormalQuantileEReal_of_nonpos⟩

@[simp] theorem stdNormalQuantileEReal_eq_top_iff {p : ℝ} :
    stdNormalQuantileEReal p = ⊤ ↔ 1 ≤ p :=
  ⟨fun h ↦ by_contra fun hp ↦ stdNormalQuantileEReal_ne_top_of_lt_one (not_le.mp hp) h,
    stdNormalQuantileEReal_of_one_le⟩

/-- Right inversion: `stdNormalCdfEReal (stdNormalQuantileEReal p) = p` on `[0, 1]`. -/
@[simp] theorem stdNormalCdfEReal_stdNormalQuantileEReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    stdNormalCdfEReal (stdNormalQuantileEReal p) = p := by
  rcases hp0.eq_or_lt with rfl | hp0_lt; · simp
  rcases hp1.eq_or_lt with rfl | hp1_lt; · simp
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [stdNormalQuantileEReal_of_mem_Ioo ⟨hp0_lt, hp1_lt⟩, stdNormalQuantile_eq_quantile,
    stdNormalCdfEReal_coe]
  exact Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) hp0_lt hp1_lt

/-- Left inversion: `stdNormalQuantileEReal (stdNormalCdfEReal x) = x` for every `x : EReal`. -/
@[simp] theorem stdNormalQuantileEReal_stdNormalCdfEReal (x : EReal) :
    stdNormalQuantileEReal (stdNormalCdfEReal x) = x := by
  induction x with
  | bot => simp
  | coe r => rw [stdNormalCdfEReal_coe, stdNormalQuantileEReal_cdf_gaussianReal]
  | top => simp

/-- Anti-symmetry: `stdNormalQuantileEReal (1 - p) = -stdNormalQuantileEReal p` on `[0, 1]`. -/
theorem stdNormalQuantileEReal_one_sub {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    stdNormalQuantileEReal (1 - p) = -stdNormalQuantileEReal p := by
  apply strictMono_stdNormalCdfEReal.injective
  rw [stdNormalCdfEReal_stdNormalQuantileEReal (sub_nonneg.mpr hp1) (sub_le_self 1 hp0),
    stdNormalCdfEReal_neg, stdNormalCdfEReal_stdNormalQuantileEReal hp0 hp1]

@[simp] theorem stdNormalQuantileEReal_inv_two : stdNormalQuantileEReal 2⁻¹ = 0 := by
  rw [← stdNormalCdfEReal_zero, stdNormalQuantileEReal_stdNormalCdfEReal]

@[fun_prop] theorem measurable_stdNormalQuantileEReal : Measurable stdNormalQuantileEReal :=
  monotone_stdNormalQuantileEReal.measurable

end ExtendedStandardNormal

/-! ### Antitone Expectation Comparison and Stouffer Dominance -/

section AntitoneComparisonAndStouffer

private lemma integrable_ite_le_one {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Preorder β] [DecidableLE β] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → β}
    (hf : AEMeasurable f μ) (c : β) (hc : MeasurableSet (Set.Iic c)) :
    Integrable (fun ω ↦ if f ω ≤ c then (1 : ℝ) else 0) μ := by
  have hm : Measurable fun ω ↦ if hf.mk f ω ≤ c then (1 : ℝ) else 0 :=
    Measurable.ite (hf.measurable_mk hc) measurable_const measurable_const
  refine (integrable_const (1 : ℝ)).mono' (hm.aestronglyMeasurable.congr ?_) ?_
  · filter_upwards [hf.ae_eq_mk] with ω hω; simp [hω]
  · exact ae_of_all _ fun ω ↦ by split_ifs <;> norm_num

private lemma integral_ite_le_real_of_ae {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Preorder β] [DecidableLE β] {μ : Measure Ω} (f g : Ω → β)
    (hgm : Measurable g) (hae : f =ᵐ[μ] g) (c : β) (hc : MeasurableSet (Set.Iic c)) :
    ∫ ω, (if f ω ≤ c then (1 : ℝ) else 0) ∂μ = μ.real {ω | f ω ≤ c} := by
  have hmk : MeasurableSet (g ⁻¹' Set.Iic c) := hgm hc
  have h_ae : (fun ω ↦ if f ω ≤ c then (1 : ℝ) else 0) =ᵐ[μ]
      (g ⁻¹' Set.Iic c).indicator (1 : Ω → ℝ) :=
    hae.mono fun ω hω ↦ by simp [hω, Set.indicator]
  have hs_ae : (g ⁻¹' Set.Iic c : Set Ω) =ᵐ[μ] {ω | f ω ≤ c} :=
    hae.mono fun ω hω ↦ by simp [hω]
  rw [integral_congr_ae h_ae, integral_indicator_one hmk, measureReal_congr hs_ae]

private lemma integral_ite_le_real {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Preorder β] [DecidableLE β] {μ : Measure Ω} {f : Ω → β}
    (hf : AEMeasurable f μ) (c : β) (hc : MeasurableSet (Set.Iic c)) :
    ∫ ω, (if f ω ≤ c then (1 : ℝ) else 0) ∂μ = μ.real {ω | f ω ≤ c} :=
  integral_ite_le_real_of_ae f (hf.mk f) hf.measurable_mk hf.ae_eq_mk c hc

/-- Any extended-real random variable whose lower tails are dominated by `cdf (gaussianReal 0 v)`
is almost surely different from `⊥`. -/
theorem ae_ne_bot_of_measureReal_le_cdf_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : ℝ≥0} {X : Ω → EReal}
    (hdom : ∀ r : ℝ, μ.real {ω | X ω ≤ (r : EReal)} ≤ cdf (gaussianReal 0 v) r) :
    ∀ᵐ ω ∂μ, X ω ≠ ⊥ := by
  rw [ae_iff]
  have hle (n : ℕ) :
      μ {a | ¬X a ≠ ⊥} ≤ ENNReal.ofReal (cdf (gaussianReal 0 v) (-(n : ℝ))) := calc
    μ {a | ¬X a ≠ ⊥} ≤ μ {ω | X ω ≤ (-(n : ℝ) : EReal)} :=
      measure_mono fun ω hω ↦ by simp [not_not.mp (mem_ofPred_eq.mp hω)]
    _ = ENNReal.ofReal (μ.real {ω | X ω ≤ (-(n : ℝ) : EReal)}) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (cdf (gaussianReal 0 v) (-(n : ℝ))) :=
      ENNReal.ofReal_le_ofReal (hdom (-(n : ℝ)))
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (cdf (gaussianReal 0 v) (-(n : ℝ))))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_cdf_atBot (gaussianReal 0 v)).comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) bot_le

private lemma integrableOn_measureReal_ge {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (φ : E → ℝ) :
    IntegrableOn (fun t : ℝ ↦ ν.real {a | t ≤ φ a}) (Set.Ioc 0 1) volume :=
  (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono'
    (Antitone.measurable fun _ _ hst ↦ measureReal_mono fun _ h ↦ hst.trans h).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

/-- **Antitone expectation comparison against a centered Gaussian.** If `X : Ω → EReal` is
`AEMeasurable`, almost surely `≠ ⊥`, and has lower tails dominated by `cdf (gaussianReal 0 v)`, then
for any antitone measurable `g : EReal → ℝ` with `0 ≤ g ≤ 1` and `g ⊤ = 0`,
`∫ ω, g (X ω) ∂μ ≤ ∫ z, g (z : EReal) ∂gaussianReal 0 v`. -/
theorem integral_antitone_le_integral_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : ℝ≥0} {X : Ω → EReal}
    (hX : AEMeasurable X μ) (hX_bot : ∀ᵐ ω ∂μ, X ω ≠ ⊥)
    (hdom : ∀ r : ℝ, μ.real {ω | X ω ≤ (r : EReal)} ≤ cdf (gaussianReal 0 v) r)
    {g : EReal → ℝ} (hg_anti : Antitone g) (hg_meas : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (hg_top : g ⊤ = 0) :
    ∫ ω, g (X ω) ∂μ ≤ ∫ z, g (z : EReal) ∂gaussianReal 0 v := by
  let γ : Measure ℝ := gaussianReal 0 v
  have hfX_int : Integrable (fun ω ↦ g (X ω)) μ :=
    (integrable_const (1 : ℝ)).mono' (hg_meas.comp_aemeasurable hX).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hg0 _)]; exact hg1 _)
  have hfγ_int : Integrable (fun z : ℝ ↦ g (z : EReal)) γ :=
    (integrable_const (1 : ℝ)).mono' (hg_meas.comp measurable_coe_real_ereal).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hg0 _)]; exact hg1 _)
  rw [hfX_int.integral_eq_integral_Ioc_meas_le (ae_of_all _ fun _ ↦ hg0 _)
      (ae_of_all _ fun _ ↦ hg1 _),
    hfγ_int.integral_eq_integral_Ioc_meas_le (ae_of_all _ fun _ ↦ hg0 _)
      (ae_of_all _ fun _ ↦ hg1 _)]
  refine setIntegral_mono_on (integrableOn_measureReal_ge μ _) (integrableOn_measureReal_ge γ _)
    measurableSet_Ioc fun t ht ↦ ?_
  have ht0 : 0 < t := ht.1
  let S : Set ℝ := {r : ℝ | t ≤ g (r : EReal)}
  by_cases hSne : S.Nonempty
  swap
  · have hSempty : S = ∅ := not_nonempty_iff_eq_empty.mp hSne
    have hnull : μ {ω | t ≤ g (X ω)} = 0 := by
      refine measure_mono_null (t := {a | ¬X a ≠ ⊥}) (fun ω hω ↦ ?_) (ae_iff.mp hX_bot)
      simp only [mem_ofPred_eq, not_not] at hω ⊢
      by_contra hne_bot
      rcases eq_or_ne (X ω) ⊤ with htop | hne_top
      · rw [htop, hg_top] at hω; exact ht0.not_ge hω
      · have hcoe : X ω = ((X ω).toReal : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
        rw [hcoe] at hω
        have hr : (X ω).toReal ∈ S := hω
        rw [hSempty] at hr; exact hr
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact measureReal_nonneg
  by_cases hSbdd : BddAbove S
  swap
  · have hSuniv : {z : ℝ | t ≤ g (z : EReal)} = Set.univ := by
      ext z; simp only [mem_ofPred_eq, mem_univ, iff_true]
      obtain ⟨r, hr, hzr⟩ := not_bddAbove_iff.mp hSbdd z
      exact hr.trans (hg_anti (EReal.coe_le_coe_iff.mpr hzr.le))
    rw [hSuniv, probReal_univ]; exact measureReal_le_one
  set s : ℝ := sSup S
  by_cases hs : s ∈ S
  · have hS_eq : {z : ℝ | t ≤ g (z : EReal)} = Set.Iic s := by
      ext z; exact ⟨fun hz ↦ le_csSup hSbdd hz,
        fun hz ↦ hs.trans (hg_anti (EReal.coe_le_coe_iff.mpr hz))⟩
    have h_ae_sub : {ω | t ≤ g (X ω)} ≤ᵐ[μ] {ω | X ω ≤ (s : EReal)} := by
      filter_upwards [hX_bot] with ω hbot hω
      rcases eq_or_ne (X ω) ⊤ with htop | hne_top
      · rw [htop, hg_top] at hω; exact absurd hω ht0.not_ge
      · have hcoe : X ω = ((X ω).toReal : EReal) := (EReal.coe_toReal hne_top hbot).symm
        rw [hcoe] at hω ⊢
        exact EReal.coe_le_coe_iff.mpr (le_csSup hSbdd hω)
    calc μ.real {ω | t ≤ g (X ω)}
        ≤ μ.real {ω | X ω ≤ (s : EReal)} :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h_ae_sub)
      _ ≤ cdf γ s := hdom s
      _ = γ.real (Set.Iic s) := cdf_eq_real γ s
      _ = γ.real {z | t ≤ g (z : EReal)} := by rw [hS_eq]
  · have hS_eq : {z : ℝ | t ≤ g (z : EReal)} = Set.Iio s := by
      ext z; refine ⟨fun hz ↦ lt_of_le_of_ne (le_csSup hSbdd hz) fun hzeq ↦ hs (hzeq ▸ hz),
        fun hz ↦ let ⟨r, hr, hzr⟩ := exists_lt_of_lt_csSup hSne hz
          hr.trans (hg_anti (EReal.coe_le_coe_iff.mpr hzr.le))⟩
    let sn : ℕ → ℝ := fun n ↦ s - 1 / ((n : ℝ) + 1)
    have hsn_mono : Monotone fun n : ℕ ↦ {ω | X ω ≤ (sn n : EReal)} := fun m n hmn ω hω ↦
      hω.trans (EReal.coe_le_coe_iff.mpr <| sub_le_sub_left
        (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by gcongr)) s)
    have hsn_sub : {ω | t ≤ g (X ω)} ≤ᵐ[μ] ⋃ n : ℕ, {ω | X ω ≤ (sn n : EReal)} := by
      filter_upwards [hX_bot] with ω hbot hω
      rcases eq_or_ne (X ω) ⊤ with htop | hne_top
      · rw [htop, hg_top] at hω; exact absurd hω ht0.not_ge
      · have hcoe : X ω = ((X ω).toReal : EReal) := (EReal.coe_toReal hne_top hbot).symm
        rw [hcoe] at hω
        have hrS : (X ω).toReal ∈ S := hω
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr
          (lt_of_le_of_ne (le_csSup hSbdd hrS) fun hreq ↦ hs (by dsimp [s]; rwa [← hreq])))
        refine mem_iUnion.mpr ⟨n, ?_⟩
        rw [mem_ofPred_eq, hcoe, EReal.coe_le_coe_iff]; dsimp [sn]; linarith
    have hIic_mono : Monotone fun n : ℕ ↦ Set.Iic (sn n) := fun m n hmn ↦
      Set.Iic_subset_Iic.mpr <| sub_le_sub_left
        (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by gcongr)) s
    have hIio_eq : (⋃ n : ℕ, Set.Iic (sn n)) = Set.Iio s := by
      ext z; simp only [mem_iUnion, mem_Iic, mem_Iio, sn]
      exact ⟨fun ⟨n, hn⟩ ↦ hn.trans_lt (sub_lt_self s (by positivity)),
        fun hzs ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hzs); ⟨n, by linarith⟩⟩
    have hmeas : μ {ω | t ≤ g (X ω)} ≤ γ (Set.Iio s) := calc
      μ {ω | t ≤ g (X ω)} ≤ μ (⋃ n : ℕ, {ω | X ω ≤ (sn n : EReal)}) := measure_mono_ae hsn_sub
      _ = ⨆ n : ℕ, μ {ω | X ω ≤ (sn n : EReal)} := hsn_mono.measure_iUnion
      _ ≤ ⨆ n : ℕ, γ (Set.Iic (sn n)) := iSup_mono fun n ↦ by
          rw [← ofReal_cdf γ (sn n), ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
          exact ENNReal.ofReal_le_ofReal (hdom (sn n))
      _ = γ (⋃ n : ℕ, Set.Iic (sn n)) := hIic_mono.measure_iUnion.symm
      _ = γ (Set.Iio s) := by rw [hIio_eq]
    rw [hS_eq, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top γ _) hmeas

private lemma sum_ereal_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr ⟨hf a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma finsetPartition_g_step {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm_le : m ≤ mΩ)
    {P : Ω → ℝ} (hPm : Measurable P) (hP_cond : ∀ α : ℝ, 0 ≤ α →
      μ[(fun ω ↦ if P ω ≤ α then (1 : ℝ) else 0) | m] ≤ᵐ[μ] fun _ ↦ α)
    {G : Ω → ℝ} (hGm : Measurable[m] G) (hG0 : ∀ ω, 0 ≤ G ω) (hG1 : ∀ ω, G ω ≤ 1) :
    μ.real {ω | P ω ≤ G ω} ≤ ∫ ω, G ω ∂μ := by
  have : SigmaFinite (μ.trim hm_le) := inferInstance
  have hGmΩ : Measurable G := hGm.mono hm_le le_rfl
  have hG_int : Integrable G μ :=
    (integrable_const (1 : ℝ)).mono' hGmΩ.stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hG0 ω)]; exact hG1 ω)
  have hPG_meas : MeasurableSet {ω | P ω ≤ G ω} := measurableSet_le hPm hGmΩ
  have hPG_int : Integrable (fun ω ↦ if P ω ≤ G ω then (1 : ℝ) else 0) μ :=
    ((integrable_const (1 : ℝ)).indicator hPG_meas).congr
      (ae_of_all _ fun ω ↦ by simp [Set.indicator])
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt hε
  let M : ℕ := N + 1
  have hMpos : (0 : ℝ) < M := by positivity
  let B : Fin M → Set Ω := fun j ↦
    if j.1 = 0 then {ω | G ω ≤ (1 : ℝ) / M}
    else {ω | (j.1 : ℝ) / M < G ω ∧ G ω ≤ ((j.1 : ℝ) + 1) / M}
  have hBm : ∀ j : Fin M, MeasurableSet[m] (B j) := fun j ↦ by
    dsimp [B]; split_ifs
    · exact hGm measurableSet_Iic
    · exact (hGm measurableSet_Ioi).inter (hGm measurableSet_Iic)
  have hBmΩ : ∀ j : Fin M, MeasurableSet (B j) := fun j ↦ hm_le _ (hBm j)
  have hBdisj : Pairwise (Disjoint on B) := fun j₁ j₂ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
    have key : ∀ {a b : Fin M}, a.1 < b.1 → ω ∈ B a → ω ∈ B b → False := fun {a b} hlt ha hb ↦ by
      have ha_le : G ω ≤ ((a.1 : ℝ) + 1) / M := by
        by_cases h0 : a.1 = 0
        · dsimp [B] at ha; rw [ite_eq_left h0] at ha; simpa [h0] using ha
        · dsimp [B] at ha; rw [ite_eq_right h0] at ha; exact ha.2
      have hb_gt : (b.1 : ℝ) / M < G ω := by
        dsimp [B] at hb; rw [ite_eq_right (by omega : b.1 ≠ 0)] at hb; exact hb.1
      have hstep : ((a.1 : ℝ) + 1) / M ≤ (b.1 : ℝ) / M :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) hMpos.le
      linarith
    rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hlt
    · exact key hlt h₁ h₂
    · exact hne (Fin.ext heq)
    · exact key hlt h₂ h₁
  have hBcov : (⋃ j : Fin M, B j) = Set.univ := by
    ext ω; simp only [mem_iUnion, mem_univ, iff_true]
    let S : Finset (Fin M) := Finset.univ.filter fun j ↦ G ω ≤ ((j.1 : ℝ) + 1) / M
    have hSne : S.Nonempty := ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hdiv : (((Fin.last N).1 : ℝ) + 1) / M = 1 := by
        simp only [Fin.val_last, M, Nat.cast_add, Nat.cast_one]
        exact div_self (by positivity)
      rw [hdiv]; exact hG1 ω⟩⟩
    let j := S.min' hSne
    have hj_le : G ω ≤ ((j.1 : ℝ) + 1) / M := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    refine ⟨j, ?_⟩
    dsimp [B]; split_ifs with h0
    · simpa [h0] using hj_le
    · refine ⟨?_, hj_le⟩
      let jpred : Fin M := ⟨j.1 - 1, (Nat.sub_le j.1 1).trans_lt j.2⟩
      have hnot : jpred ∉ S := fun h ↦ by
        have := Finset.min'_le S jpred h; change j.1 ≤ j.1 - 1 at this; omega
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      have hcast : ((j.1 - 1 : ℕ) : ℝ) + 1 = (j.1 : ℝ) := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero h0), Nat.cast_one]; ring
      simpa [jpred, hcast] using hnot
  have hB_upper (j : Fin M) (ω : Ω) (hω : ω ∈ B j) : G ω ≤ ((j.1 : ℝ) + 1) / M := by
    by_cases h0 : j.1 = 0
    · dsimp [B] at hω; rw [ite_eq_left h0] at hω; simpa [h0] using hω
    · dsimp [B] at hω; rw [ite_eq_right h0] at hω; exact hω.2
  have hB_lower (j : Fin M) (ω : Ω) (hω : ω ∈ B j) : ((j.1 : ℝ) + 1) / M ≤ G ω + 1 / M := by
    by_cases h0 : j.1 = 0
    · dsimp [B] at hω; rw [ite_eq_left h0] at hω; rw [h0, Nat.cast_zero, zero_add]; linarith [hG0 ω]
    · dsimp [B] at hω; rw [ite_eq_right h0] at hω; rw [add_div]; linarith [hω.1]
  have hcell (j : Fin M) :
      ∫ ω in B j, (if P ω ≤ G ω then (1 : ℝ) else 0) ∂μ ≤ ∫ ω in B j, (G ω + 1 / M) ∂μ := by
    let α : ℝ := ((j.1 : ℝ) + 1) / M
    have hint_α : Integrable (fun ω ↦ if P ω ≤ α then (1 : ℝ) else 0) μ :=
      integrable_ite_le_one hPm.aemeasurable α measurableSet_Iic
    calc ∫ ω in B j, (if P ω ≤ G ω then (1 : ℝ) else 0) ∂μ
        ≤ ∫ ω in B j, (if P ω ≤ α then (1 : ℝ) else 0) ∂μ :=
          setIntegral_mono_on hPG_int.integrableOn hint_α.integrableOn (hBmΩ j) fun ω hω ↦ by
            split_ifs with h1 h2 h2
            · exact le_rfl
            · exact absurd (h1.trans (hB_upper j ω hω)) h2
            · exact zero_le_one
            · exact le_rfl
      _ = ∫ ω in B j, μ[(fun ω' ↦ if P ω' ≤ α then (1 : ℝ) else 0) | m] ω ∂μ :=
          (setIntegral_condExp hm_le hint_α (hBm j)).symm
      _ ≤ ∫ ω in B j, α ∂μ :=
          setIntegral_mono_ae_restrict integrable_condExp.integrableOn integrableOn_const
            (ae_restrict_le (hP_cond α (by positivity)))
      _ ≤ ∫ ω in B j, (G ω + 1 / M) ∂μ :=
          setIntegral_mono_on integrableOn_const ((hG_int.add (integrable_const _)).integrableOn)
            (hBmΩ j) (fun ω hω ↦ hB_lower j ω hω)
  calc μ.real {ω | P ω ≤ G ω}
      = ∫ ω, (if P ω ≤ G ω then (1 : ℝ) else 0) ∂μ := by
        have h_eq : (fun ω ↦ if P ω ≤ G ω then (1 : ℝ) else 0) =
            {ω | P ω ≤ G ω}.indicator (1 : Ω → ℝ) := by ext ω; simp [Set.indicator]
        rw [h_eq, integral_indicator_one hPG_meas]
    _ = ∫ ω in ⋃ j : Fin M, B j, (if P ω ≤ G ω then (1 : ℝ) else 0) ∂μ := by
        rw [hBcov, Measure.restrict_univ]
    _ = ∑ j : Fin M, ∫ ω in B j, (if P ω ≤ G ω then (1 : ℝ) else 0) ∂μ :=
        integral_iUnion_fintype hBmΩ hBdisj fun _ ↦ hPG_int.integrableOn
    _ ≤ ∑ j : Fin M, ∫ ω in B j, (G ω + 1 / M) ∂μ := Finset.sum_le_sum fun j _ ↦ hcell j
    _ = ∫ ω in ⋃ j : Fin M, B j, (fun ω ↦ G ω + 1 / M) ω ∂μ :=
        (integral_iUnion_fintype hBmΩ hBdisj
          fun _ ↦ (hG_int.add (integrable_const _)).integrableOn).symm
    _ = ∫ ω, (G ω + 1 / M) ∂μ := by rw [hBcov, Measure.restrict_univ]
    _ = (∫ ω, G ω ∂μ) + 1 / M := by
        rw [integral_add hG_int (integrable_const _), integral_const, probReal_univ,
          smul_eq_mul, one_mul]
    _ ≤ (∫ ω, G ω ∂μ) + ε := by
        have hM_lt : (1 : ℝ) / M < ε := by simpa [M, Nat.cast_add, Nat.cast_one] using hN_lt
        linarith

private lemma gaussianReal_add_const_mul_cdf (vPrev : ℝ≥0) {wLast : ℝ} (hw : 0 < wLast) (b : ℝ) :
    ∫ z : ℝ, cdf (gaussianReal 0 1) ((b - z) / wLast) ∂gaussianReal 0 vPrev =
      cdf (gaussianReal 0 (vPrev + Real.toNNReal (wLast ^ 2))) b := by
  let P := (gaussianReal 0 vPrev).prod (gaussianReal 0 1)
  let h : ℝ × ℝ → ℝ := fun p ↦ if p.1 + wLast * p.2 ≤ b then 1 else 0
  have hm_sum : Measurable fun p : ℝ × ℝ ↦ p.1 + wLast * p.2 :=
    measurable_fst.add (measurable_snd.const_mul wLast)
  have hint_h : Integrable h P := (integrable_const (1 : ℝ)).mono'
    (Measurable.ite (hm_sum measurableSet_Iic) measurable_const
      measurable_const).aestronglyMeasurable
    (ae_of_all _ fun p ↦ by dsimp [h]; split_ifs <;> norm_num)
  have hmap : P.map (fun p : ℝ × ℝ ↦ p.1 + wLast * p.2) =
      gaussianReal 0 (vPrev + Real.toNNReal (wLast ^ 2)) := by
    have hcomp : (fun p : ℝ × ℝ ↦ p.1 + wLast * p.2) =
        (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ Prod.map id (fun y ↦ wLast * y) := rfl
    rw [hcomp, ← Measure.map_map measurable_add
        (measurable_id.prodMap (measurable_const_mul wLast)),
      ← Measure.map_prod_map _ _ measurable_id (measurable_const_mul wLast), Measure.map_id]
    change (gaussianReal 0 vPrev) ∗ ((gaussianReal 0 1).map (wLast * ·)) = _
    rw [gaussianReal_map_const_mul wLast, mul_zero, mul_one, gaussianReal_conv_gaussianReal,
      zero_add]
    congr 2; apply NNReal.coe_injective; simp [sq_nonneg]
  have hcdf_eq : cdf (gaussianReal 0 (vPrev + Real.toNNReal (wLast ^ 2))) b =
      ∫ p : ℝ × ℝ, h p ∂P := by
    have hind : h = ((fun p : ℝ × ℝ ↦ p.1 + wLast * p.2) ⁻¹' Set.Iic b).indicator
        (1 : ℝ × ℝ → ℝ) := by ext p; simp [h, Set.indicator]
    rw [cdf_eq_real, ← hmap, map_measureReal_apply hm_sum measurableSet_Iic, hind,
      integral_indicator_one (hm_sum measurableSet_Iic)]
  rw [hcdf_eq, integral_prod h hint_h]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have hind2 : (fun y : ℝ ↦ h (z, y)) = (Set.Iic ((b - z) / wLast)).indicator (1 : ℝ → ℝ) := by
    ext y; simp only [h, Set.indicator_apply, Pi.one_apply, Set.mem_Iic]
    have heq : z + wLast * y ≤ b ↔ y ≤ (b - z) / wLast := by
      rw [le_div_iff₀' hw]; exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩
    simp [heq]
  dsimp only; rw [hind2, integral_indicator_one measurableSet_Iic, cdf_eq_real]

private lemma measureReal_sum_stdNormalQuantileEReal_le_aux (K : ℕ) :
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
      {P : Fin K → Ω → ℝ}, (∀ k, Measurable (P k)) → (∀ k ω, 0 < P k ω) →
      ∀ {w : Fin K → ℝ}, (∀ k, 0 ≤ w k) →
      ∀ {m : Fin K → MeasurableSpace Ω}, (∀ k, m k ≤ mΩ) →
      (∀ j k : Fin K, j < k → Measurable[m k] (P j)) →
      (∀ k : Fin K, ∀ α : ℝ, 0 ≤ α →
        μ[(fun ω ↦ if P k ω ≤ α then (1 : ℝ) else 0) | m k] ≤ᵐ[μ] fun _ ↦ α) →
      ∀ b : ℝ,
      μ.real {ω | ∑ k : Fin K, (w k : EReal) * stdNormalQuantileEReal (P k ω) ≤ (b : EReal)} ≤
        cdf (gaussianReal 0 (∑ k : Fin K, Real.toNNReal (w k ^ 2))) b := by
  induction K with
  | zero =>
    intro Ω mΩ μ _ P _ _ w _ m _ _ _ b
    simp only [Finset.univ_eq_empty, Finset.sum_empty, TauCeti.Probability.cdf_gaussianReal_zero]
    by_cases hb : 0 ≤ b
    · simp only [hb, ↓reduceIte]; exact measureReal_le_one
    · have hset : {ω : Ω | (0 : EReal) ≤ (b : EReal)} = ∅ := by ext ω; simp [not_le.mp hb]
      simp [hb]
  | succ K ih =>
    intro Ω mΩ μ _ P hPm hPpos w hw m hm_le hP_prev hcond b
    let ih_bound := ih (P := fun j ↦ P j.castSucc) (fun j ↦ hPm j.castSucc)
      (fun j ω ↦ hPpos j.castSucc ω) (w := fun j ↦ w j.castSucc) (fun j ↦ hw j.castSucc)
      (m := fun j ↦ m j.castSucc) (fun j ↦ hm_le j.castSucc)
      (fun j k hjk ↦ hP_prev j.castSucc k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hjk))
      (fun k α hα ↦ hcond k.castSucc α hα)
    let kLast : Fin (K + 1) := Fin.last K
    let vPrev : ℝ≥0 := ∑ j : Fin K, Real.toNNReal (w j.castSucc ^ 2)
    let wLast : ℝ := w kLast
    let T : Fin (K + 1) → Ω → EReal := fun k ω ↦ (w k : EReal) * stdNormalQuantileEReal (P k ω)
    let S : Ω → EReal := fun ω ↦ ∑ j : Fin K, T j.castSucc ω
    have hT_ne_bot (k : Fin (K + 1)) (ω : Ω) : T k ω ≠ ⊥ := by
      dsimp [T]; rcases (hw k).eq_or_lt with hw0 | hwpos
      · simp [← hw0]
      · exact (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _),
          .inr (stdNormalQuantileEReal_ne_bot_of_pos (hPpos k ω)),
          .inl (EReal.coe_ne_top _), .inl (EReal.coe_pos.mpr hwpos).le⟩
    have hS_ne_bot (ω : Ω) : S ω ≠ ⊥ := sum_ereal_ne_bot Finset.univ fun j _ ↦ hT_ne_bot _ ω
    have hsum_split (ω : Ω) : ∑ k : Fin (K + 1), T k ω = S ω + T kLast ω :=
      Fin.sum_univ_castSucc (fun k ↦ T k ω)
    have hv_split : (∑ k : Fin (K + 1), Real.toNNReal (w k ^ 2)) =
        vPrev + Real.toNNReal (wLast ^ 2) :=
      Fin.sum_univ_castSucc (fun k ↦ Real.toNNReal (w k ^ 2))
    rw [hv_split, show {ω | ∑ k : Fin (K + 1), T k ω ≤ (b : EReal)} =
        {ω | S ω + T kLast ω ≤ (b : EReal)} from by ext ω; simp [hsum_split]]
    rcases (hw kLast).eq_or_lt with hw0 | hwpos
    · have hTlast0 (ω : Ω) : T kLast ω = 0 := by simp [T, kLast, ← hw0]
      have hwLast0 : Real.toNNReal (wLast ^ 2) = 0 := by simp [wLast, kLast, ← hw0]
      simpa [hTlast0, hwLast0] using ih_bound b
    have hSm : Measurable[m kLast] S := Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_stdNormalQuantileEReal.comp
        (hP_prev j.castSucc kLast (Fin.castSucc_lt_last j)))
    have hS_aem : AEMeasurable S μ := (hSm.mono (hm_le kLast) le_rfl).aemeasurable
    let g : EReal → ℝ := EReal.rec 1 (fun s ↦ cdf (gaussianReal 0 1) ((b - s) / wLast)) 0
    have hg_anti : Antitone g := fun x y hxy ↦ by
      induction x with
      | bot => induction y with
        | bot => exact le_rfl | coe _ => exact cdf_le_one _ _ | top => exact zero_le_one
      | coe r => induction y with
        | bot => exact absurd hxy (by simp)
        | coe s => exact monotone_cdf _ (div_le_div_of_nonneg_right
            (sub_le_sub_left (EReal.coe_le_coe_iff.mp hxy) b) hwpos.le)
        | top => exact cdf_nonneg _ _
      | top => induction y with
        | bot => exact absurd hxy (by simp)
        | coe _ => exact absurd hxy (by simp) | top => exact le_rfl
    have hg_meas : Measurable g := hg_anti.measurable
    have hg0 : ∀ x, 0 ≤ g x := fun x ↦ by
      induction x with
      | bot => exact zero_le_one
      | coe _ => exact cdf_nonneg _ _
      | top => exact le_rfl
    have hg1 : ∀ x, g x ≤ 1 := fun x ↦ by
      induction x with
      | bot => exact le_rfl
      | coe _ => exact cdf_le_one _ _
      | top => exact zero_le_one
    have hevent : {ω | S ω + T kLast ω ≤ (b : EReal)} = {ω | P kLast ω ≤ g (S ω)} := by
      ext ω; simp only [mem_ofPred_eq]
      rcases eq_or_ne (S ω) ⊤ with htop | hne_top
      · rw [htop, EReal.top_add_of_ne_bot (hT_ne_bot kLast ω)]
        simpa [g] using hPpos kLast ω
      · have hScoe : S ω = ((S ω).toReal : EReal) :=
          (EReal.coe_toReal hne_top (hS_ne_bot ω)).symm
        have hiff :
            ((S ω).toReal : EReal) + (wLast : EReal) * stdNormalQuantileEReal (P kLast ω) ≤
              (b : EReal) ↔
            stdNormalQuantileEReal (P kLast ω) ≤ (((b - (S ω).toReal) / wLast : ℝ) : EReal) := by
          rcases eq_or_ne (stdNormalQuantileEReal (P kLast ω)) ⊥ with hqb | hqnb
          · rw [hqb, EReal.coe_mul_bot_of_pos hwpos, EReal.add_bot]; simp
          rcases eq_or_ne (stdNormalQuantileEReal (P kLast ω)) ⊤ with hqt | hqnt
          · rw [hqt, EReal.coe_mul_top_of_pos hwpos, EReal.coe_add_top]; simp
          have hqcoe : stdNormalQuantileEReal (P kLast ω) =
              ((stdNormalQuantileEReal (P kLast ω)).toReal : EReal) :=
            (EReal.coe_toReal hqnt hqnb).symm
          rw [hqcoe]
          simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
          exact ⟨fun h1 ↦ (le_div_iff₀' hwpos).mpr (by linarith),
            fun h1 ↦ by linarith [(le_div_iff₀' hwpos).mp h1]⟩
        rw [hScoe]; dsimp [T, wLast, g]
        rw [hiff, ← le_cdf_gaussianReal_iff_stdNormalQuantileEReal_le]
    rw [hevent]
    calc μ.real {ω | P kLast ω ≤ g (S ω)}
        ≤ ∫ ω, g (S ω) ∂μ :=
          finsetPartition_g_step (hm_le kLast) (hPm kLast) (hcond kLast)
            (hg_meas.comp hSm) (fun _ ↦ hg0 _) (fun _ ↦ hg1 _)
      _ ≤ ∫ z, g (z : EReal) ∂gaussianReal 0 vPrev :=
          integral_antitone_le_integral_gaussianReal hS_aem (ae_of_all _ hS_ne_bot) ih_bound
            hg_anti hg_meas hg0 hg1 rfl
      _ = cdf (gaussianReal 0 (vPrev + Real.toNNReal (wLast ^ 2))) b :=
          gaussianReal_add_const_mul_cdf vPrev hwpos b

/-- **Sequential conditional Stouffer dominance.** Let `P : Fin K → Ω → ℝ` be measurable positive
statistics, `w : Fin K → ℝ` nonnegative weights, and `m : Fin K → MeasurableSpace Ω` sub-σ-algebras
such that each `P j` is `m k`-measurable for `j < k` and `P k` is conditionally super-uniform given
`m k`. Then `∑ k, (w k : EReal) * stdNormalQuantileEReal (P k ω)` is lower-tail dominated by
`cdf (gaussianReal 0 v)` where `(v : ℝ) = ∑ k, w k ^ 2`. -/
theorem measureReal_sum_stdNormalQuantileEReal_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} {P : Fin K → Ω → ℝ}
    (hPm : ∀ k, Measurable (P k)) (hPpos : ∀ k ω, 0 < P k ω)
    {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k)
    {m : Fin K → MeasurableSpace Ω} (hm_le : ∀ k, m k ≤ mΩ)
    (hP_meas_prev : ∀ j k : Fin K, j < k → Measurable[m k] (P j))
    (hcond : ∀ k : Fin K, ∀ α : ℝ, 0 ≤ α →
      μ[(fun ω ↦ if P k ω ≤ α then (1 : ℝ) else 0) | m k] ≤ᵐ[μ] fun _ ↦ α)
    {v : ℝ≥0} (hv : (v : ℝ) = ∑ k : Fin K, w k ^ 2) (b : ℝ) :
    μ.real {ω | ∑ k : Fin K, (w k : EReal) * stdNormalQuantileEReal (P k ω) ≤ (b : EReal)} ≤
      cdf (gaussianReal 0 v) b := by
  have hv_eq : v = ∑ k : Fin K, Real.toNNReal (w k ^ 2) :=
    NNReal.coe_injective (by simp [hv, sq_nonneg])
  rw [hv_eq]
  exact measureReal_sum_stdNormalQuantileEReal_le_aux K hPm hPpos hw hm_le hP_meas_prev hcond b

/-- **Sequential conditional Stouffer p-value super-uniformity.** Under the hypotheses of
`measureReal_sum_stdNormalQuantileEReal_le` with normalized weights (`∑ k, w k ^ 2 = 1`),
`stdNormalCdfEReal (∑ k, (w k : EReal) * stdNormalQuantileEReal (P k ω))` is super-uniform for
every `α ≥ 0`. -/
theorem measureReal_stdNormalCdfEReal_sum_stdNormalQuantileEReal_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : ℕ} {P : Fin K → Ω → ℝ} (hPm : ∀ k, Measurable (P k))
    (hPpos : ∀ k ω, 0 < P k ω) {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hw_norm : ∑ k : Fin K, w k ^ 2 = 1)
    {m : Fin K → MeasurableSpace Ω} (hm_le : ∀ k, m k ≤ mΩ)
    (hP_meas_prev : ∀ j k : Fin K, j < k → Measurable[m k] (P j))
    (hcond : ∀ k : Fin K, ∀ α : ℝ, 0 ≤ α →
      μ[(fun ω ↦ if P k ω ≤ α then (1 : ℝ) else 0) | m k] ≤ᵐ[μ] fun _ ↦ α)
    {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | stdNormalCdfEReal
      (∑ k : Fin K, (w k : EReal) * stdNormalQuantileEReal (P k ω)) ≤ α} ≤ α := by
  rcases le_or_gt 1 α with hα1 | hα1
  · exact measureReal_le_one.trans hα1
  rcases hα.eq_or_lt with rfl | hα0
  · have hS_ne_bot (ω : Ω) :
        ∑ k : Fin K, (w k : EReal) * stdNormalQuantileEReal (P k ω) ≠ ⊥ :=
      sum_ereal_ne_bot Finset.univ fun k _ ↦ by
        rcases (hw k).eq_or_lt with hw0 | hwpos
        · simp [← hw0]
        · exact (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _),
            .inr (stdNormalQuantileEReal_ne_bot_of_pos (hPpos k ω)),
            .inl (EReal.coe_ne_top _), .inl (EReal.coe_pos.mpr hwpos).le⟩
    have hset : {ω | stdNormalCdfEReal
        (∑ k : Fin K, (w k : EReal) * stdNormalQuantileEReal (P k ω)) ≤ 0} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact stdNormalCdfEReal_pos_iff.mpr (bot_lt_iff_ne_bot.mpr (hS_ne_bot ω))
    simp [hset]
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let b : ℝ := (gaussianReal 0 1).quantile α
  have hcdf_b : cdf (gaussianReal 0 1) b = α :=
    Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) hα0 hα1
  have hset : {ω | stdNormalCdfEReal
      (∑ k : Fin K, (w k : EReal) * stdNormalQuantileEReal (P k ω)) ≤ α} =
      {ω | ∑ k : Fin K, (w k : EReal) * stdNormalQuantileEReal (P k ω) ≤ (b : EReal)} := by
    ext ω; simp only [mem_ofPred_eq]
    rw [← hcdf_b, ← stdNormalCdfEReal_coe b, stdNormalCdfEReal_le_stdNormalCdfEReal_iff]
  rw [hset, ← hcdf_b]
  exact measureReal_sum_stdNormalQuantileEReal_le hPm hPpos hw hm_le hP_meas_prev hcond
    (v := 1) (by simpa using hw_norm.symm) b

/-- **Two-variable independent extended-real Gaussian dominance.** If `X, Y : Ω → EReal` are
independent, `AEMeasurable`, almost surely `≠ ⊥`, and lower-tail dominated by
`cdf (gaussianReal 0 v₁)` and `cdf (gaussianReal 0 v₂)` respectively, then `X + Y` is lower-tail
dominated by `cdf (gaussianReal 0 (v₁ + v₂))`. -/
theorem measureReal_add_indep_ereal_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → EReal}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hX_bot : ∀ᵐ ω ∂μ, X ω ≠ ⊥) (hY_bot : ∀ᵐ ω ∂μ, Y ω ≠ ⊥)
    (hindep : IndepFun X Y μ) {v₁ v₂ : ℝ≥0}
    (hX_dom : ∀ r : ℝ, μ.real {ω | X ω ≤ (r : EReal)} ≤ cdf (gaussianReal 0 v₁) r)
    (hY_dom : ∀ r : ℝ, μ.real {ω | Y ω ≤ (r : EReal)} ≤ cdf (gaussianReal 0 v₂) r)
    (b : ℝ) :
    μ.real {ω | X ω + Y ω ≤ (b : EReal)} ≤ cdf (gaussianReal 0 (v₁ + v₂)) b := by
  let φ : EReal × EReal → ℝ := fun p ↦ if p.1 + p.2 ≤ (b : EReal) then 1 else 0
  have hm_φ : Measurable φ :=
    Measurable.ite (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
      measurable_const measurable_const
  have hm_prod : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod (μ.map Y) :=
    hindep.map_prod_eq_prod_map_map hX hY
  have : IsProbabilityMeasure (μ.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have : IsProbabilityMeasure (μ.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  have hint_φ : Integrable φ ((μ.map X).prod (μ.map Y)) :=
    (integrable_const (1 : ℝ)).mono' hm_φ.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by dsimp [φ]; split_ifs <;> norm_num)
  have hLHS : μ.real {ω | X ω + Y ω ≤ (b : EReal)} =
      ∫ x : EReal, (∫ y : EReal, φ (x, y) ∂(μ.map Y)) ∂(μ.map X) := by
    have hmp : MeasurableSet {p : EReal × EReal | p.1 + p.2 ≤ (b : EReal)} :=
      measurableSet_le (measurable_fst.add measurable_snd) measurable_const
    have hind : φ =
        {p : EReal × EReal | p.1 + p.2 ≤ (b : EReal)}.indicator (1 : EReal × EReal → ℝ) := by
      ext p; simp [φ, Set.indicator]
    rw [show {ω | X ω + Y ω ≤ (b : EReal)} =
        (fun ω ↦ (X ω, Y ω)) ⁻¹' {p : EReal × EReal | p.1 + p.2 ≤ (b : EReal)} from rfl,
      ← map_measureReal_apply_of_aemeasurable (hX.prodMk hY) hmp, hm_prod,
      ← integral_indicator_one hmp, ← hind, integral_prod φ hint_φ]
  let g : EReal → ℝ := fun x ↦ if x = ⊤ then 0 else μ.real {ω | x + Y ω ≤ (b : EReal)}
  have hg_top : g ⊤ = 0 := ite_eq_left rfl
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp [g]; split_ifs <;> [exact le_rfl; exact measureReal_nonneg]
  have hg1 : ∀ x, g x ≤ 1 := fun x ↦ by
    dsimp [g]; split_ifs <;> [exact zero_le_one; exact measureReal_le_one]
  have hg_anti : Antitone g := fun x₁ x₂ hx ↦ by
    by_cases h2 : x₂ = ⊤; · simp [g, h2, hg0]
    by_cases h1 : x₁ = ⊤; · exact absurd (top_le_iff.mp (h1 ▸ hx)) h2
    simp only [g, ite_eq_right h1, ite_eq_right h2]
    exact measureReal_mono fun ω hω ↦ (by gcongr : x₁ + Y ω ≤ x₂ + Y ω).trans hω
  have hg_meas : Measurable g := hg_anti.measurable
  have hg_eq_inner : (fun x : EReal ↦ ∫ y : EReal, φ (x, y) ∂(μ.map Y)) =ᵐ[μ.map X] g :=
    ae_of_all _ fun x ↦ by
      have hm_y : Measurable fun y : EReal ↦ φ (x, y) :=
        hm_φ.comp (measurable_const.prodMk measurable_id)
      dsimp only; rw [integral_map hY hm_y.aestronglyMeasurable]
      by_cases hx : x = ⊤
      · subst hx; rw [hg_top]
        exact integral_eq_zero_of_ae
          (hY_bot.mono fun ω hω ↦ by simp [φ, EReal.top_add_of_ne_bot hω])
      · simp only [g, ite_eq_right hx]
        exact integral_ite_le_real_of_ae (fun ω ↦ x + Y ω) (fun ω ↦ x + hY.mk Y ω)
          (measurable_const.add hY.measurable_mk) (hY.ae_eq_mk.mono fun ω h ↦ by simp [h])
          (b : EReal) measurableSet_Iic
  have hstep1 : μ.real {ω | X ω + Y ω ≤ (b : EReal)} ≤
      ∫ z₁ : ℝ, g (z₁ : EReal) ∂gaussianReal 0 v₁ := calc
    μ.real {ω | X ω + Y ω ≤ (b : EReal)} = ∫ x : EReal, g x ∂(μ.map X) := by
      rw [hLHS]; exact integral_congr_ae hg_eq_inner
    _ = ∫ ω, g (X ω) ∂μ := integral_map hX hg_meas.aestronglyMeasurable
    _ ≤ ∫ z₁ : ℝ, g (z₁ : EReal) ∂gaussianReal 0 v₁ :=
      integral_antitone_le_integral_gaussianReal hX hX_bot hX_dom hg_anti hg_meas hg0 hg1 hg_top
  have hstep2 (z₁ : ℝ) : g (z₁ : EReal) ≤
      ∫ z₂ : ℝ, φ ((z₁ : EReal), (z₂ : EReal)) ∂gaussianReal 0 v₂ := by
    simp only [g, ite_eq_right (EReal.coe_ne_top z₁)]
    let g₂ : EReal → ℝ := fun y ↦ φ ((z₁ : EReal), y)
    have hg₂_anti : Antitone g₂ := fun y₁ y₂ hy ↦ by
      dsimp [g₂, φ]; split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd ((by gcongr : (z₁ : EReal) + y₁ ≤ (z₁ : EReal) + y₂).trans h1) h2
      · exact zero_le_one
      · exact le_rfl
    calc μ.real {ω | (z₁ : EReal) + Y ω ≤ (b : EReal)}
        = ∫ ω, g₂ (Y ω) ∂μ := (integral_ite_le_real_of_ae (fun ω ↦ (z₁ : EReal) + Y ω)
            (fun ω ↦ (z₁ : EReal) + hY.mk Y ω) (measurable_const.add hY.measurable_mk)
            (hY.ae_eq_mk.mono fun ω h ↦ by simp [h]) (b : EReal) measurableSet_Iic).symm
      _ ≤ ∫ z₂ : ℝ, g₂ (z₂ : EReal) ∂gaussianReal 0 v₂ :=
          integral_antitone_le_integral_gaussianReal hY hY_bot hY_dom hg₂_anti hg₂_anti.measurable
            (fun y ↦ by dsimp [g₂, φ]; split_ifs <;> norm_num)
            (fun y ↦ by dsimp [g₂, φ]; split_ifs <;> norm_num) (by simp [g₂, φ])
  let φR : ℝ × ℝ → ℝ := fun p ↦ φ ((p.1 : EReal), (p.2 : EReal))
  have hint_φR : Integrable φR ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) :=
    (integrable_const (1 : ℝ)).mono'
      (hm_φ.comp (measurable_coe_real_ereal.prodMap measurable_coe_real_ereal)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by dsimp [φR, φ]; split_ifs <;> norm_num)
  have hint_outer1 : Integrable (fun z₁ : ℝ ↦ g (z₁ : EReal)) (gaussianReal 0 v₁) :=
    (integrable_const (1 : ℝ)).mono' (hg_meas.comp measurable_coe_real_ereal).aestronglyMeasurable
      (ae_of_all _ fun z₁ ↦ by rw [Real.norm_of_nonneg (hg0 _)]; exact hg1 _)
  have hRHS : ∫ z₁ : ℝ, (∫ z₂ : ℝ, φ ((z₁ : EReal), (z₂ : EReal)) ∂gaussianReal 0 v₂)
      ∂gaussianReal 0 v₁ = cdf (gaussianReal 0 (v₁ + v₂)) b := by
    rw [← integral_prod φR hint_φR]
    have hmap_conv :
        ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
        gaussianReal 0 (v₁ + v₂) := by
      change (gaussianReal 0 v₁) ∗ (gaussianReal 0 v₂) = _
      rw [gaussianReal_conv_gaussianReal, zero_add]
    have hind : φR =
        ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Iic b).indicator (1 : ℝ × ℝ → ℝ) := by
      ext p; simp [φR, φ, Set.indicator, ← EReal.coe_add]
    rw [cdf_eq_real, ← hmap_conv, map_measureReal_apply measurable_add measurableSet_Iic, hind,
      integral_indicator_one (measurable_add measurableSet_Iic)]
  exact hstep1.trans ((integral_mono hint_outer1 hint_φR.integral_prod_left hstep2).trans_eq hRHS)

/-- Finite-subset form of independent block Stouffer dominance for extended-real random
variables. -/
theorem measureReal_finset_sum_indep_ereal_le {Ω J : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : J → Ω → EReal}
    (hTm : ∀ j, AEMeasurable (T j) μ) (hT_indep : iIndepFun T μ)
    (hT_bot : ∀ j ω, T j ω ≠ ⊥) {v : J → ℝ≥0}
    (hT_dom : ∀ j (r : ℝ), μ.real {ω | T j ω ≤ (r : EReal)} ≤ cdf (gaussianReal 0 (v j)) r)
    (s : Finset J) (b : ℝ) :
    μ.real {ω | ∑ j ∈ s, T j ω ≤ (b : EReal)} ≤ cdf (gaussianReal 0 (∑ j ∈ s, v j)) b := by
  classical
  induction s using Finset.induction generalizing b with
  | empty =>
    simp only [Finset.sum_empty]
    rw [TauCeti.Probability.cdf_gaussianReal_zero]
    by_cases hb : 0 ≤ b
    · simp only [hb, ↓reduceIte]; exact measureReal_le_one
    · have hset : {ω : Ω | (0 : EReal) ≤ (b : EReal)} = ∅ := by ext ω; simp [not_le.mp hb]
      simp [hb]
  | insert a s ha ih =>
    have hsum_eq (ω : Ω) : ∑ j ∈ insert a s, T j ω = (∑ j ∈ s, T j ω) + T a ω := by
      rw [Finset.sum_insert ha, add_comm]
    have hv_eq : ∑ j ∈ insert a s, v j = (∑ j ∈ s, v j) + v a := by
      rw [Finset.sum_insert ha, add_comm]
    have hind : IndepFun (fun ω ↦ ∑ j ∈ s, T j ω) (T a) μ := by
      convert hT_indep.indepFun_finsetSum_of_notMem₀ hTm ha using 1
      ext ω; simp
    have hSaem : AEMeasurable (fun ω ↦ ∑ j ∈ s, T j ω) μ :=
      Finset.aemeasurable_fun_sum s fun j _ ↦ hTm j
    have hSbot : ∀ᵐ ω ∂μ, ∑ j ∈ s, T j ω ≠ ⊥ :=
      ae_of_all _ fun ω ↦ sum_ereal_ne_bot s fun j _ ↦ hT_bot j ω
    simp_rw [hsum_eq, hv_eq]
    exact measureReal_add_indep_ereal_le hSaem (hTm a) hSbot (ae_of_all _ (hT_bot a)) hind ih
      (hT_dom a) b

/-- **Independent block Stouffer dominance.** For a finite family of mutually independent
extended-real random variables `T : J → Ω → EReal` with `T j ω ≠ ⊥` everywhere, if each `T j` is
lower-tail dominated by `cdf (gaussianReal 0 (v j))`, then `∑ j, T j` is lower-tail dominated by
`cdf (gaussianReal 0 (∑ j, v j))`. -/
theorem measureReal_sum_indep_ereal_le {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : J → Ω → EReal}
    (hTm : ∀ j, AEMeasurable (T j) μ) (hT_indep : iIndepFun T μ)
    (hT_bot : ∀ j ω, T j ω ≠ ⊥) {v : J → ℝ≥0}
    (hT_dom : ∀ j (r : ℝ), μ.real {ω | T j ω ≤ (r : EReal)} ≤ cdf (gaussianReal 0 (v j)) r)
    (b : ℝ) :
    μ.real {ω | ∑ j : J, T j ω ≤ (b : EReal)} ≤ cdf (gaussianReal 0 (∑ j : J, v j)) b :=
  measureReal_finset_sum_indep_ereal_le hTm hT_indep hT_bot hT_dom Finset.univ b

end AntitoneComparisonAndStouffer

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma pi_two_gaussianReal_linear_comb (b : ℝ) :
    (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).real
      {ω : Fin 2 → ℝ | (3 / 5 : ℝ) * ω 0 + (4 / 5 : ℝ) * ω 1 ≤ b} =
      cdf (gaussianReal 0 1) b := by
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hind : IndepFun (fun ω : Fin 2 → ℝ ↦ ω 0) (fun ω : Fin 2 → ℝ ↦ ω 1) μ :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).indepFun (by decide : (0 : Fin 2) ≠ 1)
  have hmap_eval (k : Fin 2) (c : ℝ) :
      μ.map (fun ω : Fin 2 → ℝ ↦ c * ω k) = gaussianReal 0 (Real.toNNReal (c ^ 2)) := by
    have hc : (fun ω : Fin 2 → ℝ ↦ c * ω k) =
        (fun x : ℝ ↦ c * x) ∘ (fun ω : Fin 2 → ℝ ↦ ω k) := rfl
    rw [hc, ← Measure.map_map (measurable_const_mul c) (measurable_pi_apply k),
      (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) k).map_eq,
      gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]; congr 1; apply NNReal.coe_injective; simp [sq_nonneg]
  have hmap_sum : μ.map (fun ω : Fin 2 → ℝ ↦ (3 / 5 : ℝ) * ω 0 + (4 / 5 : ℝ) * ω 1) =
      gaussianReal 0 1 := by
    have hind2 : IndepFun (fun ω : Fin 2 → ℝ ↦ (3 / 5 : ℝ) * ω 0)
        (fun ω : Fin 2 → ℝ ↦ (4 / 5 : ℝ) * ω 1) μ :=
      hind.comp (measurable_const_mul _) (measurable_const_mul _)
    have hadd := hind2.map_add_eq_map_conv_map (measurable_const.mul (measurable_pi_apply 0))
      (measurable_const.mul (measurable_pi_apply 1))
    change μ.map (fun ω : Fin 2 → ℝ ↦ (3 / 5 : ℝ) * ω 0 + (4 / 5 : ℝ) * ω 1) =
      μ.map (fun ω : Fin 2 → ℝ ↦ (3 / 5 : ℝ) * ω 0) ∗
        μ.map (fun ω : Fin 2 → ℝ ↦ (4 / 5 : ℝ) * ω 1) at hadd
    rw [hadd, hmap_eval 0 (3 / 5), hmap_eval 1 (4 / 5), gaussianReal_conv_gaussianReal, zero_add]
    congr 1; apply NNReal.coe_injective
    rw [NNReal.coe_add, Real.coe_toNNReal _ (by norm_num), Real.coe_toNNReal _ (by norm_num)]
    norm_num
  have hm : Measurable (fun ω : Fin 2 → ℝ ↦ (3 / 5 : ℝ) * ω 0 + (4 / 5 : ℝ) * ω 1) :=
    (measurable_const.mul (measurable_pi_apply 0)).add
      (measurable_const.mul (measurable_pi_apply 1))
  rw [cdf_eq_real]
  exact (map_measureReal_apply hm measurableSet_Iic).symm.trans (by rw [hmap_sum])

/-- Concrete sharpness witness for `measureReal_sum_stdNormalQuantileEReal_le`: on the product of
two standard Gaussian laws with Pythagorean weights `(3 / 5, 4 / 5)` and
`P k ω = cdf (gaussianReal 0 1) (ω k)`, the weighted quantile sum attains exact equality with
`cdf (gaussianReal 0 1) b` for every `b : ℝ`. -/
theorem measureReal_sum_stdNormalQuantileEReal_pi_gaussianReal_eq (b : ℝ) :
    let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let P : Fin 2 → (Fin 2 → ℝ) → ℝ := fun k ω ↦ cdf (gaussianReal 0 1) (ω k)
    let w : Fin 2 → ℝ := fun k ↦ if k = 0 then 3 / 5 else 4 / 5
    μ.real {ω | ∑ k : Fin 2, (w k : EReal) * stdNormalQuantileEReal (P k ω) ≤ (b : EReal)} =
      cdf (gaussianReal 0 1) b := by
  intro μ P w
  have hset : {ω : Fin 2 → ℝ |
      ∑ k : Fin 2, (w k : EReal) * stdNormalQuantileEReal (P k ω) ≤ (b : EReal)} =
      {ω : Fin 2 → ℝ | (3 / 5 : ℝ) * ω 0 + (4 / 5 : ℝ) * ω 1 ≤ b} := by
    ext ω
    simp only [mem_ofPred_eq, Fin.sum_univ_two, P, w, ↓reduceIte, Fin.isValue,
      one_ne_zero, ← stdNormalCdfEReal_coe, stdNormalQuantileEReal_stdNormalCdfEReal,
      ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [hset]; exact pi_two_gaussianReal_linear_comb b

/-- Non-vacuity and sharpness witness for `measureReal_sum_stdNormalQuantileEReal_le`: there exist
a probability space, measurable positive statistics `P : Fin 2 → Ω → ℝ`, nonnegative weights
`w : Fin 2 → ℝ` with `∑ k, w k ^ 2 = 1`, and sub-σ-algebras satisfying every hypothesis of
`measureReal_sum_stdNormalQuantileEReal_le` while attaining exact equality for all `b : ℝ`. -/
theorem exists_sequential_stouffer_witness_eq :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (P : Fin 2 → Ω → ℝ) (w : Fin 2 → ℝ) (m : Fin 2 → MeasurableSpace Ω),
      (∀ k, Measurable (P k)) ∧ (∀ k ω, 0 < P k ω) ∧ (∀ k, 0 ≤ w k) ∧
      (∑ k, w k ^ 2 = 1) ∧ (∀ k, m k ≤ mΩ) ∧
      (∀ j k : Fin 2, j < k → Measurable[m k] (P j)) ∧
      (∀ k : Fin 2, ∀ α : ℝ, 0 ≤ α →
        μ[(fun ω ↦ if P k ω ≤ α then (1 : ℝ) else 0) | m k] ≤ᵐ[μ] fun _ ↦ α) ∧
      ∀ b : ℝ,
        μ.real {ω | ∑ k : Fin 2, (w k : EReal) * stdNormalQuantileEReal (P k ω) ≤ (b : EReal)} =
          cdf (gaussianReal 0 1) b := by
  let Ω := Fin 2 → ℝ
  let mΩ : MeasurableSpace Ω := inferInstance
  let μ : Measure Ω := Measure.pi fun _ ↦ gaussianReal 0 1
  let P : Fin 2 → Ω → ℝ := fun k ω ↦ cdf (gaussianReal 0 1) (ω k)
  let w : Fin 2 → ℝ := fun k ↦ if k = 0 then 3 / 5 else 4 / 5
  let m : Fin 2 → MeasurableSpace Ω := fun k ↦
    if k = 0 then ⊥ else MeasurableSpace.comap (fun ω : Ω ↦ ω 0) inferInstance
  refine ⟨Ω, mΩ, μ, inferInstance, P, w, m,
    fun k ↦ (monotone_cdf _).measurable.comp (measurable_pi_apply k),
    fun k ω ↦ TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (ω k),
    fun k ↦ by fin_cases k <;> norm_num [w],
    by simp [Fin.sum_univ_two, w]; norm_num,
    fun k ↦ by dsimp [m]; split_ifs <;> [exact bot_le; exact (measurable_pi_apply 0).comap_le],
    fun j k hjk ↦ ?_, fun k α hα ↦ ?_, measureReal_sum_stdNormalQuantileEReal_pi_gaussianReal_eq⟩
  · have hj : j = 0 := by omega
    have hk : k = 1 := by omega
    subst hj; subst hk
    exact (monotone_cdf _).measurable.comp (comap_measurable (fun ω : Ω ↦ ω 0))
  · let f : Ω → ℝ := fun ω ↦ if P k ω ≤ α then 1 else 0
    have hPm (i : Fin 2) : Measurable (P i) :=
      (monotone_cdf _).measurable.comp (measurable_pi_apply i)
    have hmeas_cdf_le : MeasurableSet {t : ℝ | cdf (gaussianReal 0 1) t ≤ α} :=
      (monotone_cdf _).measurable measurableSet_Iic
    have hP_int (i : Fin 2) : μ.real {ω | P i ω ≤ α} ≤ α := by
      have hcomp : {ω : Ω | P i ω ≤ α} =
          (fun ω : Ω ↦ ω i) ⁻¹' {t : ℝ | cdf (gaussianReal 0 1) t ≤ α} := rfl
      rw [hcomp, ← map_measureReal_apply (measurable_pi_apply i) hmeas_cdf_le,
        (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i).map_eq]
      exact Measure.measureReal_cdf_le_le (gaussianReal 0 1) hα
    have hf_int : Integrable f μ := integrable_ite_le_one (hPm k).aemeasurable α measurableSet_Iic
    have hf_integral : ∫ ω, f ω ∂μ = μ.real {ω | P k ω ≤ α} :=
      integral_ite_le_real (hPm k).aemeasurable α measurableSet_Iic
    fin_cases k
    · change μ[f | ⊥] ≤ᵐ[μ] fun _ ↦ α
      rw [condExp_bot, hf_integral]
      exact ae_of_all _ fun _ ↦ hP_int 0
    · change μ[f | MeasurableSpace.comap (fun ω : Ω ↦ ω 0) inferInstance] ≤ᵐ[μ] fun _ ↦ α
      have hm1 : MeasurableSpace.comap (fun ω : Ω ↦ ω 0) inferInstance ≤ mΩ :=
        (measurable_pi_apply 0).comap_le
      have hindep : IndepFun (fun ω : Ω ↦ ω 0) (fun ω : Ω ↦ ω 1) μ :=
        (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).indepFun (by decide : (0 : Fin 2) ≠ 1)
      have hcond_eq : μ[f | MeasurableSpace.comap (fun ω : Ω ↦ ω 0) inferInstance] =ᵐ[μ]
          fun _ ↦ ∫ ω, f ω ∂μ := by
        refine (ae_eq_condExp_of_forall_setIntegral_eq hm1 hf_int
          (fun _ _ _ ↦ integrableOn_const) (fun A hA _ ↦ ?_)
          stronglyMeasurable_const.aestronglyMeasurable).symm
        obtain ⟨S, hS, rfl⟩ := hA
        let A₀ := (fun ω : Ω ↦ ω 0) ⁻¹' S
        let A₁ := (fun ω : Ω ↦ ω 1) ⁻¹' {t | cdf (gaussianReal 0 1) t ≤ α}
        have hA₀ : MeasurableSet A₀ := measurable_pi_apply 0 hS
        have hA₁ : MeasurableSet A₁ := measurable_pi_apply 1 hmeas_cdf_le
        have hind_f : f = A₁.indicator (1 : Ω → ℝ) := by ext ω; simp [f, P, A₁, Set.indicator]
        have hinter : μ (A₀ ∩ A₁) = μ A₀ * μ A₁ :=
          hindep.measure_inter_preimage_eq_mul S _ hS hmeas_cdf_le
        calc ∫ x in A₀, (∫ ω, f ω ∂μ) ∂μ
            = μ.real A₀ * ∫ ω, f ω ∂μ := by rw [setIntegral_const, smul_eq_mul]
          _ = μ.real A₀ * μ.real A₁ := by rw [hind_f, integral_indicator_one hA₁]
          _ = μ.real (A₀ ∩ A₁) := by
              rw [measureReal_def, measureReal_def, measureReal_def, hinter, ENNReal.toReal_mul]
          _ = ∫ x in A₀, f x ∂μ := by
              rw [hind_f, ← integral_indicator hA₀, Set.indicator_indicator,
                Set.inter_comm, integral_indicator_one (hA₁.inter hA₀), Set.inter_comm]
      filter_upwards [hcond_eq] with ω hω
      rw [hω, hf_integral]
      exact hP_int 1

/-- Non-vacuity witness for `measureReal_sum_indep_ereal_le` with genuinely infinite (`⊤`)
outcomes: two independent `EReal`-valued variables on `(Fin 2 → ℝ, Measure.pi fun _ ↦ N(0, 1))`
taking values `0` and `⊤` with probability `1 / 2` each satisfy the Gaussian tail dominance
hypothesis with variances `v = 1` and yield the combined bound `cdf (gaussianReal 0 2) b`. -/
theorem exists_indep_ereal_top_stouffer_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (T : Fin 2 → Ω → EReal) (v : Fin 2 → ℝ≥0),
      (∀ j, Measurable (T j)) ∧ iIndepFun T μ ∧ (∀ j ω, T j ω ≠ ⊥) ∧
      (∀ j, ∃ ω, T j ω = ⊤) ∧
      (∀ j (r : ℝ), μ.real {ω | T j ω ≤ (r : EReal)} ≤ cdf (gaussianReal 0 (v j)) r) ∧
      ∀ b : ℝ, μ.real {ω | ∑ j : Fin 2, T j ω ≤ (b : EReal)} ≤
        cdf (gaussianReal 0 (∑ j : Fin 2, v j)) b := by
  let Ω := Fin 2 → ℝ
  let μ : Measure Ω := Measure.pi fun _ ↦ gaussianReal 0 1
  let T : Fin 2 → Ω → EReal := fun j ω ↦ if ω j ≤ 0 then (0 : EReal) else ⊤
  let v : Fin 2 → ℝ≥0 := fun _ ↦ 1
  have hTm : ∀ j, Measurable (T j) := fun j ↦
    Measurable.ite (measurable_pi_apply j measurableSet_Iic) measurable_const measurable_const
  have hind : iIndepFun T μ :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
      (fun _ x ↦ if x ≤ 0 then (0 : EReal) else ⊤)
      fun _ ↦ Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hbot : ∀ j ω, T j ω ≠ ⊥ := fun j ω ↦ by dsimp [T]; split_ifs <;> simp
  have hdom : ∀ j (r : ℝ), μ.real {ω | T j ω ≤ (r : EReal)} ≤ cdf (gaussianReal 0 (v j)) r := by
    intro j r
    by_cases hr : 0 ≤ r
    · have hsub : {ω : Ω | T j ω ≤ (r : EReal)} = {ω : Ω | ω j ≤ 0} := by
        ext ω; dsimp [T]; split_ifs with h <;> simp [h, hr]
      have hpre : {ω : Ω | ω j ≤ 0} = (fun ω : Ω ↦ ω j) ⁻¹' Set.Iic 0 := rfl
      rw [hsub, hpre, ← map_measureReal_apply (measurable_pi_apply j) measurableSet_Iic,
        (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) j).map_eq, ← cdf_eq_real]
      exact monotone_cdf (gaussianReal 0 1) hr
    · have hset : {ω : Ω | T j ω ≤ (r : EReal)} = ∅ := by
        ext ω; dsimp [T]; split_ifs with h <;> simp [hr]
      rw [hset, measureReal_empty]
      exact cdf_nonneg _ r
  refine ⟨Ω, inferInstance, μ, inferInstance, T, v, hTm, hind, hbot,
    fun j ↦ ⟨fun _ ↦ 1, by simp [T]⟩, hdom,
    measureReal_sum_indep_ereal_le (fun j ↦ (hTm j).aemeasurable) hind hbot hdom⟩

end Witnesses

end ProbabilityTheory
