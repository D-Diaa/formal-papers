/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.ChoquetRepresentation

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Positive Choquet–Deny Representation Theorem

Formalization (under standard Lean axioms) of the Positive Choquet–Deny Representation Theorem for
nonnegative
`μ`-harmonic functions on arbitrary countable discrete abelian groups `G`, together with
integrability/measurability APIs and concrete positive and hypothesis-sharpness witnesses on `ℤ`:

1. **Nonnegative harmonic functions and exponential additive characters**:
   the predicate `MeasureTheory.IsGroupNonnegHarmonic` and the character locus
   `MeasureTheory.addHomHarmonicSet`, with Lebesgue-integral characterizations, cone closure
   (`const_mul`, `add`, `isGroupNonnegHarmonic_const`), Borel measurability on countable discrete
   groups (`measurableSet_isGroupNonnegHarmonic`, `measurableSet_addHomHarmonicSet`), additive
   homomorphism exponential criteria (`isGroupNonnegHarmonic_exp_iff`,
   `isGroupNonnegHarmonic_exp_addMonoidHom_iff`), and the integral-representation converse
   `isGroupNonnegHarmonic_of_integral_addHomHarmonicSet`.
2. **Positive Choquet–Deny representation theorem**
   (`MeasureTheory.exists_measure_addHomHarmonicSet_eq_integral`,
   `MeasureTheory.isGroupNonnegHarmonic_iff_exists_measure_addHomHarmonicSet`):
   if `G` is a countable discrete abelian group and `μ` is a probability measure whose support
   generates `G` (`AddSubgroup.closure {x : G | μ {x} ≠ 0} = ⊤`), then every nonnegative
   `μ`-harmonic function `f : G → ℝ` is represented as `f x = ∫ L, Real.exp (L x) ∂ν` for a
   finite Borel measure `ν` on `G → ℝ` concentrated on `addHomHarmonicSet μ`. The proof combines
   a positive normalizing weight, a Tychonoff-compact convex cap `K_w ⊆ (G → ℝ)`, Choquet's
   integral representation theorem (`Convex.exists_measure_extremePoints_barycenter`), Tonelli
   interchange on countable `G`, extremality splitting along support points, and tilting/pushforward
   along `g ↦ fun x ↦ Real.log (g x / g 0)`.
3. **Concrete witnesses on `ℤ`**:
   an asymmetric biased nearest-neighbor walk `(1 / 3) • δ_{-1} + (2 / 3) • δ_1` admitting the
   non-constant nonnegative harmonic function `x ↦ 1 + exp (x * log (1 / 2))`
   (`MeasureTheory.positiveChoquetDeny_int_witness`), and a symmetric two-step walk
   `(1 / 2) • δ_{-2} + (1 / 2) • δ_2` demonstrating sharpness of the support-generation hypothesis
   via the parity-alternating function `x ↦ if Even x then 1 else 2`
   (`MeasureTheory.positiveChoquetDeny_sharpness_evenSupport_int`).

## Main declarations

* `MeasureTheory.IsGroupNonnegHarmonic`, `MeasureTheory.isGroupNonnegHarmonic_def`,
  `MeasureTheory.isGroupNonnegHarmonic_iff_lintegral`,
  `MeasureTheory.IsGroupNonnegHarmonic.const_mul`, `MeasureTheory.IsGroupNonnegHarmonic.add`,
  `MeasureTheory.isGroupNonnegHarmonic_zero`, `MeasureTheory.isGroupNonnegHarmonic_const`,
  `MeasureTheory.measurableSet_isGroupNonnegHarmonic`.
* `MeasureTheory.addHomHarmonicSet`, `MeasureTheory.addHomHarmonicSet_def`,
  `MeasureTheory.mem_addHomHarmonicSet_iff`, `MeasureTheory.mem_addHomHarmonicSet_iff_lintegral`,
  `MeasureTheory.zero_mem_addHomHarmonicSet`, `MeasureTheory.isGroupNonnegHarmonic_exp_iff`,
  `MeasureTheory.isGroupNonnegHarmonic_exp_addMonoidHom_iff`,
  `MeasureTheory.measurableSet_addHomHarmonicSet`,
  `MeasureTheory.isGroupNonnegHarmonic_of_integral_addHomHarmonicSet`.
* `MeasureTheory.exists_measure_addHomHarmonicSet_eq_integral`,
  `MeasureTheory.isGroupNonnegHarmonic_iff_exists_measure_addHomHarmonicSet`.
* `MeasureTheory.positiveChoquetDeny_int_witness`,
  `MeasureTheory.positiveChoquetDeny_sharpness_evenSupport_int`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### Section 1: Nonnegative Harmonic Functions and Exponential Characters -/

section DefinitionsAndAPI

/-- A real-valued function `f : G → ℝ` on an additive measurable space `(G, μ)` is nonnegative
`μ`-harmonic if `0 ≤ f x` for all `x` and for every `x₀ : G`, the translate `x ↦ f (x₀ + x)` is
`μ`-integrable with `f x₀ = ∫ x, f (x₀ + x) ∂μ`. -/
def IsGroupNonnegHarmonic {G : Type*} [Add G] [MeasurableSpace G]
    (μ : Measure G) (f : G → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∀ x₀, Integrable (fun x ↦ f (x₀ + x)) μ ∧ f x₀ = ∫ x, f (x₀ + x) ∂μ

/-- Definitional characterization of `MeasureTheory.IsGroupNonnegHarmonic`. -/
theorem isGroupNonnegHarmonic_def {G : Type*} [Add G] [MeasurableSpace G]
    (μ : Measure G) (f : G → ℝ) :
    IsGroupNonnegHarmonic μ f ↔
      (∀ x, 0 ≤ f x) ∧ ∀ x₀, Integrable (fun x ↦ f (x₀ + x)) μ ∧ f x₀ = ∫ x, f (x₀ + x) ∂μ :=
  Iff.rfl

private lemma integrable_and_eq_integral_of_lintegral_ofReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} {c : ℝ} (hc : 0 ≤ c) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_meas : AEStronglyMeasurable g μ)
    (hlint : ∫⁻ x, ENNReal.ofReal (g x) ∂μ = ENNReal.ofReal c) :
    Integrable g μ ∧ c = ∫ x, g x ∂μ := by
  have hfin : HasFiniteIntegral g μ := by
    rw [hasFiniteIntegral_iff_eNorm]
    have hfun : (fun x ↦ ‖g x‖ₑ) = fun x ↦ ENNReal.ofReal (g x) :=
      funext fun x ↦ Real.eNorm_eq_ofReal_abs (g x) ▸ by rw [abs_of_nonneg (hg_nonneg x)]
    rw [hfun, hlint]
    exact ENNReal.ofReal_lt_top
  have hg_int : Integrable g μ := ⟨hg_meas, hfin⟩
  have heq : ENNReal.ofReal (∫ x, g x ∂μ) = ENNReal.ofReal c := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nonneg), hlint]
  have hint_nonneg : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg_nonneg
  exact ⟨hg_int, ((ENNReal.ofReal_eq_ofReal_iff hint_nonneg hc).mp heq).symm⟩

/-- Lebesgue-integral characterization of `MeasureTheory.IsGroupNonnegHarmonic` when all
translates `x ↦ f (x₀ + x)` are `μ`-a.e. strongly measurable. -/
theorem isGroupNonnegHarmonic_iff_lintegral {G : Type*} [Add G] [MeasurableSpace G]
    (μ : Measure G) {f : G → ℝ} (hmeas : ∀ x₀, AEStronglyMeasurable (fun x ↦ f (x₀ + x)) μ) :
    IsGroupNonnegHarmonic μ f ↔
      (∀ x, 0 ≤ f x) ∧ ∀ x₀, ∫⁻ x, ENNReal.ofReal (f (x₀ + x)) ∂μ = ENNReal.ofReal (f x₀) := by
  constructor
  · intro hf
    refine ⟨hf.1, fun x₀ ↦ ?_⟩
    obtain ⟨hint, heq⟩ := hf.2 x₀
    rw [heq, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x ↦ hf.1 _)]
  · rintro ⟨hf_nonneg, hlint⟩
    refine ⟨hf_nonneg, fun x₀ ↦ ?_⟩
    exact integrable_and_eq_integral_of_lintegral_ofReal (hf_nonneg x₀) (fun x ↦ hf_nonneg _)
      (hmeas x₀) (hlint x₀)

/-- Nonnegative scalar multiples preserve `MeasureTheory.IsGroupNonnegHarmonic`. -/
theorem IsGroupNonnegHarmonic.const_mul {G : Type*} [Add G] [MeasurableSpace G]
    {μ : Measure G} {f : G → ℝ} (hf : IsGroupNonnegHarmonic μ f) {c : ℝ} (hc : 0 ≤ c) :
    IsGroupNonnegHarmonic μ (fun x ↦ c * f x) := by
  refine ⟨fun x ↦ mul_nonneg hc (hf.1 x), fun x₀ ↦ ?_⟩
  obtain ⟨hint, heq⟩ := hf.2 x₀
  refine ⟨hint.const_mul c, ?_⟩
  rw [integral_const_mul, ← heq]

/-- Pointwise sums preserve `MeasureTheory.IsGroupNonnegHarmonic`. -/
theorem IsGroupNonnegHarmonic.add {G : Type*} [Add G] [MeasurableSpace G]
    {μ : Measure G} {f g : G → ℝ} (hf : IsGroupNonnegHarmonic μ f)
    (hg : IsGroupNonnegHarmonic μ g) :
    IsGroupNonnegHarmonic μ (fun x ↦ f x + g x) := by
  refine ⟨fun x ↦ add_nonneg (hf.1 x) (hg.1 x), fun x₀ ↦ ?_⟩
  obtain ⟨hf_int, hf_eq⟩ := hf.2 x₀
  obtain ⟨hg_int, hg_eq⟩ := hg.2 x₀
  refine ⟨hf_int.add hg_int, ?_⟩
  rw [integral_add hf_int hg_int, ← hf_eq, ← hg_eq]

/-- The zero function is `μ`-nonnegative harmonic for every measure `μ`. -/
theorem isGroupNonnegHarmonic_zero {G : Type*} [Add G] [MeasurableSpace G] (μ : Measure G) :
    IsGroupNonnegHarmonic μ (fun _ ↦ 0) :=
  ⟨fun _ ↦ le_rfl, fun _ ↦ ⟨integrable_zero _ _ _, by simp⟩⟩

/-- Nonnegative constant functions are `μ`-harmonic for any probability measure `μ`. -/
theorem isGroupNonnegHarmonic_const {G : Type*} [Add G] [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c) :
    IsGroupNonnegHarmonic μ (fun _ ↦ c) :=
  ⟨fun _ ↦ hc, fun _ ↦ ⟨integrable_const c, by simp⟩⟩

/-- On a countable discrete additive space, the set of nonnegative `μ`-harmonic functions is
measurable in `G → ℝ`. -/
theorem measurableSet_isGroupNonnegHarmonic {G : Type*} [Add G] [Countable G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] (μ : Measure G) :
    MeasurableSet {f : G → ℝ | IsGroupNonnegHarmonic μ f} := by
  have hset : {f : G → ℝ | IsGroupNonnegHarmonic μ f} =
      (⋂ x : G, {f : G → ℝ | 0 ≤ f x}) ∩
        ⋂ x₀ : G, {f : G → ℝ |
          ∑' x : G, ENNReal.ofReal (f (x₀ + x)) * μ {x} = ENNReal.ofReal (f x₀)} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [isGroupNonnegHarmonic_iff_lintegral μ fun _ ↦ Measurable.of_discrete.aestronglyMeasurable]
    refine and_congr Iff.rfl (forall_congr' fun x₀ ↦ ?_)
    rw [lintegral_countable']
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun x ↦ ?_
    exact measurableSet_le measurable_const (measurable_pi_apply x)
  · refine MeasurableSet.iInter fun x₀ ↦ ?_
    have hlhs : Measurable (fun f : G → ℝ ↦ ∑' x : G, ENNReal.ofReal (f (x₀ + x)) * μ {x}) :=
      Measurable.tsum fun x ↦
        (ENNReal.measurable_ofReal.comp (measurable_pi_apply (x₀ + x))).mul_const _
    have hrhs : Measurable (fun f : G → ℝ ↦ ENNReal.ofReal (f x₀)) :=
      ENNReal.measurable_ofReal.comp (measurable_pi_apply x₀)
    exact measurableSet_eq_fun hlhs hrhs

/-- Set of additive functions `L : G → ℝ` whose exponential `x ↦ Real.exp (L x)` is
`μ`-integrable with integral `1`. -/
def addHomHarmonicSet {G : Type*} [Add G] [MeasurableSpace G] (μ : Measure G) : Set (G → ℝ) :=
  {L | (∀ x y, L (x + y) = L x + L y) ∧ Integrable (fun x ↦ Real.exp (L x)) μ ∧
    ∫ x, Real.exp (L x) ∂μ = 1}

/-- Definitional characterization of `MeasureTheory.addHomHarmonicSet`. -/
theorem addHomHarmonicSet_def {G : Type*} [Add G] [MeasurableSpace G] (μ : Measure G) :
    addHomHarmonicSet μ = {L | (∀ x y, L (x + y) = L x + L y) ∧
      Integrable (fun x ↦ Real.exp (L x)) μ ∧ ∫ x, Real.exp (L x) ∂μ = 1} :=
  rfl

/-- Membership characterization for `MeasureTheory.addHomHarmonicSet`. -/
@[simp, grind =]
theorem mem_addHomHarmonicSet_iff {G : Type*} [Add G] [MeasurableSpace G]
    (μ : Measure G) (L : G → ℝ) :
    L ∈ addHomHarmonicSet μ ↔
      (∀ x y, L (x + y) = L x + L y) ∧ Integrable (fun x ↦ Real.exp (L x)) μ ∧
        ∫ x, Real.exp (L x) ∂μ = 1 :=
  Iff.rfl

/-- Lebesgue-integral membership characterization for `MeasureTheory.addHomHarmonicSet` when
`x ↦ Real.exp (L x)` is `μ`-a.e. strongly measurable. -/
theorem mem_addHomHarmonicSet_iff_lintegral {G : Type*} [Add G] [MeasurableSpace G]
    (μ : Measure G) {L : G → ℝ} (hmeas : AEStronglyMeasurable (fun x ↦ Real.exp (L x)) μ) :
    L ∈ addHomHarmonicSet μ ↔
      (∀ x y, L (x + y) = L x + L y) ∧ ∫⁻ x, ENNReal.ofReal (Real.exp (L x)) ∂μ = 1 := by
  rw [mem_addHomHarmonicSet_iff]
  constructor
  · rintro ⟨hadd, hint, heq⟩
    refine ⟨hadd, ?_⟩
    have hnn : 0 ≤ᵐ[μ] fun x ↦ Real.exp (L x) := Eventually.of_forall fun x ↦ (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, heq, ENNReal.ofReal_one]
  · rintro ⟨hadd, hlint⟩
    have hres := integrable_and_eq_integral_of_lintegral_ofReal zero_le_one
      (fun x ↦ (Real.exp_pos _).le) hmeas (by simpa using hlint)
    exact ⟨hadd, hres.1, hres.2.symm⟩

/-- The zero homomorphism belongs to `MeasureTheory.addHomHarmonicSet μ` for every probability
measure `μ`. -/
theorem zero_mem_addHomHarmonicSet {G : Type*} [Add G] [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] :
    (0 : G → ℝ) ∈ addHomHarmonicSet μ := by
  rw [mem_addHomHarmonicSet_iff]
  exact ⟨fun _ _ ↦ by simp, by simp, by simp⟩

/-- For an additive function `L : G → ℝ` on a nonempty additive measurable space,
`x ↦ Real.exp (L x)` is nonnegative `μ`-harmonic if and only if `L ∈ addHomHarmonicSet μ`. -/
theorem isGroupNonnegHarmonic_exp_iff {G : Type*} [Add G] [Nonempty G] [MeasurableSpace G]
    (μ : Measure G) {L : G → ℝ} (hL : ∀ x y, L (x + y) = L x + L y) :
    IsGroupNonnegHarmonic μ (fun x ↦ Real.exp (L x)) ↔ L ∈ addHomHarmonicSet μ := by
  rw [isGroupNonnegHarmonic_def, mem_addHomHarmonicSet_iff]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨x₀⟩ := ‹Nonempty G›
    obtain ⟨hint, heq⟩ := h x₀
    have hfun : (fun x ↦ Real.exp (L (x₀ + x))) = fun x ↦ Real.exp (L x₀) * Real.exp (L x) :=
      funext fun x ↦ by rw [hL x₀ x, Real.exp_add]
    rw [hfun] at hint heq
    have hint0 : Integrable (fun x ↦ Real.exp (L x)) μ :=
      (integrable_const_mul_iff (Real.exp_pos (L x₀)).ne'.isUnit _).mp hint
    rw [integral_const_mul] at heq
    have heq1 : ∫ x, Real.exp (L x) ∂μ = 1 :=
      mul_left_cancel₀ (Real.exp_pos (L x₀)).ne' (by simpa using heq.symm)
    exact ⟨hL, hint0, heq1⟩
  · rintro ⟨-, hint, heq⟩
    refine ⟨fun x ↦ (Real.exp_pos _).le, fun x₀ ↦ ?_⟩
    have hfun : (fun x ↦ Real.exp (L (x₀ + x))) = fun x ↦ Real.exp (L x₀) * Real.exp (L x) :=
      funext fun x ↦ by rw [hL x₀ x, Real.exp_add]
    rw [hfun]
    refine ⟨hint.const_mul _, ?_⟩
    rw [integral_const_mul, heq, mul_one]

/-- For an additive monoid homomorphism `L : G →+ ℝ`, `x ↦ Real.exp (L x)` is nonnegative
`μ`-harmonic if and only if `(L : G → ℝ) ∈ addHomHarmonicSet μ`. -/
@[simp]
theorem isGroupNonnegHarmonic_exp_addMonoidHom_iff {G : Type*} [AddZeroClass G]
    [MeasurableSpace G] (μ : Measure G) (L : G →+ ℝ) :
    IsGroupNonnegHarmonic μ (fun x ↦ Real.exp (L x)) ↔ (L : G → ℝ) ∈ addHomHarmonicSet μ :=
  isGroupNonnegHarmonic_exp_iff μ (fun x y ↦ L.map_add x y)

/-- On a countable discrete additive space, `MeasureTheory.addHomHarmonicSet μ` is measurable in
`G → ℝ`. -/
theorem measurableSet_addHomHarmonicSet {G : Type*} [Add G] [Countable G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] (μ : Measure G) :
    MeasurableSet (addHomHarmonicSet μ) := by
  have hset : addHomHarmonicSet μ =
      (⋂ x : G, ⋂ y : G, {L : G → ℝ | L (x + y) = L x + L y}) ∩
        {L : G → ℝ | ∑' x : G, ENNReal.ofReal (Real.exp (L x)) * μ {x} = 1} := by
    ext L
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [mem_addHomHarmonicSet_iff_lintegral μ Measurable.of_discrete.aestronglyMeasurable]
    refine and_congr Iff.rfl ?_
    rw [lintegral_countable']
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun y ↦ ?_
    exact measurableSet_eq_fun (measurable_pi_apply (x + y))
      ((measurable_pi_apply x).add (measurable_pi_apply y))
  · have hlhs : Measurable (fun L : G → ℝ ↦
        ∑' x : G, ENNReal.ofReal (Real.exp (L x)) * μ {x}) :=
      Measurable.tsum fun x ↦
        (ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (measurable_pi_apply x))).mul_const _
    exact measurableSet_eq_fun hlhs measurable_const

/-- Converse of the positive Choquet–Deny representation theorem: any function represented as an
integral of `L ↦ Real.exp (L x)` against a measure `ν` concentrated on
`MeasureTheory.addHomHarmonicSet μ` is nonnegative `μ`-harmonic (without assuming
`IsFiniteMeasure ν` or `IsProbabilityMeasure μ`). -/
theorem isGroupNonnegHarmonic_of_integral_addHomHarmonicSet {G : Type*} [Add G] [Countable G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] {μ : Measure G} {ν : Measure (G → ℝ)}
    (hsupp : ν (addHomHarmonicSet μ)ᶜ = 0) {f : G → ℝ}
    (hf : ∀ x : G, Integrable (fun L : G → ℝ ↦ Real.exp (L x)) ν ∧
      f x = ∫ L : G → ℝ, Real.exp (L x) ∂ν) :
    IsGroupNonnegHarmonic μ f := by
  rw [isGroupNonnegHarmonic_iff_lintegral μ fun _ ↦ Measurable.of_discrete.aestronglyMeasurable]
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ by
    rw [(hf x).2]
    exact integral_nonneg fun L ↦ (Real.exp_pos (L x)).le
  refine ⟨hf_nonneg, fun x₀ ↦ ?_⟩
  have hofReal_f : ∀ y : G,
      ENNReal.ofReal (f y) = ∫⁻ L : G → ℝ, ENNReal.ofReal (Real.exp (L y)) ∂ν := fun y ↦ by
    rw [(hf y).2, ofReal_integral_eq_lintegral_ofReal (hf y).1
      (Eventually.of_forall fun L ↦ (Real.exp_pos _).le)]
  have hmeas_term : ∀ y : G,
      Measurable (fun L : G → ℝ ↦ ENNReal.ofReal (Real.exp (L (x₀ + y))) * μ {y}) := fun y ↦
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_pi_apply (x₀ + y)))).mul_const _
  have hae_hom : ∀ᵐ L ∂ν, L ∈ addHomHarmonicSet μ := ae_iff.mpr hsupp
  have hae_lint : ∀ᵐ L ∂ν,
      (∑' y : G, ENNReal.ofReal (Real.exp (L (x₀ + y))) * μ {y}) =
        ENNReal.ofReal (Real.exp (L x₀)) := by
    filter_upwards [hae_hom] with L hL
    rw [mem_addHomHarmonicSet_iff_lintegral μ Measurable.of_discrete.aestronglyMeasurable] at hL
    have hfun : (fun y : G ↦ ENNReal.ofReal (Real.exp (L (x₀ + y))) * μ {y}) =
        fun y : G ↦ ENNReal.ofReal (Real.exp (L x₀)) *
          (ENNReal.ofReal (Real.exp (L y)) * μ {y}) := funext fun y ↦ by
      rw [hL.1 x₀ y, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    rw [hfun, ENNReal.tsum_mul_left, ← lintegral_countable', hL.2, mul_one]
  calc
    ∫⁻ y : G, ENNReal.ofReal (f (x₀ + y)) ∂μ
        = ∑' y : G, ENNReal.ofReal (f (x₀ + y)) * μ {y} := lintegral_countable' _
    _ = ∑' y : G, (∫⁻ L : G → ℝ, ENNReal.ofReal (Real.exp (L (x₀ + y))) ∂ν) * μ {y} := by
        refine tsum_congr fun y ↦ by rw [hofReal_f (x₀ + y)]
    _ = ∑' y : G, ∫⁻ L : G → ℝ, ENNReal.ofReal (Real.exp (L (x₀ + y))) * μ {y} ∂ν := by
        refine tsum_congr fun y ↦ (lintegral_mul_const _ ?_).symm
        exact ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (measurable_pi_apply (x₀ + y)))
    _ = ∫⁻ L : G → ℝ, ∑' y : G, ENNReal.ofReal (Real.exp (L (x₀ + y))) * μ {y} ∂ν :=
        (lintegral_tsum fun y ↦ (hmeas_term y).aemeasurable).symm
    _ = ∫⁻ L : G → ℝ, ENNReal.ofReal (Real.exp (L x₀)) ∂ν := lintegral_congr_ae hae_lint
    _ = ENNReal.ofReal (f x₀) := (hofReal_f x₀).symm

end DefinitionsAndAPI

/-! ### Section 2: Positive Choquet–Deny Representation Theorem -/

section ChoquetDenyTheorem

private lemma exists_pos_weight_tsum_ofReal_eq_one {G : Type*} [Countable G]
    {f : G → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) (hf_ne : f ≠ 0) :
    ∃ w : G → ℝ, (∀ x, 0 < w x) ∧ ∑' x : G, ENNReal.ofReal (w x * f x) = 1 := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat G
  let u : G → ℝ := fun x ↦ (1 / 2 : ℝ) ^ (e x + 1) / (f x + 1)
  have hu_pos : ∀ x, 0 < u x := fun x ↦ by
    have hden : 0 < f x + 1 := by linarith [hf_nonneg x]
    positivity
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
    have h : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n :=
      funext fun n ↦ by ring
    rw [h]
    exact summable_geometric_two.mul_left (1 / 2 : ℝ)
  have hbound_sum : Summable (fun x : G ↦ (1 / 2 : ℝ) ^ (e x + 1)) :=
    hgeom.comp_injective he
  have huf_sum : Summable (fun x : G ↦ u x * f x) := by
    refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hu_pos x).le (hf_nonneg x))
      (fun x ↦ ?_) hbound_sum
    have hfx : f x / (f x + 1) ≤ 1 := (div_le_one (by linarith [hf_nonneg x])).mpr (by linarith)
    calc
      u x * f x = (1 / 2 : ℝ) ^ (e x + 1) * (f x / (f x + 1)) := by simp [u]; ring
      _ ≤ (1 / 2 : ℝ) ^ (e x + 1) * 1 :=
        mul_le_mul_of_nonneg_left hfx (by positivity)
      _ = (1 / 2 : ℝ) ^ (e x + 1) := mul_one _
  have hz : ∃ z : G, f z ≠ 0 := by
    by_contra h
    push Not at h
    exact hf_ne (funext h)
  obtain ⟨z, hz_ne⟩ := hz
  have hz_pos : 0 < f z := lt_of_le_of_ne (hf_nonneg z) (Ne.symm hz_ne)
  let S : ℝ := ∑' x : G, u x * f x
  have hS_pos : 0 < S :=
    huf_sum.tsum_pos (fun x ↦ mul_nonneg (hu_pos x).le (hf_nonneg x)) z
      (mul_pos (hu_pos z) hz_pos)
  let w : G → ℝ := fun x ↦ u x / S
  refine ⟨w, fun x ↦ div_pos (hu_pos x) hS_pos, ?_⟩
  have hw_sum : Summable (fun x : G ↦ w x * f x) := by
    have h : (fun x : G ↦ w x * f x) = fun x : G ↦ S⁻¹ * (u x * f x) :=
      funext fun x ↦ by simp [w]; ring
    rw [h]
    exact huf_sum.mul_left S⁻¹
  have htsum_eq : ∑' x : G, w x * f x = 1 := by
    have h : (fun x : G ↦ w x * f x) = fun x : G ↦ S⁻¹ * (u x * f x) :=
      funext fun x ↦ by simp [w]; ring
    rw [h, huf_sum.tsum_mul_left]
    exact inv_mul_cancel₀ hS_pos.ne'
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg (div_pos (hu_pos x) hS_pos).le
    (hf_nonneg x)) hw_sum, htsum_eq, ENNReal.ofReal_one]

private def choquetDenyConeCap {G : Type*} [Add G] [MeasurableSpace G]
    (μ : Measure G) (w : G → ℝ) : Set (G → ℝ) :=
  {g | (∀ x, 0 ≤ g x) ∧
    (∀ x₀, ∫⁻ y, ENNReal.ofReal (g (x₀ + y)) ∂μ ≤ ENNReal.ofReal (g x₀)) ∧
    ∑' x, ENNReal.ofReal (w x * g x) ≤ 1}

private lemma mem_choquetDenyConeCap_of_isGroupNonnegHarmonic {G : Type*} [Add G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] {μ : Measure G} {w f : G → ℝ}
    (hf : IsGroupNonnegHarmonic μ f) (hsum : ∑' x, ENNReal.ofReal (w x * f x) ≤ 1) :
    f ∈ choquetDenyConeCap μ w := by
  have hlint := (isGroupNonnegHarmonic_iff_lintegral μ
    fun _ ↦ Measurable.of_discrete.aestronglyMeasurable).mp hf
  exact ⟨hlint.1, fun x₀ ↦ (hlint.2 x₀).le, hsum⟩

private lemma convex_choquetDenyConeCap {G : Type*} [Add G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] (μ : Measure G) {w : G → ℝ} (hw : ∀ x, 0 ≤ w x) :
    Convex ℝ (choquetDenyConeCap μ w) := by
  rintro g₁ hg₁ g₂ hg₂ a b ha hb hab
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hg₁.1 x)) (mul_nonneg hb (hg₂.1 x)), fun x₀ ↦ ?_, ?_⟩
  · have hfun : (fun y ↦ ENNReal.ofReal ((a • g₁ + b • g₂) (x₀ + y))) =
        fun y ↦ ENNReal.ofReal a * ENNReal.ofReal (g₁ (x₀ + y)) +
          ENNReal.ofReal b * ENNReal.ofReal (g₂ (x₀ + y)) := by
      ext y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ENNReal.ofReal_add (mul_nonneg ha (hg₁.1 _)) (mul_nonneg hb (hg₂.1 _)),
        ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
    rw [hfun, lintegral_add_left Measurable.of_discrete,
      lintegral_const_mul _ Measurable.of_discrete, lintegral_const_mul _ Measurable.of_discrete]
    have hle1 := mul_le_mul_of_nonneg_left (a := ENNReal.ofReal a) (hg₁.2.1 x₀) (by positivity)
    have hle2 := mul_le_mul_of_nonneg_left (a := ENNReal.ofReal b) (hg₂.2.1 x₀) (by positivity)
    refine (add_le_add hle1 hle2).trans_eq ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.ofReal_add (mul_nonneg ha (hg₁.1 x₀)) (mul_nonneg hb (hg₂.1 x₀)),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  · have hfun : (fun x ↦ ENNReal.ofReal (w x * (a • g₁ + b • g₂) x)) =
        fun x ↦ ENNReal.ofReal a * ENNReal.ofReal (w x * g₁ x) +
          ENNReal.ofReal b * ENNReal.ofReal (w x * g₂ x) := by
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hlin : w x * (a * g₁ x + b * g₂ x) = a * (w x * g₁ x) + b * (w x * g₂ x) := by ring
      rw [hlin, ENNReal.ofReal_add (mul_nonneg ha (mul_nonneg (hw x) (hg₁.1 x)))
        (mul_nonneg hb (mul_nonneg (hw x) (hg₂.1 x))),
        ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
    rw [hfun, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    calc
      ENNReal.ofReal a * ∑' x, ENNReal.ofReal (w x * g₁ x) +
          ENNReal.ofReal b * ∑' x, ENNReal.ofReal (w x * g₂ x)
          ≤ ENNReal.ofReal a * 1 + ENNReal.ofReal b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hg₁.2.2 (by positivity))
          (mul_le_mul_of_nonneg_left hg₂.2.2 (by positivity))
      _ = ENNReal.ofReal a + ENNReal.ofReal b := by rw [mul_one, mul_one]
      _ = ENNReal.ofReal (a + b) := (ENNReal.ofReal_add ha hb).symm
      _ = 1 := by rw [hab, ENNReal.ofReal_one]

private lemma isClosed_choquetDenyConeCap {G : Type*} [Add G] [Countable G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    {w : G → ℝ} (hw : ∀ x, 0 ≤ w x) :
    IsClosed (choquetDenyConeCap μ w) := by
  have heq : choquetDenyConeCap μ w =
      (⋂ x : G, {g : G → ℝ | 0 ≤ g x}) ∩
      (⋂ x₀ : G, ⋂ s : Finset G, {g : G → ℝ | ∑ y ∈ s, g (x₀ + y) * μ.real {y} ≤ g x₀}) ∩
      (⋂ s : Finset G, {g : G → ℝ | ∑ x ∈ s, w x * g x ≤ 1}) := by
    ext g
    simp only [choquetDenyConeCap, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hg0, hharm, hsum⟩
      refine ⟨⟨hg0, fun x₀ s ↦ ?_⟩, fun s ↦ ?_⟩
      · have hle : ∑ y ∈ s, ENNReal.ofReal (g (x₀ + y)) * μ {y} ≤ ENNReal.ofReal (g x₀) := by
          refine le_trans ?_ (hharm x₀)
          rw [lintegral_countable']
          exact sum_le_tsum s
        have hsum_ofReal : ENNReal.ofReal (∑ y ∈ s, g (x₀ + y) * μ.real {y}) =
            ∑ y ∈ s, ENNReal.ofReal (g (x₀ + y)) * μ {y} := by
          rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (hg0 _) measureReal_nonneg]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [ENNReal.ofReal_mul (hg0 _), measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top μ {y})]
        rw [← hsum_ofReal] at hle
        exact (ENNReal.ofReal_le_ofReal_iff (hg0 x₀)).mp hle
      · have hle : ∑ x ∈ s, ENNReal.ofReal (w x * g x) ≤ 1 :=
          le_trans (sum_le_tsum s) hsum
        have hsum_ofReal : ENNReal.ofReal (∑ x ∈ s, w x * g x) =
            ∑ x ∈ s, ENNReal.ofReal (w x * g x) :=
          ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (hw x) (hg0 x)
        rw [← hsum_ofReal, ← ENNReal.ofReal_one] at hle
        exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle
    · rintro ⟨⟨hg0, hharm⟩, hsum⟩
      refine ⟨hg0, fun x₀ ↦ ?_, ?_⟩
      · rw [lintegral_countable', tsum_eq_iSup_sum]
        refine iSup_le fun s ↦ ?_
        have hsum_ofReal : ∑ y ∈ s, ENNReal.ofReal (g (x₀ + y)) * μ {y} =
            ENNReal.ofReal (∑ y ∈ s, g (x₀ + y) * μ.real {y}) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (hg0 _) measureReal_nonneg]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [ENNReal.ofReal_mul (hg0 _), measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top μ {y})]
        rw [hsum_ofReal]
        exact ENNReal.ofReal_le_ofReal (hharm x₀ s)
      · rw [tsum_eq_iSup_sum]
        refine iSup_le fun s ↦ ?_
        have hsum_ofReal : ∑ x ∈ s, ENNReal.ofReal (w x * g x) =
            ENNReal.ofReal (∑ x ∈ s, w x * g x) :=
          (ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (hw x) (hg0 x)).symm
        rw [hsum_ofReal, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hsum s)
  rw [heq]
  refine (IsClosed.inter (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x))
    (isClosed_iInter fun x₀ ↦ isClosed_iInter fun s ↦ ?_)).inter
    (isClosed_iInter fun s ↦ ?_)
  · exact isClosed_le (continuous_finsetSum _ fun y _ ↦
      (continuous_apply (x₀ + y)).mul continuous_const) (continuous_apply x₀)
  · exact isClosed_le (continuous_finsetSum _ fun x _ ↦
      continuous_const.mul (continuous_apply x)) continuous_const

private lemma isCompact_choquetDenyConeCap {G : Type*} [Add G] [Countable G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    {w : G → ℝ} (hw : ∀ x, 0 < w x) :
    IsCompact (choquetDenyConeCap μ w) := by
  have hsub : choquetDenyConeCap μ w ⊆ Set.pi Set.univ fun x : G ↦ Set.Icc (0 : ℝ) (w x)⁻¹ := by
    intro g hg x _
    refine ⟨hg.1 x, ?_⟩
    have hle : ENNReal.ofReal (w x * g x) ≤ 1 :=
      (le_tsum (fun y ↦ ENNReal.ofReal (w y * g y)) x).trans hg.2.2
    rw [← ENNReal.ofReal_one] at hle
    have hmul : w x * g x ≤ 1 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle
    rw [← one_div]
    exact (le_div_iff₀' (hw x)).mpr hmul
  have hbox : IsCompact (Set.pi Set.univ fun x : G ↦ Set.Icc (0 : ℝ) (w x)⁻¹) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hbox.of_isClosed_subset (isClosed_choquetDenyConeCap μ fun x ↦ (hw x).le) hsub

private lemma ae_isGroupNonnegHarmonic_of_barycenter {G : Type*} [Add G] [Countable G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] {μ : Measure G} {w f : G → ℝ}
    (hf : IsGroupNonnegHarmonic μ f) {νK : Measure (G → ℝ)}
    (hνK_compl : νK (choquetDenyConeCap μ w)ᶜ = 0)
    (hνK_eval : ∀ x : G, Integrable (fun g : G → ℝ ↦ g x) νK ∧ f x = ∫ g : G → ℝ, g x ∂νK) :
    ∀ᵐ g ∂νK, IsGroupNonnegHarmonic μ g := by
  have hae_K : ∀ᵐ g ∂νK, g ∈ choquetDenyConeCap μ w := ae_iff.mpr hνK_compl
  have hae_eq_x₀ : ∀ x₀ : G, ∀ᵐ g ∂νK,
      (∫⁻ y : G, ENNReal.ofReal (g (x₀ + y)) ∂μ) = ENNReal.ofReal (g x₀) := by
    intro x₀
    let A : (G → ℝ) → ℝ≥0∞ := fun g ↦ ∫⁻ y : G, ENNReal.ofReal (g (x₀ + y)) ∂μ
    let B : (G → ℝ) → ℝ≥0∞ := fun g ↦ ENNReal.ofReal (g x₀)
    have hA_eq : A = fun g ↦ ∑' y : G, ENNReal.ofReal (g (x₀ + y)) * μ {y} :=
      funext fun g ↦ lintegral_countable' _
    have hB_meas : Measurable B := ENNReal.measurable_ofReal.comp (measurable_pi_apply x₀)
    have hle : A ≤ᵐ[νK] B := hae_K.mono fun g hg ↦ hg.2.1 x₀
    have hofReal_eval : ∀ z : G,
        (∫⁻ g : G → ℝ, ENNReal.ofReal (g z) ∂νK) = ENNReal.ofReal (f z) := fun z ↦ by
      have hnn : 0 ≤ᵐ[νK] fun g : G → ℝ ↦ g z := hae_K.mono fun g hg ↦ hg.1 z
      rw [← ofReal_integral_eq_lintegral_ofReal (hνK_eval z).1 hnn, ← (hνK_eval z).2]
    have hlintA : (∫⁻ g : G → ℝ, A g ∂νK) = ENNReal.ofReal (f x₀) := by
      have hmeas_term : ∀ y : G,
          Measurable (fun g : G → ℝ ↦ ENNReal.ofReal (g (x₀ + y)) * μ {y}) := fun y ↦
        (ENNReal.measurable_ofReal.comp (measurable_pi_apply (x₀ + y))).mul_const _
      calc
        ∫⁻ g : G → ℝ, A g ∂νK
            = ∫⁻ g : G → ℝ, ∑' y : G, ENNReal.ofReal (g (x₀ + y)) * μ {y} ∂νK := by rw [hA_eq]
        _ = ∑' y : G, ∫⁻ g : G → ℝ, ENNReal.ofReal (g (x₀ + y)) * μ {y} ∂νK :=
            lintegral_tsum fun y ↦ (hmeas_term y).aemeasurable
        _ = ∑' y : G, (∫⁻ g : G → ℝ, ENNReal.ofReal (g (x₀ + y)) ∂νK) * μ {y} :=
            tsum_congr fun y ↦ lintegral_mul_const _
              (ENNReal.measurable_ofReal.comp (measurable_pi_apply (x₀ + y)))
        _ = ∑' y : G, ENNReal.ofReal (f (x₀ + y)) * μ {y} :=
            tsum_congr fun y ↦ by rw [hofReal_eval (x₀ + y)]
        _ = ∫⁻ y : G, ENNReal.ofReal (f (x₀ + y)) ∂μ := (lintegral_countable' _).symm
        _ = ENNReal.ofReal (f x₀) :=
            ((isGroupNonnegHarmonic_iff_lintegral μ
              fun _ ↦ Measurable.of_discrete.aestronglyMeasurable).mp hf).2 x₀
    have hlint_eq : ∫⁻ g : G → ℝ, A g ∂νK = ∫⁻ g : G → ℝ, B g ∂νK := by
      rw [hlintA, hofReal_eval x₀]
    exact (lintegral_eq_iff_ae_eq_of_ae_le (hlintA ▸ ENNReal.ofReal_ne_top)
      hB_meas.aemeasurable hle).mp hlint_eq
  filter_upwards [hae_K, ae_all_iff.mpr hae_eq_x₀] with g hgK hgeq
  rw [isGroupNonnegHarmonic_iff_lintegral μ fun _ ↦ Measurable.of_discrete.aestronglyMeasurable]
  exact ⟨hgK.1, hgeq⟩

private lemma inv_tsum_smul_mem_choquetDenyConeCap {G : Type*} [Add G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] {μ : Measure G} {w h : G → ℝ}
    (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_harm : ∀ x₀, ∫⁻ y, ENNReal.ofReal (h (x₀ + y)) ∂μ ≤ ENNReal.ofReal (h x₀))
    (hs_pos : 0 < ∑' x : G, ENNReal.ofReal (w x * h x))
    (hs_top : ∑' x : G, ENNReal.ofReal (w x * h x) ≠ ⊤) :
    (∑' x : G, ENNReal.ofReal (w x * h x)).toReal⁻¹ • h ∈ choquetDenyConeCap μ w := by
  let s : ℝ≥0∞ := ∑' x : G, ENNReal.ofReal (w x * h x)
  let c : ℝ := s.toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hs_pos.ne' hs_top
  refine ⟨fun x ↦ mul_nonneg (inv_pos.mpr hc_pos).le (hh_nonneg x), fun x₀ ↦ ?_, ?_⟩
  · have hfun : (fun y ↦ ENNReal.ofReal ((c⁻¹ • h) (x₀ + y))) =
        fun y ↦ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (h (x₀ + y)) :=
      funext fun y ↦ by simp [ENNReal.ofReal_mul (inv_pos.mpr hc_pos).le]
    rw [hfun, lintegral_const_mul _ Measurable.of_discrete]
    refine (mul_le_mul_of_nonneg_left (hh_harm x₀) (by positivity)).trans_eq ?_
    change ENNReal.ofReal c⁻¹ * ENNReal.ofReal (h x₀) = ENNReal.ofReal (c⁻¹ * h x₀)
    rw [ENNReal.ofReal_mul (inv_pos.mpr hc_pos).le]
  · have hfun : (fun x ↦ ENNReal.ofReal (w x * (c⁻¹ • h) x)) =
        fun x ↦ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (w x * h x) := funext fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      have hlin : w x * (c⁻¹ * h x) = c⁻¹ * (w x * h x) := by ring
      rw [hlin, ENNReal.ofReal_mul (inv_pos.mpr hc_pos).le]
    rw [hfun, ENNReal.tsum_mul_left]
    change ENNReal.ofReal c⁻¹ * (∑' x : G, ENNReal.ofReal (w x * h x)) ≤ 1
    rw [← ENNReal.ofReal_toReal hs_top, ← ENNReal.ofReal_mul (inv_pos.mpr hc_pos).le]
    change ENNReal.ofReal (c⁻¹ * c) ≤ 1
    rw [inv_mul_cancel₀ hc_pos.ne', ENNReal.ofReal_one]

private lemma tsum_weight_mul_eq_one_of_mem_extremePoints {G : Type*} [Add G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] {μ : Measure G} {w g : G → ℝ}
    (hw : ∀ x, 0 < w x) (hgK : g ∈ choquetDenyConeCap μ w)
    (hg_ext : g ∈ (choquetDenyConeCap μ w).extremePoints ℝ) (hg_ne : g ≠ 0) :
    ∑' x : G, ENNReal.ofReal (w x * g x) = 1 := by
  let t : ℝ≥0∞ := ∑' x : G, ENNReal.ofReal (w x * g x)
  have ht_le : t ≤ 1 := hgK.2.2
  have hz : ∃ z : G, g z ≠ 0 := by
    by_contra h
    push Not at h
    exact hg_ne (funext h)
  obtain ⟨z, hz_ne⟩ := hz
  have hz_pos : 0 < g z := lt_of_le_of_ne (hgK.1 z) (Ne.symm hz_ne)
  have ht_pos : 0 < t := lt_of_lt_of_le
    (ENNReal.ofReal_pos.mpr (mul_pos (hw z) hz_pos))
    (le_tsum (fun x ↦ ENNReal.ofReal (w x * g x)) z)
  have ht_ne_top : t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ht_le
  let tr : ℝ := t.toReal
  have htr_pos : 0 < tr := ENNReal.toReal_pos ht_pos.ne' ht_ne_top
  by_contra hne1
  have ht_lt : t < 1 := lt_of_le_of_ne ht_le hne1
  have htr_lt : tr < 1 := by
    simpa [tr] using (ENNReal.toReal_lt_toReal ht_ne_top ENNReal.one_ne_top).mpr ht_lt
  have hzeroK : (0 : G → ℝ) ∈ choquetDenyConeCap μ w := by
    refine ⟨fun _ ↦ le_rfl, fun _ ↦ by simp, by simp⟩
  let g₁ : G → ℝ := tr⁻¹ • g
  have hg₁K : g₁ ∈ choquetDenyConeCap μ w :=
    inv_tsum_smul_mem_choquetDenyConeCap hgK.1 hgK.2.1 ht_pos ht_ne_top
  have hseg : g ∈ openSegment ℝ (0 : G → ℝ) g₁ := by
    refine ⟨1 - tr, tr, sub_pos.mpr htr_lt, htr_pos, by ring, ?_⟩
    ext x
    simp [g₁, mul_inv_cancel_left₀ htr_pos.ne']
  exact hg_ne ((mem_extremePoints.mp hg_ext).2 0 hzeroK g₁ hg₁K hseg).1.symm

private lemma exists_pos_shift_mul_of_mem_extremePoints {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] {μ : Measure G} [IsProbabilityMeasure μ]
    {w g : G → ℝ} (hw : ∀ x, 0 < w x) (hgK : g ∈ choquetDenyConeCap μ w)
    (hg_ext : g ∈ (choquetDenyConeCap μ w).extremePoints ℝ)
    (hg_harm : IsGroupNonnegHarmonic μ g) (hg_ne : g ≠ 0) {y : G} (hy : μ {y} ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : G, g (x + y) = r * g x := by
  let c : ℝ := μ.real {y}
  have hc_pos : 0 < c := ENNReal.toReal_pos hy (measure_ne_top μ {y})
  let h₁ : G → ℝ := fun x ↦ c * g (x + y)
  let h₂ : G → ℝ := fun x ↦ g x - h₁ x
  have hh₁_harm : IsGroupNonnegHarmonic μ h₁ := by
    refine ⟨fun x ↦ mul_nonneg hc_pos.le (hg_harm.1 _), fun x₀ ↦ ?_⟩
    obtain ⟨hint, heq⟩ := hg_harm.2 (x₀ + y)
    have hfun : (fun x ↦ h₁ (x₀ + x)) = fun x ↦ c * g ((x₀ + y) + x) :=
      funext fun x ↦ by
        simp only [h₁]
        rw [add_assoc, add_comm x y, ← add_assoc]
    rw [hfun]
    refine ⟨hint.const_mul c, ?_⟩
    rw [integral_const_mul, ← heq]
  have hh₂_nonneg : ∀ x, 0 ≤ h₂ x := fun x ↦ by
    have hlint : ENNReal.ofReal (g x) = ∫⁻ z, ENNReal.ofReal (g (x + z)) ∂μ :=
      (((isGroupNonnegHarmonic_iff_lintegral μ
        fun _ ↦ Measurable.of_discrete.aestronglyMeasurable).mp hg_harm).2 x).symm
    have hle : ENNReal.ofReal (h₁ x) ≤ ENNReal.ofReal (g x) := by
      have hterm : ENNReal.ofReal (h₁ x) = ENNReal.ofReal (g (x + y)) * μ {y} := by
        change ENNReal.ofReal (μ.real {y} * g (x + y)) = ENNReal.ofReal (g (x + y)) * μ {y}
        rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top μ {y}), mul_comm]
      rw [hterm, hlint]
      have hsub : μ {y} * ENNReal.ofReal (g (x + y)) =
          ∫⁻ z in {y}, ENNReal.ofReal (g (x + z)) ∂μ := by
        rw [lintegral_singleton, mul_comm]
      rw [mul_comm, hsub]
      exact setLIntegral_le_lintegral _ _
    have hle' : h₁ x ≤ g x := (ENNReal.ofReal_le_ofReal_iff (hg_harm.1 x)).mp hle
    exact sub_nonneg.mpr hle'
  have hh₂_harm : IsGroupNonnegHarmonic μ h₂ := by
    refine ⟨hh₂_nonneg, fun x₀ ↦ ?_⟩
    obtain ⟨hg_int, hg_eq⟩ := hg_harm.2 x₀
    obtain ⟨hh₁_int, hh₁_eq⟩ := hh₁_harm.2 x₀
    refine ⟨hg_int.sub hh₁_int, ?_⟩
    rw [integral_sub hg_int hh₁_int, ← hg_eq, ← hh₁_eq]
  by_cases hh₂_zero : h₂ = 0
  · refine ⟨c⁻¹, inv_pos.mpr hc_pos, fun x ↦ ?_⟩
    have hfx : g x - c * g (x + y) = 0 := congrFun hh₂_zero x
    have hfx' : c * g (x + y) = g x := sub_eq_zero.mp hfx |>.symm
    calc
      g (x + y) = c⁻¹ * (c * g (x + y)) := by rw [inv_mul_cancel_left₀ hc_pos.ne']
      _ = c⁻¹ * g x := by rw [hfx']
  · have hh₁_ne : h₁ ≠ 0 := by
      intro h0
      apply hg_ne
      ext x
      have hx : c * g ((x - y) + y) = 0 := congrFun h0 (x - y)
      rw [sub_add_cancel] at hx
      exact (mul_eq_zero.mp hx).resolve_left hc_pos.ne'
    let s₁ : ℝ≥0∞ := ∑' x : G, ENNReal.ofReal (w x * h₁ x)
    let s₂ : ℝ≥0∞ := ∑' x : G, ENNReal.ofReal (w x * h₂ x)
    have hsum12 : s₁ + s₂ = 1 := by
      have htot := tsum_weight_mul_eq_one_of_mem_extremePoints hw hgK hg_ext hg_ne
      rw [← htot, ← tsum_add]
      refine tsum_congr fun x ↦ ?_
      have hlin : w x * g x = w x * h₁ x + w x * h₂ x := by simp [h₂]; ring
      rw [hlin, ENNReal.ofReal_add (mul_nonneg (hw x).le (hh₁_harm.1 x))
        (mul_nonneg (hw x).le (hh₂_nonneg x))]
    obtain ⟨z₁, hz₁⟩ : ∃ z₁ : G, h₁ z₁ ≠ 0 := by
      by_contra h
      push Not at h
      exact hh₁_ne (funext h)
    obtain ⟨z₂, hz₂⟩ : ∃ z₂ : G, h₂ z₂ ≠ 0 := by
      by_contra h
      push Not at h
      exact hh₂_zero (funext h)
    have hs₁_pos : 0 < s₁ := lt_of_lt_of_le
      (ENNReal.ofReal_pos.mpr (mul_pos (hw z₁)
        (lt_of_le_of_ne (hh₁_harm.1 z₁) (Ne.symm hz₁))))
      (le_tsum (fun x ↦ ENNReal.ofReal (w x * h₁ x)) z₁)
    have hs₂_pos : 0 < s₂ := lt_of_lt_of_le
      (ENNReal.ofReal_pos.mpr (mul_pos (hw z₂)
        (lt_of_le_of_ne (hh₂_nonneg z₂) (Ne.symm hz₂))))
      (le_tsum (fun x ↦ ENNReal.ofReal (w x * h₂ x)) z₂)
    have hs₁_ne_top : s₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hsum12.le)
    have hs₂_ne_top : s₂ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans hsum12.le)
    let a : ℝ := s₁.toReal
    let b : ℝ := s₂.toReal
    have ha_pos : 0 < a := ENNReal.toReal_pos hs₁_pos.ne' hs₁_ne_top
    have hb_pos : 0 < b := ENNReal.toReal_pos hs₂_pos.ne' hs₂_ne_top
    have hab : a + b = 1 := by
      rw [← ENNReal.toReal_add hs₁_ne_top hs₂_ne_top, hsum12, ENNReal.toReal_one]
    let g₁ : G → ℝ := a⁻¹ • h₁
    let g₂ : G → ℝ := b⁻¹ • h₂
    have hh₁_lint := (isGroupNonnegHarmonic_iff_lintegral μ
      fun _ ↦ Measurable.of_discrete.aestronglyMeasurable).mp hh₁_harm
    have hh₂_lint := (isGroupNonnegHarmonic_iff_lintegral μ
      fun _ ↦ Measurable.of_discrete.aestronglyMeasurable).mp hh₂_harm
    have hg₁K : g₁ ∈ choquetDenyConeCap μ w :=
      inv_tsum_smul_mem_choquetDenyConeCap hh₁_lint.1 (fun x₀ ↦ (hh₁_lint.2 x₀).le)
        hs₁_pos hs₁_ne_top
    have hg₂K : g₂ ∈ choquetDenyConeCap μ w :=
      inv_tsum_smul_mem_choquetDenyConeCap hh₂_lint.1 (fun x₀ ↦ (hh₂_lint.2 x₀).le)
        hs₂_pos hs₂_ne_top
    have hseg : g ∈ openSegment ℝ g₁ g₂ := by
      refine ⟨a, b, ha_pos, hb_pos, hab, ?_⟩
      ext x
      simp [g₁, g₂, h₂, mul_inv_cancel_left₀ ha_pos.ne', mul_inv_cancel_left₀ hb_pos.ne']
    have hg₁_eq : g₁ = g := ((mem_extremePoints.mp hg_ext).2 g₁ hg₁K g₂ hg₂K hseg).1
    refine ⟨a / c, div_pos ha_pos hc_pos, fun x ↦ ?_⟩
    have hx : a⁻¹ * (c * g (x + y)) = g x := congrFun hg₁_eq x
    calc
      g (x + y) = c⁻¹ * (a * (a⁻¹ * (c * g (x + y)))) := by
        rw [mul_inv_cancel_left₀ ha_pos.ne', inv_mul_cancel_left₀ hc_pos.ne']
      _ = c⁻¹ * (a * g x) := by rw [hx]
      _ = (a / c) * g x := by ring

private lemma toLogHom_mem_addHomHarmonicSet_of_good {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] {μ : Measure G} [IsProbabilityMeasure μ]
    (hsupp : AddSubgroup.closure {x : G | μ {x} ≠ 0} = ⊤) {w g : G → ℝ} (hw : ∀ x, 0 < w x)
    (hgK : g ∈ choquetDenyConeCap μ w) (hg_ext : g ∈ (choquetDenyConeCap μ w).extremePoints ℝ)
    (hg_harm : IsGroupNonnegHarmonic μ g) (hg_ne : g ≠ 0) :
    0 < g 0 ∧ (∀ x : G, 0 < g x) ∧
      (fun x : G ↦ Real.log (g x / g 0)) ∈ addHomHarmonicSet μ := by
  let S : AddSubgroup G :=
    { carrier := {y : G | ∃ r : ℝ, 0 < r ∧ ∀ x : G, g (x + y) = r * g x}
      zero_mem' := ⟨1, one_pos, fun x ↦ by simp⟩
      add_mem' := by
        rintro y₁ y₂ ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩
        refine ⟨r₂ * r₁, mul_pos hr₂ hr₁, fun x ↦ ?_⟩
        rw [← add_assoc, h₂, h₁, mul_assoc]
      neg_mem' := by
        rintro y ⟨r, hr, h⟩
        refine ⟨r⁻¹, inv_pos.mpr hr, fun x ↦ ?_⟩
        have hx := h (x + -y)
        rw [add_assoc, neg_add_cancel, add_zero] at hx
        calc
          g (x + -y) = r⁻¹ * (r * g (x + -y)) := by rw [inv_mul_cancel_left₀ hr.ne']
          _ = r⁻¹ * g x := by rw [← hx] }
  have hS_le : AddSubgroup.closure {x : G | μ {x} ≠ 0} ≤ S :=
    (AddSubgroup.closure_le _).mpr fun y hy ↦
      exists_pos_shift_mul_of_mem_extremePoints hw hgK hg_ext hg_harm hg_ne hy
  have hS_top : S = ⊤ := eq_top_iff.mpr (hsupp ▸ hS_le)
  have hall : ∀ y : G, ∃ r : ℝ, 0 < r ∧ ∀ x : G, g (x + y) = r * g x := fun y ↦ by
    have hyS : y ∈ S := by rw [hS_top]; trivial
    exact hyS
  obtain ⟨z, hz_ne⟩ : ∃ z : G, g z ≠ 0 := by
    by_contra h
    push Not at h
    exact hg_ne (funext h)
  have hz_pos : 0 < g z := lt_of_le_of_ne (hg_harm.1 z) (Ne.symm hz_ne)
  obtain ⟨rz, hrz, hgz⟩ := hall z
  have hg0_pos : 0 < g 0 := by
    have h : g z = rz * g 0 := by simpa using hgz 0
    have h' : g 0 = g z / rz := by rw [h]; field_simp [hrz.ne']
    rw [h']
    exact div_pos hz_pos hrz
  have hg_pos : ∀ x : G, 0 < g x := fun x ↦ by
    obtain ⟨rx, hrx, hgx⟩ := hall x
    have h : g x = rx * g 0 := by simpa using hgx 0
    rw [h]
    exact mul_pos hrx hg0_pos
  have hadd : ∀ x y : G, Real.log (g (x + y) / g 0) =
      Real.log (g x / g 0) + Real.log (g y / g 0) := by
    intro x y
    obtain ⟨ry, hry, hgy⟩ := hall y
    have hy0 : g y = ry * g 0 := by simpa using hgy 0
    have hdiv : g (x + y) / g 0 = (g x / g 0) * (g y / g 0) := by
      rw [hgy x, hy0]
      field_simp [hg0_pos.ne']
    rw [hdiv, Real.log_mul (div_pos (hg_pos x) hg0_pos).ne' (div_pos (hg_pos y) hg0_pos).ne']
  have hexp_eq : (fun x : G ↦ Real.exp (Real.log (g x / g 0))) = fun x : G ↦ (g 0)⁻¹ * g x :=
    funext fun x ↦ by
      rw [Real.exp_log (div_pos (hg_pos x) hg0_pos), div_eq_inv_mul, mul_comm]
  have hexp_harm : IsGroupNonnegHarmonic μ (fun x : G ↦ Real.exp (Real.log (g x / g 0))) := by
    rw [hexp_eq]
    exact hg_harm.const_mul (inv_pos.mpr hg0_pos).le
  exact ⟨hg0_pos, hg_pos, (isGroupNonnegHarmonic_exp_iff μ hadd).mp hexp_harm⟩

/-- **Positive Choquet–Deny Representation Theorem**: on a countable discrete abelian group `G`
equipped with a probability measure `μ` whose support generates `G`, every nonnegative `μ`-harmonic
function `f : G → ℝ` is represented as `f x = ∫ L, Real.exp (L x) ∂ν` for a finite Borel measure
`ν` on `G → ℝ` concentrated on `MeasureTheory.addHomHarmonicSet μ`. -/
theorem exists_measure_addHomHarmonicSet_eq_integral
    {G : Type*} [AddCommGroup G] [Countable G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ]
    (hsupp : AddSubgroup.closure {x : G | μ {x} ≠ 0} = ⊤)
    {f : G → ℝ} (hf : IsGroupNonnegHarmonic μ f) :
    ∃ ν : Measure (G → ℝ),
      IsFiniteMeasure ν ∧
      ν (addHomHarmonicSet μ)ᶜ = 0 ∧
      ∀ x : G, Integrable (fun L : G → ℝ ↦ Real.exp (L x)) ν ∧
        f x = ∫ L : G → ℝ, Real.exp (L x) ∂ν := by
  by_cases hf0 : f = 0
  · refine ⟨0, inferInstance, by simp, fun x ↦ ⟨integrable_zero_measure, ?_⟩⟩
    simp [hf0]
  obtain ⟨w, hw_pos, hw_sum⟩ := exists_pos_weight_tsum_ofReal_eq_one hf.1 hf0
  let K : Set (G → ℝ) := choquetDenyConeCap μ w
  have hfK : f ∈ K := mem_choquetDenyConeCap_of_isGroupNonnegHarmonic hf hw_sum.le
  have hK_conv : Convex ℝ K := convex_choquetDenyConeCap μ fun x ↦ (hw_pos x).le
  have hK_comp : IsCompact K := isCompact_choquetDenyConeCap μ hw_pos
  obtain ⟨νK, hνK_prob, h_ext_meas, hνK_ext, hνK_compl, hνK_bary⟩ :=
    hK_conv.exists_measure_extremePoints_barycenter hK_comp hfK
  have hνK_eval : ∀ x : G, Integrable (fun g : G → ℝ ↦ g x) νK ∧ f x = ∫ g : G → ℝ, g x ∂νK :=
    fun x ↦ hνK_bary (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G ↦ ℝ) x)
  have hae_harm : ∀ᵐ g ∂νK, IsGroupNonnegHarmonic μ g :=
    ae_isGroupNonnegHarmonic_of_barycenter hf hνK_compl hνK_eval
  have hae_K : ∀ᵐ g ∂νK, g ∈ K := ae_iff.mpr hνK_compl
  have hae_ext : ∀ᵐ g ∂νK, g ∈ K.extremePoints ℝ :=
    ae_iff.mpr ((prob_compl_eq_zero_iff h_ext_meas).mpr hνK_ext)
  let w₀ : (G → ℝ) → ℝ≥0∞ := fun g ↦ ENNReal.ofReal (g 0)
  have hw₀_meas : Measurable w₀ := ENNReal.measurable_ofReal.comp (measurable_pi_apply (0 : G))
  let ν₀ : Measure (G → ℝ) := νK.withDensity w₀
  have hν₀_univ : ν₀ Set.univ = ENNReal.ofReal (f 0) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hνK_eval 0).1
        (hae_K.mono fun g (hg : g ∈ choquetDenyConeCap μ w) ↦ hg.1 0),
      ← (hνK_eval 0).2]
  have hν₀_fin : IsFiniteMeasure ν₀ := by
    have hne : ∫⁻ a, w₀ a ∂νK ≠ ⊤ := by
      have h := hν₀_univ
      rw [withDensity_apply w₀ MeasurableSet.univ, Measure.restrict_univ] at h
      exact h ▸ ENNReal.ofReal_ne_top
    exact isFiniteMeasure_withDensity hne
  let Good : Set (G → ℝ) := K ∩ K.extremePoints ℝ ∩ {g | IsGroupNonnegHarmonic μ g} ∩ {g | g ≠ 0}
  have hν₀_good : ν₀ Goodᶜ = 0 := by
    let Base : Set (G → ℝ) := K ∩ K.extremePoints ℝ ∩ {g | IsGroupNonnegHarmonic μ g}
    have hBase_ae : ∀ᵐ g ∂νK, g ∈ Base := (hae_K.and hae_ext).and hae_harm
    have hBase_compl : ν₀ Baseᶜ = 0 :=
      withDensity_absolutelyContinuous νK w₀ (ae_iff.mp hBase_ae)
    have hzero : ν₀ {0} = 0 := by
      rw [withDensity_apply _ (measurableSet_singleton 0), lintegral_singleton]
      simp [w₀]
    have hsub : Goodᶜ ⊆ Baseᶜ ∪ {0} := by
      intro g hg
      by_cases hg0 : g = 0
      · exact Or.inr hg0
      · exact Or.inl fun hbase ↦ hg ⟨hbase, hg0⟩
    exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ((measure_union_le Baseᶜ {0}).trans
      (by rw [hBase_compl, hzero, add_zero])))
  let toLogHom : (G → ℝ) → (G → ℝ) := fun g x ↦ Real.log (g x / g 0)
  have htoLog_meas : Measurable toLogHom :=
    measurable_pi_iff.mpr fun x ↦
      Real.measurable_log.comp ((measurable_pi_apply x).div (measurable_pi_apply 0))
  let ν : Measure (G → ℝ) := ν₀.map toLogHom
  have hν_fin : IsFiniteMeasure ν := inferInstance
  have hν_supp : ν (addHomHarmonicSet μ)ᶜ = 0 := by
    rw [Measure.map_apply htoLog_meas (measurableSet_addHomHarmonicSet μ).compl]
    have hsub : toLogHom ⁻¹' (addHomHarmonicSet μ)ᶜ ⊆ Goodᶜ := by
      intro g hg_pre hg_good
      exact hg_pre (toLogHom_mem_addHomHarmonicSet_of_good hsupp hw_pos hg_good.1.1.1
        hg_good.1.1.2 hg_good.1.2 hg_good.2).2.2
    exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans hν₀_good.le)
  refine ⟨ν, hν_fin, hν_supp, fun x ↦ ?_⟩
  let φ : (G → ℝ) → ℝ := fun L ↦ Real.exp (L x)
  have hφ_meas : Measurable φ := Real.continuous_exp.measurable.comp (measurable_pi_apply x)
  have hae_repr : (fun g : G → ℝ ↦ (w₀ g).toReal • φ (toLogHom g)) =ᵐ[νK] fun g ↦ g x := by
    filter_upwards [hae_K, hae_ext, hae_harm] with g hgK hg_ext hg_harm
    by_cases hg0 : g = 0
    · simp [hg0, w₀]
    · obtain ⟨hg0_pos, hg_pos, -⟩ :=
        toLogHom_mem_addHomHarmonicSet_of_good hsupp hw_pos hgK hg_ext hg_harm hg0
      simp only [w₀, φ, toLogHom, smul_eq_mul, ENNReal.toReal_ofReal hg0_pos.le]
      rw [Real.exp_log (div_pos (hg_pos x) hg0_pos)]
      field_simp [hg0_pos.ne']
  have hcomp_int : Integrable (φ ∘ toLogHom) ν₀ := by
    rw [integrable_withDensity_iff_integrable_smul' hw₀_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact (integrable_congr hae_repr).mpr (hνK_eval x).1
  have hφ_int : Integrable φ ν :=
    (integrable_map_measure hφ_meas.aestronglyMeasurable htoLog_meas.aemeasurable).mpr hcomp_int
  refine ⟨hφ_int, ?_⟩
  calc
    f x = ∫ g : G → ℝ, g x ∂νK := (hνK_eval x).2
    _ = ∫ g : G → ℝ, (w₀ g).toReal • φ (toLogHom g) ∂νK := (integral_congr_ae hae_repr).symm
    _ = ∫ g : G → ℝ, φ (toLogHom g) ∂ν₀ :=
        (integral_withDensity_eq_integral_toReal_smul hw₀_meas
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _).symm
    _ = ∫ L : G → ℝ, φ L ∂ν :=
        (integral_map htoLog_meas.aemeasurable hφ_meas.aestronglyMeasurable).symm

/-- Equivalence form of the Positive Choquet–Deny Representation Theorem: under support generation
`AddSubgroup.closure {x : G | μ {x} ≠ 0} = ⊤`, a function `f : G → ℝ` is nonnegative `μ`-harmonic
if and only if it is represented as `f x = ∫ L, Real.exp (L x) ∂ν` for a finite Borel measure `ν` on
`G → ℝ` concentrated on `MeasureTheory.addHomHarmonicSet μ`. -/
theorem isGroupNonnegHarmonic_iff_exists_measure_addHomHarmonicSet
    {G : Type*} [AddCommGroup G] [Countable G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {μ : Measure G} [IsProbabilityMeasure μ]
    (hsupp : AddSubgroup.closure {x : G | μ {x} ≠ 0} = ⊤)
    (f : G → ℝ) :
    IsGroupNonnegHarmonic μ f ↔
      ∃ ν : Measure (G → ℝ),
        IsFiniteMeasure ν ∧
        ν (addHomHarmonicSet μ)ᶜ = 0 ∧
        ∀ x : G, Integrable (fun L : G → ℝ ↦ Real.exp (L x)) ν ∧
          f x = ∫ L : G → ℝ, Real.exp (L x) ∂ν :=
  ⟨exists_measure_addHomHarmonicSet_eq_integral hsupp, fun ⟨_, _, hsuppν, hfν⟩ ↦
    isGroupNonnegHarmonic_of_integral_addHomHarmonicSet hsuppν hfν⟩

end ChoquetDenyTheorem

/-! ### Section 3: Concrete Positive and Sharpness Witnesses on `ℤ` -/

section Witnesses

private lemma isProbabilityMeasure_twoDirac_int {a b : ℝ≥0∞}
    (hab : a + b = 1) (p q : ℤ) :
    IsProbabilityMeasure (a • Measure.dirac p + b • Measure.dirac q) := by
  refine ⟨?_⟩
  simp [hab]

private lemma integrable_twoDirac_int {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (p q : ℤ) (g : ℤ → ℝ) :
    Integrable g (a • Measure.dirac p + b • Measure.dirac q) := by
  refine integrable_add_measure.mpr ⟨?_, ?_⟩
  · exact (integrable_dirac (by simp)).smul_measure ha
  · exact (integrable_dirac (by simp)).smul_measure hb

private lemma integral_twoDirac_int {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (p q : ℤ) (g : ℤ → ℝ) :
    ∫ x : ℤ, g x ∂(a • Measure.dirac p + b • Measure.dirac q) =
      a.toReal * g p + b.toReal * g q := by
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ha)
      ((integrable_dirac (by simp)).smul_measure hb),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul]

/-- Positive active witness on `ℤ`: for the biased nearest-neighbor walk
`μ = (1 / 3) • δ_{-1} + (2 / 3) • δ_1`, the support generates `ℤ`, the non-constant function
`f x = 1 + Real.exp ((x : ℝ) * Real.log (1 / 2))` is nonnegative `μ`-harmonic, and
`MeasureTheory.exists_measure_addHomHarmonicSet_eq_integral` produces a finite representing measure
on `MeasureTheory.addHomHarmonicSet μ`. -/
theorem positiveChoquetDeny_int_witness :
    let μ : Measure ℤ :=
      (1 / 3 : ℝ≥0∞) • Measure.dirac (-1 : ℤ) + (2 / 3 : ℝ≥0∞) • Measure.dirac 1
    let f : ℤ → ℝ := fun x ↦ 1 + Real.exp ((x : ℝ) * Real.log (1 / 2))
    IsProbabilityMeasure μ ∧
      AddSubgroup.closure {x : ℤ | μ {x} ≠ 0} = ⊤ ∧
      IsGroupNonnegHarmonic μ f ∧
      (¬ ∃ c : ℝ, ∀ x : ℤ, f x = c) ∧
      ∃ ν : Measure (ℤ → ℝ),
        IsFiniteMeasure ν ∧
        ν (addHomHarmonicSet μ)ᶜ = 0 ∧
        ∀ x : ℤ, Integrable (fun L : ℤ → ℝ ↦ Real.exp (L x)) ν ∧
          f x = ∫ L : ℤ → ℝ, Real.exp (L x) ∂ν := by
  dsimp only
  let a : ℝ≥0∞ := 1 / 3
  let b : ℝ≥0∞ := 2 / 3
  have ha_ne_top : a ≠ ⊤ := by finiteness
  have hb_ne_top : b ≠ ⊤ := by finiteness
  have ha_eq : a = ENNReal.ofReal (1 / 3) := by
    dsimp [a]; rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hb_eq : b = ENNReal.ofReal (2 / 3) := by
    dsimp [b]; rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hab : a + b = 1 := by
    rw [ha_eq, hb_eq, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let μ : Measure ℤ := a • Measure.dirac (-1 : ℤ) + b • Measure.dirac 1
  let f : ℤ → ℝ := fun x ↦ 1 + Real.exp ((x : ℝ) * Real.log (1 / 2))
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_twoDirac_int hab (-1) 1
  have hsupp : AddSubgroup.closure {x : ℤ | μ {x} ≠ 0} = ⊤ := by
    have h1_mem : (1 : ℤ) ∈ AddSubgroup.closure {x : ℤ | μ {x} ≠ 0} := by
      refine AddSubgroup.subset_closure ?_
      have hμ1 : μ {1} = b := by
        simp [μ, Measure.dirac_apply' _ (measurableSet_singleton (1 : ℤ))]
      change μ {1} ≠ 0
      rw [hμ1]
      norm_num [b]
    rw [eq_top_iff]
    intro n _
    simpa [zsmul_eq_mul] using AddSubgroup.zsmul_mem _ h1_mem n
  have hf_harm : IsGroupNonnegHarmonic μ f := by
    refine ⟨fun x ↦ by positivity, fun x₀ ↦ ?_⟩
    refine ⟨integrable_twoDirac_int ha_ne_top hb_ne_top (-1) 1 _, ?_⟩
    rw [integral_twoDirac_int ha_ne_top hb_ne_top (-1) 1]
    have ha_real : a.toReal = 1 / 3 := by rw [ha_eq, ENNReal.toReal_ofReal (by norm_num)]
    have hb_real : b.toReal = 2 / 3 := by rw [hb_eq, ENNReal.toReal_ofReal (by norm_num)]
    have hm1 : Real.exp ((((x₀ + (-1 : ℤ)) : ℤ) : ℝ) * Real.log (1 / 2)) =
        2 * Real.exp ((x₀ : ℝ) * Real.log (1 / 2)) := by
      push_cast
      rw [add_mul, Real.exp_add, neg_mul, one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
      ring
    have hp1 : Real.exp ((((x₀ + (1 : ℤ)) : ℤ) : ℝ) * Real.log (1 / 2)) =
        (1 / 2 : ℝ) * Real.exp ((x₀ : ℝ) * Real.log (1 / 2)) := by
      push_cast
      rw [add_mul, Real.exp_add, one_mul, Real.exp_log (by norm_num)]
      ring
    simp only [f, ha_real, hb_real, hm1, hp1]
    ring
  have hf_nonconst : ¬ ∃ c : ℝ, ∀ x : ℤ, f x = c := by
    rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    simp only [f, Int.cast_zero, zero_mul, Real.exp_zero, Int.cast_one, one_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)] at h0 h1
    linarith
  exact ⟨hμ_prob, hsupp, hf_harm, hf_nonconst,
    exists_measure_addHomHarmonicSet_eq_integral hsupp hf_harm⟩

/-- Sharpness counterexample showing the support-generation hypothesis `hsupp` cannot be dropped:
for `μ = (1 / 2) • δ_{-2} + (1 / 2) • δ_2` on `ℤ`, the subgroup generated by `{x | μ {x} ≠ 0}` is
not `⊤`, the strictly positive function `f x = if Even x then 1 else 2` is nonnegative `μ`-harmonic,
yet no measure `ν` on `ℤ → ℝ` concentrated on `MeasureTheory.addHomHarmonicSet μ` represents `f`.
-/
theorem positiveChoquetDeny_sharpness_evenSupport_int :
    let μ : Measure ℤ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-2 : ℤ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
    let f : ℤ → ℝ := fun x ↦ if Even x then (1 : ℝ) else 2
    IsProbabilityMeasure μ ∧
      AddSubgroup.closure {x : ℤ | μ {x} ≠ 0} ≠ ⊤ ∧
      (∀ x : ℤ, 0 < f x) ∧
      IsGroupNonnegHarmonic μ f ∧
      ¬ ∃ ν : Measure (ℤ → ℝ),
        ν (addHomHarmonicSet μ)ᶜ = 0 ∧
        ∀ x : ℤ, Integrable (fun L : ℤ → ℝ ↦ Real.exp (L x)) ν ∧
          f x = ∫ L : ℤ → ℝ, Real.exp (L x) ∂ν := by
  dsimp only
  let a : ℝ≥0∞ := 1 / 2
  have ha_ne_top : a ≠ ⊤ := by finiteness
  have ha_eq : a = ENNReal.ofReal (1 / 2) := by
    dsimp [a]; rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have haa : a + a = 1 := by
    rw [ha_eq, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let μ : Measure ℤ := a • Measure.dirac (-2 : ℤ) + a • Measure.dirac 2
  let f : ℤ → ℝ := fun x ↦ if Even x then (1 : ℝ) else 2
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_twoDirac_int haa (-2) 2
  have hsupp_ne : AddSubgroup.closure {x : ℤ | μ {x} ≠ 0} ≠ ⊤ := by
    let E : AddSubgroup ℤ :=
      { carrier := {x : ℤ | Even x}
        zero_mem' := ⟨0, rfl⟩
        add_mem' := fun hx hy ↦ hx.add hy
        neg_mem' := fun hx ↦ hx.neg }
    have hle : AddSubgroup.closure {x : ℤ | μ {x} ≠ 0} ≤ E := by
      refine (AddSubgroup.closure_le _).mpr fun x hx ↦ ?_
      by_cases hxm2 : x = -2
      · subst hxm2; exact ⟨-1, by norm_num⟩
      · by_cases hx2 : x = 2
        · subst hx2; exact ⟨1, by norm_num⟩
        · exfalso
          apply hx
          simp [μ, Measure.dirac_apply' _ (measurableSet_singleton x), hxm2, hx2]
    intro htop
    have h1 : (1 : ℤ) ∈ E := hle (htop ▸ AddSubgroup.mem_top 1)
    exact Int.not_even_one h1
  have hf_pos : ∀ x : ℤ, 0 < f x := fun x ↦ by
    dsimp [f]
    split_ifs <;> norm_num
  have hf_harm : IsGroupNonnegHarmonic μ f := by
    refine ⟨fun x ↦ (hf_pos x).le, fun x₀ ↦ ?_⟩
    refine ⟨integrable_twoDirac_int ha_ne_top ha_ne_top (-2) 2 _, ?_⟩
    rw [integral_twoDirac_int ha_ne_top ha_ne_top (-2) 2]
    have ha_real : a.toReal = 1 / 2 := by rw [ha_eq, ENNReal.toReal_ofReal (by norm_num)]
    have hm2 : Even (x₀ + (-2 : ℤ)) ↔ Even x₀ := by
      rw [Int.even_add]
      simp [show Even (-2 : ℤ) from ⟨-1, rfl⟩]
    have hp2 : Even (x₀ + (2 : ℤ)) ↔ Even x₀ := by
      rw [Int.even_add]
      simp [show Even (2 : ℤ) from ⟨1, rfl⟩]
    simp only [f, ha_real, hm2, hp2]
    split_ifs <;> norm_num
  refine ⟨hμ_prob, hsupp_ne, hf_pos, hf_harm, ?_⟩
  rintro ⟨ν, hsuppν, hfν⟩
  have hae_hom : ∀ᵐ L ∂ν, L ∈ addHomHarmonicSet μ := ae_iff.mpr hsuppν
  have hae_zero : (fun L : ℤ → ℝ ↦ Real.exp (L 0)) =ᵐ[ν] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hae_hom] with L hL
    have hadd := (mem_addHomHarmonicSet_iff μ L).mp hL |>.1
    have h0 : L 0 = 0 := by
      have h := hadd 0 0
      rw [add_zero] at h
      linarith
    rw [h0, Real.exp_zero]
  have hae_sq : (fun L : ℤ → ℝ ↦ Real.exp (L 1) ^ 2) =ᵐ[ν] fun L ↦ Real.exp (L 2) := by
    filter_upwards [hae_hom] with L hL
    have hadd := (mem_addHomHarmonicSet_iff μ L).mp hL |>.1
    have h2 : L 2 = L 1 + L 1 := by simpa using hadd 1 1
    rw [h2, Real.exp_add, sq]
  have h1_int : Integrable (fun _ : ℤ → ℝ ↦ (1 : ℝ)) ν :=
    (integrable_congr hae_zero).mp (hfν 0).1
  have h1_eq : ∫ _ : ℤ → ℝ, (1 : ℝ) ∂ν = 1 := by
    rw [← integral_congr_ae hae_zero, ← (hfν 0).2]
    simp
  have hsq_int : Integrable (fun L : ℤ → ℝ ↦ Real.exp (L 1) ^ 2) ν :=
    (integrable_congr hae_sq).mpr (hfν 2).1
  have hsq_eq : ∫ L : ℤ → ℝ, Real.exp (L 1) ^ 2 ∂ν = 1 := by
    rw [integral_congr_ae hae_sq, ← (hfν 2).2]
    simp [show Even (2 : ℤ) from ⟨1, rfl⟩]
  have hexp1_int : Integrable (fun L : ℤ → ℝ ↦ Real.exp (L 1)) ν := (hfν 1).1
  have hexp1_eq : ∫ L : ℤ → ℝ, Real.exp (L 1) ∂ν = 2 := by
    rw [← (hfν 1).2]
    simp [Int.not_even_one]
  have hquad_nonneg : 0 ≤ ∫ L : ℤ → ℝ, (Real.exp (L 1) - 2) ^ 2 ∂ν :=
    integral_nonneg fun L ↦ sq_nonneg _
  have hquad_fun : (fun L : ℤ → ℝ ↦ (Real.exp (L 1) - 2) ^ 2) =
      fun L ↦ (Real.exp (L 1) ^ 2 - 4 * Real.exp (L 1)) + 4 * (1 : ℝ) :=
    funext fun L ↦ by ring
  rw [hquad_fun,
    integral_add (f := fun L : ℤ → ℝ ↦ Real.exp (L 1) ^ 2 - 4 * Real.exp (L 1))
      (g := fun _ ↦ 4 * (1 : ℝ)) (hsq_int.sub (hexp1_int.const_mul 4)) (h1_int.const_mul 4),
    integral_sub (f := fun L : ℤ → ℝ ↦ Real.exp (L 1) ^ 2)
      (g := fun L : ℤ → ℝ ↦ 4 * Real.exp (L 1)) hsq_int (hexp1_int.const_mul 4),
    integral_const_mul, integral_const_mul, hsq_eq, hexp1_eq, h1_eq] at hquad_nonneg
  linarith

end Witnesses

end MeasureTheory
