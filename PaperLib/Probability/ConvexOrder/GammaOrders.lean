module

public import PaperLib.Probability.ConvexOrder.Increasing
public import PaperLib.Probability.Coupling.StochasticOrder

import PaperLib.Probability.ConvexOrder.PowerOrder
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Concave, Increasing Concave, Log-Concave, and Gamma Stochastic Orders

This module develops the concave (`IsConcaveOrder`), increasing concave
(`IsIncreasingConcaveOrder`), and log-concave density (`IsLogConcaveOrder`) stochastic orders on
`ℝ`, establishes their negation/reversal dualities, closure under additive convolution and real
scaling, half-line monotone-convex/antitone-concave test-function extensions, and integrated CDF
characterization on `[0, ∞)`, and proves the complete parametric hierarchy of stochastic orders
(likelihood-ratio, first-order, log-concave, convex, concave, increasing convex, and increasing
concave) for the Gamma family `gammaMeasure a b` (Müller & Stoyan, *Comparison Methods for
Stochastic Models and Risks*, 2002, Chapter 1 and Table 1.1, p. 62).

## Main declarations

* `ProbabilityTheory.IsConcaveOrder`, `ProbabilityTheory.isConcaveOrder_iff_convexOrder_symm`:
  concave stochastic order on `Measure ℝ` and exact order-reversal duality with `ConvexOrder`.
* `ProbabilityTheory.IsIncreasingConcaveOrder`,
  `ProbabilityTheory.isIncreasingConcaveOrder_iff_isIncreasingConvexOrder_map_neg`,
  `ProbabilityTheory.isIncreasingConcaveOrder_and_integral_eq_iff_isConcaveOrder`: increasing
  concave stochastic order, reflection duality with `IsIncreasingConvexOrder`, and equal-mean
  reduction to `IsConcaveOrder`.
* `ProbabilityTheory.HasFiniteFirstMoment.conv`, `ProbabilityTheory.IsIncreasingConvexOrder.conv`,
  `ProbabilityTheory.IsIncreasingConcaveOrder.conv`, `ProbabilityTheory.ConvexOrder.conv`,
  `ProbabilityTheory.IsConcaveOrder.conv`: closure under additive measure convolution and scaling.
* `ProbabilityTheory.IsIncreasingConvexOrder.integral_le_of_monotoneOn_convexOn_Ici`,
  `ProbabilityTheory.IsIncreasingConvexOrder.integral_ge_of_antitoneOn_concaveOn_Ici`,
  `ProbabilityTheory.isIncreasingConcaveOrder_iff_intervalIntegral_cdf_ge`: half-line test-function
  extension and integrated CDF characterization on `[0, ∞)`.
* `ProbabilityTheory.IsLogConcaveOrder`: Karlin's log-concave density ratio preorder on convex sets.
* `ProbabilityTheory.isLikelihoodRatioDominated_indicator_Ioi_gammaPDFReal`,
  `ProbabilityTheory.isStochasticallyDominated_gammaMeasure`,
  `ProbabilityTheory.isLogConcaveOrder_gammaPDFReal`, `ProbabilityTheory.convexOrder_gammaMeasure`,
  `ProbabilityTheory.isConcaveOrder_gammaMeasure`,
  `ProbabilityTheory.isIncreasingConvexOrder_gammaMeasure`,
  `ProbabilityTheory.isIncreasingConcaveOrder_gammaMeasure`: stochastic orders for Gamma laws and
  sharpness witnesses.
-/

public section

open MeasureTheory Filter Set Real
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory

/-! ### Part A: Concave, Increasing Concave, and Log-Concave Stochastic Orders -/

section ConcaveOrder

/-- Two Borel measures `μ` and `ν` on `ℝ` stand in the **concave stochastic order**
(`IsConcaveOrder μ ν`) if both have finite first moments and `∫ x, f x ∂μ ≤ ∫ y, f y ∂ν` holds for
every continuous concave function `f : ℝ → ℝ` integrable under both `μ` and `ν`. -/
def IsConcaveOrder (μ ν : Measure ℝ) : Prop :=
  HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
    ∀ f : ℝ → ℝ, ConcaveOn ℝ Set.univ f → Continuous f → Integrable f μ → Integrable f ν →
      ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν

lemma isConcaveOrder_def (μ ν : Measure ℝ) :
    IsConcaveOrder μ ν =
      (HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
        ∀ f : ℝ → ℝ, ConcaveOn ℝ Set.univ f → Continuous f → Integrable f μ → Integrable f ν →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν) := by rfl

@[simp, grind =]
lemma isConcaveOrder_iff {μ ν : Measure ℝ} :
    IsConcaveOrder μ ν ↔
      HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
        ∀ f : ℝ → ℝ, ConcaveOn ℝ Set.univ f → Continuous f → Integrable f μ → Integrable f ν →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by rfl

lemma IsConcaveOrder.hasFiniteFirstMoment_left {μ ν : Measure ℝ} (h : IsConcaveOrder μ ν) :
    HasFiniteFirstMoment μ := h.1

lemma IsConcaveOrder.hasFiniteFirstMoment_right {μ ν : Measure ℝ} (h : IsConcaveOrder μ ν) :
    HasFiniteFirstMoment ν := h.2.1

lemma IsConcaveOrder.integral_le {μ ν : Measure ℝ} (h : IsConcaveOrder μ ν) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ Set.univ f) (hfc : Continuous f)
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := h.2.2 f hf hfc hfμ hfν

/-- Concave stochastic order `IsConcaveOrder μ ν` is equivalent to reversed convex stochastic order
`ConvexOrder ν μ`. -/
theorem isConcaveOrder_iff_convexOrder_symm {μ ν : Measure ℝ} :
    IsConcaveOrder μ ν ↔ ConvexOrder ν μ := by
  rw [isConcaveOrder_iff, convexOrder_iff]
  refine ⟨fun ⟨hμ, hν, hle⟩ ↦ ⟨hν, hμ, fun f hf hfc hfν hfμ ↦ ?_⟩,
    fun ⟨hν, hμ, hle⟩ ↦ ⟨hμ, hν, fun f hf hfc hfμ hfν ↦ ?_⟩⟩
  · simpa only [Pi.neg_apply, integral_neg, neg_le_neg_iff] using
      hle (-f) hf.neg hfc.neg hfμ.neg hfν.neg
  · simpa only [Pi.neg_apply, integral_neg, neg_le_neg_iff] using
      hle (-f) hf.neg hfc.neg hfν.neg hfμ.neg

/-- Reflexivity of `ProbabilityTheory.IsConcaveOrder` on measures with finite first moment. -/
lemma IsConcaveOrder.refl {μ : Measure ℝ} (hμ : HasFiniteFirstMoment μ) :
    IsConcaveOrder μ μ :=
  isConcaveOrder_iff_convexOrder_symm.mpr (ConvexOrder.refl hμ)

/-- Transitivity of `ProbabilityTheory.IsConcaveOrder` on `ℝ`. -/
theorem IsConcaveOrder.trans {μ ν η : Measure ℝ}
    (h₁ : IsConcaveOrder μ ν) (h₂ : IsConcaveOrder ν η) :
    IsConcaveOrder μ η :=
  isConcaveOrder_iff_convexOrder_symm.mpr
    ((isConcaveOrder_iff_convexOrder_symm.mp h₂).trans
      (isConcaveOrder_iff_convexOrder_symm.mp h₁))

/-- Measures ordered by `ProbabilityTheory.IsConcaveOrder` have equal expectations. -/
theorem IsConcaveOrder.integral_id_eq {μ ν : Measure ℝ} (h : IsConcaveOrder μ ν) :
    ∫ x, x ∂μ = ∫ y, y ∂ν :=
  (isConcaveOrder_iff_convexOrder_symm.mp h).integral_id_eq.symm

end ConcaveOrder

section IncreasingConcaveOrder

/-- Two Borel measures `μ` and `ν` on `ℝ` stand in the **increasing concave stochastic order**
(`IsIncreasingConcaveOrder μ ν`) if both have finite first moments and `∫ x, f x ∂μ ≤ ∫ y, f y ∂ν`
holds for every monotone concave function `f : ℝ → ℝ` integrable under both `μ` and `ν`. -/
def IsIncreasingConcaveOrder (μ ν : Measure ℝ) : Prop :=
  HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
    ∀ f : ℝ → ℝ, Monotone f → ConcaveOn ℝ Set.univ f → Integrable f μ → Integrable f ν →
      ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν

lemma isIncreasingConcaveOrder_def (μ ν : Measure ℝ) :
    IsIncreasingConcaveOrder μ ν =
      (HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
        ∀ f : ℝ → ℝ, Monotone f → ConcaveOn ℝ Set.univ f → Integrable f μ → Integrable f ν →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν) := by rfl

@[simp, grind =]
lemma isIncreasingConcaveOrder_iff {μ ν : Measure ℝ} :
    IsIncreasingConcaveOrder μ ν ↔
      HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
        ∀ f : ℝ → ℝ, Monotone f → ConcaveOn ℝ Set.univ f → Integrable f μ → Integrable f ν →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by rfl

lemma IsIncreasingConcaveOrder.hasFiniteFirstMoment_left {μ ν : Measure ℝ}
    (h : IsIncreasingConcaveOrder μ ν) : HasFiniteFirstMoment μ := h.1

lemma IsIncreasingConcaveOrder.hasFiniteFirstMoment_right {μ ν : Measure ℝ}
    (h : IsIncreasingConcaveOrder μ ν) : HasFiniteFirstMoment ν := h.2.1

lemma IsIncreasingConcaveOrder.integral_le {μ ν : Measure ℝ}
    (h : IsIncreasingConcaveOrder μ ν) {f : ℝ → ℝ}
    (hf_mono : Monotone f) (hf_conc : ConcaveOn ℝ Set.univ f)
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := h.2.2 f hf_mono hf_conc hfμ hfν

private lemma map_neg_map_neg (μ : Measure ℝ) : (μ.map Neg.neg).map Neg.neg = μ := by
  rw [Measure.map_map measurable_neg measurable_neg,
    show (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id from funext neg_neg, Measure.map_id]

private lemma continuous_of_concaveOn_univ {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f) :
    Continuous f :=
  continuous_neg_iff.mp (continuousOn_univ.mp (hf.neg.continuousOn isOpen_univ))

private lemma convexOn_comp_const_mul {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ f (c * x)) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [smul_eq_mul]
    have hlin : c * (a * x + b * y) = a * (c * x) + b * (c * y) := by ring
    simpa only [smul_eq_mul, ← hlin] using hf.2 (mem_univ (c * x)) (mem_univ (c * y)) ha hb hab⟩

private lemma convexOn_comp_neg {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ Set.univ (fun x ↦ f (-x)) := by
  simpa only [neg_one_mul] using convexOn_comp_const_mul hf (-1)

/-- Pushforward under negation `x ↦ -x` preserves `ProbabilityTheory.HasFiniteFirstMoment` on `ℝ`.
-/
theorem HasFiniteFirstMoment.map_neg {μ : Measure ℝ} (hμ : HasFiniteFirstMoment μ) :
    HasFiniteFirstMoment (μ.map Neg.neg) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact hasFiniteFirstMoment_iff.mpr
    ⟨(Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance,
      (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).mpr
        hμ.integrable_id.neg⟩

private lemma integral_id_map_neg_eq {μ : Measure ℝ} :
    ∫ z, z ∂(μ.map Neg.neg) = -∫ x, x ∂μ := by
  rw [integral_map (f := fun z : ℝ ↦ z) measurable_neg.aemeasurable aestronglyMeasurable_id,
    integral_neg]

/-- **Reflection duality between increasing concave and increasing convex orders**:
`IsIncreasingConcaveOrder μ ν` holds if and only if
`IsIncreasingConvexOrder (ν.map Neg.neg) (μ.map Neg.neg)`. -/
theorem isIncreasingConcaveOrder_iff_isIncreasingConvexOrder_map_neg {μ ν : Measure ℝ} :
    IsIncreasingConcaveOrder μ ν ↔ IsIncreasingConvexOrder (ν.map Neg.neg) (μ.map Neg.neg) := by
  rw [isIncreasingConcaveOrder_iff, isIncreasingConvexOrder_iff]
  refine ⟨fun ⟨hμ, hν, hle⟩ ↦ ⟨hν.map_neg, hμ.map_neg, fun g hg_mono hg_conv hgν hgμ ↦ ?_⟩,
    fun ⟨hν, hμ, hle⟩ ↦ ⟨by simpa only [map_neg_map_neg] using hμ.map_neg,
      by simpa only [map_neg_map_neg] using hν.map_neg, fun f hf_mono hf_conc hfμ hfν ↦ ?_⟩⟩
  · have hgc : Continuous g := continuousOn_univ.mp (hg_conv.continuousOn isOpen_univ)
    let f : ℝ → ℝ := fun x ↦ -g (-x)
    have hf_mono : Monotone f := fun _ _ hxy ↦ neg_le_neg (hg_mono (neg_le_neg hxy))
    have hf_conc : ConcaveOn ℝ Set.univ f := (convexOn_comp_neg hg_conv).neg
    have hfμ : Integrable f μ :=
      ((integrable_map_measure hgc.aestronglyMeasurable measurable_neg.aemeasurable).mp hgμ).neg
    have hfν : Integrable f ν :=
      ((integrable_map_measure hgc.aestronglyMeasurable measurable_neg.aemeasurable).mp hgν).neg
    have h1 := hle f hf_mono hf_conc hfμ hfν
    rw [integral_map measurable_neg.aemeasurable hgc.aestronglyMeasurable,
      integral_map measurable_neg.aemeasurable hgc.aestronglyMeasurable]
    simpa only [f, integral_neg, neg_le_neg_iff] using h1
  · have hfc : Continuous f := continuous_of_concaveOn_univ hf_conc
    let g : ℝ → ℝ := fun x ↦ -f (-x)
    have hg_mono : Monotone g := fun _ _ hxy ↦ neg_le_neg (hf_mono (neg_le_neg hxy))
    have hg_conv : ConvexOn ℝ Set.univ g := convexOn_comp_neg hf_conc.neg
    have hgc : Continuous g := (hfc.comp continuous_neg).neg
    have hg_comp : g ∘ Neg.neg = -f := funext fun x ↦ by simp [g]
    have hgμ : Integrable g (μ.map Neg.neg) :=
      (integrable_map_measure hgc.aestronglyMeasurable measurable_neg.aemeasurable).mpr
        (hg_comp ▸ hfμ.neg)
    have hgν : Integrable g (ν.map Neg.neg) :=
      (integrable_map_measure hgc.aestronglyMeasurable measurable_neg.aemeasurable).mpr
        (hg_comp ▸ hfν.neg)
    have h1 := hle g hg_mono hg_conv hgν hgμ
    rw [integral_map measurable_neg.aemeasurable hgc.aestronglyMeasurable,
      integral_map measurable_neg.aemeasurable hgc.aestronglyMeasurable] at h1
    simpa only [g, neg_neg, integral_neg, neg_le_neg_iff] using h1

/-- Reflexivity of `ProbabilityTheory.IsIncreasingConcaveOrder`. -/
lemma IsIncreasingConcaveOrder.refl {μ : Measure ℝ} (hμ : HasFiniteFirstMoment μ) :
    IsIncreasingConcaveOrder μ μ := ⟨hμ, hμ, fun _ _ _ _ _ ↦ le_rfl⟩

/-- Transitivity of `ProbabilityTheory.IsIncreasingConcaveOrder`. -/
theorem IsIncreasingConcaveOrder.trans {μ ν η : Measure ℝ}
    (h₁ : IsIncreasingConcaveOrder μ ν) (h₂ : IsIncreasingConcaveOrder ν η) :
    IsIncreasingConcaveOrder μ η :=
  isIncreasingConcaveOrder_iff_isIncreasingConvexOrder_map_neg.mpr
    ((isIncreasingConcaveOrder_iff_isIncreasingConvexOrder_map_neg.mp h₂).trans
      (isIncreasingConcaveOrder_iff_isIncreasingConvexOrder_map_neg.mp h₁))

/-- Increasing concave order implies expectation dominance `∫ x, x ∂μ ≤ ∫ y, y ∂ν`. -/
theorem IsIncreasingConcaveOrder.integral_id_le {μ ν : Measure ℝ}
    (h : IsIncreasingConcaveOrder μ ν) : ∫ x, x ∂μ ≤ ∫ y, y ∂ν :=
  h.integral_le monotone_id (concaveOn_id convex_univ)
    h.hasFiniteFirstMoment_left.integrable_id h.hasFiniteFirstMoment_right.integrable_id

/-- First-order stochastic dominance between measures with finite first moments implies increasing
concave stochastic order. -/
theorem IsStochasticallyDominated.isIncreasingConcaveOrder {μ ν : Measure ℝ}
    (h : IsStochasticallyDominated μ ν) (hμ : HasFiniteFirstMoment μ)
    (hν : HasFiniteFirstMoment ν) : IsIncreasingConcaveOrder μ ν := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact ⟨hμ, hν, fun _ hf_mono _ hfμ hfν ↦
    h.integral_le_of_monotone hf_mono hf_mono.measurable hfμ hfν⟩

/-- Concave stochastic order implies increasing concave stochastic order on `ℝ`. -/
theorem IsConcaveOrder.isIncreasingConcaveOrder {μ ν : Measure ℝ} (h : IsConcaveOrder μ ν) :
    IsIncreasingConcaveOrder μ ν :=
  ⟨h.hasFiniteFirstMoment_left, h.hasFiniteFirstMoment_right, fun _ _ hf_conc hfμ hfν ↦
    h.integral_le hf_conc (continuous_of_concaveOn_univ hf_conc) hfμ hfν⟩

private lemma convexOrder_map_neg {μ ν : Measure ℝ} (h : ConvexOrder μ ν) :
    ConvexOrder (μ.map Neg.neg) (ν.map Neg.neg) := by
  refine convexOrder_iff.mpr ⟨h.hasFiniteFirstMoment_left.map_neg,
    h.hasFiniteFirstMoment_right.map_neg, fun f hf hfc hfμ hfν ↦ ?_⟩
  rw [integral_map measurable_neg.aemeasurable hfc.aestronglyMeasurable,
    integral_map measurable_neg.aemeasurable hfc.aestronglyMeasurable]
  exact h.integral_le (convexOn_comp_neg hf) (hfc.comp continuous_neg)
    ((integrable_map_measure hfc.aestronglyMeasurable measurable_neg.aemeasurable).mp hfμ)
    ((integrable_map_measure hfc.aestronglyMeasurable measurable_neg.aemeasurable).mp hfν)

/-- Increasing concave stochastic order together with equal expectations is equivalent to
`IsConcaveOrder` on `ℝ`. -/
theorem isIncreasingConcaveOrder_and_integral_eq_iff_isConcaveOrder {μ ν : Measure ℝ} :
    (IsIncreasingConcaveOrder μ ν ∧ ∫ x, x ∂μ = ∫ y, y ∂ν) ↔ IsConcaveOrder μ ν := by
  refine ⟨fun ⟨hicv, hmean⟩ ↦ ?_, fun h ↦ ⟨h.isIncreasingConcaveOrder, h.integral_id_eq⟩⟩
  have hicx := isIncreasingConcaveOrder_iff_isIncreasingConvexOrder_map_neg.mp hicv
  have hmean_neg : ∫ z, z ∂(ν.map Neg.neg) = ∫ z, z ∂(μ.map Neg.neg) := by
    rw [integral_id_map_neg_eq, integral_id_map_neg_eq, hmean]
  have hcx_neg := isIncreasingConvexOrder_and_integral_eq_iff_convexOrder.mp ⟨hicx, hmean_neg⟩
  refine isConcaveOrder_iff_convexOrder_symm.mpr ?_
  simpa only [map_neg_map_neg] using convexOrder_map_neg hcx_neg

end IncreasingConcaveOrder

/-! ### Scaling, Convolution Closure, Half-Line Extension, and Integrated CDF Duality -/

section ClosureAndHalfLine

/-- Pushforward along scalar multiplication `x ↦ c * x` preserves
`ProbabilityTheory.HasFiniteFirstMoment` on `ℝ`. -/
theorem HasFiniteFirstMoment.map_const_mul {μ : Measure ℝ} (hμ : HasFiniteFirstMoment μ) (c : ℝ) :
    HasFiniteFirstMoment (μ.map (c * ·)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  exact hasFiniteFirstMoment_iff.mpr
    ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance,
      (integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).mpr
        (hμ.integrable_id.const_mul c)⟩

/-- Scalar multiplication `x ↦ c * x` preserves `ProbabilityTheory.ConvexOrder` on `ℝ` for every
`c : ℝ`. -/
theorem ConvexOrder.map_const_mul {μ ν : Measure ℝ} (h : ConvexOrder μ ν) (c : ℝ) :
    ConvexOrder (μ.map (c * ·)) (ν.map (c * ·)) := by
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  refine convexOrder_iff.mpr ⟨h.hasFiniteFirstMoment_left.map_const_mul c,
    h.hasFiniteFirstMoment_right.map_const_mul c, fun f hf hfc hfμ hfν ↦ ?_⟩
  rw [integral_map hm.aemeasurable hfc.aestronglyMeasurable,
    integral_map hm.aemeasurable hfc.aestronglyMeasurable]
  exact h.integral_le (convexOn_comp_const_mul hf c) (hfc.comp (continuous_const.mul continuous_id))
    ((integrable_map_measure hfc.aestronglyMeasurable hm.aemeasurable).mp hfμ)
    ((integrable_map_measure hfc.aestronglyMeasurable hm.aemeasurable).mp hfν)

/-- Scalar multiplication `x ↦ c * x` preserves `ProbabilityTheory.IsConcaveOrder` on `ℝ` for every
`c : ℝ`. -/
theorem IsConcaveOrder.map_const_mul {μ ν : Measure ℝ} (h : IsConcaveOrder μ ν) (c : ℝ) :
    IsConcaveOrder (μ.map (c * ·)) (ν.map (c * ·)) :=
  isConcaveOrder_iff_convexOrder_symm.mpr
    ((isConcaveOrder_iff_convexOrder_symm.mp h).map_const_mul c)

/-- Nonnegative scalar multiplication `x ↦ c * x` (`0 ≤ c`) preserves
`ProbabilityTheory.IsIncreasingConvexOrder` on `ℝ`. -/
theorem IsIncreasingConvexOrder.map_const_mul {μ ν : Measure ℝ}
    (h : IsIncreasingConvexOrder μ ν) {c : ℝ} (hc : 0 ≤ c) :
    IsIncreasingConvexOrder (μ.map (c * ·)) (ν.map (c * ·)) := by
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  refine isIncreasingConvexOrder_iff.mpr ⟨h.hasFiniteFirstMoment_left.map_const_mul c,
    h.hasFiniteFirstMoment_right.map_const_mul c, fun f hf_mono hf_conv hfμ hfν ↦ ?_⟩
  have hfc : Continuous f := continuousOn_univ.mp (hf_conv.continuousOn isOpen_univ)
  rw [integral_map hm.aemeasurable hfc.aestronglyMeasurable,
    integral_map hm.aemeasurable hfc.aestronglyMeasurable]
  exact h.integral_le (fun _ _ hxy ↦ hf_mono (mul_le_mul_of_nonneg_left hxy hc))
    (convexOn_comp_const_mul hf_conv c)
    ((integrable_map_measure hfc.aestronglyMeasurable hm.aemeasurable).mp hfμ)
    ((integrable_map_measure hfc.aestronglyMeasurable hm.aemeasurable).mp hfν)

/-- Nonnegative scalar multiplication `x ↦ c * x` (`0 ≤ c`) preserves
`ProbabilityTheory.IsIncreasingConcaveOrder` on `ℝ`. -/
theorem IsIncreasingConcaveOrder.map_const_mul {μ ν : Measure ℝ}
    (h : IsIncreasingConcaveOrder μ ν) {c : ℝ} (hc : 0 ≤ c) :
    IsIncreasingConcaveOrder (μ.map (c * ·)) (ν.map (c * ·)) := by
  have hcomm (ξ : Measure ℝ) : (ξ.map (c * ·)).map Neg.neg = (ξ.map Neg.neg).map (c * ·) := by
    rw [Measure.map_map measurable_neg (measurable_const_mul c),
      Measure.map_map (measurable_const_mul c) measurable_neg,
      show (Neg.neg ∘ (c * ·) : ℝ → ℝ) = (c * ·) ∘ Neg.neg from funext fun x ↦ by simp [mul_neg]]
  rw [isIncreasingConcaveOrder_iff_isIncreasingConvexOrder_map_neg, hcomm μ, hcomm ν]
  exact (isIncreasingConcaveOrder_iff_isIncreasingConvexOrder_map_neg.mp h).map_const_mul hc

/-- Additive convolution `μ ∗ ν` of two measures on `ℝ` with finite first moments again has a
finite first moment. -/
theorem HasFiniteFirstMoment.conv {μ ν : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν) :
    HasFiniteFirstMoment (μ ∗ ν) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hfst : Integrable (fun p : ℝ × ℝ ↦ p.1) (μ.prod ν) :=
    (measurePreserving_fst (μ := μ) (ν := ν)).integrable_comp_of_integrable hμ.integrable_id
  have hsnd : Integrable (fun p : ℝ × ℝ ↦ p.2) (μ.prod ν) :=
    (measurePreserving_snd (μ := μ) (ν := ν)).integrable_comp_of_integrable hν.integrable_id
  exact hasFiniteFirstMoment_iff.mpr ⟨inferInstance,
    (integrable_map_measure aestronglyMeasurable_id measurable_add.aemeasurable).mpr
      (hfst.add hsnd)⟩

/-- The expectation of a convolution `μ ∗ ν` of two measures with finite first moments equals the
sum of their expectations. -/
theorem integral_id_conv {μ ν : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν) :
    ∫ z, z ∂(μ ∗ ν) = (∫ x, x ∂μ) + (∫ y, y ∂ν) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hid : Integrable (fun z : ℝ ↦ z) (μ ∗ ν) := (hμ.conv hν).integrable_id
  rw [integral_conv hid]
  have hinner (x : ℝ) : ∫ y, (x + y) ∂ν = x + ∫ y, y ∂ν := by
    have hν' : Integrable (fun y : ℝ ↦ y) ν := hν.integrable_id
    rw [integral_add (integrable_const x) hν', integral_const, probReal_univ, one_smul]
  simp_rw [hinner]
  have hμ' : Integrable (fun x : ℝ ↦ x) μ := hμ.integrable_id
  rw [integral_add hμ' (integrable_const _), integral_const, probReal_univ, one_smul]

private lemma isIncreasingConvexOrder_conv_right {μ₁ ν₁ η : Measure ℝ}
    (h₁ : IsIncreasingConvexOrder μ₁ ν₁) (hη : HasFiniteFirstMoment η) :
    IsIncreasingConvexOrder (μ₁ ∗ η) (ν₁ ∗ η) := by
  have : IsProbabilityMeasure μ₁ := h₁.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν₁ := h₁.hasFiniteFirstMoment_right.isProbabilityMeasure
  have : IsProbabilityMeasure η := hη.isProbabilityMeasure
  have hμ_conv := h₁.hasFiniteFirstMoment_left.conv hη
  have hν_conv := h₁.hasFiniteFirstMoment_right.conv hη
  have : IsProbabilityMeasure (μ₁ ∗ η) := hμ_conv.isProbabilityMeasure
  have : IsProbabilityMeasure (ν₁ ∗ η) := hν_conv.isProbabilityMeasure
  refine ((tfae_isIncreasingConvexOrder_real hμ_conv.integrable_id hν_conv.integrable_id).out
    2 1).mp fun K f hf_mono hf_conv hlip ↦ ?_
  have hf_μ : Integrable f (η ∗ μ₁) :=
    integrable_of_lipschitzWith_of_integrable_id
      (hη.conv h₁.hasFiniteFirstMoment_left).integrable_id hlip
  have hf_ν : Integrable f (η ∗ ν₁) :=
    integrable_of_lipschitzWith_of_integrable_id
      (hη.conv h₁.hasFiniteFirstMoment_right).integrable_id hlip
  rw [Measure.conv_comm μ₁ η, Measure.conv_comm ν₁ η, integral_conv hf_μ, integral_conv hf_ν]
  have hf_prod_μ : Integrable (fun p : ℝ × ℝ ↦ f (p.1 + p.2)) (η.prod μ₁) :=
    (integrable_map_measure hlip.continuous.aestronglyMeasurable measurable_add.aemeasurable).mp
      hf_μ
  have hf_prod_ν : Integrable (fun p : ℝ × ℝ ↦ f (p.1 + p.2)) (η.prod ν₁) :=
    (integrable_map_measure hlip.continuous.aestronglyMeasurable measurable_add.aemeasurable).mp
      hf_ν
  refine integral_mono hf_prod_μ.integral_prod_left hf_prod_ν.integral_prod_left fun y ↦ ?_
  have hy_lip : LipschitzWith K (fun x ↦ f (y + x)) :=
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      simpa only [Real.dist_eq, add_sub_add_left_eq_sub] using hlip.dist_le_mul (y + x₁) (y + x₂)
  have hy_conv : ConvexOn ℝ Set.univ (fun x ↦ f (y + x)) :=
    ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      have hlin : y + (a * x₁ + b * x₂) = a * (y + x₁) + b * (y + x₂) := by
        have hb' : b = 1 - a := by linarith
        subst hb'; ring
      simpa only [smul_eq_mul, ← hlin] using
        hf_conv.2 (mem_univ (y + x₁)) (mem_univ (y + x₂)) ha hb hab⟩
  exact h₁.integral_le (fun _ _ hxy ↦ hf_mono (add_le_add_right hxy y)) hy_conv
    (integrable_of_lipschitzWith_of_integrable_id h₁.hasFiniteFirstMoment_left.integrable_id hy_lip)
    (integrable_of_lipschitzWith_of_integrable_id h₁.hasFiniteFirstMoment_right.integrable_id
      hy_lip)

/-- Additive convolution preserves `ProbabilityTheory.IsIncreasingConvexOrder` in both arguments. -/
theorem IsIncreasingConvexOrder.conv {μ₁ ν₁ μ₂ ν₂ : Measure ℝ}
    (h₁ : IsIncreasingConvexOrder μ₁ ν₁) (h₂ : IsIncreasingConvexOrder μ₂ ν₂) :
    IsIncreasingConvexOrder (μ₁ ∗ μ₂) (ν₁ ∗ ν₂) := by
  have : IsProbabilityMeasure ν₁ := h₁.hasFiniteFirstMoment_right.isProbabilityMeasure
  have : IsProbabilityMeasure μ₂ := h₂.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν₂ := h₂.hasFiniteFirstMoment_right.isProbabilityMeasure
  refine (isIncreasingConvexOrder_conv_right h₁ h₂.hasFiniteFirstMoment_left).trans ?_
  rw [Measure.conv_comm ν₁ μ₂, Measure.conv_comm ν₁ ν₂]
  exact isIncreasingConvexOrder_conv_right h₂ h₁.hasFiniteFirstMoment_right

private lemma map_neg_conv (μ ν : Measure ℝ) [SFinite ν] :
    (μ ∗ ν).map Neg.neg = (μ.map Neg.neg) ∗ (ν.map Neg.neg) := by
  have h := Measure.map_conv_continuousLinearMap (μ := μ) (ν := ν) (-ContinuousLinearMap.id ℝ ℝ)
  have hcoe : (⇑(-ContinuousLinearMap.id ℝ ℝ) : ℝ → ℝ) = Neg.neg := funext fun _ ↦ rfl
  rwa [hcoe] at h

/-- Additive convolution preserves `ProbabilityTheory.IsIncreasingConcaveOrder` in both arguments.
-/
theorem IsIncreasingConcaveOrder.conv {μ₁ ν₁ μ₂ ν₂ : Measure ℝ}
    (h₁ : IsIncreasingConcaveOrder μ₁ ν₁) (h₂ : IsIncreasingConcaveOrder μ₂ ν₂) :
    IsIncreasingConcaveOrder (μ₁ ∗ μ₂) (ν₁ ∗ ν₂) := by
  have : IsProbabilityMeasure μ₂ := h₂.hasFiniteFirstMoment_left.isProbabilityMeasure
  have : IsProbabilityMeasure ν₂ := h₂.hasFiniteFirstMoment_right.isProbabilityMeasure
  rw [isIncreasingConcaveOrder_iff_isIncreasingConvexOrder_map_neg, map_neg_conv, map_neg_conv]
  exact (isIncreasingConcaveOrder_iff_isIncreasingConvexOrder_map_neg.mp h₁).conv
    (isIncreasingConcaveOrder_iff_isIncreasingConvexOrder_map_neg.mp h₂)

/-- Additive convolution preserves `ProbabilityTheory.ConvexOrder` on `ℝ` in both arguments. -/
theorem ConvexOrder.conv {μ₁ ν₁ μ₂ ν₂ : Measure ℝ}
    (h₁ : ConvexOrder μ₁ ν₁) (h₂ : ConvexOrder μ₂ ν₂) :
    ConvexOrder (μ₁ ∗ μ₂) (ν₁ ∗ ν₂) := by
  refine isIncreasingConvexOrder_and_integral_eq_iff_convexOrder.mp
    ⟨h₁.isIncreasingConvexOrder.conv h₂.isIncreasingConvexOrder, ?_⟩
  rw [integral_id_conv h₁.hasFiniteFirstMoment_left h₂.hasFiniteFirstMoment_left,
    integral_id_conv h₁.hasFiniteFirstMoment_right h₂.hasFiniteFirstMoment_right,
    h₁.integral_id_eq, h₂.integral_id_eq]

/-- Additive convolution preserves `ProbabilityTheory.IsConcaveOrder` on `ℝ` in both arguments. -/
theorem IsConcaveOrder.conv {μ₁ ν₁ μ₂ ν₂ : Measure ℝ}
    (h₁ : IsConcaveOrder μ₁ ν₁) (h₂ : IsConcaveOrder μ₂ ν₂) :
    IsConcaveOrder (μ₁ ∗ μ₂) (ν₁ ∗ ν₂) :=
  isConcaveOrder_iff_convexOrder_symm.mpr
    ((isConcaveOrder_iff_convexOrder_symm.mp h₁).conv
      (isConcaveOrder_iff_convexOrder_symm.mp h₂))

private lemma ae_nonneg_of_Iio_zero {ξ : Measure ℝ} (hξ : ξ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂ξ, 0 ≤ x := by
  rw [ae_iff]; convert hξ using 2; ext x; simp

/-- **Half-line monotone-convex test-function extension**: if `IsIncreasingConvexOrder μ ν` holds
between Borel measures supported on `[0, ∞)` (`μ (Set.Iio 0) = 0`, `ν (Set.Iio 0) = 0`), then
`∫ x, f x ∂μ ≤ ∫ y, f y ∂ν` holds for every `f : ℝ → ℝ` that is monotone and convex on
`Set.Ici 0` and integrable under both `μ` and `ν`. -/
theorem IsIncreasingConvexOrder.integral_le_of_monotoneOn_convexOn_Ici {μ ν : Measure ℝ}
    (h : IsIncreasingConvexOrder μ ν) (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ici 0)) (hf_conv : ConvexOn ℝ (Set.Ici 0) f)
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by
  let g : ℝ → ℝ := fun x ↦ f (max x 0)
  have hg_mono : Monotone g := fun x y hxy ↦
    hf_mono (le_max_right x 0) (le_max_right y 0) (max_le_max_right 0 hxy)
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [g, smul_eq_mul]
    have hmax_le : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 :=
      max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left x 0) ha)
        (mul_le_mul_of_nonneg_left (le_max_left y 0) hb))
        (add_nonneg (mul_nonneg ha (le_max_right x 0)) (mul_nonneg hb (le_max_right y 0)))
    have h1 := hf_mono (le_max_right (a * x + b * y) 0)
      ((le_max_right (a * x + b * y) 0).trans hmax_le) hmax_le
    have h2 := hf_conv.2 (le_max_right x 0) (le_max_right y 0) ha hb hab
    simp only [smul_eq_mul] at h2
    exact h1.trans h2
  have hae_μ : f =ᵐ[μ] g :=
    (ae_nonneg_of_Iio_zero hμ0).mono fun x hx ↦ by dsimp only [g]; rw [max_eq_left hx]
  have hae_ν : f =ᵐ[ν] g :=
    (ae_nonneg_of_Iio_zero hν0).mono fun y hy ↦ by dsimp only [g]; rw [max_eq_left hy]
  rw [integral_congr_ae hae_μ, integral_congr_ae hae_ν]
  exact h.integral_le hg_mono hg_conv (hfμ.congr hae_μ) (hfν.congr hae_ν)

/-- **Half-line antitone-concave test-function reversal**: if `IsIncreasingConvexOrder μ ν` holds
between Borel measures supported on `[0, ∞)`, then `∫ y, g y ∂ν ≤ ∫ x, g x ∂μ` holds for every
`g : ℝ → ℝ` that is antitone and concave on `Set.Ici 0` and integrable under both `μ` and `ν`. -/
theorem IsIncreasingConvexOrder.integral_ge_of_antitoneOn_concaveOn_Ici {μ ν : Measure ℝ}
    (h : IsIncreasingConvexOrder μ ν) (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0)
    {g : ℝ → ℝ} (hg_anti : AntitoneOn g (Set.Ici 0)) (hg_conc : ConcaveOn ℝ (Set.Ici 0) g)
    (hgμ : Integrable g μ) (hgν : Integrable g ν) :
    ∫ y, g y ∂ν ≤ ∫ x, g x ∂μ := by
  simpa only [Pi.neg_apply, integral_neg, neg_le_neg_iff] using
    h.integral_le_of_monotoneOn_convexOn_Ici hμ0 hν0 hg_anti.neg hg_conc.neg hgμ.neg hgν.neg

/-- For a Borel measure `ξ` on `ℝ` supported on `[0, ∞)` (`ξ (Set.Iio 0) = 0`), the call-option
price transform of `ξ.map Neg.neg` vanishes at every nonnegative strike `z ≥ 0`. -/
theorem callPriceMeasure_map_neg_of_nonneg {ξ : Measure ℝ} (hξ0 : ξ (Set.Iio 0) = 0)
    {z : ℝ} (hz : 0 ≤ z) : callPriceMeasure (ξ.map Neg.neg) z = 0 := by
  rw [callPriceMeasure_apply,
    integral_map measurable_neg.aemeasurable
      (lipschitzWith_one_callPayoff_right z).continuous.aestronglyMeasurable]
  exact integral_eq_zero_of_ae ((ae_nonneg_of_Iio_zero hξ0).mono fun y hy ↦
    callPayoff_of_le (by linarith))

/-- For a Borel probability measure `ξ` on `ℝ` supported on `[0, ∞)` (`ξ (Set.Iio 0) = 0`), the
call-option price transform of `ξ.map Neg.neg` at strike `-x` (`x ≥ 0`) equals the integrated CDF
`∫ u in (0 : ℝ)..x, cdf ξ u`. -/
theorem callPriceMeasure_map_neg_neg_eq_intervalIntegral_cdf {ξ : Measure ℝ}
    [IsProbabilityMeasure ξ] (hξ0 : ξ (Set.Iio 0) = 0) {x : ℝ} (hx : 0 ≤ x) :
    callPriceMeasure (ξ.map Neg.neg) (-x) = ∫ u in (0 : ℝ)..x, cdf ξ u := by
  let μ_Ioc : Measure ℝ := volume.restrict (Set.Ioc 0 x)
  have : IsFiniteMeasure μ_Ioc := ⟨by simp [μ_Ioc]⟩
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  let φ : ℝ → ℝ → ℝ := fun u y ↦ (Set.Iic u).indicator 1 y
  have hφ_eq : Function.uncurry φ = S.indicator 1 :=
    funext fun ⟨u, y⟩ ↦ by by_cases h : y ≤ u <;> simp [φ, S, h]
  have hφ_meas : Measurable (Function.uncurry φ) := hφ_eq ▸ measurable_const.indicator hS
  have hφ_int : Integrable (Function.uncurry φ) (μ_Ioc.prod ξ) :=
    (integrable_const (1 : ℝ)).mono' hφ_meas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [hφ_eq]; by_cases hp : p ∈ S <;> simp [hp])
  have hswap := integral_integral_swap hφ_int
  have hlhs : ∫ u, (∫ y, φ u y ∂ξ) ∂μ_Ioc = ∫ u in (0 : ℝ)..x, cdf ξ u := by
    rw [intervalIntegral.integral_of_le hx]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by
      change ∫ y, (Set.Iic u).indicator (1 : ℝ → ℝ) y ∂ξ = cdf ξ u
      rw [integral_indicator_one measurableSet_Iic, cdf_eq_real])
  have hrhs : ∫ y, (∫ u, φ u y ∂μ_Ioc) ∂ξ = callPriceMeasure (ξ.map Neg.neg) (-x) := by
    rw [callPriceMeasure_apply,
      integral_map measurable_neg.aemeasurable
        (lipschitzWith_one_callPayoff_right (-x)).continuous.aestronglyMeasurable]
    refine integral_congr_ae ((ae_nonneg_of_Iio_zero hξ0).mono fun y hy ↦ ?_)
    dsimp only
    have hslice : (fun u : ℝ ↦ φ u y) = (Set.Ici y).indicator 1 :=
      funext fun u ↦ by by_cases h : y ≤ u <;> simp [φ, h]
    have heval : ∫ u, φ u y ∂μ_Ioc = max (x - y) 0 := by
      rw [hslice, integral_indicator_one measurableSet_Ici]
      simp only [measureReal_def, μ_Ioc, Measure.restrict_apply measurableSet_Ici]
      rw [Set.inter_comm (Set.Ici y) (Set.Ioc 0 x), ← measureReal_def]
      rcases eq_or_lt_of_le hy with rfl | hy_pos
      · have hinter : Set.Ioc 0 x ∩ Set.Ici 0 = Set.Ioc 0 x :=
          Set.inter_eq_left.mpr fun _ hu ↦ hu.1.le
        rw [hinter, Real.volume_real_Ioc_of_le hx, sub_zero, max_eq_left hx]
      · rcases le_or_gt y x with hyx | hxy
        · have hinter : Set.Ioc 0 x ∩ Set.Ici y = Set.Icc y x := by
            ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
            exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hy_pos.trans_le h.1, h.2⟩, h.1⟩⟩
          rw [hinter, Real.volume_real_Icc_of_le hyx, max_eq_left (sub_nonneg.mpr hyx)]
        · have hinter : Set.Ioc 0 x ∩ Set.Ici y = ∅ :=
            Set.eq_empty_of_forall_notMem fun u hu ↦ by
              simp only [mem_inter_iff, mem_Ioc, mem_Ici] at hu; linarith
          rw [hinter, measureReal_empty, max_eq_right (sub_nonpos.mpr hxy.le)]
    rw [heval, callPayoff_apply, show -y - -x = x - y by ring]
  exact (hrhs.symm.trans hswap.symm).trans hlhs

/-- **Integrated CDF characterization of `IsIncreasingConcaveOrder` on `[0, ∞)`**: for Borel
measures `μ` and `ν` on `ℝ` with finite first moments supported on `[0, ∞)`
(`μ (Set.Iio 0) = 0`, `ν (Set.Iio 0) = 0`), `IsIncreasingConcaveOrder μ ν` holds if and only if
`∫ u in (0 : ℝ)..x, cdf ν u ≤ ∫ u in (0 : ℝ)..x, cdf μ u` for all `x ≥ 0`. -/
theorem isIncreasingConcaveOrder_iff_intervalIntegral_cdf_ge {μ ν : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hμ0 : μ (Set.Iio 0) = 0) (hν0 : ν (Set.Iio 0) = 0) :
    IsIncreasingConcaveOrder μ ν ↔
      ∀ x : ℝ, 0 ≤ x → ∫ u in (0 : ℝ)..x, cdf ν u ≤ ∫ u in (0 : ℝ)..x, cdf μ u := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hμ_neg := hμ.map_neg
  have hν_neg := hν.map_neg
  have : IsProbabilityMeasure (μ.map Neg.neg) := hμ_neg.isProbabilityMeasure
  have : IsProbabilityMeasure (ν.map Neg.neg) := hν_neg.isProbabilityMeasure
  have htfae := (tfae_isIncreasingConvexOrder_real hν_neg.integrable_id hμ_neg.integrable_id).out
    1 3
  rw [isIncreasingConcaveOrder_iff_isIncreasingConvexOrder_map_neg, htfae]
  refine ⟨fun hcall x hx ↦ ?_, fun hcdf z ↦ ?_⟩
  · rw [← callPriceMeasure_map_neg_neg_eq_intervalIntegral_cdf hν0 hx,
      ← callPriceMeasure_map_neg_neg_eq_intervalIntegral_cdf hμ0 hx]
    exact hcall (-x)
  · rcases le_or_gt 0 z with hz | hz
    · rw [callPriceMeasure_map_neg_of_nonneg hν0 hz, callPriceMeasure_map_neg_of_nonneg hμ0 hz]
    · have hnz : 0 ≤ -z := by linarith
      simpa only [neg_neg, ← callPriceMeasure_map_neg_neg_eq_intervalIntegral_cdf hν0 hnz,
        ← callPriceMeasure_map_neg_neg_eq_intervalIntegral_cdf hμ0 hnz] using hcdf (-z) hnz

end ClosureAndHalfLine

section LogConcaveOrder

/-- Function `f : ℝ → ℝ` precedes `g : ℝ → ℝ` in the **log-concave density order** on `S : Set ℝ`
(`IsLogConcaveOrder f g S`) if `S` is convex, `f` and `g` are strictly positive on `S`, and
`x ↦ Real.log (f x / g x)` is concave on `S` (Müller & Stoyan 2002, p. 62). -/
def IsLogConcaveOrder (f g : ℝ → ℝ) (S : Set ℝ) : Prop :=
  Convex ℝ S ∧ (∀ x ∈ S, 0 < f x) ∧ (∀ x ∈ S, 0 < g x) ∧
    ConcaveOn ℝ S (fun x ↦ Real.log (f x / g x))

lemma isLogConcaveOrder_def (f g : ℝ → ℝ) (S : Set ℝ) :
    IsLogConcaveOrder f g S =
      (Convex ℝ S ∧ (∀ x ∈ S, 0 < f x) ∧ (∀ x ∈ S, 0 < g x) ∧
        ConcaveOn ℝ S (fun x ↦ Real.log (f x / g x))) := by rfl

@[simp, grind =]
lemma isLogConcaveOrder_iff {f g : ℝ → ℝ} {S : Set ℝ} :
    IsLogConcaveOrder f g S ↔
      Convex ℝ S ∧ (∀ x ∈ S, 0 < f x) ∧ (∀ x ∈ S, 0 < g x) ∧
        ConcaveOn ℝ S (fun x ↦ Real.log (f x / g x)) := by rfl

lemma IsLogConcaveOrder.convex {f g : ℝ → ℝ} {S : Set ℝ} (h : IsLogConcaveOrder f g S) :
    Convex ℝ S := h.1

lemma IsLogConcaveOrder.pos_left {f g : ℝ → ℝ} {S : Set ℝ} (h : IsLogConcaveOrder f g S)
    {x : ℝ} (hx : x ∈ S) : 0 < f x := h.2.1 x hx

lemma IsLogConcaveOrder.pos_right {f g : ℝ → ℝ} {S : Set ℝ} (h : IsLogConcaveOrder f g S)
    {x : ℝ} (hx : x ∈ S) : 0 < g x := h.2.2.1 x hx

lemma IsLogConcaveOrder.concaveOn_log_div {f g : ℝ → ℝ} {S : Set ℝ} (h : IsLogConcaveOrder f g S) :
    ConcaveOn ℝ S (fun x ↦ Real.log (f x / g x)) := h.2.2.2

/-- Reflexivity of `ProbabilityTheory.IsLogConcaveOrder` on functions strictly positive on a convex
set `S`. -/
lemma IsLogConcaveOrder.refl {f : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (hf : ∀ x ∈ S, 0 < f x) : IsLogConcaveOrder f f S := by
  refine ⟨hS, hf, hf, (concaveOn_const 0 hS).congr fun x hx ↦ ?_⟩
  rw [div_self (hf x hx).ne', Real.log_one]

/-- Transitivity of `ProbabilityTheory.IsLogConcaveOrder` on `S`. -/
theorem IsLogConcaveOrder.trans {f g h : ℝ → ℝ} {S : Set ℝ}
    (h₁ : IsLogConcaveOrder f g S) (h₂ : IsLogConcaveOrder g h S) :
    IsLogConcaveOrder f h S := by
  refine ⟨h₁.convex, h₁.2.1, h₂.2.2.1,
    (h₁.concaveOn_log_div.add h₂.concaveOn_log_div).congr fun x hx ↦ ?_⟩
  have hf := h₁.pos_left hx; have hg := h₁.pos_right hx; have hh := h₂.pos_right hx
  rw [Pi.add_apply, ← Real.log_mul (div_pos hf hg).ne' (div_pos hg hh).ne',
    div_mul_div_cancel₀ hg.ne']

end LogConcaveOrder

/-! ### Part B: Gamma Distribution Stochastic Orders -/

section GammaStochasticOrders

private lemma gammaPDFReal_of_neg {a r x : ℝ} (hx : x < 0) : gammaPDFReal a r x = 0 := by
  rw [gammaPDFReal, ite_eq_right (not_le.mpr hx)]

private lemma gammaPDFReal_div_eq_on_Ioi {a₁ b₁ a₂ b₂ x : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (hx : 0 < x) :
    gammaPDFReal a₂ b₂ x / gammaPDFReal a₁ b₁ x =
      ((b₂ ^ a₂ / Real.Gamma a₂) / (b₁ ^ a₁ / Real.Gamma a₁)) *
        x ^ (a₂ - a₁) * Real.exp ((b₁ - b₂) * x) := by
  have hC₁ : b₁ ^ a₁ / Real.Gamma a₁ ≠ 0 :=
    div_ne_zero (rpow_pos_of_pos hb₁ a₁).ne' (Gamma_pos_of_pos ha₁).ne'
  have hx₁ : x ^ (a₁ - 1) ≠ 0 := (rpow_pos_of_pos hx (a₁ - 1)).ne'
  have hx_div : x ^ (a₂ - 1) / x ^ (a₁ - 1) = x ^ (a₂ - a₁) := by
    rw [← Real.rpow_sub hx]; congr 1; ring
  have hexp_div : Real.exp (-(b₂ * x)) / Real.exp (-(b₁ * x)) = Real.exp ((b₁ - b₂) * x) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le,
    TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
  calc (b₂ ^ a₂ / Real.Gamma a₂ * x ^ (a₂ - 1) * Real.exp (-(b₂ * x))) /
        (b₁ ^ a₁ / Real.Gamma a₁ * x ^ (a₁ - 1) * Real.exp (-(b₁ * x)))
      = ((b₂ ^ a₂ / Real.Gamma a₂) / (b₁ ^ a₁ / Real.Gamma a₁)) *
          (x ^ (a₂ - 1) / x ^ (a₁ - 1)) *
          (Real.exp (-(b₂ * x)) / Real.exp (-(b₁ * x))) := by
        field_simp [hC₁, hx₁, (Real.exp_pos _).ne']
    _ = ((b₂ ^ a₂ / Real.Gamma a₂) / (b₁ ^ a₁ / Real.Gamma a₁)) *
          x ^ (a₂ - a₁) * Real.exp ((b₁ - b₂) * x) := by rw [hx_div, hexp_div]

private lemma gammaMeasure_eq_withDensity_indicator_Ioi (a r : ℝ) :
    gammaMeasure a r =
      volume.withDensity (fun x ↦ ENNReal.ofReal ((Set.Ioi 0).indicator (gammaPDFReal a r) x)) := by
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
  refine withDensity_congr_ae (((volume : Measure ℝ).ae_ne 0).mono fun x hx ↦ ?_)
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · dsimp only
    rw [Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from not_lt.mpr hlt.le),
      gammaPDFReal_of_neg hlt]
  · dsimp only; rw [Set.indicator_of_mem (mem_Ioi.mpr hgt)]

/-- Every Gamma probability distribution `gammaMeasure a r` (`a > 0`, `r > 0`) satisfies
`ProbabilityTheory.HasFiniteFirstMoment`. -/
theorem hasFiniteFirstMoment_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    HasFiniteFirstMoment (gammaMeasure a r) :=
  hasFiniteFirstMoment_iff.mpr ⟨isProbabilityMeasure_gammaMeasure ha hr,
    show Integrable (fun x : ℝ ↦ x) (gammaMeasure a r) by
      simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure ha hr 1⟩

/-- If `a₁ ≤ a₂` and `b₂ ≤ b₁` (with `a₁, b₁, a₂, b₂ > 0`), the Gamma density ratio
`x ↦ gammaPDFReal a₂ b₂ x / gammaPDFReal a₁ b₁ x` is monotone on `(0, ∞)`. -/
theorem monotoneOn_div_gammaPDFReal {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    MonotoneOn (fun x ↦ gammaPDFReal a₂ b₂ x / gammaPDFReal a₁ b₁ x) (Set.Ioi 0) := by
  intro x hx y hy hxy; dsimp only
  rw [gammaPDFReal_div_eq_on_Ioi ha₁ hb₁ hx, gammaPDFReal_div_eq_on_Ioi ha₁ hb₁ hy]
  have hC : 0 ≤ (b₂ ^ a₂ / Real.Gamma a₂) / (b₁ ^ a₁ / Real.Gamma a₁) :=
    div_nonneg (div_nonneg (rpow_nonneg hb₂.le _) (Gamma_pos_of_pos ha₂).le)
      (div_nonneg (rpow_nonneg hb₁.le _) (Gamma_pos_of_pos ha₁).le)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hxy (sub_nonneg.mpr ha)) hC)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hb)))
    (Real.exp_pos _).le (mul_nonneg hC (rpow_nonneg hy.le _))

/-- **Likelihood-ratio dominance for Gamma densities on `(0, ∞)`**: if `a₁ ≤ a₂` and `b₂ ≤ b₁`
(with `a₁, b₁, a₂, b₂ > 0`), then `(Set.Ioi 0).indicator (gammaPDFReal a₁ b₁)` is likelihood-ratio
dominated by `(Set.Ioi 0).indicator (gammaPDFReal a₂ b₂)`. -/
theorem isLikelihoodRatioDominated_indicator_Ioi_gammaPDFReal {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    IsLikelihoodRatioDominated ((Set.Ioi 0).indicator (gammaPDFReal a₁ b₁))
      ((Set.Ioi 0).indicator (gammaPDFReal a₂ b₂)) := by
  refine isLikelihoodRatioDominated_of_monotoneOn_div (S := Set.Ioi 0)
    (fun x ↦ Set.indicator_nonneg (fun _ _ ↦ gammaPDFReal_nonneg ha₁ hb₁ _) x)
    (fun x ↦ Set.indicator_nonneg (fun _ _ ↦ gammaPDFReal_nonneg ha₂ hb₂ _) x)
    (fun x hx ↦ Set.indicator_of_notMem hx _) (fun x hx ↦ Set.indicator_of_notMem hx _)
    (fun x hx ↦ by rw [Set.indicator_of_mem hx]; exact gammaPDFReal_pos ha₁ hb₁ hx) ?_
  intro x hx y hy hxy
  simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  exact monotoneOn_div_gammaPDFReal ha₁ hb₁ ha₂ hb₂ ha hb hx hy hxy

/-- **First-order stochastic dominance for Gamma laws**: if `a₁ ≤ a₂` and `b₂ ≤ b₁` (with
`a₁, b₁, a₂, b₂ > 0`), then `IsStochasticallyDominated (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂)`.
-/
theorem isStochasticallyDominated_gammaMeasure {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    IsStochasticallyDominated (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂) := by
  have hprob₁ : IsProbabilityMeasure (gammaMeasure a₁ b₁) :=
    isProbabilityMeasure_gammaMeasure ha₁ hb₁
  have hprob₂ : IsProbabilityMeasure (gammaMeasure a₂ b₂) :=
    isProbabilityMeasure_gammaMeasure ha₂ hb₂
  rw [gammaMeasure_eq_withDensity_indicator_Ioi a₁ b₁] at hprob₁ ⊢
  rw [gammaMeasure_eq_withDensity_indicator_Ioi a₂ b₂] at hprob₂ ⊢
  exact (isLikelihoodRatioDominated_indicator_Ioi_gammaPDFReal ha₁ hb₁ ha₂ hb₂ ha
    hb).isStochasticallyDominated_volume_withDensity
    ((measurable_gammaPDFReal a₁ b₁).indicator measurableSet_Ioi)
    ((measurable_gammaPDFReal a₂ b₂).indicator measurableSet_Ioi)

/-- If `a₁ ≤ a₂` and `b₂ ≤ b₁` (with `a₁, b₁, a₂, b₂ > 0`), then
`IsIncreasingConvexOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂)`. -/
theorem isIncreasingConvexOrder_gammaMeasure_of_lr {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    IsIncreasingConvexOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂) :=
  (isStochasticallyDominated_gammaMeasure ha₁ hb₁ ha₂ hb₂ ha hb).isIncreasingConvexOrder
    (hasFiniteFirstMoment_gammaMeasure ha₁ hb₁) (hasFiniteFirstMoment_gammaMeasure ha₂ hb₂)

/-- If `a₁ ≤ a₂` and `b₂ ≤ b₁` (with `a₁, b₁, a₂, b₂ > 0`), then
`IsIncreasingConcaveOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂)`. -/
theorem isIncreasingConcaveOrder_gammaMeasure_of_lr {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    IsIncreasingConcaveOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂) :=
  (isStochasticallyDominated_gammaMeasure ha₁ hb₁ ha₂ hb₂ ha hb).isIncreasingConcaveOrder
    (hasFiniteFirstMoment_gammaMeasure ha₁ hb₁) (hasFiniteFirstMoment_gammaMeasure ha₂ hb₂)

private lemma log_gammaPDFReal_div_eq_on_Ioi {a₁ b₁ a₂ b₂ x : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (hx : 0 < x) :
    Real.log (gammaPDFReal a₁ b₁ x / gammaPDFReal a₂ b₂ x) =
      Real.log ((b₁ ^ a₁ / Real.Gamma a₁) / (b₂ ^ a₂ / Real.Gamma a₂)) +
        (a₁ - a₂) * Real.log x + (b₂ - b₁) * x := by
  have hC₁ : 0 < b₁ ^ a₁ / Real.Gamma a₁ :=
    div_pos (rpow_pos_of_pos hb₁ a₁) (Gamma_pos_of_pos ha₁)
  have hC₂ : 0 < b₂ ^ a₂ / Real.Gamma a₂ :=
    div_pos (rpow_pos_of_pos hb₂ a₂) (Gamma_pos_of_pos ha₂)
  rw [gammaPDFReal_div_eq_on_Ioi ha₂ hb₂ hx,
    Real.log_mul (mul_pos (div_pos hC₁ hC₂) (rpow_pos_of_pos hx _)).ne' (Real.exp_pos _).ne',
    Real.log_mul (div_pos hC₁ hC₂).ne' (rpow_pos_of_pos hx _).ne',
    Real.log_rpow hx, Real.log_exp]

/-- **Log-concave density order for Gamma densities**: for `a₁, b₁, a₂, b₂ > 0` with `a₂ ≤ a₁`,
`IsLogConcaveOrder (gammaPDFReal a₁ b₁) (gammaPDFReal a₂ b₂) (Set.Ioi 0)` holds. -/
theorem isLogConcaveOrder_gammaPDFReal {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (ha : a₂ ≤ a₁) :
    IsLogConcaveOrder (gammaPDFReal a₁ b₁) (gammaPDFReal a₂ b₂) (Set.Ioi 0) := by
  refine ⟨convex_Ioi 0, fun _ hx ↦ gammaPDFReal_pos ha₁ hb₁ hx,
    fun _ hx ↦ gammaPDFReal_pos ha₂ hb₂ hx, ?_⟩
  let c₀ : ℝ := Real.log ((b₁ ^ a₁ / Real.Gamma a₁) / (b₂ ^ a₂ / Real.Gamma a₂))
  have haff : ConcaveOn ℝ (Set.Ioi 0) (fun x ↦ c₀ + (b₂ - b₁) * x) :=
    ⟨convex_Ioi 0, fun x _ y _ u v _ _ huv ↦ by
      simp only [smul_eq_mul]; have hv : v = 1 - u := by linarith
      subst hv; linarith⟩
  have hlog : ConcaveOn ℝ (Set.Ioi 0) (fun x ↦ (a₁ - a₂) * Real.log x) := by
    simpa only [Pi.smul_apply, smul_eq_mul] using
      strictConcaveOn_log_Ioi.concaveOn.smul (sub_nonneg.mpr ha)
  refine (haff.add hlog).congr fun x hx ↦ ?_
  simp only [Pi.add_apply]
  rw [log_gammaPDFReal_div_eq_on_Ioi ha₁ hb₁ ha₂ hb₂ hx]; dsimp only [c₀]; ring

/-- **Exact characterization of log-concave density order for Gamma densities**: for
`a₁, b₁, a₂, b₂ > 0`, `IsLogConcaveOrder (gammaPDFReal a₁ b₁) (gammaPDFReal a₂ b₂) (Set.Ioi 0)`
holds if and only if `a₂ ≤ a₁`. -/
theorem isLogConcaveOrder_gammaPDFReal_iff {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    IsLogConcaveOrder (gammaPDFReal a₁ b₁) (gammaPDFReal a₂ b₂) (Set.Ioi 0) ↔ a₂ ≤ a₁ := by
  refine ⟨fun hlc ↦ ?_, isLogConcaveOrder_gammaPDFReal ha₁ hb₁ ha₂ hb₂⟩
  let z : ℝ := (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * Real.exp 2
  have hz_pos : 0 < z := by dsimp only [z]; positivity
  have hmid := hlc.concaveOn_log_div.2 (show (1 : ℝ) ∈ Set.Ioi 0 from zero_lt_one)
    (show Real.exp 2 ∈ Set.Ioi 0 from Real.exp_pos 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  change (1 / 2 : ℝ) * Real.log (gammaPDFReal a₁ b₁ 1 / gammaPDFReal a₂ b₂ 1) +
      (1 / 2 : ℝ) * Real.log (gammaPDFReal a₁ b₁ (Real.exp 2) / gammaPDFReal a₂ b₂ (Real.exp 2)) ≤
    Real.log (gammaPDFReal a₁ b₁ z / gammaPDFReal a₂ b₂ z) at hmid
  rw [log_gammaPDFReal_div_eq_on_Ioi ha₁ hb₁ ha₂ hb₂ zero_lt_one,
    log_gammaPDFReal_div_eq_on_Ioi ha₁ hb₁ ha₂ hb₂ (Real.exp_pos 2),
    log_gammaPDFReal_div_eq_on_Ioi ha₁ hb₁ ha₂ hb₂ hz_pos, Real.log_one, Real.log_exp] at hmid
  have hdiff : 0 ≤ (a₁ - a₂) * (Real.log z - 1) := by dsimp only [z] at hmid ⊢; linarith
  have he_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have he_sq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have he_lt_z : Real.exp 1 < z := by
    dsimp only [z]; rw [he_sq]; nlinarith [sq_pos_of_pos (sub_pos.mpr he_gt)]
  have hlog_gt : 1 < Real.log z := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he_lt_z
  linarith [nonneg_of_mul_nonneg_left hdiff (sub_pos.mpr hlog_gt)]

private lemma prob_density_integrable_and_integral_one {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hprob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) :
    Integrable f volume ∧ ∫ x, f x ∂volume = 1 := by
  have hu : ∫⁻ x, ENNReal.ofReal (f x) ∂volume = 1 := by
    have h1 : (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) Set.univ = 1 := hprob.measure_univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  refine ⟨⟨hf_meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn)).mpr (hu.trans_lt ENNReal.one_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nn) hf_meas.aestronglyMeasurable,
    hu, ENNReal.toReal_one]

/-- Monotonicity and boundary positivity of the Gamma log-ratio profile
`h(x) = c₀ - α * log x + β * x` for `α > 0`, `β > 0`. -/
private lemma gamma_logRatio_shape {c₀ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let x₀ := α / β
    let h := fun x : ℝ ↦ c₀ - α * Real.log x + β * x
    ContinuousOn h (Set.Ioi 0) ∧
      StrictAntiOn h (Set.Ioc 0 x₀) ∧
      StrictMonoOn h (Set.Ici x₀) ∧
      (∃ y₁, 0 < y₁ ∧ y₁ < x₀ ∧ 0 < h y₁) ∧
      (∃ y₂, x₀ < y₂ ∧ 0 < h y₂) := by
  intro x₀ h
  have hx₀ : 0 < x₀ := div_pos hα hβ
  have hderiv : ∀ x, 0 < x → HasDerivAt h (-α * x⁻¹ + β) x := fun x hx ↦
    ((((hasDerivAt_const x c₀).sub ((hasDerivAt_log hx.ne').const_mul α)).add
      ((hasDerivAt_id x).const_mul β))).congr_deriv (by ring)
  have hh_cont : ContinuousOn h (Set.Ioi 0) := fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt
  have hh_anti : StrictAntiOn h (Set.Ioc 0 x₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 x₀) (hh_cont.mono Ioc_subset_Ioi_self)
      fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    rw [(hderiv x hx.1).deriv, show -α * x⁻¹ + β = β * (x - x₀) / x by
      dsimp only [x₀]; field_simp [hx.1.ne', hβ.ne']; ring]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ (sub_neg.mpr hx.2)) hx.1
  have hh_mono : StrictMonoOn h (Set.Ici x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici x₀) (hh_cont.mono fun _ hx ↦ hx₀.trans_le hx)
      fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := hx₀.trans hx
    rw [(hderiv x hx_pos).deriv, show -α * x⁻¹ + β = β * (x - x₀) / x by
      dsimp only [x₀]; field_simp [hx_pos.ne', hβ.ne']; ring]
    exact div_pos (mul_pos hβ (sub_pos.mpr hx)) hx_pos
  let y₁ : ℝ := min (x₀ / 2) (Real.exp ((c₀ - 1) / α))
  have hy₁_pos : 0 < y₁ := lt_min (half_pos hx₀) (Real.exp_pos _)
  have hy₁_lt : y₁ < x₀ := (min_le_left _ _).trans_lt (half_lt_self hx₀)
  have hhy₁ : 0 < h y₁ := by
    have hlog_le : α * Real.log y₁ ≤ c₀ - 1 := by
      rw [← le_div_iff₀' hα]
      simpa only [Real.log_exp] using Real.log_le_log hy₁_pos (min_le_right _ _)
    dsimp only [h]; nlinarith [mul_pos hβ hy₁_pos]
  let M : ℝ := max 1 (x₀ + 1 + (|c₀| + 1) / β + 2 * α / β)
  have hM_ge_one : 1 ≤ M := le_max_left _ _
  have hM_gt : x₀ + 1 + (|c₀| + 1) / β + 2 * α / β ≤ M := le_max_right _ _
  have hy₂_gt : x₀ < M ^ 2 := by
    have : 0 ≤ (|c₀| + 1) / β + 2 * α / β := by positivity
    nlinarith
  have hhy₂ : 0 < h (M ^ 2) := by
    have hlog_M : Real.log M ≤ M :=
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hM_ge_one)).trans (by linarith)
    have hlog_sq : Real.log (M ^ 2) ≤ 2 * M := by rw [Real.log_pow, Nat.cast_ofNat]; linarith
    have hβM : |c₀| + 1 ≤ β * M - 2 * α := by
      have h2 : (|c₀| + 1) / β + 2 * α / β ≤ M := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hβ.le
      rw [mul_add, mul_div_cancel₀ _ hβ.ne', mul_div_cancel₀ _ hβ.ne'] at h3; linarith
    have hnn_fac : 0 ≤ (M - 1) * (β * M - 2 * α) :=
      mul_nonneg (sub_nonneg.mpr hM_ge_one) (by linarith [abs_nonneg c₀])
    have hquad : |c₀| + 1 ≤ β * M ^ 2 - 2 * α * M := by linarith
    dsimp only [h]; linarith [mul_le_mul_of_nonneg_left hlog_sq hα.le, neg_abs_le c₀]
  exact ⟨hh_cont, hh_anti, hh_mono, ⟨y₁, hy₁_pos, hy₁_lt, hhy₁⟩, ⟨M ^ 2, hy₂_gt, hhy₂⟩⟩

/-- **Equal-mean convex stochastic order for Gamma distributions**: for `a₁, b₁, a₂, b₂ > 0` with
`a₂ ≤ a₁` and equal means `a₁ / b₁ = a₂ / b₂`,
`ConvexOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂)` holds. -/
theorem convexOrder_gammaMeasure {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha : a₂ ≤ a₁) (hmean : a₁ / b₁ = a₂ / b₂) :
    ConvexOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂) := by
  rcases eq_or_lt_of_le ha with rfl | ha_lt
  · have hb_eq : b₁ = b₂ :=
      (mul_left_cancel₀ ha₁.ne' ((div_eq_div_iff hb₁.ne' hb₂.ne').mp hmean)).symm
    subst hb_eq
    exact ConvexOrder.refl (hasFiniteFirstMoment_gammaMeasure ha₁ hb₁)
  · have hb_lt : b₂ < b₁ :=
      lt_of_mul_lt_mul_left (((div_eq_div_iff hb₁.ne' hb₂.ne').mp hmean).trans_lt
        (mul_lt_mul_of_pos_right ha_lt hb₁)) ha₁.le
    have hprob₁ := isProbabilityMeasure_gammaMeasure ha₁ hb₁
    have hprob₂ := isProbabilityMeasure_gammaMeasure ha₂ hb₂
    let f₁ : ℝ → ℝ := (Set.Ioi 0).indicator (gammaPDFReal a₁ b₁)
    let f₂ : ℝ → ℝ := (Set.Ioi 0).indicator (gammaPDFReal a₂ b₂)
    have hf₁_meas : Measurable f₁ := (measurable_gammaPDFReal a₁ b₁).indicator measurableSet_Ioi
    have hf₂_meas : Measurable f₂ := (measurable_gammaPDFReal a₂ b₂).indicator measurableSet_Ioi
    have hf₁_nn : ∀ x, 0 ≤ f₁ x :=
      fun x ↦ Set.indicator_nonneg (fun _ _ ↦ gammaPDFReal_nonneg ha₁ hb₁ _) x
    have hf₂_nn : ∀ x, 0 ≤ f₂ x :=
      fun x ↦ Set.indicator_nonneg (fun _ _ ↦ gammaPDFReal_nonneg ha₂ hb₂ _) x
    have hwd₁ := gammaMeasure_eq_withDensity_indicator_Ioi a₁ b₁
    have hwd₂ := gammaMeasure_eq_withDensity_indicator_Ioi a₂ b₂
    let α : ℝ := a₁ - a₂; let β : ℝ := b₁ - b₂
    have hα : 0 < α := sub_pos.mpr ha_lt; have hβ : 0 < β := sub_pos.mpr hb_lt
    let x₀ : ℝ := α / β; have hx₀ : 0 < x₀ := div_pos hα hβ
    let C₁ : ℝ := b₁ ^ a₁ / Real.Gamma a₁; let C₂ : ℝ := b₂ ^ a₂ / Real.Gamma a₂
    have hC₁ : 0 < C₁ := div_pos (rpow_pos_of_pos hb₁ a₁) (Gamma_pos_of_pos ha₁)
    have hC₂ : 0 < C₂ := div_pos (rpow_pos_of_pos hb₂ a₂) (Gamma_pos_of_pos ha₂)
    let c₀ : ℝ := Real.log (C₂ / C₁)
    let h : ℝ → ℝ := fun x ↦ c₀ - α * Real.log x + β * x
    have hratio : ∀ x, 0 < x → f₂ x = f₁ x * Real.exp (h x) := fun x hx ↦ by
      simp only [f₁, f₂, Set.indicator_of_mem (mem_Ioi.mpr hx)]
      have hf₁_pos := gammaPDFReal_pos ha₁ hb₁ hx
      rw [mul_comm (gammaPDFReal a₁ b₁ x), ← div_eq_iff hf₁_pos.ne',
        gammaPDFReal_div_eq_on_Ioi ha₁ hb₁ hx]
      dsimp only [h, c₀, C₁, C₂, α, β]
      rw [show Real.log (b₂ ^ a₂ / Real.Gamma a₂ / (b₁ ^ a₁ / Real.Gamma a₁)) -
            (a₁ - a₂) * Real.log x + (b₁ - b₂) * x =
          Real.log (b₂ ^ a₂ / Real.Gamma a₂ / (b₁ ^ a₁ / Real.Gamma a₁)) +
            Real.log x * (a₂ - a₁) + (b₁ - b₂) * x by ring,
        Real.exp_add, Real.exp_add, Real.exp_log (div_pos hC₂ hC₁), ← Real.rpow_def_of_pos hx]
    obtain ⟨hh_cont, hh_anti, hh_mono, ⟨y₁, hy₁_pos, hy₁_lt, hhy₁⟩, ⟨y₂, hy₂_gt, hhy₂⟩⟩ :=
      gamma_logRatio_shape (c₀ := c₀) hα hβ
    have hh_min_neg : h x₀ < 0 := by
      by_contra hnn; push Not at hnn
      have hdiff_nn : ∀ x, 0 ≤ f₂ x - f₁ x := fun x ↦ by
        rcases le_or_gt x 0 with hx | hx
        · simp [f₁, f₂, Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from not_lt.mpr hx)]
        · rw [hratio x hx]
          have hhx : 0 ≤ h x := by
            rcases le_total x x₀ with hle | hge
            · exact hnn.trans (hh_anti.antitoneOn ⟨hx, hle⟩ ⟨hx₀, le_rfl⟩ hle)
            · exact hnn.trans (hh_mono.monotoneOn le_rfl hge hge)
          exact sub_nonneg.mpr (le_mul_of_one_le_right (hf₁_nn x) (Real.one_le_exp hhx))
      obtain ⟨hf₁_int, hf₁_one⟩ := prob_density_integrable_and_integral_one hf₁_meas hf₁_nn
        (hwd₁ ▸ hprob₁)
      obtain ⟨hf₂_int, hf₂_one⟩ := prob_density_integrable_and_integral_one hf₂_meas hf₂_nn
        (hwd₂ ▸ hprob₂)
      have hae0 : (fun x ↦ f₂ x - f₁ x) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg hdiff_nn (hf₂_int.sub hf₁_int)).mp
          (by rw [integral_sub hf₂_int hf₁_int, hf₂_one, hf₁_one, sub_self])
      have hne_zero : volume (Set.Ioo x₀ (x₀ + 1)) ≠ 0 := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
      have : (ae (volume.restrict (Set.Ioo x₀ (x₀ + 1)))).NeBot :=
        ae_neBot.mpr fun h0 ↦ hne_zero <| by
          simpa [Measure.restrict_apply_univ] using congrArg (fun m : Measure ℝ ↦ m Set.univ) h0
      obtain ⟨x, hx_eq, hx_mem⟩ := ((ae_restrict_of_ae (s := Set.Ioo x₀ (x₀ + 1)) hae0).and
        (ae_restrict_mem measurableSet_Ioo)).exists
      have hx_pos : 0 < x := hx₀.trans hx_mem.1
      have h_gt : 0 < h x := hnn.trans_lt (hh_mono le_rfl hx_mem.1.le hx_mem.1)
      have hf₁x : 0 < f₁ x := by
        dsimp only [f₁]
        rw [Set.indicator_of_mem (mem_Ioi.mpr hx_pos)]
        exact gammaPDFReal_pos ha₁ hb₁ hx_pos
      have hgx : f₂ x - f₁ x = 0 := hx_eq
      rw [hratio x hx_pos] at hgx
      nlinarith [Real.one_lt_exp_iff.mpr h_gt]
    obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc' hy₁_lt.le
      (hh_cont.mono fun x hx ↦ hy₁_pos.trans_le hx.1) ⟨hh_min_neg.le, hhy₁.le⟩
    obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc hy₂_gt.le
      (hh_cont.mono fun x hx ↦ hx₀.trans_le hx.1) ⟨hh_min_neg.le, hhy₂.le⟩
    have hr₁_pos : 0 < r₁ := hy₁_pos.trans_le hr₁_mem.1
    have hr₁_lt : r₁ < x₀ := lt_of_le_of_ne hr₁_mem.2 fun heq ↦ by rw [heq] at hr₁_eq; linarith
    have hr₂_gt : x₀ < r₂ := lt_of_le_of_ne hr₂_mem.1 fun heq ↦ by rw [← heq] at hr₂_eq; linarith
    have hmean_int : ∫ x, x ∂gammaMeasure a₁ b₁ = ∫ x, x ∂gammaMeasure a₂ b₂ := by
      rw [TauCeti.Probability.integral_id_gammaMeasure ha₁ hb₁,
        TauCeti.Probability.integral_id_gammaMeasure ha₂ hb₂, hmean]
    refine convexOrder_of_two_crossing_density hf₁_meas.aemeasurable hf₂_meas.aemeasurable
      (ae_of_all _ hf₁_nn) (ae_of_all _ hf₂_nn) hwd₁ hwd₂
      (hasFiniteFirstMoment_gammaMeasure ha₁ hb₁).integrable_id
      (hasFiniteFirstMoment_gammaMeasure ha₂ hb₂).integrable_id hmean_int
      (a := r₁) (b := r₂)
      (ae_of_all _ fun x hxr₁ ↦ ?_) (ae_of_all _ fun x hxr₁ hxr₂ ↦ ?_)
      (ae_of_all _ fun x hxr₂ ↦ ?_)
    · rcases le_or_gt x 0 with hx | hx
      · simp [f₁, f₂, Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from not_lt.mpr hx)]
      · rw [hratio x hx]
        exact le_mul_of_one_le_right (hf₁_nn x) (Real.one_le_exp
          (hr₁_eq ▸ (hh_anti ⟨hx, (hxr₁.trans hr₁_lt).le⟩ ⟨hr₁_pos, hr₁_lt.le⟩ hxr₁).le))
    · have hx_pos : 0 < x := hr₁_pos.trans hxr₁
      rw [hratio x hx_pos]
      have hhx : h x ≤ 0 := by
        rcases le_total x x₀ with hle | hge
        · exact hr₁_eq ▸ (hh_anti ⟨hr₁_pos, hr₁_lt.le⟩ ⟨hx_pos, hle⟩ hxr₁).le
        · exact hr₂_eq ▸ (hh_mono hge hr₂_gt.le hxr₂).le
      exact mul_le_of_le_one_right (hf₁_nn x) (Real.exp_le_one_iff.mpr hhx)
    · have hx_pos : 0 < x := (hx₀.trans hr₂_gt).trans hxr₂
      rw [hratio x hx_pos]
      exact le_mul_of_one_le_right (hf₁_nn x) (Real.one_le_exp
        (hr₂_eq ▸ (hh_mono hr₂_gt.le (hr₂_gt.le.trans hxr₂.le) hxr₂).le))

/-- **Shape sharpness of `ConvexOrder` for Gamma distributions**: if `0 < a₁ < a₂` and
`0 < b₁, b₂`, then `¬ ConvexOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂)`. -/
theorem not_convexOrder_gammaMeasure_of_shape_lt {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (ha : a₁ < a₂) :
    ¬ ConvexOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂) := by
  intro hcx
  have hmean := hcx.integral_id_eq
  have hvar := hcx.isIncreasingConvexOrder.variance_le_of_integral_eq hmean
    (TauCeti.Probability.memLp_id_gammaMeasure ha₁ hb₁)
    (TauCeti.Probability.memLp_id_gammaMeasure ha₂ hb₂)
  rw [TauCeti.Probability.integral_id_gammaMeasure ha₁ hb₁,
    TauCeti.Probability.integral_id_gammaMeasure ha₂ hb₂] at hmean
  rw [TauCeti.Probability.variance_id_gammaMeasure ha₁ hb₁,
    TauCeti.Probability.variance_id_gammaMeasure ha₂ hb₂] at hvar
  have hmul : a₁ * b₂ = a₂ * b₁ := (div_eq_div_iff hb₁.ne' hb₂.ne').mp hmean
  have hv_mul : a₁ * b₂ ^ 2 ≤ a₂ * b₁ ^ 2 :=
    (div_le_div_iff₀ (pow_pos hb₁ 2) (pow_pos hb₂ 2)).mp hvar
  rw [show a₁ * b₂ ^ 2 = (a₁ * b₂) * b₂ by ring, show a₂ * b₁ ^ 2 = (a₂ * b₁) * b₁ by ring,
    hmul] at hv_mul
  have hb_le : b₂ ≤ b₁ := le_of_mul_le_mul_left hv_mul (mul_pos ha₂ hb₁)
  nlinarith [mul_lt_mul_of_pos_right ha hb₁]

/-- **Exact characterization of `ConvexOrder` for Gamma distributions**: for `a₁, b₁, a₂, b₂ > 0`,
`ConvexOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂)` holds if and only if `a₂ ≤ a₁` and
`a₁ / b₁ = a₂ / b₂`. -/
theorem convexOrder_gammaMeasure_iff {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    ConvexOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂) ↔
      a₂ ≤ a₁ ∧ a₁ / b₁ = a₂ / b₂ := by
  refine ⟨fun hcx ↦ ⟨?_, ?_⟩, fun ⟨ha, hmean⟩ ↦ convexOrder_gammaMeasure ha₁ hb₁ ha₂ hb₂ ha hmean⟩
  · by_contra hlt; push Not at hlt
    exact not_convexOrder_gammaMeasure_of_shape_lt ha₁ hb₁ ha₂ hb₂ hlt hcx
  · have hm := hcx.integral_id_eq
    rwa [TauCeti.Probability.integral_id_gammaMeasure ha₁ hb₁,
      TauCeti.Probability.integral_id_gammaMeasure ha₂ hb₂] at hm

/-- **Equal-mean concave stochastic order for Gamma distributions**: for `a₁, b₁, a₂, b₂ > 0` with
`a₁ ≤ a₂` and `a₁ / b₁ = a₂ / b₂`, `IsConcaveOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂)`
holds. -/
theorem isConcaveOrder_gammaMeasure {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha : a₁ ≤ a₂) (hmean : a₁ / b₁ = a₂ / b₂) :
    IsConcaveOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂) :=
  isConcaveOrder_iff_convexOrder_symm.mpr
    (convexOrder_gammaMeasure ha₂ hb₂ ha₁ hb₁ ha hmean.symm)

/-- **Exact characterization of `IsConcaveOrder` for Gamma distributions**: for
`a₁, b₁, a₂, b₂ > 0`, `IsConcaveOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂)` holds if and only
if `a₁ ≤ a₂` and `a₁ / b₁ = a₂ / b₂`. -/
theorem isConcaveOrder_gammaMeasure_iff {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    IsConcaveOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂) ↔
      a₁ ≤ a₂ ∧ a₁ / b₁ = a₂ / b₂ := by
  rw [isConcaveOrder_iff_convexOrder_symm, convexOrder_gammaMeasure_iff ha₂ hb₂ ha₁ hb₁, eq_comm]

/-- **Increasing convex stochastic order for Gamma distributions**: for `a₁, b₁, a₂, b₂ > 0` with
`a₂ ≤ a₁` and `a₁ / b₁ ≤ a₂ / b₂`,
`IsIncreasingConvexOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂)` holds. -/
theorem isIncreasingConvexOrder_gammaMeasure {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha : a₂ ≤ a₁) (hmean : a₁ / b₁ ≤ a₂ / b₂) :
    IsIncreasingConvexOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂) := by
  let b' : ℝ := a₂ * b₁ / a₁
  have hb' : 0 < b' := div_pos (mul_pos ha₂ hb₁) ha₁
  have hmean_eq : a₁ / b₁ = a₂ / b' := by dsimp only [b']; field_simp
  have hb₂_le : b₂ ≤ b' := (le_div_iff₀ ha₁).mpr (by linarith [(div_le_div_iff₀ hb₁ hb₂).mp hmean])
  exact (convexOrder_gammaMeasure ha₁ hb₁ ha₂ hb' ha hmean_eq).isIncreasingConvexOrder.trans
    (isIncreasingConvexOrder_gammaMeasure_of_lr ha₂ hb' ha₂ hb₂ le_rfl hb₂_le)

/-- **Increasing concave stochastic order for Gamma distributions**: for `a₁, b₁, a₂, b₂ > 0` with
`a₁ ≤ a₂` and `a₁ / b₁ ≤ a₂ / b₂`,
`IsIncreasingConcaveOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂)` holds. -/
theorem isIncreasingConcaveOrder_gammaMeasure {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha : a₁ ≤ a₂) (hmean : a₁ / b₁ ≤ a₂ / b₂) :
    IsIncreasingConcaveOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂) := by
  let b' : ℝ := a₂ * b₁ / a₁
  have hb' : 0 < b' := div_pos (mul_pos ha₂ hb₁) ha₁
  have hmean_eq : a₁ / b₁ = a₂ / b' := by dsimp only [b']; field_simp
  have hb₂_le : b₂ ≤ b' := (le_div_iff₀ ha₁).mpr (by linarith [(div_le_div_iff₀ hb₁ hb₂).mp hmean])
  exact (isConcaveOrder_gammaMeasure ha₁ hb₁ ha₂ hb' ha hmean_eq).isIncreasingConcaveOrder.trans
    (isIncreasingConcaveOrder_gammaMeasure_of_lr ha₂ hb' ha₂ hb₂ le_rfl hb₂_le)

end GammaStochasticOrders

/-! ### Part C: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete equal-mean Gamma convex-order witness: `gammaMeasure 2 2` precedes `gammaMeasure 1 1`
in `ProbabilityTheory.ConvexOrder`. -/
theorem convexOrder_gammaMeasure_two_one :
    ConvexOrder (gammaMeasure 2 2) (gammaMeasure 1 1) :=
  convexOrder_gammaMeasure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Variance-sharpness refutation: `gammaMeasure 1 1` (variance `1`) does not precede
`gammaMeasure 2 2` (variance `1 / 2`) in `ProbabilityTheory.ConvexOrder`. -/
theorem not_convexOrder_gammaMeasure_one_two :
    ¬ ConvexOrder (gammaMeasure 1 1) (gammaMeasure 2 2) :=
  not_convexOrder_gammaMeasure_of_shape_lt (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Concrete equal-mean Gamma concave-order witness: `gammaMeasure 1 1` precedes `gammaMeasure 2 2`
in `ProbabilityTheory.IsConcaveOrder`. -/
theorem isConcaveOrder_gammaMeasure_one_two :
    IsConcaveOrder (gammaMeasure 1 1) (gammaMeasure 2 2) :=
  isConcaveOrder_iff_convexOrder_symm.mpr convexOrder_gammaMeasure_two_one

/-- Variance-sharpness refutation for concave order: `gammaMeasure 2 2` does not precede
`gammaMeasure 1 1` in `ProbabilityTheory.IsConcaveOrder`. -/
theorem not_isConcaveOrder_gammaMeasure_two_one :
    ¬ IsConcaveOrder (gammaMeasure 2 2) (gammaMeasure 1 1) := by
  rw [isConcaveOrder_iff_convexOrder_symm]; exact not_convexOrder_gammaMeasure_one_two

private lemma gammaMeasure_one_one_ne_two_two :
    gammaMeasure 1 1 ≠ gammaMeasure 2 2 := by
  intro heq
  have hv := congrArg (fun μ : Measure ℝ ↦ Var[id; μ]) heq
  rw [TauCeti.Probability.variance_id_gammaMeasure zero_lt_one zero_lt_one,
    TauCeti.Probability.variance_id_gammaMeasure zero_lt_two zero_lt_two] at hv
  norm_num at hv

/-- Mean-sharpness refutation for `IsIncreasingConvexOrder` on Gamma distributions: if
`a₂ / b₂ < a₁ / b₁` (`a₁, b₁, a₂, b₂ > 0`), then
`¬ IsIncreasingConvexOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂)`. -/
theorem not_isIncreasingConvexOrder_gammaMeasure_of_mean_gt {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hgt : a₂ / b₂ < a₁ / b₁) :
    ¬ IsIncreasingConvexOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂) := by
  intro hicx
  have hle := hicx.integral_id_le
  rw [TauCeti.Probability.integral_id_gammaMeasure ha₁ hb₁,
    TauCeti.Probability.integral_id_gammaMeasure ha₂ hb₂] at hle
  linarith

/-- Mean-sharpness refutation for `IsIncreasingConcaveOrder` on Gamma distributions: if
`a₂ / b₂ < a₁ / b₁` (`a₁, b₁, a₂, b₂ > 0`), then
`¬ IsIncreasingConcaveOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂)`. -/
theorem not_isIncreasingConcaveOrder_gammaMeasure_of_mean_gt {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hgt : a₂ / b₂ < a₁ / b₁) :
    ¬ IsIncreasingConcaveOrder (gammaMeasure a₁ b₁) (gammaMeasure a₂ b₂) := by
  intro hicv
  have hle := hicv.integral_id_le
  rw [TauCeti.Probability.integral_id_gammaMeasure ha₁ hb₁,
    TauCeti.Probability.integral_id_gammaMeasure ha₂ hb₂] at hle
  linarith

/-- Strict non-vacuity witness for `ProbabilityTheory.IsConcaveOrder`, witnessed on the distinct
equal-mean Gamma laws `gammaMeasure 1 1` and `gammaMeasure 2 2`. -/
theorem exists_ne_isConcaveOrder :
    ∃ μ ν : Measure ℝ, μ ≠ ν ∧ IsConcaveOrder μ ν :=
  ⟨gammaMeasure 1 1, gammaMeasure 2 2, gammaMeasure_one_one_ne_two_two,
    isConcaveOrder_gammaMeasure_one_two⟩

/-- Non-tautology witness for `ProbabilityTheory.IsConcaveOrder` on measures with finite first
moments, witnessed by `gammaMeasure 2 2` and `gammaMeasure 1 1`. -/
theorem exists_not_isConcaveOrder :
    ∃ μ ν : Measure ℝ, HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧ ¬ IsConcaveOrder μ ν :=
  ⟨gammaMeasure 2 2, gammaMeasure 1 1,
    hasFiniteFirstMoment_gammaMeasure zero_lt_two zero_lt_two,
    hasFiniteFirstMoment_gammaMeasure zero_lt_one zero_lt_one,
    not_isConcaveOrder_gammaMeasure_two_one⟩

/-- Strict non-vacuity witness for `ProbabilityTheory.IsIncreasingConcaveOrder`, witnessed on the
distinct Gamma laws `gammaMeasure 1 1` and `gammaMeasure 2 2`. -/
theorem exists_ne_isIncreasingConcaveOrder :
    ∃ μ ν : Measure ℝ, μ ≠ ν ∧ IsIncreasingConcaveOrder μ ν :=
  ⟨gammaMeasure 1 1, gammaMeasure 2 2, gammaMeasure_one_one_ne_two_two,
    isConcaveOrder_gammaMeasure_one_two.isIncreasingConcaveOrder⟩

/-- Non-tautology witness for `ProbabilityTheory.IsIncreasingConcaveOrder` on measures with finite
first moments, witnessed by `gammaMeasure 2 1` and `gammaMeasure 1 1`. -/
theorem exists_not_isIncreasingConcaveOrder :
    ∃ μ ν : Measure ℝ,
      HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧ ¬ IsIncreasingConcaveOrder μ ν :=
  ⟨gammaMeasure 2 1, gammaMeasure 1 1,
    hasFiniteFirstMoment_gammaMeasure zero_lt_two zero_lt_one,
    hasFiniteFirstMoment_gammaMeasure zero_lt_one zero_lt_one,
    not_isIncreasingConcaveOrder_gammaMeasure_of_mean_gt zero_lt_two zero_lt_one
      zero_lt_one zero_lt_one (by norm_num)⟩

end Witnesses

end ProbabilityTheory
