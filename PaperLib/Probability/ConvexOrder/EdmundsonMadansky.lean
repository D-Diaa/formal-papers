module

public import PaperLib.Probability.ConvexOrder.Basic
public import PaperLib.Probability.Coupling.MonotoneCoupling
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.SmallRate
import TauCeti.Probability.Distributions.Poisson.StochasticOrder
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Edmundson–Madansky Inequality, $L^1$ Chebyshev Covariance, and Poisson Lower Bounds

This module develops three related expectation inequalities around convex stochastic order,
monotone covariance, and Poisson distributions:

1. **The Edmundson–Madansky inequality**: for any random variable `X` supported almost surely in
   `[a, b]` (`a < b`), the expectation `∫ ω, f (X ω) ∂P` of a concave function `f` on `[a, b]` is
   bounded below by `f a + (∫ ω, X ω ∂P - a) * ((f b - f a) / (b - a))`, while the expectation of a
   convex function `f` on `[a, b]` is bounded above by the same two-point balayage integral. Both
   random-variable and probability-measure formulations are provided, together with the resulting
   convex-order dominance `μ ≼_cx^all β_{a, m, b}` and `μ ≼_cx β_{a, m, b}`.
2. **Chebyshev's $L^1$ covariance inequality and stochastic-order extension**: independent-copy
   symmetrization over `P.prod P` proves `∫ ω, f (X ω) * g (X ω) ∂P ≤ (∫ ω, f (X ω) ∂P) *
   (∫ ω, g (X ω) ∂P)` whenever `f` is monotone and `g` is antitone on a set `J` supporting `X`
   almost surely, requiring only `L^1` integrability of `f ∘ X`, `g ∘ X`, and `(f ∘ X) * (g ∘ X)`.
   An extended-real monotone extension lifts this inequality across first-order stochastic
   dominance `IsStochasticallyDominated (P.map X) (Q.map Y)` whenever `0 ≤ ∫ ω, g (X ω) ∂P`.
3. **Poisson Edmundson–Madansky lower bounds**: for any concave, monotone function `f : ℝ → ℝ` on
   `[0, ∞)` with `f 0 = 0`, we establish automatic Poisson integrability `f ∘ Nat.cast ∈ L¹(Po(γ))`,
   an explicit API for `ProbabilityTheory.truncatedPoissonMeasure`, the binomial Bernoulli-clipping
   lower bound `(1 - exp (-1)) * f (γ - 1) ≤ ∫ k, f k ∂Po(γ)` for `1 ≤ m ≤ γ ≤ m + 1`, and the
   truncated-Poisson lower bound `(∫ k, k ∂(truncatedPoissonMeasure γ m) / (γ + 1)) * f γ ≤
   ∫ k, f k ∂Po(γ)` for `γ > 0` and `m ≤ γ ≤ m + 1`, accompanied by sharpness and counterexample
   witnesses.

## Main declarations

* `ProbabilityTheory.edmundson_madansky_concaveOn`,
  `ProbabilityTheory.edmundson_madansky_concaveOn_sub`,
  `ProbabilityTheory.edmundson_madansky_concaveOn_barycentricBalayageMeasure`: concave
  Edmundson–Madansky lower bounds for random variables supported on `[a, b]`.
* `ProbabilityTheory.edmundson_madansky_convexOn`,
  `ProbabilityTheory.edmundson_madansky_convexOn_sub`,
  `ProbabilityTheory.edmundson_madansky_convexOn_barycentricBalayageMeasure`: convex
  Edmundson–Madansky upper bounds for random variables supported on `[a, b]`.
* `ProbabilityTheory.edmundson_madansky_measure_concaveOn`,
  `ProbabilityTheory.edmundson_madansky_measure_convexOn`,
  `ProbabilityTheory.isConvexOrderLe_barycentricBalayageMeasure_of_ae_mem_Icc`,
  `ProbabilityTheory.convexOrder_barycentricBalayageMeasure_of_ae_mem_Icc`: law formulations and
  convex-order dominance against two-point barycentric balayage.
* `ProbabilityTheory.integral_le_of_monotoneOn_of_isStochasticallyDominated`,
  `ProbabilityTheory.integral_mul_le_mul_integral_of_monotoneOn_antitoneOn`,
  `ProbabilityTheory.mul_integral_le_integral_mul_of_monotoneOn`,
  `ProbabilityTheory.integral_mul_le_mul_integral_of_isStochasticallyDominated`: $L^1$ Chebyshev
  covariance inequalities and stochastic-order extensions.
* `ProbabilityTheory.integrable_natCast_poissonMeasure_of_concaveOn`: automatic Poisson
  integrability for concave monotone functions on `[0, ∞)` vanishing at `0`.
* `ProbabilityTheory.truncatedPoissonMeasure`: zero-reset truncated Poisson measure on `ℕ`, with
  PMF, stochastic dominance, and expectation API.
* `ProbabilityTheory.poisson_edmundson_madansky_binomial`,
  `ProbabilityTheory.poisson_edmundson_madansky_truncated`: binomial-coupling and truncated-Poisson
  Edmundson–Madansky lower bounds.
* `ProbabilityTheory.exists_strict_edmundson_madansky_concaveOn`,
  `ProbabilityTheory.exists_isStochasticallyDominated_integral_mul_gt_of_neg`,
  `ProbabilityTheory.exists_poisson_edmundson_madansky_truncated_fails_of_gt`: sharpness and
  counterexample witnesses.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Nat

namespace ProbabilityTheory

/-! ### 1. The Edmundson–Madansky Inequality -/

section EdmundsonMadansky

private lemma integrable_of_ae_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {a b : ℝ}
    (hX_supp : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) (hXm : AEStronglyMeasurable X P) :
    Integrable X P := by
  refine (integrable_const (max |a| |b|)).mono' hXm (hX_supp.mono fun ω hω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  rcases hω with ⟨ha, hb⟩
  exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
    by linarith [le_abs_self b, le_max_right |a| |b|]⟩

private lemma integral_mem_Icc_of_ae_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {a b : ℝ}
    (hX_supp : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) (hX_int : Integrable X P) :
    ∫ ω, X ω ∂P ∈ Set.Icc a b := by
  have ha : a ≤ ∫ ω, X ω ∂P := by
    calc a = ∫ _ : Ω, a ∂P := by simp
      _ ≤ ∫ ω, X ω ∂P := integral_mono_ae (integrable_const a) hX_int (hX_supp.mono fun _ h ↦ h.1)
  have hb : ∫ ω, X ω ∂P ≤ b := by
    calc ∫ ω, X ω ∂P ≤ ∫ _ : Ω, b ∂P :=
          integral_mono_ae hX_int (integrable_const b) (hX_supp.mono fun _ h ↦ h.2)
      _ = b := by simp
  exact ⟨ha, hb⟩

private lemma twoPointBalayage_eq_affine {a b x : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    twoPointBalayage f a x b = f a + (x - a) * ((f b - f a) / (b - a)) := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [twoPointBalayage_apply, baryWeightLeft_apply, baryWeightRight_apply]
  field_simp [hne]
  ring

/-- **Edmundson–Madansky inequality (concave lower bound)**: if `X` takes values in `[a, b]`
almost surely under a probability measure `P` with `a < b`, and `f` is concave on `[a, b]` with
`f ∘ X` integrable under `P`, then
`f a + (∫ ω, X ω ∂P - a) * ((f b - f a) / (b - a)) ≤ ∫ ω, f (X ω) ∂P`. -/
theorem edmundson_madansky_concaveOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {a b : ℝ} (hab : a < b)
    (hX_supp : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) (hXm : AEStronglyMeasurable X P)
    {f : ℝ → ℝ} (hf_conc : ConcaveOn ℝ (Set.Icc a b) f) (hfX : Integrable (f ∘ X) P) :
    f a + (∫ ω, X ω ∂P - a) * ((f b - f a) / (b - a)) ≤ ∫ ω, f (X ω) ∂P := by
  have hX_int : Integrable X P := integrable_of_ae_mem_Icc hX_supp hXm
  let slope : ℝ := (f b - f a) / (b - a)
  have hsub_int : Integrable (fun ω ↦ X ω - a) P := hX_int.sub (integrable_const a)
  have hmul_int : Integrable (fun ω ↦ (X ω - a) * slope) P := hsub_int.mul_const slope
  have hlin_int : Integrable (fun ω ↦ f a + (X ω - a) * slope) P :=
    (integrable_const (f a)).add hmul_int
  have hlin_eq : ∫ ω, (f a + (X ω - a) * slope) ∂P = f a + (∫ ω, X ω ∂P - a) * slope := by
    calc ∫ ω, (f a + (X ω - a) * slope) ∂P
        = (∫ _ : Ω, f a ∂P) + ∫ ω, (X ω - a) * slope ∂P :=
            integral_add (integrable_const (f a)) hmul_int
      _ = f a + (∫ ω, (X ω - a) ∂P) * slope := by
            rw [integral_const, probReal_univ, one_smul, integral_mul_const]
      _ = f a + (∫ ω, X ω ∂P - a) * slope := by
            rw [integral_sub hX_int (integrable_const a), integral_const, probReal_univ, one_smul]
  have hae : ∀ᵐ ω ∂P, f a + (X ω - a) * slope ≤ (f ∘ X) ω := by
    refine hX_supp.mono fun ω hω ↦ ?_
    have hconc := hf_conc.2 (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
      (baryWeightLeft_nonneg hab hω.2) (baryWeightRight_nonneg hab hω.1)
      (baryWeightLeft_add_baryWeightRight hab)
    simp only [smul_eq_mul] at hconc
    rw [baryWeightLeft_mul_add_baryWeightRight_mul hab, ← twoPointBalayage_apply,
      twoPointBalayage_eq_affine hab] at hconc
    exact hconc
  rw [← hlin_eq]
  exact integral_mono_ae hlin_int hfX hae

/-- Difference form of `ProbabilityTheory.edmundson_madansky_concaveOn`:
`(∫ ω, X ω ∂P - a) * ((f b - f a) / (b - a)) ≤ ∫ ω, f (X ω) ∂P - f a`. -/
theorem edmundson_madansky_concaveOn_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {a b : ℝ} (hab : a < b)
    (hX_supp : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) (hXm : AEStronglyMeasurable X P)
    {f : ℝ → ℝ} (hf_conc : ConcaveOn ℝ (Set.Icc a b) f) (hfX : Integrable (f ∘ X) P) :
    (∫ ω, X ω ∂P - a) * ((f b - f a) / (b - a)) ≤ ∫ ω, f (X ω) ∂P - f a := by
  linarith [edmundson_madansky_concaveOn hab hX_supp hXm hf_conc hfX]

/-- Two-point barycentric balayage form of `ProbabilityTheory.edmundson_madansky_concaveOn`:
`∫ y, f y ∂(barycentricBalayageMeasure a (∫ ω, X ω ∂P) b) ≤ ∫ ω, f (X ω) ∂P`. -/
theorem edmundson_madansky_concaveOn_barycentricBalayageMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {a b : ℝ} (hab : a < b)
    (hX_supp : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) (hXm : AEStronglyMeasurable X P)
    {f : ℝ → ℝ} (hf_conc : ConcaveOn ℝ (Set.Icc a b) f) (hfX : Integrable (f ∘ X) P) :
    ∫ y, f y ∂(barycentricBalayageMeasure a (∫ ω, X ω ∂P) b) ≤ ∫ ω, f (X ω) ∂P := by
  have hm := integral_mem_Icc_of_ae_mem_Icc hX_supp (integrable_of_ae_mem_Icc hX_supp hXm)
  rw [integral_barycentricBalayageMeasure hab hm.1 hm.2 f, ← twoPointBalayage_apply,
    twoPointBalayage_eq_affine hab]
  exact edmundson_madansky_concaveOn hab hX_supp hXm hf_conc hfX

/-- **Edmundson–Madansky inequality (convex upper bound)**: if `X` takes values in `[a, b]`
almost surely under a probability measure `P` with `a < b`, and `f` is convex on `[a, b]` with
`f ∘ X` integrable under `P`, then
`∫ ω, f (X ω) ∂P ≤ f a + (∫ ω, X ω ∂P - a) * ((f b - f a) / (b - a))`. -/
theorem edmundson_madansky_convexOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {a b : ℝ} (hab : a < b)
    (hX_supp : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) (hXm : AEStronglyMeasurable X P)
    {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Icc a b) f) (hfX : Integrable (f ∘ X) P) :
    ∫ ω, f (X ω) ∂P ≤ f a + (∫ ω, X ω ∂P - a) * ((f b - f a) / (b - a)) := by
  have h := edmundson_madansky_concaveOn hab hX_supp hXm hf_conv.neg hfX.neg
  change -f a + (∫ ω, X ω ∂P - a) * ((-f b - -f a) / (b - a)) ≤ ∫ ω, -f (X ω) ∂P at h
  have hsl : (-f b - -f a) / (b - a) = -((f b - f a) / (b - a)) := by ring
  rw [integral_neg, hsl] at h
  linarith

/-- Difference form of `ProbabilityTheory.edmundson_madansky_convexOn`:
`∫ ω, f (X ω) ∂P - f a ≤ (∫ ω, X ω ∂P - a) * ((f b - f a) / (b - a))`. -/
theorem edmundson_madansky_convexOn_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {a b : ℝ} (hab : a < b)
    (hX_supp : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) (hXm : AEStronglyMeasurable X P)
    {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Icc a b) f) (hfX : Integrable (f ∘ X) P) :
    ∫ ω, f (X ω) ∂P - f a ≤ (∫ ω, X ω ∂P - a) * ((f b - f a) / (b - a)) := by
  linarith [edmundson_madansky_convexOn hab hX_supp hXm hf_conv hfX]

/-- Two-point barycentric balayage form of `ProbabilityTheory.edmundson_madansky_convexOn`:
`∫ ω, f (X ω) ∂P ≤ ∫ y, f y ∂(barycentricBalayageMeasure a (∫ ω, X ω ∂P) b)`. -/
theorem edmundson_madansky_convexOn_barycentricBalayageMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {a b : ℝ} (hab : a < b)
    (hX_supp : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) (hXm : AEStronglyMeasurable X P)
    {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Icc a b) f) (hfX : Integrable (f ∘ X) P) :
    ∫ ω, f (X ω) ∂P ≤ ∫ y, f y ∂(barycentricBalayageMeasure a (∫ ω, X ω ∂P) b) := by
  have hm := integral_mem_Icc_of_ae_mem_Icc hX_supp (integrable_of_ae_mem_Icc hX_supp hXm)
  rw [integral_barycentricBalayageMeasure hab hm.1 hm.2 f, ← twoPointBalayage_apply,
    twoPointBalayage_eq_affine hab]
  exact edmundson_madansky_convexOn hab hX_supp hXm hf_conv hfX

/-- Law formulation of the concave Edmundson–Madansky inequality for a Borel probability measure
`μ` on `ℝ` supported almost surely in `[a, b]`. -/
theorem edmundson_madansky_measure_concaveOn {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b) (hμ_supp : ∀ᵐ x ∂μ, x ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf_conc : ConcaveOn ℝ (Set.Icc a b) f) (hfμ : Integrable f μ) :
    f a + (∫ x, x ∂μ - a) * ((f b - f a) / (b - a)) ≤ ∫ x, f x ∂μ :=
  edmundson_madansky_concaveOn (X := id) hab hμ_supp aestronglyMeasurable_id hf_conc hfμ

/-- Difference form of `ProbabilityTheory.edmundson_madansky_measure_concaveOn`. -/
theorem edmundson_madansky_measure_concaveOn_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b) (hμ_supp : ∀ᵐ x ∂μ, x ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf_conc : ConcaveOn ℝ (Set.Icc a b) f) (hfμ : Integrable f μ) :
    (∫ x, x ∂μ - a) * ((f b - f a) / (b - a)) ≤ ∫ x, f x ∂μ - f a :=
  edmundson_madansky_concaveOn_sub (X := id) hab hμ_supp aestronglyMeasurable_id hf_conc hfμ

/-- Law formulation of the convex Edmundson–Madansky upper bound for a Borel probability measure
`μ` on `ℝ` supported almost surely in `[a, b]`. -/
theorem edmundson_madansky_measure_convexOn {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b) (hμ_supp : ∀ᵐ x ∂μ, x ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Icc a b) f) (hfμ : Integrable f μ) :
    ∫ x, f x ∂μ ≤ f a + (∫ x, x ∂μ - a) * ((f b - f a) / (b - a)) :=
  edmundson_madansky_convexOn (X := id) hab hμ_supp aestronglyMeasurable_id hf_conv hfμ

/-- Difference form of `ProbabilityTheory.edmundson_madansky_measure_convexOn`. -/
theorem edmundson_madansky_measure_convexOn_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b) (hμ_supp : ∀ᵐ x ∂μ, x ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ (Set.Icc a b) f) (hfμ : Integrable f μ) :
    ∫ x, f x ∂μ - f a ≤ (∫ x, x ∂μ - a) * ((f b - f a) / (b - a)) :=
  edmundson_madansky_convexOn_sub (X := id) hab hμ_supp aestronglyMeasurable_id hf_conv hfμ

/-- Any Borel probability measure `μ` on `ℝ` supported almost surely in `[a, b]` (`a < b`) is
dominated in `ProbabilityTheory.IsConvexOrderLe` by `barycentricBalayageMeasure a (∫ x, x ∂μ) b`.
-/
theorem isConvexOrderLe_barycentricBalayageMeasure_of_ae_mem_Icc {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {a b : ℝ} (hab : a < b) (hμ_supp : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) :
    IsConvexOrderLe μ (barycentricBalayageMeasure a (∫ x, x ∂μ) b) := by
  have hμ_int : Integrable (id : ℝ → ℝ) μ :=
    integrable_of_ae_mem_Icc hμ_supp aestronglyMeasurable_id
  rw [isConvexOrderLe_iff]
  refine ⟨hμ_int, integrable_barycentricBalayageMeasure a _ b id, fun f hf hfμ _ ↦ ?_⟩
  exact edmundson_madansky_convexOn_barycentricBalayageMeasure (X := id) hab hμ_supp
    aestronglyMeasurable_id (hf.subset (Set.subset_univ _) (convex_Icc a b)) hfμ

/-- Any Borel probability measure `μ` on `ℝ` supported almost surely in `[a, b]` (`a < b`) is
dominated in `ProbabilityTheory.ConvexOrder` by `barycentricBalayageMeasure a (∫ x, x ∂μ) b`. -/
theorem convexOrder_barycentricBalayageMeasure_of_ae_mem_Icc {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {a b : ℝ} (hab : a < b) (hμ_supp : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) :
    ConvexOrder μ (barycentricBalayageMeasure a (∫ x, x ∂μ) b) := by
  have hm := integral_mem_Icc_of_ae_mem_Icc hμ_supp
    (integrable_of_ae_mem_Icc hμ_supp aestronglyMeasurable_id)
  have _ : IsProbabilityMeasure (barycentricBalayageMeasure a (∫ x, x ∂μ) b) :=
    isProbabilityMeasure_barycentricBalayageMeasure hab hm.1 hm.2
  exact (isConvexOrderLe_barycentricBalayageMeasure_of_ae_mem_Icc hab hμ_supp).convexOrder

end EdmundsonMadansky

/-! ### 2. Chebyshev's $L^1$ Covariance Inequality and Stochastic-Order Extension -/

section ChebyshevL1

private lemma lintegral_ofReal_comp_eq_of_ae_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {J : Set ℝ} (hXJ : ∀ᵐ ω ∂P, X ω ∈ J) (hX_meas : AEMeasurable X P)
    {f : ℝ → ℝ} {ψ : ℝ → ℝ≥0∞} (hψ_meas : Measurable ψ)
    (h_eq : ∀ x ∈ J, ψ x = ENNReal.ofReal (f x)) :
    ∫⁻ ω, ENNReal.ofReal (f (X ω)) ∂P = ∫⁻ x, ψ x ∂(P.map X) := by
  rw [lintegral_map' hψ_meas.aemeasurable hX_meas]
  exact lintegral_congr_ae (hXJ.mono fun ω hω ↦ (h_eq (X ω) hω).symm)

/-- **MonotoneOn expectation inequality under first-order stochastic dominance**: if
`IsStochasticallyDominated (P.map X) (Q.map Y)` and `f` is `MonotoneOn` an arbitrary (not
necessarily Borel) set `J ⊆ ℝ` supporting `X` and `Y` almost surely, with `f ∘ X ∈ L¹(P)` and
`f ∘ Y ∈ L¹(Q)`, then `∫ ω, f (X ω) ∂P ≤ ∫ ω', f (Y ω') ∂Q`. -/
theorem integral_le_of_monotoneOn_of_isStochasticallyDominated {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y Q)
    (hdom : IsStochasticallyDominated (P.map X) (Q.map Y))
    {J : Set ℝ} (hXJ : ∀ᵐ ω ∂P, X ω ∈ J) (hYJ : ∀ᵐ ω' ∂Q, Y ω' ∈ J)
    {f : ℝ → ℝ} (hf : MonotoneOn f J)
    (hfX : Integrable (f ∘ X) P) (hfY : Integrable (f ∘ Y) Q) :
    ∫ ω, f (X ω) ∂P ≤ ∫ ω', f (Y ω') ∂Q := by
  let g : ℝ → EReal := fun x ↦ ⨆ (y : ℝ) (_ : y ∈ J ∧ y ≤ x), (f y : EReal)
  have hg_mono : Monotone g := fun _ x' hxy ↦
    iSup₂_le fun z hz ↦ le_iSup₂ (f := fun y : ℝ ↦ fun _ : y ∈ J ∧ y ≤ x' ↦ (f y : EReal))
      z ⟨hz.1, hz.2.trans hxy⟩
  have hg_eq : ∀ x ∈ J, g x = (f x : EReal) := fun x hx ↦
    le_antisymm (iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr (hf hy.1 hx hy.2))
      (le_iSup₂ (f := fun y : ℝ ↦ fun _ : y ∈ J ∧ y ≤ x ↦ (f y : EReal)) x ⟨hx, le_rfl⟩)
  let gPos : ℝ → ℝ≥0∞ := fun x ↦ (g x).toENNReal
  let gNeg : ℝ → ℝ≥0∞ := fun x ↦ ⨅ (y : ℝ) (_ : y ∈ J ∧ y ≤ x), ENNReal.ofReal (-f y)
  have hgPos_mono : Monotone gPos := fun _ _ hxy ↦ EReal.toENNReal_le_toENNReal (hg_mono hxy)
  have hgNeg_anti : Antitone gNeg := fun _ x' hxy ↦
    le_iInf₂ fun y hy ↦ iInf₂_le (f := fun y : ℝ ↦ fun _ : y ∈ J ∧ y ≤ x' ↦ ENNReal.ofReal (-f y))
      y ⟨hy.1, hy.2.trans hxy⟩
  have hPos_eq : ∀ x ∈ J, gPos x = ENNReal.ofReal (f x) := fun x hx ↦ by
    simp only [gPos, hg_eq x hx, EReal.real_coe_toENNReal]
  have hNeg_eq : ∀ x ∈ J, gNeg x = ENNReal.ofReal (-f x) := fun x hx ↦
    le_antisymm (iInf₂_le (f := fun y : ℝ ↦ fun _ : y ∈ J ∧ y ≤ x ↦ ENNReal.ofReal (-f y))
      x ⟨hx, le_rfl⟩)
      (le_iInf₂ fun y hy ↦ ENNReal.ofReal_le_ofReal (neg_le_neg (hf hy.1 hx hy.2)))
  have hPos_le : ∫⁻ ω, ENNReal.ofReal (f (X ω)) ∂P ≤ ∫⁻ ω', ENNReal.ofReal (f (Y ω')) ∂Q := by
    rw [lintegral_ofReal_comp_eq_of_ae_mem hXJ hX_meas hgPos_mono.measurable hPos_eq,
      lintegral_ofReal_comp_eq_of_ae_mem hYJ hY_meas hgPos_mono.measurable hPos_eq]
    exact hdom.lintegral_le_of_monotone hgPos_mono hgPos_mono.measurable
  have hNeg_le : ∫⁻ ω', ENNReal.ofReal (-f (Y ω')) ∂Q ≤ ∫⁻ ω, ENNReal.ofReal (-f (X ω)) ∂P := by
    rw [lintegral_ofReal_comp_eq_of_ae_mem hXJ hX_meas hgNeg_anti.measurable hNeg_eq,
      lintegral_ofReal_comp_eq_of_ae_mem hYJ hY_meas hgNeg_anti.measurable hNeg_eq]
    exact hdom.lintegral_le_of_antitone hgNeg_anti hgNeg_anti.measurable
  change ∫ ω, (f ∘ X) ω ∂P ≤ ∫ ω', (f ∘ Y) ω' ∂Q
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfX,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfY]
  exact sub_le_sub (ENNReal.toReal_mono hfY.lintegral_lt_top.ne hPos_le)
    (ENNReal.toReal_mono hfX.neg.lintegral_lt_top.ne hNeg_le)

/-- Dual `AntitoneOn` expectation inequality under first-order stochastic dominance. -/
theorem integral_le_of_antitoneOn_of_isStochasticallyDominated {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y Q)
    (hdom : IsStochasticallyDominated (P.map X) (Q.map Y))
    {J : Set ℝ} (hXJ : ∀ᵐ ω ∂P, X ω ∈ J) (hYJ : ∀ᵐ ω' ∂Q, Y ω' ∈ J)
    {f : ℝ → ℝ} (hf : AntitoneOn f J)
    (hfX : Integrable (f ∘ X) P) (hfY : Integrable (f ∘ Y) Q) :
    ∫ ω', f (Y ω') ∂Q ≤ ∫ ω, f (X ω) ∂P := by
  have h := integral_le_of_monotoneOn_of_isStochasticallyDominated hX_meas hY_meas hdom
    hXJ hYJ hf.neg hfX.neg hfY.neg
  change ∫ ω, -f (X ω) ∂P ≤ ∫ ω', -f (Y ω') ∂Q at h
  rw [integral_neg, integral_neg] at h
  linarith

/-- **Chebyshev's $L^1$ covariance inequality (monotone–antitone)**: if `X` takes values in `J`
almost surely under a probability measure `P`, `f` is `MonotoneOn` `J`, `g` is `AntitoneOn` `J`,
and `f ∘ X`, `g ∘ X`, and `ω ↦ f (X ω) * g (X ω)` are all `P`-integrable, then
`∫ ω, f (X ω) * g (X ω) ∂P ≤ (∫ ω, f (X ω) ∂P) * (∫ ω, g (X ω) ∂P)`. -/
theorem integral_mul_le_mul_integral_of_monotoneOn_antitoneOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {J : Set ℝ}
    (hXJ : ∀ᵐ ω ∂P, X ω ∈ J) {f g : ℝ → ℝ} (hf : MonotoneOn f J) (hg : AntitoneOn g J)
    (hfX : Integrable (f ∘ X) P) (hgX : Integrable (g ∘ X) P)
    (hfgX : Integrable (fun ω ↦ f (X ω) * g (X ω)) P) :
    ∫ ω, f (X ω) * g (X ω) ∂P ≤ (∫ ω, f (X ω) ∂P) * (∫ ω, g (X ω) ∂P) := by
  let F : Ω → ℝ := f ∘ X
  let G : Ω → ℝ := g ∘ X
  have h11 : Integrable (fun p : Ω × Ω ↦ F p.1 * G p.1) (P.prod P) := hfgX.comp_fst P
  have h22 : Integrable (fun p : Ω × Ω ↦ F p.2 * G p.2) (P.prod P) := hfgX.comp_snd P
  have h12 : Integrable (fun p : Ω × Ω ↦ F p.1 * G p.2) (P.prod P) := hfX.mul_prod hgX
  have h21 : Integrable (fun p : Ω × Ω ↦ F p.2 * G p.1) (P.prod P) := h12.swap
  have h1 : ∀ᵐ p : Ω × Ω ∂(P.prod P), X p.1 ∈ J :=
    (measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae hXJ
  have h2 : ∀ᵐ p : Ω × Ω ∂(P.prod P), X p.2 ∈ J :=
    (measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving.ae hXJ
  have h_ae : ∀ᵐ p : Ω × Ω ∂(P.prod P), (F p.1 - F p.2) * (G p.1 - G p.2) ≤ 0 := by
    filter_upwards [h1, h2] with p hp1 hp2
    rcases le_total (X p.1) (X p.2) with hle | hge
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf hp1 hp2 hle))
        (sub_nonneg.mpr (hg hp1 hp2 hle))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hf hp2 hp1 hge))
        (sub_nonpos.mpr (hg hp2 hp1 hge))
  have h_nonpos : ∫ p : Ω × Ω, (F p.1 - F p.2) * (G p.1 - G p.2) ∂(P.prod P) ≤ 0 :=
    integral_nonpos_of_ae h_ae
  have hexpand : (fun p : Ω × Ω ↦ (F p.1 - F p.2) * (G p.1 - G p.2)) =
      fun p : Ω × Ω ↦ (F p.1 * G p.1 - F p.1 * G p.2) + (F p.2 * G p.2 - F p.2 * G p.1) := by
    ext p
    ring
  have h21_eq : ∫ p : Ω × Ω, F p.2 * G p.1 ∂(P.prod P) = (∫ ω, F ω ∂P) * ∫ ω, G ω ∂P := by
    calc ∫ p : Ω × Ω, F p.2 * G p.1 ∂(P.prod P)
        = ∫ p : Ω × Ω, G p.1 * F p.2 ∂(P.prod P) := by congr with p; ring
      _ = (∫ ω, G ω ∂P) * ∫ ω, F ω ∂P := integral_prod_mul G F
      _ = (∫ ω, F ω ∂P) * ∫ ω, G ω ∂P := mul_comm _ _
  have hint_eq : ∫ p : Ω × Ω, (F p.1 - F p.2) * (G p.1 - G p.2) ∂(P.prod P) =
      2 * (∫ ω, F ω * G ω ∂P - (∫ ω, F ω ∂P) * ∫ ω, G ω ∂P) := by
    calc ∫ p : Ω × Ω, (F p.1 - F p.2) * (G p.1 - G p.2) ∂(P.prod P)
        = ∫ p : Ω × Ω, (F p.1 * G p.1 - F p.1 * G p.2) +
            (F p.2 * G p.2 - F p.2 * G p.1) ∂(P.prod P) := by rw [hexpand]
      _ = (∫ p : Ω × Ω, F p.1 * G p.1 - F p.1 * G p.2 ∂(P.prod P)) +
            ∫ p : Ω × Ω, F p.2 * G p.2 - F p.2 * G p.1 ∂(P.prod P) :=
            integral_add (h11.sub h12) (h22.sub h21)
      _ = ((∫ p : Ω × Ω, F p.1 * G p.1 ∂(P.prod P)) -
              ∫ p : Ω × Ω, F p.1 * G p.2 ∂(P.prod P)) +
            ((∫ p : Ω × Ω, F p.2 * G p.2 ∂(P.prod P)) -
              ∫ p : Ω × Ω, F p.2 * G p.1 ∂(P.prod P)) := by
            rw [integral_sub h11 h12, integral_sub h22 h21]
      _ = 2 * (∫ ω, F ω * G ω ∂P - (∫ ω, F ω ∂P) * ∫ ω, G ω ∂P) := by
            rw [integral_fun_fst (fun ω ↦ F ω * G ω), integral_fun_snd (fun ω ↦ F ω * G ω),
              integral_prod_mul F G, h21_eq, probReal_univ, one_smul]
            ring
  simp only [F, G, Function.comp_apply] at h_nonpos hint_eq
  linarith [h_nonpos, hint_eq]

/-- Symmetric antitone–monotone form of Chebyshev's $L^1$ covariance inequality. -/
theorem integral_mul_le_mul_integral_of_antitoneOn_monotoneOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {J : Set ℝ}
    (hXJ : ∀ᵐ ω ∂P, X ω ∈ J) {f g : ℝ → ℝ} (hf : AntitoneOn f J) (hg : MonotoneOn g J)
    (hfX : Integrable (f ∘ X) P) (hgX : Integrable (g ∘ X) P)
    (hfgX : Integrable (fun ω ↦ f (X ω) * g (X ω)) P) :
    ∫ ω, f (X ω) * g (X ω) ∂P ≤ (∫ ω, f (X ω) ∂P) * (∫ ω, g (X ω) ∂P) := by
  have h := integral_mul_le_mul_integral_of_monotoneOn_antitoneOn hXJ hg hf hgX hfX
    (by simpa only [mul_comm] using hfgX)
  simpa only [mul_comm] using h

/-- **Chebyshev's $L^1$ covariance inequality (comonotone)**: if `f` and `g` are both
`MonotoneOn` a set `J` supporting `X` almost surely, and `f ∘ X`, `g ∘ X`, and
`ω ↦ f (X ω) * g (X ω)` are `P`-integrable, then
`(∫ ω, f (X ω) ∂P) * (∫ ω, g (X ω) ∂P) ≤ ∫ ω, f (X ω) * g (X ω) ∂P`. -/
theorem mul_integral_le_integral_mul_of_monotoneOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {J : Set ℝ}
    (hXJ : ∀ᵐ ω ∂P, X ω ∈ J) {f g : ℝ → ℝ} (hf : MonotoneOn f J) (hg : MonotoneOn g J)
    (hfX : Integrable (f ∘ X) P) (hgX : Integrable (g ∘ X) P)
    (hfgX : Integrable (fun ω ↦ f (X ω) * g (X ω)) P) :
    (∫ ω, f (X ω) ∂P) * (∫ ω, g (X ω) ∂P) ≤ ∫ ω, f (X ω) * g (X ω) ∂P := by
  have hfg_neg : Integrable (fun ω ↦ f (X ω) * (-g) (X ω)) P :=
    hfgX.neg.congr (ae_of_all P fun ω ↦ (mul_neg _ _).symm)
  have h := integral_mul_le_mul_integral_of_monotoneOn_antitoneOn hXJ hf hg.neg hfX hgX.neg hfg_neg
  simp only [mul_neg, integral_neg] at h
  linarith

/-- Dual comonotone $L^1$ Chebyshev inequality for two `AntitoneOn` functions on `J`. -/
theorem mul_integral_le_integral_mul_of_antitoneOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {J : Set ℝ}
    (hXJ : ∀ᵐ ω ∂P, X ω ∈ J) {f g : ℝ → ℝ} (hf : AntitoneOn f J) (hg : AntitoneOn g J)
    (hfX : Integrable (f ∘ X) P) (hgX : Integrable (g ∘ X) P)
    (hfgX : Integrable (fun ω ↦ f (X ω) * g (X ω)) P) :
    (∫ ω, f (X ω) ∂P) * (∫ ω, g (X ω) ∂P) ≤ ∫ ω, f (X ω) * g (X ω) ∂P := by
  have hfg_neg : Integrable (fun ω ↦ (-f) (X ω) * g (X ω)) P :=
    hfgX.neg.congr (ae_of_all P fun ω ↦ (neg_mul _ _).symm)
  have h := integral_mul_le_mul_integral_of_monotoneOn_antitoneOn hXJ hf.neg hg hfX.neg hgX hfg_neg
  simp only [neg_mul, integral_neg] at h
  linarith

/-- **Stochastic-order Chebyshev $L^1$ inequality**: if `IsStochasticallyDominated (P.map X)
(Q.map Y)`, `f` is `MonotoneOn` `J`, `g` is `AntitoneOn` `J`, `X` and `Y` take values in `J`
almost surely, `f ∘ X, g ∘ X, (f ∘ X) * (g ∘ X) ∈ L¹(P)`, `f ∘ Y ∈ L¹(Q)`, and
`0 ≤ ∫ ω, g (X ω) ∂P`, then
`∫ ω, f (X ω) * g (X ω) ∂P ≤ (∫ ω', f (Y ω') ∂Q) * (∫ ω, g (X ω) ∂P)`. -/
theorem integral_mul_le_mul_integral_of_isStochasticallyDominated {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y Q)
    (hdom : IsStochasticallyDominated (P.map X) (Q.map Y))
    {J : Set ℝ} (hXJ : ∀ᵐ ω ∂P, X ω ∈ J) (hYJ : ∀ᵐ ω' ∂Q, Y ω' ∈ J)
    {f g : ℝ → ℝ} (hf : MonotoneOn f J) (hg : AntitoneOn g J)
    (hfX : Integrable (f ∘ X) P) (hgX : Integrable (g ∘ X) P)
    (hfgX : Integrable (fun ω ↦ f (X ω) * g (X ω)) P)
    (hfY : Integrable (f ∘ Y) Q) (hg_int_nonneg : 0 ≤ ∫ ω, g (X ω) ∂P) :
    ∫ ω, f (X ω) * g (X ω) ∂P ≤ (∫ ω', f (Y ω') ∂Q) * (∫ ω, g (X ω) ∂P) := by
  have h1 := integral_mul_le_mul_integral_of_monotoneOn_antitoneOn hXJ hf hg hfX hgX hfgX
  have h2 := integral_le_of_monotoneOn_of_isStochasticallyDominated hX_meas hY_meas hdom
    hXJ hYJ hf hfX hfY
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hg_int_nonneg)

/-- Variant of `ProbabilityTheory.integral_mul_le_mul_integral_of_isStochasticallyDominated`
assuming pointwise nonnegativity `∀ x ∈ J, 0 ≤ g x`. -/
theorem integral_mul_le_mul_integral_of_isStochasticallyDominated_of_nonnegOn {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y Q)
    (hdom : IsStochasticallyDominated (P.map X) (Q.map Y))
    {J : Set ℝ} (hXJ : ∀ᵐ ω ∂P, X ω ∈ J) (hYJ : ∀ᵐ ω' ∂Q, Y ω' ∈ J)
    {f g : ℝ → ℝ} (hf : MonotoneOn f J) (hg : AntitoneOn g J) (hg_nn : ∀ x ∈ J, 0 ≤ g x)
    (hfX : Integrable (f ∘ X) P) (hgX : Integrable (g ∘ X) P)
    (hfgX : Integrable (fun ω ↦ f (X ω) * g (X ω)) P) (hfY : Integrable (f ∘ Y) Q) :
    ∫ ω, f (X ω) * g (X ω) ∂P ≤ (∫ ω', f (Y ω') ∂Q) * (∫ ω, g (X ω) ∂P) :=
  integral_mul_le_mul_integral_of_isStochasticallyDominated hX_meas hY_meas hdom hXJ hYJ hf hg
    hfX hgX hfgX hfY (integral_nonneg_of_ae (hXJ.mono fun ω hω ↦ hg_nn (X ω) hω))

/-- Reversed-CDF variant of
`ProbabilityTheory.integral_mul_le_mul_integral_of_isStochasticallyDominated`. -/
theorem integral_mul_le_mul_integral_of_cdf_le {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y Q)
    (hcdf : ∀ x : ℝ, cdf (Q.map Y) x ≤ cdf (P.map X) x)
    {J : Set ℝ} (hXJ : ∀ᵐ ω ∂P, X ω ∈ J) (hYJ : ∀ᵐ ω' ∂Q, Y ω' ∈ J)
    {f g : ℝ → ℝ} (hf : MonotoneOn f J) (hg : AntitoneOn g J)
    (hfX : Integrable (f ∘ X) P) (hgX : Integrable (g ∘ X) P)
    (hfgX : Integrable (fun ω ↦ f (X ω) * g (X ω)) P)
    (hfY : Integrable (f ∘ Y) Q) (hg_int_nonneg : 0 ≤ ∫ ω, g (X ω) ∂P) :
    ∫ ω, f (X ω) * g (X ω) ∂P ≤ (∫ ω', f (Y ω') ∂Q) * (∫ ω, g (X ω) ∂P) :=
  integral_mul_le_mul_integral_of_isStochasticallyDominated hX_meas hY_meas
    ((isStochasticallyDominated_iff_cdf_le (P.map X) (Q.map Y)).mpr hcdf)
    hXJ hYJ hf hg hfX hgX hfgX hfY hg_int_nonneg

/-- Reversed-CDF variant of
`ProbabilityTheory.integral_mul_le_mul_integral_of_isStochasticallyDominated` assuming
`∀ x ∈ J, 0 ≤ g x`. -/
theorem integral_mul_le_mul_integral_of_cdf_le_of_nonnegOn {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y Q)
    (hcdf : ∀ x : ℝ, cdf (Q.map Y) x ≤ cdf (P.map X) x)
    {J : Set ℝ} (hXJ : ∀ᵐ ω ∂P, X ω ∈ J) (hYJ : ∀ᵐ ω' ∂Q, Y ω' ∈ J)
    {f g : ℝ → ℝ} (hf : MonotoneOn f J) (hg : AntitoneOn g J) (hg_nn : ∀ x ∈ J, 0 ≤ g x)
    (hfX : Integrable (f ∘ X) P) (hgX : Integrable (g ∘ X) P)
    (hfgX : Integrable (fun ω ↦ f (X ω) * g (X ω)) P) (hfY : Integrable (f ∘ Y) Q) :
    ∫ ω, f (X ω) * g (X ω) ∂P ≤ (∫ ω', f (Y ω') ∂Q) * (∫ ω, g (X ω) ∂P) :=
  integral_mul_le_mul_integral_of_cdf_le hX_meas hY_meas hcdf hXJ hYJ hf hg hfX hgX hfgX hfY
    (integral_nonneg_of_ae (hXJ.mono fun ω hω ↦ hg_nn (X ω) hω))

end ChebyshevL1

/-! ### 3. Poisson Edmundson–Madansky Lower Bounds -/

section PoissonEdmundsonMadansky

private lemma concaveOn_nonneg_le_mul_natCast {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf_mono : MonotoneOn f (Set.Ici 0)) (hf0 : f 0 = 0)
    (k : ℕ) : 0 ≤ f k ∧ f k ≤ f 1 * k := by
  have hk0 : 0 ≤ f k := by
    rw [← hf0]
    exact hf_mono (Set.mem_Ici.mpr le_rfl) (Nat.cast_nonneg k) (Nat.cast_nonneg k)
  refine ⟨hk0, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [hf0]
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have ha : 0 ≤ 1 - 1 / (k : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hk_real (by positivity))
  have hb : 0 ≤ 1 / (k : ℝ) := by positivity
  have hab : (1 - 1 / (k : ℝ)) + 1 / (k : ℝ) = 1 := by ring
  have hconc := hf_conc.2 (Set.mem_Ici.mpr le_rfl) (Nat.cast_nonneg k) ha hb hab
  have hpt : (1 - 1 / (k : ℝ)) • (0 : ℝ) + (1 / (k : ℝ)) • (k : ℝ) = 1 := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    field_simp
  rw [hpt, smul_eq_mul, smul_eq_mul, hf0, mul_zero, zero_add] at hconc
  calc f k = (k : ℝ) * (1 / (k : ℝ) * f k) := by field_simp
    _ ≤ (k : ℝ) * f 1 := mul_le_mul_of_nonneg_left hconc (Nat.cast_nonneg k)
    _ = f 1 * (k : ℝ) := mul_comm _ _

/-- Every concave, monotone function `f : ℝ → ℝ` on `[0, ∞)` with `f 0 = 0` grows at most linearly
and is therefore integrable under `poissonMeasure r` for every rate `r : ℝ≥0`. -/
theorem integrable_natCast_poissonMeasure_of_concaveOn {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf_mono : MonotoneOn f (Set.Ici 0)) (hf0 : f 0 = 0)
    (r : ℝ≥0) : Integrable (fun k : ℕ ↦ f k) (poissonMeasure r) := by
  have h_id : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r) := by
    simpa only [Real.rpow_one] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
  refine (h_id.const_mul (f 1)).mono' Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun k ↦ ?_)
  obtain ⟨h0, hle⟩ := concaveOn_nonneg_le_mul_natCast hf_conc hf_mono hf0 k
  rw [Real.norm_of_nonneg h0]
  exact hle

/-- Zero-reset truncated Poisson measure on `ℕ`: the pushforward of `poissonMeasure γ` under
`k ↦ if k ≤ m + 1 then k else 0`. -/
@[expose] noncomputable def truncatedPoissonMeasure (γ : ℝ≥0) (m : ℕ) : Measure ℕ :=
  (poissonMeasure γ).map (fun k ↦ if k ≤ m + 1 then k else 0)

/-- Definitional unfolding of `ProbabilityTheory.truncatedPoissonMeasure`. -/
theorem truncatedPoissonMeasure_def (γ : ℝ≥0) (m : ℕ) :
    truncatedPoissonMeasure γ m = (poissonMeasure γ).map (fun k ↦ if k ≤ m + 1 then k else 0) :=
  rfl

/-- `ProbabilityTheory.truncatedPoissonMeasure γ m` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_truncatedPoissonMeasure (γ : ℝ≥0) (m : ℕ) :
    IsProbabilityMeasure (truncatedPoissonMeasure γ m) := by
  rw [truncatedPoissonMeasure_def]
  infer_instance

private lemma preimage_truncNat_singleton_zero (m : ℕ) :
    (fun k : ℕ ↦ if k ≤ m + 1 then k else 0) ⁻¹' {0} = {0} ∪ Set.Ioi (m + 1) := by
  ext k
  simp only [mem_preimage, mem_singleton_iff, mem_union, mem_Ioi]
  split_ifs with hk
  · exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun hgt ↦ absurd hk hgt.not_ge⟩
  · exact ⟨fun _ ↦ Or.inr (lt_of_not_ge hk), fun _ ↦ rfl⟩

private lemma preimage_truncNat_singleton_Icc {m n : ℕ} (hn1 : 1 ≤ n) (hnm : n ≤ m + 1) :
    (fun k : ℕ ↦ if k ≤ m + 1 then k else 0) ⁻¹' {n} = {n} := by
  ext k
  simp only [mem_preimage, mem_singleton_iff]
  split_ifs with hk
  · rfl
  · exact ⟨fun h ↦ absurd (h ▸ hn1) (by omega), fun h ↦ absurd (h ▸ hnm) hk⟩

private lemma preimage_truncNat_singleton_gt {m n : ℕ} (hn : m + 1 < n) :
    (fun k : ℕ ↦ if k ≤ m + 1 then k else 0) ⁻¹' {n} = ∅ := by
  ext k
  simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
  split_ifs with hk <;> omega

/-- Singleton mass of `ProbabilityTheory.truncatedPoissonMeasure` at `0`:
`truncatedPoissonMeasure γ m {0} = poissonMeasure γ {0} + poissonMeasure γ (Set.Ioi (m + 1))`. -/
@[simp]
theorem truncatedPoissonMeasure_singleton_zero (γ : ℝ≥0) (m : ℕ) :
    truncatedPoissonMeasure γ m {0} =
      poissonMeasure γ {0} + poissonMeasure γ (Set.Ioi (m + 1)) := by
  rw [truncatedPoissonMeasure_def, Measure.map_apply Measurable.of_discrete .of_discrete,
    preimage_truncNat_singleton_zero, measure_union (by simp) .of_discrete]

/-- Real-valued singleton mass of `ProbabilityTheory.truncatedPoissonMeasure` at `0`. -/
@[simp]
theorem truncatedPoissonMeasure_real_singleton_zero (γ : ℝ≥0) (m : ℕ) :
    (truncatedPoissonMeasure γ m).real {0} =
      (poissonMeasure γ).real {0} + (poissonMeasure γ).real (Set.Ioi (m + 1)) := by
  simp only [measureReal_def, truncatedPoissonMeasure_singleton_zero]
  exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)

/-- Singleton mass of `ProbabilityTheory.truncatedPoissonMeasure` at `n ∈ [1, m + 1]`. -/
@[simp]
theorem truncatedPoissonMeasure_singleton_Icc (γ : ℝ≥0) {m n : ℕ}
    (hn1 : 1 ≤ n) (hnm : n ≤ m + 1) :
    truncatedPoissonMeasure γ m {n} = poissonMeasure γ {n} := by
  rw [truncatedPoissonMeasure_def, Measure.map_apply Measurable.of_discrete .of_discrete,
    preimage_truncNat_singleton_Icc hn1 hnm]

/-- Real-valued singleton mass of `ProbabilityTheory.truncatedPoissonMeasure` at `n ∈ [1, m + 1]`.
-/
@[simp]
theorem truncatedPoissonMeasure_real_singleton_Icc (γ : ℝ≥0) {m n : ℕ}
    (hn1 : 1 ≤ n) (hnm : n ≤ m + 1) :
    (truncatedPoissonMeasure γ m).real {n} = (poissonMeasure γ).real {n} := by
  simp only [measureReal_def, truncatedPoissonMeasure_singleton_Icc γ hn1 hnm]

/-- Singleton mass of `ProbabilityTheory.truncatedPoissonMeasure` vanishes above `m + 1`. -/
@[simp]
theorem truncatedPoissonMeasure_singleton_gt (γ : ℝ≥0) {m n : ℕ} (hn : m + 1 < n) :
    truncatedPoissonMeasure γ m {n} = 0 := by
  rw [truncatedPoissonMeasure_def, Measure.map_apply Measurable.of_discrete .of_discrete,
    preimage_truncNat_singleton_gt hn, measure_empty]

/-- Real-valued singleton mass of `ProbabilityTheory.truncatedPoissonMeasure` vanishes above
`m + 1`. -/
@[simp]
theorem truncatedPoissonMeasure_real_singleton_gt (γ : ℝ≥0) {m n : ℕ} (hn : m + 1 < n) :
    (truncatedPoissonMeasure γ m).real {n} = 0 := by
  simp only [measureReal_def, truncatedPoissonMeasure_singleton_gt γ hn, ENNReal.toReal_zero]

/-- `ProbabilityTheory.truncatedPoissonMeasure γ m` is supported on `{0, ..., m + 1}`. -/
theorem ae_le_truncatedPoissonMeasure (γ : ℝ≥0) (m : ℕ) :
    ∀ᵐ k ∂(truncatedPoissonMeasure γ m), k ≤ m + 1 := by
  rw [truncatedPoissonMeasure_def, ae_map_iff Measurable.of_discrete.aemeasurable .of_discrete]
  refine ae_of_all _ fun k ↦ ?_
  split_ifs with hk
  · exact hk
  · exact Nat.zero_le _

/-- `ProbabilityTheory.truncatedPoissonMeasure γ m` is stochastically dominated by
`poissonMeasure γ` on `ℕ`. -/
theorem isStochasticallyDominated_truncatedPoissonMeasure (γ : ℝ≥0) (m : ℕ) :
    IsStochasticallyDominated (truncatedPoissonMeasure γ m) (poissonMeasure γ) := by
  rw [isStochasticallyDominated_iff]
  refine ⟨by simp, fun U _ hU_upper ↦ ?_⟩
  rw [truncatedPoissonMeasure_def, Measure.map_apply Measurable.of_discrete .of_discrete]
  refine measure_mono fun k hk ↦ ?_
  refine hU_upper ?_ hk
  dsimp only
  split_ifs with hkm
  · exact le_rfl
  · exact Nat.zero_le k

/-- The real-valued cast of `ProbabilityTheory.truncatedPoissonMeasure γ m` is stochastically
dominated by `Po(ℝ, γ)`. -/
theorem isStochasticallyDominated_map_cast_truncatedPoissonMeasure (γ : ℝ≥0) (m : ℕ) :
    IsStochasticallyDominated ((truncatedPoissonMeasure γ m).map (Nat.cast : ℕ → ℝ))
      ((poissonMeasure γ).map (Nat.cast : ℕ → ℝ)) :=
  (isStochasticallyDominated_truncatedPoissonMeasure γ m).map Nat.mono_cast Measurable.of_discrete

private lemma truncatedPoissonMeasure_eq_sum_dirac (γ : ℝ≥0) (m : ℕ) :
    truncatedPoissonMeasure γ m =
      ∑ k ∈ Finset.Iic (m + 1), truncatedPoissonMeasure γ m {k} • Measure.dirac k := by
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  by_cases hn : n ≤ m + 1
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn
      simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, hbn]
    · intro hmem
      exact absurd (Finset.mem_Iic.mpr hn) hmem
  · have hn' : m + 1 < n := lt_of_not_ge hn
    rw [truncatedPoissonMeasure_singleton_gt γ hn']
    symm
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbn : b ≠ n := ((Finset.mem_Iic.mp hb).trans_lt hn').ne
    simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, hbn]

/-- Every function `h : ℕ → E` is integrable with respect to
`ProbabilityTheory.truncatedPoissonMeasure γ m`. -/
theorem integrable_truncatedPoissonMeasure {E : Type*} [NormedAddCommGroup E]
    (γ : ℝ≥0) (m : ℕ) (h : ℕ → E) : Integrable h (truncatedPoissonMeasure γ m) := by
  rw [truncatedPoissonMeasure_eq_sum_dirac]
  exact integrable_finsetSum_measure.mpr fun k _ ↦
    (integrable_dirac eNorm_lt_top).smul_measure (measure_ne_top _ _)

/-- Exact finite-sum expectation formula for `ProbabilityTheory.truncatedPoissonMeasure γ m`. -/
theorem integral_truncatedPoissonMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (γ : ℝ≥0) (m : ℕ) (h : ℕ → E) :
    ∫ k : ℕ, h k ∂(truncatedPoissonMeasure γ m) =
      ∑ k ∈ Finset.Iic (m + 1), (truncatedPoissonMeasure γ m).real {k} • h k := by
  conv_lhs => rw [truncatedPoissonMeasure_eq_sum_dirac]
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, measureReal_def]
  · exact fun k _ ↦ (integrable_dirac eNorm_lt_top).smul_measure (measure_ne_top _ _)

/-- Mean of `ProbabilityTheory.truncatedPoissonMeasure γ m` as a finite Poisson-weighted sum. -/
theorem integral_natCast_truncatedPoissonMeasure (γ : ℝ≥0) (m : ℕ) :
    ∫ k : ℕ, (k : ℝ) ∂(truncatedPoissonMeasure γ m) =
      ∑ k ∈ Finset.Icc 1 (m + 1), (k : ℝ) * (poissonMeasure γ).real {k} := by
  rw [integral_truncatedPoissonMeasure]
  have hIic : Finset.Iic (m + 1) = insert 0 (Finset.Icc 1 (m + 1)) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hIic, Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero, smul_eq_mul, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [truncatedPoissonMeasure_real_singleton_Icc γ hk.1 hk.2, mul_comm]

/-- Closed-form mean of `ProbabilityTheory.truncatedPoissonMeasure γ m`:
`∫ k : ℕ, (k : ℝ) ∂(truncatedPoissonMeasure γ m) = (γ : ℝ) * (poissonMeasure γ).real (Set.Iic m)`.
-/
theorem integral_natCast_truncatedPoissonMeasure_eq_mul_measureReal_Iic (γ : ℝ≥0) (m : ℕ) :
    ∫ k : ℕ, (k : ℝ) ∂(truncatedPoissonMeasure γ m) =
      (γ : ℝ) * (poissonMeasure γ).real (Set.Iic m) := by
  rw [integral_natCast_truncatedPoissonMeasure]
  have h_term : ∀ k ∈ Finset.Icc 1 (m + 1),
      (k : ℝ) * (poissonMeasure γ).real {k} = (γ : ℝ) * (poissonMeasure γ).real {k - 1} := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk.1
    rw [Nat.add_sub_cancel, poissonMeasure_real_singleton, poissonMeasure_real_singleton,
      Nat.factorial_succ, pow_succ]
    push_cast
    have hj : (j ! : ℝ) ≠ 0 := by positivity
    have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum]
  congr 1
  have h_bij : ∑ k ∈ Finset.Icc 1 (m + 1), (poissonMeasure γ).real {k - 1} =
      ∑ j ∈ Finset.range (m + 1), (poissonMeasure γ).real {j} :=
    Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        rw [Finset.mem_Icc] at hk₁ hk₂
        omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
        Nat.add_sub_cancel j 1⟩)
      (fun _ _ ↦ rfl)
  rw [h_bij, Nat.range_succ_eq_Iic, ← Finset.coe_Iic, ← sum_measureReal_singleton]

/-- The mean of `ProbabilityTheory.truncatedPoissonMeasure γ m` is nonnegative. -/
theorem integral_natCast_truncatedPoissonMeasure_nonneg (γ : ℝ≥0) (m : ℕ) :
    0 ≤ ∫ k : ℕ, (k : ℝ) ∂(truncatedPoissonMeasure γ m) := by
  rw [integral_natCast_truncatedPoissonMeasure_eq_mul_measureReal_Iic]
  exact mul_nonneg γ.coe_nonneg measureReal_nonneg

/-- The mean of `ProbabilityTheory.truncatedPoissonMeasure γ m` is at most `γ`. -/
theorem integral_natCast_truncatedPoissonMeasure_le (γ : ℝ≥0) (m : ℕ) :
    ∫ k : ℕ, (k : ℝ) ∂(truncatedPoissonMeasure γ m) ≤ γ := by
  rw [integral_natCast_truncatedPoissonMeasure_eq_mul_measureReal_Iic]
  exact mul_le_of_le_one_right γ.coe_nonneg measureReal_le_one

/-- For `0 < γ`, the mean of `ProbabilityTheory.truncatedPoissonMeasure γ m` is strictly positive.
-/
theorem integral_natCast_truncatedPoissonMeasure_pos {γ : ℝ≥0} (hγ : 0 < γ) (m : ℕ) :
    0 < ∫ k : ℕ, (k : ℝ) ∂(truncatedPoissonMeasure γ m) := by
  rw [integral_natCast_truncatedPoissonMeasure_eq_mul_measureReal_Iic]
  have h0_le : (poissonMeasure γ).real {0} ≤ (poissonMeasure γ).real (Set.Iic m) :=
    measureReal_mono (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr (Nat.zero_le m)))
  have hpos : 0 < (poissonMeasure γ).real (Set.Iic m) :=
    lt_of_lt_of_le (poissonMeasure_real_singleton_pos 0 hγ) h0_le
  exact mul_pos (NNReal.coe_pos.mpr hγ) hpos

/-- **Poisson Edmundson–Madansky binomial-coupling lower bound (integer threshold)**: for any
concave, monotone function `f : ℝ → ℝ` on `[0, ∞)` with `f 0 = 0`, any `1 ≤ m`, and `(m : ℝ) ≤ γ`,
`(1 - Real.exp (-1)) * f m ≤ ∫ k : ℕ, f k ∂poissonMeasure γ.toNNReal`. -/
theorem poisson_edmundson_madansky_binomial_nat {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf_mono : MonotoneOn f (Set.Ici 0)) (hf0 : f 0 = 0)
    {m : ℕ} (hm : 1 ≤ m) {γ : ℝ} (hmγ : (m : ℝ) ≤ γ) :
    (1 - Real.exp (-1)) * f m ≤ ∫ k : ℕ, f k ∂poissonMeasure γ.toNNReal := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hγ_nonneg : 0 ≤ γ := (Nat.cast_nonneg m).trans hmγ
  let P : Measure (Fin m → ℕ) := Measure.pi fun _ ↦ poissonMeasure 1
  let X : Fin m → (Fin m → ℕ) → ℕ := fun i ω ↦ ω i
  let S : (Fin m → ℕ) → ℕ := fun ω ↦ ∑ i : Fin m, X i ω
  let B : (Fin m → ℕ) → ℕ := fun ω ↦ ∑ i : Fin m, min (X i ω) 1
  have hX_law (i : Fin m) : HasLaw (X i) (poissonMeasure 1) P :=
    (measurePreserving_eval (fun _ : Fin m ↦ poissonMeasure 1) i).hasLaw
  have hX_indep : iIndepFun X P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hS_law : HasLaw S (poissonMeasure (m : ℝ≥0)) P := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
      hX_indep.hasLaw_sum_poissonMeasure (s := Finset.univ) fun i _ ↦ hX_law i
  have hB_le_m (ω : Fin m → ℕ) : B ω ≤ m := by
    calc B ω ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ ↦ min_le_right _ _
      _ = m := by simp
  have hB_supp : ∀ᵐ ω ∂P, (B ω : ℝ) ∈ Set.Icc (0 : ℝ) m :=
    ae_of_all P fun ω ↦ ⟨Nat.cast_nonneg _, by exact_mod_cast hB_le_m ω⟩
  have hB_le_S (ω : Fin m → ℕ) : B ω ≤ S ω :=
    Finset.sum_le_sum fun i _ ↦ min_le_left _ _
  have h_min_int : ∫ k : ℕ, ((min k 1 : ℕ) : ℝ) ∂poissonMeasure 1 = 1 - Real.exp (-1) := by
    have hind : (fun k : ℕ ↦ ((min k 1 : ℕ) : ℝ)) =
        ({0} : Set ℕ)ᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
      ext k
      cases k with
      | zero => simp
      | succ k => simp
    rw [hind, integral_indicator (MeasurableSingletonClass.measurableSet_singleton 0).compl,
      setIntegral_const, smul_eq_mul, mul_one,
      probReal_compl_eq_one_sub (MeasurableSingletonClass.measurableSet_singleton 0),
      TauCeti.Probability.poissonMeasure_real_singleton_zero, NNReal.coe_one]
  have hB_mean : ∫ ω, (B ω : ℝ) ∂P = (m : ℝ) * (1 - Real.exp (-1)) := by
    have hsum : (fun ω ↦ (B ω : ℝ)) = fun ω ↦ ∑ i : Fin m, ((min (X i ω) 1 : ℕ) : ℝ) := by
      ext ω
      simp [B]
    have h_int_i (i : Fin m) : Integrable (fun ω ↦ ((min (X i ω) 1 : ℕ) : ℝ)) P :=
      (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
        (ae_of_all P fun ω ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast min_le_right (X i ω) 1)
    rw [hsum, integral_finsetSum Finset.univ fun i _ ↦ h_int_i i]
    have hterm (i : Fin m) :
        ∫ ω, ((min (X i ω) 1 : ℕ) : ℝ) ∂P = 1 - Real.exp (-1) := by
      rw [← h_min_int]
      exact (hX_law i).integral_comp (f := fun k : ℕ ↦ ((min k 1 : ℕ) : ℝ))
        Measurable.of_discrete.aestronglyMeasurable
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfB_int : Integrable (fun ω ↦ f (B ω)) P := by
    refine (integrable_const (f m)).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    have h0 : 0 ≤ f (B ω) := (concaveOn_nonneg_le_mul_natCast hf_conc hf_mono hf0 (B ω)).1
    rw [Real.norm_of_nonneg h0]
    exact hf_mono (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hB_le_m ω)
  have hfS_int : Integrable (fun ω ↦ f (S ω)) P :=
    hS_law.integrable_fun_comp
      (integrable_natCast_poissonMeasure_of_concaveOn hf_conc hf_mono hf0 m)
  have hEM := edmundson_madansky_concaveOn (X := fun ω ↦ (B ω : ℝ)) hm_pos hB_supp
    Measurable.of_discrete.aestronglyMeasurable
    (hf_conc.subset Set.Icc_subset_Ici_self (convex_Icc 0 (m : ℝ))) hfB_int
  simp only [hf0, zero_add, sub_zero, hB_mean] at hEM
  have hLHS : (1 - Real.exp (-1)) * f m =
      ((m : ℝ) * (1 - Real.exp (-1))) * (f m / (m : ℝ)) := by
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    field_simp [hm_ne]
  have hBS_int : ∫ ω, f (B ω) ∂P ≤ ∫ ω, f (S ω) ∂P :=
    integral_mono hfB_int hfS_int fun ω ↦
      hf_mono (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hB_le_S ω)
  have hS_eq : ∫ ω, f (S ω) ∂P = ∫ k : ℕ, f k ∂poissonMeasure (m : ℝ≥0) :=
    hS_law.integral_comp (f := fun k : ℕ ↦ f k) Measurable.of_discrete.aestronglyMeasurable
  have hmγ_nn : (m : ℝ≥0) ≤ γ.toNNReal := by
    exact_mod_cast (show (m : ℝ) ≤ (γ.toNNReal : ℝ) by simpa [Real.coe_toNNReal γ hγ_nonneg])
  have hdom : IsStochasticallyDominated ((poissonMeasure (m : ℝ≥0)).map (Nat.cast : ℕ → ℝ))
      ((poissonMeasure γ.toNNReal).map (Nat.cast : ℕ → ℝ)) :=
    (isStochasticallyDominated_iff_cdf_le _ _).mpr fun x ↦
      TauCeti.Probability.cdf_map_cast_poissonMeasure_le hmγ_nn x
  have hPo_le : ∫ k : ℕ, f k ∂poissonMeasure (m : ℝ≥0) ≤
      ∫ k : ℕ, f k ∂poissonMeasure γ.toNNReal :=
    integral_le_of_monotoneOn_of_isStochasticallyDominated
      (X := (Nat.cast : ℕ → ℝ)) (Y := (Nat.cast : ℕ → ℝ))
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable hdom
      (ae_of_all _ fun k ↦ Nat.cast_nonneg k) (ae_of_all _ fun k ↦ Nat.cast_nonneg k) hf_mono
      (integrable_natCast_poissonMeasure_of_concaveOn hf_conc hf_mono hf0 (m : ℝ≥0))
      (integrable_natCast_poissonMeasure_of_concaveOn hf_conc hf_mono hf0 γ.toNNReal)
  calc (1 - Real.exp (-1)) * f m
      = ((m : ℝ) * (1 - Real.exp (-1))) * (f m / (m : ℝ)) := hLHS
    _ ≤ ∫ ω, f (B ω) ∂P := hEM
    _ ≤ ∫ ω, f (S ω) ∂P := hBS_int
    _ = ∫ k : ℕ, f k ∂poissonMeasure (m : ℝ≥0) := hS_eq
    _ ≤ ∫ k : ℕ, f k ∂poissonMeasure γ.toNNReal := hPo_le

/-- **Poisson Edmundson–Madansky binomial-coupling lower bound**: for any concave, monotone
function `f : ℝ → ℝ` on `[0, ∞)` with `f 0 = 0`, `1 ≤ m`, and `(m : ℝ) < γ` with `γ ≤ (m : ℝ) + 1`
(in fact `(m : ℝ) ≤ γ ≤ (m : ℝ) + 1`),
`(1 - Real.exp (-1)) * f (γ - 1) ≤ ∫ k : ℕ, f k ∂poissonMeasure γ.toNNReal`. -/
theorem poisson_edmundson_madansky_binomial {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf_mono : MonotoneOn f (Set.Ici 0)) (hf0 : f 0 = 0)
    {m : ℕ} (hm : 1 ≤ m) {γ : ℝ} (hmγ : (m : ℝ) < γ) (hγm : γ ≤ (m : ℝ) + 1) :
    (1 - Real.exp (-1)) * f (γ - 1) ≤ ∫ k : ℕ, f k ∂poissonMeasure γ.toNNReal := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hγ_sub_nn : 0 ≤ γ - 1 := by linarith
  have hγ_sub_le : γ - 1 ≤ m := by linarith
  have hf_le : f (γ - 1) ≤ f m := hf_mono hγ_sub_nn (Nat.cast_nonneg m) hγ_sub_le
  have hcoef : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  exact (mul_le_mul_of_nonneg_left hf_le hcoef).trans
    (poisson_edmundson_madansky_binomial_nat hf_conc hf_mono hf0 hm hmγ.le)

/-- **Poisson Edmundson–Madansky truncated-Poisson lower bound (endpoint `(m + 1)`)**: for any
concave, monotone function `f : ℝ → ℝ` on `[0, ∞)` with `f 0 = 0`, any `γ : ℝ≥0`, and any `m : ℕ`,
`((∫ k : ℕ, (k : ℝ) ∂(truncatedPoissonMeasure γ m)) / ((m : ℝ) + 1)) * f ((m : ℝ) + 1) ≤
∫ k : ℕ, f k ∂poissonMeasure γ`. -/
theorem poisson_edmundson_madansky_truncated_succ {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf_mono : MonotoneOn f (Set.Ici 0)) (hf0 : f 0 = 0)
    (γ : ℝ≥0) (m : ℕ) :
    ((∫ k : ℕ, (k : ℝ) ∂(truncatedPoissonMeasure γ m)) / ((m : ℝ) + 1)) * f ((m : ℝ) + 1) ≤
      ∫ k : ℕ, f k ∂poissonMeasure γ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsupp : ∀ᵐ k : ℕ ∂(truncatedPoissonMeasure γ m), (k : ℝ) ∈ Set.Icc (0 : ℝ) ((m : ℝ) + 1) :=
    (ae_le_truncatedPoissonMeasure γ m).mono fun k hk ↦
      ⟨Nat.cast_nonneg k, by exact_mod_cast hk⟩
  have hEM := edmundson_madansky_concaveOn (X := (Nat.cast : ℕ → ℝ)) hm_pos hsupp
    Measurable.of_discrete.aestronglyMeasurable
    (hf_conc.subset Set.Icc_subset_Ici_self (convex_Icc 0 ((m : ℝ) + 1)))
    (integrable_truncatedPoissonMeasure γ m (fun k : ℕ ↦ f k))
  simp only [hf0, zero_add, sub_zero] at hEM
  have h_st : ∫ k : ℕ, f k ∂(truncatedPoissonMeasure γ m) ≤ ∫ k : ℕ, f k ∂poissonMeasure γ :=
    integral_le_of_monotoneOn_of_isStochasticallyDominated
      (X := (Nat.cast : ℕ → ℝ)) (Y := (Nat.cast : ℕ → ℝ))
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      (isStochasticallyDominated_map_cast_truncatedPoissonMeasure γ m)
      (ae_of_all _ fun k ↦ Nat.cast_nonneg k) (ae_of_all _ fun k ↦ Nat.cast_nonneg k) hf_mono
      (integrable_truncatedPoissonMeasure γ m (fun k : ℕ ↦ f k))
      (integrable_natCast_poissonMeasure_of_concaveOn hf_conc hf_mono hf0 γ)
  have hmul :
      ((∫ k : ℕ, (k : ℝ) ∂(truncatedPoissonMeasure γ m)) / ((m : ℝ) + 1)) * f ((m : ℝ) + 1) =
        (∫ k : ℕ, (k : ℝ) ∂(truncatedPoissonMeasure γ m)) * (f ((m : ℝ) + 1) / ((m : ℝ) + 1)) := by
    ring
  rw [hmul]
  exact hEM.trans h_st

/-- **Poisson Edmundson–Madansky truncated-Poisson lower bound**: for any concave, monotone
function `f : ℝ → ℝ` on `[0, ∞)` with `f 0 = 0`, any `γ > 0`, and `m : ℕ` satisfying
`(m : ℝ) ≤ γ` and `γ ≤ (m : ℝ) + 1`,
`((∫ k : ℕ, (k : ℝ) ∂(truncatedPoissonMeasure γ.toNNReal m)) / (γ + 1)) * f γ ≤
∫ k : ℕ, f k ∂poissonMeasure γ.toNNReal`. -/
theorem poisson_edmundson_madansky_truncated {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf_mono : MonotoneOn f (Set.Ici 0)) (hf0 : f 0 = 0)
    {γ : ℝ} (hγ : 0 < γ) {m : ℕ} (hmγ : (m : ℝ) ≤ γ) (hγm : γ ≤ (m : ℝ) + 1) :
    ((∫ k : ℕ, (k : ℝ) ∂(truncatedPoissonMeasure γ.toNNReal m)) / (γ + 1)) * f γ ≤
      ∫ k : ℕ, f k ∂poissonMeasure γ.toNNReal := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmean_nn : 0 ≤ ∫ k : ℕ, (k : ℝ) ∂(truncatedPoissonMeasure γ.toNNReal m) :=
    integral_natCast_truncatedPoissonMeasure_nonneg γ.toNNReal m
  have hfγ_nn : 0 ≤ f γ := by
    rw [← hf0]
    exact hf_mono (Set.mem_Ici.mpr le_rfl) hγ.le hγ.le
  have hf_le : f γ ≤ f ((m : ℝ) + 1) :=
    hf_mono hγ.le (add_nonneg (Nat.cast_nonneg m) zero_le_one) hγm
  have hdiv_le : (∫ k : ℕ, (k : ℝ) ∂(truncatedPoissonMeasure γ.toNNReal m)) / (γ + 1) ≤
      (∫ k : ℕ, (k : ℝ) ∂(truncatedPoissonMeasure γ.toNNReal m)) / ((m : ℝ) + 1) :=
    div_le_div_of_nonneg_left hmean_nn hm_pos (by linarith)
  have hleft :
      ((∫ k : ℕ, (k : ℝ) ∂(truncatedPoissonMeasure γ.toNNReal m)) / (γ + 1)) * f γ ≤
        ((∫ k : ℕ, (k : ℝ) ∂(truncatedPoissonMeasure γ.toNNReal m)) / ((m : ℝ) + 1)) *
          f ((m : ℝ) + 1) :=
    mul_le_mul hdiv_le hf_le hfγ_nn (div_nonneg hmean_nn hm_pos.le)
  exact hleft.trans (poisson_edmundson_madansky_truncated_succ hf_conc hf_mono hf0 γ.toNNReal m)

/-- Floor-indexed specialization of `ProbabilityTheory.poisson_edmundson_madansky_truncated`
valid for every `γ > 0` without external index constraints. -/
theorem poisson_edmundson_madansky_truncated_floor {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf_mono : MonotoneOn f (Set.Ici 0)) (hf0 : f 0 = 0)
    {γ : ℝ} (hγ : 0 < γ) :
    ((∫ k : ℕ, (k : ℝ) ∂(truncatedPoissonMeasure γ.toNNReal ⌊γ⌋₊)) / (γ + 1)) * f γ ≤
      ∫ k : ℕ, f k ∂poissonMeasure γ.toNNReal :=
  poisson_edmundson_madansky_truncated hf_conc hf_mono hf0 hγ
    (Nat.floor_le hγ.le) (Nat.lt_floor_add_one γ).le

end PoissonEdmundsonMadansky

/-! ### 4. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

private lemma concaveOn_quad_unit : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x ↦ x * (1 - x)) := by
  refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have ha' : a = 1 - b := by linarith
  have hdiff : (a * x + b * y) * (1 - (a * x + b * y)) -
      (a * (x * (1 - x)) + b * (y * (1 - y))) = a * b * (x - y) ^ 2 := by
    rw [ha']
    ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- Strict non-vacuity witness for `ProbabilityTheory.edmundson_madansky_concaveOn`: for
`f x = x * (1 - x)` on `[0, 1]` and `X = 1 / 2` under `Measure.dirac (1 / 2 : ℝ)`, the concave
Edmundson–Madansky bound holds strictly (`0 < 1 / 4`). -/
theorem exists_strict_edmundson_madansky_concaveOn :
    ∃ (μ : Measure ℝ) (a b : ℝ) (f : ℝ → ℝ),
      IsProbabilityMeasure μ ∧ a < b ∧ (∀ᵐ x ∂μ, x ∈ Set.Icc a b) ∧
      ConcaveOn ℝ (Set.Icc a b) f ∧ Integrable f μ ∧
      f a + (∫ x, x ∂μ - a) * ((f b - f a) / (b - a)) < ∫ x, f x ∂μ := by
  refine ⟨Measure.dirac (1 / 2 : ℝ), 0, 1, fun x ↦ x * (1 - x), inferInstance, zero_lt_one,
    ?_, concaveOn_quad_unit, integrable_dirac eNorm_lt_top, ?_⟩
  · rw [ae_dirac_eq]
    exact ⟨by norm_num, by norm_num⟩
  · simp only [integral_dirac]
    norm_num

/-- Strict non-vacuity witness for `ProbabilityTheory.edmundson_madansky_convexOn`: for
`f x = -(x * (1 - x))` on `[0, 1]` and `Measure.dirac (1 / 2 : ℝ)`, the convex
Edmundson–Madansky upper bound holds strictly (`-(1 / 4) < 0`). -/
theorem exists_strict_edmundson_madansky_convexOn :
    ∃ (μ : Measure ℝ) (a b : ℝ) (f : ℝ → ℝ),
      IsProbabilityMeasure μ ∧ a < b ∧ (∀ᵐ x ∂μ, x ∈ Set.Icc a b) ∧
      ConvexOn ℝ (Set.Icc a b) f ∧ Integrable f μ ∧
      ∫ x, f x ∂μ < f a + (∫ x, x ∂μ - a) * ((f b - f a) / (b - a)) := by
  refine ⟨Measure.dirac (1 / 2 : ℝ), 0, 1, fun x ↦ -(x * (1 - x)), inferInstance, zero_lt_one,
    ?_, concaveOn_quad_unit.neg, integrable_dirac eNorm_lt_top, ?_⟩
  · rw [ae_dirac_eq]
    exact ⟨by norm_num, by norm_num⟩
  · simp only [integral_dirac]
    norm_num

/-- Strict non-vacuity witness for
`ProbabilityTheory.integral_mul_le_mul_integral_of_monotoneOn_antitoneOn`: for the symmetric
two-point law on `{0, 1}`, `f x = x`, and `g x = 1 - x`, we have `1 / 2 * 1 / 2 > 0`. -/
theorem exists_strict_chebyshev_l1_antitone :
    ∃ (P : Measure ℝ) (J : Set ℝ) (f g : ℝ → ℝ),
      IsProbabilityMeasure P ∧ (∀ᵐ x ∂P, x ∈ J) ∧ MonotoneOn f J ∧ AntitoneOn g J ∧
      Integrable f P ∧ Integrable g P ∧ Integrable (fun x ↦ f x * g x) P ∧
      ∫ x, f x * g x ∂P < (∫ x, f x ∂P) * (∫ x, g x ∂P) := by
  let P : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have h_half : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
  have hint (h : ℝ → ℝ) : Integrable h P :=
    ((integrable_dirac eNorm_lt_top).smul_measure h_half).add_measure
      ((integrable_dirac eNorm_lt_top).smul_measure h_half)
  have hint_eq (h : ℝ → ℝ) : ∫ x, h x ∂P = (h 0 + h 1) / 2 := by
    rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure h_half)
        ((integrable_dirac eNorm_lt_top).smul_measure h_half),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  refine ⟨P, Set.univ, id, fun x : ℝ ↦ 1 - x, hP, ae_of_all _ fun _ ↦ trivial,
    monotone_id.monotoneOn _, (fun _ _ _ _ h ↦ sub_le_sub_left h 1), hint _, hint _, hint _, ?_⟩
  simp only [id_eq]
  rw [hint_eq (fun x : ℝ ↦ x * (1 - x)), hint_eq (fun x : ℝ ↦ x), hint_eq (fun x : ℝ ↦ 1 - x)]
  norm_num

/-- Sharpness witness for
`ProbabilityTheory.integral_mul_le_mul_integral_of_isStochasticallyDominated`: when `g < 0`
(violating `0 ≤ ∫ ω, g (X ω) ∂P`), the stochastic-order inequality can reverse. -/
theorem exists_isStochasticallyDominated_integral_mul_gt_of_neg :
    ∃ (P Q : Measure ℝ) (J : Set ℝ) (f g : ℝ → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ IsStochasticallyDominated P Q ∧
      (∀ᵐ x ∂P, x ∈ J) ∧ (∀ᵐ y ∂Q, y ∈ J) ∧ MonotoneOn f J ∧ AntitoneOn g J ∧
      Integrable f P ∧ Integrable g P ∧ Integrable (fun x ↦ f x * g x) P ∧ Integrable f Q ∧
      (∫ y, f y ∂Q) * (∫ x, g x ∂P) < ∫ x, f x * g x ∂P := by
  refine ⟨Measure.dirac 0, Measure.dirac 1, Set.univ, id, fun _ ↦ -1, inferInstance,
    inferInstance, isStochasticallyDominated_dirac_of_le zero_le_one,
    ae_of_all _ fun _ ↦ trivial, ae_of_all _ fun _ ↦ trivial,
    monotone_id.monotoneOn _, antitone_const.antitoneOn _,
    integrable_dirac eNorm_lt_top, integrable_dirac eNorm_lt_top, integrable_dirac eNorm_lt_top,
    integrable_dirac eNorm_lt_top, ?_⟩
  simp [integral_dirac]

private lemma concaveOn_min_const {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ (Set.Ici 0) (fun x ↦ min x c) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total (a * x + b * y) c with hle | hge
  · rw [min_eq_left hle]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
  · rw [min_eq_right hge]
    have hx : min x c ≤ c := min_le_right _ _
    have hy : min y c ≤ c := min_le_right _ _
    nlinarith

private lemma monotoneOn_min_const (c : ℝ) : MonotoneOn (fun x ↦ min x c) (Set.Ici 0) :=
  (monotone_id.min monotone_const).monotoneOn _

/-- Non-vacuity witness for the Poisson Edmundson–Madansky bounds using `f x = min x 1` at
`γ = 3 / 2` and `m = 1`, where `(1 - exp (-1)) * f (1 / 2) < ∫ k, f k ∂Po(3 / 2)`. -/
theorem exists_strict_poisson_edmundson_madansky :
    ∃ (f : ℝ → ℝ) (m : ℕ) (γ : ℝ),
      ConcaveOn ℝ (Set.Ici 0) f ∧ MonotoneOn f (Set.Ici 0) ∧ f 0 = 0 ∧
      1 ≤ m ∧ (m : ℝ) < γ ∧ γ ≤ (m : ℝ) + 1 ∧
      0 < (1 - Real.exp (-1)) * f (γ - 1) ∧
      (1 - Real.exp (-1)) * f (γ - 1) < ∫ k : ℕ, f k ∂poissonMeasure γ.toNNReal := by
  let f : ℝ → ℝ := fun x ↦ min x 1
  let γ : ℝ := 3 / 2
  have hf_eq : (fun k : ℕ ↦ f k) = ({0} : Set ℕ)ᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
    ext k
    cases k with
    | zero => simp [f]
    | succ k =>
      simp only [f, Nat.cast_add, Nat.cast_one, Set.indicator_apply, Set.mem_compl_iff,
        Set.mem_singleton_iff, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
        ↓reduceIte]
      exact min_eq_right (by linarith [Nat.cast_nonneg' (α := ℝ) k])
  have hint_eq : ∫ k : ℕ, f k ∂poissonMeasure γ.toNNReal = 1 - Real.exp (-γ) := by
    rw [hf_eq, integral_indicator (MeasurableSingletonClass.measurableSet_singleton 0).compl,
      setIntegral_const, smul_eq_mul, mul_one,
      probReal_compl_eq_one_sub (MeasurableSingletonClass.measurableSet_singleton 0),
      TauCeti.Probability.poissonMeasure_real_singleton_zero,
      Real.coe_toNNReal γ (by norm_num [γ])]
  have hexp_lt : Real.exp (-γ) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num [γ])
  have h1_exp : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨f, 1, γ, concaveOn_min_const zero_le_one, monotoneOn_min_const 1, by simp [f],
    le_rfl, by norm_num [γ], by norm_num [γ], ?_, ?_⟩
  · have hf_half : f (γ - 1) = 1 / 2 := by simp [f, γ]; norm_num
    rw [hf_half]
    positivity
  · rw [hint_eq]
    have hf_half : f (γ - 1) = 1 / 2 := by simp [f, γ]; norm_num
    rw [hf_half]
    linarith

/-- Sharpness counterexample showing that the hypothesis `(m : ℝ) ≤ γ` in
`ProbabilityTheory.poisson_edmundson_madansky_truncated` cannot be dropped: at `γ = 5`, `m = 16`,
and `f x = min x 5`, we have `0 < γ ≤ m + 1` yet
`∫ k, f k ∂Po(5) < (∫ k, k ∂(truncatedPoissonMeasure 5 16) / (5 + 1)) * f 5`. -/
theorem exists_poisson_edmundson_madansky_truncated_fails_of_gt :
    ∃ (f : ℝ → ℝ) (m : ℕ) (γ : ℝ),
      ConcaveOn ℝ (Set.Ici 0) f ∧ MonotoneOn f (Set.Ici 0) ∧ f 0 = 0 ∧
      0 < γ ∧ γ ≤ (m : ℝ) + 1 ∧
      ∫ k : ℕ, f k ∂poissonMeasure γ.toNNReal <
        ((∫ k : ℕ, (k : ℝ) ∂(truncatedPoissonMeasure γ.toNNReal m)) / (γ + 1)) * f γ := by
  let f : ℝ → ℝ := fun x ↦ min x 5
  have h5_nn : ((5 : ℝ).toNNReal : ℝ≥0) = 5 := by ext; norm_num
  have hf_decomp (k : ℕ) :
      f k = 5 - (Finset.range 6 : Set ℕ).indicator (fun n ↦ (5 : ℝ) - n) k := by
    simp only [f, Set.indicator_apply, Finset.mem_coe, Finset.mem_range]
    split_ifs with hk
    · have hle : (k : ℝ) ≤ 5 := by exact_mod_cast Nat.lt_succ_iff.mp hk
      rw [min_eq_left hle]
      ring
    · have hge : (5 : ℝ) ≤ k := by exact_mod_cast (by omega : 5 ≤ k)
      rw [min_eq_right hge, sub_zero]
  have hf_sub_int :
      Integrable (fun k : ℕ ↦ (Finset.range 6 : Set ℕ).indicator (fun n ↦ (5 : ℝ) - n) k)
        (poissonMeasure 5) :=
    (integrable_const (5 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun k ↦ by
        simp only [Set.indicator_apply, Finset.mem_coe, Finset.mem_range]
        split_ifs with hk
        · have hle : (k : ℝ) ≤ 5 := by exact_mod_cast Nat.lt_succ_iff.mp hk
          rw [Real.norm_of_nonneg (sub_nonneg.mpr hle)]
          linarith [Nat.cast_nonneg' (α := ℝ) k]
        · simp)
  have h_sum_finite : ∫ k : ℕ, (Finset.range 6 : Set ℕ).indicator (fun n ↦ (5 : ℝ) - n) k
      ∂poissonMeasure 5 = (3125 / 24 : ℝ) * Real.exp (-5) := by
    have hf_on : IntegrableOn (fun n : ℕ ↦ (5 : ℝ) - n) (Finset.range 6) (poissonMeasure 5) :=
      (integrable_indicator_iff (Finset.finite_toSet _).measurableSet).mp hf_sub_int
    rw [integral_indicator (Finset.finite_toSet _).measurableSet,
      setIntegral_finset (Finset.range 6) hf_on]
    simp_rw [smul_eq_mul, poissonMeasure_real_singleton]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, Nat.cast_ofNat, NNReal.coe_ofNat, Nat.factorial_zero, Nat.factorial_succ]
    norm_num
    ring
  have hf_integral : ∫ k : ℕ, f k ∂poissonMeasure 5 = 5 - (3125 / 24 : ℝ) * Real.exp (-5) := by
    have hfun : (fun k : ℕ ↦ f k) =
        fun k ↦ 5 - (Finset.range 6 : Set ℕ).indicator (fun n ↦ (5 : ℝ) - n) k :=
      funext hf_decomp
    rw [hfun, integral_sub (integrable_const 5) hf_sub_int, integral_const, probReal_univ,
      one_smul, h_sum_finite]
  have hexp_pow_lt : Real.exp 5 < 150 := by
    have h1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h5]
    exact (pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
  have hexp_neg_gt : (1 / 150 : ℝ) < Real.exp (-5) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos 5) hexp_pow_lt
  have hLHS_lt : ∫ k : ℕ, f k ∂poissonMeasure 5 < 595 / 144 := by
    rw [hf_integral]
    linarith
  have hIic_eq :
      (poissonMeasure 5).real (Set.Iic 16) = 1 - (poissonMeasure 5).real (Set.Ici 17) := by
    have hcompl : (Set.Iic (16 : ℕ)) = (Set.Ici (17 : ℕ))ᶜ := by
      ext k
      simp only [Set.mem_Iic, Set.mem_compl_iff, Set.mem_Ici]
      omega
    rw [hcompl, probReal_compl_eq_one_sub .of_discrete]
  have h_tail : (poissonMeasure 5).real (Set.Ici 17) ≤ (5 : ℝ) ^ 17 / (17 ! : ℝ) := by
    simpa only [NNReal.coe_ofNat] using TauCeti.Probability.poissonMeasure_real_Ici_le 5 17
  have hRHS_gt : (595 / 144 : ℝ) <
      ((∫ k : ℕ, (k : ℝ) ∂(truncatedPoissonMeasure 5 16)) / (5 + 1)) * f 5 := by
    rw [integral_natCast_truncatedPoissonMeasure_eq_mul_measureReal_Iic, hIic_eq]
    have hf5 : f 5 = 5 := by simp [f]
    rw [hf5]
    simp only [NNReal.coe_ofNat]
    have h_calc : (595 / 144 : ℝ) < ((5 * (1 - (5 : ℝ) ^ 17 / (17 ! : ℝ))) / (5 + 1)) * 5 := by
      norm_num [Nat.factorial]
    nlinarith [h_tail]
  refine ⟨f, 16, 5, concaveOn_min_const (by norm_num), monotoneOn_min_const 5, by simp [f],
    by norm_num, by norm_num, ?_⟩
  rw [h5_nn]
  exact hLHS_lt.trans hRHS_gt

end Witnesses

end ProbabilityTheory
