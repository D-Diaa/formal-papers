module

public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Probability.Finance.Defs.Arbitrage

import PaperLib.Probability.Finance.Defs.MartingaleGains

/-!
# Superhedging and Subhedging Prices, Weak Duality, and Risk-Measure Coherence

This module defines discrete-time superhedging and subhedging cost sets and prices for discounted
contingent claims in a multi-asset market, establishes their basic order, scaling, translation, and
negation-symmetry API, proves weak duality under any equivalent martingale measure on both general
and finite measurable spaces, and proves that the superhedging price functional is a coherent (and
hence convex) risk measure (`ProbabilityTheory.IsCoherentRiskMeasure`,
`ProbabilityTheory.IsConvexRiskMeasure`) on any arbitrage-free finite market.

## Main declarations

* `ProbabilityTheory.superhedgingCosts`, `ProbabilityTheory.subhedgingCosts`,
  `ProbabilityTheory.superhedgingPrice`, `ProbabilityTheory.subhedgingPrice`,
  `ProbabilityTheory.subhedgingPrice_eq_neg_superhedgingPrice_neg`.
* `ProbabilityTheory.IsEquivalentMartingaleMeasure.integral_le_of_superhedge`,
  `ProbabilityTheory.IsEquivalentMartingaleMeasure.le_integral_of_subhedge`,
  `ProbabilityTheory.IsEquivalentMartingaleMeasure.integral_le_of_mem_superhedgingCosts`,
  `ProbabilityTheory.IsEquivalentMartingaleMeasure.le_integral_of_mem_subhedgingCosts`.
* `ProbabilityTheory.superhedgingCosts_nonempty`, `ProbabilityTheory.subhedgingCosts_nonempty`,
  `ProbabilityTheory.bddBelow_superhedgingCosts`, `ProbabilityTheory.bddAbove_subhedgingCosts`.
* `ProbabilityTheory.IsEquivalentMartingaleMeasure.integral_le_superhedgingPrice`,
  `ProbabilityTheory.IsEquivalentMartingaleMeasure.subhedgingPrice_le_integral`,
  `ProbabilityTheory.subhedgingPrice_le_superhedgingPrice`.
* `ProbabilityTheory.superhedgingPrice_zero`, `ProbabilityTheory.superhedgingPrice_mono`,
  `ProbabilityTheory.superhedgingPrice_add_const`,
  `ProbabilityTheory.superhedgingPrice_smul_of_nonneg`,
  `ProbabilityTheory.superhedgingPrice_add_le`,
  `ProbabilityTheory.isCoherentRiskMeasure_superhedgingPrice`,
  `ProbabilityTheory.isConvexRiskMeasure_superhedgingPrice`.
-/

public section

open Set MeasureTheory Finset
open scoped MeasureTheory Pointwise

namespace ProbabilityTheory

/-! ### Superhedging and subhedging cost sets and prices -/

section Defs
variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- The set of initial discounted capitals `c : ℝ` for which there exists an `ℱ`-predictable risky
trading strategy `ϑ` on horizon `N` whose terminal discounted wealth `c + G_N(ϑ, X)` pointwise
dominates the discounted contingent claim `H : Ω → ℝ`. -/
def superhedgingCosts (ℱ : Filtration ℕ mΩ) (N : ℕ) (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ)
    (H : Ω → ℝ) : Set ℝ :=
  {c : ℝ | ∃ ϑ, IsPredictableStrategy ℱ N ϑ ∧
    ∀ ω, H ω ≤ c + multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω}

/-- Definitional formula for `superhedgingCosts`. -/
theorem superhedgingCosts_def (ℱ : Filtration ℕ mΩ) (N : ℕ) (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ)
    (H : Ω → ℝ) : superhedgingCosts ℱ N S₀ S H =
      {c : ℝ | ∃ ϑ, IsPredictableStrategy ℱ N ϑ ∧
        ∀ ω, H ω ≤ c + multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω} := (rfl)

/-- Membership characterization for `superhedgingCosts`. -/
@[simp, grind =]
theorem mem_superhedgingCosts_iff {ℱ : Filtration ℕ mΩ} {N : ℕ} {S₀ : ℕ → Ω → ℝ}
    {S : ι → ℕ → Ω → ℝ} {H : Ω → ℝ} {c : ℝ} :
    c ∈ superhedgingCosts ℱ N S₀ S H ↔
      ∃ ϑ, IsPredictableStrategy ℱ N ϑ ∧
        ∀ ω, H ω ≤ c + multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω := Iff.rfl

/-- Upward closure of `superhedgingCosts`: increasing initial capital preserves superhedging. -/
theorem mem_superhedgingCosts_of_le {ℱ : Filtration ℕ mΩ} {N : ℕ} {S₀ : ℕ → Ω → ℝ}
    {S : ι → ℕ → Ω → ℝ} {H : Ω → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ superhedgingCosts ℱ N S₀ S H) (hle : c₁ ≤ c₂) :
    c₂ ∈ superhedgingCosts ℱ N S₀ S H := by
  rcases hc₁ with ⟨ϑ, hϑ, hdom⟩
  exact ⟨ϑ, hϑ, fun ω ↦ (hdom ω).trans (add_le_add_left hle _)⟩

/-- Zero initial capital superhedges the identically zero discounted claim via the zero strategy. -/
theorem zero_mem_superhedgingCosts_zero (ℱ : Filtration ℕ mΩ) (N : ℕ) (S₀ : ℕ → Ω → ℝ)
    (S : ι → ℕ → Ω → ℝ) : (0 : ℝ) ∈ superhedgingCosts ℱ N S₀ S 0 :=
  ⟨0, isPredictableStrategy_zero ℱ N, fun _ ↦ by simp⟩

/-- Pointwise domination `H₁ ≤ H₂` reverses inclusion of `superhedgingCosts`. -/
theorem superhedgingCosts_anti {ℱ : Filtration ℕ mΩ} {N : ℕ} {S₀ : ℕ → Ω → ℝ}
    {S : ι → ℕ → Ω → ℝ} {H₁ H₂ : Ω → ℝ} (hH : H₁ ≤ H₂) :
    superhedgingCosts ℱ N S₀ S H₂ ⊆ superhedgingCosts ℱ N S₀ S H₁ :=
  fun _ ⟨ϑ, hϑ, hdom⟩ ↦ ⟨ϑ, hϑ, fun ω ↦ (hH ω).trans (hdom ω)⟩

/-- Adding superhedging capitals superhedges the sum of two discounted claims. -/
theorem add_mem_superhedgingCosts {ℱ : Filtration ℕ mΩ} {N : ℕ} {S₀ : ℕ → Ω → ℝ}
    {S : ι → ℕ → Ω → ℝ} {H₁ H₂ : Ω → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ superhedgingCosts ℱ N S₀ S H₁) (hc₂ : c₂ ∈ superhedgingCosts ℱ N S₀ S H₂) :
    c₁ + c₂ ∈ superhedgingCosts ℱ N S₀ S (H₁ + H₂) := by
  rcases hc₁, hc₂ with ⟨⟨ϑ₁, hϑ₁, hdom₁⟩, ⟨ϑ₂, hϑ₂, hdom₂⟩⟩
  refine ⟨ϑ₁ + ϑ₂, hϑ₁.add hϑ₂, fun ω ↦ ?_⟩
  rw [Pi.add_apply, multiAssetGains_add]; linarith [hdom₁ ω, hdom₂ ω]

/-- Nonnegative scaling of a superhedging capital superhedges the scaled discounted claim. -/
theorem smul_mem_superhedgingCosts {ℱ : Filtration ℕ mΩ} {N : ℕ} {S₀ : ℕ → Ω → ℝ}
    {S : ι → ℕ → Ω → ℝ} {H : Ω → ℝ} {a c : ℝ} (ha : 0 ≤ a)
    (hc : c ∈ superhedgingCosts ℱ N S₀ S H) : a * c ∈ superhedgingCosts ℱ N S₀ S (a • H) := by
  rcases hc with ⟨ϑ, hϑ, hdom⟩
  refine ⟨a • ϑ, hϑ.smul a, fun ω ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, multiAssetGains_smul, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hdom ω) ha

/-- Cash-translation equivariance of `superhedgingCosts`. -/
theorem mem_superhedgingCosts_add_const_iff {ℱ : Filtration ℕ mΩ} {N : ℕ} {S₀ : ℕ → Ω → ℝ}
    {S : ι → ℕ → Ω → ℝ} {H : Ω → ℝ} {m c : ℝ} :
    c ∈ superhedgingCosts ℱ N S₀ S (H + fun _ ↦ m) ↔ c - m ∈ superhedgingCosts ℱ N S₀ S H := by
  refine ⟨fun ⟨ϑ, hϑ, hdom⟩ ↦ ⟨ϑ, hϑ, fun ω ↦ ?_⟩, fun ⟨ϑ, hϑ, hdom⟩ ↦ ⟨ϑ, hϑ, fun ω ↦ ?_⟩⟩
  · have hω : H ω + m ≤ c + multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω := hdom ω
    linarith
  · change H ω + m ≤ c + multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω
    linarith [hdom ω]

/-- The set of initial discounted capitals `c : ℝ` for which there exists an `ℱ`-predictable risky
trading strategy `ϑ` on horizon `N` whose terminal discounted wealth `c + G_N(ϑ, X)` is pointwise
dominated by the discounted contingent claim `H : Ω → ℝ`. -/
def subhedgingCosts (ℱ : Filtration ℕ mΩ) (N : ℕ) (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ)
    (H : Ω → ℝ) : Set ℝ :=
  {c : ℝ | ∃ ϑ, IsPredictableStrategy ℱ N ϑ ∧
    ∀ ω, c + multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω ≤ H ω}

/-- Definitional formula for `subhedgingCosts`. -/
theorem subhedgingCosts_def (ℱ : Filtration ℕ mΩ) (N : ℕ) (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ)
    (H : Ω → ℝ) : subhedgingCosts ℱ N S₀ S H =
      {c : ℝ | ∃ ϑ, IsPredictableStrategy ℱ N ϑ ∧
        ∀ ω, c + multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω ≤ H ω} := (rfl)

/-- Membership characterization for `subhedgingCosts`. -/
@[simp, grind =]
theorem mem_subhedgingCosts_iff {ℱ : Filtration ℕ mΩ} {N : ℕ} {S₀ : ℕ → Ω → ℝ}
    {S : ι → ℕ → Ω → ℝ} {H : Ω → ℝ} {c : ℝ} :
    c ∈ subhedgingCosts ℱ N S₀ S H ↔
      ∃ ϑ, IsPredictableStrategy ℱ N ϑ ∧
        ∀ ω, c + multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω ≤ H ω := Iff.rfl

/-- Downward closure of `subhedgingCosts`: decreasing initial capital preserves subhedging. -/
theorem mem_subhedgingCosts_of_ge {ℱ : Filtration ℕ mΩ} {N : ℕ} {S₀ : ℕ → Ω → ℝ}
    {S : ι → ℕ → Ω → ℝ} {H : Ω → ℝ} {c₁ c₂ : ℝ}
    (hc₂ : c₂ ∈ subhedgingCosts ℱ N S₀ S H) (hle : c₁ ≤ c₂) :
    c₁ ∈ subhedgingCosts ℱ N S₀ S H := by
  rcases hc₂ with ⟨ϑ, hϑ, hdom⟩
  exact ⟨ϑ, hϑ, fun ω ↦ (add_le_add_left hle _).trans (hdom ω)⟩

/-- Negation symmetry between `subhedgingCosts` for `H` and `superhedgingCosts` for `-H`. -/
theorem mem_subhedgingCosts_iff_neg_mem_superhedgingCosts {ℱ : Filtration ℕ mΩ} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} {H : Ω → ℝ} {c : ℝ} :
    c ∈ subhedgingCosts ℱ N S₀ S H ↔ -c ∈ superhedgingCosts ℱ N S₀ S (-H) := by
  refine ⟨fun ⟨ϑ, hϑ, hdom⟩ ↦ ⟨-ϑ, hϑ.neg, fun ω ↦ ?_⟩,
    fun ⟨ϑ, hϑ, hdom⟩ ↦ ⟨-ϑ, hϑ.neg, fun ω ↦ ?_⟩⟩
  · rw [Pi.neg_apply, multiAssetGains_neg]; linarith [hdom ω]
  · have hω := hdom ω; rw [Pi.neg_apply] at hω; rw [multiAssetGains_neg]; linarith

/-- Set-level negation identity `subhedgingCosts ℱ N S₀ S H = -superhedgingCosts ℱ N S₀ S (-H)`. -/
theorem subhedgingCosts_eq_neg_superhedgingCosts_neg (ℱ : Filtration ℕ mΩ) (N : ℕ)
    (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (H : Ω → ℝ) :
    subhedgingCosts ℱ N S₀ S H = -superhedgingCosts ℱ N S₀ S (-H) :=
  Set.ext fun _ ↦ mem_subhedgingCosts_iff_neg_mem_superhedgingCosts

/-- The **discounted superhedging price** `π_sup(H)` of a discounted claim `H : Ω → ℝ`, defined as
the infimum of `superhedgingCosts ℱ N S₀ S H`. -/
noncomputable def superhedgingPrice (ℱ : Filtration ℕ mΩ) (N : ℕ) (S₀ : ℕ → Ω → ℝ)
    (S : ι → ℕ → Ω → ℝ) (H : Ω → ℝ) : ℝ := sInf (superhedgingCosts ℱ N S₀ S H)

/-- Definitional formula for `superhedgingPrice`. -/
theorem superhedgingPrice_def (ℱ : Filtration ℕ mΩ) (N : ℕ) (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ)
    (H : Ω → ℝ) : superhedgingPrice ℱ N S₀ S H = sInf (superhedgingCosts ℱ N S₀ S H) := (rfl)

/-- The **discounted subhedging price** `π_inf(H)` of a discounted claim `H : Ω → ℝ`, defined as
the supremum of `subhedgingCosts ℱ N S₀ S H`. -/
noncomputable def subhedgingPrice (ℱ : Filtration ℕ mΩ) (N : ℕ) (S₀ : ℕ → Ω → ℝ)
    (S : ι → ℕ → Ω → ℝ) (H : Ω → ℝ) : ℝ := sSup (subhedgingCosts ℱ N S₀ S H)

/-- Definitional formula for `subhedgingPrice`. -/
theorem subhedgingPrice_def (ℱ : Filtration ℕ mΩ) (N : ℕ) (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ)
    (H : Ω → ℝ) : subhedgingPrice ℱ N S₀ S H = sSup (subhedgingCosts ℱ N S₀ S H) := (rfl)

/-- Skew-duality between `subhedgingPrice` and `superhedgingPrice`:
`subhedgingPrice ℱ N S₀ S H = -superhedgingPrice ℱ N S₀ S (-H)`. -/
theorem subhedgingPrice_eq_neg_superhedgingPrice_neg (ℱ : Filtration ℕ mΩ) (N : ℕ)
    (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (H : Ω → ℝ) :
    subhedgingPrice ℱ N S₀ S H = -superhedgingPrice ℱ N S₀ S (-H) := by
  rw [subhedgingPrice_def, superhedgingPrice_def, Real.sInf_def,
    ← subhedgingCosts_eq_neg_superhedgingCosts_neg, neg_neg]
end Defs

/-! ### Weak superhedging duality, finite-space bounds, and coherence -/

section WeakDuality
variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- **Weak superhedging duality (general measurable space).** Under any equivalent martingale
measure `Q`, if an `ℱ`-predictable strategy `ϑ` with `Q`-integrable single-step discounted gains
satisfies `H ≤ᵐ[Q] c + G_N(ϑ, X)` for a `Q`-integrable discounted claim `H`, then `∫ H ∂Q ≤ c`. -/
theorem IsEquivalentMartingaleMeasure.integral_le_of_superhedge
    {ℱ : Filtration ℕ mΩ} {P Q : Measure Ω} {N : ℕ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    {H : Ω → ℝ} {c : ℝ} {ϑ : ι → ℕ → Ω → ℝ}
    (hemm : IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (hH : Integrable H Q)
    (hϑ : IsPredictableStrategy ℱ N ϑ)
    (hint : ∀ i, ∀ j < N, Integrable (fun ω ↦ ϑ i j ω *
      (discountedAssetPrice S₀ S i (j + 1) ω - discountedAssetPrice S₀ S i j ω)) Q)
    (hdom : H ≤ᵐ[Q] fun ω ↦ c + multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω) :
    ∫ ω, H ω ∂Q ≤ c := by
  let : IsProbabilityMeasure Q := hemm.isProbabilityMeasure
  have hintG : Integrable (multiAssetGains (discountedAssetPrice S₀ S) ϑ N) Q :=
    integrable_multiAssetGains le_rfl hint
  have hle : ∫ ω, H ω ∂Q ≤ ∫ ω, c + multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω ∂Q :=
    integral_mono_ae hH ((integrable_const c).add hintG) hdom
  rw [integral_add (integrable_const c) hintG, integral_const, probReal_univ, one_smul,
    integral_multiAssetGains hemm.stronglyMeasurable_discountedAssetPrice
      hemm.integrable_discountedAssetPrice hemm.condExp_discountedAssetPrice hϑ hint le_rfl,
    add_zero] at hle; exact hle

/-- **Weak subhedging duality (general measurable space).** Under any equivalent martingale measure
`Q`, if an `ℱ`-predictable strategy `ϑ` with `Q`-integrable single-step discounted gains satisfies
`c + G_N(ϑ, X) ≤ᵐ[Q] H` for a `Q`-integrable discounted claim `H`, then `c ≤ ∫ H ∂Q`. -/
theorem IsEquivalentMartingaleMeasure.le_integral_of_subhedge
    {ℱ : Filtration ℕ mΩ} {P Q : Measure Ω} {N : ℕ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    {H : Ω → ℝ} {c : ℝ} {ϑ : ι → ℕ → Ω → ℝ}
    (hemm : IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (hH : Integrable H Q)
    (hϑ : IsPredictableStrategy ℱ N ϑ)
    (hint : ∀ i, ∀ j < N, Integrable (fun ω ↦ ϑ i j ω *
      (discountedAssetPrice S₀ S i (j + 1) ω - discountedAssetPrice S₀ S i j ω)) Q)
    (hdom : (fun ω ↦ c + multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω) ≤ᵐ[Q] H) :
    c ≤ ∫ ω, H ω ∂Q := by
  let : IsProbabilityMeasure Q := hemm.isProbabilityMeasure
  have hintG : Integrable (multiAssetGains (discountedAssetPrice S₀ S) ϑ N) Q :=
    integrable_multiAssetGains le_rfl hint
  have hle : ∫ ω, c + multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω ∂Q ≤ ∫ ω, H ω ∂Q :=
    integral_mono_ae ((integrable_const c).add hintG) hH hdom
  rw [integral_add (integrable_const c) hintG, integral_const, probReal_univ, one_smul,
    integral_multiAssetGains hemm.stronglyMeasurable_discountedAssetPrice
      hemm.integrable_discountedAssetPrice hemm.condExp_discountedAssetPrice hϑ hint le_rfl,
    add_zero] at hle; exact hle
end WeakDuality

section FiniteNonemptyCosts
variable {Ω ι : Type*} [Finite Ω] [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- On any finite sample space, `superhedgingCosts` is nonempty for every discounted claim `H`. -/
theorem superhedgingCosts_nonempty (ℱ : Filtration ℕ mΩ) (N : ℕ) (S₀ : ℕ → Ω → ℝ)
    (S : ι → ℕ → Ω → ℝ) (H : Ω → ℝ) : (superhedgingCosts ℱ N S₀ S H).Nonempty := by
  let _ := Fintype.ofFinite Ω
  refine ⟨∑ ω : Ω, |H ω|, 0, isPredictableStrategy_zero ℱ N, fun ω₀ ↦ ?_⟩
  rw [multiAssetGains_zero_strategy, add_zero]
  exact (le_abs_self (H ω₀)).trans (Finset.single_le_sum (fun ω _ ↦ abs_nonneg (H ω)) (mem_univ ω₀))

/-- On any finite sample space, `subhedgingCosts` is nonempty for every discounted claim `H`. -/
theorem subhedgingCosts_nonempty (ℱ : Filtration ℕ mΩ) (N : ℕ) (S₀ : ℕ → Ω → ℝ)
    (S : ι → ℕ → Ω → ℝ) (H : Ω → ℝ) : (subhedgingCosts ℱ N S₀ S H).Nonempty := by
  rw [subhedgingCosts_eq_neg_superhedgingCosts_neg]
  exact (superhedgingCosts_nonempty ℱ N S₀ S (-H)).neg
end FiniteNonemptyCosts

section FiniteWeakDualityAndCoherence
variable {Ω ι : Type*} [Finite Ω] [Fintype ι] {mΩ : MeasurableSpace Ω} [DiscreteMeasurableSpace Ω]

/-- On a finite discrete measurable space, every superhedging capital `c` bounds `∫ H ∂Q` above
under any equivalent martingale measure `Q`. -/
theorem IsEquivalentMartingaleMeasure.integral_le_of_mem_superhedgingCosts
    {ℱ : Filtration ℕ mΩ} {P Q : Measure Ω} {N : ℕ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    {H : Ω → ℝ} {c : ℝ} (hemm : IsEquivalentMartingaleMeasure ℱ P Q N S₀ S)
    (hc : c ∈ superhedgingCosts ℱ N S₀ S H) : ∫ ω, H ω ∂Q ≤ c := by
  let : IsProbabilityMeasure Q := hemm.isProbabilityMeasure
  rcases hc with ⟨ϑ, hϑ, hdom⟩
  exact hemm.integral_le_of_superhedge Integrable.of_finite hϑ
    (fun _ _ _ ↦ Integrable.of_finite) (ae_of_all Q hdom)

/-- On a finite discrete measurable space, every subhedging capital `c` bounds `∫ H ∂Q` below
under any equivalent martingale measure `Q`. -/
theorem IsEquivalentMartingaleMeasure.le_integral_of_mem_subhedgingCosts
    {ℱ : Filtration ℕ mΩ} {P Q : Measure Ω} {N : ℕ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    {H : Ω → ℝ} {c : ℝ} (hemm : IsEquivalentMartingaleMeasure ℱ P Q N S₀ S)
    (hc : c ∈ subhedgingCosts ℱ N S₀ S H) : c ≤ ∫ ω, H ω ∂Q := by
  let : IsProbabilityMeasure Q := hemm.isProbabilityMeasure
  rcases hc with ⟨ϑ, hϑ, hdom⟩
  exact hemm.le_integral_of_subhedge Integrable.of_finite hϑ
    (fun _ _ _ ↦ Integrable.of_finite) (ae_of_all Q hdom)

/-- When an EMM exists on a finite discrete space, `superhedgingCosts` is bounded below. -/
theorem bddBelow_superhedgingCosts {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    (hEMM : ∃ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (H : Ω → ℝ) :
    BddBelow (superhedgingCosts ℱ N S₀ S H) := by
  rcases hEMM with ⟨Q, hQ⟩
  exact ⟨∫ ω, H ω ∂Q, fun _ hc ↦ hQ.integral_le_of_mem_superhedgingCosts hc⟩

/-- When an EMM exists on a finite discrete space, `subhedgingCosts` is bounded above. -/
theorem bddAbove_subhedgingCosts {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    (hEMM : ∃ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (H : Ω → ℝ) :
    BddAbove (subhedgingCosts ℱ N S₀ S H) := by
  rcases hEMM with ⟨Q, hQ⟩; exact ⟨∫ ω, H ω ∂Q, fun _ hc ↦ hQ.le_integral_of_mem_subhedgingCosts hc⟩

/-- Weak superhedging price inequality on finite spaces: `∫ H ∂Q ≤ superhedgingPrice ℱ N S₀ S H`. -/
theorem IsEquivalentMartingaleMeasure.integral_le_superhedgingPrice {ℱ : Filtration ℕ mΩ}
    {P Q : Measure Ω} {N : ℕ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    (hemm : IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (H : Ω → ℝ) :
    ∫ ω, H ω ∂Q ≤ superhedgingPrice ℱ N S₀ S H :=
  le_csInf (superhedgingCosts_nonempty ℱ N S₀ S H)
    fun _ hc ↦ hemm.integral_le_of_mem_superhedgingCosts hc

/-- Weak subhedging price inequality on finite spaces: `subhedgingPrice ℱ N S₀ S H ≤ ∫ H ∂Q`. -/
theorem IsEquivalentMartingaleMeasure.subhedgingPrice_le_integral {ℱ : Filtration ℕ mΩ}
    {P Q : Measure Ω} {N : ℕ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    (hemm : IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (H : Ω → ℝ) :
    subhedgingPrice ℱ N S₀ S H ≤ ∫ ω, H ω ∂Q :=
  csSup_le (subhedgingCosts_nonempty ℱ N S₀ S H)
    fun _ hc ↦ hemm.le_integral_of_mem_subhedgingCosts hc

/-- Under an EMM on a finite space, `subhedgingPrice ≤ superhedgingPrice`. -/
theorem subhedgingPrice_le_superhedgingPrice {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    (hEMM : ∃ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (H : Ω → ℝ) :
    subhedgingPrice ℱ N S₀ S H ≤ superhedgingPrice ℱ N S₀ S H := by
  rcases hEMM with ⟨Q, hQ⟩
  exact (hQ.subhedgingPrice_le_integral H).trans (hQ.integral_le_superhedgingPrice H)

/-- In an arbitrage-free finite market, the superhedging price of the zero claim vanishes. -/
theorem superhedgingPrice_zero {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    (hEMM : ∃ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) :
    superhedgingPrice ℱ N S₀ S 0 = 0 := by
  refine le_antisymm
    (csInf_le (bddBelow_superhedgingCosts hEMM 0) (zero_mem_superhedgingCosts_zero ℱ N S₀ S)) ?_
  rcases hEMM with ⟨Q, hQ⟩; simpa using hQ.integral_le_superhedgingPrice 0

/-- Monotonicity of `superhedgingPrice` on an arbitrage-free finite market. -/
theorem superhedgingPrice_mono {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    (hEMM : ∃ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) {H₁ H₂ : Ω → ℝ} (hH : H₁ ≤ H₂) :
    superhedgingPrice ℱ N S₀ S H₁ ≤ superhedgingPrice ℱ N S₀ S H₂ :=
  csInf_le_csInf (bddBelow_superhedgingCosts hEMM H₁)
    (superhedgingCosts_nonempty ℱ N S₀ S H₂) (superhedgingCosts_anti hH)

/-- Cash-additivity (translation equivariance) of `superhedgingPrice`. -/
theorem superhedgingPrice_add_const {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    (hEMM : ∃ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (H : Ω → ℝ) (m : ℝ) :
    superhedgingPrice ℱ N S₀ S (H + fun _ ↦ m) = superhedgingPrice ℱ N S₀ S H + m := by
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_csInf (superhedgingCosts_nonempty ℱ N S₀ S H) fun c hc ↦ ?_
    rw [sub_le_iff_le_add]
    exact csInf_le (bddBelow_superhedgingCosts hEMM (H + fun _ ↦ m))
      (mem_superhedgingCosts_add_const_iff.mpr (by rwa [add_sub_cancel_right]))
  · refine le_csInf (superhedgingCosts_nonempty ℱ N S₀ S (H + fun _ ↦ m)) fun c hc ↦ ?_
    have hcm : superhedgingPrice ℱ N S₀ S H ≤ c - m :=
      csInf_le (bddBelow_superhedgingCosts hEMM H) (mem_superhedgingCosts_add_const_iff.mp hc)
    linarith

/-- Positive homogeneity of `superhedgingPrice` (`0 ≤ a`) on an arbitrage-free finite market. -/
theorem superhedgingPrice_smul_of_nonneg {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    (hEMM : ∃ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) {a : ℝ} (ha : 0 ≤ a) (H : Ω → ℝ) :
    superhedgingPrice ℱ N S₀ S (a • H) = a * superhedgingPrice ℱ N S₀ S H := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_smul, zero_mul, superhedgingPrice_zero hEMM]
  · refine le_antisymm ?_ ?_
    · rw [← inv_mul_le_iff₀ ha_pos]
      refine le_csInf (superhedgingCosts_nonempty ℱ N S₀ S H) fun c hc ↦ ?_
      rw [inv_mul_le_iff₀ ha_pos]
      exact csInf_le (bddBelow_superhedgingCosts hEMM (a • H)) (smul_mem_superhedgingCosts ha hc)
    · refine le_csInf (superhedgingCosts_nonempty ℱ N S₀ S (a • H)) fun c hc ↦ ?_
      have hinv : a⁻¹ * c ∈ superhedgingCosts ℱ N S₀ S H := by
        simpa [inv_smul_smul₀ ha_pos.ne'] using smul_mem_superhedgingCosts (inv_nonneg.mpr ha) hc
      exact (le_inv_mul_iff₀ ha_pos).mp (csInf_le (bddBelow_superhedgingCosts hEMM H) hinv)

/-- Subadditivity of `superhedgingPrice` on an arbitrage-free finite market. -/
theorem superhedgingPrice_add_le {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    (hEMM : ∃ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (H₁ H₂ : Ω → ℝ) :
    superhedgingPrice ℱ N S₀ S (H₁ + H₂) ≤
      superhedgingPrice ℱ N S₀ S H₁ + superhedgingPrice ℱ N S₀ S H₂ := by
  rw [← sub_le_iff_le_add']
  refine le_csInf (superhedgingCosts_nonempty ℱ N S₀ S H₂) fun c₂ hc₂ ↦ ?_
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
  refine le_csInf (superhedgingCosts_nonempty ℱ N S₀ S H₁) fun c₁ hc₁ ↦ ?_
  rw [sub_le_iff_le_add]
  exact csInf_le (bddBelow_superhedgingCosts hEMM (H₁ + H₂)) (add_mem_superhedgingCosts hc₁ hc₂)

/-- **Coherence of the superhedging price functional:** on an arbitrage-free finite market,
`superhedgingPrice ℱ N S₀ S` is a `ProbabilityTheory.IsCoherentRiskMeasure` on `Ω → ℝ` relative to
the constant unit claim `1 : Ω → ℝ`. -/
theorem isCoherentRiskMeasure_superhedgingPrice {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    (hEMM : ∃ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) :
    IsCoherentRiskMeasure (1 : Ω → ℝ) (superhedgingPrice ℱ N S₀ S) := by
  rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun _ _ h ↦ superhedgingPrice_mono hEMM h, fun H c ↦ ?_⟩,
    fun c hc H ↦ superhedgingPrice_smul_of_nonneg hEMM hc H, superhedgingPrice_add_le hEMM⟩
  have hunit : H + c • (1 : Ω → ℝ) = H + fun _ ↦ c := funext fun _ ↦ by simp
  rw [hunit, superhedgingPrice_add_const hEMM H c]

/-- Every superhedging price functional on an arbitrage-free finite market is also a convex risk
measure (`ProbabilityTheory.IsConvexRiskMeasure`). -/
theorem isConvexRiskMeasure_superhedgingPrice {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    (hEMM : ∃ Q, IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) :
    IsConvexRiskMeasure (1 : Ω → ℝ) (superhedgingPrice ℱ N S₀ S) :=
  (isCoherentRiskMeasure_superhedgingPrice hEMM).isConvexRiskMeasure
end FiniteWeakDualityAndCoherence

end ProbabilityTheory
