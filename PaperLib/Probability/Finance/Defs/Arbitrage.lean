module

public import PaperLib.Probability.Finance.Defs.Portfolio
public import TauCeti.Probability.Finance.Arbitrage

/-!
# Predictable Strategies, Equivalent Martingale Measures, and Multi-Asset Arbitrage Equivalences

This module defines discrete-time predictable multi-asset risky strategies, equivalent martingale
measures, and arbitrage characterizations building on
`PaperLib.Probability.Finance.Defs.Portfolio` and `TauCeti.Finance.IsArbitrage`:

1. **Single-step and predictable strategies**: `ProbabilityTheory.singleStepStrategy` and
   `ProbabilityTheory.IsPredictableStrategy`, with closure under linear operations and indicator
   predictability.
2. **Equivalent martingale measures**: `ProbabilityTheory.IsEquivalentMartingaleMeasure` together
   with its probability-measure, mutual-absolute-continuity, adaptedness, integrability,
   martingale, and horizon-monotonicity projections.
3. **Multi-asset arbitrage equivalences**: reduction of self-financing portfolio arbitrage to
   zero-cost discounted gains (`ProbabilityTheory.isArbitrage_portfolioWealth_iff_multiAssetGains`),
   the explicit nonpositive-initial-cost arbitrage upgrade
   (`ProbabilityTheory.IsSelfFinancingPortfolio.exists_zero_cost_isArbitrage_of_nonpos`), and the
   three-way arbitrage `List.TFAE` (`ProbabilityTheory.tfae_arbitrage_multiAsset`).

## Main declarations

* `ProbabilityTheory.singleStepStrategy`: single-asset, single-step trading strategy concentrated
  on `(i₀, k₀)`.
* `ProbabilityTheory.IsPredictableStrategy`: discrete-time predictability of risky holdings on
  horizon `N`.
* `ProbabilityTheory.IsEquivalentMartingaleMeasure`: equivalent martingale measure `Q` for
  `(S₀, S)` relative to `(ℱ, P)` on horizon `N`, with projections `isProbabilityMeasure`,
  `absolutelyContinuous_left`, `absolutelyContinuous_right`,
  `stronglyMeasurable_discountedAssetPrice`, `integrable_discountedAssetPrice`,
  `condExp_discountedAssetPrice`, and `mono`.
* `ProbabilityTheory.isArbitrage_portfolioWealth_iff_multiAssetGains`: equivalence between
  self-financing portfolio arbitrage and zero-cost discounted-gain arbitrage.
* `ProbabilityTheory.IsSelfFinancingPortfolio.exists_zero_cost_isArbitrage_of_nonpos`: upgrade of
  a nonpositive-initial-cost arbitrage to a zero-cost `TauCeti.Finance.IsArbitrage`.
* `ProbabilityTheory.tfae_arbitrage_multiAsset`: three-way `List.TFAE` equivalence between
  predictable zero-cost portfolio arbitrage, nonpositive-initial-cost portfolio arbitrage, and
  discounted-gain arbitrage.
* `ProbabilityTheory.exists_nontrivial_isPredictableStrategy`,
  `ProbabilityTheory.exists_nontrivial_not_isPredictableStrategy`,
  `ProbabilityTheory.exists_nontrivial_isEquivalentMartingaleMeasure`,
  `ProbabilityTheory.exists_nontrivial_not_isEquivalentMartingaleMeasure`: non-vacuity and
  non-tautology witnesses on `Bool`.
-/

public section

open Filter Set MeasureTheory Finset
open scoped MeasureTheory

namespace ProbabilityTheory

/-! ### Predictable strategies and equivalent martingale measures -/

section PredictableAndEMM

/-- A single-asset, single-step trading strategy holding `g ω` units of asset `i₀` over
`(k₀, k₀ + 1]` and `0` for every other asset or trading date. Defined via `Set.indicator` on
`{(i₀, k₀)}` so no `[DecidableEq ι]` typeclass is required. -/
noncomputable def singleStepStrategy {Ω ι : Type*} (i₀ : ι) (k₀ : ℕ) (g : Ω → ℝ)
    (i : ι) (k : ℕ) (ω : Ω) : ℝ := ({(i₀, k₀)} : Set (ι × ℕ)).indicator (fun _ ↦ g ω) (i, k)

/-- Definitional formula for `singleStepStrategy`. -/
theorem singleStepStrategy_def {Ω ι : Type*} (i₀ : ι) (k₀ : ℕ) (g : Ω → ℝ) (i : ι) (k : ℕ)
    (ω : Ω) :
    singleStepStrategy i₀ k₀ g i k ω =
      ({(i₀, k₀)} : Set (ι × ℕ)).indicator (fun _ ↦ g ω) (i, k) := (rfl)

/-- Evaluating `singleStepStrategy i₀ k₀ g` at its active asset `i₀` and date `k₀` returns `g ω`. -/
@[simp, grind =]
theorem singleStepStrategy_self {Ω ι : Type*} (i₀ : ι) (k₀ : ℕ) (g : Ω → ℝ) (ω : Ω) :
    singleStepStrategy i₀ k₀ g i₀ k₀ ω = g ω := Set.indicator_of_mem (Set.mem_singleton _) _

/-- Evaluating `singleStepStrategy i₀ k₀ g` away from `(i₀, k₀)` returns `0`. -/
theorem singleStepStrategy_of_ne {Ω ι : Type*} {i₀ i : ι} {k₀ k : ℕ} (g : Ω → ℝ)
    (h : i ≠ i₀ ∨ k ≠ k₀) (ω : Ω) :
    singleStepStrategy i₀ k₀ g i k ω = 0 := by
  refine Set.indicator_of_notMem ?_ _
  simp only [Set.mem_singleton_iff, Prod.mk.injEq, not_and_or]
  exact h

/-- Cumulative gains of `singleStepStrategy i₀ k₀ g` at any horizon `n > k₀` equal the single
increment `g ω * (X i₀ (k₀ + 1) ω - X i₀ k₀ ω)`. -/
@[simp]
theorem multiAssetGains_singleStepStrategy {Ω ι : Type*} [Fintype ι] (X : ι → ℕ → Ω → ℝ)
    (i₀ : ι) {k₀ n : ℕ} (hk₀ : k₀ < n) (g : Ω → ℝ) (ω : Ω) :
    multiAssetGains X (singleStepStrategy i₀ k₀ g) n ω =
      g ω * (X i₀ (k₀ + 1) ω - X i₀ k₀ ω) := by
  rw [multiAssetGains_single_step hk₀ ω fun i k _ h ↦ singleStepStrategy_of_ne g h ω,
    singleStepStrategy_self]

/-- A multi-asset risky trading strategy `ϑ : ι → ℕ → Ω → ℝ` is **predictable** on horizon `N`
with respect to a discrete-time filtration `ℱ` if for every asset `i` and every trading date
`k < N`, the holding `ϑ i k` chosen at date `k` for `(k, k + 1]` is `ℱ k`-strongly measurable. -/
def IsPredictableStrategy {Ω ι : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (N : ℕ)
    (ϑ : ι → ℕ → Ω → ℝ) : Prop := ∀ i, ∀ k < N, StronglyMeasurable[ℱ k] (ϑ i k)

/-- Definitional characterization of `IsPredictableStrategy`. -/
@[simp, grind =]
theorem isPredictableStrategy_iff {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {N : ℕ} {ϑ : ι → ℕ → Ω → ℝ} :
    IsPredictableStrategy ℱ N ϑ ↔ ∀ i, ∀ k < N, StronglyMeasurable[ℱ k] (ϑ i k) := Iff.rfl

/-- The zero risky strategy is predictable on every horizon. -/
theorem isPredictableStrategy_zero {Ω ι : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (N : ℕ) :
    IsPredictableStrategy ℱ N (0 : ι → ℕ → Ω → ℝ) := fun _ _ _ ↦ stronglyMeasurable_zero

/-- Predictability is downward-closed in the horizon `N`. -/
theorem IsPredictableStrategy.mono {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {M N : ℕ} {ϑ : ι → ℕ → Ω → ℝ} (h : IsPredictableStrategy ℱ N ϑ) (hMN : M ≤ N) :
    IsPredictableStrategy ℱ M ϑ := fun i k hk ↦ h i k (hk.trans_le hMN)

/-- Predictable risky strategies are closed under addition. -/
theorem IsPredictableStrategy.add {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {N : ℕ} {ϑ₁ ϑ₂ : ι → ℕ → Ω → ℝ}
    (h₁ : IsPredictableStrategy ℱ N ϑ₁) (h₂ : IsPredictableStrategy ℱ N ϑ₂) :
    IsPredictableStrategy ℱ N (ϑ₁ + ϑ₂) := fun i k hk ↦ (h₁ i k hk).add (h₂ i k hk)

/-- Predictable risky strategies are closed under real scalar multiplication. -/
theorem IsPredictableStrategy.smul {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {N : ℕ} {ϑ : ι → ℕ → Ω → ℝ} (h : IsPredictableStrategy ℱ N ϑ) (c : ℝ) :
    IsPredictableStrategy ℱ N (c • ϑ) := fun i k hk ↦ (h i k hk).const_smul c

/-- Predictable risky strategies are closed under negation. -/
theorem IsPredictableStrategy.neg {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {N : ℕ} {ϑ : ι → ℕ → Ω → ℝ} (h : IsPredictableStrategy ℱ N ϑ) :
    IsPredictableStrategy ℱ N (-ϑ) := fun i k hk ↦ (h i k hk).neg

/-- Predictable risky strategies are closed under subtraction. -/
theorem IsPredictableStrategy.sub {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {N : ℕ} {ϑ₁ ϑ₂ : ι → ℕ → Ω → ℝ}
    (h₁ : IsPredictableStrategy ℱ N ϑ₁) (h₂ : IsPredictableStrategy ℱ N ϑ₂) :
    IsPredictableStrategy ℱ N (ϑ₁ - ϑ₂) := fun i k hk ↦ (h₁ i k hk).sub (h₂ i k hk)

/-- A single-step strategy `singleStepStrategy i₀ k₀ g` with `g` strongly `ℱ k₀`-measurable is
predictable on every horizon `N`. -/
theorem isPredictableStrategy_singleStepStrategy {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (N : ℕ) (i₀ : ι) (k₀ : ℕ) {g : Ω → ℝ}
    (hg : StronglyMeasurable[ℱ k₀] g) :
    IsPredictableStrategy ℱ N (singleStepStrategy i₀ k₀ g) := by
  classical
  intro i k _
  by_cases hik : i = i₀ ∧ k = k₀
  · rcases hik with ⟨hi, hk⟩
    subst hi hk
    have heq : singleStepStrategy i k g i k = g := funext (singleStepStrategy_self i k g)
    rwa [heq]
  · have heq : singleStepStrategy i₀ k₀ g i k = 0 :=
      funext (singleStepStrategy_of_ne g (not_and_or.mp hik))
    rw [heq]
    exact stronglyMeasurable_zero

/-- A single-step indicator strategy holding `c` units of asset `i₀` on the event `A ∈ ℱ k₀` at
date `k₀` and `0` elsewhere is predictable on every horizon `N`. -/
theorem isPredictableStrategy_single_indicator {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (N : ℕ) (i₀ : ι) (k₀ : ℕ) {A : Set Ω}
    (hA : MeasurableSet[ℱ k₀] A) (c : ℝ) :
    IsPredictableStrategy ℱ N (singleStepStrategy i₀ k₀ (A.indicator fun _ ↦ c)) :=
  isPredictableStrategy_singleStepStrategy ℱ N i₀ k₀ (stronglyMeasurable_const.indicator hA)

/-- A measure `Q` is an **equivalent martingale measure** (EMM) for the market `(S₀, S)` relative
to `(ℱ, P)` on horizon `N` if `Q` is a probability measure mutually absolutely continuous with `P`
(`P ≪ Q` and `Q ≪ P`) under which every discounted risky asset price process
`discountedAssetPrice S₀ S i` is `ℱ`-adapted, `Q`-integrable on `[0, N]`, and a `Q`-martingale up
to `N`. -/
def IsEquivalentMartingaleMeasure {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (P Q : Measure Ω) (N : ℕ) (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) :
    Prop :=
  IsProbabilityMeasure Q ∧ P ≪ Q ∧ Q ≪ P ∧
    (∀ i, ∀ k ≤ N, StronglyMeasurable[ℱ k] (discountedAssetPrice S₀ S i k)) ∧
    (∀ i, ∀ k ≤ N, Integrable (discountedAssetPrice S₀ S i k) Q) ∧
    ∀ i, ∀ k < N,
      Q[discountedAssetPrice S₀ S i (k + 1) | ℱ k] =ᵐ[Q] discountedAssetPrice S₀ S i k

/-- Definitional characterization of `IsEquivalentMartingaleMeasure`. -/
@[simp, grind =]
theorem isEquivalentMartingaleMeasure_iff {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P Q : Measure Ω} {N : ℕ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} :
    IsEquivalentMartingaleMeasure ℱ P Q N S₀ S ↔
      IsProbabilityMeasure Q ∧ P ≪ Q ∧ Q ≪ P ∧
        (∀ i, ∀ k ≤ N, StronglyMeasurable[ℱ k] (discountedAssetPrice S₀ S i k)) ∧
        (∀ i, ∀ k ≤ N, Integrable (discountedAssetPrice S₀ S i k) Q) ∧
        ∀ i, ∀ k < N,
          Q[discountedAssetPrice S₀ S i (k + 1) | ℱ k] =ᵐ[Q] discountedAssetPrice S₀ S i k :=
  Iff.rfl

section EMMProjections

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P Q : Measure Ω}
  {N : ℕ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}

/-- An equivalent martingale measure is a probability measure. -/
theorem IsEquivalentMartingaleMeasure.isProbabilityMeasure
    (h : IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) :
    IsProbabilityMeasure Q := h.1

/-- Under an equivalent martingale measure `Q`, the physical measure `P` is absolutely continuous
with respect to `Q`. -/
theorem IsEquivalentMartingaleMeasure.absolutelyContinuous_left
    (h : IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) :
    P ≪ Q := h.2.1

/-- An equivalent martingale measure `Q` is absolutely continuous with respect to `P`. -/
theorem IsEquivalentMartingaleMeasure.absolutelyContinuous_right
    (h : IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) :
    Q ≪ P := h.2.2.1

/-- Adaptedness projection: every discounted risky asset price is `ℱ k`-strongly measurable for
`k ≤ N`. -/
theorem IsEquivalentMartingaleMeasure.stronglyMeasurable_discountedAssetPrice
    (h : IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (i : ι) {k : ℕ} (hk : k ≤ N) :
    StronglyMeasurable[ℱ k] (discountedAssetPrice S₀ S i k) := h.2.2.2.1 i k hk

/-- Integrability projection: every discounted risky asset price is `Q`-integrable for `k ≤ N`. -/
theorem IsEquivalentMartingaleMeasure.integrable_discountedAssetPrice
    (h : IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (i : ι) {k : ℕ} (hk : k ≤ N) :
    Integrable (discountedAssetPrice S₀ S i k) Q := h.2.2.2.2.1 i k hk

/-- Martingale projection: one-step conditional expectation of discounted asset `i` under `Q`. -/
theorem IsEquivalentMartingaleMeasure.condExp_discountedAssetPrice
    (h : IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (i : ι) {k : ℕ} (hk : k < N) :
    Q[discountedAssetPrice S₀ S i (k + 1) | ℱ k] =ᵐ[Q] discountedAssetPrice S₀ S i k :=
  h.2.2.2.2.2 i k hk

/-- Equivalent martingale measures restrict to any shorter horizon `M ≤ N`. -/
theorem IsEquivalentMartingaleMeasure.mono {M : ℕ}
    (h : IsEquivalentMartingaleMeasure ℱ P Q N S₀ S) (hMN : M ≤ N) :
    IsEquivalentMartingaleMeasure ℱ P Q M S₀ S :=
  ⟨h.1, h.2.1, h.2.2.1,
    fun i _ hk ↦ h.stronglyMeasurable_discountedAssetPrice i (hk.trans hMN),
    fun i _ hk ↦ h.integrable_discountedAssetPrice i (hk.trans hMN),
    fun i _ hk ↦ h.condExp_discountedAssetPrice i (hk.trans_le hMN)⟩

end EMMProjections

/-! ### Arbitrage reductions and three-way equivalence -/

section ArbitrageEquivalences

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- **Arbitrage reduction to zero-cost discounted gains.** When the numéraire price is strictly
positive on `[0, N]`, a self-financing portfolio `(b, ϑ)` is an arbitrage under `P`
(`TauCeti.Finance.IsArbitrage`) if and only if its initial wealth vanishes `P`-almost surely and
its cumulative discounted risky gains form a zero-cost arbitrage under `P`. -/
theorem isArbitrage_portfolioWealth_iff_multiAssetGains {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} {b : ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ}
    (hsf : IsSelfFinancingPortfolio N S₀ S b ϑ)
    (hS₀ : ∀ k ≤ N, ∀ ω, 0 < S₀ k ω) :
    TauCeti.Finance.IsArbitrage P (portfolioWealth S₀ S b ϑ 0) (portfolioWealth S₀ S b ϑ N) ↔
      portfolioWealth S₀ S b ϑ 0 =ᵐ[P] 0 ∧
        TauCeti.Finance.IsArbitrage P 0 (multiAssetGains (discountedAssetPrice S₀ S) ϑ N) := by
  have hS₀_ne : ∀ k ≤ N, ∀ ω, S₀ k ω ≠ 0 := fun k hk ω ↦ (hS₀ k hk ω).ne'
  have hscale := TauCeti.Finance.isArbitrage_mul_iff (P := P)
    (c₀ := fun ω ↦ (S₀ 0 ω)⁻¹) (c := fun ω ↦ (S₀ N ω)⁻¹)
    (v := portfolioWealth S₀ S b ϑ 0) (V := portfolioWealth S₀ S b ϑ N)
    (ae_of_all P fun ω ↦ inv_ne_zero (hS₀_ne 0 (Nat.zero_le N) ω))
    (ae_of_all P fun ω ↦ inv_pos.mpr (hS₀ N le_rfl ω))
  rw [← hscale]
  have hterm : ∀ ω, ((fun ω' ↦ (S₀ N ω')⁻¹) * portfolioWealth S₀ S b ϑ N) ω =
      ((fun ω' ↦ (S₀ 0 ω')⁻¹) * portfolioWealth S₀ S b ϑ 0) ω +
        multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω := fun ω ↦ by
    simp only [Pi.mul_apply, inv_mul_eq_div, portfolioWealth_zero]
    exact hsf.discounted_terminal_wealth_eq hS₀_ne ω
  have hv0_iff : ((fun ω ↦ (S₀ 0 ω)⁻¹) * portfolioWealth S₀ S b ϑ 0 =ᵐ[P] 0) ↔
      portfolioWealth S₀ S b ϑ 0 =ᵐ[P] 0 := by
    refine ⟨fun h ↦ h.mono fun ω hω ↦ ?_, fun h ↦ h.mono fun ω hω ↦ ?_⟩
    · exact (mul_eq_zero.mp hω).resolve_left (inv_ne_zero (hS₀_ne 0 (Nat.zero_le N) ω))
    · simp only [Pi.mul_apply, Pi.zero_apply] at hω ⊢
      rw [hω, mul_zero]
  constructor
  · intro harb
    rw [TauCeti.Finance.isArbitrage_iff] at harb ⊢
    have hv0 : portfolioWealth S₀ S b ϑ 0 =ᵐ[P] 0 := hv0_iff.mp harb.1
    have hVG : (fun ω ↦ (S₀ N ω)⁻¹) * portfolioWealth S₀ S b ϑ N =ᵐ[P]
        multiAssetGains (discountedAssetPrice S₀ S) ϑ N := by
      filter_upwards [harb.1] with ω hω
      rw [hterm ω, hω, Pi.zero_apply, zero_add]
    have hset : {ω | 0 < multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω} =ᵐ[P]
        {ω | 0 < ((fun ω' ↦ (S₀ N ω')⁻¹) * portfolioWealth S₀ S b ϑ N) ω} := by
      filter_upwards [hVG] with ω hω
      simp [hω]
    exact ⟨hv0, EventuallyEq.rfl, harb.2.1.trans_eq hVG, (measure_congr hset).symm ▸ harb.2.2⟩
  · rintro ⟨hv0, harbG⟩
    rw [TauCeti.Finance.isArbitrage_iff] at harbG ⊢
    have hv0' : (fun ω ↦ (S₀ 0 ω)⁻¹) * portfolioWealth S₀ S b ϑ 0 =ᵐ[P] 0 := hv0_iff.mpr hv0
    have hVG : (fun ω ↦ (S₀ N ω)⁻¹) * portfolioWealth S₀ S b ϑ N =ᵐ[P]
        multiAssetGains (discountedAssetPrice S₀ S) ϑ N := by
      filter_upwards [hv0'] with ω hω
      rw [hterm ω, hω, Pi.zero_apply, zero_add]
    have hset : {ω | 0 < ((fun ω' ↦ (S₀ N ω')⁻¹) * portfolioWealth S₀ S b ϑ N) ω} =ᵐ[P]
        {ω | 0 < multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω} := by
      filter_upwards [hVG] with ω hω
      simp [hω]
    exact ⟨hv0', harbG.2.1.trans_eq hVG.symm, (measure_congr hset).symm ▸ harbG.2.2⟩

/-- **Nonpositive-initial-cost arbitrage upgrade.** If a self-financing portfolio `(b, ϑ)` on a
market with strictly positive numéraire prices has `P`-almost surely nonpositive initial wealth,
`P`-almost surely nonnegative terminal wealth, and either strictly negative initial wealth on a
set of positive `P`-measure or strictly positive terminal wealth on a set of positive `P`-measure,
then parking `-portfolioWealth S₀ S b ϑ 0 / S₀ 0` extra units in the numéraire yields an explicit
zero-cost self-financing portfolio `b'` with identical risky holdings `ϑ` that is a
`TauCeti.Finance.IsArbitrage` under `P`. -/
theorem IsSelfFinancingPortfolio.exists_zero_cost_isArbitrage_of_nonpos {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} {b : ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ}
    (hsf : IsSelfFinancingPortfolio N S₀ S b ϑ)
    (hS₀ : ∀ k ≤ N, ∀ ω, 0 < S₀ k ω)
    (hv₀ : portfolioWealth S₀ S b ϑ 0 ≤ᵐ[P] 0)
    (hVN : 0 ≤ᵐ[P] portfolioWealth S₀ S b ϑ N)
    (hstrict : 0 < P {ω | portfolioWealth S₀ S b ϑ 0 ω < 0} ∨
      0 < P {ω | 0 < portfolioWealth S₀ S b ϑ N ω}) :
    let b' : ℕ → Ω → ℝ := b + fun _ ω ↦ -portfolioWealth S₀ S b ϑ 0 ω / S₀ 0 ω
    IsSelfFinancingPortfolio N S₀ S b' ϑ ∧
      (∀ ω, portfolioWealth S₀ S b' ϑ 0 ω = 0) ∧
      TauCeti.Finance.IsArbitrage P (portfolioWealth S₀ S b' ϑ 0)
        (portfolioWealth S₀ S b' ϑ N) := by
  intro b'
  have hconst : IsSelfFinancingPortfolio N S₀ S
      (fun _ ω ↦ -portfolioWealth S₀ S b ϑ 0 ω / S₀ 0 ω) 0 :=
    isSelfFinancingPortfolio_const N S₀ S (fun ω ↦ -portfolioWealth S₀ S b ϑ 0 ω / S₀ 0 ω) 0
  have hsf' : IsSelfFinancingPortfolio N S₀ S b' ϑ := by
    simpa only [b', add_zero] using hsf.add hconst
  have hzero : ∀ ω, portfolioWealth S₀ S b' ϑ 0 ω = 0 := fun ω ↦ by
    have h0ne : S₀ 0 ω ≠ 0 := (hS₀ 0 (Nat.zero_le N) ω).ne'
    have hadd := portfolioWealth_add S₀ S b (fun _ ω' ↦ -portfolioWealth S₀ S b ϑ 0 ω' / S₀ 0 ω')
      ϑ 0 0 ω
    rw [add_zero] at hadd
    rw [hadd]
    simp only [portfolioWealth_zero, portfolioCost_apply, Pi.zero_apply, zero_mul, sum_const_zero,
      add_zero, div_mul_cancel₀ _ h0ne]
    ring
  have hpayN : ∀ ω, portfolioWealth S₀ S b' ϑ N ω =
      portfolioWealth S₀ S b ϑ N ω +
        (-portfolioWealth S₀ S b ϑ 0 ω / S₀ 0 ω) * S₀ N ω := fun ω ↦ by
    have hadd := portfolioWealth_add S₀ S b (fun _ ω' ↦ -portfolioWealth S₀ S b ϑ 0 ω' / S₀ 0 ω')
      ϑ 0 N ω
    rw [add_zero] at hadd
    rw [hadd]
    cases N with
    | zero =>
      simp only [portfolioWealth_zero, portfolioCost_apply, Pi.zero_apply, zero_mul, sum_const_zero,
        add_zero]
    | succ m =>
      simp only [portfolioWealth_succ, portfolioPayoff_apply, Pi.zero_apply, zero_mul,
        sum_const_zero, add_zero]
  refine ⟨hsf', hzero, ?_⟩
  rw [TauCeti.Finance.isArbitrage_iff]
  have hsurplus_nonneg : ∀ᵐ ω ∂P,
      0 ≤ (-portfolioWealth S₀ S b ϑ 0 ω / S₀ 0 ω) * S₀ N ω := by
    filter_upwards [hv₀] with ω hω
    have hneg : 0 ≤ -portfolioWealth S₀ S b ϑ 0 ω := neg_nonneg.mpr hω
    exact mul_nonneg (div_nonneg hneg (hS₀ 0 (Nat.zero_le N) ω).le) (hS₀ N le_rfl ω).le
  refine ⟨ae_of_all P hzero, ?_, ?_⟩
  · filter_upwards [hVN, hsurplus_nonneg] with ω h1 h2
    rw [Pi.zero_apply, hpayN ω]
    exact add_nonneg h1 h2
  · rcases hstrict with hpos0 | hposN
    · have hsub : {ω | portfolioWealth S₀ S b ϑ 0 ω < 0} ∩ {ω | 0 ≤ portfolioWealth S₀ S b ϑ N ω} ⊆
          {ω | 0 < portfolioWealth S₀ S b' ϑ N ω} := by
        rintro ω ⟨hω0, hωN⟩
        change 0 < portfolioWealth S₀ S b' ϑ N ω
        rw [hpayN ω]
        have hω0' : portfolioWealth S₀ S b ϑ 0 ω < 0 := hω0
        have hωN' : 0 ≤ portfolioWealth S₀ S b ϑ N ω := hωN
        have hpos_term : 0 < (-portfolioWealth S₀ S b ϑ 0 ω / S₀ 0 ω) * S₀ N ω :=
          mul_pos (div_pos (neg_pos.mpr hω0') (hS₀ 0 (Nat.zero_le N) ω)) (hS₀ N le_rfl ω)
        linarith
      have hae_eq : ({ω | portfolioWealth S₀ S b ϑ 0 ω < 0} ∩
          {ω | 0 ≤ portfolioWealth S₀ S b ϑ N ω} : Set Ω) =ᵐ[P]
          {ω | portfolioWealth S₀ S b ϑ 0 ω < 0} := by
        filter_upwards [hVN] with ω hω
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩
      exact (hpos0.trans_eq (measure_congr hae_eq).symm).trans_le (measure_mono hsub)
    · have hsub : {ω | 0 < portfolioWealth S₀ S b ϑ N ω} ∩
          {ω | 0 ≤ (-portfolioWealth S₀ S b ϑ 0 ω / S₀ 0 ω) * S₀ N ω} ⊆
          {ω | 0 < portfolioWealth S₀ S b' ϑ N ω} := by
        rintro ω ⟨hωN, hωS⟩
        have hωN' : 0 < portfolioWealth S₀ S b ϑ N ω := hωN
        have hωS' : 0 ≤ (-portfolioWealth S₀ S b ϑ 0 ω / S₀ 0 ω) * S₀ N ω := hωS
        change 0 < portfolioWealth S₀ S b' ϑ N ω
        rw [hpayN ω]
        linarith
      have hae_eq : ({ω | 0 < portfolioWealth S₀ S b ϑ N ω} ∩
          {ω | 0 ≤ (-portfolioWealth S₀ S b ϑ 0 ω / S₀ 0 ω) * S₀ N ω} : Set Ω) =ᵐ[P]
          {ω | 0 < portfolioWealth S₀ S b ϑ N ω} := by
        filter_upwards [hsurplus_nonneg] with ω hω
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩
      exact (hposN.trans_eq (measure_congr hae_eq).symm).trans_le (measure_mono hsub)

/-- **Three-way equivalence of multi-asset arbitrage (`List.TFAE`)**: when `S₀` is strictly positive
and `ℱ`-adapted on `[0, N]` and `discountedAssetPrice S₀ S` is `ℱ`-adapted on `[0, N)`, existence of
a predictable self-financing zero-cost arbitrage is equivalent to existence of a predictable
self-financing arbitrage with relaxed nonpositive initial wealth `≤ᵐ[P] 0`, and to existence of a
predictable risky strategy generating a zero-cost discounted-gain arbitrage. -/
theorem tfae_arbitrage_multiAsset {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    (hS0_pos : ∀ k ≤ N, ∀ ω, 0 < S₀ k ω)
    (hS0_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (S₀ k))
    (hX_meas : ∀ i, ∀ k < N, StronglyMeasurable[ℱ k] (discountedAssetPrice S₀ S i k)) :
    List.TFAE
      [∃ (b : ℕ → Ω → ℝ) (ϑ : ι → ℕ → Ω → ℝ),
          IsPredictableStrategy ℱ N ϑ ∧ (∀ k < N, StronglyMeasurable[ℱ k] (b k)) ∧
          IsSelfFinancingPortfolio N S₀ S b ϑ ∧
          TauCeti.Finance.IsArbitrage P (portfolioWealth S₀ S b ϑ 0) (portfolioWealth S₀ S b ϑ N),
       ∃ (b : ℕ → Ω → ℝ) (ϑ : ι → ℕ → Ω → ℝ),
          IsPredictableStrategy ℱ N ϑ ∧ (∀ k < N, StronglyMeasurable[ℱ k] (b k)) ∧
          IsSelfFinancingPortfolio N S₀ S b ϑ ∧
          portfolioWealth S₀ S b ϑ 0 ≤ᵐ[P] 0 ∧ 0 ≤ᵐ[P] portfolioWealth S₀ S b ϑ N ∧
          0 < P {ω | 0 < portfolioWealth S₀ S b ϑ N ω},
       ∃ ϑ : ι → ℕ → Ω → ℝ,
          IsPredictableStrategy ℱ N ϑ ∧
          TauCeti.Finance.IsArbitrage P 0 (multiAssetGains (discountedAssetPrice S₀ S) ϑ N)] := by
  have hS_meas : ∀ i, ∀ k < N, StronglyMeasurable[ℱ k] (S i k) := fun i k hk ↦ by
    have heq : S i k = fun ω ↦ discountedAssetPrice S₀ S i k ω * S₀ k ω :=
      funext fun ω ↦ by rw [discountedAssetPrice_apply, div_mul_cancel₀ _ (hS0_pos k hk.le ω).ne']
    rw [heq]; exact (hX_meas i k hk).mul (hS0_meas k hk.le)
  tfae_have 1 → 2 := by
    rintro ⟨b, ϑ, hϑ, hb, hsf, harb⟩; rw [TauCeti.Finance.isArbitrage_iff] at harb
    exact ⟨b, ϑ, hϑ, hb, hsf, harb.1.le, harb.2.1, harb.2.2⟩
  tfae_have 2 → 1 := by
    rintro ⟨b, ϑ, hϑ, hb, hsf, hv₀, hVN, hpos⟩
    by_cases hN0 : N = 0
    · subst hN0
      have hnull : P {ω | 0 < portfolioWealth S₀ S b ϑ 0 ω} = 0 := by
        simpa only [EventuallyLE, Pi.zero_apply, ae_iff, not_le] using hv₀
      exact absurd (hpos.trans_eq hnull) (lt_irrefl 0)
    have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    let A : Set Ω := {ω | portfolioWealth S₀ S b ϑ 0 ω ≤ 0}
    have hv0_meas : StronglyMeasurable[ℱ 0] (portfolioWealth S₀ S b ϑ 0) := by
      have hsum : (fun ω ↦ ∑ i, ϑ i 0 ω * S i 0 ω) = ∑ i, fun ω ↦ ϑ i 0 ω * S i 0 ω := by
        ext ω; simp only [Finset.sum_apply]
      have hv0_eq : portfolioWealth S₀ S b ϑ 0 =
          fun ω ↦ b 0 ω * S₀ 0 ω + ∑ i, ϑ i 0 ω * S i 0 ω :=
        funext fun ω ↦ by rw [portfolioWealth_zero, portfolioCost_apply]
      rw [hv0_eq]
      refine ((hb 0 hNpos).mul (hS0_meas 0 (Nat.zero_le N))).add (hsum ▸ ?_)
      exact Finset.stronglyMeasurable_sum _ fun i _ ↦ (hϑ i 0 hNpos).mul (hS_meas i 0 hNpos)
    have hA_meas0 : MeasurableSet[ℱ 0] A := by
      let : MeasurableSpace Ω := ℱ 0; exact measurableSet_le hv0_meas.measurable measurable_const
    let bA : ℕ → Ω → ℝ := fun k ↦ A.indicator (b k)
    let ϑA : ι → ℕ → Ω → ℝ := fun i k ↦ A.indicator (ϑ i k)
    have hϑA : IsPredictableStrategy ℱ N ϑA := fun i k hk ↦ by
      let : MeasurableSpace Ω := ℱ k
      exact (hϑ i k hk).indicator (ℱ.mono (Nat.zero_le k) A hA_meas0)
    have hbA : ∀ k < N, StronglyMeasurable[ℱ k] (bA k) := fun k hk ↦ by
      let : MeasurableSpace Ω := ℱ k; exact (hb k hk).indicator (ℱ.mono (Nat.zero_le k) A hA_meas0)
    have hcostA : ∀ k ω, portfolioCost S₀ S bA ϑA k ω =
        A.indicator (portfolioCost S₀ S b ϑ k) ω := fun k ω ↦ by
      by_cases hω : ω ∈ A <;> simp [bA, ϑA, hω]
    have hpayA : ∀ k ω, portfolioPayoff S₀ S bA ϑA k ω =
        A.indicator (portfolioPayoff S₀ S b ϑ k) ω := fun k ω ↦ by
      by_cases hω : ω ∈ A <;> simp [bA, ϑA, hω]
    have hwealthA : ∀ n ω, portfolioWealth S₀ S bA ϑA n ω =
        A.indicator (portfolioWealth S₀ S b ϑ n) ω := fun n ω ↦ by
      cases n with
      | zero =>
        rw [portfolioWealth_zero, funext (portfolioWealth_zero S₀ S b ϑ), hcostA 0 ω]
      | succ k =>
        rw [portfolioWealth_succ, funext (portfolioWealth_succ S₀ S b ϑ k), hpayA k ω]
    have hsfA : IsSelfFinancingPortfolio N S₀ S bA ϑA :=
      isSelfFinancingPortfolio_iff.mpr fun k hk ω ↦ by
        rw [hcostA, hpayA]
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω,
            isSelfFinancingPortfolio_iff.mp hsf k hk ω]
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
    have hae_wealth : ∀ n, portfolioWealth S₀ S bA ϑA n =ᵐ[P] portfolioWealth S₀ S b ϑ n :=
      fun n ↦ hv₀.mono fun ω hω ↦ by rw [hwealthA, Set.indicator_of_mem hω]
    have hset_eq : {ω | 0 < portfolioWealth S₀ S bA ϑA N ω} =ᵐ[P]
        {ω | 0 < portfolioWealth S₀ S b ϑ N ω} := by
      filter_upwards [hae_wealth N] with ω hω; simp [hω]
    obtain ⟨hsf', _, harb'⟩ := hsfA.exists_zero_cost_isArbitrage_of_nonpos hS0_pos
      ((hae_wealth 0).le.trans hv₀) (hVN.trans (hae_wealth N).symm.le)
      (Or.inr ((measure_congr hset_eq).symm ▸ hpos))
    refine ⟨bA + fun _ ω ↦ -portfolioWealth S₀ S bA ϑA 0 ω / S₀ 0 ω, ϑA, hϑA, fun k hk ↦ ?_,
      hsf', harb'⟩
    have hv0A_meas : StronglyMeasurable[ℱ 0] (portfolioWealth S₀ S bA ϑA 0) := by
      rw [funext (hwealthA 0)]; let : MeasurableSpace Ω := ℱ 0; exact hv0_meas.indicator hA_meas0
    exact (hbA k hk).add
      ((hv0A_meas.neg.div (hS0_meas 0 (Nat.zero_le N))).mono (ℱ.mono (Nat.zero_le k)))
  tfae_have 1 → 3 := by
    rintro ⟨b, ϑ, hϑ, _, hsf, harb⟩
    exact ⟨ϑ, hϑ, ((isArbitrage_portfolioWealth_iff_multiAssetGains hsf hS0_pos).mp harb).2⟩
  tfae_have 3 → 1 := by
    rintro ⟨ϑ, hϑ, harbG⟩
    let b := selfFinancingNumeraire 0 S₀ S ϑ
    have hsf : IsSelfFinancingPortfolio N S₀ S b ϑ :=
      isSelfFinancingPortfolio_selfFinancingNumeraire fun k hk ω ↦ (hS0_pos k hk.le ω).ne'
    have hv0 : portfolioWealth S₀ S b ϑ 0 =ᵐ[P] 0 := ae_of_all P fun ω ↦ by
      rw [portfolioWealth_zero,
        portfolioCost_selfFinancingNumeraire_zero fun ω' ↦ (hS0_pos 0 (Nat.zero_le N) ω').ne']
    refine ⟨b, ϑ, hϑ, fun k hk ↦ ?_, hsf,
      (isArbitrage_portfolioWealth_iff_multiAssetGains hsf hS0_pos).mpr ⟨hv0, harbG⟩⟩
    exact stronglyMeasurable_selfFinancingNumeraire
      (stronglyMeasurable_zero.div (hS0_meas 0 (Nat.zero_le N)))
      (fun i j hj ↦ hX_meas i j (hj.trans_lt hk))
      (fun i j hj ↦ hϑ i j (hj.trans_lt hk))
  tfae_finish

end ArbitrageEquivalences

end PredictableAndEMM

/-! ### Non-vacuity and non-tautology witnesses on `Bool` -/

section Witnesses

private noncomputable def twoDateBoolFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq
    | 0 => ⊥
    | _ + 1 => ⊤
  mono' := by
    intro i j hij
    cases i with
    | zero => exact bot_le
    | succ _ =>
      cases j with
      | zero => omega
      | succ _ => exact le_rfl
  le' := fun _ _ _ ↦ trivial

/-- Positive `[Nontrivial]` witness for `IsPredictableStrategy` on `Bool` (`N = 2`): a strategy
constant at date `0` (`⊥`-measurable) and state-dependent at date `1` (`⊤`-measurable) is
predictable. -/
theorem exists_nontrivial_isPredictableStrategy :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (ϑ : Unit → ℕ → Bool → ℝ),
      Nontrivial Bool ∧
      ϑ () 1 true ≠ ϑ () 1 false ∧
      IsPredictableStrategy ℱ 2 ϑ := by
  let ϑ : Unit → ℕ → Bool → ℝ := fun _ k b ↦ if k = 0 then 1 else if b then 2 else 0
  refine ⟨twoDateBoolFiltration, ϑ, inferInstance, by norm_num [ϑ], ?_⟩
  rw [isPredictableStrategy_iff]
  intro _ k hk
  interval_cases k
  · exact stronglyMeasurable_const
  · let : MeasurableSpace Bool := ⊤
    exact Measurable.stronglyMeasurable fun _ _ ↦ trivial

/-- Negative `[Nontrivial]` witness for `IsPredictableStrategy` on `Bool` (`N = 1`): an
anticipating holding that already depends on `b : Bool` at date `0` fails predictability with
respect to the trivial initial σ-algebra `⊥`. -/
theorem exists_nontrivial_not_isPredictableStrategy :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (ϑ : Unit → ℕ → Bool → ℝ),
      Nontrivial Bool ∧
      ¬ IsPredictableStrategy ℱ 1 ϑ := by
  let ϑ : Unit → ℕ → Bool → ℝ := fun _ _ b ↦ if b then 1 else 0
  refine ⟨twoDateBoolFiltration, ϑ, inferInstance, fun hpred ↦ ?_⟩
  have hm := (isPredictableStrategy_iff.mp hpred () 0 Nat.zero_lt_one).measurable
    (measurableSet_singleton (1 : ℝ))
  rcases MeasurableSpace.measurableSet_bot_iff.mp hm with hempty | huniv
  · have hmem : true ∈ ϑ () 0 ⁻¹' {1} := by simp [ϑ]
    rw [hempty] at hmem
    exact hmem
  · have hmem : false ∈ ϑ () 0 ⁻¹' {1} := by rw [huniv]; trivial
    simp [ϑ] at hmem

/-- Positive `[Nontrivial]` witness for `IsEquivalentMartingaleMeasure` on `Bool`: the symmetric
coin measure `P = Q = (1 / 2) δ_true + (1 / 2) δ_false` is an equivalent martingale measure for
the unit-numéraire fair stock (`1 ↦ 2` or `0`). -/
theorem exists_nontrivial_isEquivalentMartingaleMeasure :
    ∃ (P Q : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (S₀ : ℕ → Bool → ℝ) (S : Unit → ℕ → Bool → ℝ),
      Nontrivial Bool ∧
      IsProbabilityMeasure P ∧
      S () 1 true ≠ S () 1 false ∧
      IsEquivalentMartingaleMeasure ℱ P Q 1 S₀ S := by
  let P : Measure Bool :=
    (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false
  have hP_prob : IsProbabilityMeasure P := by
    constructor
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ENNReal.add_halves]
  let S : Unit → ℕ → Bool → ℝ := fun _ k b ↦ if k = 0 then 1 else if b then 2 else 0
  have hS0 : discountedAssetPrice (fun _ _ ↦ 1) S () 0 = fun _ : Bool ↦ (1 : ℝ) :=
    funext fun _ ↦ by simp [S]
  refine ⟨P, P, twoDateBoolFiltration, fun _ _ ↦ 1, S, inferInstance, hP_prob,
    by norm_num [S], ?_⟩
  refine isEquivalentMartingaleMeasure_iff.mpr
    ⟨hP_prob, Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl, ?_, ?_, ?_⟩
  · intro u k hk
    cases u
    interval_cases k
    · rw [hS0]
      exact stronglyMeasurable_const
    · let : MeasurableSpace Bool := ⊤
      exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  · intro _ _ _
    exact Integrable.of_finite
  · intro u k hk
    cases u
    interval_cases k
    refine (ae_eq_condExp_of_forall_setIntegral_eq (twoDateBoolFiltration.le 0)
      Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_ ?_).symm
    · intro s hs _
      rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
      · simp
      · rw [Measure.restrict_univ, hS0, integral_const, probReal_univ, one_smul]
        have h1 : discountedAssetPrice (fun _ _ ↦ 1) S () 1 = fun b : Bool ↦ if b then 2 else 0 :=
          funext fun b ↦ by simp [S]
        rw [h1, integral_fintype Integrable.of_finite, Fintype.sum_bool]
        simp only [P, Measure.real, add_apply, smul_apply,
          Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
          Set.mem_singleton_iff, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
          Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, ENNReal.toReal_div,
          ENNReal.toReal_one, ENNReal.toReal_ofNat]
        norm_num
    · have hsm : StronglyMeasurable[twoDateBoolFiltration 0]
          (discountedAssetPrice (fun _ _ ↦ 1) S () 0) := by
        rw [hS0]
        exact stronglyMeasurable_const
      exact hsm.aestronglyMeasurable

/-- Negative `[Nontrivial]` witness for `IsEquivalentMartingaleMeasure` on `Bool`: a stock whose
period-`1` price is strictly above its initial price in every state (`1 ↦ 2` or `3`) admits no
equivalent martingale measure. -/
theorem exists_nontrivial_not_isEquivalentMartingaleMeasure :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (S₀ : ℕ → Bool → ℝ) (S : Unit → ℕ → Bool → ℝ),
      Nontrivial Bool ∧
      IsProbabilityMeasure P ∧
      S () 1 true ≠ S () 1 false ∧
      ∀ Q, ¬ IsEquivalentMartingaleMeasure ℱ P Q 1 S₀ S := by
  let P : Measure Bool :=
    (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false
  have hP_prob : IsProbabilityMeasure P := by
    constructor
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ENNReal.add_halves]
  let S : Unit → ℕ → Bool → ℝ := fun _ k b ↦ if k = 0 then 1 else if b then 2 else 3
  refine ⟨P, twoDateBoolFiltration, fun _ _ ↦ 1, S, inferInstance, hP_prob,
    by norm_num [S], fun Q hemm ↦ ?_⟩
  let : IsProbabilityMeasure Q := hemm.isProbabilityMeasure
  have hcond := hemm.condExp_discountedAssetPrice () Nat.zero_lt_one
  have hint1 : Integrable (discountedAssetPrice (fun _ _ ↦ 1) S () 1) Q :=
    hemm.integrable_discountedAssetPrice () le_rfl
  have heq : ∫ x, discountedAssetPrice (fun _ _ ↦ 1) S () 1 x ∂Q =
      ∫ x, discountedAssetPrice (fun _ _ ↦ 1) S () 0 x ∂Q := by
    rw [← integral_condExp (twoDateBoolFiltration.le 0), integral_congr_ae hcond]
  have h0 : ∫ x, discountedAssetPrice (fun _ _ ↦ 1) S () 0 x ∂Q = 1 := by
    simp only [discountedAssetPrice_apply, S, ↓reduceIte, div_one, integral_const, probReal_univ,
      one_smul]
  have hge2 : ∀ x, (2 : ℝ) ≤ discountedAssetPrice (fun _ _ ↦ 1) S () 1 x := by
    rintro (_ | _) <;> norm_num [S]
  have hlow : (2 : ℝ) ≤ ∫ x, discountedAssetPrice (fun _ _ ↦ 1) S () 1 x ∂Q := by
    have hc : ∫ _ : Bool, (2 : ℝ) ∂Q = 2 := by simp only [integral_const, probReal_univ, one_smul]
    rw [← hc]
    exact integral_mono (integrable_const 2) hint1 hge2
  linarith

end Witnesses

end ProbabilityTheory
