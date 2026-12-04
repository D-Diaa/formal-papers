module

public import PaperLib.Probability.Finance.Defs.Arbitrage

/-!
# Multi-Asset Martingale Gains, Easy FTAP I, and Fair-Coin Market Witnesses

This module proves integrability, conditional-expectation, and mean-zero identities for multi-asset
martingale trading gains, establishes the easy direction of the First Fundamental Theorem of Asset
Pricing (existence of an equivalent martingale measure rules out arbitrage, under both zero and
relaxed nonpositive initial cost), and provides nontrivial positive and negative fair-coin market
witnesses on `Bool`.

1. **Multi-asset martingale gains and discounted wealth**:
   `ProbabilityTheory.integrable_multiAssetGains`, `ProbabilityTheory.condExp_multiAssetGains`,
   `ProbabilityTheory.integral_multiAssetGains`, and
   `ProbabilityTheory.IsSelfFinancingPortfolio.condExp_discounted_wealth`.
2. **Easy FTAP I**:
   `ProbabilityTheory.IsEquivalentMartingaleMeasure.not_isArbitrage_multiAssetGains`,
   `ProbabilityTheory.IsEquivalentMartingaleMeasure.not_isArbitrage_portfolio`, and
   `ProbabilityTheory.IsEquivalentMartingaleMeasure.not_arbitrage_of_initial_nonpos`.
3. **Nontrivial fair-coin witnesses**:
   `ProbabilityTheory.exists_nontrivial_isEquivalentMartingaleMeasure_no_arbitrage` and
   `ProbabilityTheory.exists_nontrivial_not_isEquivalentMartingaleMeasure_arbitrage`.

## Main declarations

* `ProbabilityTheory.integrable_multiAssetGains`: integrability of cumulative multi-asset gains.
* `ProbabilityTheory.condExp_multiAssetGains`: multi-asset martingale gains form a martingale.
* `ProbabilityTheory.integral_multiAssetGains`: multi-asset martingale gains have mean zero.
* `ProbabilityTheory.IsSelfFinancingPortfolio.condExp_discounted_wealth`: discounted wealth
  martingale representation for a self-financing portfolio.
* `ProbabilityTheory.IsEquivalentMartingaleMeasure.not_isArbitrage_multiAssetGains`,
  `ProbabilityTheory.IsEquivalentMartingaleMeasure.not_isArbitrage_portfolio`,
  `ProbabilityTheory.IsEquivalentMartingaleMeasure.not_arbitrage_of_initial_nonpos`: Easy FTAP I
  under zero and relaxed nonpositive initial cost.
* `ProbabilityTheory.exists_nontrivial_isEquivalentMartingaleMeasure_no_arbitrage`,
  `ProbabilityTheory.exists_nontrivial_not_isEquivalentMartingaleMeasure_arbitrage`: non-vacuity
  and non-tautology witnesses on `Bool`.
-/

public section

open Filter MeasureTheory Finset
open scoped MeasureTheory

namespace ProbabilityTheory

/-! ### Martingale gains and Easy FTAP I -/

section MartingaleGains

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- Integrability of `multiAssetGains X ϑ m` at date `m ≤ N` when each single-asset, single-step
gain `ϑ i j * (X i (j + 1) - X i j)` is integrable for `j < N`. -/
theorem integrable_multiAssetGains {Q : Measure Ω} {X : ι → ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ}
    {m N : ℕ} (hm : m ≤ N)
    (hint : ∀ i, ∀ j < N, Integrable (fun ω ↦ ϑ i j ω * (X i (j + 1) ω - X i j ω)) Q) :
    Integrable (multiAssetGains X ϑ m) Q := by
  have hfn : multiAssetGains X ϑ m =
      ∑ j ∈ range m, ∑ i, fun ω ↦ ϑ i j ω * (X i (j + 1) ω - X i j ω) := by
    ext ω
    simp only [multiAssetGains_def, Finset.sum_apply]
  rw [hfn]
  exact integrable_finsetSum' _ fun j hj ↦
    integrable_finsetSum' _ fun i _ ↦ hint i j ((mem_range.mp hj).trans_le hm)

/-- **Multi-asset martingale gains form a martingale.** If each asset price `X i` is a
`Q`-martingale up to `N`, `ϑ` is `ℱ`-predictable on horizon `N`, and each single-asset trading
gain is `Q`-integrable, then for `k ≤ m ≤ N` the conditional expectation of `multiAssetGains X ϑ m`
given `ℱ k` equals `multiAssetGains X ϑ k` `Q`-almost everywhere. -/
theorem condExp_multiAssetGains {ℱ : Filtration ℕ mΩ} {Q : Measure Ω} [IsFiniteMeasure Q]
    {X : ι → ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ} {k m N : ℕ}
    (hXm : ∀ i, ∀ j ≤ N, StronglyMeasurable[ℱ j] (X i j))
    (hXi : ∀ i, ∀ j ≤ N, Integrable (X i j) Q)
    (hX : ∀ i, ∀ j < N, Q[X i (j + 1) | ℱ j] =ᵐ[Q] X i j)
    (hϑ : IsPredictableStrategy ℱ N ϑ)
    (hint : ∀ i, ∀ j < N, Integrable (fun ω ↦ ϑ i j ω * (X i (j + 1) ω - X i j ω)) Q)
    (hkm : k ≤ m) (hm : m ≤ N) :
    Q[multiAssetGains X ϑ m | ℱ k] =ᵐ[Q] multiAssetGains X ϑ k := by
  have hϑ' : ∀ i, ∀ j < N, StronglyMeasurable[ℱ j] (ϑ i j) := isPredictableStrategy_iff.mp hϑ
  have htrade : ∀ i, ∀ j < N,
      Q[fun ω ↦ ϑ i j ω * (X i (j + 1) ω - X i j ω) | ℱ j] =ᵐ[Q] 0 := fun i j hj ↦ by
    have hint_prod : Integrable (ϑ i j * (X i (j + 1) - X i j)) Q := hint i j hj
    change Q[ϑ i j * (X i (j + 1) - X i j) | ℱ j] =ᵐ[Q] 0
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hϑ' i j hj) hint_prod
        ((hXi i (j + 1) hj).sub (hXi i j hj.le)),
      condExp_sub (hXi i (j + 1) hj) (hXi i j hj.le) (ℱ j), hX i j hj] with ω h₁ h₂ h₃
    rw [h₁, Pi.mul_apply, h₂, Pi.sub_apply, h₃,
      condExp_of_stronglyMeasurable (ℱ.le j) (hXm i j hj.le) (hXi i j hj.le), sub_self, mul_zero,
      Pi.zero_apply]
  induction m, hkm using Nat.le_induction with
  | base =>
    exact (condExp_of_stronglyMeasurable (ℱ.le k)
      (stronglyMeasurable_multiAssetGains (fun i j hj ↦ hXm i j (hj.trans hm))
        (fun i j hj ↦ hϑ' i j (hj.trans_le hm)))
      (integrable_multiAssetGains hm hint)).eventuallyEq
  | succ j hkj ih =>
    have hjN : j < N := Nat.lt_of_succ_le hm
    have hstep_sum :
        Q[fun ω ↦ ∑ i, ϑ i j ω * (X i (j + 1) ω - X i j ω) | ℱ k] =ᵐ[Q] 0 := by
      have hfn : (fun ω ↦ ∑ i, ϑ i j ω * (X i (j + 1) ω - X i j ω)) =
          ∑ i, fun ω ↦ ϑ i j ω * (X i (j + 1) ω - X i j ω) := by
        ext ω; simp only [Finset.sum_apply]
      rw [hfn]
      have htower_i : ∀ i ∈ (univ : Finset ι),
          Q[fun ω ↦ ϑ i j ω * (X i (j + 1) ω - X i j ω) | ℱ k] =ᵐ[Q] 0 := fun i _ ↦
        (ℱ.condExp_condExp _ hkj).symm.trans
          ((condExp_congr_ae (htrade i j hjN)).trans (by simp only [condExp_zero]; rfl))
      filter_upwards [condExp_finsetSum (fun i _ ↦ hint i j hjN) (ℱ k),
        (Filter.eventually_all_finset univ).mpr htower_i] with ω hsum hzero
      rw [hsum, Finset.sum_apply, sum_eq_zero hzero, Pi.zero_apply]
    have hsucc_fn : multiAssetGains X ϑ (j + 1) =
        multiAssetGains X ϑ j + fun ω ↦ ∑ i, ϑ i j ω * (X i (j + 1) ω - X i j ω) :=
      funext (multiAssetGains_succ X ϑ j)
    rw [hsucc_fn]
    have hint_j : Integrable (multiAssetGains X ϑ j) Q :=
      integrable_multiAssetGains hjN.le hint
    have hint_step : Integrable (fun ω ↦ ∑ i, ϑ i j ω * (X i (j + 1) ω - X i j ω)) Q := by
      have hfn : (fun ω ↦ ∑ i, ϑ i j ω * (X i (j + 1) ω - X i j ω)) =
          ∑ i, fun ω ↦ ϑ i j ω * (X i (j + 1) ω - X i j ω) := by
        ext ω; simp only [Finset.sum_apply]
      rw [hfn]
      exact integrable_finsetSum' _ fun i _ ↦ hint i j hjN
    filter_upwards [condExp_add hint_j hint_step (ℱ k), ih hjN.le, hstep_sum] with ω hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2, Pi.zero_apply, add_zero]

/-- **Multi-asset martingale gains have mean zero.** Under the hypotheses of
`ProbabilityTheory.condExp_multiAssetGains`, `∫ ω, multiAssetGains X ϑ m ω ∂Q = 0` for every
`m ≤ N`. -/
theorem integral_multiAssetGains {ℱ : Filtration ℕ mΩ} {Q : Measure Ω} [IsFiniteMeasure Q]
    {X : ι → ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ} {m N : ℕ}
    (hXm : ∀ i, ∀ j ≤ N, StronglyMeasurable[ℱ j] (X i j))
    (hXi : ∀ i, ∀ j ≤ N, Integrable (X i j) Q)
    (hX : ∀ i, ∀ j < N, Q[X i (j + 1) | ℱ j] =ᵐ[Q] X i j)
    (hϑ : IsPredictableStrategy ℱ N ϑ)
    (hint : ∀ i, ∀ j < N, Integrable (fun ω ↦ ϑ i j ω * (X i (j + 1) ω - X i j ω)) Q)
    (hm : m ≤ N) :
    ∫ ω, multiAssetGains X ϑ m ω ∂Q = 0 := by
  rw [← integral_condExp (ℱ.le 0),
    integral_congr_ae (condExp_multiAssetGains hXm hXi hX hϑ hint (Nat.zero_le m) hm)]
  simp only [multiAssetGains_zero, integral_zero]

/-- **Discounted wealth martingale representation for a self-financing portfolio.** If the
discounted risky asset prices form a `Q`-martingale up to `N`, `(b, ϑ)` is self-financing with
predictable risky holdings `ϑ` and `Q`-integrable discounted trading gains, and the initial
discounted cost is `ℱ 0`-strongly measurable and `Q`-integrable, then for `k ≤ m ≤ N` the
conditional expectation of the date-`m` discounted wealth given `ℱ k` equals the date-`k`
discounted wealth `Q`-almost everywhere. -/
theorem IsSelfFinancingPortfolio.condExp_discounted_wealth {ℱ : Filtration ℕ mΩ} {Q : Measure Ω}
    [IsFiniteMeasure Q] {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} {b : ℕ → Ω → ℝ}
    {ϑ : ι → ℕ → Ω → ℝ} {k m N : ℕ}
    (hsf : IsSelfFinancingPortfolio N S₀ S b ϑ)
    (hS₀ : ∀ j ≤ N, ∀ ω, S₀ j ω ≠ 0)
    (hvm : StronglyMeasurable[ℱ 0] (fun ω ↦ portfolioCost S₀ S b ϑ 0 ω / S₀ 0 ω))
    (hvi : Integrable (fun ω ↦ portfolioCost S₀ S b ϑ 0 ω / S₀ 0 ω) Q)
    (hXm : ∀ i, ∀ j ≤ N, StronglyMeasurable[ℱ j] (discountedAssetPrice S₀ S i j))
    (hXi : ∀ i, ∀ j ≤ N, Integrable (discountedAssetPrice S₀ S i j) Q)
    (hX : ∀ i, ∀ j < N,
      Q[discountedAssetPrice S₀ S i (j + 1) | ℱ j] =ᵐ[Q] discountedAssetPrice S₀ S i j)
    (hϑ : IsPredictableStrategy ℱ N ϑ)
    (hint : ∀ i, ∀ j < N, Integrable (fun ω ↦ ϑ i j ω *
      (discountedAssetPrice S₀ S i (j + 1) ω - discountedAssetPrice S₀ S i j ω)) Q)
    (hkm : k ≤ m) (hm : m ≤ N) :
    Q[fun ω ↦ portfolioWealth S₀ S b ϑ m ω / S₀ m ω | ℱ k] =ᵐ[Q]
      fun ω ↦ portfolioWealth S₀ S b ϑ k ω / S₀ k ω := by
  have hM : (fun ω ↦ portfolioWealth S₀ S b ϑ m ω / S₀ m ω) =
      (fun ω ↦ portfolioCost S₀ S b ϑ 0 ω / S₀ 0 ω) +
        multiAssetGains (discountedAssetPrice S₀ S) ϑ m :=
    funext fun ω ↦ (isSelfFinancingPortfolio_iff_discounted_wealth hS₀).mp hsf m hm ω
  have hK : (fun ω ↦ portfolioWealth S₀ S b ϑ k ω / S₀ k ω) =
      (fun ω ↦ portfolioCost S₀ S b ϑ 0 ω / S₀ 0 ω) +
        multiAssetGains (discountedAssetPrice S₀ S) ϑ k :=
    funext fun ω ↦ (isSelfFinancingPortfolio_iff_discounted_wealth hS₀).mp hsf k (hkm.trans hm) ω
  have hvk : StronglyMeasurable[ℱ k] (fun ω ↦ portfolioCost S₀ S b ϑ 0 ω / S₀ 0 ω) :=
    hvm.mono (ℱ.mono (Nat.zero_le k))
  rw [hM, hK]
  filter_upwards [condExp_add hvi (integrable_multiAssetGains hm hint) (ℱ k),
    condExp_multiAssetGains hXm hXi hX hϑ hint hkm hm] with ω hadd hgain
  rw [hadd, Pi.add_apply, Pi.add_apply, hgain, condExp_of_stronglyMeasurable (ℱ.le k) hvk hvi]

/-- **Easy FTAP I (discounted gains form):** under an equivalent martingale measure `Q` for
`(S₀, S)` relative to `(ℱ, P)` on horizon `N`, no predictable strategy `ϑ` with `Q`-integrable
single-step discounted gains generates a zero-cost arbitrage in `multiAssetGains` under `P`. -/
theorem IsEquivalentMartingaleMeasure.not_isArbitrage_multiAssetGains
    {ℱ : Filtration ℕ mΩ} {P Q : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ}
    (hemm : IsEquivalentMartingaleMeasure ℱ P Q N S₀ S)
    (hϑ : IsPredictableStrategy ℱ N ϑ)
    (hint : ∀ i, ∀ j < N, Integrable (fun ω ↦ ϑ i j ω *
      (discountedAssetPrice S₀ S i (j + 1) ω - discountedAssetPrice S₀ S i j ω)) Q) :
    ¬ TauCeti.Finance.IsArbitrage P 0 (multiAssetGains (discountedAssetPrice S₀ S) ϑ N) := by
  let : IsProbabilityMeasure Q := hemm.isProbabilityMeasure
  intro harb
  have harbQ : TauCeti.Finance.IsArbitrage Q 0
      (multiAssetGains (discountedAssetPrice S₀ S) ϑ N) :=
    (TauCeti.Finance.isArbitrage_iff_of_absolutelyContinuous
      hemm.absolutelyContinuous_left hemm.absolutelyContinuous_right).mp harb
  have hpos := harbQ.integral_pos (integrable_multiAssetGains le_rfl hint)
  rw [integral_multiAssetGains hemm.stronglyMeasurable_discountedAssetPrice
    hemm.integrable_discountedAssetPrice hemm.condExp_discountedAssetPrice hϑ hint le_rfl] at hpos
  exact lt_irrefl 0 hpos

/-- **Easy FTAP I (self-financing portfolio form):** if the numéraire price is strictly positive on
`[0, N]` and `(S₀, S)` admits an equivalent martingale measure `Q` relative to `(ℱ, P)`, then no
self-financing portfolio `(b, ϑ)` with predictable risky holdings `ϑ` and `Q`-integrable
single-step discounted gains is an arbitrage under `P`. -/
theorem IsEquivalentMartingaleMeasure.not_isArbitrage_portfolio
    {ℱ : Filtration ℕ mΩ} {P Q : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} {b : ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ}
    (hemm : IsEquivalentMartingaleMeasure ℱ P Q N S₀ S)
    (hsf : IsSelfFinancingPortfolio N S₀ S b ϑ)
    (hS₀ : ∀ k ≤ N, ∀ ω, 0 < S₀ k ω)
    (hϑ : IsPredictableStrategy ℱ N ϑ)
    (hint : ∀ i, ∀ j < N, Integrable (fun ω ↦ ϑ i j ω *
      (discountedAssetPrice S₀ S i (j + 1) ω - discountedAssetPrice S₀ S i j ω)) Q) :
    ¬ TauCeti.Finance.IsArbitrage P
      (portfolioWealth S₀ S b ϑ 0) (portfolioWealth S₀ S b ϑ N) := by
  rw [isArbitrage_portfolioWealth_iff_multiAssetGains hsf hS₀]
  rintro ⟨_, harbG⟩
  exact hemm.not_isArbitrage_multiAssetGains hϑ hint harbG

/-- **Easy FTAP I under relaxed nonpositive initial cost:** under an equivalent martingale measure
`Q`, any self-financing portfolio `(b, ϑ)` with strictly positive numéraire on `[0, N]`,
predictable risky holdings `ϑ`, `Q`-integrable single-step discounted gains, nonpositive initial
wealth `portfolioWealth S₀ S b ϑ 0 ≤ᵐ[P] 0`, and nonnegative terminal wealth
`0 ≤ᵐ[P] portfolioWealth S₀ S b ϑ N` satisfies `P {ω | 0 < portfolioWealth S₀ S b ϑ N ω} = 0`. -/
theorem IsEquivalentMartingaleMeasure.not_arbitrage_of_initial_nonpos
    {ℱ : Filtration ℕ mΩ} {P Q : Measure Ω} {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} {b : ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ}
    (hemm : IsEquivalentMartingaleMeasure ℱ P Q N S₀ S)
    (hsf : IsSelfFinancingPortfolio N S₀ S b ϑ)
    (hS₀ : ∀ k ≤ N, ∀ ω, 0 < S₀ k ω)
    (hϑ : IsPredictableStrategy ℱ N ϑ)
    (hint : ∀ i, ∀ j < N, Integrable (fun ω ↦ ϑ i j ω *
      (discountedAssetPrice S₀ S i (j + 1) ω - discountedAssetPrice S₀ S i j ω)) Q)
    (hv₀ : portfolioWealth S₀ S b ϑ 0 ≤ᵐ[P] 0)
    (hVN : 0 ≤ᵐ[P] portfolioWealth S₀ S b ϑ N) :
    P {ω | 0 < portfolioWealth S₀ S b ϑ N ω} = 0 := by
  by_contra hne
  obtain ⟨hsf', _, harb'⟩ := hsf.exists_zero_cost_isArbitrage_of_nonpos hS₀ hv₀ hVN
    (Or.inr (pos_iff_ne_zero.mpr hne))
  exact hemm.not_isArbitrage_portfolio hsf' hS₀ hϑ hint harb'

end MartingaleGains

/-! ### Non-vacuity and non-tautology witnesses on a nontrivial fair-coin probability space -/

section Witnesses

private noncomputable def fairCoinMarketFiltration :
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

private def fairStockPrice : Unit → ℕ → Bool → ℝ
  | (), 0, _ => 1
  | (), _ + 1, b => if b then 2 else 0

private def driftedStockPrice : Unit → ℕ → Bool → ℝ
  | (), 0, _ => 1
  | (), _ + 1, b => if b then 2 else 3

/-- Positive non-vacuity witness on `Bool` (`Nontrivial Bool`): the single-period two-state
fair-coin market with constant unit numéraire `S₀ = 1` and risky stock `S () 0 _ = 1`,
`S () 1 b = if b then 2 else 0` admits an equivalent martingale measure (`Q = P`) and therefore
admits zero self-financing predictable arbitrage opportunities. -/
theorem exists_nontrivial_isEquivalentMartingaleMeasure_no_arbitrage :
    ∃ (P Q : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (S₀ : ℕ → Bool → ℝ) (S : Unit → ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧
      (∀ k ≤ 1, ∀ b, 0 < S₀ k b) ∧
      S () 1 true ≠ S () 1 false ∧
      IsEquivalentMartingaleMeasure ℱ P Q 1 S₀ S ∧
      ∀ (b : ℕ → Bool → ℝ) (ϑ : Unit → ℕ → Bool → ℝ),
        IsSelfFinancingPortfolio 1 S₀ S b ϑ →
        IsPredictableStrategy ℱ 1 ϑ →
        ¬ TauCeti.Finance.IsArbitrage P
          (portfolioWealth S₀ S b ϑ 0) (portfolioWealth S₀ S b ϑ 1) := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  have hfair0 : discountedAssetPrice (fun _ _ ↦ 1) fairStockPrice () 0 = fun _ : Bool ↦ (1 : ℝ) :=
    funext fun _ ↦ by simp [fairStockPrice]
  have hemm : IsEquivalentMartingaleMeasure fairCoinMarketFiltration
      P P 1 (fun _ _ ↦ 1) fairStockPrice := by
    refine isEquivalentMartingaleMeasure_iff.mpr
      ⟨inferInstance, Measure.AbsolutelyContinuous.rfl,
        Measure.AbsolutelyContinuous.rfl, ?_, ?_, ?_⟩
    · intro u k hk
      cases u
      interval_cases k
      · rw [hfair0]
        exact stronglyMeasurable_const
      · let : MeasurableSpace Bool := ⊤
        exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
    · intro _ _ _
      exact Integrable.of_finite
    · intro u k hk
      cases u
      interval_cases k
      refine (ae_eq_condExp_of_forall_setIntegral_eq (fairCoinMarketFiltration.le 0)
        Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_ ?_).symm
      · intro s hs _
        rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
        · simp
        · simp only [Measure.restrict_univ, discountedAssetPrice_apply, fairStockPrice,
            P, integral_bernoulliMeasure, smul_eq_mul]
          norm_num
      · have hsm : StronglyMeasurable[fairCoinMarketFiltration 0]
            (discountedAssetPrice (fun _ _ ↦ 1) fairStockPrice () 0) := by
          rw [hfair0]
          exact stronglyMeasurable_const
        exact hsm.aestronglyMeasurable
  refine ⟨P, P, fairCoinMarketFiltration, fun _ _ ↦ 1, fairStockPrice, inferInstance,
    fun _ _ _ ↦ zero_lt_one, by norm_num [fairStockPrice], hemm, fun b ϑ hsf hϑ ↦ ?_⟩
  exact hemm.not_isArbitrage_portfolio hsf (fun _ _ _ ↦ zero_lt_one) hϑ
    (fun _ _ _ ↦ Integrable.of_finite)

/-- Negative non-tautology witness on `Bool` (`Nontrivial Bool`): the single-period dominated-drift
market with unit numéraire `S₀ = 1` and risky stock `S () 0 _ = 1`, `S () 1 b = if b then 2 else 3`
admits **no** equivalent martingale measure `Q` and admits an explicit predictable self-financing
arbitrage opportunity under the fair-coin measure `P`. -/
theorem exists_nontrivial_not_isEquivalentMartingaleMeasure_arbitrage :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (S₀ : ℕ → Bool → ℝ) (S : Unit → ℕ → Bool → ℝ)
      (b : ℕ → Bool → ℝ) (ϑ : Unit → ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧
      (∀ k ≤ 1, ∀ x, 0 < S₀ k x) ∧
      (∀ Q, ¬ IsEquivalentMartingaleMeasure ℱ P Q 1 S₀ S) ∧
      IsSelfFinancingPortfolio 1 S₀ S b ϑ ∧
      IsPredictableStrategy ℱ 1 ϑ ∧
      TauCeti.Finance.IsArbitrage P
        (portfolioWealth S₀ S b ϑ 0) (portfolioWealth S₀ S b ϑ 1) := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨P, fairCoinMarketFiltration, fun _ _ ↦ 1, driftedStockPrice,
    fun _ _ ↦ -1, fun _ _ _ ↦ 1, inferInstance,
    fun _ _ _ ↦ zero_lt_one, ?_, isSelfFinancingPortfolio_of_le_one le_rfl _ _ _ _,
    isPredictableStrategy_iff.mpr fun _ k hk ↦ ?_, ?_⟩
  · intro Q hemm
    let : IsProbabilityMeasure Q := hemm.isProbabilityMeasure
    have hcond := hemm.condExp_discountedAssetPrice () Nat.zero_lt_one
    have hint1 : Integrable (discountedAssetPrice (fun _ _ ↦ 1) driftedStockPrice () 1) Q :=
      hemm.integrable_discountedAssetPrice () le_rfl
    have heq_int : ∫ x, discountedAssetPrice (fun _ _ ↦ 1) driftedStockPrice () 1 x ∂Q =
        ∫ x, discountedAssetPrice (fun _ _ ↦ 1) driftedStockPrice () 0 x ∂Q := by
      rw [← integral_condExp (fairCoinMarketFiltration.le 0), integral_congr_ae hcond]
    have h0 : ∫ x, discountedAssetPrice (fun _ _ ↦ 1) driftedStockPrice () 0 x ∂Q = 1 := by
      simp only [discountedAssetPrice_apply, driftedStockPrice, div_one, integral_const,
        probReal_univ, one_smul]
    have hge2 : ∀ x, (2 : ℝ) ≤ discountedAssetPrice (fun _ _ ↦ 1) driftedStockPrice () 1 x := by
      rintro (_ | _) <;> norm_num [driftedStockPrice]
    have hlow : (2 : ℝ) ≤ ∫ x, discountedAssetPrice (fun _ _ ↦ 1) driftedStockPrice () 1 x ∂Q := by
      have hc : ∫ _ : Bool, (2 : ℝ) ∂Q = 2 := by
        simp only [integral_const, probReal_univ, one_smul]
      rw [← hc]
      exact integral_mono (integrable_const 2) hint1 hge2
    linarith
  · interval_cases k
    exact stronglyMeasurable_const
  · rw [TauCeti.Finance.isArbitrage_iff]
    refine ⟨ae_of_all _ fun x ↦ ?_, ae_of_all _ fun x ↦ ?_, ?_⟩
    · simp [driftedStockPrice]
    · cases x <;> simp [driftedStockPrice]
    · have huniv : {ω : Bool | 0 < portfolioWealth (fun _ _ ↦ 1) driftedStockPrice
          (fun _ _ ↦ -1) (fun _ _ _ ↦ 1) 1 ω} = Set.univ := by
        ext x
        cases x <;> simp [driftedStockPrice]
      rw [huniv, measure_univ]
      exact zero_lt_one

end Witnesses

end ProbabilityTheory
