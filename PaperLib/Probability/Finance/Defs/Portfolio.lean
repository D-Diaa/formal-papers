module

public import PaperLib.Probability.Martingale.Transform.Basic
public import PaperLib.Probability.Martingale.Transform.Isometry
public import TauCeti.Probability.Finance.SimpleStrategy.Basic

/-!
# Multi-Asset Discrete-Time Markets, Self-Financing Portfolios, and Numéraire Invariance

This module develops the foundational portfolio and trading-gains API for multi-asset discrete-time
financial markets in the 0-indexed holding convention of `TauCeti.Finance.IsSelfFinancing`: given a
numéraire price process `S₀ : ℕ → Ω → ℝ` and finitely many risky asset price processes
`S : ι → ℕ → Ω → ℝ` (`[Fintype ι]`), a portfolio chooses at each date `k` a numéraire holding
`b k : Ω → ℝ` and risky asset holdings `ϑ i k : Ω → ℝ` held over the period `(k, k + 1]`.

1. **Discounted prices, portfolio cost/payoff/wealth, self-financing, and multi-asset gains**:
   `ProbabilityTheory.discountedAssetPrice`, `ProbabilityTheory.portfolioCost`,
   `ProbabilityTheory.portfolioPayoff`, `ProbabilityTheory.portfolioWealth`,
   `ProbabilityTheory.IsSelfFinancingPortfolio`, and `ProbabilityTheory.multiAssetGains`, together
   with linearity, price scaling, single-step indicator evaluation, and measurability APIs.
2. **Discounted wealth characterization, numéraire completion, and Layer 2/3 bridges**:
   numéraire scaling invariance `ProbabilityTheory.isSelfFinancingPortfolio_mul_iff`, the
   discounted wealth characterization
   `ProbabilityTheory.isSelfFinancingPortfolio_iff_discounted_wealth`, canonical numéraire
   completion `ProbabilityTheory.selfFinancingNumeraire` and its uniqueness, the
   martingale-transform bridge `ProbabilityTheory.multiAssetGains_eq_sum_martingaleTransform`, and
   single-asset `[Unique ι]` equivalences with `TauCeti.Finance.IsSelfFinancing` and
   `TauCeti.Finance.simpleGains`.

## Main declarations

* `ProbabilityTheory.discountedAssetPrice`: numéraire-discounted risky asset price
  `S i n ω / S₀ n ω`.
* `ProbabilityTheory.portfolioCost`: date-`k` acquisition cost
  `b k ω * S₀ k ω + ∑ i, ϑ i k ω * S i k ω`.
* `ProbabilityTheory.portfolioPayoff`: date-`(k + 1)` liquidation value
  `b k ω * S₀ (k + 1) ω + ∑ i, ϑ i k ω * S i (k + 1) ω`.
* `ProbabilityTheory.portfolioWealth`: pre-rebalancing portfolio wealth process (`0 ↦ cost 0`,
  `k + 1 ↦ payoff k`).
* `ProbabilityTheory.IsSelfFinancingPortfolio`: pathwise self-financing condition on horizon `N`.
* `ProbabilityTheory.multiAssetGains`: cumulative multi-asset trading gains
  `∑ k ∈ Finset.range n, ∑ i, ϑ i k ω * (X i (k + 1) ω - X i k ω)`.
* `ProbabilityTheory.isSelfFinancingPortfolio_mul_iff`,
  `ProbabilityTheory.isSelfFinancingPortfolio_iff_discounted_wealth`,
  `ProbabilityTheory.IsSelfFinancingPortfolio.discounted_terminal_wealth_eq`: numéraire invariance
  and discounted wealth representation.
* `ProbabilityTheory.selfFinancingNumeraire`: unique numéraire holding completing `(v, ϑ)` to a
  self-financing portfolio (`portfolioCost_selfFinancingNumeraire_zero`,
  `isSelfFinancingPortfolio_selfFinancingNumeraire`,
  `IsSelfFinancingPortfolio.eq_selfFinancingNumeraire`,
  `portfolioWealth_selfFinancingNumeraire_div`, `portfolioWealth_selfFinancingNumeraire_eq`).
* `ProbabilityTheory.multiAssetGains_eq_sum_martingaleTransform`,
  `ProbabilityTheory.isSelfFinancingPortfolio_unique_iff`,
  `ProbabilityTheory.multiAssetGains_unique_eq_simpleGains`: bridges to
  `MeasureTheory.martingaleTransform`, `TauCeti.Finance.IsSelfFinancing`, and
  `TauCeti.Finance.simpleGains`.
* `ProbabilityTheory.exists_nontrivial_isSelfFinancingPortfolio`,
  `ProbabilityTheory.exists_nontrivial_not_isSelfFinancingPortfolio`: non-vacuity and
  non-tautology witnesses for `IsSelfFinancingPortfolio` on `Bool`.
-/

public section

open MeasureTheory Finset

namespace ProbabilityTheory

/-! ### Discounted prices, portfolio cost/payoff/wealth, self-financing, and multi-asset gains -/

section PortfolioAndGains

/-- The numéraire-discounted price `S i n ω / S₀ n ω` of risky asset `i` at date `n` in state
`ω`. -/
noncomputable def discountedAssetPrice {Ω ι : Type*} (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ)
    (i : ι) (n : ℕ) (ω : Ω) : ℝ := S i n ω / S₀ n ω

/-- Evaluation formula for `discountedAssetPrice`. -/
@[simp, grind =]
theorem discountedAssetPrice_apply {Ω ι : Type*} (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (i : ι)
    (n : ℕ) (ω : Ω) :
    discountedAssetPrice S₀ S i n ω = S i n ω / S₀ n ω := (rfl)

section FintypeAssets

variable {Ω ι : Type*} [Fintype ι]

/-- The acquisition cost at date `k` of the portfolio `(b k, ϑ · k)` chosen at date `k` for the
interval `(k, k + 1]`: `b k ω * S₀ k ω + ∑ i, ϑ i k ω * S i k ω`. -/
def portfolioCost (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ) (ϑ : ι → ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) : ℝ := b k ω * S₀ k ω + ∑ i, ϑ i k ω * S i k ω

/-- Evaluation formula for `portfolioCost`. -/
@[simp, grind =]
theorem portfolioCost_apply (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ)
    (ϑ : ι → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    portfolioCost S₀ S b ϑ k ω = b k ω * S₀ k ω + ∑ i, ϑ i k ω * S i k ω := (rfl)

/-- The acquisition cost of the identically zero portfolio is `0`. -/
theorem portfolioCost_zero (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    portfolioCost S₀ S 0 0 k ω = 0 := by simp

/-- Additivity of `portfolioCost` in the portfolio holdings `(b, ϑ)`. -/
theorem portfolioCost_add (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b₁ b₂ : ℕ → Ω → ℝ)
    (ϑ₁ ϑ₂ : ι → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    portfolioCost S₀ S (b₁ + b₂) (ϑ₁ + ϑ₂) k ω =
      portfolioCost S₀ S b₁ ϑ₁ k ω + portfolioCost S₀ S b₂ ϑ₂ k ω := by
  simp only [portfolioCost_apply, Pi.add_apply, add_mul, sum_add_distrib]; ring

/-- Scalar homogeneity of `portfolioCost` in the portfolio holdings `(b, ϑ)`. -/
theorem portfolioCost_smul (c : ℝ) (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ)
    (ϑ : ι → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    portfolioCost S₀ S (c • b) (c • ϑ) k ω = c * portfolioCost S₀ S b ϑ k ω := by
  simp only [portfolioCost_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_add, mul_sum]

/-- Negation of portfolio holdings negates `portfolioCost`. -/
theorem portfolioCost_neg (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ)
    (ϑ : ι → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    portfolioCost S₀ S (-b) (-ϑ) k ω = -portfolioCost S₀ S b ϑ k ω := by
  simp only [portfolioCost_apply, Pi.neg_apply, neg_mul, sum_neg_distrib, neg_add_rev]; ring

/-- Subtraction identity for `portfolioCost` in the portfolio holdings `(b, ϑ)`. -/
theorem portfolioCost_sub (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b₁ b₂ : ℕ → Ω → ℝ)
    (ϑ₁ ϑ₂ : ι → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    portfolioCost S₀ S (b₁ - b₂) (ϑ₁ - ϑ₂) k ω =
      portfolioCost S₀ S b₁ ϑ₁ k ω - portfolioCost S₀ S b₂ ϑ₂ k ω := by
  rw [sub_eq_add_neg, sub_eq_add_neg, portfolioCost_add, portfolioCost_neg, ← sub_eq_add_neg]

/-- Scaling both the numéraire price and all risky asset prices by a factor `c` scales the
portfolio cost by `c k ω`. -/
theorem portfolioCost_mul_price (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (c : ℕ → Ω → ℝ)
    (b : ℕ → Ω → ℝ) (ϑ : ι → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    portfolioCost (S₀ * c) (fun i ↦ S i * c) b ϑ k ω =
      portfolioCost S₀ S b ϑ k ω * c k ω := by
  simp only [portfolioCost_apply, Pi.mul_apply, add_mul, sum_mul, mul_assoc]

/-- The liquidation payoff at date `k + 1` of the portfolio `(b k, ϑ · k)` held over `(k, k + 1]`:
`b k ω * S₀ (k + 1) ω + ∑ i, ϑ i k ω * S i (k + 1) ω`. -/
def portfolioPayoff (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ) (ϑ : ι → ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) : ℝ := b k ω * S₀ (k + 1) ω + ∑ i, ϑ i k ω * S i (k + 1) ω

/-- Evaluation formula for `portfolioPayoff`. -/
@[simp, grind =]
theorem portfolioPayoff_apply (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ)
    (ϑ : ι → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    portfolioPayoff S₀ S b ϑ k ω = b k ω * S₀ (k + 1) ω + ∑ i, ϑ i k ω * S i (k + 1) ω := (rfl)

/-- The liquidation payoff of the identically zero portfolio is `0`. -/
theorem portfolioPayoff_zero (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    portfolioPayoff S₀ S 0 0 k ω = 0 := by simp

/-- Additivity of `portfolioPayoff` in the portfolio holdings `(b, ϑ)`. -/
theorem portfolioPayoff_add (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b₁ b₂ : ℕ → Ω → ℝ)
    (ϑ₁ ϑ₂ : ι → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    portfolioPayoff S₀ S (b₁ + b₂) (ϑ₁ + ϑ₂) k ω =
      portfolioPayoff S₀ S b₁ ϑ₁ k ω + portfolioPayoff S₀ S b₂ ϑ₂ k ω := by
  simp only [portfolioPayoff_apply, Pi.add_apply, add_mul, sum_add_distrib]; ring

/-- Scalar homogeneity of `portfolioPayoff` in the portfolio holdings `(b, ϑ)`. -/
theorem portfolioPayoff_smul (c : ℝ) (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ)
    (ϑ : ι → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    portfolioPayoff S₀ S (c • b) (c • ϑ) k ω = c * portfolioPayoff S₀ S b ϑ k ω := by
  simp only [portfolioPayoff_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_add, mul_sum]

/-- Negation of portfolio holdings negates `portfolioPayoff`. -/
theorem portfolioPayoff_neg (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ)
    (ϑ : ι → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    portfolioPayoff S₀ S (-b) (-ϑ) k ω = -portfolioPayoff S₀ S b ϑ k ω := by
  simp only [portfolioPayoff_apply, Pi.neg_apply, neg_mul, sum_neg_distrib, neg_add_rev]; ring

/-- Subtraction identity for `portfolioPayoff` in the portfolio holdings `(b, ϑ)`. -/
theorem portfolioPayoff_sub (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b₁ b₂ : ℕ → Ω → ℝ)
    (ϑ₁ ϑ₂ : ι → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    portfolioPayoff S₀ S (b₁ - b₂) (ϑ₁ - ϑ₂) k ω =
      portfolioPayoff S₀ S b₁ ϑ₁ k ω - portfolioPayoff S₀ S b₂ ϑ₂ k ω := by
  rw [sub_eq_add_neg, sub_eq_add_neg, portfolioPayoff_add, portfolioPayoff_neg, ← sub_eq_add_neg]

/-- Scaling both the numéraire price and all risky asset prices by a factor `c` scales the
date-`(k + 1)` liquidation payoff by `c (k + 1) ω`. -/
theorem portfolioPayoff_mul_price (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (c : ℕ → Ω → ℝ)
    (b : ℕ → Ω → ℝ) (ϑ : ι → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    portfolioPayoff (S₀ * c) (fun i ↦ S i * c) b ϑ k ω =
      portfolioPayoff S₀ S b ϑ k ω * c (k + 1) ω := by
  simp only [portfolioPayoff_apply, Pi.mul_apply, add_mul, sum_mul, mul_assoc]

/-- The pre-rebalancing wealth process of a portfolio `(b, ϑ)`: at date `0` it is the initial
acquisition cost `portfolioCost S₀ S b ϑ 0`, and at date `k + 1` it is the liquidation payoff
`portfolioPayoff S₀ S b ϑ k` of the positions held over `(k, k + 1]`. -/
def portfolioWealth (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ) (ϑ : ι → ℕ → Ω → ℝ) :
    ℕ → Ω → ℝ
  | 0 => portfolioCost S₀ S b ϑ 0
  | k + 1 => portfolioPayoff S₀ S b ϑ k

/-- Case-splitting definitional equation for `portfolioWealth`. -/
theorem portfolioWealth_def (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ)
    (ϑ : ι → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    portfolioWealth S₀ S b ϑ n ω =
      match n with
      | 0 => portfolioCost S₀ S b ϑ 0 ω
      | k + 1 => portfolioPayoff S₀ S b ϑ k ω := by cases n <;> rfl

/-- At date `0`, `portfolioWealth` equals the initial acquisition cost `portfolioCost`. -/
@[simp, grind =]
theorem portfolioWealth_zero (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ)
    (ϑ : ι → ℕ → Ω → ℝ) (ω : Ω) :
    portfolioWealth S₀ S b ϑ 0 ω = portfolioCost S₀ S b ϑ 0 ω := (rfl)

/-- At date `k + 1`, `portfolioWealth` equals the date-`(k + 1)` liquidation payoff
`portfolioPayoff` of the positions held over `(k, k + 1]`. -/
@[simp, grind =]
theorem portfolioWealth_succ (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ)
    (ϑ : ι → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    portfolioWealth S₀ S b ϑ (k + 1) ω = portfolioPayoff S₀ S b ϑ k ω := (rfl)

/-- The wealth process of the identically zero portfolio is identically `0`. -/
@[simp]
theorem portfolioWealth_zero_portfolio (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    portfolioWealth S₀ S 0 0 n ω = 0 := by cases n <;> simp

/-- Additivity of `portfolioWealth` in the portfolio holdings `(b, ϑ)`. -/
theorem portfolioWealth_add (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b₁ b₂ : ℕ → Ω → ℝ)
    (ϑ₁ ϑ₂ : ι → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    portfolioWealth S₀ S (b₁ + b₂) (ϑ₁ + ϑ₂) n ω =
      portfolioWealth S₀ S b₁ ϑ₁ n ω + portfolioWealth S₀ S b₂ ϑ₂ n ω := by
  cases n with
  | zero => exact portfolioCost_add S₀ S b₁ b₂ ϑ₁ ϑ₂ 0 ω
  | succ k => exact portfolioPayoff_add S₀ S b₁ b₂ ϑ₁ ϑ₂ k ω

/-- Scalar homogeneity of `portfolioWealth` in the portfolio holdings `(b, ϑ)`. -/
theorem portfolioWealth_smul (c : ℝ) (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ)
    (ϑ : ι → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    portfolioWealth S₀ S (c • b) (c • ϑ) n ω = c * portfolioWealth S₀ S b ϑ n ω := by
  cases n with
  | zero => exact portfolioCost_smul c S₀ S b ϑ 0 ω
  | succ k => exact portfolioPayoff_smul c S₀ S b ϑ k ω

/-- Negation of portfolio holdings negates `portfolioWealth`. -/
@[simp]
theorem portfolioWealth_neg (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ)
    (ϑ : ι → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    portfolioWealth S₀ S (-b) (-ϑ) n ω = -portfolioWealth S₀ S b ϑ n ω := by
  cases n with
  | zero => exact portfolioCost_neg S₀ S b ϑ 0 ω | succ k => exact portfolioPayoff_neg S₀ S b ϑ k ω

/-- Subtraction identity for `portfolioWealth` in the portfolio holdings `(b, ϑ)`. -/
theorem portfolioWealth_sub (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b₁ b₂ : ℕ → Ω → ℝ)
    (ϑ₁ ϑ₂ : ι → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    portfolioWealth S₀ S (b₁ - b₂) (ϑ₁ - ϑ₂) n ω =
      portfolioWealth S₀ S b₁ ϑ₁ n ω - portfolioWealth S₀ S b₂ ϑ₂ n ω := by
  cases n with
  | zero => exact portfolioCost_sub S₀ S b₁ b₂ ϑ₁ ϑ₂ 0 ω
  | succ k => exact portfolioPayoff_sub S₀ S b₁ b₂ ϑ₁ ϑ₂ k ω

/-- Scaling both the numéraire price and all risky asset prices by `c` scales the portfolio wealth
at date `n` by `c n ω`. -/
theorem portfolioWealth_mul_price (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (c : ℕ → Ω → ℝ)
    (b : ℕ → Ω → ℝ) (ϑ : ι → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    portfolioWealth (S₀ * c) (fun i ↦ S i * c) b ϑ n ω =
      portfolioWealth S₀ S b ϑ n ω * c n ω := by
  cases n with
  | zero => exact portfolioCost_mul_price S₀ S c b ϑ 0 ω
  | succ k => exact portfolioPayoff_mul_price S₀ S c b ϑ k ω

/-- A multi-asset portfolio `(b, ϑ)` is **self-financing** on horizon `N` if at every intermediate
rebalancing date `k + 1 < N` the acquisition cost of the new portfolio `(b (k + 1), ϑ · (k + 1))`
equals the liquidation payoff of the old portfolio `(b k, ϑ · k)`. -/
def IsSelfFinancingPortfolio (N : ℕ) (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ)
    (ϑ : ι → ℕ → Ω → ℝ) : Prop :=
  ∀ k, k + 1 < N → ∀ ω, portfolioCost S₀ S b ϑ (k + 1) ω = portfolioPayoff S₀ S b ϑ k ω

/-- Definitional characterization of `IsSelfFinancingPortfolio`. -/
@[simp, grind =]
theorem isSelfFinancingPortfolio_iff {N : ℕ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    {b : ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ} :
    IsSelfFinancingPortfolio N S₀ S b ϑ ↔
      ∀ k, k + 1 < N → ∀ ω, portfolioCost S₀ S b ϑ (k + 1) ω = portfolioPayoff S₀ S b ϑ k ω :=
  Iff.rfl

/-- The identically zero portfolio is self-financing on every horizon. -/
theorem isSelfFinancingPortfolio_zero (N : ℕ) (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ) :
    IsSelfFinancingPortfolio N S₀ S 0 0 := by
  intro k _ ω; rw [portfolioCost_zero, portfolioPayoff_zero]

/-- Constant buy-and-hold portfolios across trading dates are self-financing on every horizon. -/
theorem isSelfFinancingPortfolio_const (N : ℕ) (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ)
    (b₀ : Ω → ℝ) (ϑ₀ : ι → Ω → ℝ) :
    IsSelfFinancingPortfolio N S₀ S (fun _ ↦ b₀) (fun i _ ↦ ϑ₀ i) := by
  intro _ _ _; rfl

/-- On a horizon `N ≤ 1` there are no intermediate rebalancing dates, so every portfolio is
automatically self-financing. -/
theorem isSelfFinancingPortfolio_of_le_one {N : ℕ} (hN : N ≤ 1) (S₀ : ℕ → Ω → ℝ)
    (S : ι → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ) (ϑ : ι → ℕ → Ω → ℝ) :
    IsSelfFinancingPortfolio N S₀ S b ϑ := by
  intro k hk; omega

/-- Self-financing is downward-closed in the horizon `N`. -/
theorem IsSelfFinancingPortfolio.mono {M N : ℕ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    {b : ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ} (h : IsSelfFinancingPortfolio N S₀ S b ϑ)
    (hMN : M ≤ N) :
    IsSelfFinancingPortfolio M S₀ S b ϑ := fun k hk ω ↦ h k (hk.trans_le hMN) ω

/-- Self-financing portfolios are closed under addition. -/
theorem IsSelfFinancingPortfolio.add {N : ℕ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    {b₁ b₂ : ℕ → Ω → ℝ} {ϑ₁ ϑ₂ : ι → ℕ → Ω → ℝ}
    (h₁ : IsSelfFinancingPortfolio N S₀ S b₁ ϑ₁)
    (h₂ : IsSelfFinancingPortfolio N S₀ S b₂ ϑ₂) :
    IsSelfFinancingPortfolio N S₀ S (b₁ + b₂) (ϑ₁ + ϑ₂) := by
  intro k hk ω; rw [portfolioCost_add, portfolioPayoff_add, h₁ k hk ω, h₂ k hk ω]

/-- Self-financing portfolios are closed under real scalar multiplication. -/
theorem IsSelfFinancingPortfolio.smul {N : ℕ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    {b : ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ} (h : IsSelfFinancingPortfolio N S₀ S b ϑ) (c : ℝ) :
    IsSelfFinancingPortfolio N S₀ S (c • b) (c • ϑ) := by
  intro k hk ω; rw [portfolioCost_smul, portfolioPayoff_smul, h k hk ω]

/-- Self-financing portfolios are closed under negation. -/
theorem IsSelfFinancingPortfolio.neg {N : ℕ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    {b : ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ} (h : IsSelfFinancingPortfolio N S₀ S b ϑ) :
    IsSelfFinancingPortfolio N S₀ S (-b) (-ϑ) := by
  intro k hk ω; rw [portfolioCost_neg, portfolioPayoff_neg, h k hk ω]

/-- Self-financing portfolios are closed under subtraction. -/
theorem IsSelfFinancingPortfolio.sub {N : ℕ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    {b₁ b₂ : ℕ → Ω → ℝ} {ϑ₁ ϑ₂ : ι → ℕ → Ω → ℝ}
    (h₁ : IsSelfFinancingPortfolio N S₀ S b₁ ϑ₁)
    (h₂ : IsSelfFinancingPortfolio N S₀ S b₂ ϑ₂) :
    IsSelfFinancingPortfolio N S₀ S (b₁ - b₂) (ϑ₁ - ϑ₂) := by
  intro k hk ω; rw [portfolioCost_sub, portfolioPayoff_sub, h₁ k hk ω, h₂ k hk ω]

/-- For a self-financing portfolio on horizon `N`, at every trading date `k < N` the pre-rebalancing
wealth equals the post-rebalancing acquisition cost. -/
theorem IsSelfFinancingPortfolio.portfolioWealth_eq_portfolioCost {N : ℕ} {S₀ : ℕ → Ω → ℝ}
    {S : ι → ℕ → Ω → ℝ} {b : ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ}
    (h : IsSelfFinancingPortfolio N S₀ S b ϑ) {k : ℕ} (hk : k < N) (ω : Ω) :
    portfolioWealth S₀ S b ϑ k ω = portfolioCost S₀ S b ϑ k ω := by
  cases k with
  | zero => rfl
  | succ j => exact (h j hk ω).symm

/-- Cumulative multi-asset trading gains up to date `n` from holding `ϑ i k` units of asset `i`
over `(k, k + 1]`: `∑ k ∈ Finset.range n, ∑ i, ϑ i k ω * (X i (k + 1) ω - X i k ω)`. -/
def multiAssetGains (X : ι → ℕ → Ω → ℝ) (ϑ : ι → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, ∑ i, ϑ i k ω * (X i (k + 1) ω - X i k ω)

/-- Definitional expansion of `multiAssetGains`. -/
theorem multiAssetGains_def (X : ι → ℕ → Ω → ℝ) (ϑ : ι → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    multiAssetGains X ϑ n ω = ∑ k ∈ range n, ∑ i, ϑ i k ω * (X i (k + 1) ω - X i k ω) := (rfl)

/-- Cumulative multi-asset trading gains at date `0` are `0`. -/
@[simp, grind =]
theorem multiAssetGains_zero (X : ι → ℕ → Ω → ℝ) (ϑ : ι → ℕ → Ω → ℝ) (ω : Ω) :
    multiAssetGains X ϑ 0 ω = 0 := by simp [multiAssetGains_def]

/-- One-step recurrence for `multiAssetGains`. -/
@[simp, grind =]
theorem multiAssetGains_succ (X : ι → ℕ → Ω → ℝ) (ϑ : ι → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    multiAssetGains X ϑ (n + 1) ω =
      multiAssetGains X ϑ n ω + ∑ i, ϑ i n ω * (X i (n + 1) ω - X i n ω) := by
  rw [multiAssetGains_def, sum_range_succ, ← multiAssetGains_def]

/-- One-step increment recovery for cumulative multi-asset gains. -/
theorem multiAssetGains_sub_prev (X : ι → ℕ → Ω → ℝ) (ϑ : ι → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    multiAssetGains X ϑ (n + 1) ω - multiAssetGains X ϑ n ω =
      ∑ i, ϑ i n ω * (X i (n + 1) ω - X i n ω) := by rw [multiAssetGains_succ, add_sub_cancel_left]

/-- The identically zero risky strategy produces zero cumulative gains. -/
@[simp]
theorem multiAssetGains_zero_strategy (X : ι → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    multiAssetGains X 0 n ω = 0 := by simp [multiAssetGains_def]

/-- Additivity of `multiAssetGains` in the trading strategy `ϑ`. -/
theorem multiAssetGains_add (X : ι → ℕ → Ω → ℝ) (ϑ₁ ϑ₂ : ι → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    multiAssetGains X (ϑ₁ + ϑ₂) n ω =
      multiAssetGains X ϑ₁ n ω + multiAssetGains X ϑ₂ n ω := by
  simp only [multiAssetGains_def, Pi.add_apply, add_mul, sum_add_distrib]

/-- Scalar homogeneity of `multiAssetGains` in the trading strategy `ϑ`. -/
theorem multiAssetGains_smul (c : ℝ) (X : ι → ℕ → Ω → ℝ) (ϑ : ι → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    multiAssetGains X (c • ϑ) n ω = c * multiAssetGains X ϑ n ω := by
  simp only [multiAssetGains_def, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

/-- Negation of the trading strategy negates `multiAssetGains`. -/
@[simp]
theorem multiAssetGains_neg (X : ι → ℕ → Ω → ℝ) (ϑ : ι → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    multiAssetGains X (-ϑ) n ω = -multiAssetGains X ϑ n ω := by
  simp only [multiAssetGains_def, Pi.neg_apply, neg_mul, sum_neg_distrib]

/-- Subtraction identity for `multiAssetGains` in the trading strategy `ϑ`. -/
theorem multiAssetGains_sub (X : ι → ℕ → Ω → ℝ) (ϑ₁ ϑ₂ : ι → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    multiAssetGains X (ϑ₁ - ϑ₂) n ω =
      multiAssetGains X ϑ₁ n ω - multiAssetGains X ϑ₂ n ω := by
  rw [sub_eq_add_neg, multiAssetGains_add, multiAssetGains_neg, ← sub_eq_add_neg]

/-- Evaluation of `multiAssetGains` for a strategy concentrated on a single asset `i₀` and a single
rebalancing date `k₀ < n`: if `ϑ i k ω = 0` whenever `(i, k) ≠ (i₀, k₀)` with `k < n`, then
`multiAssetGains X ϑ n ω = ϑ i₀ k₀ ω * (X i₀ (k₀ + 1) ω - X i₀ k₀ ω)`. -/
theorem multiAssetGains_single_step {X : ι → ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ} {i₀ : ι}
    {k₀ n : ℕ} (hk₀ : k₀ < n) (ω : Ω)
    (hzero : ∀ i, ∀ k < n, (i ≠ i₀ ∨ k ≠ k₀) → ϑ i k ω = 0) :
    multiAssetGains X ϑ n ω = ϑ i₀ k₀ ω * (X i₀ (k₀ + 1) ω - X i₀ k₀ ω) := by
  rw [multiAssetGains_def, sum_eq_single_of_mem k₀ (mem_range.mpr hk₀)]
  · refine sum_eq_single_of_mem i₀ (mem_univ i₀) fun i _ hi ↦ ?_
    rw [hzero i k₀ hk₀ (Or.inl hi), zero_mul]
  · intro k hk hkk₀
    refine sum_eq_zero fun i _ ↦ ?_
    rw [hzero i k (mem_range.mp hk) (Or.inr hkk₀), zero_mul]

/-- Cumulative multi-asset gains up to date `n` are `ℱ n`-strongly measurable whenever the asset
prices are `ℱ`-adapted up to `n` and the holdings `ϑ i k` are `ℱ k`-strongly measurable for
`k < n`. -/
theorem stronglyMeasurable_multiAssetGains {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ι → ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ} {n : ℕ}
    (hX : ∀ i, ∀ k ≤ n, StronglyMeasurable[ℱ k] (X i k))
    (hϑ : ∀ i, ∀ k < n, StronglyMeasurable[ℱ k] (ϑ i k)) :
    StronglyMeasurable[ℱ n] (multiAssetGains X ϑ n) := by
  have hfn : multiAssetGains X ϑ n =
      ∑ k ∈ range n, ∑ i, fun ω ↦ ϑ i k ω * (X i (k + 1) ω - X i k ω) := by
    ext ω
    simp only [multiAssetGains_def, Finset.sum_apply]
  rw [hfn]
  refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
  have hkn : k < n := mem_range.mp hk
  refine Finset.stronglyMeasurable_sum _ fun i _ ↦ ?_
  exact ((hϑ i k hkn).mono (ℱ.mono hkn.le)).mul
    (((hX i (k + 1) hkn).mono (ℱ.mono hkn)).sub ((hX i k hkn.le).mono (ℱ.mono hkn.le)))

end FintypeAssets

end PortfolioAndGains

/-! ### Discounted wealth characterization, numéraire completion, and Layer 2/3 bridges -/

section SelfFinancingCharacterization

variable {Ω ι : Type*} [Fintype ι]

/-- Numéraire and scaling invariance of self-financing: scaling the numéraire price and all risky
asset prices by a factor `c` that is nonzero at every intermediate rebalancing date `0 < k < N`
preserves `IsSelfFinancingPortfolio`. -/
theorem isSelfFinancingPortfolio_mul_iff {N : ℕ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    {c : ℕ → Ω → ℝ} {b : ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ}
    (hc : ∀ k, 0 < k → k < N → ∀ ω, c k ω ≠ 0) :
    IsSelfFinancingPortfolio N (S₀ * c) (fun i ↦ S i * c) b ϑ ↔
      IsSelfFinancingPortfolio N S₀ S b ϑ := by
  refine forall₂_congr fun k hk ↦ forall_congr' fun ω ↦ ?_
  rw [portfolioCost_mul_price, portfolioPayoff_mul_price]
  exact mul_left_inj' (hc (k + 1) (Nat.succ_pos k) hk ω)

private lemma one_step_discounted_wealth {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ}
    {b : ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ} {k : ℕ} {ω : Ω}
    (hk0 : S₀ k ω ≠ 0) (hk1 : S₀ (k + 1) ω ≠ 0) :
    portfolioPayoff S₀ S b ϑ k ω / S₀ (k + 1) ω =
      portfolioCost S₀ S b ϑ k ω / S₀ k ω +
        ∑ i, ϑ i k ω * (discountedAssetPrice S₀ S i (k + 1) ω -
          discountedAssetPrice S₀ S i k ω) := by
  simp only [portfolioPayoff_apply, portfolioCost_apply, discountedAssetPrice_apply]
  rw [add_div, add_div, mul_div_cancel_right₀ _ hk1, mul_div_cancel_right₀ _ hk0,
    sum_div, sum_div, add_assoc]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_div_assoc, mul_div_assoc]
  ring

/-- **Discounted wealth characterization of self-financing portfolios.** When the
numéraire price `S₀ k ω` is nonzero for all `k ≤ N`, a portfolio `(b, ϑ)` is self-financing on
horizon `N` if and only if at every date `k ≤ N` its discounted wealth equals its initial
discounted cost plus the cumulative multi-asset gains from trading the discounted risky assets. -/
theorem isSelfFinancingPortfolio_iff_discounted_wealth {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} {b : ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ}
    (hS₀ : ∀ k ≤ N, ∀ ω, S₀ k ω ≠ 0) :
    IsSelfFinancingPortfolio N S₀ S b ϑ ↔
      ∀ k ≤ N, ∀ ω, portfolioWealth S₀ S b ϑ k ω / S₀ k ω =
        portfolioCost S₀ S b ϑ 0 ω / S₀ 0 ω +
          multiAssetGains (discountedAssetPrice S₀ S) ϑ k ω := by
  constructor
  · intro hsf k hk ω
    induction k with
    | zero => simp
    | succ j ih =>
      rw [portfolioWealth_succ,
        one_step_discounted_wealth (hS₀ j (by omega) ω) (hS₀ (j + 1) hk ω),
        ← hsf.portfolioWealth_eq_portfolioCost (by omega) ω, ih (by omega), multiAssetGains_succ,
        add_assoc]
  · intro hdisc k hk ω
    have hk_eq := hdisc (k + 2) (by omega) ω
    rw [portfolioWealth_succ, multiAssetGains_succ, ← add_assoc,
      ← hdisc (k + 1) hk.le ω, portfolioWealth_succ] at hk_eq
    have hstep := one_step_discounted_wealth (S := S) (b := b) (ϑ := ϑ)
      (hS₀ (k + 1) hk.le ω) (hS₀ (k + 2) (by omega) ω)
    have hdiv : portfolioCost S₀ S b ϑ (k + 1) ω / S₀ (k + 1) ω =
        portfolioPayoff S₀ S b ϑ k ω / S₀ (k + 1) ω := by
      linarith
    exact (div_left_inj₀ (hS₀ (k + 1) hk.le ω)).mp hdiv

/-- **Discounted terminal wealth of a self-financing portfolio.** When `S₀ k ω ≠ 0` for all
`k ≤ N`, the discounted wealth at maturity `N` equals the initial discounted cost plus the
terminal multi-asset gains from the discounted risky assets. -/
theorem IsSelfFinancingPortfolio.discounted_terminal_wealth_eq {N : ℕ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} {b : ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ}
    (h : IsSelfFinancingPortfolio N S₀ S b ϑ) (hS₀ : ∀ k ≤ N, ∀ ω, S₀ k ω ≠ 0) (ω : Ω) :
    portfolioWealth S₀ S b ϑ N ω / S₀ N ω =
      portfolioCost S₀ S b ϑ 0 ω / S₀ 0 ω +
        multiAssetGains (discountedAssetPrice S₀ S) ϑ N ω :=
  (isSelfFinancingPortfolio_iff_discounted_wealth hS₀).mp h N le_rfl ω

/-- The unique numéraire holding process that completes an initial capital `v : Ω → ℝ` and risky
asset holdings `ϑ : ι → ℕ → Ω → ℝ` to a self-financing portfolio:
`v ω / S₀ 0 ω + multiAssetGains (discountedAssetPrice S₀ S) ϑ k ω -
∑ i, ϑ i k ω * discountedAssetPrice S₀ S i k ω`. -/
noncomputable def selfFinancingNumeraire (v : Ω → ℝ) (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ)
    (ϑ : ι → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  v ω / S₀ 0 ω + multiAssetGains (discountedAssetPrice S₀ S) ϑ k ω -
    ∑ i, ϑ i k ω * discountedAssetPrice S₀ S i k ω

/-- Definitional formula for `selfFinancingNumeraire`. -/
theorem selfFinancingNumeraire_def (v : Ω → ℝ) (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ)
    (ϑ : ι → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    selfFinancingNumeraire v S₀ S ϑ k ω =
      v ω / S₀ 0 ω + multiAssetGains (discountedAssetPrice S₀ S) ϑ k ω -
        ∑ i, ϑ i k ω * discountedAssetPrice S₀ S i k ω := (rfl)

private lemma portfolioCost_selfFinancingNumeraire_div {v : Ω → ℝ} {S₀ : ℕ → Ω → ℝ}
    {S : ι → ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ} {k : ℕ} {ω : Ω} (hk : S₀ k ω ≠ 0) :
    portfolioCost S₀ S (selfFinancingNumeraire v S₀ S ϑ) ϑ k ω / S₀ k ω =
      v ω / S₀ 0 ω + multiAssetGains (discountedAssetPrice S₀ S) ϑ k ω := by
  rw [portfolioCost_apply, add_div, mul_div_cancel_right₀ _ hk, selfFinancingNumeraire_def, sum_div]
  have hsum : (∑ i, ϑ i k ω * S i k ω / S₀ k ω) =
      ∑ i, ϑ i k ω * discountedAssetPrice S₀ S i k ω := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [discountedAssetPrice_apply, mul_div_assoc]
  rw [hsum, sub_add_cancel]

/-- The portfolio completed by `selfFinancingNumeraire` has acquisition cost `v ω` at date `0`
whenever `S₀ 0 ω ≠ 0`. -/
theorem portfolioCost_selfFinancingNumeraire_zero {v : Ω → ℝ} {S₀ : ℕ → Ω → ℝ}
    {S : ι → ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ} (hS₀ : ∀ ω, S₀ 0 ω ≠ 0) (ω : Ω) :
    portfolioCost S₀ S (selfFinancingNumeraire v S₀ S ϑ) ϑ 0 ω = v ω := by
  refine (div_left_inj₀ (hS₀ ω)).mp ?_
  rw [portfolioCost_selfFinancingNumeraire_div (hS₀ ω), multiAssetGains_zero, add_zero]

/-- When `S₀ k ω ≠ 0` for all trading dates `k < N`, `selfFinancingNumeraire v S₀ S ϑ` completes
`ϑ` to a self-financing portfolio on horizon `N`. -/
theorem isSelfFinancingPortfolio_selfFinancingNumeraire {N : ℕ} {v : Ω → ℝ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ}
    (hS₀ : ∀ k < N, ∀ ω, S₀ k ω ≠ 0) :
    IsSelfFinancingPortfolio N S₀ S (selfFinancingNumeraire v S₀ S ϑ) ϑ := by
  intro k hk ω
  have hk0 : S₀ k ω ≠ 0 := hS₀ k (by omega) ω
  have hk1 : S₀ (k + 1) ω ≠ 0 := hS₀ (k + 1) hk ω
  refine (div_left_inj₀ hk1).mp ?_
  rw [portfolioCost_selfFinancingNumeraire_div hk1, one_step_discounted_wealth hk0 hk1,
    portfolioCost_selfFinancingNumeraire_div hk0, multiAssetGains_succ, add_assoc]

/-- Uniqueness of the numéraire completion: any self-financing portfolio `(b, ϑ)` on horizon `N`
with initial cost `v` satisfies `b k ω = selfFinancingNumeraire v S₀ S ϑ k ω` at every trading date
`k < N`, provided `S₀ j ω ≠ 0` for all `j ≤ k`. -/
theorem IsSelfFinancingPortfolio.eq_selfFinancingNumeraire {N : ℕ} {v : Ω → ℝ}
    {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} {b : ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ}
    (h : IsSelfFinancingPortfolio N S₀ S b ϑ) {k : ℕ} (hk : k < N)
    (hS₀ : ∀ j ≤ k, ∀ ω, S₀ j ω ≠ 0) (hv : ∀ ω, portfolioCost S₀ S b ϑ 0 ω = v ω) (ω : Ω) :
    b k ω = selfFinancingNumeraire v S₀ S ϑ k ω := by
  have hcost_eq : portfolioCost S₀ S b ϑ k ω =
      portfolioCost S₀ S (selfFinancingNumeraire v S₀ S ϑ) ϑ k ω := by
    induction k with
    | zero => rw [hv ω, portfolioCost_selfFinancingNumeraire_zero (hS₀ 0 le_rfl) ω]
    | succ j ih =>
      have hj_eq := ih (by omega) (fun i hi ↦ hS₀ i (by omega))
      have hsf_num := isSelfFinancingPortfolio_selfFinancingNumeraire (N := j + 2) (v := v)
        (S₀ := S₀) (S := S) (ϑ := ϑ) (fun i hi ↦ hS₀ i (by omega))
      rw [h j hk ω, hsf_num j (by omega) ω]
      have hdiff : (b j ω - selfFinancingNumeraire v S₀ S ϑ j ω) * S₀ j ω = 0 := by
        simp only [portfolioCost_apply] at hj_eq
        linarith
      have hbj : b j ω = selfFinancingNumeraire v S₀ S ϑ j ω :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (hS₀ j (by omega) ω))
      simp only [portfolioPayoff_apply, hbj]
  refine mul_right_cancel₀ (hS₀ k le_rfl ω) ?_
  simp only [portfolioCost_apply] at hcost_eq; linarith

/-- Discounted wealth formula for the canonical numéraire-completed portfolio on `[0, N]`. -/
theorem portfolioWealth_selfFinancingNumeraire_div {N k : ℕ} (hk : k ≤ N)
    {v : Ω → ℝ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ}
    (hS₀ : ∀ j ≤ N, ∀ ω, S₀ j ω ≠ 0) (ω : Ω) :
    portfolioWealth S₀ S (selfFinancingNumeraire v S₀ S ϑ) ϑ k ω / S₀ k ω =
      v ω / S₀ 0 ω + multiAssetGains (discountedAssetPrice S₀ S) ϑ k ω := by
  have hsf := isSelfFinancingPortfolio_selfFinancingNumeraire (N := N) (v := v) (S₀ := S₀) (S := S)
    (ϑ := ϑ) (fun j hj ↦ hS₀ j hj.le)
  rw [(isSelfFinancingPortfolio_iff_discounted_wealth hS₀).mp hsf k hk ω,
    portfolioCost_selfFinancingNumeraire_zero (hS₀ 0 (Nat.zero_le N)) ω]

/-- Undiscounted wealth formula for the canonical numéraire-completed portfolio on `[0, N]`. -/
theorem portfolioWealth_selfFinancingNumeraire_eq {N k : ℕ} (hk : k ≤ N)
    {v : Ω → ℝ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ}
    (hS₀ : ∀ j ≤ N, ∀ ω, S₀ j ω ≠ 0) (ω : Ω) :
    portfolioWealth S₀ S (selfFinancingNumeraire v S₀ S ϑ) ϑ k ω =
      S₀ k ω * (v ω / S₀ 0 ω + multiAssetGains (discountedAssetPrice S₀ S) ϑ k ω) := by
  have hdiv := portfolioWealth_selfFinancingNumeraire_div hk (v := v) (S := S) (ϑ := ϑ) hS₀ ω
  exact (div_eq_iff (hS₀ k hk ω)).mp hdiv |>.trans (mul_comm _ _)

/-- The canonical numéraire completion `selfFinancingNumeraire v S₀ S ϑ k` is `ℱ k`-strongly
measurable whenever `fun ω ↦ v ω / S₀ 0 ω` is `ℱ 0`-strongly measurable and
`discountedAssetPrice S₀ S i j` and `ϑ i j` are `ℱ j`-strongly measurable for all `i` and
`j ≤ k`. -/
theorem stronglyMeasurable_selfFinancingNumeraire {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {v : Ω → ℝ} {S₀ : ℕ → Ω → ℝ} {S : ι → ℕ → Ω → ℝ} {ϑ : ι → ℕ → Ω → ℝ} {k : ℕ}
    (hv₀ : StronglyMeasurable[ℱ 0] (fun ω ↦ v ω / S₀ 0 ω))
    (hX : ∀ i, ∀ j ≤ k, StronglyMeasurable[ℱ j] (discountedAssetPrice S₀ S i j))
    (hϑ : ∀ i, ∀ j ≤ k, StronglyMeasurable[ℱ j] (ϑ i j)) :
    StronglyMeasurable[ℱ k] (selfFinancingNumeraire v S₀ S ϑ k) := by
  have hgains : StronglyMeasurable[ℱ k]
      (multiAssetGains (discountedAssetPrice S₀ S) ϑ k) :=
    stronglyMeasurable_multiAssetGains hX fun i j hj ↦ hϑ i j hj.le
  have hpos : StronglyMeasurable[ℱ k]
      (fun ω ↦ ∑ i, ϑ i k ω * discountedAssetPrice S₀ S i k ω) := by
    have hfn : (fun ω ↦ ∑ i, ϑ i k ω * discountedAssetPrice S₀ S i k ω) =
        ∑ i, fun ω ↦ ϑ i k ω * discountedAssetPrice S₀ S i k ω := by
      ext ω
      simp only [Finset.sum_apply]
    rw [hfn]
    exact Finset.stronglyMeasurable_sum _ fun i _ ↦ (hϑ i k le_rfl).mul (hX i k le_rfl)
  exact ((hv₀.mono (ℱ.mono (Nat.zero_le k))).add hgains).sub hpos

/-- Bridge from `multiAssetGains` to `MeasureTheory.martingaleTransform`: cumulative multi-asset
gains equal the sum over assets of the discrete martingale transforms with 1-shifted predictable
multipliers `k ↦ if k = 0 then 0 else ϑ i (k - 1)`. -/
theorem multiAssetGains_eq_sum_martingaleTransform (X : ι → ℕ → Ω → ℝ) (ϑ : ι → ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    multiAssetGains X ϑ n ω =
      ∑ i, MeasureTheory.martingaleTransform
        (fun k ω' ↦ if k = 0 then 0 else ϑ i (k - 1) ω') (X i) n ω := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [multiAssetGains_succ, ih, MeasureTheory.martingaleTransform_succ, Nat.succ_ne_zero,
      ↓reduceIte, Nat.add_sub_cancel, smul_eq_mul, sum_add_distrib]

end SelfFinancingCharacterization

section UniqueBridges

variable {Ω ι : Type*} [Unique ι]

/-- Single-asset (`[Unique ι]`) equivalence between `ProbabilityTheory.IsSelfFinancingPortfolio`
and `TauCeti.Finance.IsSelfFinancing` along the identity grid `id`. -/
theorem isSelfFinancingPortfolio_unique_iff (N : ℕ) (S₀ : ℕ → Ω → ℝ) (S : ι → ℕ → Ω → ℝ)
    (b : ℕ → Ω → ℝ) (ϑ : ι → ℕ → Ω → ℝ) :
    IsSelfFinancingPortfolio N S₀ S b ϑ ↔
      TauCeti.Finance.IsSelfFinancing id N (ϑ default) b (S default) S₀ := by
  rw [isSelfFinancingPortfolio_iff, TauCeti.Finance.isSelfFinancing_iff]
  refine forall₂_congr fun k _ ↦ forall_congr' fun ω ↦ ?_
  simp only [portfolioCost_apply, portfolioPayoff_apply, Finset.univ_unique, sum_singleton, id_eq]
  constructor <;> intro h <;> linarith

/-- Single-asset (`[Unique ι]`) identity between `ProbabilityTheory.multiAssetGains` and
`TauCeti.Finance.simpleGains` along the identity grid `id`. -/
theorem multiAssetGains_unique_eq_simpleGains (X : ι → ℕ → Ω → ℝ) (ϑ : ι → ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    multiAssetGains X ϑ n ω =
      TauCeti.Finance.simpleGains id n (ϑ default) (X default) n ω := by
  have hmono : MonotoneOn (id : ℕ → ℕ) (Set.Iic n) := monotone_id.monotoneOn _
  have hgain := TauCeti.Finance.simpleGains_apply_eq_sum (a := ϑ default) hmono le_rfl (X default) ω
  simp only [id_eq] at hgain
  rw [hgain, multiAssetGains_def]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [Finset.univ_unique, sum_singleton]

end UniqueBridges

/-! ### Non-vacuity and non-tautology witnesses on `Bool` -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `IsSelfFinancingPortfolio` on `Bool` (`N = 2`): holding one
share of a nonconstant risky stock over `(0, 1]` and liquidating into the unit numéraire at date `1`
forms a genuinely rebalancing self-financing portfolio. -/
theorem exists_nontrivial_isSelfFinancingPortfolio :
    ∃ (S₀ : ℕ → Bool → ℝ) (S : Unit → ℕ → Bool → ℝ)
      (b : ℕ → Bool → ℝ) (ϑ : Unit → ℕ → Bool → ℝ),
      Nontrivial Bool ∧
      (∀ k ≤ 2, ∀ ω, 0 < S₀ k ω) ∧
      S () 1 true ≠ S () 1 false ∧
      ϑ () 0 ≠ ϑ () 1 ∧
      IsSelfFinancingPortfolio 2 S₀ S b ϑ := by
  let S : Unit → ℕ → Bool → ℝ := fun _ k ω ↦ if k = 0 then 1 else if ω then 2 else 1
  let b : ℕ → Bool → ℝ := fun k ω ↦ if k = 0 then 0 else S () 1 ω
  let ϑ : Unit → ℕ → Bool → ℝ := fun _ k _ ↦ if k = 0 then 1 else 0
  refine ⟨fun _ _ ↦ 1, S, b, ϑ, inferInstance, fun _ _ _ ↦ zero_lt_one,
    by norm_num [S], fun h ↦ by simpa [ϑ] using congrFun h true, ?_⟩
  rw [isSelfFinancingPortfolio_iff]
  intro k hk ω
  obtain rfl : k = 0 := by omega
  cases ω <;> simp [S, b, ϑ]

/-- Negative `[Nontrivial]` witness for `IsSelfFinancingPortfolio` on `Bool` (`N = 2`): injecting
one unit of cash at rebalancing date `1` without selling any risky asset violates the self-financing
condition. -/
theorem exists_nontrivial_not_isSelfFinancingPortfolio :
    ∃ (S₀ : ℕ → Bool → ℝ) (S : Unit → ℕ → Bool → ℝ)
      (b : ℕ → Bool → ℝ) (ϑ : Unit → ℕ → Bool → ℝ),
      Nontrivial Bool ∧
      (∀ k ≤ 2, ∀ ω, 0 < S₀ k ω) ∧
      S () 1 true ≠ S () 1 false ∧
      ¬ IsSelfFinancingPortfolio 2 S₀ S b ϑ := by
  let S : Unit → ℕ → Bool → ℝ := fun _ k ω ↦ if k = 0 then 1 else if ω then 2 else 1
  let b : ℕ → Bool → ℝ := fun k _ ↦ if k = 0 then 0 else 1
  refine ⟨fun _ _ ↦ 1, S, b, 0, inferInstance, fun _ _ _ ↦ zero_lt_one,
    by norm_num [S], fun hsf ↦ ?_⟩
  have h := isSelfFinancingPortfolio_iff.mp hsf 0 (by omega) true
  simp [b] at h

end Witnesses

end ProbabilityTheory
