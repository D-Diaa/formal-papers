module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $2 \times 2$ Contingency Tables and Tjur's Coefficient of Discrimination

This file defines $2 \times 2$ contingency tables with real-valued cell counts, marginal and cell
frequencies, epidemiological risk measures (risk in the exposed and unexposed groups, risk
difference, relative risk, and odds ratio), and Cornfield's identity relating relative risk and
odds ratio. It also defines Tjur's coefficient of discrimination (Tjur 2009) for binary outcome
probabilities over finite populations, together with the total-variance decomposition into
within-unit and between-unit variance and its $[0, 1]$ range bounds.

All definitions and theorems are proved under standard Lean axioms.
-/

public section

namespace Statistics

/-- A $2 \times 2$ contingency table with real-valued cell counts indexed by binary exposure
$X \in \{0, 1\}$ and binary outcome $Y \in \{0, 1\}$. -/
@[ext]
structure ContingencyTable where
  /-- Cell count for unexposed subjects with positive outcome ($X = 0, Y = 1$). -/
  n01 : ℝ
  /-- Cell count for exposed subjects with positive outcome ($X = 1, Y = 1$). -/
  n11 : ℝ
  /-- Cell count for unexposed subjects with negative outcome ($X = 0, Y = 0$). -/
  n00 : ℝ
  /-- Cell count for exposed subjects with negative outcome ($X = 1, Y = 0$). -/
  n10 : ℝ

/-- The total sample count across all four cells of a $2 \times 2$ contingency table. -/
def totalCount (T : ContingencyTable) : ℝ :=
  T.n01 + T.n11 + T.n00 + T.n10

/-- Unapplied definitional equation for `totalCount`. -/
theorem totalCount_def : totalCount = fun T ↦ T.n01 + T.n11 + T.n00 + T.n10 := (rfl)

/-- Applied definitional equation for `totalCount`. -/
theorem totalCount_apply (T : ContingencyTable) :
    totalCount T = T.n01 + T.n11 + T.n00 + T.n10 := (rfl)

/-- Relative cell frequency for unexposed subjects with positive outcome ($X = 0, Y = 1$). -/
noncomputable def freq01 (T : ContingencyTable) : ℝ :=
  T.n01 / totalCount T

/-- Unapplied definitional equation for `freq01`. -/
theorem freq01_def : freq01 = fun T ↦ T.n01 / (T.n01 + T.n11 + T.n00 + T.n10) := (rfl)

/-- Applied definitional equation for `freq01`. -/
theorem freq01_apply (T : ContingencyTable) :
    freq01 T = T.n01 / (T.n01 + T.n11 + T.n00 + T.n10) := (rfl)

/-- Relative cell frequency for exposed subjects with positive outcome ($X = 1, Y = 1$). -/
noncomputable def freq11 (T : ContingencyTable) : ℝ :=
  T.n11 / totalCount T

/-- Unapplied definitional equation for `freq11`. -/
theorem freq11_def : freq11 = fun T ↦ T.n11 / (T.n01 + T.n11 + T.n00 + T.n10) := (rfl)

/-- Applied definitional equation for `freq11`. -/
theorem freq11_apply (T : ContingencyTable) :
    freq11 T = T.n11 / (T.n01 + T.n11 + T.n00 + T.n10) := (rfl)

/-- Relative cell frequency for unexposed subjects with negative outcome ($X = 0, Y = 0$). -/
noncomputable def freq00 (T : ContingencyTable) : ℝ :=
  T.n00 / totalCount T

/-- Unapplied definitional equation for `freq00`. -/
theorem freq00_def : freq00 = fun T ↦ T.n00 / (T.n01 + T.n11 + T.n00 + T.n10) := (rfl)

/-- Applied definitional equation for `freq00`. -/
theorem freq00_apply (T : ContingencyTable) :
    freq00 T = T.n00 / (T.n01 + T.n11 + T.n00 + T.n10) := (rfl)

/-- Relative cell frequency for exposed subjects with negative outcome ($X = 1, Y = 0$). -/
noncomputable def freq10 (T : ContingencyTable) : ℝ :=
  T.n10 / totalCount T

/-- Unapplied definitional equation for `freq10`. -/
theorem freq10_def : freq10 = fun T ↦ T.n10 / (T.n01 + T.n11 + T.n00 + T.n10) := (rfl)

/-- Applied definitional equation for `freq10`. -/
theorem freq10_apply (T : ContingencyTable) :
    freq10 T = T.n10 / (T.n01 + T.n11 + T.n00 + T.n10) := (rfl)

/-- Marginal empirical probability of exposure $P(X = 1) = (n_{10} + n_{11}) / N$. -/
noncomputable def probExposure (T : ContingencyTable) : ℝ :=
  (T.n10 + T.n11) / totalCount T

/-- Unapplied definitional equation for `probExposure`. -/
theorem probExposure_def :
    probExposure = fun T ↦ (T.n10 + T.n11) / (T.n01 + T.n11 + T.n00 + T.n10) := (rfl)

/-- Applied definitional equation for `probExposure`. -/
theorem probExposure_apply (T : ContingencyTable) :
    probExposure T = (T.n10 + T.n11) / (T.n01 + T.n11 + T.n00 + T.n10) := (rfl)

/-- Marginal empirical probability of the outcome $P(Y = 1) = (n_{01} + n_{11}) / N$. -/
noncomputable def probOutcome (T : ContingencyTable) : ℝ :=
  (T.n01 + T.n11) / totalCount T

/-- Unapplied definitional equation for `probOutcome`. -/
theorem probOutcome_def :
    probOutcome = fun T ↦ (T.n01 + T.n11) / (T.n01 + T.n11 + T.n00 + T.n10) := (rfl)

/-- Applied definitional equation for `probOutcome`. -/
theorem probOutcome_apply (T : ContingencyTable) :
    probOutcome T = (T.n01 + T.n11) / (T.n01 + T.n11 + T.n00 + T.n10) := (rfl)

/-- Empirical risk of the outcome among exposed subjects $P(Y = 1 \mid X = 1)$. -/
noncomputable def riskExposed (T : ContingencyTable) : ℝ :=
  T.n11 / (T.n10 + T.n11)

/-- Unapplied definitional equation for `riskExposed`. -/
theorem riskExposed_def : riskExposed = fun T ↦ T.n11 / (T.n10 + T.n11) := (rfl)

/-- Applied definitional equation for `riskExposed`. -/
theorem riskExposed_apply (T : ContingencyTable) :
    riskExposed T = T.n11 / (T.n10 + T.n11) := (rfl)

/-- Empirical risk of the outcome among unexposed subjects $P(Y = 1 \mid X = 0)$. -/
noncomputable def riskUnexposed (T : ContingencyTable) : ℝ :=
  T.n01 / (T.n00 + T.n01)

/-- Unapplied definitional equation for `riskUnexposed`. -/
theorem riskUnexposed_def : riskUnexposed = fun T ↦ T.n01 / (T.n00 + T.n01) := (rfl)

/-- Applied definitional equation for `riskUnexposed`. -/
theorem riskUnexposed_apply (T : ContingencyTable) :
    riskUnexposed T = T.n01 / (T.n00 + T.n01) := (rfl)

/-- Empirical risk difference $P(Y = 1 \mid X = 1) - P(Y = 1 \mid X = 0)$. -/
noncomputable def riskDifference (T : ContingencyTable) : ℝ :=
  riskExposed T - riskUnexposed T

/-- Unapplied definitional equation for `riskDifference`. -/
theorem riskDifference_def :
    riskDifference = fun T ↦ T.n11 / (T.n10 + T.n11) - T.n01 / (T.n00 + T.n01) := (rfl)

/-- Applied definitional equation for `riskDifference`. -/
theorem riskDifference_apply (T : ContingencyTable) :
    riskDifference T = T.n11 / (T.n10 + T.n11) - T.n01 / (T.n00 + T.n01) := (rfl)

/-- Empirical relative risk (risk ratio) $P(Y = 1 \mid X = 1) / P(Y = 1 \mid X = 0)$. -/
noncomputable def relativeRisk (T : ContingencyTable) : ℝ :=
  riskExposed T / riskUnexposed T

/-- Unapplied definitional equation for `relativeRisk`. -/
theorem relativeRisk_def :
    relativeRisk = fun T ↦ (T.n11 / (T.n10 + T.n11)) / (T.n01 / (T.n00 + T.n01)) := (rfl)

/-- Applied definitional equation for `relativeRisk`. -/
theorem relativeRisk_apply (T : ContingencyTable) :
    relativeRisk T = (T.n11 / (T.n10 + T.n11)) / (T.n01 / (T.n00 + T.n01)) := (rfl)

/-- Empirical odds ratio $(n_{11} n_{00}) / (n_{10} n_{01})$. -/
noncomputable def oddsRatio (T : ContingencyTable) : ℝ :=
  (T.n11 * T.n00) / (T.n10 * T.n01)

/-- Unapplied definitional equation for `oddsRatio`. -/
theorem oddsRatio_def : oddsRatio = fun T ↦ (T.n11 * T.n00) / (T.n10 * T.n01) := (rfl)

/-- Applied definitional equation for `oddsRatio`. -/
theorem oddsRatio_apply (T : ContingencyTable) :
    oddsRatio T = (T.n11 * T.n00) / (T.n10 * T.n01) := (rfl)

/-- The four relative cell frequencies sum to $1$ whenever the total count is nonzero. -/
theorem sum_freqs_eq_one (T : ContingencyTable) (h : totalCount T ≠ 0) :
    freq01 T + freq11 T + freq00 T + freq10 T = 1 := by
  simp only [freq01_apply, freq11_apply, freq00_apply, freq10_apply, totalCount_apply] at *
  field_simp

/-- The marginal exposure probability equals the sum of the two exposed cell frequencies. -/
theorem probExposure_eq_freq10_add_freq11 (T : ContingencyTable) :
    probExposure T = freq10 T + freq11 T := by
  simp only [probExposure_apply, freq10_apply, freq11_apply]
  ring

/-- The marginal outcome probability equals the sum of the two positive-outcome cell
frequencies. -/
theorem probOutcome_eq_freq01_add_freq11 (T : ContingencyTable) :
    probOutcome T = freq01 T + freq11 T := by
  simp only [probOutcome_apply, freq01_apply, freq11_apply]
  ring

/-- Non-negativity of `freq01` when all cell counts are non-negative. -/
theorem freq01_nonneg (T : ContingencyTable)
    (h01 : 0 ≤ T.n01) (h11 : 0 ≤ T.n11) (h00 : 0 ≤ T.n00) (h10 : 0 ≤ T.n10) :
    0 ≤ freq01 T := by
  simp only [freq01_apply]
  exact div_nonneg h01 (by linarith)

/-- Non-negativity of `freq11` when all cell counts are non-negative. -/
theorem freq11_nonneg (T : ContingencyTable)
    (h01 : 0 ≤ T.n01) (h11 : 0 ≤ T.n11) (h00 : 0 ≤ T.n00) (h10 : 0 ≤ T.n10) :
    0 ≤ freq11 T := by
  simp only [freq11_apply]
  exact div_nonneg h11 (by linarith)

/-- Non-negativity of `freq00` when all cell counts are non-negative. -/
theorem freq00_nonneg (T : ContingencyTable)
    (h01 : 0 ≤ T.n01) (h11 : 0 ≤ T.n11) (h00 : 0 ≤ T.n00) (h10 : 0 ≤ T.n10) :
    0 ≤ freq00 T := by
  simp only [freq00_apply]
  exact div_nonneg h00 (by linarith)

/-- Non-negativity of `freq10` when all cell counts are non-negative. -/
theorem freq10_nonneg (T : ContingencyTable)
    (h01 : 0 ≤ T.n01) (h11 : 0 ≤ T.n11) (h00 : 0 ≤ T.n00) (h10 : 0 ≤ T.n10) :
    0 ≤ freq10 T := by
  simp only [freq10_apply]
  exact div_nonneg h10 (by linarith)

/-- Upper bound `freq01 ≤ 1` when all cell counts are non-negative. -/
theorem freq01_le_one (T : ContingencyTable)
    (h01 : 0 ≤ T.n01) (h11 : 0 ≤ T.n11) (h00 : 0 ≤ T.n00) (h10 : 0 ≤ T.n10) :
    freq01 T ≤ 1 := by
  simp only [freq01_apply]
  exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- Upper bound `freq11 ≤ 1` when all cell counts are non-negative. -/
theorem freq11_le_one (T : ContingencyTable)
    (h01 : 0 ≤ T.n01) (h11 : 0 ≤ T.n11) (h00 : 0 ≤ T.n00) (h10 : 0 ≤ T.n10) :
    freq11 T ≤ 1 := by
  simp only [freq11_apply]
  exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- Upper bound `freq00 ≤ 1` when all cell counts are non-negative. -/
theorem freq00_le_one (T : ContingencyTable)
    (h01 : 0 ≤ T.n01) (h11 : 0 ≤ T.n11) (h00 : 0 ≤ T.n00) (h10 : 0 ≤ T.n10) :
    freq00 T ≤ 1 := by
  simp only [freq00_apply]
  exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- Upper bound `freq10 ≤ 1` when all cell counts are non-negative. -/
theorem freq10_le_one (T : ContingencyTable)
    (h01 : 0 ≤ T.n01) (h11 : 0 ≤ T.n11) (h00 : 0 ≤ T.n00) (h10 : 0 ≤ T.n10) :
    freq10 T ≤ 1 := by
  simp only [freq10_apply]
  exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- Non-negativity of the exposed risk when the exposed cell counts are non-negative. -/
theorem riskExposed_nonneg (T : ContingencyTable) (h10 : 0 ≤ T.n10) (h11 : 0 ≤ T.n11) :
    0 ≤ riskExposed T := by
  simp only [riskExposed_apply]
  exact div_nonneg h11 (by linarith)

/-- Upper bound `riskExposed ≤ 1` when the exposed cell counts are non-negative. -/
theorem riskExposed_le_one (T : ContingencyTable) (h10 : 0 ≤ T.n10) (h11 : 0 ≤ T.n11) :
    riskExposed T ≤ 1 := by
  simp only [riskExposed_apply]
  exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- Non-negativity of the unexposed risk when the unexposed cell counts are non-negative. -/
theorem riskUnexposed_nonneg (T : ContingencyTable) (h00 : 0 ≤ T.n00) (h01 : 0 ≤ T.n01) :
    0 ≤ riskUnexposed T := by
  simp only [riskUnexposed_apply]
  exact div_nonneg h01 (by linarith)

/-- Upper bound `riskUnexposed ≤ 1` when the unexposed cell counts are non-negative. -/
theorem riskUnexposed_le_one (T : ContingencyTable) (h00 : 0 ≤ T.n00) (h01 : 0 ≤ T.n01) :
    riskUnexposed T ≤ 1 := by
  simp only [riskUnexposed_apply]
  exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- Complement of the exposed risk when the exposed margin is nonzero. -/
theorem one_sub_riskExposed (T : ContingencyTable) (h : T.n10 + T.n11 ≠ 0) :
    1 - riskExposed T = T.n10 / (T.n10 + T.n11) := by
  simp only [riskExposed_apply]
  field_simp
  ring

/-- Complement of the unexposed risk when the unexposed margin is nonzero. -/
theorem one_sub_riskUnexposed (T : ContingencyTable) (h : T.n00 + T.n01 ≠ 0) :
    1 - riskUnexposed T = T.n00 / (T.n00 + T.n01) := by
  simp only [riskUnexposed_apply]
  field_simp
  ring

/-- Non-negativity of the relative risk when all cell counts are non-negative. -/
theorem relativeRisk_nonneg (T : ContingencyTable)
    (h01 : 0 ≤ T.n01) (h11 : 0 ≤ T.n11) (h00 : 0 ≤ T.n00) (h10 : 0 ≤ T.n10) :
    0 ≤ relativeRisk T :=
  div_nonneg (riskExposed_nonneg T h10 h11) (riskUnexposed_nonneg T h00 h01)

/-- Strict positivity of the relative risk when positive-outcome counts are strictly positive
and negative-outcome counts are non-negative. -/
theorem relativeRisk_pos (T : ContingencyTable)
    (h01 : 0 < T.n01) (h11 : 0 < T.n11) (h00 : 0 ≤ T.n00) (h10 : 0 ≤ T.n10) :
    0 < relativeRisk T := by
  simp only [relativeRisk_apply]
  exact div_pos (div_pos h11 (by linarith)) (div_pos h01 (by linarith))

/-- Relative risk exceeds $1$ if and only if exposed risk exceeds unexposed risk, assuming
strictly positive unexposed risk. -/
theorem one_lt_relativeRisk_iff (T : ContingencyTable) (h01 : 0 < T.n01) (h00 : 0 ≤ T.n00) :
    1 < relativeRisk T ↔ riskUnexposed T < riskExposed T := by
  have hunexp : 0 < riskUnexposed T := by
    simp only [riskUnexposed_apply]
    exact div_pos h01 (by linarith)
  have hrr : relativeRisk T = riskExposed T / riskUnexposed T := by
    simp only [relativeRisk_apply, riskExposed_apply, riskUnexposed_apply]
  rw [hrr]
  exact one_lt_div hunexp

/-- Risk difference is strictly positive if and only if exposed risk exceeds unexposed risk. -/
theorem zero_lt_riskDifference_iff (T : ContingencyTable) :
    0 < riskDifference T ↔ riskUnexposed T < riskExposed T := by
  simp only [riskDifference_apply, riskExposed_apply, riskUnexposed_apply]
  exact sub_pos

/-- Cornfield's identity expressing the relative risk as the odds ratio multiplied by the ratio
of non-outcome probabilities $(1 - R_1) / (1 - R_0)$. When `T.n01 = 0`, both sides equal `0`
under Lean's convention `x / 0 = 0`. -/
theorem relativeRisk_eq_oddsRatio_mul (T : ContingencyTable)
    (hn00 : T.n00 ≠ 0) (hn10 : T.n10 ≠ 0)
    (hexp : T.n10 + T.n11 ≠ 0) (hunexp : T.n00 + T.n01 ≠ 0) :
    relativeRisk T = oddsRatio T * ((1 - riskExposed T) / (1 - riskUnexposed T)) := by
  rw [one_sub_riskExposed T hexp, one_sub_riskUnexposed T hunexp]
  simp only [relativeRisk_apply, oddsRatio_apply]
  by_cases hn01 : T.n01 = 0
  · simp [hn01]
  · field_simp

/-- Cornfield's identity in explicit cell-count form. When any of `T.n01`, `T.n10 + T.n11`, or
`T.n00 + T.n01` vanishes, both sides equal `0` under Lean's convention `x / 0 = 0`. -/
theorem relativeRisk_eq_oddsRatio_mul_counts (T : ContingencyTable)
    (hn00 : T.n00 ≠ 0) (hn10 : T.n10 ≠ 0) :
    relativeRisk T =
      oddsRatio T * ((T.n10 * (T.n00 + T.n01)) / (T.n00 * (T.n10 + T.n11))) := by
  simp only [relativeRisk_apply, oddsRatio_apply]
  by_cases hn01 : T.n01 = 0
  · simp [hn01]
  · by_cases hexp : T.n10 + T.n11 = 0
    · simp [hexp]
    · by_cases hunexp : T.n00 + T.n01 = 0
      · simp [hunexp]
      · field_simp

section Tjur

variable {ι : Type*} [Fintype ι]

/-- Finite-population mean $\bar{\psi} = |\iota|^{-1} \sum_{i \in \iota} \psi(i)$. -/
noncomputable def bernoulliPopMean (ψ : ι → ℝ) : ℝ :=
  (∑ i : ι, ψ i) / (Fintype.card ι : ℝ)

/-- Unapplied definitional equation for `bernoulliPopMean`. -/
theorem bernoulliPopMean_def :
    bernoulliPopMean = fun ψ : ι → ℝ ↦ (∑ i : ι, ψ i) / (Fintype.card ι : ℝ) := (rfl)

/-- Applied definitional equation for `bernoulliPopMean`. -/
theorem bernoulliPopMean_apply (ψ : ι → ℝ) :
    bernoulliPopMean ψ = (∑ i : ι, ψ i) / (Fintype.card ι : ℝ) := (rfl)

/-- Finite-population variance $|\iota|^{-1} \sum_{i \in \iota} (\psi(i) - \bar{\psi})^2$. -/
noncomputable def bernoulliPopVariance (ψ : ι → ℝ) : ℝ :=
  (∑ i : ι, (ψ i - bernoulliPopMean ψ) ^ 2) / (Fintype.card ι : ℝ)

/-- Unapplied definitional equation for `bernoulliPopVariance`. -/
theorem bernoulliPopVariance_def :
    bernoulliPopVariance = fun ψ : ι → ℝ ↦
      (∑ i : ι, (ψ i - bernoulliPopMean ψ) ^ 2) / (Fintype.card ι : ℝ) := (rfl)

/-- Applied definitional equation for `bernoulliPopVariance`. -/
theorem bernoulliPopVariance_apply (ψ : ι → ℝ) :
    bernoulliPopVariance ψ =
      (∑ i : ι, (ψ i - (∑ j : ι, ψ j) / (Fintype.card ι : ℝ)) ^ 2) /
        (Fintype.card ι : ℝ) := (rfl)

/-- Non-negativity of `bernoulliPopMean` for non-negative functions. -/
theorem bernoulliPopMean_nonneg (ψ : ι → ℝ) (h0 : ∀ i, 0 ≤ ψ i) :
    0 ≤ bernoulliPopMean ψ := by
  simp only [bernoulliPopMean_apply]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i) (Nat.cast_nonneg _)

/-- Upper bound `bernoulliPopMean ψ ≤ 1` when `ψ i ≤ 1` for all `i`. -/
theorem bernoulliPopMean_le_one (ψ : ι → ℝ) (h1 : ∀ i, ψ i ≤ 1) :
    bernoulliPopMean ψ ≤ 1 := by
  simp only [bernoulliPopMean_apply]
  have hsum : ∑ i : ι, ψ i ≤ (Fintype.card ι : ℝ) := by
    calc ∑ i : ι, ψ i ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ h1 i
    _ = (Fintype.card ι : ℝ) := by simp
  exact div_le_one_of_le₀ hsum (Nat.cast_nonneg _)

/-- Non-negativity of the finite-population variance. -/
theorem bernoulliPopVariance_nonneg (ψ : ι → ℝ) :
    0 ≤ bernoulliPopVariance ψ := by
  simp only [bernoulliPopVariance_apply]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Total Bernoulli variance decomposition (Tjur 2009): for any nonempty finite population,
$\bar{\psi}(1 - \bar{\psi}) = |\iota|^{-1} \sum_{i} \psi(i)(1 - \psi(i)) + \mathrm{Var}(\psi)$. -/
theorem bernoulliTotalVariance_eq_within_add_between [Nonempty ι] (ψ : ι → ℝ) :
    bernoulliPopMean ψ * (1 - bernoulliPopMean ψ) =
      bernoulliPopMean (fun i ↦ ψ i * (1 - ψ i)) + bernoulliPopVariance ψ := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [bernoulliPopMean_apply, bernoulliPopVariance_apply]
  set S : ℝ := ∑ i : ι, ψ i
  set Q : ℝ := ∑ i : ι, ψ i ^ 2
  set N : ℝ := (Fintype.card ι : ℝ)
  have hwithin : ∑ i : ι, ψ i * (1 - ψ i) = S - Q := by
    have h1 : ∀ i : ι, ψ i * (1 - ψ i) = ψ i - ψ i ^ 2 := fun i ↦ by ring
    simp_rw [h1, Finset.sum_sub_distrib, S, Q]
  have hbetween :
      ∑ i : ι, (ψ i - S / N) ^ 2 = Q - 2 * (S / N) * S + N * (S / N) ^ 2 := by
    have h2 : ∀ i : ι, (ψ i - S / N) ^ 2 = ψ i ^ 2 - 2 * (S / N) * ψ i + (S / N) ^ 2 :=
      fun i ↦ by ring
    simp_rw [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [S, Q, N]
  rw [hwithin, hbetween]
  field_simp
  ring

/-- Tjur's coefficient of discrimination (Tjur 2009) $D = \mathrm{Var}(\psi) / (\bar{\psi}(1 -
\bar{\psi}))$, measuring the proportion of total Bernoulli variance explained by the
subject-specific event probabilities $\psi(i)$. -/
noncomputable def coefficientOfDiscrimination (ψ : ι → ℝ) : ℝ :=
  bernoulliPopVariance ψ / (bernoulliPopMean ψ * (1 - bernoulliPopMean ψ))

/-- Unapplied definitional equation for `coefficientOfDiscrimination`. -/
theorem coefficientOfDiscrimination_def :
    coefficientOfDiscrimination = fun ψ : ι → ℝ ↦
      bernoulliPopVariance ψ / (bernoulliPopMean ψ * (1 - bernoulliPopMean ψ)) := (rfl)

/-- Applied definitional equation for `coefficientOfDiscrimination`. -/
theorem coefficientOfDiscrimination_apply (ψ : ι → ℝ) :
    coefficientOfDiscrimination ψ =
      ((∑ i : ι, (ψ i - (∑ j : ι, ψ j) / (Fintype.card ι : ℝ)) ^ 2) /
        (Fintype.card ι : ℝ)) /
        (((∑ i : ι, ψ i) / (Fintype.card ι : ℝ)) *
          (1 - (∑ i : ι, ψ i) / (Fintype.card ι : ℝ))) := (rfl)

/-- Non-negativity of Tjur's coefficient of discrimination for probabilities in $[0, 1]$. -/
theorem coefficientOfDiscrimination_nonneg (ψ : ι → ℝ)
    (h0 : ∀ i, 0 ≤ ψ i) (h1 : ∀ i, ψ i ≤ 1) :
    0 ≤ coefficientOfDiscrimination ψ := by
  rw [coefficientOfDiscrimination_def]
  have hm0 := bernoulliPopMean_nonneg ψ h0
  have hm1 := bernoulliPopMean_le_one ψ h1
  exact div_nonneg (bernoulliPopVariance_nonneg ψ) (mul_nonneg hm0 (sub_nonneg.mpr hm1))

/-- Upper bound `coefficientOfDiscrimination ψ ≤ 1` for probabilities in $[0, 1]$. -/
theorem coefficientOfDiscrimination_le_one (ψ : ι → ℝ)
    (h0 : ∀ i, 0 ≤ ψ i) (h1 : ∀ i, ψ i ≤ 1) :
    coefficientOfDiscrimination ψ ≤ 1 := by
  by_cases hne : Nonempty ι
  · rw [coefficientOfDiscrimination_def]
    have hm0 := bernoulliPopMean_nonneg ψ h0
    have hm1 := bernoulliPopMean_le_one ψ h1
    have hdenom : 0 ≤ bernoulliPopMean ψ * (1 - bernoulliPopMean ψ) :=
      mul_nonneg hm0 (sub_nonneg.mpr hm1)
    have hwithin : 0 ≤ bernoulliPopMean (fun i ↦ ψ i * (1 - ψ i)) :=
      bernoulliPopMean_nonneg _ fun i ↦ mul_nonneg (h0 i) (sub_nonneg.mpr (h1 i))
    have hle : bernoulliPopVariance ψ ≤ bernoulliPopMean ψ * (1 - bernoulliPopMean ψ) := by
      linarith [bernoulliTotalVariance_eq_within_add_between ψ]
    exact div_le_one_of_le₀ hle hdenom
  · rw [not_nonempty_iff] at hne
    simp [coefficientOfDiscrimination_apply]

/-- Tjur's coefficient of discrimination vanishes if and only if $\psi$ is constant equal to its
population mean, whenever $0 < \bar{\psi} < 1$. -/
theorem coefficientOfDiscrimination_eq_zero_iff (ψ : ι → ℝ)
    (hmean0 : 0 < bernoulliPopMean ψ) (hmean1 : bernoulliPopMean ψ < 1) :
    coefficientOfDiscrimination ψ = 0 ↔ ∀ i, ψ i = bernoulliPopMean ψ := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [bernoulliPopMean_apply] at hmean0
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdenom : bernoulliPopMean ψ * (1 - bernoulliPopMean ψ) ≠ 0 :=
    mul_ne_zero (ne_of_gt hmean0) (sub_ne_zero.mpr (ne_of_gt hmean1))
  rw [coefficientOfDiscrimination_def, div_eq_zero_iff, or_iff_left hdenom,
    bernoulliPopVariance_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))
  · intro h i _
    rw [h i, sub_self, sq, mul_zero]

end Tjur

/-- Existence of a strictly positive $2 \times 2$ contingency table with relative risk and odds
ratio both strictly greater than $1$. -/
theorem exists_contingencyTable_nontrivial :
    ∃ T : ContingencyTable,
      0 < T.n01 ∧ 0 < T.n11 ∧ 0 < T.n00 ∧ 0 < T.n10 ∧
      1 < relativeRisk T ∧ 1 < oddsRatio T := by
  refine ⟨⟨1, 3, 3, 1⟩, ?_⟩
  simp only [relativeRisk_apply, oddsRatio_apply]
  norm_num

/-- Existence of a finite population with probabilities in $[0, 1]$ whose Tjur coefficient of
discrimination lies strictly between $0$ and $1$. -/
theorem exists_coefficientOfDiscrimination_nontrivial :
    ∃ (ι : Type) (_ : Fintype ι) (ψ : ι → ℝ),
      (∀ i, 0 ≤ ψ i ∧ ψ i ≤ 1) ∧
      0 < coefficientOfDiscrimination ψ ∧
      coefficientOfDiscrimination ψ < 1 := by
  refine ⟨Bool, inferInstance, fun b ↦ if b then 3 / 4 else 1 / 4, ?_, ?_, ?_⟩
  · intro b
    cases b <;> norm_num
  · simp only [coefficientOfDiscrimination_apply, Fintype.card_bool, Fintype.sum_bool]
    norm_num
  · simp only [coefficientOfDiscrimination_apply, Fintype.card_bool, Fintype.sum_bool]
    norm_num

end Statistics
