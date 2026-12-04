module

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.Probability.Decision.NeymanPearson

import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Hypothesis-Testing Trade-Off Functions, Duality, and Hockey-Stick Representation

This module develops the Blackwell / Dong–Roth–Su hypothesis-testing trade-off function
`ProbabilityTheory.tradeOff` for pairs of probability measures `(P₀, P₁)` on an arbitrary
measurable space:

1. **Definition, bounds, and Neyman–Pearson attainment**:
   `ProbabilityTheory.tradeOff`, `ProbabilityTheory.tradeOff_def`,
   `ProbabilityTheory.tradeOff_mem_Icc`, `ProbabilityTheory.tradeOff_le_one_sub`,
   `ProbabilityTheory.tradeOff_self`, `ProbabilityTheory.tradeOff_zero_eq_one_sub`,
   `ProbabilityTheory.tradeOff_one`, `ProbabilityTheory.exists_testPower_eq_tradeOff`, and
   `ProbabilityTheory.tradeOff_eq_one_sub_testPower_npTest`.
2. **Convexity, monotonicity, and continuity**:
   `ProbabilityTheory.antitoneOn_tradeOff`, `ProbabilityTheory.convexOn_tradeOff`,
   `ProbabilityTheory.continuousOn_tradeOff`, and `ProbabilityTheory.tradeOff_sub_le_sub`.
3. **Symmetry / Galois inversion duality**:
   `ProbabilityTheory.tradeOff_le_iff_tradeOff_swap_le`,
   `ProbabilityTheory.tradeOff_swap_eq_sInf`, `ProbabilityTheory.tradeOff_comp_tradeOff_swap_le`,
   and `ProbabilityTheory.IsSymmetricTradeOff`.
4. **Total-variation, data-processing, and hockey-stick integral bridges**:
   `ProbabilityTheory.one_sub_half_tvDist_eq_iInf_add_tradeOff`,
   `ProbabilityTheory.tvDist_eq_two_mul_sSup_sub_tradeOff`,
   `ProbabilityTheory.tradeOff_le_tradeOff_comp`, `ProbabilityTheory.tradeOff_le_tradeOff_map`,
   `ProbabilityTheory.hockeyStickDiv`, `ProbabilityTheory.hockeyStickDiv_eq_fDiv`, and
   `ProbabilityTheory.hockeyStickDiv_eq_integral_npTest`.
5. **Non-vacuity and concrete witnesses on `Bool`**:
   `ProbabilityTheory.tradeOff_dirac_bernoulli_half` and
   `ProbabilityTheory.tradeOff_bernoulli_half_dirac`.

## Main declarations

- `ProbabilityTheory.tradeOff`: the hypothesis-testing trade-off function
  $T(P_0, P_1)(\alpha) = \inf \{1 - \beta_\varphi(P_1) : \varphi \text{ randomized test},\;
  \beta_\varphi(P_0) \le \alpha\}$.
- `ProbabilityTheory.IsSymmetricTradeOff`: self-inverse symmetry predicate for trade-off pairs
  (`tradeOff P₀ P₁ = tradeOff P₁ P₀`).
- `ProbabilityTheory.hockeyStickDiv`: the hockey-stick divergence
  $E_k(P_1 \Vert P_0) = \int \max(p_1 - k p_0, 0)\,d(P_0 + P_1)$.
- `ProbabilityTheory.antitoneOn_tradeOff`, `ProbabilityTheory.convexOn_tradeOff`,
  `ProbabilityTheory.continuousOn_tradeOff`,
  `ProbabilityTheory.tradeOff_le_iff_tradeOff_swap_le`,
  `ProbabilityTheory.tvDist_eq_two_mul_sSup_sub_tradeOff`,
  `ProbabilityTheory.tradeOff_le_tradeOff_comp`, `ProbabilityTheory.hockeyStickDiv_eq_fDiv`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Definition and basic properties of the hypothesis-testing trade-off function -/

section Definition

variable {X : Type*} [MeasurableSpace X]

/-- The Blackwell / Dong–Roth–Su hypothesis-testing **trade-off function** of `(P₀, P₁)` at
Type I significance level `α : ℝ`: the minimum Type II error probability `1 - β_φ(P₁)` over all
randomized tests `φ : X → [0, 1]` satisfying `β_φ(P₀) ≤ α`. -/
noncomputable def tradeOff (P₀ P₁ : Measure X) (α : ℝ) : ℝ :=
  sInf ((fun φ ↦ 1 - testPower φ P₁) '' {φ | IsRandomizedTest φ ∧ testPower φ P₀ ≤ α})

/-- Definitional unfolding of `ProbabilityTheory.tradeOff`. -/
lemma tradeOff_def (P₀ P₁ : Measure X) (α : ℝ) :
    tradeOff P₀ P₁ α =
      sInf ((fun φ ↦ 1 - testPower φ P₁) '' {φ | IsRandomizedTest φ ∧ testPower φ P₀ ≤ α}) :=
  rfl

/-- Symmetry predicate for a binary experiment `(P₀, P₁)`: `tradeOff P₀ P₁ = tradeOff P₁ P₀`. -/
def IsSymmetricTradeOff (P₀ P₁ : Measure X) : Prop :=
  tradeOff P₀ P₁ = tradeOff P₁ P₀

/-- Definitional unfolding of `ProbabilityTheory.IsSymmetricTradeOff`. -/
lemma isSymmetricTradeOff_def (P₀ P₁ : Measure X) :
    IsSymmetricTradeOff P₀ P₁ = (tradeOff P₀ P₁ = tradeOff P₁ P₀) := rfl

/-- Characterization of `ProbabilityTheory.IsSymmetricTradeOff`. -/
@[simp, grind =] lemma isSymmetricTradeOff_iff {P₀ P₁ : Measure X} :
    IsSymmetricTradeOff P₀ P₁ ↔ tradeOff P₀ P₁ = tradeOff P₁ P₀ := Iff.rfl

/-- `IsSymmetricTradeOff` is symmetric in the two measures. -/
@[symm] lemma IsSymmetricTradeOff.symm {P₀ P₁ : Measure X} (h : IsSymmetricTradeOff P₀ P₁) :
    IsSymmetricTradeOff P₁ P₀ := Eq.symm h

/-- Every pair `(P, P)` has symmetric trade-off function. -/
lemma isSymmetricTradeOff_self (P : Measure X) : IsSymmetricTradeOff P P := rfl

variable (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]

omit [IsProbabilityMeasure P₀] in
private lemma bddBelow_tradeOff_set (α : ℝ) :
    BddBelow ((fun φ ↦ 1 - testPower φ P₁) ''
      {φ | IsRandomizedTest φ ∧ testPower φ P₀ ≤ α}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨φ, ⟨hφ, -⟩, rfl⟩
  exact sub_nonneg.mpr (hφ.testPower_le_one P₁)

omit [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] in
private lemma tradeOff_set_nonempty {α : ℝ} (hα : 0 ≤ α) :
    ((fun φ ↦ 1 - testPower φ P₁) ''
      {φ | IsRandomizedTest φ ∧ testPower φ P₀ ≤ α}).Nonempty := by
  refine ⟨1 - testPower (0 : X → ℝ) P₁, (0 : X → ℝ), ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩,
    ?_⟩, rfl⟩
  simpa [testPower_zero_left] using hα

omit [IsProbabilityMeasure P₀] in
/-- Any randomized test with Type I size at most `α` has Type II error at least
`tradeOff P₀ P₁ α`. -/
lemma tradeOff_le_one_sub_testPower {α : ℝ} {φ : X → ℝ} (hφ : IsRandomizedTest φ)
    (hα : testPower φ P₀ ≤ α) :
    tradeOff P₀ P₁ α ≤ 1 - testPower φ P₁ :=
  csInf_le (bddBelow_tradeOff_set P₀ P₁ α) ⟨φ, ⟨hφ, hα⟩, rfl⟩

omit [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] in
/-- `tradeOff P₀ P₁` vanishes for negative `α` (empty feasible test set). -/
lemma tradeOff_of_neg {α : ℝ} (hα : α < 0) : tradeOff P₀ P₁ α = 0 := by
  have hempty : ((fun φ ↦ 1 - testPower φ P₁) ''
      {φ | IsRandomizedTest φ ∧ testPower φ P₀ ≤ α}) = ∅ := by
    rw [image_eq_empty, eq_empty_iff_forall_notMem]
    rintro φ ⟨hφ, hle⟩
    exact hα.not_ge ((hφ.testPower_nonneg P₀).trans hle)
  rw [tradeOff_def, hempty, Real.sInf_empty]

omit [IsProbabilityMeasure P₀] in
/-- For every `α : ℝ`, `tradeOff P₀ P₁ α` lies in `[0, 1]`. -/
lemma tradeOff_mem_Icc (α : ℝ) : tradeOff P₀ P₁ α ∈ Icc (0 : ℝ) 1 := by
  rcases lt_or_ge α 0 with hα | hα
  · rw [tradeOff_of_neg P₀ P₁ hα]
    exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨le_csInf (tradeOff_set_nonempty P₀ P₁ hα) ?_, ?_⟩
    · rintro _ ⟨φ, ⟨hφ, -⟩, rfl⟩
      exact sub_nonneg.mpr (hφ.testPower_le_one P₁)
    · have h0 := tradeOff_le_one_sub_testPower P₀ P₁
        (isRandomizedTest_const ⟨le_rfl, zero_le_one⟩)
        (by simpa [testPower_const] using hα)
      simpa [testPower_const] using h0

omit [IsProbabilityMeasure P₀] in
/-- For every `α : ℝ`, `0 ≤ tradeOff P₀ P₁ α`. -/
lemma tradeOff_nonneg (α : ℝ) : 0 ≤ tradeOff P₀ P₁ α := (tradeOff_mem_Icc P₀ P₁ α).1

omit [IsProbabilityMeasure P₀] in
/-- For every `α : ℝ`, `tradeOff P₀ P₁ α ≤ 1`. -/
lemma tradeOff_le_one (α : ℝ) : tradeOff P₀ P₁ α ≤ 1 := (tradeOff_mem_Icc P₀ P₁ α).2

/-- **No-information upper bound**: `tradeOff P₀ P₁ α ≤ 1 - α` for every `α ∈ [0, 1]`, attained by
the constant randomized test `φ ≡ α`. -/
theorem tradeOff_le_one_sub {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff P₀ P₁ α ≤ 1 - α := by
  have hle := tradeOff_le_one_sub_testPower P₀ P₁ (isRandomizedTest_const hα)
    (by rw [testPower_const, probReal_univ, mul_one])
  rwa [testPower_const, probReal_univ, mul_one] at hle

/-- At `α ≥ 1`, `tradeOff P₀ P₁ α = 0`, attained by the identically-one test. -/
@[simp] theorem tradeOff_of_one_le {α : ℝ} (hα : 1 ≤ α) : tradeOff P₀ P₁ α = 0 := by
  refine le_antisymm ?_ (tradeOff_nonneg P₀ P₁ α)
  have hle := tradeOff_le_one_sub_testPower P₀ P₁
    (isRandomizedTest_const ⟨zero_le_one, le_rfl⟩)
    (by simpa [testPower_const, probReal_univ] using hα)
  simpa [testPower_const, probReal_univ] using hle

/-- At `α = 1`, `tradeOff P₀ P₁ 1 = 0`. -/
theorem tradeOff_one : tradeOff P₀ P₁ 1 = 0 :=
  tradeOff_of_one_le P₀ P₁ le_rfl

/-- Testing `P` against itself yields `tradeOff P P α = 1 - α` for `α ∈ [0, 1]`. -/
@[simp] theorem tradeOff_self (P : Measure X) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) : tradeOff P P α = 1 - α := by
  refine le_antisymm (tradeOff_le_one_sub P P hα) (le_csInf (tradeOff_set_nonempty P P hα.1) ?_)
  rintro _ ⟨φ, ⟨-, hle⟩, rfl⟩
  linarith

end Definition

/-! ### Neyman–Pearson attainment, convexity, monotonicity, and continuity -/

section NeymanPearsonAndRegularity

variable {X : Type*} [MeasurableSpace X]
variable (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]

omit [IsProbabilityMeasure P₀] in
/-- **Neyman–Pearson attainment of `tradeOff`**: every most powerful test `φStar` at level
`α` attains `tradeOff P₀ P₁ α = 1 - testPower φStar P₁`. -/
theorem tradeOff_eq_one_sub_of_isMostPowerfulTest {α : ℝ} {φStar : X → ℝ}
    (hmp : IsMostPowerfulTest P₀ P₁ α φStar) :
    tradeOff P₀ P₁ α = 1 - testPower φStar P₁ := by
  rw [isMostPowerfulTest_iff] at hmp
  refine le_antisymm (tradeOff_le_one_sub_testPower P₀ P₁ hmp.1 hmp.2.1) ?_
  have hne : {φ | IsRandomizedTest φ ∧ testPower φ P₀ ≤ α}.Nonempty :=
    ⟨φStar, hmp.1, hmp.2.1⟩
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨φ, ⟨hφ, hle⟩, rfl⟩
  exact sub_le_sub_left (hmp.2.2 φ hφ hle) 1

/-- For every `α ∈ [0, 1]`, there exists a randomized test `φStar` with exact Type I size `α`
and Type II error equal to `tradeOff P₀ P₁ α`. -/
theorem exists_testPower_eq_tradeOff {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ φStar : X → ℝ, IsRandomizedTest φStar ∧ testPower φStar P₀ = α ∧
      1 - testPower φStar P₁ = tradeOff P₀ P₁ α := by
  obtain ⟨φStar, hmp, hP₀⟩ := exists_isMostPowerfulTest_and_testPower_eq P₀ P₁ hα
  have hmp' := (isMostPowerfulTest_iff.mp hmp)
  exact ⟨φStar, hmp'.1, hP₀, (tradeOff_eq_one_sub_of_isMostPowerfulTest P₀ P₁ hmp).symm⟩

/-- For every `α ∈ (0, 1)`, the quantile-calibrated Neyman–Pearson test attains
`tradeOff P₀ P₁ α`. -/
theorem tradeOff_eq_one_sub_testPower_npTest {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    tradeOff P₀ P₁ α = 1 - testPower
      (npTest P₀ P₁ (npQuantileThreshold P₀ P₁ α) (npQuantileWeight P₀ P₁ α)) P₁ :=
  tradeOff_eq_one_sub_of_isMostPowerfulTest P₀ P₁ (isMostPowerfulTest_npTest_npQuantile P₀ P₁ hα)

/-- At `α = 0`, `tradeOff P₀ P₁ 0` is attained by `npSingularTest P₀ P₁` and equals
`1 - P₁.real {x | (P₀.rnDeriv (P₀ + P₁) x).toReal = 0 ∧`
`0 < (P₁.rnDeriv (P₀ + P₁) x).toReal}`. -/
theorem tradeOff_zero_eq_one_sub :
    tradeOff P₀ P₁ 0 = 1 - testPower (npSingularTest P₀ P₁) P₁ :=
  tradeOff_eq_one_sub_of_isMostPowerfulTest P₀ P₁ (isMostPowerfulTest_npSingularTest P₀ P₁)

omit [IsProbabilityMeasure P₀] in
/-- `tradeOff P₀ P₁` is nonincreasing on `[0, ∞)`. -/
theorem antitoneOn_tradeOff : AntitoneOn (tradeOff P₀ P₁) (Ici (0 : ℝ)) := by
  intro α hα α₂ _ hle
  refine csInf_le_csInf (bddBelow_tradeOff_set P₀ P₁ α₂) (tradeOff_set_nonempty P₀ P₁ hα) ?_
  rintro _ ⟨φ, ⟨hφ, h1⟩, rfl⟩
  exact ⟨φ, ⟨hφ, h1.trans hle⟩, rfl⟩

omit [IsProbabilityMeasure P₀] in
/-- `tradeOff P₀ P₁` is nonincreasing on `[0, 1]`. -/
lemma antitoneOn_tradeOff_Icc : AntitoneOn (tradeOff P₀ P₁) (Icc (0 : ℝ) 1) :=
  (antitoneOn_tradeOff P₀ P₁).mono Icc_subset_Ici_self

/-- **Convexity of the trade-off function**: `tradeOff P₀ P₁` is convex on `[0, ∞)`. -/
theorem convexOn_tradeOff : ConvexOn ℝ (Ici (0 : ℝ)) (tradeOff P₀ P₁) := by
  refine ⟨convex_Ici 0, fun α₁ hα₁ α₂ hα₂ a b ha hb hab ↦ ?_⟩
  have hle_sum : ∀ {φ₁ φ₂ : X → ℝ}, IsRandomizedTest φ₁ → testPower φ₁ P₀ ≤ α₁ →
      IsRandomizedTest φ₂ → testPower φ₂ P₀ ≤ α₂ →
      tradeOff P₀ P₁ (a * α₁ + b * α₂) ≤
        a * (1 - testPower φ₁ P₁) + b * (1 - testPower φ₂ P₁) := by
    intro φ₁ φ₂ hφ₁ hle₁ hφ₂ hle₂
    let φ : X → ℝ := fun x ↦ a * φ₁ x + b * φ₂ x
    have hφ_rand : IsRandomizedTest φ := by
      rw [isRandomizedTest_iff]
      refine ⟨(hφ₁.measurable.const_mul a).add (hφ₂.measurable.const_mul b), fun x ↦ ⟨?_, ?_⟩⟩
      · exact add_nonneg (mul_nonneg ha (hφ₁.nonneg x)) (mul_nonneg hb (hφ₂.nonneg x))
      · calc a * φ₁ x + b * φ₂ x ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hφ₁.le_one x) ha)
              (mul_le_mul_of_nonneg_left (hφ₂.le_one x) hb)
          _ = 1 := by linarith
    have hlin (μ : Measure X) [IsProbabilityMeasure μ] :
        testPower φ μ = a * testPower φ₁ μ + b * testPower φ₂ μ := by
      simp only [testPower_def, φ]
      rw [integral_add ((hφ₁.integrable μ).const_mul a) ((hφ₂.integrable μ).const_mul b),
        integral_const_mul, integral_const_mul]
    have hφ_P₀ : testPower φ P₀ ≤ a * α₁ + b * α₂ := by
      rw [hlin P₀]
      exact add_le_add (mul_le_mul_of_nonneg_left hle₁ ha) (mul_le_mul_of_nonneg_left hle₂ hb)
    have hinf := tradeOff_le_one_sub_testPower P₀ P₁ hφ_rand hφ_P₀
    rw [hlin P₁] at hinf
    linarith
  have h1 : ∀ c₂ ∈ (fun φ ↦ 1 - testPower φ P₁) ''
      {φ | IsRandomizedTest φ ∧ testPower φ P₀ ≤ α₂},
      tradeOff P₀ P₁ (a * α₁ + b * α₂) - b * c₂ ≤ a * tradeOff P₀ P₁ α₁ := by
    rintro _ ⟨φ₂, ⟨hφ₂, hle₂⟩, rfl⟩
    have hlow : ∀ c₁ ∈ (fun φ ↦ 1 - testPower φ P₁) ''
        {φ | IsRandomizedTest φ ∧ testPower φ P₀ ≤ α₁},
        (tradeOff P₀ P₁ (a * α₁ + b * α₂) - b * (1 - testPower φ₂ P₁)) ≤ a * c₁ := by
      rintro _ ⟨φ₁, ⟨hφ₁, hle₁⟩, rfl⟩
      linarith [hle_sum hφ₁ hle₁ hφ₂ hle₂]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · obtain ⟨φ₁, hφ₁, hle₁⟩ : ∃ φ₁, IsRandomizedTest φ₁ ∧ testPower φ₁ P₀ ≤ α₁ :=
        ⟨0, isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simpa using hα₁⟩
      linarith [hlow (1 - testPower φ₁ P₁) ⟨φ₁, ⟨hφ₁, hle₁⟩, rfl⟩]
    · have hinf₁ : (tradeOff P₀ P₁ (a * α₁ + b * α₂) - b * (1 - testPower φ₂ P₁)) / a ≤
          tradeOff P₀ P₁ α₁ :=
        le_csInf (tradeOff_set_nonempty P₀ P₁ hα₁) fun c₁ hc₁ ↦
          (div_le_iff₀' ha_pos).mpr (hlow c₁ hc₁)
      exact (div_le_iff₀' ha_pos).mp hinf₁
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · obtain ⟨φ₂, hφ₂, hle₂⟩ : ∃ φ₂, IsRandomizedTest φ₂ ∧ testPower φ₂ P₀ ≤ α₂ :=
      ⟨0, isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simpa using hα₂⟩
    have := h1 (1 - testPower φ₂ P₁) ⟨φ₂, ⟨hφ₂, hle₂⟩, rfl⟩
    simpa [smul_eq_mul] using this
  · have hinf₂ : (tradeOff P₀ P₁ (a * α₁ + b * α₂) - a * tradeOff P₀ P₁ α₁) / b ≤
        tradeOff P₀ P₁ α₂ :=
      le_csInf (tradeOff_set_nonempty P₀ P₁ hα₂) fun c₂ hc₂ ↦
        (div_le_iff₀' hb_pos).mpr (by linarith [h1 c₂ hc₂])
    have := (div_le_iff₀' hb_pos).mp hinf₂
    simp only [smul_eq_mul]
    linarith

/-- Convexity on `[0, 1]` specialized from `convexOn_tradeOff`. -/
lemma convexOn_tradeOff_Icc : ConvexOn ℝ (Icc (0 : ℝ) 1) (tradeOff P₀ P₁) :=
  (convexOn_tradeOff P₀ P₁).subset Icc_subset_Ici_self (convex_Icc 0 1)

/-- Convexity on `[0, 1]` with `tradeOff P₀ P₁ 1 = 0` yields the chord lower bound
`((β - α) / (1 - α)) * tradeOff P₀ P₁ α ≤ tradeOff P₀ P₁ α - tradeOff P₀ P₁ β`
for `0 ≤ α ≤ β ≤ 1` with `α < 1`. -/
lemma tradeOff_sub_le_sub {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hα1 : α < 1) :
    ((β - α) / (1 - α)) * tradeOff P₀ P₁ α ≤ tradeOff P₀ P₁ α - tradeOff P₀ P₁ β := by
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  set t : ℝ := (β - α) / (1 - α)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hαβ) h1m.le
  have ht1 : t ≤ 1 := (div_le_one h1m).mpr (by linarith)
  have hconv := (convexOn_tradeOff P₀ P₁).2 hα0 zero_le_one
    (sub_nonneg.mpr ht1) ht0 (by ring : (1 - t) + t = 1)
  have hpt : (1 - t) • α + t • (1 : ℝ) = β := by
    simp only [smul_eq_mul, t]; field_simp [h1m.ne']; ring
  rw [hpt, tradeOff_one, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hconv
  have hexp : (1 - t) * tradeOff P₀ P₁ α = tradeOff P₀ P₁ α - t * tradeOff P₀ P₁ α := by ring
  linarith [hconv, hexp]

private lemma tendsto_tradeOff_nhdsGT_zero :
    Tendsto (tradeOff P₀ P₁) (𝓝[>] 0) (𝓝 (tradeOff P₀ P₁ 0)) := by
  have hmono : AntitoneOn (tradeOff P₀ P₁) (Ioo 0 1) :=
    (antitoneOn_tradeOff P₀ P₁).mono fun _ h ↦ h.1.le
  have htend := hmono.tendsto_nhdsWithin_Ioo_right ⟨1 / 2, by norm_num, by norm_num⟩
    ⟨1, by rintro _ ⟨x, -, rfl⟩; exact tradeOff_le_one P₀ P₁ x⟩
  set L : ℝ := sSup (tradeOff P₀ P₁ '' Ioo 0 1)
  suffices hL : L = tradeOff P₀ P₁ 0 by rwa [← hL]
  refine le_antisymm (csSup_le (Nonempty.image _ ⟨1 / 2, by norm_num, by norm_num⟩) ?_) ?_
  · rintro _ ⟨δ, hδ, rfl⟩
    exact antitoneOn_tradeOff P₀ P₁ le_rfl hδ.1.le hδ.1.le
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    have hac0 : P₀ ≪ P₀ + P₁ := Measure.AbsolutelyContinuous.rfl.add_right P₁
    have hac1 : P₁ ≪ P₀ + P₁ := by
      rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P₀
    let p₀ : X → ℝ := fun x ↦ (P₀.rnDeriv (P₀ + P₁) x).toReal
    let p₁ : X → ℝ := fun x ↦ (P₁.rnDeriv (P₀ + P₁) x).toReal
    have hp₀_meas : Measurable p₀ := (Measure.measurable_rnDeriv P₀ (P₀ + P₁)).ennreal_toReal
    have hp₁_meas : Measurable p₁ := (Measure.measurable_rnDeriv P₁ (P₀ + P₁)).ennreal_toReal
    have hp₁_int : Integrable p₁ (P₀ + P₁) := Measure.integrable_toReal_rnDeriv
    let A : ℕ → Set X := fun n ↦ {x | 0 < p₀ x ∧ p₁ x ≤ (n : ℝ) * p₀ x}
    have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
      (measurableSet_lt measurable_const hp₀_meas).inter
        (measurableSet_le hp₁_meas (measurable_const.mul hp₀_meas))
    have hA_mono : Monotone A := fun m n hmn x hx ↦ ⟨hx.1, hx.2.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hx.1.le)⟩
    let posSet : Set X := {x | 0 < p₀ x}
    have hpos_meas : MeasurableSet posSet := measurableSet_lt measurable_const hp₀_meas
    have hA_union : (⋃ n : ℕ, A n) = posSet := by
      ext x
      simp only [mem_iUnion, mem_ofPred_eq, A, posSet]
      refine ⟨fun ⟨_, hx0, _⟩ ↦ hx0, fun hx0 ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (p₁ x / p₀ x)
      exact ⟨n, hx0, (div_le_iff₀ hx0).mp hn⟩
    have hconv : Tendsto (fun n : ℕ ↦ ∫ x in A n, p₁ x ∂(P₀ + P₁)) atTop
        (𝓝 (∫ x in posSet, p₁ x ∂(P₀ + P₁))) := by
      rw [← hA_union]
      exact tendsto_setIntegral_of_monotone hA_meas hA_mono hp₁_int.integrableOn
    obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp hconv (ε / 2) hε2).exists
    have hdiff_eq : ∫ x in posSet \ A N, p₁ x ∂(P₀ + P₁) =
        (∫ x in posSet, p₁ x ∂(P₀ + P₁)) - ∫ x in A N, p₁ x ∂(P₀ + P₁) := by
      have hsub : A N ⊆ posSet := fun _ hx ↦ hx.1
      rw [setIntegral_sdiff (hA_meas N) hp₁_int.integrableOn hsub]
    have htail : ∫ x in posSet \ A N, p₁ x ∂(P₀ + P₁) < ε / 2 := by
      rw [hdiff_eq]
      have hd := Real.dist_eq (∫ x in A N, p₁ x ∂(P₀ + P₁)) (∫ x in posSet, p₁ x ∂(P₀ + P₁))
      rw [abs_sub_comm] at hd
      exact (abs_lt.mp (hd ▸ hN)).2
    let n₀ : ℕ := max N 1
    have hn₀_pos : (0 : ℝ) < n₀ := by positivity
    let δ : ℝ := min (1 / 2) ((ε / 2) / (n₀ : ℝ))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε2 hn₀_pos)
    have hδ_mem : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδ_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
    have hδ_le_L : tradeOff P₀ P₁ δ ≤ L := le_csSup
      ⟨1, by rintro _ ⟨x, -, rfl⟩; exact tradeOff_le_one P₀ P₁ x⟩ ⟨δ, hδ_mem, rfl⟩
    obtain ⟨φ', hφ'_rand, hφ'_P₀_eq, hφ'_P₁⟩ :=
      exists_testPower_eq_tradeOff P₀ P₁ ⟨hδ_pos.le, hδ_mem.2.le⟩
    have hφ'_P₀ : testPower φ' P₀ ≤ δ := hφ'_P₀_eq.le
    let ψ : X → ℝ := fun x ↦ if p₀ x = 0 then φ' x else 0
    have hψ_rand : IsRandomizedTest ψ := by
      rw [isRandomizedTest_iff]
      refine ⟨Measurable.ite (measurableSet_eq_fun hp₀_meas measurable_const)
        hφ'_rand.measurable measurable_const, fun x ↦ ?_⟩
      dsimp only [ψ]; split_ifs
      · exact hφ'_rand.mem_Icc x
      · exact ⟨le_rfl, zero_le_one⟩
    have hp₀_pos_ae : ∀ᵐ x ∂P₀, 0 < p₀ x := by
      filter_upwards [Measure.rnDeriv_pos hac0, hac0.ae_le (P₀.rnDeriv_lt_top (P₀ + P₁))]
        with x hx0 hxt
      exact ENNReal.toReal_pos hx0.ne' hxt.ne
    have hψ_P₀ : testPower ψ P₀ ≤ 0 := by
      have h0 : testPower ψ P₀ = 0 := by
        rw [testPower_def]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hp₀_pos_ae] with x hx
        simp [ψ, hx.ne']
      exact h0.le
    have hT0 : tradeOff P₀ P₁ 0 ≤ 1 - testPower ψ P₁ :=
      tradeOff_le_one_sub_testPower P₀ P₁ hψ_rand hψ_P₀
    have hi_φ' : Integrable (fun x ↦ φ' x * p₁ x) (P₀ + P₁) :=
      ((integrable_toReal_rnDeriv_mul_iff hac1).2 (hφ'_rand.integrable P₁)).congr
        (ae_of_all _ fun _ ↦ mul_comm _ _)
    have hi_ψ : Integrable (fun x ↦ ψ x * p₁ x) (P₀ + P₁) :=
      ((integrable_toReal_rnDeriv_mul_iff hac1).2 (hψ_rand.integrable P₁)).congr
        (ae_of_all _ fun _ ↦ mul_comm _ _)
    have hgap : testPower φ' P₁ - testPower ψ P₁ =
        ∫ x in posSet, φ' x * p₁ x ∂(P₀ + P₁) := by
      rw [testPower_def, testPower_def, ← integral_toReal_rnDeriv_mul hac1,
        ← integral_toReal_rnDeriv_mul hac1]
      have heq1 : ∫ x, p₁ x * φ' x ∂(P₀ + P₁) = ∫ x, φ' x * p₁ x ∂(P₀ + P₁) :=
        integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
      have heq2 : ∫ x, p₁ x * ψ x ∂(P₀ + P₁) = ∫ x, ψ x * p₁ x ∂(P₀ + P₁) :=
        integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
      have hfn : (fun x ↦ φ' x * p₁ x - ψ x * p₁ x) =
          posSet.indicator (fun x ↦ φ' x * p₁ x) := by
        ext x
        by_cases hx : 0 < p₀ x
        · have hxm : x ∈ posSet := hx
          have hψ0 : ψ x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne'
          simp [hψ0, hxm]
        · have hx0 : p₀ x = 0 := le_antisymm (not_lt.mp hx) ENNReal.toReal_nonneg
          have hxm : x ∉ posSet := hx
          have hψ1 : ψ x = φ' x := ite_eq_left_iff.mpr fun h ↦ absurd hx0 h
          simp [hψ1, hxm]
      rw [heq1, heq2, ← integral_sub hi_φ' hi_ψ, hfn, integral_indicator hpos_meas]
    have hsplit : ∫ x in posSet, φ' x * p₁ x ∂(P₀ + P₁) =
        (∫ x in A N, φ' x * p₁ x ∂(P₀ + P₁)) +
          ∫ x in posSet \ A N, φ' x * p₁ x ∂(P₀ + P₁) := by
      have hdisj : Disjoint (A N) (posSet \ A N) := disjoint_sdiff_self_right
      have hunion : A N ∪ (posSet \ A N) = posSet := union_sdiff_cancel fun _ hx ↦ hx.1
      rw [← hunion, setIntegral_union hdisj (hpos_meas.diff (hA_meas N))
        hi_φ'.integrableOn hi_φ'.integrableOn]
      rw [Set.union_sdiff_cancel_left hdisj.inter_eq.subset]
    have hpart1 : ∫ x in A N, φ' x * p₁ x ∂(P₀ + P₁) ≤ (N : ℝ) * δ := by
      calc ∫ x in A N, φ' x * p₁ x ∂(P₀ + P₁)
          ≤ ∫ x in A N, (N : ℝ) * (φ' x * p₀ x) ∂(P₀ + P₁) := by
            refine setIntegral_mono_on (hi_φ'.integrableOn)
              ((((integrable_toReal_rnDeriv_mul_iff hac0).2 (hφ'_rand.integrable P₀)).congr
                (ae_of_all _ fun _ ↦ mul_comm _ _)).const_mul (N : ℝ)).integrableOn
              (hA_meas N) fun x hx ↦ ?_
            have h1 : φ' x * p₁ x ≤ φ' x * ((N : ℝ) * p₀ x) :=
              mul_le_mul_of_nonneg_left hx.2 (hφ'_rand.nonneg x)
            linarith
        _ = (N : ℝ) * ∫ x in A N, φ' x * p₀ x ∂(P₀ + P₁) := integral_const_mul _ _
        _ ≤ (N : ℝ) * ∫ x, φ' x * p₀ x ∂(P₀ + P₁) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
            exact setIntegral_le_integral (((integrable_toReal_rnDeriv_mul_iff hac0).2
              (hφ'_rand.integrable P₀)).congr (ae_of_all _ fun _ ↦ mul_comm _ _))
              (ae_of_all _ fun x ↦ mul_nonneg (hφ'_rand.nonneg x) ENNReal.toReal_nonneg)
        _ = (N : ℝ) * testPower φ' P₀ := by
            rw [testPower_def, ← integral_toReal_rnDeriv_mul hac0]
            congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
        _ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_left hφ'_P₀ (Nat.cast_nonneg N)
    have hpart1' : (N : ℝ) * δ ≤ ε / 2 := by
      have hNle : (N : ℝ) ≤ n₀ := Nat.cast_le.mpr (le_max_left N 1)
      have hδle : δ ≤ (ε / 2) / (n₀ : ℝ) := min_le_right _ _
      calc (N : ℝ) * δ ≤ (n₀ : ℝ) * ((ε / 2) / (n₀ : ℝ)) :=
            mul_le_mul hNle hδle hδ_pos.le hn₀_pos.le
        _ = ε / 2 := mul_div_cancel₀ (ε / 2) hn₀_pos.ne'
    have hpart2 : ∫ x in posSet \ A N, φ' x * p₁ x ∂(P₀ + P₁) ≤
        ∫ x in posSet \ A N, p₁ x ∂(P₀ + P₁) := by
      refine setIntegral_mono_on hi_φ'.integrableOn hp₁_int.integrableOn
        (hpos_meas.diff (hA_meas N)) fun x _ ↦ ?_
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg (hφ'_rand.le_one x)
    have hpart2' : ∫ x in posSet \ A N, p₁ x ∂(P₀ + P₁) ≤ ε / 2 := htail.le
    linarith

/-- **Continuity of the trade-off function**: `tradeOff P₀ P₁` is continuous on `[0, ∞)` (and on
`[0, 1]`). -/
theorem continuousOn_tradeOff : ContinuousOn (tradeOff P₀ P₁) (Ici (0 : ℝ)) := by
  have hcont_pos : ContinuousOn (tradeOff P₀ P₁) (Ioi (0 : ℝ)) := by
    have h : ContinuousOn (tradeOff P₀ P₁) (interior (Ici (0 : ℝ))) :=
      (convexOn_tradeOff P₀ P₁).continuousOn_interior
    rwa [interior_Ici] at h
  intro α hα
  rcases eq_or_lt_of_le (mem_Ici.mp hα) with rfl | hα_pos
  · change Tendsto (tradeOff P₀ P₁) (𝓝[Ici 0] 0) (𝓝 (tradeOff P₀ P₁ 0))
    rw [show 𝓝[Ici (0 : ℝ)] 0 = pure 0 ⊔ 𝓝[>] 0 by rw [← insert_Ioi, nhdsWithin_insert],
      tendsto_sup]
    exact ⟨tendsto_pure_nhds _ _, tendsto_tradeOff_nhdsGT_zero P₀ P₁⟩
  · exact (hcont_pos.continuousAt (Ioi_mem_nhds hα_pos)).continuousWithinAt

/-- Continuity on `[0, 1]` specialized from `continuousOn_tradeOff`. -/
lemma continuousOn_tradeOff_Icc : ContinuousOn (tradeOff P₀ P₁) (Icc (0 : ℝ) 1) :=
  (continuousOn_tradeOff P₀ P₁).mono Icc_subset_Ici_self

end NeymanPearsonAndRegularity

/-! ### Symmetry, Galois inversion duality, and total-variation identities -/

section DualityAndTotalVariation

variable {X : Type*} [MeasurableSpace X]
variable (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]

private lemma isRandomizedTest_one_sub {φ : X → ℝ} (hφ : IsRandomizedTest φ) :
    IsRandomizedTest (fun x ↦ 1 - φ x) := by
  rw [isRandomizedTest_iff]
  exact ⟨measurable_const.sub hφ.measurable, fun x ↦ ⟨sub_nonneg.mpr (hφ.le_one x),
    sub_le_self 1 (hφ.nonneg x)⟩⟩

private lemma testPower_one_sub {φ : X → ℝ} (hφ : IsRandomizedTest φ)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    testPower (fun x ↦ 1 - φ x) μ = 1 - testPower φ μ := by
  rw [testPower_def, integral_sub (integrable_const 1) (hφ.integrable μ), integral_const,
    probReal_univ, smul_eq_mul, mul_one, testPower_def]

/-- **Galois inversion equivalence for trade-off functions**: for all `α, β ∈ [0, 1]`,
`tradeOff P₀ P₁ α ≤ β ↔ tradeOff P₁ P₀ β ≤ α`. -/
theorem tradeOff_le_iff_tradeOff_swap_le {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) :
    tradeOff P₀ P₁ α ≤ β ↔ tradeOff P₁ P₀ β ≤ α := by
  have fwd : ∀ (μ₀ μ₁ : Measure X) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
      {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      tradeOff μ₀ μ₁ a ≤ b → tradeOff μ₁ μ₀ b ≤ a := by
    intro μ₀ μ₁ _ _ a b ha hb hle
    obtain ⟨φ, hφ_rand, hφ_a, hφ_b⟩ := exists_testPower_eq_tradeOff μ₀ μ₁ ha
    let ψ : X → ℝ := fun x ↦ 1 - φ x
    have hψ_rand : IsRandomizedTest ψ := isRandomizedTest_one_sub hφ_rand
    have hψ_b : testPower ψ μ₁ ≤ b := by
      rw [testPower_one_sub hφ_rand μ₁, hφ_b]; exact hle
    have hinf := tradeOff_le_one_sub_testPower μ₁ μ₀ hψ_rand hψ_b
    rw [testPower_one_sub hφ_rand μ₀, hφ_a] at hinf
    linarith
  exact ⟨fwd P₀ P₁ hα hβ, fwd P₁ P₀ hβ hα⟩

/-- **Generalized inverse representation of `tradeOff P₁ P₀`**: for every `β ∈ [0, 1]`,
`tradeOff P₁ P₀ β = sInf {α ∈ Icc 0 1 | tradeOff P₀ P₁ α ≤ β}`. -/
theorem tradeOff_swap_eq_sInf {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    tradeOff P₁ P₀ β = sInf {α ∈ Icc (0 : ℝ) 1 | tradeOff P₀ P₁ α ≤ β} := by
  let S : Set ℝ := {α ∈ Icc (0 : ℝ) 1 | tradeOff P₀ P₁ α ≤ β}
  have hne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using hβ.1⟩
  have hbd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  have hle_right : sInf S ≤ tradeOff P₁ P₀ β :=
    csInf_le hbd ⟨tradeOff_mem_Icc P₁ P₀ β,
      (tradeOff_le_iff_tradeOff_swap_le P₀ P₁ (tradeOff_mem_Icc P₁ P₀ β) hβ).mpr le_rfl⟩
  have hle_left : tradeOff P₁ P₀ β ≤ sInf S :=
    le_csInf hne fun α hα ↦ (tradeOff_le_iff_tradeOff_swap_le P₀ P₁ hα.1 hβ).mp hα.2
  exact le_antisymm hle_left hle_right

/-- **Round-trip Galois inequality**: `tradeOff P₀ P₁ (tradeOff P₁ P₀ β) ≤ β` for every
`β ∈ [0, 1]`. -/
theorem tradeOff_comp_tradeOff_swap_le {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    tradeOff P₀ P₁ (tradeOff P₁ P₀ β) ≤ β :=
  (tradeOff_le_iff_tradeOff_swap_le P₀ P₁ (tradeOff_mem_Icc P₁ P₀ β) hβ).mpr le_rfl

/-- **Self-inverse symmetry characterization**: `IsSymmetricTradeOff P₀ P₁` holds on `[0, 1]`
when and only when `tradeOff P₀ P₁` agrees with `tradeOff P₁ P₀`; in particular, every symmetric
trade-off function satisfies `tradeOff P₀ P₁ (tradeOff P₀ P₁ α) ≤ α` for all `α ∈ [0, 1]`. -/
lemma IsSymmetricTradeOff.comp_self_le {α : ℝ} (hsym : IsSymmetricTradeOff P₀ P₁)
    (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff P₀ P₁ (tradeOff P₀ P₁ α) ≤ α := by
  have hcomp := tradeOff_comp_tradeOff_swap_le P₀ P₁ hα
  rwa [← hsym] at hcomp

/-- **Total-variation infimum identity**:
`1 - tvDist P₀ P₁ / 2 = ⨅ α : Icc (0 : ℝ) 1, (α.1 + tradeOff P₀ P₁ α.1)`. -/
theorem one_sub_half_tvDist_eq_iInf_add_tradeOff :
    1 - tvDist P₀ P₁ / 2 = ⨅ α : Icc (0 : ℝ) 1, (α.1 + tradeOff P₀ P₁ α.1) := by
  have hkt := errorSum_npTest_one_zero_eq_one_sub_half_tvDist P₀ P₁
  rw [show (1 / 2 : ℝ) * tvDist P₀ P₁ = tvDist P₀ P₁ / 2 by ring] at hkt
  rw [← hkt]
  have hle_iInf : testPower (npTest P₀ P₁ 1 0) P₀ + (1 - testPower (npTest P₀ P₁ 1 0) P₁) ≤
      ⨅ α : Icc (0 : ℝ) 1, (α.1 + tradeOff P₀ P₁ α.1) := by
    refine le_ciInf fun ⟨α, hα⟩ ↦ ?_
    obtain ⟨φStar, hφ_rand, hφ_P₀, hφ_P₁⟩ := exists_testPower_eq_tradeOff P₀ P₁ hα
    have hnp := errorSum_npTest_one_zero_le P₀ P₁ hφ_rand
    linarith
  have hiInf_le : (⨅ α : Icc (0 : ℝ) 1, (α.1 + tradeOff P₀ P₁ α.1)) ≤
      testPower (npTest P₀ P₁ 1 0) P₀ + (1 - testPower (npTest P₀ P₁ 1 0) P₁) := by
    have hnp_rand := isRandomizedTest_npTest P₀ P₁ 1 (left_mem_Icc.mpr zero_le_one)
    have hmem : testPower (npTest P₀ P₁ 1 0) P₀ ∈ Icc (0 : ℝ) 1 := hnp_rand.testPower_mem_Icc P₀
    refine (ciInf_le ⟨0, by rintro _ ⟨⟨α, hα⟩, rfl⟩; exact add_nonneg hα.1 (tradeOff_nonneg _ _ _)⟩
      ⟨testPower (npTest P₀ P₁ 1 0) P₀, hmem⟩).trans ?_
    exact add_le_add_right (tradeOff_le_one_sub_testPower P₀ P₁ hnp_rand le_rfl) _
  exact le_antisymm hle_iInf hiInf_le

/-- **Total-variation supremum formula via trade-off**:
`tvDist P₀ P₁ = 2 * sSup ((fun α ↦ 1 - α - tradeOff P₀ P₁ α) '' Icc 0 1)`. -/
theorem tvDist_eq_two_mul_sSup_sub_tradeOff :
    tvDist P₀ P₁ = 2 * sSup ((fun α ↦ 1 - α - tradeOff P₀ P₁ α) '' Icc 0 1) := by
  have hne : ((fun α ↦ 1 - α - tradeOff P₀ P₁ α) '' Icc 0 1).Nonempty :=
    ⟨1 - 0 - tradeOff P₀ P₁ 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hbdd : BddAbove ((fun α ↦ 1 - α - tradeOff P₀ P₁ α) '' Icc 0 1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    have ha0 : 0 ≤ α := hα.1
    linarith [tradeOff_nonneg P₀ P₁ α]
  have hid := one_sub_half_tvDist_eq_iInf_add_tradeOff P₀ P₁
  suffices hsup : sSup ((fun α ↦ 1 - α - tradeOff P₀ P₁ α) '' Icc 0 1) = tvDist P₀ P₁ / 2 by
    rw [hsup]; ring
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro _ ⟨α, hα, rfl⟩
    have hbd_iInf : BddBelow (Set.range (fun a : Icc (0 : ℝ) 1 ↦ a.1 + tradeOff P₀ P₁ a.1)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨⟨a, ha⟩, rfl⟩
      exact add_nonneg ha.1 (tradeOff_nonneg _ _ _)
    have hle : 1 - tvDist P₀ P₁ / 2 ≤ α + tradeOff P₀ P₁ α := by
      rw [hid]
      exact ciInf_le hbd_iInf ⟨α, hα⟩
    linarith
  · have hle : 1 - sSup ((fun α ↦ 1 - α - tradeOff P₀ P₁ α) '' Icc 0 1) ≤
        ⨅ α : Icc (0 : ℝ) 1, (α.1 + tradeOff P₀ P₁ α.1) := by
      refine le_ciInf fun α ↦ ?_
      have hs := le_csSup hbdd ⟨α.1, α.2, rfl⟩
      have hαeq : α.1 + tradeOff P₀ P₁ α.1 = 1 - (1 - α.1 - tradeOff P₀ P₁ α.1) := by ring
      rw [hαeq]
      exact sub_le_sub_left hs 1
    linarith

end DualityAndTotalVariation

/-! ### Data-processing inequality and hockey-stick divergence bridge -/

section DataProcessingAndHockeyStick

/-- **Data-processing inequality for trade-off functions (Markov kernels)**:
garbling `(P₀, P₁)` by any Markov kernel `M : Kernel X Y` can only increase the trade-off
function at every significance level `α : ℝ`. -/
theorem tradeOff_le_tradeOff_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (M : Kernel X Y) [IsMarkovKernel M] (α : ℝ) :
    tradeOff P₀ P₁ α ≤ tradeOff (M ∘ₘ P₀) (M ∘ₘ P₁) α := by
  rcases lt_or_ge α 0 with hα | hα
  · rw [tradeOff_of_neg P₀ P₁ hα, tradeOff_of_neg (M ∘ₘ P₀) (M ∘ₘ P₁) hα]
  refine le_csInf (tradeOff_set_nonempty (M ∘ₘ P₀) (M ∘ₘ P₁) hα) ?_
  rintro _ ⟨ψ, ⟨hψ, hψ_P₀⟩, rfl⟩
  let φ : X → ℝ := fun x ↦ ∫ y, ψ y ∂(M x)
  have hφ_meas : Measurable φ :=
    (hψ.measurable.stronglyMeasurable.integral_kernel).measurable
  have hφ_rand : IsRandomizedTest φ := by
    rw [isRandomizedTest_iff]
    refine ⟨hφ_meas, fun x ↦ ⟨integral_nonneg hψ.nonneg, ?_⟩⟩
    exact (integral_mono (hψ.integrable (M x)) (integrable_const 1) hψ.le_one).trans_eq
      (by simp)
  have hpow (μ : Measure X) [IsProbabilityMeasure μ] : testPower φ μ = testPower ψ (M ∘ₘ μ) := by
    rw [testPower_def, testPower_def, Measure.comp_eq_comp_const_apply]
    have hψ_int' : Integrable ψ ((M ∘ₖ Kernel.const Unit μ) ()) := by
      rw [← Measure.comp_eq_comp_const_apply]; exact hψ.integrable (M ∘ₘ μ)
    rw [ProbabilityTheory.Kernel.integral_comp hψ_int']
    rfl
  have hφ_P₀ : testPower φ P₀ ≤ α := by rw [hpow P₀]; exact hψ_P₀
  have hle := tradeOff_le_one_sub_testPower P₀ P₁ hφ_rand hφ_P₀
  change tradeOff P₀ P₁ α ≤ 1 - testPower ψ (M ∘ₘ P₁)
  rwa [← hpow P₁]

/-- **Data-processing inequality for trade-off functions (measurable maps)**:
pushing `(P₀, P₁)` forward along a measurable statistic `T : X → Y` cannot decrease the
trade-off function. -/
theorem tradeOff_le_tradeOff_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {T : X → Y} (hT : Measurable T) (α : ℝ) :
    tradeOff P₀ P₁ α ≤ tradeOff (P₀.map T) (P₁.map T) α := by
  have h := tradeOff_le_tradeOff_comp P₀ P₁ (Kernel.deterministic T hT) α
  rwa [Measure.deterministic_comp_eq_map, Measure.deterministic_comp_eq_map] at h

/-- **Hockey-stick divergence** at slope `k : ℝ`:
`E_k(P₁ ‖ P₀) = ∫ x, max ((P₁.rnDeriv (P₀ + P₁) x).toReal -`
`k * (P₀.rnDeriv (P₀ + P₁) x).toReal) 0 ∂(P₀ + P₁)`.
For `k ≥ 0` on probability measures, this coincides with `fDiv` of `t ↦ max (t - k) 0 -`
`max (1 - k) 0` whenever `P₁ ≪ P₀`. -/
noncomputable def hockeyStickDiv {X : Type*} [MeasurableSpace X]
    (P₁ P₀ : Measure X) (k : ℝ) : ℝ :=
  ∫ x, max ((P₁.rnDeriv (P₀ + P₁) x).toReal - k * (P₀.rnDeriv (P₀ + P₁) x).toReal) 0
    ∂(P₀ + P₁)

/-- Definitional unfolding of `ProbabilityTheory.hockeyStickDiv`. -/
lemma hockeyStickDiv_def {X : Type*} [MeasurableSpace X] (P₁ P₀ : Measure X) (k : ℝ) :
    hockeyStickDiv P₁ P₀ k =
      ∫ x, max ((P₁.rnDeriv (P₀ + P₁) x).toReal - k * (P₀.rnDeriv (P₀ + P₁) x).toReal) 0
        ∂(P₀ + P₁) := rfl

section HockeyStickProps

variable {X : Type*} [MeasurableSpace X]
variable (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]

private lemma integrable_hockeyStickIntegrand (k : ℝ) :
    Integrable (fun x ↦ max ((P₁.rnDeriv (P₀ + P₁) x).toReal -
      k * (P₀.rnDeriv (P₀ + P₁) x).toReal) 0) (P₀ + P₁) :=
  ((Measure.integrable_toReal_rnDeriv).sub
    ((Measure.integrable_toReal_rnDeriv).const_mul k)).sup (integrable_const 0)

omit [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] in
/-- The hockey-stick divergence is nonnegative for every `k : ℝ`. -/
lemma hockeyStickDiv_nonneg (k : ℝ) : 0 ≤ hockeyStickDiv P₁ P₀ k :=
  integral_nonneg fun _ ↦ le_max_right _ _

/-- **Neyman–Pearson representation of the hockey-stick divergence**: for every `k ≥ 0`,
`hockeyStickDiv P₁ P₀ k = testPower (npTest P₀ P₁ k 0) P₁ - k * testPower (npTest P₀ P₁ k 0) P₀`
and equals `⨆ φ : {φ | IsRandomizedTest φ}, (testPower φ P₁ - k * testPower φ P₀)`. -/
theorem hockeyStickDiv_eq_integral_npTest {k : ℝ} (_hk : 0 ≤ k) :
    hockeyStickDiv P₁ P₀ k =
      testPower (npTest P₀ P₁ k 0) P₁ - k * testPower (npTest P₀ P₁ k 0) P₀ := by
  have hac0 : P₀ ≪ P₀ + P₁ := Measure.AbsolutelyContinuous.rfl.add_right P₁
  have hac1 : P₁ ≪ P₀ + P₁ := by
    rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P₀
  let p₀ : X → ℝ := fun x ↦ (P₀.rnDeriv (P₀ + P₁) x).toReal
  let p₁ : X → ℝ := fun x ↦ (P₁.rnDeriv (P₀ + P₁) x).toReal
  have hnp := isRandomizedTest_npTest P₀ P₁ k (left_mem_Icc.mpr zero_le_one)
  have hi0 : Integrable (fun x ↦ npTest P₀ P₁ k 0 x * p₀ x) (P₀ + P₁) :=
    ((integrable_toReal_rnDeriv_mul_iff hac0).2 (hnp.integrable P₀)).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hi1 : Integrable (fun x ↦ npTest P₀ P₁ k 0 x * p₁ x) (P₀ + P₁) :=
    ((integrable_toReal_rnDeriv_mul_iff hac1).2 (hnp.integrable P₁)).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hpow0 : testPower (npTest P₀ P₁ k 0) P₀ = ∫ x, npTest P₀ P₁ k 0 x * p₀ x ∂(P₀ + P₁) := by
    rw [testPower_def, ← integral_toReal_rnDeriv_mul hac0]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hpow1 : testPower (npTest P₀ P₁ k 0) P₁ = ∫ x, npTest P₀ P₁ k 0 x * p₁ x ∂(P₀ + P₁) := by
    rw [testPower_def, ← integral_toReal_rnDeriv_mul hac1]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  rw [hockeyStickDiv_def, hpow1, hpow0, ← integral_const_mul, ← integral_sub hi1 (hi0.const_mul k)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [p₀, p₁]
  rw [npTest_apply]
  split_ifs with hlt heq
  · rw [one_mul, max_eq_left (sub_nonneg.mpr hlt.le)]; ring
  · have hdiff : (P₁.rnDeriv (P₀ + P₁) x).toReal - k * (P₀.rnDeriv (P₀ + P₁) x).toReal = 0 := by
      linarith
    rw [hdiff, max_self]; ring
  · have hle : p₁ x ≤ k * p₀ x := not_lt.mp hlt
    rw [max_eq_right (sub_nonpos.mpr hle)]; ring

/-- Variational characterization of the hockey-stick divergence as the supremum of
`testPower φ P₁ - k * testPower φ P₀` over all randomized tests `φ`. -/
theorem isGreatest_hockeyStickDiv {k : ℝ} (hk : 0 ≤ k) :
    IsGreatest ((fun φ ↦ testPower φ P₁ - k * testPower φ P₀) '' {φ | IsRandomizedTest φ})
      (hockeyStickDiv P₁ P₀ k) := by
  refine ⟨⟨npTest P₀ P₁ k 0, isRandomizedTest_npTest P₀ P₁ k (left_mem_Icc.mpr zero_le_one),
    (hockeyStickDiv_eq_integral_npTest P₀ P₁ hk).symm⟩, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  rw [hockeyStickDiv_eq_integral_npTest P₀ P₁ hk]
  linarith [npTest_excess_power_le P₀ P₁ k (left_mem_Icc.mpr zero_le_one) hφ]

/-- **Trade-off representation of hockey-stick divergence**: for every `k ≥ 0`,
`hockeyStickDiv P₁ P₀ k = sSup ((fun α ↦ 1 - k * α - tradeOff P₀ P₁ α) '' Icc 0 1)`
(the Legendre–Fenchel conjugate of `tradeOff P₀ P₁` at slope `-k`). -/
theorem hockeyStickDiv_eq_sSup_tradeOff {k : ℝ} (hk : 0 ≤ k) :
    hockeyStickDiv P₁ P₀ k =
      sSup ((fun α ↦ 1 - k * α - tradeOff P₀ P₁ α) '' Icc 0 1) := by
  have hne : ((fun α ↦ 1 - k * α - tradeOff P₀ P₁ α) '' Icc 0 1).Nonempty :=
    ⟨1 - k * 0 - tradeOff P₀ P₁ 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  refine le_antisymm ?_ (csSup_le hne ?_)
  · have hnp := isRandomizedTest_npTest P₀ P₁ k (left_mem_Icc.mpr zero_le_one)
    have hmem : testPower (npTest P₀ P₁ k 0) P₀ ∈ Icc (0 : ℝ) 1 := hnp.testPower_mem_Icc P₀
    have hbdd : BddAbove ((fun α ↦ 1 - k * α - tradeOff P₀ P₁ α) '' Icc 0 1) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨α, hα, rfl⟩
      have := mul_nonneg hk hα.1
      linarith [tradeOff_nonneg P₀ P₁ α]
    refine le_trans ?_ (le_csSup hbdd ⟨testPower (npTest P₀ P₁ k 0) P₀, hmem, rfl⟩)
    rw [hockeyStickDiv_eq_integral_npTest P₀ P₁ hk]
    linarith [tradeOff_le_one_sub_testPower P₀ P₁ hnp le_rfl]
  · rintro _ ⟨α, hα, rfl⟩
    obtain ⟨φ, hφ_rand, hφ_P₀, hφ_P₁⟩ := exists_testPower_eq_tradeOff P₀ P₁ hα
    have hle : testPower φ P₁ - k * testPower φ P₀ ≤ hockeyStickDiv P₁ P₀ k :=
      (isGreatest_hockeyStickDiv P₀ P₁ hk).2 ⟨φ, hφ_rand, rfl⟩
    have hval : testPower φ P₁ - k * testPower φ P₀ = 1 - k * α - tradeOff P₀ P₁ α := by
      rw [hφ_P₀, ← hφ_P₁]; ring
    change 1 - k * α - tradeOff P₀ P₁ α ≤ hockeyStickDiv P₁ P₀ k
    exact hval ▸ hle

/-- **Data-processing inequality for hockey-stick divergence**:
`hockeyStickDiv (M ∘ₘ P₁) (M ∘ₘ P₀) k ≤ hockeyStickDiv P₁ P₀ k` for all `k ≥ 0`. -/
theorem hockeyStickDiv_comp_le {Y : Type*} [MeasurableSpace Y]
    (M : Kernel X Y) [IsMarkovKernel M] {k : ℝ} (hk : 0 ≤ k) :
    hockeyStickDiv (M ∘ₘ P₁) (M ∘ₘ P₀) k ≤ hockeyStickDiv P₁ P₀ k := by
  rw [hockeyStickDiv_eq_sSup_tradeOff (M ∘ₘ P₀) (M ∘ₘ P₁) hk]
  refine csSup_le ⟨1 - k * 0 - tradeOff (M ∘ₘ P₀) (M ∘ₘ P₁) 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  have h1 := tradeOff_le_tradeOff_comp P₀ P₁ M α
  have hbdd : BddAbove ((fun a ↦ 1 - k * a - tradeOff P₀ P₁ a) '' Icc 0 1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have := mul_nonneg hk ha.1
    linarith [tradeOff_nonneg P₀ P₁ a]
  have h2 := le_csSup hbdd ⟨α, hα, rfl⟩
  rw [hockeyStickDiv_eq_sSup_tradeOff P₀ P₁ hk]
  linarith

/-- **Bridge between hockey-stick divergence and Csiszár `fDiv`**: for `k ≥ 0` and `P₁ ≪ P₀`,
`InformationTheory.fDiv (fun t ↦ max (t - k) 0 - max (1 - k) 0) P₁ P₀ =
  ENNReal.ofReal (hockeyStickDiv P₁ P₀ k - max (1 - k) 0)`
(when `k ≥ 1`, `max (1 - k) 0 = 0`, so `fDiv (fun t ↦ max (t - k) 0) P₁ P₀` coincides directly
with `ENNReal.ofReal (hockeyStickDiv P₁ P₀ k)`). -/
theorem hockeyStickDiv_eq_fDiv {k : ℝ} (_hk : 0 ≤ k) (hP₁₀ : P₁ ≪ P₀) :
    InformationTheory.fDiv (fun t : ℝ ↦ max (t - k) 0 - max (1 - k) 0) P₁ P₀ =
      ENNReal.ofReal (hockeyStickDiv P₁ P₀ k - max (1 - k) 0) := by
  let f : ℝ → ℝ := fun t ↦ max (t - k) 0 - max (1 - k) 0
  have hf_cvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f := by
    refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have hmax : max (a * x + b * y - k) 0 ≤ a * max (x - k) 0 + b * max (y - k) 0 := by
      have h1 : a * x + b * y - k = a * (x - k) + b * (y - k) := by
        calc a * x + b * y - k = a * x + b * y - (a + b) * k := by rw [hab, one_mul]
          _ = a * (x - k) + b * (y - k) := by ring
      rw [h1]
      refine max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
        (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
    have hconst : a * max (1 - k) 0 + b * max (1 - k) 0 = max (1 - k) 0 := by
      calc a * max (1 - k) 0 + b * max (1 - k) 0 = (a + b) * max (1 - k) 0 := by ring
        _ = max (1 - k) 0 := by rw [hab, one_mul]
    linarith
  have hf1 : f 1 = 0 := by simp [f]
  let a : ℝ := if k ≤ 1 then 1 else 0
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := by
    intro t _
    dsimp only [a, f]
    split_ifs with hk1
    · rw [one_mul, max_eq_left (sub_nonneg.mpr hk1)]
      have : t - k ≤ max (t - k) 0 := le_max_left _ _
      linarith
    · rw [zero_mul, max_eq_right (sub_nonpos.mpr (le_of_not_ge hk1)), sub_zero]
      exact le_max_right _ _
  rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hf_cvx hf1 ha hP₁₀]
  have hshift_eq : ∀ {t : ℝ}, 0 ≤ t →
      InformationTheory.fDivShifted f a t =
        ENNReal.ofReal (max (t - k) 0 - a * t + (a - max (1 - k) 0)) := by
    intro t ht
    have halg (s : ℝ) : f s - a * (s - 1) = max (s - k) 0 - a * s + (a - max (1 - k) 0) := by
      dsimp only [f]; ring
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hcont : Continuous
          (fun s : ℝ ↦ ENNReal.ofReal (max (s - k) 0 - a * s + (a - max (1 - k) 0))) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have hev : InformationTheory.fDivShifted f a =ᶠ[𝓝[>] 0]
          fun s ↦ ENNReal.ofReal (max (s - k) 0 - a * s + (a - max (1 - k) 0)) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [InformationTheory.fDivShifted_of_pos f a hs, halg s]
      have htend := InformationTheory.continuousOn_fDivShifted hf_cvx hf1 ha 0
        (mem_Ici.mpr le_rfl)
      have htend' : Tendsto (InformationTheory.fDivShifted f a) (𝓝[>] 0)
          (𝓝 (InformationTheory.fDivShifted f a 0)) :=
        htend.mono_left (nhdsWithin_mono 0 fun _ h ↦ h.le)
      exact tendsto_nhds_unique (htend'.congr' hev)
        ((hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    · rw [InformationTheory.fDivShifted_of_pos f a ht_pos, halg t]
  have hrn_int : ∫ x, (P₁.rnDeriv P₀ x).toReal ∂P₀ = 1 := by
    rw [Measure.integral_toReal_rnDeriv hP₁₀, probReal_univ]
  have hint_pos : Integrable (fun x ↦ max ((P₁.rnDeriv P₀ x).toReal - k) 0) P₀ := by
    have hbase : Integrable (fun x ↦ (P₁.rnDeriv P₀ x).toReal) P₀ :=
      Measure.integrable_toReal_rnDeriv (μ := P₁) (ν := P₀)
    refine (hbase.add (integrable_const |k|)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    have h0 : 0 ≤ (P₁.rnDeriv P₀ x).toReal := ENNReal.toReal_nonneg
    have hk_abs : -k ≤ |k| := neg_le_abs k
    exact max_le (by change (P₁.rnDeriv P₀ x).toReal - k ≤ (P₁.rnDeriv P₀ x).toReal + |k|; linarith)
      (by change 0 ≤ (P₁.rnDeriv P₀ x).toReal + |k|; positivity)
  have hint_shift : Integrable (fun x ↦ f (P₁.rnDeriv P₀ x).toReal -
      a * ((P₁.rnDeriv P₀ x).toReal - 1)) P₀ := by
    refine (hint_pos.sub ((integrable_const (max (1 - k) 0)).add
      (((Measure.integrable_toReal_rnDeriv (μ := P₁) (ν := P₀)).sub
        (integrable_const 1)).const_mul a))).congr
      (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply, Pi.add_apply, f]
    ring
  have hnn : ∀ x, 0 ≤ f (P₁.rnDeriv P₀ x).toReal - a * ((P₁.rnDeriv P₀ x).toReal - 1) := by
    intro x
    dsimp only [a, f]; split_ifs with hk1
    · rw [one_mul, max_eq_left (sub_nonneg.mpr hk1)]
      have h1 : (P₁.rnDeriv P₀ x).toReal - k ≤ max ((P₁.rnDeriv P₀ x).toReal - k) 0 :=
        le_max_left _ _
      linarith
    · rw [zero_mul, sub_zero, max_eq_right (sub_nonpos.mpr (le_of_not_ge hk1)), sub_zero]
      exact le_max_right _ _
  have hfDiv_real : ∫⁻ x, InformationTheory.fDivShifted f a (P₁.rnDeriv P₀ x).toReal ∂P₀ =
      ENNReal.ofReal (∫ x, max ((P₁.rnDeriv P₀ x).toReal - k) 0 ∂P₀ - max (1 - k) 0) := by
    have hcongr : (fun x ↦ InformationTheory.fDivShifted f a (P₁.rnDeriv P₀ x).toReal) =
        fun x ↦ ENNReal.ofReal (f (P₁.rnDeriv P₀ x).toReal -
          a * ((P₁.rnDeriv P₀ x).toReal - 1)) := by
      ext x
      rw [hshift_eq ENNReal.toReal_nonneg]
      dsimp only [f]; ring_nf
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_shift (ae_of_all _ hnn)]
    congr 1
    have hi1 : Integrable (fun x ↦ max ((P₁.rnDeriv P₀ x).toReal - k) 0 - max (1 - k) 0) P₀ :=
      hint_pos.sub (integrable_const (max (1 - k) 0))
    have hi2 : Integrable (fun x ↦ a * ((P₁.rnDeriv P₀ x).toReal - 1)) P₀ :=
      ((Measure.integrable_toReal_rnDeriv (μ := P₁) (ν := P₀)).sub
        (integrable_const 1)).const_mul a
    calc ∫ x, f (P₁.rnDeriv P₀ x).toReal - a * ((P₁.rnDeriv P₀ x).toReal - 1) ∂P₀
        = ∫ x, (max ((P₁.rnDeriv P₀ x).toReal - k) 0 - max (1 - k) 0) -
            a * ((P₁.rnDeriv P₀ x).toReal - 1) ∂P₀ := rfl
      _ = ∫ x, (max ((P₁.rnDeriv P₀ x).toReal - k) 0 - max (1 - k) 0) ∂P₀ -
            ∫ x, a * ((P₁.rnDeriv P₀ x).toReal - 1) ∂P₀ := integral_sub hi1 hi2
      _ = (∫ x, max ((P₁.rnDeriv P₀ x).toReal - k) 0 ∂P₀ - ∫ _, max (1 - k) 0 ∂P₀) -
            a * ∫ x, ((P₁.rnDeriv P₀ x).toReal - 1) ∂P₀ := by
          rw [integral_sub hint_pos (integrable_const (max (1 - k) 0)), integral_const_mul]
      _ = ∫ x, max ((P₁.rnDeriv P₀ x).toReal - k) 0 ∂P₀ - max (1 - k) 0 := by
          have hc1 : ∫ _, (1 : ℝ) ∂P₀ = 1 := by simp
          have hcm : ∫ _, max (1 - k) 0 ∂P₀ = max (1 - k) 0 := by simp
          rw [integral_sub (Measure.integrable_toReal_rnDeriv (μ := P₁) (ν := P₀))
            (integrable_const 1), hrn_int, hc1, hcm, sub_self, mul_zero, sub_zero]
  have hs_real : hockeyStickDiv P₁ P₀ k = ∫ x, max ((P₁.rnDeriv P₀ x).toReal - k) 0 ∂P₀ := by
    have hac0 : P₀ ≪ P₀ + P₁ := Measure.AbsolutelyContinuous.rfl.add_right P₁
    have hchain : (fun x ↦ P₁.rnDeriv P₀ x * P₀.rnDeriv (P₀ + P₁) x) =ᵐ[P₀ + P₁]
        P₁.rnDeriv (P₀ + P₁) :=
      Measure.rnDeriv_mul_rnDeriv hP₁₀
    have htoReal : (fun x ↦ (P₁.rnDeriv (P₀ + P₁) x).toReal) =ᵐ[P₀ + P₁]
        fun x ↦ (P₁.rnDeriv P₀ x).toReal * (P₀.rnDeriv (P₀ + P₁) x).toReal := by
      filter_upwards [hchain] with x hx
      rw [← hx, ENNReal.toReal_mul]
    have hhs_congr : hockeyStickDiv P₁ P₀ k =
        ∫ x, (P₀.rnDeriv (P₀ + P₁) x).toReal *
          max ((P₁.rnDeriv P₀ x).toReal - k) 0 ∂(P₀ + P₁) := by
      rw [hockeyStickDiv_def]
      refine integral_congr_ae ?_
      filter_upwards [htoReal] with x hx
      rw [hx]
      have h0 : 0 ≤ (P₀.rnDeriv (P₀ + P₁) x).toReal := ENNReal.toReal_nonneg
      have hsub : (P₁.rnDeriv P₀ x).toReal * (P₀.rnDeriv (P₀ + P₁) x).toReal -
          k * (P₀.rnDeriv (P₀ + P₁) x).toReal =
          ((P₁.rnDeriv P₀ x).toReal - k) * (P₀.rnDeriv (P₀ + P₁) x).toReal := by ring
      rw [hsub]
      calc max (((P₁.rnDeriv P₀ x).toReal - k) * (P₀.rnDeriv (P₀ + P₁) x).toReal) 0
          = max (((P₁.rnDeriv P₀ x).toReal - k) * (P₀.rnDeriv (P₀ + P₁) x).toReal)
              (0 * (P₀.rnDeriv (P₀ + P₁) x).toReal) := by simp
        _ = max ((P₁.rnDeriv P₀ x).toReal - k) 0 * (P₀.rnDeriv (P₀ + P₁) x).toReal :=
            (max_mul_of_nonneg _ _ h0).symm
        _ = (P₀.rnDeriv (P₀ + P₁) x).toReal * max ((P₁.rnDeriv P₀ x).toReal - k) 0 := mul_comm _ _
    rw [hhs_congr, integral_toReal_rnDeriv_mul hac0]
  rw [hfDiv_real, hs_real]

/-- **Unshifted hockey-stick `fDiv` identity for `k ≥ 1`**: for `k ≥ 1` and `P₁ ≪ P₀`,
`InformationTheory.fDiv (fun t : ℝ ↦ max (t - k) 0) P₁ P₀ =
  ENNReal.ofReal (hockeyStickDiv P₁ P₀ k)`. -/
theorem fDiv_max_sub_eq_hockeyStickDiv {k : ℝ} (hk : 1 ≤ k) (hP₁₀ : P₁ ≪ P₀) :
    InformationTheory.fDiv (fun t : ℝ ↦ max (t - k) 0) P₁ P₀ =
      ENNReal.ofReal (hockeyStickDiv P₁ P₀ k) := by
  have hmax0 : max (1 - k) 0 = 0 := max_eq_right (sub_nonpos.mpr hk)
  have h := hockeyStickDiv_eq_fDiv P₀ P₁ (zero_le_one.trans hk) hP₁₀
  simpa [hmax0] using h

end HockeyStickProps

end DataProcessingAndHockeyStick

/-! ### Non-vacuity and concrete asymmetry witnesses on `Bool` -/

section Witnesses

private lemma dirac_false_singleton_false :
    (Measure.dirac false : Measure Bool) {false} = 1 := by simp

private lemma dirac_false_singleton_true :
    (Measure.dirac false : Measure Bool) {true} = 0 := by simp

private lemma bernoulli_half_singleton (b : Bool) :
    (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ : Measure Bool) {b} = 1 / 2 := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hreal : (bernoulliMeasure true false q : Measure Bool).real {b} = 1 / 2 := by
    cases b
    · rw [bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false)
        (by simp) rfl]; norm_num [q]
    · rw [bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true)
        rfl (by simp)]
  rw [← ofReal_measureReal (μ := bernoulliMeasure true false q) (s := {b}), hreal,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private lemma testPower_bool (μ : Measure Bool) [IsProbabilityMeasure μ] (φ : Bool → ℝ) :
    testPower φ μ = φ false * μ.real {false} + φ true * μ.real {true} := by
  rw [testPower_def, integral_fintype (μ := μ) (f := φ) Integrable.of_finite, Fintype.sum_bool]
  simp only [smul_eq_mul, add_comm]
  ring

/-- **Concrete asymmetric witness on `Bool` (forward direction)**:
for `P₀ = Measure.dirac false` and `P₁ = bernoulliMeasure true false (1 / 2)`,
`tradeOff P₀ P₁ α = (1 - α) / 2` for every `α ∈ [0, 1]`. -/
theorem tradeOff_dirac_bernoulli_half {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff (Measure.dirac false)
      (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) α = (1 - α) / 2 := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P₀ : Measure Bool := Measure.dirac false
  let P₁ : Measure Bool := bernoulliMeasure true false q
  have hP₁_f : P₁.real {false} = 1 / 2 := by
    rw [Measure.real, bernoulli_half_singleton false]; norm_num
  have hP₁_t : P₁.real {true} = 1 / 2 := by
    rw [Measure.real, bernoulli_half_singleton true]; norm_num
  refine le_antisymm ?_ ?_
  · let φ : Bool → ℝ := fun b ↦ if b then 1 else α
    have hφ_rand : IsRandomizedTest φ := by
      rw [isRandomizedTest_iff]
      exact ⟨Measurable.of_discrete, fun b ↦ by cases b <;> simp [φ, hα.1, hα.2]⟩
    have hφ_P₀ : testPower φ P₀ ≤ α := by
      rw [testPower_bool P₀ φ]
      simp [P₀, Measure.real, φ]
    have hle := tradeOff_le_one_sub_testPower P₀ P₁ hφ_rand hφ_P₀
    rw [testPower_bool P₁ φ, hP₁_f, hP₁_t] at hle
    dsimp [φ] at hle
    linarith
  · refine le_csInf (tradeOff_set_nonempty P₀ P₁ hα.1) ?_
    rintro _ ⟨φ, ⟨hφ, hle⟩, rfl⟩
    rw [testPower_bool P₀ φ] at hle
    have hφf : φ false ≤ α := by simpa [P₀, Measure.real] using hle
    have hφt : φ true ≤ 1 := hφ.le_one true
    change (1 - α) / 2 ≤ 1 - testPower φ P₁
    rw [testPower_bool P₁ φ, hP₁_f, hP₁_t]
    linarith

/-- **Concrete asymmetric witness on `Bool` (swapped direction)**:
for `P₁ = bernoulliMeasure true false (1 / 2)` and `P₀ = Measure.dirac false`,
`tradeOff P₁ P₀ β = max (1 - 2 * β) 0` for every `β ∈ [0, 1]`. In particular,
`¬ IsSymmetricTradeOff (Measure.dirac false) (bernoulliMeasure true false (1 / 2))`. -/
theorem tradeOff_bernoulli_half_dirac {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    tradeOff (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
      (Measure.dirac false) β = max (1 - 2 * β) 0 := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P₀ : Measure Bool := Measure.dirac false
  let P₁ : Measure Bool := bernoulliMeasure true false q
  have hP₁_f : P₁.real {false} = 1 / 2 := by
    rw [Measure.real, bernoulli_half_singleton false]; norm_num
  have hP₁_t : P₁.real {true} = 1 / 2 := by
    rw [Measure.real, bernoulli_half_singleton true]; norm_num
  refine le_antisymm ?_ ?_
  · let φ : Bool → ℝ := fun b ↦ if b then 0 else min (2 * β) 1
    have hφ_rand : IsRandomizedTest φ := by
      rw [isRandomizedTest_iff]
      refine ⟨Measurable.of_discrete, fun b ↦ ?_⟩
      cases b
      · simp [φ, hβ.1]
      · simp [φ]
    have hφ_P₁ : testPower φ P₁ ≤ β := by
      rw [testPower_bool P₁ φ, hP₁_f, hP₁_t]
      dsimp [φ]; simp only [zero_mul, add_zero]
      linarith [min_le_left (2 * β) 1]
    have hle := tradeOff_le_one_sub_testPower P₁ P₀ hφ_rand hφ_P₁
    rw [testPower_bool P₀ φ] at hle
    simp only [P₀, Measure.real, dirac_false_singleton_false, dirac_false_singleton_true,
      ENNReal.toReal_one, ENNReal.toReal_zero, mul_one, mul_zero, add_zero, φ] at hle
    have hmax : 1 - min (2 * β) 1 = max (1 - 2 * β) 0 := by
      rcases le_or_gt (2 * β) 1 with h | h
      · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      · rw [min_eq_right h.le, max_eq_right (sub_nonpos.mpr h.le), sub_self]
    change tradeOff P₁ P₀ β ≤ max (1 - 2 * β) 0
    have hle' : tradeOff P₁ P₀ β ≤ 1 - min (2 * β) 1 := by simpa using hle
    rwa [hmax] at hle'
  · refine le_csInf (tradeOff_set_nonempty P₁ P₀ hβ.1) ?_
    rintro _ ⟨φ, ⟨hφ, hle⟩, rfl⟩
    rw [testPower_bool P₁ φ, hP₁_f, hP₁_t] at hle
    have hφt : 0 ≤ φ true := hφ.nonneg true
    have hφf : φ false ≤ 2 * β := by linarith
    have hP₀_eq : testPower φ P₀ = φ false := by
      rw [testPower_bool P₀ φ]
      simp [P₀, Measure.real]
    change max (1 - 2 * β) 0 ≤ 1 - testPower φ P₀
    rw [hP₀_eq]
    exact max_le (by linarith) (sub_nonneg.mpr (hφ.le_one false))

/-- `dirac false` vs `bernoulliMeasure true false (1 / 2)` is not trade-off symmetric. -/
theorem not_isSymmetricTradeOff_dirac_bernoulli_half :
    ¬ IsSymmetricTradeOff (Measure.dirac false)
      (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) := by
  intro hsym
  have h0 := congrFun hsym 0
  rw [tradeOff_dirac_bernoulli_half ⟨le_rfl, zero_le_one⟩,
    tradeOff_bernoulli_half_dirac ⟨le_rfl, zero_le_one⟩] at h0
  norm_num at h0

end Witnesses

end ProbabilityTheory
