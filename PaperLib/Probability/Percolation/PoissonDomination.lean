module

public import PaperLib.Probability.BranchingProcess.Extinction
public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic

import PaperLib.Probability.Distributions.PoissonFactorialLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poisson and Binomial Galton–Watson Domination

Develops supercritical Poisson and binomial Galton–Watson survival properties, exact
binomial-to-Poisson extinction and survival domination, and multi-root Galton–Watson progeny tail
convergence under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.instHasFiniteOffspringMeanPoissonMeasure`,
  `ProbabilityTheory.offspringMean_poissonMeasure`,
  `ProbabilityTheory.gwExtinctionProb_poissonMeasure_of_le_one`,
  `ProbabilityTheory.gwSurvivalProb_poissonMeasure_of_le_one`,
  `ProbabilityTheory.gwSurvivalProb_poissonMeasure_pos`,
  `ProbabilityTheory.gwSurvivalProb_poissonMeasure_lt_one`,
  `ProbabilityTheory.one_sub_gwSurvivalProb_poissonMeasure_eq_exp`,
  `ProbabilityTheory.eq_gwSurvivalProb_poissonMeasure_of_mem_Ioc`,
  `ProbabilityTheory.strictMonoOn_gwSurvivalProb_poissonMeasure`,
  `ProbabilityTheory.monotone_gwSurvivalProb_poissonMeasure`,
  `ProbabilityTheory.continuous_gwSurvivalProb_poissonMeasure`,
  `ProbabilityTheory.continuous_gwSurvivalProb_poissonMeasure_toNNReal`.
- `ProbabilityTheory.pgf_binomial_le_pgf_poissonMeasure`,
  `ProbabilityTheory.gwExtinctionProb_binomial_le_poissonMeasure`,
  `ProbabilityTheory.gwSurvivalProb_poissonMeasure_le_binomial`,
  `ProbabilityTheory.gwProgenyTail`,
  `ProbabilityTheory.gwProgenyTail_zero`,
  `ProbabilityTheory.gwProgenyTail_succ_zero`,
  `ProbabilityTheory.gwProgenyTail_succ_succ`,
  `ProbabilityTheory.gwProgenyTail_mem_Icc`,
  `ProbabilityTheory.gwProgenyTail_eq_one_of_le`,
  `ProbabilityTheory.gwProgenyTail_succ_succ_eq_one_sub_sum`,
  `ProbabilityTheory.monotone_gwProgenyTail`,
  `ProbabilityTheory.antitone_gwProgenyTail`,
  `ProbabilityTheory.gwSurvivalProb_le_gwProgenyTail`,
  `ProbabilityTheory.gwProgenyTail_eq_gwTreeMeasure_real_encard`,
  `ProbabilityTheory.tendsto_gwProgenyTail_one`,
  `ProbabilityTheory.tendsto_gwProgenyTail_of_forall_tendsto_singleton`,
  `ProbabilityTheory.tendsto_gwProgenyTail_binomial_poissonMeasure`,
  `ProbabilityTheory.tendsto_gwProgenyTail_binomial_atTop_poissonMeasure`.
- `ProbabilityTheory.gwSurvivalProb_poissonMeasure_two_pos`,
  `ProbabilityTheory.gwSurvivalProb_poissonMeasure_half`.

## Proof notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Poisson Galton–Watson survival probability: positivity, monotonicity, and continuity -/

section PoissonGWSurvival

/-- Every Poisson distribution on `ℕ` has finite first moment. -/
instance instHasFiniteOffspringMeanPoissonMeasure (r : ℝ≥0) :
    HasFiniteOffspringMean (poissonMeasure r) := by
  rw [hasFiniteOffspringMean_iff]
  exact ⟨inferInstance, by simpa using
    TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one⟩

/-- The offspring mean of `poissonMeasure r` is `(r : ℝ)`. -/
@[simp, grind =]
theorem offspringMean_poissonMeasure (r : ℝ≥0) :
    offspringMean (poissonMeasure r) = (r : ℝ) := by
  rw [offspringMean_def, TauCeti.Probability.integral_natCast_poissonMeasure]

/-- Subcritical and critical Poisson Galton–Watson processes become extinct almost surely. -/
theorem gwExtinctionProb_poissonMeasure_of_le_one {r : ℝ≥0} (hr : r ≤ 1) :
    gwExtinctionProb (poissonMeasure r) = 1 := by
  rcases lt_or_eq_of_le hr with hlt | rfl
  · have hsub : IsSubcriticalOffspring (poissonMeasure r) :=
      (isSubcriticalOffspring_iff _).mpr
        ⟨inferInstance, by simpa [offspringMean_poissonMeasure] using hlt⟩
    exact gwExtinctionProb_eq_one_of_isSubcriticalOffspring (poissonMeasure r)
  · have hcrit : IsCriticalOffspring (poissonMeasure 1) :=
      (isCriticalOffspring_iff _).mpr ⟨inferInstance, by simp [offspringMean_poissonMeasure]⟩
    have hlt1 : (poissonMeasure 1).real {1} < 1 := by
      rw [poissonMeasure_real_singleton]
      simp only [NNReal.coe_one, one_pow, mul_one, Nat.factorial_one, Nat.cast_one, div_one]
      exact Real.exp_lt_one_iff.mpr (by norm_num)
    exact gwExtinctionProb_eq_one_of_isCriticalOffspring (poissonMeasure 1) hlt1

/-- For `r ≤ 1`, the Poisson Galton–Watson survival probability vanishes. -/
theorem gwSurvivalProb_poissonMeasure_of_le_one {r : ℝ≥0} (hr : r ≤ 1) :
    gwSurvivalProb (poissonMeasure r) = 0 := by
  rw [gwSurvivalProb_def, gwExtinctionProb_poissonMeasure_of_le_one hr, sub_self]

/-- For `1 < r`, the Poisson Galton–Watson survival probability is strictly positive. -/
theorem gwSurvivalProb_poissonMeasure_pos {r : ℝ≥0} (hr : 1 < r) :
    0 < gwSurvivalProb (poissonMeasure r) := by
  have hsup : IsSupercriticalOffspring (poissonMeasure r) :=
    (isSupercriticalOffspring_iff _).mpr
      ⟨inferInstance, by simpa [offspringMean_poissonMeasure] using hr⟩
  exact gwSurvivalProb_pos_of_isSupercriticalOffspring (poissonMeasure r)

/-- Every Poisson Galton–Watson survival probability is strictly less than `1`. -/
theorem gwSurvivalProb_poissonMeasure_lt_one (r : ℝ≥0) :
    gwSurvivalProb (poissonMeasure r) < 1 := by
  have hq : gwExtinctionProb (poissonMeasure r) =
      Real.exp ((r : ℝ) * (gwExtinctionProb (poissonMeasure r) - 1)) := by
    rw [← TauCeti.Probability.pgf_poissonMeasure, pgf_gwExtinctionProb]
  rw [gwSurvivalProb_def]
  linarith [Real.exp_pos ((r : ℝ) * (gwExtinctionProb (poissonMeasure r) - 1)), hq]

/-- The Poisson survival probability `s = gwSurvivalProb (poissonMeasure r)` satisfies the
transcendental fixed-point equation `1 - s = exp (-r * s)`. -/
theorem one_sub_gwSurvivalProb_poissonMeasure_eq_exp (r : ℝ≥0) :
    1 - gwSurvivalProb (poissonMeasure r) =
      Real.exp (-(r : ℝ) * gwSurvivalProb (poissonMeasure r)) := by
  have hq := pgf_gwExtinctionProb (poissonMeasure r)
  rw [TauCeti.Probability.pgf_poissonMeasure] at hq
  have hs : gwExtinctionProb (poissonMeasure r) = 1 - gwSurvivalProb (poissonMeasure r) := by
    rw [gwSurvivalProb_def]; ring
  rw [hs] at hq
  exact hq.symm.trans (by ring_nf)

private lemma exp_convex_comb_lt {x y a b : ℝ} (hne : x ≠ y) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    Real.exp (a * x + b * y) < a * Real.exp x + b * Real.exp y := by
  let c := a * x + b * y
  have hxc : x - c ≠ 0 := by
    have : x - c = b * (x - y) := by dsimp [c]; linear_combination -x * hab
    rw [this]; exact mul_ne_zero hb.ne' (sub_ne_zero.mpr hne)
  have hyc : y - c ≠ 0 := by
    have : y - c = a * (y - x) := by dsimp [c]; linear_combination -y * hab
    rw [this]; exact mul_ne_zero ha.ne' (sub_ne_zero.mpr hne.symm)
  have h1 := mul_lt_mul_of_pos_left (Real.add_one_lt_exp hxc) ha
  have h2 := mul_lt_mul_of_pos_left (Real.add_one_lt_exp hyc) hb
  have hsum : a * (x - c + 1) + b * (y - c + 1) = 1 := by
    dsimp [c]; linear_combination (1 - c) * hab
  have hlt : 1 < a * Real.exp (x - c) + b * Real.exp (y - c) := by linarith
  have hmul := mul_lt_mul_of_pos_right hlt (Real.exp_pos c)
  calc
    Real.exp c = 1 * Real.exp c := (one_mul _).symm
    _ < (a * Real.exp (x - c) + b * Real.exp (y - c)) * Real.exp c := hmul
    _ = a * (Real.exp (x - c) * Real.exp c) + b * (Real.exp (y - c) * Real.exp c) := by ring
    _ = a * Real.exp x + b * Real.exp y := by
      rw [← Real.exp_add, ← Real.exp_add, sub_add_cancel, sub_add_cancel]

private lemma exp_neg_mul_lt_one_sub_of_lt_survival {r : ℝ≥0} (hr : 1 < r) {u : ℝ}
    (hu0 : 0 < u) (hus : u < gwSurvivalProb (poissonMeasure r)) :
    Real.exp (-(r : ℝ) * u) < 1 - u := by
  set s := gwSurvivalProb (poissonMeasure r)
  have hs0 : 0 < s := gwSurvivalProb_poissonMeasure_pos hr
  have hr0 : (0 : ℝ) < r := lt_trans zero_lt_one (by exact_mod_cast hr)
  have hb0 : 0 < u / s := div_pos hu0 hs0
  have ha0 : 0 < 1 - u / s := sub_pos.mpr ((div_lt_one hs0).mpr hus)
  have hconv := exp_convex_comb_lt (x := 0) (y := -(r : ℝ) * s) (ne_of_gt (by nlinarith))
    ha0 hb0 (by ring)
  have harg : (1 - u / s) * 0 + (u / s) * (-(r : ℝ) * s) = -(r : ℝ) * u := by
    field_simp [hs0.ne']; ring
  have hrhs : (1 - u / s) * Real.exp 0 + (u / s) * Real.exp (-(r : ℝ) * s) = 1 - u := by
    rw [Real.exp_zero, ← one_sub_gwSurvivalProb_poissonMeasure_eq_exp]
    field_simp [hs0.ne']; ring
  simpa only [harg, hrhs] using hconv

private lemma one_sub_lt_exp_neg_mul_of_survival_lt {r : ℝ≥0} (hr : 1 < r) {u : ℝ}
    (hsu : gwSurvivalProb (poissonMeasure r) < u) :
    1 - u < Real.exp (-(r : ℝ) * u) := by
  set s := gwSurvivalProb (poissonMeasure r)
  have hs0 : 0 < s := gwSurvivalProb_poissonMeasure_pos hr
  have hu0 : 0 < u := lt_trans hs0 hsu
  have hr0 : (0 : ℝ) < r := lt_trans zero_lt_one (by exact_mod_cast hr)
  have hb0 : 0 < s / u := div_pos hs0 hu0
  have ha0 : 0 < 1 - s / u := sub_pos.mpr ((div_lt_one hu0).mpr hsu)
  have hconv := exp_convex_comb_lt (x := 0) (y := -(r : ℝ) * u) (ne_of_gt (by nlinarith))
    ha0 hb0 (by ring)
  have harg : (1 - s / u) * 0 + (s / u) * (-(r : ℝ) * u) = -(r : ℝ) * s := by
    field_simp [hu0.ne']; ring
  rw [harg, Real.exp_zero, ← one_sub_gwSurvivalProb_poissonMeasure_eq_exp] at hconv
  have h1 : 1 - s = (1 - s / u) * 1 + (s / u) * (1 - u) := by field_simp [hu0.ne']; ring
  exact lt_of_mul_lt_mul_left (a := s / u) (by linarith) hb0.le

private lemma le_gwSurvivalProb_poissonMeasure_of_exp_le {r : ℝ≥0} {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hle : Real.exp (-(r : ℝ) * u) ≤ 1 - u) :
    u ≤ gwSurvivalProb (poissonMeasure r) := by
  have hq : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hpgf : TauCeti.Probability.pgf id (poissonMeasure r) (1 - u) ≤ 1 - u := by
    rw [TauCeti.Probability.pgf_poissonMeasure]
    simpa [show (r : ℝ) * (1 - u - 1) = -(r : ℝ) * u by ring] using hle
  have hext := gwExtinctionProb_le_of_pgf_le (poissonMeasure r) hq hpgf
  rw [gwSurvivalProb_def]; linarith

private lemma gwSurvivalProb_poissonMeasure_lt_of_lt_exp {r : ℝ≥0} {u : ℝ} (hu0 : 0 < u)
    (hlt : 1 - u < Real.exp (-(r : ℝ) * u)) :
    gwSurvivalProb (poissonMeasure r) < u := by
  rcases le_or_gt r 1 with hr | hr
  · simpa [gwSurvivalProb_poissonMeasure_of_le_one hr] using hu0
  · by_contra hnot
    push Not at hnot
    rcases eq_or_lt_of_le hnot with rfl | hlt'
    · linarith [one_sub_gwSurvivalProb_poissonMeasure_eq_exp r]
    · linarith [exp_neg_mul_lt_one_sub_of_lt_survival hr hu0 hlt']

/-- For `1 < r`, `gwSurvivalProb (poissonMeasure r)` is the unique root of
`1 - u = Real.exp (-r * u)` in `(0, 1]`. -/
theorem eq_gwSurvivalProb_poissonMeasure_of_mem_Ioc {r : ℝ≥0} (hr : 1 < r) {u : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) 1) (hfix : 1 - u = Real.exp (-(r : ℝ) * u)) :
    u = gwSurvivalProb (poissonMeasure r) := by
  rcases lt_trichotomy u (gwSurvivalProb (poissonMeasure r)) with hlt | heq | hgt
  · linarith [exp_neg_mul_lt_one_sub_of_lt_survival hr hu.1 hlt]
  · exact heq
  · linarith [one_sub_lt_exp_neg_mul_of_survival_lt hr hgt]

/-- On `[1, ∞)`, the Poisson Galton–Watson survival probability is strictly increasing. -/
theorem strictMonoOn_gwSurvivalProb_poissonMeasure :
    StrictMonoOn (fun r : ℝ≥0 ↦ gwSurvivalProb (poissonMeasure r)) (Ici 1) := by
  intro r₁ hr₁ r₂ _ hr₁₂
  dsimp only
  rcases eq_or_lt_of_le (show (1 : ℝ≥0) ≤ r₁ from hr₁) with rfl | hr₁_gt
  · rw [gwSurvivalProb_poissonMeasure_of_le_one le_rfl]
    exact gwSurvivalProb_poissonMeasure_pos hr₁₂
  · set s₁ := gwSurvivalProb (poissonMeasure r₁)
    have hs₁0 : 0 < s₁ := gwSurvivalProb_poissonMeasure_pos hr₁_gt
    have hs₁1 : s₁ < 1 := gwSurvivalProb_poissonMeasure_lt_one r₁
    have hexp : Real.exp (-(r₂ : ℝ) * s₁) < 1 - s₁ := by
      calc
        Real.exp (-(r₂ : ℝ) * s₁) < Real.exp (-(r₁ : ℝ) * s₁) := by
          apply Real.exp_lt_exp.mpr
          have hlt : (r₁ : ℝ) < (r₂ : ℝ) := by exact_mod_cast hr₁₂
          nlinarith
        _ = 1 - s₁ := (one_sub_gwSurvivalProb_poissonMeasure_eq_exp r₁).symm
    have hle := le_gwSurvivalProb_poissonMeasure_of_exp_le ⟨hs₁0.le, hs₁1.le⟩ hexp.le
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hfix := one_sub_gwSurvivalProb_poissonMeasure_eq_exp r₂
    rw [← heq] at hfix; linarith

/-- The Poisson Galton–Watson survival probability is monotone on `[0, ∞)`. -/
theorem monotone_gwSurvivalProb_poissonMeasure :
    Monotone (fun r : ℝ≥0 ↦ gwSurvivalProb (poissonMeasure r)) := by
  intro r₁ r₂ hr
  dsimp only
  rcases le_or_gt r₁ 1 with hr₁ | hr₁
  · rw [gwSurvivalProb_poissonMeasure_of_le_one hr₁]
    exact (gwSurvivalProb_mem_Icc (poissonMeasure r₂)).1
  · exact strictMonoOn_gwSurvivalProb_poissonMeasure.monotoneOn hr₁.le (hr₁.le.trans hr) hr

/-- The Poisson Galton–Watson survival probability `r ↦ gwSurvivalProb (poissonMeasure r)` is
continuous on `ℝ≥0`. -/
theorem continuous_gwSurvivalProb_poissonMeasure :
    Continuous (fun r : ℝ≥0 ↦ gwSurvivalProb (poissonMeasure r)) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  rcases lt_trichotomy r₀ 1 with hlt | rfl | hgt
  · filter_upwards [gt_mem_nhds hlt] with r hr
    rw [gwSurvivalProb_poissonMeasure_of_le_one hr.le,
      gwSurvivalProb_poissonMeasure_of_le_one hlt.le, dist_self]
    exact hε
  · let u : ℝ := min (1 / 2) (ε / 2)
    have hu0 : 0 < u := lt_min (by norm_num) (half_pos hε)
    have huε : u < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    have h1 : 1 - u < Real.exp (-((1 : ℝ≥0) : ℝ) * u) := by
      have hexp := Real.add_one_lt_exp (show -u ≠ 0 by linarith)
      simp only [NNReal.coe_one, neg_one_mul]; linarith
    have hcont : Continuous (fun r : ℝ≥0 ↦ Real.exp (-(r : ℝ) * u)) := by fun_prop
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds h1)] with r hr
    have hlt_u := gwSurvivalProb_poissonMeasure_lt_of_lt_exp hu0 hr
    rw [gwSurvivalProb_poissonMeasure_of_le_one le_rfl, Real.dist_eq, sub_zero,
      abs_of_nonneg (gwSurvivalProb_mem_Icc (poissonMeasure r)).1]
    exact lt_trans hlt_u huε
  · set s₀ := gwSurvivalProb (poissonMeasure r₀)
    have hs₀0 : 0 < s₀ := gwSurvivalProb_poissonMeasure_pos hgt
    have hs₀1 : s₀ < 1 := gwSurvivalProb_poissonMeasure_lt_one r₀
    let u₁ : ℝ := max (s₀ / 2) (s₀ - ε / 2)
    have hu₁0 : 0 < u₁ := lt_of_lt_of_le (half_pos hs₀0) (le_max_left _ _)
    have hu₁s : u₁ < s₀ := max_lt (half_lt_self hs₀0) (by linarith)
    have hexp₁ := exp_neg_mul_lt_one_sub_of_lt_survival hgt hu₁0 hu₁s
    let u₂ : ℝ := min 1 (s₀ + ε / 2)
    have hs₀u₂ : s₀ < u₂ := lt_min hs₀1 (by linarith)
    have hexp₂ := one_sub_lt_exp_neg_mul_of_survival_lt hgt hs₀u₂
    have hc₁ : Continuous (fun r : ℝ≥0 ↦ Real.exp (-(r : ℝ) * u₁)) := by fun_prop
    have hc₂ : Continuous (fun r : ℝ≥0 ↦ Real.exp (-(r : ℝ) * u₂)) := by fun_prop
    filter_upwards [hc₁.continuousAt.eventually (gt_mem_nhds hexp₁),
      hc₂.continuousAt.eventually (lt_mem_nhds hexp₂)] with r hr₁ hr₂
    have hlow :=
      le_gwSurvivalProb_poissonMeasure_of_exp_le ⟨hu₁0.le, hu₁s.le.trans hs₀1.le⟩ hr₁.le
    have hhigh := gwSurvivalProb_poissonMeasure_lt_of_lt_exp (lt_trans hs₀0 hs₀u₂) hr₂
    have hsub₁ : s₀ - ε / 2 ≤ u₁ := le_max_right _ _
    have hsub₂ : u₂ ≤ s₀ + ε / 2 := min_le_right _ _
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Continuity of the real-indexed Poisson survival probability
`c ↦ gwSurvivalProb (poissonMeasure c.toNNReal)`. -/
theorem continuous_gwSurvivalProb_poissonMeasure_toNNReal :
    Continuous (fun c : ℝ ↦ gwSurvivalProb (poissonMeasure c.toNNReal)) :=
  continuous_gwSurvivalProb_poissonMeasure.comp continuous_real_toNNReal

end PoissonGWSurvival

/-! ### 2. Binomial-vs-Poisson PGF domination and multi-root Galton–Watson progeny tails -/

section BinomialAndProgenyTail

/-- On `[0, 1]`, the probability generating function of `Bin(n, p)` is bounded above by that of
`Po(n * p)`. -/
theorem pgf_binomial_le_pgf_poissonMeasure (n : ℕ) (p : unitInterval) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    TauCeti.Probability.pgf id (binomial n p) s ≤
      TauCeti.Probability.pgf id (poissonMeasure ((n : ℝ) * (p : ℝ)).toNNReal) s := by
  rw [TauCeti.Probability.pgf_binomial, TauCeti.Probability.pgf_poissonMeasure,
    Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg n) p.2.1)]
  have hbase_le : 1 - (p : ℝ) + (p : ℝ) * s ≤ Real.exp ((p : ℝ) * (s - 1)) := by
    linarith [Real.add_one_le_exp ((p : ℝ) * (s - 1))]
  calc
    (1 - (p : ℝ) + (p : ℝ) * s) ^ n ≤ (Real.exp ((p : ℝ) * (s - 1))) ^ n :=
      pow_le_pow_left₀ (by nlinarith [p.2.1, p.2.2, hs.1]) hbase_le n
    _ = Real.exp ((n : ℝ) * ((p : ℝ) * (s - 1))) := (Real.exp_nat_mul _ n).symm
    _ = Real.exp ((n : ℝ) * (p : ℝ) * (s - 1)) := by ring_nf

/-- Exact extinction-probability domination: `Bin(n, p)` has extinction probability at most that
of `Po(n * p)`. -/
theorem gwExtinctionProb_binomial_le_poissonMeasure (n : ℕ) (p : unitInterval) :
    gwExtinctionProb (binomial n p) ≤
      gwExtinctionProb (poissonMeasure ((n : ℝ) * (p : ℝ)).toNNReal) := by
  set μP := poissonMeasure ((n : ℝ) * (p : ℝ)).toNNReal
  have hq : gwExtinctionProb μP ∈ Icc (0 : ℝ) 1 := gwExtinctionProb_mem_Icc μP
  exact gwExtinctionProb_le_of_pgf_le (binomial n p) hq
    ((pgf_binomial_le_pgf_poissonMeasure n p hq).trans_eq (pgf_gwExtinctionProb μP))

/-- Exact survival-probability lower bound: `Bin(n, p)` has survival probability at least that
of `Po(n * p)` for every `n : ℕ` and `p ∈ [0, 1]`. -/
theorem gwSurvivalProb_poissonMeasure_le_binomial (n : ℕ) (p : unitInterval) :
    gwSurvivalProb (poissonMeasure ((n : ℝ) * (p : ℝ)).toNNReal) ≤
      gwSurvivalProb (binomial n p) := by
  rw [gwSurvivalProb_def, gwSurvivalProb_def]
  linarith [gwExtinctionProb_binomial_le_poissonMeasure n p]

/-- Probability `gwProgenyTail μ m a` that `a` independent Galton–Watson trees with offspring
measure `μ` have combined total progeny at least `m`. -/
def gwProgenyTail (μ : Measure ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | m + 1, a + 1 => ∑' j : ℕ, μ.real {j} * gwProgenyTail μ m (a + j)

@[simp, grind =]
theorem gwProgenyTail_zero (μ : Measure ℕ) (a : ℕ) : gwProgenyTail μ 0 a = 1 := by
  simp [gwProgenyTail]

@[simp, grind =]
theorem gwProgenyTail_succ_zero (μ : Measure ℕ) (m : ℕ) :
    gwProgenyTail μ (m + 1) 0 = 0 := by
  simp [gwProgenyTail]

theorem gwProgenyTail_succ_succ (μ : Measure ℕ) (m a : ℕ) :
    gwProgenyTail μ (m + 1) (a + 1) =
      ∑' j : ℕ, μ.real {j} * gwProgenyTail μ m (a + j) := by
  simp [gwProgenyTail]

private lemma summable_measureReal_singleton_nat (μ : Measure ℕ) [IsFiniteMeasure μ] :
    Summable (fun j : ℕ ↦ μ.real {j}) := by
  simpa using (TauCeti.Probability.hasSum_pgf μ (t := 1) (by norm_num)).summable

private lemma tsum_measureReal_singleton_nat (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ∑' j : ℕ, μ.real {j} = 1 := by
  simpa [TauCeti.Probability.pgf_one] using
    (TauCeti.Probability.hasSum_pgf μ (t := 1) (by norm_num)).tsum_eq

/-- For any probability measure `μ` on `ℕ`, `gwProgenyTail μ m a ∈ [0, 1]`. -/
theorem gwProgenyTail_mem_Icc (μ : Measure ℕ) [IsProbabilityMeasure μ] (m a : ℕ) :
    gwProgenyTail μ m a ∈ Icc (0 : ℝ) 1 := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    cases a with
    | zero => simp
    | succ a =>
      rw [gwProgenyTail_succ_succ]
      have hsum := summable_measureReal_singleton_nat μ
      have hnn : ∀ j : ℕ, 0 ≤ μ.real {j} * gwProgenyTail μ m (a + j) :=
        fun j ↦ mul_nonneg measureReal_nonneg (ih (a + j)).1
      have hle : ∀ j : ℕ, μ.real {j} * gwProgenyTail μ m (a + j) ≤ μ.real {j} :=
        fun j ↦ mul_le_of_le_one_right measureReal_nonneg (ih (a + j)).2
      exact ⟨tsum_nonneg hnn, (Summable.tsum_le_tsum hle
        (Summable.of_nonneg_of_le hnn hle hsum) hsum).trans_eq
        (tsum_measureReal_singleton_nat μ)⟩

private lemma summable_mul_gwProgenyTail (μ : Measure ℕ) [IsProbabilityMeasure μ] (m a : ℕ) :
    Summable (fun j : ℕ ↦ μ.real {j} * gwProgenyTail μ m (a + j)) :=
  Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg measureReal_nonneg (gwProgenyTail_mem_Icc μ m (a + j)).1)
    (fun j ↦ mul_le_of_le_one_right measureReal_nonneg (gwProgenyTail_mem_Icc μ m (a + j)).2)
    (summable_measureReal_singleton_nat μ)

/-- Whenever `m ≤ a`, `a` roots already contribute at least `m` vertices, so
`gwProgenyTail μ m a = 1`. -/
theorem gwProgenyTail_eq_one_of_le (μ : Measure ℕ) [IsProbabilityMeasure μ] {m a : ℕ}
    (hma : m ≤ a) : gwProgenyTail μ m a = 1 := by
  induction m generalizing a with
  | zero => exact gwProgenyTail_zero μ a
  | succ m ih =>
    cases a with
    | zero => omega
    | succ a =>
      rw [gwProgenyTail_succ_succ]
      simp_rw [fun j : ℕ ↦ ih (a := a + j) (by omega), mul_one]
      exact tsum_measureReal_singleton_nat μ

/-- Finite-sum representation of `gwProgenyTail μ (m + 1) (a + 1)` using only the first `m - a`
point masses of `μ`. -/
theorem gwProgenyTail_succ_succ_eq_one_sub_sum (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (m a : ℕ) :
    gwProgenyTail μ (m + 1) (a + 1) =
      1 - ∑ j ∈ Finset.range (m - a), μ.real {j} * (1 - gwProgenyTail μ m (a + j)) := by
  have hs1 := summable_measureReal_singleton_nat μ
  have hs2 := summable_mul_gwProgenyTail μ m a
  have hdiff : ∑' j : ℕ, μ.real {j} * (1 - gwProgenyTail μ m (a + j)) =
      1 - gwProgenyTail μ (m + 1) (a + 1) := by
    calc
      ∑' j : ℕ, μ.real {j} * (1 - gwProgenyTail μ m (a + j))
        = ∑' j : ℕ, (μ.real {j} - μ.real {j} * gwProgenyTail μ m (a + j)) := by
            congr 1; ext j; ring
      _ = (∑' j : ℕ, μ.real {j}) - ∑' j : ℕ, μ.real {j} * gwProgenyTail μ m (a + j) :=
            hs1.tsum_sub hs2
      _ = 1 - gwProgenyTail μ (m + 1) (a + 1) := by
            rw [tsum_measureReal_singleton_nat μ, gwProgenyTail_succ_succ]
  have hfin : ∑' j : ℕ, μ.real {j} * (1 - gwProgenyTail μ m (a + j)) =
      ∑ j ∈ Finset.range (m - a), μ.real {j} * (1 - gwProgenyTail μ m (a + j)) :=
    tsum_eq_sum fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj
      rw [gwProgenyTail_eq_one_of_le μ (by omega : m ≤ a + j), sub_self, mul_zero]
  linarith

/-- `gwProgenyTail μ m` is monotone in the number of initial roots `a`. -/
theorem monotone_gwProgenyTail (μ : Measure ℕ) [IsProbabilityMeasure μ] (m : ℕ) :
    Monotone (gwProgenyTail μ m) := by
  induction m with
  | zero => intro _ _ _; simp
  | succ m ih =>
    intro a₁ a₂ ha
    cases a₁ with
    | zero => rw [gwProgenyTail_succ_zero]; exact (gwProgenyTail_mem_Icc μ (m + 1) a₂).1
    | succ a₁ =>
      cases a₂ with
      | zero => omega
      | succ a₂ =>
        rw [gwProgenyTail_succ_succ, gwProgenyTail_succ_succ]
        exact Summable.tsum_le_tsum
          (fun j ↦ mul_le_mul_of_nonneg_left (ih (by omega)) measureReal_nonneg)
          (summable_mul_gwProgenyTail μ m a₁) (summable_mul_gwProgenyTail μ m a₂)

/-- `gwProgenyTail μ · a` is antitone in the size threshold `m`. -/
theorem antitone_gwProgenyTail (μ : Measure ℕ) [IsProbabilityMeasure μ] (a : ℕ) :
    Antitone (fun m ↦ gwProgenyTail μ m a) := by
  have hstep : ∀ m b : ℕ, gwProgenyTail μ (m + 1) b ≤ gwProgenyTail μ m b := by
    intro m
    induction m with
    | zero => intro b; simpa using (gwProgenyTail_mem_Icc μ 1 b).2
    | succ m ih =>
      intro b
      cases b with
      | zero => simp
      | succ b =>
        rw [gwProgenyTail_succ_succ, gwProgenyTail_succ_succ]
        exact Summable.tsum_le_tsum
          (fun j ↦ mul_le_mul_of_nonneg_left (ih (b + j)) measureReal_nonneg)
          (summable_mul_gwProgenyTail μ (m + 1) b) (summable_mul_gwProgenyTail μ m b)
  exact antitone_nat_of_succ_le (fun m ↦ hstep m a)

private lemma one_sub_gwProgenyTail_le_gwExtinctionProb_pow (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (m a : ℕ) :
    1 - gwProgenyTail μ m a ≤ (gwExtinctionProb μ) ^ a := by
  induction m generalizing a with
  | zero => rw [gwProgenyTail_zero, sub_self]; exact pow_nonneg (gwExtinctionProb_mem_Icc μ).1 a
  | succ m ih =>
    cases a with
    | zero => simp
    | succ a =>
      have hq := gwExtinctionProb_mem_Icc μ
      have hq_abs : |gwExtinctionProb μ| ≤ 1 := abs_le.mpr ⟨by linarith [hq.1], hq.2⟩
      have hs1 := summable_measureReal_singleton_nat μ
      have hs2 := summable_mul_gwProgenyTail μ m a
      have hspgf := (TauCeti.Probability.hasSum_pgf μ hq_abs).summable
      have hdiff : 1 - gwProgenyTail μ (m + 1) (a + 1) =
          ∑' j : ℕ, μ.real {j} * (1 - gwProgenyTail μ m (a + j)) := by
        calc
          1 - gwProgenyTail μ (m + 1) (a + 1)
            = (∑' j : ℕ, μ.real {j}) - ∑' j : ℕ, μ.real {j} * gwProgenyTail μ m (a + j) := by
                rw [tsum_measureReal_singleton_nat μ, gwProgenyTail_succ_succ]
          _ = ∑' j : ℕ, (μ.real {j} - μ.real {j} * gwProgenyTail μ m (a + j)) :=
                (hs1.tsum_sub hs2).symm
          _ = ∑' j : ℕ, μ.real {j} * (1 - gwProgenyTail μ m (a + j)) := by
                congr 1; ext j; ring
      rw [hdiff]
      have hs_lhs : Summable (fun j : ℕ ↦ μ.real {j} * (1 - gwProgenyTail μ m (a + j))) :=
        Summable.of_nonneg_of_le
          (fun j ↦ mul_nonneg measureReal_nonneg
            (sub_nonneg.mpr (gwProgenyTail_mem_Icc μ m (a + j)).2))
          (fun j ↦ mul_le_of_le_one_right measureReal_nonneg
            (by linarith [(gwProgenyTail_mem_Icc μ m (a + j)).1])) hs1
      have hs_rhs : Summable (fun j : ℕ ↦ μ.real {j} * (gwExtinctionProb μ) ^ (a + j)) :=
        (hspgf.mul_left ((gwExtinctionProb μ) ^ a)).congr fun j ↦ by rw [pow_add]; ring
      calc
        ∑' j : ℕ, μ.real {j} * (1 - gwProgenyTail μ m (a + j))
          ≤ ∑' j : ℕ, μ.real {j} * (gwExtinctionProb μ) ^ (a + j) :=
            Summable.tsum_le_tsum
              (fun j ↦ mul_le_mul_of_nonneg_left (ih (a + j)) measureReal_nonneg) hs_lhs hs_rhs
        _ = ∑' j : ℕ, (gwExtinctionProb μ) ^ a * (μ.real {j} * (gwExtinctionProb μ) ^ j) := by
            congr 1; ext j; rw [pow_add]; ring
        _ = (gwExtinctionProb μ) ^ a * ∑' j : ℕ, μ.real {j} * (gwExtinctionProb μ) ^ j :=
            tsum_mul_left
        _ = (gwExtinctionProb μ) ^ (a + 1) := by
            rw [← TauCeti.Probability.pgf_eq_tsum μ hq_abs, pgf_gwExtinctionProb μ, pow_succ]

/-- Uniform survival lower bound: for every threshold `m : ℕ`, `gwProgenyTail μ m 1` is at least
`gwSurvivalProb μ`. -/
theorem gwSurvivalProb_le_gwProgenyTail (μ : Measure ℕ) [IsProbabilityMeasure μ] (m : ℕ) :
    gwSurvivalProb μ ≤ gwProgenyTail μ m 1 := by
  have h := one_sub_gwProgenyTail_le_gwExtinctionProb_pow μ m 1
  rw [pow_one] at h; rw [gwSurvivalProb_def]; linarith

private lemma ulamHarrisBallSize_mono_radius (ω : List ℕ → ℕ) :
    Monotone (ulamHarrisBallSize ω) := fun _ _ hR ↦ by
  simp only [ulamHarrisBallSize_eq_sum]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hR 1))

private lemma ulamHarrisBallSize_succ_eq_root_shift (ω : List ℕ → ℕ) (R : ℕ) :
    ulamHarrisBallSize ω (R + 1) =
      1 + ∑ r ∈ Finset.range (ω []), ulamHarrisBallSize (ulamHarrisShift [r] ω) R := by
  rw [ulamHarrisBallSize_eq_sum, Finset.sum_range_succ', ulamHarrisGenSize_zero]
  simp_rw [ulamHarrisGenSize_succ_eq_sum_ulamHarrisShift, ulamHarrisBallSize_eq_sum]
  rw [Finset.sum_comm, add_comm]

private lemma natCast_le_encard_ulamHarrisAliveSet_iff (ω : List ℕ → ℕ) (m : ℕ) :
    (m : ℕ∞) ≤ (ulamHarrisAliveSet ω).encard ↔ ∃ R : ℕ, m ≤ ulamHarrisBallSize ω R := by
  constructor
  · intro hm
    by_cases hfin : (ulamHarrisAliveSet ω).Finite
    · let F : Finset (List ℕ) := hfin.toFinset
      have hcard : m ≤ F.card := by
        have henc : (ulamHarrisAliveSet ω).encard = (F.card : ℕ∞) := by
          rw [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
        rw [henc] at hm; exact_mod_cast hm
      refine ⟨F.sup List.length, hcard.trans ?_⟩
      rw [ulamHarrisBallSize_apply]
      refine Finset.card_le_card fun u hu ↦ mem_ulamHarrisBallFinset.mpr
        ⟨Finset.le_sup hu, mem_ulamHarrisAliveSet_iff.mp (hfin.mem_toFinset.mp hu)⟩
    · have hpos := (infinite_ulamHarrisAliveSet_iff_forall_ulamHarrisGenSize_pos ω).mp hfin
      refine ⟨m, ?_⟩
      rw [ulamHarrisBallSize_eq_sum]
      calc
        m ≤ m + 1 := Nat.le_succ m
        _ = ∑ _n ∈ Finset.range (m + 1), 1 := by simp
        _ ≤ ∑ n ∈ Finset.range (m + 1), ulamHarrisGenSize ω n :=
          Finset.sum_le_sum fun n _ ↦ Nat.succ_le_of_lt (hpos n)
  · rintro ⟨R, hR⟩
    have hsub : (ulamHarrisBallFinset ω R : Set (List ℕ)) ⊆ ulamHarrisAliveSet ω := fun u hu ↦
      mem_ulamHarrisAliveSet_iff.mpr (mem_ulamHarrisBallFinset.mp (Finset.mem_coe.mp hu)).2
    calc
      (m : ℕ∞) ≤ ((ulamHarrisBallFinset ω R).card : ℕ∞) := by
        rw [← ulamHarrisBallSize_apply]; exact_mod_cast hR
      _ = (ulamHarrisBallFinset ω R : Set (List ℕ)).encard :=
        (Set.encard_coe_eq_coe_finsetCard _).symm
      _ ≤ (ulamHarrisAliveSet ω).encard := Set.encard_le_encard hsub

private def spliceSeq {α : Type*} (j : ℕ) (p : (ℕ → α) × (ℕ → α)) (k : ℕ) : α :=
  if k < j then p.1 k else p.2 (k - j)

private lemma measurable_spliceSeq {α : Type*} [MeasurableSpace α] (j : ℕ) :
    Measurable (spliceSeq (α := α) j) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  by_cases hkj : k < j
  · simp only [spliceSeq, hkj, ↓reduceIte]
    exact (measurable_pi_apply k).comp measurable_fst
  · simp only [spliceSeq, hkj, ↓reduceIte]
    exact (measurable_pi_apply (k - j)).comp measurable_snd

private lemma map_spliceSeq_prod_infinitePi {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (j : ℕ) :
    ((Measure.infinitePi fun _ : ℕ ↦ ν).prod
      (Measure.infinitePi fun _ : ℕ ↦ ν)).map (spliceSeq j) =
      Measure.infinitePi fun _ : ℕ ↦ ν := by
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  classical
  let s₁ : Finset ℕ := s.filter (· < j)
  let s₂ : Finset ℕ := (s.filter (j ≤ ·)).image (· - j)
  have hpre : spliceSeq j ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi (s₁ : Set ℕ) t ×ˢ Set.pi (s₂ : Set ℕ) (fun i ↦ t (i + j)) := by
    ext ⟨x, y⟩
    simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, s₁, s₂, Finset.mem_filter,
      Finset.mem_image, spliceSeq]
    constructor
    · intro h
      refine ⟨fun k hk ↦ by simpa [hk.2] using h k hk.1, ?_⟩
      rintro i ⟨k, ⟨hks, hjk⟩, rfl⟩
      have hnot : ¬ k < j := not_lt.mpr hjk
      have hval := h k hks
      simp only [hnot, ↓reduceIte] at hval
      rwa [Nat.sub_add_cancel hjk]
    · rintro ⟨hx, hy⟩ k hks
      by_cases hkj : k < j
      · simp only [hkj, ↓reduceIte]; exact hx k ⟨hks, hkj⟩
      · simp only [hkj, ↓reduceIte]
        have hjk : j ≤ k := not_lt.mp hkj
        simpa [Nat.sub_add_cancel hjk] using hy (k - j) ⟨k, ⟨hks, hjk⟩, rfl⟩
  rw [Measure.map_apply (measurable_spliceSeq j)
      (MeasurableSet.pi s.countable_toSet fun k _ ↦ ht k),
    hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun k _ ↦ ht k),
    Measure.infinitePi_pi _ (fun i _ ↦ ht (i + j))]
  have hpart : s = s₁ ∪ (s.filter (j ≤ ·)) := by
    ext k; simp only [s₁, Finset.mem_union, Finset.mem_filter]
    by_cases hkj : k < j <;> simp [hkj, not_lt.mp]
  have hdisj : Disjoint s₁ (s.filter (j ≤ ·)) :=
    Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
      simp only [s₁, Finset.mem_filter] at hk₁ hk₂; omega
  have hs₂ : ∏ i ∈ s₂, ν (t (i + j)) = ∏ k ∈ s.filter (j ≤ ·), ν (t k) := by
    rw [Finset.prod_image]
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Nat.sub_add_cancel (Finset.mem_filter.mp hk).2]
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
      dsimp only at heq
      omega
  rw [hs₂, ← Finset.prod_union hdisj, ← hpart]

private def consSeq {α : Type*} (p : α × (ℕ → α)) : ℕ → α
  | 0 => p.1
  | i + 1 => p.2 i

private lemma map_head_tail_infinitePi {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] :
    (Measure.infinitePi fun _ : ℕ ↦ ν).map (fun τ : ℕ → α ↦ (τ 0, fun i : ℕ ↦ τ (i + 1))) =
      ν.prod (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  have hm_cons : Measurable (consSeq (α := α)) :=
    measurable_pi_iff.mpr fun
      | 0 => measurable_fst
      | i + 1 => (measurable_pi_apply i).comp measurable_snd
  have hm_ht : Measurable (fun τ : ℕ → α ↦ (τ 0, fun i : ℕ ↦ τ (i + 1))) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i + 1))
  have hmap_cons : (ν.prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map consSeq =
      Measure.infinitePi fun _ : ℕ ↦ ν := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    classical
    let S₀ : Set α := if 0 ∈ s then t 0 else univ
    let s' : Finset ℕ := (s.erase 0).image (· - 1)
    have hpre : consSeq ⁻¹' Set.pi (s : Set ℕ) t =
        S₀ ×ˢ Set.pi (s' : Set ℕ) (fun i ↦ t (i + 1)) := by
      ext ⟨a, y⟩
      simp only [mem_preimage, Set.mem_pi, mem_prod, S₀, s', Finset.mem_coe, Finset.mem_image,
        Finset.mem_erase]
      refine ⟨fun h ↦ ⟨by split_ifs with h0; exacts [h 0 h0, trivial], ?_⟩,
        fun ⟨ha, hy⟩ k hk ↦ ?_⟩
      · rintro i ⟨k, ⟨hk0, hks⟩, rfl⟩
        cases k with
        | zero => exact (hk0 rfl).elim
        | succ k => exact h (k + 1) hks
      · cases k with
        | zero => simpa [consSeq, hk] using ha
        | succ k => exact hy k ⟨k + 1, ⟨Nat.succ_ne_zero k, hk⟩, rfl⟩
    rw [Measure.map_apply hm_cons (MeasurableSet.pi s.countable_toSet fun k _ ↦ ht k), hpre,
      Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ ↦ ht (i + 1))]
    have hs' : ∏ i ∈ s', ν (t (i + 1)) = ∏ k ∈ s.erase 0, ν (t k) := by
      rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hk0 := (Finset.mem_erase.mp hk).1
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_coe, Finset.mem_erase] at hk₁ hk₂
        dsimp only at heq
        omega
    rw [hs']
    by_cases h0 : 0 ∈ s
    · simpa [S₀, h0] using Finset.mul_prod_erase s (fun k ↦ ν (t k)) h0
    · simp [S₀, h0]
  conv_lhs =>
    rw [← hmap_cons, Measure.map_map hm_ht hm_cons,
      show (fun τ : ℕ → α ↦ (τ 0, fun i : ℕ ↦ τ (i + 1))) ∘ consSeq = id from
        funext fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl), Measure.map_id]

private def gwForestBallEvent (m a : ℕ) : Set (ℕ → List ℕ → ℕ) :=
  ⋃ R : ℕ, {τ | m ≤ ∑ i ∈ Finset.range a, ulamHarrisBallSize (τ i) R}

private lemma measurableSet_gwForestBallEvent (m a : ℕ) :
    MeasurableSet (gwForestBallEvent m a) :=
  MeasurableSet.iUnion fun R ↦
    (Finset.measurable_sum (Finset.range a) fun i _ ↦
      (measurable_ulamHarrisBallSize R).comp (measurable_pi_apply i)) measurableSet_Ici

private lemma gwForestBallEvent_succ_succ_iff (m a : ℕ) (τ : ℕ → List ℕ → ℕ) :
    τ ∈ gwForestBallEvent (m + 1) (a + 1) ↔
      spliceSeq (τ 0 []) (fun r ↦ ulamHarrisShift [r] (τ 0), fun i ↦ τ (i + 1)) ∈
        gwForestBallEvent m (τ 0 [] + a) := by
  have hsum_splice : ∀ R : ℕ,
      ∑ k ∈ Finset.range (τ 0 [] + a),
        ulamHarrisBallSize
          (spliceSeq (τ 0 []) (fun r ↦ ulamHarrisShift [r] (τ 0), fun i ↦ τ (i + 1)) k) R =
      (∑ r ∈ Finset.range (τ 0 []), ulamHarrisBallSize (ulamHarrisShift [r] (τ 0)) R) +
        ∑ i ∈ Finset.range a, ulamHarrisBallSize (τ (i + 1)) R := fun R ↦ by
    rw [Finset.sum_range_add]
    congr 1
    · exact Finset.sum_congr rfl fun r hr ↦ by simp [spliceSeq, Finset.mem_range.mp hr]
    · exact Finset.sum_congr rfl fun i _ ↦ by
        simp [spliceSeq, show ¬ (τ 0 [] + i < τ 0 []) by omega]
  simp only [gwForestBallEvent, mem_iUnion, Set.mem_ofPred_eq, hsum_splice]
  constructor
  · rintro ⟨R, hR⟩
    rw [Finset.sum_range_succ'] at hR
    have h0 := ulamHarrisBallSize_mono_radius (τ 0) (Nat.le_succ R)
    rw [ulamHarrisBallSize_succ_eq_root_shift] at h0
    exact ⟨R, by omega⟩
  · rintro ⟨R, hR⟩
    refine ⟨R + 1, ?_⟩
    rw [Finset.sum_range_succ', ulamHarrisBallSize_succ_eq_root_shift]
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range a) ↦
      ulamHarrisBallSize_mono_radius (τ (i + 1)) (Nat.le_succ R)
    simp_rw [Nat.succ_eq_add_one] at h1
    omega

private lemma infinitePi_gwTreeMeasure_real_gwForestBallEvent (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (m a : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ gwTreeMeasure μ).real (gwForestBallEvent m a) =
      gwProgenyTail μ m a := by
  set P := Measure.infinitePi fun _ : ℕ ↦ gwTreeMeasure μ
  induction m generalizing a with
  | zero =>
    rw [show gwForestBallEvent 0 a = Set.univ by ext τ; simp [gwForestBallEvent],
      probReal_univ, gwProgenyTail_zero]
  | succ m ih =>
    cases a with
    | zero =>
      rw [show gwForestBallEvent (m + 1) 0 = ∅ by ext τ; simp [gwForestBallEvent],
        measureReal_empty, gwProgenyTail_succ_zero]
    | succ a =>
      let φ₁ : (ℕ → List ℕ → ℕ) → (List ℕ → ℕ) × (ℕ → List ℕ → ℕ) :=
        fun τ ↦ (τ 0, fun i ↦ τ (i + 1))
      let φ₂ : (List ℕ → ℕ) → ℕ × (ℕ → List ℕ → ℕ) :=
        fun ω ↦ (ω [], fun r ↦ ulamHarrisShift [r] ω)
      let eAssoc :=
        @MeasurableEquiv.prodAssoc ℕ (ℕ → List ℕ → ℕ) (ℕ → List ℕ → ℕ) _ _ _
      let Φ : (ℕ → List ℕ → ℕ) → ℕ × ((ℕ → List ℕ → ℕ) × (ℕ → List ℕ → ℕ)) :=
        eAssoc ∘ Prod.map φ₂ id ∘ φ₁
      have hm₁ : Measurable φ₁ :=
        (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i + 1))
      have hm₂ : Measurable φ₂ :=
        (measurable_pi_apply []).prodMk
          (measurable_pi_iff.mpr fun r ↦ measurable_ulamHarrisShift [r])
      have hΦ_meas : Measurable Φ :=
        eAssoc.measurable.comp ((hm₂.prodMap measurable_id).comp hm₁)
      have hΦ_map : P.map Φ = μ.prod (P.prod P) := by
        rw [← Measure.map_map eAssoc.measurable ((hm₂.prodMap measurable_id).comp hm₁),
          ← Measure.map_map (hm₂.prodMap measurable_id) hm₁,
          map_head_tail_infinitePi (gwTreeMeasure μ),
          ← Measure.map_prod_map (gwTreeMeasure μ) P hm₂ measurable_id,
          gwTreeMeasure_map_root_shift μ, Measure.map_id]
        exact (measurePreserving_prodAssoc μ P P).map_eq
      let E : Set (ℕ × ((ℕ → List ℕ → ℕ) × (ℕ → List ℕ → ℕ))) :=
        {q | spliceSeq q.1 q.2 ∈ gwForestBallEvent m (q.1 + a)}
      have hE_meas : MeasurableSet E := by
        have hE_eq : E = ⋃ j : ℕ, ({j} : Set ℕ) ×ˢ
            ((spliceSeq j) ⁻¹' gwForestBallEvent m (j + a)) := by
          ext ⟨j₀, p⟩
          simp only [E, Set.mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff,
            mem_preimage]
          exact ⟨fun h ↦ ⟨j₀, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩
        rw [hE_eq]
        refine MeasurableSet.iUnion fun j ↦ ?_
        exact (measurableSet_singleton j).prod
          ((measurableSet_gwForestBallEvent m (j + a)).preimage (measurable_spliceSeq j))
      have hpre : gwForestBallEvent (m + 1) (a + 1) = Φ ⁻¹' E := by
        ext τ
        exact gwForestBallEvent_succ_succ_iff m a τ
      have hslice : ∀ j : ℕ,
          (P.prod P) (Prod.mk j ⁻¹' E) = ENNReal.ofReal (gwProgenyTail μ m (a + j)) := fun j ↦ by
        have hpre_j : Prod.mk j ⁻¹' E = (spliceSeq j) ⁻¹' gwForestBallEvent m (j + a) := by
          ext p; rfl
        have hr : (P.prod P).real ((spliceSeq j) ⁻¹' gwForestBallEvent m (j + a)) =
            gwProgenyTail μ m (a + j) := by
          rw [Measure.real,
            ← Measure.map_apply (measurable_spliceSeq j)
              (measurableSet_gwForestBallEvent m (j + a)),
            map_spliceSeq_prod_infinitePi (gwTreeMeasure μ) j, ← Measure.real, ih (j + a),
            add_comm j a]
        rw [hpre_j, ← hr, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [hpre, Measure.real, ← Measure.map_apply hΦ_meas hE_meas, hΦ_map,
        Measure.prod_apply hE_meas]
      simp_rw [hslice]
      have hint : Integrable (fun j : ℕ ↦ gwProgenyTail μ m (a + j)) μ :=
        Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun j ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (gwProgenyTail_mem_Icc μ m (a + j)).1]
            exact (gwProgenyTail_mem_Icc μ m (a + j)).2)
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun j ↦ (gwProgenyTail_mem_Icc μ m (a + j)).1),
        integral_countable hint]
      simp_rw [smul_eq_mul]
      rw [ENNReal.toReal_ofReal (tsum_nonneg fun j ↦
        mul_nonneg measureReal_nonneg (gwProgenyTail_mem_Icc μ m (a + j)).1),
        gwProgenyTail_succ_succ]

/-- Tree-measure representation of `gwProgenyTail μ m 1`: it equals the probability under
`gwTreeMeasure μ` that the alive Galton–Watson tree has at least `m` vertices. -/
theorem gwProgenyTail_eq_gwTreeMeasure_real_encard (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (m : ℕ) :
    gwProgenyTail μ m 1 =
      (gwTreeMeasure μ).real {ω | (m : ℕ∞) ≤ (ulamHarrisAliveSet ω).encard} := by
  rw [← infinitePi_gwTreeMeasure_real_gwForestBallEvent μ m 1]
  have hpre : gwForestBallEvent m 1 =
      (fun τ : ℕ → List ℕ → ℕ ↦ τ 0) ⁻¹' {ω | (m : ℕ∞) ≤ (ulamHarrisAliveSet ω).encard} := by
    ext τ
    simp only [gwForestBallEvent, mem_iUnion, Finset.sum_range_one, Set.mem_ofPred_eq,
      mem_preimage, natCast_le_encard_ulamHarrisAliveSet_iff]
  have hmeas_ball :
      MeasurableSet {ω : List ℕ → ℕ | (m : ℕ∞) ≤ (ulamHarrisAliveSet ω).encard} := by
    rw [show {ω : List ℕ → ℕ | (m : ℕ∞) ≤ (ulamHarrisAliveSet ω).encard} =
      ⋃ R : ℕ, {ω | m ≤ ulamHarrisBallSize ω R} by
        ext ω; simp [natCast_le_encard_ulamHarrisAliveSet_iff]]
    exact MeasurableSet.iUnion fun R ↦ (measurable_ulamHarrisBallSize R) measurableSet_Ici
  rw [hpre, Measure.real, Measure.real, ← Measure.map_apply (measurable_pi_apply 0) hmeas_ball,
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gwTreeMeasure μ) 0).map_eq]

/-- As the progeny threshold `m → ∞`, `gwProgenyTail μ m 1` decreases to `gwSurvivalProb μ`. -/
theorem tendsto_gwProgenyTail_one (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Tendsto (fun m : ℕ ↦ gwProgenyTail μ m 1) atTop (𝓝 (gwSurvivalProb μ)) := by
  simp_rw [gwProgenyTail_eq_gwTreeMeasure_real_encard]
  let S : ℕ → Set (List ℕ → ℕ) := fun m ↦ {ω | (m : ℕ∞) ≤ (ulamHarrisAliveSet ω).encard}
  have hS_meas : ∀ m : ℕ, MeasurableSet (S m) := fun m ↦ by
    rw [show S m = ⋃ R : ℕ, {ω | m ≤ ulamHarrisBallSize ω R} by
      ext ω; simp [S, natCast_le_encard_ulamHarrisAliveSet_iff]]
    exact MeasurableSet.iUnion fun R ↦ (measurable_ulamHarrisBallSize R) measurableSet_Ici
  have hS_anti : Antitone S := fun m₁ m₂ hm ω hω ↦
    le_trans (show (m₁ : ℕ∞) ≤ (m₂ : ℕ∞) by exact_mod_cast hm) hω
  have hS_inter : (⋂ m : ℕ, S m) = {ω | HasInfiniteUlamHarrisRay ω} := by
    ext ω
    simp only [S, mem_iInter, Set.mem_ofPred_eq,
      hasInfiniteUlamHarrisRay_iff_infinite_ulamHarrisAliveSet]
    refine ⟨fun hall ↦ ?_, fun hinf m ↦ by rw [hinf.encard_eq]; exact le_top⟩
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let F : Finset (List ℕ) := hfin.toFinset
    have hcard : (ulamHarrisAliveSet ω).encard = (F.card : ℕ∞) := by
      rw [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
    have hle := hall (F.card + 1)
    rw [hcard] at hle
    exact absurd (Nat.cast_le.mp hle) (by omega)
  have ht := tendsto_measure_iInter_atTop (μ := gwTreeMeasure μ)
    (fun m ↦ (hS_meas m).nullMeasurableSet) hS_anti ⟨0, measure_ne_top _ _⟩
  rw [hS_inter] at ht
  rw [← gwTreeMeasure_real_hasInfiniteUlamHarrisRay μ]
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter ι} (s : Finset α)
    {f : α → ι → ℝ} {g : α → ℝ} (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun i ↦ ∑ a ∈ s, f a i) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Pointwise convergence of offspring point masses implies convergence of `gwProgenyTail` at
every fixed threshold `m` and root count `a`. -/
theorem tendsto_gwProgenyTail_of_forall_tendsto_singleton {ι : Type*} {l : Filter ι}
    {μ : ι → Measure ℕ} [∀ i, IsProbabilityMeasure (μ i)] {ν : Measure ℕ}
    [IsProbabilityMeasure ν]
    (h : ∀ j : ℕ, Tendsto (fun i ↦ (μ i).real {j}) l (𝓝 (ν.real {j}))) (m a : ℕ) :
    Tendsto (fun i ↦ gwProgenyTail (μ i) m a) l (𝓝 (gwProgenyTail ν m a)) := by
  induction m generalizing a with
  | zero => simp [tendsto_const_nhds]
  | succ m ih =>
    cases a with
    | zero => simp [tendsto_const_nhds]
    | succ a =>
      simp_rw [gwProgenyTail_succ_succ_eq_one_sub_sum]
      refine tendsto_const_nhds.sub (tendsto_finset_sum_real _ fun j _ ↦ ?_)
      exact (h j).mul (tendsto_const_nhds.sub (ih (a + j)))

/-- Fixed-threshold binomial-to-Poisson convergence of `gwProgenyTail`: when `n * p n → r`,
`gwProgenyTail (binomial n (p n)) m a → gwProgenyTail (poissonMeasure r) m a`. -/
theorem tendsto_gwProgenyTail_binomial_poissonMeasure {p : ℕ → unitInterval} {r : ℝ≥0}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop (𝓝 (r : ℝ))) (m a : ℕ) :
    Tendsto (fun n : ℕ ↦ gwProgenyTail (binomial n (p n)) m a) atTop
      (𝓝 (gwProgenyTail (poissonMeasure r) m a)) :=
  tendsto_gwProgenyTail_of_forall_tendsto_singleton
    ((tendsto_iff_forall_tendsto_singleton_anyFilter
      (μ := fun n ↦ (binomial n (p n)).toProbabilityMeasure)
      (ν := (poissonMeasure r).toProbabilityMeasure) (l := atTop)).mp
      (tendsto_binomial_poissonMeasure hp)) m a

/-- Joint binomial-to-Poisson survival limit: when `Δ * p Δ → r` and the size threshold
`m Δ → ∞`, `gwProgenyTail (binomial Δ (p Δ)) (m Δ) 1` converges to
`gwSurvivalProb (poissonMeasure r)`. -/
theorem tendsto_gwProgenyTail_binomial_atTop_poissonMeasure {p : ℕ → unitInterval} {r : ℝ≥0}
    (hp : Tendsto (fun Δ : ℕ ↦ (Δ : ℝ) * (p Δ : ℝ)) atTop (𝓝 (r : ℝ))) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) :
    Tendsto (fun Δ : ℕ ↦ gwProgenyTail (binomial Δ (p Δ)) (m Δ) 1) atTop
      (𝓝 (gwSurvivalProb (poissonMeasure r))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlow_lim : Tendsto
      (fun Δ : ℕ ↦ gwSurvivalProb (poissonMeasure ((Δ : ℝ) * (p Δ : ℝ)).toNNReal))
      atTop (𝓝 (gwSurvivalProb (poissonMeasure r))) := by
    have hc := (continuous_gwSurvivalProb_poissonMeasure_toNNReal.tendsto (r : ℝ)).comp hp
    rw [Real.toNNReal_coe] at hc
    exact hc
  rcases ((Metric.tendsto_nhds.mp (tendsto_gwProgenyTail_one (poissonMeasure r)))
    (ε / 2) (half_pos hε)).exists with ⟨M, hM_dist⟩
  rw [Real.dist_eq, abs_lt] at hM_dist
  have hbinM : ∀ᶠ Δ : ℕ in atTop,
      gwProgenyTail (binomial Δ (p Δ)) M 1 < gwProgenyTail (poissonMeasure r) M 1 + ε / 2 := by
    filter_upwards [(Metric.tendsto_nhds.mp
      (tendsto_gwProgenyTail_binomial_poissonMeasure hp M 1)) (ε / 2) (half_pos hε)] with Δ hΔ
    rw [Real.dist_eq, abs_lt] at hΔ; linarith
  have hlow_ev : ∀ᶠ Δ : ℕ in atTop,
      gwSurvivalProb (poissonMeasure r) - ε <
        gwSurvivalProb (poissonMeasure ((Δ : ℝ) * (p Δ : ℝ)).toNNReal) := by
    filter_upwards [(Metric.tendsto_nhds.mp hlow_lim) ε hε] with Δ hΔ
    rw [Real.dist_eq, abs_lt] at hΔ; linarith
  filter_upwards [hm.eventually (eventually_ge_atTop M), hbinM, hlow_ev] with Δ hMΔ hupper hlower
  have hle_M := antitone_gwProgenyTail (binomial Δ (p Δ)) 1 hMΔ
  have hge_surv := (gwSurvivalProb_poissonMeasure_le_binomial Δ (p Δ)).trans
    (gwSurvivalProb_le_gwProgenyTail (binomial Δ (p Δ)) (m Δ))
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end BinomialAndProgenyTail

/-! ### 3. Concrete Poisson Galton–Watson regime witnesses -/

section PoissonWitnesses

/-- Supercritical witness at mean `2`: `gwSurvivalProb (poissonMeasure 2) > 0`. -/
theorem gwSurvivalProb_poissonMeasure_two_pos :
    0 < gwSurvivalProb (poissonMeasure 2) :=
  gwSurvivalProb_poissonMeasure_pos (by norm_num)

/-- Subcritical witness at mean `1 / 2`: `gwSurvivalProb (poissonMeasure (1 / 2)) = 0`. -/
theorem gwSurvivalProb_poissonMeasure_half :
    gwSurvivalProb (poissonMeasure (1 / 2)) = 0 :=
  gwSurvivalProb_poissonMeasure_of_le_one (by norm_num)

end PoissonWitnesses

end ProbabilityTheory
