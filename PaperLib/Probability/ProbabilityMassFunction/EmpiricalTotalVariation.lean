module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.Concentration.BoundedDifferences
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Total Variation Distance and Empirical Distributions on Finite `PMF`s

This module develops finite event probabilities, the probabilistic total variation distance
`PMF.tvDist` (normalized to `[0, 1]`, half of Mathlib's `MeasureTheory.tvDist`), Scheffé's
identity, variational characterizations over all events and over half-size subsets, Pinsker's
inequality against Kullback–Leibler divergence, and bounded-differences estimates for empirical
distributions `PMF.empirical`.

1. **Event probabilities (`PMF.eventProb`)**: real-valued probabilities of finite subsets
   `B : Finset α`, algebraic properties (empty set, universe, singletons, bounds, complements,
   disjoint unions, monotonicity), agreement with `Measure.real`, and evaluation on the uniform
   distribution `PMF.uniformFintype`.
2. **Probabilistic total variation distance (`PMF.tvDist`)**: half the `ℓ¹` distance between point
   masses, exact bridge to `MeasureTheory.tvDist p.toMeasure q.toMeasure / 2`, bounds in `[0, 1]`,
   and metric axioms (reflexivity, symmetry, definiteness, triangle inequality).
3. **Scheffé's identity, variational characterizations, and Pinsker's inequality**: equality with
   the positive-part sum, uniform bound `|p.eventProb B - q.eventProb B| ≤ p.tvDist q`, existence
   of an attaining subset of cardinality at most `Fintype.card α / 2`, finite-supremum formulas
   over all subsets and over subsets of cardinality at most `Fintype.card α / 2`, and Pinsker's
   inequality in extended and real forms.
4. **Empirical distributions and bounded differences (`PMF.empirical`)**: empirical `PMF` of a
   `t`-sample `x : Fin t → α` (`0 < t`), point-mass and event-probability formulas, single-sample
   coordinate perturbation bounds of `1 / t`, and `ProbabilityTheory.HasBoundedDifferences`
   certificates for one-sample event probabilities, one-sample total variation, paired two-sample
   total variation (`2 / t`), and decoupled two-sample `Fin t ⊕ Fin t` total variation and event
   differences (`1 / t`).
5. **Non-degenerate witness**: explicit evaluation on `Fin 2` comparing `PMF.uniformFintype` and
   `PMF.pure 0`, together with the empirical distribution of `![0, 1]`.

All results are proved under standard Lean axioms.

## Main declarations

* `PMF.eventProb`, `PMF.eventProb_def`, `PMF.eventProb_empty`, `PMF.eventProb_univ`,
  `PMF.eventProb_singleton`, `PMF.eventProb_nonneg`, `PMF.eventProb_le_one`,
  `PMF.eventProb_compl`, `PMF.eventProb_union_disjoint`, `PMF.eventProb_mono`,
  `PMF.eventProb_eq_measureReal`, `PMF.toReal_uniformFintype_apply`,
  `PMF.eventProb_uniformFintype`
* `PMF.tvDist`, `PMF.tvDist_def`, `PMF.tvDist_eq_half_measure_tvDist`, `PMF.tvDist_nonneg`,
  `PMF.tvDist_le_one`, `PMF.tvDist_self`, `PMF.tvDist_comm`, `PMF.tvDist_eq_zero_iff`,
  `PMF.tvDist_triangle`
* `PMF.tvDist_eq_sum_pos`, `PMF.abs_eventProb_sub_le_tvDist`, `PMF.abs_eventProb_compl_sub`,
  `PMF.exists_finset_card_le_half_abs_eventProb_sub_eq_tvDist`,
  `PMF.tvDist_eq_sup'_abs_eventProb_sub`, `PMF.tvDist_eq_sup'_half_card`,
  `PMF.ofReal_two_mul_tvDist_sq_le_klDiv`, `PMF.two_mul_tvDist_sq_le_toReal_klDiv`
* `PMF.empirical`, `PMF.empirical_def`, `PMF.empirical_apply`, `PMF.toReal_empirical_apply`,
  `PMF.eventProb_empirical`, `PMF.abs_eventProb_empirical_update_sub_le`,
  `PMF.abs_tvDist_empirical_update_sub_le`, `PMF.hasBoundedDifferences_eventProb_empirical`,
  `PMF.hasBoundedDifferences_tvDist_empirical`,
  `PMF.hasBoundedDifferences_tvDist_empirical_twoSample`,
  `PMF.hasBoundedDifferences_tvDist_empirical_sum`,
  `PMF.hasBoundedDifferences_eventProb_empirical_sum`
* `PMF.exists_nontrivial_tvDist_and_empirical_witness`
-/

public section

open MeasureTheory
open scoped ENNReal

namespace PMF

variable {α : Type*}

/-! ### 1. Event Probabilities -/

/-- Real-valued probability assigned by a probability mass function `p` to a finite event `B`. -/
noncomputable def eventProb (p : PMF α) (B : Finset α) : ℝ :=
  ∑ i ∈ B, (p i).toReal

/-- Definitional expansion of `PMF.eventProb` as a finite sum of real point masses. -/
theorem eventProb_def (p : PMF α) (B : Finset α) :
    p.eventProb B = ∑ i ∈ B, (p i).toReal := by rfl

/-- The empty event has probability zero. -/
@[simp]
theorem eventProb_empty (p : PMF α) : p.eventProb ∅ = 0 := by
  simp [eventProb_def]

/-- On a finite type, the full sample space has probability one. -/
@[simp]
theorem eventProb_univ [Fintype α] (p : PMF α) : p.eventProb Finset.univ = 1 := by
  rw [eventProb_def]
  exact PMF.sum_toReal_eq_one p

/-- The event probability of a singleton `{a}` is the real point mass `(p a).toReal`. -/
@[simp]
theorem eventProb_singleton (p : PMF α) (a : α) : p.eventProb {a} = (p a).toReal := by
  simp [eventProb_def]

/-- Event probabilities are nonnegative. -/
theorem eventProb_nonneg (p : PMF α) (B : Finset α) : 0 ≤ p.eventProb B := by
  rw [eventProb_def]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Event probabilities are at most one. -/
theorem eventProb_le_one (p : PMF α) (B : Finset α) : p.eventProb B ≤ 1 := by
  rw [eventProb_def, ← ENNReal.toReal_sum fun i _ ↦ p.apply_ne_top i]
  have hle : ∑ i ∈ B, p i ≤ 1 := by
    calc ∑ i ∈ B, p i ≤ ∑' i, p i := sum_le_tsum B
      _ = 1 := p.tsum_coe
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
    ENNReal.one_ne_top).mpr hle

/-- Complement rule for event probabilities on a finite type. -/
theorem eventProb_compl [Fintype α] [DecidableEq α] (p : PMF α) (B : Finset α) :
    p.eventProb Bᶜ = 1 - p.eventProb B := by
  have hsum : p.eventProb B + p.eventProb Bᶜ = 1 := by
    rw [eventProb_def, eventProb_def, Finset.sum_add_sum_compl, PMF.sum_toReal_eq_one]
  linarith

/-- Finite additivity of event probabilities on disjoint finite events. -/
theorem eventProb_union_disjoint [DecidableEq α] (p : PMF α) {A B : Finset α}
    (hAB : Disjoint A B) :
    p.eventProb (A ∪ B) = p.eventProb A + p.eventProb B := by
  rw [eventProb_def, eventProb_def, eventProb_def, Finset.sum_union hAB]

/-- Monotonicity of event probabilities under subset inclusion. -/
theorem eventProb_mono (p : PMF α) {A B : Finset α} (hAB : A ⊆ B) :
    p.eventProb A ≤ p.eventProb B := by
  rw [eventProb_def, eventProb_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ ↦ ENNReal.toReal_nonneg

/-- On a discrete measurable space, `p.eventProb B` agrees with `p.toMeasure.real (B : Set α)`. -/
theorem eventProb_eq_measureReal [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (p : PMF α) (B : Finset α) :
    p.eventProb B = p.toMeasure.real (B : Set α) := by
  rw [eventProb_def, Measure.real,
    p.toMeasure_apply (s := (B : Set α)) MeasurableSet.of_discrete,
    tsum_eq_sum (s := B) fun i hi ↦ Set.indicator_of_notMem hi _]
  have hind : ∑ i ∈ B, (B : Set α).indicator (fun a ↦ p a) i = ∑ i ∈ B, p i :=
    Finset.sum_congr rfl fun i hi ↦ Set.indicator_of_mem hi _
  rw [hind, ENNReal.toReal_sum fun i _ ↦ p.apply_ne_top i]

/-- Real point mass of the uniform `PMF` on a finite nonempty type. -/
theorem toReal_uniformFintype_apply [Fintype α] [Nonempty α] (a : α) :
    (PMF.uniformFintype α a).toReal = (Fintype.card α : ℝ)⁻¹ := by
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Event probability of `B` under the uniform `PMF` on a finite nonempty type. -/
theorem eventProb_uniformFintype [Fintype α] [Nonempty α] (B : Finset α) :
    (PMF.uniformFintype α).eventProb B = (B.card : ℝ) / (Fintype.card α : ℝ) := by
  rw [eventProb_def]
  simp only [toReal_uniformFintype_apply, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-! ### 2. Probabilistic Total Variation Distance -/

/-- Probabilistic total variation distance between two `PMF`s on a finite type, normalized to
`[0, 1]` (half the `ℓ¹` distance of point masses). -/
noncomputable def tvDist [Fintype α] (p q : PMF α) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : α, |(p i).toReal - (q i).toReal|

/-- Definitional expansion of `PMF.tvDist` as half the `ℓ¹` distance between point masses. -/
theorem tvDist_def [Fintype α] (p q : PMF α) :
    p.tvDist q = (1 / 2 : ℝ) * ∑ i : α, |(p i).toReal - (q i).toReal| := by rfl

/-- `PMF.tvDist` is half of Mathlib's `MeasureTheory.tvDist` on discrete measurable spaces. -/
theorem tvDist_eq_half_measure_tvDist [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p q : PMF α) :
    p.tvDist q = MeasureTheory.tvDist p.toMeasure q.toMeasure / 2 := by
  rw [tvDist_def, MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype]
  have hsing (i : α) :
      |p.toMeasure.real {i} - q.toMeasure.real {i}| = |(p i).toReal - (q i).toReal| := by
    have hp : p.toMeasure.real {i} = (p i).toReal := by
      simpa using (eventProb_eq_measureReal p {i}).symm
    have hq : q.toMeasure.real {i} = (q i).toReal := by
      simpa using (eventProb_eq_measureReal q {i}).symm
    rw [hp, hq]
  simp_rw [hsing]
  ring

/-- Probabilistic total variation distance is nonnegative. -/
theorem tvDist_nonneg [Fintype α] (p q : PMF α) : 0 ≤ p.tvDist q := by
  rw [tvDist_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Probabilistic total variation distance is at most one. -/
theorem tvDist_le_one [Fintype α] (p q : PMF α) : p.tvDist q ≤ 1 := by
  rw [tvDist_def]
  have hsum : ∑ i : α, |(p i).toReal - (q i).toReal| ≤ 2 := by
    calc ∑ i : α, |(p i).toReal - (q i).toReal|
        ≤ ∑ i : α, ((p i).toReal + (q i).toReal) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc |(p i).toReal - (q i).toReal|
              ≤ |(p i).toReal| + |(q i).toReal| := abs_sub _ _
            _ = (p i).toReal + (q i).toReal := by
              rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
      _ = (∑ i : α, (p i).toReal) + ∑ i : α, (q i).toReal := Finset.sum_add_distrib
      _ = 1 + 1 := by rw [PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one]
      _ = 2 := by norm_num
  linarith

/-- Total variation distance from a `PMF` to itself is zero. -/
@[simp]
theorem tvDist_self [Fintype α] (p : PMF α) : p.tvDist p = 0 := by
  simp [tvDist_def]

/-- Total variation distance is symmetric. -/
theorem tvDist_comm [Fintype α] (p q : PMF α) : p.tvDist q = q.tvDist p := by
  rw [tvDist_def, tvDist_def]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

/-- Two finite `PMF`s have total variation distance zero if and only if they are equal. -/
theorem tvDist_eq_zero_iff [Fintype α] (p q : PMF α) : p.tvDist q = 0 ↔ p = q := by
  constructor
  · intro h
    rw [tvDist_def, mul_eq_zero] at h
    have hsum : ∑ i : α, |(p i).toReal - (q i).toReal| = 0 :=
      h.resolve_left (by norm_num)
    have hpt : ∀ i ∈ (Finset.univ : Finset α), |(p i).toReal - (q i).toReal| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum
    ext i
    have hi : (p i).toReal = (q i).toReal :=
      sub_eq_zero.mp (abs_eq_zero.mp (hpt i (Finset.mem_univ i)))
    exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top i) (q.apply_ne_top i)).mp hi
  · rintro rfl
    exact tvDist_self p

/-- Triangle inequality for probabilistic total variation distance. -/
theorem tvDist_triangle [Fintype α] (p q r : PMF α) :
    p.tvDist r ≤ p.tvDist q + q.tvDist r := by
  rw [tvDist_def, tvDist_def, tvDist_def, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun i _ ↦ abs_sub_le (p i).toReal (q i).toReal (r i).toReal

/-! ### 3. Scheffé's Identity, Variational Characterization, and Pinsker's Inequality -/

/-- Scheffé's identity: total variation distance equals the sum of positive mass differences. -/
theorem tvDist_eq_sum_pos [Fintype α] (p q : PMF α) :
    p.tvDist q =
      ∑ i ∈ Finset.univ.filter (fun i ↦ (q i).toReal ≤ (p i).toReal),
        ((p i).toReal - (q i).toReal) := by
  classical
  let S : Finset α := Finset.univ.filter (fun i ↦ (q i).toReal ≤ (p i).toReal)
  have hpos :
      ∑ i ∈ S, |(p i).toReal - (q i).toReal| =
        ∑ i ∈ S, ((p i).toReal - (q i).toReal) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : (q i).toReal ≤ (p i).toReal := (Finset.mem_filter.mp hi).2
    exact abs_of_nonneg (sub_nonneg.mpr hle)
  have hneg :
      ∑ i ∈ Sᶜ, |(p i).toReal - (q i).toReal| =
        ∑ i ∈ Sᶜ, ((q i).toReal - (p i).toReal) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : (p i).toReal < (q i).toReal := by
      have hnot : ¬ (q i).toReal ≤ (p i).toReal := by
        intro hle
        exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
      linarith
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
  have hzero :
      (∑ i ∈ S, ((p i).toReal - (q i).toReal)) -
        ∑ i ∈ Sᶜ, ((q i).toReal - (p i).toReal) = 0 := by
    have hneg_eq :
        - ∑ i ∈ Sᶜ, ((q i).toReal - (p i).toReal) =
          ∑ i ∈ Sᶜ, ((p i).toReal - (q i).toReal) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    calc (∑ i ∈ S, ((p i).toReal - (q i).toReal)) -
          ∑ i ∈ Sᶜ, ((q i).toReal - (p i).toReal)
        = (∑ i ∈ S, ((p i).toReal - (q i).toReal)) +
          ∑ i ∈ Sᶜ, ((p i).toReal - (q i).toReal) := by
            rw [sub_eq_add_neg, hneg_eq]
      _ = ∑ i : α, ((p i).toReal - (q i).toReal) := Finset.sum_add_sum_compl S _
      _ = (∑ i : α, (p i).toReal) - ∑ i : α, (q i).toReal := Finset.sum_sub_distrib _ _
      _ = 1 - 1 := by rw [PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one]
      _ = 0 := sub_self 1
  have hsplit :
      ∑ i : α, |(p i).toReal - (q i).toReal| =
        (∑ i ∈ S, ((p i).toReal - (q i).toReal)) +
          ∑ i ∈ Sᶜ, ((q i).toReal - (p i).toReal) := by
    rw [← Finset.sum_add_sum_compl S, hpos, hneg]
  rw [tvDist_def, hsplit]
  linarith

private theorem eventProb_sub_le_tvDist [Fintype α] (p q : PMF α) (B : Finset α) :
    p.eventProb B - q.eventProb B ≤ p.tvDist q := by
  classical
  have h1 :
      p.eventProb B - q.eventProb B = ∑ i ∈ B, ((p i).toReal - (q i).toReal) := by
    rw [eventProb_def, eventProb_def, Finset.sum_sub_distrib]
  have h2 :
      q.eventProb Bᶜ - p.eventProb Bᶜ = ∑ i ∈ Bᶜ, ((q i).toReal - (p i).toReal) := by
    rw [eventProb_def, eventProb_def, Finset.sum_sub_distrib]
  have heq : q.eventProb Bᶜ - p.eventProb Bᶜ = p.eventProb B - q.eventProb B := by
    rw [eventProb_compl, eventProb_compl]
    ring
  have hbound :
      (p.eventProb B - q.eventProb B) + (q.eventProb Bᶜ - p.eventProb Bᶜ) ≤
        ∑ i : α, |(p i).toReal - (q i).toReal| := by
    rw [h1, h2, ← Finset.sum_add_sum_compl B (fun i ↦ |(p i).toReal - (q i).toReal|)]
    refine add_le_add ?_ ?_
    · exact Finset.sum_le_sum fun i _ ↦ le_abs_self _
    · refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_sub_comm]
      exact le_abs_self _
  rw [tvDist_def]
  linarith

/-- For every finite event `B`, `|p.eventProb B - q.eventProb B| ≤ p.tvDist q`. -/
theorem abs_eventProb_sub_le_tvDist [Fintype α] (p q : PMF α) (B : Finset α) :
    |p.eventProb B - q.eventProb B| ≤ p.tvDist q := by
  rw [abs_sub_le_iff]
  refine ⟨eventProb_sub_le_tvDist p q B, ?_⟩
  rw [tvDist_comm]
  exact eventProb_sub_le_tvDist q p B

/-- Complementary events have the same absolute probability difference under two `PMF`s. -/
theorem abs_eventProb_compl_sub [Fintype α] [DecidableEq α] (p q : PMF α) (B : Finset α) :
    |p.eventProb Bᶜ - q.eventProb Bᶜ| = |p.eventProb B - q.eventProb B| := by
  rw [eventProb_compl, eventProb_compl]
  have h : (1 - p.eventProb B) - (1 - q.eventProb B) = -(p.eventProb B - q.eventProb B) := by
    ring
  rw [h, abs_neg]

/-- Total variation distance is attained by an event of cardinality at most `Fintype.card α / 2`. -/
theorem exists_finset_card_le_half_abs_eventProb_sub_eq_tvDist [Fintype α] (p q : PMF α) :
    ∃ B : Finset α, B.card ≤ Fintype.card α / 2 ∧
      |p.eventProb B - q.eventProb B| = p.tvDist q := by
  classical
  let S : Finset α := Finset.univ.filter (fun i ↦ (q i).toReal ≤ (p i).toReal)
  have hS : p.eventProb S - q.eventProb S = p.tvDist q := by
    rw [tvDist_eq_sum_pos, eventProb_def, eventProb_def, Finset.sum_sub_distrib]
  have hSabs : |p.eventProb S - q.eventProb S| = p.tvDist q := by
    rw [hS, abs_of_nonneg (tvDist_nonneg p q)]
  by_cases hcard : S.card ≤ Fintype.card α / 2
  · exact ⟨S, hcard, hSabs⟩
  · refine ⟨Sᶜ, ?_, ?_⟩
    · have hcompl : Sᶜ.card = Fintype.card α - S.card := Finset.card_compl S
      omega
    · rw [abs_eventProb_compl_sub, hSabs]

/-- Variational characterization of `PMF.tvDist` as the maximum event-probability difference. -/
theorem tvDist_eq_sup'_abs_eventProb_sub [Fintype α] (p q : PMF α) :
    p.tvDist q =
      Finset.univ.sup' Finset.univ_nonempty
        (fun B : Finset α ↦ |p.eventProb B - q.eventProb B|) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨B, _, hB⟩ := exists_finset_card_le_half_abs_eventProb_sub_eq_tvDist p q
    exact hB ▸ Finset.le_sup' (fun C : Finset α ↦ |p.eventProb C - q.eventProb C|)
      (Finset.mem_univ B)
  · exact Finset.sup'_le _ _ fun B _ ↦ abs_eventProb_sub_le_tvDist p q B

/-- Half-size variational characterization of `PMF.tvDist`: the maximum over all events is already
attained over subsets of cardinality at most `Fintype.card α / 2`. -/
theorem tvDist_eq_sup'_half_card [Fintype α] (p q : PMF α) :
    p.tvDist q =
      (Finset.univ.filter (fun B : Finset α ↦ B.card ≤ Fintype.card α / 2)).sup'
        ⟨∅, by simp⟩ (fun B ↦ |p.eventProb B - q.eventProb B|) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hcard, hB⟩ := exists_finset_card_le_half_abs_eventProb_sub_eq_tvDist p q
    exact hB ▸ Finset.le_sup' (fun C : Finset α ↦ |p.eventProb C - q.eventProb C|)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hcard⟩)
  · exact Finset.sup'_le _ _ fun B _ ↦ abs_eventProb_sub_le_tvDist p q B

/-- Pinsker's inequality for finite `PMF`s in extended-real form, allowing infinite KL
divergence. -/
theorem ofReal_two_mul_tvDist_sq_le_klDiv [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p q : PMF α) :
    ENNReal.ofReal (2 * p.tvDist q ^ 2) ≤ InformationTheory.klDiv p.toMeasure q.toMeasure := by
  obtain ⟨B, _, hB⟩ := exists_finset_card_le_half_abs_eventProb_sub_eq_tvDist p q
  have hsq :
      p.tvDist q ^ 2 = (p.toMeasure.real (B : Set α) - q.toMeasure.real (B : Set α)) ^ 2 := by
    rw [← eventProb_eq_measureReal, ← eventProb_eq_measureReal, ← hB, sq_abs]
  rw [hsq]
  exact TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := p.toMeasure) (ν := q.toMeasure)
    (s := (B : Set α)) MeasurableSet.of_discrete

/-- Real-valued Pinsker inequality for finite `PMF`s with finite KL divergence. -/
theorem two_mul_tvDist_sq_le_toReal_klDiv [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {p q : PMF α}
    (hfin : InformationTheory.klDiv p.toMeasure q.toMeasure ≠ ⊤) :
    2 * p.tvDist q ^ 2 ≤ (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (ofReal_two_mul_tvDist_sq_le_klDiv p q)

/-! ### 4. Empirical Distributions and Bounded-Differences Inequalities -/

private theorem empirical_sum_eq_one [Fintype α] [DecidableEq α] {t : ℕ} (ht : 0 < t)
    (x : Fin t → α) :
    ∑ a : α, ((Finset.univ.filter (fun j : Fin t ↦ x j = a)).card : ℝ≥0∞) / (t : ℝ≥0∞) = 1 := by
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  have hcard :
      ∑ a : α, (Finset.univ.filter (fun j : Fin t ↦ x j = a)).card = t := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin t))
      (Finset.univ : Finset α) x
    simpa using hfib
  rw [hcard]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr ht.ne') (ENNReal.natCast_ne_top t)

/-- Empirical probability mass function induced by a nonempty finite sample `x : Fin t → α`. -/
noncomputable def empirical [Fintype α] [DecidableEq α] {t : ℕ} (ht : 0 < t)
    (x : Fin t → α) : PMF α :=
  PMF.ofFintype
    (fun a ↦ ((Finset.univ.filter (fun j : Fin t ↦ x j = a)).card : ℝ≥0∞) / (t : ℝ≥0∞))
    (empirical_sum_eq_one ht x)

/-- Pointwise evaluation of the empirical `PMF` as relative frequency in `ℝ≥0∞`. -/
@[simp]
theorem empirical_apply [Fintype α] [DecidableEq α] {t : ℕ} (ht : 0 < t) (x : Fin t → α)
    (a : α) :
    (PMF.empirical ht x) a =
      ((Finset.univ.filter (fun j : Fin t ↦ x j = a)).card : ℝ≥0∞) / (t : ℝ≥0∞) := by
  exact PMF.ofFintype_apply _ a

/-- Definitional formula for `PMF.empirical` as a mass function `α → ℝ≥0∞`. -/
theorem empirical_def [Fintype α] [DecidableEq α] {t : ℕ} (ht : 0 < t) (x : Fin t → α) :
    (PMF.empirical ht x : α → ℝ≥0∞) =
      fun a ↦ ((Finset.univ.filter (fun j : Fin t ↦ x j = a)).card : ℝ≥0∞) / (t : ℝ≥0∞) := by
  funext a
  exact empirical_apply ht x a

/-- Real point mass of the empirical `PMF`. -/
theorem toReal_empirical_apply [Fintype α] [DecidableEq α] {t : ℕ} (ht : 0 < t)
    (x : Fin t → α) (a : α) :
    ((PMF.empirical ht x) a).toReal =
      ((Finset.univ.filter (fun j : Fin t ↦ x j = a)).card : ℝ) / (t : ℝ) := by
  rw [empirical_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Event probability of `B` under the empirical `PMF` equals the empirical fraction of hits. -/
theorem eventProb_empirical [Fintype α] [DecidableEq α] {t : ℕ} (ht : 0 < t)
    (x : Fin t → α) (B : Finset α) :
    (PMF.empirical ht x).eventProb B =
      ((Finset.univ.filter (fun j : Fin t ↦ x j ∈ B)).card : ℝ) / (t : ℝ) := by
  rw [eventProb_def]
  simp_rw [toReal_empirical_apply]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  exact Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin t)) B x

private theorem eventProb_empirical_eq_sum_ite [Fintype α] [DecidableEq α] {t : ℕ} (ht : 0 < t)
    (x : Fin t → α) (B : Finset α) :
    (PMF.empirical ht x).eventProb B =
      (∑ j : Fin t, if x j ∈ B then (1 : ℝ) else 0) / (t : ℝ) := by
  rw [eventProb_empirical]
  congr 1
  rw [Finset.sum_boole]

/-- Replacing a single sample coordinate changes an empirical event probability by at most
`1 / t`. -/
theorem abs_eventProb_empirical_update_sub_le [Fintype α] [DecidableEq α] {t : ℕ} (ht : 0 < t)
    (x : Fin t → α) (k : Fin t) (a : α) (B : Finset α) :
    |(PMF.empirical ht (Function.update x k a)).eventProb B -
        (PMF.empirical ht x).eventProb B| ≤ 1 / (t : ℝ) := by
  rw [eventProb_empirical_eq_sum_ite, eventProb_empirical_eq_sum_ite, ← sub_div,
    ← Finset.sum_sub_distrib]
  have hsingle :
      ∑ j : Fin t,
          ((if Function.update x k a j ∈ B then (1 : ℝ) else 0) -
            (if x j ∈ B then (1 : ℝ) else 0)) =
        (if a ∈ B then (1 : ℝ) else 0) - (if x k ∈ B then (1 : ℝ) else 0) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [Function.update_of_ne hjk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [hsingle, abs_div, abs_of_pos htpos]
  refine div_le_div_of_nonneg_right ?_ htpos.le
  split_ifs <;> norm_num

private theorem abs_tvDist_sub_tvDist_le [Fintype α] (p₁ p₂ q : PMF α) :
    |p₁.tvDist q - p₂.tvDist q| ≤ p₁.tvDist p₂ := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [tvDist_triangle p₁ p₂ q]
  · linarith [tvDist_triangle p₂ p₁ q, tvDist_comm p₁ p₂]

/-- Replacing a single sample coordinate changes empirical total variation distance to any fixed
`q : PMF α` by at most `1 / t`. -/
theorem abs_tvDist_empirical_update_sub_le [Fintype α] [DecidableEq α] {t : ℕ} (ht : 0 < t)
    (x : Fin t → α) (k : Fin t) (a : α) (q : PMF α) :
    |(PMF.empirical ht (Function.update x k a)).tvDist q -
        (PMF.empirical ht x).tvDist q| ≤ 1 / (t : ℝ) := by
  refine le_trans (abs_tvDist_sub_tvDist_le _ _ q) ?_
  obtain ⟨B, _, hB⟩ :=
    exists_finset_card_le_half_abs_eventProb_sub_eq_tvDist
      (PMF.empirical ht (Function.update x k a)) (PMF.empirical ht x)
  rw [← hB]
  exact abs_eventProb_empirical_update_sub_le ht x k a B

/-- Empirical event probabilities satisfy the bounded-differences property with constants
`1 / t`. -/
theorem hasBoundedDifferences_eventProb_empirical [Fintype α] [DecidableEq α] {t : ℕ}
    (ht : 0 < t) (B : Finset α) :
    ProbabilityTheory.HasBoundedDifferences
      (fun x : Fin t → α ↦ (PMF.empirical ht x).eventProb B) (fun _ ↦ 1 / (t : ℝ)) :=
  ProbabilityTheory.hasBoundedDifferences_iff_update.mpr fun k x a ↦
    abs_eventProb_empirical_update_sub_le ht x k a B

/-- Empirical total variation distance to a fixed `PMF` satisfies the bounded-differences property
with constants `1 / t`. -/
theorem hasBoundedDifferences_tvDist_empirical [Fintype α] [DecidableEq α] {t : ℕ}
    (ht : 0 < t) (q : PMF α) :
    ProbabilityTheory.HasBoundedDifferences
      (fun x : Fin t → α ↦ (PMF.empirical ht x).tvDist q) (fun _ ↦ 1 / (t : ℝ)) :=
  ProbabilityTheory.hasBoundedDifferences_iff_update.mpr fun k x a ↦
    abs_tvDist_empirical_update_sub_le ht x k a q

/-- Paired two-sample empirical total variation distance satisfies the bounded-differences property
with constants `2 / t`. -/
theorem hasBoundedDifferences_tvDist_empirical_twoSample [Fintype α] [DecidableEq α] {t : ℕ}
    (ht : 0 < t) :
    ProbabilityTheory.HasBoundedDifferences
      (fun z : Fin t → α × α ↦
        (PMF.empirical ht (fun i ↦ (z i).1)).tvDist (PMF.empirical ht (fun i ↦ (z i).2)))
      (fun _ ↦ 2 / (t : ℝ)) := by
  refine ProbabilityTheory.hasBoundedDifferences_iff_update.mpr fun k z ab ↦ ?_
  have hfst :
      (fun i ↦ (Function.update z k ab i).1) = Function.update (fun i ↦ (z i).1) k ab.1 := by
    ext i
    by_cases hi : i = k <;> simp [hi]
  have hsnd :
      (fun i ↦ (Function.update z k ab i).2) = Function.update (fun i ↦ (z i).2) k ab.2 := by
    ext i
    by_cases hi : i = k <;> simp [hi]
  rw [hfst, hsnd]
  let p₁ := PMF.empirical ht (fun i ↦ (z i).1)
  let p₁' := PMF.empirical ht (Function.update (fun i ↦ (z i).1) k ab.1)
  let p₂ := PMF.empirical ht (fun i ↦ (z i).2)
  let p₂' := PMF.empirical ht (Function.update (fun i ↦ (z i).2) k ab.2)
  calc |p₁'.tvDist p₂' - p₁.tvDist p₂|
      ≤ |p₁'.tvDist p₂' - p₁.tvDist p₂'| + |p₁.tvDist p₂' - p₁.tvDist p₂| :=
        abs_sub_le _ _ _
    _ ≤ 1 / (t : ℝ) + 1 / (t : ℝ) := by
        refine add_le_add ?_ ?_
        · exact abs_tvDist_empirical_update_sub_le ht (fun i ↦ (z i).1) k ab.1 p₂'
        · rw [tvDist_comm p₁ p₂', tvDist_comm p₁ p₂]
          exact abs_tvDist_empirical_update_sub_le ht (fun i ↦ (z i).2) k ab.2 p₁
    _ = 2 / (t : ℝ) := by ring

/-- Decoupled two-sample empirical total variation distance on `Fin t ⊕ Fin t → α` satisfies the
bounded-differences property with constants `1 / t`. -/
theorem hasBoundedDifferences_tvDist_empirical_sum [Fintype α] [DecidableEq α] {t : ℕ}
    (ht : 0 < t) :
    ProbabilityTheory.HasBoundedDifferences
      (fun z : Fin t ⊕ Fin t → α ↦
        (PMF.empirical ht (z ∘ Sum.inl)).tvDist (PMF.empirical ht (z ∘ Sum.inr)))
      (fun _ ↦ 1 / (t : ℝ)) := by
  refine ProbabilityTheory.hasBoundedDifferences_iff_update.mpr fun k z a ↦ ?_
  cases k with
  | inl j =>
    have hl : Function.update z (Sum.inl j) a ∘ Sum.inl = Function.update (z ∘ Sum.inl) j a := by
      ext i
      by_cases hi : i = j <;> simp [hi]
    have hr : Function.update z (Sum.inl j) a ∘ Sum.inr = z ∘ Sum.inr := by
      ext i
      simp
    rw [hl, hr]
    exact abs_tvDist_empirical_update_sub_le ht (z ∘ Sum.inl) j a (PMF.empirical ht (z ∘ Sum.inr))
  | inr j =>
    have hl : Function.update z (Sum.inr j) a ∘ Sum.inl = z ∘ Sum.inl := by
      ext i
      simp
    have hr : Function.update z (Sum.inr j) a ∘ Sum.inr = Function.update (z ∘ Sum.inr) j a := by
      ext i
      by_cases hi : i = j <;> simp [hi]
    rw [hl, hr, tvDist_comm (PMF.empirical ht (z ∘ Sum.inl)),
      tvDist_comm (PMF.empirical ht (z ∘ Sum.inl))]
    exact abs_tvDist_empirical_update_sub_le ht (z ∘ Sum.inr) j a (PMF.empirical ht (z ∘ Sum.inl))

/-- Decoupled two-sample empirical event-probability difference on `Fin t ⊕ Fin t → α` satisfies
the bounded-differences property with constants `1 / t`. -/
theorem hasBoundedDifferences_eventProb_empirical_sum [Fintype α] [DecidableEq α] {t : ℕ}
    (ht : 0 < t) (B : Finset α) :
    ProbabilityTheory.HasBoundedDifferences
      (fun z : Fin t ⊕ Fin t → α ↦
        (PMF.empirical ht (z ∘ Sum.inl)).eventProb B -
          (PMF.empirical ht (z ∘ Sum.inr)).eventProb B)
      (fun _ ↦ 1 / (t : ℝ)) := by
  refine ProbabilityTheory.hasBoundedDifferences_iff_update.mpr fun k z a ↦ ?_
  cases k with
  | inl j =>
    have hl : Function.update z (Sum.inl j) a ∘ Sum.inl = Function.update (z ∘ Sum.inl) j a := by
      ext i
      by_cases hi : i = j <;> simp [hi]
    have hr : Function.update z (Sum.inl j) a ∘ Sum.inr = z ∘ Sum.inr := by
      ext i
      simp
    rw [hl, hr]
    have hsub :
        ((PMF.empirical ht (Function.update (z ∘ Sum.inl) j a)).eventProb B -
            (PMF.empirical ht (z ∘ Sum.inr)).eventProb B) -
          ((PMF.empirical ht (z ∘ Sum.inl)).eventProb B -
            (PMF.empirical ht (z ∘ Sum.inr)).eventProb B) =
          (PMF.empirical ht (Function.update (z ∘ Sum.inl) j a)).eventProb B -
            (PMF.empirical ht (z ∘ Sum.inl)).eventProb B := by ring
    rw [hsub]
    exact abs_eventProb_empirical_update_sub_le ht (z ∘ Sum.inl) j a B
  | inr j =>
    have hl : Function.update z (Sum.inr j) a ∘ Sum.inl = z ∘ Sum.inl := by
      ext i
      simp
    have hr : Function.update z (Sum.inr j) a ∘ Sum.inr = Function.update (z ∘ Sum.inr) j a := by
      ext i
      by_cases hi : i = j <;> simp [hi]
    rw [hl, hr]
    have hsub :
        ((PMF.empirical ht (z ∘ Sum.inl)).eventProb B -
            (PMF.empirical ht (Function.update (z ∘ Sum.inr) j a)).eventProb B) -
          ((PMF.empirical ht (z ∘ Sum.inl)).eventProb B -
            (PMF.empirical ht (z ∘ Sum.inr)).eventProb B) =
          -((PMF.empirical ht (Function.update (z ∘ Sum.inr) j a)).eventProb B -
            (PMF.empirical ht (z ∘ Sum.inr)).eventProb B) := by ring
    rw [hsub, abs_neg]
    exact abs_eventProb_empirical_update_sub_le ht (z ∘ Sum.inr) j a B

/-! ### 5. Non-Degenerate Witness -/

/-- Concrete witness on `Fin 2`: the uniform distribution and `PMF.pure 0` have total variation
distance `1 / 2`, attained by the half-size event `{0}`, while the empirical distribution of the
sample `![0, 1]` equals `PMF.uniformFintype (Fin 2)` and has total variation distance `0` to it. -/
theorem exists_nontrivial_tvDist_and_empirical_witness :
    ∃ (p q : PMF (Fin 2)) (B : Finset (Fin 2)) (x : Fin 2 → Fin 2),
      p = PMF.uniformFintype (Fin 2) ∧
      q = PMF.pure 0 ∧
      B = {0} ∧
      B.card ≤ Fintype.card (Fin 2) / 2 ∧
      p.tvDist q = 1 / 2 ∧
      |p.eventProb B - q.eventProb B| = p.tvDist q ∧
      PMF.empirical Nat.zero_lt_two x = p ∧
      (PMF.empirical Nat.zero_lt_two x).tvDist p = 0 := by
  have hemp : PMF.empirical Nat.zero_lt_two (![0, 1] : Fin 2 → Fin 2) =
      PMF.uniformFintype (Fin 2) := by
    ext a
    rw [empirical_apply, PMF.uniformFintype_apply]
    fin_cases a
    · have hc : (Finset.univ.filter (fun j : Fin 2 ↦ (![0, 1] : Fin 2 → Fin 2) j = 0)).card = 1 :=
        by decide
      change ((Finset.univ.filter (fun j : Fin 2 ↦ (![0, 1] : Fin 2 → Fin 2) j = 0)).card :
        ℝ≥0∞) / (2 : ℝ≥0∞) = (Fintype.card (Fin 2) : ℝ≥0∞)⁻¹
      rw [hc]
      simp [div_eq_mul_inv]
    · have hc : (Finset.univ.filter (fun j : Fin 2 ↦ (![0, 1] : Fin 2 → Fin 2) j = 1)).card = 1 :=
        by decide
      change ((Finset.univ.filter (fun j : Fin 2 ↦ (![0, 1] : Fin 2 → Fin 2) j = 1)).card :
        ℝ≥0∞) / (2 : ℝ≥0∞) = (Fintype.card (Fin 2) : ℝ≥0∞)⁻¹
      rw [hc]
      simp [div_eq_mul_inv]
  refine ⟨PMF.uniformFintype (Fin 2), PMF.pure 0, {0}, ![0, 1], rfl, rfl, rfl, by decide,
    ?_, ?_, hemp, ?_⟩
  · rw [tvDist_def, Fin.sum_univ_two]
    simp
    norm_num
  · rw [tvDist_def, Fin.sum_univ_two, eventProb_singleton, eventProb_singleton]
    simp
    norm_num
  · rw [hemp, tvDist_self]

end PMF
