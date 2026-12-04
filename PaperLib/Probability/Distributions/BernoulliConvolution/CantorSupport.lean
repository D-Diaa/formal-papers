/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.BernoulliConvolution.Basic
public import Mathlib.Topology.Instances.CantorSet

import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Integer-Base Cantor Support, Cylinder Uniformity, and the Middle-Thirds Cantor Law

This module develops the topological-support, symbolic-coding, and cylinder-measure structure of
shifted integer-base symmetric Bernoulli convolutions
`ProbabilityTheory.shiftedBernoulliConvMeasure`:

1. **Fair-coin product space and `{0, 2}` base-`b` digit evaluation**:
   `ProbabilityTheory.cantorCoinSingleMeasure` on `Bool`, its infinite product
   `ProbabilityTheory.cantorCoinMeasure` on `ℕ → Bool` with exact cylinder probability `1 / 2 ^ N`,
   the base-`b` `{0, 2}`-digit evaluation map `ProbabilityTheory.cantorDigitEval`, its range
   `ProbabilityTheory.cantorDigitSet` (with literal `{0, 2}`-sequence characterizations), and the
   translated law `ProbabilityTheory.shiftedBernoulliConvMeasure`.
2. **Topological support and coin-measure pushforward for `2 ≤ b`**:
   continuity of `cantorDigitEval b`, compactness and closedness of `cantorDigitSet b`, pushforward
   identification `shiftedBernoulliConvMeasure b = cantorCoinMeasure.map (cantorDigitEval b)`, and
   exact topological-support identity `(shiftedBernoulliConvMeasure b).support = cantorDigitSet b`.
3. **Separated cylinder intervals, homeomorphism, and uniform cylinder masses for `3 ≤ b`**:
   closed level-`N` cylinder intervals `ProbabilityTheory.cantorCylinderInterval`, pairwise
   disjointness across prefixes `η : Fin N → Bool`, injectivity of `cantorDigitEval b` and the
   bundled homeomorphism `ProbabilityTheory.cantorDigitHomeomorph`, exact cylinder preimages and
   intersections, and uniform mass `shiftedBernoulliConvMeasure b (cantorCylinderInterval b η) =
   1 / 2 ^ N`.
4. **Ternary middle-thirds Cantor law (`b = 3`) and boundary sharpness (`b = 2`, `b ≤ 1`)**:
   identification `cantorDigitSet 3 = cantorSet`, topological support of `S + 1 / 2` equal to
   `cantorSet`, level-`N` union representation of `preCantorSet N` and intersection formula for
   `cantorSet`, alongside sharpness witnesses at `b = 2` (failure of injectivity and cylinder
   disjointness, with `cantorDigitSet 2 = Set.Icc 0 2`) and `b ≤ 1`.

## Main declarations

* `ProbabilityTheory.cantorCoinSingleMeasure`, `ProbabilityTheory.cantorCoinMeasure`,
  `ProbabilityTheory.cantorCoinMeasure_cylinder`.
* `ProbabilityTheory.cantorDigitEval`, `ProbabilityTheory.cantorDigitSet`,
  `ProbabilityTheory.mem_cantorDigitSet_iff_exists_zero_two`,
  `ProbabilityTheory.mem_cantorDigitSet_iff_exists_zero_two_tsum`,
  `ProbabilityTheory.shiftedBernoulliConvMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_shiftedBernoulliConvMeasure`,
  `ProbabilityTheory.HasLaw.shiftedBernoulliConvMeasure`,
  `ProbabilityTheory.hasLaw_tsum_add_one_shiftedBernoulliConvMeasure`.
* `ProbabilityTheory.continuous_cantorDigitEval`, `ProbabilityTheory.isCompact_cantorDigitSet`,
  `ProbabilityTheory.isClosed_cantorDigitSet`,
  `ProbabilityTheory.shiftedBernoulliConvMeasure_eq_map_cantorCoinMeasure`,
  `ProbabilityTheory.support_shiftedBernoulliConvMeasure`,
  `ProbabilityTheory.HasLaw.support_map_add_inv_sub_one`.
* `ProbabilityTheory.cantorCylinderInterval`,
  `ProbabilityTheory.disjoint_cantorCylinderInterval_of_ne`,
  `ProbabilityTheory.pairwiseDisjoint_cantorCylinderInterval`,
  `ProbabilityTheory.injective_cantorDigitEval`, `ProbabilityTheory.cantorDigitHomeomorph`,
  `ProbabilityTheory.preimage_cantorDigitEval_cantorCylinderInterval`,
  `ProbabilityTheory.cantorDigitSet_inter_cantorCylinderInterval`,
  `ProbabilityTheory.shiftedBernoulliConvMeasure_cantorCylinderInterval`,
  `ProbabilityTheory.shiftedBernoulliConvMeasure_real_cantorCylinderInterval`,
  `ProbabilityTheory.HasLaw.prob_add_inv_sub_one_mem_cantorCylinderInterval`,
  `ProbabilityTheory.HasLaw.probReal_add_inv_sub_one_mem_cantorCylinderInterval`.
* `ProbabilityTheory.cantorDigitSet_three_eq_cantorSet`,
  `ProbabilityTheory.support_shiftedBernoulliConvMeasure_three`,
  `ProbabilityTheory.HasLaw.support_map_add_half_eq_cantorSet`,
  `ProbabilityTheory.preCantorSet_eq_iUnion_cantorCylinderInterval`,
  `ProbabilityTheory.cantorSet_eq_iInter_iUnion_cantorCylinderInterval`,
  `ProbabilityTheory.shiftedBernoulliConvMeasure_three_cantorCylinderInterval`.
* `ProbabilityTheory.not_injective_cantorDigitEval_two`,
  `ProbabilityTheory.not_pairwiseDisjoint_cantorCylinderInterval_two`,
  `ProbabilityTheory.cantorDigitSet_two_eq_Icc`,
  `ProbabilityTheory.shiftedBernoulliConvMeasure_one_eq_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Fair-Coin Product Space, `{0, 2}` Base-`b` Evaluation, and Shifted Law -/

section CoinAndDigits

/-- Symmetric fair-coin probability measure `(1 / 2) • δ_false + (1 / 2) • δ_true` on `Bool`. -/
@[expose]
def cantorCoinSingleMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

/-- Definitional unfolding of `ProbabilityTheory.cantorCoinSingleMeasure`. -/
theorem cantorCoinSingleMeasure_def :
    cantorCoinSingleMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true := rfl

@[simp, grind =]
theorem cantorCoinSingleMeasure_singleton (d : Bool) :
    cantorCoinSingleMeasure {d} = 1 / 2 := by
  cases d <;> simp [cantorCoinSingleMeasure_def]

/-- `cantorCoinSingleMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureCantorCoinSingleMeasure :
    IsProbabilityMeasure cantorCoinSingleMeasure := by
  refine ⟨?_⟩
  simp only [cantorCoinSingleMeasure_def, _root_.add_apply, _root_.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

/-- Infinite product fair-coin probability measure on `ℕ → Bool`. -/
@[expose]
def cantorCoinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ cantorCoinSingleMeasure

/-- Definitional unfolding of `ProbabilityTheory.cantorCoinMeasure`. -/
theorem cantorCoinMeasure_def :
    cantorCoinMeasure = Measure.infinitePi fun _ : ℕ ↦ cantorCoinSingleMeasure := rfl

/-- `cantorCoinMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureCantorCoinMeasure :
    IsProbabilityMeasure cantorCoinMeasure := by
  rw [cantorCoinMeasure_def]; infer_instance

/-- Every length-`N` prefix cylinder `{r : ℕ → Bool | ∀ j : Fin N, r j.1 = η j}` has exact
`cantorCoinMeasure` mass `1 / 2 ^ N`. -/
theorem cantorCoinMeasure_cylinder {N : ℕ} (η : Fin N → Bool) :
    cantorCoinMeasure {r : ℕ → Bool | ∀ j : Fin N, r j.1 = η j} = 1 / (2 : ℝ≥0∞) ^ N := by
  let t : ℕ → Set Bool := fun j ↦ if hj : j < N then {η ⟨j, hj⟩} else Set.univ
  have hset : {r : ℕ → Bool | ∀ j : Fin N, r j.1 = η j} = (Finset.range N : Set ℕ).pi t := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, t]
    refine ⟨fun hr j hj ↦ ?_, fun hr ⟨j, hj⟩ ↦ ?_⟩
    · rw [dite_eq_left hj, Set.mem_singleton_iff]; exact hr ⟨j, hj⟩
    · have hmem := hr j hj; rwa [dite_eq_left hj, Set.mem_singleton_iff] at hmem
  rw [hset, cantorCoinMeasure_def, Measure.infinitePi_pi _ fun j _ ↦ MeasurableSet.of_discrete]
  have hprod : (∏ j ∈ Finset.range N, cantorCoinSingleMeasure (t j)) =
      ∏ _j ∈ Finset.range N, (1 / 2 : ℝ≥0∞) :=
    Finset.prod_congr rfl fun j hj ↦ by
      simp only [t, dite_eq_left (Finset.mem_range.mp hj), cantorCoinSingleMeasure_singleton]
  rw [hprod, Finset.prod_const, Finset.card_range, one_div, ← ENNReal.inv_pow, one_div]

/-- Base-`b` `{0, 2}`-digit evaluation map `r ↦ ∑' j, (if r j then 2 else 0) / b ^ (j + 1)` from
`ℕ → Bool` into `ℝ`. -/
@[expose]
def cantorDigitEval (b : ℕ) (r : ℕ → Bool) : ℝ :=
  ∑' j : ℕ, (if r j then (2 : ℝ) else 0) / (b : ℝ) ^ (j + 1)

/-- Definitional unfolding of `ProbabilityTheory.cantorDigitEval`. -/
theorem cantorDigitEval_def (b : ℕ) (r : ℕ → Bool) :
    cantorDigitEval b r = ∑' j : ℕ, (if r j then (2 : ℝ) else 0) / (b : ℝ) ^ (j + 1) := rfl

@[simp, grind =]
theorem cantorDigitEval_const_false (b : ℕ) : cantorDigitEval b (fun _ ↦ false) = 0 := by
  simp [cantorDigitEval_def]

@[simp, grind =]
theorem cantorDigitEval_zero (r : ℕ → Bool) : cantorDigitEval 0 r = 0 := by
  simp [cantorDigitEval_def]

/-- For `2 ≤ b`, the series defining `cantorDigitEval b r` is summable for every `r : ℕ → Bool`. -/
theorem summable_cantorDigitEval_term {b : ℕ} (hb : 2 ≤ b) (r : ℕ → Bool) :
    Summable fun j : ℕ ↦ (if r j then (2 : ℝ) else 0) / (b : ℝ) ^ (j + 1) := by
  have h1 : (1 : ℝ) < b := by exact_mod_cast hb
  refine ((summable_bernoulliConvWeight h1).mul_left 2).of_nonneg_of_le
    (fun j ↦ by split_ifs <;> positivity) fun j ↦ ?_
  rw [bernoulliConvWeight_apply, div_eq_mul_inv]
  cases r j
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul]; positivity
  · simp only [↓reduceIte, le_refl]

/-- For `2 ≤ b`, the digit series `(if r j then 2 else 0) / b ^ (j + 1)` has sum
`cantorDigitEval b r`. -/
theorem hasSum_cantorDigitEval {b : ℕ} (hb : 2 ≤ b) (r : ℕ → Bool) :
    HasSum (fun j : ℕ ↦ (if r j then (2 : ℝ) else 0) / (b : ℝ) ^ (j + 1)) (cantorDigitEval b r) :=
  cantorDigitEval_def b r ▸ (summable_cantorDigitEval_term hb r).hasSum

/-- `cantorDigitEval b r` is nonnegative for every `b : ℕ` and `r : ℕ → Bool`. -/
theorem cantorDigitEval_nonneg (b : ℕ) (r : ℕ → Bool) : 0 ≤ cantorDigitEval b r := by
  rw [cantorDigitEval_def]; exact tsum_nonneg fun j ↦ by split_ifs <;> positivity

/-- At the all-`true` sequence and `2 ≤ b`, `cantorDigitEval b (fun _ ↦ true) = 2 / (b - 1)`. -/
theorem cantorDigitEval_const_true {b : ℕ} (hb : 2 ≤ b) :
    cantorDigitEval b (fun _ ↦ true) = 2 / ((b : ℝ) - 1) := by
  have h1 : (1 : ℝ) < b := by exact_mod_cast hb
  have heq : (fun j : ℕ ↦ (2 : ℝ) / (b : ℝ) ^ (j + 1)) =
      fun j : ℕ ↦ 2 * bernoulliConvWeight b j :=
    funext fun j ↦ by rw [bernoulliConvWeight_apply, div_eq_mul_inv]
  simp only [cantorDigitEval_def, ↓reduceIte, heq, tsum_mul_left,
    tsum_bernoulliConvWeight h1, mul_one_div]

/-- For `2 ≤ b`, every value `cantorDigitEval b r` is bounded above by `2 / (b - 1)`. -/
theorem cantorDigitEval_le {b : ℕ} (hb : 2 ≤ b) (r : ℕ → Bool) :
    cantorDigitEval b r ≤ 2 / ((b : ℝ) - 1) := by
  rw [← cantorDigitEval_const_true hb, cantorDigitEval_def, cantorDigitEval_def]
  refine (summable_cantorDigitEval_term hb r).tsum_le_tsum
    (fun j ↦ div_le_div_of_nonneg_right (by cases r j <;> norm_num) (by positivity))
    (summable_cantorDigitEval_term hb fun _ ↦ true)

/-- Set `C_b ⊆ ℝ` of numbers representable in base `b` using only the digits `0` and `2`, defined as
`Set.range (cantorDigitEval b)`. -/
@[expose]
def cantorDigitSet (b : ℕ) : Set ℝ := Set.range (cantorDigitEval b)

/-- Definitional unfolding of `ProbabilityTheory.cantorDigitSet`. -/
theorem cantorDigitSet_def (b : ℕ) : cantorDigitSet b = Set.range (cantorDigitEval b) := rfl

/-- Membership characterization of `cantorDigitSet b`. -/
theorem mem_cantorDigitSet_iff {b : ℕ} {x : ℝ} :
    x ∈ cantorDigitSet b ↔ ∃ r : ℕ → Bool, cantorDigitEval b r = x := Iff.rfl

/-- Every base-`b` `{0, 2}`-digit evaluation belongs to `cantorDigitSet b`. -/
theorem cantorDigitEval_mem_cantorDigitSet (b : ℕ) (r : ℕ → Bool) :
    cantorDigitEval b r ∈ cantorDigitSet b := ⟨r, rfl⟩

/-- For `2 ≤ b`, `cantorDigitSet b` is contained in `[0, 2 / (b - 1)]`. -/
theorem cantorDigitSet_subset_Icc {b : ℕ} (hb : 2 ≤ b) :
    cantorDigitSet b ⊆ Set.Icc 0 (2 / ((b : ℝ) - 1)) := by
  rintro _ ⟨r, rfl⟩; exact ⟨cantorDigitEval_nonneg b r, cantorDigitEval_le hb r⟩

/-- Literal `{0, 2}`-digit `HasSum` characterization of `cantorDigitSet b` for `2 ≤ b`: `x` lies in
`cantorDigitSet b` if and only if `x = ∑_{j ≥ 0} r_j / b^{j+1}` for a sequence `r : ℕ → ℕ` taking
values in `{0, 2}`. -/
theorem mem_cantorDigitSet_iff_exists_zero_two {b : ℕ} (hb : 2 ≤ b) {x : ℝ} :
    x ∈ cantorDigitSet b ↔
      ∃ r : ℕ → ℕ, (∀ j, r j = 0 ∨ r j = 2) ∧
        HasSum (fun j ↦ (r j : ℝ) / (b : ℝ) ^ (j + 1)) x := by
  rw [mem_cantorDigitSet_iff]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨fun j ↦ if s j then 2 else 0, fun j ↦ by cases s j <;> simp, ?_⟩
    exact (hasSum_cantorDigitEval hb s).congr_fun fun j ↦ by
      cases hs : s j <;> simp [hs]
  · rintro ⟨r, hr, hsum⟩
    refine ⟨fun j ↦ decide (r j = 2), ?_⟩
    rw [cantorDigitEval_def, ← hsum.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    rcases hr j with h0 | h2
    · simp [h0]
    · simp [h2]

/-- Literal `{0, 2}`-digit `tsum` characterization of `cantorDigitSet b` for `2 ≤ b`. -/
theorem mem_cantorDigitSet_iff_exists_zero_two_tsum {b : ℕ} (hb : 2 ≤ b) {x : ℝ} :
    x ∈ cantorDigitSet b ↔
      ∃ r : ℕ → ℕ, (∀ j, r j = 0 ∨ r j = 2) ∧
        (∑' j : ℕ, (r j : ℝ) / (b : ℝ) ^ (j + 1)) = x := by
  rw [mem_cantorDigitSet_iff_exists_zero_two hb]
  refine exists_congr fun r ↦ and_congr_right fun hr ↦ ?_
  have hsum : Summable fun j : ℕ ↦ (r j : ℝ) / (b : ℝ) ^ (j + 1) := by
    refine (summable_cantorDigitEval_term hb fun j ↦ decide (r j = 2)).congr fun j ↦ ?_
    rcases hr j with h0 | h2
    · simp [h0]
    · simp [h2]
  exact hsum.hasSum_iff

/-- Shifted integer-base Bernoulli convolution measure `ν_b := (τ_{1/(b-1)})_# μ_b`, pushing
`bernoulliConvMeasure b` forward along `x ↦ x + 1 / (b - 1)`. -/
@[expose]
def shiftedBernoulliConvMeasure (b : ℕ) : Measure ℝ :=
  (bernoulliConvMeasure b).map (fun x : ℝ ↦ x + 1 / ((b : ℝ) - 1))

/-- Definitional unfolding of `ProbabilityTheory.shiftedBernoulliConvMeasure`. -/
theorem shiftedBernoulliConvMeasure_def (b : ℕ) :
    shiftedBernoulliConvMeasure b =
      (bernoulliConvMeasure b).map (fun x : ℝ ↦ x + 1 / ((b : ℝ) - 1)) := rfl

/-- For `2 ≤ b`, `shiftedBernoulliConvMeasure b` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_shiftedBernoulliConvMeasure {b : ℕ} (hb : 2 ≤ b) :
    IsProbabilityMeasure (shiftedBernoulliConvMeasure b) := by
  have h1 : (1 : ℝ) < b := by exact_mod_cast hb
  have := isProbabilityMeasure_bernoulliConvMeasure h1
  rw [shiftedBernoulliConvMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_add_const _).aemeasurable).mpr
    inferInstance

/-- `shiftedBernoulliConvMeasure b` is a finite measure for every `b : ℕ`. -/
instance instIsFiniteMeasureShiftedBernoulliConvMeasure (b : ℕ) :
    IsFiniteMeasure (shiftedBernoulliConvMeasure b) := by
  rw [shiftedBernoulliConvMeasure_def]
  infer_instance

/-- `HasLaw` translation bridge: if `S` has law `bernoulliConvMeasure b` under `P`, then
`ω ↦ S ω + 1 / (b - 1)` has law `shiftedBernoulliConvMeasure b` under `P`. -/
theorem HasLaw.shiftedBernoulliConvMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {b : ℕ} {S : Ω → ℝ} (hS : HasLaw S (bernoulliConvMeasure b) P) :
    HasLaw (fun ω ↦ S ω + 1 / ((b : ℝ) - 1)) (shiftedBernoulliConvMeasure b) P :=
  shiftedBernoulliConvMeasure_def b ▸ (hasLaw_map (measurable_add_const _).aemeasurable).fun_comp hS

/-- For any `IsIIDRademacherSeq X P` and `2 ≤ b`, the shifted `{0, 2}`-digit series
`ω ↦ ∑' j, (X j ω + 1) / b ^ (j + 1)` has law `shiftedBernoulliConvMeasure b`. -/
theorem hasLaw_tsum_add_one_shiftedBernoulliConvMeasure {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} (hX : IsIIDRademacherSeq X P) {b : ℕ} (hb : 2 ≤ b) :
    HasLaw (fun ω ↦ ∑' j : ℕ, (X j ω + 1) / (b : ℝ) ^ (j + 1))
      (shiftedBernoulliConvMeasure b) P := by
  have h1 : (1 : ℝ) < b := by exact_mod_cast hb
  refine (hasLaw_tsum_div_pow_bernoulliConvMeasure hX h1).shiftedBernoulliConvMeasure.congr ?_
  filter_upwards [ae_summable_div_pow_of_isIIDRademacherSeq hX h1] with ω hω
  have hsplit : (fun j : ℕ ↦ (X j ω + 1) / (b : ℝ) ^ (j + 1)) =
      fun j : ℕ ↦ X j ω / (b : ℝ) ^ (j + 1) + bernoulliConvWeight b j := by
    ext j
    rw [add_div, one_div, bernoulliConvWeight_apply]
  rw [hsplit, hω.tsum_add (summable_bernoulliConvWeight h1), tsum_bernoulliConvWeight h1]

end CoinAndDigits

/-! ### Continuity, Coin Pushforward, and Topological Support (`2 ≤ b`) -/

section SupportAndPushforward

/-- For `2 ≤ b`, `cantorDigitEval b : (ℕ → Bool) → ℝ` is continuous on the product space
`ℕ → Bool`. -/
@[fun_prop]
theorem continuous_cantorDigitEval {b : ℕ} (hb : 2 ≤ b) : Continuous (cantorDigitEval b) := by
  have h1 : (1 : ℝ) < b := by exact_mod_cast hb
  rw [show cantorDigitEval b =
      fun r : ℕ → Bool ↦ ∑' j : ℕ, (if r j then (2 : ℝ) else 0) / (b : ℝ) ^ (j + 1) from
    funext (cantorDigitEval_def b)]
  refine continuous_tsum
    (fun j ↦ (continuous_of_discreteTopology
      (f := fun d : Bool ↦ (if d then (2 : ℝ) else 0) / (b : ℝ) ^ (j + 1))).comp
      (continuous_apply j))
    ((summable_bernoulliConvWeight h1).mul_left 2) fun j r ↦ ?_
  rw [Real.norm_eq_abs, bernoulliConvWeight_apply, div_eq_mul_inv]
  cases r j <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, abs_zero]
  · positivity
  · rw [abs_of_nonneg (by positivity)]

/-- For `2 ≤ b`, `cantorDigitSet b` is a compact subset of `ℝ`. -/
theorem isCompact_cantorDigitSet {b : ℕ} (hb : 2 ≤ b) : IsCompact (cantorDigitSet b) := by
  rw [cantorDigitSet_def]
  exact isCompact_range (continuous_cantorDigitEval hb)

/-- For `2 ≤ b`, `cantorDigitSet b` is a closed subset of `ℝ`. -/
theorem isClosed_cantorDigitSet {b : ℕ} (hb : 2 ≤ b) : IsClosed (cantorDigitSet b) :=
  (isCompact_cantorDigitSet hb).isClosed

private lemma measurable_decide_nonneg : Measurable fun u : ℝ ↦ decide (0 ≤ u) := by
  classical
  have heq : (fun u : ℝ ↦ decide (0 ≤ u)) =
      Set.piecewise (Set.Ici 0) (fun _ ↦ true) (fun _ ↦ false) := by
    ext u; by_cases hu : (0 : ℝ) ≤ u <;> simp [Set.piecewise, hu]
  rw [heq]
  exact Measurable.piecewise measurableSet_Ici measurable_const measurable_const

private lemma map_decide_nonneg_rademacherMeasure :
    TauCeti.Probability.rademacherMeasure.map (fun u : ℝ ↦ decide (0 ≤ u)) =
      cantorCoinSingleMeasure := by
  classical
  ext s _
  rw [Measure.map_apply measurable_decide_nonneg MeasurableSet.of_discrete,
    TauCeti.Probability.rademacherMeasure_eq, cantorCoinSingleMeasure_def]
  simp only [_root_.add_apply, _root_.smul_apply,
    Measure.dirac_apply' _ (measurable_decide_nonneg MeasurableSet.of_discrete),
    Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply, Set.mem_preimage,
    Pi.one_apply]
  have hneg : decide ((0 : ℝ) ≤ -1) = false := decide_eq_false (by norm_num)
  have hpos : decide ((0 : ℝ) ≤ 1) = true := decide_eq_true (by norm_num)
  rw [hneg, hpos]
  simp only [smul_eq_mul]
  congr 2 <;> norm_num

private lemma map_decide_nonneg_rademacherSeqMeasure :
    (rademacherSeqMeasure ℕ).map (fun (ω : RademacherSeq ℕ) (j : ℕ) ↦ decide (0 ≤ ω j)) =
      cantorCoinMeasure := by
  rw [rademacherSeqMeasure_def, cantorCoinMeasure_def,
    Measure.infinitePi_map_pi _ fun _ ↦ measurable_decide_nonneg]
  simp_rw [map_decide_nonneg_rademacherMeasure]

/-- Pushforward representation for `2 ≤ b`: `shiftedBernoulliConvMeasure b` equals the pushforward
of the infinite fair-coin product measure `cantorCoinMeasure` under `cantorDigitEval b`. -/
theorem shiftedBernoulliConvMeasure_eq_map_cantorCoinMeasure {b : ℕ} (hb : 2 ≤ b) :
    shiftedBernoulliConvMeasure b = cantorCoinMeasure.map (cantorDigitEval b) := by
  have h1 : (1 : ℝ) < b := by exact_mod_cast hb
  let Θ : RademacherSeq ℕ → (ℕ → Bool) := fun ω j ↦ decide (0 ≤ ω j)
  have hΘ : Measurable Θ :=
    measurable_pi_iff.mpr fun j ↦ measurable_decide_nonneg.comp (measurable_pi_apply j)
  have hae_pm : ∀ᵐ ω ∂rademacherSeqMeasure ℕ, ∀ j : ℕ, ω j = 1 ∨ ω j = -1 :=
    ae_all_iff.mpr fun j ↦
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (measure_map_eval_rademacherSeq ℕ j)
  have hae_eq :
      ((fun x : ℝ ↦ x + 1 / ((b : ℝ) - 1)) ∘ bernoulliConvSeries b) =ᵐ[rademacherSeqMeasure ℕ]
        (cantorDigitEval b ∘ Θ) := by
    filter_upwards [hae_pm, ae_rademacherWalk_eq_tsum isIIDRademacherSeq_rademacherSeq h1,
      ae_summable_div_pow_of_isIIDRademacherSeq isIIDRademacherSeq_rademacherSeq h1]
      with ω hω_pm hω_ser hω_sum
    have hser : bernoulliConvSeries b ω = ∑' j : ℕ, ω j / (b : ℝ) ^ (j + 1) := by
      simpa [bernoulliConvSeries_def, rademacherWalk_eq_comp] using hω_ser
    dsimp only [Function.comp_apply]
    rw [hser, cantorDigitEval_def, ← tsum_bernoulliConvWeight h1,
      ← hω_sum.tsum_add (summable_bernoulliConvWeight h1)]
    refine tsum_congr fun j ↦ ?_
    rw [bernoulliConvWeight_apply, ← one_div, ← add_div]
    congr 1
    rcases hω_pm j with hj | hj
    · simp [Θ, hj]; norm_num
    · simp [Θ, hj]
  rw [shiftedBernoulliConvMeasure_def, bernoulliConvMeasure_of_one_lt h1,
    Measure.map_map (measurable_add_const _) (measurable_bernoulliConvSeries b),
    Measure.map_congr hae_eq,
    ← Measure.map_map (continuous_cantorDigitEval hb).measurable hΘ,
    map_decide_nonneg_rademacherSeqMeasure]

/-- Topological support theorem for `2 ≤ b`: the support of `shiftedBernoulliConvMeasure b` equals
`cantorDigitSet b`. -/
theorem support_shiftedBernoulliConvMeasure {b : ℕ} (hb : 2 ≤ b) :
    (shiftedBernoulliConvMeasure b).support = cantorDigitSet b := by
  refine Subset.antisymm ?_ ?_
  · refine Measure.support_subset_of_isClosed (isClosed_cantorDigitSet hb) ?_
    rw [mem_ae_iff, shiftedBernoulliConvMeasure_eq_map_cantorCoinMeasure hb,
      Measure.map_apply (continuous_cantorDigitEval hb).measurable
        (isClosed_cantorDigitSet hb).isOpen_compl.measurableSet,
      cantorDigitSet_def]
    have hempty : cantorDigitEval b ⁻¹' (Set.range (cantorDigitEval b))ᶜ = ∅ := by
      ext r
      simp
    rw [hempty, measure_empty]
  · rintro _ ⟨r, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hVU, hVopen, hrV⟩ := mem_nhds_iff.mp hU
    have hWopen : IsOpen (cantorDigitEval b ⁻¹' V) :=
      hVopen.preimage (continuous_cantorDigitEval hb)
    obtain ⟨I, u, hu, hIsub⟩ := isOpen_pi_iff.mp hWopen r hrV
    let N : ℕ := I.sup (· + 1)
    let η : Fin N → Bool := fun j ↦ r j.1
    have hcyl_I : {s : ℕ → Bool | ∀ j : Fin N, s j.1 = η j} ⊆ (I : Set ℕ).pi u := by
      intro s hs i hi
      have hiN : i < N := Finset.le_sup (f := (· + 1)) hi
      have hsr : s i = r i := hs ⟨i, hiN⟩
      rw [hsr]
      exact (hu i hi).2
    have hcyl_sub : {s : ℕ → Bool | ∀ j : Fin N, s j.1 = η j} ⊆ cantorDigitEval b ⁻¹' V :=
      hcyl_I.trans hIsub
    calc (0 : ℝ≥0∞)
        < 1 / (2 : ℝ≥0∞) ^ N :=
          ENNReal.div_pos one_ne_zero (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      _ = cantorCoinMeasure {s : ℕ → Bool | ∀ j : Fin N, s j.1 = η j} :=
          (cantorCoinMeasure_cylinder η).symm
      _ ≤ cantorCoinMeasure (cantorDigitEval b ⁻¹' V) := measure_mono hcyl_sub
      _ = shiftedBernoulliConvMeasure b V := by
          rw [shiftedBernoulliConvMeasure_eq_map_cantorCoinMeasure hb,
            Measure.map_apply (continuous_cantorDigitEval hb).measurable hVopen.measurableSet]
      _ ≤ shiftedBernoulliConvMeasure b U := measure_mono hVU

/-- `HasLaw` topological support theorem for `2 ≤ b`: if `S` has law `bernoulliConvMeasure b` under
`P`, then the distribution of `S + 1 / (b - 1)` has topological support `cantorDigitSet b`. -/
theorem HasLaw.support_map_add_inv_sub_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {b : ℕ} (hb : 2 ≤ b) {S : Ω → ℝ} (hS : HasLaw S (bernoulliConvMeasure b) P) :
    (P.map fun ω ↦ S ω + 1 / ((b : ℝ) - 1)).support = cantorDigitSet b := by
  rw [hS.shiftedBernoulliConvMeasure.map_eq, support_shiftedBernoulliConvMeasure hb]

end SupportAndPushforward

/-! ### Separated Cylinder Intervals, Homeomorphism, and Uniform Masses (`3 ≤ b`) -/

section SeparatedCylinders

/-- Closed level-`N` base-`b` cylinder interval
`[∑ j : Fin N, η_j / b^{j+1}, ∑ j : Fin N, η_j / b^{j+1} + 2 / ((b - 1) b^N)]` associated with a
prefix `η : Fin N → Bool`. -/
@[expose]
def cantorCylinderInterval (b : ℕ) {N : ℕ} (η : Fin N → Bool) : Set ℝ :=
  Set.Icc (∑ j : Fin N, (if η j then (2 : ℝ) else 0) / (b : ℝ) ^ (j.1 + 1))
    ((∑ j : Fin N, (if η j then (2 : ℝ) else 0) / (b : ℝ) ^ (j.1 + 1)) +
      2 / (((b : ℝ) - 1) * (b : ℝ) ^ N))

/-- Definitional unfolding of `ProbabilityTheory.cantorCylinderInterval`. -/
theorem cantorCylinderInterval_def (b : ℕ) {N : ℕ} (η : Fin N → Bool) :
    cantorCylinderInterval b η =
      Set.Icc (∑ j : Fin N, (if η j then (2 : ℝ) else 0) / (b : ℝ) ^ (j.1 + 1))
        ((∑ j : Fin N, (if η j then (2 : ℝ) else 0) / (b : ℝ) ^ (j.1 + 1)) +
          2 / (((b : ℝ) - 1) * (b : ℝ) ^ N)) := rfl

@[simp, grind =]
theorem cantorCylinderInterval_zero (b : ℕ) (η : Fin 0 → Bool) :
    cantorCylinderInterval b η = Set.Icc 0 (2 / ((b : ℝ) - 1)) := by
  simp [cantorCylinderInterval_def]

/-- Every cylinder interval `cantorCylinderInterval b η` is closed. -/
theorem isClosed_cantorCylinderInterval (b : ℕ) {N : ℕ} (η : Fin N → Bool) :
    IsClosed (cantorCylinderInterval b η) := isClosed_Icc

/-- Every cylinder interval `cantorCylinderInterval b η` is compact. -/
theorem isCompact_cantorCylinderInterval (b : ℕ) {N : ℕ} (η : Fin N → Bool) :
    IsCompact (cantorCylinderInterval b η) := isCompact_Icc

/-- Every cylinder interval `cantorCylinderInterval b η` is Borel-measurable. -/
theorem measurableSet_cantorCylinderInterval (b : ℕ) {N : ℕ} (η : Fin N → Bool) :
    MeasurableSet (cantorCylinderInterval b η) := measurableSet_Icc

/-- Prefix-tail decomposition of `cantorDigitEval b r` at level `N` for `2 ≤ b`. -/
theorem cantorDigitEval_eq_sum_add_shift {b : ℕ} (hb : 2 ≤ b) (r : ℕ → Bool) (N : ℕ) :
    cantorDigitEval b r =
      (∑ j : Fin N, (if r j.1 then (2 : ℝ) else 0) / (b : ℝ) ^ (j.1 + 1)) +
        cantorDigitEval b (fun k ↦ r (k + N)) / (b : ℝ) ^ N := by
  rw [cantorDigitEval_def,
    ← (summable_cantorDigitEval_term hb r).sum_add_tsum_nat_add N,
    Fin.sum_univ_eq_sum_range (fun j ↦ (if r j then (2 : ℝ) else 0) / (b : ℝ) ^ (j + 1)) N]
  congr 1
  rw [cantorDigitEval_def, div_eq_inv_mul,
    ← (summable_cantorDigitEval_term hb fun k ↦ r (k + N)).tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hpow : (b : ℝ) ^ (k + N + 1) = (b : ℝ) ^ N * (b : ℝ) ^ (k + 1) := by
    rw [show k + N + 1 = N + (k + 1) by omega, pow_add]
  rw [hpow, div_mul_eq_div_div_swap, inv_mul_eq_div]

/-- For `2 ≤ b`, if `r : ℕ → Bool` agrees with `η : Fin N → Bool` on the first `N` coordinates,
then `cantorDigitEval b r ∈ cantorCylinderInterval b η`. -/
theorem cantorDigitEval_mem_cantorCylinderInterval {b : ℕ} (hb : 2 ≤ b) {N : ℕ}
    {η : Fin N → Bool} {r : ℕ → Bool} (hr : ∀ j : Fin N, r j.1 = η j) :
    cantorDigitEval b r ∈ cantorCylinderInterval b η := by
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ N := by positivity
  rw [cantorCylinderInterval_def, Set.mem_Icc, cantorDigitEval_eq_sum_add_shift hb r N]
  have hsum : (∑ j : Fin N, (if r j.1 then (2 : ℝ) else 0) / (b : ℝ) ^ (j.1 + 1)) =
      ∑ j : Fin N, (if η j then (2 : ℝ) else 0) / (b : ℝ) ^ (j.1 + 1) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hr j]
  rw [hsum]
  constructor
  · linarith [div_nonneg (cantorDigitEval_nonneg b fun k ↦ r (k + N)) hb_pos.le]
  · have htail : cantorDigitEval b (fun k ↦ r (k + N)) / (b : ℝ) ^ N ≤
        2 / (((b : ℝ) - 1) * (b : ℝ) ^ N) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right (cantorDigitEval_le hb fun k ↦ r (k + N)) hb_pos.le
    linarith

/-- Recursive contraction step for `cantorCylinderInterval` under `Fin.cons` (`2 ≤ b`). -/
theorem cantorCylinderInterval_cons {b : ℕ} (hb : 2 ≤ b) {N : ℕ} (d : Bool)
    (η : Fin N → Bool) :
    cantorCylinderInterval b (Fin.cons d η) =
      (fun x : ℝ ↦ ((if d then (2 : ℝ) else 0) + x) / (b : ℝ)) ''
        cantorCylinderInterval b η := by
  have hb0 : (0 : ℝ) < b := by positivity
  let L : ℝ := ∑ j : Fin N, (if η j then (2 : ℝ) else 0) / (b : ℝ) ^ (j.1 + 1)
  let W : ℝ := 2 / (((b : ℝ) - 1) * (b : ℝ) ^ N)
  let c : ℝ := if d then 2 else 0
  let ζ : Fin (N + 1) → Bool := Fin.cons d η
  have hL : (∑ j : Fin (N + 1),
      (if ζ j then (2 : ℝ) else 0) / (b : ℝ) ^ (j.1 + 1)) = (c + L) / (b : ℝ) := by
    rw [Fin.sum_univ_succ, add_div]
    simp only [ζ, Fin.cons_zero, Fin.val_zero, zero_add, pow_one]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.cons_succ, Fin.val_succ]; rw [div_div, ← pow_succ]
  have hW : 2 / (((b : ℝ) - 1) * (b : ℝ) ^ (N + 1)) = W / (b : ℝ) := by
    dsimp only [W]; rw [div_div, mul_assoc, ← pow_succ]
  rw [cantorCylinderInterval_def, cantorCylinderInterval_def, hL, hW]
  ext y; simp only [Set.mem_Icc, Set.mem_image]
  constructor
  · rintro ⟨hy1, hy2⟩
    refine ⟨(b : ℝ) * y - c, ⟨?_, ?_⟩, ?_⟩
    · rw [div_le_iff₀ hb0] at hy1; change L ≤ (b : ℝ) * y - c; linarith
    · have hy2' : y ≤ (c + L + W) / (b : ℝ) := by linarith [add_div (c + L) W (b : ℝ)]
      rw [le_div_iff₀ hb0] at hy2'; change (b : ℝ) * y - c ≤ L + W; linarith
    · field_simp [hb0.ne']; ring
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨div_le_div_of_nonneg_right (by linarith) hb0.le, ?_⟩
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hb0.le

/-- For `2 ≤ b`, every cylinder interval `cantorCylinderInterval b η` is contained in
`[0, 2 / (b - 1)]`. -/
theorem cantorCylinderInterval_subset_Icc {b : ℕ} (hb : 2 ≤ b) {N : ℕ} (η : Fin N → Bool) :
    cantorCylinderInterval b η ⊆ Set.Icc 0 (2 / ((b : ℝ) - 1)) := by
  induction N with
  | zero => rw [cantorCylinderInterval_zero]
  | succ N ih =>
    have hb0 : (0 : ℝ) < b := by positivity
    have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
      have : (2 : ℝ) ≤ b := by exact_mod_cast hb
      linarith
    rw [← Fin.cons_self_tail η, cantorCylinderInterval_cons (by omega)]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hx0, hx1⟩ := ih (Fin.tail η) hx
    cases η 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Set.mem_Icc]
    · refine ⟨div_nonneg hx0 hb0.le, ?_⟩
      calc x / (b : ℝ)
          ≤ (2 / ((b : ℝ) - 1)) / (b : ℝ) := div_le_div_of_nonneg_right hx1 hb0.le
        _ ≤ (2 / ((b : ℝ) - 1)) / 1 := by
            have hb_ge : (1 : ℝ) ≤ b := by
              have : (2 : ℝ) ≤ b := by exact_mod_cast hb
              linarith
            exact div_le_div_of_nonneg_left (by positivity) zero_lt_one hb_ge
        _ = 2 / ((b : ℝ) - 1) := div_one _
    · refine ⟨div_nonneg (by linarith) hb0.le, ?_⟩
      rw [div_le_iff₀ hb0]
      have hident : 2 / ((b : ℝ) - 1) * (b : ℝ) = 2 + 2 / ((b : ℝ) - 1) := by
        field_simp [hb1.ne']
        ring
      linarith

/-- For `3 ≤ b`, distinct prefixes `η ≠ η'` in `Fin N → Bool` determine disjoint closed cylinder
intervals `cantorCylinderInterval b η` and `cantorCylinderInterval b η'`. -/
theorem disjoint_cantorCylinderInterval_of_ne {b : ℕ} (hb : 3 ≤ b) {N : ℕ}
    {η η' : Fin N → Bool} (hne : η ≠ η') :
    Disjoint (cantorCylinderInterval b η) (cantorCylinderInterval b η') := by
  induction N with
  | zero => exact (hne (Subsingleton.elim η η')).elim
  | succ N ih =>
    rw [Set.disjoint_left]; intro z hz hz'
    rw [← Fin.cons_self_tail η, cantorCylinderInterval_cons (by omega)] at hz
    rw [← Fin.cons_self_tail η', cantorCylinderInterval_cons (by omega)] at hz'
    obtain ⟨x, hx, hxz⟩ := hz
    obtain ⟨x', hx', hx'z⟩ := hz'
    have hb0 : (0 : ℝ) < b := by positivity
    have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
    have hwidth : 2 / ((b : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    obtain ⟨hx0, hx1⟩ := cantorCylinderInterval_subset_Icc (by omega) (Fin.tail η) hx
    obtain ⟨hx'0, hx'1⟩ := cantorCylinderInterval_subset_Icc (by omega) (Fin.tail η') hx'
    have heq : (if η 0 then (2 : ℝ) else 0) + x = (if η' 0 then (2 : ℝ) else 0) + x' :=
      (div_left_inj₀ hb0.ne').mp (hxz.trans hx'z.symm)
    by_cases h0 : η 0 = η' 0
    · rw [h0] at heq
      have hxx' : x = x' := by linarith
      rw [← hxx'] at hx'
      have htail_ne : Fin.tail η ≠ Fin.tail η' := fun htail ↦
        hne (by rw [← Fin.cons_self_tail η, ← Fin.cons_self_tail η', h0, htail])
      exact Set.disjoint_left.mp (ih htail_ne) hx hx'
    · cases hη0 : η 0 <;> cases hη'0 : η' 0
      · exact h0 (hη0.trans hη'0.symm)
      · simp only [hη0, hη'0, Bool.false_eq_true, ↓reduceIte, zero_add] at heq; linarith
      · simp only [hη0, hη'0, Bool.false_eq_true, ↓reduceIte, zero_add] at heq; linarith
      · exact h0 (hη0.trans hη'0.symm)

/-- For `3 ≤ b` and every `N : ℕ`, the family `{cantorCylinderInterval b η}_{η : Fin N → Bool}` is
pairwise disjoint. -/
theorem pairwiseDisjoint_cantorCylinderInterval {b : ℕ} (hb : 3 ≤ b) (N : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin N → Bool)) (cantorCylinderInterval b (N := N)) :=
  fun _ _ _ _ hne ↦ disjoint_cantorCylinderInterval_of_ne hb hne

/-- For `3 ≤ b`, the base-`b` `{0, 2}`-digit evaluation map `cantorDigitEval b` is injective. -/
theorem injective_cantorDigitEval {b : ℕ} (hb : 3 ≤ b) :
    Function.Injective (cantorDigitEval b) := by
  intro r r' hrr'
  ext n
  let η : Fin (n + 1) → Bool := fun j ↦ r j.1
  let η' : Fin (n + 1) → Bool := fun j ↦ r' j.1
  have hr_mem : cantorDigitEval b r ∈ cantorCylinderInterval b η :=
    cantorDigitEval_mem_cantorCylinderInterval (by omega) fun _ ↦ rfl
  have hr'_mem : cantorDigitEval b r ∈ cantorCylinderInterval b η' :=
    hrr' ▸ cantorDigitEval_mem_cantorCylinderInterval (by omega) fun _ ↦ rfl
  by_contra hne
  have hη_ne : η ≠ η' := fun h ↦ hne (congr_fun h (Fin.last n))
  exact Set.disjoint_left.mp (disjoint_cantorCylinderInterval_of_ne hb hη_ne) hr_mem hr'_mem

/-- Canonical homeomorphism `(ℕ → Bool) ≃ₜ cantorDigitSet b` induced by `cantorDigitEval b` when
`3 ≤ b`. -/
@[expose]
def cantorDigitHomeomorph {b : ℕ} (hb : 3 ≤ b) : (ℕ → Bool) ≃ₜ cantorDigitSet b :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofInjective (cantorDigitEval b) (injective_cantorDigitEval hb))
    ((continuous_cantorDigitEval (by omega)).subtype_mk fun r ↦ ⟨r, rfl⟩)

@[simp, grind =]
theorem cantorDigitHomeomorph_apply {b : ℕ} (hb : 3 ≤ b) (r : ℕ → Bool) :
    cantorDigitHomeomorph hb r = ⟨cantorDigitEval b r, cantorDigitEval_mem_cantorDigitSet b r⟩ :=
  rfl

@[simp, grind =]
theorem cantorDigitEval_cantorDigitHomeomorph_symm {b : ℕ} (hb : 3 ≤ b)
    (x : cantorDigitSet b) :
    cantorDigitEval b ((cantorDigitHomeomorph hb).symm x) = (x : ℝ) := by
  have h := (cantorDigitHomeomorph hb).apply_symm_apply x
  exact congr_arg Subtype.val h

/-- For `3 ≤ b`, the preimage of `cantorCylinderInterval b η` under `cantorDigitEval b` is the exact
coordinate cylinder `{r : ℕ → Bool | ∀ j : Fin N, r j.1 = η j}`. -/
theorem preimage_cantorDigitEval_cantorCylinderInterval {b : ℕ} (hb : 3 ≤ b) {N : ℕ}
    (η : Fin N → Bool) :
    cantorDigitEval b ⁻¹' cantorCylinderInterval b η =
      {r : ℕ → Bool | ∀ j : Fin N, r j.1 = η j} := by
  ext r
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · intro hr
    let η' : Fin N → Bool := fun j ↦ r j.1
    have hr' : cantorDigitEval b r ∈ cantorCylinderInterval b η' :=
      cantorDigitEval_mem_cantorCylinderInterval (by omega) fun _ ↦ rfl
    have hη : η' = η := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_cantorCylinderInterval_of_ne hb hne) hr' hr
    exact fun j ↦ congr_fun hη j
  · exact cantorDigitEval_mem_cantorCylinderInterval (by omega)

/-- For `3 ≤ b`, intersecting `cantorDigitSet b` with `cantorCylinderInterval b η` isolates the
image under `cantorDigitEval b` of the prefix cylinder `{r | ∀ j : Fin N, r j.1 = η j}`. -/
theorem cantorDigitSet_inter_cantorCylinderInterval {b : ℕ} (hb : 3 ≤ b) {N : ℕ}
    (η : Fin N → Bool) :
    cantorDigitSet b ∩ cantorCylinderInterval b η =
      cantorDigitEval b '' {r : ℕ → Bool | ∀ j : Fin N, r j.1 = η j} := by
  ext x
  simp only [cantorDigitSet_def, Set.mem_inter_iff, Set.mem_range, Set.mem_image,
    ← preimage_cantorDigitEval_cantorCylinderInterval hb, Set.mem_preimage]
  constructor
  · rintro ⟨⟨r, rfl⟩, hx⟩
    exact ⟨r, hx, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, rfl⟩, hr⟩

/-- Uniform cylinder mass (`3 ≤ b`): every level-`N` cylinder interval `cantorCylinderInterval b η`
has `shiftedBernoulliConvMeasure b` measure `1 / 2 ^ N`. -/
theorem shiftedBernoulliConvMeasure_cantorCylinderInterval {b : ℕ} (hb : 3 ≤ b) {N : ℕ}
    (η : Fin N → Bool) :
    shiftedBernoulliConvMeasure b (cantorCylinderInterval b η) = 1 / (2 : ℝ≥0∞) ^ N := by
  rw [shiftedBernoulliConvMeasure_eq_map_cantorCoinMeasure (by omega),
    Measure.map_apply (continuous_cantorDigitEval (by omega)).measurable
      (measurableSet_cantorCylinderInterval b η),
    preimage_cantorDigitEval_cantorCylinderInterval hb,
    cantorCoinMeasure_cylinder]

/-- Real-valued uniform cylinder mass (`3 ≤ b`): every level-`N` cylinder interval
`cantorCylinderInterval b η` has `(shiftedBernoulliConvMeasure b).real` mass `1 / 2 ^ N`. -/
theorem shiftedBernoulliConvMeasure_real_cantorCylinderInterval {b : ℕ} (hb : 3 ≤ b) {N : ℕ}
    (η : Fin N → Bool) :
    (shiftedBernoulliConvMeasure b).real (cantorCylinderInterval b η) = 1 / (2 : ℝ) ^ N := by
  rw [measureReal_def, shiftedBernoulliConvMeasure_cantorCylinderInterval hb,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

/-- `HasLaw` uniform cylinder probability (`3 ≤ b`): if `S` has law `bernoulliConvMeasure b` under
`P`, then `P {ω | S ω + 1 / (b - 1) ∈ cantorCylinderInterval b η} = 1 / 2 ^ N`. -/
theorem HasLaw.prob_add_inv_sub_one_mem_cantorCylinderInterval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {b : ℕ} (hb : 3 ≤ b) {S : Ω → ℝ}
    (hS : HasLaw S (bernoulliConvMeasure b) P) {N : ℕ} (η : Fin N → Bool) :
    P {ω | S ω + 1 / ((b : ℝ) - 1) ∈ cantorCylinderInterval b η} = 1 / (2 : ℝ≥0∞) ^ N := by
  rw [hS.shiftedBernoulliConvMeasure.measure_eq (p := (· ∈ cantorCylinderInterval b η))
      (measurableSet_cantorCylinderInterval b η), Set.ofPred_mem_eq,
    shiftedBernoulliConvMeasure_cantorCylinderInterval hb]

/-- Real-valued `HasLaw` uniform cylinder probability (`3 ≤ b`): if `S` has law
`bernoulliConvMeasure b` under `P`, then
`P.real {ω | S ω + 1 / (b - 1) ∈ cantorCylinderInterval b η} = 1 / 2 ^ N`. -/
theorem HasLaw.probReal_add_inv_sub_one_mem_cantorCylinderInterval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {b : ℕ} (hb : 3 ≤ b) {S : Ω → ℝ}
    (hS : HasLaw S (bernoulliConvMeasure b) P) {N : ℕ} (η : Fin N → Bool) :
    P.real {ω | S ω + 1 / ((b : ℝ) - 1) ∈ cantorCylinderInterval b η} = 1 / (2 : ℝ) ^ N := by
  rw [hS.shiftedBernoulliConvMeasure.measureReal_eq (p := (· ∈ cantorCylinderInterval b η))
      (measurableSet_cantorCylinderInterval b η), Set.ofPred_mem_eq,
    shiftedBernoulliConvMeasure_real_cantorCylinderInterval hb]

end SeparatedCylinders

/-! ### Ternary Middle-Thirds Cantor Set and Cantor–Lebesgue Law (`b = 3`) -/

section TernaryCantor

/-- At base `b = 3`, `cantorDigitEval 3 r` agrees with `Real.ofDigits` of the `{0, 2}` ternary
sequence `j ↦ _root_.cond (r j) 2 0`. -/
theorem cantorDigitEval_three_eq_ofDigits (r : ℕ → Bool) :
    cantorDigitEval 3 r = Real.ofDigits fun j ↦ _root_.cond (r j) (2 : Fin 3) 0 := by
  rw [cantorDigitEval_def, Real.ofDigits]
  refine tsum_congr fun j ↦ ?_
  rw [Real.ofDigitsTerm, ← div_eq_mul_inv]; cases r j <;> simp

/-- At base `b = 3`, `cantorDigitSet 3` coincides with the classical middle-thirds `cantorSet`. -/
theorem cantorDigitSet_three_eq_cantorSet : cantorDigitSet 3 = cantorSet := by
  ext x; rw [mem_cantorDigitSet_iff]
  constructor
  · rintro ⟨r, rfl⟩
    rw [cantorDigitEval_three_eq_ofDigits]; exact ofDigits_bool_to_fin_three_mem_cantorSet r
  · intro hx
    refine ⟨cantorSetEquivNatToBool ⟨x, hx⟩, ?_⟩
    rw [cantorDigitEval_three_eq_ofDigits]
    exact congr_arg Subtype.val (cantorSetEquivNatToBool.symm_apply_apply ⟨x, hx⟩)

/-- At `b = 3`, the topological support of `shiftedBernoulliConvMeasure 3` equals `cantorSet`. -/
theorem support_shiftedBernoulliConvMeasure_three :
    (shiftedBernoulliConvMeasure 3).support = cantorSet := by
  rw [support_shiftedBernoulliConvMeasure (by decide : 2 ≤ 3), cantorDigitSet_three_eq_cantorSet]

/-- If `S` has law `bernoulliConvMeasure 3` under `P`, then the distribution of `S + 1 / 2` has
topological support equal to the middle-thirds `cantorSet`. -/
theorem HasLaw.support_map_add_half_eq_cantorSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} (hS : HasLaw S (bernoulliConvMeasure 3) P) :
    (P.map fun ω ↦ S ω + 1 / 2).support = cantorSet := by
  have hfn : (fun ω ↦ S ω + (1 / 2 : ℝ)) = fun ω ↦ S ω + 1 / (((3 : ℕ) : ℝ) - 1) := by
    ext ω; norm_num
  rw [hfn, hS.support_map_add_inv_sub_one (by decide : 2 ≤ 3), cantorDigitSet_three_eq_cantorSet]

/-- Explicit ternary interval formula: `cantorCylinderInterval 3 η` has length `1 / 3 ^ N`. -/
theorem cantorCylinderInterval_three_eq {N : ℕ} (η : Fin N → Bool) :
    cantorCylinderInterval 3 η =
      Set.Icc (∑ j : Fin N, (if η j then (2 : ℝ) else 0) / (3 : ℝ) ^ (j.1 + 1))
        ((∑ j : Fin N, (if η j then (2 : ℝ) else 0) / (3 : ℝ) ^ (j.1 + 1)) +
          1 / (3 : ℝ) ^ N) := by
  rw [cantorCylinderInterval_def]; congr 2; ring

/-- Every level-`N` `preCantorSet N` equals the union of the `2 ^ N` ternary cylinder intervals
`cantorCylinderInterval 3 η`. -/
theorem preCantorSet_eq_iUnion_cantorCylinderInterval (N : ℕ) :
    preCantorSet N = ⋃ η : Fin N → Bool, cantorCylinderInterval 3 η := by
  induction N with
  | zero =>
    rw [preCantorSet_zero]; ext x
    simp only [Set.mem_iUnion, cantorCylinderInterval_zero]; norm_num
  | succ N ih =>
    rw [preCantorSet_succ, ih, Set.image_iUnion, Set.image_iUnion]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨η, hx⟩ | ⟨η, hx⟩)
      · refine ⟨Fin.cons false η, ?_⟩
        rw [cantorCylinderInterval_cons (by decide : 2 ≤ 3)]
        simpa using hx
      · refine ⟨Fin.cons true η, ?_⟩
        rw [cantorCylinderInterval_cons (by decide : 2 ≤ 3)]
        simpa using hx
    · rintro ⟨ζ, hx⟩
      rw [← Fin.cons_self_tail ζ, cantorCylinderInterval_cons (by decide : 2 ≤ 3)] at hx
      cases hζ : ζ 0
      · exact Or.inl ⟨Fin.tail ζ, by simpa [hζ] using hx⟩
      · exact Or.inr ⟨Fin.tail ζ, by simpa [hζ] using hx⟩

/-- Level-by-level cylinder intersection formula for the middle-thirds `cantorSet`:
`cantorSet = ⋂ N : ℕ, ⋃ η : Fin N → Bool, cantorCylinderInterval 3 η`. -/
theorem cantorSet_eq_iInter_iUnion_cantorCylinderInterval :
    cantorSet = ⋂ N : ℕ, ⋃ η : Fin N → Bool, cantorCylinderInterval 3 η := by
  simp_rw [cantorSet, preCantorSet_eq_iUnion_cantorCylinderInterval]

/-- At `b = 3`, `shiftedBernoulliConvMeasure 3` assigns mass `1 / 2 ^ N` to each level-`N` ternary
Cantor interval `cantorCylinderInterval 3 η`. -/
theorem shiftedBernoulliConvMeasure_three_cantorCylinderInterval {N : ℕ} (η : Fin N → Bool) :
    shiftedBernoulliConvMeasure 3 (cantorCylinderInterval 3 η) = 1 / (2 : ℝ≥0∞) ^ N :=
  shiftedBernoulliConvMeasure_cantorCylinderInterval (by decide : 3 ≤ 3) η

/-- Real-valued cylinder mass of `shiftedBernoulliConvMeasure 3` on `cantorCylinderInterval 3 η`. -/
theorem shiftedBernoulliConvMeasure_three_real_cantorCylinderInterval {N : ℕ}
    (η : Fin N → Bool) :
    (shiftedBernoulliConvMeasure 3).real (cantorCylinderInterval 3 η) = 1 / (2 : ℝ) ^ N :=
  shiftedBernoulliConvMeasure_real_cantorCylinderInterval (by decide : 3 ≤ 3) η

/-- If `S` has law `bernoulliConvMeasure 3` under `P`, then `S + 1 / 2` lands in each level-`N`
ternary Cantor interval `cantorCylinderInterval 3 η` with probability `1 / 2 ^ N`. -/
theorem HasLaw.prob_add_half_mem_cantorCylinderInterval_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : Ω → ℝ} (hS : HasLaw S (bernoulliConvMeasure 3) P) {N : ℕ}
    (η : Fin N → Bool) :
    P {ω | S ω + 1 / 2 ∈ cantorCylinderInterval 3 η} = 1 / (2 : ℝ≥0∞) ^ N := by
  have hset : {ω | S ω + (1 / 2 : ℝ) ∈ cantorCylinderInterval 3 η} =
      {ω | S ω + 1 / (((3 : ℕ) : ℝ) - 1) ∈ cantorCylinderInterval 3 η} := by
    ext ω; norm_num
  rw [hset]
  exact hS.prob_add_inv_sub_one_mem_cantorCylinderInterval (by decide : 3 ≤ 3) η

end TernaryCantor

/-! ### Benchmarks and Hypothesis Sharpness (`b = 2` and `b ≤ 1`) -/

section SharpnessAndBenchmarks

/-- Sharpness of `3 ≤ b` in `injective_cantorDigitEval`: at `b = 2`, `cantorDigitEval 2` is not
injective (`1 = 2 / 2 + 0 + ⋯ = 0 + 2 / 4 + 2 / 8 + ⋯`). -/
theorem not_injective_cantorDigitEval_two : ¬ Function.Injective (cantorDigitEval 2) := by
  intro hinj
  let r₁ : ℕ → Bool := fun j ↦ decide (j = 0)
  let r₂ : ℕ → Bool := fun j ↦ decide (j ≠ 0)
  have hr₁ : cantorDigitEval 2 r₁ = 1 := by
    rw [cantorDigitEval_def, tsum_eq_single 0]
    · simp [r₁]
    · intro j hj
      simp [r₁, hj]
  have hr₂ : cantorDigitEval 2 r₂ = 1 := by
    rw [cantorDigitEval_eq_sum_add_shift (by decide : 2 ≤ 2) r₂ 1]
    have hshift : (fun k : ℕ ↦ r₂ (k + 1)) = fun _ ↦ true := funext fun k ↦ by simp [r₂]
    rw [hshift, cantorDigitEval_const_true (by decide : 2 ≤ 2)]
    simp only [r₂, Fin.sum_univ_one, Fin.val_zero, ne_eq, not_true_eq_false, decide_false,
      Bool.false_eq_true, ↓reduceIte, zero_div, zero_add, pow_one]
    norm_num
  have heq := congr_fun (hinj (hr₁.trans hr₂.symm)) 0
  simp [r₁, r₂] at heq

/-- Sharpness of `3 ≤ b` in `pairwiseDisjoint_cantorCylinderInterval`: at `b = 2` and `N = 1`, the
cylinder intervals `[0, 1]` and `[1, 2]` share the midpoint `1`. -/
theorem not_pairwiseDisjoint_cantorCylinderInterval_two :
    ¬ Set.PairwiseDisjoint (Set.univ : Set (Fin 1 → Bool)) (cantorCylinderInterval 2 (N := 1)) := by
  intro hdisj
  let η₀ : Fin 1 → Bool := fun _ ↦ false
  let η₁ : Fin 1 → Bool := fun _ ↦ true
  have hne : η₀ ≠ η₁ := fun h ↦ by simpa [η₀, η₁] using congr_fun h 0
  have h0 : (1 : ℝ) ∈ cantorCylinderInterval 2 η₀ := by
    rw [cantorCylinderInterval_def]
    simp only [η₀, Bool.false_eq_true, ↓reduceIte, zero_div, Finset.sum_const_zero, zero_add,
      Set.mem_Icc]
    norm_num
  have h1 : (1 : ℝ) ∈ cantorCylinderInterval 2 η₁ := by
    rw [cantorCylinderInterval_def]
    simp only [η₁, ↓reduceIte, Fin.sum_univ_one, Fin.val_zero, zero_add, pow_one, Set.mem_Icc]
    norm_num
  exact Set.disjoint_left.mp (hdisj (Set.mem_univ η₀) (Set.mem_univ η₁) hne) h0 h1

/-- At the dyadic overlap threshold `b = 2`, `cantorDigitSet 2` fills the entire interval `[0, 2]`.
-/
theorem cantorDigitSet_two_eq_Icc : cantorDigitSet 2 = Set.Icc 0 2 := by
  refine Subset.antisymm ?_ ?_
  · refine (cantorDigitSet_subset_Icc (by decide : 2 ≤ 2)).trans fun x hx ↦ ?_
    rw [Set.mem_Icc] at hx ⊢
    exact ⟨hx.1, by linarith [show (2 : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 by norm_num]⟩
  · intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · refine ⟨fun _ ↦ true, ?_⟩
      rw [cantorDigitEval_const_true (by decide : 2 ≤ 2)]; norm_num
    · have hy : x / 2 ∈ Set.Ico 0 1 := ⟨by linarith [hx.1], by linarith⟩
      have hsum := (Real.hasSum_ofDigitsTerm_digits (x / 2) (b := 2) (by decide) hy).mul_left 2
      rw [mul_div_cancel₀ x two_ne_zero] at hsum
      set d := Real.digits (x / 2) 2
      refine ⟨fun j ↦ decide ((d j).1 = 1), ?_⟩
      rw [cantorDigitEval_def, ← hsum.tsum_eq]
      refine tsum_congr fun j ↦ ?_
      rw [Real.ofDigitsTerm, ← mul_assoc, ← div_eq_mul_inv]
      congr 1
      have hdj : (d j).1 = 0 ∨ (d j).1 = 1 := by have hlt2 := (d j).2; omega
      rcases hdj with h0 | h1
      · simp [h0]
      · simp [h1]

/-- For `b ≤ 1`, `shiftedBernoulliConvMeasure b` collapses to the zero measure. -/
theorem shiftedBernoulliConvMeasure_of_le_one {b : ℕ} (hb : b ≤ 1) :
    shiftedBernoulliConvMeasure b = 0 := by
  have hb' : (b : ℝ) ≤ 1 := by exact_mod_cast hb
  rw [shiftedBernoulliConvMeasure_def, bernoulliConvMeasure_of_le_one hb', Measure.map_zero]

/-- Boundary evaluation at `b = 1`: `shiftedBernoulliConvMeasure 1 = 0`. -/
@[simp, grind =]
theorem shiftedBernoulliConvMeasure_one_eq_zero : shiftedBernoulliConvMeasure 1 = 0 :=
  shiftedBernoulliConvMeasure_of_le_one le_rfl

/-- Boundary evaluation at `b = 0`: `shiftedBernoulliConvMeasure 0 = 0`. -/
@[simp, grind =]
theorem shiftedBernoulliConvMeasure_zero_eq_zero : shiftedBernoulliConvMeasure 0 = 0 :=
  shiftedBernoulliConvMeasure_of_le_one (Nat.zero_le 1)

end SharpnessAndBenchmarks

end ProbabilityTheory
