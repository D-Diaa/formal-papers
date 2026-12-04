module

public import PaperLib.Probability.Distributions.ZeroTruncatedPoisson
public import PaperLib.Probability.SteinMethod.ProbabilityMetrics
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.SteinMethod.MultivariatePoisson
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Shifted-Geometric Stein Method and Waiting Times for Unbordered Patterns

This file develops Stein's method for shifted geometric approximation on the positive integers
(`ProbabilityTheory.shiftedGeometricMeasure`) and proves Peköz's total-variation bound for the
first waiting time of an unbordered (self-non-overlapping) pattern of length `k ≥ 1` in an
independent identically distributed sequence, together with the induced perturbation bound for
parallel pattern waiting times stopped at a zero-truncated Poisson count.

For `p ∈ (0, 1]` and a test set `A ⊆ ℕ`, the shifted-geometric Stein equation
`(1 - p) g(m + 1) - g(m) = A.indicator 1 m - (shiftedGeometricMeasure p).real A` (`m ≥ 1`) with
initial condition `g(1) = 0` has explicit forward-difference increment
`shiftedGeometricSteinDelta p A m`, given by
`A.indicator 1 m - ∑' s, p * (1 - p) ^ s * A.indicator 1 (m + 1 + s)`, whose absolute value is
uniformly bounded by `1` independently of `p` and `A`. Telescoping
`shiftedGeometricSteinSol p A m = ∑ j ∈ Finset.Ico 1 m, shiftedGeometricSteinDelta p A j` converts
the Stein discrepancy of any integrable positive-integer random variable `V` into the series of
memoryless-hazard defects `∑' m, |P.real {V = m + 1} - p * P.real {m < V}|`.

When `w : Fin k → α` (`k ≥ 1`) is an unbordered pattern, any match starting at position `m`
deterministically rules out matches at positions `m - k + 1, ..., m - 1`. Independence of disjoint
coordinate blocks in an i.i.d. sequence `X` then yields the exact delayed renewal identity
`P.real {V = m} = p * P.real {m - k < V}` for all `m ≥ 1`, whose Stein defect series telescopes to
at most `(k - 1) * p`. Mixing coordinatewise suprema over an independent zero-truncated Poisson
system count `M` yields the parallel waiting-time bound
`tvDist / 2 ≤ θ * p * (k - 1) / (1 - exp (-θ))`. All results are proved under standard Lean axioms.

## Main declarations

- **Shifted-geometric Stein equation (`ProbabilityTheory`)**:
  `ProbabilityTheory.shiftedGeometricSteinDelta`,
  `ProbabilityTheory.abs_shiftedGeometricSteinDelta_le_one`,
  `ProbabilityTheory.shiftedGeometricSteinSol`,
  `ProbabilityTheory.shiftedGeometricSteinSol_spec`,
  `ProbabilityTheory.summable_abs_measureReal_eq_sub_mul_gt`,
  `ProbabilityTheory.tvDist_div_two_shiftedGeometricMeasure_le_of_rec`,
  `ProbabilityTheory.tvDist_shiftedGeometricMeasure_le_of_rec`.
- **Unbordered patterns and Peköz's geometric approximation (`ProbabilityTheory`)**:
  `ProbabilityTheory.IsUnborderedPattern`,
  `ProbabilityTheory.firstPatternWaitingTime`,
  `ProbabilityTheory.measurable_firstPatternWaitingTime`,
  `ProbabilityTheory.measure_firstPatternWaitingTime_eq_zero`,
  `ProbabilityTheory.integrable_firstPatternWaitingTime`,
  `ProbabilityTheory.measureReal_firstPatternWaitingTime_eq_of_unbordered`,
  `ProbabilityTheory.pekoz_tvDist_div_two_firstPatternWaitingTime_le`,
  `ProbabilityTheory.pekoz_tvDist_firstPatternWaitingTime_le`.
- **Zero-truncated Poisson stopped parallel systems and witnesses (`ProbabilityTheory`)**:
  `ProbabilityTheory.tvDist_div_two_stoppedMax_zeroTruncatedPoisson_nat_le`,
  `ProbabilityTheory.tvDist_stoppedMax_zeroTruncatedPoisson_nat_le`,
  `ProbabilityTheory.tvDist_div_two_ztpMax_firstPatternWaitingTime_le`,
  `ProbabilityTheory.tvDist_ztpMax_firstPatternWaitingTime_le`,
  `ProbabilityTheory.isUnborderedPattern_len_one`,
  `ProbabilityTheory.isUnborderedPattern_false_true`,
  `ProbabilityTheory.exists_firstPatternWaitingTime_len_one_tvDist_eq_zero`,
  `ProbabilityTheory.exists_firstPatternWaitingTime_false_true_witness`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section ShiftedGeometricStein

private noncomputable def steinTailSum (p : unitInterval) (A : Set ℕ) (m : ℕ) : ℝ :=
  ∑' s : ℕ, (p : ℝ) * (1 - (p : ℝ)) ^ s * A.indicator 1 (m + 1 + s)

private lemma indicator_one_nonneg (A : Set ℕ) (n : ℕ) : 0 ≤ A.indicator (1 : ℕ → ℝ) n :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) n

private lemma indicator_one_le_one (A : Set ℕ) (n : ℕ) : A.indicator (1 : ℕ → ℝ) n ≤ 1 := by
  classical rw [Set.indicator_apply]; split_ifs <;> norm_num

private lemma summable_geom_weight {p : unitInterval} (hp : p ≠ 0) :
    Summable (fun s : ℕ ↦ (p : ℝ) * (1 - (p : ℝ)) ^ s) :=
  (hasSum_one_geometricMeasure hp).summable.congr fun _ ↦ mul_comm _ _

private lemma tsum_geom_weight {p : unitInterval} (hp : p ≠ 0) :
    (∑' s : ℕ, (p : ℝ) * (1 - (p : ℝ)) ^ s) = 1 :=
  ((hasSum_one_geometricMeasure hp).congr_fun fun _ ↦ mul_comm _ _).tsum_eq

private lemma summable_steinTailSum {p : unitInterval} (hp : p ≠ 0) (A : Set ℕ) (m : ℕ) :
    Summable (fun s : ℕ ↦ (p : ℝ) * (1 - (p : ℝ)) ^ s * A.indicator 1 (m + 1 + s)) :=
  Summable.of_nonneg_of_le
    (fun s ↦ mul_nonneg (mul_nonneg p.2.1 (pow_nonneg (sub_nonneg.mpr p.2.2) s))
      (indicator_one_nonneg A _))
    (fun s ↦ mul_le_of_le_one_right (mul_nonneg p.2.1 (pow_nonneg (sub_nonneg.mpr p.2.2) s))
      (indicator_one_le_one A _))
    (summable_geom_weight hp)

private lemma steinTailSum_mem_Icc (p : unitInterval) (A : Set ℕ) (m : ℕ) :
    0 ≤ steinTailSum p A m ∧ steinTailSum p A m ≤ 1 := by
  by_cases hp : p = 0
  · subst hp; simp [steinTailSum]
  · refine ⟨tsum_nonneg fun s ↦ mul_nonneg
        (mul_nonneg p.2.1 (pow_nonneg (sub_nonneg.mpr p.2.2) s)) (indicator_one_nonneg A _), ?_⟩
    exact ((summable_steinTailSum hp A m).tsum_le_tsum
      (fun s ↦ mul_le_of_le_one_right (mul_nonneg p.2.1 (pow_nonneg (sub_nonneg.mpr p.2.2) s))
        (indicator_one_le_one A _))
      (summable_geom_weight hp)).trans_eq (tsum_geom_weight hp)

private lemma steinTailSum_step {p : unitInterval} (hp : p ≠ 0) (A : Set ℕ) (m : ℕ) :
    steinTailSum p A m =
      (p : ℝ) * A.indicator 1 (m + 1) + (1 - (p : ℝ)) * steinTailSum p A (m + 1) := by
  rw [steinTailSum, (summable_steinTailSum hp A m).tsum_eq_zero_add]
  simp only [pow_zero, mul_one, add_zero]
  congr 1
  rw [steinTailSum, ← tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  have hidx : m + 1 + (s + 1) = (m + 1) + 1 + s := by omega
  rw [hidx, pow_succ']; ring

private lemma steinTailSum_zero {p : unitInterval} (hp : p ≠ 0) (A : Set ℕ) :
    steinTailSum p A 0 = (shiftedGeometricMeasure p).real A := by
  have hind : ∫ x, A.indicator (1 : ℕ → ℝ) x ∂shiftedGeometricMeasure p =
      (shiftedGeometricMeasure p).real A := integral_indicator_one MeasurableSet.of_discrete
  rw [← hind, shiftedGeometricMeasure_apply,
    integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable,
    integral_geometricMeasure hp, steinTailSum]
  refine tsum_congr fun s ↦ ?_
  have hidx : 0 + 1 + s = s + 1 := by omega
  rw [hidx, smul_eq_mul]; ring

/-- Forward-difference increment `g(m + 1) - g(m)` of the solution to the shifted-geometric Stein
equation for `shiftedGeometricMeasure p` and test set `A ⊆ ℕ`. -/
noncomputable def shiftedGeometricSteinDelta (p : unitInterval) (A : Set ℕ) (m : ℕ) : ℝ :=
  A.indicator 1 m - ∑' s : ℕ, (p : ℝ) * (1 - (p : ℝ)) ^ s * A.indicator 1 (m + 1 + s)

/-- Unapplied definitional equality for `shiftedGeometricSteinDelta`. -/
theorem shiftedGeometricSteinDelta_def :
    shiftedGeometricSteinDelta = fun (p : unitInterval) (A : Set ℕ) (m : ℕ) ↦
      A.indicator 1 m - ∑' s : ℕ, (p : ℝ) * (1 - (p : ℝ)) ^ s * A.indicator 1 (m + 1 + s) := by
  rfl

/-- Applied definitional equality for `shiftedGeometricSteinDelta`. -/
@[simp]
theorem shiftedGeometricSteinDelta_apply (p : unitInterval) (A : Set ℕ) (m : ℕ) :
    shiftedGeometricSteinDelta p A m =
      A.indicator 1 m - ∑' s : ℕ, (p : ℝ) * (1 - (p : ℝ)) ^ s * A.indicator 1 (m + 1 + s) := by
  rfl

/-- Uniform contractivity of the shifted-geometric Stein increment:
`|shiftedGeometricSteinDelta p A m| ≤ 1` for every `p ∈ [0, 1]`, `A ⊆ ℕ`, and `m : ℕ`. -/
theorem abs_shiftedGeometricSteinDelta_le_one (p : unitInterval) (A : Set ℕ) (m : ℕ) :
    |shiftedGeometricSteinDelta p A m| ≤ 1 := by
  have h1 := indicator_one_nonneg A m
  have h2 := indicator_one_le_one A m
  have ⟨h3, h4⟩ := steinTailSum_mem_Icc p A m
  change |A.indicator (1 : ℕ → ℝ) m - steinTailSum p A m| ≤ 1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit solution `g` (`g(0) = g(1) = 0`) to the shifted-geometric Stein equation
`(1 - p) * g (m + 1) - g m = A.indicator 1 m - (shiftedGeometricMeasure p).real A` (`m ≥ 1`),
constructed by summing `shiftedGeometricSteinDelta p A` over `Finset.Ico 1 m`. -/
noncomputable def shiftedGeometricSteinSol (p : unitInterval) (A : Set ℕ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 m, shiftedGeometricSteinDelta p A j

/-- Unapplied definitional equality for `shiftedGeometricSteinSol`. -/
theorem shiftedGeometricSteinSol_def :
    shiftedGeometricSteinSol = fun (p : unitInterval) (A : Set ℕ) (m : ℕ) ↦
      ∑ j ∈ Finset.Ico 1 m, shiftedGeometricSteinDelta p A j := by
  rfl

/-- Applied definitional equality for `shiftedGeometricSteinSol`. -/
theorem shiftedGeometricSteinSol_apply (p : unitInterval) (A : Set ℕ) (m : ℕ) :
    shiftedGeometricSteinSol p A m = ∑ j ∈ Finset.Ico 1 m, shiftedGeometricSteinDelta p A j := by
  rfl

/-- `shiftedGeometricSteinSol` vanishes at `0`. -/
@[simp]
theorem shiftedGeometricSteinSol_zero (p : unitInterval) (A : Set ℕ) :
    shiftedGeometricSteinSol p A 0 = 0 := by simp [shiftedGeometricSteinSol]

/-- `shiftedGeometricSteinSol` vanishes at `1`. -/
@[simp]
theorem shiftedGeometricSteinSol_one (p : unitInterval) (A : Set ℕ) :
    shiftedGeometricSteinSol p A 1 = 0 := by simp [shiftedGeometricSteinSol]

/-- Forward difference of `shiftedGeometricSteinSol` for `m ≥ 1`. -/
theorem shiftedGeometricSteinSol_succ_sub (p : unitInterval) (A : Set ℕ) {m : ℕ} (hm : 1 ≤ m) :
    shiftedGeometricSteinSol p A (m + 1) - shiftedGeometricSteinSol p A m =
      shiftedGeometricSteinDelta p A m := by
  rw [shiftedGeometricSteinSol_apply, shiftedGeometricSteinSol_apply, Finset.sum_Ico_succ_top hm]
  ring

/-- Linear growth bound `|shiftedGeometricSteinSol p A m| ≤ m`. -/
theorem abs_shiftedGeometricSteinSol_le (p : unitInterval) (A : Set ℕ) (m : ℕ) :
    |shiftedGeometricSteinSol p A m| ≤ m := by
  calc |shiftedGeometricSteinSol p A m|
      ≤ ∑ j ∈ Finset.Ico 1 m, |shiftedGeometricSteinDelta p A j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.Ico 1 m, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ abs_shiftedGeometricSteinDelta_le_one p A j
    _ = ((m - 1 : ℕ) : ℝ) := by simp
    _ ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1

/-- **Shifted-geometric Stein equation**: for `p ≠ 0` and every `m ≥ 1`,
`(1 - p) * shiftedGeometricSteinSol p A (m + 1) - shiftedGeometricSteinSol p A m` equals
`A.indicator 1 m - (shiftedGeometricMeasure p).real A`. -/
theorem shiftedGeometricSteinSol_spec {p : unitInterval} (hp : p ≠ 0) (A : Set ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    (1 - (p : ℝ)) * shiftedGeometricSteinSol p A (m + 1) - shiftedGeometricSteinSol p A m =
      A.indicator 1 m - (shiftedGeometricMeasure p).real A := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h2 : shiftedGeometricSteinSol p A 2 = shiftedGeometricSteinDelta p A 1 := by
      simpa only [Nat.reduceAdd, shiftedGeometricSteinSol_one, sub_zero] using
        shiftedGeometricSteinSol_succ_sub p A (le_refl 1)
    rw [h2, shiftedGeometricSteinSol_one, sub_zero]
    change (1 - (p : ℝ)) * (A.indicator (1 : ℕ → ℝ) 1 - steinTailSum p A 1) =
      A.indicator (1 : ℕ → ℝ) 1 - (shiftedGeometricMeasure p).real A
    rw [← steinTailSum_zero hp A, steinTailSum_step hp A 0]; ring
  | succ m hm ih =>
    have hstep1 : shiftedGeometricSteinSol p A (m + 1) =
        shiftedGeometricSteinSol p A m + shiftedGeometricSteinDelta p A m := by
      linarith [shiftedGeometricSteinSol_succ_sub p A hm]
    have hstep2 : shiftedGeometricSteinSol p A (m + 1 + 1) =
        shiftedGeometricSteinSol p A (m + 1) + shiftedGeometricSteinDelta p A (m + 1) := by
      linarith [shiftedGeometricSteinSol_succ_sub p A (by omega : 1 ≤ m + 1)]
    have hdelta : (1 - (p : ℝ)) * shiftedGeometricSteinDelta p A (m + 1) -
          shiftedGeometricSteinDelta p A m =
        A.indicator (1 : ℕ → ℝ) (m + 1) - A.indicator (1 : ℕ → ℝ) m := by
      change (1 - (p : ℝ)) * (A.indicator (1 : ℕ → ℝ) (m + 1) - steinTailSum p A (m + 1)) -
          (A.indicator (1 : ℕ → ℝ) m - steinTailSum p A m) =
        A.indicator (1 : ℕ → ℝ) (m + 1) - A.indicator (1 : ℕ → ℝ) m
      rw [steinTailSum_step hp A m]; ring
    calc (1 - (p : ℝ)) * shiftedGeometricSteinSol p A (m + 1 + 1) -
            shiftedGeometricSteinSol p A (m + 1)
        = ((1 - (p : ℝ)) * shiftedGeometricSteinSol p A (m + 1) -
            shiftedGeometricSteinSol p A m) +
          ((1 - (p : ℝ)) * shiftedGeometricSteinDelta p A (m + 1) -
            shiftedGeometricSteinDelta p A m) := by rw [hstep2, hstep1]; ring
      _ = A.indicator 1 (m + 1) - (shiftedGeometricMeasure p).real A := by rw [ih, hdelta]; ring

/-- Summability of the memoryless-hazard defect series for any integrable `ℕ`-valued random
variable `V` on a finite measure space. -/
theorem summable_abs_measureReal_eq_sub_mul_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {V : Ω → ℕ} (hV : Measurable V)
    (hint : Integrable (fun ω ↦ (V ω : ℝ)) P) (q : ℝ) :
    Summable (fun m : ℕ ↦ |P.real {ω | V ω = m + 1} - q * P.real {ω | m < V ω}|) := by
  have hsum_eq : Summable (fun m : ℕ ↦ P.real {ω | V ω = m + 1}) := by
    refine summable_of_sum_range_le (c := P.real Set.univ) (fun _ ↦ measureReal_nonneg) fun N ↦ ?_
    have hdisj : PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
        (fun m ↦ {ω : Ω | V ω = m + 1}) :=
      fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hij (by simp_all)
    rw [← measureReal_biUnion_finset hdisj (fun m _ ↦ hV (MeasurableSet.singleton (m + 1)))]
    exact measureReal_mono (Set.subset_univ _)
  have hsum_gt : Summable (fun m : ℕ ↦ P.real {ω | m < V ω}) := by
    refine summable_of_sum_range_le (c := ∫ ω, (V ω : ℝ) ∂P) (fun _ ↦ measureReal_nonneg)
      fun N ↦ ?_
    have hm_meas : ∀ m : ℕ, MeasurableSet {ω : Ω | m < V ω} := fun _ ↦ hV measurableSet_Ioi
    have hm_int : ∀ m ∈ Finset.range N,
        Integrable ({ω : Ω | m < V ω}.indicator (1 : Ω → ℝ)) P := fun m _ ↦
      (integrable_const (1 : ℝ)).indicator (hm_meas m)
    have hrew : ∑ m ∈ Finset.range N, P.real {ω | m < V ω} =
        ∫ ω, (∑ m ∈ Finset.range N, {ω' : Ω | m < V ω'}.indicator (1 : Ω → ℝ) ω) ∂P := by
      rw [integral_finsetSum _ hm_int]
      exact Finset.sum_congr rfl fun m _ ↦ (integral_indicator_one (hm_meas m)).symm
    rw [hrew]
    refine integral_mono (integrable_finsetSum _ hm_int) hint fun ω ↦ ?_
    classical
    have hpt : (∑ m ∈ Finset.range N, {ω' : Ω | m < V ω'}.indicator (1 : Ω → ℝ) ω) =
        ∑ m ∈ (Finset.range N).filter (· < V ω), (1 : ℝ) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [Set.indicator_apply]
    rw [hpt, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Finset.range N).filter (· < V ω) ⊆ Finset.range (V ω) := fun m hm ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; exact hm.2
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range (V ω))
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
    (hsum_eq.add (hsum_gt.mul_left |q|))
  calc |P.real {ω | V ω = m + 1} - q * P.real {ω | m < V ω}|
      ≤ |P.real {ω | V ω = m + 1}| + |q * P.real {ω | m < V ω}| := abs_sub _ _
    _ = P.real {ω | V ω = m + 1} + |q| * P.real {ω | m < V ω} := by
        rw [abs_of_nonneg measureReal_nonneg, abs_mul, abs_of_nonneg measureReal_nonneg]

private lemma truncSteinSol_identity (p : ℝ) (δ : ℕ → ℝ) (N k : ℕ) :
    (1 - p) * (∑ m ∈ Finset.range N, if m < k then δ (m + 1) else 0) -
        (∑ m ∈ Finset.range N, if m + 1 < k then δ (m + 1) else 0) =
      ∑ m ∈ Finset.range N,
        δ (m + 1) * ((if k = m + 1 then (1 : ℝ) else 0) -
          p * (if m < k then (1 : ℝ) else 0)) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases h1 : m + 1 < k
  · have h2 : m < k := by omega
    have h3 : k ≠ m + 1 := by omega
    simp [h1, h2, h3]; ring
  · by_cases h3 : k = m + 1
    · subst h3; simp; ring
    · have h2 : ¬ m < k := by omega
      simp [h1, h2, h3]

/-- **Shifted-geometric Stein total-variation inequality (probability scale)**: for any measurable
`V : Ω → ℕ` on a probability space `(Ω, P)` with `P {V = 0} = 0`, `Integrable (V · : ℝ) P`, and
`p ≠ 0`, the probability-scale total-variation distance between the law of `V` and
`shiftedGeometricMeasure p` is bounded by the memoryless-hazard defect series
`∑' m, |P.real {V = m + 1} - p * P.real {m < V}|`. -/
theorem tvDist_div_two_shiftedGeometricMeasure_le_of_rec {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → ℕ} (hV : Measurable V)
    (hV0 : P {ω | V ω = 0} = 0) (hint : Integrable (fun ω ↦ (V ω : ℝ)) P)
    {p : unitInterval} (hp : p ≠ 0) :
    tvDist (P.map V) (shiftedGeometricMeasure p) / 2 ≤
      ∑' m : ℕ, |P.real {ω | V ω = m + 1} - (p : ℝ) * P.real {ω | m < V ω}| := by
  let ν := P.map V
  let γ := shiftedGeometricMeasure p
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  let B : ℝ := ∑' m : ℕ, |P.real {ω | V ω = m + 1} - (p : ℝ) * P.real {ω | m < V ω}|
  have hB_sum : Summable (fun m : ℕ ↦
      |P.real {ω | V ω = m + 1} - (p : ℝ) * P.real {ω | m < V ω}|) :=
    summable_abs_measureReal_eq_sub_mul_gt hV hint (p : ℝ)
  have hB_nonneg : 0 ≤ B := tsum_nonneg fun _ ↦ abs_nonneg _
  have hset : ∀ A : Set ℕ, MeasurableSet A → ν A ≤ γ A + ENNReal.ofReal B := by
    intro A hA
    suffices hreal : ν.real A - γ.real A ≤ B by
      rw [← ofReal_measureReal (μ := ν), ← ofReal_measureReal (μ := γ),
        ← ENNReal.ofReal_add measureReal_nonneg hB_nonneg]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    let δ := shiftedGeometricSteinDelta p A
    let g := shiftedGeometricSteinSol p A
    let gN : ℕ → ℕ → ℝ := fun N k ↦ ∑ m ∈ Finset.range N, if m + 1 < k then δ (m + 1) else 0
    have hgN_eq : ∀ k N, k ≤ N → gN N k = g k := by
      intro k N hkN
      dsimp only [g, gN]
      rw [shiftedGeometricSteinSol_apply]
      rcases k with _ | k
      · simp
      · have hIco : ∑ j ∈ Finset.Ico 1 (k + 1), δ j = ∑ m ∈ Finset.range k, δ (m + 1) := by
          have h1 := (Finset.sum_Ico_add δ 0 k 1).symm
          rw [zero_add, ← Finset.range_eq_Ico] at h1
          rw [h1]
          exact Finset.sum_congr rfl fun m _ ↦ by rw [Nat.add_comm 1 m]
        rw [hIco, ← Finset.sum_subset (Finset.range_mono (by omega : k ≤ N))]
        · refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_range] at hm
          have hm1 : m + 1 < k + 1 := by omega
          simp [hm1]
        · intro m _ hm
          rw [Finset.mem_range] at hm
          have hm1 : ¬ m + 1 < k + 1 := by omega
          simp [hm1]
    have hgN_abs : ∀ N k, |gN N k| ≤ k := by
      intro N k
      calc |gN N k|
          ≤ ∑ m ∈ Finset.range N, |if m + 1 < k then δ (m + 1) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ (Finset.range N).filter (fun m ↦ m + 1 < k), (1 : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun m _ ↦ ?_
            split_ifs
            · exact abs_shiftedGeometricSteinDelta_le_one p A (m + 1)
            · simp
        _ = (((Finset.range N).filter (fun m ↦ m + 1 < k)).card : ℝ) := by simp
        _ ≤ (k : ℝ) := by
            have hsub : (Finset.range N).filter (fun m ↦ m + 1 < k) ⊆ Finset.range k :=
              fun m hm ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
            exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range k)
    let FN : ℕ → Ω → ℝ := fun N ω ↦ (1 - (p : ℝ)) * gN N (V ω + 1) - gN N (V ω)
    let F : Ω → ℝ := fun ω ↦ (1 - (p : ℝ)) * g (V ω + 1) - g (V ω)
    let bound : Ω → ℝ := fun ω ↦ 2 * (V ω : ℝ) + 1
    have hbound_int : Integrable bound P := (hint.const_mul 2).add (integrable_const 1)
    have hFN_meas : ∀ N, AEStronglyMeasurable (FN N) P := fun N ↦
      ((Measurable.of_discrete (f := fun k : ℕ ↦
        (1 - (p : ℝ)) * gN N (k + 1) - gN N k)).comp hV).aestronglyMeasurable
    have hFN_bound : ∀ N, ∀ᵐ ω ∂P, ‖FN N ω‖ ≤ bound ω := fun N ↦
      Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        have h1 : |1 - (p : ℝ)| ≤ 1 := by
          rw [abs_of_nonneg (sub_nonneg.mpr p.2.2)]; linarith [p.2.1]
        have h2 := hgN_abs N (V ω + 1)
        have h3 := hgN_abs N (V ω)
        calc |(1 - (p : ℝ)) * gN N (V ω + 1) - gN N (V ω)|
            ≤ |(1 - (p : ℝ)) * gN N (V ω + 1)| + |gN N (V ω)| := abs_sub _ _
          _ = |1 - (p : ℝ)| * |gN N (V ω + 1)| + |gN N (V ω)| := by rw [abs_mul]
          _ ≤ 1 * ((V ω + 1 : ℕ) : ℝ) + (V ω : ℝ) := by gcongr
          _ = 2 * (V ω : ℝ) + 1 := by push_cast; ring
    have hFN_tendsto : ∀ᵐ ω ∂P, Tendsto (fun N ↦ FN N ω) atTop (𝓝 (F ω)) :=
      Filter.Eventually.of_forall fun ω ↦ tendsto_atTop_of_eventually_const (i₀ := V ω + 1)
        fun N hN ↦ by simp only [FN, F, hgN_eq (V ω + 1) N hN, hgN_eq (V ω) N (by omega)]
    have hint_tendsto :=
      tendsto_integral_of_dominated_convergence bound hFN_meas hbound_int hFN_bound hFN_tendsto
    have hF_ae : F =ᵐ[P] fun ω ↦ (V ⁻¹' A).indicator (1 : Ω → ℝ) ω - γ.real A := by
      have hpos : ∀ᵐ ω ∂P, 1 ≤ V ω := by
        rw [ae_iff]
        have hset_eq : {ω : Ω | ¬ 1 ≤ V ω} = {ω : Ω | V ω = 0} := by ext ω; simp
        rw [hset_eq]; exact hV0
      filter_upwards [hpos] with ω hω
      rw [show F ω = A.indicator (1 : ℕ → ℝ) (V ω) - γ.real A from
        shiftedGeometricSteinSol_spec hp A hω]
      classical simp [Set.indicator_apply]
    have hF_int : ∫ ω, F ω ∂P = ν.real A - γ.real A := by
      have hind_int : Integrable ((V ⁻¹' A).indicator (1 : Ω → ℝ)) P :=
        (integrable_const (1 : ℝ)).indicator (hV hA)
      rw [integral_congr_ae hF_ae, integral_sub hind_int (integrable_const _),
        integral_const, probReal_univ, one_smul, integral_indicator_one (hV hA)]
      simp only [ν, measureReal_def, Measure.map_apply hV hA]
    have hFN_le : ∀ N, ∫ ω, FN N ω ∂P ≤ B := by
      intro N
      have hm_eq_meas : ∀ m : ℕ, MeasurableSet {ω' : Ω | V ω' = m + 1} :=
        fun m ↦ hV (MeasurableSet.singleton (m + 1))
      have hm_gt_meas : ∀ m : ℕ, MeasurableSet {ω' : Ω | m < V ω'} :=
        fun _ ↦ hV measurableSet_Ioi
      have hFN_id : ∀ ω, FN N ω = ∑ m ∈ Finset.range N,
          δ (m + 1) * (({ω' : Ω | V ω' = m + 1}.indicator (1 : Ω → ℝ) ω) -
            (p : ℝ) * ({ω' : Ω | m < V ω'}.indicator (1 : Ω → ℝ) ω)) := by
        intro ω
        have hstep : gN N (V ω + 1) =
            ∑ m ∈ Finset.range N, if m < V ω then δ (m + 1) else 0 := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have : (m + 1 < V ω + 1) ↔ (m < V ω) := by omega
          simp [this]
        simp only [FN, hstep, gN]
        rw [truncSteinSol_identity (p : ℝ) δ N (V ω)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        congr 2
        · classical simp [Set.indicator_apply]
        · congr 1; classical simp [Set.indicator_apply]
      simp_rw [hFN_id]
      have hterm_int : ∀ m ∈ Finset.range N, Integrable (fun ω ↦
          δ (m + 1) * (({ω' : Ω | V ω' = m + 1}.indicator (1 : Ω → ℝ) ω) -
            (p : ℝ) * ({ω' : Ω | m < V ω'}.indicator (1 : Ω → ℝ) ω))) P := fun m _ ↦ by
        have hi1 : Integrable ({ω' : Ω | V ω' = m + 1}.indicator (1 : Ω → ℝ)) P :=
          (integrable_const (1 : ℝ)).indicator (hm_eq_meas m)
        have hi2 : Integrable ({ω' : Ω | m < V ω'}.indicator (1 : Ω → ℝ)) P :=
          (integrable_const (1 : ℝ)).indicator (hm_gt_meas m)
        exact (hi1.sub (hi2.const_mul (p : ℝ))).const_mul (δ (m + 1))
      rw [integral_finsetSum _ hterm_int]
      have hterm_eval : ∀ m, ∫ ω, δ (m + 1) *
            (({ω' : Ω | V ω' = m + 1}.indicator (1 : Ω → ℝ) ω) -
              (p : ℝ) * ({ω' : Ω | m < V ω'}.indicator (1 : Ω → ℝ) ω)) ∂P =
          δ (m + 1) * (P.real {ω | V ω = m + 1} - (p : ℝ) * P.real {ω | m < V ω}) := by
        intro m
        have hi1 : Integrable ({ω' : Ω | V ω' = m + 1}.indicator (1 : Ω → ℝ)) P :=
          (integrable_const (1 : ℝ)).indicator (hm_eq_meas m)
        have hi2 : Integrable ({ω' : Ω | m < V ω'}.indicator (1 : Ω → ℝ)) P :=
          (integrable_const (1 : ℝ)).indicator (hm_gt_meas m)
        rw [integral_const_mul, integral_sub hi1 (hi2.const_mul (p : ℝ)), integral_const_mul,
          integral_indicator_one (hm_eq_meas m), integral_indicator_one (hm_gt_meas m)]
      simp_rw [hterm_eval]
      refine (Finset.sum_le_sum fun m _ ↦ ?_).trans
        (hB_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ abs_nonneg _)
      calc δ (m + 1) * (P.real {ω | V ω = m + 1} - (p : ℝ) * P.real {ω | m < V ω})
          ≤ |δ (m + 1)| * |P.real {ω | V ω = m + 1} - (p : ℝ) * P.real {ω | m < V ω}| :=
            (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ 1 * |P.real {ω | V ω = m + 1} - (p : ℝ) * P.real {ω | m < V ω}| :=
            mul_le_mul_of_nonneg_right (abs_shiftedGeometricSteinDelta_le_one p A (m + 1))
              (abs_nonneg _)
        _ = |P.real {ω | V ω = m + 1} - (p : ℝ) * P.real {ω | m < V ω}| := one_mul _
    rw [hF_int] at hint_tendsto
    exact le_of_tendsto hint_tendsto (Filter.Eventually.of_forall hFN_le)
  have hetv : etvDist ν γ ≤ 2 * ENNReal.ofReal B :=
    (etvDist_le_two_mul_iff (by simp)).mpr hset
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hetv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hB_nonneg] at hto
  change tvDist ν γ / 2 ≤ B; rw [tvDist]; linarith

/-- Signed-measure total-variation form of `tvDist_div_two_shiftedGeometricMeasure_le_of_rec`. -/
theorem tvDist_shiftedGeometricMeasure_le_of_rec {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → ℕ} (hV : Measurable V)
    (hV0 : P {ω | V ω = 0} = 0) (hint : Integrable (fun ω ↦ (V ω : ℝ)) P)
    {p : unitInterval} (hp : p ≠ 0) :
    tvDist (P.map V) (shiftedGeometricMeasure p) ≤
      2 * ∑' m : ℕ, |P.real {ω | V ω = m + 1} - (p : ℝ) * P.real {ω | m < V ω}| := by
  linarith [tvDist_div_two_shiftedGeometricMeasure_le_of_rec hV hV0 hint hp]

end ShiftedGeometricStein

section UnborderedPatterns

/-- A pattern `w : Fin k → α` is **unbordered** (self-non-overlapping) if no proper non-empty
shift `0 < s < k` aligns a suffix of `w` with the corresponding prefix of `w`. -/
def IsUnborderedPattern {α : Type*} {k : ℕ} (w : Fin k → α) : Prop :=
  ∀ s : ℕ, 0 < s → s < k → ¬ ∀ t : ℕ, (ht : t + s < k) → w ⟨t + s, ht⟩ = w ⟨t, by omega⟩

/-- Unapplied definitional equality for `IsUnborderedPattern`. -/
theorem IsUnborderedPattern_def {α : Type*} {k : ℕ} :
    IsUnborderedPattern (α := α) (k := k) = fun w ↦
      ∀ s : ℕ, 0 < s → s < k →
        ¬ ∀ t : ℕ, (ht : t + s < k) → w ⟨t + s, ht⟩ = w ⟨t, by omega⟩ := by rfl

/-- Applied characterization of `IsUnborderedPattern`. -/
@[simp]
theorem isUnborderedPattern_iff {α : Type*} {k : ℕ} (w : Fin k → α) :
    IsUnborderedPattern w ↔
      ∀ s : ℕ, 0 < s → s < k →
        ¬ ∀ t : ℕ, (ht : t + s < k) → w ⟨t + s, ht⟩ = w ⟨t, by omega⟩ := Iff.rfl

/-- One-indexed first waiting time `inf {j ≥ 1 | ∀ r : Fin k, x (j + r) = w r}` for the pattern
`w : Fin k → α` in a sequence `x : ℕ → α` (taking value `0` via `Nat.sInf_empty` when `w` never
occurs at any `j ≥ 1`). -/
noncomputable def firstPatternWaitingTime {α : Type*} {k : ℕ} (w : Fin k → α) (x : ℕ → α) : ℕ :=
  sInf {j : ℕ | 1 ≤ j ∧ ∀ r : Fin k, x (j + r.1) = w r}

/-- Unapplied definitional equality for `firstPatternWaitingTime`. -/
theorem firstPatternWaitingTime_def {α : Type*} {k : ℕ} :
    firstPatternWaitingTime (α := α) (k := k) =
      fun w x ↦ sInf {j : ℕ | 1 ≤ j ∧ ∀ r : Fin k, x (j + r.1) = w r} := by rfl

/-- Applied definitional equality for `firstPatternWaitingTime`. -/
@[simp]
theorem firstPatternWaitingTime_apply {α : Type*} {k : ℕ} (w : Fin k → α) (x : ℕ → α) :
    firstPatternWaitingTime w x = sInf {j : ℕ | 1 ≤ j ∧ ∀ r : Fin k, x (j + r.1) = w r} := by rfl

private def patternMatchSet {α : Type*} {k : ℕ} (w : Fin k → α) (j : ℕ) : Set (ℕ → α) :=
  {x : ℕ → α | ∀ r : Fin k, x (j + r.1) = w r}

private lemma firstPatternWaitingTime_eq_zero_iff {α : Type*} {k : ℕ} (w : Fin k → α)
    (x : ℕ → α) :
    firstPatternWaitingTime w x = 0 ↔ ∀ j, 1 ≤ j → x ∉ patternMatchSet w j := by
  let S := {j : ℕ | 1 ≤ j ∧ x ∈ patternMatchSet w j}
  change sInf S = 0 ↔ ∀ j, 1 ≤ j → x ∉ patternMatchSet w j
  refine ⟨fun h0 j hj hmem ↦ ?_, fun hall ↦ ?_⟩
  · have hne : S.Nonempty := ⟨j, hj, hmem⟩
    have hs := Nat.sInf_mem hne; rw [h0] at hs; exact absurd hs.1 (by omega)
  · have hemp : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun j hj ↦ hall j hj.1 hj.2
    rw [hemp, Nat.sInf_empty]

private lemma firstPatternWaitingTime_eq_iff_of_pos {α : Type*} {k : ℕ} (w : Fin k → α)
    (x : ℕ → α) {m : ℕ} (hm : 1 ≤ m) :
    firstPatternWaitingTime w x = m ↔
      x ∈ patternMatchSet w m ∧ ∀ j, 1 ≤ j → j < m → x ∉ patternMatchSet w j := by
  let S := {j : ℕ | 1 ≤ j ∧ x ∈ patternMatchSet w j}
  change sInf S = m ↔ x ∈ patternMatchSet w m ∧ ∀ j, 1 ≤ j → j < m → x ∉ patternMatchSet w j
  constructor
  · intro heq
    have hne : S.Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at heq; omega
    have hmem := Nat.sInf_mem hne
    rw [heq] at hmem
    refine ⟨hmem.2, fun j hj1 hjm hjmem ↦ ?_⟩
    have hle : sInf S ≤ j := Nat.sInf_le ⟨hj1, hjmem⟩; omega
  · rintro ⟨hm_mem, hlt⟩
    have hms : m ∈ S := ⟨hm, hm_mem⟩
    have hle : sInf S ≤ m := Nat.sInf_le hms
    have hs_mem := Nat.sInf_mem ⟨m, hms⟩
    by_contra hne
    exact hlt (sInf S) hs_mem.1 (lt_of_le_of_ne hle hne) hs_mem.2

private lemma firstPatternWaitingTime_eq_of_unbordered_iff {α : Type*} {k : ℕ} (hk : 1 ≤ k)
    {w : Fin k → α} (hw : IsUnborderedPattern w) (x : ℕ → α) {m : ℕ} (hm : 1 ≤ m) :
    firstPatternWaitingTime w x = m ↔
      (∀ j, 1 ≤ j → j ≤ m - k → x ∉ patternMatchSet w j) ∧ x ∈ patternMatchSet w m := by
  rw [firstPatternWaitingTime_eq_iff_of_pos w x hm]
  refine ⟨fun ⟨hm_mem, hlt⟩ ↦
      ⟨fun j hj1 hjk ↦ hlt j hj1 (lt_of_le_of_lt hjk (Nat.sub_lt hm hk)), hm_mem⟩, ?_⟩
  rintro ⟨h_early, hm_mem⟩
  refine ⟨hm_mem, fun j hj1 hjm hj_mem ↦ ?_⟩
  by_cases hjk : j ≤ m - k
  · exact h_early j hj1 hjk hj_mem
  · refine hw (m - j) (by omega) (by omega) fun t ht ↦ ?_
    have h1 := hj_mem ⟨t + (m - j), ht⟩
    have h2 := hm_mem ⟨t, by omega⟩
    have hidx : j + (t + (m - j)) = m + t := by omega
    rw [← h1, ← h2, hidx]

private lemma lt_firstPatternWaitingTime_iff_of_ne_zero {α : Type*} {k : ℕ} (w : Fin k → α)
    {x : ℕ → α} (hx : firstPatternWaitingTime w x ≠ 0) (n : ℕ) :
    n < firstPatternWaitingTime w x ↔ ∀ j, 1 ≤ j → j ≤ n → x ∉ patternMatchSet w j := by
  let S := {j : ℕ | 1 ≤ j ∧ x ∈ patternMatchSet w j}
  have hS_eq : firstPatternWaitingTime w x = sInf S := rfl
  have hne : S.Nonempty := by
    by_contra h; exact hx (by rw [hS_eq, Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty])
  have hs_mem := Nat.sInf_mem hne
  rw [hS_eq]
  refine ⟨fun hlt j hj1 hjn hj_mem ↦ ?_, fun hall ↦ ?_⟩
  · have hle : sInf S ≤ j := Nat.sInf_le ⟨hj1, hj_mem⟩; omega
  · by_contra hle; push Not at hle; exact hall (sInf S) hs_mem.1 hle hs_mem.2

private lemma measurableSet_patternMatchSet {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {k : ℕ} (w : Fin k → α) (j : ℕ) :
    MeasurableSet (patternMatchSet w j) := by
  have heq : patternMatchSet w j = ⋂ r : Fin k, (fun x : ℕ → α ↦ x (j + r.1)) ⁻¹' {w r} := by
    ext x; simp [patternMatchSet]
  rw [heq]
  exact MeasurableSet.iInter fun r ↦ (measurable_pi_apply (j + r.1)) (MeasurableSet.singleton _)

/-- `firstPatternWaitingTime w` is measurable on the countable product space `ℕ → α` whenever `α`
has measurable singletons. -/
theorem measurable_firstPatternWaitingTime {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {k : ℕ} (w : Fin k → α) :
    Measurable (firstPatternWaitingTime w) := by
  refine measurable_to_countable fun x₀ ↦ ?_
  rcases eq_or_ne (firstPatternWaitingTime w x₀) 0 with h0 | hpos
  · rw [h0]
    have heq : firstPatternWaitingTime w ⁻¹' {0} =
        ⋂ j : ℕ, if 1 ≤ j then (patternMatchSet w j)ᶜ else Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, firstPatternWaitingTime_eq_zero_iff,
        Set.mem_iInter]
      refine ⟨fun h j ↦ ?_, fun h j hj ↦ ?_⟩
      · split_ifs with hj
        · exact h j hj
        · exact Set.mem_univ x
      · have h' := h j; simp only [hj, ↓reduceIte] at h'; exact h'
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ by
      split_ifs
      · exact (measurableSet_patternMatchSet w j).compl
      · exact MeasurableSet.univ
  · have hm : 1 ≤ firstPatternWaitingTime w x₀ := Nat.one_le_iff_ne_zero.mpr hpos
    set m := firstPatternWaitingTime w x₀
    have heq : firstPatternWaitingTime w ⁻¹' {m} =
        patternMatchSet w m ∩ ⋂ j ∈ Finset.Ico 1 m, (patternMatchSet w j)ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff,
        firstPatternWaitingTime_eq_iff_of_pos w x hm, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_Ico, Set.mem_compl_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ⟨hj1, hjm⟩ ↦ h2 j hj1 hjm⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj1 hjm ↦ h2 j ⟨hj1, hjm⟩⟩⟩
    rw [heq]
    exact (measurableSet_patternMatchSet w m).inter
      (Finset.measurableSet_biInter _ fun j _ ↦ (measurableSet_patternMatchSet w j).compl)

private abbrev coordComap (α : Type*) [mα : MeasurableSpace α] (i : ℕ) :
    MeasurableSpace (ℕ → α) :=
  MeasurableSpace.comap (fun x : ℕ → α ↦ x i) mα

private lemma infinitePi_inter_eq_mul_of_cut {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (m : ℕ) {A B : Set (ℕ → α)}
    (hA : MeasurableSet[⨆ i ∈ {i : ℕ | i < m}, coordComap α i] A)
    (hB : MeasurableSet[⨆ i ∈ {i : ℕ | m ≤ i}, coordComap α i] B) :
    Measure.infinitePi (fun _ : ℕ ↦ μ) (A ∩ B) =
      Measure.infinitePi (fun _ : ℕ ↦ μ) A * Measure.infinitePi (fun _ : ℕ ↦ μ) B := by
  let Q := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hle : ∀ i, coordComap α i ≤ MeasurableSpace.pi := fun i ↦ (measurable_pi_apply i).comap_le
  have hind : iIndep (coordComap α) Q :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (fun _ : ℕ ↦ measurable_id)).iIndep
  have hdisj : Disjoint {i : ℕ | i < m} {i : ℕ | m ≤ i} :=
    Set.disjoint_left.mpr fun i hi1 hi2 ↦ by change i < m at hi1; change m ≤ i at hi2; omega
  exact (Indep_iff _ _ Q).mp (indep_iSup_of_disjoint hle hind hdisj) A B hA hB

private lemma measurableSet_lt_patternMatchSet {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {k : ℕ} (w : Fin k → α) {j m : ℕ} (hjm : j + k ≤ m) :
    MeasurableSet[⨆ i ∈ {i : ℕ | i < m}, coordComap α i] (patternMatchSet w j) := by
  let mlt : MeasurableSpace (ℕ → α) := ⨆ i ∈ {i : ℕ | i < m}, coordComap α i
  have heq : patternMatchSet w j = ⋂ r : Fin k, (fun x : ℕ → α ↦ x (j + r.1)) ⁻¹' {w r} := by
    ext x; simp [patternMatchSet]
  rw [heq]
  refine MeasurableSet.iInter (m := mlt) fun r ↦ ?_
  have hr_lt : j + r.1 ∈ {i : ℕ | i < m} := by change j + r.1 < m; omega
  have hle_m : coordComap α (j + r.1) ≤ mlt := le_iSup₂_of_le (j + r.1) hr_lt le_rfl
  exact MeasurableSpace.le_def.mp hle_m _ ⟨{w r}, MeasurableSet.singleton _, rfl⟩

private lemma measurableSet_ge_patternMatchSet {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {k : ℕ} (w : Fin k → α) {j m : ℕ} (hmj : m ≤ j) :
    MeasurableSet[⨆ i ∈ {i : ℕ | m ≤ i}, coordComap α i] (patternMatchSet w j) := by
  let mge : MeasurableSpace (ℕ → α) := ⨆ i ∈ {i : ℕ | m ≤ i}, coordComap α i
  have heq : patternMatchSet w j = ⋂ r : Fin k, (fun x : ℕ → α ↦ x (j + r.1)) ⁻¹' {w r} := by
    ext x; simp [patternMatchSet]
  rw [heq]
  refine MeasurableSet.iInter (m := mge) fun r ↦ ?_
  have hr_ge : j + r.1 ∈ {i : ℕ | m ≤ i} := by change m ≤ j + r.1; omega
  have hle_m : coordComap α (j + r.1) ≤ mge := le_iSup₂_of_le (j + r.1) hr_ge le_rfl
  exact MeasurableSpace.le_def.mp hle_m _ ⟨{w r}, MeasurableSet.singleton _, rfl⟩

private lemma measurableSet_pi_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {k : ℕ} (w : Fin k → α) :
    MeasurableSet ({w} : Set (Fin k → α)) := by
  have heq : ({w} : Set (Fin k → α)) = Set.pi Set.univ fun r : Fin k ↦ {w r} := by
    ext y; simp [funext_iff]
  rw [heq]; exact MeasurableSet.univ_pi fun r ↦ MeasurableSet.singleton (w r)

private lemma infinitePi_patternMatchSet {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] {k : ℕ}
    (w : Fin k → α) (j : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ μ) (patternMatchSet w j) =
      (Measure.pi fun _ : Fin k ↦ μ) {w} := by
  let φ : (ℕ → α) → (Fin k → α) := fun x r ↦ x (j + r.1)
  have hshift_inj : Function.Injective (fun r : Fin k ↦ j + r.1) :=
    fun a b h ↦ Fin.ext (Nat.add_left_cancel h)
  have hφ_meas : Measurable φ := Measurable.of_eval fun r : Fin k ↦ measurable_pi_apply (j + r.1)
  have hmap : (Measure.infinitePi fun _ : ℕ ↦ μ).map φ = Measure.pi fun _ : Fin k ↦ μ := by
    rw [Measure.map_infinitePi_infinitePi_of_inj hshift_inj, Measure.infinitePi_eq_pi]
  rw [← hmap, Measure.map_apply hφ_meas (measurableSet_pi_singleton w)]
  congr 1; ext x; simp [patternMatchSet, φ, funext_iff]

private def noMatchBlocks {α : Type*} {k : ℕ} (w : Fin k → α) (N : ℕ) : Set (ℕ → α) :=
  ⋂ u ∈ Finset.range N, (patternMatchSet w (1 + u * k))ᶜ

private lemma infinitePi_noMatchBlocks {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] {k : ℕ}
    (w : Fin k → α) (N : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ μ) (noMatchBlocks w N) =
      ENNReal.ofReal ((1 - (Measure.pi fun _ : Fin k ↦ μ).real {w}) ^ N) := by
  let Q := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let q := (Measure.pi fun _ : Fin k ↦ μ).real {w}
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hq1 : q ≤ 1 := measureReal_le_one
  induction N with
  | zero => simp [noMatchBlocks]
  | succ N ih =>
    have hsplit : noMatchBlocks w (N + 1) =
        noMatchBlocks w N ∩ (patternMatchSet w (1 + N * k))ᶜ := by
      ext x
      simp only [noMatchBlocks, Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff]
      refine ⟨fun h ↦ ⟨fun u hu ↦ h u (by omega), h N (by omega)⟩, fun ⟨h1, h2⟩ u hu ↦ ?_⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hu) with rfl | hlt
      · exact h2
      · exact h1 u hlt
    let mlt : MeasurableSpace (ℕ → α) := ⨆ i ∈ {i : ℕ | i < 1 + N * k}, coordComap α i
    let mge : MeasurableSpace (ℕ → α) := ⨆ i ∈ {i : ℕ | 1 + N * k ≤ i}, coordComap α i
    have hA_meas : MeasurableSet[mlt] (noMatchBlocks w N) := by
      refine Finset.measurableSet_biInter (m := mlt) (Finset.range N) fun u hu ↦ ?_
      rw [Finset.mem_range] at hu
      have huk : (1 + u * k) + k ≤ 1 + N * k := by
        have h1 : (u + 1) * k ≤ N * k := Nat.mul_le_mul_right k hu; linarith
      exact MeasurableSet.compl (m := mlt) (measurableSet_lt_patternMatchSet w huk)
    have hB_meas : MeasurableSet[mge] ((patternMatchSet w (1 + N * k))ᶜ) :=
      MeasurableSet.compl (m := mge) (measurableSet_ge_patternMatchSet w (le_refl _))
    rw [hsplit, infinitePi_inter_eq_mul_of_cut μ (1 + N * k) hA_meas hB_meas, ih]
    have hcompl : Q ((patternMatchSet w (1 + N * k))ᶜ) = ENNReal.ofReal (1 - q) := by
      rw [prob_compl_eq_one_sub (measurableSet_patternMatchSet w _),
        infinitePi_patternMatchSet, ← ofReal_measureReal,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq0]
    rw [hcompl, ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hq1) N), pow_succ]

private lemma infinitePi_firstPatternWaitingTime_eq_zero {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] {k : ℕ}
    {w : Fin k → α} {p : unitInterval}
    (hp_eq : (p : ℝ) = (Measure.pi fun _ : Fin k ↦ μ).real {w}) (hp : p ≠ 0) :
    Measure.infinitePi (fun _ : ℕ ↦ μ) {x | firstPatternWaitingTime w x = 0} = 0 := by
  let Q := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (Ne.symm (Subtype.coe_ne_coe.mpr hp))
  have hle : ∀ N : ℕ, Q {x | firstPatternWaitingTime w x = 0} ≤
      ENNReal.ofReal ((1 - (p : ℝ)) ^ N) := fun N ↦ by
    have hsub : {x | firstPatternWaitingTime w x = 0} ⊆ noMatchBlocks w N := fun x hx ↦ by
      have hx0 : firstPatternWaitingTime w x = 0 := hx
      rw [firstPatternWaitingTime_eq_zero_iff] at hx0
      simp only [noMatchBlocks, Set.mem_iInter, Set.mem_compl_iff]
      exact fun u _ ↦ hx0 (1 + u * k) (by omega)
    exact (measure_mono hsub).trans_eq (by rw [infinitePi_noMatchBlocks, ← hp_eq])
  have htend : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((1 - (p : ℝ)) ^ N)) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr p.2.2) (by linarith))
    rw [ENNReal.ofReal_zero] at h; exact h
  exact nonpos_iff_eq_zero.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hle))

private lemma integrable_infinitePi_firstPatternWaitingTime {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] {k : ℕ} (hk : 1 ≤ k)
    {w : Fin k → α} {p : unitInterval}
    (hp_eq : (p : ℝ) = (Measure.pi fun _ : Fin k ↦ μ).real {w}) (hp : p ≠ 0) :
    Integrable (fun x : ℕ → α ↦ (firstPatternWaitingTime w x : ℝ))
      (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  let Q := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let V₀ := firstPatternWaitingTime w
  have hV_meas : Measurable V₀ := measurable_firstPatternWaitingTime w
  refine ⟨(measurable_from_top.comp hV_meas).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (Ne.symm (Subtype.coe_ne_coe.mpr hp))
  have hpt : ∀ x : ℕ → α, ‖(V₀ x : ℝ)‖ₑ ≤
      (k : ℝ≥0∞) * ∑' N : ℕ, {y : ℕ → α | 1 + N * k ≤ V₀ y}.indicator 1 x := by
    intro x
    rw [show ‖(V₀ x : ℝ)‖ₑ = (V₀ x : ℝ≥0∞) by simp]
    rcases eq_or_ne (V₀ x) 0 with h0 | hne
    · rw [h0]; simp
    · let q := (V₀ x - 1) / k
      have hsum_le : (∑ N ∈ Finset.range (q + 1), (1 : ℝ≥0∞)) ≤
          ∑' N : ℕ, {y : ℕ → α | 1 + N * k ≤ V₀ y}.indicator 1 x := by
        refine (Finset.sum_le_sum fun N hN ↦ ?_).trans (sum_le_tsum (Finset.range (q + 1)))
        rw [Finset.mem_range] at hN
        have hNk : N * k ≤ V₀ x - 1 :=
          (Nat.mul_le_mul_right k (by omega : N ≤ q)).trans (Nat.div_mul_le_self (V₀ x - 1) k)
        have hmem : x ∈ {y : ℕ → α | 1 + N * k ≤ V₀ y} := by change 1 + N * k ≤ V₀ x; omega
        simp [Set.indicator_of_mem hmem]
      have hv_le : V₀ x ≤ k * (q + 1) := by
        have hdiv := Nat.div_add_mod (V₀ x - 1) k
        have hmod := Nat.mod_lt (V₀ x - 1) hk
        rw [Nat.mul_add, Nat.mul_one]; dsimp only [q]; omega
      calc (V₀ x : ℝ≥0∞)
          ≤ ((k * (q + 1) : ℕ) : ℝ≥0∞) := by exact_mod_cast hv_le
        _ = (k : ℝ≥0∞) * (∑ _N ∈ Finset.range (q + 1), (1 : ℝ≥0∞)) := by simp
        _ ≤ (k : ℝ≥0∞) * ∑' N : ℕ, {y : ℕ → α | 1 + N * k ≤ V₀ y}.indicator 1 x := by gcongr
  have hmeas_ind : ∀ N : ℕ,
      AEMeasurable ({y : ℕ → α | 1 + N * k ≤ V₀ y}.indicator (1 : (ℕ → α) → ℝ≥0∞)) Q :=
    fun _ ↦ (measurable_const.indicator (hV_meas measurableSet_Ici)).aemeasurable
  have htail : ∀ N : ℕ, Q {y : ℕ → α | 1 + N * k ≤ V₀ y} ≤
      ENNReal.ofReal ((1 - (p : ℝ)) ^ N) := fun N ↦ by
    have hsub : {y : ℕ → α | 1 + N * k ≤ V₀ y} ⊆ noMatchBlocks w N := by
      intro y hy
      change 1 + N * k ≤ V₀ y at hy
      simp only [noMatchBlocks, Set.mem_iInter, Set.mem_compl_iff]
      intro u hu
      rw [Finset.mem_range] at hu
      have hlt : 1 + u * k < V₀ y := by
        have h1 : u * k < N * k := Nat.mul_lt_mul_of_pos_right hu hk; omega
      intro hmem
      have hle : V₀ y ≤ 1 + u * k := Nat.sInf_le ⟨by omega, hmem⟩; omega
    exact (measure_mono hsub).trans_eq (by rw [infinitePi_noMatchBlocks, ← hp_eq])
  calc ∫⁻ x, ‖(V₀ x : ℝ)‖ₑ ∂Q
      ≤ ∫⁻ x, (k : ℝ≥0∞) * ∑' N : ℕ,
          {y : ℕ → α | 1 + N * k ≤ V₀ y}.indicator 1 x ∂Q := lintegral_mono hpt
    _ = (k : ℝ≥0∞) * ∑' N : ℕ, Q {y : ℕ → α | 1 + N * k ≤ V₀ y} := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top k), lintegral_tsum hmeas_ind]
        exact congrArg ((k : ℝ≥0∞) * ·)
          (tsum_congr fun _ ↦ lintegral_indicator_one (hV_meas measurableSet_Ici))
    _ ≤ (k : ℝ≥0∞) * ∑' N : ℕ, ENNReal.ofReal ((1 - (p : ℝ)) ^ N) := by
        have htsum : (∑' N : ℕ, Q {y : ℕ → α | 1 + N * k ≤ V₀ y}) ≤
            ∑' N : ℕ, ENNReal.ofReal ((1 - (p : ℝ)) ^ N) := tsum_le_tsum htail
        gcongr
    _ = (k : ℝ≥0∞) * ENNReal.ofReal (∑' N : ℕ, (1 - (p : ℝ)) ^ N) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun N ↦ pow_nonneg (sub_nonneg.mpr p.2.2) N)
          (summable_geometric_of_lt_one (sub_nonneg.mpr p.2.2) (by linarith))]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_ne_top k).lt_top ENNReal.ofReal_lt_top

private lemma infinitePi_firstPatternWaitingTime_rec {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] {k : ℕ} (hk : 1 ≤ k)
    {w : Fin k → α} (hw : IsUnborderedPattern w) {p : unitInterval}
    (hp_eq : (p : ℝ) = (Measure.pi fun _ : Fin k ↦ μ).real {w}) (hp : p ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).real {x | firstPatternWaitingTime w x = m} =
      (p : ℝ) *
        (Measure.infinitePi fun _ : ℕ ↦ μ).real {x | m - k < firstPatternWaitingTime w x} := by
  let Q := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let V₀ := firstPatternWaitingTime w
  have hQ0 : Q {x | V₀ x = 0} = 0 := infinitePi_firstPatternWaitingTime_eq_zero μ hp_eq hp
  let A : Set (ℕ → α) := ⋂ j ∈ Finset.Icc 1 (m - k), (patternMatchSet w j)ᶜ
  have hevent : {x | V₀ x = m} = A ∩ patternMatchSet w m := by
    ext x
    change firstPatternWaitingTime w x = m ↔ x ∈ A ∩ patternMatchSet w m
    rw [firstPatternWaitingTime_eq_of_unbordered_iff hk hw x hm]
    simp only [A, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Icc, Set.mem_compl_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ⟨hj1, hjk⟩ ↦ h1 j hj1 hjk, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun j hj1 hjk ↦ h1 j ⟨hj1, hjk⟩, h2⟩⟩
  let mlt : MeasurableSpace (ℕ → α) := ⨆ i ∈ {i : ℕ | i < m}, coordComap α i
  let mge : MeasurableSpace (ℕ → α) := ⨆ i ∈ {i : ℕ | m ≤ i}, coordComap α i
  have hA_meas : MeasurableSet[mlt] A := by
    refine Finset.measurableSet_biInter (m := mlt) (Finset.Icc 1 (m - k)) fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    exact MeasurableSet.compl (m := mlt) (measurableSet_lt_patternMatchSet w (by omega))
  have hB_meas : MeasurableSet[mge] (patternMatchSet w m) :=
    measurableSet_ge_patternMatchSet w (le_refl m)
  have hmul : Q {x | V₀ x = m} = Q A * Q (patternMatchSet w m) := by
    rw [hevent]; exact infinitePi_inter_eq_mul_of_cut μ m hA_meas hB_meas
  have hA_eq_gt : Q A = Q {x | m - k < V₀ x} := by
    apply le_antisymm
    · have hsub : A ⊆ {x | m - k < V₀ x} ∪ {x | V₀ x = 0} := fun x hx ↦ by
        by_cases hx0 : V₀ x = 0
        · exact Or.inr hx0
        · refine Or.inl ((lt_firstPatternWaitingTime_iff_of_ne_zero w hx0 (m - k)).mpr ?_)
          intro j hj1 hjk
          simp only [A, Set.mem_iInter, Finset.mem_Icc, Set.mem_compl_iff] at hx
          exact hx j ⟨hj1, hjk⟩
      calc Q A ≤ Q ({x | m - k < V₀ x} ∪ {x | V₀ x = 0}) := measure_mono hsub
        _ ≤ Q {x | m - k < V₀ x} + Q {x | V₀ x = 0} := measure_union_le _ _
        _ = Q {x | m - k < V₀ x} := by rw [hQ0, add_zero]
    · refine measure_mono fun x hx ↦ ?_
      change m - k < V₀ x at hx
      have hx0 : V₀ x ≠ 0 := by omega
      simp only [A, Set.mem_iInter, Finset.mem_Icc, Set.mem_compl_iff]
      exact fun j ⟨hj1, hjk⟩ ↦
        (lt_firstPatternWaitingTime_iff_of_ne_zero w hx0 (m - k)).mp hx j hj1 hjk
  rw [measureReal_def, hmul, hA_eq_gt, infinitePi_patternMatchSet,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← hp_eq, mul_comm]

private lemma hasLaw_firstPatternWaitingTime {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} {μ : Measure α}
    {k : ℕ} (w : Fin k → α) {X : ℕ → Ω → α}
    (hX : ∀ i, HasLaw (X i) μ P) (hindep : iIndepFun X P) :
    have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
    have : IsProbabilityMeasure μ := (hX 0).isProbabilityMeasure_iff.mp this
    HasLaw (fun ω ↦ firstPatternWaitingTime w (fun i ↦ X i ω))
      ((Measure.infinitePi fun _ : ℕ ↦ μ).map (firstPatternWaitingTime w)) P := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hμ : IsProbabilityMeasure μ := (hX 0).isProbabilityMeasure_iff.mp hP
  have hX_law : HasLaw (fun ω i ↦ X i ω) (Measure.infinitePi fun _ : ℕ ↦ μ) P :=
    hindep.hasLaw_infinitePi hX (AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable)
  exact (hasLaw_map (measurable_firstPatternWaitingTime w).aemeasurable).fun_comp hX_law

/-- Almost-sure finiteness (`P {V = 0} = 0`) of the first waiting time of a pattern `w` with
positive occurrence probability `p ≠ 0` in an i.i.d. sequence `X`. -/
theorem measure_firstPatternWaitingTime_eq_zero {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} {μ : Measure α}
    {k : ℕ} {w : Fin k → α} {X : ℕ → Ω → α}
    (hX : ∀ i, HasLaw (X i) μ P) (hindep : iIndepFun X P) {p : unitInterval}
    (hp_eq : (p : ℝ) = (Measure.pi fun _ : Fin k ↦ μ).real {w}) (hp : p ≠ 0) :
    P {ω | firstPatternWaitingTime w (fun i ↦ X i ω) = 0} = 0 := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hμ : IsProbabilityMeasure μ := (hX 0).isProbabilityMeasure_iff.mp hP
  have hlaw := hasLaw_firstPatternWaitingTime w hX hindep
  rw [hlaw.measure_eq (MeasurableSet.singleton 0), Set.ofPred_eq_eq_singleton,
    Measure.map_apply (measurable_firstPatternWaitingTime w) (MeasurableSet.singleton 0)]
  exact infinitePi_firstPatternWaitingTime_eq_zero μ hp_eq hp

/-- Integrability of the first waiting time of a pattern `w` of length `k ≥ 1` with positive
occurrence probability `p ≠ 0` in an i.i.d. sequence `X`. -/
theorem integrable_firstPatternWaitingTime {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} {μ : Measure α}
    {k : ℕ} (hk : 1 ≤ k) {w : Fin k → α} {X : ℕ → Ω → α}
    (hX : ∀ i, HasLaw (X i) μ P) (hindep : iIndepFun X P) {p : unitInterval}
    (hp_eq : (p : ℝ) = (Measure.pi fun _ : Fin k ↦ μ).real {w}) (hp : p ≠ 0) :
    Integrable (fun ω ↦ (firstPatternWaitingTime w (fun i ↦ X i ω) : ℝ)) P := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hμ : IsProbabilityMeasure μ := (hX 0).isProbabilityMeasure_iff.mp hP
  have hX_law : HasLaw (fun ω i ↦ X i ω) (Measure.infinitePi fun _ : ℕ ↦ μ) P :=
    hindep.hasLaw_infinitePi hX (AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable)
  exact hX_law.integrable_comp (f := fun x : ℕ → α ↦ (firstPatternWaitingTime w x : ℝ))
    (integrable_infinitePi_firstPatternWaitingTime μ hk hp_eq hp)

/-- **Delayed renewal identity for unbordered patterns**: for an unbordered pattern `w` of length
`k ≥ 1` with positive occurrence probability `p ≠ 0` in an i.i.d. sequence `X`, the waiting time
`V ω = firstPatternWaitingTime w (X · ω)` satisfies
`P.real {V = m} = p * P.real {m - k < V}` for every `m ≥ 1`. -/
theorem measureReal_firstPatternWaitingTime_eq_of_unbordered {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} {μ : Measure α}
    {k : ℕ} (hk : 1 ≤ k) {w : Fin k → α} (hw : IsUnborderedPattern w) {X : ℕ → Ω → α}
    (hX : ∀ i, HasLaw (X i) μ P) (hindep : iIndepFun X P) {p : unitInterval}
    (hp_eq : (p : ℝ) = (Measure.pi fun _ : Fin k ↦ μ).real {w}) (hp : p ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    P.real {ω | firstPatternWaitingTime w (fun i ↦ X i ω) = m} =
      (p : ℝ) * P.real {ω | m - k < firstPatternWaitingTime w (fun i ↦ X i ω)} := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hμ : IsProbabilityMeasure μ := (hX 0).isProbabilityMeasure_iff.mp hP
  have hlaw := hasLaw_firstPatternWaitingTime w hX hindep
  rw [hlaw.measureReal_eq (MeasurableSet.singleton m), Set.ofPred_eq_eq_singleton,
    hlaw.measureReal_eq measurableSet_Ioi, measureReal_def,
    Measure.map_apply (measurable_firstPatternWaitingTime w) (MeasurableSet.singleton m),
    ← measureReal_def, measureReal_def (μ := Measure.map _ _),
    Measure.map_apply (measurable_firstPatternWaitingTime w)
      (s := {x : ℕ | m - k < x}) measurableSet_Ioi,
    ← measureReal_def]
  exact infinitePi_firstPatternWaitingTime_rec μ hk hw hp_eq hp hm

private lemma sum_range_delayed_tail_eq {k : ℕ} (hk : 1 ≤ k) (S : ℕ → ℝ) {M : ℕ}
    (hM : k - 1 ≤ M) :
    ∑ m ∈ Finset.range M, (S ((m + 1) - k) - S m) =
      ((k - 1 : ℕ) : ℝ) * S 0 - ∑ j ∈ Finset.Ico (M - (k - 1)) M, S j := by
  induction M, hM using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, ← Finset.range_eq_Ico]
    have hcongr : ∑ m ∈ Finset.range (k - 1), (S ((m + 1) - k) - S m) =
        ∑ m ∈ Finset.range (k - 1), (S 0 - S m) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      rw [show (m + 1) - k = 0 by omega]
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  | succ M hM ih =>
    rw [Finset.sum_range_succ, ih]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp
    · have hidx : (M + 1) - k = M - (k - 1) := by omega
      have hbot : (M + 1) - (k - 1) = (M - (k - 1)) + 1 := by omega
      have hs1 := Finset.sum_Ico_succ_top (Nat.sub_le M (k - 1)) S
      have hs2 := Finset.sum_eq_sum_Ico_succ_bot (by omega : M - (k - 1) < M + 1) S
      rw [hidx, hbot]; linarith

/-- **Peköz's geometric approximation for unbordered patterns (probability scale)**: for an
unbordered pattern `w : Fin k → α` (`k ≥ 1`) and an i.i.d. sequence `X` on `(Ω, P)` with pattern
occurrence probability `p ≠ 0`, the probability-scale total-variation distance between the first
waiting time `V ω = firstPatternWaitingTime w (X · ω)` and `shiftedGeometricMeasure p` satisfies
`tvDist (P.map V) (shiftedGeometricMeasure p) / 2 ≤ (k - 1) * p`. -/
theorem pekoz_tvDist_div_two_firstPatternWaitingTime_le {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} {μ : Measure α}
    {k : ℕ} (hk : 1 ≤ k) {w : Fin k → α} (hw : IsUnborderedPattern w) {X : ℕ → Ω → α}
    (hX : ∀ i, HasLaw (X i) μ P) (hindep : iIndepFun X P) {p : unitInterval}
    (hp_eq : (p : ℝ) = (Measure.pi fun _ : Fin k ↦ μ).real {w}) (hp : p ≠ 0) :
    tvDist (P.map (fun ω ↦ firstPatternWaitingTime w (fun i ↦ X i ω)))
        (shiftedGeometricMeasure p) / 2 ≤
      ((k : ℝ) - 1) * (p : ℝ) := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hμ : IsProbabilityMeasure μ := (hX 0).isProbabilityMeasure_iff.mp hP
  let Q := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let V₀ := firstPatternWaitingTime w
  rw [(hasLaw_firstPatternWaitingTime w hX hindep).map_eq]
  refine (tvDist_div_two_shiftedGeometricMeasure_le_of_rec (measurable_firstPatternWaitingTime w)
    (infinitePi_firstPatternWaitingTime_eq_zero μ hp_eq hp)
    (integrable_infinitePi_firstPatternWaitingTime μ hk hp_eq hp) hp).trans ?_
  let S : ℕ → ℝ := fun n ↦ Q.real {x | n < V₀ x}
  have hS_anti : ∀ {a b : ℕ}, a ≤ b → S b ≤ S a := fun hab ↦
    measureReal_mono fun _ hx ↦ lt_of_le_of_lt hab hx
  have hnonneg : ∀ m : ℕ, 0 ≤ (p : ℝ) * (S ((m + 1) - k) - S m) := fun m ↦
    mul_nonneg p.2.1 (sub_nonneg.mpr (hS_anti (by omega)))
  have hterm_eq : ∀ m : ℕ,
      |Q.real {x | firstPatternWaitingTime w x = m + 1} -
          (p : ℝ) * Q.real {x | m < firstPatternWaitingTime w x}| =
        (p : ℝ) * (S ((m + 1) - k) - S m) := fun m ↦ by
    rw [infinitePi_firstPatternWaitingTime_rec μ hk hw hp_eq hp (by omega : 1 ≤ m + 1)]
    change |(p : ℝ) * S ((m + 1) - k) - (p : ℝ) * S m| = _
    rw [show (p : ℝ) * S ((m + 1) - k) - (p : ℝ) * S m =
      (p : ℝ) * (S ((m + 1) - k) - S m) by ring, abs_of_nonneg (hnonneg m)]
  rw [tsum_congr hterm_eq]
  refine Real.tsum_le_of_sum_range_le hnonneg fun N ↦ ?_
  let M := max N (k - 1)
  calc ∑ m ∈ Finset.range N, (p : ℝ) * (S ((m + 1) - k) - S m)
      ≤ ∑ m ∈ Finset.range M, (p : ℝ) * (S ((m + 1) - k) - S m) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left N (k - 1)))
          fun m _ _ ↦ hnonneg m
    _ = (p : ℝ) * (((k - 1 : ℕ) : ℝ) * S 0 - ∑ j ∈ Finset.Ico (M - (k - 1)) M, S j) := by
        rw [← Finset.mul_sum, sum_range_delayed_tail_eq hk S (le_max_right N (k - 1))]
    _ ≤ (p : ℝ) * (((k - 1 : ℕ) : ℝ) * 1 - 0) := by
        refine mul_le_mul_of_nonneg_left ?_ p.2.1
        have hS0 : S 0 ≤ 1 := measureReal_le_one
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico (M - (k - 1)) M, S j :=
          Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
        have hk_nn : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
    _ = ((k : ℝ) - 1) * (p : ℝ) := by rw [Nat.cast_sub hk]; ring

/-- Signed-measure total-variation form of `pekoz_tvDist_div_two_firstPatternWaitingTime_le`. -/
theorem pekoz_tvDist_firstPatternWaitingTime_le {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} {μ : Measure α}
    {k : ℕ} (hk : 1 ≤ k) {w : Fin k → α} (hw : IsUnborderedPattern w) {X : ℕ → Ω → α}
    (hX : ∀ i, HasLaw (X i) μ P) (hindep : iIndepFun X P) {p : unitInterval}
    (hp_eq : (p : ℝ) = (Measure.pi fun _ : Fin k ↦ μ).real {w}) (hp : p ≠ 0) :
    tvDist (P.map (fun ω ↦ firstPatternWaitingTime w (fun i ↦ X i ω)))
        (shiftedGeometricMeasure p) ≤
      2 * ((k : ℝ) - 1) * (p : ℝ) := by
  linarith [pekoz_tvDist_div_two_firstPatternWaitingTime_le hk hw hX hindep hp_eq hp]

end UnborderedPatterns

section ZTPParallelSystems

private lemma measurable_stoppedMaxNat_pair :
    Measurable (fun p : ℕ × (ℕ → ℕ) ↦
      if h : 1 ≤ p.1 then (Finset.Icc 1 p.1).sup' (Finset.nonempty_Icc.mpr h) p.2 else 0) := by
  refine measurable_from_prod_countable_right fun n ↦ ?_
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceDIte]
    have hfun : (fun x : ℕ → ℕ ↦ (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) x) =
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun i x ↦ x i) :=
      funext fun x ↦
        (Finset.sup'_apply (Finset.nonempty_Icc.mpr hn) (fun i (y : ℕ → ℕ) ↦ y i) x).symm
    rw [hfun]
    exact Finset.measurable_sup' (Finset.nonempty_Icc.mpr hn) fun i _ ↦ measurable_pi_apply i
  · simp only [hn, ↓reduceDIte]; exact measurable_const

private lemma infinitePi_map_stoppedMaxNat_slice (μ : ℕ → Measure ℕ)
    [∀ i, IsProbabilityMeasure (μ i)] (n : ℕ) :
    (Measure.infinitePi μ).map (fun x : ℕ → ℕ ↦
        if h : 1 ≤ n then (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr h) x else 0) =
      if h : n = 0 then Measure.dirac 0
      else
        have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero h)
        (Measure.pi fun j : Fin n ↦ μ (j.1 + 1)).map
          (fun y : Fin n → ℕ ↦ Finset.univ.sup' Finset.univ_nonempty y) := by
  by_cases hn : n = 0
  · subst hn; simp only [not_le_of_gt Nat.zero_lt_one, ↓reduceDIte]
    rw [Measure.map_const (μ := Measure.infinitePi μ) (c := (0 : ℕ)), measure_univ, one_smul]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    simp only [hn1, ↓reduceDIte, hn]
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    let shift : Fin n → ℕ := fun j ↦ j.1 + 1
    have hproj : (Measure.infinitePi μ).map (fun x : ℕ → ℕ ↦ fun j : Fin n ↦ x (j.1 + 1)) =
        Measure.pi fun j : Fin n ↦ μ (j.1 + 1) := by
      rw [Measure.map_infinitePi_infinitePi_of_inj
        (f := shift) (fun _ _ h ↦ Fin.ext (Nat.succ.inj h)), Measure.infinitePi_eq_pi]
    have hmeas_sup : Measurable (fun y : Fin n → ℕ ↦ Finset.univ.sup' Finset.univ_nonempty y) :=
      Measurable.of_discrete
    have hmeas_proj : Measurable (fun x : ℕ → ℕ ↦ fun j : Fin n ↦ x (j.1 + 1)) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply (j.1 + 1)
    rw [← hproj, Measure.map_map hmeas_sup hmeas_proj]
    congr 1; ext x; simp only [Function.comp_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le (Finset.nonempty_Icc.mpr hn1) x fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      let j : Fin n := ⟨i - 1, by omega⟩
      rw [← (show j.1 + 1 = i by simp only [j]; omega)]
      exact Finset.le_sup' (s := Finset.univ) (fun k : Fin n ↦ x (k.1 + 1)) (Finset.mem_univ j)
    · refine Finset.sup'_le Finset.univ_nonempty (fun k : Fin n ↦ x (k.1 + 1)) fun j _ ↦ ?_
      exact Finset.le_sup' (s := Finset.Icc 1 n) x
        (by rw [Finset.mem_Icc]; have := j.2; omega)

/-- **Total-variation bound for zero-truncated Poisson stopped maxima of independent `ℕ`-valued
random variables**: if `M` has law `zeroTruncatedPoissonMeasure θ` (`θ > 0`) independently of a
mutually independent sequence `V : ℕ → Ω → ℕ` satisfying `tvDist (P.map (V i)) ν ≤ 2 * ε` for all
`i ≥ 1`, then the stopped maximum `W = max_{1 ≤ i ≤ M} V_i` satisfies
`tvDist (P.map W) (ztpMaxNatMeasure θ ν) ≤ 2 * θ * ε / (1 - exp (-θ))`. -/
theorem tvDist_stoppedMax_zeroTruncatedPoisson_nat_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {θ : ℝ} (hθ : 0 < θ) {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {M : Ω → ℕ} {V : ℕ → Ω → ℕ}
    (hM : HasLaw M (zeroTruncatedPoissonMeasure θ) P)
    (hV_meas : ∀ i, AEMeasurable (V i) P)
    (hindepV : iIndepFun V P)
    (hindepMV : IndepFun M (fun ω i ↦ V i ω) P)
    {ε : ℝ} (hε : ∀ i, 1 ≤ i → tvDist (P.map (V i)) ν ≤ 2 * ε) :
    tvDist (P.map (fun ω ↦ if h : 1 ≤ M ω then
        (Finset.Icc 1 (M ω)).sup' (Finset.nonempty_Icc.mpr h) (fun i ↦ V i ω) else 0))
      (ztpMaxNatMeasure θ ν) ≤
      2 * θ * ε / (1 - Real.exp (-θ)) := by
  have hztp_prob : IsProbabilityMeasure (zeroTruncatedPoissonMeasure θ) :=
    isProbabilityMeasure_zeroTruncatedPoissonMeasure hθ
  have hP_prob : IsProbabilityMeasure P := hM.isProbabilityMeasure
  let μ : ℕ → Measure ℕ := fun i ↦ P.map (V i)
  have hμ_prob : ∀ i, IsProbabilityMeasure (μ i) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff (hV_meas i)).mpr inferInstance
  have hV_law : HasLaw (fun ω i ↦ V i ω) (Measure.infinitePi μ) P :=
    hindepV.hasLaw_infinitePi (fun i ↦ hasLaw_map (hV_meas i)) (AEMeasurable.of_eval hV_meas)
  have hpair_law : HasLaw (fun ω ↦ (M ω, fun i ↦ V i ω))
      ((zeroTruncatedPoissonMeasure θ).prod (Measure.infinitePi μ)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hM hV_law).mp hindepMV
  let F : ℕ × (ℕ → ℕ) → ℕ := fun p ↦
    if h : 1 ≤ p.1 then (Finset.Icc 1 p.1).sup' (Finset.nonempty_Icc.mpr h) p.2 else 0
  have hF_meas : Measurable F := measurable_stoppedMaxNat_pair
  have hW_law : HasLaw (fun ω ↦ F (M ω, fun i ↦ V i ω))
      (((zeroTruncatedPoissonMeasure θ).prod (Measure.infinitePi μ)).map F) P :=
    (hasLaw_map hF_meas.aemeasurable).fun_comp hpair_law
  let K₁ : ℕ → Measure ℕ := fun n ↦ (Measure.infinitePi μ).map (fun x : ℕ → ℕ ↦ F (n, x))
  have hK₁_prob : ∀ n, IsProbabilityMeasure (K₁ n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff
      (hF_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable).mpr inferInstance
  have hW_bind : P.map (fun ω ↦ F (M ω, fun i ↦ V i ω)) =
      (zeroTruncatedPoissonMeasure θ).bind K₁ := by
    rw [hW_law.map_eq]; apply Measure.ext; intro s hs
    rw [Measure.map_apply hF_meas hs, Measure.prod_apply (hF_meas hs),
      Measure.bind_apply hs Measurable.of_discrete.aemeasurable]
    exact lintegral_congr fun n ↦
      (Measure.map_apply (hF_meas.comp (measurable_const.prodMk measurable_id)) hs).symm
  have hK_tv : ∀ n : ℕ, tvDist (K₁ n) (iidMaxNatMeasure n ν) ≤ (2 * ε) * (n : ℝ) := by
    intro n; dsimp only [K₁, F]; rw [infinitePi_map_stoppedMaxNat_slice μ n]
    by_cases hn : n = 0
    · subst hn; simp [iidMaxNatMeasure_zero]
    · simp only [hn, ↓reduceDIte]; rw [iidMaxNatMeasure_of_ne_zero hn ν]
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
      have hsup_meas : Measurable (fun y : Fin n → ℕ ↦ Finset.univ.sup' Finset.univ_nonempty y) :=
        Measurable.of_discrete
      have hmap_le : tvDist ((Measure.pi fun j : Fin n ↦ μ (j.1 + 1)).map
            (fun y : Fin n → ℕ ↦ Finset.univ.sup' Finset.univ_nonempty y))
          ((Measure.pi fun _ : Fin n ↦ ν).map
            (fun y : Fin n → ℕ ↦ Finset.univ.sup' Finset.univ_nonempty y)) ≤
          tvDist (Measure.pi fun j : Fin n ↦ μ (j.1 + 1)) (Measure.pi fun _ : Fin n ↦ ν) := by
        linarith [tvDist_map_div_two_le hsup_meas
          (Measure.pi fun j : Fin n ↦ μ (j.1 + 1)) (Measure.pi fun _ : Fin n ↦ ν)]
      exact hmap_le.trans ((tvDist_pi_le _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ hε (j.1 + 1) (by omega)).trans_eq (by simp [mul_comm])))
  have hint_tv : Integrable (fun n ↦ tvDist (K₁ n) (iidMaxNatMeasure n ν))
      (zeroTruncatedPoissonMeasure θ) :=
    ((integrable_natCast_zeroTruncatedPoissonMeasure θ).const_mul (2 * ε)).mono'
      Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun n ↦ by rw [Real.norm_of_nonneg tvDist_nonneg]; exact hK_tv n)
  rw [hW_bind, ztpMaxNatMeasure_def]
  calc tvDist ((zeroTruncatedPoissonMeasure θ).bind K₁)
          ((zeroTruncatedPoissonMeasure θ).bind (fun n ↦ iidMaxNatMeasure n ν))
      ≤ ∫ n, tvDist (K₁ n) (iidMaxNatMeasure n ν) ∂zeroTruncatedPoissonMeasure θ :=
        tvDist_bind_integral_le (zeroTruncatedPoissonMeasure θ) K₁
          (fun n ↦ iidMaxNatMeasure n ν) Measurable.of_discrete Measurable.of_discrete hint_tv
    _ ≤ ∫ n : ℕ, (2 * ε) * (n : ℝ) ∂zeroTruncatedPoissonMeasure θ :=
        integral_mono hint_tv
          ((integrable_natCast_zeroTruncatedPoissonMeasure θ).const_mul (2 * ε)) hK_tv
    _ = 2 * θ * ε / (1 - Real.exp (-θ)) := by
        rw [integral_const_mul, integral_natCast_zeroTruncatedPoissonMeasure hθ]; ring

/-- Probability-scale form of `tvDist_stoppedMax_zeroTruncatedPoisson_nat_le`. -/
theorem tvDist_div_two_stoppedMax_zeroTruncatedPoisson_nat_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {θ : ℝ} (hθ : 0 < θ) {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {M : Ω → ℕ} {V : ℕ → Ω → ℕ}
    (hM : HasLaw M (zeroTruncatedPoissonMeasure θ) P)
    (hV_meas : ∀ i, AEMeasurable (V i) P)
    (hindepV : iIndepFun V P)
    (hindepMV : IndepFun M (fun ω i ↦ V i ω) P)
    {ε : ℝ} (hε : ∀ i, 1 ≤ i → tvDist (P.map (V i)) ν / 2 ≤ ε) :
    tvDist (P.map (fun ω ↦ if h : 1 ≤ M ω then
        (Finset.Icc 1 (M ω)).sup' (Finset.nonempty_Icc.mpr h) (fun i ↦ V i ω) else 0))
      (ztpMaxNatMeasure θ ν) / 2 ≤
      θ * ε / (1 - Real.exp (-θ)) := by
  have h2 := tvDist_stoppedMax_zeroTruncatedPoisson_nat_le hθ hM hV_meas hindepV hindepMV
    (ε := ε) (fun i hi ↦ by linarith [hε i hi])
  exact (div_le_div_of_nonneg_right h2 zero_le_two).trans_eq (by ring)

/-- **Zero-truncated Poisson parallel unbordered pattern approximation (probability scale)**:
given `M ~ ZTP(θ)` (`θ > 0`) independent of mutually independent parallel i.i.d. trial sequences
`X i` (`i : ℕ`) whose unbordered patterns `w i : Fin k → α` (`k ≥ 1`) share pattern probability
`p ≠ 0`, the maximum waiting time `W = max_{1 ≤ i ≤ M} firstPatternWaitingTime (w i) (X i ·)`
has probability-scale total-variation distance to `ztpMaxNatMeasure θ (shiftedGeometricMeasure p)`
at most `θ * p * (k - 1) / (1 - exp (-θ))`. -/
theorem tvDist_div_two_ztpMax_firstPatternWaitingTime_le {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} {μ : ℕ → Measure α}
    {θ : ℝ} (hθ : 0 < θ) {k : ℕ} (hk : 1 ≤ k)
    {M : Ω → ℕ} (hM : HasLaw M (zeroTruncatedPoissonMeasure θ) P)
    {w : ℕ → Fin k → α} (hw : ∀ i, IsUnborderedPattern (w i))
    {X : ℕ → ℕ → Ω → α}
    (hX : ∀ i j, HasLaw (X i j) (μ i) P)
    (hindep_seq : ∀ i, iIndepFun (X i) P)
    (hindep_sys : iIndepFun (fun i ω j ↦ X i j ω) P)
    (hindep_MX : IndepFun M (fun ω i j ↦ X i j ω) P)
    {p : unitInterval}
    (hp_eq : ∀ i, (p : ℝ) = (Measure.pi fun _ : Fin k ↦ μ i).real {w i}) (hp : p ≠ 0) :
    tvDist (P.map (fun ω ↦ if h : 1 ≤ M ω then
        (Finset.Icc 1 (M ω)).sup' (Finset.nonempty_Icc.mpr h)
          (fun i ↦ firstPatternWaitingTime (w i) (fun j ↦ X i j ω)) else 0))
      (ztpMaxNatMeasure θ (shiftedGeometricMeasure p)) / 2 ≤
      θ * (p : ℝ) * ((k : ℝ) - 1) / (1 - Real.exp (-θ)) := by
  let V : ℕ → Ω → ℕ := fun i ω ↦ firstPatternWaitingTime (w i) (fun j ↦ X i j ω)
  have hV_aem : ∀ i, AEMeasurable (V i) P := fun i ↦
    (measurable_firstPatternWaitingTime (w i)).comp_aemeasurable
      (AEMeasurable.of_eval fun j ↦ (hX i j).aemeasurable)
  have hindepV : iIndepFun V P :=
    hindep_sys.comp (fun i ↦ firstPatternWaitingTime (w i))
      (fun i ↦ measurable_firstPatternWaitingTime (w i))
  have hindepMV : IndepFun M (fun ω i ↦ V i ω) P :=
    hindep_MX.comp (φ := id)
      (ψ := fun (x : ℕ → ℕ → α) (i : ℕ) ↦ firstPatternWaitingTime (w i) (x i))
      measurable_id
      (Measurable.of_eval fun i ↦
        (measurable_firstPatternWaitingTime (w i)).comp (measurable_pi_apply i))
  exact (tvDist_div_two_stoppedMax_zeroTruncatedPoisson_nat_le hθ hM hV_aem hindepV hindepMV
    (ν := shiftedGeometricMeasure p) (ε := ((k : ℝ) - 1) * (p : ℝ)) fun i _ ↦
      pekoz_tvDist_div_two_firstPatternWaitingTime_le hk (hw i) (hX i) (hindep_seq i)
        (hp_eq i) hp).trans_eq (by ring)

/-- Signed-measure total-variation form of `tvDist_div_two_ztpMax_firstPatternWaitingTime_le`. -/
theorem tvDist_ztpMax_firstPatternWaitingTime_le {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} {μ : ℕ → Measure α}
    {θ : ℝ} (hθ : 0 < θ) {k : ℕ} (hk : 1 ≤ k)
    {M : Ω → ℕ} (hM : HasLaw M (zeroTruncatedPoissonMeasure θ) P)
    {w : ℕ → Fin k → α} (hw : ∀ i, IsUnborderedPattern (w i))
    {X : ℕ → ℕ → Ω → α}
    (hX : ∀ i j, HasLaw (X i j) (μ i) P)
    (hindep_seq : ∀ i, iIndepFun (X i) P)
    (hindep_sys : iIndepFun (fun i ω j ↦ X i j ω) P)
    (hindep_MX : IndepFun M (fun ω i j ↦ X i j ω) P)
    {p : unitInterval}
    (hp_eq : ∀ i, (p : ℝ) = (Measure.pi fun _ : Fin k ↦ μ i).real {w i}) (hp : p ≠ 0) :
    tvDist (P.map (fun ω ↦ if h : 1 ≤ M ω then
        (Finset.Icc 1 (M ω)).sup' (Finset.nonempty_Icc.mpr h)
          (fun i ↦ firstPatternWaitingTime (w i) (fun j ↦ X i j ω)) else 0))
      (ztpMaxNatMeasure θ (shiftedGeometricMeasure p)) ≤
      2 * θ * (p : ℝ) * ((k : ℝ) - 1) / (1 - Real.exp (-θ)) := by
  have h := tvDist_div_two_ztpMax_firstPatternWaitingTime_le hθ hk hM hw hX hindep_seq
    hindep_sys hindep_MX hp_eq hp
  calc tvDist _ _ = 2 * (tvDist _ _ / 2) := by ring
    _ ≤ 2 * (θ * (p : ℝ) * ((k : ℝ) - 1) / (1 - Real.exp (-θ))) :=
        mul_le_mul_of_nonneg_left h zero_le_two
    _ = 2 * θ * (p : ℝ) * ((k : ℝ) - 1) / (1 - Real.exp (-θ)) := by ring

end ZTPParallelSystems

section Witnesses

/-- Every length-`1` pattern is vacuously unbordered. -/
theorem isUnborderedPattern_len_one {α : Type*} (w : Fin 1 → α) : IsUnborderedPattern w := by
  intro s hs0 hs1; omega

/-- The binary pattern `![false, true]` (`01`) of length `2` is unbordered. -/
theorem isUnborderedPattern_false_true : IsUnborderedPattern ![false, true] := by
  intro s hs0 hs2 hall
  have hs1 : s = 1 := by omega
  subst hs1
  have h0 := hall 0 (by omega)
  simp at h0

/-- Base-case sharpness witness at `k = 1`, `w = ![true]`: in fair Bernoulli trials, the waiting
time for `![true]` has exact shifted geometric law (`tvDist = 0`). -/
theorem exists_firstPatternWaitingTime_len_one_tvDist_eq_zero :
    ∃ (P : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P) (p : unitInterval),
      p ≠ 0 ∧ IsUnborderedPattern ![true] ∧
      tvDist (P.map (firstPatternWaitingTime ![true])) (shiftedGeometricMeasure p) = 0 := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let μ : Measure Bool := bernoulliMeasure true false p
  let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hp_ne : p ≠ 0 := fun h ↦ by
    have : (p : ℝ) = 0 := congrArg Subtype.val h; norm_num [p] at this
  refine ⟨P, inferInstance, p, hp_ne, isUnborderedPattern_len_one ![true], ?_⟩
  have hX : ∀ i : ℕ, HasLaw (fun x : ℕ → Bool ↦ x i) μ P :=
    fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i).hasLaw
  have hindep : iIndepFun (fun (i : ℕ) (x : ℕ → Bool) ↦ x i) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (fun _ ↦ measurable_id)
  have hp_eq : (p : ℝ) = (Measure.pi fun _ : Fin 1 ↦ μ).real {![true]} := by
    have hset : ({![true]} : Set (Fin 1 → Bool)) = Set.pi Set.univ fun _ : Fin 1 ↦ {true} := by
      ext y; simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_const,
        funext_iff, Fin.forall_fin_one]; rfl
    rw [measureReal_def, hset, Measure.pi_pi, Fin.prod_univ_one, ← measureReal_def]
    exact (bernoulliMeasure_real_apply_of_mem_of_notMem p (MeasurableSet.singleton true)
      rfl (by decide)).symm
  have hle := pekoz_tvDist_firstPatternWaitingTime_le (le_refl 1)
    (isUnborderedPattern_len_one ![true]) hX hindep hp_eq hp_ne
  simp only [Nat.cast_one, sub_self, mul_zero, zero_mul] at hle
  exact le_antisymm hle tvDist_nonneg

/-- Non-vacuity witness at `k = 2`, `w = ![false, true]`: in fair Bernoulli trials, the pattern
occurrence probability is `1 / 4` and the waiting-time distribution satisfies Peköz's bound
`tvDist / 2 ≤ 1 / 4`. -/
theorem exists_firstPatternWaitingTime_false_true_witness :
    ∃ (P : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P) (p : unitInterval),
      (p : ℝ) = 1 / 4 ∧ IsUnborderedPattern ![false, true] ∧
      tvDist (P.map (firstPatternWaitingTime ![false, true])) (shiftedGeometricMeasure p) / 2 ≤
        1 / 4 := by
  let q : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let p : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
  let μ : Measure Bool := bernoulliMeasure true false q
  let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hp_ne : p ≠ 0 := fun h ↦ by
    have : (p : ℝ) = 0 := congrArg Subtype.val h; norm_num [p] at this
  refine ⟨P, inferInstance, p, rfl, isUnborderedPattern_false_true, ?_⟩
  have hX : ∀ i : ℕ, HasLaw (fun x : ℕ → Bool ↦ x i) μ P :=
    fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i).hasLaw
  have hindep : iIndepFun (fun (i : ℕ) (x : ℕ → Bool) ↦ x i) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (fun _ ↦ measurable_id)
  have hp_eq : (p : ℝ) = (Measure.pi fun _ : Fin 2 ↦ μ).real {![false, true]} := by
    have hset : ({![false, true]} : Set (Fin 2 → Bool)) =
        Set.pi Set.univ fun r : Fin 2 ↦ {![false, true] r} := by ext y; simp [funext_iff]
    rw [measureReal_def, hset, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def]
    have h0 : μ.real {false} = 1 - (q : ℝ) :=
      bernoulliMeasure_real_apply_of_notMem_of_mem q (MeasurableSet.singleton false)
        (by decide) rfl
    have h1 : μ.real {true} = (q : ℝ) :=
      bernoulliMeasure_real_apply_of_mem_of_notMem q (MeasurableSet.singleton true)
        rfl (by decide)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h0, h1]; norm_num [p, q]
  refine (pekoz_tvDist_div_two_firstPatternWaitingTime_le (by omega : 1 ≤ 2)
    isUnborderedPattern_false_true hX hindep hp_eq hp_ne).trans_eq ?_
  norm_num [p]

end Witnesses

end ProbabilityTheory
