/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.AlmostHomogeneous

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Open-Ball Covering Numbers of Closed Balls in Finite-Dimensional Normed Spaces

This module develops quantitative open-ball covering number bounds for closed balls in
finite-dimensional real and complex normed spaces, perturbation stability of open-ball covering
numbers under pointwise distance approximation, and sharpness counterexamples on `ℝ` and `ℂ`, all
proved under standard Lean axioms.

Using additive Haar measure on any finite-dimensional real normed space `E`, we prove the
volume-packing estimate `(S.card : ℝ) ≤ (2 * s / r + 1) ^ Module.finrank ℝ E` for any
`r`-separated finite subset `S ⊆ closedBall c s` (`0 ≤ s`, `0 < r`). Combining this packing bound
at reduced radius `r' = 2 * s * r / (4 * s - r)` with maximal separated finite nets yields the
Cucker--Smale/Zhou open-ball covering number bound
`openCoveringNumber (closedBall c s) r ≤ ⌊(4 * s / r) ^ Module.finrank ℝ E⌋₊` for `0 < r ≤ 4 * s`,
together with its `ENNReal.ofReal` companion, unconditional `max 1 (4 * s / r)` extension, and
complex specialization using `Module.finrank ℝ E = 2 * Module.finrank ℂ E`.

## Main results

* `PaperLib.Metric.finset_card_le_of_isSeparatedBy_closedBall`: Haar-volume packing upper bound
  `(2 * s / r + 1) ^ Module.finrank ℝ E` for `r`-separated finite subsets of `closedBall c s`.
* `PaperLib.Metric.openCoveringNumber_closedBall_le_of_le`,
  `PaperLib.Metric.openCoveringNumber_closedBall_le_ofReal_of_le`,
  `PaperLib.Metric.openCoveringNumber_closedBall_le`,
  `PaperLib.Metric.openCoveringNumber_closedBall_le_ofReal`:
  Cucker--Zhou covering number bounds for closed balls in finite-dimensional real normed spaces.
* `PaperLib.Metric.openCoveringNumber_closedBall_complex_le_of_le`,
  `PaperLib.Metric.openCoveringNumber_closedBall_complex_le_ofReal_of_le`,
  `PaperLib.Metric.openCoveringNumber_closedBall_complex_le`,
  `PaperLib.Metric.openCoveringNumber_closedBall_complex_le_ofReal`:
  Cucker--Zhou covering number bounds for closed balls in finite-dimensional complex normed spaces
  with exponent `2 * Module.finrank ℂ E`.
* `PaperLib.Metric.one_le_openCoveringNumber_of_nonempty`,
  `PaperLib.Metric.openCoveringNumber_le_of_forall_exists_dist_le`,
  `PaperLib.Metric.openCoveringNumber_le_of_forall_exists_dist_lt`: nonemptiness lower bound and
  stability under pointwise distance approximation.
* `PaperLib.Metric.not_openCoveringNumber_closedBall_le_complex_dim`,
  `PaperLib.Metric.not_openCoveringNumber_closedBall_le_of_four_mul_lt`: sharpness counterexamples
  on `ℂ` and `ℝ`.

## References

* Felipe Cucker and Steve Smale, *On the mathematical foundations of learning*, Bull. Amer.
  Math. Soc. **39** (2002), 1–49, doi:10.1090/s0273-0979-01-00923-5.
* Felipe Cucker and Ding-Xuan Zhou, *Learning Theory: An Approximation Theory Viewpoint*,
  Cambridge Monographs on Applied and Computational Mathematics **24**, Cambridge University
  Press, 2007, doi:10.1017/cbo9780511618796.
* Roman Vershynin, *High-Dimensional Probability*, Cambridge Series in Statistical and
  Probabilistic Mathematics, Cambridge University Press, 2018, doi:10.1017/9781108231596.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace PaperLib.Metric

/-! ### Haar-Volume Packing and Cucker--Zhou Covering Bounds -/

section FiniteDimensionalCovering

private lemma openCoveringNumber_closedBall_le_one_of_lt {X : Type*} [PseudoMetricSpace X]
    (c : X) {s r : ℝ} (hsr : s < r) :
    openCoveringNumber (closedBall c s) r ≤ 1 := by
  have hcov : closedBall c s ⊆ ⋃ x ∈ ({c} : Finset X), ball x r := fun x hx ↦
    mem_iUnion₂.mpr ⟨c, Finset.mem_singleton_self c,
      mem_ball.mpr ((mem_closedBall.mp hx).trans_lt hsr)⟩
  simpa using openCoveringNumber_le_card_of_cover hcov

private lemma toENNReal_openCoveringNumber_le_ofReal_of_le_floor {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {r B : ℝ} (hB : 0 ≤ B)
    (h : openCoveringNumber A r ≤ (Nat.floor B : ℕ∞)) :
    (openCoveringNumber A r : ℝ≥0∞) ≤ ENNReal.ofReal B := by
  calc (openCoveringNumber A r : ℝ≥0∞)
    _ ≤ ((Nat.floor B : ℕ) : ℝ≥0∞) := by exact_mod_cast h
    _ = ENNReal.ofReal (Nat.floor B : ℝ) := by rw [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (Nat.floor_le hB)

/-- Volume-packing bound for separated subsets of a closed ball in a finite-dimensional real
normed space: if `0 ≤ s`, `0 < r`, and `S : Finset E` is an `r`-separated subset of
`closedBall c s`, then `(S.card : ℝ) ≤ (2 * s / r + 1) ^ Module.finrank ℝ E`. -/
theorem finset_card_le_of_isSeparatedBy_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (c : E) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    {S : Finset E} (hS : (S : Set E) ⊆ closedBall c s) (hsep : IsSeparatedBy r (S : Set E)) :
    (S.card : ℝ) ≤ (2 * s / r + 1) ^ Module.finrank ℝ E := by
  -- Step 1: Equip `E` with its Borel additive Haar measure and verify disjointness/containment.
  let mE : MeasurableSpace E := borel E
  have hBorel : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (Module.finBasis ℝ E).addHaar
  let d : ℕ := Module.finrank ℝ E
  have hdisj : (S : Set E).PairwiseDisjoint fun x ↦ ball x (r / 2) :=
    fun x hx y hy hne ↦ hsep.disjoint_ball hx hy hne (by linarith)
  have hunion_sub : (⋃ x ∈ S, ball x (r / 2)) ⊆ ball c (s + r / 2) := fun z hz ↦ by
    rcases mem_iUnion₂.mp hz with ⟨x, hx, hzx⟩
    exact mem_ball.mpr ((dist_triangle z x c).trans_lt
      (by linarith [mem_ball.mp hzx, mem_closedBall.mp (hS hx)]))
  have hsr_pos : 0 < s + r / 2 := add_pos_of_nonneg_of_pos hs (half_pos hr)
  -- Step 2: Compare Haar volumes of the disjoint `(r / 2)`-balls and the enclosing ball.
  have hvol_le :
      (S.card : ℝ≥0∞) * ENNReal.ofReal ((r / 2) ^ d) * μ (ball 0 1) ≤
        ENNReal.ofReal ((s + r / 2) ^ d) * μ (ball 0 1) := by
    calc (S.card : ℝ≥0∞) * ENNReal.ofReal ((r / 2) ^ d) * μ (ball 0 1)
      _ = ∑ _x ∈ S, ENNReal.ofReal ((r / 2) ^ d) * μ (ball 0 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = ∑ x ∈ S, μ (ball x (r / 2)) := Finset.sum_congr rfl fun x _ ↦ by
        rw [Measure.addHaar_ball_of_pos μ x (half_pos hr)]
      _ = μ (⋃ x ∈ S, ball x (r / 2)) :=
        (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball).symm
      _ ≤ μ (ball c (s + r / 2)) := measure_mono hunion_sub
      _ = ENNReal.ofReal ((s + r / 2) ^ d) * μ (ball 0 1) := by
        rw [Measure.addHaar_ball_of_pos μ c hsr_pos]
  -- Step 3: Cancel the positive finite unit-ball measure and rearrange in `ℝ`.
  have hunit_ne_zero : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 zero_lt_one).ne'
  have hunit_ne_top : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hmul_le :
      (S.card : ℝ≥0∞) * ENNReal.ofReal ((r / 2) ^ d) ≤ ENNReal.ofReal ((s + r / 2) ^ d) := by
    have h1 := mul_le_mul_left hvol_le (μ (ball 0 1))⁻¹
    rwa [mul_assoc, ENNReal.mul_inv_cancel hunit_ne_zero hunit_ne_top, mul_one,
      mul_assoc, ENNReal.mul_inv_cancel hunit_ne_zero hunit_ne_top, mul_one] at h1
  have hreal_mul : (S.card : ℝ) * (r / 2) ^ d ≤ (s + r / 2) ^ d := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg S.card)] at hmul_le
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hsr_pos.le d)).mp hmul_le
  calc (S.card : ℝ)
    _ ≤ (s + r / 2) ^ d / (r / 2) ^ d := (le_div_iff₀ (pow_pos (half_pos hr) d)).mpr hreal_mul
    _ = ((s + r / 2) / (r / 2)) ^ d := (div_pow _ _ d).symm
    _ = (2 * s / r + 1) ^ d := by congr 1; field_simp [hr.ne']

/-- Cucker--Zhou open-ball covering number bound for closed balls in a finite-dimensional real
normed space: if `0 ≤ s` and `0 < r ≤ 4 * s`, then
`openCoveringNumber (closedBall c s) r ≤ (Nat.floor ((4 * s / r) ^ Module.finrank ℝ E) : ℕ∞)`. -/
theorem openCoveringNumber_closedBall_le_of_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (c : E) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (hrs : r ≤ 4 * s) :
    openCoveringNumber (closedBall c s) r ≤
      (Nat.floor ((4 * s / r) ^ Module.finrank ℝ E) : ℕ∞) := by
  let d : ℕ := Module.finrank ℝ E
  have h1le : 1 ≤ (4 * s / r) ^ d := one_le_pow₀ ((one_le_div hr).mpr hrs)
  by_cases hsr : s < r
  · have hfloor : 1 ≤ Nat.floor ((4 * s / r) ^ d) :=
      Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (4 * s / r) ^ d by simpa using h1le)
    exact (openCoveringNumber_closedBall_le_one_of_lt c hsr).trans
      (by simpa using (Nat.cast_le (α := ℕ∞)).mpr hfloor)
  · push Not at hsr
    have hs_pos : 0 < s := hr.trans_le hsr
    let r' : ℝ := 2 * s * r / (4 * s - r)
    have h4sr_pos : 0 < 4 * s - r := by linarith
    have hr'_pos : 0 < r' := div_pos (mul_pos (mul_pos two_pos hs_pos) hr) h4sr_pos
    have hr'_le : r' ≤ r := by
      dsimp [r']
      rw [div_le_iff₀ h4sr_pos]
      nlinarith
    have hratio : 2 * s / r' + 1 = 4 * s / r := by
      dsimp [r']
      field_simp [hs_pos.ne', hr.ne', h4sr_pos.ne']
      ring
    have hbdd : ∀ T : Finset E, (T : Set E) ⊆ closedBall c s → IsSeparatedBy r' (T : Set E) →
        T.card ≤ Nat.floor ((4 * s / r) ^ d) := fun T hT hTsep ↦ by
      refine Nat.le_floor ?_
      calc (T.card : ℝ)
        _ ≤ (2 * s / r' + 1) ^ d := finset_card_le_of_isSeparatedBy_closedBall c hs hr'_pos hT hTsep
        _ = (4 * s / r) ^ d := by rw [hratio]
    obtain ⟨S, hS_sub, hS_sep, -, hS_cov⟩ :=
      exists_finset_maximal_isSeparatedBy hr'_pos ⟨Nat.floor ((4 * s / r) ^ d), hbdd⟩
    have hS_cov_r : closedBall c s ⊆ ⋃ u ∈ S, ball u r :=
      hS_cov.trans (iUnion₂_mono fun _ _ ↦ ball_subset_ball hr'_le)
    exact (openCoveringNumber_le_card_of_cover hS_cov_r).trans
      (Nat.cast_le.mpr (hbdd S hS_sub hS_sep))

/-- Real-extended Cucker--Zhou open-ball covering number bound for closed balls in a
finite-dimensional real normed space: if `0 ≤ s` and `0 < r ≤ 4 * s`, then
`(openCoveringNumber (closedBall c s) r : ℝ≥0∞) ≤`
`ENNReal.ofReal ((4 * s / r) ^ Module.finrank ℝ E)`. -/
theorem openCoveringNumber_closedBall_le_ofReal_of_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (c : E) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (hrs : r ≤ 4 * s) :
    (openCoveringNumber (closedBall c s) r : ℝ≥0∞) ≤
      ENNReal.ofReal ((4 * s / r) ^ Module.finrank ℝ E) :=
  toENNReal_openCoveringNumber_le_ofReal_of_le_floor
    (pow_nonneg (div_nonneg (mul_nonneg (by norm_num) hs) hr.le) _)
    (openCoveringNumber_closedBall_le_of_le c hs hr hrs)

/-- Unconditional open-ball covering number bound for closed balls in a finite-dimensional real
normed space: for all `0 ≤ s` and `0 < r`,
`openCoveringNumber (closedBall c s) r ≤ (Nat.floor (max 1 (4 * s / r) ^ Module.finrank ℝ E) : ℕ∞)`.
-/
theorem openCoveringNumber_closedBall_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (c : E) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    openCoveringNumber (closedBall c s) r ≤
      (Nat.floor (max 1 (4 * s / r) ^ Module.finrank ℝ E) : ℕ∞) := by
  by_cases hrs : r ≤ 4 * s
  · have hmax : max 1 (4 * s / r) = 4 * s / r := max_eq_right ((one_le_div hr).mpr hrs)
    rw [hmax]
    exact openCoveringNumber_closedBall_le_of_le c hs hr hrs
  · have hsr : s < r := by linarith
    have h1 : 1 ≤ max 1 (4 * s / r) ^ Module.finrank ℝ E := one_le_pow₀ (le_max_left _ _)
    have hfloor : 1 ≤ Nat.floor (max 1 (4 * s / r) ^ Module.finrank ℝ E) :=
      Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ max 1 (4 * s / r) ^ Module.finrank ℝ E by simpa using h1)
    exact (openCoveringNumber_closedBall_le_one_of_lt c hsr).trans
      (by simpa using (Nat.cast_le (α := ℕ∞)).mpr hfloor)

/-- Real-extended unconditional open-ball covering number bound for closed balls in a
finite-dimensional real normed space: for all `0 ≤ s` and `0 < r`,
`(openCoveringNumber (closedBall c s) r : ℝ≥0∞) ≤`
`ENNReal.ofReal (max 1 (4 * s / r) ^ Module.finrank ℝ E)`. -/
theorem openCoveringNumber_closedBall_le_ofReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (c : E) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    (openCoveringNumber (closedBall c s) r : ℝ≥0∞) ≤
      ENNReal.ofReal (max 1 (4 * s / r) ^ Module.finrank ℝ E) :=
  toENNReal_openCoveringNumber_le_ofReal_of_le_floor
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
    (openCoveringNumber_closedBall_le c hs hr)

/-- Cucker--Zhou open-ball covering number bound for closed balls in a finite-dimensional complex
normed space: if `0 ≤ s` and `0 < r ≤ 4 * s`, then
`openCoveringNumber (closedBall c s) r ≤ (Nat.floor ((4 * s / r) ^ (2 * Module.finrank ℂ E)) : ℕ∞)`.
-/
theorem openCoveringNumber_closedBall_complex_le_of_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (c : E) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (hrs : r ≤ 4 * s) :
    openCoveringNumber (closedBall c s) r ≤
      (Nat.floor ((4 * s / r) ^ (2 * Module.finrank ℂ E)) : ℕ∞) := by
  simpa only [finrank_real_of_complex E] using openCoveringNumber_closedBall_le_of_le c hs hr hrs

/-- Real-extended Cucker--Zhou open-ball covering number bound for closed balls in a
finite-dimensional complex normed space: if `0 ≤ s` and `0 < r ≤ 4 * s`, then
`(openCoveringNumber (closedBall c s) r : ℝ≥0∞) ≤`
`ENNReal.ofReal ((4 * s / r) ^ (2 * Module.finrank ℂ E))`. -/
theorem openCoveringNumber_closedBall_complex_le_ofReal_of_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (c : E) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (hrs : r ≤ 4 * s) :
    (openCoveringNumber (closedBall c s) r : ℝ≥0∞) ≤
      ENNReal.ofReal ((4 * s / r) ^ (2 * Module.finrank ℂ E)) := by
  simpa only [finrank_real_of_complex E] using
    openCoveringNumber_closedBall_le_ofReal_of_le c hs hr hrs

/-- Unconditional open-ball covering number bound for closed balls in a finite-dimensional complex
normed space: for all `0 ≤ s` and `0 < r`,
`openCoveringNumber (closedBall c s) r ≤`
`(Nat.floor (max 1 (4 * s / r) ^ (2 * Module.finrank ℂ E)) : ℕ∞)`. -/
theorem openCoveringNumber_closedBall_complex_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (c : E) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    openCoveringNumber (closedBall c s) r ≤
      (Nat.floor (max 1 (4 * s / r) ^ (2 * Module.finrank ℂ E)) : ℕ∞) := by
  simpa only [finrank_real_of_complex E] using openCoveringNumber_closedBall_le c hs hr

/-- Real-extended unconditional open-ball covering number bound for closed balls in a
finite-dimensional complex normed space: for all `0 ≤ s` and `0 < r`,
`(openCoveringNumber (closedBall c s) r : ℝ≥0∞) ≤`
`ENNReal.ofReal (max 1 (4 * s / r) ^ (2 * Module.finrank ℂ E))`. -/
theorem openCoveringNumber_closedBall_complex_le_ofReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (c : E) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    (openCoveringNumber (closedBall c s) r : ℝ≥0∞) ≤
      ENNReal.ofReal (max 1 (4 * s / r) ^ (2 * Module.finrank ℂ E)) := by
  simpa only [finrank_real_of_complex E] using openCoveringNumber_closedBall_le_ofReal c hs hr

end FiniteDimensionalCovering

/-! ### Approximation Stability and Nonemptiness Lower Bound -/

section Approximation

/-- Any nonempty subset `A` of a pseudometric space has open-ball covering number at least `1` at
every radius `r`. -/
lemma one_le_openCoveringNumber_of_nonempty {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : A.Nonempty) (r : ℝ) : 1 ≤ openCoveringNumber A r := by
  obtain ⟨a, ha⟩ := hA
  refine le_iInf₂ fun s hs ↦ ?_
  rcases mem_iUnion₂.mp (hs ha) with ⟨c, hcs, -⟩
  exact Nat.cast_le.mpr (Finset.card_pos.mpr ⟨c, hcs⟩)

/-- Covering-number stability under pointwise `δ`-approximation: if every point of `A` lies
within distance `δ` of some point of `B`, then
`openCoveringNumber A (r + δ) ≤ openCoveringNumber B r`. -/
theorem openCoveringNumber_le_of_forall_exists_dist_le {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} {r δ : ℝ} (hAB : ∀ x ∈ A, ∃ y ∈ B, dist x y ≤ δ) :
    openCoveringNumber A (r + δ) ≤ openCoveringNumber B r := by
  refine le_iInf₂ fun s hs ↦ openCoveringNumber_le_card_of_cover fun x hxA ↦ ?_
  obtain ⟨y, hyB, hxy⟩ := hAB x hxA
  rcases mem_iUnion₂.mp (hs hyB) with ⟨z, hzs, hyz⟩
  exact mem_iUnion₂.mpr ⟨z, hzs,
    mem_ball.mpr ((dist_triangle x y z).trans_lt (by linarith [mem_ball.mp hyz]))⟩

/-- Strict-inequality covering-number stability under pointwise `δ`-approximation: if every point
of `A` lies at distance strictly less than `δ` from some point of `B`, then
`openCoveringNumber A (r + δ) ≤ openCoveringNumber B r`. -/
theorem openCoveringNumber_le_of_forall_exists_dist_lt {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} {r δ : ℝ} (hAB : ∀ x ∈ A, ∃ y ∈ B, dist x y < δ) :
    openCoveringNumber A (r + δ) ≤ openCoveringNumber B r :=
  openCoveringNumber_le_of_forall_exists_dist_le fun x hxA ↦
    let ⟨y, hyB, hxy⟩ := hAB x hxA
    ⟨y, hyB, hxy.le⟩

end Approximation

/-! ### Sharpness Counterexamples -/

section Witnesses

/-- Sharpness counterexample on `ℂ` (`Module.finrank ℂ ℂ = 1`): at `s = 1`, `r = 1 / 10`, replacing
the real dimension `Module.finrank ℝ ℂ = 2` by `Module.finrank ℂ ℂ = 1` fails, since
`openCoveringNumber (closedBall (0 : ℂ) 1) (1 / 10) ≥ 49 > 40 = ⌊(4 * 1 / (1 / 10)) ^ 1⌋₊`. -/
theorem not_openCoveringNumber_closedBall_le_complex_dim :
    ¬ openCoveringNumber (closedBall (0 : ℂ) 1) (1 / 10) ≤
      (Nat.floor ((4 * 1 / (1 / 10) : ℝ) ^ Module.finrank ℂ ℂ) : ℕ∞) := by
  -- Step 1: Embed a 7 × 7 integer grid of spacing `1 / 5` into `closedBall (0 : ℂ) 1`.
  let grid : Finset (ℤ × ℤ) := Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3
  let f : ℤ × ℤ → ℂ := fun p ↦ ⟨(p.1 : ℝ) / 5, (p.2 : ℝ) / 5⟩
  have hf_inj : Function.Injective f := by
    intro p q hpq
    have hre := congrArg Complex.re hpq
    have him := congrArg Complex.im hpq
    ext <;> exact Int.cast_injective (α := ℝ) (by dsimp [f] at hre him; linarith)
  let T : Finset ℂ := grid.image f
  have hT_sub : (T : Set ℂ) ⊆ closedBall (0 : ℂ) 1 := by
    rw [Finset.coe_image]
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hab
    rw [mem_closedBall, dist_zero_right, Complex.norm_def]
    refine Real.sqrt_le_one.mpr ?_
    have ha1 : (-3 : ℝ) ≤ a := by exact_mod_cast hab.1.1
    have ha2 : (a : ℝ) ≤ 3 := by exact_mod_cast hab.1.2
    have hb1 : (-3 : ℝ) ≤ b := by exact_mod_cast hab.2.1
    have hb2 : (b : ℝ) ≤ 3 := by exact_mod_cast hab.2.2
    simp only [f, Complex.normSq_mk]
    nlinarith
  -- Step 2: Verify `(1 / 5)`-separation and apply the pigeonhole lower bound at radius `1 / 10`.
  have hT_sep : IsSeparatedBy (1 / 5 : ℝ) (T : Set ℂ) := by
    rw [Finset.coe_image]
    rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ hne
    have hpq : p ≠ q := fun h ↦ hne (congrArg f h)
    have hsq : (1 : ℝ) ≤ ((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2 := by
      have hne_or : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
        by_contra h
        push Not at h
        exact hpq (Prod.ext h.1 h.2)
      rcases hne_or with h1 | h2
      · have h1' : (1 : ℤ) ≤ |p.1 - q.1| := Int.one_le_abs (sub_ne_zero.mpr h1)
        have h1r : (1 : ℝ) ≤ |(p.1 : ℝ) - q.1| := by exact_mod_cast h1'
        nlinarith [sq_abs ((p.1 : ℝ) - q.1), sq_nonneg ((p.2 : ℝ) - q.2)]
      · have h2' : (1 : ℤ) ≤ |p.2 - q.2| := Int.one_le_abs (sub_ne_zero.mpr h2)
        have h2r : (1 : ℝ) ≤ |(p.2 : ℝ) - q.2| := by exact_mod_cast h2'
        nlinarith [sq_abs ((p.2 : ℝ) - q.2), sq_nonneg ((p.1 : ℝ) - q.1)]
    rw [dist_eq_norm, Complex.norm_def]
    have h15 : (1 / 5 : ℝ) ≤ √(1 / 25) := by
      rw [show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine le_trans h15 (Real.sqrt_le_sqrt ?_)
    have hsub : f p - f q = ⟨((p.1 : ℝ) - q.1) / 5, ((p.2 : ℝ) - q.2) / 5⟩ := by
      apply Complex.ext <;> simp [f] <;> ring
    rw [hsub, Complex.normSq_mk]
    linarith
  have hT_card : T.card = 49 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_product]
    decide
  have hle :=
    finset_card_le_openCoveringNumber_of_isSeparatedBy (r := 1 / 10) hT_sub hT_sep (by norm_num)
  rw [hT_card] at hle
  have h40 : (4 * 1 / (1 / 10) : ℝ) = ((40 : ℕ) : ℝ) := by norm_num
  rw [Module.finrank_self, pow_one, h40, Nat.floor_natCast, not_le]
  exact lt_of_lt_of_le (by norm_num : (40 : ℕ∞) < 49) hle

/-- Sharpness counterexample for the range restriction `r ≤ 4 * s`: at `s = 1` and `r = 5 > 4 * 1`
on `ℝ`, `openCoveringNumber (closedBall (0 : ℝ) 1) 5 = 1`, which strictly exceeds
`ENNReal.ofReal ((4 * 1 / 5) ^ Module.finrank ℝ ℝ)`. -/
theorem not_openCoveringNumber_closedBall_le_of_four_mul_lt :
    ¬ (openCoveringNumber (closedBall (0 : ℝ) 1) 5 : ℝ≥0∞) ≤
      ENNReal.ofReal ((4 * 1 / 5 : ℝ) ^ Module.finrank ℝ ℝ) := by
  have hcov1 : openCoveringNumber (closedBall (0 : ℝ) 1) 5 = 1 :=
    le_antisymm (openCoveringNumber_closedBall_le_one_of_lt (0 : ℝ) (by norm_num))
      (one_le_openCoveringNumber_of_nonempty ⟨0, by simp⟩ 5)
  rw [hcov1, ENat.toENNReal_one, Module.finrank_self, pow_one]
  intro hle
  have hreal : (1 : ℝ) ≤ 4 * 1 / 5 := by
    rw [← ENNReal.ofReal_one] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle
  norm_num at hreal

end Witnesses

end PaperLib.Metric
