module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Triangular-Array Weak Laws of Large Numbers

This module develops Durrett's general triangular-array weak law of large numbers and its
identically distributed row and square-integrable Chebyshev specializations across varying
probability spaces `(Ω n, P n)`:

1. **Symmetric Row Truncation (`ProbabilityTheory.rowTruncVar`)**:
   threshold truncation `rowTruncVar b x := if |x| ≤ b then x else 0` together with definitional
   and `@[simp, grind =]` evaluation lemmas, indicator representation, Borel measurability, and
   unconditional `Lᵖ` membership on finite measure spaces.
2. **Durrett's Triangular-Array Weak Law of Large Numbers**:
   under row-wise mutual independence (`iIndepFun ((Finset.range (k n)).restrict (X n)) (P n)`),
   positive normalization scales `0 < b n`, vanishing row-tail exceedance sums
   `∑ j < k n, (P n).real {ω | b n < |X n j ω|} → 0`, and vanishing normalized truncated
   second-moment sums `(b n)⁻¹ ^ 2 * ∑ j < k n, ∫ ω, rowTruncVar (b n) (X n j ω) ^ 2 ∂(P n) → 0`,
   the centered normalized row sums `(∑ j < k n, X n j - μ n) / b n` converge to `0` in
   `(P n)`-probability (`ℝ≥0∞`-measure and `Measure.real` forms), and `(∑ j < k n, X n j) / b n`
   converges to `L` in probability whenever `μ n / b n → L`.
3. **Identically Distributed Row and Chebyshev Array Specializations**:
   row-wise `IdentDistrib (X n j) (X n 0) (P n) (P n)` reductions and pairwise/mutually independent
   square-integrable Chebyshev weak laws under `∑ j < k n, Var[X n j; P n] / b n ^ 2 → 0`.
4. **Unmarked Standard-Axiom Witnesses**:
   an infinite-variance heavy-tailed triangular-array WLLN witness with strictly positive truncation
   tails, and a sharpness counterexample refuting the WLLN when the truncation tail sum fails to
   vanish.

## Main declarations

* `ProbabilityTheory.rowTruncVar`, `ProbabilityTheory.rowTruncVar_def`,
  `ProbabilityTheory.rowTruncVar_of_le`, `ProbabilityTheory.rowTruncVar_of_gt`,
  `ProbabilityTheory.rowTruncVar_zero`, `ProbabilityTheory.rowTruncVar_eq_indicator`,
  `ProbabilityTheory.abs_rowTruncVar_le_abs`, `ProbabilityTheory.abs_rowTruncVar_le`,
  `ProbabilityTheory.abs_rowTruncVar_le_max`, `ProbabilityTheory.measurable_rowTruncVar`,
  `ProbabilityTheory.memLp_rowTruncVar`: symmetric row truncation and its `Lᵖ` API.
* `ProbabilityTheory.tendsto_measureReal_abs_sum_sub_div_gt_of_rowTruncVar`,
  `ProbabilityTheory.tendsto_measure_abs_sum_sub_div_gt_of_rowTruncVar`,
  `ProbabilityTheory.tendsto_measure_abs_sum_div_sub_gt_of_rowTruncVar`,
  `ProbabilityTheory.tendsto_measureReal_abs_sum_div_sub_gt_of_rowTruncVar`: Durrett's
  triangular-array weak law of large numbers.
* `ProbabilityTheory.tendsto_measure_abs_sum_sub_div_gt_of_identDistrib`,
  `ProbabilityTheory.tendsto_measure_abs_sum_div_sub_gt_of_identDistrib`,
  `ProbabilityTheory.tendsto_measure_abs_sum_sub_integral_div_gt_of_pairwise`,
  `ProbabilityTheory.tendsto_measure_abs_sum_sub_integral_div_gt_of_variance`,
  `ProbabilityTheory.tendsto_measureReal_abs_sum_sub_integral_div_gt_of_variance`,
  `ProbabilityTheory.tendsto_measure_abs_sum_div_sub_gt_of_variance`: identically distributed row
  and square-integrable Chebyshev array weak laws.
* `ProbabilityTheory.exists_triangular_wlln_witness`,
  `ProbabilityTheory.exists_triangular_wlln_tail_sharpness_counterexample`: non-vacuity and
  sharpness witnesses.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

private lemma tendsto_measure_zero_iff_real {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {l : Filter ι} {E : (i : ι) → Set (Ω i)} :
    Tendsto (fun i ↦ P i (E i)) l (𝓝 0) ↔ Tendsto (fun i ↦ (P i).real (E i)) l (𝓝 0) where
  mp h := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  mpr h :=
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h :
      Tendsto (fun i ↦ ENNReal.ofReal ((P i).real (E i))) l (𝓝 0)).congr
        fun _ ↦ MeasureTheory.ofReal_measureReal

namespace ProbabilityTheory

/-! ### 1. Symmetric Row Truncation -/

section RowTruncVar

/-- Symmetric threshold truncation of a real value `x` at level `b`, returning `x` when `|x| ≤ b`
and `0` otherwise. -/
@[expose] noncomputable def rowTruncVar (b x : ℝ) : ℝ := if |x| ≤ b then x else 0

/-- Definitional unfolding of `ProbabilityTheory.rowTruncVar`. -/
theorem rowTruncVar_def (b x : ℝ) : rowTruncVar b x = if |x| ≤ b then x else 0 := rfl

/-- Evaluation of `ProbabilityTheory.rowTruncVar` when `|x| ≤ b`. -/
@[simp, grind =]
theorem rowTruncVar_of_le {b x : ℝ} (h : |x| ≤ b) : rowTruncVar b x = x := by
  simp [rowTruncVar_def, h]

/-- Evaluation of `ProbabilityTheory.rowTruncVar` when `b < |x|`. -/
@[simp, grind =]
theorem rowTruncVar_of_gt {b x : ℝ} (h : b < |x|) : rowTruncVar b x = 0 := by
  simp [rowTruncVar_def, h.not_ge]

/-- Evaluation of `ProbabilityTheory.rowTruncVar` at `0`. -/
@[simp, grind =]
theorem rowTruncVar_zero (b : ℝ) : rowTruncVar b 0 = 0 := by
  by_cases hb : 0 ≤ b
  · exact rowTruncVar_of_le (by simpa using hb)
  · exact rowTruncVar_of_gt (by simpa using lt_of_not_ge hb)

/-- Representation of `ProbabilityTheory.rowTruncVar b` as an indicator on `{x | |x| ≤ b}`. -/
theorem rowTruncVar_eq_indicator (b : ℝ) :
    rowTruncVar b = {x : ℝ | |x| ≤ b}.indicator id := by
  ext x; simp [rowTruncVar_def, Set.indicator_apply]

/-- Truncating does not increase absolute value: `|rowTruncVar b x| ≤ |x|`. -/
theorem abs_rowTruncVar_le_abs (b x : ℝ) : |rowTruncVar b x| ≤ |x| := by
  by_cases h : |x| ≤ b
  · rw [rowTruncVar_of_le h]
  · rw [rowTruncVar_of_gt (lt_of_not_ge h), abs_zero]; exact abs_nonneg x

/-- For `0 ≤ b`, `|rowTruncVar b x| ≤ b`. -/
theorem abs_rowTruncVar_le {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : |rowTruncVar b x| ≤ b := by
  by_cases h : |x| ≤ b
  · rwa [rowTruncVar_of_le h]
  · rwa [rowTruncVar_of_gt (lt_of_not_ge h), abs_zero]

/-- For every `b x : ℝ`, `|rowTruncVar b x| ≤ max b 0`. -/
theorem abs_rowTruncVar_le_max (b x : ℝ) : |rowTruncVar b x| ≤ max b 0 := by
  by_cases h : |x| ≤ b
  · rw [rowTruncVar_of_le h]; exact h.trans (le_max_left b 0)
  · rw [rowTruncVar_of_gt (lt_of_not_ge h), abs_zero]; exact le_max_right b 0

/-- For every `b : ℝ`, `ProbabilityTheory.rowTruncVar b` is Borel measurable. -/
theorem measurable_rowTruncVar (b : ℝ) : Measurable (rowTruncVar b) := by
  rw [rowTruncVar_eq_indicator]
  exact measurable_id.indicator (isClosed_le continuous_abs continuous_const).measurableSet

/-- On a finite measure space, `ω ↦ rowTruncVar b (Y ω)` belongs to `Lᵖ` for every `p : ℝ≥0∞`
whenever `Y` is almost everywhere measurable. -/
theorem memLp_rowTruncVar {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsFiniteMeasure P₀]
    {Y : Ω₀ → ℝ} (hY : AEMeasurable Y P₀) (b : ℝ) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ rowTruncVar b (Y ω)) p P₀ :=
  MemLp.of_bound ((measurable_rowTruncVar b).comp_aemeasurable hY).aestronglyMeasurable
    (max b 0) (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using abs_rowTruncVar_le_max b _)

end RowTruncVar

/-! ### 2. Triangular-Array Weak Laws of Large Numbers -/

section TriangularWLLN

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

private lemma pairwise_indepFun_range_of_iIndepFun {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} {m : ℕ} {Y : ℕ → Ω₀ → ℝ}
    (hindep : iIndepFun ((Finset.range m).restrict Y) P₀)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    (Finset.range m : Set ℕ).Pairwise
      fun i j ↦ (fun ω ↦ φ (Y i ω)) ⟂ᵢ[P₀] (fun ω ↦ φ (Y j ω)) := by
  intro i hi j hj hij
  have hij_sub : (⟨i, hi⟩ : Finset.range m) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Subtype.val h)
  exact (hindep.indepFun hij_sub).comp hφ hφ

/-- **Durrett's triangular-array weak law of large numbers (`Measure.real` form)**:
for row-wise mutually independent random variables `X n j` (`j < k n`) on probability spaces
`(Ω n, P n)` and positive scales `b n`, if the truncation tail sums
`∑ j ∈ Finset.range (k n), (P n).real {ω | b n < |X n j ω|}` and normalized truncated second-moment
sums `(b n)⁻¹ ^ 2 * ∑ j ∈ Finset.range (k n), ∫ ω, rowTruncVar (b n) (X n j ω) ^ 2 ∂(P n)` both
tend to `0`, then `(∑ j ∈ Finset.range (k n), X n j - μ n) / b n → 0` in `(P n)`-probability, where
`μ n = ∑ j ∈ Finset.range (k n), ∫ ω, rowTruncVar (b n) (X n j ω) ∂(P n)`. -/
theorem tendsto_measureReal_abs_sum_sub_div_gt_of_rowTruncVar
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {k : ℕ → ℕ} {X : (n : ℕ) → ℕ → Ω n → ℝ} {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (hmeas : ∀ n, ∀ j < k n, AEMeasurable (X n j) (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (htail : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), (P n).real {ω | b n < |X n j ω|})
      atTop (𝓝 0))
    (hvar : Tendsto (fun n ↦ (b n)⁻¹ ^ 2 *
      ∑ j ∈ Finset.range (k n), ∫ ω, rowTruncVar (b n) (X n j ω) ^ 2 ∂(P n)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε < |((∑ j ∈ Finset.range (k n), X n j ω) -
        ∑ j ∈ Finset.range (k n), ∫ ω', rowTruncVar (b n) (X n j ω') ∂(P n)) / b n|})
        atTop (𝓝 0) := by
  intro ε hε
  let Y : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦ rowTruncVar (b n) (X n j ω)
  let μ : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, Y n j ω ∂(P n)
  let V : ℕ → ℝ := fun n ↦ (b n)⁻¹ ^ 2 * ∑ j ∈ Finset.range (k n), ∫ ω, Y n j ω ^ 2 ∂(P n)
  have hvar_scaled : Tendsto (fun n ↦ ε⁻¹ ^ 2 * V n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hvar.const_mul (ε⁻¹ ^ 2)
  have hbound : Tendsto (fun n ↦
      (∑ j ∈ Finset.range (k n), (P n).real {ω | b n < |X n j ω|}) + ε⁻¹ ^ 2 * V n)
      atTop (𝓝 0) := by
    simpa only [add_zero] using htail.add hvar_scaled
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hb] with n hbn
  let S : Ω n → ℝ := fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω
  let T : Ω n → ℝ := fun ω ↦ ∑ j ∈ Finset.range (k n), Y n j ω
  have hsub : {ω | ε < |(S ω - μ n) / b n|} ⊆
      (⋃ j ∈ Finset.range (k n), {ω | b n < |X n j ω|}) ∪ {ω | ε < |(T ω - μ n) / b n|} := by
    intro ω hω
    by_cases hex : ∃ j ∈ Finset.range (k n), b n < |X n j ω|
    · obtain ⟨j, hj, hgt⟩ := hex
      exact Or.inl (Set.mem_biUnion hj hgt)
    · refine Or.inr ?_
      have hST : S ω = T ω := Finset.sum_congr rfl fun j hj ↦ by
        have hle : |X n j ω| ≤ b n := not_lt.mp fun hgt ↦ hex ⟨j, hj, hgt⟩
        exact (rowTruncVar_of_le hle).symm
      change ε < |(T ω - μ n) / b n|
      rwa [← hST]
  have hY_mem : ∀ j ∈ Finset.range (k n), MemLp (Y n j) 2 (P n) := fun j hj ↦
    memLp_rowTruncVar (hmeas n j (Finset.mem_range.mp hj)) (b n) 2
  have hT_mem : MemLp T 2 (P n) := by
    convert memLp_finsetSum' (Finset.range (k n)) hY_mem using 1
    ext ω; simp [T]
  have hT_int : ∫ ω, T ω ∂(P n) = μ n := by
    simpa only [T, μ] using integral_finsetSum (Finset.range (k n)) fun j hj ↦
      (hY_mem j hj).integrable one_le_two
  have hT_var : Var[T; P n] ≤ ∑ j ∈ Finset.range (k n), ∫ ω, Y n j ω ^ 2 ∂(P n) := by
    have hsum_eq : T = ∑ j ∈ Finset.range (k n), Y n j := by ext ω; simp [T]
    rw [hsum_eq, IndepFun.variance_sum hY_mem
      (pairwise_indepFun_range_of_iIndepFun (hindep n) (measurable_rowTruncVar (b n)))]
    exact Finset.sum_le_sum fun j hj ↦
      variance_le_expectation_sq (hY_mem j hj).aestronglyMeasurable
  have hcheb : (P n).real {ω | ε < |(T ω - μ n) / b n|} ≤ ε⁻¹ ^ 2 * V n := by
    have hc_pos : 0 < ε * b n := mul_pos hε hbn
    have hsub_cheb :
        {ω | ε < |(T ω - μ n) / b n|} ⊆ {ω | ε * b n ≤ |T ω - ∫ ω', T ω' ∂(P n)|} := by
      intro ω hω
      change ε < |(T ω - μ n) / b n| at hω
      rw [← hT_int] at hω
      rw [abs_div, abs_of_pos hbn, lt_div_iff₀ hbn] at hω
      exact hω.le
    have hmeas_cheb := meas_ge_le_variance_div_sq hT_mem hc_pos
    have hreal_cheb : (P n).real {ω | ε * b n ≤ |T ω - ∫ ω', T ω' ∂(P n)|} ≤
        Var[T; P n] / (ε * b n) ^ 2 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_cheb
      rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at h1
      exact h1
    refine (measureReal_mono hsub_cheb).trans (hreal_cheb.trans ?_)
    have hdiv_le : Var[T; P n] / (ε * b n) ^ 2 ≤
        (∑ j ∈ Finset.range (k n), ∫ ω, Y n j ω ^ 2 ∂(P n)) / (ε * b n) ^ 2 :=
      div_le_div_of_nonneg_right hT_var (sq_nonneg _)
    refine hdiv_le.trans_eq ?_
    dsimp only [V]
    rw [mul_pow, inv_pow, inv_pow, ← mul_assoc, div_eq_mul_inv, mul_inv, mul_comm]
  calc (P n).real {ω | ε < |(S ω - μ n) / b n|}
      ≤ (P n).real ((⋃ j ∈ Finset.range (k n), {ω | b n < |X n j ω|}) ∪
          {ω | ε < |(T ω - μ n) / b n|}) := measureReal_mono hsub
    _ ≤ (P n).real (⋃ j ∈ Finset.range (k n), {ω | b n < |X n j ω|}) +
          (P n).real {ω | ε < |(T ω - μ n) / b n|} := measureReal_union_le _ _
    _ ≤ (∑ j ∈ Finset.range (k n), (P n).real {ω | b n < |X n j ω|}) + ε⁻¹ ^ 2 * V n :=
          add_le_add (measureReal_biUnion_finset_le (Finset.range (k n)) _) hcheb

/-- **Durrett's triangular-array weak law of large numbers (`ℝ≥0∞` measure form)**:
under the hypotheses of `ProbabilityTheory.tendsto_measureReal_abs_sum_sub_div_gt_of_rowTruncVar`,
`P n {ω | ε < |(∑ j ∈ Finset.range (k n), X n j ω - μ n) / b n|} → 0` for every `ε > 0`. -/
theorem tendsto_measure_abs_sum_sub_div_gt_of_rowTruncVar
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {k : ℕ → ℕ} {X : (n : ℕ) → ℕ → Ω n → ℝ} {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (hmeas : ∀ n, ∀ j < k n, AEMeasurable (X n j) (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (htail : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), (P n).real {ω | b n < |X n j ω|})
      atTop (𝓝 0))
    (hvar : Tendsto (fun n ↦ (b n)⁻¹ ^ 2 *
      ∑ j ∈ Finset.range (k n), ∫ ω, rowTruncVar (b n) (X n j ω) ^ 2 ∂(P n)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P n {ω | ε < |((∑ j ∈ Finset.range (k n), X n j ω) -
        ∑ j ∈ Finset.range (k n), ∫ ω', rowTruncVar (b n) (X n j ω') ∂(P n)) / b n|})
        atTop (𝓝 0) := fun ε hε ↦
  tendsto_measure_zero_iff_real.mpr
    (tendsto_measureReal_abs_sum_sub_div_gt_of_rowTruncVar hb hmeas hindep htail hvar ε hε)

private lemma tendsto_measure_sub_const_of_shift {P : (n : ℕ) → Measure (Ω n)}
    {Z : (n : ℕ) → Ω n → ℝ} {m : ℕ → ℝ} {L : ℝ} {l : Filter ℕ}
    (hZ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ε < |Z n ω - m n|}) l (𝓝 0))
    (hm : Tendsto m l (𝓝 L)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ε < |Z n ω - L|}) l (𝓝 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hZ (ε / 2) (half_pos hε))
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [(Metric.tendsto_nhds.mp hm) (ε / 2) (half_pos hε)] with n hn
  refine measure_mono fun ω (hω : ε < |Z n ω - L|) ↦ ?_
  change ε / 2 < |Z n ω - m n|
  rw [Real.dist_eq] at hn
  linarith [abs_sub_le (Z n ω) (m n) L]

/-- **Triangular-array weak law of large numbers with deterministic limit (`ℝ≥0∞` form)**:
if, in addition to the hypotheses of
`ProbabilityTheory.tendsto_measure_abs_sum_sub_div_gt_of_rowTruncVar`, the normalized truncated row
means `(∑ j ∈ Finset.range (k n), ∫ ω, rowTruncVar (b n) (X n j ω) ∂(P n)) / b n` converge to `L`,
then `(∑ j ∈ Finset.range (k n), X n j ω) / b n → L` in `(P n)`-probability. -/
theorem tendsto_measure_abs_sum_div_sub_gt_of_rowTruncVar
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {k : ℕ → ℕ} {X : (n : ℕ) → ℕ → Ω n → ℝ} {b : ℕ → ℝ} {L : ℝ}
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (hmeas : ∀ n, ∀ j < k n, AEMeasurable (X n j) (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (htail : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), (P n).real {ω | b n < |X n j ω|})
      atTop (𝓝 0))
    (hvar : Tendsto (fun n ↦ (b n)⁻¹ ^ 2 *
      ∑ j ∈ Finset.range (k n), ∫ ω, rowTruncVar (b n) (X n j ω) ^ 2 ∂(P n)) atTop (𝓝 0))
    (hmean : Tendsto (fun n ↦
      (∑ j ∈ Finset.range (k n), ∫ ω, rowTruncVar (b n) (X n j ω) ∂(P n)) / b n)
      atTop (𝓝 L)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P n {ω | ε < |(∑ j ∈ Finset.range (k n), X n j ω) / b n - L|})
        atTop (𝓝 0) := by
  have hbase := tendsto_measure_abs_sum_sub_div_gt_of_rowTruncVar hb hmeas hindep htail hvar
  have hrew : ∀ ε > 0, (fun n ↦ P n {ω | ε < |(∑ j ∈ Finset.range (k n), X n j ω) / b n -
        (∑ j ∈ Finset.range (k n), ∫ ω', rowTruncVar (b n) (X n j ω') ∂(P n)) / b n|}) =
      fun n ↦ P n {ω | ε < |((∑ j ∈ Finset.range (k n), X n j ω) -
        ∑ j ∈ Finset.range (k n), ∫ ω', rowTruncVar (b n) (X n j ω') ∂(P n)) / b n|} := by
    intro ε _; ext n; congr 1; ext ω; simp only [Set.mem_ofPred_eq, sub_div]
  exact tendsto_measure_sub_const_of_shift (fun ε hε ↦ hrew ε hε ▸ hbase ε hε) hmean

/-- **Triangular-array weak law of large numbers with deterministic limit (`Measure.real` form)**:
real-valued probability counterpart of
`ProbabilityTheory.tendsto_measure_abs_sum_div_sub_gt_of_rowTruncVar`. -/
theorem tendsto_measureReal_abs_sum_div_sub_gt_of_rowTruncVar
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {k : ℕ → ℕ} {X : (n : ℕ) → ℕ → Ω n → ℝ} {b : ℕ → ℝ} {L : ℝ}
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (hmeas : ∀ n, ∀ j < k n, AEMeasurable (X n j) (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (htail : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), (P n).real {ω | b n < |X n j ω|})
      atTop (𝓝 0))
    (hvar : Tendsto (fun n ↦ (b n)⁻¹ ^ 2 *
      ∑ j ∈ Finset.range (k n), ∫ ω, rowTruncVar (b n) (X n j ω) ^ 2 ∂(P n)) atTop (𝓝 0))
    (hmean : Tendsto (fun n ↦
      (∑ j ∈ Finset.range (k n), ∫ ω, rowTruncVar (b n) (X n j ω) ∂(P n)) / b n)
      atTop (𝓝 L)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε < |(∑ j ∈ Finset.range (k n), X n j ω) / b n - L|})
        atTop (𝓝 0) := fun ε hε ↦
  tendsto_measure_zero_iff_real.mp
    (tendsto_measure_abs_sum_div_sub_gt_of_rowTruncVar hb hmeas hindep htail hvar hmean ε hε)

private lemma row_identDistrib_rewrites {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {m : ℕ} {Y : ℕ → Ω₀ → ℝ} (c : ℝ)
    (hident : ∀ j < m, IdentDistrib (Y j) (Y 0) P₀ P₀) :
    (∑ j ∈ Finset.range m, P₀.real {ω | c < |Y j ω|} =
        (m : ℝ) * P₀.real {ω | c < |Y 0 ω|}) ∧
      (∑ j ∈ Finset.range m, ∫ ω, rowTruncVar c (Y j ω) ^ 2 ∂P₀ =
        (m : ℝ) * ∫ ω, rowTruncVar c (Y 0 ω) ^ 2 ∂P₀) ∧
      (∑ j ∈ Finset.range m, ∫ ω, rowTruncVar c (Y j ω) ∂P₀ =
        (m : ℝ) * ∫ ω, rowTruncVar c (Y 0 ω) ∂P₀) := by
  have hS : MeasurableSet {x : ℝ | c < |x|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  refine ⟨?_, ?_, ?_⟩
  · have hterm : ∀ j ∈ Finset.range m, P₀.real {ω | c < |Y j ω|} = P₀.real {ω | c < |Y 0 ω|} :=
      fun j hj ↦ by
        have hid := hident j (Finset.mem_range.mp hj)
        simp only [Measure.real]
        congr 1
        rw [show {ω | c < |Y j ω|} = Y j ⁻¹' {x : ℝ | c < |x|} by rfl,
          show {ω | c < |Y 0 ω|} = Y 0 ⁻¹' {x : ℝ | c < |x|} by rfl,
          ← Measure.map_apply_of_aemeasurable hid.aemeasurable_fst hS,
          ← Measure.map_apply_of_aemeasurable hid.aemeasurable_snd hS, hid.map_eq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · have hterm : ∀ j ∈ Finset.range m,
        ∫ ω, rowTruncVar c (Y j ω) ^ 2 ∂P₀ = ∫ ω, rowTruncVar c (Y 0 ω) ^ 2 ∂P₀ := fun j hj ↦
      ((hident j (Finset.mem_range.mp hj)).comp
        ((measurable_rowTruncVar c).pow_const 2)).integral_eq
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · have hterm : ∀ j ∈ Finset.range m,
        ∫ ω, rowTruncVar c (Y j ω) ∂P₀ = ∫ ω, rowTruncVar c (Y 0 ω) ∂P₀ := fun j hj ↦
      ((hident j (Finset.mem_range.mp hj)).comp (measurable_rowTruncVar c)).integral_eq
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Identically distributed row triangular-array weak law of large numbers**:
when the active entries `X n j` (`j < k n`) in each row are mutually independent and identically
distributed with `X n 0`, `(k n : ℝ) * (P n).real {ω | b n < |X n 0 ω|} → 0`, and
`(k n : ℝ) * (b n)⁻¹ ^ 2 * ∫ ω, rowTruncVar (b n) (X n 0 ω) ^ 2 ∂(P n) → 0`, the centered
normalized sum
`(∑ j ∈ Finset.range (k n), X n j - (k n : ℝ) * ∫ rowTruncVar (b n) (X n 0)) / b n`
converges to `0` in `(P n)`-probability. -/
theorem tendsto_measure_abs_sum_sub_div_gt_of_identDistrib
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {k : ℕ → ℕ} {X : (n : ℕ) → ℕ → Ω n → ℝ} {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hident : ∀ n, ∀ j < k n, IdentDistrib (X n j) (X n 0) (P n) (P n))
    (htail : Tendsto (fun n ↦ (k n : ℝ) * (P n).real {ω | b n < |X n 0 ω|}) atTop (𝓝 0))
    (hvar : Tendsto (fun n ↦ (k n : ℝ) * (b n)⁻¹ ^ 2 *
      ∫ ω, rowTruncVar (b n) (X n 0 ω) ^ 2 ∂(P n)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P n {ω | ε < |((∑ j ∈ Finset.range (k n), X n j ω) -
        (k n : ℝ) * ∫ ω', rowTruncVar (b n) (X n 0 ω') ∂(P n)) / b n|}) atTop (𝓝 0) := by
  have hmeas : ∀ n, ∀ j < k n, AEMeasurable (X n j) (P n) :=
    fun n j hj ↦ (hident n j hj).aemeasurable_fst
  have hrew := fun n ↦ row_identDistrib_rewrites (b n) (hident n)
  have htail' : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), (P n).real {ω | b n < |X n j ω|})
      atTop (𝓝 0) := htail.congr fun n ↦ (hrew n).1.symm
  have hvar' : Tendsto (fun n ↦ (b n)⁻¹ ^ 2 *
      ∑ j ∈ Finset.range (k n), ∫ ω, rowTruncVar (b n) (X n j ω) ^ 2 ∂(P n)) atTop (𝓝 0) :=
    hvar.congr fun n ↦ by rw [(hrew n).2.1]; ring
  have hbase := tendsto_measure_abs_sum_sub_div_gt_of_rowTruncVar hb hmeas hindep htail' hvar'
  intro ε hε
  refine (hbase ε hε).congr fun n ↦ ?_
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, (hrew n).2.2]

/-- **Identically distributed row weak law of large numbers with deterministic limit**:
when `(k n : ℝ) * (∫ ω, rowTruncVar (b n) (X n 0 ω) ∂(P n)) / b n → L` under the hypotheses of
`ProbabilityTheory.tendsto_measure_abs_sum_sub_div_gt_of_identDistrib`,
`(∑ j ∈ Finset.range (k n), X n j ω) / b n → L` in `(P n)`-probability. -/
theorem tendsto_measure_abs_sum_div_sub_gt_of_identDistrib
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {k : ℕ → ℕ} {X : (n : ℕ) → ℕ → Ω n → ℝ} {b : ℕ → ℝ} {L : ℝ}
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hident : ∀ n, ∀ j < k n, IdentDistrib (X n j) (X n 0) (P n) (P n))
    (htail : Tendsto (fun n ↦ (k n : ℝ) * (P n).real {ω | b n < |X n 0 ω|}) atTop (𝓝 0))
    (hvar : Tendsto (fun n ↦ (k n : ℝ) * (b n)⁻¹ ^ 2 *
      ∫ ω, rowTruncVar (b n) (X n 0 ω) ^ 2 ∂(P n)) atTop (𝓝 0))
    (hmean : Tendsto (fun n ↦
      ((k n : ℝ) * ∫ ω, rowTruncVar (b n) (X n 0 ω) ∂(P n)) / b n) atTop (𝓝 L)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P n {ω | ε < |(∑ j ∈ Finset.range (k n), X n j ω) / b n - L|})
        atTop (𝓝 0) := by
  have hbase := tendsto_measure_abs_sum_sub_div_gt_of_identDistrib hb hindep hident htail hvar
  have hrew : ∀ ε > 0, (fun n ↦ P n {ω | ε < |(∑ j ∈ Finset.range (k n), X n j ω) / b n -
        ((k n : ℝ) * ∫ ω', rowTruncVar (b n) (X n 0 ω') ∂(P n)) / b n|}) =
      fun n ↦ P n {ω | ε < |((∑ j ∈ Finset.range (k n), X n j ω) -
        (k n : ℝ) * ∫ ω', rowTruncVar (b n) (X n 0 ω') ∂(P n)) / b n|} := by
    intro ε _; ext n; congr 1; ext ω; simp only [Set.mem_ofPred_eq, sub_div]
  exact tendsto_measure_sub_const_of_shift (fun ε hε ↦ hrew ε hε ▸ hbase ε hε) hmean

/-- **Square-integrable Chebyshev triangular-array weak law of large numbers
(pairwise independent)**:
if active entries `X n j` (`j < k n`) belong to `L²(P n)` and are pairwise independent within each
row, `0 < b n` eventually, and `∑ j ∈ Finset.range (k n), Var[X n j; P n] / b n ^ 2 → 0`, then
`(∑ j ∈ Finset.range (k n), X n j - ∑ j ∈ Finset.range (k n), ∫ X n j) / b n → 0` in
`(P n)`-probability. -/
theorem tendsto_measure_abs_sum_sub_integral_div_gt_of_pairwise
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {k : ℕ → ℕ} {X : (n : ℕ) → ℕ → Ω n → ℝ} {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (hmem : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n))
    (hpair : ∀ n, (Finset.range (k n) : Set ℕ).Pairwise fun i j ↦ X n i ⟂ᵢ[P n] X n j)
    (hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), Var[X n j; P n] / b n ^ 2)
      atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P n {ω | ε < |((∑ j ∈ Finset.range (k n), X n j ω) -
        ∑ j ∈ Finset.range (k n), ∫ ω', X n j ω' ∂(P n)) / b n|}) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_measure_zero_iff_real.mpr ?_
  have hvar_scaled : Tendsto (fun n ↦ ε⁻¹ ^ 2 *
      ∑ j ∈ Finset.range (k n), Var[X n j; P n] / b n ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero] using hvar.const_mul (ε⁻¹ ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvar_scaled
    (.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hb] with n hbn
  let S : Ω n → ℝ := fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω
  have hX_mem : ∀ j ∈ Finset.range (k n), MemLp (X n j) 2 (P n) :=
    fun j hj ↦ hmem n j (Finset.mem_range.mp hj)
  have hS_mem : MemLp S 2 (P n) := by
    convert memLp_finsetSum' (Finset.range (k n)) hX_mem using 1
    ext ω; simp [S]
  have hS_int : ∫ ω, S ω ∂(P n) = ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ∂(P n) := by
    simpa only [S] using integral_finsetSum (Finset.range (k n)) fun j hj ↦
      (hX_mem j hj).integrable one_le_two
  have hS_var : Var[S; P n] = ∑ j ∈ Finset.range (k n), Var[X n j; P n] := by
    have hsum_eq : S = ∑ j ∈ Finset.range (k n), X n j := by ext ω; simp [S]
    rw [hsum_eq, IndepFun.variance_sum hX_mem (hpair n)]
  have hc_pos : 0 < ε * b n := mul_pos hε hbn
  have hsub : {ω | ε < |(S ω - ∑ j ∈ Finset.range (k n), ∫ ω', X n j ω' ∂(P n)) / b n|} ⊆
      {ω | ε * b n ≤ |S ω - ∫ ω', S ω' ∂(P n)|} := by
    intro ω hω
    change ε < |(S ω - ∑ j ∈ Finset.range (k n), ∫ ω', X n j ω' ∂(P n)) / b n| at hω
    rw [← hS_int] at hω
    rw [abs_div, abs_of_pos hbn, lt_div_iff₀ hbn] at hω
    exact hω.le
  have hreal_cheb : (P n).real {ω | ε * b n ≤ |S ω - ∫ ω', S ω' ∂(P n)|} ≤
      Var[S; P n] / (ε * b n) ^ 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hS_mem hc_pos)
    rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at h1
  refine (measureReal_mono hsub).trans (hreal_cheb.trans_eq ?_)
  rw [hS_var, ← Finset.sum_div]
  simp only [inv_pow, div_eq_mul_inv, mul_pow, mul_inv]
  ring

/-- **Square-integrable Chebyshev triangular-array weak law of large numbers (mutually independent,
`ℝ≥0∞` form)**:
mutually independent specialization of
`ProbabilityTheory.tendsto_measure_abs_sum_sub_integral_div_gt_of_pairwise`. -/
theorem tendsto_measure_abs_sum_sub_integral_div_gt_of_variance
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {k : ℕ → ℕ} {X : (n : ℕ) → ℕ → Ω n → ℝ} {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (hmem : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), Var[X n j; P n] / b n ^ 2)
      atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P n {ω | ε < |((∑ j ∈ Finset.range (k n), X n j ω) -
        ∑ j ∈ Finset.range (k n), ∫ ω', X n j ω' ∂(P n)) / b n|}) atTop (𝓝 0) :=
  tendsto_measure_abs_sum_sub_integral_div_gt_of_pairwise hb hmem
    (fun n ↦ pairwise_indepFun_range_of_iIndepFun (hindep n) measurable_id) hvar

/-- **Square-integrable Chebyshev triangular-array weak law of large numbers
(`Measure.real` form)**:
real-valued probability counterpart of
`ProbabilityTheory.tendsto_measure_abs_sum_sub_integral_div_gt_of_variance`. -/
theorem tendsto_measureReal_abs_sum_sub_integral_div_gt_of_variance
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {k : ℕ → ℕ} {X : (n : ℕ) → ℕ → Ω n → ℝ} {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (hmem : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), Var[X n j; P n] / b n ^ 2)
      atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε < |((∑ j ∈ Finset.range (k n), X n j ω) -
        ∑ j ∈ Finset.range (k n), ∫ ω', X n j ω' ∂(P n)) / b n|}) atTop (𝓝 0) := fun ε hε ↦
  tendsto_measure_zero_iff_real.mp
    (tendsto_measure_abs_sum_sub_integral_div_gt_of_variance hb hmem hindep hvar ε hε)

/-- **Square-integrable Chebyshev array weak law with deterministic limit**:
under the hypotheses of
`ProbabilityTheory.tendsto_measure_abs_sum_sub_integral_div_gt_of_variance`,
if `(∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ∂(P n)) / b n → L`, then
`(∑ j ∈ Finset.range (k n), X n j ω) / b n → L` in `(P n)`-probability. -/
theorem tendsto_measure_abs_sum_div_sub_gt_of_variance
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {k : ℕ → ℕ} {X : (n : ℕ) → ℕ → Ω n → ℝ} {b : ℕ → ℝ} {L : ℝ}
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (hmem : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), Var[X n j; P n] / b n ^ 2)
      atTop (𝓝 0))
    (hmean : Tendsto (fun n ↦ (∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ∂(P n)) / b n)
      atTop (𝓝 L)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P n {ω | ε < |(∑ j ∈ Finset.range (k n), X n j ω) / b n - L|})
        atTop (𝓝 0) := by
  have hbase := tendsto_measure_abs_sum_sub_integral_div_gt_of_variance hb hmem hindep hvar
  have hrew : ∀ ε > 0, (fun n ↦ P n {ω | ε < |(∑ j ∈ Finset.range (k n), X n j ω) / b n -
        (∑ j ∈ Finset.range (k n), ∫ ω', X n j ω' ∂(P n)) / b n|}) =
      fun n ↦ P n {ω | ε < |((∑ j ∈ Finset.range (k n), X n j ω) -
        ∑ j ∈ Finset.range (k n), ∫ ω', X n j ω' ∂(P n)) / b n|} := by
    intro ε _; ext n; congr 1; ext ω; simp only [Set.mem_ofPred_eq, sub_div]
  exact tendsto_measure_sub_const_of_shift (fun ε hε ↦ hrew ε hε ▸ hbase ε hε) hmean

end TriangularWLLN

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma iIndepFun_range_pi {ρ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ρ n)] (n : ℕ) :
    iIndepFun ((Finset.range (n + 1)).restrict
      (fun j (ω : Fin (n + 1) → ℝ) ↦ ω ⟨j % (n + 1), Nat.mod_lt j (Nat.succ_pos n)⟩))
      (Measure.pi fun _ : Fin (n + 1) ↦ ρ n) := by
  let e : Finset.range (n + 1) → Fin (n + 1) := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
  have he_inj : Function.Injective e := fun _ _ hab ↦ Subtype.ext (congrArg Fin.val hab)
  have he_eq : ((Finset.range (n + 1)).restrict
      (fun j (ω : Fin (n + 1) → ℝ) ↦ ω ⟨j % (n + 1), Nat.mod_lt j (Nat.succ_pos n)⟩)) =
      fun j ω ↦ ω (e j) := by
    funext ⟨j, hj⟩ ω
    simp only [Finset.restrict_def, e]
    congr 1; ext; exact Nat.mod_eq_of_lt (Finset.mem_range.mp hj)
  rw [he_eq]
  exact (iIndepFun_pi (μ := fun _ : Fin (n + 1) ↦ ρ n) (X := fun _ (x : ℝ) ↦ x)
    fun _ ↦ aemeasurable_id).precomp he_inj

private lemma identDistrib_range_pi {ρ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ρ n)]
    (n j : ℕ) :
    IdentDistrib (fun ω : Fin (n + 1) → ℝ ↦ ω ⟨j % (n + 1), Nat.mod_lt j (Nat.succ_pos n)⟩)
      (fun ω : Fin (n + 1) → ℝ ↦ ω ⟨0 % (n + 1), Nat.mod_lt 0 (Nat.succ_pos n)⟩)
      (Measure.pi fun _ : Fin (n + 1) ↦ ρ n) (Measure.pi fun _ : Fin (n + 1) ↦ ρ n) := by
  let i₁ : Fin (n + 1) := ⟨j % (n + 1), Nat.mod_lt j (Nat.succ_pos n)⟩
  let i₀ : Fin (n + 1) := ⟨0 % (n + 1), Nat.mod_lt 0 (Nat.succ_pos n)⟩
  refine ⟨(measurable_pi_apply i₁).aemeasurable, (measurable_pi_apply i₀).aemeasurable, ?_⟩
  rw [(measurePreserving_eval (fun _ : Fin (n + 1) ↦ ρ n) i₁).map_eq,
    (measurePreserving_eval (fun _ : Fin (n + 1) ↦ ρ n) i₀).map_eq]

private lemma isProbabilityMeasure_smul_add_dirac {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ≥0} (hp : p ≤ 1) (a : ℝ) :
    IsProbabilityMeasure ((1 - p) • μ + p • Measure.dirac a) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add, tsub_add_cancel_of_le hp]; rfl

private lemma isProbabilityMeasure_three_point {q : ℝ≥0} (hq : q ≤ 1) (a b : ℝ) :
    IsProbabilityMeasure
      ((1 - q) • Measure.dirac 0 + (q / 2) • Measure.dirac a + (q / 2) • Measure.dirac b) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add, ← ENNReal.coe_add, add_assoc, add_halves, tsub_add_cancel_of_le hq]; rfl

private lemma measurableSet_abs_gt (c : ℝ) : MeasurableSet {x : ℝ | c < |x|} :=
  (isOpen_lt continuous_const continuous_abs).measurableSet

private lemma integral_three_point_zero {q : ℝ≥0} {a : ℝ} {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hfa : f a = 0) (hfna : f (-a) = 0) :
    ∫ x, f x ∂((1 - q) • Measure.dirac 0 + (q / 2) • Measure.dirac a +
      (q / 2) • Measure.dirac (-a)) = 0 := by
  have h0 : Integrable f ((1 - q) • Measure.dirac 0) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top
  have h1 : Integrable f ((q / 2) • Measure.dirac a) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top
  have h2 : Integrable f ((q / 2) • Measure.dirac (-a)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure (h0.add_measure h1) h2, integral_add_measure h0 h1,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_dirac, integral_dirac, integral_dirac, hf0, hfa, hfna]
  simp

private lemma integral_rademacher_add_dirac {p : ℝ≥0} {a : ℝ} (f : ℝ → ℝ) :
    ∫ x, f x ∂((1 - p) • TauCeti.Probability.rademacherMeasure + p • Measure.dirac a) =
      ((1 - p : ℝ≥0) : ℝ) * ((1 / 2 : ℝ) * f (-1) + (1 / 2 : ℝ) * f 1) + (p : ℝ) * f a := by
  have hrad_int : Integrable f ((1 - p) • TauCeti.Probability.rademacherMeasure) :=
    (TauCeti.Probability.integrable_rademacherMeasure _).smul_measure ENNReal.coe_ne_top
  have hdir_int : Integrable f (p • Measure.dirac a) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure hrad_int hdir_int, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, TauCeti.Probability.integral_rademacherMeasure, integral_dirac]
  simp [NNReal.smul_def]; ring

private lemma tendsto_inv_add_one_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- **Non-vacuity witness for Durrett's triangular-array weak law of large numbers**:
on `Fin (n + 1) → ℝ` equipped with product laws whose coordinate marginal assigns mass
`1 - (n + 2)⁻²` to the Rademacher law and mass `(n + 2)⁻²` to a heavy-tailed spike `2 ^ (n + 2)`,
the truncation tail probability is strictly positive for every `n`, yet all hypotheses of
`ProbabilityTheory.tendsto_measure_abs_sum_div_sub_gt_of_identDistrib` hold with `b n = n + 1` and
`(∑ j ∈ Finset.range (n + 1), X n j ω) / (n + 1) → 0` in probability. -/
theorem exists_triangular_wlln_witness :
    (∀ n : ℕ, Nontrivial (Fin (n + 1) → ℝ)) ∧
      ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
        (P : (n : ℕ) → Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
        (k : ℕ → ℕ) (X : (n : ℕ) → ℕ → Ω n → ℝ) (b : ℕ → ℝ),
        (∀ n, 0 < k n) ∧ (∀ n, 0 < b n) ∧
        (∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n)) ∧
        (∀ n, ∀ j < k n, IdentDistrib (X n j) (X n 0) (P n) (P n)) ∧
        (∀ n, 0 < (P n).real {ω | b n < |X n 0 ω|}) ∧
        Tendsto (fun n ↦ (k n : ℝ) * (P n).real {ω | b n < |X n 0 ω|}) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (k n : ℝ) * (b n)⁻¹ ^ 2 *
          ∫ ω, rowTruncVar (b n) (X n 0 ω) ^ 2 ∂(P n)) atTop (𝓝 0) ∧
        (∀ ε : ℝ, 0 < ε →
          Tendsto (fun n ↦ P n {ω | ε < |(∑ j ∈ Finset.range (k n), X n j ω) / b n|})
            atTop (𝓝 0)) := by
  let p : ℕ → ℝ≥0 := fun n ↦ ⟨1 / ((n : ℝ) + 2) ^ 2, by positivity⟩
  have hp_le : ∀ n, p n ≤ 1 := fun n ↦ by
    change 1 / ((n : ℝ) + 2) ^ 2 ≤ 1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  let ρ : ℕ → Measure ℝ := fun n ↦
    (1 - p n) • TauCeti.Probability.rademacherMeasure + p n • Measure.dirac ((2 : ℝ) ^ (n + 2))
  have hρ_prob : ∀ n, IsProbabilityMeasure (ρ n) :=
    fun n ↦ isProbabilityMeasure_smul_add_dirac (hp_le n) _
  let Ω : ℕ → Type := fun n ↦ Fin (n + 1) → ℝ
  let P : (n : ℕ) → Measure (Ω n) := fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ ρ n
  have hP_prob : ∀ n, IsProbabilityMeasure (P n) := fun _ ↦ inferInstance
  let k : ℕ → ℕ := fun n ↦ n + 1
  let X : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦
    ω ⟨j % (n + 1), Nat.mod_lt j (Nat.succ_pos n)⟩
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hpow_gt : ∀ n : ℕ, b n < (2 : ℝ) ^ (n + 2) := fun n ↦ by
    have hnat : n + 1 < 2 ^ (n + 2) := by
      have h2 := Nat.lt_two_pow_self (n := n + 2)
      omega
    simpa [b] using (Nat.cast_lt (α := ℝ)).mpr hnat
  have hcoord : ∀ n : ℕ, MeasurePreserving (X n 0) (P n) (ρ n) := fun n ↦
    measurePreserving_eval (fun _ : Fin (n + 1) ↦ ρ n) ⟨0 % (n + 1), Nat.mod_lt 0 (Nat.succ_pos n)⟩
  have hrad_null : ∀ n : ℕ, TauCeti.Probability.rademacherMeasure {x : ℝ | b n < |x|} = 0 :=
    fun n ↦ by
      rw [TauCeti.Probability.rademacherMeasure_eq, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (measurableSet_abs_gt (b n)),
        Measure.dirac_apply' _ (measurableSet_abs_gt (b n))]
      have h1 : (-1 : ℝ) ∉ {x : ℝ | b n < |x|} := by
        change ¬ b n < |(-1 : ℝ)|; norm_num [b]
      have h2 : (1 : ℝ) ∉ {x : ℝ | b n < |x|} := by
        change ¬ b n < |(1 : ℝ)|; norm_num [b]
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have htail_val : ∀ n : ℕ, (P n).real {ω | b n < |X n 0 ω|} = 1 / ((n : ℝ) + 2) ^ 2 := fun n ↦ by
    have hpre : {ω | b n < |X n 0 ω|} = X n 0 ⁻¹' {x : ℝ | b n < |x|} := rfl
    rw [Measure.real, hpre, ← Measure.map_apply_of_aemeasurable (hcoord n).aemeasurable
      (measurableSet_abs_gt (b n)), (hcoord n).map_eq]
    dsimp only [ρ]
    have hmem : (2 : ℝ) ^ (n + 2) ∈ {x : ℝ | b n < |x|} := by
      change b n < |(2 : ℝ) ^ (n + 2)|; rw [abs_of_pos (by positivity)]; exact hpow_gt n
    rw [add_apply, smul_apply, smul_apply, hrad_null n, smul_zero, zero_add,
      Measure.dirac_apply' _ (measurableSet_abs_gt (b n)), Set.indicator_of_mem hmem,
      Pi.one_apply, ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.coe_toReal]
    rfl
  have htail_pos : ∀ n, 0 < (P n).real {ω | b n < |X n 0 ω|} := fun n ↦ by
    rw [htail_val n]; positivity
  have htail_lim : Tendsto (fun n ↦ (k n : ℝ) * (P n).real {ω | b n < |X n 0 ω|}) atTop (𝓝 0) := by
    have hrew : (fun n : ℕ ↦ (k n : ℝ) * (P n).real {ω | b n < |X n 0 ω|}) =
        fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2) ^ 2 := funext fun n ↦ by
      rw [htail_val n]; dsimp [k]; push_cast; ring
    rw [hrew]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_inv_add_one_zero
      (fun _ ↦ by positivity) fun n ↦ ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [div_le_iff₀ (sq_pos_of_pos h2), inv_eq_one_div, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ h1]
    nlinarith
  have htrunc_mean : ∀ n, ∫ ω, rowTruncVar (b n) (X n 0 ω) ∂(P n) = 0 := fun n ↦ by
    rw [← integral_map (hcoord n).aemeasurable (measurable_rowTruncVar (b n)).aestronglyMeasurable,
      (hcoord n).map_eq]
    dsimp only [ρ]
    rw [integral_rademacher_add_dirac, rowTruncVar_of_le (by norm_num [b]),
      rowTruncVar_of_le (by norm_num [b]),
      rowTruncVar_of_gt (by rw [abs_of_pos (by positivity)]; exact hpow_gt n)]
    ring
  have htrunc_sq_le : ∀ n, ∫ ω, rowTruncVar (b n) (X n 0 ω) ^ 2 ∂(P n) ≤ 1 := fun n ↦ by
    rw [← integral_map (hcoord n).aemeasurable
        ((measurable_rowTruncVar (b n)).pow_const 2).aestronglyMeasurable, (hcoord n).map_eq]
    dsimp only [ρ]
    rw [integral_rademacher_add_dirac, rowTruncVar_of_le (by norm_num [b]),
      rowTruncVar_of_le (by norm_num [b]),
      rowTruncVar_of_gt (by rw [abs_of_pos (by positivity)]; exact hpow_gt n)]
    have hsub1 : ((1 - p n : ℝ≥0) : ℝ) ≤ 1 := NNReal.coe_le_one.mpr tsub_le_self
    linarith
  have hvar_lim : Tendsto (fun n ↦ (k n : ℝ) * (b n)⁻¹ ^ 2 *
      ∫ ω, rowTruncVar (b n) (X n 0 ω) ^ 2 ∂(P n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_inv_add_one_zero
      (fun n ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)) fun n ↦ ?_
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc (k n : ℝ) * (b n)⁻¹ ^ 2 * ∫ ω, rowTruncVar (b n) (X n 0 ω) ^ 2 ∂(P n)
        ≤ (k n : ℝ) * (b n)⁻¹ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (htrunc_sq_le n) (by positivity)
      _ = ((n : ℝ) + 1)⁻¹ := by dsimp [k, b]; push_cast; field_simp [h1.ne']
  have hmean_lim : Tendsto (fun n ↦
      ((k n : ℝ) * ∫ ω, rowTruncVar (b n) (X n 0 ω) ∂(P n)) / b n) atTop (𝓝 0) := by
    simp_rw [htrunc_mean, mul_zero, zero_div]
    exact tendsto_const_nhds
  have hwlln := tendsto_measure_abs_sum_div_sub_gt_of_identDistrib (Ω := Ω) (P := P)
    (.of_forall fun n ↦ by positivity) (fun n ↦ iIndepFun_range_pi n)
    (fun n j _ ↦ identDistrib_range_pi n j) htail_lim hvar_lim hmean_lim
  refine ⟨fun _ ↦ Function.nontrivial, Ω, fun _ ↦ inferInstance, P, hP_prob, k, X, b,
    fun _ ↦ Nat.succ_pos _, fun _ ↦ by positivity, fun n ↦ iIndepFun_range_pi n,
    fun n j _ ↦ identDistrib_range_pi n j, htail_pos, htail_lim, hvar_lim, fun ε hε ↦ ?_⟩
  simpa only [sub_zero] using hwlln ε hε

/-- **Sharpness counterexample for Durrett's triangular-array weak law**:
when row-wise independence, identical row distributions, positive scales `b n = n + 1`, vanishing
normalized truncated second moments (`= 0`), and vanishing normalized truncated means (`= 0`) all
hold, but the truncation tail sum fails to converge to `0` (staying equal to `1 / 2`), the
normalized partial sums `(∑ j ∈ Finset.range (n + 1), X n j ω) / (n + 1)` keep exceedance
probability at least `1 / 4` at threshold `ε = 1` and fail to converge to `0` in probability. -/
theorem exists_triangular_wlln_tail_sharpness_counterexample :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (P : (n : ℕ) → Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (k : ℕ → ℕ) (X : (n : ℕ) → ℕ → Ω n → ℝ) (b : ℕ → ℝ),
      (∀ n, 0 < k n) ∧ (∀ n, 0 < b n) ∧
      (∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n)) ∧
      (∀ n, ∀ j < k n, IdentDistrib (X n j) (X n 0) (P n) (P n)) ∧
      Tendsto (fun n ↦ (b n)⁻¹ ^ 2 *
        ∑ j ∈ Finset.range (k n), ∫ ω, rowTruncVar (b n) (X n j ω) ^ 2 ∂(P n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦
        (∑ j ∈ Finset.range (k n), ∫ ω, rowTruncVar (b n) (X n j ω) ∂(P n)) / b n)
        atTop (𝓝 0) ∧
      (∀ n, ∑ j ∈ Finset.range (k n), (P n).real {ω | b n < |X n j ω|} = 1 / 2) ∧
      (∀ n, (1 / 4 : ℝ≥0∞) ≤ P n {ω | 1 < |(∑ j ∈ Finset.range (k n), X n j ω) / b n|}) ∧
      ¬ Tendsto (fun n ↦ P n {ω | 1 < |(∑ j ∈ Finset.range (k n), X n j ω) / b n|})
        atTop (𝓝 0) := by
  let q : ℕ → ℝ≥0 := fun n ↦ ⟨1 / (2 * ((n : ℝ) + 1)), by positivity⟩
  have hq_val : ∀ n, (q n : ℝ) = 1 / (2 * ((n : ℝ) + 1)) := fun _ ↦ rfl
  have hq_le_one : ∀ n, q n ≤ 1 := fun n ↦ by
    change 1 / (2 * ((n : ℝ) + 1)) ≤ 1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  let a : ℕ → ℝ := fun n ↦ 2 * ((n : ℝ) + 1)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp [a]; positivity
  let ν : ℕ → Measure ℝ := fun n ↦
    (1 - q n) • Measure.dirac 0 + (q n / 2) • Measure.dirac (a n) +
      (q n / 2) • Measure.dirac (-(a n))
  have hν_prob : ∀ n, IsProbabilityMeasure (ν n) :=
    fun n ↦ isProbabilityMeasure_three_point (hq_le_one n) (a n) (-(a n))
  let Ω : ℕ → Type := fun n ↦ Fin (n + 1) → ℝ
  let P : (n : ℕ) → Measure (Ω n) := fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ ν n
  have hP_prob : ∀ n, IsProbabilityMeasure (P n) := fun _ ↦ inferInstance
  let k : ℕ → ℕ := fun n ↦ n + 1
  let X : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦
    ω ⟨j % (n + 1), Nat.mod_lt j (Nat.succ_pos n)⟩
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have ha_gt : ∀ n, b n < a n := fun n ↦ by dsimp [a, b]; linarith
  have hcoord : ∀ n j, j < k n → MeasurePreserving (X n j) (P n) (ν n) := fun n j _ ↦
    measurePreserving_eval (fun _ : Fin (n + 1) ↦ ν n) ⟨j % (n + 1), Nat.mod_lt j (Nat.succ_pos n)⟩
  have htrunc_int : ∀ n j, j < k n → ∫ ω, rowTruncVar (b n) (X n j ω) ∂(P n) = 0 :=
    fun n j hj ↦ by
      rw [← integral_map (hcoord n j hj).aemeasurable
          (measurable_rowTruncVar (b n)).aestronglyMeasurable, (hcoord n j hj).map_eq]
      exact integral_three_point_zero (rowTruncVar_zero _)
        (rowTruncVar_of_gt (by rw [abs_of_pos (ha_pos n)]; exact ha_gt n))
        (rowTruncVar_of_gt (by rw [abs_neg, abs_of_pos (ha_pos n)]; exact ha_gt n))
  have htrunc_sq : ∀ n j, j < k n → ∫ ω, rowTruncVar (b n) (X n j ω) ^ 2 ∂(P n) = 0 :=
    fun n j hj ↦ by
      rw [← integral_map (hcoord n j hj).aemeasurable
          ((measurable_rowTruncVar (b n)).pow_const 2).aestronglyMeasurable,
        (hcoord n j hj).map_eq]
      refine integral_three_point_zero (by simp) ?_ ?_
      · rw [rowTruncVar_of_gt (by rw [abs_of_pos (ha_pos n)]; exact ha_gt n), zero_pow two_ne_zero]
      · rw [rowTruncVar_of_gt (by rw [abs_neg, abs_of_pos (ha_pos n)]; exact ha_gt n),
          zero_pow two_ne_zero]
  have hvar_zero : Tendsto (fun n ↦ (b n)⁻¹ ^ 2 *
      ∑ j ∈ Finset.range (k n), ∫ ω, rowTruncVar (b n) (X n j ω) ^ 2 ∂(P n)) atTop (𝓝 0) := by
    have hrew : (fun n ↦ (b n)⁻¹ ^ 2 *
        ∑ j ∈ Finset.range (k n), ∫ ω, rowTruncVar (b n) (X n j ω) ^ 2 ∂(P n)) = fun _ ↦ 0 :=
      funext fun n ↦ by
        rw [Finset.sum_eq_zero fun j hj ↦ htrunc_sq n j (Finset.mem_range.mp hj), mul_zero]
    rw [hrew]; exact tendsto_const_nhds
  have hmean_zero : Tendsto (fun n ↦
      (∑ j ∈ Finset.range (k n), ∫ ω, rowTruncVar (b n) (X n j ω) ∂(P n)) / b n)
      atTop (𝓝 0) := by
    have hrew : (fun n ↦
        (∑ j ∈ Finset.range (k n), ∫ ω, rowTruncVar (b n) (X n j ω) ∂(P n)) / b n) = fun _ ↦ 0 :=
      funext fun n ↦ by
        rw [Finset.sum_eq_zero fun j hj ↦ htrunc_int n j (Finset.mem_range.mp hj), zero_div]
    rw [hrew]; exact tendsto_const_nhds
  have htail_half : ∀ n, ∑ j ∈ Finset.range (k n), (P n).real {ω | b n < |X n j ω|} = 1 / 2 :=
    fun n ↦ by
      have hterm : ∀ j ∈ Finset.range (k n),
          (P n).real {ω | b n < |X n j ω|} = (q n : ℝ) := fun j hj ↦ by
        have hmp := hcoord n j (Finset.mem_range.mp hj)
        have hpre : {ω | b n < |X n j ω|} = X n j ⁻¹' {x : ℝ | b n < |x|} := rfl
        rw [Measure.real, hpre, ← Measure.map_apply_of_aemeasurable hmp.aemeasurable
          (measurableSet_abs_gt (b n)), hmp.map_eq]
        dsimp only [ν]
        have hnot0 : (0 : ℝ) ∉ {x : ℝ | b n < |x|} := by
          change ¬ b n < |(0 : ℝ)|; rw [abs_zero]; dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have ha1 : a n ∈ {x : ℝ | b n < |x|} := by
          change b n < |a n|; rw [abs_of_pos (ha_pos n)]; exact ha_gt n
        have ha2 : -(a n) ∈ {x : ℝ | b n < |x|} := by
          change b n < |-(a n)|; rw [abs_neg, abs_of_pos (ha_pos n)]; exact ha_gt n
        simp only [add_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_abs_gt (b n)),
          Set.indicator_of_notMem hnot0, Set.indicator_of_mem ha1, Set.indicator_of_mem ha2,
          ENNReal.smul_def, smul_eq_mul, Pi.one_apply, mul_zero, zero_add, mul_one]
        rw [← ENNReal.coe_add, add_halves, ENNReal.coe_toReal]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp only [k]
      rw [hq_val n]
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      push_cast; field_simp [h1.ne']
  have hlb : ∀ n, (1 / 4 : ℝ≥0∞) ≤ P n {ω | 1 < |(∑ j ∈ Finset.range (k n), X n j ω) / b n|} :=
    fun n ↦ by
      let S_nz : Set ℝ := {a n, -(a n)}
      have hSnz_meas : MeasurableSet S_nz := (measurableSet_singleton _).insert _
      have hν_nz : ν n S_nz = (q n : ℝ≥0∞) := by
        dsimp only [ν, S_nz]
        have h0_not : (0 : ℝ) ∉ ({a n, -(a n)} : Set ℝ) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro (h | h) <;> linarith [ha_pos n]
        rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply,
          Measure.dirac_apply' _ hSnz_meas, Measure.dirac_apply' _ hSnz_meas,
          Measure.dirac_apply' _ hSnz_meas, Set.indicator_of_notMem h0_not,
          Set.indicator_of_mem (Set.mem_insert (a n) {-(a n)}),
          Set.indicator_of_mem (Set.mem_insert_of_mem (a n) (Set.mem_singleton (-(a n))))]
        simp only [Pi.one_apply, ENNReal.smul_def, smul_eq_mul, mul_zero, zero_add, mul_one]
        rw [← ENNReal.coe_add, add_halves]
      have hν_zero : ν n {0} = ((1 - q n : ℝ≥0) : ℝ≥0∞) := by
        dsimp only [ν]
        have h1 : a n ∉ ({0} : Set ℝ) := by simp only [Set.mem_singleton_iff]; linarith [ha_pos n]
        have h2 : -(a n) ∉ ({0} : Set ℝ) := by
          simp only [Set.mem_singleton_iff]; linarith [ha_pos n]
        simp only [add_apply, smul_apply,
          Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)),
          Set.indicator_of_mem (Set.mem_singleton (0 : ℝ)),
          Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Pi.one_apply, ENNReal.smul_def, smul_eq_mul, mul_one, mul_zero, add_zero]
      let C : Fin (n + 1) → Set (Ω n) := fun j₀ ↦
        Set.pi Set.univ fun j ↦ if j = j₀ then S_nz else {0}
      have hC_meas : ∀ j₀, MeasurableSet (C j₀) := fun j₀ ↦
        MeasurableSet.univ_pi fun j ↦ by split_ifs; exacts [hSnz_meas, measurableSet_singleton 0]
      have hC_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (n + 1))) C := by
        intro j₁ _ j₂ _ hj₁₂
        rw [Function.onFun, Set.disjoint_left]
        intro ω hω₁ hω₂
        have h1 : ω j₁ = a n ∨ ω j₁ = -(a n) := by simpa [C, S_nz] using hω₁ j₁ (Set.mem_univ j₁)
        have h2 : ω j₁ = 0 := by simpa [C, hj₁₂] using hω₂ j₁ (Set.mem_univ j₁)
        rcases h1 with h | h <;> linarith [ha_pos n]
      have hC_sub : (⋃ j₀ ∈ (Finset.univ : Finset (Fin (n + 1))), C j₀) ⊆
          {ω | 1 < |(∑ j ∈ Finset.range (k n), X n j ω) / b n|} := by
        intro ω hω
        obtain ⟨j₀, _, hωj⟩ := Set.mem_iUnion₂.mp hω
        have hsum_fin : ∑ j ∈ Finset.range (n + 1), X n j ω =
            ∑ j : Fin (n + 1), ω j := by
          rw [← Fin.sum_univ_eq_sum_range
            (fun j ↦ ω ⟨j % (n + 1), Nat.mod_lt j (Nat.succ_pos n)⟩)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1; ext; exact Nat.mod_eq_of_lt j.isLt
        have hsum_single : ∑ j : Fin (n + 1), ω j = ω j₀ :=
          Finset.sum_eq_single j₀ (fun j _ hne ↦ by simpa [C, hne] using hωj j (Set.mem_univ j))
            fun hj₀ ↦ absurd (Finset.mem_univ j₀) hj₀
        have hj₀_nz : ω j₀ = a n ∨ ω j₀ = -(a n) := by
          simpa [C, S_nz] using hωj j₀ (Set.mem_univ j₀)
        have habs_j₀ : |ω j₀| = a n := by
          rcases hj₀_nz with h | h
          · rw [h, abs_of_pos (ha_pos n)]
          · rw [h, abs_neg, abs_of_pos (ha_pos n)]
        change 1 < |(∑ j ∈ Finset.range (k n), X n j ω) / b n|
        rw [show k n = n + 1 by rfl, hsum_fin, hsum_single, abs_div, habs_j₀,
          abs_of_pos (by dsimp [b]; positivity)]
        have hb_pos : 0 < b n := by dsimp [b]; positivity
        rw [lt_div_iff₀ hb_pos, one_mul]; exact ha_gt n
      have hC_meas_eq : ∀ j₀ : Fin (n + 1),
          P n (C j₀) = (q n : ℝ≥0∞) * ((1 - q n : ℝ≥0) : ℝ≥0∞) ^ n := fun j₀ ↦ by
        dsimp only [P, C]
        rw [Measure.pi_pi]
        have hprod : ∏ j : Fin (n + 1), (ν n) (if j = j₀ then S_nz else {0}) =
            (ν n) S_nz * ∏ j ∈ Finset.univ.erase j₀, (ν n) {0} := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
          congr 1
          · simp
          · refine Finset.prod_congr rfl fun j hj ↦ ?_
            simp [(Finset.mem_erase.mp hj).1]
        rw [hprod, hν_nz, Finset.prod_congr rfl (fun _ _ ↦ hν_zero), Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin,
          Nat.add_sub_cancel]
      have hsum_ge : (1 / 4 : ℝ≥0∞) ≤ ∑ j₀ : Fin (n + 1), P n (C j₀) := by
        simp_rw [hC_meas_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hnq : ((n + 1 : ℕ) : ℝ≥0∞) * (q n : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
          have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hreal : ((n + 1 : ℕ) : ℝ) * (q n : ℝ) = 1 / 2 := by
            rw [hq_val n]; push_cast; field_simp [h1.ne']
          have hcoe : (((n + 1 : ℕ) : ℝ≥0) * q n) = (1 / 2 : ℝ≥0) := by
            ext; simpa using hreal
          calc ((n + 1 : ℕ) : ℝ≥0∞) * (q n : ℝ≥0∞)
              = ((((n + 1 : ℕ) : ℝ≥0) * q n : ℝ≥0) : ℝ≥0∞) := by
                rw [ENNReal.coe_mul, ENNReal.coe_natCast]
            _ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by rw [hcoe]
            _ = (1 / 2 : ℝ≥0∞) := by simp
        rw [← mul_assoc, hnq]
        have hbern : (1 / 2 : ℝ) ≤ (1 - (q n : ℝ)) ^ n := by
          have hge_neg2 : (-2 : ℝ) ≤ -(q n : ℝ) := by
            have hq1 : (q n : ℝ) ≤ 1 := NNReal.coe_le_one.mpr (hq_le_one n)
            linarith
          have hb := one_add_mul_le_pow hge_neg2 n
          rw [← sub_eq_add_neg, mul_neg] at hb
          have hmul : (n : ℝ) * (q n : ℝ) ≤ 1 / 2 := by
            rw [hq_val n]
            have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          linarith
        have hbern_enn : (1 / 2 : ℝ≥0∞) ≤ ((1 - q n : ℝ≥0) : ℝ≥0∞) ^ n := by
          have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ (((1 - q n) ^ n : ℝ≥0) : ℝ≥0∞) := by
            exact_mod_cast (show (1 / 2 : ℝ) ≤ ((1 - q n : ℝ≥0) : ℝ) ^ n by
              rw [NNReal.coe_sub (hq_le_one n)]; exact hbern)
          simpa using hcoe
        calc (1 / 4 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
              rw [← ENNReal.coe_mul]; norm_num
          _ = (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) := by simp
          _ ≤ (1 / 2 : ℝ≥0∞) * ((1 - q n : ℝ≥0) : ℝ≥0∞) ^ n :=
            mul_le_mul_right hbern_enn _
      calc (1 / 4 : ℝ≥0∞) ≤ ∑ j₀ : Fin (n + 1), P n (C j₀) := hsum_ge
        _ = P n (⋃ j₀ ∈ (Finset.univ : Finset (Fin (n + 1))), C j₀) :=
              (measure_biUnion_finset hC_disj (fun j₀ _ ↦ hC_meas j₀)).symm
        _ ≤ P n {ω | 1 < |(∑ j ∈ Finset.range (k n), X n j ω) / b n|} := measure_mono hC_sub
  refine ⟨Ω, fun _ ↦ inferInstance, P, hP_prob, k, X, b, fun _ ↦ Nat.succ_pos _,
    fun _ ↦ by positivity, fun n ↦ iIndepFun_range_pi n, fun n j _ ↦ identDistrib_range_pi n j,
    hvar_zero, hmean_zero, htail_half, hlb, fun hlim ↦ ?_⟩
  have hle : (1 / 4 : ℝ≥0∞) ≤ 0 := ge_of_tendsto hlim (.of_forall hlb)
  norm_num at hle

end Witnesses

end ProbabilityTheory
