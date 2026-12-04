/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.LinearModel.SimpleOLS

/-!
# One-Way Analysis of Variance and Tukey Pairwise Contrasts

Finite-sample one-way analysis of variance (ANOVA), exact Pythagorean sum-of-squares
decomposition ($\mathrm{SST} = \mathrm{SSB} + \mathrm{SSW}$), exact algebraic sum-of-squares
identities, degrees of freedom, mean squares, $F$-statistic, and Tukey pairwise contrast confidence
intervals over arbitrary finite observation and group index types (`[Fintype ι]`,
`[DecidableEq γ]`), built directly on `ProbabilityTheory.sampleMean`, `ProbabilityTheory.groupMean`,
`ProbabilityTheory.withinGroupDemean`, and `ProbabilityTheory.olsTSS`.

Totalized real division (`a / 0 = 0`) and truncated natural subtraction keep all definitions
unconditionally well-typed; degrees-of-freedom addition carries `[Nonempty ι]`, and zero-$F$
characterizations carry explicit positive denominator guards (`0 < anovaDFBetween g`,
`0 < anovaMSWithin g y`). All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `ProbabilityTheory.anovaGroupCount`, `ProbabilityTheory.anovaGroupSum`: per-group observation
  counts $n_c$ and sums $S_c$.
- `ProbabilityTheory.anovaSSTotal`, `ProbabilityTheory.anovaSSWithin`,
  `ProbabilityTheory.anovaSSBetween`: total, within-group, and between-group sums of squares.
- `ProbabilityTheory.anovaActiveGroups`, `ProbabilityTheory.anovaDFBetween`,
  `ProbabilityTheory.anovaDFWithin`, `ProbabilityTheory.anovaDFTotal`: active group finset and
  between-group, within-group, and total degrees of freedom.
- `ProbabilityTheory.anovaMSBetween`, `ProbabilityTheory.anovaMSWithin`,
  `ProbabilityTheory.anovaFStat`: between-group and within-group mean squares and $F$-statistic.
- `ProbabilityTheory.tukeyMeanDiff`, `ProbabilityTheory.tukeyAbsMeanDiff`,
  `ProbabilityTheory.tukeyStdError`, `ProbabilityTheory.tukeyLowerCI`,
  `ProbabilityTheory.tukeyUpperCI`: Tukey pairwise mean differences, standard errors, and
  confidence interval endpoints.

## Main results

- `ProbabilityTheory.anovaSSTotal_eq_olsTSS`, `ProbabilityTheory.anovaSSTotal_eq_add`: bridge to
  `olsTSS` and the Pythagorean decomposition
  $\mathrm{SST}(y) = \mathrm{SSB}(g, y) + \mathrm{SSW}(g, y)$.
- `ProbabilityTheory.anovaSSTotal_eq_sum_sq_sub`,
  `ProbabilityTheory.anovaSSBetween_eq_sum_sq_div_sub`,
  `ProbabilityTheory.anovaSSWithin_eq_sum_sq_sub`: exact algebraic sum-of-squares formulas.
- `ProbabilityTheory.anovaDFBetween_add_anovaDFWithin`, `ProbabilityTheory.anovaFStat_nonneg`,
  `ProbabilityTheory.anovaFStat_eq_zero_iff`: degrees-of-freedom partition
  $\mathrm{df}_B + \mathrm{df}_W = \mathrm{df}_T$, nonnegativity of the $F$-statistic, and
  equal-group-means zero characterization.
- `ProbabilityTheory.tukeyStdError_comm`, `ProbabilityTheory.tukeyStdError_eq_balanced`,
  `ProbabilityTheory.tukeyLowerCI_le_tukeyUpperCI`, `ProbabilityTheory.mem_tukeyCI_iff`,
  `ProbabilityTheory.zero_notMem_tukeyCI_iff`: Tukey standard-error symmetry, balanced
  simplification, and interval membership / zero-exclusion equivalences.

## References

- H. Scheffé, *The Analysis of Variance*, John Wiley & Sons, New York, 1959,
  ISBN 978-0-471-34505-3, Zbl 0086.34603.
- J. W. Tukey, *Comparing Individual Means in the Analysis of Variance*, Biometrics (1949),
  doi:10.2307/3001913.
- O. J. Dunn, *Multiple Comparisons Among Means*, J. Amer. Statist. Assoc. (1961),
  doi:10.1080/01621459.1961.10482090.
- G. A. F. Seber and A. J. Lee, *Linear Regression Analysis*, John Wiley & Sons, Hoboken, NJ,
  2003, doi:10.1002/9780471722199.
-/

public section

namespace ProbabilityTheory

/-! ### Group Counts, Group Sums, and Sums of Squares -/

section SumsOfSquares

variable {ι γ : Type*} [Fintype ι] [DecidableEq γ]

/-- Number of observations assigned to group `c` under group assignment `g : ι → γ`. -/
@[expose] def anovaGroupCount (g : ι → γ) (c : γ) : ℕ :=
  (Finset.univ.filter fun i ↦ g i = c).card

/-- Function-level unfolding lemma for `anovaGroupCount`. -/
lemma anovaGroupCount_def (g : ι → γ) :
    anovaGroupCount g = fun c ↦ (Finset.univ.filter fun i ↦ g i = c).card := rfl

/-- Pointwise evaluation of `anovaGroupCount`. -/
lemma anovaGroupCount_apply (g : ι → γ) (c : γ) :
    anovaGroupCount g c = (Finset.univ.filter fun i ↦ g i = c).card := rfl

/-- Total response sum $\sum_{i : g(i) = c} y_i$ within group `c`. -/
@[expose] noncomputable def anovaGroupSum (g : ι → γ) (y : ι → ℝ) (c : γ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ g i = c), y i

/-- Function-level unfolding lemma for `anovaGroupSum`. -/
lemma anovaGroupSum_def (g : ι → γ) (y : ι → ℝ) :
    anovaGroupSum g y = fun c ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ g i = c), y i := rfl

/-- Pointwise evaluation of `anovaGroupSum`. -/
lemma anovaGroupSum_apply (g : ι → γ) (y : ι → ℝ) (c : γ) :
    anovaGroupSum g y c = ∑ i ∈ Finset.univ.filter (fun i ↦ g i = c), y i := rfl

/-- Relation `groupMean g y c = anovaGroupSum g y c / (anovaGroupCount g c : ℝ)`. -/
lemma groupMean_eq_anovaGroupSum_div (g : ι → γ) (y : ι → ℝ) (c : γ) :
    groupMean g y c = anovaGroupSum g y c / (anovaGroupCount g c : ℝ) := rfl

/-- Unconditional identity `anovaGroupSum g y c = (anovaGroupCount g c : ℝ) * groupMean g y c`.
-/
lemma anovaGroupSum_eq_mul_groupMean (g : ι → γ) (y : ι → ℝ) (c : γ) :
    anovaGroupSum g y c = (anovaGroupCount g c : ℝ) * groupMean g y c := by
  by_cases hc : anovaGroupCount g c = 0
  · have hfilter : Finset.univ.filter (fun i ↦ g i = c) = ∅ :=
      Finset.card_eq_zero.mp hc
    rw [anovaGroupSum_apply, hfilter, Finset.sum_empty, hc, Nat.cast_zero, zero_mul]
  · have hc' : (anovaGroupCount g c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    rw [groupMean_eq_anovaGroupSum_div, mul_div_cancel₀ _ hc']

/-- Total sum of squares $\mathrm{SST}(y) = \sum_{i \in \iota} (y_i - \bar{y})^2$. -/
@[expose] noncomputable def anovaSSTotal (y : ι → ℝ) : ℝ :=
  ∑ i : ι, (y i - sampleMean y) ^ 2

/-- Function-level unfolding lemma for `anovaSSTotal`. -/
lemma anovaSSTotal_def :
    (anovaSSTotal : (ι → ℝ) → ℝ) = fun y ↦ ∑ i : ι, (y i - sampleMean y) ^ 2 := rfl

/-- Pointwise evaluation of `anovaSSTotal`. -/
lemma anovaSSTotal_apply (y : ι → ℝ) :
    anovaSSTotal y = ∑ i : ι, (y i - sampleMean y) ^ 2 := rfl

/-- Bridge identifying `anovaSSTotal` with `olsTSS`. -/
theorem anovaSSTotal_eq_olsTSS (y : ι → ℝ) : anovaSSTotal y = olsTSS y := by
  rw [anovaSSTotal_apply, olsTSS_def]

/-- Unconditional nonnegativity of `anovaSSTotal`. -/
lemma anovaSSTotal_nonneg (y : ι → ℝ) : 0 ≤ anovaSSTotal y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Within-group (residual/error) sum of squares
$\mathrm{SSW}(g, y) = \sum_{i \in \iota} (y_i - \bar{y}_{g(i)})^2$. -/
@[expose] noncomputable def anovaSSWithin (g : ι → γ) (y : ι → ℝ) : ℝ :=
  ∑ i : ι, withinGroupDemean g y i ^ 2

/-- Function-level unfolding lemma for `anovaSSWithin`. -/
lemma anovaSSWithin_def (g : ι → γ) :
    anovaSSWithin g = fun y ↦ ∑ i : ι, withinGroupDemean g y i ^ 2 := rfl

/-- Pointwise evaluation of `anovaSSWithin`. -/
lemma anovaSSWithin_apply (g : ι → γ) (y : ι → ℝ) :
    anovaSSWithin g y = ∑ i : ι, withinGroupDemean g y i ^ 2 := rfl

/-- Unconditional nonnegativity of `anovaSSWithin`. -/
lemma anovaSSWithin_nonneg (g : ι → γ) (y : ι → ℝ) : 0 ≤ anovaSSWithin g y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Between-group (treatment) sum of squares
$\mathrm{SSB}(g, y) = \sum_{c \in \gamma} n_c (\bar{y}_c - \bar{y})^2$. -/
@[expose] noncomputable def anovaSSBetween [Fintype γ] (g : ι → γ) (y : ι → ℝ) : ℝ :=
  ∑ c : γ, (anovaGroupCount g c : ℝ) * (groupMean g y c - sampleMean y) ^ 2

/-- Function-level unfolding lemma for `anovaSSBetween`. -/
lemma anovaSSBetween_def [Fintype γ] (g : ι → γ) :
    anovaSSBetween g = fun y ↦
      ∑ c : γ, (anovaGroupCount g c : ℝ) * (groupMean g y c - sampleMean y) ^ 2 := rfl

/-- Pointwise evaluation of `anovaSSBetween`. -/
lemma anovaSSBetween_apply [Fintype γ] (g : ι → γ) (y : ι → ℝ) :
    anovaSSBetween g y =
      ∑ c : γ, (anovaGroupCount g c : ℝ) * (groupMean g y c - sampleMean y) ^ 2 := rfl

/-- Unconditional nonnegativity of `anovaSSBetween`. -/
lemma anovaSSBetween_nonneg [Fintype γ] (g : ι → γ) (y : ι → ℝ) : 0 ≤ anovaSSBetween g y :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Observation-level form of `anovaSSBetween`:
$\mathrm{SSB}(g, y) = \sum_{i \in \iota} (\bar{y}_{g(i)} - \bar{y})^2$. -/
theorem anovaSSBetween_eq_sum_obs [Fintype γ] (g : ι → γ) (y : ι → ℝ) :
    anovaSSBetween g y = ∑ i : ι, (groupMean g y (g i) - sampleMean y) ^ 2 := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image g)
    (fun i _ ↦ Finset.mem_image_of_mem g (Finset.mem_univ i))]
  have himg : ∑ c ∈ Finset.univ.image g,
      ∑ i ∈ Finset.univ.filter (fun i ↦ g i = c), (groupMean g y (g i) - sampleMean y) ^ 2 =
      ∑ c ∈ Finset.univ.image g,
        (anovaGroupCount g c : ℝ) * (groupMean g y c - sampleMean y) ^ 2 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i ↦ g i = c),
        (groupMean g y (g i) - sampleMean y) ^ 2 =
        ∑ _i ∈ Finset.univ.filter (fun i ↦ g i = c), (groupMean g y c - sampleMean y) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, anovaGroupCount_apply]
  rw [himg, anovaSSBetween_apply]
  refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
  have hfilter : Finset.univ.filter (fun i ↦ g i = c) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ hgi
    exact hc (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hgi⟩)
  rw [anovaGroupCount_apply, hfilter, Finset.card_empty, Nat.cast_zero, zero_mul]

/-- **Pythagorean ANOVA decomposition**: $\mathrm{SST}(y) = \mathrm{SSB}(g, y) + \mathrm{SSW}(g, y)$
holds unconditionally for every observation vector `y` and group assignment `g`. -/
theorem anovaSSTotal_eq_add [Fintype γ] (g : ι → γ) (y : ι → ℝ) :
    anovaSSTotal y = anovaSSBetween g y + anovaSSWithin g y := by
  have hcross : ∑ i : ι, (groupMean g y (g i) - sampleMean y) * withinGroupDemean g y i = 0 :=
    sum_groupConst_mul_withinGroupDemean g (fun c ↦ groupMean g y c - sampleMean y) y
  have hexp : ∀ i : ι, (y i - sampleMean y) ^ 2 =
      (groupMean g y (g i) - sampleMean y) ^ 2 + withinGroupDemean g y i ^ 2 +
        2 * ((groupMean g y (g i) - sampleMean y) * withinGroupDemean g y i) := fun i ↦ by
    rw [withinGroupDemean_apply]
    ring
  rw [anovaSSTotal_apply, anovaSSBetween_eq_sum_obs, anovaSSWithin_apply]
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]

end SumsOfSquares

/-! ### Exact Algebraic Sum-of-Squares Formulas -/

section AlgebraicFormulas

variable {ι γ : Type*} [Fintype ι] [DecidableEq γ]

private lemma sum_anovaGroupCount [Fintype γ] (g : ι → γ) :
    ∑ c : γ, anovaGroupCount g c = Fintype.card ι := by
  have hpart : (∑ c : γ, (Finset.univ.filter (fun i : ι ↦ g i = c)).card) =
      (Finset.univ : Finset ι).card :=
    (Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := Finset.univ)
      fun i _ ↦ Finset.mem_univ (g i)).symm
  simpa [anovaGroupCount_apply] using hpart

private lemma sum_anovaGroupSum [Fintype γ] (g : ι → γ) (y : ι → ℝ) :
    ∑ c : γ, anovaGroupSum g y c = ∑ i : ι, y i := by
  have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
    (t := (Finset.univ : Finset γ)) (g := g) (f := y) fun i _ ↦ Finset.mem_univ (g i)
  simpa [anovaGroupSum_apply] using hpart

/-- Exact algebraic formula for total sum of squares:
$\mathrm{SST}(y) = \sum_{i \in \iota} y_i^2 - (\sum_{i \in \iota} y_i)^2 / |\iota|$. -/
theorem anovaSSTotal_eq_sum_sq_sub (y : ι → ℝ) :
    anovaSSTotal y = (∑ i : ι, y i ^ 2) - (∑ i : ι, y i) ^ 2 / (Fintype.card ι : ℝ) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [anovaSSTotal_apply]
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hexp : ∀ i : ι, (y i - sampleMean y) ^ 2 =
        y i ^ 2 - 2 * sampleMean y * y i + sampleMean y ^ 2 := fun _ ↦ by ring
    rw [anovaSSTotal_apply]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [sampleMean_apply]
    field_simp
    ring

/-- Exact algebraic formula for between-group sum of squares:
$\mathrm{SSB}(g, y) = \sum_{c \in \gamma} S_c^2 / n_c - (\sum_{i \in \iota} y_i)^2 / |\iota|$. -/
theorem anovaSSBetween_eq_sum_sq_div_sub [Fintype γ] (g : ι → γ) (y : ι → ℝ) :
    anovaSSBetween g y =
      (∑ c : γ, anovaGroupSum g y c ^ 2 / (anovaGroupCount g c : ℝ)) -
        (∑ i : ι, y i) ^ 2 / (Fintype.card ι : ℝ) := by
  have hterm : ∀ c : γ,
      (anovaGroupCount g c : ℝ) * (groupMean g y c - sampleMean y) ^ 2 =
        anovaGroupSum g y c ^ 2 / (anovaGroupCount g c : ℝ) -
          2 * sampleMean y * anovaGroupSum g y c +
          (anovaGroupCount g c : ℝ) * sampleMean y ^ 2 := by
    intro c
    by_cases hc : anovaGroupCount g c = 0
    · have hsum0 : anovaGroupSum g y c = 0 := by
        rw [anovaGroupSum_eq_mul_groupMean, hc, Nat.cast_zero, zero_mul]
      rw [groupMean_eq_anovaGroupSum_div, hc, hsum0]
      simp
    · have hc' : (anovaGroupCount g c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
      rw [groupMean_eq_anovaGroupSum_div]
      field_simp
      ring
  rw [anovaSSBetween_apply]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, sum_anovaGroupSum]
  have hcnt : (∑ c : γ, (anovaGroupCount g c : ℝ)) = (Fintype.card ι : ℝ) := by
    exact_mod_cast sum_anovaGroupCount g
  rw [hcnt]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [sampleMean_apply]
    field_simp
    ring

/-- Exact algebraic formula for within-group sum of squares:
$\mathrm{SSW}(g, y) = \sum_{i \in \iota} y_i^2 - \sum_{c \in \gamma} S_c^2 / n_c$. -/
theorem anovaSSWithin_eq_sum_sq_sub [Fintype γ] (g : ι → γ) (y : ι → ℝ) :
    anovaSSWithin g y =
      (∑ i : ι, y i ^ 2) - ∑ c : γ, anovaGroupSum g y c ^ 2 / (anovaGroupCount g c : ℝ) := by
  have hpyth := anovaSSTotal_eq_add g y
  rw [anovaSSTotal_eq_sum_sq_sub, anovaSSBetween_eq_sum_sq_div_sub] at hpyth
  linarith

end AlgebraicFormulas

/-! ### Degrees of Freedom, Mean Squares, and $F$-Statistic -/

/-- Total degrees of freedom $\mathrm{df}_T = |\iota| - 1$. -/
@[expose] def anovaDFTotal (ι : Type*) [Fintype ι] : ℕ :=
  Fintype.card ι - 1

/-- Function-level unfolding lemma for `anovaDFTotal`. -/
lemma anovaDFTotal_def :
    @anovaDFTotal = fun (ι : Type*) [Fintype ι] ↦ Fintype.card ι - 1 := rfl

/-- Pointwise evaluation of `anovaDFTotal`. -/
lemma anovaDFTotal_apply (ι : Type*) [Fintype ι] :
    anovaDFTotal ι = Fintype.card ι - 1 := rfl

section DegreesOfFreedomAndFStat

variable {ι γ : Type*} [Fintype ι] [DecidableEq γ]

/-- Finset of represented (nonempty) groups in the sample under `g : ι → γ`. -/
@[expose] def anovaActiveGroups (g : ι → γ) : Finset γ :=
  Finset.univ.image g

/-- Function-level unfolding lemma for `anovaActiveGroups`. -/
lemma anovaActiveGroups_def :
    (anovaActiveGroups : (ι → γ) → Finset γ) = fun g ↦ Finset.univ.image g := rfl

/-- Pointwise evaluation of `anovaActiveGroups`. -/
lemma anovaActiveGroups_apply (g : ι → γ) :
    anovaActiveGroups g = Finset.univ.image g := rfl

/-- Membership characterization for `anovaActiveGroups`. -/
lemma mem_anovaActiveGroups_iff (g : ι → γ) (c : γ) :
    c ∈ anovaActiveGroups g ↔ ∃ i : ι, g i = c := by
  simp [anovaActiveGroups_apply]

/-- Positivity of `anovaGroupCount g c` characterizes membership in `anovaActiveGroups g`. -/
lemma anovaGroupCount_pos_iff_mem_activeGroups (g : ι → γ) (c : γ) :
    0 < anovaGroupCount g c ↔ c ∈ anovaActiveGroups g := by
  rw [anovaGroupCount_apply, Finset.card_pos, mem_anovaActiveGroups_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩

private lemma anovaGroupCount_eq_zero_of_notMem {g : ι → γ} {c : γ}
    (hc : c ∉ anovaActiveGroups g) : anovaGroupCount g c = 0 :=
  Nat.eq_zero_of_not_pos fun hpos ↦ hc ((anovaGroupCount_pos_iff_mem_activeGroups g c).mp hpos)

/-- Between-group degrees of freedom $\mathrm{df}_B = |\mathrm{im}(g)| - 1$. -/
@[expose] def anovaDFBetween (g : ι → γ) : ℕ :=
  (anovaActiveGroups g).card - 1

/-- Function-level unfolding lemma for `anovaDFBetween`. -/
lemma anovaDFBetween_def :
    (anovaDFBetween : (ι → γ) → ℕ) = fun g ↦ (anovaActiveGroups g).card - 1 := rfl

/-- Pointwise evaluation of `anovaDFBetween`. -/
lemma anovaDFBetween_apply (g : ι → γ) :
    anovaDFBetween g = (anovaActiveGroups g).card - 1 := rfl

/-- Within-group degrees of freedom $\mathrm{df}_W = |\iota| - |\mathrm{im}(g)|$. -/
@[expose] def anovaDFWithin (g : ι → γ) : ℕ :=
  Fintype.card ι - (anovaActiveGroups g).card

/-- Function-level unfolding lemma for `anovaDFWithin`. -/
lemma anovaDFWithin_def :
    (anovaDFWithin : (ι → γ) → ℕ) = fun g ↦ Fintype.card ι - (anovaActiveGroups g).card := rfl

/-- Pointwise evaluation of `anovaDFWithin`. -/
lemma anovaDFWithin_apply (g : ι → γ) :
    anovaDFWithin g = Fintype.card ι - (anovaActiveGroups g).card := rfl

/-- Exact degrees-of-freedom partition $\mathrm{df}_B + \mathrm{df}_W = \mathrm{df}_T$ on any
nonempty finite observation index type `ι`. -/
theorem anovaDFBetween_add_anovaDFWithin [Nonempty ι] (g : ι → γ) :
    anovaDFBetween g + anovaDFWithin g = anovaDFTotal ι := by
  have hne : (anovaActiveGroups g).Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨g i₀, (mem_anovaActiveGroups_iff g (g i₀)).mpr ⟨i₀, rfl⟩⟩
  have hge : 1 ≤ (anovaActiveGroups g).card := hne.card_pos
  have hle : (anovaActiveGroups g).card ≤ Fintype.card ι := by
    rw [anovaActiveGroups_apply]
    simpa only [Finset.card_univ] using Finset.card_image_le (f := g) (s := Finset.univ)
  rw [anovaDFBetween_apply, anovaDFWithin_apply, anovaDFTotal_apply]
  omega

/-- Between-group mean square $\mathrm{MSB}(g, y) = \mathrm{SSB}(g, y) / \mathrm{df}_B$. -/
@[expose] noncomputable def anovaMSBetween [Fintype γ] (g : ι → γ) (y : ι → ℝ) : ℝ :=
  anovaSSBetween g y / (anovaDFBetween g : ℝ)

/-- Function-level unfolding lemma for `anovaMSBetween`. -/
lemma anovaMSBetween_def [Fintype γ] (g : ι → γ) :
    anovaMSBetween g = fun y ↦ anovaSSBetween g y / (anovaDFBetween g : ℝ) := rfl

/-- Pointwise evaluation of `anovaMSBetween`. -/
lemma anovaMSBetween_apply [Fintype γ] (g : ι → γ) (y : ι → ℝ) :
    anovaMSBetween g y = anovaSSBetween g y / (anovaDFBetween g : ℝ) := rfl

/-- Unconditional nonnegativity of `anovaMSBetween`. -/
lemma anovaMSBetween_nonneg [Fintype γ] (g : ι → γ) (y : ι → ℝ) :
    0 ≤ anovaMSBetween g y :=
  div_nonneg (anovaSSBetween_nonneg g y) (Nat.cast_nonneg _)

/-- Within-group mean square $\mathrm{MSW}(g, y) = \mathrm{SSW}(g, y) / \mathrm{df}_W$. -/
@[expose] noncomputable def anovaMSWithin (g : ι → γ) (y : ι → ℝ) : ℝ :=
  anovaSSWithin g y / (anovaDFWithin g : ℝ)

/-- Function-level unfolding lemma for `anovaMSWithin`. -/
lemma anovaMSWithin_def (g : ι → γ) :
    anovaMSWithin g = fun y ↦ anovaSSWithin g y / (anovaDFWithin g : ℝ) := rfl

/-- Pointwise evaluation of `anovaMSWithin`. -/
lemma anovaMSWithin_apply (g : ι → γ) (y : ι → ℝ) :
    anovaMSWithin g y = anovaSSWithin g y / (anovaDFWithin g : ℝ) := rfl

/-- Unconditional nonnegativity of `anovaMSWithin`. -/
lemma anovaMSWithin_nonneg (g : ι → γ) (y : ι → ℝ) :
    0 ≤ anovaMSWithin g y :=
  div_nonneg (anovaSSWithin_nonneg g y) (Nat.cast_nonneg _)

/-- One-way ANOVA $F$-statistic $F(g, y) = \mathrm{MSB}(g, y) / \mathrm{MSW}(g, y)$. -/
@[expose] noncomputable def anovaFStat [Fintype γ] (g : ι → γ) (y : ι → ℝ) : ℝ :=
  anovaMSBetween g y / anovaMSWithin g y

/-- Function-level unfolding lemma for `anovaFStat`. -/
lemma anovaFStat_def [Fintype γ] (g : ι → γ) :
    anovaFStat g = fun y ↦ anovaMSBetween g y / anovaMSWithin g y := rfl

/-- Pointwise evaluation of `anovaFStat`. -/
lemma anovaFStat_apply [Fintype γ] (g : ι → γ) (y : ι → ℝ) :
    anovaFStat g y = anovaMSBetween g y / anovaMSWithin g y := rfl

/-- Unconditional nonnegativity of the one-way ANOVA $F$-statistic. -/
theorem anovaFStat_nonneg [Fintype γ] (g : ι → γ) (y : ι → ℝ) :
    0 ≤ anovaFStat g y :=
  div_nonneg (anovaMSBetween_nonneg g y) (anovaMSWithin_nonneg g y)

/-- Vanishing characterization of `anovaSSBetween`: $\mathrm{SSB}(g, y) = 0$ if and only if
every active group mean equals the grand sample mean $\bar{y}$. -/
theorem anovaSSBetween_eq_zero_iff [Fintype γ] (g : ι → γ) (y : ι → ℝ) :
    anovaSSBetween g y = 0 ↔
      ∀ c ∈ anovaActiveGroups g, groupMean g y c = sampleMean y := by
  rw [anovaSSBetween_apply]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)]
  constructor
  · intro h c hc
    have hpos : (0 : ℝ) < (anovaGroupCount g c : ℝ) :=
      Nat.cast_pos.mpr ((anovaGroupCount_pos_iff_mem_activeGroups g c).mpr hc)
    have hterm := h c (Finset.mem_univ c)
    rcases mul_eq_zero.mp hterm with hc0 | hsq0
    · exact absurd hc0 hpos.ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · intro h c _
    by_cases hc : c ∈ anovaActiveGroups g
    · rw [h c hc, sub_self, zero_pow two_ne_zero, mul_zero]
    · rw [anovaGroupCount_eq_zero_of_notMem hc, Nat.cast_zero, zero_mul]

/-- Pairwise equal-means characterization of $\mathrm{SSB}(g, y) = 0$. -/
theorem anovaSSBetween_eq_zero_iff_pairwise [Fintype γ] (g : ι → γ) (y : ι → ℝ) :
    anovaSSBetween g y = 0 ↔
      ∀ c₁ ∈ anovaActiveGroups g, ∀ c₂ ∈ anovaActiveGroups g,
        groupMean g y c₁ = groupMean g y c₂ := by
  rw [anovaSSBetween_eq_zero_iff]
  constructor
  · intro h c₁ hc₁ c₂ hc₂
    exact (h c₁ hc₁).trans (h c₂ hc₂).symm
  · intro h c hc
    obtain ⟨i₀, _⟩ := (mem_anovaActiveGroups_iff g c).mp hc
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩)
    have hsum_y : ∑ i : ι, y i = (Fintype.card ι : ℝ) * groupMean g y c := by
      rw [← sum_anovaGroupSum g y]
      have hterm : ∀ d : γ, anovaGroupSum g y d = (anovaGroupCount g d : ℝ) * groupMean g y c := by
        intro d
        by_cases hd : d ∈ anovaActiveGroups g
        · rw [anovaGroupSum_eq_mul_groupMean, h d hd c hc]
        · rw [anovaGroupSum_eq_mul_groupMean, anovaGroupCount_eq_zero_of_notMem hd,
            Nat.cast_zero, zero_mul, zero_mul]
      simp_rw [hterm, ← Finset.sum_mul]
      have hcnt : (∑ d : γ, (anovaGroupCount g d : ℝ)) = (Fintype.card ι : ℝ) := by
        exact_mod_cast sum_anovaGroupCount g
      rw [hcnt]
    rw [sampleMean_apply, hsum_y, mul_div_cancel_left₀ _ hcard_pos.ne']

/-- Exact characterization of $F(g, y) = 0$: when `0 < anovaDFBetween g` and
`0 < anovaMSWithin g y`, $F(g, y) = 0$ holds if and only if all active groups have equal sample
means. -/
theorem anovaFStat_eq_zero_iff [Fintype γ] (g : ι → γ) (y : ι → ℝ)
    (hdfB : 0 < anovaDFBetween g) (hmsW : 0 < anovaMSWithin g y) :
    anovaFStat g y = 0 ↔
      ∀ c₁ ∈ anovaActiveGroups g, ∀ c₂ ∈ anovaActiveGroups g,
        groupMean g y c₁ = groupMean g y c₂ := by
  have hdfB_pos : (0 : ℝ) < (anovaDFBetween g : ℝ) := Nat.cast_pos.mpr hdfB
  rw [anovaFStat_apply, div_eq_zero_iff, anovaMSBetween_apply, div_eq_zero_iff]
  simp only [hmsW.ne', hdfB_pos.ne', or_false]
  exact anovaSSBetween_eq_zero_iff_pairwise g y

end DegreesOfFreedomAndFStat

/-! ### Tukey Pairwise Contrasts and Confidence Intervals -/

section TukeyContrasts

variable {ι γ : Type*} [Fintype ι] [DecidableEq γ]

/-- Pairwise difference of group sample means $\bar{y}_{c_1} - \bar{y}_{c_2}$. -/
@[expose] noncomputable def tukeyMeanDiff (g : ι → γ) (y : ι → ℝ) (c₁ c₂ : γ) : ℝ :=
  groupMean g y c₁ - groupMean g y c₂

/-- Function-level unfolding lemma for `tukeyMeanDiff`. -/
lemma tukeyMeanDiff_def (g : ι → γ) (y : ι → ℝ) :
    tukeyMeanDiff g y = fun c₁ c₂ ↦ groupMean g y c₁ - groupMean g y c₂ := rfl

/-- Pointwise evaluation of `tukeyMeanDiff`. -/
lemma tukeyMeanDiff_apply (g : ι → γ) (y : ι → ℝ) (c₁ c₂ : γ) :
    tukeyMeanDiff g y c₁ c₂ = groupMean g y c₁ - groupMean g y c₂ := rfl

/-- Absolute pairwise difference of group sample means $|\bar{y}_{c_1} - \bar{y}_{c_2}|$. -/
@[expose] noncomputable def tukeyAbsMeanDiff (g : ι → γ) (y : ι → ℝ) (c₁ c₂ : γ) : ℝ :=
  |tukeyMeanDiff g y c₁ c₂|

/-- Function-level unfolding lemma for `tukeyAbsMeanDiff`. -/
lemma tukeyAbsMeanDiff_def (g : ι → γ) (y : ι → ℝ) :
    tukeyAbsMeanDiff g y = fun c₁ c₂ ↦ |tukeyMeanDiff g y c₁ c₂| := rfl

/-- Pointwise evaluation of `tukeyAbsMeanDiff`. -/
lemma tukeyAbsMeanDiff_apply (g : ι → γ) (y : ι → ℝ) (c₁ c₂ : γ) :
    tukeyAbsMeanDiff g y c₁ c₂ = |tukeyMeanDiff g y c₁ c₂| := rfl

/-- Tukey--Kramer pairwise contrast standard error
$\mathrm{SE}_{\mathrm{Tukey}}(c_1, c_2) =
\sqrt{\frac{\mathrm{MSW}}{2}\left(\frac{1}{n_{c_1}} + \frac{1}{n_{c_2}}\right)}$. -/
@[expose] noncomputable def tukeyStdError (g : ι → γ) (y : ι → ℝ) (c₁ c₂ : γ) : ℝ :=
  Real.sqrt (anovaMSWithin g y / 2 *
    (1 / (anovaGroupCount g c₁ : ℝ) + 1 / (anovaGroupCount g c₂ : ℝ)))

/-- Function-level unfolding lemma for `tukeyStdError`. -/
lemma tukeyStdError_def (g : ι → γ) (y : ι → ℝ) :
    tukeyStdError g y = fun c₁ c₂ ↦
      Real.sqrt (anovaMSWithin g y / 2 *
        (1 / (anovaGroupCount g c₁ : ℝ) + 1 / (anovaGroupCount g c₂ : ℝ))) := rfl

/-- Pointwise evaluation of `tukeyStdError`. -/
lemma tukeyStdError_apply (g : ι → γ) (y : ι → ℝ) (c₁ c₂ : γ) :
    tukeyStdError g y c₁ c₂ =
      Real.sqrt (anovaMSWithin g y / 2 *
        (1 / (anovaGroupCount g c₁ : ℝ) + 1 / (anovaGroupCount g c₂ : ℝ))) := rfl

/-- Unconditional nonnegativity of `tukeyStdError`. -/
lemma tukeyStdError_nonneg (g : ι → γ) (y : ι → ℝ) (c₁ c₂ : γ) :
    0 ≤ tukeyStdError g y c₁ c₂ :=
  Real.sqrt_nonneg _

/-- Symmetry of the Tukey--Kramer contrast standard error in its group arguments. -/
theorem tukeyStdError_comm (g : ι → γ) (y : ι → ℝ) (c₁ c₂ : γ) :
    tukeyStdError g y c₁ c₂ = tukeyStdError g y c₂ c₁ := by
  rw [tukeyStdError_apply, tukeyStdError_apply, add_comm]

/-- For equal group sizes $n_{c_1} = n_{c_2} = n$, the Tukey--Kramer standard error simplifies to
$\sqrt{\mathrm{MSW} / n}$. -/
theorem tukeyStdError_eq_balanced (g : ι → γ) (y : ι → ℝ) {c₁ c₂ : γ} {n : ℕ}
    (hc₁ : anovaGroupCount g c₁ = n) (hc₂ : anovaGroupCount g c₂ = n) :
    tukeyStdError g y c₁ c₂ = Real.sqrt (anovaMSWithin g y / (n : ℝ)) := by
  rw [tukeyStdError_apply, hc₁, hc₂]
  congr 1
  ring

/-- Lower endpoint of the Tukey simultaneous confidence interval at critical value `q`:
$(\bar{y}_{c_1} - \bar{y}_{c_2}) - q \cdot \mathrm{SE}_{\mathrm{Tukey}}(c_1, c_2)$. -/
@[expose] noncomputable def tukeyLowerCI (g : ι → γ) (y : ι → ℝ) (c₁ c₂ : γ) (q : ℝ) : ℝ :=
  tukeyMeanDiff g y c₁ c₂ - q * tukeyStdError g y c₁ c₂

/-- Function-level unfolding lemma for `tukeyLowerCI`. -/
lemma tukeyLowerCI_def (g : ι → γ) (y : ι → ℝ) (c₁ c₂ : γ) :
    tukeyLowerCI g y c₁ c₂ = fun q ↦
      tukeyMeanDiff g y c₁ c₂ - q * tukeyStdError g y c₁ c₂ := rfl

/-- Pointwise evaluation of `tukeyLowerCI`. -/
lemma tukeyLowerCI_apply (g : ι → γ) (y : ι → ℝ) (c₁ c₂ : γ) (q : ℝ) :
    tukeyLowerCI g y c₁ c₂ q = tukeyMeanDiff g y c₁ c₂ - q * tukeyStdError g y c₁ c₂ := rfl

/-- Upper endpoint of the Tukey simultaneous confidence interval at critical value `q`:
$(\bar{y}_{c_1} - \bar{y}_{c_2}) + q \cdot \mathrm{SE}_{\mathrm{Tukey}}(c_1, c_2)$. -/
@[expose] noncomputable def tukeyUpperCI (g : ι → γ) (y : ι → ℝ) (c₁ c₂ : γ) (q : ℝ) : ℝ :=
  tukeyMeanDiff g y c₁ c₂ + q * tukeyStdError g y c₁ c₂

/-- Function-level unfolding lemma for `tukeyUpperCI`. -/
lemma tukeyUpperCI_def (g : ι → γ) (y : ι → ℝ) (c₁ c₂ : γ) :
    tukeyUpperCI g y c₁ c₂ = fun q ↦
      tukeyMeanDiff g y c₁ c₂ + q * tukeyStdError g y c₁ c₂ := rfl

/-- Pointwise evaluation of `tukeyUpperCI`. -/
lemma tukeyUpperCI_apply (g : ι → γ) (y : ι → ℝ) (c₁ c₂ : γ) (q : ℝ) :
    tukeyUpperCI g y c₁ c₂ q = tukeyMeanDiff g y c₁ c₂ + q * tukeyStdError g y c₁ c₂ := rfl

/-- Whenever `0 ≤ q`, the Tukey confidence interval is non-inverted (`tukeyLowerCI ≤ tukeyUpperCI`).
-/
theorem tukeyLowerCI_le_tukeyUpperCI (g : ι → γ) (y : ι → ℝ) (c₁ c₂ : γ) {q : ℝ} (hq : 0 ≤ q) :
    tukeyLowerCI g y c₁ c₂ q ≤ tukeyUpperCI g y c₁ c₂ q := by
  rw [tukeyLowerCI_apply, tukeyUpperCI_apply]
  have hprod : 0 ≤ q * tukeyStdError g y c₁ c₂ := mul_nonneg hq (tukeyStdError_nonneg g y c₁ c₂)
  linarith

/-- Membership in `[tukeyLowerCI g y c₁ c₂ q, tukeyUpperCI g y c₁ c₂ q]` is equivalent to
`|δ - tukeyMeanDiff g y c₁ c₂| ≤ q * tukeyStdError g y c₁ c₂`. -/
theorem mem_tukeyCI_iff (g : ι → γ) (y : ι → ℝ) (c₁ c₂ : γ) (q δ : ℝ) :
    δ ∈ Set.Icc (tukeyLowerCI g y c₁ c₂ q) (tukeyUpperCI g y c₁ c₂ q) ↔
      |δ - tukeyMeanDiff g y c₁ c₂| ≤ q * tukeyStdError g y c₁ c₂ := by
  rw [Set.mem_Icc, tukeyLowerCI_apply, tukeyUpperCI_apply, abs_sub_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Zero lies strictly outside `[tukeyLowerCI g y c₁ c₂ q, tukeyUpperCI g y c₁ c₂ q]` if and only
if the Tukey HSD margin `q * tukeyStdError g y c₁ c₂` is strictly smaller than
`tukeyAbsMeanDiff g y c₁ c₂`. -/
theorem zero_notMem_tukeyCI_iff (g : ι → γ) (y : ι → ℝ) (c₁ c₂ : γ) (q : ℝ) :
    (0 < tukeyLowerCI g y c₁ c₂ q ∨ tukeyUpperCI g y c₁ c₂ q < 0) ↔
      q * tukeyStdError g y c₁ c₂ < tukeyAbsMeanDiff g y c₁ c₂ := by
  rw [tukeyLowerCI_apply, tukeyUpperCI_apply, tukeyAbsMeanDiff_apply, lt_abs]
  constructor
  · rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

end TukeyContrasts

/-! ### Concrete 3-Group Witnesses on `Fin 6 → Fin 3` -/

section OneWayANOVAWitnesses

/-- Concrete balanced 3-group ANOVA and Tukey contrast witness on `Fin 6 → Fin 3` with
`g = ![0, 0, 1, 1, 2, 2]` and `y = ![1, 3, 4, 6, 7, 9]`, attaining exact rational quantities
`SSB = 36`, `SSW = 6`, `SST = 42`, `dfB = 2`, `dfW = 3`, `MSB = 18`, `MSW = 2`, `F = 9`, and
`SE_Tukey(2, 0) = 1`. -/
theorem anova_fin_six_three_group_witness :
    let g : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]
    let y : Fin 6 → ℝ := ![1, 3, 4, 6, 7, 9]
    anovaSSBetween g y = 36 ∧
      anovaSSWithin g y = 6 ∧
      anovaSSTotal y = 42 ∧
      anovaDFBetween g = 2 ∧
      anovaDFWithin g = 3 ∧
      anovaMSBetween g y = 18 ∧
      anovaMSWithin g y = 2 ∧
      anovaFStat g y = 9 ∧
      tukeyMeanDiff g y 2 0 = 6 ∧
      tukeyStdError g y 2 0 = 1 ∧
      tukeyLowerCI g y 2 0 2 = 4 ∧
      tukeyUpperCI g y 2 0 2 = 8 := by
  intro g y
  have hf0 : Finset.univ.filter (fun i : Fin 6 ↦ g i = 0) = {0, 1} := by decide
  have hf1 : Finset.univ.filter (fun i : Fin 6 ↦ g i = 1) = {2, 3} := by decide
  have hf2 : Finset.univ.filter (fun i : Fin 6 ↦ g i = 2) = {4, 5} := by decide
  have hact : anovaActiveGroups g = Finset.univ := by decide
  have hc0 : anovaGroupCount g 0 = 2 := by rw [anovaGroupCount_apply, hf0]; decide
  have hc1 : anovaGroupCount g 1 = 2 := by rw [anovaGroupCount_apply, hf1]; decide
  have hc2 : anovaGroupCount g 2 = 2 := by rw [anovaGroupCount_apply, hf2]; decide
  have hm0 : groupMean g y 0 = 2 := by
    rw [groupMean_apply, hf0]; simp [y]; norm_num
  have hm1 : groupMean g y 1 = 5 := by
    rw [groupMean_apply, hf1]; simp [y]; norm_num
  have hm2 : groupMean g y 2 = 8 := by
    rw [groupMean_apply, hf2]; simp [y]; norm_num
  have hmean : sampleMean y = 5 := by
    rw [sampleMean_apply, Fin.sum_univ_six, Fintype.card_fin]
    norm_num [y]
  have hssb : anovaSSBetween g y = 36 := by
    rw [anovaSSBetween_apply, Fin.sum_univ_three, hc0, hc1, hc2, hm0, hm1, hm2, hmean]
    norm_num
  have hsst : anovaSSTotal y = 42 := by
    rw [anovaSSTotal_apply, Fin.sum_univ_six, hmean]
    norm_num [y]
  have hssw : anovaSSWithin g y = 6 := by
    have hpyth := anovaSSTotal_eq_add g y
    linarith
  have hdfB : anovaDFBetween g = 2 := by
    rw [anovaDFBetween_apply, hact, Finset.card_univ, Fintype.card_fin]
  have hdfW : anovaDFWithin g = 3 := by
    rw [anovaDFWithin_apply, hact, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hmsB : anovaMSBetween g y = 18 := by
    rw [anovaMSBetween_apply, hssb, hdfB]; norm_num
  have hmsW : anovaMSWithin g y = 2 := by
    rw [anovaMSWithin_apply, hssw, hdfW]; norm_num
  have hfstat : anovaFStat g y = 9 := by
    rw [anovaFStat_apply, hmsB, hmsW]; norm_num
  have hdiff : tukeyMeanDiff g y 2 0 = 6 := by
    rw [tukeyMeanDiff_apply, hm2, hm0]; norm_num
  have hse : tukeyStdError g y 2 0 = 1 := by
    rw [tukeyStdError_eq_balanced g y hc2 hc0, hmsW]
    norm_num
  refine ⟨hssb, hssw, hsst, hdfB, hdfW, hmsB, hmsW, hfstat, hdiff, hse, ?_, ?_⟩
  · rw [tukeyLowerCI_apply, hdiff, hse]; norm_num
  · rw [tukeyUpperCI_apply, hdiff, hse]; norm_num

/-- Concrete unbalanced 3-group ANOVA witness on `Fin 6 → Fin 3` with
`g = ![0, 1, 1, 2, 2, 2]` and `y = ![3, 1, 3, 5, 7, 9]`, with unequal group counts `(1, 2, 3)` and
exact `F = 5`. -/
theorem anova_fin_six_unbalanced_witness :
    let g : Fin 6 → Fin 3 := ![0, 1, 1, 2, 2, 2]
    let y : Fin 6 → ℝ := ![3, 1, 3, 5, 7, 9]
    anovaGroupCount g 0 = 1 ∧
      anovaGroupCount g 1 = 2 ∧
      anovaGroupCount g 2 = 3 ∧
      anovaSSBetween g y = 100 / 3 ∧
      anovaSSWithin g y = 10 ∧
      anovaSSTotal y = 130 / 3 ∧
      anovaFStat g y = 5 := by
  intro g y
  have hf0 : Finset.univ.filter (fun i : Fin 6 ↦ g i = 0) = {0} := by decide
  have hf1 : Finset.univ.filter (fun i : Fin 6 ↦ g i = 1) = {1, 2} := by decide
  have hf2 : Finset.univ.filter (fun i : Fin 6 ↦ g i = 2) = {3, 4, 5} := by decide
  have hact : anovaActiveGroups g = Finset.univ := by decide
  have hc0 : anovaGroupCount g 0 = 1 := by rw [anovaGroupCount_apply, hf0]; decide
  have hc1 : anovaGroupCount g 1 = 2 := by rw [anovaGroupCount_apply, hf1]; decide
  have hc2 : anovaGroupCount g 2 = 3 := by rw [anovaGroupCount_apply, hf2]; decide
  have hs0 : anovaGroupSum g y 0 = 3 := by
    rw [anovaGroupSum_apply, hf0]; simp [y]
  have hs1 : anovaGroupSum g y 1 = 4 := by
    rw [anovaGroupSum_apply, hf1]; simp [y]; norm_num
  have hs2 : anovaGroupSum g y 2 = 21 := by
    rw [anovaGroupSum_apply, hf2]; simp [y]; norm_num
  have hsum : ∑ i : Fin 6, y i = 28 := by
    rw [Fin.sum_univ_six]; norm_num [y]
  have hsum_sq : ∑ i : Fin 6, y i ^ 2 = 174 := by
    rw [Fin.sum_univ_six]; norm_num [y]
  have hssb : anovaSSBetween g y = 100 / 3 := by
    rw [anovaSSBetween_eq_sum_sq_div_sub, Fin.sum_univ_three, hc0, hc1, hc2, hs0, hs1, hs2,
      hsum, Fintype.card_fin]
    norm_num
  have hsst : anovaSSTotal y = 130 / 3 := by
    rw [anovaSSTotal_eq_sum_sq_sub, hsum_sq, hsum, Fintype.card_fin]
    norm_num
  have hssw : anovaSSWithin g y = 10 := by
    have hpyth := anovaSSTotal_eq_add g y
    linarith
  have hdfB : anovaDFBetween g = 2 := by
    rw [anovaDFBetween_apply, hact, Finset.card_univ, Fintype.card_fin]
  have hdfW : anovaDFWithin g = 3 := by
    rw [anovaDFWithin_apply, hact, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hfstat : anovaFStat g y = 5 := by
    rw [anovaFStat_apply, anovaMSBetween_apply, anovaMSWithin_apply, hssb, hssw, hdfB, hdfW]
    norm_num
  exact ⟨hc0, hc1, hc2, hssb, hssw, hsst, hfstat⟩

end OneWayANOVAWitnesses

end ProbabilityTheory
