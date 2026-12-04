/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Dependence.Correlation

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hirschfeld–Gebelein–Rényi Maximal Correlation and Standardized Least Squares

This module develops the Hirschfeld–Gebelein–Rényi (HGR) maximal correlation coefficient for pairs
of measurable random elements taking values in arbitrary measurable spaces, together with the
standardized univariate least-squares characterization of Pearson linear correlation:

1. **HGR Maximal Correlation and Range Bounds**: Defines `ProbabilityTheory.hgrCorr` as the
   supremum of Pearson linear correlations `pearsonCorr (f ∘ A) (g ∘ B) μ` over all measurable
   real-valued transformations `f` and `g` with `f ∘ A, g ∘ B ∈ L²(μ)`, establishes nonnegativity,
   unit-interval bounds `[0, 1]` under finite measures, symmetry, constant-map vanishing,
   domination of `|pearsonCorr X Y μ|`, and attainment of the maximum value `1` whenever two
   non-degenerate measurable transformations agree almost everywhere.
2. **Independence Characterization and Data Processing**: Proves that independent random elements
   have vanishing HGR maximal correlation, establishes the converse on probability spaces by
   testing indicator functions of measurable preimages, and derives the data-processing inequality
   `hgrCorr (φ ∘ A) (ψ ∘ B) μ ≤ hgrCorr A B μ` for measurable post-compositions as well as
   invariance under measurable equivalences.
3. **Standardized Univariate Least-Squares Equivalence**: Proves the exact variance-normalized
   regression identity
   `∫ ω, (r * ((X ω - μ[X]) / √Var[X; μ]) - (Y ω - μ[Y]) / √Var[Y; μ]) ^ 2 ∂μ =`
   `(r - pearsonCorr X Y μ) ^ 2 + (1 - pearsonCorr X Y μ ^ 2)`, showing that `pearsonCorr X Y μ`
   minimizes standardized squared prediction error and that squared correlation exceeds a threshold
   `c` if and only if the minimum standardized squared error is strictly less than `1 - c`.
4. **Nontrivial Two-Point Witnesses**: Constructs explicit positive, nonlinearly-inverted, and
   independent witnesses on `Bool` and `Bool × Bool` under `fairBoolMeasure`.

## Main declarations

* `ProbabilityTheory.hgrCorr`, `ProbabilityTheory.hgrCorr_def`: Hirschfeld–Gebelein–Rényi
  maximal correlation coefficient and its definitional unfolding.
* `ProbabilityTheory.hgrCorr_nonneg`, `ProbabilityTheory.hgrCorr_le_one`,
  `ProbabilityTheory.hgrCorr_mem_Icc`, `ProbabilityTheory.hgrCorr_comm`: nonnegativity, `[0, 1]`
  bounds, and symmetry of maximal correlation.
* `ProbabilityTheory.pearsonCorr_le_hgrCorr`, `ProbabilityTheory.abs_pearsonCorr_le_hgrCorr`,
  `ProbabilityTheory.hgrCorr_eq_one_of_ae_eq`: comparison with Pearson correlation and saturation at
  `1` under almost-everywhere functional agreement.
* `ProbabilityTheory.IndepFun.hgrCorr_eq_zero`,
  `ProbabilityTheory.hgrCorr_eq_zero_iff_indepFun`: equivalence between vanishing HGR maximal
  correlation and stochastic independence on probability spaces.
* `ProbabilityTheory.hgrCorr_comp_le`, `ProbabilityTheory.hgrCorr_comp_equiv`: data-processing
  inequality under measurable transformations and invariance under measurable equivalences.
* `ProbabilityTheory.integral_standardized_sub_sq`,
  `ProbabilityTheory.pearsonCorr_eq_argmin_leastSquares`,
  `ProbabilityTheory.pearsonCorr_sq_gt_iff_leastSquares_lt`,
  `ProbabilityTheory.pearsonCorr_sq_pos_iff_leastSquares_lt_one`: standardized univariate
  least-squares identity, optimality of Pearson correlation, and risk-threshold equivalence.
* `ProbabilityTheory.hgrCorr_rademacherBool_self`,
  `ProbabilityTheory.hgrCorr_rademacherBool_neg`,
  `ProbabilityTheory.hgrCorr_indep_prod`: nontrivial two-point witnesses on `Bool`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped MeasureTheory ProbabilityTheory ENNReal

namespace ProbabilityTheory

/-! ### 1. HGR Maximal Correlation: Definition and Range Bounds -/

section MaximalCorrelation

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure Ω}

/-- The Hirschfeld–Gebelein–Rényi (HGR) maximal correlation coefficient of two measurable random
elements `A : Ω → α` and `B : Ω → β` under `μ`, defined as the supremum of `pearsonCorr (f ∘ A)
(g ∘ B) μ` over all measurable real-valued functions `f : α → ℝ` and `g : β → ℝ` such that
`f ∘ A` and `g ∘ B` belong to `L²(μ)`. -/
def hgrCorr (A : Ω → α) (B : Ω → β) (μ : Measure Ω) : ℝ :=
  sSup { r : ℝ | ∃ (f : α → ℝ) (g : β → ℝ), Measurable f ∧ Measurable g ∧
    MemLp (f ∘ A) 2 μ ∧ MemLp (g ∘ B) 2 μ ∧ r = pearsonCorr (f ∘ A) (g ∘ B) μ }

/-- Definitional unfolding of `ProbabilityTheory.hgrCorr`. -/
theorem hgrCorr_def (A : Ω → α) (B : Ω → β) (μ : Measure Ω) :
    hgrCorr A B μ = sSup { r : ℝ | ∃ (f : α → ℝ) (g : β → ℝ), Measurable f ∧ Measurable g ∧
      MemLp (f ∘ A) 2 μ ∧ MemLp (g ∘ B) 2 μ ∧ r = pearsonCorr (f ∘ A) (g ∘ B) μ } := by
  rfl

private def hgrCandidateSet (A : Ω → α) (B : Ω → β) (μ : Measure Ω) : Set ℝ :=
  { r : ℝ | ∃ (f : α → ℝ) (g : β → ℝ), Measurable f ∧ Measurable g ∧
    MemLp (f ∘ A) 2 μ ∧ MemLp (g ∘ B) 2 μ ∧ r = pearsonCorr (f ∘ A) (g ∘ B) μ }

private lemma zero_mem_hgrCandidateSet (A : Ω → α) (B : Ω → β) (μ : Measure Ω) :
    (0 : ℝ) ∈ hgrCandidateSet A B μ := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, measurable_const, measurable_const, ?_, ?_, ?_⟩
  · exact MemLp.zero
  · exact MemLp.zero
  · change (0 : ℝ) = pearsonCorr 0 0 μ
    simp

private lemma nonempty_hgrCandidateSet (A : Ω → α) (B : Ω → β) (μ : Measure Ω) :
    (hgrCandidateSet A B μ).Nonempty :=
  ⟨0, zero_mem_hgrCandidateSet A B μ⟩

private lemma bddAbove_hgrCandidateSet_of_isFiniteMeasure (A : Ω → α) (B : Ω → β)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    BddAbove (hgrCandidateSet A B μ) := by
  refine ⟨1, ?_⟩
  rintro r ⟨f, g, _, _, hfA, hgB, rfl⟩
  exact (pearsonCorr_mem_Icc hfA hgB).2

private lemma abs_pearsonCorr_le_one_of_not_isFiniteMeasure {X Y : Ω → ℝ} {μ : Measure Ω}
    (hμ : ¬ IsFiniteMeasure μ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |pearsonCorr X Y μ| ≤ 1 := by
  by_cases hμX : μ[X] = 0
  · by_cases hμY : μ[Y] = 0
    · have hVX : Var[X; μ] = ∫ ω, X ω ^ 2 ∂μ := by
        rw [variance_eq_integral hX.aemeasurable]
        simp [hμX]
      have hVY : Var[Y; μ] = ∫ ω, Y ω ^ 2 ∂μ := by
        rw [variance_eq_integral hY.aemeasurable]
        simp [hμY]
      have hcov : cov[X, Y; μ] = ∫ ω, X ω * Y ω ∂μ := by
        rw [covariance]
        simp [hμX, hμY]
      have hcs : cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ] := by
        by_cases hVX0 : Var[X; μ] = 0
        · have hX0 : X =ᵐ[μ] 0 := by
            have hVX_int : ∫ ω, X ω ^ 2 ∂μ = 0 := hVX.symm.trans hVX0
            rw [integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (X ω))
              hX.integrable_sq] at hVX_int
            filter_upwards [hVX_int] with ω hω
            exact sq_eq_zero_iff.mp hω
          have hcov0 : cov[X, Y; μ] = 0 := by
            rw [hcov]
            refine integral_eq_zero_of_ae ?_
            filter_upwards [hX0] with ω hω
            simp [hω]
          simp [hcov0, hVX0]
        · have hVX_pos : 0 < Var[X; μ] := (variance_nonneg X μ).lt_of_ne' hVX0
          set c := cov[X, Y; μ]
          set v := Var[X; μ]
          have h1 : Integrable (fun ω ↦ c ^ 2 * X ω ^ 2) μ :=
            hX.integrable_sq.const_mul (c ^ 2)
          have h2 : Integrable (fun ω ↦ 2 * c * v * (X ω * Y ω)) μ :=
            (hX.integrable_mul hY).const_mul (2 * c * v)
          have h3 : Integrable (fun ω ↦ v ^ 2 * Y ω ^ 2) μ :=
            hY.integrable_sq.const_mul (v ^ 2)
          have h12 : Integrable (fun ω ↦ c ^ 2 * X ω ^ 2 - 2 * c * v * (X ω * Y ω)) μ := h1.sub h2
          have hnonneg : 0 ≤ ∫ ω, (c * X ω - v * Y ω) ^ 2 ∂μ :=
            integral_nonneg fun ω ↦ sq_nonneg _
          have hexp : ∫ ω, (c * X ω - v * Y ω) ^ 2 ∂μ =
              c ^ 2 * Var[X; μ] - 2 * c * v * cov[X, Y; μ] + v ^ 2 * Var[Y; μ] := by
            have heq : (fun ω ↦ (c * X ω - v * Y ω) ^ 2) =
                fun ω ↦ (c ^ 2 * X ω ^ 2 - 2 * c * v * (X ω * Y ω)) + v ^ 2 * Y ω ^ 2 := by
              ext ω; ring
            rw [heq, integral_add h12 h3, integral_sub h1 h2,
              integral_const_mul, integral_const_mul, integral_const_mul]
            dsimp only [c, v] at hVX hcov ⊢
            rw [hVX, hVY, hcov]
          rw [hexp] at hnonneg
          nlinarith
      rw [pearsonCorr_def, abs_div]
      set d := √Var[X; μ] * √Var[Y; μ]
      have hd_nonneg : 0 ≤ d := by positivity
      rw [abs_of_nonneg hd_nonneg]
      by_cases hd : d = 0
      · simp [hd]
      · rw [div_le_one (hd_nonneg.lt_of_ne' hd), ← Real.sqrt_sq_eq_abs]
        dsimp only [d]
        rw [← Real.sqrt_mul (variance_nonneg X μ)]
        exact Real.sqrt_le_sqrt hcs
    · have hY_int : Integrable Y μ := by
        by_contra hnot
        exact hμY (integral_undef hnot)
      have hVY_not_int : ¬ Integrable (fun ω ↦ (Y ω - μ[Y]) ^ 2) μ := by
        intro hint
        have hconst : Integrable (fun _ : Ω ↦ μ[Y] ^ 2) μ := by
          have heq : (fun _ : Ω ↦ μ[Y] ^ 2) =
              fun ω ↦ (Y ω - μ[Y]) ^ 2 - Y ω ^ 2 + 2 * μ[Y] * Y ω := by
            ext ω; ring
          rw [heq]
          exact (hint.sub hY.integrable_sq).add (hY_int.const_mul (2 * μ[Y]))
        rw [integrable_const_iff] at hconst
        rcases hconst with h0 | hfin
        · exact hμY (sq_eq_zero_iff.mp h0)
        · exact hμ hfin
      have hVY0 : Var[Y; μ] = 0 := by
        rw [variance_eq_integral hY.aemeasurable]
        exact integral_undef hVY_not_int
      simp [pearsonCorr_def, hVY0]
  · have hX_int : Integrable X μ := by
      by_contra hnot
      exact hμX (integral_undef hnot)
    have hVX_not_int : ¬ Integrable (fun ω ↦ (X ω - μ[X]) ^ 2) μ := by
      intro hint
      have hconst : Integrable (fun _ : Ω ↦ μ[X] ^ 2) μ := by
        have heq : (fun _ : Ω ↦ μ[X] ^ 2) =
            fun ω ↦ (X ω - μ[X]) ^ 2 - X ω ^ 2 + 2 * μ[X] * X ω := by
          ext ω; ring
        rw [heq]
        exact (hint.sub hX.integrable_sq).add (hX_int.const_mul (2 * μ[X]))
      rw [integrable_const_iff] at hconst
      rcases hconst with h0 | hfin
      · exact hμX (sq_eq_zero_iff.mp h0)
      · exact hμ hfin
    have hVX0 : Var[X; μ] = 0 := by
      rw [variance_eq_integral hX.aemeasurable]
      exact integral_undef hVX_not_int
    simp [pearsonCorr_def, hVX0]

private lemma bddAbove_hgrCandidateSet (A : Ω → α) (B : Ω → β) (μ : Measure Ω) :
    BddAbove (hgrCandidateSet A B μ) := by
  by_cases hμ : IsFiniteMeasure μ
  · exact bddAbove_hgrCandidateSet_of_isFiniteMeasure A B μ
  · refine ⟨1, ?_⟩
    rintro r ⟨f, g, _, _, hfA, hgB, rfl⟩
    exact (abs_le.mp (abs_pearsonCorr_le_one_of_not_isFiniteMeasure hμ hfA hgB)).2

/-- The HGR maximal correlation coefficient is always nonnegative. -/
theorem hgrCorr_nonneg (A : Ω → α) (B : Ω → β) (μ : Measure Ω) :
    0 ≤ hgrCorr A B μ := by
  rw [hgrCorr]
  exact le_csSup (bddAbove_hgrCandidateSet A B μ) (zero_mem_hgrCandidateSet A B μ)

/-- Under a finite measure, the HGR maximal correlation coefficient is at most `1`. -/
theorem hgrCorr_le_one (A : Ω → α) (B : Ω → β) (μ : Measure Ω) [IsFiniteMeasure μ] :
    hgrCorr A B μ ≤ 1 := by
  rw [hgrCorr]
  refine csSup_le (nonempty_hgrCandidateSet A B μ) ?_
  rintro r ⟨f, g, _, _, hfA, hgB, rfl⟩
  exact (pearsonCorr_mem_Icc hfA hgB).2

/-- Under a finite measure, the HGR maximal correlation coefficient lies in `[0, 1]`. -/
theorem hgrCorr_mem_Icc (A : Ω → α) (B : Ω → β) (μ : Measure Ω) [IsFiniteMeasure μ] :
    hgrCorr A B μ ∈ Set.Icc 0 1 :=
  ⟨hgrCorr_nonneg A B μ, hgrCorr_le_one A B μ⟩

/-- HGR maximal correlation is symmetric in its two random-element arguments. -/
theorem hgrCorr_comm (A : Ω → α) (B : Ω → β) (μ : Measure Ω) :
    hgrCorr A B μ = hgrCorr B A μ := by
  rw [hgrCorr, hgrCorr]
  congr 1
  ext r
  constructor
  · rintro ⟨f, g, hf, hg, hfA, hgB, hr⟩
    exact ⟨g, f, hg, hf, hgB, hfA, hr.trans (pearsonCorr_comm _ _ _)⟩
  · rintro ⟨g, f, hg, hf, hgB, hfA, hr⟩
    exact ⟨f, g, hf, hg, hfA, hgB, hr.trans (pearsonCorr_comm _ _ _)⟩

/-- Under a probability measure, any constant random element on the left has zero HGR maximal
correlation with any random element on the right. -/
@[simp]
theorem hgrCorr_const_left [IsProbabilityMeasure μ] (c : α) (B : Ω → β) :
    hgrCorr (fun _ : Ω ↦ c) B μ = 0 := by
  refine le_antisymm ?_ (hgrCorr_nonneg _ _ _)
  rw [hgrCorr]
  refine csSup_le (nonempty_hgrCandidateSet _ _ _) ?_
  rintro r ⟨f, g, _, _, _, _, rfl⟩
  change pearsonCorr (fun _ : Ω ↦ f c) (g ∘ B) μ ≤ 0
  simp

/-- Under a probability measure, any constant random element on the right has zero HGR maximal
correlation with any random element on the left. -/
@[simp]
theorem hgrCorr_const_right [IsProbabilityMeasure μ] (A : Ω → α) (c : β) :
    hgrCorr A (fun _ : Ω ↦ c) μ = 0 := by
  rw [hgrCorr_comm, hgrCorr_const_left]

/-- Under the zero measure, HGR maximal correlation vanishes for any pair of maps. -/
@[simp, grind =]
theorem hgrCorr_zero_measure (A : Ω → α) (B : Ω → β) :
    hgrCorr A B (0 : Measure Ω) = 0 := by
  refine le_antisymm ?_ (hgrCorr_nonneg _ _ _)
  rw [hgrCorr]
  refine csSup_le (nonempty_hgrCandidateSet _ _ _) ?_
  rintro r ⟨f, g, _, _, _, _, rfl⟩
  simp

/-- For square-integrable real-valued random variables under a finite measure, Pearson
correlation is bounded above by HGR maximal correlation. -/
theorem pearsonCorr_le_hgrCorr [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    pearsonCorr X Y μ ≤ hgrCorr X Y μ := by
  rw [hgrCorr]
  refine le_csSup (bddAbove_hgrCandidateSet_of_isFiniteMeasure X Y μ) ?_
  exact ⟨id, id, measurable_id, measurable_id, hX, hY, rfl⟩

/-- For square-integrable real-valued random variables under a finite measure, the
absolute value of Pearson correlation is bounded above by HGR maximal correlation. -/
theorem abs_pearsonCorr_le_hgrCorr [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |pearsonCorr X Y μ| ≤ hgrCorr X Y μ := by
  refine abs_le.mpr ⟨?_, pearsonCorr_le_hgrCorr hX hY⟩
  rw [neg_le, ← pearsonCorr_neg_left, hgrCorr]
  refine le_csSup (bddAbove_hgrCandidateSet_of_isFiniteMeasure X Y μ) ?_
  exact ⟨Neg.neg, id, measurable_neg, measurable_id, hX.neg, hY, rfl⟩

/-- If there exist measurable functions `f : α → ℝ` and `g : β → ℝ` such that `f ∘ A ∈ L²(μ)` has
strictly positive variance and `f ∘ A =ᵐ[μ] g ∘ B`, then `hgrCorr A B μ = 1`. -/
theorem hgrCorr_eq_one_of_ae_eq [IsFiniteMeasure μ] {A : Ω → α} {B : Ω → β}
    {f : α → ℝ} {g : β → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfA : MemLp (f ∘ A) 2 μ) (hV : 0 < Var[f ∘ A; μ]) (heq : f ∘ A =ᵐ[μ] g ∘ B) :
    hgrCorr A B μ = 1 := by
  refine le_antisymm (hgrCorr_le_one A B μ) ?_
  have hgB : MemLp (g ∘ B) 2 μ := hfA.ae_eq heq
  have hcorr : (1 : ℝ) = pearsonCorr (f ∘ A) (g ∘ B) μ := by
    rw [pearsonCorr_congr EventuallyEq.rfl heq.symm, pearsonCorr_self hfA hV]
  rw [hgrCorr]
  exact le_csSup (bddAbove_hgrCandidateSet_of_isFiniteMeasure A B μ)
    ⟨f, g, hf, hg, hfA, hgB, hcorr⟩

end MaximalCorrelation

/-! ### 2. Independence Characterization and Data-Processing Inequality -/

section IndependenceAndDataProcessing

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure Ω}

/-- Independent random elements have zero HGR maximal correlation. -/
theorem IndepFun.hgrCorr_eq_zero {A : Ω → α} {B : Ω → β} {μ : Measure Ω} (h : A ⟂ᵢ[μ] B) :
    hgrCorr A B μ = 0 := by
  refine le_antisymm ?_ (hgrCorr_nonneg A B μ)
  rw [hgrCorr]
  refine csSup_le (nonempty_hgrCandidateSet A B μ) ?_
  rintro r ⟨f, g, hf, hg, hfA, hgB, rfl⟩
  exact le_of_eq ((h.comp hf hg).pearsonCorr_eq_zero hfA hgB)

private lemma covariance_congr_left {X X' Y : Ω → ℝ} {μ : Measure Ω} (hX : X =ᵐ[μ] X') :
    cov[X, Y; μ] = cov[X', Y; μ] := by
  rw [covariance, covariance, integral_congr_ae hX]
  refine integral_congr_ae ?_
  filter_upwards [hX] with ω hω
  rw [hω]

private lemma covariance_congr_right {X Y Y' : Ω → ℝ} {μ : Measure Ω} (hY : Y =ᵐ[μ] Y') :
    cov[X, Y; μ] = cov[X, Y'; μ] := by
  rw [covariance, covariance, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hY] with ω hω
  rw [hω]

private lemma covariance_eq_zero_of_pearsonCorr_eq_zero [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hcorr : pearsonCorr X Y μ = 0) :
    cov[X, Y; μ] = 0 := by
  rw [pearsonCorr_def, div_eq_zero_iff, mul_eq_zero] at hcorr
  rcases hcorr with hcov | hVX | hVY
  · exact hcov
  · have hVX0 : Var[X; μ] = 0 := by
      have hsq := congrArg (fun x ↦ x ^ 2) hVX
      simpa [Real.sq_sqrt (variance_nonneg X μ)] using hsq
    rw [covariance_congr_left (ae_eq_integral_of_variance_eq_zero hX hVX0), covariance_const_left]
  · have hVY0 : Var[Y; μ] = 0 := by
      have hsq := congrArg (fun x ↦ x ^ 2) hVY
      simpa [Real.sq_sqrt (variance_nonneg Y μ)] using hsq
    rw [covariance_congr_right (ae_eq_integral_of_variance_eq_zero hY hVY0), covariance_const_right]

/-- **Rényi's independence characterization**: on a probability space, two measurable random
elements have zero HGR maximal correlation if and only if they are independent. -/
theorem hgrCorr_eq_zero_iff_indepFun [IsProbabilityMeasure μ] {A : Ω → α} {B : Ω → β}
    (hA : Measurable A) (hB : Measurable B) :
    hgrCorr A B μ = 0 ↔ A ⟂ᵢ[μ] B := by
  refine ⟨fun h0 ↦ ?_, IndepFun.hgrCorr_eq_zero⟩
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro E F hE hF
  set f : α → ℝ := E.indicator 1
  set g : β → ℝ := F.indicator 1
  have hf : Measurable f := measurable_const.indicator hE
  have hg : Measurable g := measurable_const.indicator hF
  have hfA_eq : f ∘ A = (A ⁻¹' E).indicator (1 : Ω → ℝ) := by
    ext ω
    rfl
  have hgB_eq : g ∘ B = (B ⁻¹' F).indicator (1 : Ω → ℝ) := by
    ext ω
    rfl
  have hAE : MeasurableSet (A ⁻¹' E) := hA hE
  have hBF : MeasurableSet (B ⁻¹' F) := hB hF
  have hfA : MemLp (f ∘ A) 2 μ := by
    rw [hfA_eq]
    exact memLp_indicator_const 2 hAE.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top μ _))
  have hgB : MemLp (g ∘ B) 2 μ := by
    rw [hgB_eq]
    exact memLp_indicator_const 2 hBF.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top μ _))
  have hle : pearsonCorr (f ∘ A) (g ∘ B) μ ≤ 0 := by
    rw [← h0, hgrCorr]
    exact le_csSup (bddAbove_hgrCandidateSet A B μ) ⟨f, g, hf, hg, hfA, hgB, rfl⟩
  have hge : 0 ≤ pearsonCorr (f ∘ A) (g ∘ B) μ := by
    have hneg_le : pearsonCorr ((-f) ∘ A) (g ∘ B) μ ≤ 0 := by
      rw [← h0, hgrCorr]
      exact le_csSup (bddAbove_hgrCandidateSet A B μ)
        ⟨-f, g, hf.neg, hg, hfA.neg, hgB, rfl⟩
    change pearsonCorr (-(f ∘ A)) (g ∘ B) μ ≤ 0 at hneg_le
    rw [pearsonCorr_neg_left] at hneg_le
    linarith
  have hcorr0 : pearsonCorr (f ∘ A) (g ∘ B) μ = 0 := le_antisymm hle hge
  have hcov0 : cov[f ∘ A, g ∘ B; μ] = 0 := covariance_eq_zero_of_pearsonCorr_eq_zero hfA hgB hcorr0
  rw [covariance_eq_sub hfA hgB, hfA_eq, hgB_eq] at hcov0
  have hprod_ind : (A ⁻¹' E).indicator (1 : Ω → ℝ) * (B ⁻¹' F).indicator (1 : Ω → ℝ) =
      (A ⁻¹' E ∩ B ⁻¹' F).indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases h1 : ω ∈ A ⁻¹' E <;> by_cases h2 : ω ∈ B ⁻¹' F <;> simp [h1, h2]
  rw [hprod_ind, integral_indicator_one (hAE.inter hBF), integral_indicator_one hAE,
    integral_indicator_one hBF, sub_eq_zero] at hcov0
  have hreal : ENNReal.ofReal (μ.real (A ⁻¹' E ∩ B ⁻¹' F)) =
      ENNReal.ofReal (μ.real (A ⁻¹' E) * μ.real (B ⁻¹' F)) :=
    congrArg ENNReal.ofReal hcov0
  simp only [Measure.real_def] at hreal
  rwa [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top μ _),
    ENNReal.ofReal_toReal (measure_ne_top μ _), ENNReal.ofReal_toReal (measure_ne_top μ _)] at hreal

/-- **Data-processing inequality for HGR maximal correlation**: post-composing random elements
with measurable maps cannot increase their HGR maximal correlation. -/
theorem hgrCorr_comp_le {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    {A : Ω → α} {B : Ω → β} {φ : α → γ} {ψ : β → δ} {μ : Measure Ω}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    hgrCorr (φ ∘ A) (ψ ∘ B) μ ≤ hgrCorr A B μ := by
  rw [hgrCorr, hgrCorr]
  refine csSup_le_csSup (bddAbove_hgrCandidateSet A B μ)
    (nonempty_hgrCandidateSet (φ ∘ A) (ψ ∘ B) μ) ?_
  rintro r ⟨f, g, hf, hg, hfA, hgB, hr⟩
  exact ⟨f ∘ φ, g ∘ ψ, hf.comp hφ, hg.comp hψ, hfA, hgB, hr⟩

/-- Post-composing the left random element with a measurable map cannot increase HGR maximal
correlation. -/
theorem hgrCorr_comp_left_le {γ : Type*} [MeasurableSpace γ]
    {A : Ω → α} {B : Ω → β} {φ : α → γ} {μ : Measure Ω} (hφ : Measurable φ) :
    hgrCorr (φ ∘ A) B μ ≤ hgrCorr A B μ :=
  hgrCorr_comp_le (ψ := id) hφ measurable_id

/-- Post-composing the right random element with a measurable map cannot increase HGR maximal
correlation. -/
theorem hgrCorr_comp_right_le {δ : Type*} [MeasurableSpace δ]
    {A : Ω → α} {B : Ω → β} {ψ : β → δ} {μ : Measure Ω} (hψ : Measurable ψ) :
    hgrCorr A (ψ ∘ B) μ ≤ hgrCorr A B μ :=
  hgrCorr_comp_le (φ := id) measurable_id hψ

/-- HGR maximal correlation is invariant under post-composition with measurable equivalences. -/
theorem hgrCorr_comp_equiv {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    (e₁ : α ≃ᵐ γ) (e₂ : β ≃ᵐ δ) (A : Ω → α) (B : Ω → β) (μ : Measure Ω) :
    hgrCorr (e₁ ∘ A) (e₂ ∘ B) μ = hgrCorr A B μ := by
  refine le_antisymm (hgrCorr_comp_le e₁.measurable e₂.measurable) ?_
  have h1 : A = e₁.symm ∘ (e₁ ∘ A) := by
    ext ω
    simp
  have h2 : B = e₂.symm ∘ (e₂ ∘ B) := by
    ext ω
    simp
  conv_lhs => rw [h1, h2]
  exact hgrCorr_comp_le e₁.symm.measurable e₂.symm.measurable

end IndependenceAndDataProcessing

/-! ### 3. Standardized Univariate Least-Squares Equivalence -/

section StandardizedLeastSquares

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Standardized univariate least-squares decomposition**: for square-integrable real random
variables `X` and `Y` with strictly positive variances under a probability measure `μ`, the
expected squared error of predicting the standardized variable `(Y - μ[Y]) / √Var[Y; μ]` by
`r * ((X - μ[X]) / √Var[X; μ])` decomposes orthogonally into `(r - ρ)² + (1 - ρ²)`, where
`ρ = pearsonCorr X Y μ`. -/
theorem integral_standardized_sub_sq [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hVX : 0 < Var[X; μ]) (hVY : 0 < Var[Y; μ])
    (r : ℝ) :
    ∫ ω, (r * ((X ω - ∫ ω', X ω' ∂μ) / √Var[X; μ]) -
      (Y ω - ∫ ω', Y ω' ∂μ) / √Var[Y; μ]) ^ 2 ∂μ =
      (r - pearsonCorr X Y μ) ^ 2 + (1 - pearsonCorr X Y μ ^ 2) := by
  set mX := ∫ ω', X ω' ∂μ
  set mY := ∫ ω', Y ω' ∂μ
  set sX := √Var[X; μ]
  set sY := √Var[Y; μ]
  have hsX_pos : 0 < sX := Real.sqrt_pos.mpr hVX
  have hsY_pos : 0 < sY := Real.sqrt_pos.mpr hVY
  have hsX_sq : sX ^ 2 = Var[X; μ] := Real.sq_sqrt hVX.le
  have hsY_sq : sY ^ 2 = Var[Y; μ] := Real.sq_sqrt hVY.le
  have hXc : MemLp (fun ω ↦ X ω - mX) 2 μ := hX.sub (memLp_const mX)
  have hYc : MemLp (fun ω ↦ Y ω - mY) 2 μ := hY.sub (memLp_const mY)
  have h1 : Integrable (fun ω ↦ (r ^ 2 / sX ^ 2) * (X ω - mX) ^ 2) μ :=
    hXc.integrable_sq.const_mul (r ^ 2 / sX ^ 2)
  have h2 : Integrable (fun ω ↦ (2 * r / (sX * sY)) * ((X ω - mX) * (Y ω - mY))) μ :=
    (hXc.integrable_mul hYc).const_mul (2 * r / (sX * sY))
  have h3 : Integrable (fun ω ↦ (1 / sY ^ 2) * (Y ω - mY) ^ 2) μ :=
    hYc.integrable_sq.const_mul (1 / sY ^ 2)
  have h12 : Integrable (fun ω ↦ (r ^ 2 / sX ^ 2) * (X ω - mX) ^ 2 -
      (2 * r / (sX * sY)) * ((X ω - mX) * (Y ω - mY))) μ := h1.sub h2
  have hexpand : (fun ω ↦ (r * ((X ω - mX) / sX) - (Y ω - mY) / sY) ^ 2) =
      fun ω ↦ ((r ^ 2 / sX ^ 2) * (X ω - mX) ^ 2 -
        (2 * r / (sX * sY)) * ((X ω - mX) * (Y ω - mY))) +
        (1 / sY ^ 2) * (Y ω - mY) ^ 2 := by
    ext ω
    field_simp [hsX_pos.ne', hsY_pos.ne']
    ring
  rw [hexpand, integral_add h12 h3, integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    ← variance_eq_integral hX.aemeasurable, ← variance_eq_integral hY.aemeasurable]
  change (r ^ 2 / sX ^ 2) * Var[X; μ] - (2 * r / (sX * sY)) * cov[X, Y; μ] +
    (1 / sY ^ 2) * Var[Y; μ] = (r - pearsonCorr X Y μ) ^ 2 + (1 - pearsonCorr X Y μ ^ 2)
  rw [hsX_sq, hsY_sq, div_mul_cancel₀ _ hVX.ne', div_mul_cancel₀ _ hVY.ne', pearsonCorr_def]
  have hcov_div : (2 * r / (sX * sY)) * cov[X, Y; μ] =
      2 * r * (cov[X, Y; μ] / (sX * sY)) := by
    ring
  rw [hcov_div]
  ring

/-- Pearson linear correlation `pearsonCorr X Y μ` uniquely minimizes the standardized univariate
least-squares objective over all slopes `r : ℝ`. -/
theorem pearsonCorr_eq_argmin_leastSquares [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hVX : 0 < Var[X; μ]) (hVY : 0 < Var[Y; μ])
    (r : ℝ) :
    ∫ ω, (pearsonCorr X Y μ * ((X ω - ∫ ω', X ω' ∂μ) / √Var[X; μ]) -
      (Y ω - ∫ ω', Y ω' ∂μ) / √Var[Y; μ]) ^ 2 ∂μ ≤
      ∫ ω, (r * ((X ω - ∫ ω', X ω' ∂μ) / √Var[X; μ]) -
        (Y ω - ∫ ω', Y ω' ∂μ) / √Var[Y; μ]) ^ 2 ∂μ := by
  rw [integral_standardized_sub_sq hX hY hVX hVY (pearsonCorr X Y μ),
    integral_standardized_sub_sq hX hY hVX hVY r]
  have hsq : 0 ≤ (r - pearsonCorr X Y μ) ^ 2 := sq_nonneg _
  linarith

/-- Squared Pearson correlation strictly exceeds `c` if and only if the minimum standardized
least-squares risk is strictly less than `1 - c`. -/
theorem pearsonCorr_sq_gt_iff_leastSquares_lt [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hVX : 0 < Var[X; μ]) (hVY : 0 < Var[Y; μ])
    (c : ℝ) :
    c < pearsonCorr X Y μ ^ 2 ↔
      ∫ ω, (pearsonCorr X Y μ * ((X ω - ∫ ω', X ω' ∂μ) / √Var[X; μ]) -
        (Y ω - ∫ ω', Y ω' ∂μ) / √Var[Y; μ]) ^ 2 ∂μ < 1 - c := by
  rw [integral_standardized_sub_sq hX hY hVX hVY (pearsonCorr X Y μ)]
  constructor <;> intro h <;> linarith

/-- Squared Pearson correlation is strictly positive if and only if linear regression on the
standardized predictor achieves expected squared error strictly below the unit baseline `1`. -/
theorem pearsonCorr_sq_pos_iff_leastSquares_lt_one [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hVX : 0 < Var[X; μ]) (hVY : 0 < Var[Y; μ]) :
    0 < pearsonCorr X Y μ ^ 2 ↔
      ∫ ω, (pearsonCorr X Y μ * ((X ω - ∫ ω', X ω' ∂μ) / √Var[X; μ]) -
        (Y ω - ∫ ω', Y ω' ∂μ) / √Var[Y; μ]) ^ 2 ∂μ < 1 := by
  simpa using pearsonCorr_sq_gt_iff_leastSquares_lt hX hY hVX hVY 0

end StandardizedLeastSquares

/-! ### 4. Nontrivial Two-Point Witnesses -/

section Witnesses

/-- Under `fairBoolMeasure`, the Rademacher variable `rademacherBool` attains maximal HGR
correlation `1` with itself. -/
theorem hgrCorr_rademacherBool_self :
    hgrCorr rademacherBool rademacherBool fairBoolMeasure = 1 :=
  hgrCorr_eq_one_of_ae_eq measurable_id measurable_id memLp_rademacherBool
    variance_rademacherBool_pos EventuallyEq.rfl

/-- Under `fairBoolMeasure`, `rademacherBool` and `-rademacherBool` attain maximal HGR
correlation `+1` (in contrast to their Pearson correlation `-1`). -/
theorem hgrCorr_rademacherBool_neg :
    hgrCorr rademacherBool (-rademacherBool) fairBoolMeasure = 1 :=
  hgrCorr_eq_one_of_ae_eq measurable_id measurable_neg memLp_rademacherBool
    variance_rademacherBool_pos (.of_forall fun b ↦ by simp)

/-- Coordinate projections on `Bool × Bool` under the product measure
`fairBoolMeasure.prod fairBoolMeasure` have zero HGR maximal correlation. -/
theorem hgrCorr_indep_prod :
    hgrCorr Prod.fst Prod.snd (fairBoolMeasure.prod fairBoolMeasure) = 0 := by
  have hindep : (Prod.fst : Bool × Bool → Bool) ⟂ᵢ[fairBoolMeasure.prod fairBoolMeasure]
      Prod.snd := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    have hpre1 : (Prod.fst : Bool × Bool → Bool) ⁻¹' s = s ×ˢ Set.univ := by
      ext p; simp
    have hpre2 : (Prod.snd : Bool × Bool → Bool) ⁻¹' t = Set.univ ×ˢ t := by
      ext p; simp
    have hinter : (s ×ˢ (Set.univ : Set Bool)) ∩ ((Set.univ : Set Bool) ×ˢ t) = s ×ˢ t := by
      ext p; simp
    rw [hpre1, hpre2, hinter, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, mul_one, one_mul]
  exact hindep.hgrCorr_eq_zero

/-- Non-vacuity witness: there exists a pair of random variables on `(Bool, fairBoolMeasure)`
attaining `hgrCorr = 1`. -/
theorem exists_hgrCorr_eq_one :
    ∃ A B : Bool → ℝ, hgrCorr A B fairBoolMeasure = 1 :=
  ⟨rademacherBool, rademacherBool, hgrCorr_rademacherBool_self⟩

/-- Non-tautology witness: there exists a pair of random elements on
`(Bool × Bool, fairBoolMeasure.prod fairBoolMeasure)` attaining `hgrCorr = 0`. -/
theorem exists_hgrCorr_eq_zero :
    ∃ A B : Bool × Bool → Bool,
      hgrCorr A B (fairBoolMeasure.prod fairBoolMeasure) = 0 :=
  ⟨Prod.fst, Prod.snd, hgrCorr_indep_prod⟩

end Witnesses

end ProbabilityTheory

end
