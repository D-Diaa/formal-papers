module

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import PaperLib.Statistics.Resampling.Bootstrap
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Basic.Real.Basic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Categorical.Basic
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Pearson Chi-Squared Statistics and Balakrishnan–Wasserman Tail Bounds

General and uniform Pearson chi-squared goodness-of-fit statistics on a finite category space
`ι`, algebraic and measurability properties, exact second-moment U-statistic decomposition for
centered weighted multinomial deviations, and the Balakrishnan–Wasserman finite-sample tail bound:

1. `ProbabilityTheory.pearsonChiSquaredStat` and `ProbabilityTheory.pearsonUniformStat`, together
   with definitional unfolding, `@[simp, grind =]` pointwise evaluation, nonnegativity, zero-trial
   vanishing, uniform simplex coincidence, `matrixQuadForm` bridge, and measurability.
2. Exact U-statistic second-moment identity and upper bound on `multinomialMeasure n p`:
   `ProbabilityTheory.integral_weightedChiSquaredContrast_sq_eq` and
   `ProbabilityTheory.integral_weightedChiSquaredContrast_sq_le`.
3. `ProbabilityTheory.balakrishnanWasserman_weighted_chiSquared_le`: finite-sample Chebyshev tail
   bound for weighted centered multinomial sums under arbitrary cell weights `a : ι → ℝ≥0`.
4. `ProbabilityTheory.exists_nontrivial_balakrishnanWasserman_witness`: non-vacuity witness on
   `Fin 2`.

## Main declarations

* `ProbabilityTheory.pearsonChiSquaredStat`, `ProbabilityTheory.pearsonUniformStat`,
  `ProbabilityTheory.pearsonChiSquaredStat_uniformStdSimplex`,
  `ProbabilityTheory.pearsonChiSquaredStat_eq_matrixQuadForm`
* `ProbabilityTheory.integral_weightedChiSquaredContrast_sq_eq`,
  `ProbabilityTheory.integral_weightedChiSquaredContrast_sq_le`
* `ProbabilityTheory.balakrishnanWasserman_weighted_chiSquared_le`
* `ProbabilityTheory.exists_nontrivial_balakrishnanWasserman_witness`
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Pearson Chi-Squared and Uniform Goodness-of-Fit Statistics -/

section DefinitionsAndAlgebra

variable {ι : Type*} [Fintype ι]

/-- **Pearson's chi-squared goodness-of-fit statistic** for sample size `n`, null cell
probabilities `q : Convexity.StdSimplex ℝ≥0 ι`, and observed category counts `w : ι → ℕ`.
Cells with `q.weights i = 0` contribute `0`. -/
def pearsonChiSquaredStat (n : ℕ) (q : Convexity.StdSimplex ℝ≥0 ι) (w : ι → ℕ) : ℝ :=
  ∑ i : ι, if 0 < (q.weights i : ℝ) then
    ((w i : ℝ) - (n : ℝ) * q.weights i) ^ 2 / ((n : ℝ) * q.weights i) else 0

/-- Unfolding lemma for `ProbabilityTheory.pearsonChiSquaredStat`. -/
theorem pearsonChiSquaredStat_def (n : ℕ) (q : Convexity.StdSimplex ℝ≥0 ι) :
    pearsonChiSquaredStat n q = fun w ↦ ∑ i : ι, if 0 < (q.weights i : ℝ) then
      ((w i : ℝ) - (n : ℝ) * q.weights i) ^ 2 / ((n : ℝ) * q.weights i) else 0 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.pearsonChiSquaredStat`. -/
@[simp, grind =]
theorem pearsonChiSquaredStat_apply (n : ℕ) (q : Convexity.StdSimplex ℝ≥0 ι) (w : ι → ℕ) :
    pearsonChiSquaredStat n q w = ∑ i : ι, if 0 < (q.weights i : ℝ) then
      ((w i : ℝ) - (n : ℝ) * q.weights i) ^ 2 / ((n : ℝ) * q.weights i) else 0 := by rfl

/-- **Uniform Pearson goodness-of-fit statistic** `(L / n) ∑ i, (w i - n / L)^2` on a finite
category space `ι` of cardinality `L = Fintype.card ι`. -/
def pearsonUniformStat (n : ℕ) (w : ι → ℕ) : ℝ :=
  ((Fintype.card ι : ℝ) / (n : ℝ)) *
    ∑ i : ι, ((w i : ℝ) - (n : ℝ) / Fintype.card ι) ^ 2

/-- Unfolding lemma for `ProbabilityTheory.pearsonUniformStat`. -/
theorem pearsonUniformStat_def (n : ℕ) : pearsonUniformStat (ι := ι) n = fun w ↦
    ((Fintype.card ι : ℝ) / (n : ℝ)) *
      ∑ i : ι, ((w i : ℝ) - (n : ℝ) / Fintype.card ι) ^ 2 := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.pearsonUniformStat`. -/
@[simp, grind =]
theorem pearsonUniformStat_apply (n : ℕ) (w : ι → ℕ) : pearsonUniformStat n w =
    ((Fintype.card ι : ℝ) / (n : ℝ)) *
      ∑ i : ι, ((w i : ℝ) - (n : ℝ) / Fintype.card ι) ^ 2 := by
  rfl

/-- `ProbabilityTheory.pearsonChiSquaredStat` is always nonnegative. -/
theorem pearsonChiSquaredStat_nonneg (n : ℕ) (q : Convexity.StdSimplex ℝ≥0 ι) (w : ι → ℕ) :
    0 ≤ pearsonChiSquaredStat n q w :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- `ProbabilityTheory.pearsonUniformStat` is always nonnegative. -/
theorem pearsonUniformStat_nonneg (n : ℕ) (w : ι → ℕ) : 0 ≤ pearsonUniformStat n w := by
  rw [pearsonUniformStat_apply]; positivity

/-- At zero sample size `n = 0`, `ProbabilityTheory.pearsonChiSquaredStat` vanishes. -/
theorem pearsonChiSquaredStat_zero (q : Convexity.StdSimplex ℝ≥0 ι) (w : ι → ℕ) :
    pearsonChiSquaredStat 0 q w = 0 := by simp [pearsonChiSquaredStat_apply]

/-- At zero sample size `n = 0`, `ProbabilityTheory.pearsonUniformStat` vanishes. -/
theorem pearsonUniformStat_zero (w : ι → ℕ) : pearsonUniformStat (ι := ι) 0 w = 0 := by
  simp [pearsonUniformStat_apply]

/-- When all cell weights of `q` equal `1 / Fintype.card ι`,
`ProbabilityTheory.pearsonChiSquaredStat` coincides with
`ProbabilityTheory.pearsonUniformStat`. -/
theorem pearsonChiSquaredStat_uniform (n : ℕ) (q : Convexity.StdSimplex ℝ≥0 ι)
    (hq : ∀ i : ι, (q.weights i : ℝ) = 1 / (Fintype.card ι : ℝ)) (w : ι → ℕ) :
    pearsonChiSquaredStat n q w = pearsonUniformStat n w := by
  let _ : Nonempty ι := q.nonempty
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pearsonChiSquaredStat_zero, pearsonUniformStat_zero]
  · have hLpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    rw [pearsonChiSquaredStat_apply, pearsonUniformStat_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hq_pos
    · rw [hq i]; field_simp [hLpos.ne', (Nat.cast_pos.mpr hn).ne']
    · exact absurd (by rw [hq i]; exact div_pos one_pos hLpos) hq_pos

/-- Specialization of `ProbabilityTheory.pearsonChiSquaredStat_uniform` to
`ProbabilityTheory.uniformStdSimplex`. -/
theorem pearsonChiSquaredStat_uniformStdSimplex [Nonempty ι] (n : ℕ) (w : ι → ℕ) :
    pearsonChiSquaredStat n (uniformStdSimplex ι) w = pearsonUniformStat n w :=
  pearsonChiSquaredStat_uniform n (uniformStdSimplex ι)
    (fun i ↦ by simp [uniformStdSimplex_weights, one_div]) w

/-- For strictly positive null weights `q`, `pearsonChiSquaredStat n q w` equals the
Mahalanobis-diagonal quadratic form `matrixQuadForm D (v w)`. -/
theorem pearsonChiSquaredStat_eq_matrixQuadForm [DecidableEq ι] (n : ℕ)
    {q : Convexity.StdSimplex ℝ≥0 ι} (hq : ∀ i, 0 < q.weights i) (w : ι → ℕ) :
    pearsonChiSquaredStat n q w =
      matrixQuadForm (Matrix.diagonal fun i : ι ↦ ((n : ℝ) * q.weights i)⁻¹)
        (WithLp.toLp 2 fun i : ι ↦ (w i : ℝ) - (n : ℝ) * q.weights i) := by
  rw [pearsonChiSquaredStat_apply, matrixQuadForm_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hq_pos
  · simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal]
    change ((w i : ℝ) - (n : ℝ) * q.weights i) ^ 2 / ((n : ℝ) * q.weights i) =
      (((n : ℝ) * q.weights i)⁻¹ * ((w i : ℝ) - (n : ℝ) * q.weights i)) *
        ((w i : ℝ) - (n : ℝ) * q.weights i)
    ring
  · exact absurd (NNReal.coe_pos.mpr (hq i)) hq_pos

/-- Measurability of `ProbabilityTheory.pearsonChiSquaredStat` on count vectors `ι → ℕ`. -/
@[fun_prop]
theorem measurable_pearsonChiSquaredStat (n : ℕ) (q : Convexity.StdSimplex ℝ≥0 ι) :
    Measurable (pearsonChiSquaredStat n q) := by
  rw [pearsonChiSquaredStat_def]; refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  split_ifs
  · exact (((measurable_from_top.comp (measurable_pi_apply i)).sub
      measurable_const).pow_const 2).div_const _
  · exact measurable_const

/-- Measurability of `ProbabilityTheory.pearsonUniformStat` on count vectors `ι → ℕ`. -/
@[fun_prop]
theorem measurable_pearsonUniformStat (n : ℕ) :
    Measurable (pearsonUniformStat (ι := ι) n) := by
  rw [pearsonUniformStat_def]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    (((measurable_from_top.comp (measurable_pi_apply i)).sub
      measurable_const).pow_const 2)).const_mul _

end DefinitionsAndAlgebra

/-! ### 2. U-Statistic Second-Moment Decomposition & Balakrishnan–Wasserman Tail Bound -/

section BalakrishnanWasserman

private def bwCardCount {ι : Type*} [DecidableEq ι] (n : ℕ)
    (x : Fin n → ι) (i : ι) : ℕ := (Finset.univ.filter fun j : Fin n ↦ x j = i).card

private def catPhi {ι : Type*} [DecidableEq ι] (p : Convexity.StdSimplex ℝ≥0 ι) (u i : ι) : ℝ :=
  (if u = i then (1 : ℝ) else 0) - (p.weights i : ℝ)

private def bwKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (a : ι → ℝ≥0) (u v : ι) : ℝ :=
  ∑ i : ι, (a i : ℝ) * catPhi p u i * catPhi p v i

private def bwDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (a : ι → ℝ≥0) (u : ι) : ℝ :=
  -2 * ∑ i : ι, (a i : ℝ) * (p.weights i : ℝ) * catPhi p u i

private lemma measurableSet_pi_eval_eq {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} (j : Fin n) (i : ι) :
    MeasurableSet {x : Fin n → ι | x j = i} :=
  show MeasurableSet ((fun x : Fin n → ι ↦ x j) ⁻¹' ({i} : Set ι)) from
    measurable_pi_apply j (measurableSet_singleton i)

private lemma measurable_bwCardCount {ι : Type*} [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ) :
    Measurable (bwCardCount (ι := ι) n) := by
  refine .of_eval fun i ↦ ?_
  rw [show (fun x : Fin n → ι ↦ bwCardCount n x i) = fun x ↦
      ∑ j : Fin n, if x j = i then (1 : ℕ) else 0 from funext fun x ↦ Finset.card_filter _ _]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    Measurable.ite (measurableSet_pi_eval_eq j i) measurable_const measurable_const

private lemma map_bwCardCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    (Measure.pi fun _ : Fin n ↦ categoricalMeasure p).map (bwCardCount n) =
      multinomialMeasure n p := by
  change (Measure.pi fun _ : Fin n ↦ categoricalMeasure p).map
      (fun x i ↦ (Finset.univ.filter fun j : Fin n ↦ x j = i).card) =
    multinomialMeasure n p
  simpa only [Fintype.card_fin] using map_card_filter_pi_categoricalMeasure (J := Fin n) p

private lemma integral_eval_pi_categorical {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} (p : Convexity.StdSimplex ℝ≥0 ι) (j : Fin n)
    (f : ι → ℝ) :
    ∫ x, f (x j) ∂Measure.pi (fun _ : Fin n ↦ categoricalMeasure p) =
      ∫ u, f u ∂categoricalMeasure p := by
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ categoricalMeasure p) j
  rw [← integral_map hmp.measurable.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    hmp.map_eq]

private lemma bwKernel_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (a : ι → ℝ≥0) (u v : ι) :
    bwKernel p a u v = bwKernel p a v u := Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bwCardCount_cast_sub {ι : Type*} [DecidableEq ι] (n : ℕ)
    (p : Convexity.StdSimplex ℝ≥0 ι) (x : Fin n → ι) (i : ι) :
    (bwCardCount n x i : ℝ) - (n : ℝ) * (p.weights i : ℝ) = ∑ j : Fin n, catPhi p (x j) i := by
  simp only [bwCardCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, catPhi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private lemma bwWeightedCentered_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (p : Convexity.StdSimplex ℝ≥0 ι) (a : ι → ℝ≥0) (x : Fin n → ι) :
    ∑ i : ι, (a i : ℝ) *
        (((bwCardCount n x i : ℝ) - (n : ℝ) * p.weights i) ^ 2 - (bwCardCount n x i : ℝ) +
          (n : ℝ) * (p.weights i : ℝ) ^ 2) =
      (∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, bwKernel p a (x j) (x k)) +
        (∑ j : Fin n, bwDiag p a (x j)) := by
  have hterm (i : ι) :
      ((bwCardCount n x i : ℝ) - (n : ℝ) * p.weights i) ^ 2 - (bwCardCount n x i : ℝ) +
          (n : ℝ) * (p.weights i : ℝ) ^ 2 =
        (∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, catPhi p (x j) i * catPhi p (x k) i) -
          2 * (p.weights i : ℝ) * (∑ j : Fin n, catPhi p (x j) i) := by
    rw [bwCardCount_cast_sub, sq, Finset.sum_mul_sum]
    have hsplit : (∑ j : Fin n, ∑ k : Fin n, catPhi p (x j) i * catPhi p (x k) i) =
        (∑ j : Fin n, catPhi p (x j) i ^ 2) +
          (∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, catPhi p (x j) i * catPhi p (x k) i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [sq, ← Finset.add_sum_erase Finset.univ
          (fun k ↦ catPhi p (x j) i * catPhi p (x k) i) (Finset.mem_univ j)]
    have hcard : (bwCardCount n x i : ℝ) = ∑ j : Fin n, if x j = i then (1 : ℝ) else 0 := by
      simp only [bwCardCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
    have hpw : ∀ j : Fin n, catPhi p (x j) i ^ 2 - (if x j = i then (1 : ℝ) else 0) =
        -2 * (p.weights i : ℝ) * catPhi p (x j) i - (p.weights i : ℝ) ^ 2 := fun j ↦ by
      by_cases h : x j = i <;> simp [catPhi, h] <;> ring
    have hdiag : (∑ j : Fin n, catPhi p (x j) i ^ 2) -
        (∑ j : Fin n, if x j = i then (1 : ℝ) else 0) =
        -2 * (p.weights i : ℝ) * (∑ j : Fin n, catPhi p (x j) i) -
          (n : ℝ) * (p.weights i : ℝ) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      simp only [hpw, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    rw [hsplit, hcard]; linarith
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ i : ι, (a i : ℝ) * ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
      catPhi p (x j) i * catPhi p (x k) i) =
      ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, bwKernel p a (x j) (x k) := by
    simp_rw [bwKernel, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ i : ι, (a i : ℝ) * (2 * (p.weights i : ℝ) * ∑ j : Fin n, catPhi p (x j) i)) =
      -(∑ j : Fin n, bwDiag p a (x j)) := by
    simp_rw [bwDiag, Finset.mul_sum, ← Finset.sum_neg_distrib]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; ring

private lemma bwDiag_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (a : ι → ℝ≥0) (u : ι) : bwDiag p a u =
      -2 * ((a u : ℝ) * (p.weights u : ℝ) - ∑ i : ι, (a i : ℝ) * (p.weights i : ℝ) ^ 2) := by
  have h : ∀ i : ι, (a i : ℝ) * (p.weights i : ℝ) * catPhi p u i =
      (if u = i then (a u : ℝ) * (p.weights u : ℝ) else 0) -
        (a i : ℝ) * (p.weights i : ℝ) ^ 2 := fun i ↦ by
    by_cases hui : u = i <;> [subst hui; skip] <;> simp [catPhi, *] <;> ring
  simp only [bwDiag, h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma integral_catPhi {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : Convexity.StdSimplex ℝ≥0 ι) (i : ι) :
    ∫ u, catPhi p u i ∂categoricalMeasure p = 0 := by
  have htot : ∑ u : ι, (p.weights u : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  simp [integral_categoricalMeasure, catPhi, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, htot]

private lemma integral_catPhi_mul_catPhi {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (i₁ i₂ : ι) :
    ∫ u, catPhi p u i₁ * catPhi p u i₂ ∂categoricalMeasure p =
      (if i₁ = i₂ then (p.weights i₁ : ℝ) else 0) - (p.weights i₁ : ℝ) * (p.weights i₂ : ℝ) := by
  rw [integral_categoricalMeasure]
  have htot : ∑ u : ι, (p.weights u : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  have h1 : ∀ u : ι, (p.weights u : ℝ) • (catPhi p u i₁ * catPhi p u i₂) =
      (if u = i₁ ∧ u = i₂ then (p.weights i₁ : ℝ) else 0) -
        (if u = i₁ then (p.weights i₁ : ℝ) * (p.weights i₂ : ℝ) else 0) -
        (if u = i₂ then (p.weights i₁ : ℝ) * (p.weights i₂ : ℝ) else 0) +
        (p.weights u : ℝ) * ((p.weights i₁ : ℝ) * (p.weights i₂ : ℝ)) := fun u ↦ by
    by_cases h₁ : u = i₁ <;> by_cases h₂ : u = i₂ <;>
      [subst h₁ h₂; subst h₁; subst h₂; skip] <;> simp [catPhi, *] <;> ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, htot, one_mul]
  have ha : ∑ u : ι, (if u = i₁ ∧ u = i₂ then (p.weights i₁ : ℝ) else 0) =
      if i₁ = i₂ then (p.weights i₁ : ℝ) else 0 := by
    by_cases hij : i₁ = i₂
    · subst hij; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      exact Finset.sum_eq_zero fun u _ ↦
        ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) hij
  rw [ha]; ring

private lemma integral_bwKernel_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (a : ι → ℝ≥0) (v : ι) :
    ∫ u, bwKernel p a u v ∂categoricalMeasure p = 0 := by
  simp_rw [bwKernel, mul_right_comm _ _ (catPhi p v _)]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, integral_catPhi, mul_zero]

private lemma integral_bwDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (a : ι → ℝ≥0) :
    ∫ u, bwDiag p a u ∂categoricalMeasure p = 0 := by
  simp only [bwDiag, integral_const_mul]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  simp [integral_const_mul, integral_catPhi]

private lemma integral_pi_update_eq_zero {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {n : ℕ} (p : Convexity.StdSimplex ℝ≥0 ι) (r : Fin n)
    {F : (Fin n → ι) → ℝ} (hF : Integrable F (Measure.pi fun _ : Fin n ↦ categoricalMeasure p))
    (hzero : ∀ x : Fin n → ι, ∫ y, F (Function.update x r y) ∂categoricalMeasure p = 0) :
    ∫ x, F x ∂Measure.pi (fun _ : Fin n ↦ categoricalMeasure p) = 0 := by
  rw [← TauCeti.integral_integral_update_pi (fun _ : Fin n ↦ categoricalMeasure p) r hF]
  simp [hzero]

private lemma integral_bwKernel_sq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (a : ι → ℝ≥0) :
    ∫ q : ι × ι, bwKernel p a q.1 q.2 ^ 2 ∂(categoricalMeasure p).prod (categoricalMeasure p) =
      ∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2 -
        2 * ∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 3 +
        (∑ i : ι, (a i : ℝ) * (p.weights i : ℝ) ^ 2) ^ 2 := by
  have hexp : ∀ q : ι × ι, bwKernel p a q.1 q.2 ^ 2 =
      ∑ i₁ : ι, ∑ i₂ : ι, (a i₁ : ℝ) * (a i₂ : ℝ) *
        ((catPhi p q.1 i₁ * catPhi p q.1 i₂) * (catPhi p q.2 i₁ * catPhi p q.2 i₂)) := fun q ↦ by
    simp only [bwKernel, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexp]; rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hsum : ∑ i₁ : ι, ∫ q : ι × ι, ∑ i₂ : ι, (a i₁ : ℝ) * (a i₂ : ℝ) *
        ((catPhi p q.1 i₁ * catPhi p q.1 i₂) * (catPhi p q.2 i₁ * catPhi p q.2 i₂))
        ∂(categoricalMeasure p).prod (categoricalMeasure p) =
      ∑ i₁ : ι, ∑ i₂ : ι, (a i₁ : ℝ) * (a i₂ : ℝ) *
        ((if i₁ = i₂ then (p.weights i₁ : ℝ) else 0) -
          (p.weights i₁ : ℝ) * (p.weights i₂ : ℝ)) ^ 2 :=
    Finset.sum_congr rfl fun i₁ _ ↦ by
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      exact Finset.sum_congr rfl fun i₂ _ ↦ by
        rw [integral_const_mul, integral_prod_mul (f := fun u ↦ catPhi p u i₁ * catPhi p u i₂)
          (g := fun v ↦ catPhi p v i₁ * catPhi p v i₂), integral_catPhi_mul_catPhi, ← sq]
  rw [hsum]
  have hpw : ∀ i₁ i₂ : ι, (a i₁ : ℝ) * (a i₂ : ℝ) *
        ((if i₁ = i₂ then (p.weights i₁ : ℝ) else 0) -
          (p.weights i₁ : ℝ) * (p.weights i₂ : ℝ)) ^ 2 =
      (if i₁ = i₂ then (a i₁ : ℝ) ^ 2 * (p.weights i₁ : ℝ) ^ 2 else 0) -
        (if i₁ = i₂ then 2 * (a i₁ : ℝ) ^ 2 * (p.weights i₁ : ℝ) ^ 3 else 0) +
        ((a i₁ : ℝ) * (p.weights i₁ : ℝ) ^ 2) * ((a i₂ : ℝ) * (p.weights i₂ : ℝ) ^ 2) := by
    intro i₁ i₂; by_cases h : i₁ = i₂ <;> simp [h] <;> ring
  simp only [hpw, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_mul_sum, ← sq, show (∑ x : ι, 2 * (a x : ℝ) ^ 2 * (p.weights x : ℝ) ^ 3) =
    2 * ∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 3 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]

private lemma integral_bwDiag_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (a : ι → ℝ≥0) :
    ∫ u, bwDiag p a u ^ 2 ∂categoricalMeasure p =
      4 * (∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 3 -
        (∑ i : ι, (a i : ℝ) * (p.weights i : ℝ) ^ 2) ^ 2) := by
  rw [integral_categoricalMeasure]
  let m : ℝ := ∑ i : ι, (a i : ℝ) * (p.weights i : ℝ) ^ 2
  have htot : ∑ u : ι, (p.weights u : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  have hterm : ∀ u : ι, (p.weights u : ℝ) • bwDiag p a u ^ 2 =
      4 * ((a u : ℝ) ^ 2 * (p.weights u : ℝ) ^ 3 -
        2 * m * ((a u : ℝ) * (p.weights u : ℝ) ^ 2) + (p.weights u : ℝ) * m ^ 2) := fun u ↦ by
    rw [smul_eq_mul, bwDiag_eq]; dsimp only [m]; ring
  simp only [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, htot, one_mul]
  change 4 * (∑ u : ι, (a u : ℝ) ^ 2 * (p.weights u : ℝ) ^ 3 - 2 * m * m + m ^ 2) =
    4 * (∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 3 - m ^ 2)
  ring

private lemma sum_sq_mul_weights_sq_le_cube {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (a : ι → ℝ≥0) :
    (∑ i : ι, (a i : ℝ) * (p.weights i : ℝ) ^ 2) ^ 2 ≤
      ∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 3 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i ↦ (a i : ℝ) * (p.weights i : ℝ) * √(p.weights i : ℝ)) (fun i ↦ √(p.weights i : ℝ))
  have h1 :
      ∑ i : ι, ((a i : ℝ) * (p.weights i : ℝ) * √(p.weights i : ℝ)) * √(p.weights i : ℝ) =
        ∑ i : ι, (a i : ℝ) * (p.weights i : ℝ) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_assoc, Real.mul_self_sqrt (p.weights i).coe_nonneg]; ring
  have h2 : ∑ i : ι, ((a i : ℝ) * (p.weights i : ℝ) * √(p.weights i : ℝ)) ^ 2 =
      ∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 3 := Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_pow, mul_pow, Real.sq_sqrt (p.weights i).coe_nonneg]; ring
  have h3 : ∑ i : ι, (√(p.weights i : ℝ)) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (p.weights _).coe_nonneg]; exact_mod_cast p.total_of_fintype
  rw [h1, h2, h3, mul_one] at hcs; exact hcs

private lemma integral_bwOffDiag_add_bwDiag_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {n : ℕ} (p : Convexity.StdSimplex ℝ≥0 ι) (a : ι → ℝ≥0) :
    ∫ x, ((∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, bwKernel p a (x j) (x k)) +
        ∑ j : Fin n, bwDiag p a (x j)) ^ 2
      ∂Measure.pi (fun _ : Fin n ↦ categoricalMeasure p) =
      2 * (n : ℝ) * ((n : ℝ) - 1) * ((∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2) -
          (∑ i : ι, (a i : ℝ) * (p.weights i : ℝ) ^ 2) ^ 2) -
        4 * (n : ℝ) * ((n : ℝ) - 2) * (∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 3 -
          (∑ i : ι, (a i : ℝ) * (p.weights i : ℝ) ^ 2) ^ 2) := by
  let μ := Measure.pi (fun _ : Fin n ↦ categoricalMeasure p)
  let K (j k : Fin n) (x : Fin n → ι) : ℝ := bwKernel p a (x j) (x k)
  let G (m : Fin n) (x : Fin n → ι) : ℝ := bwDiag p a (x m)
  let A (x : Fin n → ι) : ℝ := ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, K j k x
  let B (x : Fin n → ι) : ℝ := ∑ j : Fin n, G j x
  let S₂ : ℝ := ∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2
  let D : ℝ := ∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 3 -
    (∑ i : ι, (a i : ℝ) * (p.weights i : ℝ) ^ 2) ^ 2
  change ∫ x, (A x + B x) ^ 2 ∂μ = _
  rw [show (fun x ↦ (A x + B x) ^ 2) = fun x ↦ (A x ^ 2 + 2 * (A x * B x)) + B x ^ 2 from
      funext fun x ↦ by ring,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
  have hzero_k : ∀ {r s j k : Fin n}, r ≠ s → r ≠ j → r ≠ k →
      ∫ x, K r s x * K j k x ∂μ = 0 := fun {r s j k} hrs hrj hrk ↦
    integral_pi_update_eq_zero p r Integrable.of_finite fun x ↦ by
      simp only [K, Function.update_self, Function.update_of_ne hrs.symm,
        Function.update_of_ne hrj.symm, Function.update_of_ne hrk.symm,
        integral_mul_const, integral_bwKernel_left, zero_mul]
  have hAB : ∫ x, A x * B x ∂μ = 0 := by
    have hAB_exp : ∀ x, A x * B x =
        ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, ∑ m : Fin n, K j k x * G m x := fun x ↦ by
      dsimp only [A, B]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    simp_rw [hAB_exp]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    by_cases hmj : m = j
    · refine integral_pi_update_eq_zero p k Integrable.of_finite fun x ↦ ?_
      simp only [K, G, Function.update_self, Function.update_of_ne hkj.symm,
        Function.update_of_ne (hmj ▸ hkj.symm)]
      rw [integral_mul_const]; simp_rw [bwKernel_comm p a (x j)]
      rw [integral_bwKernel_left, zero_mul]
    · refine integral_pi_update_eq_zero p j Integrable.of_finite fun x ↦ ?_
      simp only [K, G, Function.update_self, Function.update_of_ne hkj, Function.update_of_ne hmj]
      rw [integral_mul_const, integral_bwKernel_left, zero_mul]
  have hB2 : ∫ x, B x ^ 2 ∂μ = 4 * (n : ℝ) * D := by
    have hB_exp : ∀ x, B x ^ 2 = ∑ m₁ : Fin n, ∑ m₂ : Fin n, G m₁ x * G m₂ x := fun x ↦ by
      dsimp only [B]; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    simp_rw [hB_exp]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hB_term : ∀ m₁ : Fin n, (∫ x, ∑ m₂ : Fin n, G m₁ x * G m₂ x ∂μ) =
          ∫ u, bwDiag p a u ^ 2 ∂categoricalMeasure p := fun m₁ ↦ by
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, Finset.sum_eq_single m₁]
      · simpa only [G, ← sq] using
          integral_eval_pi_categorical p m₁ (fun u ↦ bwDiag p a u ^ 2)
      · intro m₂ _ hm₂; refine integral_pi_update_eq_zero p m₂ Integrable.of_finite fun x ↦ ?_
        simp only [G, Function.update_self, Function.update_of_ne hm₂.symm]
        rw [integral_const_mul, integral_bwDiag, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [Finset.sum_congr rfl fun m₁ _ ↦ hB_term m₁, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, integral_bwDiag_sq]
    change (n : ℝ) * (4 * D) = 4 * (n : ℝ) * D; ring
  have hA2 : ∫ x, A x ^ 2 ∂μ = 2 * (n : ℝ) * ((n : ℝ) - 1) *
      (S₂ - 2 * D - (∑ i : ι, (a i : ℝ) * (p.weights i : ℝ) ^ 2) ^ 2) := by
    let I₂ := ∫ q : ι × ι, bwKernel p a q.1 q.2 ^ 2
      ∂(categoricalMeasure p).prod (categoricalMeasure p)
    have hI₂ : ∀ {j k : Fin n}, k ≠ j → ∫ x, K j k x ^ 2 ∂μ = I₂ := fun {j k} hkj ↦ by
      rw [TauCeti.integral_pi_eq_integral_integral_update
        (fun _ : Fin n ↦ categoricalMeasure p) hkj.symm Integrable.of_finite]
      have hupd : ∀ z : Fin n → ι, (∫ q : ι × ι, bwKernel p a
            (Function.update (Function.update z j q.1) k q.2 j)
            (Function.update (Function.update z j q.1) k q.2 k) ^ 2
          ∂(categoricalMeasure p).prod (categoricalMeasure p)) = I₂ := fun z ↦ by
        congr 1; funext q
        rw [Function.update_of_ne hkj.symm, Function.update_self, Function.update_self]
      simp_rw [K, hupd, integral_const, probReal_univ, one_smul]
    have hA_exp : ∀ x, A x ^ 2 = ∑ j₁ : Fin n, ∑ k₁ ∈ Finset.univ.erase j₁,
        ∑ j₂ : Fin n, ∑ k₂ ∈ Finset.univ.erase j₂, K j₁ k₁ x * K j₂ k₂ x := fun x ↦ by
      dsimp only [A]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    simp_rw [hA_exp]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have houter : ∀ j₁ : Fin n, (∫ x, ∑ k₁ ∈ Finset.univ.erase j₁, ∑ j₂ : Fin n,
          ∑ k₂ ∈ Finset.univ.erase j₂, K j₁ k₁ x * K j₂ k₂ x ∂μ) =
        ((n : ℝ) - 1) * (2 * I₂) := fun j₁ ↦ by
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      have hpair : ∀ k₁ ∈ Finset.univ.erase j₁, (∫ x, ∑ j₂ : Fin n,
            ∑ k₂ ∈ Finset.univ.erase j₂, K j₁ k₁ x * K j₂ k₂ x ∂μ) = 2 * I₂ := by
        intro k₁ hk₁; have hkj : k₁ ≠ j₁ := (Finset.mem_erase.mp hk₁).1
        have hj1 : (∑ k₂ ∈ Finset.univ.erase j₁, ∫ x, K j₁ k₁ x * K j₁ k₂ x ∂μ) = I₂ := by
          rw [Finset.sum_eq_single k₁]
          · simpa only [sq] using hI₂ hkj
          · intro b _ hbk
            have hswap : ∀ x, K j₁ k₁ x * K j₁ b x = K k₁ j₁ x * K j₁ b x :=
              fun x ↦ by simp only [K, bwKernel_comm]
            simp_rw [hswap]; exact hzero_k hkj hkj hbk.symm
          · intro h; exact (h hk₁).elim
        have hk1 : (∑ k₂ ∈ Finset.univ.erase k₁, ∫ x, K j₁ k₁ x * K k₁ k₂ x ∂μ) = I₂ := by
          rw [Finset.sum_eq_single j₁]
          · have hsqk : ∀ x, K j₁ k₁ x * K k₁ j₁ x = K j₁ k₁ x ^ 2 :=
              fun x ↦ by simp only [K, bwKernel_comm p a (x k₁), sq]
            simp_rw [hsqk]; exact hI₂ hkj
          · intro b _ hbj; exact hzero_k hkj.symm hkj.symm hbj.symm
          · intro h; exact (h (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j₁⟩)).elim
        have hrest : (∑ j₂ ∈ (Finset.univ.erase j₁).erase k₁, ∑ k₂ ∈ Finset.univ.erase j₂,
            ∫ x, K j₁ k₁ x * K j₂ k₂ x ∂μ) = 0 :=
          Finset.sum_eq_zero fun j₂ hj₂ ↦ Finset.sum_eq_zero fun k₂ _ ↦ by
            have hj₂k : j₂ ≠ k₁ := (Finset.mem_erase.mp hj₂).1
            have hj₂j : j₂ ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂).2).1
            by_cases hkj₂ : k₁ = k₂
            · subst hkj₂; exact hzero_k hkj.symm hj₂j.symm hkj.symm
            · have hswap : ∀ x, K j₁ k₁ x * K j₂ k₂ x = K k₁ j₁ x * K j₂ k₂ x :=
                fun x ↦ by simp only [K, bwKernel_comm]
              simp_rw [hswap]; exact hzero_k hkj hj₂k.symm hkj₂
        rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        simp_rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), hj1,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k₁⟩),
          hk1, hrest]; ring
      rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases n with _ | m
      · exact Fin.elim0 j₁
      · simp [Nat.cast_add]
    simp_rw [houter]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [I₂]; rw [integral_bwKernel_sq_prod]
    change (n : ℝ) * (((n : ℝ) - 1) * (2 * (S₂ - 2 *
      (∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 3) +
      (∑ i : ι, (a i : ℝ) * (p.weights i : ℝ) ^ 2) ^ 2))) = _
    dsimp [D]; ring
  rw [hA2, hAB, hB2]; ring

private lemma integral_bwOffDiag_add_bwDiag_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {n : ℕ} (hn : 2 ≤ n) (p : Convexity.StdSimplex ℝ≥0 ι) (a : ι → ℝ≥0) :
    ∫ x, ((∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, bwKernel p a (x j) (x k)) +
        ∑ j : Fin n, bwDiag p a (x j)) ^ 2
      ∂Measure.pi (fun _ : Fin n ↦ categoricalMeasure p) ≤
      2 * (n : ℝ) ^ 2 * ∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2 := by
  rw [integral_bwOffDiag_add_bwDiag_sq_eq p a]
  have hD : 0 ≤ ∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 3 -
      (∑ i : ι, (a i : ℝ) * (p.weights i : ℝ) ^ 2) ^ 2 :=
    sub_nonneg.mpr (sum_sq_mul_weights_sq_le_cube p a)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hS₂ : 0 ≤ ∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hnonneg : 0 ≤ 4 * (n : ℝ) * ((n : ℝ) - 2) *
      (∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 3 -
        (∑ i : ι, (a i : ℝ) * (p.weights i : ℝ) ^ 2) ^ 2) := by positivity
  have hsub : 2 * (n : ℝ) * ((n : ℝ) - 1) *
      (∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2 -
        (∑ i : ι, (a i : ℝ) * (p.weights i : ℝ) ^ 2) ^ 2) ≤
      2 * (n : ℝ) * ((n : ℝ) - 1) * ∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by nlinarith)
  nlinarith only [hnonneg, hsub, hn2, hS₂]

/-- Exact second moment of the centered weighted multinomial chi-squared contrast
`∑ i, a_i ((W_i - n p_i)^2 - W_i + n p_i^2)` under `W ~ multinomialMeasure n p`. -/
theorem integral_weightedChiSquaredContrast_sq_eq {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι)
    (a : ι → ℝ≥0) {W : Ω → ι → ℕ} (hW : HasLaw W (multinomialMeasure n p) P) :
    ∫ ω, (∑ i : ι, (a i : ℝ) *
        (((W ω i : ℝ) - n * p.weights i) ^ 2 - (W ω i : ℝ) + n * (p.weights i : ℝ) ^ 2)) ^ 2
        ∂P =
      2 * (n : ℝ) * ((n : ℝ) - 1) * ((∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2) -
          (∑ i : ι, (a i : ℝ) * (p.weights i : ℝ) ^ 2) ^ 2) -
        4 * (n : ℝ) * ((n : ℝ) - 2) * (∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 3 -
          (∑ i : ι, (a i : ℝ) * (p.weights i : ℝ) ^ 2) ^ 2) := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let g : (ι → ℕ) → ℝ := fun w ↦ (∑ i : ι, (a i : ℝ) *
    (((w i : ℝ) - n * p.weights i) ^ 2 - (w i : ℝ) + n * (p.weights i : ℝ) ^ 2)) ^ 2
  have hg : Measurable g := (Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.const_mul
    ((((measurable_from_top.comp (measurable_pi_apply i)).sub measurable_const).pow_const 2).sub
      (measurable_from_top.comp (measurable_pi_apply i)) |>.add measurable_const) _).pow_const 2
  rw [← integral_map hW.aemeasurable hg.aestronglyMeasurable, hW.map_eq, ← map_bwCardCount n p,
    integral_map (measurable_bwCardCount n).aemeasurable hg.aestronglyMeasurable]
  simp_rw [g, bwWeightedCentered_eq]
  exact integral_bwOffDiag_add_bwDiag_sq_eq p a

/-- Second-moment upper bound for the centered weighted multinomial chi-squared contrast
when `2 ≤ n`:
`E[(∑ i, a_i ((W_i - n p_i)^2 - W_i + n p_i^2))^2] ≤ 2 n^2 ∑ i, a_i^2 p_i^2`. -/
theorem integral_weightedChiSquaredContrast_sq_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n)
    (p : Convexity.StdSimplex ℝ≥0 ι) (a : ι → ℝ≥0) {W : Ω → ι → ℕ}
    (hW : HasLaw W (multinomialMeasure n p) P) :
    ∫ ω, (∑ i : ι, (a i : ℝ) *
        (((W ω i : ℝ) - n * p.weights i) ^ 2 - (W ω i : ℝ) + n * (p.weights i : ℝ) ^ 2)) ^ 2
        ∂P ≤
      2 * (n : ℝ) ^ 2 * ∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2 := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let g : (ι → ℕ) → ℝ := fun w ↦ (∑ i : ι, (a i : ℝ) *
    (((w i : ℝ) - n * p.weights i) ^ 2 - (w i : ℝ) + n * (p.weights i : ℝ) ^ 2)) ^ 2
  have hg : Measurable g := (Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.const_mul
    ((((measurable_from_top.comp (measurable_pi_apply i)).sub measurable_const).pow_const 2).sub
      (measurable_from_top.comp (measurable_pi_apply i)) |>.add measurable_const) _).pow_const 2
  rw [← integral_map hW.aemeasurable hg.aestronglyMeasurable, hW.map_eq, ← map_bwCardCount n p,
    integral_map (measurable_bwCardCount n).aemeasurable hg.aestronglyMeasurable]
  simp_rw [g, bwWeightedCentered_eq]
  exact integral_bwOffDiag_add_bwDiag_sq_le hn p a

private lemma bwWeightedCentered_n_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (a : ι → ℝ≥0) (x : Fin 1 → ι) :
    ∑ i : ι, (a i : ℝ) *
        (((bwCardCount 1 x i : ℝ) - ((1 : ℕ) : ℝ) * p.weights i) ^ 2 -
          (bwCardCount 1 x i : ℝ)) ≤
      √(∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2) := by
  have hterm : ∀ i : ι,
      ((bwCardCount 1 x i : ℝ) - ((1 : ℕ) : ℝ) * p.weights i) ^ 2 -
          (bwCardCount 1 x i : ℝ) ≤ (p.weights i : ℝ) ^ 2 := fun i ↦ by
    have hle := Finset.card_le_univ (Finset.univ.filter fun j : Fin 1 ↦ x j = i)
    simp only [Fintype.card_fin] at hle; change bwCardCount 1 x i ≤ 1 at hle
    rcases (by omega : bwCardCount 1 x i = 0 ∨ bwCardCount 1 x i = 1) with h0 | h1
    · simp [h0]
    · simp only [h1, Nat.cast_one, one_mul]; linarith [(p.weights i).coe_nonneg]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (hterm i) (a i).coe_nonneg
  have hp2 : ∑ i : ι, (p.weights i : ℝ) ^ 2 ≤ 1 := by
    have hle : ∑ i : ι, (p.weights i : ℝ) ^ 2 ≤ ∑ i : ι, (p.weights i : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ by
        nlinarith only [(p.weights i).coe_nonneg,
          (by exact_mod_cast p.weights_apply_le_one i : (p.weights i : ℝ) ≤ 1)]
    exact hle.trans (by exact_mod_cast p.total_of_fintype : ∑ i : ι, (p.weights i : ℝ) = 1).le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i ↦ (a i : ℝ) * (p.weights i : ℝ)) (fun i ↦ (p.weights i : ℝ))
  simp_rw [mul_assoc, ← sq] at hcs
  simp_rw [mul_pow] at hcs
  exact hsum.trans (Real.le_sqrt_of_sq_le (hcs.trans (mul_le_of_le_one_right (by positivity) hp2)))

/-- **Balakrishnan–Wasserman weighted finite-sample tail bound**: for any multinomial sample
`W ~ multinomialMeasure n p` with `n ≥ 1`, nonnegative cell weights `a : ι → ℝ≥0` satisfying
`0 < ∑ i, a i ^ 2 * p_i ^ 2`, and significance level `α > 0`,
$$
\mathbb{P}\!\left(\sum_{i \in \iota} a_i \bigl((W_i - n p_i)^2 - W_i\bigr)
  \ge n \sqrt{\frac{2}{\alpha}\sum_{i \in \iota} a_i^2 p_i^2}\right) \le \alpha.
$$
-/
theorem balakrishnanWasserman_weighted_chiSquared_le {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    (p : Convexity.StdSimplex ℝ≥0 ι) (a : ι → ℝ≥0)
    (ha : 0 < ∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2)
    {W : Ω → ι → ℕ} (hW : HasLaw W (multinomialMeasure n p) P)
    {α : ℝ} (hα : 0 < α) :
    P.real {ω | (n : ℝ) * √(2 / α * ∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2) ≤
      ∑ i : ι, (a i : ℝ) * (((W ω i : ℝ) - n * p.weights i) ^ 2 - (W ω i : ℝ))} ≤ α := by
  classical
  by_cases hα1 : 1 ≤ α
  · exact (measureReal_mono (Set.subset_univ _)).trans (by simp [hα1])
  have hα_lt : α < 1 := lt_of_not_ge hα1
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let μ := Measure.pi (fun _ : Fin n ↦ categoricalMeasure p)
  let Z : (ι → ℕ) → ℝ := fun w ↦
    ∑ i : ι, (a i : ℝ) * (((w i : ℝ) - (n : ℝ) * p.weights i) ^ 2 - (w i : ℝ))
  let C : (ι → ℕ) → ℝ := fun w ↦
    ∑ i : ι, (a i : ℝ) * (((w i : ℝ) - (n : ℝ) * p.weights i) ^ 2 - (w i : ℝ) +
      (n : ℝ) * (p.weights i : ℝ) ^ 2)
  let τ : ℝ := (n : ℝ) * √(2 / α * ∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2)
  have hZ_meas : Measurable Z := Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.const_mul
    ((((measurable_from_top.comp (measurable_pi_apply i)).sub measurable_const).pow_const 2).sub
      (measurable_from_top.comp (measurable_pi_apply i))) _
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hmap_eq : P.real {ω | τ ≤ Z (W ω)} = μ.real {x | τ ≤ Z (bwCardCount 1 x)} := by
      have hset : MeasurableSet {w : ι → ℕ | τ ≤ Z w} := measurableSet_le measurable_const hZ_meas
      change (P (W ⁻¹' {w | τ ≤ Z w})).toReal = μ.real {x | τ ≤ Z (bwCardCount 1 x)}
      rw [← Measure.map_apply_of_aemeasurable hW.aemeasurable hset, hW.map_eq,
        ← map_bwCardCount 1 p, Measure.map_apply (measurable_bwCardCount 1) hset, ← measureReal_def]
      rfl
    rw [hmap_eq]
    have hS₂_lt : √(∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2) < τ := by
      dsimp only [τ]; rw [Nat.cast_one, one_mul]
      exact Real.sqrt_lt_sqrt (by positivity)
        (lt_mul_of_one_lt_left ha ((one_lt_div hα).mpr (by linarith)))
    have hempty : {x : Fin 1 → ι | τ ≤ Z (bwCardCount 1 x)} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact (bwWeightedCentered_n_one_le p a x).trans_lt hS₂_lt
    rw [hempty, measureReal_empty]; exact hα.le
  · let m₀ : ℝ := (n : ℝ) * ∑ i : ι, (a i : ℝ) * (p.weights i : ℝ) ^ 2
    have hm₀ : 0 ≤ m₀ := by positivity
    have hτ_pos : 0 < τ :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Real.sqrt_pos.mpr (by positivity))
    have hZ_eq : ∀ w : ι → ℕ, C w = Z w + m₀ := fun w ↦ by
      dsimp only [C, Z, m₀]
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsub : {ω | τ ≤ Z (W ω)} ⊆ {ω | τ ^ 2 ≤ (C (W ω)) ^ 2} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hZ_eq (W ω)]
      exact pow_le_pow_left₀ hτ_pos.le (by linarith only [hω, hm₀]) 2
    have hC_meas : Measurable C := Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.const_mul
      (((((measurable_from_top.comp (measurable_pi_apply i)).sub measurable_const).pow_const 2).sub
        (measurable_from_top.comp (measurable_pi_apply i))).add measurable_const) _
    have hC_int : Integrable (fun ω ↦ (C (W ω)) ^ 2) P := by
      let _ := isProbabilityMeasure_multinomialMeasure n p
      exact (integrable_map_measure (hC_meas.pow_const 2).aestronglyMeasurable
        hW.aemeasurable).mp (hW.map_eq ▸ integrable_multinomialMeasure _ n p)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (ae_of_all _ fun ω ↦ sq_nonneg (C (W ω))) hC_int (τ ^ 2)
    have hτ_sq : τ ^ 2 = (n : ℝ) ^ 2 * (2 / α * ∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2) :=
      by dsimp only [τ]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hbound : τ ^ 2 * P.real {ω | τ ≤ Z (W ω)} ≤ τ ^ 2 * α := calc
      τ ^ 2 * P.real {ω | τ ≤ Z (W ω)}
          ≤ τ ^ 2 * P.real {ω | τ ^ 2 ≤ (C (W ω)) ^ 2} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg _)
      _ ≤ ∫ ω, (C (W ω)) ^ 2 ∂P := hmarkov
      _ ≤ 2 * (n : ℝ) ^ 2 * ∑ i : ι, (a i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2 :=
            integral_weightedChiSquaredContrast_sq_le hn2 p a hW
      _ = τ ^ 2 * α := by rw [hτ_sq]; field_simp [hα.ne']
    exact le_of_mul_le_mul_left hbound (sq_pos_of_pos hτ_pos)

end BalakrishnanWasserman

/-! ### 3. Non-Vacuity Witness -/

section Witnesses

/-- Concrete non-vacuity witness on `Fin 2` verifying `pearsonChiSquaredStat`,
`pearsonUniformStat`, `integral_weightedChiSquaredContrast_sq_eq`, and
`balakrishnanWasserman_weighted_chiSquared_le` on heterogeneous weights `![1, 2]`. -/
theorem exists_nontrivial_balakrishnanWasserman_witness :
    Nontrivial (Fin 2) ∧
      pearsonChiSquaredStat 2 (uniformStdSimplex (Fin 2)) ![2, 0] = 2 ∧
      pearsonUniformStat 2 ![2, 0] = 2 ∧
      (∀ (α : ℝ), 0 < α →
        (multinomialMeasure 2 (uniformStdSimplex (Fin 2))).real
          {w | (2 : ℝ) * √(2 / α * ((5 : ℝ) / 4)) ≤
            ∑ i : Fin 2, ((![(1 : ℝ≥0), 2] i : ℝ) *
              (((w i : ℝ) - (2 : ℕ) * (uniformStdSimplex (Fin 2)).weights i) ^ 2 -
                (w i : ℝ)))} ≤ α) := by
  let _ : IsProbabilityMeasure (multinomialMeasure 2 (uniformStdSimplex (Fin 2))) :=
    isProbabilityMeasure_multinomialMeasure 2 _
  let a : Fin 2 → ℝ≥0 := ![(1 : ℝ≥0), 2]
  have ha_sum : ∑ i : Fin 2, (a i : ℝ) ^ 2 *
      ((uniformStdSimplex (Fin 2)).weights i : ℝ) ^ 2 = 5 / 4 := by
    simp [a, Fin.sum_univ_two, uniformStdSimplex_weights]; norm_num
  refine ⟨inferInstance, ?_, ?_, fun α hα ↦ ?_⟩
  · rw [pearsonChiSquaredStat_uniformStdSimplex, pearsonUniformStat_apply]
    simp [Fin.sum_univ_two]; norm_num
  · rw [pearsonUniformStat_apply]; simp [Fin.sum_univ_two]; norm_num
  · have ha_pos : 0 < ∑ i : Fin 2, (a i : ℝ) ^ 2 *
        ((uniformStdSimplex (Fin 2)).weights i : ℝ) ^ 2 := by rw [ha_sum]; norm_num
    have hbw := balakrishnanWasserman_weighted_chiSquared_le (by norm_num : 1 ≤ 2)
      (uniformStdSimplex (Fin 2)) a ha_pos
      (HasLaw.id (μ := multinomialMeasure 2 (uniformStdSimplex (Fin 2)))) hα
    simpa only [ha_sum, Nat.cast_ofNat, id_eq, a] using hbw

end Witnesses

end ProbabilityTheory

end
