module

public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import TauCeti.Probability.Distributions.LogisticNormal.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logistic-Normal Simplex Link, Grid Rounding, Stability, and Pooled Mediant Bounds

This module bridges the logistic-normal simplex chart `TauCeti.Probability.logisticNormalChart`
with finite-grid simplex rounding (`ProbabilityTheory.IsGridProbDist`,
`ProbabilityTheory.roundProbDist`, `ProbabilityTheory.roundPMF`,
`ProbabilityTheory.pooledRoundProbDist`, `ProbabilityTheory.priorGridBucket`) and discrete total
variation (`ProbabilityTheory.finTvDist`, `MeasureTheory.tvDist`). All proofs use standard Lean
axioms.

## Main declarations

- `logisticNormalChart_simplexSum_one_simp`, `isProbDist_logisticNormalChart`,
  `isProbDist_logisticNormalChart_comp_equiv`, `logisticNormalChart_mem_stdSimplex`,
  `logisticNormalPMF`: simplex probability distribution and `PMF` bridge for
  `TauCeti.Probability.logisticNormalChart`.
- `logisticNormalChart_gridApprox_l1_le`, `finTvDist_logisticNormalChart_roundProbDist_le`,
  `tvDist_logisticNormalPMF_roundPMF_le`, `exists_isGridProbDist_l1_le_logisticNormalChart`:
  $\ell^1$ and total-variation grid-rounding approximation bounds.
- `logisticNormalChart_l1_sub_le`, `finTvDist_logisticNormalChart_le`,
  `logisticNormalChart_gridApprox_perturbed_l1_le`: multinomial-logit Lipschitz stability and
  perturbed grid-rounding bounds.
- `isGridProbDist_permEquiv_exchangeable`,
  `isGridProbDist_logisticNormalChart_comp_equiv_iff`,
  `isGridProbDist_logisticNormalChart_relabel_iff`,
  `isGridProbDist_logisticNormalChart_change_reference_iff`,
  `isGridProbDist_pooledRoundProbDist_logisticNormalChart`,
  `roundProbDist_logisticNormalChart_le_pooled`,
  `pooledRoundProbDist_logisticNormalChart_le`,
  `finTvDist_logisticNormalChart_le_of_priorGridBucket_eq`,
  `logisticNormalChart_l1_le_of_priorGridBucket_eq`: category relabeling exchangeability,
  reference-coordinate invariance, pooled $(N_1 + N_2)$-grid mediant interpolation, and grid
  bucket total-variation bounds.
- `logisticNormalChart_zero_eq_inv_card`, `isGridProbDist_logisticNormalChart_zero_of_dvd`,
  `not_isGridProbDist_logisticNormalChart_zero_of_not_dvd`,
  `isGridProbDist_logisticNormalChart_two_zero`, `threeCategoryLogitVector`,
  `threeCategoryLogisticChart_apply`, `isGridProbDist_threeCategoryLogisticChart_one_sixth`,
  `not_isGridProbDist_threeCategoryLogisticChart_one_fifth`: uniform barycenter divisibility
  sharpness, two-category specialization, and explicit three-category $(1 / 6)$-grid sharpness
  results.

## References

- J. Aitchison, *The Statistical Analysis of Compositional Data* (Springer, 1986,
  doi:10.1007/978-94-009-4109-0).
- J. Aitchison and S. M. Shen, *Logistic-Normal Distributions: Some Properties and Uses*
  (Biometrika, 1980, doi:10.2307/2335470).
- A. Agresti, *Categorical Data Analysis* (Wiley, 2002, doi:10.1002/0471249688).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace PaperLib.Statistics.GeneralizedLinear

section SimplexBridge

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The $\ell^1$-norm of the logistic-normal simplex chart equals $1$. -/
@[scoped simp]
theorem logisticNormalChart_simplexSum_one_simp (r : ι)
    (z : EuclideanSpace ℝ {i // i ≠ r}) :
    ∑ i : ι, |TauCeti.Probability.logisticNormalChart r z i| = 1 := by
  have hnonneg : ∀ i : ι, 0 ≤ TauCeti.Probability.logisticNormalChart r z i :=
    fun i ↦ (TauCeti.Probability.logisticNormalChart_pos r z i).le
  simp_rw [abs_of_nonneg (hnonneg _)]
  exact TauCeti.Probability.sum_logisticNormalChart r z

/-- Every logistic-normal chart vector defines a finite probability distribution on `ι`. -/
theorem isProbDist_logisticNormalChart (r : ι)
    (z : EuclideanSpace ℝ {i // i ≠ r}) :
    IsProbDist (fun i : ι ↦ TauCeti.Probability.logisticNormalChart r z i) :=
  isProbDist_iff.mpr
    ⟨fun i ↦ (TauCeti.Probability.logisticNormalChart_pos r z i).le,
      TauCeti.Probability.sum_logisticNormalChart r z⟩

/-- Precomposing a logistic-normal chart vector with an equivalence yields a finite probability
distribution on `κ`. -/
theorem isProbDist_logisticNormalChart_comp_equiv [Fintype κ] (e : κ ≃ ι) (r : ι)
    (z : EuclideanSpace ℝ {i // i ≠ r}) :
    IsProbDist (fun j : κ ↦ TauCeti.Probability.logisticNormalChart r z (e j)) :=
  (isProbDist_logisticNormalChart r z).comp_equiv e

/-- Every logistic-normal chart vector lies in the image of the canonical simplex weights. -/
theorem logisticNormalChart_mem_stdSimplex (r : ι)
    (z : EuclideanSpace ℝ {i // i ≠ r}) :
    (fun i : ι ↦ TauCeti.Probability.logisticNormalChart r z i) ∈
      Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)) :=
  isProbDist_iff_mem_stdSimplex.mp (isProbDist_logisticNormalChart r z)

/-- The finite probability mass function on `ι` induced by the logistic-normal chart. -/
def logisticNormalPMF (r : ι) (z : EuclideanSpace ℝ {i // i ≠ r}) : PMF ι :=
  (isProbDist_logisticNormalChart r z).toPMF

/-- Unfolding formula for `logisticNormalPMF`. -/
theorem logisticNormalPMF_def (r : ι) (z : EuclideanSpace ℝ {i // i ≠ r}) :
    logisticNormalPMF r z = (isProbDist_logisticNormalChart r z).toPMF := by
  rfl

/-- Pointwise evaluation of `logisticNormalPMF`. -/
@[simp, grind =]
theorem logisticNormalPMF_apply (r : ι) (z : EuclideanSpace ℝ {i // i ≠ r}) (i : ι) :
    logisticNormalPMF r z i = ENNReal.ofReal (TauCeti.Probability.logisticNormalChart r z i) :=
  (isProbDist_logisticNormalChart r z).toPMF_apply i

/-- Recovering the real-valued probability vector from `logisticNormalPMF`. -/
@[simp, grind =]
theorem toProbDist_logisticNormalPMF (r : ι) (z : EuclideanSpace ℝ {i // i ≠ r}) :
    (logisticNormalPMF r z).toProbDist =
      fun i : ι ↦ TauCeti.Probability.logisticNormalChart r z i :=
  (isProbDist_logisticNormalChart r z).toProbDist_toPMF

end SimplexBridge

section GridRounding

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For `0 < N`, the rounded logistic-normal chart distribution is a finite probability
distribution. -/
theorem isProbDist_roundProbDist_logisticNormalChart {N : ℕ} (hN : 0 < N) (r : ι)
    (z : EuclideanSpace ℝ {i // i ≠ r}) :
    IsProbDist (roundProbDist N (isProbDist_logisticNormalChart r z)) :=
  isProbDist_roundProbDist hN (isProbDist_logisticNormalChart r z)

/-- For `0 < N`, the rounded logistic-normal chart distribution is a `(1 / N)`-grid
probability distribution. -/
theorem isGridProbDist_roundProbDist_logisticNormalChart {N : ℕ} (hN : 0 < N) (r : ι)
    (z : EuclideanSpace ℝ {i // i ≠ r}) :
    IsGridProbDist (1 / (N : ℝ)) (roundProbDist N (isProbDist_logisticNormalChart r z)) :=
  isGridProbDist_roundProbDist hN (isProbDist_logisticNormalChart r z)

/-- Each coordinate of the rounded logistic-normal chart lies within `1 / N` of the exact
coordinate. -/
theorem abs_roundProbDist_logisticNormalChart_sub_le {N : ℕ} (hN : 0 < N) (r : ι)
    (z : EuclideanSpace ℝ {i // i ≠ r}) (i : ι) :
    |roundProbDist N (isProbDist_logisticNormalChart r z) i -
        TauCeti.Probability.logisticNormalChart r z i| ≤ 1 / (N : ℝ) :=
  abs_roundProbDist_sub_le hN (isProbDist_logisticNormalChart r z) i

/-- Total $\ell^1$ error bound for grid-rounding the logistic-normal chart at resolution `N`. -/
theorem logisticNormalChart_gridApprox_l1_le {N : ℕ} (hN : 0 < N) (r : ι)
    (z : EuclideanSpace ℝ {i // i ≠ r}) :
    ∑ i : ι,
      |roundProbDist N (isProbDist_logisticNormalChart r z) i -
          TauCeti.Probability.logisticNormalChart r z i| ≤
      (Fintype.card ι : ℝ) / (N : ℝ) := by
  calc
    ∑ i : ι,
        |roundProbDist N (isProbDist_logisticNormalChart r z) i -
            TauCeti.Probability.logisticNormalChart r z i| ≤
        ∑ _ : ι, (1 / (N : ℝ)) :=
      Finset.sum_le_sum fun i _ ↦ abs_roundProbDist_logisticNormalChart_sub_le hN r z i
    _ = (Fintype.card ι : ℝ) * (1 / (N : ℝ)) := by simp
    _ = (Fintype.card ι : ℝ) / (N : ℝ) := by ring

/-- Normalized discrete total variation error bound for grid-rounding the logistic-normal
chart. -/
theorem finTvDist_logisticNormalChart_roundProbDist_le {N : ℕ} (hN : 0 < N) (r : ι)
    (z : EuclideanSpace ℝ {i // i ≠ r}) :
    finTvDist (fun i : ι ↦ TauCeti.Probability.logisticNormalChart r z i)
        (roundProbDist N (isProbDist_logisticNormalChart r z)) ≤
      (Fintype.card ι : ℝ) / (2 * (N : ℝ)) :=
  finTvDist_roundProbDist_le (isProbDist_logisticNormalChart r z) hN

/-- Measure total variation error bound between `logisticNormalPMF` and its rounded `PMF`. -/
theorem tvDist_logisticNormalPMF_roundPMF_le [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {N : ℕ} (hN : 0 < N) (r : ι) (z : EuclideanSpace ℝ {i // i ≠ r}) :
    MeasureTheory.tvDist (logisticNormalPMF r z).toMeasure
        (roundPMF hN (logisticNormalPMF r z)).toMeasure ≤
      (Fintype.card ι : ℝ) / (N : ℝ) :=
  tvDist_toMeasure_roundPMF_le (logisticNormalPMF r z) hN

/-- Existence of a `(1 / N)`-grid probability distribution within $\ell^1$ distance
`|ι| / N` of any logistic-normal chart vector. -/
theorem exists_isGridProbDist_l1_le_logisticNormalChart {N : ℕ} (hN : 0 < N) (r : ι)
    (z : EuclideanSpace ℝ {i // i ≠ r}) :
    ∃ q : ι → ℝ, IsGridProbDist (1 / (N : ℝ)) q ∧
      ∑ i : ι, |q i - TauCeti.Probability.logisticNormalChart r z i| ≤
        (Fintype.card ι : ℝ) / (N : ℝ) :=
  ⟨roundProbDist N (isProbDist_logisticNormalChart r z),
    isGridProbDist_roundProbDist_logisticNormalChart hN r z,
    logisticNormalChart_gridApprox_l1_le hN r z⟩

end GridRounding

section LipschitzStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exp_sub_le_norm (r : ι) (z₁ z₂ : EuclideanSpace ℝ {i // i ≠ r})
    (j : {i // i ≠ r}) :
    Real.exp (z₁ j) ≤ Real.exp (z₂ j) * Real.exp ‖z₁ - z₂‖ := by
  have hle : z₁ j - z₂ j ≤ ‖z₁ - z₂‖ := by
    have hnorm := PiLp.norm_apply_le (z₁ - z₂) j
    have hsub : ‖(z₁ - z₂) j‖ = |z₁ j - z₂ j| := rfl
    rw [hsub] at hnorm
    exact (le_abs_self _).trans hnorm
  calc
    Real.exp (z₁ j) = Real.exp (z₂ j + (z₁ j - z₂ j)) := by ring_nf
    _ = Real.exp (z₂ j) * Real.exp (z₁ j - z₂ j) := Real.exp_add _ _
    _ ≤ Real.exp (z₂ j) * Real.exp ‖z₁ - z₂‖ := by
      gcongr

private lemma one_add_sum_exp_le_mul (r : ι) (z₁ z₂ : EuclideanSpace ℝ {i // i ≠ r}) :
    1 + ∑ j : {i // i ≠ r}, Real.exp (z₁ j) ≤
      Real.exp ‖z₁ - z₂‖ * (1 + ∑ j : {i // i ≠ r}, Real.exp (z₂ j)) := by
  have hone : (1 : ℝ) ≤ Real.exp ‖z₁ - z₂‖ := Real.one_le_exp (norm_nonneg _)
  have hsum :
      ∑ j : {i // i ≠ r}, Real.exp (z₁ j) ≤
        ∑ j : {i // i ≠ r}, Real.exp (z₂ j) * Real.exp ‖z₁ - z₂‖ :=
    Finset.sum_le_sum fun j _ ↦ exp_sub_le_norm r z₁ z₂ j
  rw [← Finset.sum_mul] at hsum
  nlinarith

private lemma exp_neg_two_mul_norm_mul_logisticNormalChart_le (r : ι)
    (z₁ z₂ : EuclideanSpace ℝ {i // i ≠ r}) (i : ι) :
    Real.exp (-2 * ‖z₁ - z₂‖) * TauCeti.Probability.logisticNormalChart r z₁ i ≤
      TauCeti.Probability.logisticNormalChart r z₂ i := by
  set D₁ : ℝ := 1 + ∑ j : {i // i ≠ r}, Real.exp (z₁ j)
  set D₂ : ℝ := 1 + ∑ j : {i // i ≠ r}, Real.exp (z₂ j)
  have hD₁ : 0 < D₁ := by positivity
  have hD₂ : 0 < D₂ := by positivity
  have hD21 : D₂ ≤ Real.exp ‖z₁ - z₂‖ * D₁ := by
    have h := one_add_sum_exp_le_mul r z₂ z₁
    rwa [norm_sub_rev] at h
  have hexp12 : Real.exp ‖z₁ - z₂‖ ≤ Real.exp (2 * ‖z₁ - z₂‖) := by
    gcongr
    linarith [norm_nonneg (z₁ - z₂)]
  have hexp_inv : Real.exp (-2 * ‖z₁ - z₂‖) = (Real.exp (2 * ‖z₁ - z₂‖))⁻¹ := by
    rw [show (-2 * ‖z₁ - z₂‖) = -(2 * ‖z₁ - z₂‖) by ring, Real.exp_neg]
  by_cases hi : i = r
  · subst hi
    rw [TauCeti.Probability.logisticNormalChart_apply_self,
      TauCeti.Probability.logisticNormalChart_apply_self, hexp_inv]
    change (Real.exp (2 * ‖z₁ - z₂‖))⁻¹ * D₁⁻¹ ≤ D₂⁻¹
    have hmul_le : D₂ ≤ Real.exp (2 * ‖z₁ - z₂‖) * D₁ :=
      hD21.trans (mul_le_mul_of_nonneg_right hexp12 hD₁.le)
    rw [← mul_inv, inv_le_inv₀ (by positivity) hD₂]
    exact hmul_le
  · let j : {k // k ≠ r} := ⟨i, hi⟩
    have hj : (j : ι) = i := rfl
    rw [← hj, TauCeti.Probability.logisticNormalChart_apply_coe,
      TauCeti.Probability.logisticNormalChart_apply_coe, hexp_inv]
    change (Real.exp (2 * ‖z₁ - z₂‖))⁻¹ * (Real.exp (z₁ j) / D₁) ≤ Real.exp (z₂ j) / D₂
    have hnum : Real.exp (z₁ j) ≤ Real.exp (z₂ j) * Real.exp ‖z₁ - z₂‖ :=
      exp_sub_le_norm r z₁ z₂ j
    have hprod :
        Real.exp (z₁ j) * D₂ ≤ Real.exp (2 * ‖z₁ - z₂‖) * (Real.exp (z₂ j) * D₁) := by
      calc
        Real.exp (z₁ j) * D₂ ≤
            (Real.exp (z₂ j) * Real.exp ‖z₁ - z₂‖) * (Real.exp ‖z₁ - z₂‖ * D₁) :=
          mul_le_mul hnum hD21 hD₂.le (by positivity)
        _ = (Real.exp ‖z₁ - z₂‖ * Real.exp ‖z₁ - z₂‖) * (Real.exp (z₂ j) * D₁) := by ring
        _ = Real.exp (2 * ‖z₁ - z₂‖) * (Real.exp (z₂ j) * D₁) := by
          rw [← Real.exp_add, show ‖z₁ - z₂‖ + ‖z₁ - z₂‖ = 2 * ‖z₁ - z₂‖ by ring]
    calc
      (Real.exp (2 * ‖z₁ - z₂‖))⁻¹ * (Real.exp (z₁ j) / D₁) =
          Real.exp (z₁ j) / (Real.exp (2 * ‖z₁ - z₂‖) * D₁) := by field_simp
      _ ≤ Real.exp (z₂ j) / D₂ := by
          rw [div_le_div_iff₀ (by positivity) hD₂]
          linarith

private lemma abs_logisticNormalChart_sub_le (r : ι)
    (z₁ z₂ : EuclideanSpace ℝ {i // i ≠ r}) (i : ι) :
    |TauCeti.Probability.logisticNormalChart r z₁ i -
        TauCeti.Probability.logisticNormalChart r z₂ i| ≤
      2 * ‖z₁ - z₂‖ *
        (TauCeti.Probability.logisticNormalChart r z₁ i +
          TauCeti.Probability.logisticNormalChart r z₂ i) := by
  set p := TauCeti.Probability.logisticNormalChart r z₁ i
  set q := TauCeti.Probability.logisticNormalChart r z₂ i
  have hp : 0 ≤ p := (TauCeti.Probability.logisticNormalChart_pos r z₁ i).le
  have hq : 0 ≤ q := (TauCeti.Probability.logisticNormalChart_pos r z₂ i).le
  have h12 : Real.exp (-2 * ‖z₁ - z₂‖) * p ≤ q :=
    exp_neg_two_mul_norm_mul_logisticNormalChart_le r z₁ z₂ i
  have h21 : Real.exp (-2 * ‖z₁ - z₂‖) * q ≤ p := by
    have h := exp_neg_two_mul_norm_mul_logisticNormalChart_le r z₂ z₁ i
    rwa [norm_sub_rev] at h
  have hexp : 1 - Real.exp (-2 * ‖z₁ - z₂‖) ≤ 2 * ‖z₁ - z₂‖ := by
    linarith [Real.add_one_le_exp (-2 * ‖z₁ - z₂‖)]
  have hle1 : p - q ≤ 2 * ‖z₁ - z₂‖ * (p + q) := by
    have h1 : p - q ≤ (1 - Real.exp (-2 * ‖z₁ - z₂‖)) * p := by linarith
    have h2 : (1 - Real.exp (-2 * ‖z₁ - z₂‖)) * p ≤ 2 * ‖z₁ - z₂‖ * p :=
      mul_le_mul_of_nonneg_right hexp hp
    have h3 : 2 * ‖z₁ - z₂‖ * p ≤ 2 * ‖z₁ - z₂‖ * (p + q) := by
      gcongr
      linarith
    exact h1.trans (h2.trans h3)
  have hle2 : q - p ≤ 2 * ‖z₁ - z₂‖ * (p + q) := by
    have h1 : q - p ≤ (1 - Real.exp (-2 * ‖z₁ - z₂‖)) * q := by linarith
    have h2 : (1 - Real.exp (-2 * ‖z₁ - z₂‖)) * q ≤ 2 * ‖z₁ - z₂‖ * q :=
      mul_le_mul_of_nonneg_right hexp hq
    have h3 : 2 * ‖z₁ - z₂‖ * q ≤ 2 * ‖z₁ - z₂‖ * (p + q) := by
      gcongr
      linarith
    exact h1.trans (h2.trans h3)
  exact abs_sub_le_iff.mpr ⟨hle1, hle2⟩

/-- Multinomial logit $\ell^1$ Lipschitz bound: the $\ell^1$ distance between two
logistic-normal chart distributions is at most $4 \|z_1 - z_2\|$. -/
theorem logisticNormalChart_l1_sub_le (r : ι) (z₁ z₂ : EuclideanSpace ℝ {i // i ≠ r}) :
    ∑ i : ι,
      |TauCeti.Probability.logisticNormalChart r z₁ i -
          TauCeti.Probability.logisticNormalChart r z₂ i| ≤
      4 * ‖z₁ - z₂‖ := by
  calc
    ∑ i : ι,
        |TauCeti.Probability.logisticNormalChart r z₁ i -
            TauCeti.Probability.logisticNormalChart r z₂ i| ≤
        ∑ i : ι,
          2 * ‖z₁ - z₂‖ *
            (TauCeti.Probability.logisticNormalChart r z₁ i +
              TauCeti.Probability.logisticNormalChart r z₂ i) :=
      Finset.sum_le_sum fun i _ ↦ abs_logisticNormalChart_sub_le r z₁ z₂ i
    _ = 2 * ‖z₁ - z₂‖ *
          (∑ i : ι, TauCeti.Probability.logisticNormalChart r z₁ i +
            ∑ i : ι, TauCeti.Probability.logisticNormalChart r z₂ i) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = 4 * ‖z₁ - z₂‖ := by
      rw [TauCeti.Probability.sum_logisticNormalChart,
        TauCeti.Probability.sum_logisticNormalChart]
      ring

/-- Normalized discrete total variation Lipschitz bound for the logistic-normal chart. -/
theorem finTvDist_logisticNormalChart_le (r : ι) (z₁ z₂ : EuclideanSpace ℝ {i // i ≠ r}) :
    finTvDist (fun i : ι ↦ TauCeti.Probability.logisticNormalChart r z₁ i)
        (fun i : ι ↦ TauCeti.Probability.logisticNormalChart r z₂ i) ≤
      2 * ‖z₁ - z₂‖ := by
  rw [finTvDist_apply]
  have hl1 := logisticNormalChart_l1_sub_le r z₁ z₂
  linarith

/-- Perturbed grid-rounding $\ell^1$ approximation bound comparing the rounded distribution at
`z₁` against the exact logistic-normal chart at `z₂`. -/
theorem logisticNormalChart_gridApprox_perturbed_l1_le {N : ℕ} (hN : 0 < N) (r : ι)
    (z₁ z₂ : EuclideanSpace ℝ {i // i ≠ r}) :
    ∑ i : ι,
      |roundProbDist N (isProbDist_logisticNormalChart r z₁) i -
          TauCeti.Probability.logisticNormalChart r z₂ i| ≤
      (Fintype.card ι : ℝ) / (N : ℝ) + 4 * ‖z₁ - z₂‖ := by
  have htri :
      ∑ i : ι,
        |roundProbDist N (isProbDist_logisticNormalChart r z₁) i -
            TauCeti.Probability.logisticNormalChart r z₂ i| ≤
        ∑ i : ι,
          (|roundProbDist N (isProbDist_logisticNormalChart r z₁) i -
              TauCeti.Probability.logisticNormalChart r z₁ i| +
            |TauCeti.Probability.logisticNormalChart r z₁ i -
              TauCeti.Probability.logisticNormalChart r z₂ i|) :=
    Finset.sum_le_sum fun i _ ↦ abs_sub_le _ _ _
  rw [Finset.sum_add_distrib] at htri
  have hgrid := logisticNormalChart_gridApprox_l1_le hN r z₁
  have hlip := logisticNormalChart_l1_sub_le r z₁ z₂
  linarith

end LipschitzStability

section ExchangeabilityAndRelabeling

/-- Finite-category relabeling exchangeability: a distribution `p : ι → ℝ` is a `δ`-grid
probability distribution if and only if every category permutation `p ∘ σ` is a `δ`-grid
probability distribution. -/
theorem isGridProbDist_permEquiv_exchangeable {ι : Type*} [Fintype ι] (δ : ℝ) (p : ι → ℝ) :
    (∀ σ : Equiv.Perm ι, IsGridProbDist δ (p ∘ σ)) ↔ IsGridProbDist δ p := by
  constructor
  · intro h
    simpa [Function.comp_def] using h (Equiv.refl ι)
  · intro hp σ
    exact (isGridProbDist_comp_equiv_iff σ).mpr hp

/-- Equivalence reindexing invariance of the `δ`-grid property for the logistic-normal chart. -/
theorem isGridProbDist_logisticNormalChart_comp_equiv_iff
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (e : κ ≃ ι) (δ : ℝ) (r : ι) (z : EuclideanSpace ℝ {i // i ≠ r}) :
    IsGridProbDist δ (fun j : κ ↦ TauCeti.Probability.logisticNormalChart r z (e j)) ↔
      IsGridProbDist δ (fun i : ι ↦ TauCeti.Probability.logisticNormalChart r z i) :=
  isGridProbDist_comp_equiv_iff (p := fun i : ι ↦ TauCeti.Probability.logisticNormalChart r z i) e

private lemma logisticNormalChart_comp_apply
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : κ ≃ ι) (r : κ) (z : EuclideanSpace ℝ {i // i ≠ e r}) (j : κ) :
    TauCeti.Probability.logisticNormalChart r
        (WithLp.toLp 2 (fun k : {k // k ≠ r} ↦ z ⟨e k, e.injective.ne k.property⟩)) j =
      TauCeti.Probability.logisticNormalChart (e r) z (e j) := by
  let e' : {k // k ≠ r} ≃ {i // i ≠ e r} := e.subtypeEquiv (fun _ ↦ by simp)
  have hsum :
      ∑ k : {k // k ≠ r}, Real.exp (z ⟨e k, e.injective.ne k.property⟩) =
        ∑ i, Real.exp (z i) :=
    e'.sum_comp (fun i ↦ Real.exp (z i))
  simp only [TauCeti.Probability.logisticNormalChart_apply, Equiv.funSplitAt_symm_apply,
    hsum, ne_eq, EmbeddingLike.apply_eq_iff_eq]

/-- Simultaneous relabeling of the reference category and log-ratio coordinates preserves
membership in the `δ`-grid probability simplex. -/
theorem isGridProbDist_logisticNormalChart_relabel_iff
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : κ ≃ ι) (δ : ℝ) (r : κ) (z : EuclideanSpace ℝ {i // i ≠ e r}) :
    IsGridProbDist δ
        (fun j : κ ↦
          TauCeti.Probability.logisticNormalChart r
            (WithLp.toLp 2 (fun k : {k // k ≠ r} ↦
              z ⟨e k, e.injective.ne k.property⟩)) j) ↔
      IsGridProbDist δ (fun i : ι ↦ TauCeti.Probability.logisticNormalChart (e r) z i) := by
  have hcomp :
      (fun j : κ ↦
        TauCeti.Probability.logisticNormalChart r
          (WithLp.toLp 2 (fun k : {k // k ≠ r} ↦
            z ⟨e k, e.injective.ne k.property⟩)) j) =
        fun j : κ ↦ TauCeti.Probability.logisticNormalChart (e r) z (e j) := by
    ext j
    exact logisticNormalChart_comp_apply e r z j
  rw [hcomp]
  exact isGridProbDist_logisticNormalChart_comp_equiv_iff e δ (e r) z

/-- Changing the reference coordinate to any `s : ι` via `logisticNormalLogRatio` preserves
the `δ`-grid property of the logistic-normal chart. -/
theorem isGridProbDist_logisticNormalChart_change_reference_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : ℝ) (r s : ι) (z : EuclideanSpace ℝ {i // i ≠ r}) :
    IsGridProbDist δ
        (fun i : ι ↦
          TauCeti.Probability.logisticNormalChart s
            (TauCeti.Probability.logisticNormalLogRatio s
              (TauCeti.Probability.logisticNormalChart r z)) i) ↔
      IsGridProbDist δ (fun i : ι ↦ TauCeti.Probability.logisticNormalChart r z i) := by
  rw [TauCeti.Probability.logisticNormalChart_logRatio s
    (TauCeti.Probability.logisticNormalChart_pos r z)
    (TauCeti.Probability.sum_logisticNormalChart r z)]

/-- Whenever `N₁ + N₂ > 0`, the pooled rounded distribution of two logistic-normal chart
distributions is a `(1 / (N₁ + N₂))`-grid probability distribution. -/
theorem isGridProbDist_pooledRoundProbDist_logisticNormalChart
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N₁ N₂ : ℕ} (hN : 0 < N₁ + N₂) (r : ι)
    (z₁ z₂ : EuclideanSpace ℝ {i // i ≠ r}) :
    IsGridProbDist (1 / ((N₁ + N₂ : ℕ) : ℝ))
      (pooledRoundProbDist N₁ N₂ (isProbDist_logisticNormalChart r z₁)
        (isProbDist_logisticNormalChart r z₂)) :=
  isGridProbDist_pooledRoundProbDist hN _ _

/-- Lower mediant bound for pooled rounded logistic-normal chart distributions. -/
theorem roundProbDist_logisticNormalChart_le_pooled
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (r : ι) (z₁ z₂ : EuclideanSpace ℝ {i // i ≠ r}) {i : ι}
    (hle : roundProbDist N₁ (isProbDist_logisticNormalChart r z₁) i ≤
      roundProbDist N₂ (isProbDist_logisticNormalChart r z₂) i) :
    roundProbDist N₁ (isProbDist_logisticNormalChart r z₁) i ≤
      pooledRoundProbDist N₁ N₂ (isProbDist_logisticNormalChart r z₁)
        (isProbDist_logisticNormalChart r z₂) i :=
  roundProbDist_le_pooledRoundProbDist hN₁ hN₂ _ _ hle

/-- Upper mediant bound for pooled rounded logistic-normal chart distributions. -/
theorem pooledRoundProbDist_logisticNormalChart_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (r : ι) (z₁ z₂ : EuclideanSpace ℝ {i // i ≠ r}) {i : ι}
    (hle : roundProbDist N₁ (isProbDist_logisticNormalChart r z₁) i ≤
      roundProbDist N₂ (isProbDist_logisticNormalChart r z₂) i) :
    pooledRoundProbDist N₁ N₂ (isProbDist_logisticNormalChart r z₁)
      (isProbDist_logisticNormalChart r z₂) i ≤
      roundProbDist N₂ (isProbDist_logisticNormalChart r z₂) i :=
  pooledRoundProbDist_le_roundProbDist hN₁ hN₂ _ _ hle

/-- If two logistic-normal chart distributions lie in the same `(1 / K)`-grid count bucket, their
discrete total variation distance is at most `|ι| / K`. -/
theorem finTvDist_logisticNormalChart_le_of_priorGridBucket_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} (hK : 0 < K) (r : ι)
    {z₁ z₂ : EuclideanSpace ℝ {i // i ≠ r}}
    (hbucket : priorGridBucket K (isProbDist_logisticNormalChart r z₁) =
      priorGridBucket K (isProbDist_logisticNormalChart r z₂)) :
    finTvDist (fun i : ι ↦ TauCeti.Probability.logisticNormalChart r z₁ i)
      (fun i : ι ↦ TauCeti.Probability.logisticNormalChart r z₂ i) ≤
      (Fintype.card ι : ℝ) / (K : ℝ) :=
  finTvDist_le_of_priorGridBucket_eq _ _ hK hbucket

/-- If two logistic-normal chart distributions lie in the same `(1 / K)`-grid count bucket, their
$\ell^1$ distance is at most `2 * |ι| / K`. -/
theorem logisticNormalChart_l1_le_of_priorGridBucket_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} (hK : 0 < K) (r : ι)
    {z₁ z₂ : EuclideanSpace ℝ {i // i ≠ r}}
    (hbucket : priorGridBucket K (isProbDist_logisticNormalChart r z₁) =
      priorGridBucket K (isProbDist_logisticNormalChart r z₂)) :
    ∑ i : ι,
      |TauCeti.Probability.logisticNormalChart r z₁ i -
        TauCeti.Probability.logisticNormalChart r z₂ i| ≤
      2 * (Fintype.card ι : ℝ) / (K : ℝ) := by
  have htv := finTvDist_logisticNormalChart_le_of_priorGridBucket_eq hK r hbucket
  rw [finTvDist_apply] at htv
  have hmul :
      2 * ((Fintype.card ι : ℝ) / (K : ℝ)) = 2 * (Fintype.card ι : ℝ) / (K : ℝ) := by
    ring
  linarith

end ExchangeabilityAndRelabeling

section BarycenterAndWitnesses

/-- At zero log-ratios, the logistic-normal chart evaluates to the uniform simplex barycenter
`(|ι| : ℝ)⁻¹` in every coordinate. -/
theorem logisticNormalChart_zero_eq_inv_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι) (i : ι) :
    TauCeti.Probability.logisticNormalChart r (0 : EuclideanSpace ℝ {j // j ≠ r}) i =
      (Fintype.card ι : ℝ)⁻¹ := by
  have hconst : ∀ j : ι,
      TauCeti.Probability.logisticNormalChart r (0 : EuclideanSpace ℝ {k // k ≠ r}) j =
        TauCeti.Probability.logisticNormalChart r (0 : EuclideanSpace ℝ {k // k ≠ r}) r := by
    intro j
    by_cases hj : j = r
    · subst hj
      rfl
    · let j' : {k // k ≠ r} := ⟨j, hj⟩
      change TauCeti.Probability.logisticNormalChart r 0 (j' : ι) =
        TauCeti.Probability.logisticNormalChart r 0 r
      rw [TauCeti.Probability.logisticNormalChart_apply_coe,
        TauCeti.Probability.logisticNormalChart_apply_self]
      have hz : (0 : EuclideanSpace ℝ {k // k ≠ r}) j' = 0 := rfl
      rw [hz, Real.exp_zero, one_div]
  have hsum :
      (Fintype.card ι : ℝ) *
        TauCeti.Probability.logisticNormalChart r (0 : EuclideanSpace ℝ {k // k ≠ r}) r = 1 := by
    calc
      (Fintype.card ι : ℝ) *
          TauCeti.Probability.logisticNormalChart r (0 : EuclideanSpace ℝ {k // k ≠ r}) r =
          ∑ _ : ι,
            TauCeti.Probability.logisticNormalChart r (0 : EuclideanSpace ℝ {k // k ≠ r}) r := by
        simp
      _ = ∑ j : ι,
            TauCeti.Probability.logisticNormalChart r (0 : EuclideanSpace ℝ {k // k ≠ r}) j :=
        Finset.sum_congr rfl fun j _ ↦ (hconst j).symm
      _ = 1 := TauCeti.Probability.sum_logisticNormalChart r 0
  have hself :
      TauCeti.Probability.logisticNormalChart r (0 : EuclideanSpace ℝ {k // k ≠ r}) r =
        (Fintype.card ι : ℝ)⁻¹ :=
    eq_inv_of_mul_eq_one_right hsum
  exact (hconst i).trans hself

/-- The zero-logit uniform barycenter is a `(1 / N)`-grid distribution whenever `|ι| ∣ N`. -/
theorem isGridProbDist_logisticNormalChart_zero_of_dvd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} (hN : 0 < N) (hdvd : Fintype.card ι ∣ N) (r : ι) :
    IsGridProbDist (1 / (N : ℝ))
      (fun i : ι ↦ TauCeti.Probability.logisticNormalChart r
        (0 : EuclideanSpace ℝ {j // j ≠ r}) i) := by
  refine ⟨isProbDist_logisticNormalChart r 0, fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k, ?_⟩
  dsimp only
  rw [logisticNormalChart_zero_eq_inv_card r i]
  have _hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨r⟩)
  have hk_ne : k ≠ 0 := by
    rintro rfl
    simp at hk
    omega
  have _hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
  have hNcast : (N : ℝ) = (Fintype.card ι : ℝ) * (k : ℝ) := by
    exact_mod_cast hk
  rw [hNcast]
  field_simp

/-- Sharpness of grid divisibility: if `0 < N` and `¬ |ι| ∣ N`, then the zero-logit uniform
barycenter is not a `(1 / N)`-grid distribution. -/
theorem not_isGridProbDist_logisticNormalChart_zero_of_not_dvd {ι : Type*} [Fintype ι]
    [DecidableEq ι] {N : ℕ} (hN : 0 < N) (hndvd : ¬ Fintype.card ι ∣ N) (r : ι) :
    ¬ IsGridProbDist (1 / (N : ℝ))
      (fun i : ι ↦ TauCeti.Probability.logisticNormalChart r
        (0 : EuclideanSpace ℝ {j // j ≠ r}) i) := by
  intro hgrid
  obtain ⟨k, hk⟩ := hgrid.exists_nat_mul r
  dsimp only at hk
  rw [logisticNormalChart_zero_eq_inv_card] at hk
  have _hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨r⟩)
  have hNcast : (N : ℝ) = ((Fintype.card ι * k : ℕ) : ℝ) := by
    push_cast
    have hmul : (Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ) * (N : ℝ) =
        (k : ℝ) * (1 / (N : ℝ)) * (Fintype.card ι : ℝ) * (N : ℝ) := by
      rw [← hk]
    field_simp at hmul
    linarith
  have hNat : N = Fintype.card ι * k := Nat.cast_inj.mp hNcast
  exact hndvd ⟨k, hNat⟩

/-- Two-category specialization: the zero-logit two-category chart is an exact `(1 / 2)`-grid
distribution. -/
theorem isGridProbDist_logisticNormalChart_two_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = 2) (r : ι) :
    IsGridProbDist (1 / 2)
      (fun i : ι ↦ TauCeti.Probability.logisticNormalChart r
        (0 : EuclideanSpace ℝ {j // j ≠ r}) i) := by
  simpa using isGridProbDist_logisticNormalChart_zero_of_dvd (N := 2) (by decide)
    (hι ▸ dvd_rfl) r

/-- Explicit three-category log-ratio vector `(log 2, log 3)` on `{i : Fin 3 // i ≠ 0}`. -/
def threeCategoryLogitVector : EuclideanSpace ℝ {i : Fin 3 // i ≠ (0 : Fin 3)} :=
  WithLp.toLp 2 fun j : {i : Fin 3 // i ≠ (0 : Fin 3)} ↦
    if (j : Fin 3) = 1 then Real.log 2 else Real.log 3

/-- Unfolding formula for `threeCategoryLogitVector`. -/
theorem threeCategoryLogitVector_def :
    threeCategoryLogitVector =
      WithLp.toLp 2 (fun j : {i : Fin 3 // i ≠ (0 : Fin 3)} ↦
        if (j : Fin 3) = 1 then Real.log 2 else Real.log 3) := by
  rfl

/-- Coordinatewise evaluation of `threeCategoryLogitVector`. -/
@[simp]
theorem threeCategoryLogitVector_apply (j : {i : Fin 3 // i ≠ (0 : Fin 3)}) :
    threeCategoryLogitVector j = if (j : Fin 3) = 1 then Real.log 2 else Real.log 3 := by
  rfl

private lemma sum_exp_threeCategoryLogitVector :
    ∑ j : {i : Fin 3 // i ≠ (0 : Fin 3)}, Real.exp (threeCategoryLogitVector j) = 5 := by
  have huniv :
      (Finset.univ : Finset {i : Fin 3 // i ≠ (0 : Fin 3)}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext x
    rcases x with ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · simp
    · simp
  have hne : (⟨1, by decide⟩ : {i : Fin 3 // i ≠ (0 : Fin 3)}) ≠ ⟨2, by decide⟩ := by
    decide
  rw [huniv, Finset.sum_pair hne]
  simp only [threeCategoryLogitVector_apply]
  have h2 : ((⟨2, by decide⟩ : {i : Fin 3 // i ≠ (0 : Fin 3)}) : Fin 3) ≠ 1 := by decide
  simp only [h2, ↓reduceIte]
  rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  norm_num

/-- The three-category logistic-normal chart at `threeCategoryLogitVector` equals
`![1 / 6, 1 / 3, 1 / 2]`. -/
theorem threeCategoryLogisticChart_apply :
    (fun i : Fin 3 ↦
      TauCeti.Probability.logisticNormalChart (0 : Fin 3) threeCategoryLogitVector i) =
      ![1 / 6, 1 / 3, 1 / 2] := by
  ext i
  fin_cases i
  · dsimp
    rw [TauCeti.Probability.logisticNormalChart_apply_self, sum_exp_threeCategoryLogitVector]
    norm_num
  · dsimp
    have h1 := TauCeti.Probability.logisticNormalChart_apply_coe
      (0 : Fin 3) threeCategoryLogitVector ⟨1, by decide⟩
    dsimp only at h1
    rw [h1, sum_exp_threeCategoryLogitVector, threeCategoryLogitVector_apply]
    simp only [↓reduceIte]
    rw [Real.exp_log (by norm_num)]
    norm_num
  · dsimp
    have h2 := TauCeti.Probability.logisticNormalChart_apply_coe
      (0 : Fin 3) threeCategoryLogitVector ⟨2, by decide⟩
    dsimp only at h2
    rw [h2, sum_exp_threeCategoryLogitVector, threeCategoryLogitVector_apply]
    have hne2 : ((⟨2, by decide⟩ : {k : Fin 3 // k ≠ (0 : Fin 3)}) : Fin 3) ≠ 1 := by decide
    simp only [hne2, ↓reduceIte]
    rw [Real.exp_log (by norm_num)]
    norm_num

/-- Exact `(1 / 6)`-grid membership for the three-category logistic-normal chart witness. -/
theorem isGridProbDist_threeCategoryLogisticChart_one_sixth :
    IsGridProbDist (1 / 6)
      (fun i : Fin 3 ↦
        TauCeti.Probability.logisticNormalChart (0 : Fin 3) threeCategoryLogitVector i) := by
  refine ⟨isProbDist_logisticNormalChart (0 : Fin 3) threeCategoryLogitVector, fun i ↦ ?_⟩
  dsimp only
  have heq := congr_fun threeCategoryLogisticChart_apply i
  dsimp only at heq
  rw [heq]
  fin_cases i
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩

/-- Non-degenerate sharpness witness: the three-category logistic-normal chart
`![1 / 6, 1 / 3, 1 / 2]` is not a `(1 / 5)`-grid probability distribution. -/
theorem not_isGridProbDist_threeCategoryLogisticChart_one_fifth :
    ¬ IsGridProbDist (1 / 5)
      (fun i : Fin 3 ↦
        TauCeti.Probability.logisticNormalChart (0 : Fin 3) threeCategoryLogitVector i) := by
  intro hgrid
  obtain ⟨k, hk⟩ := hgrid.exists_nat_mul 0
  dsimp only at hk
  have heq := congr_fun threeCategoryLogisticChart_apply 0
  dsimp only at heq
  rw [heq] at hk
  simp only [Matrix.cons_val_zero] at hk
  have hcast : (5 : ℝ) = ((6 * k : ℕ) : ℝ) := by
    push_cast
    linarith
  have hnat : 5 = 6 * k := Nat.cast_inj.mp hcast
  omega

/-- Combined non-degenerate three-category witness: strict simplex positivity, unit sum,
exact coordinates `![1 / 6, 1 / 3, 1 / 2]`, `(1 / 6)`-grid exactness, `(1 / 5)`-grid
impossibility, and quantitative `(1 / N)`-grid rounding in $\ell^1$ and total variation. -/
private theorem threeCategoryLogistic_gridRound_witness :
    (∀ i : Fin 3,
      0 < TauCeti.Probability.logisticNormalChart (0 : Fin 3) threeCategoryLogitVector i) ∧
    (∑ i : Fin 3,
      TauCeti.Probability.logisticNormalChart (0 : Fin 3) threeCategoryLogitVector i = 1) ∧
    ((fun i : Fin 3 ↦
      TauCeti.Probability.logisticNormalChart (0 : Fin 3) threeCategoryLogitVector i) =
      ![1 / 6, 1 / 3, 1 / 2]) ∧
    IsGridProbDist (1 / 6)
      (fun i : Fin 3 ↦
        TauCeti.Probability.logisticNormalChart (0 : Fin 3) threeCategoryLogitVector i) ∧
    ¬ IsGridProbDist (1 / 5)
      (fun i : Fin 3 ↦
        TauCeti.Probability.logisticNormalChart (0 : Fin 3) threeCategoryLogitVector i) ∧
    (∀ {N : ℕ}, 0 < N →
      IsGridProbDist (1 / (N : ℝ))
        (roundProbDist N
          (isProbDist_logisticNormalChart (0 : Fin 3) threeCategoryLogitVector)) ∧
      (∑ i : Fin 3,
        |roundProbDist N
            (isProbDist_logisticNormalChart (0 : Fin 3) threeCategoryLogitVector) i -
          TauCeti.Probability.logisticNormalChart (0 : Fin 3) threeCategoryLogitVector i| ≤
        3 / (N : ℝ)) ∧
      finTvDist
        (fun i : Fin 3 ↦
          TauCeti.Probability.logisticNormalChart (0 : Fin 3) threeCategoryLogitVector i)
        (roundProbDist N
          (isProbDist_logisticNormalChart (0 : Fin 3) threeCategoryLogitVector)) ≤
        3 / (2 * (N : ℝ))) := by
  refine ⟨TauCeti.Probability.logisticNormalChart_pos (0 : Fin 3) threeCategoryLogitVector,
    TauCeti.Probability.sum_logisticNormalChart (0 : Fin 3) threeCategoryLogitVector,
    threeCategoryLogisticChart_apply,
    isGridProbDist_threeCategoryLogisticChart_one_sixth,
    not_isGridProbDist_threeCategoryLogisticChart_one_fifth,
    fun {N} hN ↦ ?_⟩
  refine ⟨isGridProbDist_roundProbDist_logisticNormalChart hN (0 : Fin 3) threeCategoryLogitVector,
    ?_, ?_⟩
  · simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      logisticNormalChart_gridApprox_l1_le hN (0 : Fin 3) threeCategoryLogitVector
  · simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      finTvDist_logisticNormalChart_roundProbDist_le hN (0 : Fin 3) threeCategoryLogitVector

end BarycenterAndWitnesses

end PaperLib.Statistics.GeneralizedLinear
