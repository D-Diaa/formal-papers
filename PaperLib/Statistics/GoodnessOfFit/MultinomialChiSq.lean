module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import TauCeti.Probability.Quantile

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.Concentration.SubGamma
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Categorical.Basic
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Independence.InfinitePi

/-!
# Multinomial Goodness-of-Fit Statistics, Truncated Chi-Squared Tail Bounds, and Asymptotics

Finite-sample moment identities, Chebyshev tail bounds for the truncated chi-squared statistic
under multinomial sampling, asymptotic chi-squared weak convergence of Pearson's chi-squared
statistic, and sub-gamma tail and quantile upper bounds for the chi-squared distribution.

## Main declarations

- `Statistics.truncatedChiSq`, `Statistics.truncatedChiSq_def`,
  `Statistics.measurable_truncatedChiSq`: truncated multinomial chi-squared statistic
  $\sum_i ((k_i - n q_i)^2 - k_i) / c_i$.
- `Statistics.pearsonChiSq`, `Statistics.pearsonChiSq_def`, `Statistics.pearsonChiSq_nonneg`,
  `Statistics.measurable_pearsonChiSq`: Pearson's chi-squared goodness-of-fit statistic
  $\sum_i (k_i - n q_i)^2 / (n q_i)$.
- `Statistics.integral_truncatedChiSq_multinomialMeasure`,
  `Statistics.integral_truncatedChiSq_multinomialMeasure_nonpos`,
  `Statistics.variance_truncatedChiSq_multinomialMeasure`,
  `Statistics.variance_truncatedChiSq_multinomialMeasure_le`,
  `Statistics.measureReal_truncatedChiSq_ge_le`,
  `Statistics.measureReal_truncatedChiSq_max_ge_le`: exact multinomial mean and variance via
  the Hoeffding U-statistic decomposition, variance bound $2 n^2 \sum_i (q_i / c_i)^2$, and
  finite-sample tail bound (including the $c_i = \max(q_i, 1 / |\iota|)$ specialization).
- `Statistics.tendstoInDistribution_pearsonChiSq_chiSquared`,
  `Statistics.limsup_measureReal_pearsonChiSq_ge_le`,
  `Statistics.tendsto_measureReal_pearsonChiSq_ge`,
  `Statistics.limsup_measureReal_pearsonChiSq_ge_quantile_le`: asymptotic $\chi^2_{L-1}$ weak
  convergence of Pearson's statistic and Portmanteau tail/quantile calibration bounds.
- `Statistics.measureReal_chiSquaredMeasure_ge_le_exp`,
  `Statistics.quantile_chiSquaredMeasure_le`,
  `Statistics.quantile_chiSquaredMeasure_nat_le`: Laurent--Massart / Birge upper tail and
  quantile bounds for `TauCeti.Probability.chiSquaredMeasure`.
- `Statistics.exists_nontrivial_multinomialChiSq_witness`: non-degenerate `Fin 2` witness
  verifying joint satisfiability of the hypotheses and strict variance positivity.
-/

public section

open Convexity Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Statistics

/-! ### 1. Truncated and Pearson Chi-Squared Statistics -/

section Definitions

/-- The weighted truncated chi-squared goodness-of-fit statistic
`∑ i, ((k i - n * q i) ^ 2 - k i) / c i` for observed cell counts `k : ι → ℕ`, sample size `n`,
null probabilities `q`, and denominator weights `c`. -/
noncomputable def truncatedChiSq {ι : Type*} [Fintype ι]
    (n : ℕ) (q c : ι → ℝ) (k : ι → ℕ) : ℝ :=
  ∑ i : ι, (((k i : ℝ) - (n : ℝ) * q i) ^ 2 - (k i : ℝ)) / c i

/-- Defining formula for `Statistics.truncatedChiSq`. -/
theorem truncatedChiSq_def {ι : Type*} [Fintype ι]
    (n : ℕ) (q c : ι → ℝ) (k : ι → ℕ) :
    truncatedChiSq n q c k =
      ∑ i : ι, (((k i : ℝ) - (n : ℝ) * q i) ^ 2 - (k i : ℝ)) / c i := by
  rfl

/-- `truncatedChiSq n q c` is measurable on the discrete count space `ι → ℕ`. -/
theorem measurable_truncatedChiSq {ι : Type*} [Fintype ι]
    (n : ℕ) (q c : ι → ℝ) :
    Measurable (truncatedChiSq n q c) :=
  Measurable.of_discrete

/-- Pearson's chi-squared goodness-of-fit statistic
`∑ i, (k i - n * q i) ^ 2 / (n * q i)` for observed cell counts `k : ι → ℕ`, sample size `n`,
and null probabilities `q`. -/
noncomputable def pearsonChiSq {ι : Type*} [Fintype ι]
    (n : ℕ) (q : ι → ℝ) (k : ι → ℕ) : ℝ :=
  ∑ i : ι, ((k i : ℝ) - (n : ℝ) * q i) ^ 2 / ((n : ℝ) * q i)

/-- Defining formula for `Statistics.pearsonChiSq`. -/
theorem pearsonChiSq_def {ι : Type*} [Fintype ι]
    (n : ℕ) (q : ι → ℝ) (k : ι → ℕ) :
    pearsonChiSq n q k =
      ∑ i : ι, ((k i : ℝ) - (n : ℝ) * q i) ^ 2 / ((n : ℝ) * q i) := by
  rfl

/-- Pearson's chi-squared statistic is nonnegative whenever the reference probabilities `q` are
nonnegative. -/
theorem pearsonChiSq_nonneg {ι : Type*} [Fintype ι]
    (n : ℕ) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (k : ι → ℕ) :
    0 ≤ pearsonChiSq n q k := by
  rw [pearsonChiSq_def]
  exact Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg n) (hq i))

/-- `pearsonChiSq n q` is measurable on the discrete count space `ι → ℕ`. -/
theorem measurable_pearsonChiSq {ι : Type*} [Fintype ι]
    (n : ℕ) (q : ι → ℝ) :
    Measurable (pearsonChiSq n q) :=
  Measurable.of_discrete

end Definitions

/-! ### 2. Exact Moments and Finite-Sample Tail Bound for the Truncated Chi-Squared Statistic -/

section TruncatedChiSq

private noncomputable def cellCounts {ι : Type*} [DecidableEq ι] (n : ℕ) (ω : Fin n → ι) (i : ι) :
    ℕ :=
  (Finset.univ.filter fun r : Fin n ↦ ω r = i).card

private noncomputable def centeredInd {ι : Type*} [DecidableEq ι] (q : StdSimplex ℝ≥0 ι)
    (x i : ι) : ℝ :=
  (if x = i then (1 : ℝ) else 0) - (q.weights i : ℝ)

private noncomputable def linKernel {ι : Type*} [Fintype ι] (q : StdSimplex ℝ≥0 ι)
    (c : ι → ℝ) (x : ι) : ℝ :=
  (q.weights x : ℝ) / c x - ∑ i : ι, (q.weights i : ℝ) ^ 2 / c i

private noncomputable def pairKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : StdSimplex ℝ≥0 ι) (c : ι → ℝ) (x y : ι) : ℝ :=
  ∑ i : ι, centeredInd q x i * centeredInd q y i / c i

private lemma pairKernel_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : StdSimplex ℝ≥0 ι) (c : ι → ℝ) (x y : ι) :
    pairKernel q c x y = pairKernel q c y x := by
  simp only [pairKernel]; congr 1; ext i; ring

private lemma truncatedChiSq_cellCounts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (q : StdSimplex ℝ≥0 ι) (c : ι → ℝ) (ω : Fin n → ι) :
    truncatedChiSq n (fun i ↦ (q.weights i : ℝ)) c (cellCounts n ω) =
      -(n : ℝ) * (∑ i : ι, (q.weights i : ℝ) ^ 2 / c i)
      - 2 * (∑ r : Fin n, linKernel q c (ω r))
      + ∑ r : Fin n, ∑ s ∈ Finset.univ.erase r, pairKernel q c (ω r) (ω s) := by
  rw [truncatedChiSq_def]
  have hterm (i : ι) :
      ((cellCounts n ω i : ℝ) - (n : ℝ) * (q.weights i : ℝ)) ^ 2 - (cellCounts n ω i : ℝ) =
        (∑ r : Fin n, (-2 * (q.weights i : ℝ) * (if ω r = i then (1 : ℝ) else 0) +
          (q.weights i : ℝ) ^ 2)) +
        ∑ r : Fin n, ∑ s ∈ Finset.univ.erase r,
          centeredInd q (ω r) i * centeredInd q (ω s) i := by
    have hcc : (cellCounts n ω i : ℝ) = ∑ r : Fin n, if ω r = i then (1 : ℝ) else 0 := by
      simp [cellCounts, Finset.sum_boole]
    have hdiff : (cellCounts n ω i : ℝ) - (n : ℝ) * (q.weights i : ℝ) =
        ∑ r : Fin n, centeredInd q (ω r) i := by
      rw [hcc, show (n : ℝ) * (q.weights i : ℝ) = ∑ _r : Fin n, (q.weights i : ℝ) by simp,
        ← Finset.sum_sub_distrib]; rfl
    rw [hdiff, sq, Finset.sum_mul]
    have hsplit :
        ∑ r : Fin n, centeredInd q (ω r) i * ∑ s : Fin n, centeredInd q (ω s) i =
          (∑ r : Fin n, centeredInd q (ω r) i ^ 2) +
          ∑ r : Fin n, ∑ s ∈ Finset.univ.erase r,
            centeredInd q (ω r) i * centeredInd q (ω s) i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), sq]
    rw [hsplit, hcc]
    have hsub :
        (∑ r : Fin n, centeredInd q (ω r) i ^ 2) -
          (∑ r : Fin n, if ω r = i then (1 : ℝ) else 0) =
          ∑ r : Fin n, (-2 * (q.weights i : ℝ) * (if ω r = i then (1 : ℝ) else 0) +
            (q.weights i : ℝ) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by dsimp [centeredInd]; split_ifs <;> ring
    linarith
  have hsum :
      ∑ i : ι, (((cellCounts n ω i : ℝ) - (n : ℝ) * (q.weights i : ℝ)) ^ 2 -
        (cellCounts n ω i : ℝ)) / c i =
        (∑ i : ι, (∑ r : Fin n, (-2 * (q.weights i : ℝ) * (if ω r = i then (1 : ℝ) else 0) +
          (q.weights i : ℝ) ^ 2)) / c i) +
        (∑ i : ι, (∑ r : Fin n, ∑ s ∈ Finset.univ.erase r,
          centeredInd q (ω r) i * centeredInd q (ω s) i) / c i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hterm i, add_div]
  rw [hsum]
  have h1 :
      ∑ i : ι, (∑ r : Fin n, (-2 * (q.weights i : ℝ) * (if ω r = i then (1 : ℝ) else 0) +
        (q.weights i : ℝ) ^ 2)) / c i =
        -(n : ℝ) * (∑ i : ι, (q.weights i : ℝ) ^ 2 / c i) -
        2 * (∑ r : Fin n, linKernel q c (ω r)) := by
    simp_rw [Finset.sum_div]; rw [Finset.sum_comm]
    have hr (r : Fin n) :
        ∑ i : ι, (-2 * (q.weights i : ℝ) * (if ω r = i then (1 : ℝ) else 0) +
          (q.weights i : ℝ) ^ 2) / c i =
          -(∑ i : ι, (q.weights i : ℝ) ^ 2 / c i) - 2 * linKernel q c (ω r) := by
      simp_rw [add_div, Finset.sum_add_distrib]
      have hite :
          ∑ i : ι, -2 * (q.weights i : ℝ) * (if ω r = i then (1 : ℝ) else 0) / c i =
            -2 * ((q.weights (ω r) : ℝ) / c (ω r)) := by
        rw [Finset.sum_eq_single (ω r)]
        · simp; ring
        · intro i _ hi; simp [hi.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hite]; dsimp [linKernel]; ring
    simp_rw [hr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]; ring
  have h2 :
      ∑ i : ι, (∑ r : Fin n, ∑ s ∈ Finset.univ.erase r,
        centeredInd q (ω r) i * centeredInd q (ω s) i) / c i =
        ∑ r : Fin n, ∑ s ∈ Finset.univ.erase r, pairKernel q c (ω r) (ω s) := by
    simp_rw [Finset.sum_div]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_comm]; rfl
  rw [h1, h2]

private lemma sum_coe_weights_eq_one {ι : Type*} [Fintype ι] (q : StdSimplex ℝ≥0 ι) :
    ∑ x : ι, (q.weights x : ℝ) = 1 := by
  exact_mod_cast q.total_of_fintype

section DiscreteHelpers

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

private noncomputable def catProd (n : ℕ) (q : StdSimplex ℝ≥0 ι) : Measure (Fin n → ι) :=
  Measure.pi fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure q

omit [DiscreteMeasurableSpace ι] in
private lemma isProbabilityMeasure_catProd (n : ℕ) (q : StdSimplex ℝ≥0 ι) :
    IsProbabilityMeasure (catProd n q) := by
  dsimp [catProd]; infer_instance

private lemma integral_linKernel (q : StdSimplex ℝ≥0 ι) (c : ι → ℝ) :
    ∫ x, linKernel q c x ∂TauCeti.Probability.categoricalMeasure q = 0 := by
  rw [TauCeti.Probability.integral_categoricalMeasure]
  simp_rw [smul_eq_mul, linKernel, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, sum_coe_weights_eq_one, one_mul]
  have h1 : ∑ x : ι, (q.weights x : ℝ) * ((q.weights x : ℝ) / c x) =
      ∑ x : ι, (q.weights x : ℝ) ^ 2 / c x :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h1, sub_self]

private lemma integral_linKernel_sq (q : StdSimplex ℝ≥0 ι) (c : ι → ℝ) :
    ∫ x, linKernel q c x ^ 2 ∂TauCeti.Probability.categoricalMeasure q =
      (∑ i : ι, (q.weights i : ℝ) ^ 3 / (c i) ^ 2) -
      (∑ i : ι, (q.weights i : ℝ) ^ 2 / c i) ^ 2 := by
  rw [TauCeti.Probability.integral_categoricalMeasure]
  set M : ℝ := ∑ i : ι, (q.weights i : ℝ) ^ 2 / c i
  have hexp :
      ∑ x : ι, (q.weights x : ℝ) • linKernel q c x ^ 2 =
        (∑ x : ι, (q.weights x : ℝ) ^ 3 / (c x) ^ 2) -
        2 * M * (∑ x : ι, (q.weights x : ℝ) ^ 2 / c x) +
        M ^ 2 * (∑ x : ι, (q.weights x : ℝ)) := by
    rw [Finset.mul_sum (a := 2 * M), Finset.mul_sum (a := M ^ 2), ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by simp only [smul_eq_mul, linKernel]; ring
  rw [hexp, sum_coe_weights_eq_one]; ring

private lemma integral_catProd_eval {n : ℕ} (q : StdSimplex ℝ≥0 ι) (r : Fin n) (f : ι → ℝ) :
    ∫ ω, f (ω r) ∂catProd n q = ∫ x, f x ∂TauCeti.Probability.categoricalMeasure q := by
  have hmp : MeasurePreserving (fun ω : Fin n → ι ↦ ω r) (catProd n q)
      (TauCeti.Probability.categoricalMeasure q) :=
    measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure q) r
  rw [← hmp.map_eq, integral_map (measurable_pi_apply r).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]

private lemma indepFun_catProd_coord_of_not_mem {n : ℕ} (q : StdSimplex ℝ≥0 ι)
    {S : Finset (Fin n)} {u : Fin n} (hu : u ∉ S) (f : (S → ι) → ℝ) (g : ι → ℝ) :
    IndepFun (fun ω : Fin n → ι ↦ f (fun j ↦ ω j.1)) (fun ω : Fin n → ι ↦ g (ω u))
      (catProd n q) := by
  have hind : iIndepFun (fun r (ω : Fin n → ι) ↦ ω r) (catProd n q) := by
    simpa [catProd] using
      iIndepFun_pi (μ := fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure q)
        (X := fun _ (x : ι) ↦ x) (fun _ ↦ measurable_id.aemeasurable)
  have hset := hind.indepFun_finset S {u} (Finset.disjoint_singleton_right.mpr hu)
    (fun r ↦ measurable_pi_apply r)
  exact hset.comp Measurable.of_discrete
    (Measurable.of_discrete (f := fun v : ({u} : Finset (Fin n)) → ι ↦
      g (v ⟨u, Finset.mem_singleton_self u⟩)))

section DecidableHelpers

variable [DecidableEq ι]

private lemma map_cellCounts_catProd (n : ℕ) (q : StdSimplex ℝ≥0 ι) :
    (catProd n q).map (cellCounts n) = TauCeti.Probability.multinomialMeasure n q := by
  have h := TauCeti.Probability.map_card_filter_pi_categoricalMeasure (J := Fin n) q
  rw [Fintype.card_fin] at h
  exact h

private lemma integral_centeredInd (q : StdSimplex ℝ≥0 ι) (i : ι) :
    ∫ x, centeredInd q x i ∂TauCeti.Probability.categoricalMeasure q = 0 := by
  rw [TauCeti.Probability.integral_categoricalMeasure]
  simp_rw [smul_eq_mul, centeredInd, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ x : ι, (q.weights x : ℝ) * (if x = i then (1 : ℝ) else 0) = (q.weights i : ℝ) := by
    rw [Finset.sum_eq_single i] <;> simp_all
  rw [h1, ← Finset.sum_mul, sum_coe_weights_eq_one, one_mul, sub_self]

private lemma integral_centeredInd_mul (q : StdSimplex ℝ≥0 ι) (i j : ι) :
    ∫ x, centeredInd q x i * centeredInd q x j ∂TauCeti.Probability.categoricalMeasure q =
      (if i = j then (q.weights i : ℝ) else 0) - (q.weights i : ℝ) * (q.weights j : ℝ) := by
  rw [TauCeti.Probability.integral_categoricalMeasure]
  have hsingle (a : ι) :
      ∑ x : ι, (q.weights x : ℝ) * (if x = a then (1 : ℝ) else 0) = (q.weights a : ℝ) := by
    rw [Finset.sum_eq_single a] <;> simp_all
  have hpair :
      ∑ x : ι, (q.weights x : ℝ) *
        ((if x = i then (1 : ℝ) else 0) * (if x = j then (1 : ℝ) else 0)) =
        if i = j then (q.weights i : ℝ) else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hexp :
      ∑ x : ι, (q.weights x : ℝ) • (centeredInd q x i * centeredInd q x j) =
        (∑ x : ι, (q.weights x : ℝ) *
          ((if x = i then (1 : ℝ) else 0) * (if x = j then (1 : ℝ) else 0))) -
        (q.weights j : ℝ) * (∑ x : ι, (q.weights x : ℝ) * (if x = i then (1 : ℝ) else 0)) -
        (q.weights i : ℝ) * (∑ x : ι, (q.weights x : ℝ) * (if x = j then (1 : ℝ) else 0)) +
        (q.weights i : ℝ) * (q.weights j : ℝ) * (∑ x : ι, (q.weights x : ℝ)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by simp only [smul_eq_mul, centeredInd]; ring
  rw [hexp, hpair, hsingle i, hsingle j, sum_coe_weights_eq_one]; ring

private lemma integral_catProd_mul_centeredInd_eq_zero {n : ℕ} (q : StdSimplex ℝ≥0 ι)
    {S : Finset (Fin n)} {u : Fin n} (hu : u ∉ S) (f : (S → ι) → ℝ) (i : ι) :
    ∫ ω, f (fun j ↦ ω j.1) * centeredInd q (ω u) i ∂catProd n q = 0 := by
  have _ := isProbabilityMeasure_catProd n q
  have hmul := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral
    (indepFun_catProd_coord_of_not_mem q hu f (fun x ↦ centeredInd q x i))
    Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
  change ∫ ω, f (fun j ↦ ω j.1) * centeredInd q (ω u) i ∂catProd n q =
    (∫ ω, f (fun j ↦ ω j.1) ∂catProd n q) * ∫ ω, centeredInd q (ω u) i ∂catProd n q at hmul
  rw [hmul, integral_catProd_eval q u (fun x ↦ centeredInd q x i), integral_centeredInd, mul_zero]

private lemma integral_catProd_pairKernel_eq_zero {n : ℕ} (q : StdSimplex ℝ≥0 ι) (c : ι → ℝ)
    {r s : Fin n} (hrs : r ≠ s) :
    ∫ ω, pairKernel q c (ω r) (ω s) ∂catProd n q = 0 := by
  have _ := isProbabilityMeasure_catProd n q
  simp only [pairKernel]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let f : (({r} : Finset (Fin n)) → ι) → ℝ := fun v ↦
    centeredInd q (v ⟨r, Finset.mem_singleton_self r⟩) i / c i
  rw [show (fun ω : Fin n → ι ↦ centeredInd q (ω r) i * centeredInd q (ω s) i / c i) =
    fun ω ↦ f (fun j ↦ ω j.1) * centeredInd q (ω s) i by ext ω; dsimp [f]; ring]
  exact integral_catProd_mul_centeredInd_eq_zero q (Finset.notMem_singleton.mpr hrs.symm) f i

private lemma integral_catProd_linKernel_mul_pairKernel_eq_zero {n : ℕ} (q : StdSimplex ℝ≥0 ι)
    (c : ι → ℝ) (t : Fin n) {r s : Fin n} (hrs : r ≠ s) :
    ∫ ω, linKernel q c (ω t) * pairKernel q c (ω r) (ω s) ∂catProd n q = 0 := by
  have _ := isProbabilityMeasure_catProd n q
  suffices h : ∀ a b : Fin n, a ≠ b → b ≠ t →
      ∫ ω, linKernel q c (ω t) * pairKernel q c (ω a) (ω b) ∂catProd n q = 0 by
    by_cases hst : s = t
    · rw [show (fun ω : Fin n → ι ↦ linKernel q c (ω t) * pairKernel q c (ω r) (ω s)) =
        fun ω ↦ linKernel q c (ω t) * pairKernel q c (ω s) (ω r) by ext ω; rw [pairKernel_symm]]
      exact h s r hrs.symm (hst ▸ hrs)
    · exact h r s hrs hst
  intro a b hab hbt
  simp only [pairKernel, Finset.mul_sum]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let S : Finset (Fin n) := {t, a}
  have hbS : b ∉ S := by simp [S, hbt, hab.symm]
  let f : (S → ι) → ℝ := fun v ↦
    linKernel q c (v ⟨t, by simp [S]⟩) * centeredInd q (v ⟨a, by simp [S]⟩) i / c i
  rw [show (fun ω : Fin n → ι ↦
      linKernel q c (ω t) * (centeredInd q (ω a) i * centeredInd q (ω b) i / c i)) =
    fun ω ↦ f (fun j ↦ ω j.1) * centeredInd q (ω b) i by ext ω; dsimp [f]; ring]
  exact integral_catProd_mul_centeredInd_eq_zero q hbS f i

private lemma integral_catProd_pairKernel_mul_pairKernel_eq_zero {n : ℕ} (q : StdSimplex ℝ≥0 ι)
    (c : ι → ℝ) {r s r' s' : Fin n} (hrs : r ≠ s) (hrs' : r' ≠ s')
    (hne : ({r, s} : Finset (Fin n)) ≠ {r', s'}) :
    ∫ ω, pairKernel q c (ω r) (ω s) * pairKernel q c (ω r') (ω s') ∂catProd n q = 0 := by
  have _ := isProbabilityMeasure_catProd n q
  have haux : ∀ a b a' b' : Fin n, b ∉ ({a, a', b'} : Finset (Fin n)) →
      ∫ ω, pairKernel q c (ω a) (ω b) * pairKernel q c (ω a') (ω b') ∂catProd n q = 0 := by
    intro a b a' b' hb
    simp only [pairKernel, Finset.sum_mul]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let S : Finset (Fin n) := {a, a', b'}
    let f : (S → ι) → ℝ := fun v ↦
      (centeredInd q (v ⟨a, by simp [S]⟩) i / c i) *
        ∑ j : ι, centeredInd q (v ⟨a', by simp [S]⟩) j *
          centeredInd q (v ⟨b', by simp [S]⟩) j / c j
    rw [show (fun ω : Fin n → ι ↦
        centeredInd q (ω a) i * centeredInd q (ω b) i / c i *
          ∑ j : ι, centeredInd q (ω a') j * centeredInd q (ω b') j / c j) =
      fun ω ↦ f (fun k ↦ ω k.1) * centeredInd q (ω b) i by ext ω; dsimp [f]; ring]
    exact integral_catProd_mul_centeredInd_eq_zero q hb f i
  by_cases hs : s ∉ ({r', s'} : Finset (Fin n))
  · exact haux r s r' s'
      (by simp [hrs.symm, Finset.mem_insert, Finset.mem_singleton] at hs ⊢; tauto)
  · by_cases hr : r ∉ ({r', s'} : Finset (Fin n))
    · rw [show (fun ω : Fin n → ι ↦ pairKernel q c (ω r) (ω s) * pairKernel q c (ω r') (ω s')) =
        fun ω ↦ pairKernel q c (ω s) (ω r) * pairKernel q c (ω r') (ω s') by
        ext ω; rw [pairKernel_symm]]
      exact haux s r r' s'
        (by simp [hrs, Finset.mem_insert, Finset.mem_singleton] at hr ⊢; tauto)
    · push Not at hs hr
      have hsub : ({r, s} : Finset (Fin n)) ⊆ {r', s'} := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcard1 : ({r, s} : Finset (Fin n)).card = 2 := Finset.card_pair hrs
      have hcard2 : ({r', s'} : Finset (Fin n)).card = 2 := Finset.card_pair hrs'
      exact absurd (Finset.eq_of_subset_of_card_le hsub (by omega)) hne

private lemma integral_catProd_pairKernel_sq {n : ℕ} (q : StdSimplex ℝ≥0 ι) (c : ι → ℝ)
    {r s : Fin n} (hrs : r ≠ s) :
    ∫ ω, pairKernel q c (ω r) (ω s) ^ 2 ∂catProd n q =
      (∑ i : ι, (q.weights i : ℝ) ^ 2 / (c i) ^ 2) -
      2 * (∑ i : ι, (q.weights i : ℝ) ^ 3 / (c i) ^ 2) +
      (∑ i : ι, (q.weights i : ℝ) ^ 2 / c i) ^ 2 := by
  have _ := isProbabilityMeasure_catProd n q
  have hsq (ω : Fin n → ι) :
      pairKernel q c (ω r) (ω s) ^ 2 =
        ∑ i : ι, ∑ j : ι,
          ((centeredInd q (ω r) i * centeredInd q (ω r) j) *
            (centeredInd q (ω s) i * centeredInd q (ω s) j)) / (c i * c j) := by
    simp only [pairKernel, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hsq]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hinner (i : ι) :
      ∫ ω, ∑ j : ι,
          ((centeredInd q (ω r) i * centeredInd q (ω r) j) *
            (centeredInd q (ω s) i * centeredInd q (ω s) j)) / (c i * c j) ∂catProd n q =
        ∑ j : ι,
          (((if i = j then (q.weights i : ℝ) else 0) - (q.weights i : ℝ) * (q.weights j : ℝ)) ^ 2) /
            (c i * c j) := by
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_div]
    have hmul := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral
      (indepFun_catProd_coord_of_not_mem q (S := {r}) (u := s)
        (Finset.notMem_singleton.mpr hrs.symm)
        (fun v ↦ centeredInd q (v ⟨r, Finset.mem_singleton_self r⟩) i *
          centeredInd q (v ⟨r, Finset.mem_singleton_self r⟩) j)
        (fun x ↦ centeredInd q x i * centeredInd q x j))
      Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
    change ∫ ω, (centeredInd q (ω r) i * centeredInd q (ω r) j) *
        (centeredInd q (ω s) i * centeredInd q (ω s) j) ∂catProd n q =
      (∫ ω, centeredInd q (ω r) i * centeredInd q (ω r) j ∂catProd n q) *
        ∫ ω, centeredInd q (ω s) i * centeredInd q (ω s) j ∂catProd n q at hmul
    rw [hmul, integral_catProd_eval q r (fun x ↦ centeredInd q x i * centeredInd q x j),
      integral_catProd_eval q s (fun x ↦ centeredInd q x i * centeredInd q x j),
      integral_centeredInd_mul, sq]
  simp_rw [hinner]
  have hsplit (i j : ι) :
      ((if i = j then (q.weights i : ℝ) else 0) - (q.weights i : ℝ) * (q.weights j : ℝ)) ^ 2 /
        (c i * c j) =
        (if i = j then (q.weights i : ℝ) ^ 2 / (c i) ^ 2 -
          2 * (q.weights i : ℝ) ^ 3 / (c i) ^ 2 else 0) +
        ((q.weights i : ℝ) ^ 2 / c i) * ((q.weights j : ℝ) ^ 2 / c j) := by
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; ring
    · simp only [hij, ite_false]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hdiag :
      ∑ i : ι, ∑ j : ι,
          (if i = j then (q.weights i : ℝ) ^ 2 / (c i) ^ 2 -
            2 * (q.weights i : ℝ) ^ 3 / (c i) ^ 2 else 0) =
        (∑ i : ι, (q.weights i : ℝ) ^ 2 / (c i) ^ 2) -
        2 * (∑ i : ι, (q.weights i : ℝ) ^ 3 / (c i) ^ 2) := by
    have hinner_ite (i : ι) :
        ∑ j : ι, (if i = j then (q.weights i : ℝ) ^ 2 / (c i) ^ 2 -
          2 * (q.weights i : ℝ) ^ 3 / (c i) ^ 2 else 0) =
          (q.weights i : ℝ) ^ 2 / (c i) ^ 2 - 2 * (q.weights i : ℝ) ^ 3 / (c i) ^ 2 := by
      rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
    simp_rw [hinner_ite, Finset.sum_sub_distrib, mul_div_assoc, ← Finset.mul_sum]
  have hoff :
      ∑ i : ι, ∑ j : ι, ((q.weights i : ℝ) ^ 2 / c i) * ((q.weights j : ℝ) ^ 2 / c j) =
        (∑ i : ι, (q.weights i : ℝ) ^ 2 / c i) ^ 2 := by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
  rw [hdiag, hoff]

end DecidableHelpers

end DiscreteHelpers

variable {ι : Type*} [Fintype ι]

/-- Exact expectation of `Statistics.truncatedChiSq` under `multinomialMeasure n q`:
`E[T] = -n * ∑ i, q_i ^ 2 / c_i`. -/
theorem integral_truncatedChiSq_multinomialMeasure
    (n : ℕ) (q : StdSimplex ℝ≥0 ι) (c : ι → ℝ) :
    ∫ k, truncatedChiSq n (fun i ↦ (q.weights i : ℝ)) c k
      ∂TauCeti.Probability.multinomialMeasure n q =
      -(n : ℝ) * ∑ i : ι, (q.weights i : ℝ) ^ 2 / c i := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  have _ := isProbabilityMeasure_catProd n q
  rw [← map_cellCounts_catProd,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  simp_rw [truncatedChiSq_cellCounts]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
    integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hlin : ∑ r : Fin n, ∫ ω, linKernel q c (ω r) ∂catProd n q = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by rw [integral_catProd_eval, integral_linKernel]
  have hquad :
      ∑ r : Fin n, ∫ ω, ∑ s ∈ Finset.univ.erase r, pairKernel q c (ω r) (ω s) ∂catProd n q = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      exact Finset.sum_eq_zero fun s hs ↦
        integral_catProd_pairKernel_eq_zero q c (Finset.ne_of_mem_erase hs).symm
  rw [hlin, hquad, mul_zero, sub_zero, add_zero]

/-- Under nonnegative denominator weights `c`, `Statistics.truncatedChiSq` has nonpositive
multinomial expectation. -/
theorem integral_truncatedChiSq_multinomialMeasure_nonpos
    (n : ℕ) (q : StdSimplex ℝ≥0 ι) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    ∫ k, truncatedChiSq n (fun i ↦ (q.weights i : ℝ)) c k
      ∂TauCeti.Probability.multinomialMeasure n q ≤ 0 := by
  rw [integral_truncatedChiSq_multinomialMeasure]
  have hsum : 0 ≤ ∑ i : ι, (q.weights i : ℝ) ^ 2 / c i :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hc i)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- Exact variance of `Statistics.truncatedChiSq` under `multinomialMeasure n q`, proved via the
orthogonal Hoeffding decomposition into linear and degenerate order-2 U-statistic components. -/
theorem variance_truncatedChiSq_multinomialMeasure
    (n : ℕ) (q : StdSimplex ℝ≥0 ι) (c : ι → ℝ) :
    Var[truncatedChiSq n (fun i ↦ (q.weights i : ℝ)) c;
      TauCeti.Probability.multinomialMeasure n q] =
      (2 * (n : ℝ) ^ 2 - 2 * (n : ℝ)) * (∑ i : ι, (q.weights i : ℝ) ^ 2 / (c i) ^ 2) +
      (-4 * (n : ℝ) ^ 2 + 8 * (n : ℝ)) * (∑ i : ι, (q.weights i : ℝ) ^ 3 / (c i) ^ 2) +
      (2 * (n : ℝ) ^ 2 - 6 * (n : ℝ)) * (∑ i : ι, (q.weights i : ℝ) ^ 2 / c i) ^ 2 := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  have _ := isProbabilityMeasure_catProd n q
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable,
    integral_truncatedChiSq_multinomialMeasure, ← map_cellCounts_catProd,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  let A₁ : (Fin n → ι) → ℝ := fun ω ↦ -2 * ∑ r : Fin n, linKernel q c (ω r)
  let A₂ : (Fin n → ι) → ℝ := fun ω ↦
    ∑ r : Fin n, ∑ s ∈ Finset.univ.erase r, pairKernel q c (ω r) (ω s)
  have hcent (ω : Fin n → ι) :
      (truncatedChiSq n (fun i ↦ (q.weights i : ℝ)) c (cellCounts n ω) -
        -(n : ℝ) * ∑ i : ι, (q.weights i : ℝ) ^ 2 / c i) ^ 2 =
        A₁ ω ^ 2 + 2 * (A₁ ω * A₂ ω) + A₂ ω ^ 2 := by
    rw [truncatedChiSq_cellCounts]; dsimp [A₁, A₂]; ring
  simp_rw [hcent]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
  have hcross : ∫ ω, A₁ ω * A₂ ω ∂catProd n q = 0 := by
    have hexp (ω : Fin n → ι) :
        A₁ ω * A₂ ω = -2 * ∑ t : Fin n, ∑ r : Fin n, ∑ s ∈ Finset.univ.erase r,
          linKernel q c (ω t) * pairKernel q c (ω r) (ω s) := by
      dsimp [A₁, A₂]; rw [mul_assoc, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.mul_sum]
    simp_rw [hexp]
    rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hzero :
        ∑ t : Fin n, ∫ ω, ∑ r : Fin n, ∑ s ∈ Finset.univ.erase r,
            linKernel q c (ω t) * pairKernel q c (ω r) (ω s) ∂catProd n q = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by
        rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        exact Finset.sum_eq_zero fun r _ ↦ by
          rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
          exact Finset.sum_eq_zero fun s hs ↦
            integral_catProd_linKernel_mul_pairKernel_eq_zero q c t
              (Finset.ne_of_mem_erase hs).symm
    rw [hzero, mul_zero]
  have hA1 :
      ∫ ω, A₁ ω ^ 2 ∂catProd n q =
        4 * (n : ℝ) * ((∑ i : ι, (q.weights i : ℝ) ^ 3 / (c i) ^ 2) -
          (∑ i : ι, (q.weights i : ℝ) ^ 2 / c i) ^ 2) := by
    have hexp (ω : Fin n → ι) :
        A₁ ω ^ 2 = 4 * ∑ r : Fin n, ∑ s : Fin n, linKernel q c (ω r) * linKernel q c (ω s) := by
      dsimp [A₁]; rw [mul_pow, show (-2 : ℝ) ^ 2 = 4 by norm_num, sq, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.mul_sum]
    simp_rw [hexp]
    rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hdiag (r : Fin n) :
        ∫ ω, ∑ s : Fin n, linKernel q c (ω r) * linKernel q c (ω s) ∂catProd n q =
          (∑ i : ι, (q.weights i : ℝ) ^ 3 / (c i) ^ 2) -
            (∑ i : ι, (q.weights i : ℝ) ^ 2 / c i) ^ 2 := by
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, Finset.sum_eq_single r]
      · simp_rw [← sq]
        rw [integral_catProd_eval q r (fun x ↦ linKernel q c x ^ 2), integral_linKernel_sq]
      · intro s _ hsr
        have hmul := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral
          (indepFun_catProd_coord_of_not_mem q (S := {r}) (u := s)
            (Finset.notMem_singleton.mpr hsr)
            (fun v ↦ linKernel q c (v ⟨r, Finset.mem_singleton_self r⟩)) (linKernel q c))
          Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
        change ∫ ω, linKernel q c (ω r) * linKernel q c (ω s) ∂catProd n q =
          (∫ ω, linKernel q c (ω r) ∂catProd n q) *
            ∫ ω, linKernel q c (ω s) ∂catProd n q at hmul
        rw [hmul, integral_catProd_eval q s (linKernel q c), integral_linKernel, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hA2 :
      ∫ ω, A₂ ω ^ 2 ∂catProd n q =
        2 * ((n : ℝ) * ((n : ℝ) - 1)) *
          ((∑ i : ι, (q.weights i : ℝ) ^ 2 / (c i) ^ 2) -
           2 * (∑ i : ι, (q.weights i : ℝ) ^ 3 / (c i) ^ 2) +
           (∑ i : ι, (q.weights i : ℝ) ^ 2 / c i) ^ 2) := by
    have hexp (ω : Fin n → ι) :
        A₂ ω ^ 2 =
          ∑ r : Fin n, ∑ s ∈ Finset.univ.erase r,
            ∑ r' : Fin n, ∑ s' ∈ Finset.univ.erase r',
              pairKernel q c (ω r) (ω s) * pairKernel q c (ω r') (ω s') := by
      dsimp [A₂]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r' _ ↦ by rw [Finset.mul_sum]
    simp_rw [hexp]; rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    set V₂ : ℝ :=
      (∑ i : ι, (q.weights i : ℝ) ^ 2 / (c i) ^ 2) -
      2 * (∑ i : ι, (q.weights i : ℝ) ^ 3 / (c i) ^ 2) +
      (∑ i : ι, (q.weights i : ℝ) ^ 2 / c i) ^ 2
    have hinner (r s : Fin n) (hs : s ∈ Finset.univ.erase r) :
        ∫ ω, ∑ r' : Fin n, ∑ s' ∈ Finset.univ.erase r',
            pairKernel q c (ω r) (ω s) * pairKernel q c (ω r') (ω s') ∂catProd n q = 2 * V₂ := by
      have hrs : r ≠ s := (Finset.ne_of_mem_erase hs).symm
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      have hterm (r' : Fin n) :
          ∫ ω, ∑ s' ∈ Finset.univ.erase r',
              pairKernel q c (ω r) (ω s) * pairKernel q c (ω r') (ω s') ∂catProd n q =
            if r' = r ∨ r' = s then V₂ else 0 := by
        rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        by_cases hr'r : r' = r
        · subst hr'r
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h), Finset.sum_eq_single s]
          · simp_rw [← sq]; exact integral_catProd_pairKernel_sq q c hrs
          · intro s' hs' hs's
            have hrs' : r' ≠ s' := (Finset.ne_of_mem_erase hs').symm
            refine integral_catProd_pairKernel_mul_pairKernel_eq_zero q c hrs hrs' fun heq ↦ ?_
            have hmem : s' ∈ ({r', s} : Finset (Fin n)) := by rw [heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            exact hmem.elim (fun h ↦ hrs' h.symm) hs's
          · intro h; exact absurd hs h
        · by_cases hr's : r' = s
          · subst hr's
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h), Finset.sum_eq_single r]
            · have hsymm (ω : Fin n → ι) :
                  pairKernel q c (ω r) (ω r') * pairKernel q c (ω r') (ω r) =
                    pairKernel q c (ω r) (ω r') ^ 2 := by
                rw [pairKernel_symm q c (ω r') (ω r), sq]
              simp_rw [hsymm]
              exact integral_catProd_pairKernel_sq q c hrs
            · intro s' hs' hs'r
              have hrs' : r' ≠ s' := (Finset.ne_of_mem_erase hs').symm
              refine integral_catProd_pairKernel_mul_pairKernel_eq_zero q c hrs hrs' fun heq ↦ ?_
              have hmem : s' ∈ ({r, r'} : Finset (Fin n)) := by rw [heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              exact hmem.elim hs'r (fun h ↦ hrs' h.symm)
            · intro h; exact absurd (Finset.mem_erase.mpr ⟨hrs, Finset.mem_univ r⟩) h
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h.elim hr'r hr's))]
            refine Finset.sum_eq_zero fun s' hs' ↦
              integral_catProd_pairKernel_mul_pairKernel_eq_zero q c hrs
                (Finset.ne_of_mem_erase hs').symm fun heq ↦ ?_
            have hmem : r' ∈ ({r, s} : Finset (Fin n)) := by rw [heq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            exact hmem.elim hr'r hr's
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.univ.filter fun r' : Fin n ↦ r' = r ∨ r' = s) = {r, s} := by
        ext x; simp
      rw [hfilt, Finset.card_pair hrs, Nat.cast_ofNat]
    have houter (r : Fin n) :
        ∫ ω, ∑ s ∈ Finset.univ.erase r, ∑ r' : Fin n, ∑ s' ∈ Finset.univ.erase r',
            pairKernel q c (ω r) (ω s) * pairKernel q c (ω r') (ω s') ∂catProd n q =
          ((n : ℝ) - 1) * (2 * V₂) := by
      rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
        Finset.sum_congr rfl (fun s hs ↦ hinner r s hs), Finset.sum_const, nsmul_eq_mul]
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 r)
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hn1, Nat.cast_one]
    simp_rw [houter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hcross, hA1, hA2]; ring

/-- Cauchy--Schwarz bound `(∑ q_i ^ 2 / c_i) ^ 2 ≤ ∑ q_i ^ 3 / c_i ^ 2`. -/
private lemma sq_sum_q_sq_div_le (q : StdSimplex ℝ≥0 ι) (c : ι → ℝ) :
    (∑ i : ι, (q.weights i : ℝ) ^ 2 / c i) ^ 2 ≤
      ∑ i : ι, (q.weights i : ℝ) ^ 3 / (c i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i ↦ √(q.weights i : ℝ))
    (fun i ↦ √(q.weights i : ℝ) * (q.weights i : ℝ) / c i)
  have hlhs :
      ∑ i : ι, √(q.weights i : ℝ) * (√(q.weights i : ℝ) * (q.weights i : ℝ) / c i) =
        ∑ i : ι, (q.weights i : ℝ) ^ 2 / c i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show √(q.weights i : ℝ) * (√(q.weights i : ℝ) * (q.weights i : ℝ) / c i) =
        (√(q.weights i : ℝ) * √(q.weights i : ℝ)) * (q.weights i : ℝ) / c i by ring,
        Real.mul_self_sqrt (NNReal.coe_nonneg _), sq]
  have hrhs1 : ∑ i : ι, √(q.weights i : ℝ) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (NNReal.coe_nonneg _)]; exact_mod_cast q.total_of_fintype
  have hrhs2 :
      ∑ i : ι, (√(q.weights i : ℝ) * (q.weights i : ℝ) / c i) ^ 2 =
        ∑ i : ι, (q.weights i : ℝ) ^ 3 / (c i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [div_pow, mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _)]; ring
  rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
  exact hcs

/-- Variance upper bound for `Statistics.truncatedChiSq` under `multinomialMeasure n q`:
for every sample size `n ≥ 2`, `Var[T] ≤ 2 * n ^ 2 * ∑ i, (q_i / c_i) ^ 2`. -/
theorem variance_truncatedChiSq_multinomialMeasure_le
    {n : ℕ} (hn : 2 ≤ n) (q : StdSimplex ℝ≥0 ι) (c : ι → ℝ) :
    Var[truncatedChiSq n (fun i ↦ (q.weights i : ℝ)) c;
      TauCeti.Probability.multinomialMeasure n q] ≤
      2 * (n : ℝ) ^ 2 * ∑ i : ι, ((q.weights i : ℝ) / c i) ^ 2 := by
  rw [variance_truncatedChiSq_multinomialMeasure]
  set S₂ : ℝ := ∑ i : ι, (q.weights i : ℝ) ^ 2 / (c i) ^ 2
  set S₃ : ℝ := ∑ i : ι, (q.weights i : ℝ) ^ 3 / (c i) ^ 2
  set M : ℝ := ∑ i : ι, (q.weights i : ℝ) ^ 2 / c i
  rw [show ∑ i : ι, ((q.weights i : ℝ) / c i) ^ 2 = S₂ from
    Finset.sum_congr rfl fun i _ ↦ div_pow _ _ 2]
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hS₃_nn : 0 ≤ S₃ := Finset.sum_nonneg fun i _ ↦
    div_nonneg (pow_nonneg (NNReal.coe_nonneg _) 3) (sq_nonneg _)
  have hM_sq : M ^ 2 ≤ S₃ := sq_sum_q_sq_div_le q c
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hn3 : (3 : ℝ) ≤ (n : ℝ)
  · have hstep1 := mul_le_mul_of_nonneg_left hM_sq (show 0 ≤ 2 * (n : ℝ) ^ 2 - 6 * (n : ℝ) by
      nlinarith)
    have hstep2 : (-2 * (n : ℝ) ^ 2 + 2 * (n : ℝ)) * S₃ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hS₃_nn
    nlinarith
  · have hn2 : n = 2 := by
      have : n < 3 := by exact_mod_cast (not_le.mp hn3)
      omega
    subst hn2; have hM2_nn : 0 ≤ M ^ 2 := sq_nonneg M; norm_num; nlinarith

/-- Finite-sample upper tail bound for the weighted truncated chi-squared statistic
`Statistics.truncatedChiSq` under `multinomialMeasure n q` (Balakrishnan--Wasserman 2019):
for every `n ≥ 1`, positive weights `c`, and significance level `α ∈ (0, 1]`,
`P(T ≥ n * √((2 / α) * ∑ i, (q_i / c_i) ^ 2)) ≤ α`. -/
theorem measureReal_truncatedChiSq_ge_le
    {n : ℕ} (hn : 1 ≤ n) (q : StdSimplex ℝ≥0 ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    (TauCeti.Probability.multinomialMeasure n q).real
      {k | (n : ℝ) * √((2 / α) * ∑ i : ι, ((q.weights i : ℝ) / c i) ^ 2) ≤
        truncatedChiSq n (fun i ↦ (q.weights i : ℝ)) c k} ≤ α := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  have _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n q
  set S₂ : ℝ := ∑ i : ι, ((q.weights i : ℝ) / c i) ^ 2
  set M : ℝ := ∑ i : ι, (q.weights i : ℝ) ^ 2 / c i
  set t : ℝ := (n : ℝ) * √((2 / α) * S₂)
  have hS₂_pos : 0 < S₂ := by
    have hsum1 : ∑ i : ι, (q.weights i : ℝ) = 1 := by exact_mod_cast q.total_of_fintype
    obtain ⟨i₀, _, hi₀⟩ : ∃ i ∈ (Finset.univ : Finset ι), (0 : ℝ) < (q.weights i : ℝ) := by
      by_contra h; push Not at h
      have hzero : ∑ i : ι, (q.weights i : ℝ) ≤ 0 := Finset.sum_nonpos fun i hi ↦ h i hi
      linarith
    have hterm : 0 < ((q.weights i₀ : ℝ) / c i₀) ^ 2 := sq_pos_of_pos (div_pos hi₀ (hc i₀))
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun i ↦ ((q.weights i : ℝ) / c i) ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  have ht_pos : 0 < t :=
    mul_pos (Nat.cast_pos.mpr (by omega))
      (Real.sqrt_pos.mpr (mul_pos (div_pos two_pos hα₀) hS₂_pos))
  by_cases hn2 : 2 ≤ n
  · let μ := TauCeti.Probability.multinomialMeasure n q
    let T := truncatedChiSq n (fun i ↦ (q.weights i : ℝ)) c
    have hmean_nonpos : ∫ k, T k ∂μ ≤ 0 :=
      integral_truncatedChiSq_multinomialMeasure_nonpos n q (fun i ↦ (hc i).le)
    have hsub : {k | t ≤ T k} ⊆ {k | t ≤ |T k - ∫ k', T k' ∂μ|} := fun k hk ↦ by
      simp only [Set.mem_ofPred_eq] at hk ⊢
      exact (show t ≤ T k - ∫ k', T k' ∂μ by linarith).trans (le_abs_self _)
    have hmem : MemLp T 2 μ := by
      have _ := isProbabilityMeasure_catProd n q
      have hfin : MemLp (fun ω : Fin n → ι ↦ T (cellCounts n ω)) 2 (catProd n q) :=
        MemLp.of_discrete
      rw [show μ = (catProd n q).map (cellCounts n) from (map_cellCounts_catProd n q).symm]
      exact (memLp_map_measure_iff Measurable.of_discrete.aestronglyMeasurable
        Measurable.of_discrete.aemeasurable).mpr hfin
    have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem ht_pos
    have hreal : μ.real {k | t ≤ T k} ≤ Var[T; μ] / t ^ 2 := by
      calc μ.real {k | t ≤ T k}
          ≤ μ.real {k | t ≤ |T k - ∫ k', T k' ∂μ|} := measureReal_mono hsub
        _ ≤ (ENNReal.ofReal (Var[T; μ] / t ^ 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
        _ = Var[T; μ] / t ^ 2 :=
            ENNReal.toReal_ofReal (div_nonneg (variance_nonneg T μ) (sq_nonneg _))
    have ht_sq : t ^ 2 = (n : ℝ) ^ 2 * ((2 / α) * S₂) := by
      dsimp [t]; rw [mul_pow, Real.sq_sqrt (mul_nonneg (div_nonneg zero_le_two hα₀.le) hS₂_pos.le)]
    have hdiv : 2 * (n : ℝ) ^ 2 * S₂ / t ^ 2 = α := by
      rw [ht_sq]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hS₂_ne : S₂ ≠ 0 := hS₂_pos.ne'
      have hα_ne : α ≠ 0 := hα₀.ne'
      field_simp
    exact hreal.trans ((div_le_div_of_nonneg_right
      (variance_truncatedChiSq_multinomialMeasure_le hn2 q c) (sq_nonneg t)).trans_eq hdiv)
  · have hn1 : n = 1 := by omega
    subst hn1
    have hM_lt_t : M < t := by
      have hq_le_one (i : ι) : (q.weights i : ℝ) ≤ 1 := by
        have hsum1 : ∑ j : ι, (q.weights j : ℝ) = 1 := by exact_mod_cast q.total_of_fintype
        exact (Finset.single_le_sum (fun j _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ i)).trans_eq
          hsum1
      have hS₃_le : ∑ i : ι, (q.weights i : ℝ) ^ 3 / (c i) ^ 2 ≤ S₂ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [div_pow]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        have hq0 : 0 ≤ (q.weights i : ℝ) := NNReal.coe_nonneg _
        have hq1 : (q.weights i : ℝ) ≤ 1 := hq_le_one i
        nlinarith [sq_nonneg (q.weights i : ℝ)]
      have h2α : (1 : ℝ) < 2 / α := (lt_div_iff₀ hα₀).mpr (by linarith)
      have ht_sq : t ^ 2 = (2 / α) * S₂ := by
        dsimp [t]; rw [Nat.cast_one, one_mul,
          Real.sq_sqrt (mul_nonneg (div_nonneg zero_le_two hα₀.le) hS₂_pos.le)]
      have hM_sq_lt : M ^ 2 < t ^ 2 :=
        ht_sq ▸ ((sq_sum_q_sq_div_le q c).trans hS₃_le).trans_lt (lt_mul_of_one_lt_left hS₂_pos h2α)
      have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hc i).le
      nlinarith
    have hzero :
        TauCeti.Probability.multinomialMeasure 1 q
          {k | t ≤ truncatedChiSq 1 (fun i ↦ (q.weights i : ℝ)) c k} = 0 := by
      rw [← map_cellCounts_catProd,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      have hempty :
          cellCounts 1 ⁻¹' {k | t ≤ truncatedChiSq 1 (fun i ↦ (q.weights i : ℝ)) c k} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [truncatedChiSq_cellCounts]
        have hquad : ∑ r : Fin 1, ∑ s ∈ Finset.univ.erase r, pairKernel q c (ω r) (ω s) = 0 := by
          rw [Fin.sum_univ_one, show Finset.univ.erase (0 : Fin 1) = ∅ by decide, Finset.sum_empty]
        rw [hquad, add_zero, Fin.sum_univ_one, Nat.cast_one]
        dsimp [linKernel]
        have hterm_nn : 0 ≤ (q.weights (ω 0) : ℝ) / c (ω 0) :=
          div_nonneg (NNReal.coe_nonneg _) (hc (ω 0)).le
        linarith
      rw [hempty, measure_empty]
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
    exact hα₀.le

/-- Balakrishnan--Wasserman (2019, Theorem 2) specialization of `measureReal_truncatedChiSq_ge_le`
with truncation weights `c i = max (q.weights i : ℝ) (1 / (Fintype.card ι : ℝ))`. -/
theorem measureReal_truncatedChiSq_max_ge_le
    {n : ℕ} (hn : 1 ≤ n) (q : StdSimplex ℝ≥0 ι) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    (TauCeti.Probability.multinomialMeasure n q).real
      {k | (n : ℝ) * √((2 / α) * ∑ i : ι,
          ((q.weights i : ℝ) / max (q.weights i : ℝ) (1 / (Fintype.card ι : ℝ))) ^ 2) ≤
        truncatedChiSq n (fun i ↦ (q.weights i : ℝ))
          (fun i ↦ max (q.weights i : ℝ) (1 / (Fintype.card ι : ℝ))) k} ≤ α := by
  have _ : Nonempty ι := q.nonempty
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact measureReal_truncatedChiSq_ge_le hn q
    (fun i ↦ lt_of_lt_of_le (div_pos one_pos hcard) (le_max_right _ _)) hα₀ hα₁

end TruncatedChiSq

/-! ### 3. Asymptotic Chi-Squared Distribution of Pearson's Statistic -/

section PearsonChiSqCLT

private lemma tendstoInDistribution_of_map_eq
    {Ω₁ Ω₂ : ℕ → Type*} [∀ n, MeasurableSpace (Ω₁ n)] [∀ n, MeasurableSpace (Ω₂ n)]
    {P₁ : (n : ℕ) → Measure (Ω₁ n)} {P₂ : (n : ℕ) → Measure (Ω₂ n)}
    [∀ n, IsProbabilityMeasure (P₁ n)] [∀ n, IsProbabilityMeasure (P₂ n)]
    {Ω'₁ Ω'₂ : Type*} [MeasurableSpace Ω'₁] [MeasurableSpace Ω'₂]
    {P'₁ : Measure Ω'₁} {P'₂ : Measure Ω'₂}
    [IsProbabilityMeasure P'₁] [IsProbabilityMeasure P'₂]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X₁ : (n : ℕ) → Ω₁ n → E} {X₂ : (n : ℕ) → Ω₂ n → E}
    {Z₁ : Ω'₁ → E} {Z₂ : Ω'₂ → E}
    (h : TendstoInDistribution X₁ atTop Z₁ P₁ P'₁)
    (hX₂ : ∀ n, AEMeasurable (X₂ n) (P₂ n)) (hZ₂ : AEMeasurable Z₂ P'₂)
    (hmap : ∀ n, (P₁ n).map (X₁ n) = (P₂ n).map (X₂ n))
    (hmap' : P'₁.map Z₁ = P'₂.map Z₂) :
    TendstoInDistribution X₂ atTop Z₂ P₂ P'₂ := by
  refine ⟨hX₂, hZ₂, ?_⟩
  have heq : (fun n ↦ (⟨(P₂ n).map (X₂ n),
      (Measure.isProbabilityMeasure_map_iff (hX₂ n)).mpr inferInstance⟩ : ProbabilityMeasure E)) =
      (fun n ↦ (⟨(P₁ n).map (X₁ n),
      (Measure.isProbabilityMeasure_map_iff (h.forall_aemeasurable n)).mpr inferInstance⟩ :
      ProbabilityMeasure E)) := by
    ext1 n; exact ProbabilityMeasure.toMeasure_injective (hmap n).symm
  have heq' : (⟨P'₂.map Z₂, (Measure.isProbabilityMeasure_map_iff hZ₂).mpr inferInstance⟩ :
      ProbabilityMeasure E) =
      ⟨P'₁.map Z₁, (Measure.isProbabilityMeasure_map_iff h.aemeasurable_limit).mpr inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap'.symm
  rw [heq, heq']; exact h.tendsto

/-- Orthogonal projection of the standard Gaussian on `EuclideanSpace ℝ (Fin L)` onto the
hyperplane orthogonal to a unit vector `v` has law `multivariateGaussian 0 (1 - vecMulVec v v)`. -/
private lemma map_starProjection_stdGaussian_eq_multivariateGaussian
    {L : ℕ} (v : EuclideanSpace ℝ (Fin L)) (hv : ‖v‖ = 1) :
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin L)) := (Submodule.span ℝ {v})ᗮ
    let S : Matrix (Fin L) (Fin L) ℝ := 1 - Matrix.vecMulVec v.ofLp v.ofLp
    (stdGaussian (EuclideanSpace ℝ (Fin L))).map K.starProjection =
      multivariateGaussian 0 S := by
  intro K S
  have hquad_gen (x : Fin L → ℝ) :
      x ⬝ᵥ S.mulVec x = (∑ i : Fin L, x i ^ 2) - (∑ i : Fin L, v.ofLp i * x i) ^ 2 := by
    change x ⬝ᵥ (1 - Matrix.vecMulVec v.ofLp v.ofLp).mulVec x = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, sq]
    congr 1; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hS_psd : S.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j; simp [S, Matrix.vecMulVec_apply, Matrix.one_apply, mul_comm, eq_comm]
    · rw [star_trivial, hquad_gen x]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L)) v.ofLp x
      have hv_sq : ∑ i : Fin L, v.ofLp i ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hv; rw [EuclideanSpace.norm_sq_eq] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      rw [hv_sq, one_mul] at hcs; linarith
  have hproj (t : EuclideanSpace ℝ (Fin L)) : K.starProjection t = t - ⟪v, t⟫ • v := by
    have horth : t - ⟪v, t⟫ • v ∈ K := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hv, one_pow, mul_one, sub_self]
    refine Submodule.eq_starProjection_of_mem_orthogonal horth ?_
    rw [sub_sub_cancel, Submodule.orthogonal_orthogonal]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  apply Measure.ext_of_charFun; ext t
  rw [ProbabilityTheory.charFun_multivariateGaussian hS_psd]
  have hmap_cf :
      charFun ((stdGaussian (EuclideanSpace ℝ (Fin L))).map K.starProjection) t =
        charFun (stdGaussian (EuclideanSpace ℝ (Fin L))) (K.starProjection t) := by
    rw [charFun_apply, charFun_apply,
      integral_map K.starProjection.continuous.measurable.aemeasurable (by fun_prop)]
    congr 1; ext x; congr 1; congr 1; congr 1
    exact Submodule.inner_starProjection_left_eq_right K x t
  rw [hmap_cf, ProbabilityTheory.charFun_stdGaussian]
  have hnorm_sq : ‖K.starProjection t‖ ^ 2 = t.ofLp ⬝ᵥ S.mulVec t.ofLp := by
    rw [hproj t, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs,
      inner_smul_right, real_inner_comm t v, hquad_gen t.ofLp, EuclideanSpace.norm_sq_eq,
      PiLp.inner_apply]
    simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
    ring
  rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.ofReal_pow, hnorm_sq,
    neg_div]

/-- **Pearson's chi-squared weak convergence theorem** (Lehmann--Romano, Theorem 14.3.1):
for every `L ≥ 1` and strictly positive probability vector `q` on `Fin L`, Pearson's chi-squared
statistic under `multinomialMeasure n q` converges in distribution as `n → ∞` to
`chiSquaredMeasure (L - 1)`. -/
theorem tendstoInDistribution_pearsonChiSq_chiSquared
    {L : ℕ} (hL : 1 ≤ L) (q : StdSimplex ℝ≥0 (Fin L)) (hq : ∀ ℓ, 0 < q.weights ℓ) :
    have _ : ∀ n, IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure n q) :=
      fun n ↦ TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n q
    have _ : IsProbabilityMeasure
        (TauCeti.Probability.chiSquaredMeasure ((L - 1 : ℕ) : ℝ)) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
    TendstoInDistribution
      (fun n (k : Fin L → ℕ) ↦ pearsonChiSq n (fun ℓ ↦ (q.weights ℓ : ℝ)) k)
      atTop (id : ℝ → ℝ)
      (fun n ↦ TauCeti.Probability.multinomialMeasure n q)
      (TauCeti.Probability.chiSquaredMeasure ((L - 1 : ℕ) : ℝ)) := by
  have _ : ∀ n, IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure n q) :=
    fun n ↦ TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n q
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((L - 1 : ℕ) : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  let Ω := ℕ → Fin L
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q
  let g : Fin L → EuclideanSpace ℝ (Fin L) := fun a ↦
    WithLp.toLp 2 (fun ℓ : Fin L ↦ (if a = ℓ then (1 : ℝ) else 0) / √(q.weights ℓ : ℝ))
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin L) := fun r ω ↦ g (ω r)
  let v : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 (fun ℓ : Fin L ↦ √(q.weights ℓ : ℝ))
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin L)) := (Submodule.span ℝ {v})ᗮ
  let S : Matrix (Fin L) (Fin L) ℝ := 1 - Matrix.vecMulVec v.ofLp v.ofLp
  have hg_meas : Measurable g := Measurable.of_discrete
  have hq_pos (ℓ : Fin L) : (0 : ℝ) < (q.weights ℓ : ℝ) := NNReal.coe_pos.mpr (hq ℓ)
  have hsqrt_pos (ℓ : Fin L) : 0 < √(q.weights ℓ : ℝ) := Real.sqrt_pos.mpr (hq_pos ℓ)
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [v, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hq_pos _).le]
      exact_mod_cast q.total_of_fintype
    nlinarith [norm_nonneg v]
  have hmp (r : ℕ) : MeasurePreserving (fun ω : Ω ↦ ω r) P
      (TauCeti.Probability.categoricalMeasure q) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q) r
  have hind_eval : iIndepFun (fun r (ω : Ω) ↦ ω r) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure q)
  have hind_X : iIndepFun X P := hind_eval.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hident_X (r : ℕ) : IdentDistrib (X r) (X 0) P P := by
    refine ⟨(hg_meas.comp (measurable_pi_apply r)).aemeasurable,
      (hg_meas.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    rw [show X r = g ∘ (fun ω : Ω ↦ ω r) from rfl, show X 0 = g ∘ (fun ω : Ω ↦ ω 0) from rfl,
      ← Measure.map_map hg_meas (measurable_pi_apply r),
      ← Measure.map_map hg_meas (measurable_pi_apply 0), (hmp r).map_eq, (hmp 0).map_eq]
  have hLp_X : MemLp (X 0) 2 P :=
    MemLp.of_bound (hg_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable
      (∑ a : Fin L, ‖g a‖) (Filter.Eventually.of_forall fun ω ↦
        Finset.single_le_sum (fun a _ ↦ norm_nonneg (g a)) (Finset.mem_univ (ω 0)))
  have hmean_X : ∫ ω, X 0 ω ∂P = v := by
    rw [show X 0 = fun ω ↦ g (ω 0) from rfl,
      ← integral_map (measurable_pi_apply 0).aemeasurable hg_meas.aestronglyMeasurable,
      (hmp 0).map_eq, TauCeti.Probability.integral_categoricalMeasure]
    ext ℓ
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      g, v]
    rw [Finset.sum_eq_single ℓ]
    · simp only [ite_true]; rw [mul_one_div, Real.div_sqrt]
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcov_X : TauCeti.covMatrix (P.map (X 0)) = S := by
    ext a b
    have hcoord_Lp (ℓ : Fin L) : MemLp (fun ω : Ω ↦ X 0 ω ℓ) 2 P := by
      have hm : Measurable (fun x : Fin L ↦ g x ℓ) := Measurable.of_discrete
      refine MemLp.of_bound (hm.comp (measurable_pi_apply 0)).aestronglyMeasurable
        (∑ x : Fin L, ‖g x ℓ‖) (Filter.Eventually.of_forall fun ω ↦
          Finset.single_le_sum (fun x _ ↦ norm_nonneg (g x ℓ)) (Finset.mem_univ (ω 0)))
    rw [ProbabilityTheory.covMatrix_map_apply hLp_X a b,
      covariance_eq_sub (hcoord_Lp a) (hcoord_Lp b)]
    have hcoord (ℓ : Fin L) : ∫ ω, X 0 ω ℓ ∂P = √(q.weights ℓ : ℝ) := by
      have hm : Measurable (fun x : Fin L ↦ g x ℓ) := Measurable.of_discrete
      have him := integral_map (μ := P) (measurable_pi_apply 0).aemeasurable
        (f := fun x : Fin L ↦ g x ℓ) hm.aestronglyMeasurable
      rw [(hmp 0).map_eq, TauCeti.Probability.integral_categoricalMeasure] at him
      rw [show ∫ ω, X 0 ω ℓ ∂P = ∫ ω, (fun x : Fin L ↦ g x ℓ) (ω 0) ∂P from rfl, ← him]
      simp only [smul_eq_mul, g]
      rw [Finset.sum_eq_single ℓ]
      · simp only [ite_true]; rw [mul_one_div, Real.div_sqrt]
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hprod : ∫ ω, X 0 ω a * X 0 ω b ∂P = if a = b then (1 : ℝ) else 0 := by
      have hm : Measurable (fun x : Fin L ↦ g x a * g x b) := Measurable.of_discrete
      have him := integral_map (μ := P) (measurable_pi_apply 0).aemeasurable
        (f := fun x : Fin L ↦ g x a * g x b) hm.aestronglyMeasurable
      rw [(hmp 0).map_eq, TauCeti.Probability.integral_categoricalMeasure] at him
      rw [show ∫ ω, X 0 ω a * X 0 ω b ∂P =
        ∫ ω, (fun x : Fin L ↦ g x a * g x b) (ω 0) ∂P from rfl, ← him]
      simp only [smul_eq_mul, g]
      rw [Finset.sum_eq_single a]
      · by_cases hab : a = b
        · subst hab; simp only [ite_true]
          have hne : √(q.weights a : ℝ) ≠ 0 := (hsqrt_pos a).ne'
          field_simp [hne]; rw [Real.sq_sqrt (hq_pos a).le]
        · simp [hab]
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Pi.mul_apply]
    rw [hprod, hcoord a, hcoord b]
    simp [S, v, Matrix.one_apply, Matrix.vecMulVec_apply]
  have hlaw_K :
      HasLaw K.starProjection (multivariateGaussian 0 (TauCeti.covMatrix (P.map (X 0))))
        (stdGaussian (EuclideanSpace ℝ (Fin L))) :=
    ⟨K.starProjection.continuous.measurable.aemeasurable,
      hcov_X ▸ map_starProjection_stdGaussian_eq_multivariateGaussian v hv_norm⟩
  have hclt_sq :=
    (ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      hind_X hident_X hLp_X hlaw_K).continuous_comp (continuous_norm.pow 2)
  let V : ℕ → Ω → Fin L → ℕ := fun n ω ℓ ↦ ((Finset.range n).filter fun r ↦ ω r = ℓ).card
  have hnorm_eq (n : ℕ) (ω : Ω) :
      ‖(√(n : ℝ))⁻¹ • (∑ r ∈ Finset.range n, X r ω - (n : ℝ) • ∫ ω', X 0 ω' ∂P)‖ ^ 2 =
        pearsonChiSq n (fun ℓ ↦ (q.weights ℓ : ℝ)) (V n ω) := by
    rw [hmean_X, pearsonChiSq_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hcoord :
        (∑ r ∈ Finset.range n, X r ω - (n : ℝ) • v) ℓ =
          ((V n ω ℓ : ℝ) - (n : ℝ) * (q.weights ℓ : ℝ)) / √(q.weights ℓ : ℝ) := by
      simp only [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        X, g, v]
      rw [← Finset.sum_div, Finset.sum_boole]
      have hmul : (n : ℝ) * √(q.weights ℓ : ℝ) =
          (n : ℝ) * (q.weights ℓ : ℝ) / √(q.weights ℓ : ℝ) := by
        rw [eq_div_iff (hsqrt_pos ℓ).ne', mul_assoc, Real.mul_self_sqrt (hq_pos ℓ).le]
      rw [hmul, ← sub_div]
    rw [Real.norm_eq_abs, sq_abs, hcoord, div_pow, Real.sq_sqrt (hq_pos ℓ).le]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have hq_ne : (q.weights ℓ : ℝ) ≠ 0 := (hq_pos ℓ).ne'
      field_simp
  have hfinrank : Module.finrank ℝ K = L - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v})
    have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv_norm; norm_num at hv_norm
    have hspan : Module.finrank ℝ (Submodule.span ℝ {v}) = 1 := finrank_span_singleton hv0
    have htot : Module.finrank ℝ (EuclideanSpace ℝ (Fin L)) = L := by simp
    rw [hspan, htot] at hadd
    change 1 + Module.finrank ℝ K = L at hadd
    omega
  have hlaw_V (n : ℕ) : HasLaw (V n) (TauCeti.Probability.multinomialMeasure n q) P := by
    have hcat (r : ℕ) : HasLaw (fun ω : Ω ↦ ω r) (TauCeti.Probability.categoricalMeasure q) P :=
      ⟨(measurable_pi_apply r).aemeasurable, (hmp r).map_eq⟩
    simpa [V, Finset.card_range] using
      hind_eval.hasLaw_card_filter_multinomialMeasure hcat (Finset.range n)
  have hmap_n (n : ℕ) :
      P.map ((fun x : EuclideanSpace ℝ (Fin L) ↦ ‖x‖ ^ 2) ∘
        fun ω ↦ (√(n : ℝ))⁻¹ • (∑ r ∈ Finset.range n, X r ω - (n : ℝ) • ∫ ω', X 0 ω' ∂P)) =
        (TauCeti.Probability.multinomialMeasure n q).map
          (pearsonChiSq n (fun ℓ ↦ (q.weights ℓ : ℝ))) := by
    have hfun :
        ((fun x : EuclideanSpace ℝ (Fin L) ↦ ‖x‖ ^ 2) ∘
          fun ω ↦ (√(n : ℝ))⁻¹ • (∑ r ∈ Finset.range n, X r ω - (n : ℝ) • ∫ ω', X 0 ω' ∂P)) =
          (pearsonChiSq n (fun ℓ ↦ (q.weights ℓ : ℝ))) ∘ V n := by
      ext ω; exact hnorm_eq n ω
    rw [hfun, ← AEMeasurable.map_map_of_aemeasurable
      (measurable_pearsonChiSq n _).aemeasurable (hlaw_V n).aemeasurable, (hlaw_V n).map_eq]
  have hmap_lim :
      (stdGaussian (EuclideanSpace ℝ (Fin L))).map
          ((fun x : EuclideanSpace ℝ (Fin L) ↦ ‖x‖ ^ 2) ∘ K.starProjection) =
        (TauCeti.Probability.chiSquaredMeasure ((L - 1 : ℕ) : ℝ)).map (id : ℝ → ℝ) := by
    rw [Measure.map_id]
    have hproj_chi := Submodule.map_norm_sq_starProjection_stdGaussian K
    rw [hfinrank] at hproj_chi
    exact hproj_chi
  exact tendstoInDistribution_of_map_eq hclt_sq
    (fun n ↦ (measurable_pearsonChiSq n _).aemeasurable) measurable_id.aemeasurable hmap_n hmap_lim

/-- Exact asymptotic tail convergence for Pearson's chi-squared statistic: for `L ≥ 2`, the
limiting `chiSquaredMeasure (L - 1)` is atomless, so `P(pearsonChiSq n q ≥ c)` converges to
`chiSquaredMeasure (L - 1) [c, ∞)`. -/
theorem tendsto_measureReal_pearsonChiSq_ge
    {L : ℕ} (hL : 2 ≤ L) (q : StdSimplex ℝ≥0 (Fin L)) (hq : ∀ ℓ, 0 < q.weights ℓ)
    (c : ℝ) :
    Tendsto (fun n ↦ (TauCeti.Probability.multinomialMeasure n q).real
        {k | c ≤ pearsonChiSq n (fun ℓ ↦ (q.weights ℓ : ℝ)) k}) atTop
      (𝓝 ((TauCeti.Probability.chiSquaredMeasure ((L - 1 : ℕ) : ℝ)).real (Set.Ici c))) := by
  have _ : ∀ n, IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure n q) :=
    fun n ↦ TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n q
  have hpos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((L - 1 : ℕ) : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hpos.le
  have htend := (tendstoInDistribution_pearsonChiSq_chiSquared (by omega : 1 ≤ L) q hq).tendsto
  let μn : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨(TauCeti.Probability.multinomialMeasure n q).map (pearsonChiSq n (fun ℓ ↦ (q.weights ℓ : ℝ))),
      (Measure.isProbabilityMeasure_map_iff (measurable_pearsonChiSq n _).aemeasurable).mpr
        inferInstance⟩
  let μlim : ProbabilityMeasure ℝ :=
    ⟨(TauCeti.Probability.chiSquaredMeasure ((L - 1 : ℕ) : ℝ)).map id,
      (Measure.isProbabilityMeasure_map_iff measurable_id.aemeasurable).mpr inferInstance⟩
  have hbdry : μlim (frontier (Set.Ici c)) = 0 := by
    apply NNReal.coe_injective
    simp only [μlim, ProbabilityMeasure.coeFn_mk, Measure.map_id, frontier_Ici,
      TauCeti.Probability.chiSquaredMeasure_singleton hpos c, ENNReal.toNNReal_zero,
      NNReal.coe_zero]
  have hport : Tendsto (fun n ↦ μn n (Set.Ici c)) atTop (𝓝 (μlim (Set.Ici c))) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto htend hbdry
  have hcont := (NNReal.continuous_coe.tendsto _).comp hport
  have hlim_eq : (μlim (Set.Ici c) : ℝ) =
      (TauCeti.Probability.chiSquaredMeasure ((L - 1 : ℕ) : ℝ)).real (Set.Ici c) := by
    simp only [μlim, ProbabilityMeasure.coeFn_mk, Measure.map_id, measureReal_def]; rfl
  have hseq_eq (n : ℕ) : (μn n (Set.Ici c) : ℝ) =
      (TauCeti.Probability.multinomialMeasure n q).real
        {k | c ≤ pearsonChiSq n (fun ℓ ↦ (q.weights ℓ : ℝ)) k} := by
    simp only [μn, ProbabilityMeasure.coeFn_mk, measureReal_def,
      Measure.map_apply (measurable_pearsonChiSq n _) measurableSet_Ici]; rfl
  simpa only [Function.comp_def, hseq_eq, hlim_eq] using hcont

/-- Portmanteau upper tail limsup bound for Pearson's chi-squared statistic: for every `L ≥ 2`,
strictly positive `q` on `Fin L`, and threshold `c : ℝ`,
`limsup_{n → ∞} P(pearsonChiSq n q ≥ c) ≤ chiSquaredMeasure (L - 1) [c, ∞)`. -/
theorem limsup_measureReal_pearsonChiSq_ge_le
    {L : ℕ} (hL : 2 ≤ L) (q : StdSimplex ℝ≥0 (Fin L)) (hq : ∀ ℓ, 0 < q.weights ℓ)
    (c : ℝ) :
    Filter.limsup (fun n ↦ (TauCeti.Probability.multinomialMeasure n q).real
      {k | c ≤ pearsonChiSq n (fun ℓ ↦ (q.weights ℓ : ℝ)) k}) atTop ≤
      (TauCeti.Probability.chiSquaredMeasure ((L - 1 : ℕ) : ℝ)).real (Set.Ici c) :=
  (tendsto_measureReal_pearsonChiSq_ge hL q hq c).limsup_eq.le

/-- Asymptotic level-`α` calibration of Pearson's chi-squared test: rejecting when
`pearsonChiSq n q k ≥ (chiSquaredMeasure (L - 1)).quantile (1 - α)` has asymptotic Type I error
at most `α` (in fact equal to `α`). -/
theorem limsup_measureReal_pearsonChiSq_ge_quantile_le
    {L : ℕ} (hL : 2 ≤ L) (q : StdSimplex ℝ≥0 (Fin L)) (hq : ∀ ℓ, 0 < q.weights ℓ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Filter.limsup (fun n ↦ (TauCeti.Probability.multinomialMeasure n q).real
      {k | (TauCeti.Probability.chiSquaredMeasure ((L - 1 : ℕ) : ℝ)).quantile (1 - α) ≤
        pearsonChiSq n (fun ℓ ↦ (q.weights ℓ : ℝ)) k}) atTop ≤ α := by
  set k : ℝ := ((L - 1 : ℕ) : ℝ)
  set c : ℝ := (TauCeti.Probability.chiSquaredMeasure k).quantile (1 - α)
  have hk_pos : 0 < k := Nat.cast_pos.mpr (by omega)
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk_pos.le
  have _ : NullSingletonClass (TauCeti.Probability.chiSquaredMeasure k) :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hk_pos
  have h1 : (TauCeti.Probability.chiSquaredMeasure k).real (Set.Ici c) = α := by
    have hsplit : Set.Ici c = {c} ∪ Set.Ioi c := by
      ext x; simp [le_iff_eq_or_lt, eq_comm]
    have hdisj : Disjoint ({c} : Set ℝ) (Set.Ioi c) := by
      simp [Set.disjoint_singleton_left]
    rw [hsplit, measureReal_union hdisj measurableSet_Ioi,
      measureReal_def, TauCeti.Probability.chiSquaredMeasure_singleton hk_pos c,
      ENNReal.toReal_zero, zero_add, Measure.measureReal_Ioi_eq_one_sub_cdf,
      Measure.cdf_quantile_of_noAtoms _ (by linarith) (by linarith)]
    ring
  exact (limsup_measureReal_pearsonChiSq_ge_le hL q hq c).trans_eq h1

end PearsonChiSqCLT

/-! ### 4. Chi-Squared Tail and Quantile Upper Bounds (Laurent--Massart / Birge) -/

section ChiSquaredTailQuantile

/-- **Laurent--Massart / Birge upper tail bound** for `chiSquaredMeasure k`:
for every `k ≥ 0` and `t ≥ 0`,
`(chiSquaredMeasure k).real {x | k + 2 * √(k * t) + 2 * t ≤ x} ≤ exp (-t)`. -/
theorem measureReal_chiSquaredMeasure_ge_le_exp
    {k : ℝ} (hk : 0 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.chiSquaredMeasure k).real
      {x | k + 2 * √(k * t) + 2 * t ≤ x} ≤ Real.exp (-t) := by
  let k' : ℝ≥0 := ⟨k, hk⟩
  have hk' : (k' : ℝ) = k := rfl
  have hsg := (ProbabilityTheory.hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure k').right
  have hbound := hsg.measureReal_ge_quantile_le (Or.inr two_pos) ht
  have hset :
      {x : ℝ | k + 2 * √(k * t) + 2 * t ≤ x} =
        {x : ℝ | √(2 * ((2 * k' : ℝ≥0) : ℝ) * t) + ((2 : ℝ≥0) : ℝ) * t ≤ x - (k' : ℝ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, NNReal.coe_mul, NNReal.coe_ofNat, hk']
    have hsqrt : √(2 * (2 * k) * t) = 2 * √(k * t) := by
      rw [show 2 * (2 * k) * t = 4 * (k * t) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hsqrt]
    constructor <;> intro h <;> linarith
  rw [hset, ← hk']
  exact hbound

/-- **Birge / Laurent--Massart quantile upper bound** for `chiSquaredMeasure k`:
for every `k ≥ 0` and `α ∈ (0, 1)`,
`(chiSquaredMeasure k).quantile (1 - α) ≤ k + 2 * √(k * log (1 / α)) + 2 * log (1 / α)`. -/
theorem quantile_chiSquaredMeasure_le
    {k α : ℝ} (hk : 0 ≤ k) (hα₀ : 0 < α) (hα₁ : α < 1) :
    (TauCeti.Probability.chiSquaredMeasure k).quantile (1 - α) ≤
      k + 2 * √(k * Real.log (1 / α)) + 2 * Real.log (1 / α) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk
  set t : ℝ := Real.log (1 / α)
  set x : ℝ := k + 2 * √(k * t) + 2 * t
  have ht : 0 ≤ t := Real.log_nonneg ((one_le_div hα₀).mpr hα₁.le)
  rw [Measure.quantile_le_iff _ (by linarith) (by linarith)]
  have htail : (TauCeti.Probability.chiSquaredMeasure k).real (Set.Ioi x) ≤ α := by
    calc (TauCeti.Probability.chiSquaredMeasure k).real (Set.Ioi x)
        ≤ (TauCeti.Probability.chiSquaredMeasure k).real {y | x ≤ y} :=
          measureReal_mono fun _ hy ↦ le_of_lt hy
      _ ≤ Real.exp (-t) := measureReal_chiSquaredMeasure_ge_le_exp hk ht
      _ = α := by
          dsimp [t]
          rw [Real.log_div one_ne_zero hα₀.ne', Real.log_one, zero_sub, neg_neg,
            Real.exp_log hα₀]
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf] at htail
  linarith

/-- Specialization of `quantile_chiSquaredMeasure_le` to natural-number degrees of freedom `k`. -/
theorem quantile_chiSquaredMeasure_nat_le
    (k : ℕ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (TauCeti.Probability.chiSquaredMeasure (k : ℝ)).quantile (1 - α) ≤
      (k : ℝ) + 2 * √((k : ℝ) * Real.log (1 / α)) + 2 * Real.log (1 / α) :=
  quantile_chiSquaredMeasure_le (Nat.cast_nonneg k) hα₀ hα₁

end ChiSquaredTailQuantile

/-! ### 5. Non-Degenerate Witness -/

section Witness

/-- Non-degenerate witness on `Fin 2` confirming joint satisfiability of the multinomial
chi-squared hypotheses with strictly positive null weights, strictly positive variance, and
nontrivial Pearson chi-squared asymptotic degrees of freedom. -/
theorem exists_nontrivial_multinomialChiSq_witness :
    Nontrivial (Fin 2) ∧
    ∃ (q : StdSimplex ℝ≥0 (Fin 2)),
      (∀ ℓ, 0 < q.weights ℓ) ∧
      0 < Var[truncatedChiSq 2 (fun ℓ ↦ (q.weights ℓ : ℝ)) (fun _ ↦ 1);
        TauCeti.Probability.multinomialMeasure 2 q] ∧
      (TauCeti.Probability.chiSquaredMeasure ((2 - 1 : ℕ) : ℝ)).quantile (1 - (1 / 2 : ℝ)) ≤
        1 + 2 * √(Real.log 2) + 2 * Real.log 2 := by
  let q : StdSimplex ℝ≥0 (Fin 2) :=
    ⟨Finsupp.equivFunOnFinite.symm (fun _ ↦ (1 / 2 : ℝ≥0)), zero_le, by
      simp [Finsupp.sum_fintype]⟩
  refine ⟨inferInstance, q, fun ℓ ↦ by simp [q], ?_, ?_⟩
  · rw [variance_truncatedChiSq_multinomialMeasure]
    simp [q]
    norm_num
  · have h := quantile_chiSquaredMeasure_nat_le 1 (α := 1 / 2) (by norm_num) (by norm_num)
    simpa [one_div_div] using h

end Witness

end Statistics
