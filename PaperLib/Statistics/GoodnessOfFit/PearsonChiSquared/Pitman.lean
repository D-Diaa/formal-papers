/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import PaperLib.Statistics.GoodnessOfFit.PearsonChiSquared.Basic

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.SalicruTest
import TauCeti.Geometry.Convex.ConvexSpace.Defs
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Distributions.Multinomial.Aggregation
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Distributions.NoncentralChiSquared.StochasticOrder

/-!
# Pitman Local, Central, and Boundary-Cell Asymptotics for Pearson Chi-Squared Statistics

Weak convergence and boundary-cell level calibration of `ProbabilityTheory.pearsonChiSquaredStat`
under multinomial sequences `W n ~ multinomialMeasure n (p n)` satisfying local Pitman drift
`√n ((p n).weights i - q.weights i) → c i`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Pitman local limit**
   (`ProbabilityTheory.tendstoInDistribution_pearsonChiSquaredStat_noncentralChiSquared`):
   convergence to `noncentralChiSquaredMeasure (L - 1) (∑ c_i^2 / q_i)` via the Lindeberg–Feller
   multivariate central limit theorem and orthogonal projection onto `(ℝ ∙ √q)ᗮ`.
2. **Central null limit**
   (`ProbabilityTheory.tendstoInDistribution_pearsonChiSquaredStat_chiSquared`):
   specialization to `chiSquaredMeasure (L - 1)` under `p n = q`.
3. **Boundary-cell support reduction**
   (`ProbabilityTheory.tendstoInDistribution_pearsonChiSquaredStat_noncentralChiSquared_support`):
   extension permitting zero-probability cells `q.weights i = 0` when `q_i = 0 → (p n)_i = 0`.
4. **Asymptotic level-`α` calibration**: exact rejection probability limit
  `ProbabilityTheory.tendsto_measureReal_pearsonChiSquaredStat_ge_chiSquaredQuantile_of_support`
   and asymptotic level-`α` size bound
  `ProbabilityTheory.limsup_measureReal_pearsonChiSquaredStat_ge_chiSquaredQuantile_le_of_support`
   under boundary cells.
5. **Non-vacuity witnesses** (`ProbabilityTheory.exists_nontrivial_pearsonPitman_witness`):
   concrete `Fin 2` central and `Fin 3` boundary-cell instantiations.

## Main results

* `ProbabilityTheory.tendstoInDistribution_pearsonChiSquaredStat_noncentralChiSquared`
* `ProbabilityTheory.tendstoInDistribution_pearsonChiSquaredStat_chiSquared`
* `ProbabilityTheory.tendstoInDistribution_pearsonChiSquaredStat_noncentralChiSquared_support`
* `ProbabilityTheory.tendsto_measureReal_pearsonChiSquaredStat_ge_chiSquaredQuantile_of_support`
* `ProbabilityTheory.limsup_measureReal_pearsonChiSquaredStat_ge_chiSquaredQuantile_le_of_support`
* `ProbabilityTheory.exists_nontrivial_pearsonPitman_witness`

## References

* K. Pearson, *On the criterion that a given system of deviations from the probable in the case of
  a correlated system of variables is such that it can be reasonably supposed to have arisen from
  random sampling*, Philos. Mag. (5) **50** (1900), 157–175, `doi:10.1080/14786440009463897`.
* E. J. G. Pitman, *Some Basic Theory for Statistical Inference*, Chapman and Hall, London, 1979,
  ISBN 0-470-26554-X.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, Cambridge, 1998,
  `doi:10.1017/cbo9780511802256`.
* E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer, New York,
  2005, `doi:10.1007/0-387-27605-x`.
* A. Agresti, *Categorical Data Analysis*, 2nd ed., John Wiley & Sons, New York, 2002,
  `doi:10.1002/0471249688`.

## Tags

Pearson chi-squared, Pitman local alternatives, noncentral chi-squared, multinomial, boundary cells
-/

public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

private def pitmanCardCount {ι : Type*} [DecidableEq ι] (n : ℕ)
    (x : Fin n → ι) (i : ι) : ℕ := (Finset.univ.filter fun j : Fin n ↦ x j = i).card

private def pitmanPhi {ι : Type*} [DecidableEq ι] (p : Convexity.StdSimplex ℝ≥0 ι) (u i : ι) : ℝ :=
  (if u = i then (1 : ℝ) else 0) - (p.weights i : ℝ)

private lemma measurableSet_pi_eq {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} (j : Fin n) (i : ι) :
    MeasurableSet {x : Fin n → ι | x j = i} :=
  show MeasurableSet ((fun x : Fin n → ι ↦ x j) ⁻¹' ({i} : Set ι)) from
    measurable_pi_apply j (measurableSet_singleton i)

private lemma measurable_pitmanCardCount {ι : Type*} [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ) :
    Measurable (pitmanCardCount (ι := ι) n) := by
  refine .of_eval fun i ↦ ?_
  rw [show (fun x : Fin n → ι ↦ pitmanCardCount n x i) = fun x ↦
      ∑ j : Fin n, if x j = i then (1 : ℕ) else 0 from funext fun x ↦ Finset.card_filter _ _]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    Measurable.ite (measurableSet_pi_eq j i) measurable_const measurable_const

private lemma map_pitmanCardCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    (Measure.pi fun _ : Fin n ↦ categoricalMeasure p).map (pitmanCardCount n) =
      multinomialMeasure n p := by
  change (Measure.pi fun _ : Fin n ↦ categoricalMeasure p).map
      (fun x i ↦ (Finset.univ.filter fun j : Fin n ↦ x j = i).card) =
    multinomialMeasure n p
  simpa only [Fintype.card_fin] using map_card_filter_pi_categoricalMeasure (J := Fin n) p

private lemma pitmanCardCount_cast_sub {ι : Type*} [DecidableEq ι] (n : ℕ)
    (p : Convexity.StdSimplex ℝ≥0 ι) (x : Fin n → ι) (i : ι) :
    (pitmanCardCount n x i : ℝ) - (n : ℝ) * (p.weights i : ℝ) =
      ∑ j : Fin n, pitmanPhi p (x j) i := by
  simp only [pitmanCardCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, pitmanPhi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private lemma integral_pitmanPhi_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (i₁ i₂ : ι) :
    ∫ u, pitmanPhi p u i₁ * pitmanPhi p u i₂ ∂categoricalMeasure p =
      (if i₁ = i₂ then (p.weights i₁ : ℝ) else 0) - (p.weights i₁ : ℝ) * (p.weights i₂ : ℝ) := by
  rw [integral_categoricalMeasure]
  have htot : ∑ u : ι, (p.weights u : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  have h1 : ∀ u : ι, (p.weights u : ℝ) • (pitmanPhi p u i₁ * pitmanPhi p u i₂) =
      (if u = i₁ ∧ u = i₂ then (p.weights i₁ : ℝ) else 0) -
        (if u = i₁ then (p.weights i₁ : ℝ) * (p.weights i₂ : ℝ) else 0) -
        (if u = i₂ then (p.weights i₁ : ℝ) * (p.weights i₂ : ℝ) else 0) +
        (p.weights u : ℝ) * ((p.weights i₁ : ℝ) * (p.weights i₂ : ℝ)) := fun u ↦ by
    by_cases h₁ : u = i₁ <;> by_cases h₂ : u = i₂
    · subst h₁ h₂; simp only [pitmanPhi, ↓reduceIte, and_self, smul_eq_mul]; ring
    · subst h₁; simp only [pitmanPhi, ↓reduceIte, h₂, true_and, smul_eq_mul]; ring
    · subst h₂; simp only [pitmanPhi, ↓reduceIte, h₁, and_true, smul_eq_mul]; ring
    · simp only [pitmanPhi, h₁, h₂, false_and, ↓reduceIte, smul_eq_mul]; ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, htot, one_mul]
  have ha : ∑ u : ι, (if u = i₁ ∧ u = i₂ then (p.weights i₁ : ℝ) else 0) =
      if i₁ = i₂ then (p.weights i₁ : ℝ) else 0 := by
    by_cases hij : i₁ = i₂
    · subst hij; simp only [and_self, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      exact Finset.sum_eq_zero fun u _ ↦
        ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) hij
  rw [ha]; ring

private def pitmanS₀ {ι : Type*} [DecidableEq ι]
    (q : Convexity.StdSimplex ℝ≥0 ι) : Matrix ι ι ℝ :=
  1 - Matrix.vecMulVec (fun i ↦ √(q.weights i : ℝ)) (fun i ↦ √(q.weights i : ℝ))

private lemma pitmanS₀_transpose {ι : Type*} [DecidableEq ι]
    (q : Convexity.StdSimplex ℝ≥0 ι) : (pitmanS₀ q).transpose = pitmanS₀ q := by
  ext a b
  simp only [pitmanS₀, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, mul_comm, eq_comm]

private lemma sum_sq_sqrt_weights {ι : Type*} [Fintype ι]
    (q : Convexity.StdSimplex ℝ≥0 ι) :
    ∑ i : ι, (√(q.weights i : ℝ)) ^ 2 = 1 := by
  simp_rw [Real.sq_sqrt (q.weights _).coe_nonneg]
  exact_mod_cast q.total_of_fintype

private lemma pitmanS₀_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : Convexity.StdSimplex ℝ≥0 ι) (x : ι → ℝ) (i : ι) :
    (pitmanS₀ q).mulVec x i =
      x i - √(q.weights i : ℝ) * ∑ j : ι, √(q.weights j : ℝ) * x j := by
  simp only [pitmanS₀, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum]

private def pitmanX {ι : Type*} [DecidableEq ι]
    (q : Convexity.StdSimplex ℝ≥0 ι) (p : ℕ → Convexity.StdSimplex ℝ≥0 ι)
    (n j : ℕ) (x : Fin n → ι) : EuclideanSpace ℝ ι :=
  if h : j < n then WithLp.toLp 2 fun i ↦
    ((if x ⟨j, h⟩ = i then (1 : ℝ) else 0) - ((p n).weights i : ℝ)) /
      √((n : ℝ) * (q.weights i : ℝ))
  else 0

private lemma pitmanS₀_posSemidef {ι : Type*} [Finite ι] [DecidableEq ι]
    (q : Convexity.StdSimplex ℝ≥0 ι) : (pitmanS₀ q).PosSemidef := by
  let _ := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (pitmanS₀_transpose q) fun x ↦ ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i ↦ √(q.weights i : ℝ)) x
  rw [sum_sq_sqrt_weights q, one_mul] at hcs
  have hdot : x ⬝ᵥ (pitmanS₀ q).mulVec x =
      ∑ i : ι, x i ^ 2 - (∑ i : ι, √(q.weights i : ℝ) * x i) ^ 2 := by
    simp only [dotProduct, pitmanS₀_mulVec_apply, mul_sub, Finset.sum_sub_distrib, sq]
    refine congrArg₂ (· - ·) rfl ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [star_trivial]; linarith only [hcs, hdot]

private lemma measurable_pitmanX {ι : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (q : Convexity.StdSimplex ℝ≥0 ι) (p : ℕ → Convexity.StdSimplex ℝ≥0 ι) (n j : ℕ) :
    Measurable (pitmanX q p n j) := by
  let _ := Fintype.ofFinite ι
  by_cases h : j < n
  · rw [show pitmanX q p n j = fun x ↦ WithLp.toLp 2 fun i ↦
        ((if x ⟨j, h⟩ = i then (1 : ℝ) else 0) - ((p n).weights i : ℝ)) /
          √((n : ℝ) * (q.weights i : ℝ)) from funext fun _ ↦ dite_eq_left h]
    exact (PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ).measurable.comp (.of_eval fun i ↦
      ((Measurable.ite (measurableSet_pi_eq ⟨j, h⟩ i) measurable_const measurable_const).sub
        measurable_const).div_const _)
  · rw [show pitmanX q p n j = fun _ ↦ 0 from funext fun _ ↦ dite_eq_right h]
    exact measurable_const

private lemma norm_sq_pitmanX_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : Convexity.StdSimplex ℝ≥0 ι) (hq : ∀ i, 0 < q.weights i)
    (p : ℕ → Convexity.StdSimplex ℝ≥0 ι) (n j : ℕ) (x : Fin n → ι) :
    ‖pitmanX q p n j x‖ ^ 2 ≤
      if 1 ≤ n then (∑ i : ι, (q.weights i : ℝ)⁻¹) / (n : ℝ) else 0 := by
  by_cases h : j < n
  · have hn1 : 1 ≤ n := Nat.one_le_of_lt h
    rw [ite_eq_left hn1]
    simp only [pitmanX, dite_eq_left h, EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hqi : (0 : ℝ) < q.weights i := NNReal.coe_pos.mpr (hq i)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    change (((if x ⟨j, h⟩ = i then (1 : ℝ) else 0) - ((p n).weights i : ℝ)) /
        √((n : ℝ) * (q.weights i : ℝ))) ^ 2 ≤ (q.weights i : ℝ)⁻¹ / (n : ℝ)
    rw [div_pow, Real.sq_sqrt (by positivity)]
    have hnum : (((if x ⟨j, h⟩ = i then (1 : ℝ) else 0) - ((p n).weights i : ℝ))) ^ 2 ≤ 1 := by
      have h0 : (0 : ℝ) ≤ (p n).weights i := ((p n).weights i).coe_nonneg
      have h1 : ((p n).weights i : ℝ) ≤ 1 := by exact_mod_cast (p n).weights_apply_le_one i
      by_cases hx : x ⟨j, h⟩ = i <;> [rw [ite_eq_left hx]; rw [ite_eq_right hx]] <;> nlinarith
    calc ((if x ⟨j, h⟩ = i then (1 : ℝ) else 0) - ((p n).weights i : ℝ)) ^ 2 /
          ((n : ℝ) * (q.weights i : ℝ)) ≤ 1 / ((n : ℝ) * (q.weights i : ℝ)) := by gcongr
      _ = (q.weights i : ℝ)⁻¹ / (n : ℝ) := by field_simp [hqi.ne', hn_pos.ne']
  · simp only [pitmanX, dite_eq_right h, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]; split_ifs <;> positivity

private lemma pitmanX_cov_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (q : Convexity.StdSimplex ℝ≥0 ι) (hq : ∀ i, 0 < q.weights i)
    (p : ℕ → Convexity.StdSimplex ℝ≥0 ι)
    (hp_tend : ∀ i : ι, Tendsto (fun n ↦ ((p n).weights i : ℝ)) atTop (𝓝 (q.weights i : ℝ)))
    (a b : ι) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
      ∫ x, pitmanX q p n j x a * pitmanX q p n j x b
        ∂Measure.pi fun _ : Fin n ↦ categoricalMeasure (p n)) atTop (𝓝 (pitmanS₀ q a b)) := by
  -- Step 1: evaluate the finite covariance sum for `1 ≤ n` via coordinate pushforward.
  have hterm : ∀ n : ℕ, 1 ≤ n → ∑ j ∈ Finset.range n,
      (∫ x, pitmanX q p n j x a * pitmanX q p n j x b
        ∂Measure.pi fun _ : Fin n ↦ categoricalMeasure (p n)) =
      ((if a = b then ((p n).weights a : ℝ) else 0) -
        ((p n).weights a : ℝ) * ((p n).weights b : ℝ)) /
        (√(q.weights a : ℝ) * √(q.weights b : ℝ)) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hqa : (0 : ℝ) < q.weights a := NNReal.coe_pos.mpr (hq a)
    have hqb : (0 : ℝ) < q.weights b := NNReal.coe_pos.mpr (hq b)
    have hj : ∀ j ∈ Finset.range n,
        (∫ x, pitmanX q p n j x a * pitmanX q p n j x b
          ∂Measure.pi fun _ : Fin n ↦ categoricalMeasure (p n)) =
          ((if a = b then ((p n).weights a : ℝ) else 0) -
            ((p n).weights a : ℝ) * ((p n).weights b : ℝ)) /
            ((n : ℝ) * (√(q.weights a : ℝ) * √(q.weights b : ℝ))) := fun j hj ↦ by
      have hjn : j < n := Finset.mem_range.mp hj
      let f : ι → ℝ := fun u ↦ (pitmanPhi (p n) u a * pitmanPhi (p n) u b) /
        ((n : ℝ) * (√(q.weights a : ℝ) * √(q.weights b : ℝ)))
      have hrew : (fun x : Fin n → ι ↦ pitmanX q p n j x a * pitmanX q p n j x b) =
          fun x ↦ f (x ⟨j, hjn⟩) := funext fun x ↦ by
        simp only [pitmanX, dite_eq_left hjn, f, pitmanPhi]
        change (((if x ⟨j, hjn⟩ = a then (1 : ℝ) else 0) - ((p n).weights a : ℝ)) /
            √((n : ℝ) * (q.weights a : ℝ))) *
          (((if x ⟨j, hjn⟩ = b then (1 : ℝ) else 0) - ((p n).weights b : ℝ)) /
            √((n : ℝ) * (q.weights b : ℝ))) = _
        rw [Real.sqrt_mul hn_pos.le, Real.sqrt_mul hn_pos.le]
        have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn_pos.le
        field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne',
          (Real.sqrt_pos.mpr hqa).ne', (Real.sqrt_pos.mpr hqb).ne']
        rw [show √(n : ℝ) ^ 2 = n from by rw [sq, hsq]]; ring
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ categoricalMeasure (p n)) ⟨j, hjn⟩
      rw [hrew, ← integral_map hmp.measurable.aemeasurable
        (measurable_of_finite f).aestronglyMeasurable, hmp.map_eq]
      simp only [f, integral_div, integral_pitmanPhi_mul]
    rw [Finset.sum_congr rfl hj, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  -- Step 2: pass to the limit as `p n → q` and match `pitmanS₀ q a b`.
  have hlim : Tendsto (fun n : ℕ ↦
      ((if a = b then ((p n).weights a : ℝ) else 0) -
        ((p n).weights a : ℝ) * ((p n).weights b : ℝ)) /
        (√(q.weights a : ℝ) * √(q.weights b : ℝ))) atTop (𝓝 (pitmanS₀ q a b)) := by
    have hnum : Tendsto (fun n : ℕ ↦ (if a = b then ((p n).weights a : ℝ) else 0) -
          ((p n).weights a : ℝ) * ((p n).weights b : ℝ))
        atTop (𝓝 ((if a = b then (q.weights a : ℝ) else 0) -
          (q.weights a : ℝ) * (q.weights b : ℝ))) := by
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]; exact (hp_tend a).sub ((hp_tend a).mul (hp_tend a))
      · simp only [ite_eq_right hab, zero_sub]; exact ((hp_tend a).mul (hp_tend b)).neg
    have heq_lim : ((if a = b then (q.weights a : ℝ) else 0) -
          (q.weights a : ℝ) * (q.weights b : ℝ)) /
          (√(q.weights a : ℝ) * √(q.weights b : ℝ)) = pitmanS₀ q a b := by
      have hqa : (0 : ℝ) < q.weights a := NNReal.coe_pos.mpr (hq a)
      have hqb : (0 : ℝ) < q.weights b := NNReal.coe_pos.mpr (hq b)
      simp only [pitmanS₀, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, Real.mul_self_sqrt hqa.le]; field_simp [hqa.ne']
      · simp only [ite_eq_right hab, zero_sub]
        field_simp [(Real.sqrt_pos.mpr hqa).ne', (Real.sqrt_pos.mpr hqb).ne']
        rw [Real.sq_sqrt hqa.le, Real.sq_sqrt hqb.le]
    exact heq_lim ▸ hnum.div_const _
  exact hlim.congr'
    (by filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn; exact (hterm n hn).symm)

private lemma tendsto_sum_orthogonalProjection_noncentral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : Convexity.StdSimplex ℝ≥0 ι) (hq : ∀ i, 0 < q.weights i) (c : ι → ℝ)
    (hc_sum : ∑ i : ι, c i = 0) :
    (multivariateGaussian 0 (pitmanS₀ q)).map
        (fun z : EuclideanSpace ℝ ι ↦ ‖z + WithLp.toLp 2 fun i ↦ c i / √(q.weights i : ℝ)‖ ^ 2) =
      noncentralChiSquaredMeasure ((Fintype.card ι : ℝ) - 1)
        ⟨∑ i : ι, c i ^ 2 / (q.weights i : ℝ),
          Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (q.weights i).coe_nonneg⟩ := by
  let δ₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ c i / √(q.weights i : ℝ)
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ √(q.weights i : ℝ)
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := (ℝ ∙ u)ᗮ
  -- Step 1: verify `‖u‖ = 1` and identify `K.starProjection` with `pitmanS₀ q`.
  have hu_norm : ‖u‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg u), EuclideanSpace.real_norm_sq_eq]
    change √(∑ i : ι, (√(q.weights i : ℝ)) ^ 2) = 1
    rw [sum_sq_sqrt_weights q, Real.sqrt_one]
  have hu_ne : u ≠ 0 := by intro h; simp only [h, norm_zero, zero_ne_one] at hu_norm
  have hK_star : ∀ x : EuclideanSpace ℝ ι, K.starProjection x = (pitmanS₀ q).toEuclideanLin x :=
    fun x ↦ by
      have hadd := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ u) x
      have hsp : (ℝ ∙ u).starProjection x = ⟪u, x⟫ • u :=
        Submodule.starProjection_unit_singleton ℝ hu_norm x
      have hsub : K.starProjection x = x - ⟪u, x⟫ • u :=
        eq_sub_of_add_eq (hsp ▸ by simpa only [add_comm] using hadd)
      ext i; rw [hsub]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, pitmanS₀_mulVec_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial]
      change x.ofLp i - (∑ j : ι, x.ofLp j * √(q.weights j : ℝ)) * √(q.weights i : ℝ) =
        x.ofLp i - √(q.weights i : ℝ) * ∑ j : ι, √(q.weights j : ℝ) * x.ofLp j
      simp only [mul_comm]
  -- Step 2: check `pitmanS₀ q` is idempotent and push forward `stdGaussian` onto `K`.
  have hS₀_idem : pitmanS₀ q * (pitmanS₀ q).transpose = pitmanS₀ q := by
    ext i j
    have htot : ∑ k : ι, √(q.weights k : ℝ) * √(q.weights k : ℝ) = 1 := by
      simpa only [sq] using sum_sq_sqrt_weights q
    rw [pitmanS₀_transpose q, Matrix.mul_apply]
    simp only [pitmanS₀, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, sub_mul,
      mul_sub, Finset.sum_sub_distrib, Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq']
    have hfac : ∑ k : ι, √(q.weights i : ℝ) * √(q.weights k : ℝ) *
        (√(q.weights k : ℝ) * √(q.weights j : ℝ)) = √(q.weights i : ℝ) * √(q.weights j : ℝ) := by
      rw [show (∑ k : ι, √(q.weights i : ℝ) * √(q.weights k : ℝ) *
          (√(q.weights k : ℝ) * √(q.weights j : ℝ))) =
          √(q.weights i : ℝ) * √(q.weights j : ℝ) *
            ∑ k : ι, √(q.weights k : ℝ) * √(q.weights k : ℝ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, htot, mul_one]
    rw [hfac]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        sub_self, sub_zero]
    · simp only [hij, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        sub_self, sub_zero]
  have hgauss_K : multivariateGaussian 0 (pitmanS₀ q) =
      (stdGaussian (EuclideanSpace ℝ ι)).map
        (fun x ↦ (K.orthogonalProjectionOnto x : EuclideanSpace ℝ ι)) := by
    have h1 : multivariateGaussian 0 (pitmanS₀ q) =
        (multivariateGaussian 0 (1 : Matrix ι ι ℝ)).map
          (fun x ↦ (pitmanS₀ q).toEuclideanLin x + 0) := by
      rw [map_affine_multivariateGaussian 0 Matrix.PosSemidef.one (pitmanS₀ q) 0, map_zero,
        add_zero, Matrix.mul_one, hS₀_idem]
    rw [h1, multivariateGaussian_zero_one]
    congr 1; funext x; rw [add_zero, ← hK_star x, Submodule.starProjection_apply]
  -- Step 3: confirm `δ₀ ∈ K` and evaluate the law via an orthonormal basis of `K`.
  have hδ₀_mem : δ₀ ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply]
    have hterm : ∀ i : ι, (u i) * (δ₀ i) = c i := fun i ↦
      mul_div_cancel₀ (c i) (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (hq i))).ne'
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm, hterm] using hc_sum
  let d : ℕ := Module.finrank ℝ K
  let b : OrthonormalBasis (Fin d) ℝ K := stdOrthonormalBasis ℝ K
  let mK : EuclideanSpace ℝ (Fin d) := b.repr ⟨δ₀, hδ₀_mem⟩
  have hd_eq : (d : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    have hfin := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu_ne, finrank_euclideanSpace] at hfin
    have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr q.nonempty
    have hnat : d = Fintype.card ι - 1 := by dsimp [d, K]; omega
    rw [hnat, Nat.cast_sub h1, Nat.cast_one]
  have hmK_norm : ‖mK‖₊ ^ 2 =
      ⟨∑ i : ι, c i ^ 2 / (q.weights i : ℝ),
        Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (q.weights i).coe_nonneg⟩ := by
    apply NNReal.eq
    simp only [NNReal.coe_pow, coe_nnNorm, mK, LinearIsometryEquiv.norm_map]
    change ‖δ₀‖ ^ 2 = ∑ i : ι, c i ^ 2 / (q.weights i : ℝ)
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (c i / √(q.weights i : ℝ)) ^ 2 = c i ^ 2 / (q.weights i : ℝ)
    rw [div_pow, Real.sq_sqrt (q.weights i).coe_nonneg]
  rw [hgauss_K, Measure.map_map (by fun_prop) (by fun_prop)]
  have h_comp1 : ((fun z : EuclideanSpace ℝ ι ↦ ‖z + δ₀‖ ^ 2) ∘
      fun x : EuclideanSpace ℝ ι ↦ (K.orthogonalProjectionOnto x : EuclideanSpace ℝ ι)) =
      (fun y : K ↦ ‖b.repr y + mK‖ ^ 2) ∘ K.orthogonalProjectionOnto := funext fun x ↦ by
    simp only [Function.comp_def, mK, ← map_add, LinearIsometryEquiv.norm_map]; congr 2
  rw [h_comp1, ← Measure.map_map (by fun_prop) (by fun_prop),
    K.map_orthogonalProjectionOnto_stdGaussian,
    show (fun y : K ↦ ‖b.repr y + mK‖ ^ 2) = (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2) ∘
      (fun w ↦ mK + (1 : ℝ) • w) ∘ b.repr by
      funext y; dsimp only [Function.comp_def]; rw [one_smul, add_comm],
    ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    stdGaussian_map b.repr, ← multivariateGaussian_zero_one,
    map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one mK 1,
    smul_zero, add_zero, one_pow, one_smul,
    map_norm_sq_multivariateGaussian_noncentral, hmK_norm, Fintype.card_fin, hd_eq]

private lemma norm_sq_pitman_sum_add_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : Convexity.StdSimplex ℝ≥0 ι) (hq : ∀ i, 0 < q.weights i)
    (p : ℕ → Convexity.StdSimplex ℝ≥0 ι) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ι) :
    ‖(∑ j ∈ Finset.range n, pitmanX q p n j x) +
        WithLp.toLp 2 (fun i ↦ √(n : ℝ) * ((p n).weights i - q.weights i) / √(q.weights i : ℝ))‖ ^
        2 =
      pearsonChiSquaredStat n q (pitmanCardCount n x) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [EuclideanSpace.real_norm_sq_eq, pearsonChiSquaredStat_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hqi : (0 : ℝ) < q.weights i := NNReal.coe_pos.mpr (hq i)
  rw [ite_eq_left hqi]
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
  have hsum_X : (∑ j ∈ Finset.range n, (pitmanX q p n j x).ofLp i) =
      ((pitmanCardCount n x i : ℝ) - (n : ℝ) * (p n).weights i) /
        √((n : ℝ) * (q.weights i : ℝ)) := by
    have hterm : ∀ j ∈ Finset.range n, (pitmanX q p n j x).ofLp i =
        ∑ k : Fin n, if k.1 = j then pitmanPhi (p n) (x k) i /
          √((n : ℝ) * (q.weights i : ℝ)) else 0 := fun j hj ↦ by
      have hjn : j < n := Finset.mem_range.mp hj
      rw [Finset.sum_eq_single ⟨j, hjn⟩]
      · simp only [pitmanX, dite_eq_left hjn, pitmanPhi, ↓reduceIte]
      · intro k _ hk; exact ite_eq_right fun h ↦ hk (Fin.ext h)
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hfin : ∀ k : Fin n, (∑ j ∈ Finset.range n, if k.1 = j then
        pitmanPhi (p n) (x k) i / √((n : ℝ) * (q.weights i : ℝ)) else 0) =
        pitmanPhi (p n) (x k) i / √((n : ℝ) * (q.weights i : ℝ)) := fun k ↦ by
      rw [Finset.sum_eq_single k.1]
      · simp only [↓reduceIte]
      · intro b _ hb; exact ite_eq_right (Ne.symm hb)
      · intro h; exact (h (Finset.mem_range.mpr k.2)).elim
    simp_rw [hfin, ← Finset.sum_div, ← pitmanCardCount_cast_sub n (p n) x i]
  rw [hsum_X, Real.sqrt_mul hn_pos.le]
  change (((pitmanCardCount n x i : ℝ) - (n : ℝ) * (p n).weights i) /
        (√(n : ℝ) * √(q.weights i : ℝ)) +
      √(n : ℝ) * ((p n).weights i - q.weights i) / √(q.weights i : ℝ)) ^ 2 = _
  have hcomb : ((pitmanCardCount n x i : ℝ) - (n : ℝ) * (p n).weights i) /
        (√(n : ℝ) * √(q.weights i : ℝ)) +
      √(n : ℝ) * ((p n).weights i - q.weights i) / √(q.weights i : ℝ) =
      ((pitmanCardCount n x i : ℝ) - (n : ℝ) * q.weights i) /
        (√(n : ℝ) * √(q.weights i : ℝ)) := by
    have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn_pos.le
    field_simp [(Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr hqi).ne']
    rw [hsq]; ring
  rw [hcomb, div_pow, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hqi.le]

private lemma pitmanX_iIndepFun_and_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (q : Convexity.StdSimplex ℝ≥0 ι) (p : ℕ → Convexity.StdSimplex ℝ≥0 ι) (n : ℕ) :
    iIndepFun ((Finset.range n).restrict (pitmanX q p n))
        (Measure.pi (fun _ : Fin n ↦ categoricalMeasure (p n))) ∧
      ∀ j < n, ∫ x, pitmanX q p n j x
        ∂Measure.pi (fun _ : Fin n ↦ categoricalMeasure (p n)) = 0 := by
  let μ₀ := Measure.pi (fun _ : Fin n ↦ categoricalMeasure (p n))
  refine ⟨?_, ?_⟩
  · let g (_j : Finset.range n) (u : ι) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦
      ((if u = i then (1 : ℝ) else 0) - ((p n).weights i : ℝ)) / √((n : ℝ) * (q.weights i : ℝ))
    let e : Finset.range n ≃ Fin n :=
      { toFun := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
        invFun := fun j ↦ ⟨j.1, Finset.mem_range.mpr j.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hpi : iIndepFun (fun j : Finset.range n ↦ fun x : Fin n → ι ↦ x (e j)) μ₀ :=
      (iIndepFun_pi (μ := fun _ : Fin n ↦ categoricalMeasure (p n))
        (fun _ ↦ aemeasurable_id)).precomp e.injective
    refine (hpi.comp g (fun j ↦ measurable_of_finite (g j))).congr fun j ↦ ae_of_all _ fun x ↦ ?_
    change g j (x ⟨j.1, Finset.mem_range.mp j.2⟩) = pitmanX q p n j.1 x
    simp only [pitmanX, dite_eq_left (Finset.mem_range.mp j.2), g]
  · intro j hj
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ categoricalMeasure (p n)) ⟨j, hj⟩
    let g : ι → EuclideanSpace ℝ ι := fun u ↦ WithLp.toLp 2 fun i ↦
      ((if u = i then (1 : ℝ) else 0) - ((p n).weights i : ℝ)) / √((n : ℝ) * (q.weights i : ℝ))
    have hrew : (fun x : Fin n → ι ↦ pitmanX q p n j x) = fun x ↦ g (x ⟨j, hj⟩) :=
      funext fun x ↦ by simp only [pitmanX, dite_eq_left hj, g]
    rw [hrew, ← integral_map hmp.measurable.aemeasurable
      (measurable_of_finite g).aestronglyMeasurable, hmp.map_eq, integral_categoricalMeasure]
    ext i
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply, g]
    have htot : ∑ u : ι, ((p n).weights u : ℝ) = 1 := by exact_mod_cast (p n).total_of_fintype
    simp_rw [mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte, ← Finset.sum_mul, htot, one_mul, sub_self, zero_div]

private lemma pitmanX_lindeberg {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (q : Convexity.StdSimplex ℝ≥0 ι) (hq : ∀ i, 0 < q.weights i)
    (p : ℕ → Convexity.StdSimplex ℝ≥0 ι) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
      ∫ x in {x | ε < ‖pitmanX q p n j x‖}, ‖pitmanX q p n j x‖ ^ 2
        ∂Measure.pi fun _ : Fin n ↦ categoricalMeasure (p n)) atTop (𝓝 0) := by
  have htend0 : Tendsto (fun n : ℕ ↦ (∑ i : ι, (q.weights i : ℝ)⁻¹) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), htend0.eventually (gt_mem_nhds (sq_pos_of_pos hε))]
    with n hn hlt
  refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
  have hempty : {x : Fin n → ι | ε < ‖pitmanX q p n j x‖} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    have hbd := norm_sq_pitmanX_le q hq p n j x; rw [ite_eq_left hn] at hbd
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε.le]
    exact Real.sqrt_le_sqrt (hbd.trans hlt.le)
  rw [hempty, setIntegral_empty]

private lemma tendstoInDistribution_pitmanS {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (q : Convexity.StdSimplex ℝ≥0 ι) (hq : ∀ i, 0 < q.weights i)
    (p : ℕ → Convexity.StdSimplex ℝ≥0 ι)
    (hp_tend : ∀ i : ι, Tendsto (fun n ↦ ((p n).weights i : ℝ)) atTop (𝓝 (q.weights i : ℝ))) :
    TendstoInDistribution (fun n x ↦ ∑ j ∈ Finset.range n, pitmanX q p n j x) atTop id
      (fun n ↦ Measure.pi fun _ : Fin n ↦ categoricalMeasure (p n))
      (multivariateGaussian 0 (pitmanS₀ q)) := by
  have hLp : ∀ n, ∀ j < n, MemLp (pitmanX q p n j) 2
      (Measure.pi fun _ : Fin n ↦ categoricalMeasure (p n)) := fun n j _ ↦
    MemLp.of_bound (measurable_pitmanX q p n j).aestronglyMeasurable
      (√(if 1 ≤ n then (∑ i : ι, (q.weights i : ℝ)⁻¹) / (n : ℝ) else 0))
      (ae_of_all _ fun x ↦ Real.le_sqrt_of_sq_le (norm_sq_pitmanX_le q hq p n j x))
  exact tendstoInDistribution_sum_multivariateGaussian_of_lindeberg (pitmanS₀_posSemidef q)
    hLp (fun n ↦ (pitmanX_iIndepFun_and_mean q p n).1)
    (fun n ↦ (pitmanX_iIndepFun_and_mean q p n).2)
    (fun _ hε ↦ pitmanX_lindeberg q hq p hε) (pitmanX_cov_tendsto q hq p hp_tend)
    (HasLaw.id (μ := multivariateGaussian 0 (pitmanS₀ q)))

private lemma tendstoInDistribution_pitman_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (q : Convexity.StdSimplex ℝ≥0 ι) (hq : ∀ i, 0 < q.weights i)
    (p : ℕ → Convexity.StdSimplex ℝ≥0 ι) (c : ι → ℝ)
    (hc : ∀ i, Tendsto (fun n : ℕ ↦ √(n : ℝ) * ((p n).weights i - q.weights i)) atTop (𝓝 (c i))) :
    let δ : ℕ → EuclideanSpace ℝ ι := fun n ↦
      WithLp.toLp 2 fun i ↦ √(n : ℝ) * ((p n).weights i - q.weights i) / √(q.weights i : ℝ)
    let δ₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ c i / √(q.weights i : ℝ)
    TendstoInDistribution
      (fun n (x : Fin n → ι) ↦ ‖(∑ j ∈ Finset.range n, pitmanX q p n j x) + δ n‖ ^ 2)
      atTop (fun z : EuclideanSpace ℝ ι ↦ ‖z + δ₀‖ ^ 2)
      (fun n ↦ Measure.pi fun _ : Fin n ↦ categoricalMeasure (p n))
      (multivariateGaussian 0 (pitmanS₀ q)) := by
  intro δ δ₀
  have hp_tend : ∀ i : ι, Tendsto (fun n ↦ ((p n).weights i : ℝ)) atTop (𝓝 (q.weights i : ℝ)) :=
    fun i ↦ by
      have hmul := ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop).mul
        (hc i)
      rw [zero_mul] at hmul
      have hev : ∀ᶠ n : ℕ in atTop,
          (√(n : ℝ))⁻¹ * (√(n : ℝ) * ((p n).weights i - q.weights i)) =
            (p n).weights i - q.weights i := by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne']
      simpa only [zero_add, sub_add_cancel] using (hmul.congr' hev).add_const (q.weights i : ℝ)
  have hS_clt := tendstoInDistribution_pitmanS q hq p hp_tend
  have hδ_tend : Tendsto δ atTop (𝓝 δ₀) :=
    (PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i ↦ (hc i).div_const _)
  have hWc : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ categoricalMeasure (p n)).real
        {_x : Fin n → ι | ε ≤ dist (δ n) δ₀}) atTop (𝓝 0) := fun ε hε ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.tendsto_nhds.mp hδ_tend ε hε] with n hlt
    rw [Set.eq_empty_of_forall_notMem (s := {_x : Fin n → ι | ε ≤ dist (δ n) δ₀})
      fun _ h ↦ not_le_of_gt hlt h, measureReal_empty]
  exact hS_clt.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun uv : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖uv.1 + uv.2‖ ^ 2)
    ((continuous_fst.add continuous_snd).norm.pow 2) (fun _ ↦ aemeasurable_const) hWc

private lemma map_pearsonChiSquaredStat_of_hasLaw {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} (n : ℕ) (q p : Convexity.StdSimplex ℝ≥0 ι)
    {W : Ω → ι → ℕ} (hW : HasLaw W (multinomialMeasure n p) P) :
    P.map (fun ω ↦ pearsonChiSquaredStat n q (W ω)) =
      (multinomialMeasure n p).map (pearsonChiSquaredStat n q) := by
  rw [← hW.map_eq]
  exact (AEMeasurable.map_map_of_aemeasurable
    (measurable_pearsonChiSquaredStat n q).aemeasurable hW.aemeasurable).symm

private lemma tendstoInDistribution_pearsonChiSquaredStat_pos {ι : Type*} {Ω : ℕ → Type*}
    [Fintype ι] [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    (q : Convexity.StdSimplex ℝ≥0 ι) (hq : ∀ i, 0 < q.weights i)
    (p : ℕ → Convexity.StdSimplex ℝ≥0 ι) (c : ι → ℝ)
    (hc : ∀ i, Tendsto (fun n : ℕ ↦ √(n : ℝ) * ((p n).weights i - q.weights i)) atTop (𝓝 (c i)))
    {W : (n : ℕ) → Ω n → ι → ℕ}
    (hW : ∀ n, HasLaw (W n) (multinomialMeasure n (p n)) (P n)) :
    let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure ((Fintype.card ι : ℝ) - 1)
      ⟨∑ i : ι, c i ^ 2 / (q.weights i : ℝ),
        Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (q.weights i).coe_nonneg⟩) :=
      isProbabilityMeasure_noncentralChiSquaredMeasure
        (sub_nonneg.mpr (Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr q.nonempty))) _
    TendstoInDistribution (fun n ω ↦ pearsonChiSquaredStat n q (W n ω)) atTop
      (id : ℝ → ℝ) P (noncentralChiSquaredMeasure ((Fintype.card ι : ℝ) - 1)
        ⟨∑ i : ι, c i ^ 2 / (q.weights i : ℝ),
          Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (q.weights i).coe_nonneg⟩) := by
  classical
  intro _
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let μ₀ : (n : ℕ) → Measure (Fin n → ι) :=
    fun n ↦ Measure.pi (fun _ : Fin n ↦ categoricalMeasure (p n))
  -- Step 1: deduce `∑ c i = 0` and push the shifted CLT norm-squared limit to `W n`.
  have hc_sum : ∑ i : ι, c i = 0 := by
    have h0 : ∀ n : ℕ, ∑ i : ι, √(n : ℝ) * ((p n).weights i - q.weights i) = 0 := fun n ↦ by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      have hp : ∑ i : ι, ((p n).weights i : ℝ) = 1 := by exact_mod_cast (p n).total_of_fintype
      have hq' : ∑ i : ι, (q.weights i : ℝ) = 1 := by exact_mod_cast q.total_of_fintype
      rw [hp, hq', sub_self, mul_zero]
    exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun i _ ↦ hc i)
      (by simp_rw [h0]; exact tendsto_const_nhds)
  have hnorm_dist := tendstoInDistribution_pitman_norm_sq q hq p c hc
  have hmap_stat : ∀ n : ℕ, (P n).map (fun ω ↦ pearsonChiSquaredStat n q (W n ω)) =
      (μ₀ n).map (fun x ↦ pearsonChiSquaredStat n q (pitmanCardCount n x)) := fun n ↦ by
    rw [map_pearsonChiSquaredStat_of_hasLaw n q (p n) (hW n), ← map_pitmanCardCount n (p n),
      Measure.map_map (measurable_pearsonChiSquaredStat n q) (measurable_pitmanCardCount n)]
    rfl
  -- Step 2: identify the Gaussian limit law with the noncentral chi-squared target.
  let δ₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ c i / √(q.weights i : ℝ)
  have htend_target : (⟨(multivariateGaussian 0 (pitmanS₀ q)).map (fun z ↦ ‖z + δ₀‖ ^ 2),
      inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(noncentralChiSquaredMeasure ((Fintype.card ι : ℝ) - 1)
        ⟨∑ i : ι, c i ^ 2 / (q.weights i : ℝ),
          Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (q.weights i).coe_nonneg⟩).map id,
        inferInstance⟩ := ProbabilityMeasure.toMeasure_injective <| by
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id]
    exact tendsto_sum_orthogonalProjection_noncentral q hq c hc_sum
  refine
    { forall_aemeasurable := fun n ↦ (measurable_pearsonChiSquaredStat n q).comp_aemeasurable
        (hW n).aemeasurable
      aemeasurable_limit := measurable_id.aemeasurable
      tendsto := ?_ }
  rw [← htend_target]
  refine hnorm_dist.tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  apply ProbabilityMeasure.toMeasure_injective
  dsimp only [μ₀] at hmap_stat
  rw [ProbabilityMeasure.coe_mk, ProbabilityMeasure.coe_mk, hmap_stat n]
  congr 1; funext x; exact norm_sq_pitman_sum_add_eq q hq p hn x

/-- **Pitman local alternative noncentral chi-squared limit theorem** for Pearson's
chi-squared statistic: if `2 ≤ Fintype.card ι`, `∀ i, 0 < q.weights i`,
`√n * ((p n).weights i - q.weights i) → c i`, and `W n ~ multinomialMeasure n (p n)`, then
`pearsonChiSquaredStat n q (W n ω)` converges in distribution to
`noncentralChiSquaredMeasure (Fintype.card ι - 1) (∑ i, c i ^ 2 / q.weights i)`. -/
theorem tendstoInDistribution_pearsonChiSquaredStat_noncentralChiSquared
    {ι : Type*} {Ω : ℕ → Type*} [Fintype ι] [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hcard : 2 ≤ Fintype.card ι)
    (q : Convexity.StdSimplex ℝ≥0 ι) (hq : ∀ i, 0 < q.weights i)
    (p : ℕ → Convexity.StdSimplex ℝ≥0 ι) (c : ι → ℝ)
    (hc : ∀ i, Tendsto (fun n : ℕ ↦ √(n : ℝ) * ((p n).weights i - q.weights i)) atTop (𝓝 (c i)))
    {W : (n : ℕ) → Ω n → ι → ℕ}
    (hW : ∀ n, HasLaw (W n) (multinomialMeasure n (p n)) (P n)) :
    let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure ((Fintype.card ι : ℝ) - 1)
      ⟨∑ i : ι, c i ^ 2 / (q.weights i : ℝ),
        Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (q.weights i).coe_nonneg⟩) :=
      isProbabilityMeasure_noncentralChiSquaredMeasure (sub_nonneg.mpr (by
        have : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.mpr hcard; linarith)) _
    TendstoInDistribution (fun n ω ↦ pearsonChiSquaredStat n q (W n ω)) atTop
      (id : ℝ → ℝ) P (noncentralChiSquaredMeasure ((Fintype.card ι : ℝ) - 1)
        ⟨∑ i : ι, c i ^ 2 / (q.weights i : ℝ),
          Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (q.weights i).coe_nonneg⟩) :=
  tendstoInDistribution_pearsonChiSquaredStat_pos q hq p c hc hW

/-- **Central Pearson chi-squared limit theorem**: under the null `W n ~ multinomialMeasure n q`
with `2 ≤ Fintype.card ι` and `∀ i, 0 < q.weights i`, `pearsonChiSquaredStat n q (W n ω)`
converges in distribution to `chiSquaredMeasure (Fintype.card ι - 1)`. -/
theorem tendstoInDistribution_pearsonChiSquaredStat_chiSquared
    {ι : Type*} {Ω : ℕ → Type*} [Fintype ι] [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hcard : 2 ≤ Fintype.card ι)
    (q : Convexity.StdSimplex ℝ≥0 ι) (hq : ∀ i, 0 < q.weights i)
    {W : (n : ℕ) → Ω n → ι → ℕ}
    (hW : ∀ n, HasLaw (W n) (multinomialMeasure n q) (P n)) :
    let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
      isProbabilityMeasure_chiSquaredMeasure
        (by have : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.mpr hcard; linarith)
    TendstoInDistribution (fun n ω ↦ pearsonChiSquaredStat n q (W n ω)) atTop
      (id : ℝ → ℝ) P (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) := by
  intro _
  let l₀ : ℝ≥0 := ⟨∑ i : ι, (0 : ℝ) ^ 2 / (q.weights i : ℝ),
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (q.weights i).coe_nonneg⟩
  let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure ((Fintype.card ι : ℝ) - 1) l₀) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure
      (by have : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.mpr hcard; linarith) l₀
  have hnc := tendstoInDistribution_pearsonChiSquaredStat_noncentralChiSquared hcard q hq
    (fun _ ↦ q) (fun _ ↦ 0) (fun _ ↦ by simpa only [sub_self, mul_zero] using tendsto_const_nhds)
    hW
  have hl0 : l₀ = 0 := NNReal.eq <| by
    change ∑ i : ι, (0 : ℝ) ^ 2 / (q.weights i : ℝ) = 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Finset.sum_const_zero]
  have ht_eq : (⟨(noncentralChiSquaredMeasure ((Fintype.card ι : ℝ) - 1) l₀).map id,
      inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective <| by
      simp only [ProbabilityMeasure.coe_mk, Measure.map_id, hl0,
        noncentralChiSquaredMeasure_zero_noncentrality]
  exact ⟨hnc.forall_aemeasurable, measurable_id.aemeasurable, ht_eq ▸ hnc.tendsto⟩

/-- **Boundary-cell Pitman local limit theorem**: allowing zero-probability cells
`q.weights i = 0` under `∀ n i, q.weights i = 0 → (p n).weights i = 0`,
`pearsonChiSquaredStat n q (W n ω)` converges in distribution to
`noncentralChiSquaredMeasure (q.weights.support.card - 1) (∑ i, c i ^ 2 / q.weights i)`. -/
theorem tendstoInDistribution_pearsonChiSquaredStat_noncentralChiSquared_support
    {ι : Type*} {Ω : ℕ → Type*} [Fintype ι] [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (q : Convexity.StdSimplex ℝ≥0 ι)
    (p : ℕ → Convexity.StdSimplex ℝ≥0 ι) (c : ι → ℝ)
    (hpq : ∀ n i, q.weights i = 0 → (p n).weights i = 0)
    (hc : ∀ i, Tendsto (fun n : ℕ ↦ √(n : ℝ) * ((p n).weights i - q.weights i)) atTop (𝓝 (c i)))
    {W : (n : ℕ) → Ω n → ι → ℕ}
    (hW : ∀ n, HasLaw (W n) (multinomialMeasure n (p n)) (P n)) :
    let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure ((q.weights.support.card : ℝ) - 1)
      ⟨∑ i : ι, c i ^ 2 / (q.weights i : ℝ),
        Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (q.weights i).coe_nonneg⟩) :=
      isProbabilityMeasure_noncentralChiSquaredMeasure (sub_nonneg.mpr (Nat.one_le_cast.mpr
        (Finset.card_pos.mpr q.support_weights_nonempty))) _
    TendstoInDistribution (fun n ω ↦ pearsonChiSquaredStat n q (W n ω)) atTop
      (id : ℝ → ℝ) P (noncentralChiSquaredMeasure ((q.weights.support.card : ℝ) - 1)
        ⟨∑ i : ι, c i ^ 2 / (q.weights i : ℝ),
          Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (q.weights i).coe_nonneg⟩) := by
  classical
  intro _
  -- Step 1: restrict `q` and `p n` to the support subtype `ι₀ = q.weights.support`.
  let ι₀ := ↥q.weights.support
  have hsup_q : (q.weights.support : Set ι) ⊆ Set.range (Subtype.val : ι₀ → ι) :=
    fun i hi ↦ ⟨⟨i, hi⟩, rfl⟩
  have hsup_p : ∀ n, ((p n).weights.support : Set ι) ⊆ Set.range (Subtype.val : ι₀ → ι) :=
    fun n i hi ↦ ⟨⟨i, Finsupp.mem_support_iff.mpr fun h0 ↦
      Finsupp.mem_support_iff.mp hi (hpq n i h0)⟩, rfl⟩
  let q₀ : Convexity.StdSimplex ℝ≥0 ι₀ := q.comap Subtype.val_injective hsup_q
  let p₀ : ℕ → Convexity.StdSimplex ℝ≥0 ι₀ := fun n ↦ (p n).comap Subtype.val_injective (hsup_p n)
  have hq₀ : ∀ i : ι₀, 0 < q₀.weights i := fun i ↦ by
    rw [StdSimplex.weights_comap_apply]; exact pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp i.2)
  have hc₀ : ∀ i : ι₀,
      Tendsto (fun n : ℕ ↦ √(n : ℝ) * ((p₀ n).weights i - q₀.weights i)) atTop (𝓝 (c i.1)) :=
    fun i ↦ by simp only [p₀, q₀, StdSimplex.weights_comap_apply]; exact hc i.1
  have hp₀_map : ∀ n, (p₀ n).map Subtype.val = p n :=
    fun n ↦ StdSimplex.map_comap Subtype.val_injective (p n) (hsup_p n)
  -- Step 2: check zero-weight cells drop out of `pearsonChiSquaredStat` and the drift sum.
  have hstat_map : ∀ n k₀,
      pearsonChiSquaredStat n q (FunOnFinite.map (M := ℕ) Subtype.val k₀) =
        pearsonChiSquaredStat n q₀ k₀ := fun n k₀ ↦ by
    simp only [pearsonChiSquaredStat_apply]
    have hsplit := Finset.sum_subset (Finset.subset_univ q.weights.support)
      (f := fun i : ι ↦ if 0 < (q.weights i : ℝ) then
        (((FunOnFinite.map (M := ℕ) Subtype.val k₀ i : ℝ) - n * q.weights i) ^ 2 /
          (n * q.weights i)) else 0) (fun i _ hi ↦ by
        have hi0 : (q.weights i : ℝ) = 0 := by exact_mod_cast Finsupp.notMem_support_iff.mp hi
        exact ite_eq_right (by linarith))
    rw [← hsplit, ← Finset.sum_coe_sort q.weights.support]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiR : (0 : ℝ) < (q.weights i.1 : ℝ) :=
      NNReal.coe_pos.mpr (by simpa only [q₀, StdSimplex.weights_comap_apply] using hq₀ i)
    have hsum : FunOnFinite.map (M := ℕ) Subtype.val k₀ i.1 = k₀ i := by
      rw [FunOnFinite.map_apply_apply, Finset.sum_eq_single i]
      · intro j hj hne; exact (hne (Subtype.ext (Finset.mem_filter.mp hj).2)).elim
      · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim
    rw [ite_eq_left hiR, ite_eq_left (by simpa only [q₀, StdSimplex.weights_comap_apply] using hiR),
      hsum]
    simp only [q₀, StdSimplex.weights_comap_apply]
  have hc_eq : ∑ i : ι₀, c i.1 ^ 2 / (q₀.weights i : ℝ) = ∑ i : ι, c i ^ 2 / (q.weights i : ℝ) := by
    have hsub : ∑ i ∈ q.weights.support, c i ^ 2 / (q.weights i : ℝ) =
        ∑ i : ι, c i ^ 2 / (q.weights i : ℝ) :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        have hi0 : (q.weights i : ℝ) = 0 := by exact_mod_cast Finsupp.notMem_support_iff.mp hi
        rw [hi0, div_zero]
    rw [← hsub, ← Finset.sum_coe_sort q.weights.support]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [q₀, StdSimplex.weights_comap_apply]
  -- Step 3: apply the positive-weight Pitman limit on `ι₀` and pull laws back along inclusion.
  have _ : ∀ n, IsProbabilityMeasure (multinomialMeasure n (p₀ n)) :=
    fun n ↦ isProbabilityMeasure_multinomialMeasure n (p₀ n)
  let l₀ : ℝ≥0 := ⟨∑ i : ι₀, (c i.1) ^ 2 / (q₀.weights i : ℝ),
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (q₀.weights i).coe_nonneg⟩
  let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure ((Fintype.card ι₀ : ℝ) - 1) l₀) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure
      (sub_nonneg.mpr (Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr q₀.nonempty))) l₀
  have hpos := tendstoInDistribution_pearsonChiSquaredStat_pos q₀ hq₀ p₀ (fun i : ι₀ ↦ c i.1) hc₀
    (fun n ↦ HasLaw.id (μ := multinomialMeasure n (p₀ n)))
  have hl_eq : l₀ = ⟨∑ i : ι, c i ^ 2 / (q.weights i : ℝ),
      Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (q.weights i).coe_nonneg⟩ := by
    ext; exact hc_eq
  have hmeas_agg : Measurable (FunOnFinite.map (M := ℕ) (Subtype.val : ι₀ → ι)) :=
    (FunOnFinite.continuous_map ℕ Subtype.val).measurable
  have hmap_n : ∀ n, (multinomialMeasure n (p₀ n)).map (fun k₀ ↦ pearsonChiSquaredStat n q₀ k₀) =
      (P n).map (fun ω ↦ pearsonChiSquaredStat n q (W n ω)) := fun n ↦ by
    calc (multinomialMeasure n (p₀ n)).map (fun k₀ ↦ pearsonChiSquaredStat n q₀ k₀)
        = (multinomialMeasure n (p₀ n)).map
            (pearsonChiSquaredStat n q ∘ FunOnFinite.map (M := ℕ) Subtype.val) := by
          congr 1; funext k₀; exact (hstat_map n k₀).symm
      _ = ((multinomialMeasure n (p₀ n)).map
            (FunOnFinite.map (M := ℕ) Subtype.val)).map (pearsonChiSquaredStat n q) :=
          (Measure.map_map (measurable_pearsonChiSquaredStat n q) hmeas_agg).symm
      _ = (multinomialMeasure n (p n)).map (pearsonChiSquaredStat n q) := by
          rw [map_funOnFinite_map_multinomialMeasure, hp₀_map]
      _ = (P n).map (fun ω ↦ pearsonChiSquaredStat n q (W n ω)) :=
          (map_pearsonChiSquaredStat_of_hasLaw n q (p n) (hW n)).symm
  have ht_target : (⟨(noncentralChiSquaredMeasure ((Fintype.card ι₀ : ℝ) - 1) l₀).map id,
      inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(noncentralChiSquaredMeasure ((q.weights.support.card : ℝ) - 1)
        ⟨∑ i : ι, c i ^ 2 / (q.weights i : ℝ),
          Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (q.weights i).coe_nonneg⟩).map id,
        inferInstance⟩ := ProbabilityMeasure.toMeasure_injective <| by
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id, ι₀, Fintype.card_coe, hl_eq]
  refine
    { forall_aemeasurable := fun n ↦ (measurable_pearsonChiSquaredStat n q).comp_aemeasurable
        (hW n).aemeasurable
      aemeasurable_limit := measurable_id.aemeasurable
      tendsto := ?_ }
  rw [← ht_target]
  refine hpos.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective <| by
    simpa only [ProbabilityMeasure.coe_mk, id_eq] using hmap_n n

/-- **Asymptotic level-`α` calibration under boundary cells (CDF limit form)**:
under `2 ≤ Fintype.card ι`, `W n ~ multinomialMeasure n q`, and `α ∈ (0, 1)`, the rejection
probabilities `(P n).real {ω | crit ≤ pearsonChiSquaredStat n q (W n ω)}` converge to
`1 - cdf (chiSquaredMeasure k₀) crit ≤ α`, where `k₀ = q.weights.support.card - 1`
and `crit = (chiSquaredMeasure (Fintype.card ι - 1)).quantile (1 - α)`. -/
theorem tendsto_measureReal_pearsonChiSquaredStat_ge_chiSquaredQuantile_of_support
    {ι : Type*} {Ω : ℕ → Type*} [Fintype ι] [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hcard : 2 ≤ Fintype.card ι) (q : Convexity.StdSimplex ℝ≥0 ι)
    {W : (n : ℕ) → Ω n → ι → ℕ}
    (hW : ∀ n, HasLaw (W n) (multinomialMeasure n q) (P n))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto
      (fun n ↦ (P n).real
        {ω | (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)).quantile (1 - α) ≤
          pearsonChiSquaredStat n q (W n ω)})
      atTop
      (𝓝 (1 - cdf (chiSquaredMeasure ((q.weights.support.card : ℝ) - 1))
        ((chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)).quantile (1 - α)))) ∧
      1 - cdf (chiSquaredMeasure ((q.weights.support.card : ℝ) - 1))
        ((chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)).quantile (1 - α)) ≤ α := by
  classical
  -- Step 1: establish degree bounds `0 ≤ k₀ ≤ k`, `0 < k`, and positivity of `crit`.
  let k : ℝ := (Fintype.card ι : ℝ) - 1
  let k₀ : ℝ := (q.weights.support.card : ℝ) - 1
  let crit : ℝ := (chiSquaredMeasure k).quantile (1 - α)
  have hk_pos : 0 < k := by
    have : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.mpr hcard; dsimp [k]; linarith
  have hk₀_nonneg : 0 ≤ k₀ :=
    sub_nonneg.mpr (Nat.one_le_cast.mpr (Finset.card_pos.mpr q.support_weights_nonempty))
  have hk₀_le_k : k₀ ≤ k := by
    have hle : q.weights.support.card ≤ Fintype.card ι := Finset.card_le_univ _
    dsimp [k, k₀]
    linarith [show (q.weights.support.card : ℝ) ≤ Fintype.card ι from Nat.cast_le.mpr hle]
  have hcrit_pos : 0 < crit :=
    chiSquaredMeasure_quantile_pos hk_pos (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀)
  -- Step 2: deduce weak convergence to `chiSquaredMeasure k₀` and Portmanteau convergence on
  -- `[crit, ∞)`.
  let l₀ : ℝ≥0 := ⟨∑ i : ι, (0 : ℝ) ^ 2 / (q.weights i : ℝ),
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (q.weights i).coe_nonneg⟩
  let _ : IsProbabilityMeasure (noncentralChiSquaredMeasure k₀ l₀) :=
    isProbabilityMeasure_noncentralChiSquaredMeasure hk₀_nonneg l₀
  have hsup := tendstoInDistribution_pearsonChiSquaredStat_noncentralChiSquared_support
    q (fun _ ↦ q) (fun _ ↦ 0) (fun _ _ h ↦ h)
    (fun _ ↦ by simpa only [sub_self, mul_zero] using tendsto_const_nhds) hW
  have hl0 : l₀ = 0 := NNReal.eq <| by
    change ∑ i : ι, (0 : ℝ) ^ 2 / (q.weights i : ℝ) = 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Finset.sum_const_zero]
  have hnull_crit : (chiSquaredMeasure k₀) {crit} = 0 := by
    rw [← noncentralChiSquaredMeasure_zero_noncentrality k₀]
    exact noncentralChiSquaredMeasure_singleton_of_ne_zero hcrit_pos.ne' k₀ 0
  have hfront : (chiSquaredMeasure k₀) (frontier (Set.Ici crit)) = 0 := by
    rw [frontier_Ici]; exact hnull_crit
  have _ : IsProbabilityMeasure (chiSquaredMeasure k₀) :=
    isProbabilityMeasure_chiSquaredMeasure hk₀_nonneg
  have ht_eq : (⟨(noncentralChiSquaredMeasure k₀ l₀).map id,
      inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨chiSquaredMeasure k₀, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective <| by
      simp only [ProbabilityMeasure.coe_mk, Measure.map_id, hl0,
        noncentralChiSquaredMeasure_zero_noncentrality]
  have hIci_enn := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (ht_eq ▸ hsup.tendsto) (by simpa only [ProbabilityMeasure.coe_mk] using hfront)
  have hIci := (ENNReal.tendsto_toReal (measure_ne_top (chiSquaredMeasure k₀) (Set.Ici crit))).comp
    (by simpa only [ProbabilityMeasure.coe_mk] using hIci_enn)
  have hlim_eq : (chiSquaredMeasure k₀).real (Set.Ici crit) =
      1 - cdf (chiSquaredMeasure k₀) crit := by
    have huniv : Set.Ici crit ∪ Set.Iic crit = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, Set.mem_univ, iff_true]
      exact le_total crit x
    have hadd := measureReal_union_add_inter (μ := chiSquaredMeasure k₀)
      (s := Set.Ici crit) (t := Set.Iic crit) measurableSet_Iic
    rw [huniv, Set.Ici_inter_Iic, Set.Icc_self, probReal_univ, measureReal_def, hnull_crit,
      ENNReal.toReal_zero, add_zero, ← cdf_eq_real] at hadd
    linarith
  have htend_ge : Tendsto (fun n ↦ (P n).real {ω | crit ≤ pearsonChiSquaredStat n q (W n ω)})
      atTop (𝓝 (1 - cdf (chiSquaredMeasure k₀) crit)) := by
    rw [← hlim_eq]; refine hIci.congr fun n ↦ ?_
    simp only [Function.comp_def]
    rw [measureReal_def, Measure.map_apply_of_aemeasurable (hsup.forall_aemeasurable n)
      measurableSet_Ici, ← measureReal_def]
    rfl
  -- Step 3: bound the limit by `α` via stochastic monotonicity in the degrees of freedom `k₀ ≤ k`.
  have hle_cdf : cdf (chiSquaredMeasure k) crit ≤ cdf (chiSquaredMeasure k₀) crit := by
    rw [← noncentralChiSquaredMeasure_zero_noncentrality k,
      ← noncentralChiSquaredMeasure_zero_noncentrality k₀]
    exact cdf_noncentralChiSquaredMeasure_le hk₀_nonneg hk₀_le_k le_rfl crit
  have hcdf_k : cdf (chiSquaredMeasure k) crit = 1 - α :=
    cdf_chiSquaredMeasure_quantile hk_pos hα₀ hα₁
  exact ⟨htend_ge, by linarith⟩

/-- **Asymptotic level-`α` size bound under zero-probability boundary cells**:
under `2 ≤ Fintype.card ι`, `W n ~ multinomialMeasure n q`, and `α ∈ (0, 1)`,
$\limsup_{n \to \infty} \mathbb{P}(\chi^2_n \ge \chi^2_{|\iota|-1, 1-\alpha}) \le \alpha$. -/
theorem limsup_measureReal_pearsonChiSquaredStat_ge_chiSquaredQuantile_le_of_support
    {ι : Type*} {Ω : ℕ → Type*} [Fintype ι] [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hcard : 2 ≤ Fintype.card ι) (q : Convexity.StdSimplex ℝ≥0 ι)
    {W : (n : ℕ) → Ω n → ι → ℕ}
    (hW : ∀ n, HasLaw (W n) (multinomialMeasure n q) (P n))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    atTop.limsup (fun n ↦ (P n).real
        {ω | (chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)).quantile (1 - α) ≤
          pearsonChiSquaredStat n q (W n ω)}) ≤ α := by
  obtain ⟨htend, hle⟩ :=
    tendsto_measureReal_pearsonChiSquaredStat_ge_chiSquaredQuantile_of_support
      hcard q hW hα₀ hα₁
  exact htend.limsup_eq.le.trans hle

/-! ### Non-Vacuity Witness -/

/-- Concrete non-vacuity witnesses on `Fin 2` (central `χ²₁` limit) and `Fin 3` (boundary cell
`q₃ = (1/2, 1/2, 0)` with asymptotic level-`α` calibration). -/
theorem exists_nontrivial_pearsonPitman_witness :
    Nontrivial (Fin 2) ∧
      (let _ : ∀ n, IsProbabilityMeasure (multinomialMeasure n (uniformStdSimplex (Fin 2))) :=
          fun n ↦ isProbabilityMeasure_multinomialMeasure n _;
        let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
          isProbabilityMeasure_chiSquaredMeasure zero_le_one;
        TendstoInDistribution (fun n (w : Fin 2 → ℕ) ↦
          pearsonChiSquaredStat n (uniformStdSimplex (Fin 2)) w)
          atTop (id : ℝ → ℝ) (fun n ↦ multinomialMeasure n (uniformStdSimplex (Fin 2)))
          (chiSquaredMeasure 1)) ∧
      (∃ q₃ : Convexity.StdSimplex ℝ≥0 (Fin 3), q₃.weights 2 = 0 ∧
        ∀ α ∈ Set.Ioo (0 : ℝ) 1,
          atTop.limsup (fun n ↦ (multinomialMeasure n q₃).real
            {w | (chiSquaredMeasure 2).quantile (1 - α) ≤
              pearsonChiSquaredStat n q₃ w}) ≤ α) := by
  let _ : ∀ n, IsProbabilityMeasure (multinomialMeasure n (uniformStdSimplex (Fin 2))) :=
    fun n ↦ isProbabilityMeasure_multinomialMeasure n _
  refine ⟨inferInstance, ?_, ?_⟩
  · let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
      isProbabilityMeasure_chiSquaredMeasure zero_le_one
    let _ : IsProbabilityMeasure (chiSquaredMeasure ((Fintype.card (Fin 2) : ℝ) - 1)) :=
      isProbabilityMeasure_chiSquaredMeasure (by norm_num)
    have h := tendstoInDistribution_pearsonChiSquaredStat_chiSquared
      (by norm_num : 2 ≤ Fintype.card (Fin 2))
      (uniformStdSimplex (Fin 2))
      (fun i ↦ by
        simp only [uniformStdSimplex_weights, Fintype.card_fin, Nat.cast_ofNat, inv_pos,
          Nat.ofNat_pos])
      (fun n ↦ HasLaw.id (μ := multinomialMeasure n (uniformStdSimplex (Fin 2))))
    have hchi_eq :
        (⟨(chiSquaredMeasure ((Fintype.card (Fin 2) : ℝ) - 1)).map id, inferInstance⟩ :
          ProbabilityMeasure ℝ) =
        ⟨(chiSquaredMeasure 1).map id, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective <| by
        simp only [ProbabilityMeasure.coe_mk, Measure.map_id, Fintype.card_fin, Nat.cast_ofNat]
        norm_num
    refine ⟨h.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
    rw [← hchi_eq]
    simpa only [id_eq] using h.tendsto
  · let q₃ : Convexity.StdSimplex ℝ≥0 (Fin 3) :=
      { weights := Finsupp.equivFunOnFinite.symm ![1 / 2, 1 / 2, 0]
        nonneg := fun i ↦ by fin_cases i <;> norm_num
        total := by
          rw [Finsupp.sum_fintype _ _ (by intro _; rfl)]
          simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          norm_num }
    refine ⟨q₃, by simp only [q₃, Finsupp.coe_equivFunOnFinite_symm,
      Matrix.cons_val], fun α hα ↦ ?_⟩
    let _ : ∀ n, IsProbabilityMeasure (multinomialMeasure n q₃) :=
      fun n ↦ isProbabilityMeasure_multinomialMeasure n q₃
    simpa only [Fintype.card_fin, Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num, id_eq] using
      limsup_measureReal_pearsonChiSquaredStat_ge_chiSquaredQuantile_le_of_support
        (by norm_num : 2 ≤ Fintype.card (Fin 3)) q₃
        (fun n ↦ HasLaw.id (μ := multinomialMeasure n q₃)) hα.1 hα.2

end ProbabilityTheory

end
