module

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Distributions.Binomial.ConvolutionPower

/-!
# Binomial and Compound Poisson Thinning

This module formalizes Poisson-binomial thinning identities, the compound Poisson
representation of Bernoulli-thinned Poisson counts, the finite-sum cumulative distribution
formula and stochastic dominance monotonicity for Poisson measures, thinning via measurable
indicator maps on the standard uniform distribution, and marginal projections of bivariate
compound Poisson measures under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal NNReal Nat unitInterval

namespace ProbabilityTheory

/-- Infinite-series binomial thinning identity: summing Poisson arrival probabilities
$e^{-\lambda} \lambda^{k + j} / (k + j)!$ against binomial success probabilities
$\binom{k + j}{k} p^k (1 - p)^j$ over $j \in \mathbb{N}$ yields the thinned Poisson mass
$e^{-p\lambda} (p\lambda)^k / k!$. -/
theorem hasSum_poisson_binomial_shifted (lam : ℝ≥0) (p : ℝ) (k : ℕ) :
    HasSum (fun j : ℕ ↦ exp (-(lam : ℝ)) * (lam : ℝ) ^ (k + j) / ((k + j)! : ℝ) *
      (((k + j).choose k : ℝ) * p ^ k * (1 - p) ^ j))
      (exp (-(p * (lam : ℝ))) * (p * (lam : ℝ)) ^ k / (k ! : ℝ)) := by
  have hterm : (fun j : ℕ ↦ exp (-(lam : ℝ)) * (lam : ℝ) ^ (k + j) / ((k + j)! : ℝ) *
      (((k + j).choose k : ℝ) * p ^ k * (1 - p) ^ j)) =
      fun j : ℕ ↦ (exp (-(lam : ℝ)) * (p * (lam : ℝ)) ^ k / (k ! : ℝ)) *
        (((1 - p) * (lam : ℝ)) ^ j / (j ! : ℝ)) := by
    ext j
    have hchoose : ((k + j).choose k : ℝ) * (k ! : ℝ) * (j ! : ℝ) = ((k + j)! : ℝ) := by
      have h := Nat.add_choose_mul_factorial_mul_factorial j k
      rw [add_comm j k, mul_right_comm] at h
      exact_mod_cast h
    have hfk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfj : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfkj : ((k + j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + j))
    rw [pow_add, mul_pow, mul_pow]
    field_simp [hfk, hfj, hfkj]
    rw [← hchoose]
    ring
  rw [hterm]
  convert (NormedSpace.expSeries_div_hasSum_exp ((1 - p) * (lam : ℝ))).mul_left
    (exp (-(lam : ℝ)) * (p * (lam : ℝ)) ^ k / (k ! : ℝ)) using 1
  rw [← Real.exp_eq_exp_ℝ]
  have hexp : exp (-(lam : ℝ)) * exp ((1 - p) * (lam : ℝ)) = exp (-(p * (lam : ℝ))) := by
    rw [← exp_add]
    congr 1
    ring
  calc
    exp (-(p * (lam : ℝ))) * (p * (lam : ℝ)) ^ k / (k ! : ℝ)
        = (exp (-(lam : ℝ)) * exp ((1 - p) * (lam : ℝ))) *
            (p * (lam : ℝ)) ^ k / (k ! : ℝ) := by rw [hexp]
    _ = exp (-(lam : ℝ)) * (p * (lam : ℝ)) ^ k / (k ! : ℝ) *
          exp ((1 - p) * (lam : ℝ)) := by ring

/-- Summing the product of Poisson point masses and binomial point masses over all arrival
counts yields the thinned Poisson point mass. -/
theorem hasSum_poisson_mul_binomial (lam : ℝ≥0) (p : I) (k : ℕ) :
    HasSum (fun i : ℕ ↦ Po(lam).real {i} * Bin(i, p).real {k})
      (Po(lam * Real.toNNReal (p : ℝ)).real {k}) := by
  have hzero : ∑ i ∈ Finset.range k, Po(lam).real {i} * Bin(i, p).real {k} = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, zero_mul, zero_mul,
      mul_zero]
  rw [← hasSum_nat_add_iff' k, hzero, sub_zero, poissonMeasure_real_singleton]
  convert hasSum_poisson_binomial_shifted lam (p : ℝ) k using 1
  · ext j
    rw [poissonMeasure_real_singleton, binomial_real_singleton, add_comm j k, add_tsub_cancel_left]
  · simp [NNReal.coe_mul, Real.coe_toNNReal (p : ℝ) (unitInterval.nonneg p),
      mul_comm (lam : ℝ) (p : ℝ)]

/-- Measure-level binomial thinning: binding a Poisson measure against binomial kernels yields
the thinned Poisson measure. -/
theorem bind_poissonMeasure_binomial (lam : ℝ≥0) (p : I) :
    (poissonMeasure lam).bind (fun i ↦ binomial i p) =
      poissonMeasure (lam * Real.toNNReal (p : ℝ)) := by
  apply Measure.ext_of_singleton
  intro k
  let r' : ℝ≥0 := lam * Real.toNNReal (p : ℝ)
  have hprob : IsProbabilityMeasure ((poissonMeasure lam).bind (fun i ↦ binomial i p)) :=
    MeasureTheory.isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun _ ↦ inferInstance)
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ {k}),
    ← ENNReal.ofReal_toReal (measure_ne_top (Po(r')) {k})]
  congr 1
  simp only [← measureReal_def]
  have hconv : (poissonMeasure lam).bind (fun i ↦ binomial i p) =
      TauCeti.Probability.compoundPoissonMeasure lam (bernoulliMeasure (1 : ℕ) 0 p) := by
    rw [TauCeti.Probability.compoundPoissonMeasure_def]
    congr 1
    funext i
    exact (TauCeti.Probability.bernoulliMeasure_convolutionPower p i).symm
  rw [hconv, TauCeti.Probability.compoundPoissonMeasure_real_singleton]
  have htsum := (hasSum_poisson_mul_binomial lam p k).tsum_eq
  rw [show Po(r').real {k} = _ from htsum.symm]
  congr 1
  funext i
  rw [TauCeti.Probability.bernoulliMeasure_convolutionPower, poissonMeasure_real_singleton]

/-- Compound Poisson representation of Bernoulli thinning: a compound Poisson measure with
Bernoulli jump distribution is a thinned Poisson measure. -/
theorem compoundPoissonMeasure_bernoulliMeasure (lam : ℝ≥0) (p : I) :
    TauCeti.Probability.compoundPoissonMeasure lam (bernoulliMeasure (1 : ℕ) 0 p) =
      poissonMeasure (lam * Real.toNNReal (p : ℝ)) := by
  have hconv : TauCeti.Probability.compoundPoissonMeasure lam (bernoulliMeasure (1 : ℕ) 0 p) =
      (poissonMeasure lam).bind (fun i ↦ binomial i p) := by
    rw [TauCeti.Probability.compoundPoissonMeasure_def]
    congr 1
    funext i
    exact TauCeti.Probability.bernoulliMeasure_convolutionPower p i
  rw [hconv, bind_poissonMeasure_binomial]

/-- Finite-sum cumulative distribution identity for a Poisson measure on downward-closed
intervals. -/
theorem poissonMeasure_real_Iic_eq_sum (Λ : ℝ≥0) (k : ℕ) :
    Po(Λ).real (Iic k) =
      ∑ i ∈ Finset.range (k + 1), exp (-(Λ : ℝ)) * (Λ : ℝ) ^ i / (i ! : ℝ) := by
  have hIic : (Iic k : Set ℕ) = ⋃ i ∈ Finset.range (k + 1), ({i} : Set ℕ) := by
    ext i
    simp
  rw [hIic, measureReal_def, measure_biUnion_finset]
  · rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← measureReal_def, poissonMeasure_real_singleton]
    · intro i _
      exact measure_ne_top _ _
  · intro i _ j _ hij
    exact disjoint_singleton.mpr hij
  · intro i _
    exact measurableSet_singleton i

/-- Antitonicity of Poisson lower-tail probabilities with respect to the rate parameter. -/
theorem poissonMeasure_real_Iic_anti {Λ₁ Λ₂ : ℝ≥0} (hΛ : Λ₁ ≤ Λ₂) (k : ℕ) :
    Po(Λ₂).real (Iic k) ≤ Po(Λ₁).real (Iic k) := by
  obtain ⟨d, rfl⟩ := exists_add_of_le hΛ
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [← poissonMeasure_conv_poissonMeasure Λ₁ d]
  exact (Measure.conv_Iic_le Po(Λ₁) Po(d) k).trans (mul_le_of_le_one_right' prob_le_one)

/-- Pushing forward the standard uniform measure on the unit interval along the indicator of a
measurable event yields a Bernoulli measure on natural numbers. -/
theorem map_indicator_uniformMeasure {s : Set ℝ} (hs : MeasurableSet s) (p : I)
    (hp : (TauCeti.Probability.uniformMeasure 0 1).real s = (p : ℝ)) :
    (TauCeti.Probability.uniformMeasure 0 1).map (s.indicator (fun _ ↦ (1 : ℕ))) =
      bernoulliMeasure (1 : ℕ) 0 p := by
  have hlaw := hasLaw_indicator_bernoulliMeasure (P := TauCeti.Probability.uniformMeasure 0 1)
    (1 : ℕ) hs.nullMeasurableSet
  rw [hlaw.map_eq]
  congr 1
  exact Subtype.ext hp

/-- Compound Poisson thinning driven by a measurable event on the standard uniform probability
space. -/
theorem compoundPoissonMeasure_map_indicator_uniformMeasure (lam : ℝ≥0) {s : Set ℝ}
    (hs : MeasurableSet s) (p : I)
    (hp : (TauCeti.Probability.uniformMeasure 0 1).real s = (p : ℝ)) :
    TauCeti.Probability.compoundPoissonMeasure lam
        ((TauCeti.Probability.uniformMeasure 0 1).map (s.indicator (fun _ ↦ (1 : ℕ)))) =
      poissonMeasure (lam * Real.toNNReal (p : ℝ)) := by
  rw [map_indicator_uniformMeasure hs p hp, compoundPoissonMeasure_bernoulliMeasure]

/-- First marginal of a bivariate compound Poisson measure on pairs of natural numbers. -/
theorem map_fst_compoundPoissonMeasure_pair (lam : ℝ≥0) (μ : Measure (ℕ × ℕ)) [SFinite μ] :
    (TauCeti.Probability.compoundPoissonMeasure lam μ).map Prod.fst =
      TauCeti.Probability.compoundPoissonMeasure lam (μ.map Prod.fst) :=
  TauCeti.Probability.map_compoundPoissonMeasure lam μ (AddMonoidHom.fst ℕ ℕ) measurable_fst

/-- Second marginal of a bivariate compound Poisson measure on pairs of natural numbers. -/
theorem map_snd_compoundPoissonMeasure_pair (lam : ℝ≥0) (μ : Measure (ℕ × ℕ)) [SFinite μ] :
    (TauCeti.Probability.compoundPoissonMeasure lam μ).map Prod.snd =
      TauCeti.Probability.compoundPoissonMeasure lam (μ.map Prod.snd) :=
  TauCeti.Probability.map_compoundPoissonMeasure lam μ (AddMonoidHom.snd ℕ ℕ) measurable_snd

end ProbabilityTheory

end

end
