module

public import PaperLib.Probability.Distributions.CountThinning.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.Distributions.CountThinning.Operators
import TauCeti.Probability.Independence.InfinitePi

/-!
# Random-Coefficient Thinning Operator and Joint Thinning Witness

This module defines the random-coefficient binomial thinning operator
`PaperLib.ProbabilityTheory.randCoeffThin` ($A \circ X = \sum_{r=0}^{X-1} \mathbf{1}_{\{U_r < A\}}$)
and establishes its measurability, domination bound, first and second moments, variance,
external covariances, and a joint intended-domain non-vacuity witness for discrete thinning
operators on `MeasureTheory.Measure.infinitePi` under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.randCoeffCount`: indicator counting series
  $Z_r(\omega) := \mathbf{1}_{\{U_r(\omega) < A(\omega)\}}$.
- `PaperLib.ProbabilityTheory.randCoeffThin`: random-coefficient binomial thinning operator
  $A \circ X = S(X, (\mathbf{1}_{\{U_r < A\}}))$.

## Main results

- `PaperLib.ProbabilityTheory.randCoeffCount_apply`,
  `PaperLib.ProbabilityTheory.randCoeffCount_le_one`,
  `PaperLib.ProbabilityTheory.measurable_randCoeffCount`,
  `PaperLib.ProbabilityTheory.aemeasurable_randCoeffCount`: pointwise evaluation, unit upper
  bound, and measurability of the counting indicators.
- `PaperLib.ProbabilityTheory.randCoeffThin_apply`,
  `PaperLib.ProbabilityTheory.randCoeffThin_zero_left`,
  `PaperLib.ProbabilityTheory.randCoeffThin_le`,
  `PaperLib.ProbabilityTheory.measurable_randCoeffThin`,
  `PaperLib.ProbabilityTheory.aemeasurable_randCoeffThin`: pointwise evaluation, zero-count
  identity, domination bound, and measurability of random-coefficient thinning.
- `PaperLib.ProbabilityTheory.integrable_randCoeffThin`,
  `PaperLib.ProbabilityTheory.memLp_two_randCoeffThin`,
  `PaperLib.ProbabilityTheory.integral_randCoeffThin`,
  `PaperLib.ProbabilityTheory.variance_randCoeffThin`,
  `PaperLib.ProbabilityTheory.covariance_randCoeffThin_right`,
  `PaperLib.ProbabilityTheory.covariance_randCoeffThin_left`: $L^1$/$L^2$ closure, expectation,
  variance, and external covariance identities.

## References

- H. Zheng, I. V. Basawa, and S. Datta, *First-order random coefficient integer-valued
  autoregressive processes*, J. Statist. Plann. Inference 137 (2006), 212–229,
  `doi:10.1016/j.jspi.2005.12.003`.
- M. G. Scotto, C. H. Weiß, and S. Gouveia, *Thinning-based models in the analysis of
  integer-valued time series: a review*, Statistical Modelling 15 (2015), 590–618,
  `doi:10.1177/1471082x15584701`.
- C. H. Weiß, *An Introduction to Discrete-Valued Time Series*, Wiley, 2018,
  `doi:10.1002/9781119097013`.
- R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019,
  `doi:10.1017/9781108591034`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Private Bernoulli and uniform helpers -/

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma ae_zero_or_one_of_hasLaw_bernoulli {B : Ω → ℕ} {φ : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ) : ∀ᵐ ω ∂μ, B ω = 0 ∨ B ω = 1 := by
  have hs : MeasurableSet (({0, 1} : Set ℕ)ᶜ) := MeasurableSet.of_discrete
  have hmeas0 : Ber((1 : ℕ), 0, φ) ({0, 1}ᶜ) = 0 := by
    rw [bernoulliMeasure_apply φ hs]
    simp
  have hpre : μ {ω | ¬(B ω = 0 ∨ B ω = 1)} = 0 := by
    have heq : {ω | ¬(B ω = 0 ∨ B ω = 1)} = B ⁻¹' ({0, 1}ᶜ) := by ext ω; simp
    rw [heq, ← Measure.map_apply_of_aemeasurable hB.aemeasurable hs, hB.map_eq, hmeas0]
  exact ae_iff.mpr hpre

private lemma bernoulli_le_one_ae {B : Ω → ℕ} {φ : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ) : ∀ᵐ ω ∂μ, B ω ≤ 1 :=
  (ae_zero_or_one_of_hasLaw_bernoulli hB).mono fun _ h ↦ by rcases h with h0 | h1 <;> omega

private lemma memLp_two_of_hasLaw_bernoulli [IsFiniteMeasure μ] {B : Ω → ℕ} {φ : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ) : MemLp (fun ω ↦ (B ω : ℝ)) 2 μ := by
  refine MemLp.of_bound ((measurable_of_countable _).comp_aemeasurable
    hB.aemeasurable).aestronglyMeasurable 1 ?_
  filter_upwards [bernoulli_le_one_ae hB] with ω hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hω

private lemma integral_of_hasLaw_bernoulli {B : Ω → ℕ} {φ : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ) :
    ∫ ω, (B ω : ℝ) ∂μ = (φ : ℝ) := by
  have hnat : HasLaw (fun ω ↦ (B ω : ℝ)) Ber((1 : ℝ), 0, φ) μ :=
    (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure φ).comp hB
  rw [hnat.integral_eq, TauCeti.Probability.integral_id_bernoulliMeasure]

private lemma variance_of_hasLaw_bernoulli {B : Ω → ℕ} {φ : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, φ) μ) :
    Var[fun ω ↦ (B ω : ℝ); μ] = (φ : ℝ) * (1 - (φ : ℝ)) := by
  have hnat : HasLaw (fun ω ↦ (B ω : ℝ)) Ber((1 : ℝ), 0, φ) μ :=
    (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure φ).comp hB
  rw [hnat.variance_eq, TauCeti.Probability.variance_id_bernoulliMeasure]

private lemma aemeasurable_natCast {f : Ω → ℕ} (hf : AEMeasurable f μ) :
    AEMeasurable (fun ω ↦ (f ω : ℝ)) μ :=
  (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable hf

private lemma covariance_eq_sub_of_memLp [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    cov[f, g; μ] = (∫ ω, f ω * g ω ∂μ) - (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ) := by
  simpa only [Pi.mul_apply] using covariance_eq_sub hf hg

end Helpers

/-! ### 1. Random-coefficient thinning ($A \circ X$) -/

section RandomCoefficientThinning

variable {Ω : Type*}

/-- Indicator counting series $Z_r(\omega) := \mathbf{1}_{\{U_r(\omega) < A(\omega)\}}$ for
random-coefficient thinning. -/
def randCoeffCount (A : Ω → ℝ) (U : ℕ → Ω → ℝ) (r : ℕ) (ω : Ω) : ℕ :=
  if U r ω < A ω then 1 else 0

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.randCoeffCount`. -/
@[grind =]
theorem randCoeffCount_apply (A : Ω → ℝ) (U : ℕ → Ω → ℝ) (r : ℕ) (ω : Ω) :
    randCoeffCount A U r ω = if U r ω < A ω then 1 else 0 := by
  unfold randCoeffCount; rfl

/-- Every random-coefficient indicator `randCoeffCount A U r ω` is at most `1`. -/
theorem randCoeffCount_le_one (A : Ω → ℝ) (U : ℕ → Ω → ℝ) (r : ℕ) (ω : Ω) :
    randCoeffCount A U r ω ≤ 1 := by
  rw [randCoeffCount_apply]
  split_ifs <;> decide

/-- **Random-coefficient thinning operator** $A \circ X = S(X, (\mathbf{1}_{\{U_r < A\}}))$. -/
def randCoeffThin (A : Ω → ℝ) (X : Ω → ℕ) (U : ℕ → Ω → ℝ) (ω : Ω) : ℕ :=
  countSum X (randCoeffCount A U) ω

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.randCoeffThin`. -/
@[grind =]
theorem randCoeffThin_apply (A : Ω → ℝ) (X : Ω → ℕ) (U : ℕ → Ω → ℝ) (ω : Ω) :
    randCoeffThin A X U ω = countSum X (randCoeffCount A U) ω := by
  unfold randCoeffThin; rfl

/-- Random-coefficient thinning of the identically zero count gives `0`. -/
@[simp]
theorem randCoeffThin_zero_left (A : Ω → ℝ) (U : ℕ → Ω → ℝ) :
    randCoeffThin A 0 U = 0 := by
  ext ω
  simp [randCoeffThin_apply]

/-- Pointwise domination `randCoeffThin A X U ω ≤ X ω`. -/
theorem randCoeffThin_le (A : Ω → ℝ) (X : Ω → ℕ) (U : ℕ → Ω → ℝ) (ω : Ω) :
    randCoeffThin A X U ω ≤ X ω := by
  rw [randCoeffThin_apply]
  exact countSum_le_of_le_one fun r ↦ randCoeffCount_le_one A U r ω

variable [MeasurableSpace Ω]

private lemma measurable_randCoeffCount_pair :
    Measurable fun p : ℝ × ℝ ↦ if p.1 < p.2 then (1 : ℕ) else 0 :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const measurable_const

/-- `PaperLib.ProbabilityTheory.randCoeffCount A U r` is measurable whenever `A` and `U r` are
measurable. -/
@[fun_prop]
theorem measurable_randCoeffCount {A : Ω → ℝ} {U : ℕ → Ω → ℝ} {r : ℕ}
    (hA : Measurable A) (hU : Measurable (U r)) :
    Measurable (randCoeffCount A U r) :=
  measurable_randCoeffCount_pair.comp (hU.prodMk hA)

/-- `PaperLib.ProbabilityTheory.randCoeffCount A U r` is almost everywhere measurable whenever `A`
and `U r` are almost everywhere measurable. -/
@[fun_prop]
theorem aemeasurable_randCoeffCount {μ : Measure Ω} {A : Ω → ℝ} {U : ℕ → Ω → ℝ} {r : ℕ}
    (hA : AEMeasurable A μ) (hU : AEMeasurable (U r) μ) :
    AEMeasurable (randCoeffCount A U r) μ :=
  measurable_randCoeffCount_pair.comp_aemeasurable (hU.prodMk hA)

/-- `PaperLib.ProbabilityTheory.randCoeffThin A X U` is measurable whenever `A`, `X`, and every
`U r` are measurable. -/
@[fun_prop]
theorem measurable_randCoeffThin {A : Ω → ℝ} {X : Ω → ℕ} {U : ℕ → Ω → ℝ}
    (hA : Measurable A) (hX : Measurable X) (hU : ∀ r, Measurable (U r)) :
    Measurable (randCoeffThin A X U) :=
  measurable_countSum hX fun r ↦ measurable_randCoeffCount hA (hU r)

/-- `PaperLib.ProbabilityTheory.randCoeffThin A X U` is almost everywhere measurable whenever `A`,
`X`, and every `U r` are almost everywhere measurable. -/
@[fun_prop]
theorem aemeasurable_randCoeffThin {μ : Measure Ω} {A : Ω → ℝ} {X : Ω → ℕ} {U : ℕ → Ω → ℝ}
    (hA : AEMeasurable A μ) (hX : AEMeasurable X μ) (hU : ∀ r, AEMeasurable (U r) μ) :
    AEMeasurable (randCoeffThin A X U) μ :=
  aemeasurable_countSum hX fun r ↦ aemeasurable_randCoeffCount hA (hU r)

variable {μ : Measure Ω}

/-- **Integrability of random-coefficient thinning.** If $X \in L^1(\mu)$, then
`randCoeffThin A X U` is integrable. -/
@[fun_prop]
theorem integrable_randCoeffThin {A : Ω → ℝ} {X : Ω → ℕ} {U : ℕ → Ω → ℝ}
    (hA : AEMeasurable A μ) (hX : AEMeasurable X μ) (hU : ∀ r, AEMeasurable (U r) μ)
    (hX1 : Integrable (fun ω ↦ (X ω : ℝ)) μ) :
    Integrable (fun ω ↦ (randCoeffThin A X U ω : ℝ)) μ := by
  refine hX1.mono (aemeasurable_natCast (aemeasurable_randCoeffThin hA hX hU)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast randCoeffThin_le A X U ω

/-- **Second-moment closure for random-coefficient thinning.** If $X \in L^2(\mu)$, then
`randCoeffThin A X U` belongs to $L^2(\mu)$. -/
theorem memLp_two_randCoeffThin {A : Ω → ℝ} {X : Ω → ℕ} {U : ℕ → Ω → ℝ}
    (hA : AEMeasurable A μ) (hX : AEMeasurable X μ) (hU : ∀ r, AEMeasurable (U r) μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) :
    MemLp (fun ω ↦ (randCoeffThin A X U ω : ℝ)) 2 μ := by
  refine hX2.of_le (aemeasurable_natCast (aemeasurable_randCoeffThin hA hX hU)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast randCoeffThin_le A X U ω

private lemma memLp_two_of_ae_Icc_zero_one [IsProbabilityMeasure μ] {A : Ω → ℝ}
    (hA : AEMeasurable A μ) (hA_mem : ∀ᵐ ω ∂μ, A ω ∈ Set.Icc (0 : ℝ) 1) :
    MemLp A 2 μ := by
  refine MemLp.of_bound hA.aestronglyMeasurable 1 ?_
  filter_upwards [hA_mem] with ω hω
  rw [Real.norm_of_nonneg hω.1]
  exact hω.2

private lemma hasLaw_lt_bernoulli_uniform (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    HasLaw (fun u : ℝ ↦ if u < a then (1 : ℕ) else 0) Ber((1 : ℕ), 0, ⟨a, ha⟩)
      (TauCeti.Probability.uniformMeasure 0 1) := by
  classical
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  have hm : Measurable (fun u : ℝ ↦ if u < a then (1 : ℕ) else 0) :=
    Measurable.ite (measurableSet_Iio (a := a)) measurable_const measurable_const
  refine ⟨hm.aemeasurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, bernoulliMeasure_apply ⟨a, ha⟩ hs]
  have hIio : TauCeti.Probability.uniformMeasure 0 1 (Iio a) = ENNReal.ofReal a := by
    rw [TauCeti.Probability.uniformMeasure_Iio zero_lt_one ha.2]
    simp
  have hIci : TauCeti.Probability.uniformMeasure 0 1 (Iio a)ᶜ = ENNReal.ofReal (1 - a) := by
    rw [measure_compl measurableSet_Iio (measure_ne_top _ _), measure_univ, hIio,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ha.1]
  have hpre : (fun u : ℝ ↦ if u < a then (1 : ℕ) else 0) ⁻¹' s =
      (if (1 : ℕ) ∈ s then Iio a else ∅) ∪ (if (0 : ℕ) ∈ s then (Iio a)ᶜ else ∅) := by
    ext u
    by_cases h : u < a
    · by_cases h1 : (1 : ℕ) ∈ s <;> by_cases h0 : (0 : ℕ) ∈ s <;> simp [h, h1, h0]
    · have hle : a ≤ u := not_lt.mp h
      by_cases h1 : (1 : ℕ) ∈ s <;> by_cases h0 : (0 : ℕ) ∈ s <;> simp [h, hle, h1, h0]
  rw [hpre]
  by_cases h1 : (1 : ℕ) ∈ s <;> by_cases h0 : (0 : ℕ) ∈ s
  · simp [h1, h0, measure_univ]
  · simp only [h1, h0, ↓reduceIte, union_empty, hIio]
    rw [ENNReal.ofReal_eq_coe_nnreal ha.1]; rfl
  · simp only [h1, h0, ↓reduceIte, empty_union, hIci]
    have hp : ((unitInterval.symm ⟨a, ha⟩ : unitInterval) : ℝ) = 1 - a :=
      unitInterval.coe_symm_eq ⟨a, ha⟩
    rw [← hp, ENNReal.ofReal_eq_coe_nnreal (unitInterval.symm ⟨a, ha⟩).2.1]; rfl
  · simp [h1, h0]

private lemma integral_randCoeff_fixed (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (x : ℕ) :
    ∫ u : ℕ → ℝ,
        (countSum (fun _ ↦ x) (fun r u' ↦ if u' r < a then (1 : ℕ) else 0) u : ℝ)
        ∂Measure.infinitePi (fun _ ↦ TauCeti.Probability.uniformMeasure 0 1) =
      a * (x : ℝ) := by
  let ν₀ := TauCeti.Probability.uniformMeasure 0 1
  have _ : IsProbabilityMeasure ν₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  let νU : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν₀)
  let Z : ℕ → (ℕ → ℝ) → ℕ := fun r u ↦ if u r < a then 1 else 0
  have hZ : ∀ r, HasLaw (Z r) Ber((1 : ℕ), 0, ⟨a, ha⟩) νU := fun r ↦ by
    simpa only [Function.comp_def, Function.eval, Z] using
      (hasLaw_lt_bernoulli_uniform a ha).comp
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν₀) r).hasLaw
  have hXZ : IndepFun (fun _ : ℕ → ℝ ↦ x) (fun u r ↦ Z r u) νU :=
    indepFun_const_left x (fun u r ↦ Z r u)
  rw [integral_countSum_bernoulli aemeasurable_const hZ hXZ (integrable_const _),
    integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma integral_sq_randCoeff_fixed (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (x : ℕ) :
    ∫ u : ℕ → ℝ,
        (countSum (fun _ ↦ x) (fun r u' ↦ if u' r < a then (1 : ℕ) else 0) u : ℝ) ^ 2
        ∂Measure.infinitePi (fun _ ↦ TauCeti.Probability.uniformMeasure 0 1) =
      a * (1 - a) * (x : ℝ) + a ^ 2 * (x : ℝ) ^ 2 := by
  let ν₀ := TauCeti.Probability.uniformMeasure 0 1
  have _ : IsProbabilityMeasure ν₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  let νU : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν₀)
  let Z : ℕ → (ℕ → ℝ) → ℕ := fun r u ↦ if u r < a then 1 else 0
  have hZ : ∀ r, HasLaw (Z r) Ber((1 : ℕ), 0, ⟨a, ha⟩) νU := fun r ↦ by
    simpa only [Function.comp_def, Function.eval, Z] using
      (hasLaw_lt_bernoulli_uniform a ha).comp
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν₀) r).hasLaw
  have hZi : iIndepFun Z νU :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν₀)).comp
      (fun _ u ↦ if u < a then (1 : ℕ) else 0)
      (fun _ ↦ Measurable.ite (measurableSet_Iio (a := a)) measurable_const measurable_const)
  have hXZ : IndepFun (fun _ : ℕ → ℝ ↦ x) (fun u r ↦ Z r u) νU :=
    indepFun_const_left x (fun u r ↦ Z r u)
  have hS2 : MemLp (fun u ↦ (countSum (fun _ ↦ x) Z u : ℝ)) 2 νU :=
    memLp_two_countSum_bernoulli aemeasurable_const hZ (memLp_const _)
  have hvar := variance_countSum_bernoulli aemeasurable_const hZ hXZ hZi (memLp_const _)
  have hmean := integral_randCoeff_fixed a ha x
  have hvc : Var[fun _ : ℕ → ℝ ↦ (x : ℝ); νU] = 0 := by
    rw [variance_eq_sub (memLp_const _)]
    simp [Pi.pow_apply]
  rw [variance_eq_sub hS2, hvc] at hvar
  simp only [Pi.pow_apply, mul_zero, add_zero, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hvar
  change ∫ u, (countSum (fun _ ↦ x) Z u : ℝ) ^ 2 ∂νU -
      (∫ u, (countSum (fun _ ↦ x) Z u : ℝ) ∂νU) ^ 2 = a * (1 - a) * (x : ℝ) at hvar
  change ∫ u, (countSum (fun _ ↦ x) Z u : ℝ) ∂νU = a * (x : ℝ) at hmean
  rw [hmean] at hvar
  change ∫ u, (countSum (fun _ ↦ x) Z u : ℝ) ^ 2 ∂νU = _
  linarith

private def randCoeffKernel (p : (ℝ × ℕ) × (ℕ → ℝ)) : ℝ :=
  (countSum (fun _ ↦ p.1.2) (fun r u' ↦ if u' r < p.1.1 then 1 else 0) p.2 : ℝ)

private lemma measurable_randCoeffKernel : Measurable randCoeffKernel := by
  refine (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp ?_
  let ψ : ℕ × (ℝ × (ℕ → ℝ)) → ℕ :=
    fun q ↦ ∑ r ∈ Finset.range q.1, if q.2.2 r < q.2.1 then 1 else 0
  have hψ : Measurable ψ := measurable_from_prod_countable_right fun n ↦
    Finset.measurable_sum (Finset.range n) fun r _ ↦
      Measurable.ite (measurableSet_lt ((measurable_pi_apply r).comp measurable_snd) measurable_fst)
        measurable_const measurable_const
  have hcomp : (fun p : (ℝ × ℕ) × (ℕ → ℝ) ↦
      countSum (fun _ ↦ p.1.2) (fun r u' ↦ if u' r < p.1.1 then 1 else 0) p.2) =
      ψ ∘ fun p : (ℝ × ℕ) × (ℕ → ℝ) ↦ (p.1.2, (p.1.1, p.2)) := by
    funext p
    rw [countSum_apply]
    rfl
  rw [hcomp]
  exact hψ.comp ((measurable_snd.comp measurable_fst).prodMk
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

/-- **Expectation of random-coefficient thinning.**
$\mathbb{E}[A \circ X] = \mathbb{E}[A]\,\mathbb{E}[X]$. -/
theorem integral_randCoeffThin [IsProbabilityMeasure μ]
    {A : Ω → ℝ} {X : Ω → ℕ} {U : ℕ → Ω → ℝ}
    (hA : AEMeasurable A μ) (hX : AEMeasurable X μ)
    (hU : ∀ r, HasLaw (U r) (TauCeti.Probability.uniformMeasure 0 1) μ)
    (hUi : iIndepFun U μ) (hA_mem : ∀ᵐ ω ∂μ, A ω ∈ Set.Icc (0 : ℝ) 1)
    (hAX_ind : IndepFun A X μ)
    (hAXU_ind : IndepFun (fun ω ↦ (A ω, X ω)) (fun ω r ↦ U r ω) μ)
    (hX1 : Integrable (fun ω ↦ (X ω : ℝ)) μ) :
    ∫ ω, (randCoeffThin A X U ω : ℝ) ∂μ = (∫ ω, A ω ∂μ) * (∫ ω, (X ω : ℝ) ∂μ) := by
  let νU : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ ↦ TauCeti.Probability.uniformMeasure 0 1)
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  have _ : IsProbabilityMeasure (μ.map (fun ω ↦ (A ω, X ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hA.prodMk hX)).mpr inferInstance
  have hU_law : HasLaw (fun ω r ↦ U r ω) νU μ :=
    hUi.hasLaw_infinitePi hU (aemeasurable_pi_iff.2 fun r ↦ (hU r).aemeasurable)
  have hprod_law := hAXU_ind.hasLaw_prod ⟨hA.prodMk hX, rfl⟩ hU_law
  have hF_comp : randCoeffKernel ∘ (fun ω ↦ ((A ω, X ω), fun r ↦ U r ω)) =
      fun ω ↦ (randCoeffThin A X U ω : ℝ) := by
    ext ω; simp [randCoeffKernel, randCoeffThin_apply, countSum_apply, randCoeffCount_apply]
  have hS1 : Integrable (fun ω ↦ (randCoeffThin A X U ω : ℝ)) μ :=
    integrable_randCoeffThin hA hX (fun r ↦ (hU r).aemeasurable) hX1
  have hF_int : Integrable randCoeffKernel ((μ.map (fun ω ↦ (A ω, X ω))).prod νU) := by
    rw [← hprod_law.map_eq]
    exact (integrable_map_measure measurable_randCoeffKernel.aestronglyMeasurable
      hprod_law.aemeasurable).mpr (by rwa [hF_comp])
  have hAX_mem : ∀ᵐ q ∂(μ.map (fun ω ↦ (A ω, X ω))), q.1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_map_iff (hA.prodMk hX) (measurableSet_Icc.preimage measurable_fst)]
    exact hA_mem
  have hFubini : ∫ ω, (randCoeffThin A X U ω : ℝ) ∂μ =
      ∫ q : ℝ × ℕ, q.1 * (q.2 : ℝ) ∂(μ.map (fun ω ↦ (A ω, X ω))) := by
    have hint_eq := hprod_law.integral_comp measurable_randCoeffKernel.aestronglyMeasurable
    rw [hF_comp] at hint_eq
    rw [hint_eq, integral_prod randCoeffKernel hF_int]
    exact integral_congr_ae (hAX_mem.mono fun q hq ↦ integral_randCoeff_fixed q.1 hq q.2)
  have hAX_meas : Measurable (fun q : ℝ × ℕ ↦ q.1 * (q.2 : ℝ)) :=
    measurable_fst.mul ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp measurable_snd)
  have hAX_real : IndepFun A (fun ω ↦ (X ω : ℝ)) μ :=
    hAX_ind.comp measurable_id (measurable_of_countable _)
  rw [hFubini, integral_map (hA.prodMk hX) hAX_meas.aestronglyMeasurable]
  change ∫ ω, (A * fun ω' ↦ (X ω' : ℝ)) ω ∂μ = _
  exact hAX_real.integral_mul_eq_mul_integral hA.aestronglyMeasurable hX1.aestronglyMeasurable

/-- **Variance of random-coefficient thinning.** For $X \in L^2(\mu)$,
$\mathrm{Var}(A \circ X) = (\mathbb{E}[A] - \mathbb{E}[A^2])\,\mathbb{E}[X] +
\mathrm{Var}(A)\,\mathbb{E}[X^2] + (\mathbb{E}[A])^2\,\mathrm{Var}(X)$. -/
theorem variance_randCoeffThin [IsProbabilityMeasure μ]
    {A : Ω → ℝ} {X : Ω → ℕ} {U : ℕ → Ω → ℝ}
    (hA : AEMeasurable A μ) (hX : AEMeasurable X μ)
    (hU : ∀ r, HasLaw (U r) (TauCeti.Probability.uniformMeasure 0 1) μ)
    (hUi : iIndepFun U μ) (hA_mem : ∀ᵐ ω ∂μ, A ω ∈ Set.Icc (0 : ℝ) 1)
    (hAX_ind : IndepFun A X μ)
    (hAXU_ind : IndepFun (fun ω ↦ (A ω, X ω)) (fun ω r ↦ U r ω) μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) :
    Var[fun ω ↦ (randCoeffThin A X U ω : ℝ); μ] =
      ((∫ ω, A ω ∂μ) - (∫ ω, A ω ^ 2 ∂μ)) * (∫ ω, (X ω : ℝ) ∂μ) +
        Var[A; μ] * (∫ ω, (X ω : ℝ) ^ 2 ∂μ) +
        (∫ ω, A ω ∂μ) ^ 2 * Var[fun ω ↦ (X ω : ℝ); μ] := by
  let νU : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ ↦ TauCeti.Probability.uniformMeasure 0 1)
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  have _ : IsProbabilityMeasure (μ.map (fun ω ↦ (A ω, X ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hA.prodMk hX)).mpr inferInstance
  have hU_law : HasLaw (fun ω r ↦ U r ω) νU μ :=
    hUi.hasLaw_infinitePi hU (aemeasurable_pi_iff.2 fun r ↦ (hU r).aemeasurable)
  have hprod_law := hAXU_ind.hasLaw_prod ⟨hA.prodMk hX, rfl⟩ hU_law
  let F2 : (ℝ × ℕ) × (ℕ → ℝ) → ℝ := fun p ↦ randCoeffKernel p ^ 2
  have hF2_meas : Measurable F2 := measurable_randCoeffKernel.pow_const 2
  have hF2_comp : F2 ∘ (fun ω ↦ ((A ω, X ω), fun r ↦ U r ω)) =
      fun ω ↦ (randCoeffThin A X U ω : ℝ) ^ 2 := by
    ext ω; simp [F2, randCoeffKernel, randCoeffThin_apply, countSum_apply, randCoeffCount_apply]
  have hS2 : MemLp (fun ω ↦ (randCoeffThin A X U ω : ℝ)) 2 μ :=
    memLp_two_randCoeffThin hA hX (fun r ↦ (hU r).aemeasurable) hX2
  have hF2_int : Integrable F2 ((μ.map (fun ω ↦ (A ω, X ω))).prod νU) := by
    rw [← hprod_law.map_eq]
    refine (integrable_map_measure hF2_meas.aestronglyMeasurable hprod_law.aemeasurable).mpr ?_
    rw [hF2_comp]
    simpa only [Pi.pow_apply] using hS2.integrable_sq
  have hAX_mem : ∀ᵐ q ∂(μ.map (fun ω ↦ (A ω, X ω))), q.1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_map_iff (hA.prodMk hX) (measurableSet_Icc.preimage measurable_fst)]
    exact hA_mem
  have hFubini : ∫ ω, (randCoeffThin A X U ω : ℝ) ^ 2 ∂μ =
      ∫ q : ℝ × ℕ, (q.1 * (1 - q.1) * (q.2 : ℝ) + q.1 ^ 2 * (q.2 : ℝ) ^ 2)
        ∂(μ.map (fun ω ↦ (A ω, X ω))) := by
    have hint_eq := hprod_law.integral_comp hF2_meas.aestronglyMeasurable
    rw [hF2_comp] at hint_eq
    rw [hint_eq, integral_prod F2 hF2_int]
    exact integral_congr_ae (hAX_mem.mono fun q hq ↦ integral_sq_randCoeff_fixed q.1 hq q.2)
  have hAX_meas : Measurable
      (fun q : ℝ × ℕ ↦ q.1 * (1 - q.1) * (q.2 : ℝ) + q.1 ^ 2 * (q.2 : ℝ) ^ 2) :=
    ((measurable_fst.mul (measurable_const.sub measurable_fst)).mul
      ((measurable_of_countable _).comp measurable_snd)).add
      ((measurable_fst.pow_const 2).mul
        ((measurable_of_countable fun n : ℕ ↦ (n : ℝ) ^ 2).comp measurable_snd))
  have hA2 := memLp_two_of_ae_Icc_zero_one hA hA_mem
  have hA1 : Integrable A μ := hA2.integrable one_le_two
  have hX1 : Integrable (fun ω ↦ (X ω : ℝ)) μ := hX2.integrable one_le_two
  have hA1A : Integrable (fun ω ↦ A ω * (1 - A ω)) μ := by
    have heq : (fun ω ↦ A ω * (1 - A ω)) = fun ω ↦ A ω - A ω ^ 2 := funext fun ω ↦ by ring
    rw [heq]; exact hA1.sub hA2.integrable_sq
  have hA1A_X : IndepFun (fun ω ↦ A ω * (1 - A ω)) (fun ω ↦ (X ω : ℝ)) μ :=
    hAX_ind.comp (measurable_id.mul (measurable_const.sub measurable_id))
      (measurable_of_countable _)
  have hAsq_Xsq : IndepFun (fun ω ↦ A ω ^ 2) (fun ω ↦ (X ω : ℝ) ^ 2) μ :=
    hAX_ind.comp (measurable_id.pow_const 2) (measurable_of_countable fun n : ℕ ↦ (n : ℝ) ^ 2)
  have hEsq : ∫ ω, (randCoeffThin A X U ω : ℝ) ^ 2 ∂μ =
      ((∫ ω, A ω ∂μ) - (∫ ω, A ω ^ 2 ∂μ)) * (∫ ω, (X ω : ℝ) ∂μ) +
        (∫ ω, A ω ^ 2 ∂μ) * (∫ ω, (X ω : ℝ) ^ 2 ∂μ) := by
    rw [hFubini, integral_map (hA.prodMk hX) hAX_meas.aestronglyMeasurable]
    change ∫ ω, ((fun ω' ↦ A ω' * (1 - A ω')) * fun ω' ↦ (X ω' : ℝ)) ω +
        ((fun ω' ↦ A ω' ^ 2) * fun ω' ↦ (X ω' : ℝ) ^ 2) ω ∂μ = _
    rw [integral_add (hA1A_X.integrable_mul hA1A hX1)
        (hAsq_Xsq.integrable_mul hA2.integrable_sq hX2.integrable_sq),
      hA1A_X.integral_mul_eq_mul_integral hA1A.aestronglyMeasurable hX1.aestronglyMeasurable,
      hAsq_Xsq.integral_mul_eq_mul_integral
        hA2.integrable_sq.aestronglyMeasurable hX2.integrable_sq.aestronglyMeasurable]
    have hsub : ∫ ω, A ω * (1 - A ω) ∂μ = (∫ ω, A ω ∂μ) - (∫ ω, A ω ^ 2 ∂μ) := by
      have heq : (fun ω ↦ A ω * (1 - A ω)) = fun ω ↦ A ω - A ω ^ 2 := funext fun ω ↦ by ring
      rw [heq, integral_sub hA1 hA2.integrable_sq]
    rw [hsub]
  rw [variance_eq_sub hS2, variance_eq_sub hA2, variance_eq_sub hX2]
  simp only [Pi.pow_apply]
  rw [hEsq, integral_randCoeffThin hA hX hU hUi hA_mem hAX_ind hAXU_ind hX1]
  ring

private def randCoeffCovKernel (p : (ℝ × ℕ × ℝ) × (ℕ → ℝ)) : ℝ :=
  p.1.2.2 * randCoeffKernel ((p.1.1, p.1.2.1), p.2)

private lemma measurable_randCoeffCovKernel : Measurable randCoeffCovKernel := by
  have hproj : Measurable (fun p : (ℝ × ℕ × ℝ) × (ℕ → ℝ) ↦ ((p.1.1, p.1.2.1), p.2)) :=
    ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
  exact (measurable_snd.comp (measurable_snd.comp measurable_fst)).mul
    (measurable_randCoeffKernel.comp hproj)

/-- **Covariance with an external variable (right argument) for random-coefficient thinning.** -/
theorem covariance_randCoeffThin_right [IsProbabilityMeasure μ]
    {A : Ω → ℝ} {X : Ω → ℕ} {U : ℕ → Ω → ℝ} {W : Ω → ℝ}
    (hA : AEMeasurable A μ) (hX : AEMeasurable X μ) (hW : AEMeasurable W μ)
    (hU : ∀ r, HasLaw (U r) (TauCeti.Probability.uniformMeasure 0 1) μ)
    (hUi : iIndepFun U μ) (hA_mem : ∀ᵐ ω ∂μ, A ω ∈ Set.Icc (0 : ℝ) 1)
    (hA_XW : IndepFun A (fun ω ↦ (X ω, W ω)) μ)
    (hAXW_U : IndepFun (fun ω ↦ (A ω, X ω, W ω)) (fun ω r ↦ U r ω) μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) (hW2 : MemLp W 2 μ) :
    cov[W, fun ω ↦ (randCoeffThin A X U ω : ℝ); μ] =
      (∫ ω, A ω ∂μ) * cov[W, fun ω ↦ (X ω : ℝ); μ] := by
  let νU : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ ↦ TauCeti.Probability.uniformMeasure 0 1)
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  have _ : IsProbabilityMeasure (μ.map (fun ω ↦ (A ω, X ω, W ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hA.prodMk (hX.prodMk hW))).mpr inferInstance
  have hU_law : HasLaw (fun ω r ↦ U r ω) νU μ :=
    hUi.hasLaw_infinitePi hU (aemeasurable_pi_iff.2 fun r ↦ (hU r).aemeasurable)
  have hprod_law := hAXW_U.hasLaw_prod ⟨hA.prodMk (hX.prodMk hW), rfl⟩ hU_law
  have hG_comp : randCoeffCovKernel ∘ (fun ω ↦ ((A ω, X ω, W ω), fun r ↦ U r ω)) =
      fun ω ↦ W ω * (randCoeffThin A X U ω : ℝ) := by
    ext ω
    simp [randCoeffCovKernel, randCoeffKernel, randCoeffThin_apply, countSum_apply,
      randCoeffCount_apply]
  have hS2 : MemLp (fun ω ↦ (randCoeffThin A X U ω : ℝ)) 2 μ :=
    memLp_two_randCoeffThin hA hX (fun r ↦ (hU r).aemeasurable) hX2
  have hWS_int : Integrable (fun ω ↦ W ω * (randCoeffThin A X U ω : ℝ)) μ :=
    hW2.integrable_mul hS2
  have hG_int : Integrable randCoeffCovKernel ((μ.map (fun ω ↦ (A ω, X ω, W ω))).prod νU) := by
    rw [← hprod_law.map_eq]
    exact (integrable_map_measure measurable_randCoeffCovKernel.aestronglyMeasurable
      hprod_law.aemeasurable).mpr (by rwa [hG_comp])
  have hAXW_mem : ∀ᵐ q ∂(μ.map (fun ω ↦ (A ω, X ω, W ω))), q.1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_map_iff (hA.prodMk (hX.prodMk hW)) (measurableSet_Icc.preimage measurable_fst)]
    exact hA_mem
  have hFubini : ∫ ω, W ω * (randCoeffThin A X U ω : ℝ) ∂μ =
      ∫ q : ℝ × ℕ × ℝ, q.1 * (q.2.2 * (q.2.1 : ℝ)) ∂(μ.map (fun ω ↦ (A ω, X ω, W ω))) := by
    have hint_eq := hprod_law.integral_comp measurable_randCoeffCovKernel.aestronglyMeasurable
    rw [hG_comp] at hint_eq
    rw [hint_eq, integral_prod randCoeffCovKernel hG_int]
    refine integral_congr_ae (hAXW_mem.mono fun q hq ↦ ?_)
    change ∫ u : ℕ → ℝ, q.2.2 *
        (countSum (fun _ ↦ q.2.1) (fun r u' ↦ if u' r < q.1 then 1 else 0) u : ℝ) ∂νU =
      q.1 * (q.2.2 * (q.2.1 : ℝ))
    rw [integral_const_mul, integral_randCoeff_fixed q.1 hq q.2.1]
    ring
  have hAXW_meas : Measurable (fun q : ℝ × ℕ × ℝ ↦ q.1 * (q.2.2 * (q.2.1 : ℝ))) :=
    measurable_fst.mul
      ((measurable_snd.comp measurable_snd).mul
        ((measurable_of_countable _).comp (measurable_fst.comp measurable_snd)))
  have hA_WX : IndepFun A (fun ω ↦ W ω * (X ω : ℝ)) μ :=
    hA_XW.comp measurable_id (measurable_snd.mul ((measurable_of_countable _).comp measurable_fst))
  have hWX_int : Integrable (fun ω ↦ W ω * (X ω : ℝ)) μ := hW2.integrable_mul hX2
  have hEprod : ∫ ω, W ω * (randCoeffThin A X U ω : ℝ) ∂μ =
      (∫ ω, A ω ∂μ) * (∫ ω, W ω * (X ω : ℝ) ∂μ) := by
    rw [hFubini, integral_map (hA.prodMk (hX.prodMk hW)) hAXW_meas.aestronglyMeasurable]
    change ∫ ω, (A * fun ω' ↦ W ω' * (X ω' : ℝ)) ω ∂μ = _
    exact hA_WX.integral_mul_eq_mul_integral hA.aestronglyMeasurable hWX_int.aestronglyMeasurable
  have hAX_ind : IndepFun A X μ := hA_XW.comp measurable_id measurable_fst
  have hAXU_ind : IndepFun (fun ω ↦ (A ω, X ω)) (fun ω r ↦ U r ω) μ :=
    hAXW_U.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) measurable_id
  rw [covariance_eq_sub_of_memLp hW2 hS2, covariance_eq_sub_of_memLp hW2 hX2, hEprod,
    integral_randCoeffThin hA hX hU hUi hA_mem hAX_ind hAXU_ind (hX2.integrable one_le_two)]
  ring

/-- **Covariance with an external variable (left argument) for random-coefficient thinning.** -/
theorem covariance_randCoeffThin_left [IsProbabilityMeasure μ]
    {A : Ω → ℝ} {X : Ω → ℕ} {U : ℕ → Ω → ℝ} {W : Ω → ℝ}
    (hA : AEMeasurable A μ) (hX : AEMeasurable X μ) (hW : AEMeasurable W μ)
    (hU : ∀ r, HasLaw (U r) (TauCeti.Probability.uniformMeasure 0 1) μ)
    (hUi : iIndepFun U μ) (hA_mem : ∀ᵐ ω ∂μ, A ω ∈ Set.Icc (0 : ℝ) 1)
    (hA_XW : IndepFun A (fun ω ↦ (X ω, W ω)) μ)
    (hAXW_U : IndepFun (fun ω ↦ (A ω, X ω, W ω)) (fun ω r ↦ U r ω) μ)
    (hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ) (hW2 : MemLp W 2 μ) :
    cov[fun ω ↦ (randCoeffThin A X U ω : ℝ), W; μ] =
      (∫ ω, A ω ∂μ) * cov[fun ω ↦ (X ω : ℝ), W; μ] := by
  rw [covariance_comm, covariance_comm (fun ω ↦ (X ω : ℝ)) W]
  exact covariance_randCoeffThin_right hA hX hW hU hUi hA_mem hA_XW hAXW_U hX2 hW2

end RandomCoefficientThinning

/-! ### 2. Joint intended-domain witness on `Measure.infinitePi` -/

section Witness

private lemma hasLaw_mod5_eval (ν : Measure ℝ) [IsProbabilityMeasure ν] (j r : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω (5 * r + j)) ν (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  simpa only [Function.eval] using
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) (5 * r + j)).hasLaw

private lemma iIndepFun_mod5_eval (ν : Measure ℝ) [IsProbabilityMeasure ν] (j : ℕ) :
    iIndepFun (fun r (ω : ℕ → ℝ) ↦ ω (5 * r + j)) (Measure.infinitePi fun _ : ℕ ↦ ν) :=
  (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν)).precomp
    (fun r₁ r₂ h ↦ by omega)

-- Joint intended-domain non-vacuity witness on
-- `Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1)`: explicit coordinate projections inhabit
-- binomial thinning, Pegram mixing, generalized binomial thinning, and random-coefficient thinning
-- simultaneously with strictly positive expectations and variances.
example :
    let ν₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν₀
    ∃ (X Y B : (ℕ → ℝ) → ℕ) (A : (ℕ → ℝ) → ℝ)
      (Z₁ Z₂ : ℕ → (ℕ → ℝ) → ℕ) (U : ℕ → (ℕ → ℝ) → ℝ)
      (α θ : unitInterval),
      IsProbabilityMeasure μ ∧
      HasLaw B Ber((1 : ℕ), 0, α) μ ∧
      (∀ r, HasLaw (Z₁ r) Ber((1 : ℕ), 0, genBinomProbLow α θ) μ) ∧ iIndepFun Z₁ μ ∧
      (∀ r, HasLaw (Z₂ r) Ber((1 : ℕ), 0, genBinomProbHigh α θ) μ) ∧ iIndepFun Z₂ μ ∧
      (∀ r, HasLaw (U r) ν₀ μ) ∧ iIndepFun U μ ∧
      IndepFun B (fun ω ↦ (X ω, Y ω)) μ ∧
      IndepFun X (fun ω ↦ (B ω, (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω))) μ ∧
      IndepFun B (fun ω ↦ (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω)) μ ∧
      (∀ᵐ ω ∂μ, A ω ∈ Set.Icc (0 : ℝ) 1) ∧
      IndepFun A X μ ∧
      IndepFun (fun ω ↦ (A ω, X ω)) (fun ω r ↦ U r ω) μ ∧
      0 < ∫ ω, (countSum X Z₁ ω : ℝ) ∂μ ∧
      0 < Var[fun ω ↦ (countSum X Z₁ ω : ℝ); μ] ∧
      0 < Var[fun ω ↦ (pegramMix B X Y ω : ℝ); μ] ∧
      0 < Var[fun ω ↦ (genBinomThin X B Z₁ Z₂ ω : ℝ); μ] ∧
      0 < Var[fun ω ↦ (randCoeffThin A X U ω : ℝ); μ] := by
  intro ν₀ μ
  have _ : IsProbabilityMeasure ν₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  let α : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let θ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let indHalf : ℝ → ℕ := fun u ↦ if u < (1 / 2 : ℝ) then 1 else 0
  have hindHalf_m : Measurable indHalf :=
    Measurable.ite (measurableSet_Iio (a := (1 / 2 : ℝ))) measurable_const measurable_const
  let X : (ℕ → ℝ) → ℕ := fun ω ↦ indHalf (ω 0)
  let Y : (ℕ → ℝ) → ℕ := fun ω ↦ indHalf (ω 5)
  let B : (ℕ → ℝ) → ℕ := fun ω ↦ indHalf (ω 1)
  let A : (ℕ → ℝ) → ℝ := fun ω ↦ if ω 2 < (1 / 2 : ℝ) then (1 / 2 : ℝ) else (1 / 4 : ℝ)
  let Z₁ : ℕ → (ℕ → ℝ) → ℕ :=
    fun r ω ↦ if ω (5 * r + 3) < (genBinomProbLow α θ : ℝ) then 1 else 0
  let Z₂ : ℕ → (ℕ → ℝ) → ℕ :=
    fun r ω ↦ if ω (5 * r + 4) < (genBinomProbHigh α θ : ℝ) then 1 else 0
  let U : ℕ → (ℕ → ℝ) → ℝ := fun r ω ↦ ω (5 * (r + 1) + 2)
  have hX_law : HasLaw X Ber((1 : ℕ), 0, α) μ := by
    simpa only [Function.comp_def, X, indHalf] using
      (hasLaw_lt_bernoulli_uniform (1 / 2) ⟨by norm_num, by norm_num⟩).comp
        (hasLaw_mod5_eval ν₀ 0 0)
  have hY_law : HasLaw Y Ber((1 : ℕ), 0, α) μ := by
    simpa only [Function.comp_def, Y, indHalf] using
      (hasLaw_lt_bernoulli_uniform (1 / 2) ⟨by norm_num, by norm_num⟩).comp
        (hasLaw_mod5_eval ν₀ 0 1)
  have hB_law : HasLaw B Ber((1 : ℕ), 0, α) μ := by
    simpa only [Function.comp_def, B, indHalf] using
      (hasLaw_lt_bernoulli_uniform (1 / 2) ⟨by norm_num, by norm_num⟩).comp
        (hasLaw_mod5_eval ν₀ 1 0)
  have hZ₁_law : ∀ r, HasLaw (Z₁ r) Ber((1 : ℕ), 0, genBinomProbLow α θ) μ := fun r ↦ by
    simpa only [Function.comp_def, Z₁] using
      (hasLaw_lt_bernoulli_uniform (genBinomProbLow α θ : ℝ) (genBinomProbLow α θ).2).comp
        (hasLaw_mod5_eval ν₀ 3 r)
  have hZ₂_law : ∀ r, HasLaw (Z₂ r) Ber((1 : ℕ), 0, genBinomProbHigh α θ) μ := fun r ↦ by
    simpa only [Function.comp_def, Z₂] using
      (hasLaw_lt_bernoulli_uniform (genBinomProbHigh α θ : ℝ) (genBinomProbHigh α θ).2).comp
        (hasLaw_mod5_eval ν₀ 4 r)
  have hZ₁i : iIndepFun Z₁ μ :=
    (iIndepFun_mod5_eval ν₀ 3).comp _ fun _ ↦
      Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hZ₂i : iIndepFun Z₂ μ :=
    (iIndepFun_mod5_eval ν₀ 4).comp _ fun _ ↦
      Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hU_law : ∀ r, HasLaw (U r) ν₀ μ := fun r ↦ hasLaw_mod5_eval ν₀ 2 (r + 1)
  have hUi : iIndepFun U μ :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν₀)).precomp
      (fun r₁ r₂ h ↦ by omega)
  have hBXY : IndepFun B (fun ω ↦ (X ω, Y ω)) μ := by
    have hdisj : Disjoint ({1} : Set ℕ) {0, 5} := by simp
    have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ ν₀) hdisj
    exact hind.comp (hindHalf_m.comp (measurable_pi_apply ⟨1, rfl⟩))
      ((hindHalf_m.comp (measurable_pi_apply ⟨0, by simp⟩)).prodMk
        (hindHalf_m.comp (measurable_pi_apply ⟨5, by simp⟩)))
  have hindLow_m : Measurable (fun u : ℝ ↦ if u < (genBinomProbLow α θ : ℝ) then (1 : ℕ) else 0) :=
    Measurable.ite (measurableSet_Iio (a := (genBinomProbLow α θ : ℝ)))
      measurable_const measurable_const
  have hindHigh_m :
      Measurable (fun u : ℝ ↦ if u < (genBinomProbHigh α θ : ℝ) then (1 : ℕ) else 0) :=
    Measurable.ite (measurableSet_Iio (a := (genBinomProbHigh α θ : ℝ)))
      measurable_const measurable_const
  have hX_BZ : IndepFun X (fun ω ↦ (B ω, (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω))) μ := by
    have hdisj : Disjoint ({0} : Set ℕ) {k : ℕ | k % 5 = 1 ∨ k % 5 = 3 ∨ k % 5 = 4} := by simp
    have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ ν₀) hdisj
    have h1 : 1 ∈ ({k : ℕ | k % 5 = 1 ∨ k % 5 = 3 ∨ k % 5 = 4} : Set ℕ) := by simp
    have h3 (r : ℕ) : 5 * r + 3 ∈ ({k : ℕ | k % 5 = 1 ∨ k % 5 = 3 ∨ k % 5 = 4} : Set ℕ) := by
      simp [Nat.add_mod]
    have h4 (r : ℕ) : 5 * r + 4 ∈ ({k : ℕ | k % 5 = 1 ∨ k % 5 = 3 ∨ k % 5 = 4} : Set ℕ) := by
      simp [Nat.add_mod]
    exact hind.comp (hindHalf_m.comp (measurable_pi_apply ⟨0, rfl⟩))
        ((hindHalf_m.comp (measurable_pi_apply ⟨1, h1⟩)).prodMk
          ((Measurable.of_eval fun r ↦
            hindLow_m.comp (measurable_pi_apply ⟨5 * r + 3, h3 r⟩)).prodMk
          (Measurable.of_eval fun r ↦
            hindHigh_m.comp (measurable_pi_apply ⟨5 * r + 4, h4 r⟩))))
  have hB_Z : IndepFun B (fun ω ↦ (fun r ↦ Z₁ r ω, fun r ↦ Z₂ r ω)) μ := by
    have hdisj : Disjoint ({1} : Set ℕ) {k : ℕ | k % 5 = 3 ∨ k % 5 = 4} := by simp
    have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ ν₀) hdisj
    have h3 (r : ℕ) : 5 * r + 3 ∈ ({k : ℕ | k % 5 = 3 ∨ k % 5 = 4} : Set ℕ) := by
      simp [Nat.add_mod]
    have h4 (r : ℕ) : 5 * r + 4 ∈ ({k : ℕ | k % 5 = 3 ∨ k % 5 = 4} : Set ℕ) := by
      simp [Nat.add_mod]
    exact hind.comp (hindHalf_m.comp (measurable_pi_apply ⟨1, rfl⟩))
      ((Measurable.of_eval fun r ↦ hindLow_m.comp (measurable_pi_apply ⟨5 * r + 3, h3 r⟩)).prodMk
        (Measurable.of_eval fun r ↦ hindHigh_m.comp (measurable_pi_apply ⟨5 * r + 4, h4 r⟩)))
  have hA_m : Measurable A :=
    Measurable.ite (measurableSet_lt (measurable_pi_apply 2) measurable_const)
      measurable_const measurable_const
  have hA_mem : ∀ᵐ ω ∂μ, A ω ∈ Set.Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun ω ↦ by
      change (if ω 2 < 1 / 2 then (1 / 2 : ℝ) else 1 / 4) ∈ Set.Icc 0 1
      split_ifs <;> constructor <;> norm_num
  have hAX_ind : IndepFun A X μ := by
    have hdisj : Disjoint ({2} : Set ℕ) {0} := by simp
    have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ ν₀) hdisj
    exact hind.comp
      (Measurable.ite (measurableSet_lt (measurable_pi_apply ⟨2, rfl⟩) measurable_const)
        measurable_const measurable_const)
      (hindHalf_m.comp (measurable_pi_apply ⟨0, rfl⟩))
  have hAXU_ind : IndepFun (fun ω ↦ (A ω, X ω)) (fun ω r ↦ U r ω) μ := by
    have hdisj : Disjoint ({0, 2} : Set ℕ) {k : ℕ | 7 ≤ k} := by
      rw [Set.disjoint_left]
      intro k hk h7
      simp only [mem_insert_iff, mem_singleton_iff] at hk
      simp only [Set.mem_ofPred_eq] at h7
      omega
    have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ ν₀) hdisj
    have h7 (r : ℕ) : 5 * (r + 1) + 2 ∈ ({k : ℕ | 7 ≤ k} : Set ℕ) := by
      simp only [Set.mem_ofPred_eq]; omega
    exact hind.comp
      ((Measurable.ite (measurableSet_lt (measurable_pi_apply ⟨2, by simp⟩) measurable_const)
        measurable_const measurable_const).prodMk
        (hindHalf_m.comp (measurable_pi_apply ⟨0, by simp⟩)))
      (Measurable.of_eval fun r ↦ measurable_pi_apply ⟨5 * (r + 1) + 2, h7 r⟩)
  have hX2 : MemLp (fun ω ↦ (X ω : ℝ)) 2 μ := memLp_two_of_hasLaw_bernoulli hX_law
  have hY2 : MemLp (fun ω ↦ (Y ω : ℝ)) 2 μ := memLp_two_of_hasLaw_bernoulli hY_law
  have hX_mean : ∫ ω, (X ω : ℝ) ∂μ = 1 / 2 := integral_of_hasLaw_bernoulli hX_law
  have hX_var : Var[fun ω ↦ (X ω : ℝ); μ] = 1 / 4 := by
    rw [variance_of_hasLaw_bernoulli hX_law]; change (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4; norm_num
  have hY_var : Var[fun ω ↦ (Y ω : ℝ); μ] = 1 / 4 := by
    rw [variance_of_hasLaw_bernoulli hY_law]; change (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4; norm_num
  have hXZ₁ : IndepFun X (fun ω r ↦ Z₁ r ω) μ :=
    hX_BZ.comp measurable_id (measurable_fst.comp measurable_snd)
  have hS₁_mean : 0 < ∫ ω, (countSum X Z₁ ω : ℝ) ∂μ := by
    rw [integral_countSum_bernoulli hX_law.aemeasurable hZ₁_law hXZ₁ (hX2.integrable one_le_two),
      coe_genBinomProbLow, hX_mean]
    change (0 : ℝ) < 1 / 2 * (1 - 1 / 2) * (1 / 2); norm_num
  have hS₁_var : 0 < Var[fun ω ↦ (countSum X Z₁ ω : ℝ); μ] := by
    rw [variance_countSum_bernoulli hX_law.aemeasurable hZ₁_law hXZ₁ hZ₁i hX2,
      coe_genBinomProbLow, hX_mean, hX_var]
    change (0 : ℝ) < (1 / 2 * (1 - 1 / 2)) * (1 - 1 / 2 * (1 - 1 / 2)) * (1 / 2) +
      (1 / 2 * (1 - 1 / 2)) ^ 2 * (1 / 4)
    norm_num
  have hM_var : 0 < Var[fun ω ↦ (pegramMix B X Y ω : ℝ); μ] := by
    rw [variance_pegramMix hB_law hX_law.aemeasurable hY_law.aemeasurable hBXY hX2 hY2,
      hX_var, hY_var]
    have hα_coe : (α : ℝ) = 1 / 2 := rfl
    rw [hα_coe]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (1 - 1 / 2) *
        ((∫ ω, (X ω : ℝ) ∂μ) - (∫ ω, (Y ω : ℝ) ∂μ)) ^ 2 := by positivity
    linarith
  have hG_var : 0 < Var[fun ω ↦ (genBinomThin X B Z₁ Z₂ ω : ℝ); μ] := by
    rw [variance_genBinomThin_eq_binom_add hX_law.aemeasurable hB_law hZ₁_law hZ₁i hZ₂_law hZ₂i
      hX_BZ hB_Z hX2, hX_mean, hX_var]
    have hXsub : (fun ω ↦ (X ω : ℝ) * ((X ω : ℝ) - 1)) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [ae_zero_or_one_of_hasLaw_bernoulli hX_law] with ω hω
      rcases hω with h0 | h1
      · simp [h0]
      · simp [h1]
    have hα_coe : (α : ℝ) = 1 / 2 := rfl
    rw [integral_congr_ae hXsub, integral_zero, hα_coe]
    norm_num
  have hR_var : 0 < Var[fun ω ↦ (randCoeffThin A X U ω : ℝ); μ] := by
    rw [variance_randCoeffThin hA_m.aemeasurable hX_law.aemeasurable hU_law hUi hA_mem
      hAX_ind hAXU_ind hX2, hX_mean, hX_var]
    have hA_ge : ∀ ω, (1 / 4 : ℝ) ≤ A ω := fun ω ↦ by
      change (1 / 4 : ℝ) ≤ if ω 2 < 1 / 2 then 1 / 2 else 1 / 4
      split_ifs <;> norm_num
    have hA_le_sq : ∀ ω, A ω ^ 2 ≤ A ω := fun ω ↦ by
      change (if ω 2 < 1 / 2 then (1 / 2 : ℝ) else 1 / 4) ^ 2 ≤
        if ω 2 < 1 / 2 then 1 / 2 else 1 / 4
      split_ifs <;> norm_num
    have hA2 := memLp_two_of_ae_Icc_zero_one hA_m.aemeasurable hA_mem
    have hEA_ge : (1 / 4 : ℝ) ≤ ∫ ω, A ω ∂μ := by
      have hconst : ∫ _ : ℕ → ℝ, (1 / 4 : ℝ) ∂μ = 1 / 4 := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [← hconst]
      exact integral_mono (integrable_const _) (hA2.integrable one_le_two) hA_ge
    have hEA_sub_nonneg : 0 ≤ (∫ ω, A ω ∂μ) - (∫ ω, A ω ^ 2 ∂μ) :=
      sub_nonneg.mpr (integral_mono hA2.integrable_sq (hA2.integrable one_le_two) hA_le_sq)
    have hterm2 : 0 ≤ Var[A; μ] * (∫ ω, (X ω : ℝ) ^ 2 ∂μ) :=
      mul_nonneg (variance_nonneg _ _) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hterm3 : (1 / 64 : ℝ) ≤ (∫ ω, A ω ∂μ) ^ 2 * (1 / 4) := by nlinarith
    linarith
  exact ⟨X, Y, B, A, Z₁, Z₂, U, α, θ, inferInstance, hB_law, hZ₁_law, hZ₁i, hZ₂_law, hZ₂i,
    hU_law, hUi, hBXY, hX_BZ, hB_Z, hA_mem, hAX_ind, hAXU_ind,
    hS₁_mean, hS₁_var, hM_var, hG_var, hR_var⟩

end Witness

end PaperLib.ProbabilityTheory
