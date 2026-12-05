module

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import PaperLib.Probability.SteinMethod.ExchangeablePair.Defs

import PaperLib.Probability.Coupling.PseudoMinorization
import PaperLib.Probability.Distributions.ChenStein.MagicFactor
import PaperLib.Probability.SteinMethod.ExchangeablePair.NormalBound
import Mathlib.Probability.CondVar
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Translated Poisson Distributions and Exchangeable-Pair Approximation

This module introduces the translated Poisson family `TP(μ, σ²)` on `ℤ` with exact mean `μ` and
variance `σ² + {μ - σ²} ∈ [σ², σ² + 1)`, proves conditional variance contraction for sub-σ-algebras,
establishes the Rinott–Rotar nearest-neighbor exchangeability lemma for identically distributed
`ℕ`-valued random variables with step size at most `1`, and proves Röllin's (2007) Theorem 3.1 on
total-variation translated Poisson approximation via exchangeable pairs, together with a concrete
non-degenerate exchangeable-pair witness.

## Main declarations

* `ProbabilityTheory.translatedPoissonShift`, `ProbabilityTheory.translatedPoissonRate`,
  `ProbabilityTheory.translatedPoissonMeasure`: integer shift `⌊μ - σ²⌋`, nonnegative rate
  `σ² + Int.fract (μ - σ²)`, and translated Poisson probability measure `TP(μ, σ²)` on `ℤ`.
* `ProbabilityTheory.translatedPoissonMeasure_self`,
  `ProbabilityTheory.translatedPoissonMeasure_int_zero`,
  `ProbabilityTheory.translatedPoissonMeasure_map_sub_shift`,
  `ProbabilityTheory.hasLaw_sub_shift_of_hasLaw_translatedPoissonMeasure`,
  `ProbabilityTheory.hasLaw_real_sub_of_hasLaw_translatedPoissonMeasure`: specializations and
  unshifting laws back to `poissonMeasure`.
* `ProbabilityTheory.memLp_intCast_translatedPoissonMeasure`,
  `ProbabilityTheory.integral_intCast_translatedPoissonMeasure`,
  `ProbabilityTheory.variance_intCast_translatedPoissonMeasure`,
  `ProbabilityTheory.le_variance_intCast_translatedPoissonMeasure`,
  `ProbabilityTheory.variance_intCast_translatedPoissonMeasure_le_add_one`: `Lᵖ` integrability,
  exact mean `μ`, exact variance `σ² + Int.fract (μ - σ²)`, and variance bounds `[σ², σ² + 1)`.
* `ProbabilityTheory.variance_condExp_le_variance`,
  `ProbabilityTheory.variance_condExp_le_variance_condExp`: conditional variance contraction under
  conditional expectation and monotone σ-algebras.
* `ProbabilityTheory.isExchangeablePair_of_map_eq_of_abs_sub_le_one_nat`,
  `ProbabilityTheory.isExchangeablePair_intCast_of_nat`: Rinott–Rotar nearest-neighbor
  exchangeability lemma on `ℕ` and lift to `ℤ`.
* `ProbabilityTheory.probTvDist_map_translatedPoissonMeasure_le_of_exchangeablePair`,
  `ProbabilityTheory.exists_nontrivial_translatedPoisson_exchangeablePair_witness`: Röllin's
  exchangeable-pair translated Poisson total-variation approximation bound and concrete witness.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open PaperLib.ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Translated Poisson Distributions on `ℤ` -/

section TranslatedPoissonDefs

/-- Integer shift `s = ⌊μ - σ²⌋` of the translated Poisson distribution `TP(μ, σ²)`. -/
noncomputable def translatedPoissonShift (μ : ℝ) (σSq : ℝ≥0) : ℤ := ⌊μ - (σSq : ℝ)⌋

/-- Definitional equation for `translatedPoissonShift`. -/
theorem translatedPoissonShift_def (μ : ℝ) (σSq : ℝ≥0) :
    translatedPoissonShift μ σSq = ⌊μ - (σSq : ℝ)⌋ := by rfl

/-- Nonnegative Poisson rate `λ = σ² + {μ - σ²}` of the translated Poisson distribution
`TP(μ, σ²)`. -/
noncomputable def translatedPoissonRate (μ : ℝ) (σSq : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal ((σSq : ℝ) + Int.fract (μ - (σSq : ℝ)))

/-- Definitional equation for `translatedPoissonRate`. -/
theorem translatedPoissonRate_def (μ : ℝ) (σSq : ℝ≥0) :
    translatedPoissonRate μ σSq = Real.toNNReal ((σSq : ℝ) + Int.fract (μ - (σSq : ℝ))) := by rfl

/-- Real coercion of `translatedPoissonRate μ σSq`. -/
@[simp, grind =] theorem coe_translatedPoissonRate (μ : ℝ) (σSq : ℝ≥0) :
    (translatedPoissonRate μ σSq : ℝ) = (σSq : ℝ) + Int.fract (μ - (σSq : ℝ)) := by
  rw [translatedPoissonRate_def, Real.coe_toNNReal]
  exact add_nonneg σSq.coe_nonneg (Int.fract_nonneg _)

/-- Lower bound `σ² ≤ translatedPoissonRate μ σSq`. -/
theorem le_translatedPoissonRate (μ : ℝ) (σSq : ℝ≥0) :
    σSq ≤ translatedPoissonRate μ σSq := by
  rw [← NNReal.coe_le_coe, coe_translatedPoissonRate]
  linarith [Int.fract_nonneg (μ - (σSq : ℝ))]

/-- Strict upper bound `translatedPoissonRate μ σSq < σ² + 1`. -/
theorem translatedPoissonRate_lt_add_one (μ : ℝ) (σSq : ℝ≥0) :
    translatedPoissonRate μ σSq < σSq + 1 := by
  rw [← NNReal.coe_lt_coe, coe_translatedPoissonRate, NNReal.coe_add, NNReal.coe_one]
  linarith [Int.fract_lt_one (μ - (σSq : ℝ))]

/-- Fundamental decomposition `translatedPoissonRate μ σSq + translatedPoissonShift μ σSq = μ`. -/
@[grind =] theorem coe_translatedPoissonRate_add_shift (μ : ℝ) (σSq : ℝ≥0) :
    (translatedPoissonRate μ σSq : ℝ) + (translatedPoissonShift μ σSq : ℝ) = μ := by
  rw [coe_translatedPoissonRate, translatedPoissonShift_def]
  linarith [Int.floor_add_fract (μ - (σSq : ℝ))]

/-- The translated Poisson probability measure `TP(μ, σ²)` on `ℤ`, defined as the pushforward of
`poissonMeasure (translatedPoissonRate μ σSq)` under `n ↦ (n : ℤ) + translatedPoissonShift μ σSq`.
-/
noncomputable def translatedPoissonMeasure (μ : ℝ) (σSq : ℝ≥0) : Measure ℤ :=
  (poissonMeasure (translatedPoissonRate μ σSq)).map
    (fun n : ℕ ↦ (n : ℤ) + translatedPoissonShift μ σSq)

/-- Definitional equation for `translatedPoissonMeasure`. -/
theorem translatedPoissonMeasure_def (μ : ℝ) (σSq : ℝ≥0) :
    translatedPoissonMeasure μ σSq =
      (poissonMeasure (translatedPoissonRate μ σSq)).map
        (fun n : ℕ ↦ (n : ℤ) + translatedPoissonShift μ σSq) := by rfl

/-- `translatedPoissonMeasure μ σSq` is a probability measure on `ℤ`. -/
instance instIsProbabilityMeasureTranslatedPoissonMeasure (μ : ℝ) (σSq : ℝ≥0) :
    IsProbabilityMeasure (translatedPoissonMeasure μ σSq) :=
  ⟨by rw [translatedPoissonMeasure_def,
    Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; simp⟩

/-- When `μ = σ²`, `TP(σ², σ²)` is the integer-cast Poisson distribution `Po(σ²)`. -/
@[simp, grind =] theorem translatedPoissonMeasure_self (σSq : ℝ≥0) :
    translatedPoissonMeasure (σSq : ℝ) σSq = (poissonMeasure σSq).map (Nat.cast : ℕ → ℤ) := by
  have hshift : translatedPoissonShift (σSq : ℝ) σSq = 0 := by simp [translatedPoissonShift_def]
  have hrate : translatedPoissonRate (σSq : ℝ) σSq = σSq := by ext; simp [coe_translatedPoissonRate]
  simp [translatedPoissonMeasure_def, hshift, hrate]

/-- For an integer mean `k : ℤ` and variance parameter `0`, `TP(k, 0) = Measure.dirac k`. -/
@[simp, grind =] theorem translatedPoissonMeasure_int_zero (k : ℤ) :
    translatedPoissonMeasure (k : ℝ) 0 = Measure.dirac k := by
  have hshift : translatedPoissonShift (k : ℝ) 0 = k := by simp [translatedPoissonShift_def]
  have hrate : translatedPoissonRate (k : ℝ) 0 = 0 := by ext; simp [coe_translatedPoissonRate]
  rw [translatedPoissonMeasure_def, hshift, hrate, TauCeti.Probability.poissonMeasure_zero,
    Measure.map_dirac' Measurable.of_discrete]; simp

/-- Unshifting `TP(μ, σ²)` by `z ↦ (z - translatedPoissonShift μ σSq).toNat` recovers the
underlying Poisson measure `poissonMeasure (translatedPoissonRate μ σSq)`. -/
@[simp, grind =] theorem translatedPoissonMeasure_map_sub_shift (μ : ℝ) (σSq : ℝ≥0) :
    (translatedPoissonMeasure μ σSq).map
        (fun z : ℤ ↦ (z - translatedPoissonShift μ σSq).toNat) =
      poissonMeasure (translatedPoissonRate μ σSq) := by
  rw [translatedPoissonMeasure_def, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    show ((fun z : ℤ ↦ (z - translatedPoissonShift μ σSq).toNat) ∘
      fun n : ℕ ↦ (n : ℤ) + translatedPoissonShift μ σSq) = id by funext n; simp,
    Measure.map_id]

/-- If `Y` has law `TP(μ, σ²)`, then `(Y - translatedPoissonShift μ σSq).toNat` has Poisson law
with rate `translatedPoissonRate μ σSq`. -/
theorem hasLaw_sub_shift_of_hasLaw_translatedPoissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℤ} {μ : ℝ} {σSq : ℝ≥0}
    (hY : HasLaw Y (translatedPoissonMeasure μ σSq) P) :
    HasLaw (fun ω ↦ (Y ω - translatedPoissonShift μ σSq).toNat)
      (poissonMeasure (translatedPoissonRate μ σSq)) P := by
  have hf : Measurable (fun z : ℤ ↦ (z - translatedPoissonShift μ σSq).toNat) :=
    Measurable.of_discrete
  refine ⟨hf.comp_aemeasurable hY.aemeasurable, ?_⟩
  rw [show (fun ω ↦ (Y ω - translatedPoissonShift μ σSq).toNat) =
    (fun z : ℤ ↦ (z - translatedPoissonShift μ σSq).toNat) ∘ Y from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hY.aemeasurable,
    hY.map_eq, translatedPoissonMeasure_map_sub_shift]

/-- Real-cast unshifting of a `TP(μ, σ²)` random variable: `Y - μ + σ² + {μ - σ²}` has law
`(poissonMeasure (translatedPoissonRate μ σSq)).map (Nat.cast : ℕ → ℝ)`. -/
theorem hasLaw_real_sub_of_hasLaw_translatedPoissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℤ} {μ : ℝ} {σSq : ℝ≥0}
    (hY : HasLaw Y (translatedPoissonMeasure μ σSq) P) :
    HasLaw (fun ω ↦ (Y ω : ℝ) - μ + (σSq : ℝ) + Int.fract (μ - (σSq : ℝ)))
      ((poissonMeasure (translatedPoissonRate μ σSq)).map (Nat.cast : ℕ → ℝ)) P := by
  have hfun : (fun z : ℤ ↦ (z : ℝ) - μ + (σSq : ℝ) + Int.fract (μ - (σSq : ℝ))) ∘
      (fun n : ℕ ↦ (n : ℤ) + translatedPoissonShift μ σSq) = (Nat.cast : ℕ → ℝ) := by
    funext n
    simp only [Function.comp_apply, Int.cast_add, Int.cast_natCast, translatedPoissonShift_def]
    linarith [Int.floor_add_fract (μ - (σSq : ℝ))]
  have hmeas : Measurable (fun z : ℤ ↦ (z : ℝ) - μ + (σSq : ℝ) + Int.fract (μ - (σSq : ℝ))) :=
    Measurable.of_discrete
  refine ⟨hmeas.comp_aemeasurable hY.aemeasurable, ?_⟩
  rw [show (fun ω ↦ (Y ω : ℝ) - μ + (σSq : ℝ) + Int.fract (μ - (σSq : ℝ))) =
    (fun z : ℤ ↦ (z : ℝ) - μ + (σSq : ℝ) + Int.fract (μ - (σSq : ℝ))) ∘ Y from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hY.aemeasurable, hY.map_eq,
    translatedPoissonMeasure_def, Measure.map_map hmeas Measurable.of_discrete, hfun]

/-- The translated Poisson measure has finite `Lᵖ` moments of every order `p : ℝ≥0`. -/
theorem memLp_intCast_translatedPoissonMeasure (μ : ℝ) (σSq : ℝ≥0) (p : ℝ≥0) :
    MemLp (fun z : ℤ ↦ (z : ℝ)) p (translatedPoissonMeasure μ σSq) := by
  rw [translatedPoissonMeasure_def, memLp_map_measure_iff
    Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aemeasurable]
  have hnat : MemLp (fun n : ℕ ↦ (n : ℝ)) p (poissonMeasure (translatedPoissonRate μ σSq)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mp
      (TauCeti.Probability.memLp_id_map_cast_poissonMeasure (translatedPoissonRate μ σSq) p)
  exact (hnat.add (memLp_const (translatedPoissonShift μ σSq : ℝ))).ae_eq
    (Eventually.of_forall fun n ↦ by simp)

/-- The expectation of `TP(μ, σ²)` equals `μ`. -/
@[simp, grind =] theorem integral_intCast_translatedPoissonMeasure (μ : ℝ) (σSq : ℝ≥0) :
    ∫ z : ℤ, (z : ℝ) ∂translatedPoissonMeasure μ σSq = μ := by
  have hnat : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure (translatedPoissonRate μ σSq)) :=
    (integrable_map_measure aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mp
      ((TauCeti.Probability.memLp_id_map_cast_poissonMeasure
        (translatedPoissonRate μ σSq) 1).integrable le_rfl)
  rw [translatedPoissonMeasure_def,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    show (fun n : ℕ ↦ (((n : ℤ) + translatedPoissonShift μ σSq : ℤ) : ℝ)) =
      fun n : ℕ ↦ (n : ℝ) + (translatedPoissonShift μ σSq : ℝ) by funext n; simp,
    integral_add hnat (integrable_const _),
    TauCeti.Probability.integral_natCast_poissonMeasure, integral_const]
  simp only [probReal_univ, one_smul, coe_translatedPoissonRate_add_shift]

/-- The variance of `TP(μ, σ²)` equals `σ² + Int.fract (μ - σ²)`. -/
@[simp, grind =] theorem variance_intCast_translatedPoissonMeasure (μ : ℝ) (σSq : ℝ≥0) :
    variance (fun z : ℤ ↦ (z : ℝ)) (translatedPoissonMeasure μ σSq) =
      (σSq : ℝ) + Int.fract (μ - (σSq : ℝ)) := by
  rw [translatedPoissonMeasure_def,
    variance_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    show ((fun z : ℤ ↦ (z : ℝ)) ∘ fun n : ℕ ↦ (n : ℤ) + translatedPoissonShift μ σSq) =
      fun n : ℕ ↦ (n : ℝ) + (translatedPoissonShift μ σSq : ℝ) by funext n; simp,
    variance_add_const Measurable.of_discrete.aestronglyMeasurable,
    TauCeti.Probability.variance_natCast_poissonMeasure, coe_translatedPoissonRate]

/-- Lower bound `σ² ≤ variance (fun z : ℤ ↦ (z : ℝ)) (translatedPoissonMeasure μ σ²)`. -/
theorem le_variance_intCast_translatedPoissonMeasure (μ : ℝ) (σSq : ℝ≥0) :
    (σSq : ℝ) ≤ variance (fun z : ℤ ↦ (z : ℝ)) (translatedPoissonMeasure μ σSq) := by
  rw [variance_intCast_translatedPoissonMeasure]; linarith [Int.fract_nonneg (μ - (σSq : ℝ))]

/-- Upper bound `variance (fun z : ℤ ↦ (z : ℝ)) (translatedPoissonMeasure μ σ²) ≤ σ² + 1`. -/
theorem variance_intCast_translatedPoissonMeasure_le_add_one (μ : ℝ) (σSq : ℝ≥0) :
    variance (fun z : ℤ ↦ (z : ℝ)) (translatedPoissonMeasure μ σSq) ≤ (σSq : ℝ) + 1 := by
  rw [variance_intCast_translatedPoissonMeasure]; linarith [Int.fract_lt_one (μ - (σSq : ℝ))]

end TranslatedPoissonDefs

/-! ### 2. Conditional Variance Contraction -/

section ConditionalVarianceContraction

/-- Conditional variance contraction: conditioning on a sub-σ-algebra `m ≤ m₀` does not increase
variance for any square-integrable random variable. -/
theorem variance_condExp_le_variance {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    (hm : m ≤ m₀) {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    variance (P[X | m]) P ≤ variance X P := by
  have htot := integral_condVar_add_variance_condExp hm hX
  have hnn : 0 ≤ ∫ ω, (Var[X; P | m]) ω ∂P := by
    rw [condVar]
    exact integral_nonneg_of_ae (condExp_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg _))
  linarith

/-- Monotonicity of conditional-expectation variance along nested sub-σ-algebras `m₁ ≤ m₂ ≤ m₀`. -/
theorem variance_condExp_le_variance_condExp {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₀) {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    variance (P[X | m₁]) P ≤ variance (P[X | m₂]) P := by
  have htower : P[P[X | m₂] | m₁] =ᵐ[P] P[X | m₁] := condExp_condExp_of_le hm₁₂ hm₂
  rw [← variance_congr htower]
  exact variance_condExp_le_variance (hm₁₂.trans hm₂) (hX.condExp one_le_two)

end ConditionalVarianceContraction

/-! ### 3. Rinott–Rotar Nearest-Neighbor Exchangeability Lemma -/

section RinottRotar

private lemma measure_eq_sum_three_steps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Ω → ℕ} (hA : Measurable A) (hB : Measurable B)
    (hstep : ∀ᵐ ω ∂P, B ω = A ω ∨ B ω = A ω + 1 ∨ A ω = B ω + 1) (n : ℕ) :
    P {ω | A ω = n} = P {ω | A ω = n ∧ B ω = n} + P {ω | A ω = n ∧ B ω = n + 1} +
      if n = 0 then 0 else P {ω | A ω = n ∧ B ω + 1 = n} := by
  have hset : {ω | A ω = n} =ᵐ[P] (({ω | A ω = n ∧ B ω = n} ∪ {ω | A ω = n ∧ B ω = n + 1}) ∪
      if n = 0 then ∅ else {ω | A ω = n ∧ B ω + 1 = n}) := by
    filter_upwards [hstep] with ω hω
    simp only [mem_union, mem_ofPred_eq]
    split_ifs with hn
    · subst hn; simp only [mem_empty_iff_false, or_false]; omega
    · simp only [mem_ofPred_eq]; omega
  have hm2 : MeasurableSet {ω | A ω = n ∧ B ω = n + 1} :=
    (hA (measurableSet_singleton n)).inter (hB (measurableSet_singleton (n + 1)))
  have hm3 : MeasurableSet (if n = 0 then (∅ : Set Ω) else {ω | A ω = n ∧ B ω + 1 = n}) := by
    split_ifs <;> [exact .empty; exact (hA (measurableSet_singleton n)).inter
      ((hB.add_const 1) (measurableSet_singleton n))]
  have hd12 : Disjoint {ω | A ω = n ∧ B ω = n} {ω | A ω = n ∧ B ω = n + 1} :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by simp only [mem_ofPred_eq] at h1 h2; omega
  have hd123 : Disjoint ({ω | A ω = n ∧ B ω = n} ∪ {ω | A ω = n ∧ B ω = n + 1})
      (if n = 0 then (∅ : Set Ω) else {ω | A ω = n ∧ B ω + 1 = n}) := by
    split_ifs
    · exact disjoint_empty _
    · exact Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        simp only [mem_union, mem_ofPred_eq] at h1 h2; rcases h1 with h1 | h1 <;> omega
  rw [measure_congr hset, measure_union hd123 hm3, measure_union hd12 hm2]; split_ifs <;> simp

private lemma measure_pair_eq_swap_of_map_eq_of_abs_sub_le_one_nat {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {W W' : Ω → ℕ}
    (hW : Measurable W) (hW' : Measurable W') (hmap : P.map W = P.map W')
    (hstep : ∀ᵐ ω ∂P, |(W' ω : ℤ) - (W ω : ℤ)| ≤ 1) :
    ∀ k : ℕ, P {ω | W ω = k ∧ W' ω = k + 1} = P {ω | W ω = k + 1 ∧ W' ω = k} := by
  have hstep1 : ∀ᵐ ω ∂P, W' ω = W ω ∨ W' ω = W ω + 1 ∨ W ω = W' ω + 1 :=
    hstep.mono fun ω hω ↦ by have := abs_le.mp hω; omega
  have hstep2 : ∀ᵐ ω ∂P, W ω = W' ω ∨ W ω = W' ω + 1 ∨ W' ω = W ω + 1 :=
    hstep1.mono fun _ hω ↦ by omega
  have hm_eq (n : ℕ) : P {ω | W ω = n} = P {ω | W' ω = n} := by
    have h := congrArg (fun μ : Measure ℕ ↦ μ {n}) hmap
    rwa [Measure.map_apply hW (measurableSet_singleton n),
      Measure.map_apply hW' (measurableSet_singleton n)] at h
  have hcomm (a b : ℕ) : {ω | W' ω = a ∧ W ω = b} = {ω | W ω = b ∧ W' ω = a} := by
    ext ω; simp only [mem_ofPred_eq, and_comm]
  intro k; induction k with
  | zero =>
    have h0 := hm_eq 0
    rw [measure_eq_sum_three_steps hW hW' hstep1 0,
      measure_eq_sum_three_steps hW' hW hstep2 0, hcomm 0 0, hcomm 0 1] at h0
    simp only [↓reduceIte, add_zero] at h0
    exact (ENNReal.add_right_inj (measure_ne_top P _)).mp h0
  | succ k ih =>
    have hk := hm_eq (k + 1)
    rw [measure_eq_sum_three_steps hW hW' hstep1 (k + 1),
      measure_eq_sum_three_steps hW' hW hstep2 (k + 1), hcomm (k + 1) (k + 1),
      hcomm (k + 1) (k + 2)] at hk
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hk
    rw [show {ω | W ω = k + 1 ∧ W' ω + 1 = k + 1} = {ω | W ω = k + 1 ∧ W' ω = k} by
        ext ω; simp only [mem_ofPred_eq]; omega,
      show {ω | W' ω = k + 1 ∧ W ω + 1 = k + 1} = {ω | W ω = k ∧ W' ω = k + 1} by
        ext ω; simp only [mem_ofPred_eq]; omega, ih] at hk
    exact (ENNReal.add_right_inj (measure_ne_top P _)).mp
      ((ENNReal.add_left_inj (measure_ne_top P _)).mp hk)

/-- Rinott–Rotar nearest-neighbor exchangeability lemma on `ℕ`: if `W, W' : Ω → ℕ` are measurable
with identical marginal laws under a finite measure `P` and `|(W' : ℤ) - (W : ℤ)| ≤ 1` almost
everywhere, then `(W, W')` is an exchangeable pair. -/
theorem isExchangeablePair_of_map_eq_of_abs_sub_le_one_nat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {W W' : Ω → ℕ} (hW : Measurable W) (hW' : Measurable W')
    (hmap : P.map W = P.map W') (hstep : ∀ᵐ ω ∂P, |(W' ω : ℤ) - (W ω : ℤ)| ≤ 1) :
    IsExchangeablePair P W W' := by
  refine isExchangeablePair_iff.mpr ⟨hW, hW', ?_⟩
  have hbal := measure_pair_eq_swap_of_map_eq_of_abs_sub_le_one_nat hW hW' hmap hstep
  apply Measure.ext_of_singleton
  rintro ⟨a, b⟩
  rw [Measure.map_apply (hW.prodMk hW') (measurableSet_singleton (a, b)),
    Measure.map_apply (hW'.prodMk hW) (measurableSet_singleton (a, b))]
  rw [show (fun x ↦ (W x, W' x)) ⁻¹' {(a, b)} = {ω | W ω = a ∧ W' ω = b} by
      ext ω; simp [Prod.ext_iff],
    show (fun x ↦ (W' x, W x)) ⁻¹' {(a, b)} = {ω | W ω = b ∧ W' ω = a} by
      ext ω; simp [Prod.ext_iff, and_comm]]
  by_cases hab : a = b
  · subst hab; rfl
  · by_cases h1 : b = a + 1
    · subst h1; exact hbal a
    · by_cases h2 : a = b + 1
      · subst h2; exact (hbal b).symm
      · have hzero (u v : ℕ) (huv : u ≠ v ∧ v ≠ u + 1 ∧ u ≠ v + 1) :
            P {ω | W ω = u ∧ W' ω = v} = 0 :=
          measure_mono_null (t := {ω | ¬ |(W' ω : ℤ) - (W ω : ℤ)| ≤ 1}) (fun ω hω ↦ by
            simp only [mem_ofPred_eq] at hω ⊢
            rcases hω with ⟨rfl, rfl⟩; intro hle; have := abs_le.mp hle; omega) hstep
        rw [hzero a b ⟨hab, h1, h2⟩, hzero b a ⟨Ne.symm hab, h2, h1⟩]

/-- Lifting an exchangeable pair of `ℕ`-valued random variables to `ℤ` via `Nat.cast`. -/
theorem isExchangeablePair_intCast_of_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W W' : Ω → ℕ} (h : IsExchangeablePair P W W') :
    IsExchangeablePair P (fun ω ↦ (W ω : ℤ)) (fun ω ↦ (W' ω : ℤ)) := by
  rcases isExchangeablePair_iff.mp h with ⟨hW, hW', hmap⟩
  refine isExchangeablePair_iff.mpr ⟨Measurable.of_discrete.comp hW,
    Measurable.of_discrete.comp hW', ?_⟩
  have h1 := congrArg (Measure.map fun p : ℕ × ℕ ↦ ((p.1 : ℤ), (p.2 : ℤ))) hmap
  rwa [Measure.map_map Measurable.of_discrete (hW.prodMk hW'),
    Measure.map_map Measurable.of_discrete (hW'.prodMk hW)] at h1

end RinottRotar

/-! ### 4. Röllin's Translated Poisson Approximation Theorem via Exchangeable Pairs -/

section RollinTranslatedPoisson

private lemma probTvDist_le_of_forall_measurableSet {E : Type*} [MeasurableSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ A : Set E, MeasurableSet A → |μ.real A - ν.real A| ≤ c) : probTvDist μ ν ≤ c := by
  have hle : MeasureTheory.tvDist μ ν / 2 ≤ c := (tvDist_div_two_le_iff (by simp) hc).mpr h
  rw [probTvDist_def]; linarith

private lemma integrable_comp_of_bound {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → α}
    (hφ : Measurable φ) (f : α → ℝ) (B : ℝ) (hB : ∀ a, |f a| ≤ B) :
    Integrable (fun ω ↦ f (φ ω)) P :=
  Integrable.of_bound ((Measurable.of_discrete (f := f)).comp hφ).aestronglyMeasurable B
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hB (φ ω))

private lemma integrable_sub_mul_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℤ} (hW : Measurable W) {Z : Ω → ℝ} (hZ : Integrable Z P) {g : ℤ → ℝ} {B : ℝ}
    (hg : ∀ z, |g z| ≤ B) : Integrable (fun ω ↦ Z ω * g (W ω)) P :=
  (hZ.norm.const_mul B).mono'
    (hZ.1.mul ((Measurable.of_discrete (f := g)).comp hW).aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hg (W ω)) (abs_nonneg _))

private lemma abs_integral_sub_mul_le_sqrt_variance_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X g : Ω → ℝ} (hX : MemLp X 2 P)
    (hg_meas : AEStronglyMeasurable g P) {M : ℝ} (hM : 0 ≤ M) (hg : ∀ᵐ ω ∂P, |g ω| ≤ M) :
    |∫ ω, (X ω - ∫ ω', X ω' ∂P) * g ω ∂P| ≤ Real.sqrt (variance X P) * M := by
  have hsub2 : MemLp (fun ω ↦ X ω - ∫ ω', X ω' ∂P) 2 P := hX.sub (memLp_const _)
  have hg2 : MemLp g 2 P :=
    MemLp.of_bound hg_meas M (by filter_upwards [hg] with ω hω; simpa [Real.norm_eq_abs] using hω)
  have h1 : |∫ ω, (X ω - ∫ ω', X ω' ∂P) * g ω ∂P| ≤ ∫ ω, |X ω - ∫ ω', X ω' ∂P| * M ∂P :=
    abs_integral_le_integral_abs.trans <| integral_mono_ae (hsub2.integrable_mul hg2).abs
      ((hsub2.integrable one_le_two).abs.mul_const M) (hg.mono fun ω hω ↦ by
        dsimp only; rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg _))
  let m : ℝ := ∫ ω', |X ω' - ∫ ω'', X ω'' ∂P| ∂P
  have hcs : m ^ 2 ≤ variance X P := by
    have hnonneg : 0 ≤ ∫ ω, (|X ω - ∫ ω', X ω' ∂P| - m) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have habs_int : Integrable (fun ω ↦ |X ω - ∫ ω', X ω' ∂P|) P :=
      (hsub2.integrable one_le_two).abs
    have hsq_int : Integrable (fun ω ↦ (X ω - ∫ ω', X ω' ∂P) ^ 2) P := hsub2.integrable_sq
    have hsub_int : Integrable
        (fun ω ↦ (X ω - ∫ ω', X ω' ∂P) ^ 2 - 2 * m * |X ω - ∫ ω', X ω' ∂P|) P :=
      hsq_int.sub (habs_int.const_mul (2 * m))
    have hexp : (fun ω ↦ (|X ω - ∫ ω', X ω' ∂P| - m) ^ 2) =
        fun ω ↦ (X ω - ∫ ω', X ω' ∂P) ^ 2 - 2 * m * |X ω - ∫ ω', X ω' ∂P| + m ^ 2 := by
      funext ω; linarith [sq_abs (X ω - ∫ ω', X ω' ∂P), show (|X ω - ∫ ω', X ω' ∂P| - m) ^ 2 =
        |X ω - ∫ ω', X ω' ∂P| ^ 2 - 2 * m * |X ω - ∫ ω', X ω' ∂P| + m ^ 2 by ring]
    rw [hexp, integral_add hsub_int (integrable_const _),
      integral_sub hsq_int (habs_int.const_mul (2 * m)), integral_const_mul,
      integral_const] at hnonneg
    simp only [probReal_univ, one_smul] at hnonneg
    rw [variance_eq_integral hX.aestronglyMeasurable.aemeasurable]
    change 0 ≤ ∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ 2 ∂P - 2 * m * m + m ^ 2 at hnonneg; linarith
  rw [integral_mul_const] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    ((Real.le_sqrt (integral_nonneg fun _ ↦ abs_nonneg _) (variance_nonneg X P)).mpr hcs) hM)

private lemma memLp_snd_of_exchangeable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W W' : Ω → ℤ} (hexch : IsExchangeablePair P W W')
    (hW2 : MemLp (fun ω ↦ (W ω : ℝ)) 2 P) : MemLp (fun ω ↦ (W' ω : ℝ)) 2 P := by
  obtain ⟨hW, hW', -⟩ := isExchangeablePair_iff.mp hexch
  have h1 := (memLp_map_measure_iff Measurable.of_discrete.aestronglyMeasurable hW.aemeasurable).mpr
    hW2
  rw [hexch.map_eq] at h1
  exact (memLp_map_measure_iff Measurable.of_discrete.aestronglyMeasurable hW'.aemeasurable).mp h1

private lemma condExp_sub_of_hlin {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W W' : Ω → ℤ}
    (hexch : IsExchangeablePair P W W') (hW2 : MemLp (fun ω ↦ (W ω : ℝ)) 2 P) {μ lam : ℝ}
    (hlin : P[fun ω ↦ (W' ω : ℝ) - μ | MeasurableSpace.comap W inferInstance] =ᵐ[P]
      fun ω ↦ (1 - lam) * ((W ω : ℝ) - μ)) :
    P[fun ω ↦ (W' ω : ℝ) - (W ω : ℝ) | MeasurableSpace.comap W inferInstance] =ᵐ[P]
      fun ω ↦ -lam * ((W ω : ℝ) - μ) := by
  obtain ⟨hW, -, -⟩ := isExchangeablePair_iff.mp hexch
  have hm_sub : StronglyMeasurable[MeasurableSpace.comap W inferInstance]
      (fun ω ↦ (W ω : ℝ) - μ) :=
    (Measurable.of_discrete (f := fun z : ℤ ↦ (z : ℝ) - μ).comp
      (comap_measurable W)).stronglyMeasurable
  have hint1 : Integrable (fun ω ↦ (W' ω : ℝ) - μ) P :=
    ((memLp_snd_of_exchangeable hexch hW2).integrable one_le_two).sub (integrable_const μ)
  have hint2 : Integrable (fun ω ↦ (W ω : ℝ) - μ) P :=
    (hW2.integrable one_le_two).sub (integrable_const μ)
  rw [show (fun ω ↦ (W' ω : ℝ) - (W ω : ℝ)) =
    (fun ω ↦ (W' ω : ℝ) - μ) - (fun ω ↦ (W ω : ℝ) - μ) by funext ω; simp only [Pi.sub_apply]; ring]
  filter_upwards [condExp_sub hint1 hint2 (MeasurableSpace.comap W inferInstance), hlin] with
    ω hsub hlinω
  simp only [Pi.sub_apply] at hsub
  rw [hsub, hlinω, congrFun (condExp_of_stronglyMeasurable hW.comap_le hm_sub hint2) ω]; ring

private lemma integral_mul_condExp_comap_left {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℤ} (hW : Measurable W) {h : ℤ → ℝ}
    {Z : Ω → ℝ} (hZ : Integrable Z P) (hhZ : Integrable (fun ω ↦ h (W ω) * Z ω) P) :
    ∫ ω, h (W ω) * Z ω ∂P =
      ∫ ω, h (W ω) * (P[Z | MeasurableSpace.comap W inferInstance]) ω ∂P :=
  (integral_condExp hW.comap_le).symm.trans (integral_congr_ae
    (condExp_mul_of_stronglyMeasurable_left
      ((Measurable.of_discrete (f := h).comp (comap_measurable W)).stronglyMeasurable) hhZ hZ))

private lemma integral_mul_condExp_comap_right {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℤ} (hW : Measurable W) {h : ℤ → ℝ}
    {Z : Ω → ℝ} (hZ : Integrable Z P) (hZh : Integrable (fun ω ↦ Z ω * h (W ω)) P) :
    ∫ ω, Z ω * h (W ω) ∂P =
      ∫ ω, (P[Z | MeasurableSpace.comap W inferInstance]) ω * h (W ω) ∂P :=
  (integral_condExp hW.comap_le).symm.trans (integral_congr_ae
    (condExp_mul_of_stronglyMeasurable_right
      ((Measurable.of_discrete (f := h).comp (comap_measurable W)).stronglyMeasurable) hZh hZ))

private lemma integral_indicator_step_eq_of_exchangeable {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W W' : Ω → ℤ}
    (hexch : IsExchangeablePair P W W') (hW2 : MemLp (fun ω ↦ (W ω : ℝ)) 2 P)
    {μ : ℝ} (hμ : ∫ ω, (W ω : ℝ) ∂P = μ)
    {σSq : ℝ≥0} (hσ : variance (fun ω ↦ (W ω : ℝ)) P = (σSq : ℝ)) {lam : ℝ}
    (hlin : P[fun ω ↦ (W' ω : ℝ) - μ | MeasurableSpace.comap W inferInstance] =ᵐ[P]
      fun ω ↦ (1 - lam) * ((W ω : ℝ) - μ))
    (hstep : ∀ᵐ ω ∂P, W' ω - W ω = -1 ∨ W' ω - W ω = 0 ∨ W' ω - W ω = 1) :
    ∫ ω, (if W' ω = W ω + 1 then (1 : ℝ) else 0) ∂P = lam * (σSq : ℝ) := by
  obtain ⟨hW, hW', -⟩ := isExchangeablePair_iff.mp hexch
  have hW'_2 : MemLp (fun ω ↦ (W' ω : ℝ)) 2 P := memLp_snd_of_exchangeable hexch hW2
  have hdiff_int : Integrable (fun ω ↦ (W' ω : ℝ) - (W ω : ℝ)) P :=
    (hW'_2.integrable one_le_two).sub (hW2.integrable one_le_two)
  have hsub_cond := condExp_sub_of_hlin hexch hW2 hlin
  have hprod_int : Integrable (fun ω ↦ ((W ω : ℝ) - μ) * ((W' ω : ℝ) - (W ω : ℝ))) P :=
    (hW2.sub (memLp_const μ)).integrable_mul (hW'_2.sub hW2)
  have hcross : ∫ ω, ((W ω : ℝ) - μ) * ((W' ω : ℝ) - (W ω : ℝ)) ∂P = -lam * (σSq : ℝ) := by
    rw [integral_mul_condExp_comap_left hW (h := fun z : ℤ ↦ (z : ℝ) - μ) hdiff_int hprod_int,
      integral_congr_ae (hsub_cond.mono fun ω hω ↦ by rw [hω]),
      show (fun ω ↦ ((W ω : ℝ) - μ) * (-lam * ((W ω : ℝ) - μ))) =
        fun ω ↦ -lam * ((W ω : ℝ) - μ) ^ 2 by funext ω; ring,
      integral_const_mul, ← hμ, ← variance_eq_integral hW2.aestronglyMeasurable.aemeasurable, hσ]
  have hsq_eq : ∫ ω, ((W' ω : ℝ) - (W ω : ℝ)) ^ 2 ∂P = 2 * lam * (σSq : ℝ) := by
    let F : ℤ → ℤ → ℝ := fun a b ↦ ((a : ℝ) + (b : ℝ) - 2 * μ) * ((b : ℝ) - (a : ℝ))
    have hF_int : Integrable (fun ω ↦ F (W ω) (W' ω)) P :=
      ((hW2.add hW'_2).sub (memLp_const (2 * μ))).integrable_mul (hW'_2.sub hW2)
    have hanti : ∫ ω, F (W ω) (W' ω) ∂P = 0 :=
      hexch.integral_eq_zero_of_antisymm Measurable.of_discrete hF_int fun a b ↦ by
        dsimp only [F]; ring
    rw [show (fun ω ↦ ((W' ω : ℝ) - (W ω : ℝ)) ^ 2) =
      fun ω ↦ F (W ω) (W' ω) - 2 * (((W ω : ℝ) - μ) * ((W' ω : ℝ) - (W ω : ℝ))) by
      funext ω; dsimp only [F]; ring,
      integral_sub hF_int (hprod_int.const_mul 2), integral_const_mul, hanti, hcross]
    ring
  have hi1 := integrable_comp_of_bound (P := P) (hW.prodMk hW')
    (fun p : ℤ × ℤ ↦ if p.2 = p.1 + 1 then (1 : ℝ) else 0) 1 (fun _ ↦ by split_ifs <;> norm_num)
  have hi2 := integrable_comp_of_bound (P := P) (hW.prodMk hW')
    (fun p : ℤ × ℤ ↦ if p.1 = p.2 + 1 then (1 : ℝ) else 0) 1 (fun _ ↦ by split_ifs <;> norm_num)
  have hsymm : ∫ ω, (if W' ω = W ω + 1 then (1 : ℝ) else 0) ∂P =
      ∫ ω, (if W ω = W' ω + 1 then (1 : ℝ) else 0) ∂P := by
    let Fup : ℤ → ℤ → ℝ := fun a b ↦
      (if b = a + 1 then (1 : ℝ) else 0) - (if a = b + 1 then (1 : ℝ) else 0)
    have h0 := hexch.integral_eq_zero_of_antisymm (F := Fup) Measurable.of_discrete (hi1.sub hi2)
      fun a b ↦ by dsimp only [Fup]; ring
    linarith [integral_sub hi1 hi2]
  have hsq_ae : (fun ω ↦ ((W' ω : ℝ) - (W ω : ℝ)) ^ 2) =ᵐ[P]
      fun ω ↦ (if W' ω = W ω + 1 then (1 : ℝ) else 0) +
        (if W ω = W' ω + 1 then (1 : ℝ) else 0) := by
    filter_upwards [hstep] with ω hω
    rcases hω with h | h | h
    · rw [show (W' ω : ℝ) - (W ω : ℝ) = -1 by exact_mod_cast h,
        ite_eq_right (by omega), ite_eq_left (by omega)]; norm_num
    · rw [show (W' ω : ℝ) - (W ω : ℝ) = 0 by exact_mod_cast h,
        ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
    · rw [show (W' ω : ℝ) - (W ω : ℝ) = 1 by exact_mod_cast h,
        ite_eq_left (by omega), ite_eq_right (by omega)]; norm_num
  rw [integral_congr_ae hsq_ae, integral_add hi1 hi2, ← hsymm] at hsq_eq
  linarith

private lemma translatedPoisson_stein_id_of_step {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W W' : Ω → ℤ}
    (hexch : IsExchangeablePair P W W') (hW2 : MemLp (fun ω ↦ (W ω : ℝ)) 2 P) {μ lam : ℝ}
    (hlin : P[fun ω ↦ (W' ω : ℝ) - μ | MeasurableSpace.comap W inferInstance] =ᵐ[P]
      fun ω ↦ (1 - lam) * ((W ω : ℝ) - μ))
    (hstep : ∀ᵐ ω ∂P, W' ω - W ω = -1 ∨ W' ω - W ω = 0 ∨ W' ω - W ω = 1)
    {g : ℤ → ℝ} {B : ℝ} (hg : ∀ z, |g z| ≤ B) :
    let S : Ω → ℝ := P[fun ω ↦ if W' ω = W ω + 1 then (1 : ℝ) else 0 |
      MeasurableSpace.comap W inferInstance]
    ∫ ω, S ω * (g (W ω + 1) - g (W ω)) ∂P =
      lam * ∫ ω, ((W ω : ℝ) - μ) * g (W ω) ∂P := by
  obtain ⟨hW, hW', -⟩ := isExchangeablePair_iff.mp hexch
  have hB : 0 ≤ B := (abs_nonneg (g 0)).trans (hg 0)
  have hdiff_int : Integrable (fun ω ↦ (W' ω : ℝ) - (W ω : ℝ)) P :=
    ((memLp_snd_of_exchangeable hexch hW2).integrable one_le_two).sub (hW2.integrable one_le_two)
  have hsub_cond := condExp_sub_of_hlin hexch hW2 hlin
  let F : ℤ → ℤ → ℝ := fun a b ↦
    (if b = a + 1 then (1 : ℝ) else 0) * g b - (if a = b + 1 then (1 : ℝ) else 0) * g a
  have hF_int : Integrable (fun ω ↦ F (W ω) (W' ω)) P :=
    integrable_comp_of_bound (hW.prodMk hW') (Function.uncurry F) (2 * B) fun ⟨a, b⟩ ↦ by
      dsimp only [Function.uncurry, F]
      have h1 : |(if b = a + 1 then (1 : ℝ) else 0) * g b| ≤ B := by split_ifs <;> simp [hg, hB]
      have h2 : |(if a = b + 1 then (1 : ℝ) else 0) * g a| ≤ B := by split_ifs <;> simp [hg, hB]
      linarith [abs_sub ((if b = a + 1 then (1 : ℝ) else 0) * g b)
        ((if a = b + 1 then (1 : ℝ) else 0) * g a)]
  have hanti : ∫ ω, F (W ω) (W' ω) ∂P = 0 :=
    hexch.integral_eq_zero_of_antisymm Measurable.of_discrete hF_int fun a b ↦ by
      dsimp only [F]; ring
  have hstep_id : (fun ω ↦ ((W' ω : ℝ) - (W ω : ℝ)) * g (W ω)) =ᵐ[P]
      fun ω ↦ F (W ω) (W' ω) -
        (if W' ω = W ω + 1 then (1 : ℝ) else 0) * (g (W ω + 1) - g (W ω)) := by
    filter_upwards [hstep] with ω hω
    dsimp only [F]
    rcases hω with h | h | h
    · rw [show (W' ω : ℝ) - (W ω : ℝ) = -1 by exact_mod_cast h,
        ite_eq_right (by omega), ite_eq_left (by omega)]; ring
    · rw [show (W' ω : ℝ) - (W ω : ℝ) = 0 by exact_mod_cast h,
        ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · have h1 : W' ω = W ω + 1 := by omega
      rw [show (W' ω : ℝ) - (W ω : ℝ) = 1 by exact_mod_cast h,
        ite_eq_left h1, ite_eq_right (by omega), h1]; ring
  have hI_int := integrable_comp_of_bound (P := P) (hW.prodMk hW')
    (fun p : ℤ × ℤ ↦ if p.2 = p.1 + 1 then (1 : ℝ) else 0) 1 (fun _ ↦ by split_ifs <;> norm_num)
  have hIdg_int := integrable_comp_of_bound (P := P) (hW.prodMk hW')
    (fun p : ℤ × ℤ ↦ (if p.2 = p.1 + 1 then (1 : ℝ) else 0) * (g (p.1 + 1) - g p.1)) (2 * B)
    fun ⟨a, b⟩ ↦ by
      rw [abs_mul]
      have hi : |(if b = a + 1 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      nlinarith [abs_sub (g (a + 1)) (g a), hg (a + 1), hg a, abs_nonneg (g (a + 1) - g a)]
  have hdgW_int := integrable_sub_mul_of_bound hW hdiff_int hg
  have hlhs : ∫ ω, ((W' ω : ℝ) - (W ω : ℝ)) * g (W ω) ∂P =
      -lam * ∫ ω, ((W ω : ℝ) - μ) * g (W ω) ∂P := by
    rw [integral_mul_condExp_comap_right hW (h := g) hdiff_int hdgW_int,
      integral_congr_ae (hsub_cond.mono fun ω hω ↦ by rw [hω]),
      show (fun ω ↦ (-lam * ((W ω : ℝ) - μ)) * g (W ω)) =
        fun ω ↦ -lam * (((W ω : ℝ) - μ) * g (W ω)) by funext ω; ring, integral_const_mul]
  have hrhs := integral_mul_condExp_comap_right hW (h := fun z : ℤ ↦ g (z + 1) - g z)
    hI_int hIdg_int
  have hcomb := integral_congr_ae hstep_id
  rw [hlhs, integral_sub hF_int hIdg_int, hanti, zero_sub, hrhs] at hcomb
  dsimp only; linarith

private lemma abs_poissonSteinSetSol_extend_bounds {r : ℝ≥0} (hr : r ≠ 0) (Bset : Set ℕ)
    (s : ℤ) :
    let g : ℤ → ℝ := fun z ↦ if s ≤ z then poissonSteinSetSol r Bset (z - s).toNat else 0
    (∀ z : ℤ, |g z| ≤ 1) ∧ (∀ z : ℤ, |g (z + 1) - g z| ≤ 1 / (r : ℝ)) ∧
    (∀ z : ℤ, s ≤ z → (r : ℝ) * g (z + 1) - ((z - s : ℤ) : ℝ) * g z =
      Bset.indicator (fun _ ↦ (1 : ℝ)) (z - s).toNat - (poissonMeasure r).real Bset) := by
  intro g
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hdiff : ∀ k : ℕ, |poissonSteinSetSol r Bset (k + 1) - poissonSteinSetSol r Bset k| ≤
      1 / (r : ℝ) := fun k ↦ (abs_poissonSteinSetSol_succ_sub_le hr Bset k).trans
    (div_le_div_of_nonneg_right (by linarith [exp_pos (-(r : ℝ))]) hr_pos.le)
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp only [g]
    split_ifs <;> [exact (abs_poissonSteinSetSol_le_min hr Bset _).trans (min_le_left _ _); simp]
  · dsimp only [g]
    by_cases h1 : s ≤ z
    · simp only [h1, show s ≤ z + 1 by omega, ↓reduceIte,
        show (z + 1 - s).toNat = (z - s).toNat + 1 by omega]
      exact hdiff (z - s).toNat
    · by_cases h2 : s ≤ z + 1
      · simp only [h1, ↓reduceIte, show z + 1 = s by omega, le_refl, sub_self, Int.toNat_zero,
          poissonSteinSetSol_apply, poissonSteinSol_zero, abs_zero]
        exact div_nonneg zero_le_one hr_pos.le
      · simp only [h1, h2, ↓reduceIte, sub_self, abs_zero]; positivity
  · have hcast : ((z - s : ℤ) : ℝ) = ((z - s).toNat : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ z - s)).symm
    dsimp only [g]
    simp only [hz, show s ≤ z + 1 by omega, ↓reduceIte,
      show (z + 1 - s).toNat = (z - s).toNat + 1 by omega, hcast]
    simpa only [poissonSteinOp_apply] using
      poissonSteinOp_poissonSteinSetSol r Bset (z - s).toNat

private lemma measureReal_lt_shift_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℤ} (hW : Measurable W)
    (hW2 : MemLp (fun ω ↦ (W ω : ℝ)) 2 P) {μ : ℝ} (hμ : ∫ ω, (W ω : ℝ) ∂P = μ)
    {σSq : ℝ≥0} (hσ0 : σSq ≠ 0) (hσ : variance (fun ω ↦ (W ω : ℝ)) P = (σSq : ℝ)) :
    P.real {ω | W ω < translatedPoissonShift μ σSq} ≤ 1 / (σSq : ℝ) := by
  have hσ_pos : 0 < (σSq : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ0)
  let r : ℝ≥0 := translatedPoissonRate μ σSq
  let s : ℤ := translatedPoissonShift μ σSq
  have hr_ge : (σSq : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_translatedPoissonRate μ σSq
  have hr_pos : 0 < (r : ℝ) := lt_of_lt_of_le hσ_pos hr_ge
  have hr_add_s : (r : ℝ) + (s : ℝ) = μ := coe_translatedPoissonRate_add_shift μ σSq
  have hsq_int : Integrable (fun ω ↦ ((W ω : ℝ) - μ) ^ 2) P :=
    (hW2.sub (memLp_const μ)).integrable_sq
  have hmark : (r : ℝ) ^ 2 * P.real {ω | W ω < s} ≤ (σSq : ℝ) := by
    calc (r : ℝ) ^ 2 * P.real {ω | W ω < s}
        = ∫ _ in {ω | W ω < s}, (r : ℝ) ^ 2 ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in {ω | W ω < s}, ((W ω : ℝ) - μ) ^ 2 ∂P :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top P _)) hsq_int.integrableOn
            (hW (MeasurableSet.of_discrete : MeasurableSet {z : ℤ | z < s})) fun ω hω ↦ by
              have hz : (W ω : ℝ) ≤ (s : ℝ) := by exact_mod_cast le_of_lt hω
              nlinarith
      _ ≤ ∫ ω, ((W ω : ℝ) - μ) ^ 2 ∂P :=
          setIntegral_le_integral hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      _ = (σSq : ℝ) := by
          rw [← hμ, ← variance_eq_integral hW2.aestronglyMeasurable.aemeasurable, hσ]
  have hr2_pos : 0 < (r : ℝ) ^ 2 := sq_pos_of_pos hr_pos
  exact ((le_div_iff₀' hr2_pos).mpr hmark).trans
    ((div_le_div_iff₀ hr2_pos hσ_pos).mpr (by nlinarith))

private lemma measureReal_sub_translatedPoissonMeasure_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℤ} (hW : Measurable W)
    (hW2 : MemLp (fun ω ↦ (W ω : ℝ)) 2 P) {μ : ℝ} {σSq : ℝ≥0} (hσ0 : σSq ≠ 0) (A : Set ℤ) :
    let r : ℝ≥0 := translatedPoissonRate μ σSq
    let s : ℤ := translatedPoissonShift μ σSq
    let Bset : Set ℕ := {k : ℕ | (k : ℤ) + s ∈ A}
    let g : ℤ → ℝ := fun z ↦ if s ≤ z then poissonSteinSetSol r Bset (z - s).toNat else 0
    (P.map W).real A - (translatedPoissonMeasure μ σSq).real A =
      ∫ ω, ((r : ℝ) * g (W ω + 1) - ((W ω : ℝ) - (s : ℝ)) * g (W ω)) ∂P +
        ∫ ω in {ω | W ω < s},
          (A.indicator (fun _ ↦ (1 : ℝ)) (W ω) - (poissonMeasure r).real Bset) ∂P := by
  intro r s Bset g
  have hr_ne : r ≠ 0 := NNReal.coe_ne_zero.mp (lt_of_lt_of_le
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ0))
    (by exact_mod_cast le_translatedPoissonRate μ σSq)).ne'
  obtain ⟨hg_bdd, hg_diff, hg_eq⟩ := abs_poissonSteinSetSol_extend_bounds hr_ne Bset s
  have hr_add_s : (r : ℝ) + (s : ℝ) = μ := coe_translatedPoissonRate_add_shift μ σSq
  have hTP_real : (translatedPoissonMeasure μ σSq).real A = (poissonMeasure r).real Bset := by
    rw [translatedPoissonMeasure_def, measureReal_def, measureReal_def,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]; rfl
  have hW_real : (P.map W).real A = P.real (W ⁻¹' A) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hW MeasurableSet.of_discrete]
  have hset_ge : MeasurableSet {ω | s ≤ W ω} :=
    hW (MeasurableSet.of_discrete : MeasurableSet {z : ℤ | s ≤ z})
  have hcompl : ({ω | s ≤ W ω} : Set Ω)ᶜ = {ω | W ω < s} := by ext ω; simp [not_le]
  have hA_int := integrable_comp_of_bound (P := P) hW (A.indicator fun _ ↦ (1 : ℝ)) 1 fun z ↦ by
    by_cases h : z ∈ A <;> simp [h]
  have hind_int : Integrable
      (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (W ω) - (poissonMeasure r).real Bset) P :=
    hA_int.sub (integrable_const _)
  have hdg_int := integrable_comp_of_bound (P := P) hW (fun z : ℤ ↦ g (z + 1) - g z) (1 / (r : ℝ))
    hg_diff
  have hWg_int : Integrable (fun ω ↦ ((W ω : ℝ) - μ) * g (W ω)) P :=
    integrable_sub_mul_of_bound hW ((hW2.integrable one_le_two).sub (integrable_const μ)) hg_bdd
  have hL_int : Integrable
      (fun ω ↦ (r : ℝ) * g (W ω + 1) - ((W ω : ℝ) - (s : ℝ)) * g (W ω)) P := by
    rw [show (fun ω ↦ (r : ℝ) * g (W ω + 1) - ((W ω : ℝ) - (s : ℝ)) * g (W ω)) =
      fun ω ↦ (r : ℝ) * (g (W ω + 1) - g (W ω)) - ((W ω : ℝ) - μ) * g (W ω) by
      funext ω; rw [← hr_add_s]; ring]
    exact (hdg_int.const_mul (r : ℝ)).sub hWg_int
  have hL_lt : ∫ ω in {ω | W ω < s},
      ((r : ℝ) * g (W ω + 1) - ((W ω : ℝ) - (s : ℝ)) * g (W ω)) ∂P = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ ?_
    have hlt : W ω < s := hω
    have hg1 : g (W ω + 1) = 0 := by
      dsimp only [g]; split_ifs with h1 <;> [simp [show W ω + 1 = s by omega]; rfl]
    simp [show g (W ω) = 0 by simp [g, not_le.mpr hlt], hg1]
  have hL_ge : ∫ ω in {ω | s ≤ W ω},
      ((r : ℝ) * g (W ω + 1) - ((W ω : ℝ) - (s : ℝ)) * g (W ω)) ∂P =
      ∫ ω in {ω | s ≤ W ω},
        (A.indicator (fun _ ↦ (1 : ℝ)) (W ω) - (poissonMeasure r).real Bset) ∂P := by
    refine setIntegral_congr_fun hset_ge fun ω hω ↦ ?_
    have heq_ω := hg_eq (W ω) hω; rw [Int.cast_sub] at heq_ω; rw [heq_ω]
    have hs_le : s ≤ W ω := hω
    have hmem : (W ω - s).toNat ∈ Bset ↔ W ω ∈ A := by
      simp only [Bset, mem_ofPred_eq, Int.toNat_of_nonneg (by omega : 0 ≤ W ω - s),
        sub_add_cancel]
    by_cases hA : W ω ∈ A <;> [simp [hA, hmem.mpr hA]; simp [hA, mt hmem.mp hA]]
  have hsplit_L := integral_add_compl hset_ge hL_int
  have hsplit_I := integral_add_compl hset_ge hind_int
  rw [hcompl, hL_lt, add_zero, hL_ge] at hsplit_L; rw [hcompl] at hsplit_I
  have htot_I : ∫ ω, (A.indicator (fun _ ↦ (1 : ℝ)) (W ω) - (poissonMeasure r).real Bset) ∂P =
      (P.map W).real A - (translatedPoissonMeasure μ σSq).real A := by
    rw [integral_sub hA_int (integrable_const _),
      congrArg (integral P) (show (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (W ω)) =
        (W ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) by funext ω; by_cases h : W ω ∈ A <;> simp [h]),
      integral_indicator_const _ (hW MeasurableSet.of_discrete), smul_eq_mul, mul_one,
      integral_const, probReal_univ, one_smul, ← hW_real, hTP_real]
  linarith

/-- **Röllin's Translated Poisson Approximation Theorem (Röllin, 2007)** via exchangeable
pairs: if `(W, W')` is an integer-valued exchangeable pair with finite second moment, mean `μ`,
variance `σSq`, linear regression `P[W' - μ | σ(W)] = (1 - lam) * (W - μ)` with `0 < lam`, and
nearest-neighbor increments `W' - W ∈ {-1, 0, 1}` almost surely, then the probability-scale total
variation distance between `P.map W` and `TP(μ, σSq)` is at most
`√(Var(S)) / (lam * σSq) + 2 / σSq`, where `S = P[1_{W' = W + 1} | σ(W)]`. -/
theorem probTvDist_map_translatedPoissonMeasure_le_of_exchangeablePair
    {Ω : Type*} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W W' : Ω → ℤ} (hexch : IsExchangeablePair P W W')
    (hW2 : MemLp (fun ω ↦ (W ω : ℝ)) 2 P)
    {μ : ℝ} (hμ : ∫ ω, (W ω : ℝ) ∂P = μ)
    {σSq : ℝ≥0} (hσ : variance (fun ω ↦ (W ω : ℝ)) P = (σSq : ℝ))
    {lam : ℝ} (hlam : 0 < lam)
    (hlin : P[fun ω ↦ (W' ω : ℝ) - μ | MeasurableSpace.comap W inferInstance] =ᵐ[P]
      fun ω ↦ (1 - lam) * ((W ω : ℝ) - μ))
    (hstep : ∀ᵐ ω ∂P, W' ω - W ω = -1 ∨ W' ω - W ω = 0 ∨ W' ω - W ω = 1) :
    let S : Ω → ℝ := P[fun ω ↦ if W' ω = W ω + 1 then (1 : ℝ) else 0 |
      MeasurableSpace.comap W inferInstance]
    probTvDist (P.map W) (translatedPoissonMeasure μ σSq) ≤
      Real.sqrt (variance S P) / (lam * (σSq : ℝ)) + 2 / (σSq : ℝ) := by
  intro S
  obtain ⟨hW, hW', -⟩ := isExchangeablePair_iff.mp hexch
  have : IsProbabilityMeasure (P.map W) := ⟨by rw [Measure.map_apply hW MeasurableSet.univ]; simp⟩
  by_cases hσ0 : σSq = 0
  · subst hσ0
    have hae : (fun ω ↦ (W ω : ℝ)) =ᵐ[P] fun _ ↦ μ := by
      filter_upwards [ae_eq_integral_of_variance_eq_zero hW2 (by simpa using hσ)] with ω hω
      simpa [hμ] using hω
    obtain ⟨ω₀, hω₀⟩ : ∃ ω₀ : Ω, (W ω₀ : ℝ) = μ := hae.exists
    have hW_ae : W =ᵐ[P] fun _ ↦ W ω₀ := by
      filter_upwards [hae] with ω hω; exact_mod_cast (hω.trans hω₀.symm)
    rw [show P.map W = Measure.dirac (W ω₀) by
      rw [Measure.map_congr hW_ae, Measure.map_const, measure_univ, one_smul],
      ← hω₀, translatedPoissonMeasure_int_zero, probTvDist_self]
    positivity
  · have hσ_pos : 0 < (σSq : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ0)
    let r : ℝ≥0 := translatedPoissonRate μ σSq
    let s : ℤ := translatedPoissonShift μ σSq
    have hr_ge : (σSq : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_translatedPoissonRate μ σSq
    have hr_pos : 0 < (r : ℝ) := lt_of_lt_of_le hσ_pos hr_ge
    have hr_ne : r ≠ 0 := NNReal.coe_ne_zero.mp hr_pos.ne'
    have hr_add_s : (r : ℝ) + (s : ℝ) = μ := coe_translatedPoissonRate_add_shift μ σSq
    have hfrac_lt : (r : ℝ) - (σSq : ℝ) < 1 := by
      simp [r, coe_translatedPoissonRate, Int.fract_lt_one]
    have hfrac_nn : 0 ≤ (r : ℝ) - (σSq : ℝ) := by simp [r, coe_translatedPoissonRate]
    have hS2 : MemLp S 2 P :=
      (MemLp.of_bound (f := fun ω ↦ if W' ω = W ω + 1 then (1 : ℝ) else 0)
        ((Measurable.of_discrete (f := fun p : ℤ × ℤ ↦ if p.2 = p.1 + 1 then (1 : ℝ) else 0)).comp
          (hW.prodMk hW')).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)).condExp
        one_le_two
    have hS_int : ∫ ω, S ω ∂P = lam * (σSq : ℝ) :=
      (integral_condExp hW.comap_le).trans
        (integral_indicator_step_eq_of_exchangeable hexch hW2 hμ hσ hlin hstep)
    have hprob_lt := measureReal_lt_shift_le hW hW2 hμ hσ0 hσ
    refine probTvDist_le_of_forall_measurableSet (by positivity) fun A _ ↦ ?_
    let Bset : Set ℕ := {k : ℕ | (k : ℤ) + s ∈ A}
    let g : ℤ → ℝ := fun z ↦ if s ≤ z then poissonSteinSetSol r Bset (z - s).toNat else 0
    obtain ⟨hg_bdd, hg_diff, -⟩ := abs_poissonSteinSetSol_extend_bounds hr_ne Bset s
    have hS_dg : ∫ ω, S ω * (g (W ω + 1) - g (W ω)) ∂P =
        lam * ∫ ω, ((W ω : ℝ) - μ) * g (W ω) ∂P :=
      translatedPoisson_stein_id_of_step hexch hW2 hlin hstep hg_bdd
    have hWg_int : Integrable (fun ω ↦ ((W ω : ℝ) - μ) * g (W ω)) P :=
      integrable_sub_mul_of_bound hW ((hW2.integrable one_le_two).sub (integrable_const μ)) hg_bdd
    have hdg_int := integrable_comp_of_bound (P := P) hW (fun z : ℤ ↦ g (z + 1) - g z)
      (1 / (r : ℝ)) hg_diff
    have hSdg_int : Integrable (fun ω ↦ S ω * (g (W ω + 1) - g (W ω))) P :=
      hS2.integrable_mul (MemLp.of_bound (p := 2) (f := fun ω ↦ g (W ω + 1) - g (W ω))
        ((Measurable.of_discrete (f := fun z : ℤ ↦ g (z + 1) - g z)).comp hW).aestronglyMeasurable
        (1 / (r : ℝ)) (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_diff (W ω)))
    have hop_eq : ∫ ω, ((r : ℝ) * g (W ω + 1) - ((W ω : ℝ) - (s : ℝ)) * g (W ω)) ∂P =
        ((r : ℝ) - (σSq : ℝ)) * ∫ ω, (g (W ω + 1) - g (W ω)) ∂P -
          lam⁻¹ * ∫ ω, (S ω - lam * (σSq : ℝ)) * (g (W ω + 1) - g (W ω)) ∂P := by
      have hS_split : ∫ ω, (S ω - lam * (σSq : ℝ)) * (g (W ω + 1) - g (W ω)) ∂P =
          ∫ ω, S ω * (g (W ω + 1) - g (W ω)) ∂P -
            lam * (σSq : ℝ) * ∫ ω, (g (W ω + 1) - g (W ω)) ∂P := by
        rw [show (fun ω ↦ (S ω - lam * (σSq : ℝ)) * (g (W ω + 1) - g (W ω))) =
          fun ω ↦ S ω * (g (W ω + 1) - g (W ω)) - lam * (σSq : ℝ) * (g (W ω + 1) - g (W ω)) by
          funext ω; ring, integral_sub hSdg_int (hdg_int.const_mul _), integral_const_mul]
      rw [show (fun ω ↦ (r : ℝ) * g (W ω + 1) - ((W ω : ℝ) - (s : ℝ)) * g (W ω)) =
        fun ω ↦ (r : ℝ) * (g (W ω + 1) - g (W ω)) - ((W ω : ℝ) - μ) * g (W ω) by
        funext ω; rw [← hr_add_s]; ring,
        integral_sub (hdg_int.const_mul (r : ℝ)) hWg_int, integral_const_mul, hS_split, hS_dg]
      field_simp [hlam.ne']; ring
    have hterm1 : |((r : ℝ) - (σSq : ℝ)) * ∫ ω, (g (W ω + 1) - g (W ω)) ∂P| ≤ 1 / (σSq : ℝ) := by
      refine (by rw [abs_mul, abs_of_nonneg hfrac_nn, div_eq_mul_inv]; exact
        mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
          ((integral_mono hdg_int.abs (integrable_const _)
            fun ω ↦ hg_diff (W ω)).trans_eq (by simp))) hfrac_nn :
        _ ≤ ((r : ℝ) - (σSq : ℝ)) / (r : ℝ)).trans
        ((div_le_div_of_nonneg_right hfrac_lt.le hr_pos.le).trans
          (one_div_le_one_div_of_le hσ_pos hr_ge))
    have hterm2 : |lam⁻¹ * ∫ ω, (S ω - lam * (σSq : ℝ)) * (g (W ω + 1) - g (W ω)) ∂P| ≤
        Real.sqrt (variance S P) / (lam * (σSq : ℝ)) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hlam)]
      have hcs := abs_integral_sub_mul_le_sqrt_variance_mul hS2
        ((Measurable.of_discrete (f := fun z : ℤ ↦ g (z + 1) - g z)).comp hW).aestronglyMeasurable
        (by positivity : 0 ≤ 1 / (r : ℝ)) (Eventually.of_forall fun ω ↦ hg_diff (W ω))
      rw [hS_int] at hcs
      refine (mul_le_mul_of_nonneg_left hcs (inv_pos.mpr hlam).le).trans ?_
      rw [show lam⁻¹ * (Real.sqrt (variance S P) * (1 / (r : ℝ))) =
        Real.sqrt (variance S P) / (lam * (r : ℝ)) by field_simp [hlam.ne', hr_pos.ne']]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (mul_pos hlam hσ_pos)
        (mul_le_mul_of_nonneg_left hr_ge hlam.le)
    have hterm3 : |∫ ω in {ω | W ω < s},
        (A.indicator (fun _ ↦ (1 : ℝ)) (W ω) - (poissonMeasure r).real Bset) ∂P| ≤
        1 / (σSq : ℝ) := by
      have hbd : ∀ z : ℤ, |A.indicator (fun _ ↦ (1 : ℝ)) z - (poissonMeasure r).real Bset| ≤ 1 := by
        intro z
        have h0 : 0 ≤ (poissonMeasure r).real Bset := measureReal_nonneg
        have h1 : (poissonMeasure r).real Bset ≤ 1 := measureReal_le_one
        by_cases hA : z ∈ A <;>
          [rw [Set.indicator_of_mem hA]; rw [Set.indicator_of_notMem hA]] <;>
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hint_lt := (integrable_comp_of_bound (P := P) hW
        (fun z : ℤ ↦ A.indicator (fun _ ↦ (1 : ℝ)) z - (poissonMeasure r).real Bset) 1
        hbd).integrableOn (s := {ω | W ω < s})
      exact (abs_integral_le_integral_abs.trans
        (setIntegral_mono_on hint_lt.abs (integrableOn_const (measure_ne_top P _))
          (hW (MeasurableSet.of_discrete : MeasurableSet {z : ℤ | z < s}))
          fun ω _ ↦ hbd (W ω))).trans (by simpa using hprob_lt)
    rw [measureReal_sub_translatedPoissonMeasure_eq hW hW2 hσ0 A, hop_eq]
    have htri1 := abs_add_le
      (((r : ℝ) - (σSq : ℝ)) * ∫ ω, (g (W ω + 1) - g (W ω)) ∂P -
        lam⁻¹ * ∫ ω, (S ω - lam * (σSq : ℝ)) * (g (W ω + 1) - g (W ω)) ∂P)
      (∫ ω in {ω | W ω < s},
        (A.indicator (fun _ ↦ (1 : ℝ)) (W ω) - (poissonMeasure r).real Bset) ∂P)
    have htri2 := abs_sub
      (((r : ℝ) - (σSq : ℝ)) * ∫ ω, (g (W ω + 1) - g (W ω)) ∂P)
      (lam⁻¹ * ∫ ω, (S ω - lam * (σSq : ℝ)) * (g (W ω + 1) - g (W ω)) ∂P)
    linarith [show 1 / (σSq : ℝ) + 1 / (σSq : ℝ) = 2 / (σSq : ℝ) by ring]

/-- Concrete non-degenerate positive witness for Röllin's translated Poisson approximation theorem:
two independent fair Bernoulli trials `X₀, X₁ ∈ {0, 1}` with sum `W = X₀ + X₁` and single-coordinate
resampling `W'` form a non-degenerate exchangeable pair with `μ = 1`, `σ² = 1/2`, `lam = 1/2`,
nearest-neighbor steps `W' - W ∈ {-1, 0, 1}`, and `0 < probTvDist (P.map W) (TP(1, 1/2))`. -/
theorem exists_nontrivial_translatedPoisson_exchangeablePair_witness :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m₀ : MeasurableSpace Ω) (P : @Measure Ω m₀)
      (_ : IsProbabilityMeasure P) (W W' : Ω → ℤ) (μ : ℝ) (σSq : ℝ≥0) (lam : ℝ),
      0 < σSq ∧ 0 < lam ∧
      IsExchangeablePair P W W' ∧
      MemLp (fun ω ↦ (W ω : ℝ)) 2 P ∧
      ∫ ω, (W ω : ℝ) ∂P = μ ∧
      variance (fun ω ↦ (W ω : ℝ)) P = (σSq : ℝ) ∧
      (P[fun ω ↦ (W' ω : ℝ) - μ | MeasurableSpace.comap W inferInstance] =ᵐ[P]
        fun ω ↦ (1 - lam) * ((W ω : ℝ) - μ)) ∧
      (∀ᵐ ω ∂P, W' ω - W ω = -1 ∨ W' ω - W ω = 0 ∨ W' ω - W ω = 1) ∧
      0 < probTvDist (P.map W) (translatedPoissonMeasure μ σSq) ∧
      let S : Ω → ℝ := P[fun ω ↦ if W' ω = W ω + 1 then (1 : ℝ) else 0 |
        MeasurableSpace.comap W inferInstance]
      probTvDist (P.map W) (translatedPoissonMeasure μ σSq) ≤
        Real.sqrt (variance S P) / (lam * (σSq : ℝ)) + 2 / (σSq : ℝ) := by
  let Ω := Bool × Bool × Bool × Bool
  let P : Measure Ω := (16⁻¹ : ℝ≥0∞) • Measure.count
  have hP_prob : IsProbabilityMeasure P := ⟨by
    have hcard : Fintype.card Ω = 16 := by decide
    rw [show P univ = (16⁻¹ : ℝ≥0∞) * (Fintype.card Ω : ℝ≥0∞) by
      simp [P, smul_apply, smul_eq_mul, Measure.count_univ], hcard]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let b2n : Bool → ℕ := fun b ↦ if b then 1 else 0
  let Wn : Ω → ℕ := fun ω ↦ b2n ω.1 + b2n ω.2.1
  let Wn' : Ω → ℕ := fun ω ↦ if ω.2.2.1 then b2n ω.2.2.2 + b2n ω.2.1 else b2n ω.1 + b2n ω.2.2.2
  let W : Ω → ℤ := fun ω ↦ (Wn ω : ℤ)
  let W' : Ω → ℤ := fun ω ↦ (Wn' ω : ℤ)
  have hP_int (f : Ω → ℝ) : ∫ ω, f ω ∂P = (16 : ℝ)⁻¹ * ∑ ω : Ω, f ω := by
    rw [integral_smul_measure, integral_fintype (μ := Measure.count) (f := f) Integrable.of_finite]
    simp only [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Measure.real_def]
    congr 1; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Measure.count_singleton, ENNReal.toReal_one, one_mul]
  have hexch : IsExchangeablePair P W W' := by
    refine isExchangeablePair_intCast_of_nat
      (isExchangeablePair_of_map_eq_of_abs_sub_le_one_nat Measurable.of_discrete
        Measurable.of_discrete ?_ ?_)
    · apply Measure.ext_of_singleton; intro k
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.count_apply_finite' (Set.toFinite _) MeasurableSet.of_discrete,
        Measure.count_apply_finite' (Set.toFinite _) MeasurableSet.of_discrete]
      congr 2
      rw [show (Set.toFinite (Wn ⁻¹' {k})).toFinset =
          Finset.univ.filter fun ω : Ω ↦ Wn ω = k by ext ω; simp,
        show (Set.toFinite (Wn' ⁻¹' {k})).toFinset =
          Finset.univ.filter fun ω : Ω ↦ Wn' ω = k by ext ω; simp]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk <;> try decide
      rw [Finset.filter_eq_empty_iff.mpr fun ⟨x, y, _, _⟩ _ ↦ by
          cases x <;> cases y <;> simp [Wn, b2n] <;> omega,
        Finset.filter_eq_empty_iff.mpr fun ⟨x, y, i, z⟩ _ ↦ by
          cases x <;> cases y <;> cases i <;> cases z <;> simp [Wn', b2n] <;> omega]
    · exact Eventually.of_forall fun ⟨x, y, i, z⟩ ↦ by
        cases x <;> cases y <;> cases i <;> cases z <;> simp [Wn, Wn', b2n]
  have hW2 : MemLp (fun ω ↦ (W ω : ℝ)) 2 P :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 2
      (Eventually.of_forall fun ⟨x, y, _, _⟩ ↦ by cases x <;> cases y <;> simp [W, Wn, b2n])
  have hμ : ∫ ω, (W ω : ℝ) ∂P = 1 := by
    rw [hP_int, show ∑ ω : Ω, (W ω : ℝ) = 16 by
      simp only [Ω, Fintype.sum_prod_type, Fintype.sum_bool, W, Wn, b2n]; norm_num]; norm_num
  have hσ : variance (fun ω ↦ (W ω : ℝ)) P = ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hμ, hP_int,
      show ∑ ω : Ω, ((W ω : ℝ) - 1) ^ 2 = 8 by
        simp only [Ω, Fintype.sum_prod_type, Fintype.sum_bool, W, Wn, b2n]; norm_num]; norm_num
  have hstep : ∀ᵐ ω ∂P, W' ω - W ω = -1 ∨ W' ω - W ω = 0 ∨ W' ω - W ω = 1 :=
    Eventually.of_forall fun ⟨x, y, i, z⟩ ↦ by
      cases x <;> cases y <;> cases i <;> cases z <;> simp [W, W', Wn, Wn', b2n]
  have hlin : P[fun ω ↦ (W' ω : ℝ) - 1 | MeasurableSpace.comap W inferInstance] =ᵐ[P]
      fun ω ↦ (1 - (1 / 2 : ℝ)) * ((W ω : ℝ) - 1) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq Measurable.of_discrete.comap_le
      Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_
      ((Measurable.of_discrete (f := fun z : ℤ ↦ (1 - (1 / 2 : ℝ)) * ((z : ℝ) - 1)).comp
        (comap_measurable W)).stronglyMeasurable).aestronglyMeasurable).symm
    rintro s ⟨t, -, rfl⟩ _
    rw [← integral_indicator (Measurable.of_discrete (MeasurableSet.of_discrete : MeasurableSet t)),
      ← integral_indicator (Measurable.of_discrete (MeasurableSet.of_discrete : MeasurableSet t)),
      hP_int, hP_int]
    congr 1; classical
    simp only [Ω, Fintype.sum_prod_type, Fintype.sum_bool, Set.indicator_apply, Set.mem_preimage,
      W, W', Wn, Wn', b2n]
    by_cases h0 : (0 : ℤ) ∈ t <;> by_cases h1 : (1 : ℤ) ∈ t <;> by_cases h2 : (2 : ℤ) ∈ t <;>
      simp [h0, h1, h2] <;> norm_num
  have hpos_tv : 0 < probTvDist (P.map W) (translatedPoissonMeasure 1 (1 / 2 : ℝ≥0)) := by
    have hdiff := abs_measureReal_sub_le_probTvDist (P.map W)
      (translatedPoissonMeasure 1 (1 / 2 : ℝ≥0)) (B := {3}) MeasurableSet.of_discrete
    have hW3 : (P.map W).real {3} = 0 := by
      rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton 3),
        show W ⁻¹' {3} = ∅ by ext ⟨x, y, _, _⟩; cases x <;> cases y <;> simp [W, Wn, b2n],
        measure_empty, ENNReal.toReal_zero]
    have hTP3 : 0 < (translatedPoissonMeasure 1 (1 / 2 : ℝ≥0)).real {3} := by
      rw [translatedPoissonMeasure_def, show translatedPoissonShift 1 (1 / 2 : ℝ≥0) = 0 by
          rw [translatedPoissonShift_def]; norm_num,
        show translatedPoissonRate 1 (1 / 2 : ℝ≥0) = 1 by
          ext; rw [coe_translatedPoissonRate]; norm_num,
        measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton 3),
        show (fun n : ℕ ↦ (n : ℤ) + 0) ⁻¹' {3} = {3} by ext n; simp; omega, ← measureReal_def]
      exact poissonMeasure_real_singleton_pos 3 one_pos
    rw [hW3, zero_sub, abs_neg, abs_of_pos hTP3] at hdiff
    exact lt_of_lt_of_le hTP3 hdiff
  exact ⟨Ω, inferInstance, inferInstance, P, hP_prob, W, W', 1, (1 / 2 : ℝ≥0), 1 / 2,
    by norm_num, by norm_num, hexch, hW2, hμ, hσ, hlin, hstep, hpos_tv,
    probTvDist_map_translatedPoissonMeasure_le_of_exchangeablePair
      hexch hW2 hμ hσ (by norm_num) hlin hstep⟩

end RollinTranslatedPoisson

end ProbabilityTheory
