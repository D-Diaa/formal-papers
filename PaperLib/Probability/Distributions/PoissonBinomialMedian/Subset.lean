module

public import PaperLib.Probability.Distributions.PoissonBinomialCond
public import PaperLib.Probability.Percolation.CorrelationInequality
public import Mathlib.Probability.ConditionalProbability

/-!
# Poisson Subset Model, Rejective Sampling, and Conditional Monotonicity

This module develops the Poisson subset model on `Finset ι`, rejective (fixed-size conditional)
sampling, and conditional monotonicity across cardinality fibers:

1. **Poisson subset measure (`ProbabilityTheory.poissonSubsetMeasure`)**: the independent Bernoulli
   subset law on `Finset ι`, singleton masses, normalization, cardinality pushforward to
   `TauCeti.Probability.poissonBinomialMeasure`, coordinate independence, complement duality,
   measure-preserving bridge from `ProbabilityTheory.bernoulliProdMeasure`, and Harris–FKG
   positive-correlation inequalities on `Finset ι`.
2. **Rejective sampling measure (`ProbabilityTheory.rejectiveMeasure`)**: conditioning
   `poissonSubsetMeasure p` on fixed cardinality `S`, singleton mass formulas, exact support
   characterization and non-nullity when `∑ i, (p i : ℝ) = S`, probability-measure instances
   (including `S = 0`, `S = Fintype.card ι`, and `IsEmpty ι`), complement duality, and law of
   total expectation/probability decompositions.
3. **Conditional monotonicity**: for increasing events `E` (and monotone observables `f`),
   `(rejectiveMeasure p T).real E ≤ (rejectiveMeasure p (T + 1)).real E` via the exact `Q_{A,B}`
   complement-pairing bijection on `(s ∩ t, s ∆ t)`, together with interval (`T₁ ≤ T₂`) and dual
   decreasing/antitone bounds.

## Main declarations

- `ProbabilityTheory.poissonSubsetMeasure`, `ProbabilityTheory.poissonSubsetMeasure_def`,
  `ProbabilityTheory.poissonSubsetMeasure_apply`,
  `ProbabilityTheory.poissonSubsetMeasure_singleton`,
  `ProbabilityTheory.poissonSubsetMeasure_real_singleton`,
  `ProbabilityTheory.poissonSubsetMeasure_real_apply`,
  `ProbabilityTheory.isProbabilityMeasure_poissonSubsetMeasure`,
  `ProbabilityTheory.integrable_poissonSubsetMeasure`,
  `ProbabilityTheory.integral_poissonSubsetMeasure`,
  `ProbabilityTheory.map_card_poissonSubsetMeasure`,
  `ProbabilityTheory.poissonSubsetMeasure_const_binomial`,
  `ProbabilityTheory.map_compl_poissonSubsetMeasure`,
  `ProbabilityTheory.map_filter_true_bernoulliProdMeasure`,
  `ProbabilityTheory.measurePreserving_filter_true_bernoulliProdMeasure`,
  `ProbabilityTheory.hasLaw_indicator_poissonSubsetMeasure`,
  `ProbabilityTheory.iIndepFun_indicator_poissonSubsetMeasure`,
  `ProbabilityTheory.integral_mul_ge_poissonSubsetMeasure_of_monotone`,
  `ProbabilityTheory.integral_mul_ge_poissonSubsetMeasure_of_antitone`,
  `ProbabilityTheory.poissonSubsetMeasure_real_mul_le_inter_of_isUpperSet`,
  `ProbabilityTheory.poissonSubsetMeasure_real_mul_le_inter_of_isLowerSet`.
- `ProbabilityTheory.rejectiveMeasure`, `ProbabilityTheory.rejectiveMeasure_def`,
  `ProbabilityTheory.isFiniteMeasure_rejectiveMeasure`,
  `ProbabilityTheory.rejectiveMeasure_apply`, `ProbabilityTheory.rejectiveMeasure_real_apply`,
  `ProbabilityTheory.rejectiveMeasure_singleton_of_card_ne`,
  `ProbabilityTheory.rejectiveMeasure_real_singleton_of_card_ne`,
  `ProbabilityTheory.rejectiveMeasure_singleton_of_card_eq`,
  `ProbabilityTheory.rejectiveMeasure_real_singleton_of_card_eq`,
  `ProbabilityTheory.rejectiveMeasure_real_singleton`,
  `ProbabilityTheory.poissonSubsetMeasure_card_eq_poissonBinomialMeasure`,
  `ProbabilityTheory.poissonSubsetMeasure_card_ne_zero_iff`,
  `ProbabilityTheory.poissonSubsetMeasure_card_ne_zero_of_sum_eq`,
  `ProbabilityTheory.isProbabilityMeasure_rejectiveMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_rejectiveMeasure_of_sum_eq`,
  `ProbabilityTheory.rejectiveMeasure_zero_of_sum_zero`,
  `ProbabilityTheory.rejectiveMeasure_card_of_sum_card`,
  `ProbabilityTheory.rejectiveMeasure_of_isEmpty`, `ProbabilityTheory.integral_rejectiveMeasure`,
  `ProbabilityTheory.map_compl_rejectiveMeasure`,
  `ProbabilityTheory.integral_poissonSubsetMeasure_eq_sum_rejectiveMeasure`,
  `ProbabilityTheory.poissonSubsetMeasure_real_eq_sum_rejectiveMeasure`.
- `ProbabilityTheory.rejectiveMeasure_real_mono_of_isUpperSet`,
  `ProbabilityTheory.rejectiveMeasure_real_anti_of_isLowerSet`,
  `ProbabilityTheory.rejectiveMeasure_real_le_of_le_of_isUpperSet`,
  `ProbabilityTheory.rejectiveMeasure_real_le_of_le_of_isLowerSet`,
  `ProbabilityTheory.integral_rejectiveMeasure_mono_of_monotone`,
  `ProbabilityTheory.integral_rejectiveMeasure_anti_of_antitone`,
  `ProbabilityTheory.integral_rejectiveMeasure_le_of_le_of_monotone`,
  `ProbabilityTheory.integral_rejectiveMeasure_le_of_le_of_antitone`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Poisson subset model and Harris–FKG on `Finset ι` -/

section PoissonSubset

variable {ι : Type*} [Fintype ι]

/-- The Poisson subset probability measure on `Finset ι` associated with success probabilities
`p : ι → unitInterval`, assigning weight `∏ i ∈ A, p i * ∏ i ∉ A, (1 - p i)` to each
subset `A : Finset ι`. -/
def poissonSubsetMeasure (p : ι → unitInterval) : Measure (Finset ι) :=
  ∑ A : Finset ι, (TauCeti.Probability.poissonBinomialWeight p A : ℝ≥0∞) • Measure.dirac A

/-- Definitional expansion of `ProbabilityTheory.poissonSubsetMeasure`. -/
lemma poissonSubsetMeasure_def (p : ι → unitInterval) :
    poissonSubsetMeasure p =
      ∑ A : Finset ι, (TauCeti.Probability.poissonBinomialWeight p A : ℝ≥0∞) • Measure.dirac A :=
  rfl

/-- Evaluation of `poissonSubsetMeasure p` on any event `E : Set (Finset ι)`. -/
theorem poissonSubsetMeasure_apply (p : ι → unitInterval) (E : Set (Finset ι)) :
    poissonSubsetMeasure p E =
      ∑ A : Finset ι,
        E.indicator (fun A ↦ (TauCeti.Probability.poissonBinomialWeight p A : ℝ≥0∞)) A := by
  rw [poissonSubsetMeasure_def, _root_.sum_apply]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp only [_root_.smul_apply, Measure.dirac_apply' _ (Set.to_countable E).measurableSet,
    smul_eq_mul, Set.indicator, Pi.one_apply]
  by_cases hA : A ∈ E <;> simp [hA]

/-- Singleton `ℝ≥0∞` mass of `poissonSubsetMeasure p`. -/
@[simp]
theorem poissonSubsetMeasure_singleton (p : ι → unitInterval) (A : Finset ι) :
    poissonSubsetMeasure p {A} = (TauCeti.Probability.poissonBinomialWeight p A : ℝ≥0∞) := by
  rw [poissonSubsetMeasure_apply, Finset.sum_eq_single A]
  · simp
  · intro B _ hBA; simp [Set.mem_singleton_iff, hBA]
  · simp

/-- Singleton real probability of `poissonSubsetMeasure p`. -/
@[simp]
theorem poissonSubsetMeasure_real_singleton (p : ι → unitInterval) (A : Finset ι) :
    (poissonSubsetMeasure p).real {A} = (TauCeti.Probability.poissonBinomialWeight p A : ℝ) := by
  simp [measureReal_def]

/-- Evaluation of `(poissonSubsetMeasure p).real` on any event `E : Set (Finset ι)`. -/
theorem poissonSubsetMeasure_real_apply (p : ι → unitInterval) (E : Set (Finset ι)) :
    (poissonSubsetMeasure p).real E =
      ∑ A : Finset ι,
        E.indicator (fun A ↦ (TauCeti.Probability.poissonBinomialWeight p A : ℝ)) A := by
  rw [measureReal_def, poissonSubsetMeasure_apply,
    ENNReal.toReal_sum (fun A _ ↦ by by_cases hA : A ∈ E <;> simp [hA])]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases hA : A ∈ E <;> simp [hA]

/-- `poissonSubsetMeasure p` is a probability measure. -/
instance isProbabilityMeasure_poissonSubsetMeasure (p : ι → unitInterval) :
    IsProbabilityMeasure (poissonSubsetMeasure p) where
  measure_univ := by
    rw [poissonSubsetMeasure_apply]
    simp only [Set.indicator_univ]
    norm_cast
    exact TauCeti.Probability.sum_poissonBinomialWeight p

/-- Every function on `Finset ι` is integrable under `poissonSubsetMeasure p`. -/
theorem integrable_poissonSubsetMeasure {E : Type*} [SeminormedAddGroup E]
    (f : Finset ι → E) (p : ι → unitInterval) : Integrable f (poissonSubsetMeasure p) := by
  rw [poissonSubsetMeasure_def]
  exact integrable_finsetSum_measure.mpr fun A _ ↦
    (integrable_dirac (by simp)).smul_measure (by simp)

/-- Integration against `poissonSubsetMeasure p` is a finite sum over `Finset ι`. -/
theorem integral_poissonSubsetMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Finset ι → E) (p : ι → unitInterval) :
    ∫ A, f A ∂poissonSubsetMeasure p =
      ∑ A : Finset ι, (TauCeti.Probability.poissonBinomialWeight p A : ℝ) • f A := by
  rw [poissonSubsetMeasure_def, integral_finsetSum_measure]
  · simp [NNReal.smul_def]
  · exact fun A _ ↦ (integrable_dirac (by simp)).smul_measure (by simp)

/-- Pushing `poissonSubsetMeasure p` forward along `Finset.card` yields
`TauCeti.Probability.poissonBinomialMeasure p`. -/
@[simp]
theorem map_card_poissonSubsetMeasure (p : ι → unitInterval) :
    (poissonSubsetMeasure p).map Finset.card = TauCeti.Probability.poissonBinomialMeasure p := by
  classical
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k),
    poissonSubsetMeasure_apply, TauCeti.Probability.poissonBinomialMeasure_singleton,
    Finset.powersetCard_eq_filter, Finset.powerset_univ, Finset.sum_filter]
  exact Finset.sum_congr rfl fun A _ ↦ by by_cases hA : A.card = k <;> simp [hA]

/-- Under constant success probabilities `q`, the cardinality under `poissonSubsetMeasure` has
law `Bin(Fintype.card ι, q)`. -/
theorem poissonSubsetMeasure_const_binomial (q : unitInterval) :
    (poissonSubsetMeasure (fun _ : ι ↦ q)).map Finset.card = binomial (Fintype.card ι) q := by
  rw [map_card_poissonSubsetMeasure, TauCeti.Probability.poissonBinomialMeasure_const]

/-- Pushing `poissonSubsetMeasure p` forward along subset complementation `A ↦ Aᶜ` flips the
success probabilities to `1 - p i`. -/
theorem map_compl_poissonSubsetMeasure [DecidableEq ι] (p : ι → unitInterval) :
    (poissonSubsetMeasure p).map (compl : Finset ι → Finset ι) =
      poissonSubsetMeasure (fun i ↦ unitInterval.symm (p i)) := by
  refine Measure.ext_of_singleton fun A ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton A)]
  have hpre : (compl : Finset ι → Finset ι) ⁻¹' {A} = {Aᶜ} := by
    ext B; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, compl_compl], fun h ↦ by rw [h, compl_compl]⟩
  rw [hpre, poissonSubsetMeasure_singleton, poissonSubsetMeasure_singleton]
  congr 1; simp [TauCeti.Probability.poissonBinomialWeight_def, mul_comm]

/-- Pushing `bernoulliProdMeasure p` forward along `ω ↦ Finset.univ.filter (ω · = true)` yields
`poissonSubsetMeasure p`. -/
theorem map_filter_true_bernoulliProdMeasure (p : ι → unitInterval) :
    (bernoulliProdMeasure p).map (fun ω : ι → Bool ↦ Finset.univ.filter fun i ↦ ω i = true) =
      poissonSubsetMeasure p := by
  classical
  let f : (ι → Bool) → Finset ι := fun ω ↦ Finset.univ.filter fun i ↦ ω i = true
  refine Measure.ext_of_singleton fun A ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton A),
    poissonSubsetMeasure_singleton]
  let ωA : ι → Bool := fun i ↦ decide (i ∈ A)
  have hpre : f ⁻¹' {A} = {ωA} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, f, ωA, Finset.ext_iff,
      Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
    exact forall_congr' fun i ↦ by cases ω i <;> by_cases hi : i ∈ A <;> simp [hi]
  rw [hpre, bernoulliProdMeasure_singleton, TauCeti.Probability.poissonBinomialWeight_def]
  push_cast
  rw [← Finset.prod_compl_mul_prod A, mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [ωA, hi]
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [ωA, Finset.mem_compl.mp hi]

/-- The map `ω ↦ Finset.univ.filter (ω · = true)` is measure-preserving from
`bernoulliProdMeasure p` to `poissonSubsetMeasure p`. -/
theorem measurePreserving_filter_true_bernoulliProdMeasure (p : ι → unitInterval) :
    MeasurePreserving (fun ω : ι → Bool ↦ Finset.univ.filter fun i ↦ ω i = true)
      (bernoulliProdMeasure p) (poissonSubsetMeasure p) :=
  ⟨measurable_of_countable _, map_filter_true_bernoulliProdMeasure p⟩

/-- Under `poissonSubsetMeasure p`, each indicator `A ↦ if i ∈ A then 1 else 0` has law
`Ber(1, 0, p i)`. -/
theorem hasLaw_indicator_poissonSubsetMeasure [DecidableEq ι] (p : ι → unitInterval) (i : ι) :
    HasLaw (fun A : Finset ι ↦ if i ∈ A then (1 : ℕ) else 0) Ber((1 : ℕ), 0, p i)
      (poissonSubsetMeasure p) := by
  have hind : (fun A : Finset ι ↦ if i ∈ A then (1 : ℕ) else 0) ∘
      (fun ω : ι → Bool ↦ Finset.univ.filter fun j ↦ ω j = true) =
      fun ω : ι → Bool ↦ if ω i = true then (1 : ℕ) else 0 := by ext ω; simp
  have hcomp : (fun ω : ι → Bool ↦ if ω i = true then (1 : ℕ) else 0) =
      (fun b : Bool ↦ if b = true then (1 : ℕ) else 0) ∘ (fun ω : ι → Bool ↦ ω i) := rfl
  refine ⟨(measurable_of_countable _).aemeasurable, ?_⟩
  rw [← map_filter_true_bernoulliProdMeasure p,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _), hind, hcomp,
    ← Measure.map_map (f := fun ω : ι → Bool ↦ ω i)
      (g := fun b : Bool ↦ if b = true then (1 : ℕ) else 0)
      (measurable_of_countable _) (measurable_pi_apply i),
    map_eval_bernoulliProdMeasure,
    map_bernoulliMeasure' true false (measurable_of_countable _) (p i)]
  simp

/-- Under `poissonSubsetMeasure p`, the coordinate indicators `fun i A ↦ if i ∈ A then 1 else 0`
are mutually independent. -/
theorem iIndepFun_indicator_poissonSubsetMeasure [DecidableEq ι] (p : ι → unitInterval) :
    iIndepFun (fun (i : ι) (A : Finset ι) ↦ if i ∈ A then (1 : ℕ) else 0)
      (poissonSubsetMeasure p) := by
  let g : (ι → Bool) → Finset ι := fun ω ↦ Finset.univ.filter fun i ↦ ω i = true
  have hg_meas : Measurable g := measurable_of_countable _
  have hind_bool : iIndepFun (fun (i : ι) (ω : ι → Bool) ↦ if ω i = true then (1 : ℕ) else 0)
      (bernoulliProdMeasure p) :=
    (iIndepFun_eval_bernoulliProdMeasure p).comp
      (fun _ b ↦ if b = true then (1 : ℕ) else 0) (fun _ ↦ measurable_of_countable _)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind_bool ⊢
  intro S sets hsets
  rw [← map_filter_true_bernoulliProdMeasure p, Measure.map_apply hg_meas
    (S.measurableSet_biInter fun i hi ↦ (hsets i hi).preimage (measurable_of_countable _))]
  have hpre : g ⁻¹' (⋂ i ∈ S, (fun A : Finset ι ↦ if i ∈ A then (1 : ℕ) else 0) ⁻¹' sets i) =
      ⋂ i ∈ S, (fun ω : ι → Bool ↦ if ω i = true then (1 : ℕ) else 0) ⁻¹' sets i := by
    ext ω; simp [g]
  rw [hpre, hind_bool S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Measure.map_apply hg_meas ((hsets i hi).preimage (measurable_of_countable _))]
  congr 1; ext ω; simp [g]

private lemma monotone_filter_true :
    Monotone (fun ω : ι → Bool ↦ Finset.univ.filter fun i ↦ ω i = true) := by
  intro ω ω' hle i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact Bool.eq_true_of_true_le (hi ▸ hle i)

private lemma poissonSubsetMeasure_real_eq_bernoulliProd (p : ι → unitInterval)
    (E : Set (Finset ι)) :
    (poissonSubsetMeasure p).real E =
      (bernoulliProdMeasure p).real
        ((fun ω : ι → Bool ↦ Finset.univ.filter fun i ↦ ω i = true) ⁻¹' E) := by
  rw [← map_filter_true_bernoulliProdMeasure p,
    map_measureReal_apply (measurable_of_countable _) (Set.to_countable E).measurableSet]

/-- **Harris–FKG inequality on `Finset ι`** for monotone functions under
`poissonSubsetMeasure p`. -/
theorem integral_mul_ge_poissonSubsetMeasure_of_monotone (p : ι → unitInterval)
    {f g : Finset ι → ℝ} (hf : Monotone f) (hg : Monotone g) :
    (∫ A, f A ∂poissonSubsetMeasure p) * (∫ A, g A ∂poissonSubsetMeasure p) ≤
      ∫ A, f A * g A ∂poissonSubsetMeasure p := by
  let emb : (ι → Bool) → Finset ι := fun ω ↦ Finset.univ.filter fun i ↦ ω i = true
  have hint (h : Finset ι → ℝ) :
      ∫ A, h A ∂poissonSubsetMeasure p = ∫ ω, h (emb ω) ∂bernoulliProdMeasure p := by
    rw [← map_filter_true_bernoulliProdMeasure p,
      integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
  rw [hint f, hint g, hint (fun A ↦ f A * g A)]
  exact integral_mul_ge_bernoulliProdMeasure_of_monotone p
    (hf.comp monotone_filter_true) (hg.comp monotone_filter_true)

/-- **Harris–FKG inequality on `Finset ι`** for antitone functions under
`poissonSubsetMeasure p`. -/
theorem integral_mul_ge_poissonSubsetMeasure_of_antitone (p : ι → unitInterval)
    {f g : Finset ι → ℝ} (hf : Antitone f) (hg : Antitone g) :
    (∫ A, f A ∂poissonSubsetMeasure p) * (∫ A, g A ∂poissonSubsetMeasure p) ≤
      ∫ A, f A * g A ∂poissonSubsetMeasure p := by
  have h := integral_mul_ge_poissonSubsetMeasure_of_monotone p hf.neg hg.neg
  simpa only [integral_neg, neg_mul_neg] using h

/-- **Harris–FKG inequality on `Finset ι`** (`ℝ`-valued) for increasing events under
`poissonSubsetMeasure p`. -/
theorem poissonSubsetMeasure_real_mul_le_inter_of_isUpperSet (p : ι → unitInterval)
    {E₁ E₂ : Set (Finset ι)} (hE₁ : IsUpperSet E₁) (hE₂ : IsUpperSet E₂) :
    (poissonSubsetMeasure p).real E₁ * (poissonSubsetMeasure p).real E₂ ≤
      (poissonSubsetMeasure p).real (E₁ ∩ E₂) := by
  rw [poissonSubsetMeasure_real_eq_bernoulliProd p E₁,
    poissonSubsetMeasure_real_eq_bernoulliProd p E₂,
    poissonSubsetMeasure_real_eq_bernoulliProd p (E₁ ∩ E₂), Set.preimage_inter]
  exact bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet p
    (hE₁.preimage monotone_filter_true) (hE₂.preimage monotone_filter_true)
    (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet

/-- **Harris–FKG inequality on `Finset ι`** (`ℝ`-valued) for decreasing events under
`poissonSubsetMeasure p`. -/
theorem poissonSubsetMeasure_real_mul_le_inter_of_isLowerSet (p : ι → unitInterval)
    {E₁ E₂ : Set (Finset ι)} (hE₁ : IsLowerSet E₁) (hE₂ : IsLowerSet E₂) :
    (poissonSubsetMeasure p).real E₁ * (poissonSubsetMeasure p).real E₂ ≤
      (poissonSubsetMeasure p).real (E₁ ∩ E₂) := by
  rw [poissonSubsetMeasure_real_eq_bernoulliProd p E₁,
    poissonSubsetMeasure_real_eq_bernoulliProd p E₂,
    poissonSubsetMeasure_real_eq_bernoulliProd p (E₁ ∩ E₂), Set.preimage_inter]
  exact bernoulliProdMeasure_real_mul_le_inter_of_isLowerSet p
    (hE₁.preimage monotone_filter_true) (hE₂.preimage monotone_filter_true)
    (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet

end PoissonSubset

/-! ### Rejective sampling measure -/

section RejectiveSampling

variable {ι : Type*} [Fintype ι]

/-- The rejective sampling probability measure on `Finset ι` obtained by conditioning
`poissonSubsetMeasure p` on the fixed-cardinality event `{s : Finset ι | s.card = S}`. -/
def rejectiveMeasure (p : ι → unitInterval) (S : ℕ) : Measure (Finset ι) :=
  ProbabilityTheory.cond (poissonSubsetMeasure p) {s : Finset ι | s.card = S}

/-- Definitional expansion of `ProbabilityTheory.rejectiveMeasure`. -/
lemma rejectiveMeasure_def (p : ι → unitInterval) (S : ℕ) :
    rejectiveMeasure p S =
      ProbabilityTheory.cond (poissonSubsetMeasure p) {s : Finset ι | s.card = S} :=
  rfl

/-- `rejectiveMeasure p S` is always a finite measure (either a probability measure or zero). -/
instance isFiniteMeasure_rejectiveMeasure (p : ι → unitInterval) (S : ℕ) :
    IsFiniteMeasure (rejectiveMeasure p S) := by
  rw [rejectiveMeasure_def]; infer_instance

/-- Evaluation of `rejectiveMeasure p S` on any event `E : Set (Finset ι)`. -/
theorem rejectiveMeasure_apply (p : ι → unitInterval) (S : ℕ) (E : Set (Finset ι)) :
    rejectiveMeasure p S E =
      (poissonSubsetMeasure p {s | s.card = S})⁻¹ *
        poissonSubsetMeasure p ({s | s.card = S} ∩ E) := by
  rw [rejectiveMeasure_def, cond_apply (Set.to_countable _).measurableSet]

/-- Real-valued probability of `E` under `rejectiveMeasure p S`. -/
theorem rejectiveMeasure_real_apply (p : ι → unitInterval) (S : ℕ) (E : Set (Finset ι)) :
    (rejectiveMeasure p S).real E =
      (poissonSubsetMeasure p).real ({s | s.card = S} ∩ E) /
        (poissonSubsetMeasure p).real {s | s.card = S} := by
  rw [measureReal_def, rejectiveMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, div_eq_inv_mul]

/-- Singleton `ℝ≥0∞` mass of `rejectiveMeasure p S` vanishes when `s.card ≠ S`. -/
theorem rejectiveMeasure_singleton_of_card_ne (p : ι → unitInterval) {S : ℕ} {s : Finset ι}
    (hs : s.card ≠ S) : rejectiveMeasure p S {s} = 0 := by
  rw [rejectiveMeasure_apply]
  have hinter : ({t : Finset ι | t.card = S} : Set (Finset ι)) ∩ {s} = ∅ := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro htS hts; exact hs (hts ▸ htS)
  simp [hinter]

/-- Singleton real probability of `rejectiveMeasure p S` vanishes when `s.card ≠ S`. -/
theorem rejectiveMeasure_real_singleton_of_card_ne (p : ι → unitInterval) {S : ℕ} {s : Finset ι}
    (hs : s.card ≠ S) : (rejectiveMeasure p S).real {s} = 0 := by
  simp [measureReal_def, rejectiveMeasure_singleton_of_card_ne p hs]

/-- Singleton `ℝ≥0∞` mass of `rejectiveMeasure p S` when `s.card = S`. -/
theorem rejectiveMeasure_singleton_of_card_eq (p : ι → unitInterval) {S : ℕ} {s : Finset ι}
    (hs : s.card = S) :
    rejectiveMeasure p S {s} =
      (poissonSubsetMeasure p {t | t.card = S})⁻¹ *
        (TauCeti.Probability.poissonBinomialWeight p s : ℝ≥0∞) := by
  rw [rejectiveMeasure_apply]
  have hinter : ({t : Finset ι | t.card = S} : Set (Finset ι)) ∩ {s} = {s} :=
    Set.inter_eq_right.mpr fun t ht ↦ by simpa only [Set.mem_singleton_iff] using ht ▸ hs
  rw [hinter, poissonSubsetMeasure_singleton]

/-- Singleton real probability of `rejectiveMeasure p S` when `s.card = S`. -/
theorem rejectiveMeasure_real_singleton_of_card_eq (p : ι → unitInterval) {S : ℕ} {s : Finset ι}
    (hs : s.card = S) :
    (rejectiveMeasure p S).real {s} =
      (TauCeti.Probability.poissonBinomialWeight p s : ℝ) /
        (poissonSubsetMeasure p).real {t | t.card = S} := by
  rw [measureReal_def, rejectiveMeasure_singleton_of_card_eq p hs, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.coe_toReal, ← measureReal_def, div_eq_inv_mul]

/-- Closed-form singleton real probability of `rejectiveMeasure p S`. -/
@[simp]
theorem rejectiveMeasure_real_singleton (p : ι → unitInterval) (S : ℕ) (s : Finset ι) :
    (rejectiveMeasure p S).real {s} =
      if s.card = S then
        (TauCeti.Probability.poissonBinomialWeight p s : ℝ) /
          (poissonSubsetMeasure p).real {t | t.card = S}
      else 0 := by
  by_cases hs : s.card = S
  · simp [hs, rejectiveMeasure_real_singleton_of_card_eq p hs]
  · simp [hs, rejectiveMeasure_real_singleton_of_card_ne p hs]

/-- Bridge between the cardinality fiber mass under `poissonSubsetMeasure p` and the singleton
mass of `TauCeti.Probability.poissonBinomialMeasure p`. -/
theorem poissonSubsetMeasure_card_eq_poissonBinomialMeasure (p : ι → unitInterval) (S : ℕ) :
    poissonSubsetMeasure p {s : Finset ι | s.card = S} =
      TauCeti.Probability.poissonBinomialMeasure p {S} := by
  rw [← map_card_poissonSubsetMeasure p,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton S)]
  rfl

/-- Exact characterization of when the cardinality fiber `{s | s.card = S}` has nonzero mass under
`poissonSubsetMeasure p`. -/
theorem poissonSubsetMeasure_card_ne_zero_iff (p : ι → unitInterval) (S : ℕ) :
    poissonSubsetMeasure p {s : Finset ι | s.card = S} ≠ 0 ↔
      (Finset.univ.filter fun i ↦ p i = 1).card ≤ S ∧
        S ≤ (Finset.univ.filter fun i ↦ p i ≠ 0).card := by
  rw [poissonSubsetMeasure_card_eq_poissonBinomialMeasure]
  exact TauCeti.Probability.poissonBinomialMeasure_singleton_ne_zero_iff p S

/-- Whenever `∑ i, (p i : ℝ) = S`, the conditioning fiber `{s | s.card = S}` has nonzero
probability under `poissonSubsetMeasure p`. -/
theorem poissonSubsetMeasure_card_ne_zero_of_sum_eq {p : ι → unitInterval} {S : ℕ}
    (hsum : ∑ i, (p i : ℝ) = (S : ℝ)) :
    poissonSubsetMeasure p {s : Finset ι | s.card = S} ≠ 0 := by
  classical
  rw [poissonSubsetMeasure_card_ne_zero_iff]
  constructor
  · have hle : ((Finset.univ.filter fun i ↦ p i = 1).card : ℝ) ≤ (S : ℝ) := by
      calc
        ((Finset.univ.filter fun i ↦ p i = 1).card : ℝ)
          = ∑ i ∈ Finset.univ.filter (fun i ↦ p i = 1), (p i : ℝ) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum]
            exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        _ ≤ ∑ i : ι, (p i : ℝ) := Finset.sum_le_univ_sum_of_nonneg fun i ↦ (p i).2.1
        _ = (S : ℝ) := hsum
    exact_mod_cast hle
  · have hle : (S : ℝ) ≤ ((Finset.univ.filter fun i ↦ p i ≠ 0).card : ℝ) := by
      calc
        (S : ℝ) = ∑ i : ι, (p i : ℝ) := hsum.symm
        _ = ∑ i ∈ Finset.univ.filter (fun i ↦ p i ≠ 0), (p i : ℝ) := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot; simp [hnot]
        _ ≤ ∑ _ ∈ Finset.univ.filter (fun i ↦ p i ≠ 0), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ (p i).2.2
        _ = ((Finset.univ.filter fun i ↦ p i ≠ 0).card : ℝ) := by simp
    exact_mod_cast hle

/-- Whenever the fiber `{s | s.card = S}` has nonzero mass, `rejectiveMeasure p S` is a
probability measure. -/
theorem isProbabilityMeasure_rejectiveMeasure {p : ι → unitInterval} {S : ℕ}
    (hc : poissonSubsetMeasure p {s : Finset ι | s.card = S} ≠ 0) :
    IsProbabilityMeasure (rejectiveMeasure p S) :=
  cond_isProbabilityMeasure hc

/-- Whenever `∑ i, (p i : ℝ) = S`, `rejectiveMeasure p S` is a probability measure (including
boundary cases `S = 0`, `S = Fintype.card ι`, and `IsEmpty ι`). -/
theorem isProbabilityMeasure_rejectiveMeasure_of_sum_eq {p : ι → unitInterval} {S : ℕ}
    (hsum : ∑ i, (p i : ℝ) = (S : ℝ)) :
    IsProbabilityMeasure (rejectiveMeasure p S) :=
  isProbabilityMeasure_rejectiveMeasure (poissonSubsetMeasure_card_ne_zero_of_sum_eq hsum)

private lemma rejectiveMeasure_eq_dirac_of_unique_card {p : ι → unitInterval} {S : ℕ}
    (hc : poissonSubsetMeasure p {s : Finset ι | s.card = S} ≠ 0) {s₀ : Finset ι}
    (huniq : ∀ s : Finset ι, s.card = S ↔ s = s₀) :
    rejectiveMeasure p S = Measure.dirac s₀ := by
  have hprob : IsProbabilityMeasure (rejectiveMeasure p S) :=
    isProbabilityMeasure_rejectiveMeasure hc
  refine Measure.ext_of_singleton fun s ↦ ?_
  by_cases hs : s = s₀
  · subst hs
    have h0 : rejectiveMeasure p S ({s} : Set (Finset ι))ᶜ = 0 := by
      have hcov : ({s} : Set (Finset ι))ᶜ ⊆ ⋃ t ∈ ({s} : Set (Finset ι))ᶜ, {t} :=
        fun t ht ↦ Set.mem_iUnion₂.mpr ⟨t, ht, rfl⟩
      refine measure_mono_null hcov ((measure_biUnion_null_iff (Set.to_countable _)).mpr ?_)
      intro t ht
      exact rejectiveMeasure_singleton_of_card_ne p (fun hc' ↦ ht ((huniq t).mp hc'))
    have h1 := prob_compl_eq_one_sub (μ := rejectiveMeasure p S) (measurableSet_singleton s)
    rw [h0] at h1
    have hge : 1 ≤ rejectiveMeasure p S {s} := tsub_eq_zero_iff_le.mp h1.symm
    rw [Measure.dirac_apply' _ (measurableSet_singleton s)]
    simp only [Set.indicator_of_mem (Set.mem_singleton s), Pi.one_apply]
    exact le_antisymm prob_le_one hge
  · rw [rejectiveMeasure_singleton_of_card_ne p (fun hc' ↦ hs ((huniq s).mp hc')),
      Measure.dirac_apply' _ (measurableSet_singleton s)]
    simp [Ne.symm hs]

/-- Boundary case `S = 0` when `∑ i, (p i : ℝ) = 0`: `rejectiveMeasure p 0` is `Measure.dirac ∅`. -/
theorem rejectiveMeasure_zero_of_sum_zero {p : ι → unitInterval}
    (hsum : ∑ i, (p i : ℝ) = 0) :
    rejectiveMeasure p 0 = Measure.dirac ∅ :=
  rejectiveMeasure_eq_dirac_of_unique_card
    (poissonSubsetMeasure_card_ne_zero_of_sum_eq (by simpa using hsum))
    (fun _ ↦ Finset.card_eq_zero)

/-- Boundary case `S = Fintype.card ι` when `∑ i, (p i : ℝ) = Fintype.card ι`:
`rejectiveMeasure p (Fintype.card ι)` is `Measure.dirac Finset.univ`. -/
theorem rejectiveMeasure_card_of_sum_card {p : ι → unitInterval}
    (hsum : ∑ i, (p i : ℝ) = (Fintype.card ι : ℝ)) :
    rejectiveMeasure p (Fintype.card ι) = Measure.dirac Finset.univ :=
  rejectiveMeasure_eq_dirac_of_unique_card (poissonSubsetMeasure_card_ne_zero_of_sum_eq hsum)
    (fun s ↦ ⟨Finset.eq_univ_of_card s, fun h ↦ by simp [h]⟩)

/-- On an empty index type, `rejectiveMeasure p 0` is `Measure.dirac ∅`. -/
theorem rejectiveMeasure_of_isEmpty [IsEmpty ι] (p : ι → unitInterval) :
    rejectiveMeasure p 0 = Measure.dirac ∅ :=
  rejectiveMeasure_zero_of_sum_zero (by simp)

/-- Integration against `rejectiveMeasure p S` as a finite sum over `S`-element subsets. -/
theorem integral_rejectiveMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : ι → unitInterval) (S : ℕ) (f : Finset ι → E) :
    ∫ s, f s ∂rejectiveMeasure p S =
      ∑ s ∈ Finset.univ.powersetCard S,
        ((TauCeti.Probability.poissonBinomialWeight p s : ℝ) /
          (poissonSubsetMeasure p).real {t | t.card = S}) • f s := by
  classical
  rw [integral_countable Integrable.of_finite, tsum_fintype]
  simp_rw [rejectiveMeasure_real_singleton, ite_smul, zero_smul]
  rw [Finset.powersetCard_eq_filter, Finset.powerset_univ, Finset.sum_filter]

/-- Pushing `rejectiveMeasure p S` forward along subset complementation `s ↦ sᶜ` yields the
complemented rejective measure at cardinality `Fintype.card ι - S`. -/
theorem map_compl_rejectiveMeasure [DecidableEq ι] (p : ι → unitInterval) {S : ℕ}
    (hS : S ≤ Fintype.card ι) :
    (rejectiveMeasure p S).map (compl : Finset ι → Finset ι) =
      rejectiveMeasure (fun i ↦ unitInterval.symm (p i)) (Fintype.card ι - S) := by
  refine Measure.ext_of_singleton fun s ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton s)]
  have hpre : (compl : Finset ι → Finset ι) ⁻¹' {s} = {sᶜ} := by
    ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, compl_compl], fun h ↦ by rw [h, compl_compl]⟩
  rw [hpre]
  have hcard_iff : sᶜ.card = S ↔ s.card = Fintype.card ι - S := by
    rw [Finset.card_compl]; have hle := s.card_le_univ; omega
  have hfib_eq :
      poissonSubsetMeasure p {t : Finset ι | t.card = S} =
        poissonSubsetMeasure (fun i ↦ unitInterval.symm (p i))
          {t : Finset ι | t.card = Fintype.card ι - S} := by
    rw [← map_compl_poissonSubsetMeasure p,
      Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
    congr 1; ext t; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.card_compl]
    have hle := t.card_le_univ; omega
  by_cases hs : s.card = Fintype.card ι - S
  · rw [rejectiveMeasure_singleton_of_card_eq p (hcard_iff.mpr hs),
      rejectiveMeasure_singleton_of_card_eq _ hs, hfib_eq]
    congr 1; simp [TauCeti.Probability.poissonBinomialWeight_def, mul_comm]
  · rw [rejectiveMeasure_singleton_of_card_ne p (fun h ↦ hs (hcard_iff.mp h)),
      rejectiveMeasure_singleton_of_card_ne _ hs]

/-- Law of total expectation for `poissonSubsetMeasure p` conditioned on `s.card`. -/
theorem integral_poissonSubsetMeasure_eq_sum_rejectiveMeasure (p : ι → unitInterval)
    (f : Finset ι → ℝ) :
    ∫ s, f s ∂poissonSubsetMeasure p =
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        (poissonSubsetMeasure p).real {s | s.card = k} * ∫ s, f s ∂rejectiveMeasure p k := by
  classical
  rw [integral_poissonSubsetMeasure]
  simp_rw [smul_eq_mul]
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun s _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le s.card_le_univ))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_rejectiveMeasure, Finset.mul_sum]
  simp_rw [smul_eq_mul]
  rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  by_cases hk : (poissonSubsetMeasure p).real {s | s.card = k} = 0
  · have hk0 : poissonSubsetMeasure p {s | s.card = k} = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hk |>.resolve_right (measure_ne_top _ _)
    simp only [hk, zero_mul, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hw0 : poissonSubsetMeasure p {s} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hs).2) hk0
    rw [poissonSubsetMeasure_singleton] at hw0
    have hwr : (TauCeti.Probability.poissonBinomialWeight p s : ℝ) = 0 := by exact_mod_cast hw0
    simp [hwr]
  · exact Finset.sum_congr rfl fun s _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hk]

/-- Law of total probability for `poissonSubsetMeasure p` conditioned on `s.card`. -/
theorem poissonSubsetMeasure_real_eq_sum_rejectiveMeasure (p : ι → unitInterval)
    (E : Set (Finset ι)) :
    (poissonSubsetMeasure p).real E =
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        (poissonSubsetMeasure p).real {s | s.card = k} * (rejectiveMeasure p k).real E := by
  simpa only [integral_indicator_one (Set.to_countable E).measurableSet] using
    integral_poissonSubsetMeasure_eq_sum_rejectiveMeasure p (E.indicator 1)

end RejectiveSampling

/-! ### Conditional monotonicity via the `Q_{A, B}` partition bijection -/

section ConditionalMonotonicity

variable {ι : Type*} [Fintype ι]

private noncomputable def pairWeight [DecidableEq ι] (p : ι → unitInterval) (A B : Finset ι) : ℝ :=
  (∏ i ∈ A, (p i : ℝ) ^ 2) *
    (∏ i ∈ B, (p i : ℝ) * (1 - (p i : ℝ))) *
    (∏ i ∈ (A ∪ B)ᶜ, (1 - (p i : ℝ)) ^ 2)

private lemma pairWeight_nonneg [DecidableEq ι] (p : ι → unitInterval) (A B : Finset ι) :
    0 ≤ pairWeight p A B :=
  mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.prod_nonneg fun i _ ↦ mul_nonneg (p i).2.1 (sub_nonneg.mpr (p i).2.2)))
    (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)

private lemma mul_poissonBinomialWeight_eq [DecidableEq ι] (p : ι → unitInterval)
    (s t : Finset ι) :
    (TauCeti.Probability.poissonBinomialWeight p s : ℝ) *
        (TauCeti.Probability.poissonBinomialWeight p t : ℝ) =
      pairWeight p (s ∩ t) (symmDiff s t) := by
  let A := s ∩ t; let B := symmDiff s t
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB ↦ by
    rw [Finset.mem_inter] at hiA; rw [Finset.mem_symmDiff] at hiB; tauto
  have hpart1 (u : Finset ι) : (∏ i ∈ u, (p i : ℝ)) * (∏ i ∈ uᶜ, (1 - (p i : ℝ))) =
      ∏ i : ι, if i ∈ u then (p i : ℝ) else 1 - (p i : ℝ) := by
    rw [mul_comm, ← Finset.prod_compl_mul_prod u]
    congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
  have hL : (TauCeti.Probability.poissonBinomialWeight p s : ℝ) *
      (TauCeti.Probability.poissonBinomialWeight p t : ℝ) =
      ∏ i : ι, (if i ∈ s then (p i : ℝ) else 1 - (p i : ℝ)) *
        (if i ∈ t then (p i : ℝ) else 1 - (p i : ℝ)) := by
    simp_rw [TauCeti.Probability.poissonBinomialWeight_def, NNReal.coe_mul, NNReal.coe_prod,
      unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, hpart1, ← Finset.prod_mul_distrib]
  have hR : pairWeight p A B =
      ∏ i : ι, if i ∈ A then (p i : ℝ) ^ 2
        else if i ∈ B then (p i : ℝ) * (1 - (p i : ℝ)) else (1 - (p i : ℝ)) ^ 2 := by
    have hsplit : (∏ i ∈ A ∪ B, if i ∈ A then (p i : ℝ) ^ 2
        else if i ∈ B then (p i : ℝ) * (1 - (p i : ℝ)) else (1 - (p i : ℝ)) ^ 2) =
        (∏ i ∈ A, (p i : ℝ) ^ 2) * (∏ i ∈ B, (p i : ℝ) * (1 - (p i : ℝ))) := by
      rw [Finset.prod_union hAB]
      congr 1
      · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
      · exact Finset.prod_congr rfl fun i hi ↦ by
          have hnotA : i ∉ A := fun h ↦ Finset.disjoint_left.mp hAB h hi
          simp [hnotA, hi]
    have hc : (∏ i ∈ (A ∪ B)ᶜ, (1 - (p i : ℝ)) ^ 2) =
        ∏ i ∈ (A ∪ B)ᶜ, if i ∈ A then (p i : ℝ) ^ 2
          else if i ∈ B then (p i : ℝ) * (1 - (p i : ℝ)) else (1 - (p i : ℝ)) ^ 2 :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hnot := Finset.mem_compl.mp hi; rw [Finset.mem_union, not_or] at hnot
        simp [hnot.1, hnot.2]
    rw [pairWeight, ← hsplit, hc, mul_comm (∏ i ∈ A ∪ B, _), Finset.prod_compl_mul_prod (A ∪ B)]
  rw [hL, hR]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases his : i ∈ s <;> by_cases hit : i ∈ t
  · simp [A, his, hit, sq]
  · simp [A, B, his, hit, Finset.mem_symmDiff]
  · simp [A, B, his, hit, Finset.mem_symmDiff, mul_comm]
  · simp [A, B, his, hit, Finset.mem_symmDiff, sq]

private lemma sum_powersetCard_mono_complement {ι : Type*} [DecidableEq ι]
    (B : Finset ι) (r : ℕ) (hB : B.card = 2 * r + 1) {g : Finset ι → ℝ} (hg_mono : Monotone g)
    (hg_bdd : ∀ X, 0 ≤ g X ∧ g X ≤ 1) :
    ∑ X ∈ B.powersetCard r, g X * (1 - g (B \ X)) ≤
      ∑ Y ∈ B.powersetCard (r + 1), g Y * (1 - g (B \ Y)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  refine le_of_mul_le_mul_left ?_ hr_pos
  have hlhs : ((r : ℝ) + 1) * ∑ X ∈ B.powersetCard r, g X * (1 - g (B \ X)) =
      ∑ p ∈ (B.powersetCard r).sigma (fun X ↦ B \ X), g p.1 * (1 - g (B \ p.1)) := by
    rw [Finset.mul_sum]
    trans ∑ X ∈ B.powersetCard r, ∑ _ ∈ B \ X, g X * (1 - g (B \ X))
    · refine Finset.sum_congr rfl fun X hX ↦ ?_
      have hX' := Finset.mem_powersetCard.mp hX
      have hcard : (B \ X).card = r + 1 := by
        rw [Finset.card_sdiff_of_subset hX'.1, hB, hX'.2]; omega
      rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    · rw [Finset.sum_sigma']
  have hrhs : ((r : ℝ) + 1) * ∑ Y ∈ B.powersetCard (r + 1), g Y * (1 - g (B \ Y)) =
      ∑ q ∈ (B.powersetCard (r + 1)).sigma (fun Y ↦ Y), g q.1 * (1 - g (B \ q.1)) := by
    rw [Finset.mul_sum]
    trans ∑ Y ∈ B.powersetCard (r + 1), ∑ _ ∈ Y, g Y * (1 - g (B \ Y))
    · refine Finset.sum_congr rfl fun Y hY ↦ ?_
      rw [Finset.sum_const, (Finset.mem_powersetCard.mp hY).2, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
    · rw [Finset.sum_sigma']
  rw [hlhs, hrhs]
  have hle :
      ∑ p ∈ (B.powersetCard r).sigma (fun X ↦ B \ X), g p.1 * (1 - g (B \ p.1)) ≤
        ∑ p ∈ (B.powersetCard r).sigma (fun X ↦ B \ X),
          g (insert p.2 p.1) * (1 - g (B \ insert p.2 p.1)) := by
    refine Finset.sum_le_sum fun ⟨X, i⟩ hp ↦ ?_
    rw [Finset.mem_sigma, Finset.mem_sdiff] at hp
    exact mul_le_mul (hg_mono (Finset.subset_insert i X))
      (sub_le_sub_left (hg_mono (Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert i X)))
        1)
      (sub_nonneg.mpr (hg_bdd _).2) (hg_bdd _).1
  refine hle.trans_eq ?_
  refine Finset.sum_bij' (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩) (fun q _ ↦ ⟨q.1.erase q.2, q.2⟩)
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨X, i⟩ hp; dsimp only
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp
    rw [Finset.mem_sigma, Finset.mem_powersetCard]
    exact ⟨⟨Finset.insert_subset_iff.mpr ⟨hp.2.1, hp.1.1⟩,
      by rw [Finset.card_insert_of_notMem hp.2.2, hp.1.2]⟩, Finset.mem_insert_self i X⟩
  · rintro ⟨Y, i⟩ hq; dsimp only
    rw [Finset.mem_sigma, Finset.mem_powersetCard] at hq
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff]
    exact ⟨⟨(Finset.erase_subset i Y).trans hq.1.1,
      by rw [Finset.card_erase_of_mem hq.2, hq.1.2]; omega⟩,
      hq.1.1 hq.2, Finset.notMem_erase i Y⟩
  · rintro ⟨X, i⟩ hp; rw [Finset.mem_sigma, Finset.mem_sdiff] at hp
    ext <;> simp [Finset.erase_insert hp.2.2]
  · rintro ⟨Y, i⟩ hq; rw [Finset.mem_sigma] at hq
    ext <;> simp [Finset.insert_erase hq.2]

private lemma rejective_sum_cross_le (p : ι → unitInterval) (T : ℕ)
    {E : Set (Finset ι)} (hE : IsUpperSet E) :
    (∑ s ∈ Finset.univ.powersetCard T,
        (TauCeti.Probability.poissonBinomialWeight p s : ℝ) *
          (E.indicator (fun _ ↦ (1 : ℝ)) s)) *
      (∑ t ∈ Finset.univ.powersetCard (T + 1),
        (TauCeti.Probability.poissonBinomialWeight p t : ℝ)) ≤
      (∑ t ∈ Finset.univ.powersetCard (T + 1),
        (TauCeti.Probability.poissonBinomialWeight p t : ℝ) *
          (E.indicator (fun _ ↦ (1 : ℝ)) t)) *
      (∑ s ∈ Finset.univ.powersetCard T,
        (TauCeti.Probability.poissonBinomialWeight p s : ℝ)) := by
  classical
  let w : Finset ι → ℝ := fun s ↦ (TauCeti.Probability.poissonBinomialWeight p s : ℝ)
  let e : Finset ι → ℝ := E.indicator (fun _ ↦ 1)
  have he_bdd : ∀ s, 0 ≤ e s ∧ e s ≤ 1 := fun s ↦ by by_cases hs : s ∈ E <;> simp [e, hs]
  have he_mono : Monotone e := fun s t hst ↦ by
    by_cases hs : s ∈ E
    · simp [e, hs, hE hst hs]
    · by_cases ht : t ∈ E <;> simp [e, hs, ht]
  let S_T : Finset (Finset ι) := Finset.univ.powersetCard T
  let S_T1 : Finset (Finset ι) := Finset.univ.powersetCard (T + 1)
  have hsplitL :
      (∑ s ∈ S_T, w s * e s) * (∑ t ∈ S_T1, w t) =
        ∑ q ∈ S_T ×ˢ S_T1, w q.1 * w q.2 * (e q.1 * (1 - e q.2)) +
          ∑ q ∈ S_T ×ˢ S_T1, w q.1 * w q.2 * (e q.1 * e q.2) := by
    have hA : ∑ q ∈ S_T ×ˢ S_T1, w q.1 * w q.2 * (e q.1 * (1 - e q.2)) =
        ∑ s ∈ S_T, ∑ t ∈ S_T1, w s * w t * (e s * (1 - e t)) :=
      Finset.sum_product' S_T S_T1 (fun s t ↦ w s * w t * (e s * (1 - e t)))
    have hB : ∑ q ∈ S_T ×ˢ S_T1, w q.1 * w q.2 * (e q.1 * e q.2) =
        ∑ s ∈ S_T, ∑ t ∈ S_T1, w s * w t * (e s * e t) :=
      Finset.sum_product' S_T S_T1 (fun s t ↦ w s * w t * (e s * e t))
    rw [hA, hB, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hsplitR :
      (∑ t ∈ S_T1, w t * e t) * (∑ s ∈ S_T, w s) =
        ∑ q ∈ S_T ×ˢ S_T1, w q.1 * w q.2 * (e q.2 * (1 - e q.1)) +
          ∑ q ∈ S_T ×ˢ S_T1, w q.1 * w q.2 * (e q.1 * e q.2) := by
    have hA : ∑ q ∈ S_T ×ˢ S_T1, w q.1 * w q.2 * (e q.2 * (1 - e q.1)) =
        ∑ s ∈ S_T, ∑ t ∈ S_T1, w s * w t * (e t * (1 - e s)) :=
      Finset.sum_product' S_T S_T1 (fun s t ↦ w s * w t * (e t * (1 - e s)))
    have hB : ∑ q ∈ S_T ×ˢ S_T1, w q.1 * w q.2 * (e q.1 * e q.2) =
        ∑ s ∈ S_T, ∑ t ∈ S_T1, w s * w t * (e s * e t) :=
      Finset.sum_product' S_T S_T1 (fun s t ↦ w s * w t * (e s * e t))
    rw [hA, hB, ← Finset.sum_add_distrib, mul_comm (∑ t ∈ S_T1, _), Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hsplitL, hsplitR, add_le_add_iff_right]
  let QIdx := (Finset.univ.filter (fun A : Finset ι ↦ A.card ≤ T)).sigma
    (fun A ↦ (Aᶜ).powersetCard (2 * (T - A.card) + 1))
  let QTot := QIdx.sigma fun ab ↦ ab.2.powersetCard (T - ab.1.card)
  have hreindex (F : Finset ι → Finset ι → ℝ) :
      ∑ q ∈ S_T ×ˢ S_T1, w q.1 * w q.2 * F q.1 q.2 =
        ∑ z ∈ QTot, pairWeight p z.1.1 z.1.2 * F (z.1.1 ∪ z.2) (z.1.1 ∪ (z.1.2 \ z.2)) := by
    refine Finset.sum_bij' (fun q _ ↦ ⟨⟨q.1 ∩ q.2, symmDiff q.1 q.2⟩, q.1 \ q.2⟩)
      (fun z _ ↦ (z.1.1 ∪ z.2, z.1.1 ∪ (z.1.2 \ z.2))) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨s, t⟩ hq
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hq
      have hsT : s.card = T := hq.1.2
      have htT : t.card = T + 1 := hq.2.2
      have h1 : (s \ t).card + (s ∩ t).card = s.card := Finset.card_sdiff_add_card_inter s t
      have h2 : (t \ s).card + (s ∩ t).card = t.card := by
        rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter t s
      have hBcard : (symmDiff s t).card = 2 * (T - (s ∩ t).card) + 1 := by
        rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
        omega
      rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.mem_powersetCard]
      dsimp only
      exact ⟨⟨⟨Finset.mem_univ _, hsT ▸ Finset.card_le_card Finset.inter_subset_left⟩,
        fun x hx ↦ by
          rw [Finset.mem_compl, Finset.mem_inter]; rw [Finset.mem_symmDiff] at hx; tauto,
        hBcard⟩,
        fun x hx ↦ Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx)), by omega⟩
    · rintro ⟨⟨A, B⟩, X⟩ hz
      rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.mem_powersetCard] at hz
      dsimp only at hz
      have hAle : A.card ≤ T := hz.1.1.2
      have hBcard : B.card = 2 * (T - A.card) + 1 := hz.1.2.2
      have hXcard : X.card = T - A.card := hz.2.2
      have hdisjAX : Disjoint A X := Finset.disjoint_left.mpr fun x hxA hxX ↦
        (Finset.mem_compl.mp (hz.1.2.1 (hz.2.1 hxX))) hxA
      have hdisjABX : Disjoint A (B \ X) := Finset.disjoint_left.mpr fun x hxA hxBX ↦
        (Finset.mem_compl.mp (hz.1.2.1 (Finset.mem_sdiff.mp hxBX).1)) hxA
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      dsimp only
      exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisjAX, hXcard]; omega⟩,
        Finset.subset_univ _, by
          rw [Finset.card_union_of_disjoint hdisjABX, Finset.card_sdiff_of_subset hz.2.1,
            hBcard, hXcard]; omega⟩
    · rintro ⟨s, t⟩ _; dsimp only
      ext1 <;> (ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
        Finset.mem_symmDiff]; tauto)
    · rintro ⟨⟨A, B⟩, X⟩ hz
      rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.mem_powersetCard] at hz
      dsimp only at hz
      have hdisjAB : ∀ x, x ∈ A → x ∉ B := fun x hxA hxB ↦
        (Finset.mem_compl.mp (hz.1.2.1 hxB)) hxA
      have hXsub := hz.2.1
      have hAX_eq : (A ∪ X) ∩ (A ∪ (B \ X)) = A := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
      have hsym_eq : symmDiff (A ∪ X) (A ∪ (B \ X)) = B := by
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (⟨hxA | hxX, hnot⟩ | ⟨hxA | ⟨hxB, _⟩, hnot⟩) <;>
            first | exact False.elim (hnot (Or.inl hxA)) | exact hXsub hxX | exact hxB
        · intro hxB
          have hnotA : x ∉ A := fun h ↦ hdisjAB x h hxB
          by_cases hxX : x ∈ X
          · exact Or.inl ⟨Or.inr hxX, by simp [hnotA, hxX]⟩
          · exact Or.inr ⟨Or.inr ⟨hxB, hxX⟩, by simp [hnotA, hxX]⟩
      have hdiff_eq : (A ∪ X) \ (A ∪ (B \ X)) = X := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxA | hxX, hnot⟩; exacts [False.elim (hnot (Or.inl hxA)), hxX]
        · intro hxX
          have hnotA : x ∉ A := fun h ↦ hdisjAB x h (hXsub hxX)
          exact ⟨Or.inr hxX, by simp [hnotA, hxX]⟩
      exact Sigma.ext (Sigma.ext hAX_eq (heq_of_eq hsym_eq)) (heq_of_eq hdiff_eq)
    · rintro ⟨s, t⟩ _
      dsimp only [w]
      have hs_eq : s ∩ t ∪ s \ t = s := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have ht_eq : s ∩ t ∪ symmDiff s t \ (s \ t) = t := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_symmDiff]; tauto
      rw [mul_poissonBinomialWeight_eq, hs_eq, ht_eq]
  rw [hreindex (fun s t ↦ e s * (1 - e t)), hreindex (fun s t ↦ e t * (1 - e s))]
  simp only [QTot]
  rw [Finset.sum_sigma]
  conv_rhs => rw [Finset.sum_sigma]
  refine Finset.sum_le_sum fun ⟨A, B⟩ hab ↦ ?_
  rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hab
  dsimp only; rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pairWeight_nonneg p A B)
  have hBcard : B.card = 2 * (T - A.card) + 1 := hab.2.2
  have hrhs_bij :
      ∑ X ∈ B.powersetCard (T - A.card), e (A ∪ (B \ X)) * (1 - e (A ∪ X)) =
        ∑ Y ∈ B.powersetCard (T - A.card + 1), e (A ∪ Y) * (1 - e (A ∪ (B \ Y))) := by
    refine Finset.sum_bij' (fun X _ ↦ B \ X) (fun Y _ ↦ B \ Y) ?_ ?_
      (fun X hX ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hX).1)
      (fun Y hY ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hY).1)
      (fun X hX ↦ by rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hX).1])
    · intro X hX; rw [Finset.mem_powersetCard] at hX ⊢
      exact ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hX.1, hBcard, hX.2]; omega⟩
    · intro Y hY; rw [Finset.mem_powersetCard] at hY ⊢
      exact ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hY.1, hBcard, hY.2]; omega⟩
  rw [hrhs_bij]
  exact sum_powersetCard_mono_complement B (T - A.card) hBcard
    (fun X Y hXY ↦ he_mono (Finset.union_subset_union Subset.rfl hXY)) (fun X ↦ he_bdd (A ∪ X))

/-- **Conditional monotonicity for increasing events**: if both cardinality fibers `T` and `T + 1`
have positive mass under `poissonSubsetMeasure p`, then for any upper set `E : Set (Finset ι)`,
`(rejectiveMeasure p T).real E ≤ (rejectiveMeasure p (T + 1)).real E`. -/
theorem rejectiveMeasure_real_mono_of_isUpperSet {p : ι → unitInterval} {T : ℕ}
    (hT : poissonSubsetMeasure p {s : Finset ι | s.card = T} ≠ 0)
    (hT1 : poissonSubsetMeasure p {s : Finset ι | s.card = T + 1} ≠ 0)
    {E : Set (Finset ι)} (hE : IsUpperSet E) :
    (rejectiveMeasure p T).real E ≤ (rejectiveMeasure p (T + 1)).real E := by
  classical
  have hdenT_pos : 0 < (poissonSubsetMeasure p).real {s : Finset ι | s.card = T} :=
    ENNReal.toReal_pos hT (measure_ne_top _ _)
  have hdenT1_pos : 0 < (poissonSubsetMeasure p).real {s : Finset ι | s.card = T + 1} :=
    ENNReal.toReal_pos hT1 (measure_ne_top _ _)
  have hden_eq (k : ℕ) :
      (poissonSubsetMeasure p).real {s : Finset ι | s.card = k} =
        ∑ s ∈ Finset.univ.powersetCard k,
          (TauCeti.Probability.poissonBinomialWeight p s : ℝ) := by
    rw [poissonSubsetMeasure_real_apply, Finset.powersetCard_eq_filter, Finset.powerset_univ,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ ↦ by by_cases hs : s.card = k <;> simp [hs]
  have hnum_eq (k : ℕ) :
      (poissonSubsetMeasure p).real ({s : Finset ι | s.card = k} ∩ E) =
        ∑ s ∈ Finset.univ.powersetCard k,
          (TauCeti.Probability.poissonBinomialWeight p s : ℝ) *
            (E.indicator (fun _ ↦ (1 : ℝ)) s) := by
    rw [poissonSubsetMeasure_real_apply, Finset.powersetCard_eq_filter, Finset.powerset_univ,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ ↦ by
      by_cases hs : s.card = k <;> by_cases hsE : s ∈ E <;> simp [hs, hsE]
  rw [rejectiveMeasure_real_apply, rejectiveMeasure_real_apply,
    div_le_div_iff₀ hdenT_pos hdenT1_pos, hden_eq T, hden_eq (T + 1), hnum_eq T, hnum_eq (T + 1)]
  exact rejective_sum_cross_le p T hE

/-- **Conditional antitonicity for decreasing events**: if both cardinality fibers `T` and `T + 1`
have positive mass under `poissonSubsetMeasure p`, then for any lower set `E : Set (Finset ι)`,
`(rejectiveMeasure p (T + 1)).real E ≤ (rejectiveMeasure p T).real E`. -/
theorem rejectiveMeasure_real_anti_of_isLowerSet {p : ι → unitInterval} {T : ℕ}
    (hT : poissonSubsetMeasure p {s : Finset ι | s.card = T} ≠ 0)
    (hT1 : poissonSubsetMeasure p {s : Finset ι | s.card = T + 1} ≠ 0)
    {E : Set (Finset ι)} (hE : IsLowerSet E) :
    (rejectiveMeasure p (T + 1)).real E ≤ (rejectiveMeasure p T).real E := by
  have hpT := isProbabilityMeasure_rejectiveMeasure hT
  have hpT1 := isProbabilityMeasure_rejectiveMeasure hT1
  have hmono := rejectiveMeasure_real_mono_of_isUpperSet hT hT1 hE.compl
  rw [probReal_compl_eq_one_sub (Set.to_countable E).measurableSet,
    probReal_compl_eq_one_sub (Set.to_countable E).measurableSet] at hmono
  linarith

/-- **Interval conditional monotonicity for increasing events**: for any `T₁ ≤ T₂` with both
fibers having positive mass, `(rejectiveMeasure p T₁).real E ≤ (rejectiveMeasure p T₂).real E`. -/
theorem rejectiveMeasure_real_le_of_le_of_isUpperSet {p : ι → unitInterval} {T₁ T₂ : ℕ}
    (hle : T₁ ≤ T₂)
    (hT₁ : poissonSubsetMeasure p {s : Finset ι | s.card = T₁} ≠ 0)
    (hT₂ : poissonSubsetMeasure p {s : Finset ι | s.card = T₂} ≠ 0)
    {E : Set (Finset ι)} (hE : IsUpperSet E) :
    (rejectiveMeasure p T₁).real E ≤ (rejectiveMeasure p T₂).real E := by
  have h1 := (poissonSubsetMeasure_card_ne_zero_iff p T₁).mp hT₁
  have h2 := (poissonSubsetMeasure_card_ne_zero_iff p T₂).mp hT₂
  have hstep : ∀ k : ℕ, T₁ + k ≤ T₂ →
      (rejectiveMeasure p T₁).real E ≤ (rejectiveMeasure p (T₁ + k)).real E := by
    intro k hle2
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_nz : poissonSubsetMeasure p {s : Finset ι | s.card = T₁ + k} ≠ 0 :=
        (poissonSubsetMeasure_card_ne_zero_iff p (T₁ + k)).mpr ⟨by omega, by omega⟩
      have hk1_nz : poissonSubsetMeasure p {s : Finset ι | s.card = T₁ + k + 1} ≠ 0 :=
        (poissonSubsetMeasure_card_ne_zero_iff p (T₁ + k + 1)).mpr ⟨by omega, by omega⟩
      exact (ih (by omega)).trans (rejectiveMeasure_real_mono_of_isUpperSet hk_nz hk1_nz hE)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact hstep k le_rfl

/-- **Interval conditional antitonicity for decreasing events**: for any `T₁ ≤ T₂` with both
fibers having positive mass, `(rejectiveMeasure p T₂).real E ≤ (rejectiveMeasure p T₁).real E`. -/
theorem rejectiveMeasure_real_le_of_le_of_isLowerSet {p : ι → unitInterval} {T₁ T₂ : ℕ}
    (hle : T₁ ≤ T₂)
    (hT₁ : poissonSubsetMeasure p {s : Finset ι | s.card = T₁} ≠ 0)
    (hT₂ : poissonSubsetMeasure p {s : Finset ι | s.card = T₂} ≠ 0)
    {E : Set (Finset ι)} (hE : IsLowerSet E) :
    (rejectiveMeasure p T₂).real E ≤ (rejectiveMeasure p T₁).real E := by
  have hp1 := isProbabilityMeasure_rejectiveMeasure hT₁
  have hp2 := isProbabilityMeasure_rejectiveMeasure hT₂
  have hmono := rejectiveMeasure_real_le_of_le_of_isUpperSet hle hT₁ hT₂ hE.compl
  rw [probReal_compl_eq_one_sub (Set.to_countable E).measurableSet,
    probReal_compl_eq_one_sub (Set.to_countable E).measurableSet] at hmono
  linarith

omit [Fintype ι] in
private lemma integral_le_of_forall_isUpperSet [Finite ι] {μ ν : Measure (Finset ι)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hE : ∀ E : Set (Finset ι), IsUpperSet E → μ.real E ≤ ν.real E)
    {f : Finset ι → ℝ} (hf : Monotone f) :
    ∫ s, f s ∂μ ≤ ∫ s, f s ∂ν := by
  classical
  cases nonempty_fintype ι
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty f
  let g : Finset ι → ℝ := fun s ↦ f s - m
  have hlayer : ∀ (n : ℕ) (h : Finset ι → ℝ), Monotone h → (∀ s, 0 ≤ h s) →
      (Finset.univ.filter fun s ↦ 0 < h s).card ≤ n → ∫ s, h s ∂μ ≤ ∫ s, h s ∂ν := by
    intro n; induction n with
    | zero =>
      intro h _ hh0 hc
      have h0 : ∀ s, h s = 0 := fun s ↦ le_antisymm (not_lt.mp fun hpos ↦ by
        have hne : (Finset.univ.filter fun t ↦ 0 < h t).Nonempty :=
          ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hpos⟩⟩
        have hcpos : 0 < (Finset.univ.filter fun t ↦ 0 < h t).card := Finset.card_pos.mpr hne
        omega) (hh0 s)
      simp [h0]
    | succ n ih =>
      intro h hh_mono hh0 hc
      let S := Finset.univ.filter fun s ↦ 0 < h s
      by_cases hSne : S.Nonempty
      · obtain ⟨s₀, hs₀, hs₀_eq⟩ := Finset.exists_mem_eq_inf' hSne h
        let a : ℝ := S.inf' hSne h
        have ha_pos : 0 < a := by rw [show a = h s₀ from hs₀_eq]; exact (Finset.mem_filter.mp hs₀).2
        let E : Set (Finset ι) := {s | a ≤ h s}
        let h' : Finset ι → ℝ := fun s ↦ if a ≤ h s then h s - a else 0
        have hh'0 : ∀ s, 0 ≤ h' s := fun s ↦ by by_cases hs : a ≤ h s <;> simp [h', hs, sub_nonneg]
        have hh'_mono : Monotone h' := fun s t hst ↦ by
          by_cases hs : a ≤ h s
          · have ht : a ≤ h t := hs.trans (hh_mono hst); simp [h', hs, ht, hh_mono hst]
          · simp only [h', hs, ↓reduceIte]; exact hh'0 t
        have hh'_card : (Finset.univ.filter fun s ↦ 0 < h' s).card ≤ n := by
          have hsub : (Finset.univ.filter fun s ↦ 0 < h' s) ⊆ S.erase s₀ := fun s hs ↦ by
            have hpos := (Finset.mem_filter.mp hs).2
            have has : a ≤ h s := by by_contra hnot; simp [h', hnot] at hpos
            have hlt : a < h s := by simpa [h', has] using hpos
            exact Finset.mem_erase.mpr ⟨fun heq ↦ by linarith [heq ▸ hs₀_eq],
              Finset.mem_filter.mpr ⟨Finset.mem_univ s, ha_pos.trans hlt⟩⟩
          have hc' := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hs₀)
          have hcS : S.card ≤ n + 1 := hc
          omega
        have hdecomp : h = fun s ↦ a * E.indicator 1 s + h' s := by
          ext s; by_cases hs : a ≤ h s
          · simp [E, h', hs]
          · have hs0 : h s = 0 := le_antisymm (not_lt.mp fun hpos ↦
              hs (Finset.inf'_le h (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hpos⟩))) (hh0 s)
            simp [E, h', hs0, not_le.mpr ha_pos]
        have hint_ind (ρ : Measure (Finset ι)) [IsProbabilityMeasure ρ] :
            ∫ s, (a * E.indicator 1 s + h' s) ∂ρ = a * ρ.real E + ∫ s, h' s ∂ρ := by
          rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
            integral_indicator_one (Set.to_countable E).measurableSet]
        rw [hdecomp, hint_ind μ, hint_ind ν]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (hE E (fun _ _ hst hs ↦ hs.trans (hh_mono hst))) ha_pos.le)
          (ih h' hh'_mono hh'0 hh'_card)
      · have h0 : ∀ s, h s = 0 := fun s ↦ le_antisymm (not_lt.mp fun hpos ↦
          hSne ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hpos⟩⟩) (hh0 s)
        simp [h0]
  have hg_le := hlayer (Finset.univ : Finset (Finset ι)).card g
    (fun s t hst ↦ sub_le_sub_right (hf hst) m)
    (fun s ↦ sub_nonneg.mpr (Finset.inf'_le f (Finset.mem_univ s))) (Finset.card_filter_le _ _)
  have hfg (ρ : Measure (Finset ι)) [IsProbabilityMeasure ρ] :
      ∫ s, f s ∂ρ = m + ∫ s, g s ∂ρ := by
    rw [show f = fun s ↦ m + g s by ext s; simp [g],
      integral_add (integrable_const m) Integrable.of_finite, integral_const]; simp
  rw [hfg μ, hfg ν]; linarith

/-- **Conditional expectation monotonicity for monotone observables**: if both cardinality fibers
`T` and `T + 1` have positive mass under `poissonSubsetMeasure p`, then for any monotone function
`f : Finset ι → ℝ`, `∫ s, f s ∂rejectiveMeasure p T ≤ ∫ s, f s ∂rejectiveMeasure p (T + 1)`. -/
theorem integral_rejectiveMeasure_mono_of_monotone {p : ι → unitInterval} {T : ℕ}
    (hT : poissonSubsetMeasure p {s : Finset ι | s.card = T} ≠ 0)
    (hT1 : poissonSubsetMeasure p {s : Finset ι | s.card = T + 1} ≠ 0)
    {f : Finset ι → ℝ} (hf : Monotone f) :
    ∫ s, f s ∂rejectiveMeasure p T ≤ ∫ s, f s ∂rejectiveMeasure p (T + 1) := by
  have hpT := isProbabilityMeasure_rejectiveMeasure hT
  have hpT1 := isProbabilityMeasure_rejectiveMeasure hT1
  exact integral_le_of_forall_isUpperSet
    (fun E hE ↦ rejectiveMeasure_real_mono_of_isUpperSet hT hT1 hE) hf

/-- **Conditional expectation antitonicity for antitone observables**: if both cardinality fibers
`T` and `T + 1` have positive mass under `poissonSubsetMeasure p`, then for any antitone function
`f : Finset ι → ℝ`, `∫ s, f s ∂rejectiveMeasure p (T + 1) ≤ ∫ s, f s ∂rejectiveMeasure p T`. -/
theorem integral_rejectiveMeasure_anti_of_antitone {p : ι → unitInterval} {T : ℕ}
    (hT : poissonSubsetMeasure p {s : Finset ι | s.card = T} ≠ 0)
    (hT1 : poissonSubsetMeasure p {s : Finset ι | s.card = T + 1} ≠ 0)
    {f : Finset ι → ℝ} (hf : Antitone f) :
    ∫ s, f s ∂rejectiveMeasure p (T + 1) ≤ ∫ s, f s ∂rejectiveMeasure p T := by
  have h := integral_rejectiveMeasure_mono_of_monotone hT hT1 hf.neg
  simp only [integral_neg] at h; linarith

/-- **Interval conditional expectation monotonicity for monotone observables** (`T₁ ≤ T₂`). -/
theorem integral_rejectiveMeasure_le_of_le_of_monotone {p : ι → unitInterval} {T₁ T₂ : ℕ}
    (hle : T₁ ≤ T₂)
    (hT₁ : poissonSubsetMeasure p {s : Finset ι | s.card = T₁} ≠ 0)
    (hT₂ : poissonSubsetMeasure p {s : Finset ι | s.card = T₂} ≠ 0)
    {f : Finset ι → ℝ} (hf : Monotone f) :
    ∫ s, f s ∂rejectiveMeasure p T₁ ≤ ∫ s, f s ∂rejectiveMeasure p T₂ := by
  have hp1 := isProbabilityMeasure_rejectiveMeasure hT₁
  have hp2 := isProbabilityMeasure_rejectiveMeasure hT₂
  exact integral_le_of_forall_isUpperSet
    (fun E hE ↦ rejectiveMeasure_real_le_of_le_of_isUpperSet hle hT₁ hT₂ hE) hf

/-- **Interval conditional expectation antitonicity for antitone observables** (`T₁ ≤ T₂`). -/
theorem integral_rejectiveMeasure_le_of_le_of_antitone {p : ι → unitInterval} {T₁ T₂ : ℕ}
    (hle : T₁ ≤ T₂)
    (hT₁ : poissonSubsetMeasure p {s : Finset ι | s.card = T₁} ≠ 0)
    (hT₂ : poissonSubsetMeasure p {s : Finset ι | s.card = T₂} ≠ 0)
    {f : Finset ι → ℝ} (hf : Antitone f) :
    ∫ s, f s ∂rejectiveMeasure p T₂ ≤ ∫ s, f s ∂rejectiveMeasure p T₁ := by
  have h := integral_rejectiveMeasure_le_of_le_of_monotone hle hT₁ hT₂ hf.neg
  simp only [integral_neg] at h; linarith

end ConditionalMonotonicity

end ProbabilityTheory
