module

public import PaperLib.Dynamics.OrnsteinWeiss.BernoulliShift

import TauCeti.MeasureTheory.MeasurableSpace.Finpartition
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel

/-!
# Zero-Entropy and Atomless Base Cases for Generalized Bernoulli Shifts

Base cases (under standard Lean axioms) for the Ornstein–Weiss Bernoulli isomorphism and Sinai
factor theorems:
1. **Zero-entropy base cases**: any generalized Bernoulli shift over a standard Borel probability
   space with zero amenable Kolmogorov–Sinai entropy has a unique Dirac base measure
   `Measure.dirac k₀` (for arbitrary groups, every zero-entropy standard Borel Bernoulli shift is a
   mod-zero measurable factor of every probability action; for countable groups, any two
   zero-entropy standard Borel Bernoulli shifts are mod-zero measurably conjugate).
2. **Infinite-entropy atomless base cases**: for any countable group `G`, any two generalized
   Bernoulli shifts over atomless standard Borel probability spaces `(K₁, ν₁)` and `(K₂, ν₂)` are
   mod-zero measurably conjugate (in particular to `measure G (ν₁.prod ν₁)`).

## Main declarations

- `MulAction.BernoulliShift.measure_eq_zero_or_one_of_amenableKSEntropy_eq_zero`,
  `MulAction.BernoulliShift.existsUnique_eq_dirac_of_amenableKSEntropy_eq_zero`,
  `MulAction.BernoulliShift.measure_dirac`,
  `MulAction.BernoulliShift.isModZeroConjugate_of_amenableKSEntropy_eq_zero`,
  `MulAction.BernoulliShift.isModZeroFactor_of_amenableKSEntropy_eq_zero`: zero-entropy Dirac base
  cases.
- `MulAction.BernoulliShift.isModZeroConjugate_of_nullSingletonClass`,
  `MulAction.BernoulliShift.isModZeroConjugate_prod_self_of_nullSingletonClass`: atomless
  infinite-entropy base cases.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Set
open scoped ENNReal

namespace MulAction.BernoulliShift

/-! ### Part (i): Zero-Entropy Base Cases -/

section ZeroEntropy

/-- If a generalized Bernoulli shift `G ↷ (BernoulliShift G K, measure G ν)` has zero amenable
Kolmogorov–Sinai entropy, then every measurable subset `E ⊆ K` has `ν`-measure `0` or `1`. -/
theorem measure_eq_zero_or_one_of_amenableKSEntropy_eq_zero
    {G K : Type*} [Group G] [MeasurableSpace K]
    (ν : Measure K) [IsProbabilityMeasure ν]
    (h0 : amenableKSEntropy G (measure G ν) = 0)
    {E : Set K} (hE : MeasurableSet E) :
    ν E = 0 ∨ ν E = 1 := by
  classical
  let P₀ : Finpartition (Set.univ : Set K) := Finpartition.bipartition E
  have hP₀ : ∀ A ∈ P₀.parts, MeasurableSet A :=
    fun _ hA ↦ Finpartition.measurableSet_of_mem_bipartition hE hA
  have hle0 : partitionEntropy ν P₀ ≤ 0 := by
    have hle := ofReal_partitionEntropy_le_amenableKSEntropy (G := G) ν hP₀
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    exact hle
  have hpe0 : partitionEntropy ν P₀ = 0 :=
    le_antisymm hle0 (partitionEntropy_nonneg P₀)
  have hmem_E : E ∈ P₀.parts ∨ E = ∅ := by
    by_cases hEe : E = ∅
    · exact Or.inr hEe
    · exact Or.inl (Finpartition.mem_bipartition_of_ne_bot hEe)
  have hreal0 : ν.real E = 0 ∨ ν.real E = 1 := by
    rcases hmem_E with hEmem | rfl
    · have hterm_le : Real.negMulLog (ν.real E) ≤ partitionEntropy ν P₀ := by
        rw [partitionEntropy_def]
        exact Finset.single_le_sum (fun A _ ↦ Real.negMulLog_nonneg measureReal_nonneg
          ((measureReal_mono (Set.subset_univ A)).trans_eq (by simp))) hEmem
      have hneg0 : Real.negMulLog (ν.real E) = 0 :=
        le_antisymm (hterm_le.trans_eq hpe0) (Real.negMulLog_nonneg measureReal_nonneg
          ((measureReal_mono (Set.subset_univ E)).trans_eq (by simp)))
      by_contra hnot
      have hne0 : ν.real E ≠ 0 := fun h ↦ hnot (Or.inl h)
      have hne1 : ν.real E ≠ 1 := fun h ↦ hnot (Or.inr h)
      have hpos : 0 < ν.real E := lt_of_le_of_ne measureReal_nonneg hne0.symm
      have hlt1 : ν.real E < 1 :=
        lt_of_le_of_ne ((measureReal_mono (Set.subset_univ E)).trans_eq (by simp)) hne1
      have hmul_neg := Real.mul_log_neg hpos hlt1
      have hpos_negMul : 0 < Real.negMulLog (ν.real E) := by
        rw [Real.negMulLog_eq_neg]
        linarith
      exact hpos_negMul.ne' hneg0
    · simp
  rcases hreal0 with h0r | h1r
  · left
    exact (measureReal_eq_zero_iff (μ := ν)).mp h0r
  · right
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν E), ← Measure.real, h1r, ENNReal.ofReal_one]

/-- Over any standard Borel probability space `(K, ν)` whose generalized Bernoulli shift has zero
amenable Kolmogorov–Sinai entropy, `ν` is uniquely a Dirac measure `Measure.dirac k₀`. -/
theorem existsUnique_eq_dirac_of_amenableKSEntropy_eq_zero
    {G K : Type*} [Group G] [MeasurableSpace K] [StandardBorelSpace K]
    (ν : Measure K) [IsProbabilityMeasure ν]
    (h0 : amenableKSEntropy G (measure G ν) = 0) :
    ∃! k₀ : K, ν = Measure.dirac k₀ := by
  have hzo : IsZeroOneMeasure ν :=
    ⟨fun _ hs ↦ measure_eq_zero_or_one_of_amenableKSEntropy_eq_zero ν h0 hs⟩
  obtain ⟨k₀, hk₀⟩ := @IsZeroOneMeasure.exists_eq_dirac K _ _ ν hzo inferInstance
  refine ⟨k₀, hk₀, fun k₁ hk₁ ↦ ?_⟩
  have h1 : Measure.dirac k₀ {k₀} = Measure.dirac k₁ {k₀} := by rw [← hk₀, ← hk₁]
  by_contra hne
  simp [Measure.dirac_apply' _ (MeasurableSet.singleton k₀), hne] at h1

/-- The Bernoulli product measure of a Dirac measure `Measure.dirac k₀` is the Dirac measure at
the constant configuration `ofFn fun _ ↦ k₀`. -/
@[simp]
theorem measure_dirac (G : Type*) {K : Type*} [MeasurableSpace K] (k₀ : K) :
    measure G (Measure.dirac k₀) = Measure.dirac (ofFn fun _ ↦ k₀) :=
  Measure.infinitePi_dirac (fun _ : G ↦ k₀)

/-- For any countable group `G` and standard Borel probability spaces `(K₁, ν₁)` and `(K₂, ν₂)`
whose generalized Bernoulli shifts have zero amenable Kolmogorov–Sinai entropy, the two shifts
are mod-zero measurably conjugate. -/
theorem isModZeroConjugate_of_amenableKSEntropy_eq_zero
    {G K₁ K₂ : Type*} [Group G] [Countable G]
    [MeasurableSpace K₁] [StandardBorelSpace K₁]
    [MeasurableSpace K₂] [StandardBorelSpace K₂]
    (ν₁ : Measure K₁) (ν₂ : Measure K₂)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : amenableKSEntropy G (measure G ν₁) = 0)
    (h₂ : amenableKSEntropy G (measure G ν₂) = 0) :
    IsModZeroConjugate G (measure G ν₁) (measure G ν₂) := by
  obtain ⟨k₁, hk₁, -⟩ := existsUnique_eq_dirac_of_amenableKSEntropy_eq_zero ν₁ h₁
  obtain ⟨k₂, hk₂, -⟩ := existsUnique_eq_dirac_of_amenableKSEntropy_eq_zero ν₂ h₂
  rw [hk₁, hk₂, measure_dirac, measure_dirac]
  let ω₁ : BernoulliShift G K₁ := ofFn fun _ ↦ k₁
  let ω₂ : BernoulliShift G K₂ := ofFn fun _ ↦ k₂
  let φ : BernoulliShift G K₁ → BernoulliShift G K₂ := fun _ ↦ ω₂
  let ψ : BernoulliShift G K₂ → BernoulliShift G K₁ := fun _ ↦ ω₁
  refine ⟨φ, ψ, ⟨⟨measurable_const, ?_⟩, fun g ↦ Eventually.of_forall fun _ ↦ ?_⟩,
    ⟨⟨measurable_const, ?_⟩, fun g ↦ Eventually.of_forall fun _ ↦ ?_⟩, ?_, ?_⟩
  · rw [Measure.map_const, measure_univ, one_smul]
  · change ω₂ = g • ω₂; ext h; rfl
  · rw [Measure.map_const, measure_univ, one_smul]
  · change ω₁ = g • ω₁; ext h; rfl
  · change (fun _ ↦ ω₁) =ᶠ[ae (Measure.dirac ω₁)] id
    rw [Filter.EventuallyEq, ae_dirac_eq]
    rfl
  · change (fun _ ↦ ω₂) =ᶠ[ae (Measure.dirac ω₂)] id
    rw [Filter.EventuallyEq, ae_dirac_eq]
    rfl

/-- For any group `G`, any probability space `(X, μ)` with a `G`-action, and any standard Borel
probability space `(K, ν)` whose generalized Bernoulli shift has zero amenable Kolmogorov–Sinai
entropy, `measure G ν` is a mod-zero measurable factor of `(X, μ)`. -/
theorem isModZeroFactor_of_amenableKSEntropy_eq_zero
    {G X K : Type*} [Group G]
    [MeasurableSpace X] [MulAction G X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    [MeasurableSpace K] [StandardBorelSpace K]
    (ν : Measure K) [IsProbabilityMeasure ν]
    (hν : amenableKSEntropy G (measure G ν) = 0) :
    IsModZeroFactor G (measure G ν) μ := by
  obtain ⟨k₀, hk₀, -⟩ := existsUnique_eq_dirac_of_amenableKSEntropy_eq_zero ν hν
  rw [hk₀, measure_dirac]
  let ω₀ : BernoulliShift G K := ofFn fun _ ↦ k₀
  refine ⟨fun _ ↦ ω₀, ⟨measurable_const, ?_⟩, fun g ↦ Eventually.of_forall fun _ ↦ ?_⟩
  · rw [Measure.map_const, measure_univ, one_smul]
  · change ω₀ = g • ω₀; ext h; rfl

end ZeroEntropy

/-! ### Part (ii): Infinite-Entropy Atomless Base Cases -/

section AtomlessBase

private lemma exists_mpModNull_equiv_of_nullSingletonClass
    {K₁ K₂ : Type*} [MeasurableSpace K₁] [StandardBorelSpace K₁]
    [MeasurableSpace K₂] [StandardBorelSpace K₂]
    (ν₁ : Measure K₁) (ν₂ : Measure K₂)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    [NullSingletonClass ν₁] [NullSingletonClass ν₂] :
    ∃ (φ : K₁ → K₂) (ψ : K₂ → K₁),
      MeasurePreserving φ ν₁ ν₂ ∧
      MeasurePreserving ψ ν₂ ν₁ ∧
      (∀ᵐ k ∂ν₁, ψ (φ k) = k) ∧
      (∀ᵐ k ∂ν₂, φ (ψ k) = k) := by
  obtain ⟨f₁, g₁, hf₁, hg₁, hgf₁, hfg₁⟩ := ν₁.exists_mpModNull_equiv_unitInterval
  obtain ⟨f₂, g₂, hf₂, hg₂, hgf₂, hfg₂⟩ := ν₂.exists_mpModNull_equiv_unitInterval
  refine ⟨g₂ ∘ f₁, g₁ ∘ f₂, hg₂.comp hf₁, hg₁.comp hf₂, ?_, ?_⟩
  · filter_upwards [hgf₁, hf₁.quasiMeasurePreserving.ae hfg₂] with k hk₁ hk₂
    simp only [Function.comp_apply, hk₂, hk₁]
  · filter_upwards [hgf₂, hf₂.quasiMeasurePreserving.ae hfg₁] with k hk₂ hk₁
    simp only [Function.comp_apply, hk₁, hk₂]

/-- For any countable group `G` and any two atomless standard Borel probability spaces `(K₁, ν₁)`
and `(K₂, ν₂)`, the generalized Bernoulli shifts `measure G ν₁` and `measure G ν₂` are mod-zero
measurably conjugate. -/
theorem isModZeroConjugate_of_nullSingletonClass
    {G K₁ K₂ : Type*} [Group G] [Countable G]
    [MeasurableSpace K₁] [StandardBorelSpace K₁]
    [MeasurableSpace K₂] [StandardBorelSpace K₂]
    (ν₁ : Measure K₁) (ν₂ : Measure K₂)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    [NullSingletonClass ν₁] [NullSingletonClass ν₂] :
    IsModZeroConjugate G (measure G ν₁) (measure G ν₂) := by
  obtain ⟨φ, ψ, hφ, hψ, hleft, hright⟩ :=
    exists_mpModNull_equiv_of_nullSingletonClass ν₁ ν₂
  refine ⟨mapBase G φ, mapBase G ψ,
    isModZeroFactorMap_mapBase G hφ, isModZeroFactorMap_mapBase G hψ, ?_, ?_⟩
  · have hcoord : ∀ g : G, ∀ᵐ ω ∂(measure G ν₁), ψ (φ (ω g)) = ω g := fun g ↦
      ((measurePreserving_eval_infinitePi (fun _ : G ↦ ν₁) g).comp
        (measurePreserving_measurableEquivPi G ν₁)).quasiMeasurePreserving.ae hleft
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    ext g; exact hω g
  · have hcoord : ∀ g : G, ∀ᵐ ω ∂(measure G ν₂), φ (ψ (ω g)) = ω g := fun g ↦
      ((measurePreserving_eval_infinitePi (fun _ : G ↦ ν₂) g).comp
        (measurePreserving_measurableEquivPi G ν₂)).quasiMeasurePreserving.ae hright
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    ext g; exact hω g

/-- For any countable group `G` and any atomless standard Borel probability space `(K, ν)`, the
generalized Bernoulli shift `measure G ν` is mod-zero measurably conjugate to
`measure G (ν.prod ν)`. -/
theorem isModZeroConjugate_prod_self_of_nullSingletonClass
    {G K : Type*} [Group G] [Countable G]
    [MeasurableSpace K] [StandardBorelSpace K]
    (ν : Measure K) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    IsModZeroConjugate G (measure G ν) (measure G (ν.prod ν)) := by
  have _ : NullSingletonClass (ν.prod ν) := ⟨fun p ↦ by
    rcases p with ⟨a, b⟩
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, measure_singleton, zero_mul]⟩
  exact isModZeroConjugate_of_nullSingletonClass ν (ν.prod ν)

end AtomlessBase

end MulAction.BernoulliShift
