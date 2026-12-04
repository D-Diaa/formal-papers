module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.ArrivalMeasure
public import TauCeti.Probability.Renewal.Basic
public import PaperLib.Probability.PointProcess.ArrivalTimeChange
import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Ordered Poisson Arrival Processes, Multiplicity Sequences, and Poisson-Step Walks

This module provides canonical constructions on `Mathlib` and `TauCeti` probability spaces for:

1. **Rate-1 Poisson arrival processes on `[0, ∞)`** (`ProbabilityTheory.unitPoissonInterarrivalLaw`,
   `ProbabilityTheory.poissonArrival`), realized as partial sums of i.i.d. unit-rate exponential
   interarrival times, together with their Poisson random measure characterization, strict
   monotonicity, and almost-sure divergence to `+∞`.
2. **Ordered sequences of discrete Poisson multiplicity processes on `ℕ_{>0}`**
   (`ProbabilityTheory.poissonMultiplicityLaw`, `ProbabilityTheory.orderedNatMultiset`), recording
   the nondecreasing enumeration of elements of a multiplicity configuration on positive integers,
   with measurability, cumulative-count characterization, monotonicity, and almost-sure infinitude
   whenever the positive-index intensity series diverges.
3. **Integer random walks with `Pois(1) - 1` and `1 - Pois(1)` increments**
   (`ProbabilityTheory.poissonStepLaw`, `ProbabilityTheory.negPoissonStepLaw`,
   `ProbabilityTheory.poissonWalk`, `ProbabilityTheory.IsUpperWalk`,
   `ProbabilityTheory.IsLowerWalk`), with measurability and almost-sure step-bound properties.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ProbabilityTheory.unitPoissonInterarrivalLaw`, `ProbabilityTheory.poissonArrival`,
  `ProbabilityTheory.isPoissonRandomMeasure_unitPoissonInterarrivalLaw`,
  `ProbabilityTheory.ae_strictMono_poissonArrival`,
  `ProbabilityTheory.ae_tendsto_poissonArrival_atTop`.
- `ProbabilityTheory.poissonMultiplicityLaw`, `ProbabilityTheory.orderedNatMultiset`,
  `ProbabilityTheory.orderedNatMultiset_le_iff`, `ProbabilityTheory.orderedNatMultiset_mono`,
  `ProbabilityTheory.measurable_orderedNatMultiset_pi`,
  `ProbabilityTheory.ae_unbounded_partialSum_poissonMultiplicityLaw`.
- `ProbabilityTheory.poissonStepLaw`, `ProbabilityTheory.negPoissonStepLaw`,
  `ProbabilityTheory.poissonWalk`, `ProbabilityTheory.IsUpperWalk`,
  `ProbabilityTheory.IsLowerWalk`,
  `ProbabilityTheory.ae_isUpperWalk_infinitePi_poissonStepLaw`,
  `ProbabilityTheory.ae_isLowerWalk_infinitePi_negPoissonStepLaw`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Rate-1 Poisson Arrival Process -/

/-- Canonical law of an i.i.d. sequence of unit-rate `NNReal`-valued exponential interarrival
times on `ℕ → ℝ≥0`. -/
noncomputable def unitPoissonInterarrivalLaw : Measure (ℕ → ℝ≥0) :=
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure (by norm_num)
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1

/-- Definitional unfolding of `unitPoissonInterarrivalLaw`. -/
theorem unitPoissonInterarrivalLaw_def :
    unitPoissonInterarrivalLaw =
      have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
        TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure (by norm_num)
      Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1 := by
  rfl

/-- `unitPoissonInterarrivalLaw` is a probability measure. -/
instance instIsProbabilityMeasureUnitPoissonInterarrivalLaw :
    IsProbabilityMeasure unitPoissonInterarrivalLaw := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure (by norm_num)
  rw [unitPoissonInterarrivalLaw_def]
  infer_instance

/-- The `i`-th arrival time of the interarrival sequence `ω : ℕ → ℝ≥0`, cast to `ℝ`, with
`poissonArrival ω 0 = 0` and `poissonArrival ω (i + 1) = poissonArrival ω i + ω i`. -/
def poissonArrival (ω : ℕ → ℝ≥0) (i : ℕ) : ℝ :=
  (TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) i ω : ℝ)

/-- Definitional unfolding of `poissonArrival`. -/
theorem poissonArrival_def (ω : ℕ → ℝ≥0) (i : ℕ) :
    poissonArrival ω i = (TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) i ω : ℝ) := by
  rfl

/-- The `0`-th Poisson arrival time is `0`. -/
@[simp]
theorem poissonArrival_zero (ω : ℕ → ℝ≥0) : poissonArrival ω 0 = 0 := by
  simp [poissonArrival_def, TauCeti.Probability.arrival_zero]

/-- Successor recurrence for Poisson arrival times. -/
theorem poissonArrival_succ (ω : ℕ → ℝ≥0) (i : ℕ) :
    poissonArrival ω (i + 1) = poissonArrival ω i + (ω i : ℝ) := by
  simp [poissonArrival_def, TauCeti.Probability.arrival_succ]

/-- Every Poisson arrival time is nonnegative. -/
theorem poissonArrival_nonneg (ω : ℕ → ℝ≥0) (i : ℕ) : 0 ≤ poissonArrival ω i := by
  rw [poissonArrival_def]
  exact NNReal.coe_nonneg _

/-- For every interarrival sequence `ω`, the arrival sequence `poissonArrival ω` is monotone. -/
theorem monotone_poissonArrival (ω : ℕ → ℝ≥0) : Monotone (poissonArrival ω) := by
  intro i j hij
  rw [poissonArrival_def, poissonArrival_def]
  exact NNReal.coe_le_coe.mpr
    (TauCeti.Probability.monotone_arrival (T := fun n (w : ℕ → ℝ≥0) ↦ w n) ω hij)

/-- For each index `i`, the `i`-th Poisson arrival time is measurable. -/
theorem measurable_poissonArrival (i : ℕ) :
    Measurable fun ω : ℕ → ℝ≥0 ↦ poissonArrival ω i := by
  have hT : ∀ n : ℕ, Measurable fun w : ℕ → ℝ≥0 ↦ w n := fun n ↦ measurable_pi_apply n
  exact NNReal.continuous_coe.measurable.comp (TauCeti.Probability.measurable_arrival hT i)

/-- The map sending an interarrival sequence to its sequence of arrival times is measurable. -/
theorem measurable_poissonArrival_pi : Measurable poissonArrival :=
  Measurable.of_eval fun i ↦ measurable_poissonArrival i

private theorem map_coe_nnrealExpMeasure_one :
    (TauCeti.Probability.nnrealExpMeasure 1).map (fun x : ℝ≥0 ↦ (x : ℝ)) = expMeasure 1 := by
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
  have hcongr :
      (NNReal.toReal ∘ Real.toNNReal) =ᵐ[expMeasure 1] id := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    exact Real.coe_toNNReal x hx.le
  rw [Measure.map_congr hcongr, Measure.map_id]

private theorem hasLaw_coe_coord_unitPoissonInterarrivalLaw (n : ℕ) :
    HasLaw (fun ω : ℕ → ℝ≥0 ↦ (ω n : ℝ)) (expMeasure (1 : ℝ≥0)) unitPoissonInterarrivalLaw := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure (by norm_num)
  refine ⟨(NNReal.continuous_coe.measurable.comp (measurable_pi_apply n)).aemeasurable, ?_⟩
  have hmap :
      unitPoissonInterarrivalLaw.map (fun ω : ℕ → ℝ≥0 ↦ ω n) =
        TauCeti.Probability.nnrealExpMeasure 1 := by
    rw [unitPoissonInterarrivalLaw_def]
    exact Measure.infinitePi_map_eval _ n
  have hcomp :
      unitPoissonInterarrivalLaw.map (fun ω : ℕ → ℝ≥0 ↦ (ω n : ℝ)) =
        (unitPoissonInterarrivalLaw.map (fun ω : ℕ → ℝ≥0 ↦ ω n)).map (fun x : ℝ≥0 ↦ (x : ℝ)) := by
    rw [Measure.map_map NNReal.continuous_coe.measurable (measurable_pi_apply n)]
    rfl
  rw [hcomp, hmap, NNReal.coe_one]
  exact map_coe_nnrealExpMeasure_one

private theorem iIndepFun_coord_unitPoissonInterarrivalLaw :
    iIndepFun (fun n (w : ℕ → ℝ≥0) ↦ w n) unitPoissonInterarrivalLaw := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure (by norm_num)
  rw [unitPoissonInterarrivalLaw_def]
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ≥0) ↦ x) (fun _ ↦ measurable_id)

/-- Under `unitPoissonInterarrivalLaw`, the renewal arrival measure of the coordinate interarrival
times is a Poisson random measure on `ℝ≥0` with intensity `(1 : ℝ≥0∞) • TauCeti.nnvolume`. -/
theorem isPoissonRandomMeasure_unitPoissonInterarrivalLaw :
    TauCeti.Probability.IsPoissonRandomMeasure unitPoissonInterarrivalLaw
      (TauCeti.Probability.renewalArrivalMeasure (fun n (w : ℕ → ℝ≥0) ↦ w n))
      ((1 : ℝ≥0∞) • TauCeti.nnvolume) :=
  TauCeti.Probability.isPoissonRandomMeasure_renewalArrivalMeasure_nnreal
    (fun n ↦ measurable_pi_apply n)
    iIndepFun_coord_unitPoissonInterarrivalLaw
    hasLaw_coe_coord_unitPoissonInterarrivalLaw

/-- Almost surely under `unitPoissonInterarrivalLaw`, the Poisson arrival sequence is strictly
increasing. -/
theorem ae_strictMono_poissonArrival :
    ∀ᵐ ω ∂unitPoissonInterarrivalLaw, StrictMono (poissonArrival ω) := by
  have hpos : ∀ᵐ ω ∂unitPoissonInterarrivalLaw, ∀ n : ℕ, 0 < (ω n : ℝ) :=
    ae_all_iff.mpr fun n ↦
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
        (hasLaw_coe_coord_unitPoissonInterarrivalLaw n)
  filter_upwards [hpos] with ω hω
  exact strictMono_nat_of_lt_succ fun n ↦ by
    rw [poissonArrival_succ]
    linarith [hω n]

/-- Almost surely under `unitPoissonInterarrivalLaw`, the Poisson arrival times diverge to `+∞`. -/
theorem ae_tendsto_poissonArrival_atTop :
    ∀ᵐ ω ∂unitPoissonInterarrivalLaw, Tendsto (poissonArrival ω) atTop atTop := by
  have hnn :
      ∀ᵐ ω ∂unitPoissonInterarrivalLaw,
        Tendsto (fun n ↦ TauCeti.Probability.arrival (fun k (w : ℕ → ℝ≥0) ↦ w k) n ω)
          atTop atTop :=
    TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure
      iIndepFun_coord_unitPoissonInterarrivalLaw
      hasLaw_coe_coord_unitPoissonInterarrivalLaw
  filter_upwards [hnn] with ω hω
  exact NNReal.tendsto_coe_atTop.mpr hω

/-! ### Section 2: Ordered Discrete Multiplicity Process on `ℕ_{>0}` -/

/-- Canonical law of an independent sequence of Poisson multiplicities on `ℕ` with intensity
profile `r : ℕ → ℝ≥0`. -/
noncomputable def poissonMultiplicityLaw (r : ℕ → ℝ≥0) : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun i : ℕ ↦ poissonMeasure (r i)

/-- Definitional unfolding of `poissonMultiplicityLaw`. -/
theorem poissonMultiplicityLaw_def (r : ℕ → ℝ≥0) :
    poissonMultiplicityLaw r = Measure.infinitePi fun i : ℕ ↦ poissonMeasure (r i) := by
  rfl

/-- `poissonMultiplicityLaw r` is a probability measure for every intensity profile `r`. -/
instance instIsProbabilityMeasurePoissonMultiplicityLaw (r : ℕ → ℝ≥0) :
    IsProbabilityMeasure (poissonMultiplicityLaw r) := by
  rw [poissonMultiplicityLaw_def]
  infer_instance

/-- The `ℓ`-th element (in nondecreasing order, `1`-indexed) of the discrete multiset on `ℕ_{>0}`
whose element `i ≥ 1` has multiplicity `m i`, with `orderedNatMultiset m 0 = 0` and convention
`0` if the total multiplicity is strictly smaller than `ℓ`. -/
noncomputable def orderedNatMultiset (m : ℕ → ℕ) (ℓ : ℕ) : ℕ :=
  if ℓ = 0 then 0 else sInf {k : ℕ | ℓ ≤ ∑ i ∈ Finset.Icc 1 k, m i}

/-- Definitional unfolding of `orderedNatMultiset`. -/
theorem orderedNatMultiset_def (m : ℕ → ℕ) (ℓ : ℕ) :
    orderedNatMultiset m ℓ =
      if ℓ = 0 then 0 else sInf {k : ℕ | ℓ ≤ ∑ i ∈ Finset.Icc 1 k, m i} := by
  rfl

/-- At index `0`, the ordered multiset sequence takes the value `0`. -/
@[simp]
theorem orderedNatMultiset_zero (m : ℕ → ℕ) : orderedNatMultiset m 0 = 0 := by
  simp [orderedNatMultiset_def]

/-- Exact cumulative-count characterization of `orderedNatMultiset m ℓ`: when `ℓ ≥ 1` and the
cumulative multiplicities eventually reach `ℓ`, `orderedNatMultiset m ℓ ≤ k` holds if and only if
the cumulative multiplicity up to `k` is at least `ℓ`. -/
theorem orderedNatMultiset_le_iff {m : ℕ → ℕ} {ℓ k : ℕ} (hℓ : 1 ≤ ℓ)
    (hfin : ∃ K : ℕ, ℓ ≤ ∑ i ∈ Finset.Icc 1 K, m i) :
    orderedNatMultiset m ℓ ≤ k ↔ ℓ ≤ ∑ i ∈ Finset.Icc 1 k, m i := by
  have hℓ0 : ℓ ≠ 0 := by omega
  rw [orderedNatMultiset_def, ite_eq_right_iff.mpr fun h ↦ absurd h hℓ0]
  set S : Set ℕ := {j : ℕ | ℓ ≤ ∑ i ∈ Finset.Icc 1 j, m i}
  have hS : S.Nonempty := hfin
  constructor
  · intro hk
    have hmem : sInf S ∈ S := Nat.sInf_mem hS
    have hsub : Finset.Icc 1 (sInf S) ⊆ Finset.Icc 1 k :=
      Finset.Icc_subset_Icc_right hk
    exact le_trans hmem (Finset.sum_le_sum_of_subset hsub)
  · intro hk
    exact Nat.sInf_le hk

/-- When `ℓ ≥ 1` and the cumulative multiplicities eventually reach `ℓ`, the `ℓ`-th ordered element
lies in `ℕ_{>0}`. -/
theorem one_le_orderedNatMultiset {m : ℕ → ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hfin : ∃ K : ℕ, ℓ ≤ ∑ i ∈ Finset.Icc 1 K, m i) :
    1 ≤ orderedNatMultiset m ℓ := by
  by_contra hlt
  have hzero : orderedNatMultiset m ℓ ≤ 0 := by omega
  have hle := (orderedNatMultiset_le_iff hℓ hfin).mp hzero
  simp at hle
  omega

/-- If the cumulative multiplicities on `ℕ_{>0}` are unbounded, then `orderedNatMultiset m` is
monotone. -/
theorem orderedNatMultiset_mono {m : ℕ → ℕ}
    (hfin : ∀ ℓ : ℕ, ∃ K : ℕ, ℓ ≤ ∑ i ∈ Finset.Icc 1 K, m i) :
    Monotone (orderedNatMultiset m) := by
  intro ℓ₁ ℓ₂ h12
  by_cases h0 : ℓ₁ = 0
  · subst h0
    simp
  · have h1 : 1 ≤ ℓ₁ := by omega
    have h2 : 1 ≤ ℓ₂ := le_trans h1 h12
    rw [orderedNatMultiset_le_iff h1 (hfin ℓ₁)]
    have h2le : ℓ₂ ≤ ∑ i ∈ Finset.Icc 1 (orderedNatMultiset m ℓ₂), m i :=
      (orderedNatMultiset_le_iff h2 (hfin ℓ₂)).mp le_rfl
    exact le_trans h12 h2le

private theorem orderedNatMultiset_eq_zero_iff {m : ℕ → ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    orderedNatMultiset m ℓ = 0 ↔ ∀ K : ℕ, ∑ i ∈ Finset.Icc 1 K, m i < ℓ := by
  have hℓ0 : ℓ ≠ 0 := by omega
  constructor
  · intro hz K
    by_contra hge
    push Not at hge
    have h1 := one_le_orderedNatMultiset hℓ ⟨K, hge⟩
    omega
  · intro hall
    rw [orderedNatMultiset_def, ite_eq_right_iff.mpr fun h ↦ absurd h hℓ0]
    have hempty : {k : ℕ | ℓ ≤ ∑ i ∈ Finset.Icc 1 k, m i} = ∅ := by
      ext k
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact hall k
    rw [hempty, Nat.sInf_empty]

private theorem orderedNatMultiset_eq_pos_iff {m : ℕ → ℕ} {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) :
    orderedNatMultiset m ℓ = k ↔
      ℓ ≤ ∑ i ∈ Finset.Icc 1 k, m i ∧ ∑ i ∈ Finset.Icc 1 (k - 1), m i < ℓ := by
  constructor
  · intro heq
    have hfin : ∃ K : ℕ, ℓ ≤ ∑ i ∈ Finset.Icc 1 K, m i := by
      by_contra hno
      push Not at hno
      have hz := (orderedNatMultiset_eq_zero_iff hℓ).mpr hno
      omega
    have hle : ℓ ≤ ∑ i ∈ Finset.Icc 1 k, m i :=
      (orderedNatMultiset_le_iff hℓ hfin).mp heq.le
    have hlt : ∑ i ∈ Finset.Icc 1 (k - 1), m i < ℓ := by
      by_contra hge
      push Not at hge
      have hle' : orderedNatMultiset m ℓ ≤ k - 1 :=
        (orderedNatMultiset_le_iff hℓ hfin).mpr hge
      omega
    exact ⟨hle, hlt⟩
  · rintro ⟨hle, hlt⟩
    have hfin : ∃ K : ℕ, ℓ ≤ ∑ i ∈ Finset.Icc 1 K, m i := ⟨k, hle⟩
    have h1 : orderedNatMultiset m ℓ ≤ k := (orderedNatMultiset_le_iff hℓ hfin).mpr hle
    have h2 : ¬ orderedNatMultiset m ℓ ≤ k - 1 := by
      rw [orderedNatMultiset_le_iff hℓ hfin]
      omega
    omega

/-- For each `ℓ : ℕ`, the `ℓ`-th ordered element `m ↦ orderedNatMultiset m ℓ` is measurable. -/
theorem measurable_orderedNatMultiset (ℓ : ℕ) :
    Measurable fun m : ℕ → ℕ ↦ orderedNatMultiset m ℓ := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    simp [orderedNatMultiset_zero]
  · have hℓ1 : 1 ≤ ℓ := by omega
    have hsum : ∀ n : ℕ, Measurable fun m : ℕ → ℕ ↦ ∑ i ∈ Finset.Icc 1 n, m i := fun n ↦
      Finset.measurable_sum (Finset.Icc 1 n) fun i _ ↦ measurable_pi_apply i
    refine measurable_to_countable' fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk
      have hset :
          (fun m : ℕ → ℕ ↦ orderedNatMultiset m ℓ) ⁻¹' {0} =
            ⋂ K : ℕ, {m : ℕ → ℕ | ∑ i ∈ Finset.Icc 1 K, m i < ℓ} := by
        ext m
        simp [orderedNatMultiset_eq_zero_iff hℓ1]
      rw [hset]
      exact MeasurableSet.iInter fun K ↦ measurableSet_lt (hsum K) measurable_const
    · have hk1 : 1 ≤ k := by omega
      have hset :
          (fun m : ℕ → ℕ ↦ orderedNatMultiset m ℓ) ⁻¹' {k} =
            {m : ℕ → ℕ | ℓ ≤ ∑ i ∈ Finset.Icc 1 k, m i} ∩
              {m : ℕ → ℕ | ∑ i ∈ Finset.Icc 1 (k - 1), m i < ℓ} := by
        ext m
        simp [orderedNatMultiset_eq_pos_iff hℓ1 hk1]
      rw [hset]
      exact (measurableSet_le measurable_const (hsum k)).inter
        (measurableSet_lt (hsum (k - 1)) measurable_const)

/-- The map sending a multiplicity configuration to its ordered sequence is measurable. -/
theorem measurable_orderedNatMultiset_pi : Measurable orderedNatMultiset :=
  Measurable.of_eval fun ℓ ↦ measurable_orderedNatMultiset ℓ

private theorem min_div_two_le_one_sub_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    min x 1 / 2 ≤ 1 - Real.exp (-x) := by
  have h1x : 0 < 1 + x := by linarith
  have hexp : 1 + x ≤ Real.exp x := by
    linarith [Real.add_one_le_exp x]
  have hinv : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ h1x hexp
  have hfrac : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    have hsub : 1 - (1 + x)⁻¹ = x / (1 + x) := by
      field_simp [h1x.ne']
      ring
    linarith
  by_cases hle : x ≤ 1
  · rw [min_eq_left hle]
    have hdiv : x / 2 ≤ x / (1 + x) :=
      div_le_div_of_nonneg_left hx h1x (by linarith)
    linarith
  · push Not at hle
    rw [min_eq_right hle.le]
    have hdiv : (1 : ℝ) / 2 ≤ x / (1 + x) := by
      rw [div_le_div_iff₀ (by norm_num) h1x]
      linarith
    linarith

private theorem not_summable_one_sub_exp_neg {r : ℕ → ℝ≥0}
    (hdiv : ¬ Summable fun i : ℕ ↦ (r (i + 1) : ℝ)) :
    ¬ Summable fun i : ℕ ↦ 1 - Real.exp (-(r (i + 1) : ℝ)) := by
  intro hsum
  have hmin_div : Summable fun i : ℕ ↦ min (r (i + 1) : ℝ) 1 / 2 :=
    Summable.of_nonneg_of_le
      (fun i ↦ div_nonneg (le_min (NNReal.coe_nonneg _) zero_le_one) (by norm_num))
      (fun i ↦ min_div_two_le_one_sub_exp_neg (NNReal.coe_nonneg _))
      hsum
  have hmin : Summable fun i : ℕ ↦ min (r (i + 1) : ℝ) 1 := by
    simpa [div_eq_mul_inv] using hmin_div.mul_right 2
  have htend : Tendsto (fun i : ℕ ↦ min (r (i + 1) : ℝ) 1) atTop (𝓝 0) :=
    hmin.tendsto_atTop_zero
  have hev_lt : ∀ᶠ i in atTop, min (r (i + 1) : ℝ) 1 < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  have hev_eq : (fun i : ℕ ↦ min (r (i + 1) : ℝ) 1) =ᶠ[atTop] fun i ↦ (r (i + 1) : ℝ) := by
    filter_upwards [hev_lt] with i hi
    have hlt : (r (i + 1) : ℝ) < 1 := by
      by_contra hge
      push Not at hge
      rw [min_eq_right hge] at hi
      exact lt_irrefl 1 hi
    exact min_eq_left hlt.le
  exact hdiv ((summable_congr_atTop hev_eq).mp hmin)

private theorem unbounded_partialSum_of_frequently_pos {m : ℕ → ℕ}
    (hfreq : ∃ᶠ i in atTop, 1 ≤ m (i + 1)) :
    ∀ ℓ : ℕ, ∃ K : ℕ, ℓ ≤ ∑ i ∈ Finset.Icc 1 K, m i := by
  intro ℓ
  induction ℓ with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ ℓ ih =>
    rcases ih with ⟨K, hK⟩
    rcases (Filter.frequently_atTop.mp hfreq) K with ⟨j, hjK, hj1⟩
    refine ⟨j + 1, ?_⟩
    have hsub : insert (j + 1) (Finset.Icc 1 K) ⊆ Finset.Icc 1 (j + 1) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxI
      · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      · rcases Finset.mem_Icc.mp hxI with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    have hnotmem : j + 1 ∉ Finset.Icc 1 K := by
      simp only [Finset.mem_Icc]
      omega
    calc
      ℓ + 1 ≤ (∑ i ∈ Finset.Icc 1 K, m i) + m (j + 1) := by omega
      _ = ∑ i ∈ insert (j + 1) (Finset.Icc 1 K), m i := by
        rw [Finset.sum_insert hnotmem, add_comm]
      _ ≤ ∑ i ∈ Finset.Icc 1 (j + 1), m i := Finset.sum_le_sum_of_subset hsub

/-- If the positive-index Poisson intensity series `∑_{i ≥ 1} r i` diverges, then almost surely
under `poissonMultiplicityLaw r`, the cumulative multiplicities on `ℕ_{>0}` are unbounded. -/
theorem ae_unbounded_partialSum_poissonMultiplicityLaw {r : ℕ → ℝ≥0}
    (hdiv : ¬ Summable fun i : ℕ ↦ (r (i + 1) : ℝ)) :
    ∀ᵐ m ∂poissonMultiplicityLaw r, ∀ ℓ : ℕ, ∃ K : ℕ, ℓ ≤ ∑ i ∈ Finset.Icc 1 K, m i := by
  let μ := poissonMultiplicityLaw r
  let E : ℕ → Set (ℕ → ℕ) := fun i ↦ {m : ℕ → ℕ | 1 ≤ m (i + 1)}
  have hEm : ∀ i : ℕ, MeasurableSet (E i) := fun i ↦
    measurableSet_le measurable_const (measurable_pi_apply (i + 1))
  have hindep_coord : iIndepFun (fun i (m : ℕ → ℕ) ↦ m (i + 1)) μ := by
    have h0 : iIndepFun (fun i (m : ℕ → ℕ) ↦ m i) μ := by
      rw [show μ = Measure.infinitePi fun i : ℕ ↦ poissonMeasure (r i) from rfl]
      exact iIndepFun_infinitePi (X := fun (_ : ℕ) (n : ℕ) ↦ n) (fun _ ↦ measurable_id)
    exact h0.precomp Nat.succ_injective
  have hEindep : iIndepSet E μ := by
    rw [iIndepSet_iff_meas_biInter hEm]
    intro s
    exact hindep_coord.meas_biInter fun i _ ↦ ⟨Ici 1, measurableSet_Ici, rfl⟩
  have hEmeas : ∀ i : ℕ, μ (E i) = ENNReal.ofReal (1 - Real.exp (-(r (i + 1) : ℝ))) := by
    intro i
    have hmap : μ.map (fun m : ℕ → ℕ ↦ m (i + 1)) = poissonMeasure (r (i + 1)) := by
      rw [show μ = Measure.infinitePi fun j : ℕ ↦ poissonMeasure (r j) from rfl]
      exact Measure.infinitePi_map_eval _ (i + 1)
    have hEq : μ (E i) = poissonMeasure (r (i + 1)) (Ici 1) := by
      rw [← hmap, Measure.map_apply (measurable_pi_apply (i + 1)) measurableSet_Ici]
      rfl
    have hcompl : (Ici (1 : ℕ)) = ({0} : Set ℕ)ᶜ := by
      ext n
      simp only [mem_Ici, mem_compl_iff, mem_singleton_iff]
      omega
    rw [hEq, hcompl, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _),
      measure_univ, poissonMeasure_singleton]
    have hzero :
        ENNReal.ofReal (Real.exp (-(r (i + 1) : ℝ)) * (r (i + 1) : ℝ) ^ 0 / (Nat.factorial 0 : ℝ)) =
          ENNReal.ofReal (Real.exp (-(r (i + 1) : ℝ))) := by
      simp
    rw [hzero, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _)]
  have htsum : (∑' i : ℕ, μ (E i)) = ∞ := by
    by_contra hne
    have hsum_toReal : Summable fun i : ℕ ↦ (μ (E i)).toReal :=
      ENNReal.summable_toReal hne
    have hsum_real : Summable fun i : ℕ ↦ 1 - Real.exp (-(r (i + 1) : ℝ)) := by
      have heq : (fun i : ℕ ↦ (μ (E i)).toReal) = fun i : ℕ ↦ 1 - Real.exp (-(r (i + 1) : ℝ)) := by
        ext i
        rw [hEmeas i, ENNReal.toReal_ofReal]
        have hle : Real.exp (-(r (i + 1) : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNReal.coe_nonneg _))
        linarith
      rwa [← heq]
    exact not_summable_one_sub_exp_neg hdiv hsum_real
  have hlimsup : μ (limsup E atTop) = 1 :=
    measure_limsup_eq_one hEm hEindep htsum
  have hmeas_limsup : MeasurableSet (limsup E atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hEm _
  have hae : ∀ᵐ m ∂μ, m ∈ limsup E atTop := by
    rw [ae_iff]
    change μ (limsup E atTop)ᶜ = 0
    rw [prob_compl_eq_zero_iff hmeas_limsup]
    exact hlimsup
  filter_upwards [hae] with m hm
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hm
  have hfreq : ∃ᶠ i in atTop, 1 ≤ m (i + 1) := by
    rw [Filter.frequently_atTop]
    intro N
    have hN := mem_iInter.mp hm N
    rcases mem_iUnion.mp hN with ⟨i, hi⟩
    rcases mem_iUnion.mp hi with ⟨hiN, hmE⟩
    exact ⟨i, hiN, hmE⟩
  exact unbounded_partialSum_of_frequently_pos hfreq

/-! ### Section 3: Random Walks with `Pois(1) - 1` and `1 - Pois(1)` Increments -/

/-- The law on `ℤ` of `N - 1` where `N ~ Pois(1)`. -/
noncomputable def poissonStepLaw : Measure ℤ :=
  (poissonMeasure 1).map fun n : ℕ ↦ (n : ℤ) - 1

/-- Definitional unfolding of `poissonStepLaw`. -/
theorem poissonStepLaw_def :
    poissonStepLaw = (poissonMeasure 1).map fun n : ℕ ↦ (n : ℤ) - 1 := by
  rfl

/-- The law on `ℤ` of `1 - N` where `N ~ Pois(1)`. -/
noncomputable def negPoissonStepLaw : Measure ℤ :=
  (poissonMeasure 1).map fun n : ℕ ↦ 1 - (n : ℤ)

/-- Definitional unfolding of `negPoissonStepLaw`. -/
theorem negPoissonStepLaw_def :
    negPoissonStepLaw = (poissonMeasure 1).map fun n : ℕ ↦ 1 - (n : ℤ) := by
  rfl

/-- `poissonStepLaw` is a probability measure on `ℤ`. -/
instance instIsProbabilityMeasurePoissonStepLaw : IsProbabilityMeasure poissonStepLaw := by
  rw [poissonStepLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

/-- `negPoissonStepLaw` is a probability measure on `ℤ`. -/
instance instIsProbabilityMeasureNegPoissonStepLaw : IsProbabilityMeasure negPoissonStepLaw := by
  rw [negPoissonStepLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

/-- The `1`-indexed partial-sum walk associated to an integer increment sequence `ξ : ℕ → ℤ`,
defined by `poissonWalk ξ i = ∑ j ∈ Finset.Icc 1 i, ξ j`. -/
def poissonWalk (ξ : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 i, ξ j

/-- Definitional unfolding of `poissonWalk`. -/
theorem poissonWalk_def (ξ : ℕ → ℤ) (i : ℕ) :
    poissonWalk ξ i = ∑ j ∈ Finset.Icc 1 i, ξ j := by
  rfl

/-- The walk `poissonWalk ξ` starts at `0`. -/
@[simp]
theorem poissonWalk_zero (ξ : ℕ → ℤ) : poissonWalk ξ 0 = 0 := by
  simp [poissonWalk_def]

/-- Successor recurrence for `poissonWalk`. -/
theorem poissonWalk_succ (ξ : ℕ → ℤ) (i : ℕ) :
    poissonWalk ξ (i + 1) = poissonWalk ξ i + ξ (i + 1) := by
  rw [poissonWalk_def, poissonWalk_def]
  have hIcc : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : i + 1 ∉ Finset.Icc 1 i := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnotmem, add_comm]

/-- For `i ≥ 1`, the `i`-th increment of `poissonWalk ξ` equals `ξ i`. -/
theorem poissonWalk_sub_pred (ξ : ℕ → ℤ) {i : ℕ} (hi : 1 ≤ i) :
    poissonWalk ξ i - poissonWalk ξ (i - 1) = ξ i := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 1 := ⟨i - 1, by omega⟩
  simp [poissonWalk_succ]

/-- For each time `i : ℕ`, the walk coordinate `ξ ↦ poissonWalk ξ i` is measurable. -/
theorem measurable_poissonWalk (i : ℕ) : Measurable fun ξ : ℕ → ℤ ↦ poissonWalk ξ i :=
  Finset.measurable_sum (Finset.Icc 1 i) fun j _ ↦ measurable_pi_apply j

/-- The map sending an increment sequence to its partial-sum walk is measurable. -/
theorem measurable_poissonWalk_pi : Measurable poissonWalk :=
  Measurable.of_eval fun i ↦ measurable_poissonWalk i

/-- A walk `β : ℕ → ℤ` is an *upper walk* if it starts at `0` and every step is bounded below
by `-1`. -/
def IsUpperWalk (β : ℕ → ℤ) : Prop :=
  β 0 = 0 ∧ ∀ i : ℕ, 1 ≤ i → -1 ≤ β i - β (i - 1)

/-- Definitional unfolding of `IsUpperWalk`. -/
theorem isUpperWalk_def :
    IsUpperWalk = fun β : ℕ → ℤ ↦ β 0 = 0 ∧ ∀ i : ℕ, 1 ≤ i → -1 ≤ β i - β (i - 1) := by
  rfl

/-- Characterization of `IsUpperWalk`. -/
@[simp]
theorem isUpperWalk_iff (β : ℕ → ℤ) :
    IsUpperWalk β ↔ β 0 = 0 ∧ ∀ i : ℕ, 1 ≤ i → -1 ≤ β i - β (i - 1) := by
  rfl

/-- A walk `β' : ℕ → ℤ` is a *lower walk* if it starts at `0` and every step is bounded above
by `1`. -/
def IsLowerWalk (β' : ℕ → ℤ) : Prop :=
  β' 0 = 0 ∧ ∀ i : ℕ, 1 ≤ i → β' i - β' (i - 1) ≤ 1

/-- Definitional unfolding of `IsLowerWalk`. -/
theorem isLowerWalk_def :
    IsLowerWalk = fun β' : ℕ → ℤ ↦ β' 0 = 0 ∧ ∀ i : ℕ, 1 ≤ i → β' i - β' (i - 1) ≤ 1 := by
  rfl

/-- Characterization of `IsLowerWalk`. -/
@[simp]
theorem isLowerWalk_iff (β' : ℕ → ℤ) :
    IsLowerWalk β' ↔ β' 0 = 0 ∧ ∀ i : ℕ, 1 ≤ i → β' i - β' (i - 1) ≤ 1 := by
  rfl

/-- If every positive-index increment of `ξ` is at least `-1`, then `poissonWalk ξ` is an upper
walk. -/
theorem isUpperWalk_poissonWalk_of_ge_neg_one {ξ : ℕ → ℤ} (hξ : ∀ i : ℕ, 1 ≤ i → -1 ≤ ξ i) :
    IsUpperWalk (poissonWalk ξ) := by
  refine ⟨poissonWalk_zero ξ, fun i hi ↦ ?_⟩
  rw [poissonWalk_sub_pred ξ hi]
  exact hξ i hi

/-- If every positive-index increment of `ξ` is at most `1`, then `poissonWalk ξ` is a lower
walk. -/
theorem isLowerWalk_poissonWalk_of_le_one {ξ : ℕ → ℤ} (hξ : ∀ i : ℕ, 1 ≤ i → ξ i ≤ 1) :
    IsLowerWalk (poissonWalk ξ) := by
  refine ⟨poissonWalk_zero ξ, fun i hi ↦ ?_⟩
  rw [poissonWalk_sub_pred ξ hi]
  exact hξ i hi

/-- Almost surely under the i.i.d. product law of `poissonStepLaw`, the partial-sum walk
`poissonWalk ξ` is an upper walk. -/
theorem ae_isUpperWalk_infinitePi_poissonStepLaw :
    ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ ↦ poissonStepLaw), IsUpperWalk (poissonWalk ξ) := by
  have hstep : ∀ᵐ x ∂poissonStepLaw, (-1 : ℤ) ≤ x := by
    rw [poissonStepLaw_def,
      ae_map_iff (measurable_of_countable _).aemeasurable measurableSet_Ici]
    exact Filter.Eventually.of_forall fun n : ℕ ↦ by omega
  have hall : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ ↦ poissonStepLaw), ∀ i : ℕ, (-1 : ℤ) ≤ ξ i := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hmap :
        (Measure.infinitePi (fun _ : ℕ ↦ poissonStepLaw)).map (fun ξ : ℕ → ℤ ↦ ξ i) =
          poissonStepLaw :=
      Measure.infinitePi_map_eval _ i
    have hstep' :
        ∀ᵐ x ∂(Measure.infinitePi (fun _ : ℕ ↦ poissonStepLaw)).map (fun ξ : ℕ → ℤ ↦ ξ i),
          x ∈ Ici (-1 : ℤ) := by
      simpa [hmap] using hstep
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Ici).mp hstep'
  filter_upwards [hall] with ξ hξ
  exact isUpperWalk_poissonWalk_of_ge_neg_one fun i _ ↦ hξ i

/-- Almost surely under the i.i.d. product law of `negPoissonStepLaw`, the partial-sum walk
`poissonWalk ξ` is a lower walk. -/
theorem ae_isLowerWalk_infinitePi_negPoissonStepLaw :
    ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ ↦ negPoissonStepLaw), IsLowerWalk (poissonWalk ξ) := by
  have hstep : ∀ᵐ x ∂negPoissonStepLaw, x ≤ (1 : ℤ) := by
    rw [negPoissonStepLaw_def,
      ae_map_iff (measurable_of_countable _).aemeasurable measurableSet_Iic]
    exact Filter.Eventually.of_forall fun n : ℕ ↦ by omega
  have hall : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ ↦ negPoissonStepLaw), ∀ i : ℕ, ξ i ≤ (1 : ℤ) := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hmap :
        (Measure.infinitePi (fun _ : ℕ ↦ negPoissonStepLaw)).map (fun ξ : ℕ → ℤ ↦ ξ i) =
          negPoissonStepLaw :=
      Measure.infinitePi_map_eval _ i
    have hstep' :
        ∀ᵐ x ∂(Measure.infinitePi (fun _ : ℕ ↦ negPoissonStepLaw)).map (fun ξ : ℕ → ℤ ↦ ξ i),
          x ∈ Iic (1 : ℤ) := by
      simpa [hmap] using hstep
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Iic).mp hstep'
  filter_upwards [hall] with ξ hξ
  exact isLowerWalk_poissonWalk_of_le_one fun i _ ↦ hξ i

end ProbabilityTheory
