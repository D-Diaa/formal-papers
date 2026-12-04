module

public import PaperLib.Probability.Combinatorics.InfiniteUrn.Basic
import Mathlib.Data.Set.FiniteExhaustion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Discrete-Time Infinite Urn Moments, Negative Covariance, and Poissonization

This module develops the discrete-time i.i.d. infinite urn occupancy moments, the Poissonized
mean comparison `0 ≤ ∫ occupiedCount - poissonUrnMean ≤ 1`, pairwise nonpositive covariance of
occupancy indicators (and the resulting Poissonized variance bound), and the exact Poissonization
thinning coupling at an independent `poissonMeasure r` horizon.

## Main declarations

* `PaperLib.ProbabilityTheory.measureReal_notMem_occupiedSet`,
  `PaperLib.ProbabilityTheory.measureReal_mem_occupiedSet`,
  `PaperLib.ProbabilityTheory.measureReal_notMem_occupiedSet_pair`: single- and pair-miss
  probabilities for `n` i.i.d. draws.
* `PaperLib.ProbabilityTheory.covariance_occupiedIndicator_eq`,
  `PaperLib.ProbabilityTheory.covariance_occupiedIndicator_nonpos`: exact pairwise covariance and
  nonpositive correlation between distinct urn occupancy indicators.
* `PaperLib.ProbabilityTheory.integral_occupiedCount`,
  `PaperLib.ProbabilityTheory.poissonUrnMean_le_integral_occupiedCount`,
  `PaperLib.ProbabilityTheory.integral_occupiedCount_sub_poissonUrnMean_le_one`,
  `PaperLib.ProbabilityTheory.variance_occupiedCount_le`,
  `PaperLib.ProbabilityTheory.variance_occupiedCount_le_poissonUrnVariance_add_one`: discrete
  occupancy mean, `[0, 1]` comparison with `poissonUrnMean`, and variance upper bounds.
* `PaperLib.ProbabilityTheory.iIndepSet_mem_occupiedSet_poisson`,
  `PaperLib.ProbabilityTheory.measureReal_mem_occupiedSet_poisson`,
  `PaperLib.ProbabilityTheory.integral_occupiedCount_poisson`,
  `PaperLib.ProbabilityTheory.variance_occupiedCount_poisson`: Poissonization thinning independence
  and exact moment identities when stopped at an independent Poisson horizon `N ~ poissonMeasure r`.

## Formalization notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

section DiscreteMomentsAndPoissonization

variable {ι Ω : Type*}

private lemma hasSum_prob_singleton_eq_one [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ν : Measure ι} [IsProbabilityMeasure ν] :
    HasSum (fun i : ι ↦ ν.real {i}) 1 := by
  have heq : (1 : ℝ≥0∞) = ∑' i : ι, ν {i} := by
    rw [← measure_iUnion (fun i j hij ↦ disjoint_singleton.mpr hij)
      (fun _ ↦ measurableSet_singleton _), iUnion_singleton_eq_range]
    simp
  have hsum_top : (∑' i : ι, ν {i}) ≠ ∞ := by
    rw [← heq]
    exact ENNReal.one_ne_top
  have hsumm : Summable fun i : ι ↦ ν.real {i} :=
    ENNReal.summable_toReal hsum_top
  have htsum : ∑' i : ι, ν.real {i} = 1 := by
    have h1 : ENNReal.ofReal (∑' i : ι, ν.real {i}) = 1 := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm]
      convert heq.symm using 1
      refine tsum_congr fun i ↦ ?_
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
    simpa [ENNReal.ofReal_eq_one] using h1
  rw [← htsum]
  exact hsumm.hasSum

private lemma hasSum_prob_preimage_eq_one [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ι} (hY : Measurable Y) :
    HasSum (fun i : ι ↦ P.real (Y ⁻¹' {i})) 1 := by
  have hmap : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hlaw : HasSum (fun i : ι ↦ (P.map Y).real {i}) 1 := hasSum_prob_singleton_eq_one
  have heq : (fun i : ι ↦ (P.map Y).real {i}) = fun i : ι ↦ P.real (Y ⁻¹' {i}) := by
    ext i
    rw [map_measureReal_apply (μ := P) hY (measurableSet_singleton i)]
  rwa [heq] at hlaw

private lemma one_sub_nat_mul_le_one_sub_pow {p : ℝ} (hp1 : p ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * p ≤ (1 - p) ^ n := by
  induction n with
  | zero => simp
  | succ m ihm =>
    have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    calc
      1 - ((m + 1 : ℕ) : ℝ) * p
          ≤ (1 - (m : ℝ) * p) * (1 - p) := by
            rw [Nat.cast_add, Nat.cast_one]
            nlinarith [sq_nonneg p]
      _ ≤ (1 - p) ^ m * (1 - p) := mul_le_mul_of_nonneg_right ihm h1
      _ = (1 - p) ^ (m + 1) := (pow_succ _ _).symm

private lemma integral_indicator_one_real {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {s : Set Ω} (hs : MeasurableSet s) :
    ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real s := by
  have h1 : (fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) ω) = s.indicator (1 : Ω → ℝ) := rfl
  rw [h1, integral_indicator_one hs]

private lemma variance_indicator_one_real {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : MeasurableSet s) :
    Var[s.indicator (fun _ ↦ (1 : ℝ)); P] = (1 - P.real s) * P.real s := by
  have hmem : MemLp (s.indicator (fun _ ↦ (1 : ℝ))) 2 P :=
    (memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet
  rw [variance_eq_sub hmem, integral_indicator_one_real hs]
  change ∫ ω, (s.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2 ∂P - (P.real s) ^ 2 = _
  have hsq' : (fun ω ↦ (s.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2) =
      s.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases h : ω ∈ s <;> simp [h]
  rw [hsq', integral_indicator_one_real hs]
  ring

/-- Probability of missing urn `i` in `n` i.i.d. draws is `(1 - P.real (X 0 ⁻¹' {i})) ^ n`. -/
lemma measureReal_notMem_occupiedSet {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : ℕ → Ω → ι}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (n : ℕ) (i : ι) :
    P.real {ω | i ∉ occupiedSet (fun k ↦ X k ω) n} = (1 - P.real (X 0 ⁻¹' {i})) ^ n := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have heq : {ω | i ∉ occupiedSet (fun k ↦ X k ω) n} =
      ⋂ k ∈ Finset.range n, X k ⁻¹' ({i}ᶜ) := by
    ext ω
    simp [mem_occupiedSet_iff, Finset.mem_range]
  rw [heq, measureReal_def,
    hindep.measure_inter_preimage_eq_mul (Finset.range n)
      (fun _ _ ↦ (measurableSet_singleton i).compl)]
  simp only [ENNReal.toReal_prod]
  have hprod : ∏ k ∈ Finset.range n, (P (X k ⁻¹' {i}ᶜ)).toReal =
      ∏ _k ∈ Finset.range n, (1 - P.real (X 0 ⁻¹' {i})) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk_eq : P (X k ⁻¹' {i}ᶜ) = P (X 0 ⁻¹' {i}ᶜ) :=
      (hident k).measure_mem_eq (measurableSet_singleton i).compl
    rw [hk_eq, ← measureReal_def, Set.preimage_compl,
      measureReal_compl ((hX_meas 0) (measurableSet_singleton i)), probReal_univ]
  rw [hprod, Finset.prod_const, Finset.card_range]

/-- Probability of occupying urn `i` in `n` i.i.d. draws is
`1 - (1 - P.real (X 0 ⁻¹' {i})) ^ n`. -/
lemma measureReal_mem_occupiedSet {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : ℕ → Ω → ι}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (n : ℕ) (i : ι) :
    P.real {ω | i ∈ occupiedSet (fun k ↦ X k ω) n} = 1 - (1 - P.real (X 0 ⁻¹' {i})) ^ n := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hcompl : {ω | i ∉ occupiedSet (fun k ↦ X k ω) n} =
      {ω | i ∈ occupiedSet (fun k ↦ X k ω) n}ᶜ := by
    ext ω
    simp
  have h0 := measureReal_notMem_occupiedSet hX_meas hindep hident n i
  rw [hcompl, measureReal_compl (measurableSet_mem_occupiedSet hX_meas n i), probReal_univ] at h0
  linarith

/-- Joint miss probability for two distinct urns `i ≠ j` in `n` i.i.d. draws. -/
lemma measureReal_notMem_occupiedSet_pair {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : ℕ → Ω → ι}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (n : ℕ) {i j : ι} (hij : i ≠ j) :
    P.real ({ω | i ∉ occupiedSet (fun k ↦ X k ω) n} ∩
        {ω | j ∉ occupiedSet (fun k ↦ X k ω) n}) =
      (1 - P.real (X 0 ⁻¹' {i}) - P.real (X 0 ⁻¹' {j})) ^ n := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have heq : {ω | i ∉ occupiedSet (fun k ↦ X k ω) n} ∩
        {ω | j ∉ occupiedSet (fun k ↦ X k ω) n} =
      ⋂ k ∈ Finset.range n, X k ⁻¹' ({i, j}ᶜ) := by
    ext ω
    simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_occupiedSet_iff, not_exists, not_and,
      mem_iInter, Finset.mem_range, Set.mem_preimage]
    constructor
    · intro ⟨hi, hj⟩ k hk
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hi k hk, hj k hk⟩
    · intro h
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · have hk' := h k hk
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hk'
        exact hk'.1
      · have hk' := h k hk
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hk'
        exact hk'.2
  have hmij0 : MeasurableSet ({i, j} : Set ι) :=
    (measurableSet_singleton j).insert i
  have hmij : MeasurableSet ({i, j}ᶜ : Set ι) := hmij0.compl
  rw [heq, measureReal_def,
    hindep.measure_inter_preimage_eq_mul (Finset.range n) (fun _ _ ↦ hmij)]
  simp only [ENNReal.toReal_prod]
  have hprod : ∏ k ∈ Finset.range n, (P (X k ⁻¹' ({i, j}ᶜ))).toReal =
      ∏ _k ∈ Finset.range n, (1 - P.real (X 0 ⁻¹' {i}) - P.real (X 0 ⁻¹' {j})) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk_eq : P (X k ⁻¹' {i, j}ᶜ) = P (X 0 ⁻¹' {i, j}ᶜ) :=
      (hident k).measure_mem_eq hmij
    rw [hk_eq, ← measureReal_def, Set.preimage_compl,
      measureReal_compl ((hX_meas 0) hmij0), probReal_univ]
    have hpre_union : X 0 ⁻¹' {i, j} = (X 0 ⁻¹' {i}) ∪ (X 0 ⁻¹' {j}) := by
      ext ω
      simp
    have hdisj : Disjoint (X 0 ⁻¹' {i}) (X 0 ⁻¹' {j}) :=
      Set.disjoint_iff.mpr fun ω ⟨hi, hj⟩ ↦ hij (hi.symm.trans hj)
    rw [hpre_union, measureReal_union hdisj ((hX_meas 0) (measurableSet_singleton j))]
    ring
  rw [hprod, Finset.prod_const, Finset.card_range]

/-- Exact covariance between two discrete occupancy indicators `Z i` and `Z j` (`i ≠ j`). -/
lemma covariance_occupiedIndicator_eq {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : ℕ → Ω → ι}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (n : ℕ) {i j : ι} (hij : i ≠ j) :
    cov[{ω | i ∈ occupiedSet (fun k ↦ X k ω) n}.indicator (fun _ ↦ (1 : ℝ)),
        {ω | j ∈ occupiedSet (fun k ↦ X k ω) n}.indicator (fun _ ↦ (1 : ℝ)); P] =
      (1 - P.real (X 0 ⁻¹' {i}) - P.real (X 0 ⁻¹' {j})) ^ n -
        (1 - P.real (X 0 ⁻¹' {i})) ^ n * (1 - P.real (X 0 ⁻¹' {j})) ^ n := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let si : Set Ω := {ω | i ∈ occupiedSet (fun k ↦ X k ω) n}
  let sj : Set Ω := {ω | j ∈ occupiedSet (fun k ↦ X k ω) n}
  have hsi : MeasurableSet si := measurableSet_mem_occupiedSet hX_meas n i
  have hsj : MeasurableSet sj := measurableSet_mem_occupiedSet hX_meas n j
  let fi : Ω → ℝ := si.indicator (fun _ ↦ (1 : ℝ))
  let fj : Ω → ℝ := sj.indicator (fun _ ↦ (1 : ℝ))
  have hfi : MemLp fi 2 P := (memLp_const (1 : ℝ)).indicator hsi.nullMeasurableSet
  have hfj : MemLp fj 2 P := (memLp_const (1 : ℝ)).indicator hsj.nullMeasurableSet
  rw [covariance_eq_sub hfi hfj, integral_indicator_one_real hsi, integral_indicator_one_real hsj]
  have hprod_ind : (fun ω ↦ (fi * fj) ω) = (si ∩ sj).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases h1 : ω ∈ si <;> by_cases h2 : ω ∈ sj <;> simp [fi, fj, h1, h2]
  change ∫ ω, (fi * fj) ω ∂P - P.real si * P.real sj = _
  rw [hprod_ind, integral_indicator_one_real (hsi.inter hsj)]
  have hcompl_i : P.real si = 1 - P.real siᶜ := by
    rw [measureReal_compl hsi, probReal_univ]
    ring
  have hcompl_j : P.real sj = 1 - P.real sjᶜ := by
    rw [measureReal_compl hsj, probReal_univ]
    ring
  have hcompl_ij : P.real (si ∩ sj) = 1 - P.real siᶜ - P.real sjᶜ + P.real (siᶜ ∩ sjᶜ) := by
    have hunion : (si ∩ sj)ᶜ = siᶜ ∪ sjᶜ := Set.compl_inter si sj
    have hu : P.real (siᶜ ∪ sjᶜ) = P.real siᶜ + P.real sjᶜ - P.real (siᶜ ∩ sjᶜ) := by
      have hinc := measureReal_union_add_inter (μ := P) (s := siᶜ) hsj.compl
      linarith
    have hcomp := measureReal_compl (hsi.inter hsj) (μ := P)
    rw [probReal_univ, hunion, hu] at hcomp
    linarith
  rw [hcompl_ij, hcompl_i, hcompl_j]
  have hsi_c : P.real siᶜ = (1 - P.real (X 0 ⁻¹' {i})) ^ n :=
    measureReal_notMem_occupiedSet hX_meas hindep hident n i
  have hsj_c : P.real sjᶜ = (1 - P.real (X 0 ⁻¹' {j})) ^ n :=
    measureReal_notMem_occupiedSet hX_meas hindep hident n j
  have hsij_c : P.real (siᶜ ∩ sjᶜ) =
      (1 - P.real (X 0 ⁻¹' {i}) - P.real (X 0 ⁻¹' {j})) ^ n :=
    measureReal_notMem_occupiedSet_pair hX_meas hindep hident n hij
  rw [hsi_c, hsj_c, hsij_c]
  ring

/-- Nonpositive pairwise covariance of discrete occupancy indicators for `i ≠ j`. -/
lemma covariance_occupiedIndicator_nonpos {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : ℕ → Ω → ι}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (n : ℕ) {i j : ι} (hij : i ≠ j) :
    cov[{ω | i ∈ occupiedSet (fun k ↦ X k ω) n}.indicator (fun _ ↦ (1 : ℝ)),
        {ω | j ∈ occupiedSet (fun k ↦ X k ω) n}.indicator (fun _ ↦ (1 : ℝ)); P] ≤ 0 := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rw [covariance_occupiedIndicator_eq hX_meas hindep hident n hij, sub_nonpos]
  let pi : ℝ := P.real (X 0 ⁻¹' {i})
  let pj : ℝ := P.real (X 0 ⁻¹' {j})
  have hdisj : Disjoint (X 0 ⁻¹' {i}) (X 0 ⁻¹' {j}) :=
    Set.disjoint_iff.mpr fun ω ⟨hi, hj⟩ ↦ hij (hi.symm.trans hj)
  have hsum_le : pi + pj ≤ 1 := by
    dsimp [pi, pj]
    rw [← measureReal_union hdisj ((hX_meas 0) (measurableSet_singleton j))]
    exact measureReal_le_one
  have h0 : 0 ≤ 1 - pi - pj := by linarith
  have hle : 1 - pi - pj ≤ (1 - pi) * (1 - pj) := by
    nlinarith [show 0 ≤ pi from measureReal_nonneg, show 0 ≤ pj from measureReal_nonneg]
  simpa only [mul_pow] using pow_le_pow_left₀ h0 hle n

/-- Exact expectation of the discrete i.i.d. occupancy count `occupiedCount (fun k ↦ X k ω) n`. -/
lemma integral_occupiedCount [Countable ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : ℕ → Ω → ι}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (n : ℕ) :
    ∫ ω, (occupiedCount (fun k ↦ X k ω) n : ℝ) ∂P =
      ∑' i : ι, (1 - (1 - P.real (X 0 ⁻¹' {i})) ^ n) := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hA : ∀ i : ι, MeasurableSet {ω | i ∈ occupiedSet (fun k ↦ X k ω) n} :=
    fun i ↦ measurableSet_mem_occupiedSet hX_meas n i
  have hprob : ∀ i : ι,
      P.real {ω | i ∈ occupiedSet (fun k ↦ X k ω) n} = 1 - (1 - P.real (X 0 ⁻¹' {i})) ^ n :=
    fun i ↦ measureReal_mem_occupiedSet hX_meas hindep hident n i
  have hsum_p : Summable fun i : ι ↦ P.real (X 0 ⁻¹' {i}) :=
    (hasSum_prob_preimage_eq_one (hX_meas 0)).summable
  have hsum : Summable fun i : ι ↦ P.real {ω | i ∈ occupiedSet (fun k ↦ X k ω) n} := by
    simp_rw [hprob]
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) (hsum_p.mul_left (n : ℝ))
    · have hp0 : 0 ≤ P.real (X 0 ⁻¹' {i}) := measureReal_nonneg
      have hp1 : P.real (X 0 ⁻¹' {i}) ≤ 1 := measureReal_le_one
      exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp1) (sub_le_self 1 hp0))
    · linarith [one_sub_nat_mul_le_one_sub_pow (measureReal_le_one (μ := P) (s := X 0 ⁻¹' {i})) n]
  have hcount_eq : (fun ω ↦ (occupiedCount (fun k ↦ X k ω) n : ℝ)) =
      fun ω ↦ ({i : ι | ω ∈ {ω' | i ∈ occupiedSet (fun k ↦ X k ω') n}}.ncard : ℝ) := by
    ext ω
    change ((occupiedSet (fun k ↦ X k ω) n).ncard : ℝ) =
      ({i : ι | i ∈ occupiedSet (fun k ↦ X k ω) n}.ncard : ℝ)
    rfl
  rw [hcount_eq, integral_ncard_setOf_mem hA hsum]
  exact tsum_congr hprob

/-- Lower bound comparing Poissonized mean `poissonUrnMean p n` to `∫ occupiedCount`. -/
lemma poissonUrnMean_le_integral_occupiedCount [Countable ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : ℕ → Ω → ι}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (n : ℕ) :
    poissonUrnMean (fun i ↦ P.real (X 0 ⁻¹' {i})) n ≤
      ∫ ω, (occupiedCount (fun k ↦ X k ω) n : ℝ) ∂P := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let p : ι → ℝ := fun i ↦ P.real (X 0 ⁻¹' {i})
  have hp₀ : ∀ i, 0 ≤ p i := fun _ ↦ measureReal_nonneg
  have hp_sum : Summable p := (hasSum_prob_preimage_eq_one (hX_meas 0)).summable
  have hsum_disc : Summable fun i : ι ↦ 1 - (1 - p i) ^ n := by
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) (hp_sum.mul_left (n : ℝ))
    · exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr measureReal_le_one)
        (sub_le_self 1 (hp₀ i)))
    · linarith [one_sub_nat_mul_le_one_sub_pow (measureReal_le_one (μ := P) (s := X 0 ⁻¹' {i})) n]
  rw [integral_occupiedCount hX_meas hindep hident n, poissonUrnMean_def]
  refine (summable_one_sub_exp_neg_mul hp₀ hp_sum (Nat.cast_nonneg n)).tsum_le_tsum
    (fun i ↦ ?_) hsum_disc
  have hnn := exp_neg_nat_mul_sub_one_sub_pow_nonneg (hp₀ i) measureReal_le_one n
  have hmul : -p i * (n : ℝ) = -(n : ℝ) * p i := by ring
  rw [hmul]
  linarith

/-- Upper bound `∫ occupiedCount - poissonUrnMean p n ≤ 1`. -/
lemma integral_occupiedCount_sub_poissonUrnMean_le_one [Countable ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : ℕ → Ω → ι}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (n : ℕ) :
    ∫ ω, (occupiedCount (fun k ↦ X k ω) n : ℝ) ∂P -
        poissonUrnMean (fun i ↦ P.real (X 0 ⁻¹' {i})) n ≤ 1 := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let p : ι → ℝ := fun i ↦ P.real (X 0 ⁻¹' {i})
  have hp₀ : ∀ i, 0 ≤ p i := fun _ ↦ measureReal_nonneg
  have hlaw : HasSum p 1 := hasSum_prob_preimage_eq_one (hX_meas 0)
  have hp_sum : Summable p := hlaw.summable
  have hsum_pois := summable_one_sub_exp_neg_mul hp₀ hp_sum (Nat.cast_nonneg n)
  have hsum_disc : Summable fun i : ι ↦ 1 - (1 - p i) ^ n := by
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) (hp_sum.mul_left (n : ℝ))
    · exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr measureReal_le_one)
        (sub_le_self 1 (hp₀ i)))
    · linarith [one_sub_nat_mul_le_one_sub_pow (measureReal_le_one (μ := P) (s := X 0 ⁻¹' {i})) n]
  have hdiff_tsum :
      (∑' i : ι, (1 - (1 - P.real (X 0 ⁻¹' {i})) ^ n)) -
          ∑' i : ι, (1 - Real.exp (-P.real (X 0 ⁻¹' {i}) * (n : ℝ))) =
        ∑' i : ι, ((1 - (1 - p i) ^ n) - (1 - Real.exp (-p i * (n : ℝ)))) :=
    (hsum_disc.hasSum.sub hsum_pois.hasSum).tsum_eq.symm
  rw [integral_occupiedCount hX_meas hindep hident n, poissonUrnMean_def, hdiff_tsum]
  have hsum_le : ∑' i : ι, ((1 - (1 - p i) ^ n) - (1 - Real.exp (-p i * (n : ℝ)))) ≤
      ∑' i : ι, p i := by
    refine (hsum_disc.sub hsum_pois).tsum_le_tsum (fun i ↦ ?_) hp_sum
    have hle := exp_neg_nat_mul_sub_one_sub_pow_le (hp₀ i) measureReal_le_one n
    have hmul : -p i * (n : ℝ) = -(n : ℝ) * p i := by ring
    rw [hmul]
    linarith
  exact hsum_le.trans_eq hlaw.tsum_eq

/-- Variance of discrete i.i.d. occupancy count `occupiedCount (fun k ↦ X k ω) n` is bounded
above by the sum of marginal Bernoulli variances `∑' i, (1 - p i) ^ n * (1 - (1 - p i) ^ n)`. -/
lemma variance_occupiedCount_le [Countable ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : ℕ → Ω → ι}
    (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (n : ℕ) :
    Var[fun ω ↦ (occupiedCount (fun k ↦ X k ω) n : ℝ); P] ≤
      ∑' i : ι, (1 - P.real (X 0 ⁻¹' {i})) ^ n * (1 - (1 - P.real (X 0 ⁻¹' {i})) ^ n) := by
  classical
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let p : ι → ℝ := fun i ↦ P.real (X 0 ⁻¹' {i})
  have hp₀ : ∀ i, 0 ≤ p i := fun _ ↦ measureReal_nonneg
  have hp_sum : Summable p := (hasSum_prob_preimage_eq_one (hX_meas 0)).summable
  let Z : ι → Ω → ℝ := fun i ω ↦
    {ω' | i ∈ occupiedSet (fun k ↦ X k ω') n}.indicator (fun _ ↦ (1 : ℝ)) ω
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
    measurable_const.indicator (measurableSet_mem_occupiedSet hX_meas n i)
  have hZ_mem : ∀ i, MemLp (Z i) 2 P := fun i ↦
    (memLp_const (1 : ℝ)).indicator (measurableSet_mem_occupiedSet hX_meas n i).nullMeasurableSet
  let Kex : Set.FiniteExhaustion (Set.univ : Set ι) :=
    (Set.countable_univ : (Set.univ : Set ι).Countable).finiteExhaustion
  let s : ℕ → Finset ι := fun m ↦ (Kex.finite m).toFinset
  have hs_mono : Monotone s := fun a b hab i hi ↦
    (Kex.finite b).mem_toFinset.mpr (Kex.mono hab ((Kex.finite a).mem_toFinset.mp hi))
  have hs_cov : ∀ i : ι, ∃ m : ℕ, i ∈ s m := fun i ↦ by
    have hi : i ∈ ⋃ m, Kex m := by
      rw [Kex.iUnion_eq]
      exact Set.mem_univ i
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hi
    exact ⟨m, (Kex.finite m).mem_toFinset.mpr hm⟩
  let S : ℕ → Ω → ℝ := fun m ω ↦ ∑ i ∈ s m, Z i ω
  let K : Ω → ℝ := fun ω ↦ (occupiedCount (fun k ↦ X k ω) n : ℝ)
  have hK_meas : Measurable K :=
    Measurable.comp measurable_from_top (measurable_occupiedCount hX_meas n)
  have hK_le : ∀ ω, K ω ≤ (n : ℝ) := fun ω ↦ by
    change ((occupiedCount (fun k ↦ X k ω) n : ℕ) : ℝ) ≤ (n : ℝ)
    exact_mod_cast occupiedCount_le (fun k ↦ X k ω) n
  have hK_mem : MemLp K 2 P :=
    MemLp.of_bound hK_meas.aestronglyMeasurable (n : ℝ) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact hK_le ω)
  have hS_meas : ∀ m, Measurable (S m) := fun m ↦ Finset.measurable_sum _ fun i _ ↦ hZ_meas i
  have hS_mem : ∀ m, MemLp (S m) 2 P := fun m ↦ by
    have heq : S m = ∑ i ∈ s m, Z i := by
      ext ω
      simp [S]
    rw [heq]
    exact memLp_finsetSum' _ fun i _ ↦ hZ_mem i
  have hS_le : ∀ m ω, S m ω ≤ K ω := fun m ω ↦ by
    dsimp [S, Z, K]
    have hfin : (occupiedSet (fun k ↦ X k ω) n).Finite := finite_occupiedSet _ n
    have hsub_sum :
        ∑ i ∈ s m, {ω' | i ∈ occupiedSet (fun k ↦ X k ω') n}.indicator (fun _ ↦ (1 : ℝ)) ω =
          ∑ _i ∈ s m ∩ hfin.toFinset, (1 : ℝ) := by
      have h0 :
          ∑ i ∈ s m, {ω' | i ∈ occupiedSet (fun k ↦ X k ω') n}.indicator (fun _ ↦ (1 : ℝ)) ω =
            ∑ _i ∈ (s m).filter (fun i ↦ i ∈ occupiedSet (fun k ↦ X k ω) n), (1 : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : ω ∈ {ω' | i ∈ occupiedSet (fun k ↦ X k ω') n}
        · have h' : i ∈ occupiedSet (fun k ↦ X k ω) n := h
          rw [Set.indicator_of_mem h]
          split_ifs
          rfl
        · have h' : i ∉ occupiedSet (fun k ↦ X k ω) n := h
          rw [Set.indicator_of_notMem h]
          split_ifs
          rfl
      have heq_filt :
          (s m).filter (fun i ↦ i ∈ occupiedSet (fun k ↦ X k ω) n) = s m ∩ hfin.toFinset := by
        ext i
        simp [hfin.mem_toFinset]
      rwa [heq_filt] at h0
    rw [hsub_sum, Finset.sum_const, nsmul_eq_mul, mul_one, occupiedCount_def]
    norm_cast
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun i hi ↦ by
      simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, hfin.mem_toFinset] at hi
      exact hi.2) hfin
  have hS_lim : ∀ ω, Tendsto (fun m ↦ S m ω) atTop (𝓝 (K ω)) := fun ω ↦ by
    have hfin : (occupiedSet (fun k ↦ X k ω) n).Finite := finite_occupiedSet _ n
    obtain ⟨N, hN⟩ : ∃ N : ℕ, occupiedSet (fun k ↦ X k ω) n ⊆ (s N : Set ι) := by
      let f : {i // i ∈ hfin.toFinset} → ℕ := fun i ↦ (hs_cov i.1).choose
      have hf : ∀ i, i.1 ∈ s (f i) := fun i ↦ (hs_cov i.1).choose_spec
      refine ⟨hfin.toFinset.attach.sup f, fun i hi ↦ ?_⟩
      have hi' : i ∈ hfin.toFinset := hfin.mem_toFinset.mpr hi
      exact Finset.mem_coe.mpr
        (hs_mono (Finset.le_sup (Finset.mem_attach _ ⟨i, hi'⟩)) (hf ⟨i, hi'⟩))
    have hconst : ∀ m ≥ N, S m ω = K ω := fun m hm ↦ by
      have hsub := hN.trans (Finset.coe_subset.mpr (hs_mono hm))
      have heq_sum : S m ω = ∑ i ∈ hfin.toFinset, Z i ω := by
        dsimp [S]
        symm
        refine Finset.sum_subset (fun i hi ↦ Finset.mem_coe.mp (hsub (hfin.mem_toFinset.mp hi)))
          fun i _ hni ↦ ?_
        have hnot : ω ∉ {ω' | i ∈ occupiedSet (fun k ↦ X k ω') n} :=
          fun hmem ↦ hni (hfin.mem_toFinset.mpr hmem)
        exact Set.indicator_of_notMem hnot (fun _ ↦ (1 : ℝ))
      have hsum_one : ∑ i ∈ hfin.toFinset, Z i ω = ∑ _i ∈ hfin.toFinset, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hmem : ω ∈ {ω' | i ∈ occupiedSet (fun k ↦ X k ω') n} := hfin.mem_toFinset.mp hi
        exact Set.indicator_of_mem hmem (fun _ ↦ (1 : ℝ))
      rw [heq_sum, hsum_one, Finset.sum_const, nsmul_eq_mul, mul_one]
      dsimp [K]
      rw [occupiedCount_def]
      congr 1
      rw [← Set.ncard_coe_finset]
      congr 1
      ext i
      rw [Finset.mem_coe, hfin.mem_toFinset]
    exact tendsto_atTop_of_eventually_const hconst
  have hdiff_tendsto : Tendsto (fun m ↦ eLpNorm (S m - K) 2 P) atTop (𝓝 0) := by
    have hsq_tendsto : Tendsto (fun m ↦ ∫ ω, (S m ω - K ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have hlim_sq : ∀ᵐ ω ∂P, Tendsto (fun m ↦ (S m ω - K ω) ^ 2) atTop (𝓝 0) :=
        .of_forall fun ω ↦ by simpa using ((hS_lim ω).sub_const (K ω)).pow 2
      have hbound_sq : ∀ m, ∀ᵐ ω ∂P, ‖(S m ω - K ω) ^ 2‖ ≤ (n : ℝ) ^ 2 := fun m ↦
        .of_forall fun ω ↦ by
          have hS0 : 0 ≤ S m ω := Finset.sum_nonneg fun i _ ↦
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
          have hSK : |S m ω - K ω| ≤ (n : ℝ) := by
            rw [abs_of_nonpos (sub_nonpos.mpr (hS_le m ω)), neg_sub]
            linarith [hK_le ω]
          rw [Real.norm_eq_abs, abs_sq]
          exact sq_le_sq' (by linarith [abs_le.mp hSK]) (abs_le.mp hSK).2
      simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (n : ℝ) ^ 2)
        (fun m ↦ (((hS_meas m).aestronglyMeasurable.sub hK_meas.aestronglyMeasurable).pow 2))
        (integrable_const _) hbound_sq hlim_sq
    have hl_tendsto :
        Tendsto (fun m ↦ ∫⁻ ω, ‖(S m - K) ω‖ₑ ^ (2 : ℝ) ∂P) atTop (𝓝 0) := by
      have heq : (fun m ↦ ∫⁻ ω, ‖(S m - K) ω‖ₑ ^ (2 : ℝ) ∂P) =
          fun m ↦ ENNReal.ofReal (∫ ω, (S m ω - K ω) ^ 2 ∂P) := by
        ext m
        have hint_diff : Integrable (fun ω ↦ (S m ω - K ω) ^ 2) P :=
          ((hS_mem m).sub hK_mem).integrable_sq
        have h0 := ofReal_integral_eq_lintegral_ofReal hint_diff (.of_forall fun _ ↦ sq_nonneg _)
        rw [h0]
        refine lintegral_congr_ae (.of_forall fun ω ↦ ?_)
        change ‖S m ω - K ω‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((S m ω - K ω) ^ 2)
        rw [ENNReal.rpow_two, ← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg _)]
      rw [heq, ← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsq_tendsto
    have heLp_eq : (fun m ↦ eLpNorm (S m - K) 2 P) =
        fun m ↦ (∫⁻ ω, ‖(S m - K) ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := by
      ext m
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        ((hS_meas m).aestronglyMeasurable.sub hK_meas.aestronglyMeasurable)]
      simp only [ENNReal.toReal_ofNat, one_div]
    rw [heLp_eq]
    have hpow : Tendsto (fun x : ℝ≥0∞ ↦ x ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 ((0 : ℝ≥0∞) ^ (1 / 2 : ℝ))) :=
      ENNReal.continuous_rpow_const.tendsto (0 : ℝ≥0∞)
    have hzero : (0 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
    rw [hzero] at hpow
    exact hpow.comp hl_tendsto
  have hvar_tendsto : Tendsto (fun m ↦ Var[S m; P]) atTop (𝓝 Var[K; P]) :=
    tendsto_variance_of_tendsto_eLpNorm_sub hK_mem hS_mem hdiff_tendsto
  have hvar_S_le : ∀ m, Var[S m; P] ≤
      ∑ i ∈ s m, (1 - p i) ^ n * (1 - (1 - p i) ^ n) := fun m ↦ by
    have heq_S : S m = ∑ i ∈ s m, Z i := by
      ext ω
      simp [S]
    rw [heq_S, variance_sum' (fun i _ ↦ hZ_mem i)]
    calc
      ∑ i ∈ s m, ∑ j ∈ s m, cov[Z i, Z j; P]
          ≤ ∑ i ∈ s m, cov[Z i, Z i; P] := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [← Finset.add_sum_erase _ _ hi]
            refine add_le_of_nonpos_right (Finset.sum_nonpos fun j hj ↦ ?_)
            exact covariance_occupiedIndicator_nonpos hX_meas hindep hident n
              (Finset.ne_of_mem_erase hj).symm
      _ = ∑ i ∈ s m, (1 - p i) ^ n * (1 - (1 - p i) ^ n) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [covariance_self (hZ_meas i).aemeasurable,
              variance_indicator_one_real (measurableSet_mem_occupiedSet hX_meas n i),
              measureReal_mem_occupiedSet hX_meas hindep hident n i]
            ring
  have hsum_var : Summable fun i : ι ↦ (1 - p i) ^ n * (1 - (1 - p i) ^ n) := by
    have hbd : ∀ i : ι, (1 - p i) ^ n * (1 - (1 - p i) ^ n) ≤ (n : ℝ) * p i := fun i ↦ by
      have hpow1 : (1 - p i) ^ n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr measureReal_le_one)
        (sub_le_self 1 (hp₀ i))
      have h1 : 1 - (1 - p i) ^ n ≤ (n : ℝ) * p i := by
        linarith [one_sub_nat_mul_le_one_sub_pow (measureReal_le_one (μ := P) (s := X 0 ⁻¹' {i})) n]
      exact (mul_le_of_le_one_left (by linarith) hpow1).trans h1
    refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg ?_ ?_) hbd (hp_sum.mul_left _)
    · exact pow_nonneg (sub_nonneg.mpr measureReal_le_one) n
    · exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr measureReal_le_one) (sub_le_self 1 (hp₀ i)))
  have hS_le_tsum : ∀ m, Var[S m; P] ≤ ∑' i : ι, (1 - p i) ^ n * (1 - (1 - p i) ^ n) := fun m ↦
    (hvar_S_le m).trans (hsum_var.sum_le_tsum (s m) fun i _ ↦
      mul_nonneg (pow_nonneg (sub_nonneg.mpr measureReal_le_one) n)
        (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr measureReal_le_one) (sub_le_self 1 (hp₀ i)))))
  exact le_of_tendsto hvar_tendsto (.of_forall hS_le_tsum)

/-- Variance comparison `Var[occupiedCount n] ≤ poissonUrnVariance p n + 1`. -/
lemma variance_occupiedCount_le_poissonUrnVariance_add_one [Countable ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : ℕ → Ω → ι} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (n : ℕ) :
    Var[fun ω ↦ (occupiedCount (fun k ↦ X k ω) n : ℝ); P] ≤
      poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i})) n + 1 := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let p : ι → ℝ := fun i ↦ P.real (X 0 ⁻¹' {i})
  have hp₀ : ∀ i, 0 ≤ p i := fun _ ↦ measureReal_nonneg
  have hlaw : HasSum p 1 := hasSum_prob_preimage_eq_one (hX_meas 0)
  have hp_sum : Summable p := hlaw.summable
  have hsum_pois := summable_exp_neg_mul_one_sub_exp_neg_mul hp₀ hp_sum (Nat.cast_nonneg n)
  have hsum_disc : Summable fun i : ι ↦ (1 - p i) ^ n * (1 - (1 - p i) ^ n) := by
    have hbd : ∀ i : ι, (1 - p i) ^ n * (1 - (1 - p i) ^ n) ≤ (n : ℝ) * p i := fun i ↦ by
      have hpow1 : (1 - p i) ^ n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr measureReal_le_one)
        (sub_le_self 1 (hp₀ i))
      have h1 : 1 - (1 - p i) ^ n ≤ (n : ℝ) * p i := by
        linarith [one_sub_nat_mul_le_one_sub_pow (measureReal_le_one (μ := P) (s := X 0 ⁻¹' {i})) n]
      exact (mul_le_of_le_one_left (by linarith) hpow1).trans h1
    refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg ?_ ?_) hbd (hp_sum.mul_left _)
    · exact pow_nonneg (sub_nonneg.mpr measureReal_le_one) n
    · exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr measureReal_le_one) (sub_le_self 1 (hp₀ i)))
  refine (variance_occupiedCount_le hX_meas hindep hident n).trans ?_
  have hadd_tsum :
      (∑' i : ι, Real.exp (-p i * (n : ℝ)) * (1 - Real.exp (-p i * (n : ℝ)))) + ∑' i : ι, p i =
        ∑' i : ι, (Real.exp (-p i * (n : ℝ)) * (1 - Real.exp (-p i * (n : ℝ))) + p i) :=
    (hsum_pois.hasSum.add hp_sum.hasSum).tsum_eq.symm
  have hsum_le :
      ∑' i : ι, (1 - p i) ^ n * (1 - (1 - p i) ^ n) ≤
        ∑' i : ι, (Real.exp (-p i * (n : ℝ)) * (1 - Real.exp (-p i * (n : ℝ))) + p i) := by
    refine hsum_disc.tsum_le_tsum (fun i ↦ ?_) (hsum_pois.add hp_sum)
    have hlip : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → u ≤ v →
        u * (1 - u) - v * (1 - v) ≤ v - u := by
      intro u v _ hu1 _ hv1 huv
      have hfac : u * (1 - u) - v * (1 - v) = (u + v - 1) * (v - u) := by ring
      rw [hfac]
      exact mul_le_of_le_one_left (sub_nonneg.mpr huv) (by linarith)
    have hu0 : 0 ≤ (1 - p i) ^ n := pow_nonneg (sub_nonneg.mpr measureReal_le_one) n
    have hu1 : (1 - p i) ^ n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr measureReal_le_one)
      (sub_le_self 1 (hp₀ i))
    have hv0 : 0 ≤ Real.exp (-p i * (n : ℝ)) := (Real.exp_pos _).le
    have hv1 : Real.exp (-p i * (n : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hp₀ i])
    have hnn := exp_neg_nat_mul_sub_one_sub_pow_nonneg (hp₀ i) measureReal_le_one n
    have hle := exp_neg_nat_mul_sub_one_sub_pow_le (hp₀ i) measureReal_le_one n
    have hmul : -p i * (n : ℝ) = -(n : ℝ) * p i := by ring
    rw [← hmul] at hnn hle
    have huv : (1 - p i) ^ n ≤ Real.exp (-p i * (n : ℝ)) := by linarith
    have h1 := hlip _ _ hu0 hu1 hv0 hv1 huv
    linarith
  rw [poissonUrnVariance_def]
  calc
    ∑' i : ι, (1 - p i) ^ n * (1 - (1 - p i) ^ n)
        ≤ ∑' i : ι, (Real.exp (-p i * (n : ℝ)) * (1 - Real.exp (-p i * (n : ℝ))) + p i) :=
          hsum_le
    _ = (∑' i : ι, Real.exp (-p i * (n : ℝ)) * (1 - Real.exp (-p i * (n : ℝ)))) +
          ∑' i : ι, p i := hadd_tsum.symm
    _ = (∑' i : ι, Real.exp (-p i * (n : ℝ)) * (1 - Real.exp (-p i * (n : ℝ)))) + 1 := by
          rw [hlaw.tsum_eq]

/-- **Poissonization thinning independence**: when an i.i.d. sequence `X : ℕ → Ω → ι` is stopped at
an independent Poisson horizon `N ~ poissonMeasure r`, the occupancy events
`A i := {ω | i ∈ occupiedSet (fun k ↦ X k ω) (N ω)}` are mutually independent with probability
`1 - Real.exp (-(r : ℝ) * P.real (X 0 ⁻¹' {i}))`. -/
lemma iIndepSet_mem_occupiedSet_poisson {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : ℕ → Ω → ι} {N : Ω → ℕ} {r : ℝ≥0}
    (hX_meas : ∀ k, Measurable (X k)) (hN_meas : Measurable N)
    (hX_indep : iIndepFun X P) (hX_ident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hXN_indep : IndepFun (fun ω (k : ℕ) ↦ X k ω) N P) (hN_law : HasLaw N (poissonMeasure r) P) :
    iIndepSet (fun i : ι ↦ {ω | i ∈ occupiedSet (fun k ↦ X k ω) (N ω)}) P := by
  classical
  have hP : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  let A : ι → Set Ω := fun i ↦ {ω | i ∈ occupiedSet (fun k ↦ X k ω) (N ω)}
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ by
    have heq : A i = ⋃ k : ℕ, (N ⁻¹' {k}) ∩ {ω | i ∈ occupiedSet (fun k' ↦ X k' ω) k} := by
      ext ω
      simp only [A, Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff, Set.mem_preimage,
        mem_singleton_iff]
      exact ⟨fun h ↦ ⟨N ω, rfl, h⟩, fun ⟨_, hk, h⟩ ↦ hk ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦
      (hN_meas (measurableSet_singleton k)).inter (measurableSet_mem_occupiedSet hX_meas k i)
  have hjoint_compl : ∀ s : Finset ι,
      P.real (⋂ i ∈ s, (A i)ᶜ) = ∏ i ∈ s, Real.exp (-(r : ℝ) * P.real (X 0 ⁻¹' {i})) := by
    intro s
    let q : ℝ := ∑ i ∈ s, P.real (X 0 ⁻¹' {i})
    have hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ X 0 ⁻¹' {i} := fun i _ j _ hij ↦
      Set.disjoint_iff.mpr fun ω ⟨hi, hj⟩ ↦ hij (hi.symm.trans hj)
    have hpre_s : X 0 ⁻¹' (s : Set ι) = ⋃ i ∈ s, X 0 ⁻¹' {i} := by
      ext ω
      simp
    have hq_eq : P.real (X 0 ⁻¹' (s : Set ι)) = q := by
      rw [hpre_s, measureReal_biUnion_finset hdisj
        (fun i _ ↦ (hX_meas 0) (measurableSet_singleton i))]
    have hdecomp : (⋂ i ∈ s, (A i)ᶜ) =
        ⋃ k : ℕ, (N ⁻¹' {k}) ∩ ⋂ m ∈ Finset.range k, X m ⁻¹' ((s : Set ι)ᶜ) := by
      ext ω
      simp only [mem_iInter, mem_compl_iff, Set.mem_ofPred_eq, mem_occupiedSet_iff, not_exists,
        not_and, mem_iUnion, mem_inter_iff, Set.mem_preimage, mem_singleton_iff, Finset.mem_range,
        A, Finset.mem_coe]
      constructor
      · intro h
        refine ⟨N ω, rfl, fun m hm hxm ↦ h (X m ω) hxm m hm rfl⟩
      · rintro ⟨k, rfl, hk⟩ i his m hm hxm
        exact hk m hm (hxm.symm ▸ his)
    have hdisj_k : Pairwise fun k₁ k₂ : ℕ ↦
        Disjoint ((N ⁻¹' {k₁}) ∩ ⋂ m ∈ Finset.range k₁, X m ⁻¹' ((s : Set ι)ᶜ))
          ((N ⁻¹' {k₂}) ∩ ⋂ m ∈ Finset.range k₂, X m ⁻¹' ((s : Set ι)ᶜ)) := by
      intro k₁ k₂ hk
      rw [Set.disjoint_iff]
      intro ω ⟨h1, h2⟩
      exact hk (h1.1.symm.trans h2.1)
    have hm_k : ∀ k : ℕ, MeasurableSet
        ((N ⁻¹' {k}) ∩ ⋂ m ∈ Finset.range k, X m ⁻¹' ((s : Set ι)ᶜ)) := fun k ↦
      (hN_meas (measurableSet_singleton k)).inter
        (Finset.measurableSet_biInter _ fun m _ ↦ (hX_meas m) s.measurableSet.compl)
    have hterm_k : ∀ k : ℕ,
        P.real ((N ⁻¹' {k}) ∩ ⋂ m ∈ Finset.range k, X m ⁻¹' ((s : Set ι)ᶜ)) =
          (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / ((Nat.factorial k : ℕ) : ℝ)) * (1 - q) ^ k := by
      intro k
      let B : Set (ℕ → ι) := ⋂ m ∈ Finset.range k, (fun v : ℕ → ι ↦ v m) ⁻¹' ((s : Set ι)ᶜ)
      have hB_meas : MeasurableSet B :=
        Finset.measurableSet_biInter _ fun m _ ↦ (measurable_pi_apply m) s.measurableSet.compl
      have hpre_B : (fun ω (m : ℕ) ↦ X m ω) ⁻¹' B =
          ⋂ m ∈ Finset.range k, X m ⁻¹' ((s : Set ι)ᶜ) := by
        ext ω
        simp [B]
      have hind_N := hXN_indep.measure_inter_preimage_eq_mul (s := B) (t := {k})
        hB_meas (measurableSet_singleton k)
      rw [hpre_B] at hind_N
      have hmapN : P.real (N ⁻¹' {k}) = (poissonMeasure r).real {k} := by
        rw [← hN_law.map_eq, map_measureReal_apply (μ := P) hN_meas (measurableSet_singleton k)]
      rw [measureReal_def, Set.inter_comm, hind_N, ENNReal.toReal_mul, mul_comm]
      rw [← measureReal_def, ← measureReal_def, hmapN, poissonMeasure_real_singleton]
      congr 1
      rw [measureReal_def, hX_indep.measure_inter_preimage_eq_mul (Finset.range k)
        (fun _ _ ↦ s.measurableSet.compl), ENNReal.toReal_prod]
      have hprod : ∏ m ∈ Finset.range k, (P (X m ⁻¹' (s : Set ι)ᶜ)).toReal =
          ∏ _m ∈ Finset.range k, (1 - q) := by
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        have hm_eq : P (X m ⁻¹' ((s : Set ι)ᶜ)) = P (X 0 ⁻¹' ((s : Set ι)ᶜ)) :=
          (hX_ident m).measure_mem_eq s.measurableSet.compl
        rw [hm_eq, ← measureReal_def, Set.preimage_compl,
          measureReal_compl ((hX_meas 0) s.measurableSet), probReal_univ, hq_eq]
      rw [hprod, Finset.prod_const, Finset.card_range]
    have hsum_meas : P (⋃ k : ℕ, (N ⁻¹' {k}) ∩ ⋂ m ∈ Finset.range k, X m ⁻¹' ((s : Set ι)ᶜ)) =
        ∑' k : ℕ, P ((N ⁻¹' {k}) ∩ ⋂ m ∈ Finset.range k, X m ⁻¹' ((s : Set ι)ᶜ)) :=
      measure_iUnion hdisj_k hm_k
    have hsum_series :
        HasSum (fun k : ℕ ↦
            (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / ((Nat.factorial k : ℕ) : ℝ)) * (1 - q) ^ k)
          (Real.exp (-(r : ℝ) * q)) := by
      have hp := (TauCeti.Probability.hasSum_pow_poissonMeasure r (1 - q))
      have hexp_eq : ((1 - q - 1) * (r : ℝ)) = -(r : ℝ) * q := by ring
      simpa only [hexp_eq] using hp
    have hreal_eq : P.real (⋂ i ∈ s, (A i)ᶜ) = Real.exp (-(r : ℝ) * q) := by
      rw [hdecomp, measureReal_def, hsum_meas]
      have hsumm_term : Summable fun k : ℕ ↦
          P.real ((N ⁻¹' {k}) ∩ ⋂ m ∈ Finset.range k, X m ⁻¹' ((s : Set ι)ᶜ)) := by
        simp_rw [hterm_k]
        exact hsum_series.summable
      have hofReal : ∑' k : ℕ, P ((N ⁻¹' {k}) ∩ ⋂ m ∈ Finset.range k, X m ⁻¹' ((s : Set ι)ᶜ)) =
          ENNReal.ofReal (∑' k : ℕ,
            P.real ((N ⁻¹' {k}) ∩ ⋂ m ∈ Finset.range k, X m ⁻¹' ((s : Set ι)ᶜ))) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm_term]
        refine tsum_congr fun k ↦ ?_
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
      rw [hofReal, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)]
      simp_rw [hterm_k]
      exact hsum_series.tsum_eq
    rw [hreal_eq]
    dsimp [q]
    rw [Finset.mul_sum]
    simpa [neg_mul] using (Real.exp_sum s (fun i ↦ -(r : ℝ) * P.real (X 0 ⁻¹' {i})))
  have hcompl_indep : iIndepSet (fun i : ι ↦ (A i)ᶜ) P := by
    rw [iIndepSet_iff_meas_biInter (fun i ↦ (hA_meas i).compl)]
    intro s
    have hs_single : ∀ i : ι,
        P.real (A i)ᶜ = Real.exp (-(r : ℝ) * P.real (X 0 ⁻¹' {i})) := fun i ↦ by
      simpa using hjoint_compl {i}
    have hreal_prod : P.real (⋂ i ∈ s, (A i)ᶜ) = ∏ i ∈ s, P.real (A i)ᶜ := by
      rw [hjoint_compl s]
      refine Finset.prod_congr rfl fun i _ ↦ (hs_single i).symm
    have h1 := congrArg ENNReal.ofReal hreal_prod
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] at h1
    rw [h1, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  rw [iIndepSet_iff_iIndep]
  have hcompl_iIndep : iIndep (fun i ↦ MeasurableSpace.generateFrom {(A i)ᶜ}) P :=
    (iIndepSet_iff_iIndep _ _).mp hcompl_indep
  have hgen_eq : ∀ i,
      MeasurableSpace.generateFrom {A i} = MeasurableSpace.generateFrom {(A i)ᶜ} := by
    intro i
    apply le_antisymm
    · rw [MeasurableSpace.generateFrom_le_iff]
      intro t ht
      rw [mem_singleton_iff] at ht
      subst ht
      simpa using (MeasurableSpace.measurableSet_generateFrom (mem_singleton (A i)ᶜ)).compl
    · rw [MeasurableSpace.generateFrom_le_iff]
      intro t ht
      rw [mem_singleton_iff] at ht
      subst ht
      exact (MeasurableSpace.measurableSet_generateFrom (mem_singleton (A i))).compl
  simpa only [A, hgen_eq] using hcompl_iIndep

/-- Marginal occupancy probability under Poissonization:
`P.real {ω | i ∈ occupiedSet (fun k ↦ X k ω) (N ω)} =
1 - Real.exp (-(r : ℝ) * P.real (X 0 ⁻¹' {i}))`. -/
lemma measureReal_mem_occupiedSet_poisson {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : ℕ → Ω → ι} {N : Ω → ℕ} {r : ℝ≥0}
    (hX_meas : ∀ k, Measurable (X k)) (hN_meas : Measurable N)
    (hX_indep : iIndepFun X P) (hX_ident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hXN_indep : IndepFun (fun ω (k : ℕ) ↦ X k ω) N P) (hN_law : HasLaw N (poissonMeasure r) P)
    (i : ι) :
    P.real {ω | i ∈ occupiedSet (fun k ↦ X k ω) (N ω)} =
      1 - Real.exp (-(r : ℝ) * P.real (X 0 ⁻¹' {i})) := by
  have hP : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  let A : Set Ω := {ω | i ∈ occupiedSet (fun k ↦ X k ω) (N ω)}
  have hA_meas : MeasurableSet A := by
    have heq : A = ⋃ k : ℕ, (N ⁻¹' {k}) ∩ {ω | i ∈ occupiedSet (fun k' ↦ X k' ω) k} := by
      ext ω
      simp only [A, Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff, Set.mem_preimage,
        mem_singleton_iff]
      exact ⟨fun h ↦ ⟨N ω, rfl, h⟩, fun ⟨_, hk, h⟩ ↦ hk ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦
      (hN_meas (measurableSet_singleton k)).inter (measurableSet_mem_occupiedSet hX_meas k i)
  have hcompl : Aᶜ = ⋃ k : ℕ, (N ⁻¹' {k}) ∩ ⋂ m ∈ Finset.range k, X m ⁻¹' ({i}ᶜ) := by
    ext ω
    simp only [A, mem_compl_iff, Set.mem_ofPred_eq, mem_occupiedSet_iff, not_exists, not_and,
      mem_iUnion, mem_inter_iff, Set.mem_preimage, mem_singleton_iff, mem_iInter, Finset.mem_range]
    constructor
    · intro h
      refine ⟨N ω, rfl, fun m hm hxm ↦ h m hm hxm⟩
    · rintro ⟨k, hk, hk'⟩ m hm hxm
      rw [← hk] at hk'
      exact hk' m hm hxm
  have hdisj_k : Pairwise fun k₁ k₂ : ℕ ↦
      Disjoint ((N ⁻¹' {k₁}) ∩ ⋂ m ∈ Finset.range k₁, X m ⁻¹' ({i}ᶜ))
        ((N ⁻¹' {k₂}) ∩ ⋂ m ∈ Finset.range k₂, X m ⁻¹' ({i}ᶜ)) := by
    intro k₁ k₂ hk
    rw [Set.disjoint_iff]
    intro ω ⟨h1, h2⟩
    exact hk (h1.1.symm.trans h2.1)
  have hm_k : ∀ k : ℕ, MeasurableSet
      ((N ⁻¹' {k}) ∩ ⋂ m ∈ Finset.range k, X m ⁻¹' ({i}ᶜ)) := fun k ↦
    (hN_meas (measurableSet_singleton k)).inter
      (Finset.measurableSet_biInter _ fun m _ ↦ (hX_meas m) (measurableSet_singleton i).compl)
  have hterm_k : ∀ k : ℕ,
      P.real ((N ⁻¹' {k}) ∩ ⋂ m ∈ Finset.range k, X m ⁻¹' ({i}ᶜ)) =
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / ((Nat.factorial k : ℕ) : ℝ)) *
          (1 - P.real (X 0 ⁻¹' {i})) ^ k := by
    intro k
    let B : Set (ℕ → ι) := ⋂ m ∈ Finset.range k, (fun v : ℕ → ι ↦ v m) ⁻¹' ({i}ᶜ)
    have hB_meas : MeasurableSet B :=
      Finset.measurableSet_biInter _ fun m _ ↦
        (measurable_pi_apply m) (measurableSet_singleton i).compl
    have hpre_B : (fun ω (m : ℕ) ↦ X m ω) ⁻¹' B = ⋂ m ∈ Finset.range k, X m ⁻¹' ({i}ᶜ) := by
      ext ω
      simp [B]
    have hind_N := hXN_indep.measure_inter_preimage_eq_mul (s := B) (t := {k})
      hB_meas (measurableSet_singleton k)
    rw [hpre_B] at hind_N
    have hmapN : P.real (N ⁻¹' {k}) = (poissonMeasure r).real {k} := by
      rw [← hN_law.map_eq, map_measureReal_apply (μ := P) hN_meas (measurableSet_singleton k)]
    rw [measureReal_def, Set.inter_comm, hind_N, ENNReal.toReal_mul, mul_comm]
    rw [← measureReal_def, ← measureReal_def, hmapN, poissonMeasure_real_singleton]
    congr 1
    rw [measureReal_def, hX_indep.measure_inter_preimage_eq_mul (Finset.range k)
      (fun _ _ ↦ (measurableSet_singleton i).compl), ENNReal.toReal_prod]
    have hprod : ∏ m ∈ Finset.range k, (P (X m ⁻¹' ({i}ᶜ))).toReal =
        ∏ _m ∈ Finset.range k, (1 - P.real (X 0 ⁻¹' {i})) := by
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      have hm_eq : P (X m ⁻¹' ({i}ᶜ)) = P (X 0 ⁻¹' ({i}ᶜ)) :=
        (hX_ident m).measure_mem_eq (measurableSet_singleton i).compl
      rw [hm_eq, ← measureReal_def, Set.preimage_compl,
        measureReal_compl ((hX_meas 0) (measurableSet_singleton i)), probReal_univ]
    rw [hprod, Finset.prod_const, Finset.card_range]
  have hsum_meas : P (⋃ k : ℕ, (N ⁻¹' {k}) ∩ ⋂ m ∈ Finset.range k, X m ⁻¹' ({i}ᶜ)) =
      ∑' k : ℕ, P ((N ⁻¹' {k}) ∩ ⋂ m ∈ Finset.range k, X m ⁻¹' ({i}ᶜ)) :=
    measure_iUnion hdisj_k hm_k
  have hsum_series :
      HasSum (fun k : ℕ ↦ (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / ((Nat.factorial k : ℕ) : ℝ)) *
          (1 - P.real (X 0 ⁻¹' {i})) ^ k)
        (Real.exp (-(r : ℝ) * P.real (X 0 ⁻¹' {i}))) := by
    have hp := TauCeti.Probability.hasSum_pow_poissonMeasure r (1 - P.real (X 0 ⁻¹' {i}))
    have hexp_eq : ((1 - P.real (X 0 ⁻¹' {i}) - 1) * (r : ℝ)) =
        -(r : ℝ) * P.real (X 0 ⁻¹' {i}) := by ring
    simpa only [hexp_eq] using hp
  have hAc : P.real Aᶜ = Real.exp (-(r : ℝ) * P.real (X 0 ⁻¹' {i})) := by
    rw [hcompl, measureReal_def, hsum_meas]
    have hsumm_term : Summable fun k : ℕ ↦
        P.real ((N ⁻¹' {k}) ∩ ⋂ m ∈ Finset.range k, X m ⁻¹' ({i}ᶜ)) := by
      simp_rw [hterm_k]
      exact hsum_series.summable
    have hofReal : ∑' k : ℕ, P ((N ⁻¹' {k}) ∩ ⋂ m ∈ Finset.range k, X m ⁻¹' ({i}ᶜ)) =
        ENNReal.ofReal (∑' k : ℕ,
          P.real ((N ⁻¹' {k}) ∩ ⋂ m ∈ Finset.range k, X m ⁻¹' ({i}ᶜ))) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm_term]
      refine tsum_congr fun k ↦ ?_
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rw [hofReal, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)]
    simp_rw [hterm_k]
    exact hsum_series.tsum_eq
  rw [measureReal_compl hA_meas, probReal_univ] at hAc
  change P.real A = _
  linarith

/-- Exact mean of the Poissonized discrete occupancy count `occupiedCount (fun k ↦ X k ω) (N ω)`. -/
lemma integral_occupiedCount_poisson [Countable ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : ℕ → Ω → ι} {N : Ω → ℕ} {r : ℝ≥0}
    (hX_meas : ∀ k, Measurable (X k)) (hN_meas : Measurable N)
    (hX_indep : iIndepFun X P) (hX_ident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hXN_indep : IndepFun (fun ω (k : ℕ) ↦ X k ω) N P) (hN_law : HasLaw N (poissonMeasure r) P) :
    ∫ ω, (occupiedCount (fun k ↦ X k ω) (N ω) : ℝ) ∂P =
      poissonUrnMean (fun i ↦ P.real (X 0 ⁻¹' {i})) r := by
  have hP : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  let A : ι → Set Ω := fun i ↦ {ω | i ∈ occupiedSet (fun k ↦ X k ω) (N ω)}
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ by
    have heq : A i = ⋃ k : ℕ, (N ⁻¹' {k}) ∩ {ω | i ∈ occupiedSet (fun k' ↦ X k' ω) k} := by
      ext ω
      simp only [A, Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff, Set.mem_preimage]
      exact ⟨fun h ↦ ⟨N ω, rfl, h⟩, fun ⟨_, hk, h⟩ ↦ hk ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦
      (hN_meas (measurableSet_singleton k)).inter (measurableSet_mem_occupiedSet hX_meas k i)
  let p : ι → ℝ := fun i ↦ P.real (X 0 ⁻¹' {i})
  have hp₀ : ∀ i, 0 ≤ p i := fun _ ↦ measureReal_nonneg
  have hp_sum : Summable p := (hasSum_prob_preimage_eq_one (hX_meas 0)).summable
  have hprob : ∀ i, P.real (A i) = 1 - Real.exp (-p i * (r : ℝ)) := fun i ↦ by
    have hp :=
      measureReal_mem_occupiedSet_poisson hX_meas hN_meas hX_indep hX_ident hXN_indep hN_law i
    have hmul : -(r : ℝ) * p i = -p i * (r : ℝ) := by ring
    rwa [hmul] at hp
  have hsum_A : Summable fun i ↦ P.real (A i) := by
    simp_rw [hprob]
    exact summable_one_sub_exp_neg_mul hp₀ hp_sum r.coe_nonneg
  have hcount_eq : (fun ω ↦ (occupiedCount (fun k ↦ X k ω) (N ω) : ℝ)) =
      fun ω ↦ ({i : ι | ω ∈ A i}.ncard : ℝ) := by
    ext ω
    change ((occupiedSet (fun k ↦ X k ω) (N ω)).ncard : ℝ) =
      ({i : ι | i ∈ occupiedSet (fun k ↦ X k ω) (N ω)}.ncard : ℝ)
    rfl
  rw [hcount_eq, integral_ncard_setOf_mem hA_meas hsum_A, poissonUrnMean_def]
  exact tsum_congr hprob

/-- Exact variance of the Poissonized discrete occupancy count
`occupiedCount (fun k ↦ X k ω) (N ω)`. -/
lemma variance_occupiedCount_poisson [Countable ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : ℕ → Ω → ι} {N : Ω → ℕ} {r : ℝ≥0}
    (hX_meas : ∀ k, Measurable (X k)) (hN_meas : Measurable N)
    (hX_indep : iIndepFun X P) (hX_ident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hXN_indep : IndepFun (fun ω (k : ℕ) ↦ X k ω) N P) (hN_law : HasLaw N (poissonMeasure r) P) :
    Var[fun ω ↦ (occupiedCount (fun k ↦ X k ω) (N ω) : ℝ); P] =
      poissonUrnVariance (fun i ↦ P.real (X 0 ⁻¹' {i})) r := by
  have hP : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  let A : ι → Set Ω := fun i ↦ {ω | i ∈ occupiedSet (fun k ↦ X k ω) (N ω)}
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ by
    have heq : A i = ⋃ k : ℕ, (N ⁻¹' {k}) ∩ {ω | i ∈ occupiedSet (fun k' ↦ X k' ω) k} := by
      ext ω
      simp only [A, Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff, Set.mem_preimage]
      exact ⟨fun h ↦ ⟨N ω, rfl, h⟩, fun ⟨_, hk, h⟩ ↦ hk ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦
      (hN_meas (measurableSet_singleton k)).inter (measurableSet_mem_occupiedSet hX_meas k i)
  have hindA := iIndepSet_mem_occupiedSet_poisson hX_meas hN_meas hX_indep hX_ident hXN_indep hN_law
  let p : ι → ℝ := fun i ↦ P.real (X 0 ⁻¹' {i})
  have hp₀ : ∀ i, 0 ≤ p i := fun _ ↦ measureReal_nonneg
  have hp_sum : Summable p := (hasSum_prob_preimage_eq_one (hX_meas 0)).summable
  have hprob : ∀ i, P.real (A i) = 1 - Real.exp (-p i * (r : ℝ)) := fun i ↦ by
    have hp :=
      measureReal_mem_occupiedSet_poisson hX_meas hN_meas hX_indep hX_ident hXN_indep hN_law i
    have hmul : -(r : ℝ) * p i = -p i * (r : ℝ) := by ring
    rwa [hmul] at hp
  have hsum_A : Summable fun i ↦ P.real (A i) := by
    simp_rw [hprob]
    exact summable_one_sub_exp_neg_mul hp₀ hp_sum r.coe_nonneg
  have hcount_eq : (fun ω ↦ (occupiedCount (fun k ↦ X k ω) (N ω) : ℝ)) =
      fun ω ↦ ({i : ι | ω ∈ A i}.ncard : ℝ) := by
    ext ω
    change ((occupiedSet (fun k ↦ X k ω) (N ω)).ncard : ℝ) =
      ({i : ι | i ∈ occupiedSet (fun k ↦ X k ω) (N ω)}.ncard : ℝ)
    rfl
  rw [hcount_eq, variance_ncard_setOf_mem hA_meas hindA hsum_A, poissonUrnVariance_def]
  refine tsum_congr fun i ↦ ?_
  rw [hprob i]
  ring

end DiscreteMomentsAndPoissonization

end PaperLib.ProbabilityTheory
