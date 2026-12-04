module

public import PaperLib.Probability.MarkovChain.FosterDrift
import TauCeti.Probability.Kernel.Invariance

/-!
# Censored Markov Chains and Orey's Regenerative Excursion Ratio Formula

Censored Markov chains (first-return processes on `K ⊆ S`) and Orey's generalized regenerative
excursion cycle ratio formula (Orey 1971, *Limit Theorems for Markov Chain Transition
Probabilities*, pp. 29–32) for discrete-time homogeneous Markov kernels: conditional pullback
`censoredProbMeasure π K`, return-time monotonicity and almost-sure finiteness, uniqueness and
stationarity of `censoredProbMeasure π K` for `κ.firstReturnKernel hK.countable`, the set Kac
identity `(π K)⁻¹`, Orey's singleton, `ℝ≥0∞`-integral, and real series ratio formulas, plus
positive and sharpness witnesses on `Fin 3`.

## Main declarations
* `censoredProbMeasure`, `censoredProbMeasure_apply`, `censoredProbMeasure_apply_singleton`,
  `isProbabilityMeasure_censoredProbMeasure`, `meanSetReturnTime_le_meanReturnTime`,
  `meanSetReturnTime_lt_top_of_isPositiveRecurrent`, `excursionSetMeasure_apply_singleton_of_mem`.
* `ae_hittingAfter_one_ne_top_of_invariant`, `isMarkovKernel_firstReturnKernel_of_invariant`,
  `eq_censoredProbMeasure_of_invariant_firstReturnKernel`,
  `invariant_censoredProbMeasure_firstReturnKernel`, `tsum_censored_meanSetReturnTime_eq_inv`,
  `eq_inv_smul_sum_excursionSetMeasure`, `apply_singleton_eq_excursionSetMeasure_div`,
  `lintegral_eq_excursionSetMeasure_div`, `tsum_real_mul_eq_excursionSetMeasure_div`.
* `orey_excursion_ratio_cycleKernel_three`, `exists_reducible_not_orey_excursion_ratio_finThree`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators

namespace ProbabilityTheory.Kernel

/-! ### 1. Censored probability measure on a subset -/

section CensoredMeasure
variable {S : Type*} [MeasurableSpace S]

/-- The **censored (conditional) probability measure** `(π K)⁻¹ • comap Subtype.val (π.restrict K)`
induced on a subset `K : Set S` by a measure `π : Measure S`. -/
noncomputable def censoredProbMeasure (π : Measure S) (K : Set S) : Measure K :=
  (π K)⁻¹ • Measure.comap Subtype.val (π.restrict K)

/-- Definitional unfolding of `ProbabilityTheory.Kernel.censoredProbMeasure`. -/
theorem censoredProbMeasure_def (π : Measure S) (K : Set S) :
    censoredProbMeasure π K = (π K)⁻¹ • Measure.comap Subtype.val (π.restrict K) := by rfl

variable [MeasurableSingletonClass S]

/-- Evaluates `censoredProbMeasure π K` on any subset `s : Set K` of a countable set `K`. -/
@[simp, grind =]
theorem censoredProbMeasure_apply (π : Measure S) {K : Set S} (hK : K.Countable) (s : Set K) :
    censoredProbMeasure π K s = (π K)⁻¹ * π (Subtype.val '' s) := by
  have : Countable K := hK.to_subtype; have hs_sub := Subtype.coe_image_subset K s
  rw [censoredProbMeasure_def, smul_apply, smul_eq_mul, Measure.comap_apply Subtype.val
    Subtype.val_injective (fun t _ ↦ (hK.mono (Subtype.coe_image_subset K t)).measurableSet)
    (π.restrict K) s.to_countable.measurableSet,
    Measure.restrict_apply (hK.mono hs_sub).measurableSet, Set.inter_eq_left.mpr hs_sub]

/-- Evaluates `censoredProbMeasure π K` on a singleton `{a}` in a countable set `K`. -/
@[grind =]
theorem censoredProbMeasure_apply_singleton (π : Measure S) {K : Set S} (hK : K.Countable) (a : K) :
    censoredProbMeasure π K {a} = (π K)⁻¹ * π {a.1} := by
  rw [censoredProbMeasure_apply π hK {a}, Set.image_singleton]

/-- When `K` is countable with `0 < π K < ∞`, `censoredProbMeasure π K` is a probability measure. -/
theorem isProbabilityMeasure_censoredProbMeasure {π : Measure S} {K : Set S} (hK : K.Countable)
    (hK0 : π K ≠ 0) (hKtop : π K ≠ ∞) : IsProbabilityMeasure (censoredProbMeasure π K) :=
  ⟨by rw [censoredProbMeasure_apply π hK Set.univ, Subtype.coe_image_univ]
      exact ENNReal.inv_mul_cancel hK0 hKtop⟩
end CensoredMeasure

/-! ### 2. Return-time monotonicity and excursion atoms -/

section ReturnAndExcursion
variable {S : Type*} [MeasurableSpace S]

private lemma meanSetReturnTime_anti (κ : Kernel S S) [IsMarkovKernel κ] {K₁ K₂ : Set S}
    (hsub : K₁ ⊆ K₂) (x : S) : κ.meanSetReturnTime K₂ x ≤ κ.meanSetReturnTime K₁ x := by
  rw [meanSetReturnTime_def, meanSetReturnTime_def]
  exact lintegral_mono fun ω ↦ ENat.toENNReal_mono (hittingAfter_anti _ 1 hsub ω)

/-- For `a ∈ K`, `κ.meanSetReturnTime K a ≤ κ.meanReturnTime a`. -/
theorem meanSetReturnTime_le_meanReturnTime (κ : Kernel S S) [IsMarkovKernel κ] {K : Set S} {a : S}
    (ha : a ∈ K) : κ.meanSetReturnTime K a ≤ κ.meanReturnTime a :=
  (meanSetReturnTime_anti κ (singleton_subset_iff.mpr ha) a).trans_eq
    (κ.meanSetReturnTime_singleton a)

/-- If `a ∈ K` is positive recurrent for `κ`, then `κ.meanSetReturnTime K a < ∞`. -/
theorem meanSetReturnTime_lt_top_of_isPositiveRecurrent {κ : Kernel S S} [IsMarkovKernel κ]
    {K : Set S} {a : S} (haK : a ∈ K) (hpos : κ.IsPositiveRecurrent a) :
    κ.meanSetReturnTime K a < ∞ :=
  (κ.meanSetReturnTime_le_meanReturnTime haK).trans_lt ((κ.isPositiveRecurrent_iff a).mp hpos)

variable [MeasurableSingletonClass S]

/-- Inside `K`, `κ.excursionSetMeasure K a` agrees on `{b}` (`b ∈ K`) with `Measure.dirac a {b}`. -/
theorem excursionSetMeasure_apply_singleton_of_mem (κ : Kernel S S) [IsMarkovKernel κ] {K : Set S}
    (a : S) {b : S} (hb : b ∈ K) : κ.excursionSetMeasure K a {b} = Measure.dirac a {b} := by
  rw [excursionSetMeasure_apply κ K a (measurableSet_singleton b), tsum_eq_single 0]
  · have hset : {ω : ℕ → S | ((0 : ℕ) : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) K 1 ω ∧
        ω 0 ∈ ({b} : Set S)} = (fun ω : ℕ → S ↦ ω 0) ⁻¹' {b} := Set.ext fun ω ↦ by
      simpa using fun _ ↦ (WithTop.coe_lt_coe.mpr Nat.zero_lt_one).trans_le (le_hittingAfter ω)
    rw [hset, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton b),
      markovChainLaw_map_eval_zero]
  · intro n hn
    have h0 : {ω : ℕ → S | (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) K 1 ω ∧
        ω n ∈ ({b} : Set S)} = ∅ := Set.eq_empty_of_forall_notMem fun ω ⟨hlt, hmem⟩ ↦
      notMem_of_lt_hittingAfter hlt (Nat.one_le_iff_ne_zero.mpr hn) (hmem ▸ hb)
    rw [h0, measure_empty]
end ReturnAndExcursion

/-! ### 3. Censored stationarity and Orey's regenerative excursion ratio formula -/

section IrreducibleInvariant
variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] [κ.IsIrreducible Measure.count]
  {π : Measure S} [IsProbabilityMeasure π] {K : Set S}

/-- On an irreducible Markov chain with invariant probability measure `π`, the first positive
return time to any nonempty `K ⊆ S` is a.s. finite from every `x : S`. -/
theorem ae_hittingAfter_one_ne_top_of_invariant (hπ : κ.Invariant π) (hKne : K.Nonempty) (x : S) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, hittingAfter (fun k ω ↦ ω k) K 1 ω ≠ ⊤ := by
  obtain ⟨a, haK⟩ := hKne
  have hE := measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton a) 0
  have hhit0 := (hπ.isPositiveRecurrent_of_isIrreducible a).isRecurrent
    |>.ae_hittingAfter_ne_top_of_isIrreducible (κ x) a
  have hmap : (markovChainLaw (Measure.dirac x) κ).map (shift S)^[1] = markovChainLaw (κ x) κ := by
    rw [Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable]
  rw [← hmap, ae_map_iff (measurable_shift_iterate 1).aemeasurable hE] at hhit0
  filter_upwards [hhit0] with ω hω
  have h1 : hittingAfter (fun k ω ↦ ω k) {a} 1 ω ≠ ⊤ := by
    rw [hittingAfter_one_eq_one_add_shift]
    simpa [Function.iterate_one, WithTop.add_eq_top] using hω
  exact ne_top_of_le_ne_top h1 (hittingAfter_anti _ 1 (singleton_subset_iff.mpr haK) ω)

/-- On an irreducible chain with invariant `π`, `κ.firstReturnKernel hK` is a Markov kernel. -/
theorem isMarkovKernel_firstReturnKernel_of_invariant (hπ : κ.Invariant π) (hK : K.Countable)
    (hKne : K.Nonempty) : IsMarkovKernel (κ.firstReturnKernel hK) :=
  isMarkovKernel_firstReturnKernel κ hK fun a _ ↦ ae_hittingAfter_one_ne_top_of_invariant hπ hKne a

private lemma measure_pos_of_invariant_nonempty (hπ : κ.Invariant π) (hKne : K.Nonempty) :
    0 < π K := let ⟨a, haK⟩ := hKne
  (hπ.apply_singleton_pos_of_isIrreducible a).trans_le (measure_mono (singleton_subset_iff.mpr haK))

/-- On an irreducible chain with invariant `π`, `censoredProbMeasure π K` is a probability law. -/
theorem isProbabilityMeasure_censoredProbMeasure_of_invariant (hπ : κ.Invariant π)
    (hK : K.Countable) (hKne : K.Nonempty) : IsProbabilityMeasure (censoredProbMeasure π K) :=
  isProbabilityMeasure_censoredProbMeasure hK (measure_pos_of_invariant_nonempty hπ hKne).ne'
    (measure_ne_top π K)

/-- On an irreducible chain with invariant `π`, `censoredProbMeasure π K` charges every `{a}`. -/
theorem censoredProbMeasure_apply_singleton_pos (hπ : κ.Invariant π) (hK : K.Countable) (a : K) :
    0 < censoredProbMeasure π K {a} := by
  rw [censoredProbMeasure_apply_singleton π hK a]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top π K))
    (hπ.apply_singleton_pos_of_isIrreducible a.1).ne'

private lemma excursionSetSum_identities (hπ : κ.Invariant π) (hK : K.Finite) (hKne : K.Nonempty)
    {ν : Measure K} [IsProbabilityMeasure ν]
    (hν : (κ.firstReturnKernel hK.countable).Invariant ν) :
    let μ : Measure S := Measure.sum fun a : K ↦ ν {a} • κ.excursionSetMeasure K a.1
    μ Set.univ = (π K)⁻¹ ∧ π = (μ Set.univ)⁻¹ • μ ∧ ν = censoredProbMeasure π K := by
  classical
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hK_meas : MeasurableSet K := hK.countable.measurableSet
  have : Finite K := hK.to_subtype; have : Fintype K := Fintype.ofFinite K
  let μ : Measure S := Measure.sum fun a : K ↦ ν {a} • κ.excursionSetMeasure K a.1
  have hμ_apply {C : Set S} (hC : MeasurableSet C) :
      μ C = ∑ a : K, ν {a} * κ.excursionSetMeasure K a.1 C := by
    rw [Measure.sum_apply _ hC, tsum_fintype (L := .unconditional _)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [hμ_apply MeasurableSet.univ]; refine ENNReal.sum_lt_top.mpr fun a _ ↦ ?_
    rw [excursionSetMeasure_univ κ hK_meas a.1]
    exact ENNReal.mul_lt_top (measure_lt_top ν {a}) (meanSetReturnTime_lt_top_of_isPositiveRecurrent
      a.2 (hπ.isPositiveRecurrent_of_isIrreducible a.1))⟩
  have hμ_K : μ K = 1 := by
    rw [hμ_apply hK_meas]
    simp_rw [excursionSetMeasure_apply_self κ hK_meas (Subtype.coe_prop _), mul_one]
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  have hμ_inv : κ.Invariant μ := by
    rw [Invariant]; refine Measure.ext_of_singleton fun y ↦ ?_
    have hy := measurableSet_singleton y
    have hbind : (κ ∘ₘ μ) {y} = ∑ a : K, ν {a} * (κ ∘ₘ κ.excursionSetMeasure K a.1) {y} := by
      rw [Measure.bind_apply hy κ.aemeasurable, lintegral_sum_measure,
        tsum_fintype (L := .unconditional _)]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [lintegral_smul_measure, smul_eq_mul, Measure.bind_apply hy κ.aemeasurable]
    let νS : ℝ≥0∞ := ∑ a : K, ν {a} * Measure.dirac a.1 {y}
    have hνS_eq : νS = ∑ a : K, ν {a} * κ.firstReturnMeasure K a.1 {y} := by
      by_cases hyK : y ∈ K
      · have hi := (invariant_iff_singleton.mp hν) ⟨y, hyK⟩
        rw [tsum_fintype (L := .unconditional _)] at hi
        simp only [firstReturnKernel_apply_singleton] at hi; rw [hi]
        refine (Finset.sum_eq_single ⟨y, hyK⟩ (fun a _ hne ↦ ?_) (by simp)).trans (by simp)
        simp [hy, mt Subtype.ext hne]
      · refine (Finset.sum_eq_zero fun a _ ↦ ?_).trans (Finset.sum_eq_zero fun a _ ↦ ?_).symm
        · simp [hy, show a.1 ≠ y from fun h ↦ hyK (h ▸ a.2)]
        · rw [measure_mono_null (singleton_subset_iff.mpr hyK)
            (firstReturnMeasure_compl κ hK_meas a.1), mul_zero]
    have htele : νS + (κ ∘ₘ μ) {y} = νS + μ {y} := by
      rw [hbind, hμ_apply hy]; conv_rhs => rw [hνS_eq]
      simp only [νS, ← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_congr rfl fun a _ ↦ congrArg (ν {a} * ·) <| by
        simpa only [add_apply] using congrArg (fun m : Measure S ↦ m {y})
          (dirac_add_comp_excursionSetMeasure_eq κ hK_meas
            (ae_hittingAfter_one_ne_top_of_invariant hπ hKne a.1))
    exact (ENNReal.add_right_inj (ENNReal.sum_lt_top.mpr fun a _ ↦
      ENNReal.mul_lt_top (measure_lt_top ν {a}) (measure_lt_top _ _)).ne).mp htele
  have hμ_ne : μ Set.univ ≠ 0 := fun h0 ↦ by
    have : μ K ≤ 0 := h0 ▸ measure_mono (subset_univ K); simp [hμ_K] at this
  have : IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ_ne (measure_ne_top μ Set.univ)]⟩
  have hπ_eq : π = (μ Set.univ)⁻¹ • μ :=
    ((show κ.Invariant ((μ Set.univ)⁻¹ • μ) by
      rw [Invariant, Measure.comp_smul, hμ_inv.def]).eq_of_isProbabilityMeasure hπ).symm
  have hπK_eq : π K = (μ Set.univ)⁻¹ := by
    simpa [smul_apply, smul_eq_mul, hμ_K] using congrArg (fun m : Measure S ↦ m K) hπ_eq
  refine ⟨by rw [hπK_eq, inv_inv], hπ_eq, Measure.ext_of_singleton fun b ↦ ?_⟩
  have hb_μ : μ {b.1} = ν {b} := by
    rw [hμ_apply (measurableSet_singleton b.1)]
    simp_rw [excursionSetMeasure_apply_singleton_of_mem κ _ b.2]
    refine (Finset.sum_eq_single b (fun a _ hne ↦ ?_) (by simp)).trans (by simp)
    simp [measurableSet_singleton b.1, mt Subtype.ext hne]
  have hb_π : π {b.1} = π K * ν {b} := by
    simpa [smul_apply, smul_eq_mul, ← hπK_eq, hb_μ] using congrArg (· {b.1}) hπ_eq
  rw [censoredProbMeasure_apply_singleton π hK.countable b, hb_π, ← mul_assoc,
    ENNReal.inv_mul_cancel (measure_pos_of_invariant_nonempty hπ hKne).ne' (measure_ne_top π K),
    one_mul]

/-- **Uniqueness of the censored invariant law.** Any `(κ.firstReturnKernel hK.countable)`-invariant
probability measure `ν` on a finite nonempty `K ⊆ S` equals `censoredProbMeasure π K`. -/
theorem eq_censoredProbMeasure_of_invariant_firstReturnKernel (hπ : κ.Invariant π) (hK : K.Finite)
    (hKne : K.Nonempty) {ν : Measure K} [IsProbabilityMeasure ν]
    (hν : (κ.firstReturnKernel hK.countable).Invariant ν) : ν = censoredProbMeasure π K :=
  (excursionSetSum_identities hπ hK hKne hν).2.2

/-- **Stationarity of the censored probability measure (Orey 1971).** -/
theorem invariant_censoredProbMeasure_firstReturnKernel (hπ : κ.Invariant π) (hK : K.Finite)
    (hKne : K.Nonempty) :
    (κ.firstReturnKernel hK.countable).Invariant (censoredProbMeasure π K) := by
  have : Finite K := hK.to_subtype; have : Nonempty K := hKne.to_subtype
  have := isMarkovKernel_firstReturnKernel_of_invariant hπ hK.countable hKne
  have := isIrreducible_firstReturnKernel κ hK.countable
  obtain ⟨ν, ⟨hν_prob, hν_inv⟩, -⟩ :=
    existsUnique_invariant_probabilityMeasure (κ.firstReturnKernel hK.countable)
  have := hν_prob
  rwa [eq_censoredProbMeasure_of_invariant_firstReturnKernel hπ hK hKne hν_inv] at hν_inv

/-- **Kac's formula for a finite return set:** mean censored return time equals `(π K)⁻¹`. -/
theorem tsum_censored_meanSetReturnTime_eq_inv (hπ : κ.Invariant π) (hK : K.Finite)
    (hKne : K.Nonempty) :
    ∑' a : K, (censoredProbMeasure π K) {a} * κ.meanSetReturnTime K a.1 = (π K)⁻¹ := by
  have := isProbabilityMeasure_censoredProbMeasure_of_invariant hπ hK.countable hKne
  have h := (excursionSetSum_identities hπ hK hKne
    (invariant_censoredProbMeasure_firstReturnKernel hπ hK hKne)).1
  rw [Measure.sum_apply _ MeasurableSet.univ] at h
  simpa [smul_apply, smul_eq_mul, excursionSetMeasure_univ κ hK.countable.measurableSet] using h

/-- Finite `Finset.univ` sum form of `tsum_censored_meanSetReturnTime_eq_inv`. -/
theorem sum_censored_meanSetReturnTime_eq_inv [Fintype K] (hπ : κ.Invariant π) (hKne : K.Nonempty) :
    ∑ a : K, (censoredProbMeasure π K) {a} * κ.meanSetReturnTime K a.1 = (π K)⁻¹ := by
  rw [← tsum_fintype (L := .unconditional _)]
  exact tsum_censored_meanSetReturnTime_eq_inv hπ K.toFinite hKne

/-- The `censoredProbMeasure π K`-average of `κ.meanSetReturnTime K` is at least `1`. -/
theorem one_le_tsum_censored_meanSetReturnTime (hπ : κ.Invariant π) (hK : K.Finite)
    (hKne : K.Nonempty) : 1 ≤ ∑' a : K, (censoredProbMeasure π K) {a} * κ.meanSetReturnTime K a.1 :=
  (tsum_censored_meanSetReturnTime_eq_inv hπ hK hKne).symm ▸ ENNReal.one_le_inv.mpr prob_le_one

/-- The `censoredProbMeasure π K`-average of `κ.meanSetReturnTime K` is strictly finite. -/
theorem tsum_censored_meanSetReturnTime_lt_top (hπ : κ.Invariant π) (hK : K.Finite)
    (hKne : K.Nonempty) : ∑' a : K, (censoredProbMeasure π K) {a} * κ.meanSetReturnTime K a.1 < ∞ :=
  (tsum_censored_meanSetReturnTime_eq_inv hπ hK hKne).symm ▸
    ENNReal.inv_lt_top.mpr (measure_pos_of_invariant_nonempty hπ hKne)

/-- **Excursion measure reconstruction of the stationary distribution.** -/
theorem eq_inv_smul_sum_excursionSetMeasure (hπ : κ.Invariant π) (hK : K.Finite)
    (hKne : K.Nonempty) :
    π = (∑' a : K, (censoredProbMeasure π K) {a} * κ.meanSetReturnTime K a.1)⁻¹ •
      Measure.sum (fun a : K ↦ (censoredProbMeasure π K) {a} • κ.excursionSetMeasure K a.1) := by
  have := isProbabilityMeasure_censoredProbMeasure_of_invariant hπ hK.countable hKne
  obtain ⟨hμ_univ, hπ_eq, -⟩ := excursionSetSum_identities hπ hK hKne
    (invariant_censoredProbMeasure_firstReturnKernel hπ hK hKne)
  rwa [hμ_univ, ← tsum_censored_meanSetReturnTime_eq_inv hπ hK hKne] at hπ_eq

/-- **Orey's generalized regenerative excursion ratio formula for singletons (Orey 1971).** -/
theorem apply_singleton_eq_excursionSetMeasure_div (hπ : κ.Invariant π) (hK : K.Finite)
    (hKne : K.Nonempty) (y : S) :
    π {y} = (∑' a : K, (censoredProbMeasure π K) {a} * κ.excursionSetMeasure K a.1 {y}) /
      (∑' a : K, (censoredProbMeasure π K) {a} * κ.meanSetReturnTime K a.1) := by
  conv_lhs => rw [eq_inv_smul_sum_excursionSetMeasure hπ hK hKne]
  rw [smul_apply, Measure.sum_apply _ (measurableSet_singleton y), smul_eq_mul, div_eq_mul_inv,
    mul_comm]
  simp only [smul_apply, smul_eq_mul]

/-- **Orey's generalized regenerative excursion ratio formula in `ℝ≥0∞` (Orey 1971).** -/
theorem lintegral_eq_excursionSetMeasure_div (hπ : κ.Invariant π) (hK : K.Finite)
    (hKne : K.Nonempty) (r : S → ℝ≥0∞) :
    ∫⁻ y, r y ∂π =
      (∑' a : K, (censoredProbMeasure π K) {a} * ∫⁻ y, r y ∂κ.excursionSetMeasure K a.1) /
      (∑' a : K, (censoredProbMeasure π K) {a} * κ.meanSetReturnTime K a.1) := by
  conv_lhs => rw [eq_inv_smul_sum_excursionSetMeasure hπ hK hKne]
  rw [lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul, div_eq_mul_inv, mul_comm]
  simp only [lintegral_smul_measure, smul_eq_mul]

/-- **Orey's generalized regenerative excursion ratio formula in `ℝ` (Orey 1971).** -/
theorem tsum_real_mul_eq_excursionSetMeasure_div (hπ : κ.Invariant π) (hK : K.Finite)
    (hKne : K.Nonempty) {r : S → ℝ} (hr0 : ∀ y, 0 ≤ r y)
    (hsumm : Summable fun y : S ↦ π.real {y} * r y) :
    (∀ a : K, ∫⁻ y, ENNReal.ofReal (r y) ∂κ.excursionSetMeasure K a.1 < ∞) ∧
      ∑' y : S, π.real {y} * r y =
        (∑' a : K, (censoredProbMeasure π K).real {a} *
          (∫⁻ y, ENNReal.ofReal (r y) ∂κ.excursionSetMeasure K a.1).toReal) /
        (∑' a : K, (censoredProbMeasure π K).real {a} * (κ.meanSetReturnTime K a.1).toReal) := by
  classical
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  have : Finite K := hK.to_subtype; have : Fintype K := Fintype.ofFinite K
  have hLHS : ∫⁻ y, ENNReal.ofReal (r y) ∂π = ENNReal.ofReal (∑' y : S, π.real {y} * r y) := by
    rw [lintegral_countable']
    have hterm (y : S) : ENNReal.ofReal (r y) * π {y} = ENNReal.ofReal (π.real {y} * r y) := by
      rw [mul_comm, Measure.real_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top π {y})]
    simp_rw [hterm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg measureReal_nonneg (hr0 y)) hsumm).symm
  let fZ (a : K) : ℝ≥0∞ := (censoredProbMeasure π K) {a} * κ.meanSetReturnTime K a.1
  let fN (a : K) : ℝ≥0∞ :=
    (censoredProbMeasure π K) {a} * ∫⁻ y, ENNReal.ofReal (r y) ∂κ.excursionSetMeasure K a.1
  have hZ0 : (∑' a : K, fZ a) ≠ 0 :=
    ne_zero_of_lt (zero_lt_one.trans_le (one_le_tsum_censored_meanSetReturnTime hπ hK hKne))
  have hZt : (∑' a : K, fZ a) ≠ ∞ := (tsum_censored_meanSetReturnTime_lt_top hπ hK hKne).ne
  have hdiv := lintegral_eq_excursionSetMeasure_div hπ hK hKne (fun y ↦ ENNReal.ofReal (r y))
  have hNt : (∑' a : K, fN a) ≠ ∞ := by
    rw [← ENNReal.div_mul_cancel (b := ∑' a : K, fN a) hZ0 hZt, ← hdiv, hLHS]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZt
  have ha_fin (a : K) : ∫⁻ y, ENNReal.ofReal (r y) ∂κ.excursionSetMeasure K a.1 < ∞ := by
    have hle : fN a ≤ ∑' b : K, fN b := le_tsum fN a
    refine lt_top_iff_ne_top.mpr fun htop ↦ hNt (top_unique ?_); dsimp only [fN] at hle
    rwa [htop, ENNReal.mul_top (censoredProbMeasure_apply_singleton_pos hπ hK.countable a).ne']
      at hle
  refine ⟨ha_fin, ?_⟩
  have := isProbabilityMeasure_censoredProbMeasure_of_invariant hπ hK.countable hKne
  have hsumR {g : K → ℝ≥0∞} (hg : ∀ a, g a < ∞) :
      (∑' a : K, (censoredProbMeasure π K) {a} * g a).toReal =
        ∑' a : K, (censoredProbMeasure π K).real {a} * (g a).toReal := by
    rw [tsum_fintype (L := .unconditional _), tsum_fintype (L := .unconditional _),
      ENNReal.toReal_sum fun a _ ↦
        ENNReal.mul_ne_top (measure_ne_top (censoredProbMeasure π K) {a}) (hg a).ne]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [ENNReal.toReal_mul, Measure.real_def]
  have htoR := congrArg ENNReal.toReal (hLHS.symm.trans hdiv)
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun y ↦ mul_nonneg measureReal_nonneg (hr0 y)),
    ENNReal.toReal_div, hsumR ha_fin, hsumR fun a ↦ meanSetReturnTime_lt_top_of_isPositiveRecurrent
      a.2 (hπ.isPositiveRecurrent_of_isIrreducible a.1)] at htoR
  exact htoR
end IrreducibleInvariant

/-! ### 4. Concrete positive and sharpness witnesses on `Fin 3` -/

section Witnesses

private lemma uniformOn_finThree_pair :
    (uniformOn (Set.univ : Set (Fin 3))) ({0, 1} : Set (Fin 3)) = 2 / 3 := by
  have hsing (x : Fin 3) : (uniformOn (Set.univ : Set (Fin 3))) {x} = 1 / 3 := by
    simp [uniformOn_univ]
  rw [Set.insert_eq, measure_union (by simp) (measurableSet_singleton 1), hsing 0, hsing 1,
    ENNReal.div_add_div_same]; norm_num

private lemma inv_two_thirds_mul_one_third : (2 / 3 : ℝ≥0∞)⁻¹ * (1 / 3) = 1 / 2 := by
  rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  calc ((3 : ℝ≥0∞) / 2) * (1 / 3)
      = (3 * (3 : ℝ≥0∞)⁻¹) * (2 : ℝ≥0∞)⁻¹ := by simp [div_eq_mul_inv]; ac_rfl
    _ = 1 / 2 := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_div]

private lemma id_pow_eq {α : Type*} [MeasurableSpace α] (m : ℕ) :
    (Kernel.id : Kernel α α) ^ m = Kernel.id := by
  induction m with | zero => rfl | succ m ih => rw [pow_succ, ih]; exact Kernel.comp_id _

private lemma markovChainLaw_id_ne_eq_zero (x : Fin 3) (n : ℕ) :
    markovChainLaw (Measure.dirac x) (Kernel.id : Kernel (Fin 3) (Fin 3)) {ω | ¬ ω n = x} = 0 := by
  have hm : MeasurableSet {ω : ℕ → Fin 3 | ω n = x} :=
    (measurableSet_singleton x).preimage (measurable_pi_apply n)
  change markovChainLaw _ _ {ω | ω n = x}ᶜ = 0
  rw [prob_compl_eq_zero_iff hm, Measure.markovChainLaw_setOf_apply_eq_comp,
    id_pow_eq n, Measure.id_comp, Measure.dirac_apply' _ (measurableSet_singleton x)]; simp

/-- **Concrete nontrivial witness on `Fin 3`.** Verifies `censoredProbMeasure` and Orey's excursion
ratio on `cycleKernel 3` with return set `K = {0, 1}`. -/
theorem orey_excursion_ratio_cycleKernel_three :
    let π : Measure (Fin 3) := uniformOn Set.univ; let K : Set (Fin 3) := {0, 1}
    Nontrivial (Fin 3) ∧ censoredProbMeasure π K {⟨0, by simp [K]⟩} = 1 / 2 ∧
      censoredProbMeasure π K {⟨1, by simp [K]⟩} = 1 / 2 ∧
      ((cycleKernel 3).firstReturnKernel K.toFinite.countable).Invariant
        (censoredProbMeasure π K) ∧
      (∑' a : K, (censoredProbMeasure π K) {a} * (cycleKernel 3).meanSetReturnTime K a.1 = 3 / 2) ∧
      ((∑' a : K, (censoredProbMeasure π K) {a} * (cycleKernel 3).excursionSetMeasure K a.1 {2}) /
        (∑' a : K, (censoredProbMeasure π K) {a} * (cycleKernel 3).meanSetReturnTime K a.1) =
        1 / 3) := by
  dsimp only; let π : Measure (Fin 3) := uniformOn Set.univ; let K : Set (Fin 3) := {0, 1}
  have hinv : (cycleKernel 3).Invariant π := cycleKernel_invariant_uniformOn 3
  have hKne : K.Nonempty := ⟨0, by simp [K]⟩
  have hπ_sing (x : Fin 3) : π {x} = 1 / 3 := by simp [π, uniformOn_univ]
  have hc (a : K) : censoredProbMeasure π K {a} = 1 / 2 := by
    rw [censoredProbMeasure_apply_singleton π K.toFinite.countable, uniformOn_finThree_pair,
      hπ_sing]; exact inv_two_thirds_mul_one_third
  refine ⟨inferInstance, hc _, hc _,
    invariant_censoredProbMeasure_firstReturnKernel hinv K.toFinite hKne, ?_, ?_⟩
  · rw [tsum_censored_meanSetReturnTime_eq_inv hinv K.toFinite hKne, uniformOn_finThree_pair]
    exact ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))
  · rw [← apply_singleton_eq_excursionSetMeasure_div hinv K.toFinite hKne 2, hπ_sing]

/-- **Sharpness of irreducibility on `Fin 3`.** On `Kernel.id` with `π = uniformOn Set.univ` and
`K = {0, 1}` (`π K < 1`), censored uniqueness and Orey's excursion ratio fail. -/
theorem exists_reducible_not_orey_excursion_ratio_finThree :
    let κ : Kernel (Fin 3) (Fin 3) := Kernel.id
    let π : Measure (Fin 3) := uniformOn Set.univ; let K : Set (Fin 3) := {0, 1}
    IsMarkovKernel κ ∧ IsProbabilityMeasure π ∧ κ.Invariant π ∧ π K < 1 ∧
      ¬ κ.IsIrreducible Measure.count ∧
      (∃ ν : Measure K, IsProbabilityMeasure ν ∧
        (κ.firstReturnKernel K.toFinite.countable).Invariant ν ∧ ν ≠ censoredProbMeasure π K) ∧
      (∑' a : K, (censoredProbMeasure π K) {a} * κ.meanSetReturnTime K a.1 ≠ (π K)⁻¹) ∧
      π {2} ≠ (∑' a : K, (censoredProbMeasure π K) {a} * κ.excursionSetMeasure K a.1 {2}) /
        (∑' a : K, (censoredProbMeasure π K) {a} * κ.meanSetReturnTime K a.1) := by
  dsimp only; let κ : Kernel (Fin 3) (Fin 3) := Kernel.id
  let π : Measure (Fin 3) := uniformOn Set.univ; let K : Set (Fin 3) := {0, 1}
  have hπ_sing (x : Fin 3) : π {x} = 1 / 3 := by simp [π, uniformOn_univ]
  have hnot_irr : ¬ κ.IsIrreducible Measure.count := fun hirr ↦ by
    have := hirr; obtain ⟨n, hn⟩ := exists_pos_pow_apply_singleton (κ := κ) (0 : Fin 3) 2
    rw [id_pow_eq n, Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton 2)] at hn
    simp at hn
  have hret_one (a : K) : κ.meanSetReturnTime K a.1 = 1 := by
    refine le_antisymm ?_ (κ.one_le_meanSetReturnTime K a.1); rw [meanSetReturnTime_def]
    have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac a.1) κ,
        ENat.toENNReal (hittingAfter (fun k ω ↦ ω k) K 1 ω) ≤ 1 := by
      filter_upwards [ae_iff.mpr (markovChainLaw_id_ne_eq_zero a.1 1)] with ω hω1
      exact (ENat.toENNReal_mono
        (hittingAfter_le_of_mem (le_refl 1) (hω1.symm ▸ a.2))).trans_eq ENat.toENNReal_one
    exact (lintegral_mono_ae hae).trans_eq (by simp)
  have hexc_two (a : K) : κ.excursionSetMeasure K a.1 {2} = 0 := by
    rw [excursionSetMeasure_apply κ K a.1 (measurableSet_singleton 2)]
    refine tsum_eq_zero_iff.mpr fun n ↦ ?_
    have ha2 : a.1 ≠ (2 : Fin 3) := fun h ↦ by have := h ▸ a.2; simp [K] at this
    exact measure_mono_null (t := {ω | ¬ ω n = a.1})
      (fun _ hω h1 ↦ ha2 (h1.symm.trans hω.2)) (markovChainLaw_id_ne_eq_zero a.1 n)
  let a0 : K := ⟨0, by simp [K]⟩
  have : IsMarkovKernel (κ.firstReturnKernel K.toFinite.countable) :=
    isMarkovKernel_firstReturnKernel κ K.toFinite.countable fun a ha ↦ by
      filter_upwards [ae_iff.mpr (markovChainLaw_id_ne_eq_zero a 1)] with ω hω1
      exact ne_top_of_le_ne_top WithTop.coe_ne_top (hittingAfter_le_of_mem (le_refl 1) (hω1 ▸ ha))
  have hK_off {b : K} (hab : b ≠ a0) : κ.firstReturnKernel K.toFinite.countable a0 {b} = 0 := by
    rw [firstReturnKernel_apply_singleton,
      firstReturnMeasure_apply κ K a0.1 (measurableSet_singleton b.1)]
    exact tsum_eq_zero_iff.mpr fun n ↦ measure_mono_null (t := {ω | ¬ ω (n + 1) = a0.1})
      (fun _ hω h1 ↦ hab (Subtype.ext (hω.2.symm.trans h1)))
      (markovChainLaw_id_ne_eq_zero a0.1 (n + 1))
  have hK_a0 : κ.firstReturnKernel K.toFinite.countable a0 = Measure.dirac a0 := by
    have : Fintype K := Fintype.ofFinite K; refine Measure.ext_of_singleton fun b ↦ ?_
    by_cases hab : b = a0
    · subst hab; have hsum : ∑ c : K, κ.firstReturnKernel K.toFinite.countable a0 {c} = 1 := by
        rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
      rw [Finset.sum_eq_single a0 (fun c _ hc ↦ hK_off hc) (by simp)] at hsum; simp [hsum]
    · simp [hK_off hab, measurableSet_singleton b, Ne.symm hab]
  have hdirac_inv : (κ.firstReturnKernel K.toFinite.countable).Invariant (Measure.dirac a0) := by
    rw [Invariant, Measure.dirac_bind (Kernel.measurable _), hK_a0]
  have hdirac_ne : Measure.dirac a0 ≠ censoredProbMeasure π K := fun hEq ↦ by
    have hval := congrArg (fun m : Measure K ↦ m {a0}) hEq
    rw [Measure.dirac_apply' _ (measurableSet_singleton a0), Set.indicator_of_mem rfl,
      Pi.one_apply, censoredProbMeasure_apply_singleton π K.toFinite.countable a0,
      uniformOn_finThree_pair, hπ_sing 0, inv_two_thirds_mul_one_third, one_div] at hval
    have hinv := congrArg Inv.inv hval; norm_num at hinv
  have : IsProbabilityMeasure (censoredProbMeasure π K) :=
    isProbabilityMeasure_censoredProbMeasure K.toFinite.countable
      (by rw [uniformOn_finThree_pair]; norm_num) (measure_ne_top π K)
  have htsum_one : ∑' a : K, (censoredProbMeasure π K) {a} * κ.meanSetReturnTime K a.1 = 1 := by
    simp_rw [hret_one, mul_one]; have : Fintype K := Fintype.ofFinite K
    rw [tsum_fintype (L := .unconditional _), sum_measure_singleton, Finset.coe_univ, measure_univ]
  refine ⟨inferInstance, inferInstance, Measure.id_comp,
    uniformOn_finThree_pair ▸ ENNReal.div_lt_of_lt_mul (by norm_num), hnot_irr,
    ⟨Measure.dirac a0, inferInstance, hdirac_inv, hdirac_ne⟩, ?_, ?_⟩
  · rw [htsum_one, uniformOn_finThree_pair,
      ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    exact ne_of_lt ((ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num))
      (Or.inl (by norm_num))).mpr (by norm_num))
  · change π {2} ≠ (∑' a : K, (censoredProbMeasure π K) {a} * κ.excursionSetMeasure K a.1 {2}) / _
    rw [show (∑' a : K, (censoredProbMeasure π K) {a} * κ.excursionSetMeasure K a.1 {2}) = 0
      by simp [hexc_two], ENNReal.zero_div, hπ_sing 2, one_div]
    exact ENNReal.inv_ne_zero.mpr (by norm_num)
end Witnesses
end ProbabilityTheory.Kernel
