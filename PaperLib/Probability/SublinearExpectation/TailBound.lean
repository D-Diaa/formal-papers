module

public import PaperLib.Probability.SublinearExpectation.Capacity
public import PaperLib.Probability.SublinearExpectation.Inequality

/-!
# Credal Continuity Dichotomy, Sublinear Tail Bounds, and First Borel–Cantelli Lemma

This module establishes the infinite-operation and tail-bound theory for Choquet–Peng credal upper
and lower probabilities (`upperProb`, `lowerProb`) and credal upper expectations
(`upperExpectation`) associated with nonempty families of probability measures
`𝓟 : Set (Measure Ω)`.

We prove:
1. **Countable subadditivity and the monotone continuity dichotomy**: unconditional countable
   subadditivity and upward continuity of `upperProb`, unconditional downward continuity of
   `lowerProb`, finite-credal continuity in both directions, and the escaping-Dirac counterexample
   (`natDiracCredal`) on `ℕ` refuting downward continuity of `upperProb` and upward continuity of
   `lowerProb` when `𝓟` is not tight.
2. **Sublinear Markov, Chebyshev, and Chernoff–Cramér tail bounds**: multiplicative and divided
   `L^p` Markov inequalities, shifted and uniform second-moment (`X^2`) Chebyshev inequalities, the
   infimum ambiguous-variance Chebyshev bound via `sublinearAmbiguousVar`, and the exponential
   Chernoff–Cramér bound.
3. **First Sublinear Borel–Cantelli Lemma**: summability `∑' n, upperProb 𝓟 (A n) < ∞` implies
   `upperProb 𝓟 (limsup A atTop) = 0` and `lowerProb 𝓟 (liminf Aᶜ atTop) = 1` without any
   compactness or tightness hypothesis on `𝓟`.

## Main declarations

* `ProbabilityTheory.upperProb_iUnion_le_tsum`,
  `ProbabilityTheory.tendsto_upperProb_iUnion_of_monotone`,
  `ProbabilityTheory.tendsto_lowerProb_iInter_of_antitone`,
  `ProbabilityTheory.tendsto_upperProb_iInter_of_antitone_of_finite`: countable subadditivity and
  monotone continuity of Peng capacities.
* `ProbabilityTheory.natDiracCredal`, `ProbabilityTheory.mem_natDiracCredal_iff`,
  `ProbabilityTheory.not_tendsto_upperProb_natDiracCredal_iInter`,
  `ProbabilityTheory.not_tendsto_lowerProb_natDiracCredal_iUnion`: escaping-Dirac counterexample on
  `ℕ`.
* `ProbabilityTheory.mul_upperProb_ge_le_upperExpectation_rpow`,
  `ProbabilityTheory.upperProb_ge_le_upperExpectation_rpow_div`,
  `ProbabilityTheory.upperProb_sub_ge_le_upperExpectation_sq_div`,
  `ProbabilityTheory.integrable_sub_const_sq_of_integrable_sq`,
  `ProbabilityTheory.bddAbove_image_integral_sub_const_sq`,
  `ProbabilityTheory.upperProb_sub_ge_le_upperExpectation_sq_div_of_sq`,
  `ProbabilityTheory.sInf_upperProb_sub_ge_le_sublinearAmbiguousVar_div`,
  `ProbabilityTheory.upperProb_ge_le_exp_mul_upperExpectation_exp`: sublinear Markov, Chebyshev,
  ambiguous-variance Chebyshev, and Chernoff–Cramér tail inequalities.
* `ProbabilityTheory.upperProb_limsup_eq_zero`, `ProbabilityTheory.upperProb_frequently_eq_zero`,
  `ProbabilityTheory.lowerProb_liminf_compl_eq_one`: First Sublinear Borel–Cantelli Lemma.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Countable subadditivity and monotone continuity dichotomy -/

section ContinuityDichotomy
variable {Ω : Type*} [MeasurableSpace Ω] {𝓟 : Set (Measure Ω)}

private lemma measureReal_iUnion_le_tsum_of_summable (P : Measure Ω) [IsFiniteMeasure P]
    {A : ℕ → Set Ω} (hsum : Summable (fun n : ℕ ↦ P.real (A n))) :
    P.real (⋃ n : ℕ, A n) ≤ ∑' n : ℕ, P.real (A n) := by
  have h1 : P (⋃ n : ℕ, A n) ≤ ∑' n : ℕ, P (A n) := measure_iUnion_le A
  have h2 : ∀ n : ℕ, P (A n) = ENNReal.ofReal (P.real (A n)) :=
    fun n ↦ (ofReal_measureReal (measure_ne_top P _)).symm
  have h3 : (∑' n : ℕ, P (A n)) = ENNReal.ofReal (∑' n : ℕ, P.real (A n)) := by
    simp_rw [h2]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum).symm
  rw [h3] at h1
  have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)] at h4

/-- If `∑' n, upperProb 𝓟 (A n)` is summable, then `∑' n, P.real (A n)` is summable (`P ∈ 𝓟`). -/
theorem summable_measureReal_of_summable_upperProb
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {A : ℕ → Set Ω}
    (hsum : Summable (fun n : ℕ ↦ upperProb 𝓟 (A n))) {P : Measure Ω} (hP : P ∈ 𝓟) :
    Summable (fun n : ℕ ↦ P.real (A n)) :=
  Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
    (fun n ↦ le_upperProb_of_mem hprob hP (A n)) hsum

/-- **Countable subadditivity of `upperProb`** for arbitrary `A : ℕ → Set Ω` under `Summable`. -/
theorem upperProb_iUnion_le_tsum (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {A : ℕ → Set Ω}
    (hsum : Summable (fun n : ℕ ↦ upperProb 𝓟 (A n))) :
    upperProb 𝓟 (⋃ n : ℕ, A n) ≤ ∑' n : ℕ, upperProb 𝓟 (A n) := by
  rw [upperProb_apply]; refine csSup_le (hne.image _) ?_
  rintro _ ⟨P, hP, rfl⟩; have := hprob P hP
  have hsumP := summable_measureReal_of_summable_upperProb hprob hsum hP
  exact (measureReal_iUnion_le_tsum_of_summable P hsumP).trans
    (Summable.tsum_le_tsum (fun n ↦ le_upperProb_of_mem hprob hP (A n)) hsumP hsum)

/-- **Upward supremum continuity of `upperProb`** along any monotone sequence `A : ℕ → Set Ω`. -/
theorem upperProb_iUnion_eq_sSup_of_monotone (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {A : ℕ → Set Ω} (hmono : Monotone A) :
    upperProb 𝓟 (⋃ n : ℕ, A n) = sSup (Set.range fun n : ℕ ↦ upperProb 𝓟 (A n)) := by
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ upperProb 𝓟 (A n)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact upperProb_le_one hne hprob (A n)⟩
  apply le_antisymm
  · rw [upperProb_apply]; refine csSup_le (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩; have := hprob P hP
    have ht : Filter.Tendsto (fun n : ℕ ↦ P.real (A n)) Filter.atTop
        (𝓝 (P.real (⋃ n : ℕ, A n))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
        (tendsto_measure_iUnion_atTop hmono)
    exact le_of_tendsto ht <| Filter.Eventually.of_forall fun n ↦
      (le_upperProb_of_mem hprob hP (A n)).trans (le_csSup hbdd ⟨n, rfl⟩)
  · refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨n, rfl⟩; exact upperProb_mono_set hne hprob (subset_iUnion A n)

/-- **Unconditional upward monotone continuity of `upperProb`** along `Monotone A`. -/
theorem tendsto_upperProb_iUnion_of_monotone (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {A : ℕ → Set Ω} (hmono : Monotone A) :
    Filter.Tendsto (fun n : ℕ ↦ upperProb 𝓟 (A n)) Filter.atTop
      (𝓝 (upperProb 𝓟 (⋃ n : ℕ, A n))) := by
  have hmonoProb : Monotone (fun n : ℕ ↦ upperProb 𝓟 (A n)) :=
    fun _ _ hmn ↦ upperProb_mono_set hne hprob (hmono hmn)
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ upperProb 𝓟 (A n)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact upperProb_le_one hne hprob (A n)⟩
  rw [upperProb_iUnion_eq_sSup_of_monotone hne hprob hmono, sSup_range]
  exact tendsto_atTop_ciSup hmonoProb hbdd

/-- **Downward infimum continuity of `lowerProb`** along measurable `Antitone B`. -/
theorem lowerProb_iInter_eq_sInf_of_antitone (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {B : ℕ → Set Ω}
    (hB : ∀ n : ℕ, MeasurableSet (B n)) (hanti : Antitone B) :
    lowerProb 𝓟 (⋂ n : ℕ, B n) = sInf (Set.range fun n : ℕ ↦ lowerProb 𝓟 (B n)) := by
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ lowerProb 𝓟 (B n)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact lowerProb_nonneg 𝓟 (B n)⟩
  apply le_antisymm
  · refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨n, rfl⟩; exact lowerProb_mono_set hne hprob (iInter_subset B n)
  · rw [lowerProb_apply]; refine le_csInf (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩; have := hprob P hP
    have ht : Filter.Tendsto (fun n : ℕ ↦ P.real (B n)) Filter.atTop
        (𝓝 (P.real (⋂ n : ℕ, B n))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
        (tendsto_measure_iInter_atTop (fun n ↦ (hB n).nullMeasurableSet) hanti
          ⟨0, measure_ne_top P _⟩)
    exact ge_of_tendsto ht <| Filter.Eventually.of_forall fun n ↦
      (csInf_le hbdd ⟨n, rfl⟩).trans (lowerProb_le_of_mem hP (B n))

/-- **Unconditional downward monotone continuity of `lowerProb`** along measurable `Antitone B`. -/
theorem tendsto_lowerProb_iInter_of_antitone (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {B : ℕ → Set Ω}
    (hB : ∀ n : ℕ, MeasurableSet (B n)) (hanti : Antitone B) :
    Filter.Tendsto (fun n : ℕ ↦ lowerProb 𝓟 (B n)) Filter.atTop
      (𝓝 (lowerProb 𝓟 (⋂ n : ℕ, B n))) := by
  have hmono : Monotone (fun n : ℕ ↦ (B n)ᶜ) := fun _ _ hmn ↦ compl_subset_compl.mpr (hanti hmn)
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_upperProb_iUnion_of_monotone hne hprob hmono)
  have hfun : (fun n : ℕ ↦ 1 - upperProb 𝓟 (B n)ᶜ) = fun n : ℕ ↦ lowerProb 𝓟 (B n) :=
    funext fun n ↦ (lowerProb_eq_one_sub_upperProb_compl hne hprob (hB n)).symm
  have hlim : 1 - upperProb 𝓟 (⋃ n : ℕ, (B n)ᶜ) = lowerProb 𝓟 (⋂ n : ℕ, B n) := by
    rw [← compl_iInter, ← lowerProb_eq_one_sub_upperProb_compl hne hprob
      (MeasurableSet.iInter hB)]
  rwa [hfun, hlim] at ht

/-- **Finite-credal downward continuity of `upperProb`** along measurable `Antitone B`. -/
theorem tendsto_upperProb_iInter_of_antitone_of_finite (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) (hfin : 𝓟.Finite) {B : ℕ → Set Ω}
    (hB : ∀ n : ℕ, MeasurableSet (B n)) (hanti : Antitone B) :
    Filter.Tendsto (fun n : ℕ ↦ upperProb 𝓟 (B n)) Filter.atTop
      (𝓝 (upperProb 𝓟 (⋂ n : ℕ, B n))) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hconv : ∀ P ∈ 𝓟, ∀ᶠ n in Filter.atTop,
      dist (P.real (B n)) (P.real (⋂ k : ℕ, B k)) < ε / 2 := by
    intro P hP; have := hprob P hP
    have ht : Filter.Tendsto (fun n : ℕ ↦ P.real (B n)) Filter.atTop
        (𝓝 (P.real (⋂ k : ℕ, B k))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
        (tendsto_measure_iInter_atTop (fun n ↦ (hB n).nullMeasurableSet) hanti
          ⟨0, measure_ne_top P _⟩)
    exact Metric.tendsto_nhds.mp ht (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Filter.eventually_all_finite hfin).mpr hconv)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq, abs_lt]
  constructor
  · have hle : upperProb 𝓟 (⋂ k : ℕ, B k) ≤ upperProb 𝓟 (B n) + ε / 2 := by
      rw [upperProb_apply]; refine csSup_le (hne.image _) ?_; rintro _ ⟨P, hP, rfl⟩; dsimp only
      have hd := abs_lt.mp (by simpa [Real.dist_eq] using hN n hn P hP)
      linarith [le_upperProb_of_mem hprob hP (B n)]
    linarith
  · have hle : upperProb 𝓟 (B n) ≤ upperProb 𝓟 (⋂ k : ℕ, B k) + ε / 2 := by
      rw [upperProb_apply]; refine csSup_le (hne.image _) ?_; rintro _ ⟨P, hP, rfl⟩; dsimp only
      have hd := abs_lt.mp (by simpa [Real.dist_eq] using hN n hn P hP)
      linarith [le_upperProb_of_mem hprob hP (⋂ k : ℕ, B k)]
    linarith

/-- **Finite-credal upward continuity of `lowerProb`** along measurable `Monotone A`. -/
theorem tendsto_lowerProb_iUnion_of_monotone_of_finite (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) (hfin : 𝓟.Finite) {A : ℕ → Set Ω}
    (hA : ∀ n : ℕ, MeasurableSet (A n)) (hmono : Monotone A) :
    Filter.Tendsto (fun n : ℕ ↦ lowerProb 𝓟 (A n)) Filter.atTop
      (𝓝 (lowerProb 𝓟 (⋃ n : ℕ, A n))) := by
  have hanti : Antitone (fun n : ℕ ↦ (A n)ᶜ) := fun _ _ hmn ↦ compl_subset_compl.mpr (hmono hmn)
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_upperProb_iInter_of_antitone_of_finite hne hprob hfin
      (fun n ↦ (hA n).compl) hanti)
  have hfun : (fun n : ℕ ↦ 1 - upperProb 𝓟 (A n)ᶜ) = fun n : ℕ ↦ lowerProb 𝓟 (A n) :=
    funext fun n ↦ (lowerProb_eq_one_sub_upperProb_compl hne hprob (hA n)).symm
  have hlim : 1 - upperProb 𝓟 (⋂ n : ℕ, (A n)ᶜ) = lowerProb 𝓟 (⋃ n : ℕ, A n) := by
    rw [← compl_iUnion, ← lowerProb_eq_one_sub_upperProb_compl hne hprob
      (MeasurableSet.iUnion hA)]
  rwa [hfun, hlim] at ht

end ContinuityDichotomy

/-! ### 2. Escaping-Dirac counterexample on `ℕ` refuting downward continuity of `upperProb` -/

section EscapingDiracCounterexample

/-- Countable credal set `{Measure.dirac k | k : ℕ}` of all Dirac point masses on `ℕ`. -/
noncomputable def natDiracCredal : Set (Measure ℕ) := Set.range Measure.dirac

/-- Definitional equation unfolding `natDiracCredal` as `Set.range Measure.dirac`. -/
theorem natDiracCredal_def : natDiracCredal = Set.range Measure.dirac := by rfl

/-- `P ∈ natDiracCredal` iff `Measure.dirac k = P` for some `k : ℕ`. -/
@[simp, grind =] theorem mem_natDiracCredal_iff {P : Measure ℕ} :
    P ∈ natDiracCredal ↔ ∃ k : ℕ, Measure.dirac k = P := by
  simp [natDiracCredal_def]

/-- `natDiracCredal` is nonempty. -/
theorem nonempty_natDiracCredal : natDiracCredal.Nonempty :=
  ⟨Measure.dirac 0, mem_natDiracCredal_iff.mpr ⟨0, rfl⟩⟩

/-- Every measure in `natDiracCredal` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_of_mem_natDiracCredal {P : Measure ℕ} (hP : P ∈ natDiracCredal) :
    IsProbabilityMeasure P := by
  obtain ⟨k, rfl⟩ := mem_natDiracCredal_iff.mp hP; infer_instance

/-- At the empty intersection `⋂ n : ℕ, Set.Ici n`, `upperProb natDiracCredal` vanishes. -/
theorem upperProb_natDiracCredal_iInter_Ici :
    upperProb natDiracCredal (⋂ n : ℕ, Set.Ici n) = 0 := by
  simp only [← compl_Iio, ← compl_iUnion, Set.iUnion_Iio, compl_univ, upperProb_empty]

/-- Every tail event `Set.Ici n` has upper probability `1` under `natDiracCredal`. -/
theorem upperProb_natDiracCredal_Ici (n : ℕ) :
    upperProb natDiracCredal (Set.Ici n) = 1 := by
  apply le_antisymm
    (upperProb_le_one nonempty_natDiracCredal
      (fun _ hP ↦ isProbabilityMeasure_of_mem_natDiracCredal hP) (Set.Ici n))
  have hge := le_upperProb_of_mem (𝓟 := natDiracCredal)
    (fun _ hP ↦ isProbabilityMeasure_of_mem_natDiracCredal hP)
    (P := Measure.dirac n) (mem_natDiracCredal_iff.mpr ⟨n, rfl⟩) (Set.Ici n)
  have h1 : (Measure.dirac n).real (Set.Ici n) = 1 := by simp [Measure.real]
  linarith

/-- **Escaping-Dirac failure of downward continuity** along `Set.Ici n` on `ℕ`. -/
theorem not_tendsto_upperProb_natDiracCredal_iInter :
    ¬ Filter.Tendsto (fun n : ℕ ↦ upperProb natDiracCredal (Set.Ici n)) Filter.atTop
        (𝓝 (upperProb natDiracCredal (⋂ n : ℕ, Set.Ici n))) := by
  simp only [upperProb_natDiracCredal_Ici, upperProb_natDiracCredal_iInter_Ici]
  intro ht; exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

/-- Dual failure for `lowerProb`: every initial segment `Set.Iio n` has lower probability `0`. -/
theorem lowerProb_natDiracCredal_Iio (n : ℕ) :
    lowerProb natDiracCredal (Set.Iio n) = 0 := by
  have hcompl : (Set.Iio n : Set ℕ)ᶜ = Set.Ici n := compl_Iio
  rw [lowerProb_eq_one_sub_upperProb_compl nonempty_natDiracCredal
    (fun _ hP ↦ isProbabilityMeasure_of_mem_natDiracCredal hP) trivial, hcompl,
    upperProb_natDiracCredal_Ici, sub_self]

/-- Since `⋃ n : ℕ, Set.Iio n = Set.univ`, `lowerProb natDiracCredal (⋃ n, Set.Iio n) = 1`. -/
theorem lowerProb_natDiracCredal_iUnion_Iio :
    lowerProb natDiracCredal (⋃ n : ℕ, Set.Iio n) = 1 := by
  rw [Set.iUnion_Iio]
  exact lowerProb_univ nonempty_natDiracCredal
    fun _ hP ↦ isProbabilityMeasure_of_mem_natDiracCredal hP

/-- Dual escaping-Dirac failure of upward continuity for `lowerProb natDiracCredal`. -/
theorem not_tendsto_lowerProb_natDiracCredal_iUnion :
    ¬ Filter.Tendsto (fun n : ℕ ↦ lowerProb natDiracCredal (Set.Iio n)) Filter.atTop
        (𝓝 (lowerProb natDiracCredal (⋃ n : ℕ, Set.Iio n))) := by
  simp only [lowerProb_natDiracCredal_Iio, lowerProb_natDiracCredal_iUnion_Iio]
  intro ht; exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)

end EscapingDiracCounterexample

/-! ### 3. Sublinear Markov, Chebyshev, Chernoff–Cramér, and First Borel–Cantelli -/

section TailBoundsAndBorelCantelli
variable {Ω : Type*} [MeasurableSpace Ω] {𝓟 : Set (Measure Ω)}

/-- Nonnegative first-moment sublinear Markov bound `a * upperProb 𝓟 {a ≤ X} ≤ upperExpectation`. -/
theorem mul_upperProb_ge_le_upperExpectation (hne : 𝓟.Nonempty)
    {X : Ω → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hXnonneg : ∀ ω, 0 ≤ X ω) (hXint : ∀ P ∈ 𝓟, Integrable X P)
    (hbdd : BddAbove ((fun P : Measure Ω ↦ ∫ ω, X ω ∂P) '' 𝓟)) :
    a * upperProb 𝓟 {ω | a ≤ X ω} ≤ upperExpectation 𝓟 X := by
  rcases ha.eq_or_lt with rfl | hapos
  · rw [zero_mul]; exact upperExpectation_nonneg hne hXnonneg hbdd
  · have hle : upperProb 𝓟 {ω | a ≤ X ω} ≤ upperExpectation 𝓟 X / a := by
      rw [upperProb_apply]; refine csSup_le (hne.image _) ?_; rintro _ ⟨P, hP, rfl⟩
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hXnonneg)
        (hXint P hP) a
      exact (le_div_iff₀' hapos).mpr (hmarkov.trans (le_upperExpectation_of_mem hbdd hP))
    exact (le_div_iff₀' hapos).mp hle

/-- **Sublinear `L^p` Markov inequality (multiplicative form)** for `0 ≤ a` and `0 < p`. -/
theorem mul_upperProb_ge_le_upperExpectation_rpow (hne : 𝓟.Nonempty)
    {X : Ω → ℝ} {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p)
    (hint : ∀ P ∈ 𝓟, Integrable (fun ω ↦ |X ω| ^ p) P)
    (hbdd : BddAbove ((fun P : Measure Ω ↦ ∫ ω, |X ω| ^ p ∂P) '' 𝓟)) :
    a ^ p * upperProb 𝓟 {ω | a ≤ |X ω|} ≤ upperExpectation 𝓟 (fun ω ↦ |X ω| ^ p) := by
  rcases ha.eq_or_lt with rfl | hapos
  · rw [Real.zero_rpow hp.ne', zero_mul]
    exact upperExpectation_nonneg hne (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hbdd
  · have hset : {ω | a ≤ |X ω|} = {ω | a ^ p ≤ |X ω| ^ p} := by
      ext ω; exact ⟨fun h ↦ Real.rpow_le_rpow ha h hp.le,
        fun h ↦ (Real.rpow_le_rpow_iff ha (abs_nonneg _) hp).mp h⟩
    rw [hset]
    exact mul_upperProb_ge_le_upperExpectation hne (Real.rpow_nonneg ha p)
      (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hint hbdd

/-- **Sublinear `L^p` Markov inequality (divided form)** for `0 < a` and `0 < p`. -/
theorem upperProb_ge_le_upperExpectation_rpow_div (hne : 𝓟.Nonempty)
    {X : Ω → ℝ} {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hint : ∀ P ∈ 𝓟, Integrable (fun ω ↦ |X ω| ^ p) P)
    (hbdd : BddAbove ((fun P : Measure Ω ↦ ∫ ω, |X ω| ^ p ∂P) '' 𝓟)) :
    upperProb 𝓟 {ω | a ≤ |X ω|} ≤ upperExpectation 𝓟 (fun ω ↦ |X ω| ^ p) / a ^ p :=
  (le_div_iff₀' (Real.rpow_pos_of_pos ha p)).mpr
    (mul_upperProb_ge_le_upperExpectation_rpow hne ha.le hp hint hbdd)

/-- **Sublinear Chebyshev inequality (multiplicative form)** for `0 ≤ a` and center `c : ℝ`. -/
theorem mul_upperProb_sub_ge_le_upperExpectation_sq (hne : 𝓟.Nonempty)
    {X : Ω → ℝ} {a : ℝ} (ha : 0 ≤ a) (c : ℝ)
    (hint : ∀ P ∈ 𝓟, Integrable (fun ω ↦ (X ω - c) ^ 2) P)
    (hbdd : BddAbove ((fun P : Measure Ω ↦ ∫ ω, (X ω - c) ^ 2 ∂P) '' 𝓟)) :
    a ^ 2 * upperProb 𝓟 {ω | a ≤ |X ω - c|} ≤ upperExpectation 𝓟 (fun ω ↦ (X ω - c) ^ 2) := by
  have hsq : (fun ω ↦ |X ω - c| ^ (2 : ℝ)) = fun ω ↦ (X ω - c) ^ 2 := by
    ext ω; rw [Real.rpow_two, sq_abs]
  have h := mul_upperProb_ge_le_upperExpectation_rpow hne (X := fun ω ↦ X ω - c) ha two_pos
    (by rwa [hsq]) (by rwa [hsq])
  rwa [Real.rpow_two, hsq] at h

/-- **Sublinear Chebyshev inequality (divided form)** for `0 < a` and center `c : ℝ`. -/
theorem upperProb_sub_ge_le_upperExpectation_sq_div (hne : 𝓟.Nonempty)
    {X : Ω → ℝ} {a : ℝ} (ha : 0 < a) (c : ℝ)
    (hint : ∀ P ∈ 𝓟, Integrable (fun ω ↦ (X ω - c) ^ 2) P)
    (hbdd : BddAbove ((fun P : Measure Ω ↦ ∫ ω, (X ω - c) ^ 2 ∂P) '' 𝓟)) :
    upperProb 𝓟 {ω | a ≤ |X ω - c|} ≤ upperExpectation 𝓟 (fun ω ↦ (X ω - c) ^ 2) / a ^ 2 :=
  (le_div_iff₀' (pow_pos ha 2)).mpr
    (mul_upperProb_sub_ge_le_upperExpectation_sq hne ha.le c hint hbdd)

/-- Shifted square integrability: if `X` is strongly measurable and `X ^ 2` is `P`-integrable across
a family of probability measures `𝓟`, then `(X - μ) ^ 2` is `P`-integrable for every `μ : ℝ` and
`P ∈ 𝓟` via `(x - μ) ^ 2 ≤ 2 * x ^ 2 + 2 * μ ^ 2`. -/
theorem integrable_sub_const_sq_of_integrable_sq (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hmeas : ∀ P ∈ 𝓟, AEStronglyMeasurable X P)
    (hint : ∀ P ∈ 𝓟, Integrable (fun ω ↦ X ω ^ 2) P) (μ : ℝ) {P : Measure Ω} (hP : P ∈ 𝓟) :
    Integrable (fun ω ↦ (X ω - μ) ^ 2) P := by
  have := hprob P hP
  have hdom : Integrable (fun ω ↦ 2 * X ω ^ 2 + 2 * μ ^ 2) P :=
    ((hint P hP).const_mul 2).add (integrable_const (2 * μ ^ 2))
  refine hdom.mono' (((hmeas P hP).sub aestronglyMeasurable_const).pow 2)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (X ω + μ)]

/-- Uniform upper boundedness of `{∫ (X - μ)^2 ∂P | P ∈ 𝓟}` from `{∫ X^2 ∂P | P ∈ 𝓟}` across a
family of probability measures `𝓟`. -/
theorem bddAbove_image_integral_sub_const_sq (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P)
    {X : Ω → ℝ} (hmeas : ∀ P ∈ 𝓟, AEStronglyMeasurable X P)
    (hint : ∀ P ∈ 𝓟, Integrable (fun ω ↦ X ω ^ 2) P)
    (hbdd : BddAbove ((fun P : Measure Ω ↦ ∫ ω, X ω ^ 2 ∂P) '' 𝓟)) (μ : ℝ) :
    BddAbove ((fun P : Measure Ω ↦ ∫ ω, (X ω - μ) ^ 2 ∂P) '' 𝓟) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨2 * M + 2 * μ ^ 2, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have := hprob P hP
  have hsub := integrable_sub_const_sq_of_integrable_sq hprob hmeas hint μ hP
  have hdom : Integrable (fun ω ↦ 2 * X ω ^ 2 + 2 * μ ^ 2) P :=
    ((hint P hP).const_mul 2).add (integrable_const (2 * μ ^ 2))
  have hle : ∫ ω, (X ω - μ) ^ 2 ∂P ≤ ∫ ω, (2 * X ω ^ 2 + 2 * μ ^ 2) ∂P :=
    integral_mono hsub hdom fun ω ↦ by nlinarith [sq_nonneg (X ω + μ)]
  have heval : ∫ ω, (2 * X ω ^ 2 + 2 * μ ^ 2) ∂P = 2 * (∫ ω, X ω ^ 2 ∂P) + 2 * μ ^ 2 := by
    rw [integral_add ((hint P hP).const_mul 2) (integrable_const _), integral_const_mul]
    simp [probReal_univ]
  linarith [hM ⟨P, hP, rfl⟩]

/-- **Uniform second-moment sublinear Chebyshev inequality**: if `X` is measurable across `𝓟` with
`X ^ 2` integrable and `upperExpectation 𝓟 (X ^ 2)` finite, then for every shift `μ : ℝ` and
`0 < a`, `upperProb 𝓟 {|X - μ| ≥ a} ≤ upperExpectation 𝓟 ((X - μ) ^ 2) / a ^ 2`. -/
theorem upperProb_sub_ge_le_upperExpectation_sq_div_of_sq (h𝓟_ne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hmeas : ∀ P ∈ 𝓟, AEStronglyMeasurable X P)
    (hint : ∀ P ∈ 𝓟, Integrable (fun ω ↦ X ω ^ 2) P)
    (hbdd : BddAbove ((fun P : Measure Ω ↦ ∫ ω, X ω ^ 2 ∂P) '' 𝓟)) (μ : ℝ) {a : ℝ} (ha : 0 < a) :
    upperProb 𝓟 {ω | a ≤ |X ω - μ|} ≤ upperExpectation 𝓟 (fun ω ↦ (X ω - μ) ^ 2) / a ^ 2 :=
  upperProb_sub_ge_le_upperExpectation_sq_div h𝓟_ne ha μ
    (fun _ hP ↦ integrable_sub_const_sq_of_integrable_sq hprob hmeas hint μ hP)
    (bddAbove_image_integral_sub_const_sq hprob hmeas hint hbdd μ)

/-- **Infimum ambiguous-variance sublinear Chebyshev inequality**: under uniform `X ^ 2`
integrability and boundedness across `𝓟`, for every `0 < a`,
`inf_{μ : ℝ} upperProb 𝓟 {|X - μ| ≥ a} ≤ sublinearAmbiguousVar (upperExpectation 𝓟) X / a ^ 2`. -/
theorem sInf_upperProb_sub_ge_le_sublinearAmbiguousVar_div (h𝓟_ne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hmeas : ∀ P ∈ 𝓟, AEStronglyMeasurable X P)
    (hint : ∀ P ∈ 𝓟, Integrable (fun ω ↦ X ω ^ 2) P)
    (hbdd : BddAbove ((fun P : Measure Ω ↦ ∫ ω, X ω ^ 2 ∂P) '' 𝓟)) {a : ℝ} (ha : 0 < a) :
    sInf (Set.range fun μ : ℝ ↦ upperProb 𝓟 {ω | a ≤ |X ω - μ|}) ≤
      sublinearAmbiguousVar (upperExpectation 𝓟) X / a ^ 2 := by
  have ha2 : 0 < a ^ 2 := pow_pos ha 2
  have hbelow : BddBelow (Set.range fun ν : ℝ ↦ upperProb 𝓟 {ω | a ≤ |X ω - ν|}) :=
    ⟨0, by rintro _ ⟨ν, rfl⟩; exact upperProb_nonneg h𝓟_ne hprob _⟩
  rw [le_div_iff₀ ha2, sublinearAmbiguousVar_apply]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨μ, rfl⟩; dsimp only
  rw [← le_div_iff₀ ha2]
  exact (csInf_le hbelow ⟨μ, rfl⟩).trans
    (upperProb_sub_ge_le_upperExpectation_sq_div_of_sq h𝓟_ne hprob hmeas hint hbdd μ ha)

/-- **Sublinear exponential Chernoff–Cramér tail bound** for `0 < t` and `a : ℝ`. -/
theorem upperProb_ge_le_exp_mul_upperExpectation_exp (hne : 𝓟.Nonempty)
    {X : Ω → ℝ} {t : ℝ} (ht : 0 < t) (a : ℝ)
    (hint : ∀ P ∈ 𝓟, Integrable (fun ω ↦ Real.exp (t * X ω)) P)
    (hbdd : BddAbove ((fun P : Measure Ω ↦ ∫ ω, Real.exp (t * X ω) ∂P) '' 𝓟)) :
    upperProb 𝓟 {ω | a ≤ X ω} ≤
      Real.exp (-t * a) * upperExpectation 𝓟 (fun ω ↦ Real.exp (t * X ω)) := by
  have hset : {ω | a ≤ X ω} = {ω | Real.exp (t * a) ≤ Real.exp (t * X ω)} := by
    ext ω; exact ⟨fun h ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht.le),
      fun h ↦ le_of_mul_le_mul_left (Real.exp_le_exp.mp h) ht⟩
  rw [hset]
  have hmarkov := mul_upperProb_ge_le_upperExpectation hne (Real.exp_pos (t * a)).le
    (fun ω ↦ (Real.exp_pos (t * X ω)).le) hint hbdd
  have hexp : Real.exp (-t * a) = (Real.exp (t * a))⁻¹ := by rw [neg_mul, Real.exp_neg]
  rw [hexp]; exact (le_inv_mul_iff₀ (Real.exp_pos (t * a))).mpr hmarkov

/-- **First Sublinear Borel–Cantelli Lemma** (`upperProb 𝓟 (limsup A atTop) = 0`). -/
theorem upperProb_limsup_eq_zero (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {A : ℕ → Set Ω}
    (hsum : Summable (fun n : ℕ ↦ upperProb 𝓟 (A n))) :
    upperProb 𝓟 (Filter.limsup A Filter.atTop) = 0 := by
  apply le_antisymm _ (upperProb_nonneg hne hprob _)
  have htail : ∀ N : ℕ,
      upperProb 𝓟 (Filter.limsup A Filter.atTop) ≤ ∑' k : ℕ, upperProb 𝓟 (A (k + N)) := by
    intro N
    have hsub : Filter.limsup A Filter.atTop ⊆ ⋃ k : ℕ, A (k + N) := fun ω hω ↦ by
      rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hω
      obtain ⟨n, hnN, hωn⟩ := hω N
      exact mem_iUnion.mpr ⟨n - N, by rwa [Nat.sub_add_cancel hnN]⟩
    exact (upperProb_mono_set hne hprob hsub).trans
      (upperProb_iUnion_le_tsum hne hprob ((summable_nat_add_iff N).mpr hsum))
  exact ge_of_tendsto (tendsto_sum_nat_add fun n : ℕ ↦ upperProb 𝓟 (A n))
    (Filter.Eventually.of_forall htail)

/-- **First Sublinear Borel–Cantelli Lemma (frequent-membership form)**. -/
theorem upperProb_frequently_eq_zero (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {A : ℕ → Set Ω}
    (hsum : Summable (fun n : ℕ ↦ upperProb 𝓟 (A n))) :
    upperProb 𝓟 {ω | ∃ᶠ n in Filter.atTop, ω ∈ A n} = 0 := by
  have heq : {ω | ∃ᶠ n in Filter.atTop, ω ∈ A n} = Filter.limsup A Filter.atTop := by
    ext ω; exact Filter.mem_limsup_iff_frequently_mem.symm
  rw [heq]; exact upperProb_limsup_eq_zero hne hprob hsum

/-- Complement lower-probability form of the First Sublinear Borel–Cantelli Lemma. -/
theorem lowerProb_compl_limsup_eq_one (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {A : ℕ → Set Ω}
    (hA : ∀ n : ℕ, MeasurableSet (A n))
    (hsum : Summable (fun n : ℕ ↦ upperProb 𝓟 (A n))) :
    lowerProb 𝓟 (Filter.limsup A Filter.atTop)ᶜ = 1 := by
  have hmeasLimsup : MeasurableSet (Filter.limsup A Filter.atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ hA n
  rw [lowerProb_eq_one_sub_upperProb_compl hne hprob hmeasLimsup.compl, compl_compl,
    upperProb_limsup_eq_zero hne hprob hsum, sub_zero]

/-- Liminf complement form of the First Sublinear Borel–Cantelli Lemma. -/
theorem lowerProb_liminf_compl_eq_one (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {A : ℕ → Set Ω}
    (hA : ∀ n : ℕ, MeasurableSet (A n))
    (hsum : Summable (fun n : ℕ ↦ upperProb 𝓟 (A n))) :
    lowerProb 𝓟 (Filter.liminf (fun n : ℕ ↦ (A n)ᶜ) Filter.atTop) = 1 := by
  have hcompl : Filter.liminf (fun n : ℕ ↦ (A n)ᶜ) Filter.atTop =
      (Filter.limsup A Filter.atTop)ᶜ := by
    ext ω; simp [Filter.mem_liminf_iff_eventually_mem, Filter.mem_limsup_iff_frequently_mem]
  rw [hcompl]; exact lowerProb_compl_limsup_eq_one hne hprob hA hsum

/-- Eventual non-membership form of the First Sublinear Borel–Cantelli Lemma. -/
theorem lowerProb_eventually_not_mem_eq_one (hne : 𝓟.Nonempty)
    (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {A : ℕ → Set Ω}
    (hA : ∀ n : ℕ, MeasurableSet (A n))
    (hsum : Summable (fun n : ℕ ↦ upperProb 𝓟 (A n))) :
    lowerProb 𝓟 {ω | ∀ᶠ n in Filter.atTop, ω ∉ A n} = 1 := by
  have heq : {ω | ∀ᶠ n in Filter.atTop, ω ∉ A n} = (Filter.limsup A Filter.atTop)ᶜ := by
    ext ω; simp [Filter.mem_limsup_iff_frequently_mem]
  rw [heq]; exact lowerProb_compl_limsup_eq_one hne hprob hA hsum

end TailBoundsAndBorelCantelli

end ProbabilityTheory
