module

public import PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitz
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Open Half-Ray Uniform Discrepancy and Dvoretzky–Kiefer–Wolfowitz Concentration

Defines the Borel class `ProbabilityTheory.openHalfRays` of open half-rays on `ℝ` (together with
`∅` and `Set.univ`), proves that the uniform empirical/population discrepancy over `openHalfRays`
equals `kolmogorovSmirnovDist` for arbitrary Borel probability measures on `ℝ`, and derives the
high-probability Dvoretzky–Kiefer–Wolfowitz open half-ray concentration corollary
`ProbabilityTheory.measureReal_sSup_openHalfRays_empiricalMeasure_le_ge` from
`ProbabilityTheory.measureReal_pi_kolmogorovSmirnovDist_gt_le`
(`PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitz`).

## Main declarations

- `ProbabilityTheory.openHalfRays`: `{∅, Set.univ} ∪ {(-∞, t) : t ∈ ℝ} ∪ {(t, ∞) : t ∈ ℝ}`.
- `ProbabilityTheory.openHalfRays_def`, `ProbabilityTheory.mem_openHalfRays_iff`:
  unfolding and membership characterization of `openHalfRays`.
- `ProbabilityTheory.measurableSet_of_mem_openHalfRays`: Borel measurability of every member of
  `openHalfRays`.
- `ProbabilityTheory.sSup_openHalfRays_eq_kolmogorovSmirnovDist`: equality between the uniform
  discrepancy over `openHalfRays` and `kolmogorovSmirnovDist P Q` for any Borel probability
  measures `P, Q` on `ℝ`.
- `ProbabilityTheory.measureReal_sSup_openHalfRays_empiricalMeasure_le_ge`: high-probability
  `1 - δ` uniform concentration over `openHalfRays` proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Open Half-Ray Class and Exact Kolmogorov–Smirnov Equivalence -/

section OpenHalfRays

/-- The class of open half-rays (together with `∅` and `univ`) on `ℝ`:
`{∅, ℝ} ∪ {(-∞, t) : t ∈ ℝ} ∪ {(t, ∞) : t ∈ ℝ}`. -/
def openHalfRays : Set (Set ℝ) :=
  {∅, Set.univ} ∪ Set.range Set.Iio ∪ Set.range Set.Ioi

/-- Unfolding identity for `openHalfRays`. -/
lemma openHalfRays_def :
    openHalfRays = {∅, Set.univ} ∪ Set.range Set.Iio ∪ Set.range Set.Ioi := by
  rfl

/-- Membership characterization for `openHalfRays`. -/
lemma mem_openHalfRays_iff {S : Set ℝ} :
    S ∈ openHalfRays ↔
      S = ∅ ∨ S = Set.univ ∨ (∃ t : ℝ, S = Set.Iio t) ∨ ∃ t : ℝ, S = Set.Ioi t := by
  simp only [openHalfRays, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  tauto

/-- Every member of `openHalfRays` is Borel measurable on `ℝ`. -/
theorem measurableSet_of_mem_openHalfRays {S : Set ℝ} (hS : S ∈ openHalfRays) :
    MeasurableSet S := by
  rcases mem_openHalfRays_iff.mp hS with rfl | rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact MeasurableSet.empty
  · exact MeasurableSet.univ
  · exact measurableSet_Iio
  · exact measurableSet_Ioi

private lemma iUnion_Iic_sub_inv_eq_Iio (t : ℝ) :
    (⋃ k : ℕ, Set.Iic (t - 1 / ((k : ℝ) + 1))) = Set.Iio t := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]
  constructor
  · rintro ⟨k, hk⟩
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  · intro hxt
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (t - x))
    refine ⟨k, ?_⟩
    have hsub : 0 < t - x := sub_pos.mpr hxt
    have hk' : 1 / ((k : ℝ) + 1) < t - x := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (k : ℝ) * (t - x) := (div_lt_iff₀ hsub).mp hk
      linarith
    linarith

private lemma abs_measureReal_Iio_sub_le_kolmogorovSmirnovDist
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (t : ℝ) :
    |P.real (Set.Iio t) - Q.real (Set.Iio t)| ≤ kolmogorovSmirnovDist P Q := by
  set u : ℕ → ℝ := fun k ↦ t - 1 / ((k : ℝ) + 1)
  have hmono : Monotone fun k : ℕ ↦ Set.Iic (u k) := by
    intro i j hij x hx
    exact le_trans hx (sub_le_sub_left
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hij 1)) t)
  have hP_tend : Tendsto (fun k ↦ P (Set.Iic (u k))) atTop (𝓝 (P (Set.Iio t))) := by
    rw [← iUnion_Iic_sub_inv_eq_Iio t]
    exact tendsto_measure_iUnion_atTop hmono
  have hQ_tend : Tendsto (fun k ↦ Q (Set.Iic (u k))) atTop (𝓝 (Q (Set.Iio t))) := by
    rw [← iUnion_Iic_sub_inv_eq_Iio t]
    exact tendsto_measure_iUnion_atTop hmono
  have hP_real : Tendsto (fun k ↦ cdf P (u k)) atTop (𝓝 (P.real (Set.Iio t))) := by
    simp_rw [cdf_eq_real, measureReal_def]
    exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp hP_tend
  have hQ_real : Tendsto (fun k ↦ cdf Q (u k)) atTop (𝓝 (Q.real (Set.Iio t))) := by
    simp_rw [cdf_eq_real, measureReal_def]
    exact (ENNReal.continuousAt_toReal (measure_ne_top Q _)).tendsto.comp hQ_tend
  exact le_of_tendsto (hP_real.sub hQ_real).abs
    (Eventually.of_forall fun k ↦ abs_cdf_sub_le_kolmogorovSmirnovDist P Q (u k))

private lemma abs_measureReal_Ioi_sub_eq_abs_cdf_sub
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (t : ℝ) :
    |P.real (Set.Ioi t) - Q.real (Set.Ioi t)| = |cdf P t - cdf Q t| := by
  have hcompl : Set.Ioi t = (Set.Iic t)ᶜ := Set.compl_Iic.symm
  rw [hcompl, probReal_compl_eq_one_sub measurableSet_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, ← cdf_eq_real]
  rw [show (1 - cdf P t) - (1 - cdf Q t) = -(cdf P t - cdf Q t) by ring, abs_neg]

/-- For any two Borel probability measures `P` and `Q` on `ℝ` (continuous or atomic), the supremum
of `|P.real S - Q.real S|` over `S ∈ openHalfRays` equals `kolmogorovSmirnovDist P Q`. -/
theorem sSup_openHalfRays_eq_kolmogorovSmirnovDist
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    sSup ((fun S : Set ℝ ↦ |P.real S - Q.real S|) '' openHalfRays) =
      kolmogorovSmirnovDist P Q := by
  have hbdd : BddAbove ((fun S : Set ℝ ↦ |P.real S - Q.real S|) '' openHalfRays) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨S, _, rfl⟩
    have hP1 : P.real S ≤ 1 := (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ
    have hQ1 : Q.real S ≤ 1 := (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ
    exact abs_sub_le_iff.mpr
      ⟨by linarith [measureReal_nonneg (μ := Q) (s := S)],
       by linarith [measureReal_nonneg (μ := P) (s := S)]⟩
  have hne : ((fun S : Set ℝ ↦ |P.real S - Q.real S|) '' openHalfRays).Nonempty :=
    ⟨_, ⟨∅, mem_openHalfRays_iff.mpr (Or.inl rfl), rfl⟩⟩
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro _ ⟨S, hS, rfl⟩
    dsimp only
    rcases mem_openHalfRays_iff.mp hS with rfl | rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
    · simpa using kolmogorovSmirnovDist_nonneg P Q
    · simpa using kolmogorovSmirnovDist_nonneg P Q
    · exact abs_measureReal_Iio_sub_le_kolmogorovSmirnovDist P Q t
    · rw [abs_measureReal_Ioi_sub_eq_abs_cdf_sub]
      exact abs_cdf_sub_le_kolmogorovSmirnovDist P Q t
  · rw [kolmogorovSmirnovDist_le_iff]
    intro t
    rw [← abs_measureReal_Ioi_sub_eq_abs_cdf_sub]
    exact le_csSup hbdd
      ⟨Set.Ioi t, mem_openHalfRays_iff.mpr (Or.inr (Or.inr (Or.inr ⟨t, rfl⟩))), rfl⟩

end OpenHalfRays

/-! ### High-Probability Open Half-Ray Concentration via Massart–DKW -/

section OpenHalfRayDKW

/-- Open half-ray uniform concentration form of Massart's tight Dvoretzky–Kiefer–Wolfowitz
inequality: for any `δ ∈ (0, 1]`, with probability at least `1 - δ` under `Q^⊗κ`,
`sSup ((fun S ↦ |P̂_x.real S - Q.real S|) '' openHalfRays) ≤ √(log (2 / δ) / (2 * card κ))`. -/
theorem measureReal_sSup_openHalfRays_empiricalMeasure_le_ge
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤
      (Measure.pi fun _ : κ ↦ Q).real
        {x : κ → ℝ |
          sSup ((fun S : Set ℝ ↦
            |(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).real S - Q.real S|) ''
              openHalfRays) ≤
            Real.sqrt (Real.log (2 / δ) / (2 * (Fintype.card κ : ℝ)))} := by
  simp_rw [sSup_openHalfRays_eq_kolmogorovSmirnovDist]
  set ε : ℝ := Real.sqrt (Real.log (2 / δ) / (2 * (Fintype.card κ : ℝ)))
  have hcard_pos : (0 : ℝ) < Fintype.card κ := mod_cast Fintype.card_pos
  have hlog_nonneg : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hdiv_nonneg : 0 ≤ Real.log (2 / δ) / (2 * (Fintype.card κ : ℝ)) :=
    div_nonneg hlog_nonneg (by positivity)
  have hε_nonneg : 0 ≤ ε := Real.sqrt_nonneg _
  have hexp : 2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) = δ := by
    have hsq : ε ^ 2 = Real.log (2 / δ) / (2 * (Fintype.card κ : ℝ)) :=
      Real.sq_sqrt hdiv_nonneg
    have harg : -2 * (Fintype.card κ : ℝ) * ε ^ 2 = -Real.log (2 / δ) := by
      rw [hsq]
      field_simp [hcard_pos.ne']
    rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [hδ0.ne']
  have hmeas : MeasurableSet
      {x : κ → ℝ | kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q ≤ ε} :=
    measurableSet_le (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q)
      measurable_const
  have hcompl :
      ({x : κ → ℝ | kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q ≤ ε})ᶜ =
      {x : κ → ℝ | ε < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} := by
    ext x
    simp
  have htail := measureReal_pi_kolmogorovSmirnovDist_gt_le (κ := κ) Q hε_nonneg
  rw [hexp, ← hcompl, probReal_compl_eq_one_sub hmeas] at htail
  linarith

end OpenHalfRayDKW

end ProbabilityTheory
