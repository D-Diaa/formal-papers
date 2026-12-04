module

public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Worst-Case Event Probabilities under 1-Wasserstein Ambiguity Balls

Metric expansion of measurable events and worst-case probability bounds over 1-Wasserstein
ambiguity balls via optimal-transport couplings and Markov's inequality.

## Main declarations

- `ChanceConstrained.metricExpansion`: closed `R`-neighborhood
  `{x : Ξ | ∃ y ∈ E, dist x y ≤ R}` of a set `E : Set Ξ` in a pseudo-metric space.
- `ChanceConstrained.measureReal_le_metricExpansion_add_div`: for any probability measure `Q` in
  `ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ P r` and any radius `R > 0`,
  `Q.real E ≤ P.real (metricExpansion E R) + r / R`.
- `ChanceConstrained.sSup_measureReal_le_metricExpansion_add_div`: supremum of `Q.real E` over
  the 1-Wasserstein ambiguity ball `ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ P r`.
- `ChanceConstrained.measureReal_le_metricExpansion_of_mem_zero`: base-case bound at radius `r = 0`.
- `ChanceConstrained.dirac_worstCase_sharpness`: sharpness witness on `ℝ` realizing equality at
  `r = R`.
-/

@[expose] public section

namespace ChanceConstrained

open MeasureTheory Set
open scoped ENNReal

/-! ### Metric expansion of events -/

section MetricExpansion

variable {Ξ : Type*} [PseudoMetricSpace Ξ]

/-- The closed metric `R`-expansion `{x : Ξ | ∃ y ∈ E, dist x y ≤ R}` of a set `E : Set Ξ`. -/
def metricExpansion (E : Set Ξ) (R : ℝ) : Set Ξ :=
  {x : Ξ | ∃ y ∈ E, dist x y ≤ R}

/-- Definitional unfolding of `ChanceConstrained.metricExpansion`. -/
theorem metricExpansion_def (E : Set Ξ) (R : ℝ) :
    metricExpansion E R = {x : Ξ | ∃ y ∈ E, dist x y ≤ R} :=
  rfl

/-- Membership characterization for `ChanceConstrained.metricExpansion`. -/
@[simp, grind =]
theorem mem_metricExpansion_iff {E : Set Ξ} {R : ℝ} {x : Ξ} :
    x ∈ metricExpansion E R ↔ ∃ y ∈ E, dist x y ≤ R :=
  Iff.rfl

/-- The metric expansion of the empty set is empty. -/
@[simp]
theorem metricExpansion_empty (R : ℝ) : metricExpansion (∅ : Set Ξ) R = ∅ := by
  ext x
  simp

/-- Every set is contained in its closed `R`-expansion when `0 ≤ R`. -/
theorem subset_metricExpansion {E : Set Ξ} {R : ℝ} (hR : 0 ≤ R) :
    E ⊆ metricExpansion E R :=
  fun x hx ↦ ⟨x, hx, by simpa using hR⟩

/-- Monotonicity of `ChanceConstrained.metricExpansion` in the base set. -/
theorem metricExpansion_mono_set {E₁ E₂ : Set Ξ} (hE : E₁ ⊆ E₂) (R : ℝ) :
    metricExpansion E₁ R ⊆ metricExpansion E₂ R :=
  fun _ ⟨y, hy, hdist⟩ ↦ ⟨y, hE hy, hdist⟩

/-- Monotonicity of `ChanceConstrained.metricExpansion` in the expansion radius. -/
theorem metricExpansion_mono_radius (E : Set Ξ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    metricExpansion E R₁ ⊆ metricExpansion E R₂ :=
  fun _ ⟨y, hy, hdist⟩ ↦ ⟨y, hy, hdist.trans hR⟩

private lemma coupling_prod_subset_bad_union_expansion
    (E : Set Ξ) (R : ℝ) :
    E ×ˢ (univ : Set Ξ) ⊆
      {z : Ξ × Ξ | ENNReal.ofReal R ≤ edist z.1 z.2} ∪
        ((univ : Set Ξ) ×ˢ metricExpansion E R) := by
  rintro ⟨x, y⟩ ⟨hx, -⟩
  by_cases hdist : ENNReal.ofReal R ≤ edist x y
  · exact Or.inl hdist
  · refine Or.inr ⟨trivial, x, hx, ?_⟩
    have hlt : edist x y < ENNReal.ofReal R := lt_of_not_ge hdist
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg, dist_comm] at hlt
    exact hlt.le

end MetricExpansion

/-! ### Worst-case probability bounds under 1-Wasserstein ambiguity balls -/

section WassersteinDeviation

variable {Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]

private lemma coupling_measure_le_expansion_add_div
    {P Q : Measure Ξ} {π : Measure (Ξ × Ξ)} (hπ : TauCeti.IsCoupling π Q P)
    {E : Set Ξ} (hE : MeasurableSet E) {R : ℝ} (hR : 0 < R)
    (hER : MeasurableSet (metricExpansion E R))
    {c : ℝ}
    (hcost : eLpNorm (fun z : Ξ × Ξ ↦ edist z.1 z.2) 1 π ≤ ENNReal.ofReal c) :
    Q E ≤ P (metricExpansion E R) + ENNReal.ofReal (c / R) := by
  have hsub := coupling_prod_subset_bad_union_expansion E R
  have hmeas :
      Q E ≤ π {z : Ξ × Ξ | ENNReal.ofReal R ≤ edist z.1 z.2} + P (metricExpansion E R) := by
    rw [← hπ.measure_prod_univ hE, ← hπ.measure_univ_prod hER]
    exact (measure_mono hsub).trans (measure_union_le _ _)
  have hmarkov :
      ENNReal.ofReal R * π {z : Ξ × Ξ | ENNReal.ofReal R ≤ edist z.1 z.2} ≤ ENNReal.ofReal c := by
    have h1 := mul_meas_ge_le_pow_eLpNorm' (μ := π)
      (f := fun z : Ξ × Ξ ↦ edist z.1 z.2) (p := (1 : ℝ≥0∞))
      (by simp) (by simp) (ε := ENNReal.ofReal R)
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at h1
    exact h1.trans hcost
  have hbad : π {z : Ξ × Ξ | ENNReal.ofReal R ≤ edist z.1 z.2} ≤ ENNReal.ofReal (c / R) := by
    have hRne : ENNReal.ofReal R ≠ 0 := (ENNReal.ofReal_pos.mpr hR).ne'
    have hRtop : ENNReal.ofReal R ≠ ∞ := ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_div_of_pos hR, ENNReal.le_div_iff_mul_le (Or.inl hRne) (Or.inl hRtop),
      mul_comm]
    exact hmarkov
  exact hmeas.trans (by rw [add_comm]; exact add_le_add_right hbad _)

/-- **1-Wasserstein deviation bound for event probabilities**: if `Q` lies in the
1-Wasserstein ambiguity ball `ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ P r`
with `0 ≤ r` and `0 < R`, then for every measurable event `E` with measurable closed
`R`-expansion, `Q.real E ≤ P.real (metricExpansion E R) + r / R`. -/
theorem measureReal_le_metricExpansion_add_div
    {P Q : Measure Ξ} [IsProbabilityMeasure P]
    {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R)
    (hQ : Q ∈ wassersteinAmbiguityBall 1 Set.univ P r)
    {E : Set Ξ} (hE : MeasurableSet E)
    (hER : MeasurableSet (metricExpansion E R)) :
    Q.real E ≤ P.real (metricExpansion E R) + r / R := by
  have hwass : TauCeti.wassersteinEDist 1 Q P ≤ ENNReal.ofReal r :=
    (mem_wassersteinAmbiguityBall_iff.mp hQ).2.2
  have henn : Q E ≤ P (metricExpansion E R) + ENNReal.ofReal (r / R) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt : TauCeti.wassersteinEDist 1 Q P < ENNReal.ofReal (r + (ε : ℝ) * R) := by
      refine lt_of_le_of_lt hwass ?_
      rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      have : 0 < (ε : ℝ) * R := mul_pos (NNReal.coe_pos.mpr hε) hR
      linarith
    obtain ⟨π, hπ, hcost⟩ := TauCeti.wassersteinEDist_lt_iff.mp hlt
    have hstep := coupling_measure_le_expansion_add_div hπ hE hR hER hcost.le
    have hdiv : (r + (ε : ℝ) * R) / R = r / R + (ε : ℝ) := by
      rw [add_div, mul_div_cancel_right₀ _ hR.ne']
    rw [hdiv, ENNReal.ofReal_add (div_nonneg hr hR.le) (NNReal.coe_nonneg ε),
      ENNReal.ofReal_coe_nnreal] at hstep
    simpa [add_assoc] using hstep
  have hfin1 : P (metricExpansion E R) ≠ ∞ := measure_ne_top P _
  have hfin2 : ENNReal.ofReal (r / R) ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) henn
  rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_ofReal (div_nonneg hr hR.le)] at htoReal
  simpa [Measure.real] using htoReal

/-- **Worst-case 1-Wasserstein event probability bound**: the supremum of `Q.real E` over all
probability measures `Q` in `ChanceConstrained.wassersteinAmbiguityBall 1 Set.univ P r` is at most
`P.real (metricExpansion E R) + r / R`. -/
theorem sSup_measureReal_le_metricExpansion_add_div
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R)
    {E : Set Ξ} (hE : MeasurableSet E)
    (hER : MeasurableSet (metricExpansion E R)) :
    sSup ((fun Q : Measure Ξ ↦ Q.real E) '' wassersteinAmbiguityBall 1 Set.univ P r) ≤
      P.real (metricExpansion E R) + r / R := by
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨Q, hQ, rfl⟩
  exact measureReal_le_metricExpansion_add_div hr hR hQ hE hER

/-- Base-case specialization at Wasserstein radius `r = 0`: any `Q` in the zero-radius
1-Wasserstein ball satisfies `Q.real E ≤ P.real (metricExpansion E R)` for every `R > 0`. -/
theorem measureReal_le_metricExpansion_of_mem_zero
    {P Q : Measure Ξ} [IsProbabilityMeasure P]
    {R : ℝ} (hR : 0 < R)
    (hQ : Q ∈ wassersteinAmbiguityBall 1 Set.univ P 0)
    {E : Set Ξ} (hE : MeasurableSet E)
    (hER : MeasurableSet (metricExpansion E R)) :
    Q.real E ≤ P.real (metricExpansion E R) := by
  have h := measureReal_le_metricExpansion_add_div le_rfl hR hQ hE hER
  simpa using h

/-- **Sharpness witness on `ℝ`**: for `P = Measure.dirac 0`, `Q = Measure.dirac 2`, event
`E = {2}`, expansion radius `R = 1`, and Wasserstein radius `r = 2`, we have
`Q ∈ wassersteinAmbiguityBall 1 Set.univ P 2`, `Q.real E = 1`, and
`P.real (metricExpansion E 1) = 0`, showing the `r / R` penalty is tight when `r > R`. -/
theorem dirac_worstCase_sharpness :
    (Measure.dirac (2 : ℝ)) ∈
        wassersteinAmbiguityBall 1 (Set.univ : Set ℝ) (Measure.dirac (0 : ℝ)) 2 ∧
      (Measure.dirac (2 : ℝ)).real ({(2 : ℝ)} : Set ℝ) = 1 ∧
      (Measure.dirac (0 : ℝ)).real (metricExpansion ({(2 : ℝ)} : Set ℝ) 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_wassersteinAmbiguityBall_iff]
    refine ⟨inferInstance, by simp, ?_⟩
    rw [TauCeti.wassersteinEDist_dirac_dirac (p := (1 : ℝ≥0∞)) one_ne_zero]
    rw [edist_dist, Real.dist_eq]
    norm_num
  · simp [Measure.real]
  · have hnot : (0 : ℝ) ∉ metricExpansion ({(2 : ℝ)} : Set ℝ) 1 := by
      simp only [mem_metricExpansion_iff, mem_singleton_iff, exists_eq_left, Real.dist_eq]
      norm_num
    simp [Measure.real, hnot]

end WassersteinDeviation

end ChanceConstrained
