module

public import PaperLib.MeasureTheory.Geometric.MeasureDimension
public import PaperLib.MeasureTheory.Geometric.OneLipschitzContent

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PaperLib.MeasureTheory.Geometric.EssentialDyadicCantor
import PaperLib.MeasureTheory.Geometric.EssentialDyadicContent
import PaperLib.MeasureTheory.Geometric.EssentialDyadicFrostman
import PaperLib.MeasureTheory.Geometric.GaugeHausdorff

/-!
# Essential Hausdorff Content and Mass Transference Principle for Finite Measures

This module defines the `s`-dimensional `μ`-essential Hausdorff content
$\mathcal{H}^{\mu, s}_\infty(A)$ of a subset `A` of an extended metric measurable space, proves a
general lower bound on `essentialHausdorffContent` from Frostman-type upper bounds on a measurable
subset of `A`, and proves Daviaud's dimensional mass transference principle for Borel probability
measures on finite-dimensional real normed spaces (`dimH_limsup_ge_of_essentialHausdorffContent`)
together with its power-radius corollary, base cases, and sharpness counterexamples, all under
standard Lean axioms.

## Main definitions

- `MeasureTheory.essentialHausdorffContent`, `MeasureTheory.essentialHausdorffContent_def`:
  infimum of `hausdorffContent s E` over all subsets `E ⊆ A` with `μ E = μ A`.

## Main results

- `MeasureTheory.essentialHausdorffContent_le_hausdorffContent`,
  `MeasureTheory.essentialHausdorffContent_empty`,
  `MeasureTheory.essentialHausdorffContent_eq_zero_of_measure_eq_zero`,
  `MeasureTheory.le_essentialHausdorffContent_iff`,
  `MeasureTheory.essentialHausdorffContent_lt_iff`,
  `MeasureTheory.essentialHausdorffContent_mono_of_measurable_measure_eq`,
  `MeasureTheory.le_essentialHausdorffContent_of_subset_bound`: API and Frostman-subset lower
  bounds under standard Lean axioms.
- `MeasureTheory.dimH_limsup_ge_of_essentialHausdorffContent`: dimensional mass transference
  principle for Borel probability measures on finite-dimensional real normed spaces (Daviaud,
  *Adv. Math.* 474 (2025), 110304, Theorem 2.2), proved under standard Lean axioms.
- `MeasureTheory.dimH_limsup_rpow_ge_of_essentialHausdorffContent`: power-radius corollary under
  standard Lean axioms.
- `MeasureTheory.dimH_limsup_ge_of_essentialHausdorffContent_zero`,
  `MeasureTheory.dimH_limsup_half_ge_of_essentialHausdorffContent`,
  `MeasureTheory.exists_not_dimH_limsup_ge_without_full_measure`,
  `MeasureTheory.exists_not_dimH_limsup_ge_without_content_bound`: unconditional base cases and
  sharpness counterexamples.

## References

- É. Daviaud, *A dimensional mass transference principle for Borel probability measures and
  applications*, Advances in Mathematics **474** (2025), 110304, Theorem 2.2.
  DOI: `10.1016/j.aim.2025.110304`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics 44, Cambridge University Press, 1995.
  DOI: `10.1017/CBO9780511623813`.
-/

public section

open Filter Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace MeasureTheory

/-! ### Private Helpers -/

section PrivateHelpers

private lemma rpow_le_self_of_le_one {x p : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : x ≤ x ^ p := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [Real.zero_rpow hp0.ne']
  · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hp1

private lemma add_rpow_le_of_pos_le_one {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : (x + y) ^ p ≤ x ^ p + y ^ p := by
  by_cases hxy : x + y = 0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0, Real.zero_rpow hp0.ne']
  have hpos : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hxy)
  have h1 : x / (x + y) ≤ (x / (x + y)) ^ p :=
    rpow_le_self_of_le_one (div_nonneg hx hpos.le) (div_le_one_of_le₀ (by linarith) hpos.le)
      hp0 hp1
  have h2 : y / (x + y) ≤ (y / (x + y)) ^ p :=
    rpow_le_self_of_le_one (div_nonneg hy hpos.le) (div_le_one_of_le₀ (by linarith) hpos.le)
      hp0 hp1
  have hsum : 1 ≤ (x / (x + y)) ^ p + (y / (x + y)) ^ p := by
    calc (1 : ℝ) = x / (x + y) + y / (x + y) := by field_simp [hpos.ne']
      _ ≤ (x / (x + y)) ^ p + (y / (x + y)) ^ p := add_le_add h1 h2
  rw [Real.div_rpow hx hpos.le, Real.div_rpow hy hpos.le, ← add_div] at hsum
  simpa using (le_div_iff₀ (Real.rpow_pos_of_pos hpos p)).mp hsum

private lemma ennreal_add_rpow_le_of_pos_le_one (a b : ℝ≥0∞) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) : (a + b) ^ p ≤ a ^ p + b ^ p := by
  by_cases ha : a = ⊤
  · subst ha; simp [hp0]
  by_cases hb : b = ⊤
  · subst hb; simp [hp0]
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_rpow_of_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hp0.le,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
    ← ENNReal.ofReal_add (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (add_rpow_le_of_pos_le_one ENNReal.toReal_nonneg ENNReal.toReal_nonneg hp0 hp1)

private lemma ennreal_sum_rpow_le_of_pos_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp0]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine (ennreal_add_rpow_le_of_pos_le_one (f a) (∑ i ∈ s, f i) hp0 hp1).trans ?_
    gcongr

private lemma ennreal_tsum_rpow_le_of_pos_le_one (f : ℕ → ℝ≥0∞) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) : (∑' n, f n) ^ p ≤ ∑' n, (f n) ^ p := by
  rw [tsum_eq_iSup_sum]
  have hmono : Monotone fun x : ℝ≥0∞ ↦ x ^ p := fun _ _ h ↦ ENNReal.rpow_le_rpow h hp0.le
  have hcont : Continuous (fun x : ℝ≥0∞ ↦ x ^ p) := ENNReal.continuous_rpow_const
  calc (⨆ s : Finset ℕ, ∑ n ∈ s, f n) ^ p
      = ⨆ s : Finset ℕ, (∑ n ∈ s, f n) ^ p :=
        hmono.map_iSup_of_continuousAt hcont.continuousAt (by simp [ENNReal.zero_rpow_of_pos hp0])
    _ ≤ ⨆ s : Finset ℕ, ∑ n ∈ s, (f n) ^ p :=
        iSup_mono fun s ↦ ennreal_sum_rpow_le_of_pos_le_one s f hp0 hp1
    _ = ∑' n, (f n) ^ p := (tsum_eq_iSup_sum).symm

end PrivateHelpers

/-! ### Essential Hausdorff Content Definition and Basic API -/

section EssentialContent

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X]

/-- The `s`-dimensional `μ`-essential Hausdorff content of a subset `A` of an extended metric
measurable space: the infimum of `hausdorffContent s E` over all subsets `E ⊆ A` satisfying
`μ E = μ A`. -/
@[expose] noncomputable def essentialHausdorffContent (μ : Measure X) (s : ℝ) (A : Set X) :
    ℝ≥0∞ :=
  ⨅ (E : Set X) (_ : E ⊆ A) (_ : μ E = μ A), hausdorffContent s E

/-- Definitional unfolding of `MeasureTheory.essentialHausdorffContent`. -/
theorem essentialHausdorffContent_def (μ : Measure X) (s : ℝ) (A : Set X) :
    essentialHausdorffContent μ s A =
      ⨅ (E : Set X) (_ : E ⊆ A) (_ : μ E = μ A), hausdorffContent s E :=
  rfl

/-- Characterization of lower bounds on `MeasureTheory.essentialHausdorffContent`. -/
theorem le_essentialHausdorffContent_iff {μ : Measure X} {s : ℝ} {A : Set X} {c : ℝ≥0∞} :
    c ≤ essentialHausdorffContent μ s A ↔
      ∀ E : Set X, E ⊆ A → μ E = μ A → c ≤ hausdorffContent s E := by
  simp only [essentialHausdorffContent_def, le_iInf_iff]

/-- Strict upper-bound characterization of `MeasureTheory.essentialHausdorffContent`. -/
theorem essentialHausdorffContent_lt_iff {μ : Measure X} {s : ℝ} {A : Set X} {c : ℝ≥0∞} :
    essentialHausdorffContent μ s A < c ↔
      ∃ E : Set X, E ⊆ A ∧ μ E = μ A ∧ hausdorffContent s E < c := by
  simp only [essentialHausdorffContent_def, iInf_lt_iff, exists_prop]

/-- The `μ`-essential Hausdorff content of `A` is bounded above by `hausdorffContent s A`. -/
theorem essentialHausdorffContent_le_hausdorffContent (μ : Measure X) (s : ℝ) (A : Set X) :
    essentialHausdorffContent μ s A ≤ hausdorffContent s A :=
  iInf₂_le_of_le A Subset.rfl (iInf_le_of_le rfl le_rfl)

/-- The essential Hausdorff content of the empty set is `0`. -/
@[simp]
theorem essentialHausdorffContent_empty (μ : Measure X) (s : ℝ) :
    essentialHausdorffContent μ s (∅ : Set X) = 0 :=
  nonpos_iff_eq_zero.mp <|
    (essentialHausdorffContent_le_hausdorffContent μ s ∅).trans_eq (hausdorffContent_empty s)

/-- Any `μ`-null set has zero `μ`-essential Hausdorff content. -/
theorem essentialHausdorffContent_eq_zero_of_measure_eq_zero {μ : Measure X} (s : ℝ)
    {A : Set X} (hA : μ A = 0) : essentialHausdorffContent μ s A = 0 :=
  nonpos_iff_eq_zero.mp <|
    iInf₂_le_of_le ∅ (empty_subset A) <|
      iInf_le_of_le (by simp [hA]) (hausdorffContent_empty s).le

end EssentialContent

/-! ### Monotonicity and Frostman-Subset Lower Bounds Under Standard Lean Axioms -/

section LowerBounds

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X]

/-- Any inclusion `A ⊆ B` with `A` measurable and `μ B ≠ ⊤` satisfying `μ A = μ B` increases
`essentialHausdorffContent`. -/
theorem essentialHausdorffContent_mono_of_measurable_measure_eq {μ : Measure X} (s : ℝ)
    {A B : Set X} (hAB : A ⊆ B) (hA : MeasurableSet A) (hB : μ B ≠ ⊤) (hμ : μ A = μ B) :
    essentialHausdorffContent μ s A ≤ essentialHausdorffContent μ s B := by
  refine le_iInf₂ fun E hEB ↦ le_iInf fun hμE ↦ ?_
  have hEA : μ (E ∩ A) = μ A := by
    have hsplitE := measure_inter_add_sdiff E (μ := μ) hA
    have hsplitB := measure_inter_add_sdiff B (μ := μ) hA
    have hBA_zero : μ (B \ A) = 0 := by
      have h1 : μ B = μ A + μ (B \ A) := by
        simpa [inter_eq_right.mpr hAB] using hsplitB.symm
      have hA_top : μ A ≠ ⊤ := hμ ▸ hB
      rw [← hμ] at h1
      by_contra hne
      exact (ENNReal.lt_add_right hA_top hne).ne h1
    have hEA_diff : μ (E \ A) = 0 :=
      measure_mono_null (sdiff_subset_sdiff_left hEB) hBA_zero
    rw [hEA_diff, add_zero] at hsplitE
    exact hsplitE.trans (hμE.trans hμ.symm)
  exact iInf₂_le_of_le (E ∩ A) inter_subset_right
    (iInf_le_of_le hEA (hausdorffContent_mono s inter_subset_left))

/-- **Frostman-subset lower bound for `essentialHausdorffContent`**: if `F` is measurable, `A` has
finite `μ`-measure, `0 < s ≤ t`, and every set `U` meeting `F` with
`ediam U ≤ ENNReal.ofReal R` satisfies `μ U ≤ ENNReal.ofReal C₁ * ediam U ^ t`, then
`min (ENNReal.ofReal R ^ s) ((μ (A ∩ F) / ENNReal.ofReal C₁) ^ (s / t)) ≤
  essentialHausdorffContent μ s A`. -/
theorem le_essentialHausdorffContent_of_subset_bound {μ : Measure X} {A F : Set X}
    (hF : MeasurableSet F) (hA_top : μ A ≠ ⊤) {s t R C₁ : ℝ}
    (hs : 0 < s) (hst : s ≤ t)
    (hbound : ∀ U : Set X, (U ∩ F).Nonempty → Metric.ediam U ≤ ENNReal.ofReal R →
      μ U ≤ ENNReal.ofReal C₁ * Metric.ediam U ^ t) :
    min (ENNReal.ofReal R ^ s) ((μ (A ∩ F) / ENNReal.ofReal C₁) ^ (s / t)) ≤
      essentialHausdorffContent μ s A := by
  have ht : 0 < t := hs.trans_le hst
  have hp0 : 0 < s / t := div_pos hs ht
  have hp1 : s / t ≤ 1 := (div_le_one ht).mpr hst
  refine le_essentialHausdorffContent_iff.mpr fun E hEA hμE ↦ ?_
  have hEF_eq : μ (E ∩ F) = μ (A ∩ F) := by
    have hsplitE := measure_inter_add_sdiff E (μ := μ) hF
    have hsplitA := measure_inter_add_sdiff A (μ := μ) hF
    have hle1 : μ (E ∩ F) ≤ μ (A ∩ F) := measure_mono (inter_subset_inter_left F hEA)
    have hle2 : μ (E \ F) ≤ μ (A \ F) := measure_mono (sdiff_subset_sdiff_left hEA)
    have hsum : μ (E ∩ F) + μ (E \ F) = μ (A ∩ F) + μ (A \ F) := by
      rw [hsplitE, hsplitA, hμE]
    have hfin : μ (A \ F) ≠ ⊤ := ne_top_of_le_ne_top hA_top (measure_mono sdiff_subset)
    have hfinE : μ (E \ F) ≠ ⊤ := ne_top_of_le_ne_top hfin hle2
    exact le_antisymm hle1 (by
      by_contra! hlt
      have hlt_sum : μ (E ∩ F) + μ (E \ F) < μ (A ∩ F) + μ (A \ F) :=
        ENNReal.add_lt_add_of_lt_of_le hfinE hlt hle2
      exact hlt_sum.ne hsum)
  rw [hausdorffContent_def]
  refine le_iInf₂ fun U hEU ↦ ?_
  by_cases hbig : ∃ n, (U n).Nonempty ∧ ENNReal.ofReal R < Metric.ediam (U n)
  · obtain ⟨n, hne, hgt⟩ := hbig
    refine (min_le_left _ _).trans ?_
    calc ENNReal.ofReal R ^ s
        ≤ Metric.ediam (U n) ^ s := ENNReal.rpow_le_rpow hgt.le hs.le
      _ = ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ s := by simp [hne]
      _ ≤ ∑' k, ⨆ _ : (U k).Nonempty, Metric.ediam (U k) ^ s :=
          le_tsum (fun k ↦ ⨆ _ : (U k).Nonempty, Metric.ediam (U k) ^ s) n
  push Not at hbig
  refine (min_le_right _ _).trans ?_
  have hcov_AF : μ (A ∩ F) ≤
      ENNReal.ofReal C₁ * ∑' n, ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ t := by
    calc μ (A ∩ F) = μ (E ∩ F) := hEF_eq.symm
      _ ≤ μ (⋃ n, U n ∩ F) := measure_mono (fun y ⟨hyE, hyF⟩ ↦ by
          obtain ⟨n, hn⟩ := mem_iUnion.mp (hEU hyE)
          exact mem_iUnion.mpr ⟨n, hn, hyF⟩)
      _ ≤ ∑' n, μ (U n ∩ F) := measure_iUnion_le _
      _ ≤ ∑' n, ENNReal.ofReal C₁ * ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ t := by
          refine tsum_le_tsum fun n ↦ ?_
          rcases (U n ∩ F).eq_empty_or_nonempty with hemp | hne_int
          · simp [hemp]
          · have hne : (U n).Nonempty := ⟨hne_int.some, hne_int.some_mem.1⟩
            have hle := (measure_mono (inter_subset_left (s := U n) (t := F))).trans
              (hbound (U n) hne_int (hbig n hne))
            simpa [hne] using hle
      _ = ENNReal.ofReal C₁ * ∑' n, ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ t :=
          ENNReal.tsum_mul_left
  have hdiv : μ (A ∩ F) / ENNReal.ofReal C₁ ≤
      ∑' n, ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ t :=
    ENNReal.div_le_of_le_mul' (by simpa [mul_comm] using hcov_AF)
  calc (μ (A ∩ F) / ENNReal.ofReal C₁) ^ (s / t)
      ≤ (∑' n, ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ t) ^ (s / t) :=
        ENNReal.rpow_le_rpow hdiv hp0.le
    _ ≤ ∑' n, (⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ t) ^ (s / t) :=
        ennreal_tsum_rpow_le_of_pos_le_one _ hp0 hp1
    _ = ∑' n, ⨆ _ : (U n).Nonempty, Metric.ediam (U n) ^ s := by
        refine tsum_congr fun n ↦ ?_
        by_cases hne : (U n).Nonempty
        · simp [hne, ← ENNReal.rpow_mul, mul_div_cancel₀ s ht.ne']
        · simp [hne, ENNReal.zero_rpow_of_pos hp0]

end LowerBounds

/-! ### Mass Transference Principle for Finite Measures -/

section MassTransference

private lemma hausdorffContent_ball_le {E : Type*} [MetricSpace E]
    {s R : ℝ} (hs : 0 < s) (hR : 0 < R) (x : E) :
    hausdorffContent s (Metric.ball x R) ≤ ENNReal.ofReal ((2 * R) ^ s) := by
  rw [hausdorffContent_def]
  let U : ℕ → Set E := fun n ↦ if n = 0 then Metric.ball x R else ∅
  have hcov : Metric.ball x R ⊆ ⋃ n, U n := fun y hy ↦ mem_iUnion.mpr ⟨0, by simpa [U] using hy⟩
  refine (iInf₂_le U hcov).trans ?_
  rw [tsum_eq_single 0 (fun n hn ↦ by simp [U, hn])]
  simp only [U, ↓reduceIte]
  have hdiam : Metric.ediam (Metric.ball x R) ≤ ENNReal.ofReal (2 * R) :=
    Metric.ediam_le_of_forall_dist_le fun a ha b hb ↦ by
      have := dist_triangle a x b; rw [dist_comm x b] at this
      linarith [Metric.mem_ball.mp ha, Metric.mem_ball.mp hb]
  exact iSup_le fun _ ↦ (ENNReal.rpow_le_rpow hdiam hs.le).trans_eq
    (ENNReal.ofReal_rpow_of_pos (by positivity))

/-- **Daviaud's Dimensional Mass Transference Principle for Borel Probability Measures**
(Daviaud, *Advances in Mathematics* 474 (2025), 110304, Theorem 2.2): on a finite-dimensional real
normed space `E`, if a Borel probability measure `μ` gives full measure `1` to the `limsup` of
half-balls `closedBall (x n) (r n / 2)` (`0 < r n → 0`), and `0 ≤ s` satisfies
`ENNReal.ofReal s < lowerMeasureHausdorffDim μ` together with the essential-content lower bound
`μ (closedBall (x n) (r n)) ≤ essentialHausdorffContent μ s (ball (x n) (R n))` for concentric
open balls `ball (x n) (R n) ⊆ closedBall (x n) (r n)` (`0 < R n ≤ r n`), then
`ENNReal.ofReal s ≤ dimH (limsup (fun n ↦ closedBall (x n) (R n)) atTop)`. -/
theorem dimH_limsup_ge_of_essentialHausdorffContent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    {x : ℕ → E} {r R : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_tend : Tendsto r atTop (𝓝 0))
    (hR_pos : ∀ n, 0 < R n) (hRr : ∀ n, R n ≤ r n)
    (hfull : μ (limsup (fun n ↦ Metric.closedBall (x n) (r n / 2)) atTop) = 1)
    {s : ℝ} (hs : 0 ≤ s) (hs_lt : ENNReal.ofReal s < lowerMeasureHausdorffDim μ)
    (hcont : ∀ n, μ (Metric.closedBall (x n) (r n)) ≤
      essentialHausdorffContent μ s (Metric.ball (x n) (R n))) :
    ENNReal.ofReal s ≤ dimH (limsup (fun n ↦ Metric.closedBall (x n) (R n)) atTop) := by
  classical
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  set d : ℕ := Module.finrank ℝ E
  have hd : 0 < d := by
    by_contra hd0; have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
    have hsub : Set.univ ⊆ ({(0 : E)} : Set E) := fun v _ ↦ mem_singleton_iff.mpr <|
      (Module.finBasis ℝ E).repr.injective (by ext i; exact Fin.elim0 (hd_eq ▸ i))
    have hdim0 : dimH (Set.univ : Set E) = 0 :=
      nonpos_iff_eq_zero.mp ((dimH_mono hsub).trans_eq (dimH_singleton 0))
    have hlow : lowerMeasureHausdorffDim μ ≤ 0 := hdim0 ▸
      iInf₂_le_of_le Set.univ MeasurableSet.univ (iInf_le_of_le (by simp) le_rfl)
    exact (hs_lt.trans_le hlow).not_ge zero_le
  have hn₀_ex : ∃ n₀ : ℕ, 0 < μ (Metric.closedBall (x n₀) (r n₀ / 2)) := by
    by_contra hall; push Not at hall
    have hsub : limsup (fun n ↦ Metric.closedBall (x n) (r n / 2)) atTop ⊆
        ⋃ n, Metric.closedBall (x n) (r n / 2) := fun z hz ↦ by
      rw [limsup_eq_iInf_iSup_of_nat] at hz
      obtain ⟨n, _, hzn⟩ := mem_iUnion₂.mp (mem_iInter.mp hz 0); exact mem_iUnion.mpr ⟨n, hzn⟩
    have h0 : μ (limsup (fun n ↦ Metric.closedBall (x n) (r n / 2)) atTop) = 0 :=
      nonpos_iff_eq_zero.mp <| (measure_mono hsub).trans <| (measure_iUnion_le _).trans <| by
        simp [fun n ↦ nonpos_iff_eq_zero.mp (hall n)]
    rw [hfull] at h0; exact one_ne_zero h0
  obtain ⟨n₀, hn₀_half⟩ := hn₀_ex
  have hn₀_pos : 0 < μ (Metric.closedBall (x n₀) (r n₀)) :=
    hn₀_half.trans_le (measure_mono (Metric.closedBall_subset_closedBall (by linarith [hr_pos n₀])))
  let Φ : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((Module.finBasis ℝ E).equivFun.trans
      (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  set L : ℝ := max 1 (max ‖(Φ : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖
    ‖(Φ.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖)
  have hL : 1 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  have hΦ_hi : ∀ v : E, ‖Φ v‖ ≤ L * ‖v‖ := fun v ↦
    (Φ.toContinuousLinearMap.le_opNorm v).trans <|
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg v)
  have hΦ_lo : ∀ v : E, L⁻¹ * ‖v‖ ≤ ‖Φ v‖ := fun v ↦
    (inv_mul_le_iff₀ hL_pos).mpr <| by
      simpa using (Φ.symm.toContinuousLinearMap.le_opNorm (Φ v)).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))
  set lam : ℝ := (1 / 8 : ℝ) / (L * R n₀)
  have hlam : 0 < lam := div_pos (by norm_num) (mul_pos hL_pos (hR_pos n₀))
  have hlam_L_Rn₀ : lam * L * R n₀ < 1 / 4 := by
    have : lam * L * R n₀ = 1 / 8 := by dsimp [lam]; field_simp [hL_pos.ne', (hR_pos n₀).ne']
    linarith
  let Ψ : E → EuclideanSpace ℝ (Fin d) :=
    fun v ↦ lam • Φ (v - x n₀) + WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  have hΨ_sub : ∀ u v : E, Ψ u - Ψ v = lam • Φ (u - v) := fun u v ↦ by
    dsimp [Ψ]; rw [add_sub_add_right_eq_sub, ← smul_sub, ← map_sub]; congr 2; abel
  have hlo : ∀ u v : E, lam * L⁻¹ * dist u v ≤ dist (Ψ u) (Ψ v) := fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, hΨ_sub, norm_smul, Real.norm_of_nonneg hlam.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hΦ_lo (u - v)) hlam.le
  have hhi : ∀ u v : E, dist (Ψ u) (Ψ v) ≤ lam * L * dist u v := fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, hΨ_sub, norm_smul, Real.norm_of_nonneg hlam.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hΦ_hi (u - v)) hlam.le
  have hΨ_meas : Measurable Ψ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨lam * L, mul_nonneg hlam.le hL_pos.le⟩)
      hhi).continuous.measurable
  have hn₀_sub : Metric.closedBall (x n₀) (R n₀) ⊆ Ψ ⁻¹' halfOpenUnitCube d := fun v hv i ↦ by
    have hnorm : ‖lam • Φ (v - x n₀)‖ ≤ 1 / 4 := by
      have h1 : ‖lam • Φ (v - x n₀)‖ = dist (Ψ v) (Ψ (x n₀)) := by rw [dist_eq_norm, hΨ_sub]
      rw [h1]
      exact ((hhi v (x n₀)).trans
        (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hv) (mul_pos hlam hL_pos).le)).trans
        hlam_L_Rn₀.le
    have hcoord : |(lam • Φ (v - x n₀)) i| ≤ 1 / 4 := by
      have hi : |(lam • Φ (v - x n₀)) i| ≤ ‖lam • Φ (v - x n₀)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (lam • Φ (v - x n₀)) i
      exact hi.trans hnorm
    have hval : Ψ v i = (lam • Φ (v - x n₀)) i + 1 / 2 := rfl
    rw [hval]; exact ⟨by linarith [(abs_le.mp hcoord).1], by linarith [(abs_le.mp hcoord).2]⟩
  have hR'_ex : ∀ n, ∃ ρ : ℝ, R n / 2 < ρ ∧ ρ < R n ∧
      (Metric.ball (x n) (R n) ⊆ Ψ ⁻¹' halfOpenUnitCube d →
        PaperLib.MeasureTheory.essentialDyadicContent μ Ψ s (Metric.closedBall (x n) ρ) =
          PaperLib.MeasureTheory.essentialDyadicContent μ Ψ s (Metric.ball (x n) ρ) ∧
        PaperLib.MeasureTheory.essentialDyadicContent μ Ψ s (Metric.ball (x n) (R n)) / 2 ≤
          PaperLib.MeasureTheory.essentialDyadicContent μ Ψ s (Metric.ball (x n) ρ)) := fun n ↦ by
    by_cases hsub : Metric.ball (x n) (R n) ⊆ Ψ ⁻¹' halfOpenUnitCube d
    · obtain ⟨ρ, hlo', hhi', _, heq, hhalf⟩ :=
        PaperLib.MeasureTheory.exists_boundary_null_shrunk_ball_essentialDyadicContent
          (μ := μ) hd hΨ_meas s (x n) (hR_pos n) hsub
      exact ⟨ρ, hlo', hhi', fun _ ↦ ⟨heq, hhalf⟩⟩
    · exact ⟨3 * R n / 4, by linarith [hR_pos n], by linarith [hR_pos n], fun h ↦ (hsub h).elim⟩
  choose R' hR'_lo hR'_hi hR'_spec using hR'_ex
  set a : ℝ := lam⁻¹ * L * Real.sqrt d
  have ha_pos : 0 < a := mul_pos (mul_pos (inv_pos.mpr hlam) hL_pos)
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
  set κ₀ : ℝ := (1 / 2 : ℝ) * a ^ (-s)
  have hκ₀ : 0 < κ₀ := mul_pos (by norm_num) (Real.rpow_pos_of_pos ha_pos (-s))
  have hcont_dyad : ∀ n, Metric.ball (x n) (R n) ⊆ Ψ ⁻¹' halfOpenUnitCube d →
      ENNReal.ofReal κ₀ * μ (Metric.closedBall (x n) (r n)) ≤
        PaperLib.MeasureTheory.essentialDyadicContent μ Ψ s (Metric.ball (x n) (R' n)) :=
    fun n hsub ↦ by
      have hcomp :=
        (PaperLib.MeasureTheory.essentialDyadicContent_comparable_essentialHausdorffContent
          (μ := μ) hd hlam hL hlo hhi hs_pos hsub).1
      have h2 : PaperLib.MeasureTheory.essentialDyadicContent μ Ψ s (Metric.ball (x n) (R n)) ≤
          2 * PaperLib.MeasureTheory.essentialDyadicContent μ Ψ s (Metric.ball (x n) (R' n)) :=
        (ENNReal.mul_div_cancel (by norm_num) (by norm_num)).symm.trans_le
          (mul_le_mul_right (hR'_spec n hsub).2 2)
      have hμ1 : μ (Metric.closedBall (x n) (r n)) ≤ 2 * ENNReal.ofReal a ^ s *
          PaperLib.MeasureTheory.essentialDyadicContent μ Ψ s (Metric.ball (x n) (R' n)) :=
        ((hcont n).trans <| hcomp.trans (mul_le_mul_right h2 _)).trans_eq (by ring)
      have hinv : ENNReal.ofReal κ₀ * (2 * ENNReal.ofReal a ^ s) = 1 := by
        rw [ENNReal.ofReal_rpow_of_pos ha_pos, ← ENNReal.ofReal_ofNat (n := 2),
          ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul hκ₀.le]
        have heq : κ₀ * (2 * a ^ s) = 1 := by
          dsimp [κ₀]; rw [show (1 / 2 : ℝ) * a ^ (-s) * (2 * a ^ s) = a ^ (-s) * a ^ s by ring,
            ← Real.rpow_add ha_pos, neg_add_cancel, Real.rpow_zero]
        rw [heq, ENNReal.ofReal_one]
      calc ENNReal.ofReal κ₀ * μ (Metric.closedBall (x n) (r n))
          ≤ ENNReal.ofReal κ₀ * (2 * ENNReal.ofReal a ^ s *
              PaperLib.MeasureTheory.essentialDyadicContent μ Ψ s (Metric.ball (x n) (R' n))) :=
            mul_le_mul_right hμ1 _
        _ = (ENNReal.ofReal κ₀ * (2 * ENNReal.ofReal a ^ s)) *
              PaperLib.MeasureTheory.essentialDyadicContent μ Ψ s (Metric.ball (x n) (R' n)) := by
            ring
        _ = _ := by rw [hinv, one_mul]
  have hμ_le : ∀ n, Metric.ball (x n) (R n) ⊆ Ψ ⁻¹' halfOpenUnitCube d →
      μ (Metric.closedBall (x n) (r n)) ≤ ENNReal.ofReal ((2 * R n) ^ s) := fun n _ ↦
    (hcont n).trans <| (essentialHausdorffContent_le_hausdorffContent μ s _).trans <|
      hausdorffContent_ball_le hs_pos (hR_pos n) (x n)
  let c : ℕ → ℝ := fun n ↦
    (PaperLib.MeasureTheory.essentialDyadicContent μ Ψ s (Metric.ball (x n) (R' n))).toReal
  have hc_n₀_pos : 0 < c n₀ := by
    have hsub0 : Metric.ball (x n₀) (R n₀) ⊆ Ψ ⁻¹' halfOpenUnitCube d :=
      Metric.ball_subset_closedBall.trans hn₀_sub
    exact ENNReal.toReal_pos
      ((ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hκ₀).ne' hn₀_pos.ne').trans_le
        (hcont_dyad n₀ hsub0)).ne'
      ((PaperLib.MeasureTheory.essentialDyadicContent_le_one s
        ((Metric.ball_subset_ball (hR'_hi n₀).le).trans hsub0)).trans_lt ENNReal.one_lt_top).ne
  have hR'_pos : ∀ n, 0 < R' n := fun n ↦ (half_pos (hR_pos n)).trans (hR'_lo n)
  have hR'_lt_r : ∀ n, R' n < r n := fun n ↦ (hR'_hi n).trans_le (hRr n)
  have hc_le : ∀ n, Metric.ball (x n) (R' n) ⊆ Ψ ⁻¹' halfOpenUnitCube d →
      c n ≤ (5 : ℝ) ^ d * (2 : ℝ) ^ s * (lam * L) ^ s * (2 : ℝ) ^ s * R' n ^ s := fun n hsub ↦ by
    have hcomp :=
      (PaperLib.MeasureTheory.essentialDyadicContent_comparable_essentialHausdorffContent
        (μ := μ) hd hlam hL hlo hhi hs_pos hsub).2
    have hbound : PaperLib.MeasureTheory.essentialDyadicContent μ Ψ s (Metric.ball (x n) (R' n)) ≤
        ENNReal.ofReal ((5 : ℝ) ^ d * (2 : ℝ) ^ s * (lam * L) ^ s * (2 : ℝ) ^ s * R' n ^ s) := by
      calc PaperLib.MeasureTheory.essentialDyadicContent μ Ψ s (Metric.ball (x n) (R' n))
          ≤ (5 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ s * ENNReal.ofReal (lam * L) ^ s *
              essentialHausdorffContent μ s (Metric.ball (x n) (R' n)) := hcomp
        _ ≤ (5 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ s * ENNReal.ofReal (lam * L) ^ s *
              ENNReal.ofReal ((2 * R' n) ^ s) := by
            gcongr
            exact (essentialHausdorffContent_le_hausdorffContent μ s _).trans
              (hausdorffContent_ball_le hs_pos (hR'_pos n) (x n))
        _ = ENNReal.ofReal ((5 : ℝ) ^ d * (2 : ℝ) ^ s * (lam * L) ^ s *
              (2 : ℝ) ^ s * R' n ^ s) := by
            have hlamL : 0 < lam * L := mul_pos hlam hL_pos
            have hR'p : 0 < R' n := hR'_pos n
            rw [Real.mul_rpow zero_le_two hR'p.le,
              ENNReal.ofReal_rpow_of_pos hlamL,
              ← ENNReal.ofReal_ofNat (n := 5), ← ENNReal.ofReal_pow (by norm_num),
              ← ENNReal.ofReal_ofNat (n := 2), ENNReal.ofReal_rpow_of_pos two_pos,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    exact ENNReal.toReal_le_of_le_ofReal (by have := hR'_pos n; positivity) hbound
  have hbranch : ∀ n k {δ : ℝ}, 0 < δ → lam * L * δ < 1 → 0 < c n →
      Metric.ball (x n) (R' n) ⊆ Ψ ⁻¹' halfOpenUnitCube d →
      ∃ (Jn : Finset ℕ) (wn : ℕ → ℝ), Jn.Nonempty ∧
        (∀ m ∈ Jn, k + 1 ≤ m ∧ r m < δ ∧
          Metric.closedBall (x m) (r m) ⊆ Metric.ball (x n) (R' n)) ∧
        (Jn : Set ℕ).PairwiseDisjoint (fun m ↦ Metric.closedBall (x m) (R' m)) ∧
        (∀ m ∈ Jn, 0 < wn m ∧ wn m ≤ c m) ∧
        (∀ Q : UnitDyadicCube d, ∀ S : Finset ℕ, S ⊆ Jn →
          (∀ m ∈ S, Ψ (x m) ∈ Q.toSet ∧ lam * L * R' m ≤ (2 : ℝ) ^ (-(Q.level : ℤ))) →
          ∑ m ∈ S, wn m ≤ ((2 : ℝ) ^ (-(Q.level : ℤ))) ^ s) ∧
        c n * (2 * ((4 : ℝ) ^ d + 1))⁻¹ ≤ ∑ m ∈ Jn, wn m :=
    fun n k {δ} hδ hδ_dyad hcn hU_sub ↦ by
      have hU_pos : 0 < PaperLib.MeasureTheory.essentialDyadicContent μ Ψ s
          (Metric.ball (x n) (R' n)) :=
        pos_iff_ne_zero.mpr fun h0 ↦ by simp [c, h0] at hcn
      obtain ⟨Jn, wn, hne, hadm, hdisj, hw, hcap, hsum⟩ :=
        PaperLib.MeasureTheory.exists_essentialDyadic_branching hd hlam hL hlo hhi hr_pos hr_tend
          hR_pos hRr hR'_lo hR'_hi hfull hs_pos hs_lt hκ₀ hcont_dyad hμ_le
          (fun m hm ↦ (hR'_spec m hm).1) Metric.isOpen_ball hU_sub hU_pos (k + 1) hδ hδ_dyad
      exact ⟨Jn, wn, hne, hadm, hdisj, hw, hcap, by simpa [c, div_eq_mul_inv] using hsum⟩
  refine le_of_forall_lt_imp_le_of_dense fun α hα ↦ ?_
  by_cases hα0 : α = 0
  · rw [hα0]; exact zero_le
  have hα_top : α ≠ ⊤ := ne_top_of_lt hα
  have hα_lt : α.toReal < s := by
    simpa [ENNReal.toReal_ofReal hs_pos.le] using
      (ENNReal.toReal_lt_toReal hα_top ENNReal.ofReal_ne_top).mpr hα
  rw [← ENNReal.ofReal_toReal hα_top]
  exact PaperLib.MeasureTheory.ofReal_le_dimH_limsup_of_dyadicBranching Ψ hlam hL hhi hr_pos
    hR'_pos hR'_hi hR'_lt_r hs_pos (ENNReal.toReal_pos hα0 hα_top) hα_lt hn₀_sub hc_n₀_pos
    hlam_L_Rn₀ hc_le hbranch

/-- Power-radius specialization (`R n = r n ^ δ` with `δ ≥ 1`, `r n ≤ 1`) of Daviaud's dimensional
mass transference principle for Borel probability measures. -/
theorem dimH_limsup_rpow_ge_of_essentialHausdorffContent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    {x : ℕ → E} {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_le : ∀ n, r n ≤ 1)
    (hr_tend : Tendsto r atTop (𝓝 0))
    (hfull : μ (limsup (fun n ↦ Metric.closedBall (x n) (r n / 2)) atTop) = 1)
    {δ s : ℝ} (hδ : 1 ≤ δ) (hs : 0 ≤ s)
    (hs_lt : ENNReal.ofReal s < lowerMeasureHausdorffDim μ)
    (hcont : ∀ n, μ (Metric.closedBall (x n) (r n)) ≤
      essentialHausdorffContent μ s (Metric.ball (x n) (r n ^ δ))) :
    ENNReal.ofReal s ≤ dimH (limsup (fun n ↦ Metric.closedBall (x n) (r n ^ δ)) atTop) :=
  dimH_limsup_ge_of_essentialHausdorffContent hr_pos hr_tend
    (fun n ↦ Real.rpow_pos_of_pos (hr_pos n) δ)
    (fun n ↦ by
      calc r n ^ δ ≤ r n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (hr_pos n) (hr_le n) hδ
        _ = r n := Real.rpow_one (r n))
    hfull hs hs_lt hcont

end MassTransference

/-! ### Base Cases and Sharpness Witnesses Under Standard Lean Axioms -/

section BaseCasesAndSharpness

/-- Unconditional base case (`s = 0`) of the mass transference principle under standard Lean
axioms. -/
theorem dimH_limsup_ge_of_essentialHausdorffContent_zero
    {E : Type*} [NormedAddCommGroup E]
    (x : ℕ → E) (R : ℕ → ℝ) :
    ENNReal.ofReal 0 ≤ dimH (limsup (fun n ↦ Metric.closedBall (x n) (R n)) atTop) := by
  simp

/-- Unconditional half-ball base case (`R n = r n / 2`) under standard Lean axioms: when the
half-balls already have measure `1`, `lowerMeasureHausdorffDim μ ≤ dimH (limsup ...)` holds
directly by definition of `lowerMeasureHausdorffDim`. -/
theorem dimH_limsup_half_ge_of_essentialHausdorffContent
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {x : ℕ → E} {r : ℕ → ℝ}
    (hfull : μ (limsup (fun n ↦ Metric.closedBall (x n) (r n / 2)) atTop) = 1)
    {s : ℝ} (hs_lt : ENNReal.ofReal s ≤ lowerMeasureHausdorffDim μ) :
    ENNReal.ofReal s ≤ dimH (limsup (fun n ↦ Metric.closedBall (x n) (r n / 2)) atTop) := by
  refine hs_lt.trans ?_
  have hmeas : MeasurableSet (limsup (fun n ↦ Metric.closedBall (x n) (r n / 2)) atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ Metric.isClosed_closedBall.measurableSet
  refine iInf₂_le_of_le _ hmeas ?_
  exact iInf_le_of_le (by simp [hfull]) le_rfl

private lemma volume_restrict_Icc_bound (U : Set ℝ) :
    (volume.restrict (Icc (0 : ℝ) 1)) U ≤ 2 * Metric.ediam U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp
  by_cases hd : Metric.ediam U = ⊤
  · rw [hd, ENNReal.mul_top (by norm_num)]; exact le_top
  have hsub : U ⊆ Metric.closedBall u (Metric.ediam U).toReal := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_edist]
    exact ENNReal.toReal_mono hd (Metric.edist_le_ediam_of_mem hy hu)
  have hle : (volume.restrict (Icc (0 : ℝ) 1)) U ≤
      volume (Metric.closedBall u (Metric.ediam U).toReal) :=
    (measure_mono hsub).trans (Measure.restrict_le_self _)
  calc (volume.restrict (Icc (0 : ℝ) 1)) U
      ≤ volume (Metric.closedBall u (Metric.ediam U).toReal) := hle
    _ = ENNReal.ofReal (2 * (Metric.ediam U).toReal) := by
        rw [Real.volume_closedBall, mul_comm]
    _ = 2 * Metric.ediam U := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hd]

/-- Sharpness counterexample 1: dropping the full-measure hypothesis on `limsup (1/2) B_n` breaks
the conclusion of `dimH_limsup_ge_of_essentialHausdorffContent`, even when `0 < s < dim μ` and
every essential Hausdorff content inequality holds. -/
theorem exists_not_dimH_limsup_ge_without_full_measure :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (x : ℕ → ℝ) (r R : ℕ → ℝ) (s : ℝ),
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧ (∀ n, 0 < R n) ∧ (∀ n, R n ≤ r n) ∧
      0 ≤ s ∧ ENNReal.ofReal s < lowerMeasureHausdorffDim μ ∧
      (∀ n, μ (Metric.closedBall (x n) (r n)) ≤
        essentialHausdorffContent μ s (Metric.ball (x n) (R n))) ∧
      ¬ (ENNReal.ofReal s ≤ dimH (limsup (fun n ↦ Metric.closedBall (x n) (R n)) atTop)) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp [r]; positivity
  have hr_le : ∀ n, r n ≤ 1 / 2 := fun n ↦ by
    dsimp [r]; rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcomp : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      hinv.comp (tendsto_add_atTop_nat 1)
    refine hcomp.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp [r]
    push_cast
    ring_nf
  have hdim_gt : ENNReal.ofReal (1 / 2) < lowerMeasureHausdorffDim μ := by
    rw [hasMeasureHausdorffDim_volume_Icc.1]
    exact ENNReal.ofReal_lt_one.mpr (by norm_num)
  have hcont : ∀ n, μ (Metric.closedBall 0 (r n)) ≤
      essentialHausdorffContent μ (1 / 2) (Metric.ball 0 (r n)) := fun n ↦ by
    have hμ_le : μ (Metric.closedBall 0 (r n)) ≤ ENNReal.ofReal (r n) := by
      dsimp [μ]
      rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
      have hsub : Metric.closedBall (0 : ℝ) (r n) ∩ Icc 0 1 ⊆ Icc 0 (r n) := by
        rintro y ⟨hy1, hy2⟩
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hy1
        exact ⟨hy2.1, hy1.2⟩
      exact (measure_mono hsub).trans (by simp [Real.volume_Icc])
    have hball_ge : ENNReal.ofReal (r n) ≤ μ (Metric.ball 0 (r n) ∩ Set.univ) := by
      rw [inter_univ]
      dsimp [μ]
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
      have hvol_eq : ENNReal.ofReal (r n) ≤ volume (Ioo (0 : ℝ) (r n)) := by
        simp [Real.volume_Ioo]
      have hsub_ball : Ioo (0 : ℝ) (r n) ⊆ Metric.ball 0 (r n) ∩ Icc 0 1 := fun y ⟨hy0, hyr⟩ ↦
        ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_of_pos hy0]; exact hyr),
          ⟨hy0.le, hyr.le.trans ((hr_le n).trans (by norm_num))⟩⟩
      exact hvol_eq.trans (measure_mono hsub_ball)
    have hlow := le_essentialHausdorffContent_of_subset_bound (μ := μ)
      (A := Metric.ball 0 (r n)) (F := Set.univ) MeasurableSet.univ (measure_ne_top μ _)
      (s := 1 / 2) (t := 1) (R := 1) (C₁ := 2)
      (by norm_num) (by norm_num) fun U _ _ ↦ by
        simpa [μ] using (volume_restrict_Icc_bound U).trans_eq (by simp)
    have hmin_ge : ENNReal.ofReal (r n) ≤
        min (ENNReal.ofReal 1 ^ (1 / 2 : ℝ))
          ((μ (Metric.ball 0 (r n) ∩ Set.univ) / ENNReal.ofReal 2) ^ ((1 / 2 : ℝ) / 1)) := by
      refine le_min ?_ ?_
      · simp only [ENNReal.ofReal_one, ENNReal.one_rpow]
        exact ENNReal.ofReal_le_one.mpr ((hr_le n).trans (by norm_num))
      · have hdiv_ge : ENNReal.ofReal (r n / 2) ≤
            μ (Metric.ball 0 (r n) ∩ Set.univ) / ENNReal.ofReal 2 := by
          rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
          exact ENNReal.div_le_div_right (by simpa [ENNReal.ofReal_ofNat] using hball_ge) 2
        refine le_trans ?_ (ENNReal.rpow_le_rpow hdiv_ge (by norm_num))
        rw [div_one, ENNReal.ofReal_rpow_of_nonneg (half_pos (hr_pos n)).le (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hr_sq : r n * r n ≤ r n / 2 := by nlinarith [hr_pos n, hr_le n]
        have hsqrt : (r n ^ (2 : ℕ)) ^ (1 / 2 : ℝ) ≤ (r n / 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (sq_nonneg _) (by simpa [sq] using hr_sq) (by norm_num)
        have hsqrt_id : (r n ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = r n := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hr_pos n).le]
          norm_num
        exact hsqrt_id.symm.trans_le hsqrt
    exact hμ_le.trans (hmin_ge.trans hlow)
  have hlim_sub : limsup (fun n ↦ Metric.closedBall (0 : ℝ) (r n)) atTop ⊆ ({0} : Set ℝ) := by
    intro y hy
    rw [limsup_eq_iInf_iSup_of_nat] at hy
    rw [mem_singleton_iff]
    refine eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨n, hn⟩ := (hr_tend.eventually (gt_mem_nhds hε)).exists
    obtain ⟨m, hm_ge, hm⟩ := mem_iUnion₂.mp (mem_iInter.mp hy n)
    rw [Metric.mem_closedBall, Real.dist_eq] at hm
    have hrm : r m ≤ r n := by
      dsimp [r]; exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    linarith [hm.trans (hrm.trans hn.le)]
  refine ⟨μ, hprob, fun _ ↦ 0, r, r, 1 / 2, hr_pos, hr_tend, hr_pos, fun _ ↦ le_rfl,
    by norm_num, hdim_gt, hcont, ?_⟩
  have hdim0 : dimH (limsup (fun n ↦ Metric.closedBall (0 : ℝ) (r n)) atTop) = 0 :=
    nonpos_iff_eq_zero.mp ((dimH_mono hlim_sub).trans_eq (dimH_singleton 0))
  rw [hdim0]; simp

/-- Sharpness counterexample 2: dropping the essential Hausdorff content lower bound breaks the
conclusion of `dimH_limsup_ge_of_essentialHausdorffContent`, even when the half-balls cover
`[0, 1]` infinitely often (`μ(limsup (1/2) B_n) = 1`). -/
theorem exists_not_dimH_limsup_ge_without_content_bound :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (x : ℕ → ℝ) (r R : ℕ → ℝ) (s : ℝ),
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧ (∀ n, 0 < R n) ∧ (∀ n, R n ≤ r n) ∧
      μ (limsup (fun n ↦ Metric.closedBall (x n) (r n / 2)) atTop) = 1 ∧
      0 ≤ s ∧ ENNReal.ofReal s < lowerMeasureHausdorffDim μ ∧
      ¬ (ENNReal.ofReal s ≤ dimH (limsup (fun n ↦ Metric.closedBall (x n) (R n)) atTop)) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  let x : ℕ → ℝ := fun n ↦ if n = 0 then 0 else
    ((2 * (n - 2 ^ Nat.log 2 n) + 1 : ℕ) : ℝ) / ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ)
  let r : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ Nat.log 2 n
  let R : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 2)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp [r]; positivity
  have hR_pos : ∀ n, 0 < R n := fun n ↦ by dsimp [R]; positivity
  have hRr : ∀ n, R n ≤ r n := fun n ↦ by
    dsimp [R, r]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    exact (Nat.log_le_self 2 n).trans (by omega)
  have hlog_tend : Tendsto (fun n ↦ Nat.log 2 n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦ ⟨2 ^ K, fun n hn ↦ Nat.le_log_of_pow_le one_lt_two hn⟩
  have hr_tend : Tendsto r atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hlog_tend
  have hfull : μ (limsup (fun n ↦ Metric.closedBall (x n) (r n / 2)) atTop) = 1 := by
    have hIcc_sub : Icc (0 : ℝ) 1 ⊆ limsup (fun n ↦ Metric.closedBall (x n) (r n / 2)) atTop := by
      intro y hy
      rw [limsup_eq_iInf_iSup_of_nat]
      refine mem_iInter.mpr fun N ↦ ?_
      let k := N + 1
      have h2k_pos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
      let j := min (2 ^ k - 1) ⌊y * ((2 ^ k : ℕ) : ℝ)⌋₊
      have hj_lt : j < 2 ^ k := (min_le_left _ _).trans_lt (Nat.sub_lt (pow_pos zero_lt_two k)
        zero_lt_one)
      let m := 2 ^ k + j
      have hm_ge : N ≤ m := by
        have hlt : N + 1 < 2 ^ k := Nat.lt_two_pow_self
        dsimp [m]; omega
      have hm_ne0 : m ≠ 0 := by dsimp [m]; positivity
      have hlogm : Nat.log 2 m = k := by
        refine le_antisymm ?_ (Nat.le_log_of_pow_le one_lt_two (Nat.le_add_right _ _))
        refine Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hm_ne0 ?_)
        have hm_lt : m < 2 ^ k + 2 ^ k := by dsimp [m]; omega
        rwa [pow_succ, mul_two]
      have hm_sub : m - 2 ^ k = j := by dsimp [m]; omega
      refine mem_iUnion₂.mpr ⟨m, hm_ge, ?_⟩
      rw [Metric.mem_closedBall, Real.dist_eq]
      have hx_eq : x m = ((2 * j + 1 : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) := by
        dsimp [x]
        simp only [hm_ne0, ↓reduceIte, hlogm, hm_sub]
      have hstep1 : (j : ℝ) ≤ y * (2 ^ k : ℕ) := by
        have hmin : (j : ℝ) ≤ ⌊y * ((2 ^ k : ℕ) : ℝ)⌋₊ := by exact_mod_cast min_le_right _ _
        exact hmin.trans (Nat.floor_le (mul_nonneg hy.1 h2k_pos.le))
      have hstep2 : y * (2 ^ k : ℕ) ≤ (j : ℝ) + 1 := by
        rcases le_or_gt (2 ^ k - 1) ⌊y * ((2 ^ k : ℕ) : ℝ)⌋₊ with hge | hlt
        · have hj_eq : j = 2 ^ k - 1 := min_eq_left hge
          have hj1 : ((j : ℝ) + 1) = (2 ^ k : ℕ) := by
            have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 zero_lt_two
            exact_mod_cast (by omega : j + 1 = 2 ^ k)
          rw [hj1]
          exact mul_le_of_le_one_left h2k_pos.le hy.2
        · have hj_eq : j = ⌊y * ((2 ^ k : ℕ) : ℝ)⌋₊ := min_eq_right hlt.le
          rw [hj_eq]
          exact (Nat.lt_floor_add_one _).le
      rw [hx_eq, abs_le]
      have hrm : r m / 2 = 1 / ((2 ^ (k + 1) : ℕ) : ℝ) := by
        dsimp [r]
        rw [hlogm, one_div, inv_pow]
        push_cast
        rw [pow_succ']
        ring
      rw [hrm]
      have hden : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
        push_cast; rw [pow_succ']
      have heq_sub : ((2 * j + 1 : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) =
          (2 * (j : ℝ) + 1) / (2 * ((2 ^ k : ℕ) : ℝ)) := by
        rw [hden]; push_cast; ring
      rw [heq_sub, hden]
      constructor
      · have hdiv_le := div_le_div_of_nonneg_right
          (by linarith : (2 * (j : ℝ)) ≤ 2 * (y * (2 ^ k : ℕ)))
          (show (0 : ℝ) ≤ 2 * (2 ^ k : ℕ) by positivity)
        have hcalc : (2 * (j : ℝ) + 1) / (2 * (2 ^ k : ℕ)) - 1 / (2 * (2 ^ k : ℕ)) ≤ y := by
          calc (2 * (j : ℝ) + 1) / (2 * (2 ^ k : ℕ)) - 1 / (2 * (2 ^ k : ℕ))
              = (2 * (j : ℝ)) / (2 * (2 ^ k : ℕ)) := by ring
            _ ≤ (2 * (y * (2 ^ k : ℕ))) / (2 * (2 ^ k : ℕ)) := hdiv_le
            _ = y := by field_simp [h2k_pos.ne']
        linarith
      · have hdiv_le := div_le_div_of_nonneg_right
          (by linarith : 2 * (y * (2 ^ k : ℕ)) ≤ 2 * ((j : ℝ) + 1))
          (show (0 : ℝ) ≤ 2 * (2 ^ k : ℕ) by positivity)
        have hcalc : y ≤ (2 * (j : ℝ) + 1) / (2 * (2 ^ k : ℕ)) + 1 / (2 * (2 ^ k : ℕ)) := by
          calc y = (2 * (y * (2 ^ k : ℕ))) / (2 * (2 ^ k : ℕ)) := by field_simp [h2k_pos.ne']
            _ ≤ (2 * ((j : ℝ) + 1)) / (2 * (2 ^ k : ℕ)) := hdiv_le
            _ = (2 * (j : ℝ) + 1) / (2 * (2 ^ k : ℕ)) + 1 / (2 * (2 ^ k : ℕ)) := by ring
        linarith
    refine le_antisymm (measure_mono (subset_univ _) |>.trans_eq hprob.measure_univ) ?_
    calc (1 : ℝ≥0∞) = μ (Icc (0 : ℝ) 1) := by simp [μ]
      _ ≤ μ (limsup (fun n ↦ Metric.closedBall (x n) (r n / 2)) atTop) := measure_mono hIcc_sub
  have hdim_gt : ENNReal.ofReal (1 / 2) < lowerMeasureHausdorffDim μ := by
    rw [hasMeasureHausdorffDim_volume_Icc.1]
    exact ENNReal.ofReal_lt_one.mpr (by norm_num)
  have hH_zero : μH[(1 / 4 : ℝ)] (limsup (fun n ↦ Metric.closedBall (x n) (R n)) atTop) = 0 := by
    rw [← gaugeHausdorffMeasure_rpow (by norm_num : (0 : ℝ) < 1 / 4)]
    refine gaugeHausdorffMeasure_limsup_seq_eq_zero_of_summable
      (fun a ha _ _ hab ↦ Real.rpow_le_rpow ha.le hab (by norm_num))
      (fun t ht ↦ Real.rpow_pos_of_pos ht _)
      (fun n ↦ Metric.closedBall (x n) (R n)) (fun n ↦ 2 * R n)
      (fun n ↦ mul_pos two_pos (hR_pos n))
      (fun n ↦ Metric.ediam_le_of_forall_dist_le fun a ha b hb ↦ by
        rw [Metric.mem_closedBall] at ha hb
        calc dist a b ≤ dist a (x n) + dist (x n) b := dist_triangle _ _ _
          _ = dist a (x n) + dist b (x n) := by rw [dist_comm (x n) b]
          _ ≤ R n + R n := add_le_add ha hb
          _ = 2 * R n := by ring) ?_
    have hpow : ∀ n : ℕ, (2 * R n) ^ (1 / 4 : ℝ) =
        (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ n := fun n ↦ by
      have h2R : 2 * R n = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
        dsimp [R]; rw [pow_add]; ring
      rw [h2R, Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) n,
        ← Real.rpow_natCast (1 / 2 : ℝ) n,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ)]
    simp_rw [hpow]
    refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left _
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hdim_le : dimH (limsup (fun n ↦ Metric.closedBall (x n) (R n)) atTop) ≤
      ENNReal.ofReal (1 / 4) := by
    have hle := dimH_le_of_hausdorffMeasure_ne_top (d := (1 / 4 : ℝ≥0)) (by
      simpa using ne_of_eq_of_ne hH_zero ENNReal.zero_ne_top)
    simpa using hle
  refine ⟨μ, hprob, x, r, R, 1 / 2, hr_pos, hr_tend, hR_pos, hRr, hfull, by norm_num, hdim_gt, ?_⟩
  exact not_le_of_gt (hdim_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
    (by norm_num)))

end BaseCasesAndSharpness

end MeasureTheory
