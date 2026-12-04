module

public import PaperLib.MeasureTheory.Geometric.PatternAvoidance.Subexponential

import PaperLib.Analysis.Real.OpenInterval
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Measure-Universal Sets, the Erdős Similarity Conjecture, and Kolountzakis's Criterion

This module formalizes measure-universal sets in `ℝ`, the Erdős similarity conjecture,
universality of finite sets, full-measure pattern containment for bounded countable sets, and
Kolountzakis's (1997) minimum relative gap criterion for pattern avoidance inside `[0, 1]`.

## Main definitions

* `PaperLib.MeasureTheory.IsUniversalInMeasure`: predicate asserting that every null-measurable
  subset of `ℝ` of positive Lebesgue measure contains an affine similar copy of `A`.
* `PaperLib.MeasureTheory.ErdosSimilarityConjecture`: statement that no infinite subset `A ⊆ ℝ` is
  universal in measure.
* `PaperLib.MeasureTheory.minRelGap`: minimum relative gap of a finite tuple `a : Fin n → ℝ`.

## Main results

* `PaperLib.MeasureTheory.isUniversalInMeasure_def`,
  `PaperLib.MeasureTheory.isUniversalInMeasure_iff`,
  `PaperLib.MeasureTheory.IsUniversalInMeasure.anti`,
  `PaperLib.MeasureTheory.isUniversalInMeasure_empty`,
  `PaperLib.MeasureTheory.isUniversalInMeasure_singleton`:
  basic characterizations, antitonicity, and degenerate cases of `IsUniversalInMeasure`.
* `PaperLib.MeasureTheory.erdosSimilarityConjecture_def`,
  `PaperLib.MeasureTheory.erdosSimilarityConjecture_iff`:
  characterizations of `ErdosSimilarityConjecture`.
* `PaperLib.MeasureTheory.not_isUniversalInMeasure_of_not_bddAbove`,
  `PaperLib.MeasureTheory.not_isUniversalInMeasure_of_not_bddBelow`,
  `PaperLib.MeasureTheory.not_isUniversalInMeasure_of_not_bdd`:
  unbounded sets fail to be universal in measure.
* `PaperLib.MeasureTheory.isUniversalInMeasure_of_finite`,
  `PaperLib.MeasureTheory.exists_translate_mul_subset_of_countable_of_volume_Icc_eq_one`,
  `PaperLib.MeasureTheory.containsSimilarCopy_of_countable_of_subset_Icc_of_volume_eq_one`:
  universality of finite sets and full-measure containment for bounded countable sets.
* `PaperLib.MeasureTheory.minRelGap_def`,
  `PaperLib.MeasureTheory.minRelGap_pos_of_strictAnti`,
  `PaperLib.MeasureTheory.minRelGap_le_div`,
  `PaperLib.MeasureTheory.minRelGap_le_one_div_sub_one`:
  basic properties and upper bound of `minRelGap`.
* `PaperLib.MeasureTheory.exists_isClosed_Icc_avoiding_of_minRelGap`,
  `PaperLib.MeasureTheory.not_isUniversalInMeasure_of_minRelGap`,
  `PaperLib.MeasureTheory.not_isUniversalInMeasure_of_volume_pos`,
  `PaperLib.MeasureTheory.not_isUniversalInMeasure_of_tendsto_div_one`,
  `PaperLib.MeasureTheory.not_isUniversalInMeasure_inv_nat_succ`:
  Kolountzakis's minimum relative gap criterion and applications to positive-measure sets and
  slowly decaying sequences such as `1 / (n + 1)`.

## References

* P. Erdős, *Problems*, Math. Balkanica **4** (1974), 203–204.
* M. N. Kolountzakis, *Infinite patterns that can be avoided by measure*, Bull. London Math. Soc.
  29 (1997), `doi:10.1112/s0024609397003056`.
* R. E. Svetic, *The Erdős similarity problem: a survey*, Real Anal. Exchange 26 (2000),
  `doi:10.2307/44154057`.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics 44, Cambridge University Press (1995), `doi:10.1017/cbo9780511623813`.
* K. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, John Wiley & Sons
  (2003), `doi:10.1002/0470013850`.
-/

public section

open Filter Set Topology MeasureTheory
open scoped ENNReal

namespace PaperLib.MeasureTheory

section UniversalAndConjecture

/-- A subset `A : Set ℝ` is *universal in measure* if every null-measurable subset `E ⊆ ℝ` of
strictly positive Lebesgue measure contains a similar copy of `A`. -/
def IsUniversalInMeasure (A : Set ℝ) : Prop :=
  ∀ E : Set ℝ, NullMeasurableSet E volume → 0 < volume E → ContainsSimilarCopy E A

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsUniversalInMeasure`. -/
theorem isUniversalInMeasure_def (A : Set ℝ) :
    IsUniversalInMeasure A =
      (∀ E : Set ℝ, NullMeasurableSet E volume → 0 < volume E → ContainsSimilarCopy E A) := by
  rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.IsUniversalInMeasure`. -/
@[grind =]
theorem isUniversalInMeasure_iff {A : Set ℝ} :
    IsUniversalInMeasure A ↔
      ∀ E : Set ℝ, NullMeasurableSet E volume → 0 < volume E → ContainsSimilarCopy E A :=
  Iff.rfl

/-- Antitonicity of `PaperLib.MeasureTheory.IsUniversalInMeasure` in the pattern set. -/
theorem IsUniversalInMeasure.anti {A B : Set ℝ} (hAB : A ⊆ B) (hB : IsUniversalInMeasure B) :
    IsUniversalInMeasure A :=
  fun E hEm hEp ↦ (hB E hEm hEp).mono_right hAB

/-- The empty set `∅ : Set ℝ` is universal in measure. -/
theorem isUniversalInMeasure_empty : IsUniversalInMeasure ∅ :=
  fun E _ _ ↦ containsSimilarCopy_empty_right E

/-- Every singleton `{x} : Set ℝ` is universal in measure. -/
theorem isUniversalInMeasure_singleton (x : ℝ) : IsUniversalInMeasure {x} :=
  fun _ _ hEp ↦ containsSimilarCopy_singleton (nonempty_of_measure_ne_zero hEp.ne') x

/-- The **Erdős similarity conjecture** asserts that no infinite subset `A ⊆ ℝ` is universal in
measure (Erdős 1974; Kolountzakis 1997; Svetic 2000). -/
def ErdosSimilarityConjecture : Prop :=
  ∀ A : Set ℝ, A.Infinite → ¬ IsUniversalInMeasure A

/-- Definitional unfolding of `PaperLib.MeasureTheory.ErdosSimilarityConjecture`. -/
theorem erdosSimilarityConjecture_def :
    ErdosSimilarityConjecture =
      (∀ A : Set ℝ, A.Infinite → ¬ IsUniversalInMeasure A) := by
  rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.ErdosSimilarityConjecture`. -/
@[grind =]
theorem erdosSimilarityConjecture_iff :
    ErdosSimilarityConjecture ↔ ∀ A : Set ℝ, A.Infinite → ¬ IsUniversalInMeasure A :=
  Iff.rfl

end UniversalAndConjecture

section UnboundedObstructions

private lemma not_containsSimilarCopy_Icc_of_not_bddBelow (c d : ℝ) {S : Set ℝ}
    (hS : ¬ BddBelow S) : ¬ ContainsSimilarCopy (Set.Icc c d) S := by
  intro hcopy
  have hneg_copy : ContainsSimilarCopy (Set.Icc c d) (Neg.neg '' S) := by
    rcases containsSimilarCopy_iff.1 hcopy with ⟨a, b, ha, hsub⟩
    refine containsSimilarCopy_iff.2 ⟨-a, b, neg_ne_zero.2 ha, ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hmem : a * x + b ∈ Set.Icc c d := hsub ⟨x, hx, rfl⟩
    convert hmem using 1
    ring
  have hneg_unbdd : ¬ BddAbove (Neg.neg '' S) := by
    rintro ⟨u, hu⟩
    exact hS ⟨-u, fun x hx ↦ neg_le.1 (hu ⟨x, hx, rfl⟩)⟩
  exact not_containsSimilarCopy_Icc_of_not_bddAbove c d hneg_unbdd hneg_copy

private lemma volume_Icc_zero_one_pos : (0 : ℝ≥0∞) < volume (Set.Icc (0 : ℝ) 1) := by
  rw [Real.volume_Icc]
  norm_num

/-- A subset `A : Set ℝ` that is not bounded above is not universal in measure. -/
theorem not_isUniversalInMeasure_of_not_bddAbove {A : Set ℝ} (hA : ¬ BddAbove A) :
    ¬ IsUniversalInMeasure A := fun hU ↦
  not_containsSimilarCopy_Icc_of_not_bddAbove 0 1 hA
    (hU (Set.Icc 0 1) measurableSet_Icc.nullMeasurableSet volume_Icc_zero_one_pos)

/-- A subset `A : Set ℝ` that is not bounded below is not universal in measure. -/
theorem not_isUniversalInMeasure_of_not_bddBelow {A : Set ℝ} (hA : ¬ BddBelow A) :
    ¬ IsUniversalInMeasure A := fun hU ↦
  not_containsSimilarCopy_Icc_of_not_bddBelow 0 1 hA
    (hU (Set.Icc 0 1) measurableSet_Icc.nullMeasurableSet volume_Icc_zero_one_pos)

/-- An unbounded subset `A : Set ℝ` is not universal in measure. -/
theorem not_isUniversalInMeasure_of_not_bdd {A : Set ℝ} (hA : ¬ Bornology.IsBounded A) :
    ¬ IsUniversalInMeasure A := by
  rw [isBounded_iff_bddBelow_bddAbove, not_and_or] at hA
  rcases hA with hbelow | habove
  · exact not_isUniversalInMeasure_of_not_bddBelow hbelow
  · exact not_isUniversalInMeasure_of_not_bddAbove habove

end UnboundedObstructions

section FiniteAndCountable

private lemma volume_closedBall_sdiff_lt {E : Set ℝ} (hEm : NullMeasurableSet E volume)
    {s r α : ℝ} (hr : 0 < r) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hratio : ENNReal.ofReal (1 - α) <
      volume (E ∩ Metric.closedBall s r) / volume (Metric.closedBall s r)) :
    volume (Metric.closedBall s r \ E) < ENNReal.ofReal (2 * α * r) := by
  have hB_vol : volume (Metric.closedBall s r) = ENNReal.ofReal (2 * r) :=
    Real.volume_closedBall s r
  have hB_ne0 : volume (Metric.closedBall s r) ≠ 0 := by
    rw [hB_vol]
    exact ENNReal.ofReal_ne_zero_iff.2 (by linarith)
  have hB_top : volume (Metric.closedBall s r) ≠ ⊤ := by
    rw [hB_vol]
    exact ENNReal.ofReal_ne_top
  have hEB_gt : ENNReal.ofReal (2 * r - 2 * α * r) < volume (E ∩ Metric.closedBall s r) := by
    have hmul := (ENNReal.lt_div_iff_mul_lt (Or.inl hB_ne0) (Or.inl hB_top)).1 hratio
    have heq : ENNReal.ofReal (1 - α) * volume (Metric.closedBall s r) =
        ENNReal.ofReal (2 * r - 2 * α * r) := by
      rw [hB_vol, ← ENNReal.ofReal_mul (sub_nonneg.2 hα1)]
      congr 1
      ring
    exact heq ▸ hmul
  have hEB_meas : NullMeasurableSet (E ∩ Metric.closedBall s r) volume :=
    hEm.inter measurableSet_closedBall.nullMeasurableSet
  have hEB_fin : volume (E ∩ Metric.closedBall s r) ≠ ⊤ :=
    ne_top_of_le_ne_top hB_top (measure_mono Set.inter_subset_right)
  have hdiff_eq :
      Metric.closedBall s r \ E = Metric.closedBall s r \ (E ∩ Metric.closedBall s r) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hsum_eq :
      volume (E ∩ Metric.closedBall s r) + volume (Metric.closedBall s r \ E) =
        ENNReal.ofReal (2 * r) := by
    rw [hdiff_eq, measure_sdiff Set.inter_subset_right hEB_meas hEB_fin, hB_vol,
      add_tsub_cancel_of_le ((measure_mono Set.inter_subset_right).trans_eq hB_vol)]
  by_contra! hle
  have hlt_sum := ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top hEB_gt hle
  have hsplit : ENNReal.ofReal (2 * r - 2 * α * r) + ENNReal.ofReal (2 * α * r) =
      ENNReal.ofReal (2 * r) := by
    rw [← ENNReal.ofReal_add (by nlinarith) (by positivity)]
    congr 1
    ring
  rw [hsplit, hsum_eq] at hlt_sum
  exact hlt_sum.false

/-- Every finite subset `A : Set ℝ` is universal in measure. -/
theorem isUniversalInMeasure_of_finite {A : Set ℝ} (hA : A.Finite) :
    IsUniversalInMeasure A := by
  intro E hEm hEp
  let F : Finset ℝ := hA.toFinset
  let N : ℕ := F.card
  let R : ℝ := 1 + ∑ x ∈ F, |x|
  have hR_pos : 0 < R := by
    have hsum : 0 ≤ ∑ x ∈ F, |x| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hR_le : ∀ x ∈ A, |x| ≤ R := fun x hx ↦ by
    have hsingle : |x| ≤ ∑ y ∈ F, |y| :=
      Finset.single_le_sum (fun y _ ↦ abs_nonneg y) (hA.mem_toFinset.2 hx)
    linarith
  obtain ⟨s, _, hdens⟩ := Real.exists_density_one_point_of_volume_pos hEm hEp
  let α : ℝ := 1 / (2 * ((N : ℝ) + 1))
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
  have hratio_lt : ENNReal.ofReal (1 - α) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2
      (sub_lt_self 1 (by dsimp only [α]; positivity))
  obtain ⟨δ, hratio, hδ_pos⟩ :=
    ((hdens.eventually (Ioi_mem_nhds hratio_lt)).and eventually_mem_nhdsWithin).exists
  have hdiff_lt : volume (Metric.closedBall s δ \ E) < ENNReal.ofReal (δ / ((N : ℝ) + 1)) := by
    have heq : 2 * α * δ = δ / ((N : ℝ) + 1) := by
      dsimp only [α]
      have hN0 : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    exact heq ▸ volume_closedBall_sdiff_lt hEm hδ_pos hα0 hα1 hratio
  let t : ℝ := δ / (2 * R)
  have ht_pos : 0 < t := div_pos hδ_pos (by positivity)
  let I : Set ℝ := Set.Icc (s - δ / 2) (s + δ / 2)
  have hI_vol : volume I = ENNReal.ofReal δ := by rw [Real.volume_Icc]; congr 1; ring
  let Bad : Set ℝ := ⋃ x ∈ F, (fun b ↦ b + t * x) ⁻¹' (Metric.closedBall s δ \ E)
  have hBad_lt : volume Bad < volume I := by
    have hBad_le : volume Bad ≤ (N : ℝ≥0∞) * volume (Metric.closedBall s δ \ E) := by
      calc volume Bad
          ≤ ∑ x ∈ F, volume ((fun b ↦ b + t * x) ⁻¹' (Metric.closedBall s δ \ E)) :=
            measure_biUnion_finset_le F _
        _ = ∑ _x ∈ F, volume (Metric.closedBall s δ \ E) :=
            Finset.sum_congr rfl fun x _ ↦
              measure_preimage_add_right volume (t * x) (Metric.closedBall s δ \ E)
        _ = (N : ℝ≥0∞) * volume (Metric.closedBall s δ \ E) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hmul_le : (N : ℝ≥0∞) * volume (Metric.closedBall s δ \ E) ≤
        ENNReal.ofReal ((N : ℝ) * (δ / ((N : ℝ) + 1))) := by
      calc (N : ℝ≥0∞) * volume (Metric.closedBall s δ \ E)
          ≤ (N : ℝ≥0∞) * ENNReal.ofReal (δ / ((N : ℝ) + 1)) := mul_le_mul_right hdiff_lt.le _
        _ = ENNReal.ofReal ((N : ℝ) * (δ / ((N : ℝ) + 1))) := by
            rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    have hreal_lt : (N : ℝ) * (δ / ((N : ℝ) + 1)) < δ := by
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      calc (N : ℝ) * (δ / ((N : ℝ) + 1)) = ((N : ℝ) / ((N : ℝ) + 1)) * δ := by ring
        _ < 1 * δ := mul_lt_mul_of_pos_right ((div_lt_one hN1).2 (by linarith)) hδ_pos
        _ = δ := one_mul δ
    exact (hBad_le.trans hmul_le).trans_lt
      (by rw [hI_vol]; exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).2 hreal_lt)
  have hnot_sub : ¬ I ⊆ Bad := fun hsub ↦ hBad_lt.not_ge (measure_mono hsub)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨b, hbI, hbBad⟩ := hnot_sub
  refine containsSimilarCopy_iff.2 ⟨t, b, ht_pos.ne', ?_⟩
  rintro _ ⟨x, hxA, rfl⟩
  have hnot_mem : b + t * x ∉ Metric.closedBall s δ \ E := fun hmem ↦
    hbBad (Set.mem_biUnion (hA.mem_toFinset.2 hxA) hmem)
  have hmem_B : b + t * x ∈ Metric.closedBall s δ := by
    rw [Real.closedBall_eq_Icc, Set.mem_Icc]
    have hb_abs : |b - s| ≤ δ / 2 := abs_sub_le_iff.2 ⟨by linarith [hbI.2], by linarith [hbI.1]⟩
    have htx_abs : |t * x| ≤ δ / 2 := by
      rw [abs_mul, abs_of_pos ht_pos]
      calc t * |x| ≤ t * R := mul_le_mul_of_nonneg_left (hR_le x hxA) ht_pos.le
        _ = δ / 2 := by dsimp only [t]; field_simp
    have hsum_abs : |(b + t * x) - s| ≤ δ := by
      calc |(b + t * x) - s| = |(b - s) + t * x| := by ring_nf
        _ ≤ |b - s| + |t * x| := abs_add_le _ _
        _ ≤ δ := by linarith
    exact ⟨by linarith [abs_sub_le_iff.1 hsum_abs], by linarith [abs_sub_le_iff.1 hsum_abs]⟩
  have hmem_E : b + t * x ∈ E := by by_contra hnotE; exact hnot_mem ⟨hmem_B, hnotE⟩
  simpa [add_comm] using hmem_E

/-- If `A ⊆ [0, 1]` is countable, `E ⊆ [0, 1]` is null-measurable with `volume E = 1`, and
`0 < t < 1`, then there is a translation `x ∈ [0, 1 - t]` with `(fun u ↦ x + t * u) '' A ⊆ E`. -/
theorem exists_translate_mul_subset_of_countable_of_volume_Icc_eq_one
    {A E : Set ℝ} (hA : A ⊆ Set.Icc 0 1) (hAc : A.Countable)
    (hE : E ⊆ Set.Icc 0 1) (hEm : NullMeasurableSet E volume) (hE1 : volume E = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ x ∈ Set.Icc 0 (1 - t), (fun u ↦ x + t * u) '' A ⊆ E := by
  have hsdiff_zero : volume (Set.Icc (0 : ℝ) 1 \ E) = 0 := by
    have hE_fin : volume E ≠ ⊤ := by rw [hE1]; exact ENNReal.one_ne_top
    rw [measure_sdiff hE hEm hE_fin, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, hE1, tsub_self]
  let Bad : Set ℝ := ⋃ u ∈ A, (fun x ↦ x + t * u) ⁻¹' (Set.Icc (0 : ℝ) 1 \ E)
  have hBad_zero : volume Bad = 0 := (measure_biUnion_null_iff hAc).2 fun u _ ↦ by
    rw [measure_preimage_add_right volume (t * u) (Set.Icc (0 : ℝ) 1 \ E), hsdiff_zero]
  have hI_pos : (0 : ℝ≥0∞) < volume (Set.Icc (0 : ℝ) (1 - t)) := by
    rw [Real.volume_Icc, sub_zero]; exact ENNReal.ofReal_pos.2 (sub_pos.2 ht1)
  have hnot_sub : ¬ Set.Icc (0 : ℝ) (1 - t) ⊆ Bad := fun hsub ↦
    ((measure_mono hsub).trans_eq hBad_zero |>.trans_lt hI_pos).false
  rw [Set.not_subset] at hnot_sub
  obtain ⟨x, hxI, hxBad⟩ := hnot_sub
  refine ⟨x, hxI, ?_⟩
  rintro _ ⟨u, huA, rfl⟩
  have huI : u ∈ Set.Icc (0 : ℝ) 1 := hA huA
  have hmem_Icc : x + t * u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨add_nonneg hxI.1 (mul_nonneg ht0.le huI.1),
      by linarith [hxI.2, mul_le_of_le_one_right ht0.le huI.2]⟩
  by_contra hnotE
  exact hxBad (Set.mem_biUnion huA ⟨hmem_Icc, hnotE⟩)

/-- Every countable subset `A ⊆ [0, 1]` has a similar copy inside every null-measurable
subset `E ⊆ [0, 1]` of Lebesgue measure `1`. -/
theorem containsSimilarCopy_of_countable_of_subset_Icc_of_volume_eq_one
    {A E : Set ℝ} (hA : A ⊆ Set.Icc 0 1) (hAc : A.Countable)
    (hE : E ⊆ Set.Icc 0 1) (hEm : NullMeasurableSet E volume) (hE1 : volume E = 1) :
    ContainsSimilarCopy E A := by
  obtain ⟨x, _, hxsub⟩ := exists_translate_mul_subset_of_countable_of_volume_Icc_eq_one
    hA hAc hE hEm hE1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine containsSimilarCopy_iff.2 ⟨1 / 2, x, by norm_num, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  simpa [add_comm] using hxsub ⟨u, hu, rfl⟩

end FiniteAndCountable

section MinRelGap

/-- The *minimum relative gap* of a finite tuple `a : Fin n → ℝ`, defined for `2 ≤ n` as the
minimum of `(a i - a (i + 1)) / (a 0 - a (n - 1))` over consecutive indices `i < n - 1`, and `0`
for `n < 2`. -/
noncomputable def minRelGap {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  if hn : 2 ≤ n then
    Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)
      (fun i : Fin (n - 1) ↦
        (a ⟨i.1, by omega⟩ - a ⟨i.1 + 1, by omega⟩) / (a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩))
  else 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.minRelGap`. -/
theorem minRelGap_def {n : ℕ} (a : Fin n → ℝ) :
    minRelGap a =
      if hn : 2 ≤ n then
        Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)
          (fun i : Fin (n - 1) ↦
            (a ⟨i.1, by omega⟩ - a ⟨i.1 + 1, by omega⟩) /
              (a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩))
      else 0 := by
  rfl

/-- For `2 ≤ n` and strictly decreasing `a : Fin n → ℝ`,
`0 < PaperLib.MeasureTheory.minRelGap a`. -/
theorem minRelGap_pos_of_strictAnti {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : StrictAnti a) :
    0 < minRelGap a := by
  rw [minRelGap_def]
  simp only [hn, ↓reduceDIte, Finset.lt_inf'_iff]
  intro i _
  exact div_pos (sub_pos.2 (ha (Fin.mk_lt_mk.2 (by omega))))
    (sub_pos.2 (ha (Fin.mk_lt_mk.2 (by omega))))

/-- For `2 ≤ n` and `i : Fin (n - 1)`, `PaperLib.MeasureTheory.minRelGap a` is bounded above by the
`i`-th normalized consecutive difference. -/
theorem minRelGap_le_div {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (i : Fin (n - 1)) :
    minRelGap a ≤
      (a ⟨i.1, by omega⟩ - a ⟨i.1 + 1, by omega⟩) / (a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩) := by
  rw [minRelGap_def]
  simp only [hn, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- For any `2 ≤ n` and `a : Fin n → ℝ`,
`PaperLib.MeasureTheory.minRelGap a ≤ 1 / ((n : ℝ) - 1)`. -/
theorem minRelGap_le_one_div_sub_one {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) :
    minRelGap a ≤ 1 / ((n : ℝ) - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  by_cases hdiam : a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩ = 0
  · rw [minRelGap_def]
    simp only [hn, ↓reduceDIte, hdiam, div_zero, Finset.inf'_const]
    positivity
  · have hsum_le : ((n - 1 : ℕ) : ℝ) * minRelGap a ≤
        ∑ i : Fin (n - 1),
          (a ⟨i.1, by omega⟩ - a ⟨i.1 + 1, by omega⟩) /
            (a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩) := by
      calc ((n - 1 : ℕ) : ℝ) * minRelGap a
          = ∑ _i : Fin (n - 1), minRelGap a := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ minRelGap_le_div hn a i
    let f : ℕ → ℝ := fun k ↦ if hk : k < n then a ⟨k, hk⟩ else 0
    have htele :
        ∑ i : Fin (n - 1), (a ⟨i.1, by omega⟩ - a ⟨i.1 + 1, by omega⟩) =
          a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩ := by
      have hfin :
          (∑ i : Fin (n - 1), (a ⟨i.1, by omega⟩ - a ⟨i.1 + 1, by omega⟩)) =
            ∑ i ∈ Finset.range (n - 1), (f i - f (i + 1)) := by
        rw [← Fin.sum_univ_eq_sum_range (n := n - 1) (fun i ↦ f i - f (i + 1))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi1 : i.1 < n := by omega
        have hi2 : i.1 + 1 < n := by omega
        simp only [f, hi1, hi2, ↓reduceDIte]
      rw [hfin, Finset.sum_range_sub']
      have h0 : 0 < n := by omega
      have hlast : n - 1 < n := by omega
      simp only [f, h0, hlast, ↓reduceDIte]
    have hsum_eq :
        ∑ i : Fin (n - 1),
          (a ⟨i.1, by omega⟩ - a ⟨i.1 + 1, by omega⟩) /
            (a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩) = 1 := by
      rw [← Finset.sum_div, htele, div_self hdiam]
    rw [hsum_eq, Nat.cast_sub (by omega), Nat.cast_one] at hsum_le
    exact (le_div_iff₀' hn_pos).2 hsum_le

end MinRelGap

section PeriodicDeletionWindows

private noncomputable def perWindow (h : ℝ) (K : ℕ) (i : ℤ) (r : Fin (2 * K)) : Set ℝ :=
  let w : ℝ := h / (2 * (K : ℝ))
  Set.Ioo ((i : ℝ) * h + ((r : ℝ) - 1 / 2) * w) ((i : ℝ) * h + ((r : ℝ) + 3 / 2) * w)

private lemma isOpen_perWindow (h : ℝ) (K : ℕ) (i : ℤ) (r : Fin (2 * K)) :
    IsOpen (perWindow h K i r) :=
  isOpen_Ioo

private lemma volume_perWindow (h : ℝ) {K : ℕ} (hK : 2 ≤ K) (i : ℤ)
    (r : Fin (2 * K)) :
    volume (perWindow h K i r) = ENNReal.ofReal (h / (K : ℝ)) := by
  rw [perWindow, Real.volume_Ioo]
  congr 1
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private def perCoord {M : ℕ} (hM : 1 ≤ M) (i : ℤ) : Fin M :=
  ⟨(i % (M : ℤ)).toNat, by
    have h0 : 0 ≤ i % (M : ℤ) := Int.emod_nonneg i (by omega)
    have hlt : i % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos i (by omega)
    omega⟩

private lemma perCoord_add_mul {M : ℕ} (hM : 1 ≤ M) (i k : ℤ) :
    perCoord hM (i + k * (M : ℤ)) = perCoord hM i :=
  Fin.ext (by simp only [perCoord, Int.add_mul_emod_self_right])

private noncomputable def perUnion (h : ℝ) (K M : ℕ) (hM : 1 ≤ M)
    (ω : Fin M → Fin (2 * K)) : Set ℝ :=
  ⋃ i : ℤ, perWindow h K i (ω (perCoord hM i))

private lemma isOpen_perUnion (h : ℝ) (K M : ℕ) (hM : 1 ≤ M) (ω : Fin M → Fin (2 * K)) :
    IsOpen (perUnion h K M hM ω) :=
  isOpen_iUnion fun i ↦ isOpen_perWindow h K i (ω (perCoord hM i))

private lemma mem_perUnion_add_mul {h : ℝ} {K M : ℕ} (hM : 1 ≤ M)
    (ω : Fin M → Fin (2 * K)) {x : ℝ} (hx : x ∈ perUnion h K M hM ω) (k : ℤ) :
    x + (k : ℝ) * ((M : ℝ) * h) ∈ perUnion h K M hM ω := by
  rcases Set.mem_iUnion.1 hx with ⟨i, hi⟩
  refine Set.mem_iUnion.2 ⟨i + k * (M : ℤ), ?_⟩
  rw [perCoord_add_mul]
  rcases hi with ⟨hlo, hhi⟩
  have hshift : ((i + k * (M : ℤ) : ℤ) : ℝ) * h = (i : ℝ) * h + (k : ℝ) * ((M : ℝ) * h) := by
    push_cast
    ring
  dsimp only [perWindow] at hlo hhi ⊢
  rw [hshift]
  exact ⟨by linarith, by linarith⟩

private lemma volume_perUnion_inter_Icc_le {h : ℝ} (hh : 0 < h) {K M : ℕ} (hK : 2 ≤ K)
    (hM : 1 ≤ M) (ω : Fin M → Fin (2 * K)) :
    volume (perUnion h K M hM ω ∩ Set.Icc (0 : ℝ) 1) ≤
      ENNReal.ofReal ((1 + 3 * h) / (K : ℝ)) := by
  let I : Finset ℤ := Finset.Icc (-1 : ℤ) ⌈1 / h⌉
  have hK_ge2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hw_pos : 0 < h / (2 * (K : ℝ)) := by positivity
  have hsub : perUnion h K M hM ω ∩ Set.Icc (0 : ℝ) 1 ⊆
      ⋃ i ∈ I, perWindow h K i (ω (perCoord hM i)) := by
    rintro x ⟨hxU, hx0, hx1⟩
    rcases Set.mem_iUnion.1 hxU with ⟨i, hi⟩
    set r : Fin (2 * K) := ω (perCoord hM i)
    have hr_le : (r : ℝ) ≤ 2 * (K : ℝ) - 1 := by
      have : (r : ℝ) + 1 ≤ 2 * (K : ℝ) := by exact_mod_cast r.isLt
      linarith
    have hdiv_lt : h / (4 * (K : ℝ)) < h := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    have hleft : -h < ((r : ℝ) - 1 / 2) * (h / (2 * (K : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_right (by linarith : (-1 / 2 : ℝ) ≤ (r : ℝ) - 1 / 2) hw_pos.le
      linarith [show (-1 / 2 : ℝ) * (h / (2 * (K : ℝ))) = -(h / (4 * (K : ℝ))) by ring]
    have hright : ((r : ℝ) + 3 / 2) * (h / (2 * (K : ℝ))) < 2 * h := by
      have h1 := mul_le_mul_of_nonneg_right
        (by linarith : (r : ℝ) + 3 / 2 ≤ 2 * (K : ℝ) + 1 / 2) hw_pos.le
      have h2 : (2 * (K : ℝ) + 1 / 2) * (h / (2 * (K : ℝ))) = h + h / (4 * (K : ℝ)) := by
        have hK0 : (K : ℝ) ≠ 0 := by positivity
        field_simp; ring
      linarith
    rcases hi with ⟨hlo, hhi⟩
    have hi_lo : -1 ≤ i := by
      have hmul_eq : ((i : ℝ) + 2) * h = (i : ℝ) * h + 2 * h := by ring
      have hpos : (0 : ℝ) < (i : ℝ) + 2 := (mul_pos_iff_of_pos_right hh).1 (hmul_eq ▸ by linarith)
      have hlt_int : (-2 : ℤ) < i := (Int.cast_lt (R := ℝ)).1 (by push_cast; linarith)
      omega
    have hi_hi : i ≤ ⌈1 / h⌉ := by
      have hmul_eq : ((i : ℝ) - 1) * h = (i : ℝ) * h - h := by ring
      have hlt_div : (i : ℝ) - 1 < 1 / h := (lt_div_iff₀ hh).2 (hmul_eq ▸ by linarith)
      have hlt_int : i - 1 < ⌈1 / h⌉ := (Int.cast_lt (R := ℝ)).1 (by
        push_cast; exact hlt_div.trans_le (Int.le_ceil (1 / h)))
      omega
    exact Set.mem_biUnion (Finset.mem_Icc.2 ⟨hi_lo, hi_hi⟩) ⟨hlo, hhi⟩
  have hceil_nn : 0 ≤ ⌈1 / h⌉ := Int.ceil_nonneg (by positivity)
  have hcard_le : (I.card : ℝ) ≤ 1 / h + 3 := by
    rw [Int.card_Icc]
    have hdiff : (⌈1 / h⌉ : ℝ) < 1 / h + 1 := Int.ceil_lt_add_one (1 / h)
    have hcast : ((⌈1 / h⌉ + 1 - (-1) : ℤ).toNat : ℝ) = ((⌈1 / h⌉ + 1 - (-1) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [hcast]
    push_cast
    linarith
  calc volume (perUnion h K M hM ω ∩ Set.Icc (0 : ℝ) 1)
      ≤ volume (⋃ i ∈ I, perWindow h K i (ω (perCoord hM i))) := measure_mono hsub
    _ ≤ ∑ i ∈ I, volume (perWindow h K i (ω (perCoord hM i))) := measure_biUnion_finset_le I _
    _ = ∑ _i ∈ I, ENNReal.ofReal (h / (K : ℝ)) :=
        Finset.sum_congr rfl fun i _ ↦ volume_perWindow h hK i (ω (perCoord hM i))
    _ = ENNReal.ofReal ((I.card : ℝ) * (h / (K : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal ((1 + 3 * h) / (K : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hmul := mul_le_mul_of_nonneg_right hcard_le (by positivity : 0 ≤ h / (K : ℝ))
        refine hmul.trans_eq ?_
        field_simp

private noncomputable def perWinCell (h : ℝ) (K : ℕ) (hh : 0 < h) (hK : 2 ≤ K) (z : ℝ) :
    Fin (2 * K) :=
  let w : ℝ := h / (2 * (K : ℝ))
  let k : ℤ := ⌊(z - (⌊z / h⌋ : ℝ) * h) / w⌋
  ⟨k.toNat, by
    have hw : 0 < w := by positivity
    have hrem_hi : z - (⌊z / h⌋ : ℝ) * h < h := by
      have hmul := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (z / h)) hh
      rw [div_mul_cancel₀ _ hh.ne', add_mul, one_mul] at hmul
      linarith
    have hk_lt : (k : ℝ) < ((2 * K : ℕ) : ℝ) := by
      have hk_le : (k : ℝ) ≤ (z - (⌊z / h⌋ : ℝ) * h) / w := Int.floor_le _
      have hdiv_lt : (z - (⌊z / h⌋ : ℝ) * h) / w < 2 * (K : ℝ) := by
        rw [div_lt_iff₀ hw]
        have hEq : 2 * (K : ℝ) * w = h := by dsimp only [w]; field_simp
        linarith
      push_cast
      exact hk_le.trans_lt hdiv_lt
    have hk_int_lt : k < ((2 * K : ℕ) : ℤ) := Int.cast_lt.1 hk_lt
    omega⟩

private lemma mem_perWindow_of_abs_sub_lt {h : ℝ} (hh : 0 < h) {K : ℕ} (hK : 2 ≤ K) {z z' : ℝ}
    (hz : |z' - z| < h / (4 * (K : ℝ))) :
    z' ∈ perWindow h K ⌊z / h⌋ (perWinCell h K hh hK z) := by
  set w : ℝ := h / (2 * (K : ℝ))
  have hw : 0 < w := by positivity
  have hrem_nn : 0 ≤ z - (⌊z / h⌋ : ℝ) * h := by
    have hmul := mul_le_mul_of_nonneg_right (Int.floor_le (z / h)) hh.le
    rw [div_mul_cancel₀ _ hh.ne'] at hmul
    linarith
  set k : ℤ := ⌊(z - (⌊z / h⌋ : ℝ) * h) / w⌋
  have hcell_val : ((perWinCell h K hh hK z : ℕ) : ℝ) = (k : ℝ) := by
    have hk_eq : (perWinCell h K hh hK z : ℕ) = k.toNat := rfl
    rw [hk_eq]
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.2 (div_nonneg hrem_nn hw.le))
  have hk_lo : (k : ℝ) * w ≤ z - (⌊z / h⌋ : ℝ) * h := by
    have hmul := mul_le_mul_of_nonneg_right (Int.floor_le ((z - (⌊z / h⌋ : ℝ) * h) / w)) hw.le
    rwa [div_mul_cancel₀ _ hw.ne'] at hmul
  have hk_hi : z - (⌊z / h⌋ : ℝ) * h < ((k : ℝ) + 1) * w := by
    have hmul := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((z - (⌊z / h⌋ : ℝ) * h) / w)) hw
    rwa [div_mul_cancel₀ _ hw.ne'] at hmul
  have hw2 : (1 / 2 : ℝ) * w = h / (4 * (K : ℝ)) := by dsimp only [w]; ring
  have hdist_pair := abs_sub_lt_iff.1 (hw2.symm ▸ hz)
  simp only [perWindow]
  rw [hcell_val]
  constructor <;> linarith [hdist_pair.1, hdist_pair.2]

private lemma card_avoiding_fin_fun_eq {M K n : ℕ} (hK : 1 ≤ K)
    (idx : Fin n → Fin M) (hidx : Function.Injective idx) (cell : Fin n → Fin (2 * K)) :
    ((Finset.univ.filter (fun ω : Fin M → Fin (2 * K) ↦
        ∀ i : Fin n, ω (idx i) ≠ cell i)).card : ℝ) =
      (2 * (K : ℝ)) ^ M * (1 - 1 / (2 * (K : ℝ))) ^ n := by
  classical
  let allowed : Fin M → Finset (Fin (2 * K)) := fun c ↦
    Finset.univ.filter (fun v ↦ ∀ i : Fin n, idx i = c → v ≠ cell i)
  have hfilter :
      Finset.univ.filter (fun ω : Fin M → Fin (2 * K) ↦ ∀ i : Fin n, ω (idx i) ≠ cell i) =
        Fintype.piFinset allowed := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, allowed]
    exact ⟨fun h c i hic ↦ hic ▸ h i, fun h i ↦ h (idx i) i rfl⟩
  let S : Finset (Fin M) := Finset.univ.image idx
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hidx, Finset.card_univ, Fintype.card_fin]
  have hn_le_M : n ≤ M := by
    calc n = S.card := hS_card.symm
      _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ S
      _ = M := Fintype.card_fin M
  have hcard_in : ∀ c ∈ S, (allowed c).card = 2 * K - 1 := by
    intro c hc
    rcases Finset.mem_image.1 hc with ⟨i, _, rfl⟩
    have heq : allowed (idx i) = Finset.univ.erase (cell i) := by
      ext v
      simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      exact ⟨fun h ↦ ⟨h i rfl, trivial⟩, fun h j hj ↦ (hidx hj) ▸ h.1⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hcard_out : ∀ c ∈ Finset.univ \ S, (allowed c).card = 2 * K := by
    intro c hc
    have heq : allowed c = Finset.univ := by
      ext v
      simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro i hic
      exact absurd (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hic⟩) (Finset.mem_sdiff.1 hc).2
    rw [heq, Finset.card_univ, Fintype.card_fin]
  have hprod_nat :
      (Finset.univ.filter (fun ω : Fin M → Fin (2 * K) ↦
          ∀ i : Fin n, ω (idx i) ≠ cell i)).card =
        (2 * K - 1) ^ n * (2 * K) ^ (M - n) := by
    rw [hfilter, Fintype.card_piFinset, ← Finset.prod_sdiff (Finset.subset_univ S),
      Finset.prod_congr rfl hcard_out, Finset.prod_congr rfl hcard_in, Finset.prod_const,
      Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      hS_card, mul_comm]
  rw [hprod_nat]
  push_cast
  have hfactor : (2 * (K : ℝ) - 1) = (2 * (K : ℝ)) * (1 - 1 / (2 * (K : ℝ))) := by field_simp
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * K), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hfactor,
    mul_pow]
  calc (2 * (K : ℝ)) ^ n * (1 - 1 / (2 * (K : ℝ))) ^ n * (2 * (K : ℝ)) ^ (M - n)
      = ((2 * (K : ℝ)) ^ n * (2 * (K : ℝ)) ^ (M - n)) * (1 - 1 / (2 * (K : ℝ))) ^ n := by ring
    _ = (2 * (K : ℝ)) ^ (n + (M - n)) * (1 - 1 / (2 * (K : ℝ))) ^ n := by rw [← pow_add]
    _ = (2 * (K : ℝ)) ^ M * (1 - 1 / (2 * (K : ℝ))) ^ n := by rw [Nat.add_sub_of_le hn_le_M]

private lemma perCoord_floor_injective {n M : ℕ} (hn : 2 ≤ n) (hM : 4 ≤ M)
    {a : Fin n → ℝ} (ha : StrictAnti a) {m : ℤ}
    {t y : ℝ} (ht_lo : (2 : ℝ) ^ m ≤ t) (ht_hi : t ≤ (2 : ℝ) ^ (m + 1))
    (hM_gt : 7 / minRelGap a < (M : ℝ)) :
    Function.Injective (fun i : Fin n ↦
      perCoord (by omega : 1 ≤ M)
        ⌊(t * (a i - a ⟨n - 1, by omega⟩) + y) /
          (3 * ((2 : ℝ) ^ m * (a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩)) / (M : ℝ))⌋) := by
  set δ : ℝ := minRelGap a
  have hδ_pos : 0 < δ := minRelGap_pos_of_strictAnti hn ha
  set D : ℝ := a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩
  have hD_pos : 0 < D := sub_pos.2 (ha (Fin.mk_lt_mk.2 (by omega)))
  set s₀ : ℝ := (2 : ℝ) ^ m * D
  have hs₀_pos : 0 < s₀ := mul_pos (zpow_pos zero_lt_two m) hD_pos
  set h : ℝ := 3 * s₀ / (M : ℝ)
  have hh_pos : 0 < h := by positivity
  have ht_pos : 0 < t := (zpow_pos zero_lt_two m).trans_le ht_lo
  have hlt_ne : ∀ {i j : Fin n}, i < j →
      perCoord (by omega : 1 ≤ M) ⌊(t * (a i - a ⟨n - 1, by omega⟩) + y) / h⌋ ≠
        perCoord (by omega : 1 ≤ M) ⌊(t * (a j - a ⟨n - 1, by omega⟩) + y) / h⌋ := by
    intro i j hij hEq
    set u : ℤ := ⌊(t * (a i - a ⟨n - 1, by omega⟩) + y) / h⌋
    set v : ℤ := ⌊(t * (a j - a ⟨n - 1, by omega⟩) + y) / h⌋
    have hi_lt : i.1 < n - 1 := by omega
    have haj_le : a j ≤ a ⟨i.1 + 1, by omega⟩ := ha.antitone (Fin.mk_le_mk.2 (by omega))
    have hgap_ai : δ * D ≤ a i - a j := by
      have hmul := (le_div_iff₀ hD_pos).1 (minRelGap_le_div hn a ⟨i.1, hi_lt⟩)
      linarith
    have hdiff_lo : δ * s₀ ≤ t * (a i - a j) := by
      calc δ * s₀ = (2 : ℝ) ^ m * (δ * D) := by dsimp only [s₀]; ring
        _ ≤ t * (a i - a j) := mul_le_mul ht_lo hgap_ai (by positivity) ht_pos.le
    have hdiv_lo : 2 < (t * (a i - a j)) / h := by
      have h1 : (δ * s₀) / h ≤ (t * (a i - a j)) / h :=
        div_le_div_of_nonneg_right hdiff_lo hh_pos.le
      have h2 : (δ * s₀) / h = δ * (M : ℝ) / 3 := by dsimp only [h]; field_simp
      have h3 : 7 < δ * (M : ℝ) := (div_lt_iff₀' hδ_pos).1 hM_gt
      linarith
    have hsub_eq :
        (t * (a i - a ⟨n - 1, by omega⟩) + y) / h -
          (t * (a j - a ⟨n - 1, by omega⟩) + y) / h = t * (a i - a j) / h := by ring
    have hdiff_real_lo : 1 < (u : ℝ) - (v : ℝ) := by
      linarith [Int.lt_floor_add_one ((t * (a i - a ⟨n - 1, by omega⟩) + y) / h),
        Int.floor_le ((t * (a j - a ⟨n - 1, by omega⟩) + y) / h)]
    have hdiam_ai : a i - a j ≤ D := by
      linarith [ha.antitone (Fin.mk_le_mk.2 (by omega) : (⟨0, by omega⟩ : Fin n) ≤ i),
        ha.antitone (Fin.mk_le_mk.2 (by omega) : j ≤ (⟨n - 1, by omega⟩ : Fin n))]
    have hdiff_hi : t * (a i - a j) ≤ 2 * s₀ := by
      have h2m : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [zpow_add_one₀ two_ne_zero]; ring
      calc t * (a i - a j) ≤ (2 : ℝ) ^ (m + 1) * D :=
            mul_le_mul ht_hi hdiam_ai (sub_nonneg.2 (ha.antitone hij.le))
              (zpow_pos zero_lt_two (m + 1)).le
        _ = 2 * s₀ := by rw [h2m]; dsimp only [s₀]; ring
    have hdiv_hi : (t * (a i - a j)) / h ≤ 2 * (M : ℝ) / 3 := by
      have h1 : (t * (a i - a j)) / h ≤ (2 * s₀) / h :=
        div_le_div_of_nonneg_right hdiff_hi hh_pos.le
      have h2 : (2 * s₀) / h = 2 * (M : ℝ) / 3 := by dsimp only [h]; field_simp
      linarith
    have hdiff_real_hi : (u : ℝ) - (v : ℝ) < (M : ℝ) := by
      linarith [Int.floor_le ((t * (a i - a ⟨n - 1, by omega⟩) + y) / h),
        Int.lt_floor_add_one ((t * (a j - a ⟨n - 1, by omega⟩) + y) / h)]
    have hu_v_pos : 0 < u - v := (Int.cast_lt (R := ℝ)).1 (by push_cast; linarith)
    have hu_v_lt : u - v < (M : ℤ) := (Int.cast_lt (R := ℝ)).1 (by push_cast; exact hdiff_real_hi)
    have heq_mod : u % (M : ℤ) = v % (M : ℤ) := by
      have hval : (perCoord (by omega : 1 ≤ M) u).1 = (perCoord (by omega : 1 ≤ M) v).1 :=
        congrArg Fin.val hEq
      dsimp only [perCoord] at hval
      have hu0 : 0 ≤ u % (M : ℤ) := Int.emod_nonneg u (by omega)
      have hv0 : 0 ≤ v % (M : ℤ) := Int.emod_nonneg v (by omega)
      omega
    have hdvd : ((M : ℤ)) ∣ (u - v) := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, heq_mod, sub_self, Int.zero_emod]
    have hle_M : (M : ℤ) ≤ u - v := Int.le_of_dvd hu_v_pos hdvd
    omega
  intro i j hEq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hlt_ne hij hEq
  · exact hlt_ne hji hEq.symm

private lemma grid_approx_Icc {u v δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : x ∈ Set.Icc u v) :
    ∃ k ∈ Finset.range (Nat.floor ((v - u) / δ) + 1), |x - (u + (k : ℝ) * δ)| < δ := by
  have hq_nn : 0 ≤ (x - u) / δ := div_nonneg (sub_nonneg.2 hx.1) hδ.le
  refine ⟨Nat.floor ((x - u) / δ), Finset.mem_range.2 ?_, ?_⟩
  · exact Nat.lt_add_one_iff.2 (Nat.floor_mono (div_le_div_of_nonneg_right
      (sub_le_sub_right hx.2 u) hδ.le))
  · have hlo : (Nat.floor ((x - u) / δ) : ℝ) * δ ≤ x - u := by
      have hmul := mul_le_mul_of_nonneg_right (Nat.floor_le hq_nn) hδ.le
      rwa [div_mul_cancel₀ _ hδ.ne'] at hmul
    have hhi : x - u < ((Nat.floor ((x - u) / δ) : ℝ) + 1) * δ := by
      have hmul := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((x - u) / δ)) hδ
      rwa [div_mul_cancel₀ _ hδ.ne'] at hmul
    exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩

private lemma exists_perUnion_choice_avoiding_grid {n K M : ℕ} (hn2 : 2 ≤ n) (hK_ge128 : 128 ≤ K)
    (hM_ge8 : 8 ≤ M) {a : Fin n → ℝ} (ha_anti : StrictAnti a) {m : ℤ}
    (hh_pos : 0 < 3 * ((2 : ℝ) ^ m * (a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩)) / (M : ℝ))
    (hM_gt : 7 / minRelGap a < (M : ℝ)) (hM_lt : (M : ℝ) < 9 / minRelGap a)
    (hlog_bd : -Real.log (minRelGap a) ≤ (1 / (8 * (K : ℝ))) * (n : ℝ))
    (hnN : 10000 * K ^ 3 + 4 * K ≤ n) :
    let D : ℝ := a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩
    let P : ℝ := 3 * ((2 : ℝ) ^ m * D)
    let h : ℝ := P / (M : ℝ)
    let ηt : ℝ := h / (8 * (K : ℝ) * D)
    let ηy : ℝ := h / (8 * (K : ℝ))
    ∃ ω : Fin M → Fin (2 * K),
      ∀ r ∈ Finset.range (Nat.floor (((2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m) / ηt) + 1),
        ∀ s ∈ Finset.range (Nat.floor (P / ηy) + 1),
          ∃ i : Fin n,
            ω (perCoord (by omega : 1 ≤ M)
              ⌊(((2 : ℝ) ^ m + (r : ℝ) * ηt) * (a i - a ⟨n - 1, by omega⟩) + (s : ℝ) * ηy) /
                h⌋) =
              perWinCell h K hh_pos (by omega : 2 ≤ K)
                (((2 : ℝ) ^ m + (r : ℝ) * ηt) * (a i - a ⟨n - 1, by omega⟩) + (s : ℝ) * ηy) := by
  intro D P h ηt ηy
  set δ : ℝ := minRelGap a
  have hδ_pos : 0 < δ := minRelGap_pos_of_strictAnti hn2 ha_anti
  have hD_pos : 0 < D := sub_pos.2 (ha_anti (Fin.mk_lt_mk.2 (by omega)))
  have hP_pos : 0 < P := mul_pos (by norm_num) (mul_pos (zpow_pos zero_lt_two m) hD_pos)
  have hK_ge2 : 2 ≤ K := by omega
  have hK_pos : (0 : ℝ) < K := by positivity
  have hM_pos : (0 : ℝ) < M := by positivity
  have hηt_pos : 0 < ηt := by positivity
  have hηy_pos : 0 < ηy := by positivity
  let Lt : ℕ := Nat.floor (((2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m) / ηt)
  let Ly : ℕ := Nat.floor (P / ηy)
  let gridT : ℕ → ℝ := fun r ↦ (2 : ℝ) ^ m + (r : ℝ) * ηt
  let gridY : ℕ → ℝ := fun s ↦ (s : ℝ) * ηy
  let G : Finset (ℕ × ℕ) := Finset.range (Lt + 1) ×ˢ Finset.range (Ly + 1)
  let badFin : ℝ → ℝ → Finset (Fin M → Fin (2 * K)) := fun tr ys ↦
    Finset.univ.filter fun ω ↦ ∀ i : Fin n,
      ω (perCoord (by omega : 1 ≤ M) ⌊(tr * (a i - a ⟨n - 1, by omega⟩) + ys) / h⌋) ≠
        perWinCell h K hh_pos hK_ge2 (tr * (a i - a ⟨n - 1, by omega⟩) + ys)
  have hG_card : (G.card : ℝ) ≤ (50 * (K : ℝ) / δ) ^ 2 := by
    have ht_len : (2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m = (2 : ℝ) ^ m := by
      rw [zpow_add_one₀ two_ne_zero]; ring
    have hdiv_t : ((2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m) / ηt = 8 * (K : ℝ) * (M : ℝ) / 3 := by
      rw [ht_len]; dsimp only [ηt, h, P]
      have hK0 : (K : ℝ) ≠ 0 := hK_pos.ne'
      have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'
      have hD0 : D ≠ 0 := hD_pos.ne'
      have h2m0 : (2 : ℝ) ^ m ≠ 0 := (zpow_pos zero_lt_two m).ne'
      field_simp
    have hdiv_y : P / ηy = 8 * (K : ℝ) * (M : ℝ) := by
      dsimp only [ηy, h]
      have hK0 : (K : ℝ) ≠ 0 := hK_pos.ne'
      have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'
      have hP0 : P ≠ 0 := hP_pos.ne'
      field_simp
    have hKM128 : (128 : ℝ) ≤ K := by exact_mod_cast hK_ge128
    have hKM8 : (8 : ℝ) ≤ M := by exact_mod_cast hM_ge8
    have hLt_le : (Lt : ℝ) + 1 ≤ 3 * (K : ℝ) * (M : ℝ) := by
      have hfl : (Lt : ℝ) ≤ 8 * (K : ℝ) * (M : ℝ) / 3 := by
        dsimp only [Lt]; rw [← hdiv_t]
        exact Nat.floor_le (div_nonneg (by rw [ht_len]; exact (zpow_pos zero_lt_two m).le)
          hηt_pos.le)
      nlinarith
    have hLy_le : (Ly : ℝ) + 1 ≤ 9 * (K : ℝ) * (M : ℝ) := by
      have hfl : (Ly : ℝ) ≤ 8 * (K : ℝ) * (M : ℝ) := by
        dsimp only [Ly]; rw [← hdiv_y]
        exact Nat.floor_le (div_nonneg hP_pos.le hηy_pos.le)
      nlinarith
    have hcard_prod : (G.card : ℝ) = ((Lt : ℝ) + 1) * ((Ly : ℝ) + 1) := by
      dsimp only [G]
      rw [Finset.card_product, Finset.card_range, Finset.card_range]
      push_cast; rfl
    rw [hcard_prod]
    calc ((Lt : ℝ) + 1) * ((Ly : ℝ) + 1)
        ≤ (3 * (K : ℝ) * (M : ℝ)) * (9 * (K : ℝ) * (M : ℝ)) :=
          mul_le_mul hLt_le hLy_le (by positivity) (by positivity)
      _ = 27 * (K : ℝ) ^ 2 * (M : ℝ) ^ 2 := by ring
      _ ≤ 27 * (K : ℝ) ^ 2 * (9 / δ) ^ 2 := by gcongr
      _ = 2187 * ((K : ℝ) / δ) ^ 2 := by ring
      _ ≤ 2500 * ((K : ℝ) / δ) ^ 2 := by gcongr; norm_num
      _ = (50 * (K : ℝ) / δ) ^ 2 := by ring
  have hp_nn : 0 ≤ 1 - 1 / (2 * (K : ℝ)) := by
    have : 1 / (2 * (K : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num)
      (by linarith [show (2 : ℝ) ≤ K by exact_mod_cast hK_ge2])
    linarith
  have hbad_card : ∀ p ∈ G,
      ((badFin (gridT p.1) (gridY p.2)).card : ℝ) ≤
        (2 * (K : ℝ)) ^ M * (1 - 1 / (2 * (K : ℝ))) ^ n := by
    intro p hp
    have ht_lo : (2 : ℝ) ^ m ≤ gridT p.1 := by
      dsimp only [gridT]; linarith [mul_nonneg (Nat.cast_nonneg p.1) hηt_pos.le]
    have ht_hi : gridT p.1 ≤ (2 : ℝ) ^ (m + 1) := by
      have hlt_nat : p.1 ≤ Lt :=
        Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1)
      have h2m_le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
        rw [zpow_add_one₀ two_ne_zero]; linarith [(zpow_pos (by norm_num : (0 : ℝ) < 2) m).le]
      have hle_fl : (p.1 : ℝ) ≤ ((2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m) / ηt :=
        (Nat.cast_le.2 hlt_nat).trans (Nat.floor_le (div_nonneg (sub_nonneg.2 h2m_le) hηt_pos.le))
      have hmul := mul_le_mul_of_nonneg_right hle_fl hηt_pos.le
      rw [div_mul_cancel₀ _ hηt_pos.ne'] at hmul
      dsimp only [gridT]; linarith
    have hinj := perCoord_floor_injective hn2 (by omega : 4 ≤ M) ha_anti (y := gridY p.2)
      ht_lo ht_hi hM_gt
    exact (card_avoiding_fin_fun_eq (by omega : 1 ≤ K) _ hinj _).le
  let BadAll : Finset (Fin M → Fin (2 * K)) :=
    G.biUnion fun p ↦ badFin (gridT p.1) (gridY p.2)
  have hBadAll_lt : (BadAll.card : ℝ) < (2 * (K : ℝ)) ^ M := by
    have hcard_union :
        (BadAll.card : ℝ) ≤ ∑ p ∈ G, ((badFin (gridT p.1) (gridY p.2)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum_le :
        ∑ p ∈ G, ((badFin (gridT p.1) (gridY p.2)).card : ℝ) ≤
          (G.card : ℝ) * ((2 * (K : ℝ)) ^ M * (1 - 1 / (2 * (K : ℝ))) ^ n) := by
      calc ∑ p ∈ G, ((badFin (gridT p.1) (gridY p.2)).card : ℝ)
          ≤ ∑ _p ∈ G, ((2 * (K : ℝ)) ^ M * (1 - 1 / (2 * (K : ℝ))) ^ n) :=
            Finset.sum_le_sum hbad_card
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hδ_inv : 1 / δ ≤ Real.exp ((1 / (8 * (K : ℝ))) * (n : ℝ)) := by
      have hlog_inv : Real.log δ⁻¹ ≤ (1 / (8 * (K : ℝ))) * (n : ℝ) := by rwa [Real.log_inv]
      rw [one_div, ← Real.exp_log (inv_pos.2 hδ_pos)]
      exact Real.exp_le_exp.2 hlog_inv
    have hδ_sq : (1 / δ) ^ 2 ≤ Real.exp ((n : ℝ) / (4 * (K : ℝ))) := by
      calc (1 / δ) ^ 2 ≤ (Real.exp ((1 / (8 * (K : ℝ))) * (n : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hδ_inv 2
        _ = Real.exp ((2 : ℕ) * ((1 / (8 * (K : ℝ))) * (n : ℝ))) := (Real.exp_nat_mul _ 2).symm
        _ = Real.exp ((n : ℝ) / (4 * (K : ℝ))) := by congr 1; push_cast; ring
    have hp_exp : (1 - 1 / (2 * (K : ℝ))) ^ n ≤ Real.exp (-(n : ℝ) / (2 * (K : ℝ))) := by
      have h1 : 1 - 1 / (2 * (K : ℝ)) ≤ Real.exp (-(1 / (2 * (K : ℝ)))) := by
        simpa [sub_eq_neg_add] using Real.add_one_le_exp (-(1 / (2 * (K : ℝ))))
      calc (1 - 1 / (2 * (K : ℝ))) ^ n ≤ (Real.exp (-(1 / (2 * (K : ℝ))))) ^ n :=
            pow_le_pow_left₀ hp_nn h1 n
        _ = Real.exp ((n : ℝ) * (-(1 / (2 * (K : ℝ))))) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp (-(n : ℝ) / (2 * (K : ℝ))) := by congr 1; ring
    have hprod_lt : (G.card : ℝ) * (1 - 1 / (2 * (K : ℝ))) ^ n < 1 := by
      have hcomb : (G.card : ℝ) * (1 - 1 / (2 * (K : ℝ))) ^ n ≤
          2500 * (K : ℝ) ^ 2 * Real.exp (-(n : ℝ) / (4 * (K : ℝ))) := by
        calc (G.card : ℝ) * (1 - 1 / (2 * (K : ℝ))) ^ n
            ≤ (50 * (K : ℝ) / δ) ^ 2 * Real.exp (-(n : ℝ) / (2 * (K : ℝ))) :=
              mul_le_mul hG_card hp_exp (pow_nonneg hp_nn n) (by positivity)
          _ = 2500 * (K : ℝ) ^ 2 * ((1 / δ) ^ 2 * Real.exp (-(n : ℝ) / (2 * (K : ℝ)))) := by ring
          _ ≤ 2500 * (K : ℝ) ^ 2 *
                (Real.exp ((n : ℝ) / (4 * (K : ℝ))) * Real.exp (-(n : ℝ) / (2 * (K : ℝ)))) := by
              gcongr
          _ = 2500 * (K : ℝ) ^ 2 * Real.exp (-(n : ℝ) / (4 * (K : ℝ))) := by
              rw [← Real.exp_add]; congr 2; ring
      have hexp_gt : 2500 * (K : ℝ) ^ 2 < Real.exp ((n : ℝ) / (4 * (K : ℝ))) := by
        have hn_real : (10000 * (K : ℝ) ^ 3 + 4 * (K : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hnN
        have hdiv_ge : 2500 * (K : ℝ) ^ 2 + 1 ≤ (n : ℝ) / (4 * (K : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith [Real.add_one_le_exp ((n : ℝ) / (4 * (K : ℝ)))]
      have hlt1 := mul_lt_mul_of_pos_right hexp_gt (Real.exp_pos (-(n : ℝ) / (4 * (K : ℝ))))
      have heq1 :
          Real.exp ((n : ℝ) / (4 * (K : ℝ))) * Real.exp (-(n : ℝ) / (4 * (K : ℝ))) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      linarith
    calc (BadAll.card : ℝ)
        ≤ (G.card : ℝ) * ((2 * (K : ℝ)) ^ M * (1 - 1 / (2 * (K : ℝ))) ^ n) :=
          hcard_union.trans hsum_le
      _ = (2 * (K : ℝ)) ^ M * ((G.card : ℝ) * (1 - 1 / (2 * (K : ℝ))) ^ n) := by ring
      _ < (2 * (K : ℝ)) ^ M * 1 := mul_lt_mul_of_pos_left hprod_lt (pow_pos (by positivity) M)
      _ = (2 * (K : ℝ)) ^ M := mul_one _
  have hBadAll_ne_univ : BadAll ≠ Finset.univ := fun hEq ↦ by
    have hcard_univ : (Finset.univ : Finset (Fin M → Fin (2 * K))).card = (2 * K) ^ M := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hcast : ((BadAll.card : ℕ) : ℝ) = (2 * (K : ℝ)) ^ M := by
      rw [hEq, hcard_univ]; push_cast; rfl
    linarith
  obtain ⟨ω, hω⟩ : ∃ ω : Fin M → Fin (2 * K), ω ∉ BadAll := by
    by_contra hnot; push Not at hnot
    exact hBadAll_ne_univ (Finset.eq_univ_iff_forall.2 hnot)
  refine ⟨ω, fun r hr s hs ↦ ?_⟩
  have hnot_bad : ω ∉ badFin (gridT r) (gridY s) :=
    fun hmem ↦ hω (Finset.mem_biUnion.2 ⟨(r, s), Finset.mem_product.2 ⟨hr, hs⟩, hmem⟩)
  simp only [badFin, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_ne_iff]
    at hnot_bad
  exact hnot_bad

private lemma exists_isClosed_Icc_avoiding_dyadic_band {A : Set ℝ}
    (hgap : ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, 2 ≤ n ∧ ∃ a : Fin n → ℝ, StrictAnti a ∧
      (∀ i, 0 < a i) ∧ Set.range a ⊆ A ∧ -Real.log (minRelGap a) ≤ ε * (n : ℝ))
    (m : ℤ) :
    let K : ℕ := 2 ^ (Int.natAbs m + 7)
    ∃ E : Set ℝ, E ⊆ Set.Icc 0 1 ∧ IsClosed E ∧
      volume (Set.Icc (0 : ℝ) 1 \ E) ≤ ENNReal.ofReal (7 / (K : ℝ)) ∧
      ∀ t ∈ Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), ∀ b : ℝ,
        ¬ ((fun u ↦ t * u + b) '' A ⊆ E) := by
  intro K
  have hK_ge128 : 128 ≤ K := by
    simpa [K] using Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 7 ≤ Int.natAbs m + 7)
  have hK_ge2 : 2 ≤ K := by omega
  let ε : ℝ := 1 / (8 * (K : ℝ))
  let N₀ : ℕ := 10000 * K ^ 3 + 4 * K
  obtain ⟨n, hnN, hn2, a, ha_anti, _, ha_range, hlog_bd⟩ := hgap ε (by positivity) N₀
  set δ : ℝ := minRelGap a
  have hδ_pos : 0 < δ := minRelGap_pos_of_strictAnti hn2 ha_anti
  have hδ_le_one : δ ≤ 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    exact (minRelGap_le_one_div_sub_one hn2 a).trans (div_le_one_of_le₀ hn1 (by positivity))
  set D : ℝ := a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩
  have hD_pos : 0 < D := sub_pos.2 (ha_anti (Fin.mk_lt_mk.2 (by omega)))
  set s₀ : ℝ := (2 : ℝ) ^ m * D
  by_cases hs₀_gt : 1 < s₀
  · refine ⟨Set.Icc 0 1, Subset.rfl, isClosed_Icc,
      by rw [Set.sdiff_self, measure_empty]; exact bot_le, ?_⟩
    intro t ht b hsub
    have h0 := hsub ⟨a ⟨0, by omega⟩, ha_range (Set.mem_range_self _), rfl⟩
    have h1 := hsub ⟨a ⟨n - 1, by omega⟩, ha_range (Set.mem_range_self _), rfl⟩
    have hdiff_le : t * D ≤ 1 := by
      linarith [h0.2, h1.1, show t * D = (t * a ⟨0, by omega⟩ + b) -
        (t * a ⟨n - 1, by omega⟩ + b) by dsimp only [D]; ring]
    exact absurd (mul_le_mul_of_nonneg_right ht.1 hD_pos.le |>.trans hdiff_le) (not_le_of_gt hs₀_gt)
  · push Not at hs₀_gt
    set P : ℝ := 3 * s₀
    have hP_pos : 0 < P := by positivity
    have hP_le3 : P ≤ 3 := by linarith
    set M : ℕ := Nat.ceil (7 / δ) + 1
    have h7_le : (7 : ℝ) ≤ 7 / δ := le_div_self (by norm_num) hδ_pos hδ_le_one
    have hM_ge8 : 8 ≤ M := by
      have h7_nat : 7 ≤ Nat.ceil (7 / δ) := by exact_mod_cast h7_le.trans (Nat.le_ceil _)
      omega
    have hM_pos : (0 : ℝ) < M := by positivity
    have hM_gt : 7 / δ < (M : ℝ) := by
      have hle : 7 / δ ≤ (Nat.ceil (7 / δ) : ℝ) := Nat.le_ceil _
      push_cast [M]
      linarith
    have hM_lt : (M : ℝ) < 9 / δ := by
      have hlt : (Nat.ceil (7 / δ) : ℝ) < 7 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1_le : 1 ≤ 1 / δ := one_le_one_div hδ_pos hδ_le_one
      have h9 : 7 / δ + 2 ≤ 9 / δ := by linarith [show 7 / δ + 2 * (1 / δ) = 9 / δ by ring]
      push_cast [M]
      linarith
    set h : ℝ := P / (M : ℝ)
    have hh_pos : 0 < h := by positivity
    set ηt : ℝ := h / (8 * (K : ℝ) * D)
    set ηy : ℝ := h / (8 * (K : ℝ))
    have hηt_pos : 0 < ηt := by positivity
    have hηy_pos : 0 < ηy := by positivity
    obtain ⟨ω, hω_grid⟩ := exists_perUnion_choice_avoiding_grid hn2 hK_ge128 hM_ge8 ha_anti
      hh_pos hM_gt hM_lt hlog_bd hnN
    let Rset : Set ℝ := perUnion h K M (by omega : 1 ≤ M) ω
    let E : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ Rsetᶜ
    refine ⟨E, Set.inter_subset_left,
      isClosed_Icc.inter (isOpen_perUnion h K M (by omega : 1 ≤ M) ω).isClosed_compl, ?_, ?_⟩
    · have hsdiff_eq : Set.Icc (0 : ℝ) 1 \ E = Rset ∩ Set.Icc (0 : ℝ) 1 := by
        ext x
        simp only [E, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff, not_and, not_not]
        exact ⟨fun ⟨hxI, hx⟩ ↦ ⟨hx hxI, hxI⟩, fun ⟨hxR, hxI⟩ ↦ ⟨hxI, fun _ ↦ hxR⟩⟩
      rw [hsdiff_eq]
      refine (volume_perUnion_inter_Icc_le hh_pos hK_ge2 (by omega : 1 ≤ M) ω).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hh_le : h ≤ 3 / 8 :=
        div_le_div₀ (by norm_num) hP_le3 (by norm_num) (by exact_mod_cast hM_ge8)
      gcongr; linarith
    · intro t ht b hsub
      let y : ℝ := t * a ⟨n - 1, by omega⟩ + b
      let k : ℤ := ⌊y / P⌋
      let y' : ℝ := y - (k : ℝ) * P
      have hy'_mem : y' ∈ Set.Icc 0 P := by
        have hlo : (k : ℝ) * P ≤ y := by
          have hmul := mul_le_mul_of_nonneg_right (Int.floor_le (y / P)) hP_pos.le
          rwa [div_mul_cancel₀ _ hP_pos.ne'] at hmul
        have hhi : y < ((k : ℝ) + 1) * P := by
          have hmul := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (y / P)) hP_pos
          rwa [div_mul_cancel₀ _ hP_pos.ne'] at hmul
        exact ⟨by linarith, by linarith⟩
      obtain ⟨r, hr_mem, hr_dist⟩ := grid_approx_Icc hηt_pos ht
      obtain ⟨s, hs_mem, hs_dist⟩ := grid_approx_Icc hηy_pos hy'_mem
      obtain ⟨i, hi_eq⟩ := hω_grid r hr_mem s (by simpa [sub_zero] using hs_mem)
      let z : ℝ := ((2 : ℝ) ^ m + (r : ℝ) * ηt) * (a i - a ⟨n - 1, by omega⟩) + (s : ℝ) * ηy
      let z' : ℝ := t * (a i - a ⟨n - 1, by omega⟩) + y'
      have ha_diff_nn : 0 ≤ a i - a ⟨n - 1, by omega⟩ :=
        sub_nonneg.2 (ha_anti.antitone (Fin.mk_le_mk.2 (by omega)))
      have ha_diff_le : a i - a ⟨n - 1, by omega⟩ ≤ D :=
        sub_le_sub_right (ha_anti.antitone (Fin.mk_le_mk.2 (by omega))) _
      have hz_dist : |z' - z| < h / (4 * (K : ℝ)) := by
        have h1 : |(t - ((2 : ℝ) ^ m + (r : ℝ) * ηt)) * (a i - a ⟨n - 1, by omega⟩)| ≤ ηt * D := by
          rw [abs_mul, abs_of_nonneg ha_diff_nn]
          exact mul_le_mul hr_dist.le ha_diff_le ha_diff_nn hηt_pos.le
        have h2 : |y' - (s : ℝ) * ηy| < ηy := by simpa using hs_dist
        have hsum_eq : ηt * D + ηy = h / (4 * (K : ℝ)) := by
          have hD0 : D ≠ 0 := hD_pos.ne'
          dsimp only [ηt, ηy]; field_simp; ring
        calc |z' - z|
            = |(t - ((2 : ℝ) ^ m + (r : ℝ) * ηt)) * (a i - a ⟨n - 1, by omega⟩) +
                (y' - (s : ℝ) * ηy)| := by dsimp only [z', z]; ring_nf
          _ ≤ |(t - ((2 : ℝ) ^ m + (r : ℝ) * ηt)) * (a i - a ⟨n - 1, by omega⟩)| +
                |y' - (s : ℝ) * ηy| := abs_add_le _ _
          _ < ηt * D + ηy := add_lt_add_of_le_of_lt h1 h2
          _ = h / (4 * (K : ℝ)) := hsum_eq
      have hz'_in_W : z' ∈ perWindow h K ⌊z / h⌋ (ω (perCoord (by omega : 1 ≤ M) ⌊z / h⌋)) := by
        rw [hi_eq]; exact mem_perWindow_of_abs_sub_lt hh_pos hK_ge2 hz_dist
      have hP_eq : P = (M : ℝ) * h := by
        have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'
        dsimp only [h]; field_simp
      have hshift_in_R : t * a i + b ∈ Rset := by
        have hid : t * a i + b = z' + (k : ℝ) * ((M : ℝ) * h) := by
          rw [← hP_eq]; dsimp only [z', y', y]; ring
        rw [hid]
        exact mem_perUnion_add_mul (by omega : 1 ≤ M) ω (Set.mem_iUnion.2 ⟨⌊z / h⌋, hz'_in_W⟩) k
      exact (hsub ⟨a i, ha_range (Set.mem_range_self _), rfl⟩).2 hshift_in_R

private lemma tsum_int_inv_two_pow_seven :
    (∑' m : ℤ, ENNReal.ofReal (7 / ((2 ^ (Int.natAbs m + 7) : ℕ) : ℝ))) =
      ENNReal.ofReal (21 / 128) := by
  let e : ℤ ≃ ℕ ⊕ ℕ :=
    { toFun := fun m ↦ match m with | Int.ofNat n => Sum.inl n | Int.negSucc k => Sum.inr k
      invFun := fun s ↦ match s with | Sum.inl n => Int.ofNat n | Sum.inr k => Int.negSucc k
      left_inv := fun m ↦ by cases m <;> rfl
      right_inv := fun s ↦ by rcases s with n | k <;> rfl }
  have hterm : ∀ m : ℤ,
      ENNReal.ofReal (7 / ((2 ^ (Int.natAbs m + 7) : ℕ) : ℝ)) =
        ENNReal.ofReal 7 * (2⁻¹ : ℝ≥0∞) ^ (Int.natAbs m + 7) := by
    intro m
    have hreal : 7 / ((2 ^ (Int.natAbs m + 7) : ℕ) : ℝ) =
        7 * (2⁻¹ : ℝ) ^ (Int.natAbs m + 7) := by
      push_cast; rw [inv_pow, div_eq_mul_inv]
    rw [hreal, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos zero_lt_two]
    norm_num
  have h2inv : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]; norm_num
  have h2val : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hgeom : ∀ c : ℕ, (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + c)) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ c * 2) := by
    intro c
    have hsplit : ∀ n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + c) = (2⁻¹ : ℝ≥0∞) ^ c * (2⁻¹ : ℝ≥0∞) ^ n :=
      fun n ↦ by rw [pow_add, mul_comm]
    rw [tsum_congr hsplit, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, h2inv, h2val,
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  have htsum_pow : (∑' m : ℤ, (2⁻¹ : ℝ≥0∞) ^ (Int.natAbs m + 7)) = ENNReal.ofReal (3 / 128) := by
    have h1 := (e.symm.tsum_eq (fun m : ℤ ↦ (2⁻¹ : ℝ≥0∞) ^ (Int.natAbs m + 7))).symm
    have h_inl : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (Int.natAbs (e.symm (Sum.inl n)) + 7)) =
        ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 7) := tsum_congr fun n ↦ rfl
    have h_inr : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (Int.natAbs (e.symm (Sum.inr k)) + 7)) =
        ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 8) := tsum_congr fun k ↦ by
      have hnat : Int.natAbs (e.symm (Sum.inr k)) = k + 1 := rfl
      rw [hnat, add_assoc]
    rw [h1, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable, h_inl, h_inr,
      hgeom 7, hgeom 8, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; norm_num
  rw [tsum_congr hterm, ENNReal.tsum_mul_left, htsum_pow, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; norm_num

end PeriodicDeletionWindows

section KolountzakisTheorem

/-- **Kolountzakis's Avoidance Theorem**: if `A : Set ℝ` contains arbitrarily large strictly
decreasing finite configurations `a : Fin n → ℝ` of positive elements satisfying
`-Real.log (minRelGap a) ≤ ε * n` for every `ε > 0`, then there exists a closed set `E ⊆ [0, 1]`
with `volume E ≥ 1 / 2` that contains no similar copy of `A`. -/
theorem exists_isClosed_Icc_avoiding_of_minRelGap {A : Set ℝ}
    (hgap : ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, 2 ≤ n ∧ ∃ a : Fin n → ℝ, StrictAnti a ∧
      (∀ i, 0 < a i) ∧ Set.range a ⊆ A ∧ -Real.log (minRelGap a) ≤ ε * (n : ℝ)) :
    ∃ E : Set ℝ, E ⊆ Set.Icc 0 1 ∧ IsClosed E ∧ (1 / 2 : ℝ≥0∞) ≤ volume E ∧
      ¬ ContainsSimilarCopy E A := by
  choose Em hEm_sub hEm_closed hEm_diff hEm_avoid using
    fun m : ℤ ↦ exists_isClosed_Icc_avoiding_dyadic_band hgap m
  let Epos : Set ℝ := ⋂ m : ℤ, Em m
  have hEpos_closed : IsClosed Epos := isClosed_iInter hEm_closed
  have hEpos_diff : volume (Set.Icc (0 : ℝ) 1 \ Epos) ≤ ENNReal.ofReal (21 / 128) := by
    have hcov : Set.Icc (0 : ℝ) 1 \ Epos = ⋃ m : ℤ, (Set.Icc (0 : ℝ) 1 \ Em m) := by
      ext x
      simp only [Epos, Set.mem_sdiff, Set.mem_iInter, Set.mem_iUnion, not_forall]
      exact ⟨fun ⟨hxI, m, hm⟩ ↦ ⟨m, hxI, hm⟩, fun ⟨m, hxI, hm⟩ ↦ ⟨hxI, m, hm⟩⟩
    rw [hcov]
    calc volume (⋃ m : ℤ, Set.Icc (0 : ℝ) 1 \ Em m)
        ≤ ∑' m : ℤ, volume (Set.Icc (0 : ℝ) 1 \ Em m) := measure_iUnion_le _
      _ ≤ ∑' m : ℤ, ENNReal.ofReal (7 / ((2 ^ (Int.natAbs m + 7) : ℕ) : ℝ)) :=
          tsum_le_tsum hEm_diff
      _ = ENNReal.ofReal (21 / 128) := tsum_int_inv_two_pow_seven
  let E : Set ℝ := Epos ∩ ((fun x : ℝ ↦ 1 - x) ⁻¹' Epos)
  have hE_closed : IsClosed E :=
    hEpos_closed.inter (hEpos_closed.preimage (continuous_const.sub continuous_id))
  have hE_vol : (1 / 2 : ℝ≥0∞) ≤ volume E := by
    have hsplit : Set.Icc (0 : ℝ) 1 \ E =
        (Set.Icc (0 : ℝ) 1 \ Epos) ∪ ((fun x : ℝ ↦ 1 - x) ⁻¹' (Set.Icc (0 : ℝ) 1 \ Epos)) := by
      ext x
      simp only [E, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, Set.mem_preimage, Set.mem_Icc,
        not_and]
      constructor
      · rintro ⟨⟨hx0, hx1⟩, hxE⟩
        by_cases hxpos : x ∈ Epos
        · exact Or.inr ⟨⟨by linarith, by linarith⟩, hxE hxpos⟩
        · exact Or.inl ⟨⟨hx0, hx1⟩, hxpos⟩
      · rintro (⟨hxI, hxpos⟩ | ⟨⟨h1x0, h1x1⟩, hnxpos⟩)
        · exact ⟨hxI, fun h _ ↦ hxpos h⟩
        · exact ⟨⟨by linarith, by linarith⟩, fun _ h ↦ hnxpos h⟩
    have hneg_diff :
        volume ((fun x : ℝ ↦ 1 - x) ⁻¹' (Set.Icc (0 : ℝ) 1 \ Epos)) ≤
          ENNReal.ofReal (21 / 128) := by
      rw [(Measure.measurePreserving_sub_left volume 1).measure_preimage
        ((measurableSet_Icc.diff hEpos_closed.measurableSet).nullMeasurableSet)]
      exact hEpos_diff
    have hhalf_eq : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two]; simp
    have hE_diff : volume (Set.Icc (0 : ℝ) 1 \ E) ≤ (1 / 2 : ℝ≥0∞) := by
      rw [hsplit]
      calc volume ((Set.Icc (0 : ℝ) 1 \ Epos) ∪
              ((fun x : ℝ ↦ 1 - x) ⁻¹' (Set.Icc (0 : ℝ) 1 \ Epos)))
          ≤ volume (Set.Icc (0 : ℝ) 1 \ Epos) +
              volume ((fun x : ℝ ↦ 1 - x) ⁻¹' (Set.Icc (0 : ℝ) 1 \ Epos)) := measure_union_le _ _
        _ ≤ ENNReal.ofReal (21 / 128) + ENNReal.ofReal (21 / 128) :=
            add_le_add hEpos_diff hneg_diff
        _ = ENNReal.ofReal (42 / 128) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; congr 1; norm_num
        _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal (by norm_num)
        _ = (1 / 2 : ℝ≥0∞) := hhalf_eq.symm
    have hcov : Set.Icc (0 : ℝ) 1 ⊆ E ∪ (Set.Icc (0 : ℝ) 1 \ E) := fun x hx ↦
      by_cases (p := x ∈ E) Or.inl (fun hnot ↦ Or.inr ⟨hx, hnot⟩)
    have hsum : (1 : ℝ≥0∞) ≤ volume E + (1 / 2 : ℝ≥0∞) := by
      calc (1 : ℝ≥0∞) = volume (Set.Icc (0 : ℝ) 1) := by
            rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
        _ ≤ volume (E ∪ (Set.Icc (0 : ℝ) 1 \ E)) := measure_mono hcov
        _ ≤ volume E + volume (Set.Icc (0 : ℝ) 1 \ E) := measure_union_le _ _
        _ ≤ volume E + (1 / 2 : ℝ≥0∞) := add_le_add le_rfl hE_diff
    have hsub : (1 : ℝ≥0∞) - (1 / 2 : ℝ≥0∞) ≤ volume E := tsub_le_iff_right.2 hsum
    have hsub_eq : (1 : ℝ≥0∞) - (1 / 2 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
      have hsub_ofReal :
          ENNReal.ofReal 1 - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_sub 1 (by norm_num)]
        norm_num
      rwa [ENNReal.ofReal_one, ← hhalf_eq] at hsub_ofReal
    exact hsub_eq ▸ hsub
  have hEpos_avoid_pos : ∀ {t b : ℝ}, 0 < t → ¬ ((fun u ↦ t * u + b) '' A ⊆ Epos) := by
    intro t b ht hsub
    set m : ℤ := ⌊Real.log t / Real.log 2⌋
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlo : (m : ℝ) * Real.log 2 ≤ Real.log t := by
      have hmul := mul_le_mul_of_nonneg_right (Int.floor_le (Real.log t / Real.log 2)) hlog2.le
      rwa [div_mul_cancel₀ _ hlog2.ne'] at hmul
    have hhi : Real.log t < ((m : ℝ) + 1) * Real.log 2 := by
      have hmul := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (Real.log t / Real.log 2)) hlog2
      rwa [div_mul_cancel₀ _ hlog2.ne'] at hmul
    have hpow_lo : (2 : ℝ) ^ m ≤ t := by
      rw [← Real.rpow_intCast 2 m, Real.rpow_def_of_pos zero_lt_two, ← Real.exp_log ht]
      exact Real.exp_le_exp.2 (by linarith)
    have hpow_hi : t ≤ (2 : ℝ) ^ (m + 1) := by
      rw [← Real.rpow_intCast 2 (m + 1), Real.rpow_def_of_pos zero_lt_two, ← Real.exp_log ht]
      push_cast; exact Real.exp_le_exp.2 (by linarith)
    exact hEm_avoid m t ⟨hpow_lo, hpow_hi⟩ b (hsub.trans (Set.iInter_subset Em m))
  have hE_avoid : ¬ ContainsSimilarCopy E A := by
    intro hcopy
    rcases containsSimilarCopy_iff.1 hcopy with ⟨t, b, ht, hsub⟩
    rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
    · have hsub_neg : (fun u ↦ (-t) * u + (1 - b)) '' A ⊆ Epos := by
        rintro _ ⟨u, hu, rfl⟩
        have hmem_neg : 1 - (t * u + b) ∈ Epos := (hsub ⟨u, hu, rfl⟩).2
        convert hmem_neg using 1; ring
      exact hEpos_avoid_pos (neg_pos.2 ht_neg) hsub_neg
    · exact hEpos_avoid_pos ht_pos (hsub.trans Set.inter_subset_left)
  exact ⟨E, Set.inter_subset_left.trans ((Set.iInter_subset Em 0).trans (hEm_sub 0)),
    hE_closed, hE_vol, hE_avoid⟩

/-- **Kolountzakis's Minimum-Relative-Gap Criterion**: if `A : Set ℝ` contains arbitrarily large
strictly decreasing finite configurations `a : Fin n → ℝ` of positive elements with
`-Real.log (minRelGap a) ≤ ε * n` for every `ε > 0`, then `A` is not universal in measure. -/
theorem not_isUniversalInMeasure_of_minRelGap {A : Set ℝ}
    (hgap : ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, 2 ≤ n ∧ ∃ a : Fin n → ℝ, StrictAnti a ∧
      (∀ i, 0 < a i) ∧ Set.range a ⊆ A ∧ -Real.log (minRelGap a) ≤ ε * (n : ℝ)) :
    ¬ IsUniversalInMeasure A := by
  intro hU
  obtain ⟨E, _, hE_closed, hE_vol, hE_avoid⟩ := exists_isClosed_Icc_avoiding_of_minRelGap hgap
  exact hE_avoid (hU E hE_closed.measurableSet.nullMeasurableSet
    (lt_of_lt_of_le (by norm_num) hE_vol))

private lemma exists_nat_ge_log_two_mul_le {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n ≥ N, 2 ≤ n ∧ Real.log (2 * (n : ℝ)) ≤ ε * (n : ℝ) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) atTop (𝓝 0) := by
    have hcomp := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      ((tendsto_const_nhds (x := (2 : ℝ))).pos_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def] using hcomp
  have hdiv : Tendsto (fun n : ℕ ↦ Real.log (2 * (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
    have hmul :
        Tendsto (fun n : ℕ ↦ 2 * (Real.log (2 * (n : ℝ)) / (2 * (n : ℝ)))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hlog
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
  obtain ⟨n, hn_ge, hle⟩ :=
    ((eventually_ge_atTop (max N 2)).and (hdiv.eventually (Iic_mem_nhds hε))).exists
  have hn2 : 2 ≤ n := (le_max_right N 2).trans hn_ge
  have hn_pos : (0 : ℝ) < n := by positivity
  exact ⟨n, (le_max_left N 2).trans hn_ge, hn2, (div_le_iff₀ hn_pos).1 hle⟩

private lemma minRelGap_helper_of_separated {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ}
    {L : ℝ} (hL : 0 < L)
    (hstep : ∀ i : Fin (n - 1), L ≤ a ⟨i.1, by omega⟩ - a ⟨i.1 + 1, by omega⟩)
    (hdiam : a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩ ≤ 2 * (n : ℝ) * L) :
    StrictAnti a ∧ -Real.log (minRelGap a) ≤ Real.log (2 * (n : ℝ)) := by
  have ha_anti : StrictAnti a := by
    let g : Fin (n - 1 + 1) → ℝ := fun k ↦ a ⟨k.1, by omega⟩
    have hg : StrictAnti g := Fin.strictAnti_iff_succ_lt.2 fun k ↦ by
      have hk := hstep ⟨k.1, k.isLt⟩
      have h1 : g k.succ = a ⟨k.1 + 1, by omega⟩ := rfl
      have h2 : g k.castSucc = a ⟨k.1, by omega⟩ := rfl
      linarith
    intro i j hij
    exact hg (Fin.mk_lt_mk.2 hij : (⟨i.1, by omega⟩ : Fin (n - 1 + 1)) < ⟨j.1, by omega⟩)
  have hD_pos : 0 < a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩ :=
    sub_pos.2 (ha_anti (Fin.mk_lt_mk.2 (by omega)))
  have hgap_ge : 1 / (2 * (n : ℝ)) ≤ minRelGap a := by
    rw [minRelGap_def]
    simp only [hn, ↓reduceDIte, Finset.le_inf'_iff]
    intro i _
    have hnum := hstep i
    calc 1 / (2 * (n : ℝ)) = L / (2 * (n : ℝ) * L) := by field_simp
      _ ≤ (a ⟨i.1, by omega⟩ - a ⟨i.1 + 1, by omega⟩) /
            (a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩) :=
          div_le_div₀ (hL.le.trans hnum) hnum hD_pos hdiam
  have h1 : Real.log (1 / (2 * (n : ℝ))) ≤ Real.log (minRelGap a) :=
    Real.log_le_log (by positivity) hgap_ge
  rw [one_div, Real.log_inv] at h1
  exact ⟨ha_anti, by linarith⟩

/-- Every null-measurable subset `A : Set ℝ` of strictly positive Lebesgue measure is not
universal in measure. -/
theorem not_isUniversalInMeasure_of_volume_pos {A : Set ℝ}
    (hAmeas : NullMeasurableSet A volume) (hApos : 0 < volume A) :
    ¬ IsUniversalInMeasure A := by
  have hsplit : ∃ B : Set ℝ, B ⊆ Set.Ioi 0 ∧ NullMeasurableSet B volume ∧ 0 < volume B ∧
      (IsUniversalInMeasure A → IsUniversalInMeasure B) := by
    by_cases hpos_gt : 0 < volume (A ∩ Set.Ioi 0)
    · exact ⟨A ∩ Set.Ioi 0, Set.inter_subset_right,
        hAmeas.inter measurableSet_Ioi.nullMeasurableSet, hpos_gt,
        fun hU ↦ hU.anti Set.inter_subset_left⟩
    · have hzero_gt : volume (A ∩ Set.Ioi 0) = 0 := le_antisymm (not_lt.1 hpos_gt) zero_le
      have hneg_pos : 0 < volume (A ∩ Set.Iio 0) := by
        by_contra hnot
        have hzero_lt : volume (A ∩ Set.Iio 0) = 0 := le_antisymm (not_lt.1 hnot) zero_le
        have hcov : A ⊆ (A ∩ Set.Ioi 0) ∪ (A ∩ Set.Iio 0) ∪ {0} := fun x hx ↦ by
          rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
          · exact Or.inl (Or.inr ⟨hx, hxlt⟩)
          · exact Or.inr (Set.mem_singleton 0)
          · exact Or.inl (Or.inl ⟨hx, hxgt⟩)
        have hvol0 : volume A = 0 := by
          refine le_antisymm ?_ zero_le
          calc volume A
              ≤ volume ((A ∩ Set.Ioi 0) ∪ (A ∩ Set.Iio 0) ∪ {0}) := measure_mono hcov
            _ ≤ volume ((A ∩ Set.Ioi 0) ∪ (A ∩ Set.Iio 0)) + volume ({0} : Set ℝ) :=
                measure_union_le _ _
            _ ≤ (volume (A ∩ Set.Ioi 0) + volume (A ∩ Set.Iio 0)) + volume ({0} : Set ℝ) :=
                add_le_add_left (measure_union_le _ _) _
            _ = 0 := by rw [hzero_gt, hzero_lt, Real.volume_singleton]; simp
        exact hApos.ne' hvol0
      let B : Set ℝ := Neg.neg ⁻¹' (A ∩ Set.Iio 0)
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hB_meas : NullMeasurableSet B volume :=
        (hAmeas.inter measurableSet_Iio.nullMeasurableSet).preimage hmp.quasiMeasurePreserving
      have hB_vol : 0 < volume B := by
        rw [hmp.measure_preimage (hAmeas.inter measurableSet_Iio.nullMeasurableSet)]
        exact hneg_pos
      refine ⟨B, fun x hx ↦ neg_lt_zero.1 hx.2, hB_meas, hB_vol, fun hU E hEm hEp ↦ ?_⟩
      rcases containsSimilarCopy_iff.1 (hU E hEm hEp) with ⟨c, b, hc, hsub⟩
      refine containsSimilarCopy_iff.2 ⟨-c, b, neg_ne_zero.2 hc, ?_⟩
      rintro _ ⟨x, hxB, rfl⟩
      have hmem : c * (-x) + b ∈ E := hsub ⟨-x, hxB.1, rfl⟩
      convert hmem using 1; ring
  obtain ⟨B, hB_pos_sub, hB_meas, hB_vol, hB_imp⟩ := hsplit
  intro hU
  obtain ⟨s, hsB, hdens⟩ := Real.exists_density_one_point_of_volume_pos hB_meas hB_vol
  have hs_pos : 0 < s := hB_pos_sub hsB
  refine not_isUniversalInMeasure_of_minRelGap (A := B) ?_ (hB_imp hU)
  intro ε hε N
  obtain ⟨n, hnN, hn2, hlog_eps⟩ := exists_nat_ge_log_two_mul_le hε N
  let α : ℝ := 1 / (2 * (n : ℝ))
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := div_le_one_of_le₀ (by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith) (by positivity)
  have hratio_lt : ENNReal.ofReal (1 - α) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2
      (sub_lt_self 1 (by dsimp only [α]; positivity))
  obtain ⟨r, hratio, hr0, _⟩ :=
    ((hdens.eventually (Ioi_mem_nhds hratio_lt)).and (Ioo_mem_nhdsGT hs_pos)).exists
  have hdiff_lt : volume (Metric.closedBall s r \ B) < ENNReal.ofReal (r / (n : ℝ)) := by
    have heq : 2 * α * r = r / (n : ℝ) := by
      dsimp only [α]; have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp
    exact heq ▸ volume_closedBall_sdiff_lt hB_meas hr0 hα0 hα1 hratio
  let L : ℝ := r / (n : ℝ)
  have hL_pos : 0 < L := by positivity
  let J : Fin n → Set ℝ := fun j ↦
    Set.Icc (s - r + 2 * (j : ℝ) * L) (s - r + (2 * (j : ℝ) + 1) * L)
  have hJ_sub : ∀ j : Fin n, J j ⊆ Metric.closedBall s r := fun j x hx ↦ by
    rw [Real.closedBall_eq_Icc, Set.mem_Icc]
    have hj_lt : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hmul_le : (2 * (j : ℝ) + 1) * L ≤ 2 * r := by
      calc (2 * (j : ℝ) + 1) * L ≤ (2 * (n : ℝ)) * L :=
            mul_le_mul_of_nonneg_right (by linarith) hL_pos.le
        _ = 2 * r := by dsimp only [L]; field_simp
    have hj_nn : 0 ≤ 2 * (j : ℝ) * L := by positivity
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hJ_ne : ∀ j : Fin n, (B ∩ J j).Nonempty := fun j ↦ by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub_diff : J j ⊆ Metric.closedBall s r \ B := fun x hx ↦ ⟨hJ_sub j hx, fun hxB ↦ by
      have hmem : x ∈ B ∩ J j := ⟨hxB, hx⟩
      rw [hempty] at hmem; exact hmem⟩
    have hvol_J : volume (J j) = ENNReal.ofReal L := by rw [Real.volume_Icc]; congr 1; ring
    have hle := (measure_mono hsub_diff).trans_lt hdiff_lt
    rw [hvol_J] at hle
    exact hle.false
  choose x hx using hJ_ne
  let a : Fin n → ℝ := fun i ↦ x ⟨n - 1 - i.1, by omega⟩
  have hstep : ∀ i : Fin (n - 1), L ≤ a ⟨i.1, by omega⟩ - a ⟨i.1 + 1, by omega⟩ := fun i ↦ by
    have hx_hi := (hx ⟨n - 1 - i.1, by omega⟩).2
    have hx_lo := (hx ⟨n - 1 - (i.1 + 1), by omega⟩).2
    have hcast : ((n - 1 - i.1 : ℕ) : ℝ) = ((n - 1 - (i.1 + 1) : ℕ) : ℝ) + 1 := by
      have h1 : n - 1 - i.1 = n - 1 - (i.1 + 1) + 1 := by omega
      rw [h1]; push_cast; ring
    dsimp only [a, J] at hx_hi hx_lo ⊢
    rw [hcast] at hx_hi
    linarith [hx_hi.1, hx_lo.2]
  have hdiam : a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩ ≤ 2 * (n : ℝ) * L := by
    have h0 := hJ_sub ⟨n - 1 - 0, by omega⟩ (hx ⟨n - 1 - 0, by omega⟩).2
    have h1 := hJ_sub ⟨n - 1 - (n - 1), by omega⟩ (hx ⟨n - 1 - (n - 1), by omega⟩).2
    rw [Real.closedBall_eq_Icc, Set.mem_Icc] at h0 h1
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [show 2 * (n : ℝ) * L = 2 * r by dsimp only [L]; field_simp]
    dsimp only [a]
    linarith [h0.2, h1.1]
  obtain ⟨ha_anti, hlog_le⟩ := minRelGap_helper_of_separated hn2 hL_pos hstep hdiam
  exact ⟨n, hnN, hn2, a, ha_anti, fun i ↦ hB_pos_sub (hx ⟨n - 1 - i.1, by omega⟩).1,
    by rintro _ ⟨i, rfl⟩; exact (hx ⟨n - 1 - i.1, by omega⟩).1, hlog_le.trans hlog_eps⟩

/-- **Kolountzakis's Ratio-One Criterion**: if `a : ℕ → ℝ` is strictly decreasing with positive
terms satisfying `a n → 0` and `a (n + 1) / a n → 1`, then `Set.range a` is not universal in
measure. -/
theorem not_isUniversalInMeasure_of_tendsto_div_one {a : ℕ → ℝ} (hanti : StrictAnti a)
    (hpos : ∀ n, 0 < a n) (htend0 : Tendsto a atTop (𝓝 0))
    (hratio : Tendsto (fun n ↦ a (n + 1) / a n) atTop (𝓝 1)) :
    ¬ IsUniversalInMeasure (Set.range a) := by
  classical
  refine not_isUniversalInMeasure_of_minRelGap ?_
  intro ε hε N
  obtain ⟨n, hnN, hn2, hlog_eps⟩ := exists_nat_ge_log_two_mul_le hε N
  have hlt_ratio : 1 - 1 / (3 * (n : ℝ)) < 1 := by
    have hden : (0 : ℝ) < 3 * (n : ℝ) := by positivity
    linarith [one_div_pos.2 hden]
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hratio.eventually (Ioi_mem_nhds hlt_ratio))
  let M : ℝ := a K₀
  have hM_pos : 0 < M := hpos K₀
  let L : ℝ := M / (2 * (n : ℝ))
  have hL_pos : 0 < L := by positivity
  have hstep_bd : ∀ k ≥ K₀, a k - a (k + 1) < M / (3 * (n : ℝ)) := fun k hk ↦ by
    have hak_pos : 0 < a k := hpos k
    have hak0 : a k ≠ 0 := hak_pos.ne'
    have hmul : 1 - a (k + 1) / a k < 1 / (3 * (n : ℝ)) := by linarith [hK₀ k hk]
    calc a k - a (k + 1) = a k * (1 - a (k + 1) / a k) := by field_simp
      _ < a k * (1 / (3 * (n : ℝ))) := mul_lt_mul_of_pos_left hmul hak_pos
      _ ≤ M * (1 / (3 * (n : ℝ))) := mul_le_mul_of_nonneg_right (hanti.antitone hk) (by positivity)
      _ = M / (3 * (n : ℝ)) := by ring
  have hnet : ∀ u v : ℝ, 0 < u → u + L ≤ v → v ≤ M → ∃ k ≥ K₀, a k ∈ Set.Icc u v := by
    intro u v hu huv hvM
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (htend0.eventually (Iio_mem_nhds hu))
    have hk₁_lt : a (max K₀ K₁) < u := hK₁ _ (le_max_right K₀ K₁)
    have hex : ∃ k : ℕ, K₀ ≤ k ∧ a k ≤ v := ⟨max K₀ K₁, le_max_left K₀ K₁, by linarith⟩
    let k : ℕ := Nat.find hex
    have hk_spec : K₀ ≤ k ∧ a k ≤ v := Nat.find_spec hex
    refine ⟨k, hk_spec.1, ?_, hk_spec.2⟩
    by_cases hk_eq : k = K₀
    · rw [hk_eq]; linarith
    · have hk_gt : K₀ < k := lt_of_le_of_ne hk_spec.1 (Ne.symm hk_eq)
      have hkm_not : ¬ (K₀ ≤ k - 1 ∧ a (k - 1) ≤ v) := Nat.find_min hex (by omega)
      have hkm_gt : v < a (k - 1) := by by_contra hle; exact hkm_not ⟨by omega, not_lt.1 hle⟩
      have hgap_km := hstep_bd (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at hgap_km
      have hL_gt : M / (3 * (n : ℝ)) < L := by
        dsimp only [L]
        refine div_lt_div_of_pos_left hM_pos (by positivity) ?_
        have hn_pos : (0 : ℝ) < n := by positivity
        linarith
      linarith
  have hpick : ∀ j : Fin n, ∃ x ∈ Set.range a,
      x ∈ Set.Icc (M - (2 * (j : ℝ) + 1) * L) (M - 2 * (j : ℝ) * L) := fun j ↦ by
    have hj_lt : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    have hu_pos : 0 < M - (2 * (j : ℝ) + 1) * L := by
      have hle : (2 * (j : ℝ) + 1) * L ≤ (2 * (n : ℝ) - 1) * L :=
        mul_le_mul_of_nonneg_right (by linarith) hL_pos.le
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have heq : (2 * (n : ℝ) - 1) * L = M - L := by dsimp only [L]; field_simp
      linarith
    have hvM : M - 2 * (j : ℝ) * L ≤ M := by
      have : 0 ≤ 2 * (j : ℝ) * L := by positivity
      linarith
    obtain ⟨k, _, hmem⟩ := hnet _ _ hu_pos (by linarith) hvM
    exact ⟨a k, Set.mem_range_self k, hmem⟩
  choose b hb_range hb_mem using hpick
  have hstep : ∀ i : Fin (n - 1), L ≤ b ⟨i.1, by omega⟩ - b ⟨i.1 + 1, by omega⟩ := fun i ↦ by
    have hlo := (hb_mem ⟨i.1, by omega⟩).1
    have hhi := (hb_mem ⟨i.1 + 1, by omega⟩).2
    push_cast at hhi hlo
    linarith
  have hdiam : b ⟨0, by omega⟩ - b ⟨n - 1, by omega⟩ ≤ 2 * (n : ℝ) * L := by
    have h0 : b ⟨0, by omega⟩ ≤ M := by simpa using (hb_mem ⟨0, by omega⟩).2
    have h1 := (hb_mem ⟨n - 1, by omega⟩).1
    have hn_le : 2 * (((n - 1 : ℕ) : ℝ)) + 1 ≤ 2 * (n : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    have hmul_le := mul_le_mul_of_nonneg_right hn_le hL_pos.le
    linarith
  obtain ⟨hb_anti, hlog_le⟩ := minRelGap_helper_of_separated hn2 hL_pos hstep hdiam
  refine ⟨n, hnN, hn2, b, hb_anti, fun i ↦ ?_, by rintro _ ⟨i, rfl⟩; exact hb_range i,
    hlog_le.trans hlog_eps⟩
  rcases hb_range i with ⟨k, hk⟩
  exact hk ▸ hpos k

/-- Concrete witness: the harmonic reciprocal sequence `{1 / (n + 1) | n : ℕ}` is not universal
in measure. -/
theorem not_isUniversalInMeasure_inv_nat_succ :
    ¬ IsUniversalInMeasure (Set.range fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
  have hanti : StrictAnti (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := fun m n hmn ↦
    one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 1)
  have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun _ ↦ by positivity
  have htend0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : Tendsto
      (fun n : ℕ ↦ (1 / (((n + 1 : ℕ) : ℝ) + 1)) / (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    have hadd2 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hbase : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using
        hbase.comp (tendsto_add_atTop_nat 1)
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hadd2
    rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    push_cast
    have hn2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp; ring
  exact not_isUniversalInMeasure_of_tendsto_div_one hanti hpos htend0 hratio

end KolountzakisTheorem

end PaperLib.MeasureTheory
