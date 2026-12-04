module

public import PaperLib.Analysis.HarmonicAnalysis.NontangentialMaximal
public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelLocalGreen
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution

/-!
# Dahlberg Good-Lambda Inequality for the Lusin Area Integral

This module defines the truncated Lusin area integral `truncArea` / `truncAreaSq` on a
`SmoothStarDomain`, proves its Fubini/Tonelli comparison with the weighted gradient integral,
establishes the uniform localized Green-function energy bound and harmonic-measure comparison,
and proves the Dahlberg good-$\lambda$ inequality `exists_good_lambda_area_ntMax` comparing
`truncArea` to the nontangential maximal function `PaperLib.Analysis.HarmonicAnalysis.ntMax`.
-/

open Filter InnerProductSpace MeasureTheory Metric PaperLib.Analysis.HarmonicAnalysis Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MeasureTheory

/-! ### Part 1: Truncated Lusin Area Integral and Lower Semicontinuity -/

/-- Squared truncated Lusin area integral of a vector field `H` at `Q` with aperture `β` and
lower truncation height `s`. -/
public def truncAreaSq (D : SmoothStarDomain) (β s : ℝ) (H : Euclid3 → Euclid3)
    (Q : Euclid3) : ℝ≥0∞ :=
  ∫⁻ y in ntCone D.openSet β Q ∩ {y | s < Metric.infDist y D.openSetᶜ},
    ENNReal.ofReal ((Metric.infDist y D.openSetᶜ)⁻¹ * ‖H y‖ ^ 2)

/-- Truncated Lusin area integral `S_{β, s}(H)(Q)` as a nonnegative real number. -/
public def truncArea (D : SmoothStarDomain) (β s : ℝ) (H : Euclid3 → Euclid3)
    (Q : Euclid3) : ℝ :=
  Real.sqrt (truncAreaSq D β s H Q).toReal

@[simp] public lemma truncArea_nonneg (D : SmoothStarDomain) (β s : ℝ)
    (H : Euclid3 → Euclid3) (Q : Euclid3) : 0 ≤ truncArea D β s H Q :=
  Real.sqrt_nonneg _

private lemma truncAreaSq_ne_top (D : SmoothStarDomain) {β s : ℝ} (hs : 0 < s)
    {H : Euclid3 → Euclid3} (hH_c : ContinuousOn H (closure D.openSet)) (Q : Euclid3) :
    truncAreaSq D β s H Q ≠ ⊤ := by
  obtain ⟨M_H, hMH⟩ := D.isCompact_closure_openSet.exists_bound_of_continuousOn hH_c
  have hMH_nn : 0 ≤ M_H := (norm_nonneg (H 0)).trans (hMH 0 (subset_closure D.zero_mem_openSet))
  have hmeas_lt : volume (ntCone D.openSet β Q ∩ {y | s < Metric.infDist y D.openSetᶜ}) < ⊤ :=
    (measure_mono (inter_subset_left.trans fun y hy ↦
      subset_closure ((mem_ntCone_iff_norm D.openSet _ _ _).mp hy).1)).trans_lt
      D.isCompact_closure_openSet.measure_lt_top
  have hle : truncAreaSq D β s H Q ≤
      ENNReal.ofReal (s⁻¹ * M_H ^ 2) *
        volume (ntCone D.openSet β Q ∩ {y | s < Metric.infDist y D.openSetᶜ}) := by
    have hopen : IsOpen (ntCone D.openSet β Q ∩ {y | s < Metric.infDist y D.openSetᶜ}) :=
      (isOpen_ntCone D.isOpen_openSet β Q).inter
        (isOpen_lt continuous_const (Metric.continuous_infDist_pt D.openSetᶜ))
    calc truncAreaSq D β s H Q
        ≤ ∫⁻ _ in ntCone D.openSet β Q ∩ {y | s < Metric.infDist y D.openSetᶜ},
            ENNReal.ofReal (s⁻¹ * M_H ^ 2) := by
          refine setLIntegral_mono_ae' hopen.measurableSet ?_
          filter_upwards with y hy
          refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ (sq_nonneg _) (inv_nonneg.mpr hs.le))
          · exact inv_anti₀ hs hy.2.le
          · exact pow_le_pow_left₀ (norm_nonneg _)
              (hMH y (subset_closure ((mem_ntCone_iff_norm D.openSet _ _ _).mp hy.1).1)) 2
      _ = ENNReal.ofReal (s⁻¹ * M_H ^ 2) *
            volume (ntCone D.openSet β Q ∩ {y | s < Metric.infDist y D.openSetᶜ}) :=
          setLIntegral_const ..
  exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmeas_lt)).ne

public lemma ofReal_truncArea_sq (D : SmoothStarDomain) {β s : ℝ} (hs : 0 < s)
    {H : Euclid3 → Euclid3} (hH_c : ContinuousOn H (closure D.openSet)) (Q : Euclid3) :
    ENNReal.ofReal (truncArea D β s H Q ^ 2) = truncAreaSq D β s H Q := by
  dsimp only [truncArea]
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (truncAreaSq_ne_top D hs hH_c Q)]

private lemma lt_truncArea_iff (D : SmoothStarDomain) {β s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {H : Euclid3 → Euclid3} (hH_c : ContinuousOn H (closure D.openSet)) (Q : Euclid3) :
    t < truncArea D β s H Q ↔ ENNReal.ofReal (t ^ 2) < truncAreaSq D β s H Q := by
  have hfin := truncAreaSq_ne_top D (β := β) hs hH_c Q
  dsimp only [truncArea]
  constructor
  · intro h
    have hsq : t ^ 2 < (truncAreaSq D β s H Q).toReal := by
      have h1 : t ^ 2 < (Real.sqrt (truncAreaSq D β s H Q).toReal) ^ 2 :=
        pow_lt_pow_left₀ h ht.le two_ne_zero
      rwa [Real.sq_sqrt ENNReal.toReal_nonneg] at h1
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (sq_nonneg _) hsq) |>.mpr hsq
  · intro h
    rw [← ENNReal.ofReal_toReal hfin] at h
    have hsq : t ^ 2 < (truncAreaSq D β s H Q).toReal :=
      (ENNReal.ofReal_lt_ofReal_iff (by
        by_contra! h0
        have hle : (truncAreaSq D β s H Q).toReal = 0 := le_antisymm h0 ENNReal.toReal_nonneg
        rw [hle, ENNReal.ofReal_zero] at h
        exact not_lt_zero h)).mp h
    calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht.le).symm
      _ < Real.sqrt (truncAreaSq D β s H Q).toReal := Real.sqrt_lt_sqrt (sq_nonneg _) hsq

private lemma isOpen_setOf_lt_truncAreaSq (D : SmoothStarDomain) {β s : ℝ} (hβ : 0 < β)
    (hs : 0 < s) {H : Euclid3 → Euclid3} (hH_m : Measurable H) (t : ℝ≥0∞) :
    IsOpen {Q : Euclid3 | t < truncAreaSq D β s H Q} := by
  rw [Metric.isOpen_iff]
  intro Q₀ hQ₀
  let f : Euclid3 → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((Metric.infDist y D.openSetᶜ)⁻¹ * ‖H y‖ ^ 2)
  have hf_m : Measurable f :=
    (((Metric.continuous_infDist_pt D.openSetᶜ).measurable.inv).mul
      (hH_m.norm.pow_const 2)).ennreal_ofReal
  let β_seq : ℕ → ℝ := fun n ↦ β * (1 - 1 / ((n : ℝ) + 2))
  let A : ℕ → Set Euclid3 :=
    fun n ↦ ntCone D.openSet (β_seq n) Q₀ ∩ {y | s < Metric.infDist y D.openSetᶜ}
  have hA_m : ∀ n, MeasurableSet (A n) := fun n ↦
    ((isOpen_ntCone D.isOpen_openSet (β_seq n) Q₀).inter
      (isOpen_lt continuous_const (Metric.continuous_infDist_pt D.openSetᶜ))).measurableSet
  have hA_mono : Monotone A := fun m n hmn y hy ↦ by
    have hnt := (mem_ntCone_iff_norm D.openSet _ _ _).mp hy.1
    refine ⟨(mem_ntCone_iff_norm D.openSet _ _ _).mpr ⟨hnt.1, lt_of_lt_of_le hnt.2 ?_⟩, hy.2⟩
    have hβle : β_seq m ≤ β_seq n := by
      dsimp only [β_seq]
      have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
      nlinarith only [hβ, h1]
    exact mul_le_mul_of_nonneg_right hβle Metric.infDist_nonneg
  have hA_union :
      (⋃ n : ℕ, A n) = ntCone D.openSet β Q₀ ∩ {y | s < Metric.infDist y D.openSetᶜ} := by
    ext y
    simp only [mem_iUnion, mem_inter_iff, mem_ntCone_iff_norm, mem_ofPred_eq, A]
    constructor
    · rintro ⟨n, ⟨hyD, hlt⟩, hsy⟩
      have hβlt : β_seq n < β := by
        dsimp only [β_seq]
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        nlinarith only [hβ, hpos]
      exact ⟨⟨hyD, hlt.trans (mul_lt_mul_of_pos_right hβlt (hs.trans hsy))⟩, hsy⟩
    · rintro ⟨⟨hyD, hlt⟩, hsy⟩
      have hδ_pos : 0 < Metric.infDist y D.openSetᶜ := hs.trans hsy
      have hgap : 0 < β * Metric.infDist y D.openSetᶜ - ‖y - Q₀‖ := by linarith only [hlt]
      obtain ⟨n, hn⟩ := exists_nat_gt (β * Metric.infDist y D.openSetᶜ /
        (β * Metric.infDist y D.openSetᶜ - ‖y - Q₀‖))
      refine ⟨n, ⟨hyD, ?_⟩, hsy⟩
      dsimp only [β_seq]
      have hn2 : β * Metric.infDist y D.openSetᶜ /
          (β * Metric.infDist y D.openSetᶜ - ‖y - Q₀‖) < (n : ℝ) + 2 := by
        linarith only [hn]
      have h1 : β * Metric.infDist y D.openSetᶜ <
          ((n : ℝ) + 2) * (β * Metric.infDist y D.openSetᶜ - ‖y - Q₀‖) :=
        (div_lt_iff₀ hgap).mp hn2
      have h2 : 1 / ((n : ℝ) + 2) * (β * Metric.infDist y D.openSetᶜ) <
          β * Metric.infDist y D.openSetᶜ - ‖y - Q₀‖ := by
        rw [one_div, inv_mul_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        linarith only [h1]
      linarith only [h2]
  have hsup : truncAreaSq D β s H Q₀ = ⨆ n : ℕ, truncAreaSq D (β_seq n) s H Q₀ := by
    dsimp only [truncAreaSq]
    rw [← hA_union, ← lintegral_indicator (MeasurableSet.iUnion hA_m)]
    have hfun : (⋃ n : ℕ, A n).indicator f = fun y ↦ ⨆ n : ℕ, (A n).indicator f y := by
      ext y
      by_cases hy : y ∈ ⋃ n : ℕ, A n
      · rw [indicator_of_mem hy]
        obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hy
        refine le_antisymm ?_ (iSup_le fun n ↦ indicator_le_self' (fun _ _ ↦ zero_le) y)
        exact le_iSup_of_le n₀ (by rw [indicator_of_mem hn₀])
      · rw [indicator_of_notMem hy]
        have h0 : ∀ n, (A n).indicator f y = 0 := fun n ↦
          indicator_of_notMem (fun h ↦ hy (mem_iUnion.mpr ⟨n, h⟩)) _
        simp [h0]
    rw [hfun, lintegral_iSup (fun n ↦ hf_m.indicator (hA_m n))]
    · exact iSup_congr fun n ↦ lintegral_indicator (hA_m n) f
    · intro m n hmn y
      exact indicator_le_indicator_of_subset (hA_mono hmn) (fun _ ↦ zero_le) y
  rw [mem_ofPred_eq, hsup, lt_iSup_iff] at hQ₀
  obtain ⟨n, hn⟩ := hQ₀
  set r : ℝ := (β / ((n : ℝ) + 2)) * s
  refine ⟨r, by positivity, fun Q hQ ↦ ?_⟩
  have hdist : ‖Q₀ - Q‖ < r := by
    rw [mem_ball, dist_comm, dist_eq_norm] at hQ; exact hQ
  have hsub : A n ⊆ ntCone D.openSet β Q ∩ {y | s < Metric.infDist y D.openSetᶜ} := fun y hy ↦ by
    have hnt := (mem_ntCone_iff_norm D.openSet _ _ _).mp hy.1
    refine ⟨(mem_ntCone_iff_norm D.openSet _ _ _).mpr ⟨hnt.1, ?_⟩, hy.2⟩
    have htri : ‖y - Q‖ ≤ ‖y - Q₀‖ + ‖Q₀ - Q‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y - Q₀) (Q₀ - Q)
    have hr_lt : r < (β / ((n : ℝ) + 2)) * Metric.infDist y D.openSetᶜ :=
      mul_lt_mul_of_pos_left hy.2 (by positivity)
    have hsum : β_seq n * Metric.infDist y D.openSetᶜ +
        (β / ((n : ℝ) + 2)) * Metric.infDist y D.openSetᶜ = β * Metric.infDist y D.openSetᶜ := by
      dsimp only [β_seq]; ring
    linarith only [htri, hnt.2, hdist, hr_lt, hsum]
  exact hn.trans_le (lintegral_mono_set hsub)

private lemma measurable_truncAreaSq (D : SmoothStarDomain) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    {H : Euclid3 → Euclid3} (hH_m : Measurable H) :
    Measurable (truncAreaSq D β s H) :=
  (lowerSemicontinuous_iff_isOpen_preimage.mpr fun t ↦
    isOpen_setOf_lt_truncAreaSq D hβ hs hH_m t).measurable

public lemma measurable_truncArea (D : SmoothStarDomain) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    {H : Euclid3 → Euclid3} (hH_m : Measurable H) :
    Measurable (truncArea D β s H) :=
  Real.continuous_sqrt.measurable.comp
    (ENNReal.measurable_toReal.comp (measurable_truncAreaSq D hβ hs hH_m))

private lemma isOpen_setOf_lt_truncArea (D : SmoothStarDomain) {β s t : ℝ} (hβ : 0 < β)
    (hs : 0 < s) (ht : 0 < t) {H : Euclid3 → Euclid3}
    (hH_c : ContinuousOn H (closure D.openSet)) (hH_m : Measurable H) :
    IsOpen {Q : Euclid3 | t < truncArea D β s H Q} := by
  have heq : {Q : Euclid3 | t < truncArea D β s H Q} =
      {Q : Euclid3 | ENNReal.ofReal (t ^ 2) < truncAreaSq D β s H Q} := by
    ext Q; exact lt_truncArea_iff D hs ht hH_c Q
  rw [heq]
  exact isOpen_setOf_lt_truncAreaSq D hβ hs hH_m (ENNReal.ofReal (t ^ 2))

/-! ### Part 2: Tonelli Cone-Volume Equivalence and Aperture Comparison -/

private lemma exists_frontier_dist_eq_infDist (D : SmoothStarDomain) {y : Euclid3}
    (hy : y ∈ D.openSet) :
    ∃ Q ∈ frontier D.openSet, dist y Q = Metric.infDist y D.openSetᶜ := by
  have hθ0 : (EuclideanSpace.single 0 (1 : ℝ) : Euclid3) ∈ sphere (0 : Euclid3) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp
  let P₀ : Euclid3 := D.bdryMap ⟨EuclideanSpace.single 0 1, hθ0⟩
  have hP₀_fr : P₀ ∈ frontier D.openSet := D.bdryMap_mem_frontier _
  have hP₀_compl : P₀ ∈ D.openSetᶜ := (D.isOpen_openSet.frontier_eq ▸ hP₀_fr).2
  have hδ_le : Metric.infDist y D.openSetᶜ ≤ D.rMax := by
    have h1 := D.infDist_compl_le hy
    have h2 : 0 ≤ D.gauge y := D.gauge_nonneg y
    nlinarith only [h1, h2, D.rMax_pos]
  let K : Set Euclid3 := D.openSetᶜ ∩ closedBall y (D.rMax + 1)
  have hK_comp : IsCompact K :=
    (isCompact_closedBall y (D.rMax + 1)).of_isClosed_subset
      (D.isOpen_openSet.isClosed_compl.inter isClosed_closedBall) inter_subset_right
  have hK_ne : K.Nonempty := by
    have hlt : Metric.infDist y D.openSetᶜ < D.rMax + 1 := by linarith only [hδ_le]
    obtain ⟨z, hz, hdz⟩ := (Metric.infDist_lt_iff ⟨P₀, hP₀_compl⟩).mp hlt
    exact ⟨z, hz, mem_closedBall.mpr (by rw [dist_comm]; exact hdz.le)⟩
  obtain ⟨Q, hQK, hQmin⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_const.dist continuous_id).continuousOn
  have hdist_eq : dist y Q = Metric.infDist y D.openSetᶜ := by
    refine le_antisymm ?_ (Metric.infDist_le_dist_of_mem hQK.1)
    refine Metric.le_infDist ⟨P₀, hP₀_compl⟩ |>.mpr fun z hz ↦ ?_
    by_cases hdz : dist y z ≤ D.rMax + 1
    · exact hQmin ⟨hz, mem_closedBall.mpr (by rw [dist_comm]; exact hdz)⟩
    · push Not at hdz
      have hQK_le : dist y Q ≤ D.rMax + 1 := by rw [dist_comm]; exact mem_closedBall.mp hQK.2
      linarith only [hQK_le, hdz]
  have hQ_fr : Q ∈ frontier D.openSet := by
    rw [D.isOpen_openSet.frontier_eq]
    refine ⟨?_, hQK.1⟩
    by_contra hnotcl
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl Q hnotcl
    have hδ_pos : 0 < dist y Q := by
      rw [dist_pos]; intro h; subst h; exact hQK.1 hy
    set t : ℝ := min (1 / 2) (r / (2 * dist y Q))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let w : Euclid3 := (1 - t) • Q + t • y
    have hw_distQ : dist w Q < r := by
      rw [dist_eq_norm, show w - Q = t • (y - Q) by dsimp only [w]; module, norm_smul,
        Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm]
      have ht_le : t ≤ r / (2 * dist y Q) := min_le_right _ _
      have h1 : t * dist y Q ≤ r / 2 := by
        calc t * dist y Q ≤ (r / (2 * dist y Q)) * dist y Q :=
              mul_le_mul_of_nonneg_right ht_le hδ_pos.le
          _ = r / 2 := by field_simp [hδ_pos.ne']
      linarith only [h1, hr_pos]
    have hw_compl : w ∈ D.openSetᶜ := fun hwD ↦ hball hw_distQ (subset_closure hwD)
    have hw_disty : dist y w < dist y Q := by
      rw [dist_eq_norm, show y - w = (1 - t) • (y - Q) by dsimp only [w]; module, norm_smul,
        Real.norm_of_nonneg (by linarith only [ht_lt1]), ← dist_eq_norm]
      nlinarith only [ht_pos, hδ_pos]
    have := Metric.infDist_le_dist_of_mem (x := y) hw_compl
    linarith only [hdist_eq, hw_disty, this]
  exact ⟨Q, hQ_fr, hdist_eq⟩

public lemma surfaceMeasure_inter_frontier (D : SmoothStarDomain) {S : Set Euclid3}
    (hS : MeasurableSet S) :
    D.surfaceMeasure (S ∩ frontier D.openSet) = D.surfaceMeasure S := by
  have hdiff : D.surfaceMeasure (S \ frontier D.openSet) = 0 :=
    measure_mono_null (fun _ h ↦ h.2) D.surfaceMeasure_compl_frontier
  calc D.surfaceMeasure (S ∩ frontier D.openSet)
      = D.surfaceMeasure (S \ frontier D.openSet) + D.surfaceMeasure (S ∩ frontier D.openSet) := by
        rw [hdiff, zero_add]
    _ = D.surfaceMeasure ((S \ frontier D.openSet) ∪ (S ∩ frontier D.openSet)) :=
        (measure_union disjoint_sdiff_inter (hS.inter isClosed_frontier.measurableSet)).symm
    _ = D.surfaceMeasure S := by rw [sdiff_union_inter]

private lemma surfaceMeasure_ntCone_slice_bounds (D : SmoothStarDomain) {β : ℝ} (hβ : 2 ≤ β)
    {y : Euclid3} (hy : y ∈ D.openSet) :
    ENNReal.ofReal (surfaceLowerConst D.rMin D.rMax D.M * Metric.infDist y D.openSetᶜ ^ 2) ≤
      D.surfaceMeasure {Q : Euclid3 | y ∈ ntCone D.openSet β Q} ∧
    D.surfaceMeasure {Q : Euclid3 | y ∈ ntCone D.openSet β Q} ≤
      ENNReal.ofReal (surfaceUpperConst D.rMin D.rMax D.M *
        ((β + 1) * Metric.infDist y D.openSetᶜ) ^ 2) := by
  have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
  obtain ⟨Q_y, hQy, hdist⟩ := exists_frontier_dist_eq_infDist D hy
  set δ : ℝ := Metric.infDist y D.openSetᶜ
  have hδ_pos : 0 < δ := by
    rw [← hdist, dist_pos]; intro h; subst h; exact (D.isOpen_openSet.frontier_eq ▸ hQy).2 hy
  have hδ_le : δ ≤ 2 * D.rMax := by
    have h1 := D.infDist_compl_le hy
    have h2 := D.gauge_nonneg y
    nlinarith only [h1, h2, D.rMax_pos]
  have hsub_lo :
      ball Q_y δ ∩ frontier D.openSet ⊆ {Q : Euclid3 | y ∈ ntCone D.openSet β Q} := by
    rintro Q ⟨hQB, _⟩
    refine (mem_ntCone_iff_norm D.openSet _ _ _).mpr ⟨hy, ?_⟩
    have h1 : ‖Q_y - Q‖ < δ := by rwa [mem_ball, dist_comm, dist_eq_norm] at hQB
    have h2 : ‖y - Q_y‖ = δ := by rwa [← dist_eq_norm]
    have htri : ‖y - Q‖ ≤ ‖y - Q_y‖ + ‖Q_y - Q‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y - Q_y) (Q_y - Q)
    nlinarith only [htri, h1, h2, hβ, hδ_pos]
  have hsub_hi :
      {Q : Euclid3 | y ∈ ntCone D.openSet β Q} ⊆ closedBall Q_y ((β + 1) * δ) := fun Q hQ ↦ by
    rw [mem_closedBall, dist_eq_norm]
    have h1 : ‖y - Q‖ < β * δ := ((mem_ntCone_iff_norm D.openSet _ _ _).mp hQ).2
    have h2 : ‖y - Q_y‖ = δ := by rwa [← dist_eq_norm]
    have htri : ‖Q - Q_y‖ ≤ ‖y - Q‖ + ‖y - Q_y‖ := by
      rw [norm_sub_rev y Q]
      simpa [sub_add_sub_cancel] using norm_add_le (Q - y) (y - Q_y)
    linarith only [htri, h1, h2]
  constructor
  · have hlo := D.surfaceMeasure_real_ball_ge hQy hδ_pos hδ_le
    calc ENNReal.ofReal (surfaceLowerConst D.rMin D.rMax D.M * δ ^ 2)
        ≤ ENNReal.ofReal (D.surfaceMeasure.real (ball Q_y δ)) := ENNReal.ofReal_le_ofReal hlo
      _ = D.surfaceMeasure (ball Q_y δ) := ENNReal.ofReal_toReal (measure_ne_top _ _)
      _ = D.surfaceMeasure (ball Q_y δ ∩ frontier D.openSet) :=
          (surfaceMeasure_inter_frontier D isOpen_ball.measurableSet).symm
      _ ≤ D.surfaceMeasure {Q : Euclid3 | y ∈ ntCone D.openSet β Q} := measure_mono hsub_lo
  · have hhi := D.surfaceMeasure_real_closedBall_le hQy (by positivity : 0 < (β + 1) * δ)
    calc D.surfaceMeasure {Q : Euclid3 | y ∈ ntCone D.openSet β Q}
        ≤ D.surfaceMeasure (closedBall Q_y ((β + 1) * δ)) := measure_mono hsub_hi
      _ = ENNReal.ofReal (D.surfaceMeasure.real (closedBall Q_y ((β + 1) * δ))) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (surfaceUpperConst D.rMin D.rMax D.M * ((β + 1) * δ) ^ 2) :=
          ENNReal.ofReal_le_ofReal hhi

private lemma lintegral_truncAreaSq_eq (D : SmoothStarDomain) (β s : ℝ)
    {H : Euclid3 → Euclid3} (hH_m : Measurable H) :
    ∫⁻ Q, truncAreaSq D β s H Q ∂D.surfaceMeasure =
      ∫⁻ y in D.openSet ∩ {y | s < Metric.infDist y D.openSetᶜ},
        D.surfaceMeasure {Q : Euclid3 | y ∈ ntCone D.openSet β Q} *
          ENNReal.ofReal ((Metric.infDist y D.openSetᶜ)⁻¹ * ‖H y‖ ^ 2) := by
  have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
  let U : Set (Euclid3 × Euclid3) :=
    {p | p.2 ∈ D.openSet ∧ ‖p.2 - p.1‖ < β * Metric.infDist p.2 D.openSetᶜ ∧
      s < Metric.infDist p.2 D.openSetᶜ}
  have hU_open : IsOpen U :=
    (D.isOpen_openSet.preimage continuous_snd).inter
      ((isOpen_lt (continuous_snd.sub continuous_fst).norm
        (continuous_const.mul
          ((Metric.continuous_infDist_pt D.openSetᶜ).comp continuous_snd))).inter
        (isOpen_lt continuous_const
          ((Metric.continuous_infDist_pt D.openSetᶜ).comp continuous_snd)))
  let g : Euclid3 → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((Metric.infDist y D.openSetᶜ)⁻¹ * ‖H y‖ ^ 2)
  have hg_m : Measurable g :=
    (((Metric.continuous_infDist_pt D.openSetᶜ).measurable.inv).mul
      (hH_m.norm.pow_const 2)).ennreal_ofReal
  let F : Euclid3 × Euclid3 → ℝ≥0∞ := U.indicator (fun p ↦ g p.2)
  have hF_m : Measurable F := (hg_m.comp measurable_snd).indicator hU_open.measurableSet
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := D.surfaceMeasure) (ν := volume)
    (f := fun Q y ↦ F (Q, y)) hF_m.aemeasurable
  have hlhs : ∀ Q : Euclid3, ∫⁻ y, F (Q, y) = truncAreaSq D β s H Q := fun Q ↦ by
    have hopenQ : IsOpen (ntCone D.openSet β Q ∩ {y | s < Metric.infDist y D.openSetᶜ}) :=
      (isOpen_ntCone D.isOpen_openSet β Q).inter
        (isOpen_lt continuous_const (Metric.continuous_infDist_pt D.openSetᶜ))
    rw [truncAreaSq, ← lintegral_indicator hopenQ.measurableSet]
    refine lintegral_congr fun y ↦ ?_
    by_cases h : (Q, y) ∈ U
    · have hy : y ∈ ntCone D.openSet β Q ∩ {y | s < Metric.infDist y D.openSetᶜ} :=
        ⟨(mem_ntCone_iff_norm D.openSet _ _ _).mpr ⟨h.1, h.2.1⟩, h.2.2⟩
      simp [F, h, hy, g]
    · have hy : y ∉ ntCone D.openSet β Q ∩ {y | s < Metric.infDist y D.openSetᶜ} := fun hy' ↦ by
        have hnt := (mem_ntCone_iff_norm D.openSet _ _ _).mp hy'.1
        exact h ⟨hnt.1, hnt.2, hy'.2⟩
      simp [F, h, hy]
  have hopenV : IsOpen (D.openSet ∩ {y | s < Metric.infDist y D.openSetᶜ}) :=
    D.isOpen_openSet.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt D.openSetᶜ))
  have hrhs : ∀ y : Euclid3, ∫⁻ Q, F (Q, y) ∂D.surfaceMeasure =
      (D.openSet ∩ {y | s < Metric.infDist y D.openSetᶜ}).indicator
        (fun y ↦ D.surfaceMeasure {Q : Euclid3 | y ∈ ntCone D.openSet β Q} * g y) y :=
    fun y ↦ by
    by_cases hy : y ∈ D.openSet ∩ {y | s < Metric.infDist y D.openSetᶜ}
    · rw [indicator_of_mem hy]
      have hopenS : IsOpen {Q : Euclid3 | y ∈ ntCone D.openSet β Q} := by
        have : {Q : Euclid3 | y ∈ ntCone D.openSet β Q} =
            ball y (β * Metric.infDist y D.openSetᶜ) := by
          ext Q; simp [mem_ntCone_iff_norm, hy.1, mem_ball, dist_comm, dist_eq_norm]
        rw [this]; exact isOpen_ball
      have hfun : (fun Q ↦ F (Q, y)) =
          ({Q : Euclid3 | y ∈ ntCone D.openSet β Q}).indicator (fun _ ↦ g y) := by
        ext Q
        by_cases hQ : y ∈ ntCone D.openSet β Q
        · have hnt := (mem_ntCone_iff_norm D.openSet _ _ _).mp hQ
          have hU : (Q, y) ∈ U := ⟨hnt.1, hnt.2, hy.2⟩
          simp [F, hQ, hU]
        · have hU : (Q, y) ∉ U :=
            fun h ↦ hQ ((mem_ntCone_iff_norm D.openSet _ _ _).mpr ⟨h.1, h.2.1⟩)
          simp [F, hQ, hU]
      rw [hfun, lintegral_indicator hopenS.measurableSet, setLIntegral_const, mul_comm]
    · rw [indicator_of_notMem hy]
      have h0 : ∀ Q, F (Q, y) = 0 := fun Q ↦
        indicator_of_notMem (fun (h : (Q, y) ∈ U) ↦ hy ⟨h.1, h.2.2⟩) _
      simp [h0]
  calc ∫⁻ Q, truncAreaSq D β s H Q ∂D.surfaceMeasure
      = ∫⁻ Q, (∫⁻ y, F (Q, y)) ∂D.surfaceMeasure := lintegral_congr fun Q ↦ (hlhs Q).symm
    _ = ∫⁻ y, ∫⁻ Q, F (Q, y) ∂D.surfaceMeasure := hswap
    _ = ∫⁻ y in D.openSet ∩ {y | s < Metric.infDist y D.openSetᶜ},
          D.surfaceMeasure {Q : Euclid3 | y ∈ ntCone D.openSet β Q} * g y := by
        rw [← lintegral_indicator hopenV.measurableSet]
        exact lintegral_congr hrhs

public lemma weightedGrad_le_lintegral_truncAreaSq (D : SmoothStarDomain) {β s : ℝ}
    (hβ : 2 ≤ β) (hs : 0 ≤ s) {H : Euclid3 → Euclid3} (hH_m : Measurable H) :
    ENNReal.ofReal (surfaceLowerConst D.rMin D.rMax D.M) *
        ∫⁻ y in D.openSet ∩ {y | s < Metric.infDist y D.openSetᶜ},
          ENNReal.ofReal (Metric.infDist y D.openSetᶜ * ‖H y‖ ^ 2) ≤
      ∫⁻ Q, truncAreaSq D β s H Q ∂D.surfaceMeasure := by
  rw [lintegral_truncAreaSq_eq D β s hH_m, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hopen : IsOpen (D.openSet ∩ {y | s < Metric.infDist y D.openSetᶜ}) :=
    D.isOpen_openSet.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt D.openSetᶜ))
  refine setLIntegral_mono_ae' hopen.measurableSet ?_
  filter_upwards with y hy
  have hδ_pos : 0 < Metric.infDist y D.openSetᶜ := lt_of_le_of_lt hs hy.2
  have hlo := (surfaceMeasure_ntCone_slice_bounds D hβ hy.1).1
  have hslo := surfaceLowerConst_pos D.hrMin_pos D.rMax_pos D.hM_nonneg
  calc ENNReal.ofReal (surfaceLowerConst D.rMin D.rMax D.M) *
        ENNReal.ofReal (Metric.infDist y D.openSetᶜ * ‖H y‖ ^ 2)
      = ENNReal.ofReal (surfaceLowerConst D.rMin D.rMax D.M * Metric.infDist y D.openSetᶜ ^ 2) *
          ENNReal.ofReal ((Metric.infDist y D.openSetᶜ)⁻¹ * ‖H y‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul hslo.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp [hδ_pos.ne']
    _ ≤ D.surfaceMeasure {Q : Euclid3 | y ∈ ntCone D.openSet β Q} *
          ENNReal.ofReal ((Metric.infDist y D.openSetᶜ)⁻¹ * ‖H y‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hlo zero_le

private lemma lintegral_truncAreaSq_le_weightedGrad (D : SmoothStarDomain) {β s : ℝ}
    (hβ : 2 ≤ β) (hs : 0 ≤ s) {H : Euclid3 → Euclid3} (hH_m : Measurable H) :
    ∫⁻ Q, truncAreaSq D β s H Q ∂D.surfaceMeasure ≤
      ENNReal.ofReal (surfaceUpperConst D.rMin D.rMax D.M * (β + 1) ^ 2) *
        ∫⁻ y in D.openSet ∩ {y | s < Metric.infDist y D.openSetᶜ},
          ENNReal.ofReal (Metric.infDist y D.openSetᶜ * ‖H y‖ ^ 2) := by
  rw [lintegral_truncAreaSq_eq D β s hH_m, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hopen : IsOpen (D.openSet ∩ {y | s < Metric.infDist y D.openSetᶜ}) :=
    D.isOpen_openSet.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt D.openSetᶜ))
  refine setLIntegral_mono_ae' hopen.measurableSet ?_
  filter_upwards with y hy
  have hδ_pos : 0 < Metric.infDist y D.openSetᶜ := lt_of_le_of_lt hs hy.2
  have hhi := (surfaceMeasure_ntCone_slice_bounds D hβ hy.1).2
  have hshi := surfaceUpperConst_pos (M := D.M) D.hrMin_pos D.rMax_pos
  calc D.surfaceMeasure {Q : Euclid3 | y ∈ ntCone D.openSet β Q} *
        ENNReal.ofReal ((Metric.infDist y D.openSetᶜ)⁻¹ * ‖H y‖ ^ 2)
      ≤ ENNReal.ofReal (surfaceUpperConst D.rMin D.rMax D.M *
          ((β + 1) * Metric.infDist y D.openSetᶜ) ^ 2) *
        ENNReal.ofReal ((Metric.infDist y D.openSetᶜ)⁻¹ * ‖H y‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hhi zero_le
    _ = ENNReal.ofReal (surfaceUpperConst D.rMin D.rMax D.M * (β + 1) ^ 2) *
          ENNReal.ofReal (Metric.infDist y D.openSetᶜ * ‖H y‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp [hδ_pos.ne']

public lemma lintegral_truncAreaSq_four_le_two (D : SmoothStarDomain) {s : ℝ} (hs : 0 ≤ s)
    {H : Euclid3 → Euclid3} (hH_m : Measurable H) :
    ∫⁻ Q, truncAreaSq D 4 s H Q ∂D.surfaceMeasure ≤
      ENNReal.ofReal (25 * surfaceUpperConst D.rMin D.rMax D.M /
        surfaceLowerConst D.rMin D.rMax D.M) *
      ∫⁻ Q, truncAreaSq D 2 s H Q ∂D.surfaceMeasure := by
  have hslo := surfaceLowerConst_pos D.hrMin_pos D.rMax_pos D.hM_nonneg
  have hshi := surfaceUpperConst_pos (M := D.M) D.hrMin_pos D.rMax_pos
  have hup := lintegral_truncAreaSq_le_weightedGrad D (by norm_num : (2 : ℝ) ≤ 4) hs hH_m
  have hlo := weightedGrad_le_lintegral_truncAreaSq D le_rfl hs hH_m
  have heq : ENNReal.ofReal (surfaceUpperConst D.rMin D.rMax D.M * ((4 : ℝ) + 1) ^ 2) =
      ENNReal.ofReal (25 * surfaceUpperConst D.rMin D.rMax D.M /
        surfaceLowerConst D.rMin D.rMax D.M) *
      ENNReal.ofReal (surfaceLowerConst D.rMin D.rMax D.M) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hslo.ne']; ring
  calc ∫⁻ Q, truncAreaSq D 4 s H Q ∂D.surfaceMeasure
      ≤ ENNReal.ofReal (25 * surfaceUpperConst D.rMin D.rMax D.M /
          surfaceLowerConst D.rMin D.rMax D.M) *
        (ENNReal.ofReal (surfaceLowerConst D.rMin D.rMax D.M) *
          ∫⁻ y in D.openSet ∩ {y | s < Metric.infDist y D.openSetᶜ},
            ENNReal.ofReal (Metric.infDist y D.openSetᶜ * ‖H y‖ ^ 2)) := by
        rw [← mul_assoc, ← heq]; exact hup
    _ ≤ ENNReal.ofReal (25 * surfaceUpperConst D.rMin D.rMax D.M /
          surfaceLowerConst D.rMin D.rMax D.M) *
        ∫⁻ Q, truncAreaSq D 2 s H Q ∂D.surfaceMeasure :=
        mul_le_mul_of_nonneg_left hlo zero_le

public lemma lintegral_truncAreaSq_lt_top (D : SmoothStarDomain) {β s : ℝ} (hs : 0 < s)
    {H : Euclid3 → Euclid3} (hH_c : ContinuousOn H (closure D.openSet)) :
    ∫⁻ Q, truncAreaSq D β s H Q ∂D.surfaceMeasure < ⊤ := by
  have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
  obtain ⟨M_H, hMH⟩ := D.isCompact_closure_openSet.exists_bound_of_continuousOn hH_c
  have hMH_nn : 0 ≤ M_H := (norm_nonneg (H 0)).trans (hMH 0 (subset_closure D.zero_mem_openSet))
  have hvol : volume (closure D.openSet) < ⊤ := D.isCompact_closure_openSet.measure_lt_top
  let B : ℝ≥0∞ := ENNReal.ofReal (s⁻¹ * M_H ^ 2) * volume (closure D.openSet)
  have hB_lt : B < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hB_lt (measure_lt_top D.surfaceMeasure univ))
  calc ∫⁻ Q, truncAreaSq D β s H Q ∂D.surfaceMeasure
      ≤ ∫⁻ _Q, B ∂D.surfaceMeasure := by
        refine lintegral_mono fun Q ↦ ?_
        have hopen : IsOpen (ntCone D.openSet β Q ∩ {y | s < Metric.infDist y D.openSetᶜ}) :=
          (isOpen_ntCone D.isOpen_openSet β Q).inter
            (isOpen_lt continuous_const (Metric.continuous_infDist_pt D.openSetᶜ))
        calc truncAreaSq D β s H Q
            ≤ ∫⁻ _ in ntCone D.openSet β Q ∩ {y | s < Metric.infDist y D.openSetᶜ},
                ENNReal.ofReal (s⁻¹ * M_H ^ 2) := by
              refine setLIntegral_mono_ae' hopen.measurableSet ?_
              filter_upwards with y hy
              exact ENNReal.ofReal_le_ofReal (mul_le_mul (inv_anti₀ hs hy.2.le)
                (pow_le_pow_left₀ (norm_nonneg _)
                  (hMH y (subset_closure ((mem_ntCone_iff_norm D.openSet _ _ _).mp hy.1).1)) 2)
                (sq_nonneg _) (inv_nonneg.mpr hs.le))
          _ = ENNReal.ofReal (s⁻¹ * M_H ^ 2) *
                volume (ntCone D.openSet β Q ∩ {y | s < Metric.infDist y D.openSetᶜ}) :=
              setLIntegral_const ..
          _ ≤ B := mul_le_mul_of_nonneg_left
              (measure_mono (inter_subset_left.trans fun y hy ↦
                subset_closure ((mem_ntCone_iff_norm D.openSet _ _ _).mp hy).1)) zero_le
    _ = B * D.surfaceMeasure univ := lintegral_const B

/-! ### Part 3: Good-λ Inequality via Sawtooth Subdomains and Whitney Covering -/

/-- Global doubling lower bound for `W.harmonicMeasure 0 (ball Q₀ R)` for any `R > 0`. -/
private lemma harmonicMeasure_ball_pos_and_lower {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) :
    ∃ C_d_r ≥ (1 : ℝ),
      ∀ (W : SmoothStarDomain), W.rMin = rMin → W.rMax = rMax → W.M = M →
      ∀ {Q₀ : Euclid3}, Q₀ ∈ frontier W.openSet →
      ∀ {R : ℝ}, 0 < R →
        let K : ℕ := Nat.ceil (Real.logb 2 (4 * rMax / R)) + 1
        (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C_d_r ^ K) * W.harmonicMeasure 0 (ball Q₀ R) ∧
        W.harmonicMeasure 0 (ball Q₀ R) ≠ 0 := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  obtain ⟨C_d, _, hdoub0⟩ := exists_isDoublingMeasureWith_harmonicMeasure_zero hrMin hrMinMax hM
  set C_d_r : ℝ := max (C_d : ℝ) 1
  have hCdr_ge1 : 1 ≤ C_d_r := le_max_right _ _
  refine ⟨C_d_r, hCdr_ge1, fun W hWmin hWmax hWM {Q₀} hQ₀ {R} hR ↦ ?_⟩
  have : IsProbabilityMeasure (W.harmonicMeasure 0) :=
    W.isProbabilityMeasure_harmonicMeasure W.zero_mem_openSet
  have hdoub := hdoub0 W hWmin hWmax hWM
  set K : ℕ := Nat.ceil (Real.logb 2 (4 * rMax / R)) + 1
  have hstep : ∀ (k : ℕ) {r₁ : ℝ}, 0 < r₁ →
      W.harmonicMeasure 0 (closedBall Q₀ ((2 : ℝ) ^ k * r₁)) ≤
        ENNReal.ofReal (C_d_r ^ k) * W.harmonicMeasure 0 (closedBall Q₀ r₁) := by
    intro k
    induction k with
    | zero => intro r₁ _; simp
    | succ k ih =>
      intro r₁ hr₁
      have hpow : (2 : ℝ) ^ (k + 1) * r₁ = 2 * ((2 : ℝ) ^ k * r₁) := by ring
      rw [hpow, pow_succ', ENNReal.ofReal_mul (by positivity)]
      have hd1 := hdoub ⟨Q₀, hQ₀⟩ (by positivity : 0 < (2 : ℝ) ^ k * r₁)
      rw [W.harmonicMeasureBoundary_closedBall 0 ⟨Q₀, hQ₀⟩,
        W.harmonicMeasureBoundary_closedBall 0 ⟨Q₀, hQ₀⟩] at hd1
      have hCd_le : (C_d : ℝ≥0∞) ≤ ENNReal.ofReal C_d_r := by
        rw [ENNReal.ofReal_eq_coe_nnreal (by linarith only [hCdr_ge1])]
        exact_mod_cast le_max_left (C_d : ℝ) 1
      calc W.harmonicMeasure 0 (closedBall Q₀ (2 * ((2 : ℝ) ^ k * r₁)))
          ≤ (C_d : ℝ≥0∞) * W.harmonicMeasure 0 (closedBall Q₀ ((2 : ℝ) ^ k * r₁)) := hd1
        _ ≤ ENNReal.ofReal C_d_r *
              (ENNReal.ofReal (C_d_r ^ k) * W.harmonicMeasure 0 (closedBall Q₀ r₁)) :=
            mul_le_mul' hCd_le (ih hr₁)
        _ = ENNReal.ofReal C_d_r * ENNReal.ofReal (C_d_r ^ k) *
              W.harmonicMeasure 0 (closedBall Q₀ r₁) := (mul_assoc ..).symm
  have h2K : 2 * rMax ≤ (2 : ℝ) ^ K * (R / 2) := by
    have hlog : Real.logb 2 (4 * rMax / R) ≤ (K : ℝ) := by
      have h1 := Nat.le_ceil (Real.logb 2 (4 * rMax / R))
      dsimp only [K]; push_cast; linarith only [h1]
    have hpow : 4 * rMax / R ≤ (2 : ℝ) ^ K := by
      calc 4 * rMax / R = (2 : ℝ) ^ Real.logb 2 (4 * rMax / R) :=
            (Real.rpow_logb two_pos one_lt_two.ne' (by positivity)).symm
        _ ≤ (2 : ℝ) ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hlog
        _ = (2 : ℝ) ^ K := Real.rpow_natCast 2 K
    have h1 : 4 * rMax ≤ (2 : ℝ) ^ K * R := (div_le_iff₀ hR).mp hpow
    linarith only [h1]
  have hfull : frontier W.openSet ⊆ closedBall Q₀ ((2 : ℝ) ^ K * (R / 2)) := fun P hP ↦ by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖P - Q₀‖ ≤ ‖P‖ + ‖Q₀‖ := norm_sub_le _ _
      _ ≤ rMax + rMax := add_le_add (hWmax ▸ W.norm_le_rMax_of_mem_frontier hP)
          (hWmax ▸ W.norm_le_rMax_of_mem_frontier hQ₀)
      _ ≤ (2 : ℝ) ^ K * (R / 2) := by linarith only [h2K]
  have hhm_fr : W.harmonicMeasure 0 (frontier W.openSet) = 1 := by
    have hcomp : W.harmonicMeasure 0 (frontier W.openSet)ᶜ = 0 :=
      W.harmonicMeasure_compl_frontier 0
    have h1 := measure_add_measure_compl (μ := W.harmonicMeasure 0) (s := frontier W.openSet)
      isClosed_frontier.measurableSet
    rw [hcomp, add_zero, measure_univ] at h1
    exact h1
  have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C_d_r ^ K) * W.harmonicMeasure 0 (ball Q₀ R) := by
    calc (1 : ℝ≥0∞) = W.harmonicMeasure 0 (frontier W.openSet) := hhm_fr.symm
      _ ≤ W.harmonicMeasure 0 (closedBall Q₀ ((2 : ℝ) ^ K * (R / 2))) := measure_mono hfull
      _ ≤ ENNReal.ofReal (C_d_r ^ K) * W.harmonicMeasure 0 (closedBall Q₀ (R / 2)) :=
          hstep K (by positivity)
      _ ≤ ENNReal.ofReal (C_d_r ^ K) * W.harmonicMeasure 0 (ball Q₀ R) :=
          mul_le_mul_of_nonneg_left
            (measure_mono (closedBall_subset_ball (by linarith only [hR]))) zero_le
  refine ⟨h1le, fun h0 ↦ ?_⟩
  rw [h0, mul_zero] at h1le
  exact not_le_of_gt zero_lt_one h1le

/-- Unified localized Green energy estimate valid at EVERY radius `R > 0`. -/
private lemma exists_unified_local_green_energy {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) :
    ∃ C_en > 0,
      ∀ (W : SmoothStarDomain), W.rMin = rMin → W.rMax = rMax → W.M = M →
      ∀ {Q₀ : Euclid3}, Q₀ ∈ frontier W.openSet →
      ∀ {R : ℝ}, 0 < R →
      ∀ {u : Euclid3 → ℝ} {H : Euclid3 → Euclid3},
        HarmonicOnNhd u W.openSet →
        ContinuousOn u (closure W.openSet) →
        ContinuousOn H (closure W.openSet) →
        EqOn (gradReal u) H W.openSet →
      ∀ {A : ℝ}, 0 ≤ A →
        (∀ y ∈ closure W.openSet, |u y| ≤ A) →
        ∫ y in W.openSet ∩ ball Q₀ R, W.green 0 y * ‖H y‖ ^ 2 ≤
          C_en * A ^ 2 * (W.harmonicMeasure 0 (ball Q₀ R)).toReal := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  obtain ⟨c_rad, hcrad, C_loc, hCloc, hloc⟩ := exists_local_green_energy_bound hrMin hrMinMax hM
  obtain ⟨C_d_r, hCdr_ge1, hhm_lo⟩ := harmonicMeasure_ball_pos_and_lower hrMin hrMinMax hM
  set K_rad : ℕ := Nat.ceil (Real.logb 2 (4 * rMax / c_rad)) + 1
  set C_en : ℝ := max C_loc (2 * C_d_r ^ K_rad)
  have hCen_pos : 0 < C_en := lt_of_lt_of_le hCloc (le_max_left _ _)
  refine ⟨C_en, hCen_pos, fun W hWmin hWmax hWM {Q₀} hQ₀ {R} hR {u H} hu hu_c hH_c hH_eq
      {A} hA hA_bnd ↦ ?_⟩
  by_cases hR_le : R ≤ c_rad
  · have h1 := hloc W hWmin hWmax hWM hQ₀ hR hR_le hu hu_c hH_c hH_eq hA
      (fun y hy ↦ hA_bnd y (subset_closure hy.1))
    calc ∫ y in W.openSet ∩ ball Q₀ R, W.green 0 y * ‖H y‖ ^ 2
        ≤ C_loc * A ^ 2 * (W.harmonicMeasure 0 (ball Q₀ R)).toReal := h1
      _ ≤ C_en * A ^ 2 * (W.harmonicMeasure 0 (ball Q₀ R)).toReal := by
          gcongr; exact le_max_left _ _
  · push Not at hR_le
    have : IsProbabilityMeasure (W.harmonicMeasure 0) :=
      W.isProbabilityMeasure_harmonicMeasure W.zero_mem_openSet
    have hge := W.green_energy_eq W.zero_mem_openSet hu hu_c hH_c hH_eq
    have hG_int : IntegrableOn (fun y ↦ W.green 0 y * ‖H y‖ ^ 2) W.openSet volume := by
      have hnewt : IntegrableOn (fun y ↦ TauCeti.newtonianKernel 3 y) W.openSet volume :=
        ((TauCeti.locallyIntegrable_newtonianKernel 3).integrableOn_isCompact
          W.isCompact_closure_openSet).mono_set subset_closure
      have hcorr : IntegrableOn (W.greenCorrector 0) W.openSet volume :=
        ((W.greenCorrector_continuousOn W.zero_mem_openSet).integrableOn_compact
          W.isCompact_closure_openSet).mono_set subset_closure
      have hG0 : IntegrableOn (W.green 0) W.openSet volume := by
        have heq : W.green 0 = fun y ↦ TauCeti.newtonianKernel 3 y - W.greenCorrector 0 y := by
          ext y; rw [W.green_def, sub_zero]
        rw [heq]; exact hnewt.sub hcorr
      obtain ⟨M_H, hMH⟩ := W.isCompact_closure_openSet.exists_bound_of_continuousOn hH_c
      have hMH_nn : 0 ≤ M_H := (norm_nonneg (H 0)).trans (hMH 0 (subset_closure W.zero_mem_openSet))
      refine (hG0.norm.mul_const (M_H ^ 2)).mono'
        (hG0.aestronglyMeasurable.mul
          ((hH_c.mono subset_closure).norm.pow 2 |>.aestronglyMeasurable
            W.isOpen_openSet.measurableSet)) ?_
      filter_upwards [ae_restrict_mem W.isOpen_openSet.measurableSet] with y hy
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hMH y (subset_closure hy)) 2) (norm_nonneg _)
    have hsub_int : ∫ y in W.openSet ∩ ball Q₀ R, W.green 0 y * ‖H y‖ ^ 2 ≤
        ∫ y in W.openSet, W.green 0 y * ‖H y‖ ^ 2 := by
      refine setIntegral_mono_set hG_int ?_ inter_subset_left.eventuallySubset
      filter_upwards [ae_restrict_mem W.isOpen_openSet.measurableSet,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : Euclid3)))] with y hy hy0
      exact mul_nonneg (W.green_nonneg W.zero_mem_openSet (subset_closure hy) hy0) (sq_nonneg _)
    have hbdry_le : ∫ Q, W.poissonKernel 0 Q * (u Q - u 0) ^ 2 ∂W.surfaceMeasure ≤ 4 * A ^ 2 := by
      have hint1 : IntegrableOn (fun Q ↦ W.poissonKernel 0 Q * (u Q - u 0) ^ 2)
          (frontier W.openSet) W.surfaceMeasure :=
        (W.integrable_surfaceMeasure_of_continuousOn
          ((W.poissonKernel_continuousOn W.zero_mem_openSet).mul
            (((hu_c.mono frontier_subset_closure).sub continuousOn_const).pow 2))).integrableOn
      have hint2 : IntegrableOn (fun Q ↦ W.poissonKernel 0 Q * (4 * A ^ 2))
          (frontier W.openSet) W.surfaceMeasure :=
        ((W.integrable_surfaceMeasure_of_continuousOn
          (W.poissonKernel_continuousOn W.zero_mem_openSet)).mul_const (4 * A ^ 2)).integrableOn
      rw [← W.setIntegral_frontier_eq_integral_surfaceMeasure]
      calc ∫ Q in frontier W.openSet, W.poissonKernel 0 Q * (u Q - u 0) ^ 2 ∂W.surfaceMeasure
          ≤ ∫ Q in frontier W.openSet, W.poissonKernel 0 Q * (4 * A ^ 2) ∂W.surfaceMeasure := by
            refine setIntegral_mono_on hint1 hint2 isClosed_frontier.measurableSet fun Q hQ ↦ ?_
            have hk := W.poissonKernel_nonneg W.zero_mem_openSet hQ
            have h1 : |u Q - u 0| ≤ 2 * A := by
              calc |u Q - u 0| ≤ |u Q| + |u 0| := abs_sub _ _
                _ ≤ A + A := add_le_add (hA_bnd Q (frontier_subset_closure hQ))
                    (hA_bnd 0 (subset_closure W.zero_mem_openSet))
                _ = 2 * A := by ring
            have hsq : (u Q - u 0) ^ 2 ≤ 4 * A ^ 2 := by
              rw [← sq_abs (u Q - u 0)]
              calc |u Q - u 0| ^ 2 ≤ (2 * A) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
                _ = 4 * A ^ 2 := by ring
            exact mul_le_mul_of_nonneg_left hsq hk
        _ = (∫ Q, W.poissonKernel 0 Q ∂W.surfaceMeasure) * (4 * A ^ 2) := by
            rw [W.setIntegral_frontier_eq_integral_surfaceMeasure, integral_mul_const]
        _ = 4 * A ^ 2 := by
            rw [W.integral_poissonKernel W.zero_mem_openSet, one_mul]
    have hglob : ∫ y in W.openSet ∩ ball Q₀ R, W.green 0 y * ‖H y‖ ^ 2 ≤ 2 * A ^ 2 := by
      linarith only [hsub_int, hge, hbdry_le]
    have hhm_ge := (hhm_lo W hWmin hWmax hWM hQ₀ hcrad).1
    have hhm_mono : W.harmonicMeasure 0 (ball Q₀ c_rad) ≤ W.harmonicMeasure 0 (ball Q₀ R) :=
      measure_mono (ball_subset_ball hR_le.le)
    have h1_le_real : (1 : ℝ) ≤ C_d_r ^ K_rad * (W.harmonicMeasure 0 (ball Q₀ R)).toReal := by
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C_d_r ^ K_rad) * W.harmonicMeasure 0 (ball Q₀ R) :=
        hhm_ge.trans (mul_le_mul_of_nonneg_left hhm_mono zero_le)
      have h2 : ENNReal.ofReal (C_d_r ^ K_rad) * W.harmonicMeasure 0 (ball Q₀ R) =
          ENNReal.ofReal (C_d_r ^ K_rad * (W.harmonicMeasure 0 (ball Q₀ R)).toReal) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top (W.harmonicMeasure 0) _)]
        rw [← ENNReal.ofReal_mul (by positivity)]
      rw [h2, ← ENNReal.ofReal_one] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    calc ∫ y in W.openSet ∩ ball Q₀ R, W.green 0 y * ‖H y‖ ^ 2
        ≤ 2 * A ^ 2 * 1 := by linarith only [hglob]
      _ ≤ 2 * A ^ 2 * (C_d_r ^ K_rad * (W.harmonicMeasure 0 (ball Q₀ R)).toReal) :=
          mul_le_mul_of_nonneg_left h1_le_real (by positivity)
      _ = (2 * C_d_r ^ K_rad) * A ^ 2 * (W.harmonicMeasure 0 (ball Q₀ R)).toReal := by ring
      _ ≤ C_en * A ^ 2 * (W.harmonicMeasure 0 (ball Q₀ R)).toReal := by
          gcongr; exact le_max_right _ _

/-- Chebyshev + Tonelli harmonic-measure bound on a sawtooth domain `W ⊆ D`. -/
private lemma harmonicMeasure_le_green_integral_of_cone_lower (D W : SmoothStarDomain)
    {β' C_ωG lam : ℝ} (hCωG : 0 < C_ωG) (hlam : 0 < lam)
    (hW_sub : W.openSet ⊆ D.openSet)
    (hωG : ∀ {y : Euclid3}, y ∈ W.openSet → y ≠ 0 →
      W.harmonicMeasure 0 (ball y (β' * Metric.infDist y W.openSetᶜ)) ≤
        ENNReal.ofReal (C_ωG * Metric.infDist y W.openSetᶜ * W.green 0 y))
    {H : Euclid3 → Euclid3} (hH_c : ContinuousOn H (closure W.openSet)) (hH_m : Measurable H)
    {V : Set Euclid3} (hV_open : IsOpen V) (hV_sub : V ⊆ W.openSet)
    {E_W : Set Euclid3} (hEW_m : MeasurableSet E_W)
    (hcone_lo : ∀ Q_W ∈ E_W,
      ENNReal.ofReal (3 * lam ^ 2) ≤
        ∫⁻ y in V ∩ ntCone W.openSet β' Q_W,
          ENNReal.ofReal ((Metric.infDist y D.openSetᶜ)⁻¹ * ‖H y‖ ^ 2)) :
    W.harmonicMeasure 0 E_W ≤
      ENNReal.ofReal ((C_ωG / (3 * lam ^ 2)) * ∫ y in V, W.green 0 y * ‖H y‖ ^ 2) := by
  have : IsProbabilityMeasure (W.harmonicMeasure 0) :=
    W.isProbabilityMeasure_harmonicMeasure W.zero_mem_openSet
  have hD_compl_ne : D.openSetᶜ.Nonempty := by
    have hθ0 : (EuclideanSpace.single 0 (1 : ℝ) : Euclid3) ∈ sphere (0 : Euclid3) 1 := by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp
    exact ⟨D.bdryMap ⟨EuclideanSpace.single 0 1, hθ0⟩,
      (D.isOpen_openSet.frontier_eq ▸ D.bdryMap_mem_frontier _).2⟩
  let g : Euclid3 → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((Metric.infDist y D.openSetᶜ)⁻¹ * ‖H y‖ ^ 2)
  have hg_m : Measurable g :=
    (((Metric.continuous_infDist_pt D.openSetᶜ).measurable.inv).mul
      (hH_m.norm.pow_const 2)).ennreal_ofReal
  let U : Set (Euclid3 × Euclid3) :=
    {p | p.1 ∈ E_W ∧ p.2 ∈ V ∧ ‖p.2 - p.1‖ < β' * Metric.infDist p.2 W.openSetᶜ}
  have hU_m : MeasurableSet U :=
    (hEW_m.preimage measurable_fst).inter
      ((hV_open.measurableSet.preimage measurable_snd).inter
        (isOpen_lt (continuous_snd.sub continuous_fst).norm
          (continuous_const.mul
            ((Metric.continuous_infDist_pt W.openSetᶜ).comp continuous_snd))).measurableSet)
  let F : Euclid3 × Euclid3 → ℝ≥0∞ := U.indicator (fun p ↦ g p.2)
  have hF_m : Measurable F := (hg_m.comp measurable_snd).indicator hU_m
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := W.harmonicMeasure 0) (ν := volume)
    (f := fun Q y ↦ F (Q, y)) hF_m.aemeasurable
  have hlhs_le : ENNReal.ofReal (3 * lam ^ 2) * W.harmonicMeasure 0 E_W ≤
      ∫⁻ Q_W, (∫⁻ y, F (Q_W, y)) ∂W.harmonicMeasure 0 := by
    rw [← setLIntegral_const, ← lintegral_indicator hEW_m]
    refine lintegral_mono fun Q_W ↦ ?_
    by_cases hQ : Q_W ∈ E_W
    · rw [indicator_of_mem hQ]
      have hopenQ : IsOpen (V ∩ ntCone W.openSet β' Q_W) :=
        hV_open.inter (isOpen_ntCone W.isOpen_openSet β' Q_W)
      have hfun : (fun y ↦ F (Q_W, y)) = (V ∩ ntCone W.openSet β' Q_W).indicator g := by
        ext y
        by_cases hy : y ∈ V ∩ ntCone W.openSet β' Q_W
        · have hU : (Q_W, y) ∈ U := ⟨hQ, hy.1, ((mem_ntCone_iff_norm W.openSet _ _ _).mp hy.2).2⟩
          simp [F, hy, hU]
        · have hU : (Q_W, y) ∉ U := fun h ↦
            hy ⟨h.2.1, (mem_ntCone_iff_norm W.openSet _ _ _).mpr ⟨hV_sub h.2.1, h.2.2⟩⟩
          simp [F, hy, hU]
      rw [hfun, lintegral_indicator hopenQ.measurableSet]
      exact hcone_lo Q_W hQ
    · rw [indicator_of_notMem hQ]; exact zero_le
  have hG_int_W : IntegrableOn (fun y ↦ W.green 0 y * ‖H y‖ ^ 2) W.openSet volume := by
    have hnewt : IntegrableOn (fun y ↦ TauCeti.newtonianKernel 3 y) W.openSet volume :=
      ((TauCeti.locallyIntegrable_newtonianKernel 3).integrableOn_isCompact
        W.isCompact_closure_openSet).mono_set subset_closure
    have hcorr : IntegrableOn (W.greenCorrector 0) W.openSet volume :=
      ((W.greenCorrector_continuousOn W.zero_mem_openSet).integrableOn_compact
        W.isCompact_closure_openSet).mono_set subset_closure
    have hG0 : IntegrableOn (W.green 0) W.openSet volume := by
      have heq : W.green 0 = fun y ↦ TauCeti.newtonianKernel 3 y - W.greenCorrector 0 y := by
        ext y; rw [W.green_def, sub_zero]
      rw [heq]; exact hnewt.sub hcorr
    obtain ⟨M_H, hMH⟩ := W.isCompact_closure_openSet.exists_bound_of_continuousOn hH_c
    have hMH_nn : 0 ≤ M_H := (norm_nonneg (H 0)).trans (hMH 0 (subset_closure W.zero_mem_openSet))
    refine (hG0.norm.mul_const (M_H ^ 2)).mono'
      (hG0.aestronglyMeasurable.mul
        ((hH_c.mono subset_closure).norm.pow 2 |>.aestronglyMeasurable
          W.isOpen_openSet.measurableSet)) ?_
    filter_upwards [ae_restrict_mem W.isOpen_openSet.measurableSet] with y hy
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hMH y (subset_closure hy)) 2) (norm_nonneg _)
  have hG_int_V : IntegrableOn (fun y ↦ W.green 0 y * ‖H y‖ ^ 2) V volume :=
    hG_int_W.mono_set hV_sub
  have hrhs_le : ∫⁻ y, ∫⁻ Q_W, F (Q_W, y) ∂W.harmonicMeasure 0 ≤
      ENNReal.ofReal (C_ωG * ∫ y in V, W.green 0 y * ‖H y‖ ^ 2) := by
    have hV_ae : ∫⁻ y in V, ENNReal.ofReal (C_ωG * (W.green 0 y * ‖H y‖ ^ 2)) =
        ENNReal.ofReal (C_ωG * ∫ y in V, W.green 0 y * ‖H y‖ ^ 2) := by
      rw [← integral_const_mul]
      refine (ofReal_integral_eq_lintegral_ofReal (hG_int_V.const_mul C_ωG) ?_).symm
      filter_upwards [ae_restrict_mem hV_open.measurableSet,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : Euclid3)))] with y hy hy0
      exact mul_nonneg hCωG.le
        (mul_nonneg (W.green_nonneg W.zero_mem_openSet (subset_closure (hV_sub hy)) hy0)
          (sq_nonneg _))
    rw [← hV_ae, ← lintegral_indicator hV_open.measurableSet]
    refine lintegral_mono_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euclid3))] with y hy0
    by_cases hyV : y ∈ V
    · rw [indicator_of_mem hyV]
      have hyW : y ∈ W.openSet := hV_sub hyV
      have hyD : y ∈ D.openSet := hW_sub hyW
      have hS_m : MeasurableSet (E_W ∩ ball y (β' * Metric.infDist y W.openSetᶜ)) :=
        hEW_m.inter isOpen_ball.measurableSet
      have hfun : (fun Q_W ↦ F (Q_W, y)) =
          (E_W ∩ ball y (β' * Metric.infDist y W.openSetᶜ)).indicator (fun _ ↦ g y) := by
        ext Q_W
        by_cases hQ : Q_W ∈ E_W ∩ ball y (β' * Metric.infDist y W.openSetᶜ)
        · have hU : (Q_W, y) ∈ U := ⟨hQ.1, hyV, by
            simpa [mem_ball, dist_comm, dist_eq_norm] using hQ.2⟩
          simp [F, hQ, hU]
        · have hU : (Q_W, y) ∉ U := fun h ↦ hQ ⟨h.1, by
            simpa [mem_ball, dist_comm, dist_eq_norm] using h.2.2⟩
          simp [F, hQ, hU]
      rw [hfun, lintegral_indicator hS_m, setLIntegral_const, mul_comm]
      have hδD_pos : 0 < Metric.infDist y D.openSetᶜ :=
        lt_of_lt_of_le (div_pos (by linarith only [D.mem_openSet_iff.mp hyD]) D.gaugeLipConst_pos)
          (D.infDist_compl_ge y)
      have hδW_le : Metric.infDist y W.openSetᶜ ≤ Metric.infDist y D.openSetᶜ :=
        Metric.infDist_le_infDist_of_subset (compl_subset_compl.mpr hW_sub) hD_compl_ne
      have hGnn : 0 ≤ W.green 0 y := W.green_nonneg W.zero_mem_openSet (subset_closure hyW) hy0
      calc W.harmonicMeasure 0 (E_W ∩ ball y (β' * Metric.infDist y W.openSetᶜ)) * g y
          ≤ W.harmonicMeasure 0 (ball y (β' * Metric.infDist y W.openSetᶜ)) * g y :=
            mul_le_mul_of_nonneg_right (measure_mono inter_subset_right) zero_le
        _ ≤ ENNReal.ofReal (C_ωG * Metric.infDist y W.openSetᶜ * W.green 0 y) * g y :=
            mul_le_mul_of_nonneg_right (hωG hyW hy0) zero_le
        _ = ENNReal.ofReal ((C_ωG * Metric.infDist y W.openSetᶜ * W.green 0 y) *
              ((Metric.infDist y D.openSetᶜ)⁻¹ * ‖H y‖ ^ 2)) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hCωG.le Metric.infDist_nonneg) hGnn)]
        _ ≤ ENNReal.ofReal (C_ωG * (W.green 0 y * ‖H y‖ ^ 2)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hrat : Metric.infDist y W.openSetᶜ * (Metric.infDist y D.openSetᶜ)⁻¹ ≤ 1 := by
              rw [← div_eq_mul_inv, div_le_one hδD_pos]; exact hδW_le
            have hrearr : (C_ωG * Metric.infDist y W.openSetᶜ * W.green 0 y) *
                ((Metric.infDist y D.openSetᶜ)⁻¹ * ‖H y‖ ^ 2) =
                (Metric.infDist y W.openSetᶜ * (Metric.infDist y D.openSetᶜ)⁻¹) *
                  (C_ωG * (W.green 0 y * ‖H y‖ ^ 2)) := by ring
            rw [hrearr]
            exact mul_le_of_le_one_left (mul_nonneg hCωG.le (mul_nonneg hGnn (sq_nonneg _))) hrat
    · rw [indicator_of_notMem hyV]
      have h0 : ∀ Q_W, F (Q_W, y) = 0 := fun Q_W ↦
        indicator_of_notMem (fun (h : (Q_W, y) ∈ U) ↦ hyV h.2.1) _
      simp [h0]
  have hcomb : ENNReal.ofReal (3 * lam ^ 2) * W.harmonicMeasure 0 E_W ≤
      ENNReal.ofReal (C_ωG * ∫ y in V, W.green 0 y * ‖H y‖ ^ 2) :=
    hlhs_le.trans (hswap.le.trans hrhs_le)
  have h3pos : (0 : ℝ) < 3 * lam ^ 2 := by positivity
  have hinv_pos : ENNReal.ofReal (3 * lam ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr h3pos).ne'
  calc W.harmonicMeasure 0 E_W
      = ENNReal.ofReal (3 * lam ^ 2)⁻¹ *
          (ENNReal.ofReal (3 * lam ^ 2) * W.harmonicMeasure 0 E_W) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h3pos.le),
          inv_mul_cancel₀ h3pos.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (3 * lam ^ 2)⁻¹ *
          ENNReal.ofReal (C_ωG * ∫ y in V, W.green 0 y * ‖H y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcomb zero_le
    _ = ENNReal.ofReal ((C_ωG / (3 * lam ^ 2)) * ∫ y in V, W.green 0 y * ‖H y‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr h3pos.le)]
        congr 1; ring

/-- Good-$\lambda$ inequality comparing the truncated Lusin area integral `truncArea 2 s H` and
the nontangential maximal function `ntMax D.openSet α u` on any `SmoothStarDomain`. -/
public theorem exists_good_lambda_area_ntMax {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) :
    ∃ α > 1, ∃ C_gl > 0, ∃ γ_ai > (0 : ℝ),
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ {u : Euclid3 → ℝ} {H : Euclid3 → Euclid3},
        HarmonicOnNhd u D.openSet →
        ContinuousOn u (closure D.openSet) →
        ContinuousOn H (closure D.openSet) →
        EqOn (gradReal u) H D.openSet →
        Measurable H →
      ∀ {s γ lam : ℝ}, 0 < s → 0 < γ → γ ≤ 1 → 0 < lam →
        D.surfaceMeasure
          {Q ∈ frontier D.openSet |
            2 * lam < truncArea D 2 s H Q ∧ (ntMax D.openSet α u Q).toReal ≤ γ * lam} ≤
          ENNReal.ofReal (C_gl * γ ^ (2 * γ_ai)) *
            D.surfaceMeasure {Q ∈ frontier D.openSet | lam < truncArea D 4 s H Q} := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  set rMin_W : ℝ := (7 / 10) * rMin
  set rMax_W : ℝ := rMax
  set M_W : ℝ := M + rMax / 10
  have hrMin_W : 0 < rMin_W := by positivity
  have hrMinMax_W : rMin_W ≤ rMax_W := by
    dsimp only [rMin_W, rMax_W]; linarith only [hrMin, hrMinMax]
  have hM_W : 0 ≤ M_W := by positivity
  obtain ⟨α₀, _, c_δ, _, β', hβ', hsaw⟩ :=
    exists_sawtooth_domain hrMin hrMinMax hM (by norm_num : (1 : ℝ) ≤ 2)
  set α : ℝ := max α₀ 2
  have hα_gt1 : 1 < α := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hα₀_le : α₀ ≤ α := le_max_left _ _
  obtain ⟨C_en, hCen, hen⟩ := exists_unified_local_green_energy hrMin_W hrMinMax_W hM_W
  obtain ⟨C_ωG, hCωG, hωG⟩ := exists_harmonicMeasure_cone_le_green hrMin_W hrMinMax_W hM_W hβ'
  obtain ⟨C_ai, hCai, γ_ai, hγai, hai⟩ :=
    exists_surfaceMeasure_aInfty_harmonicMeasure_ball hrMin_W hrMinMax_W hM_W
  obtain ⟨_, _, hhm_pos_W⟩ := harmonicMeasure_ball_pos_and_lower hrMin_W hrMinMax_W hM_W
  set J_D_hi : ℝ := rMax ^ 3 * Real.sqrt (rMin ^ 2 + M ^ 2) / rMin ^ 2
  set J_D_lo : ℝ := rMin ^ 3 / rMax
  set J_W_hi : ℝ := rMax_W ^ 3 * Real.sqrt (rMin_W ^ 2 + M_W ^ 2) / rMin_W ^ 2
  set J_W_lo : ℝ := rMin_W ^ 3 / rMax_W
  have hJDhi : 0 < J_D_hi := div_pos (mul_pos (pow_pos hrMax 3)
    (Real.sqrt_pos.mpr (by positivity))) (sq_pos_of_pos hrMin)
  have hJDlo : 0 < J_D_lo := div_pos (pow_pos hrMin 3) hrMax
  have hJWhi : 0 < J_W_hi := div_pos (mul_pos (pow_pos hrMax 3)
    (Real.sqrt_pos.mpr (by positivity))) (sq_pos_of_pos hrMin_W)
  have hJWlo : 0 < J_W_lo := div_pos (pow_pos hrMin_W 3) hrMax
  set C_jac_DW : ℝ := J_D_hi / J_W_lo
  set C_jac_WD : ℝ := J_W_hi / J_D_lo
  set C_ball_WD : ℝ := 33 ^ 2 * surfaceUpperConst rMin_W rMax_W M_W / surfaceLowerConst rMin rMax M
  have hsloD := surfaceLowerConst_pos hrMin hrMax hM
  have hshiW := surfaceUpperConst_pos (M := M_W) hrMin_W hrMax
  have hCball_pos : 0 < C_ball_WD := by positivity
  set C_case1 : ℝ := C_jac_DW * C_ai * (C_ωG * C_en / 3) ^ γ_ai * C_jac_WD
  set C_case2 : ℝ := C_jac_DW * C_ai * (C_ωG * C_en / 3) ^ γ_ai * C_ball_WD
  set C_gl : ℝ := max C_case1 C_case2
  have hCgl_pos : 0 < C_gl := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨α, hα_gt1, C_gl, hCgl_pos, γ_ai, hγai,
    fun D hDmin hDmax hDM {u H} hu hu_c hH_c hH_eq hH_m {s γ lam} hs hγ hγ1 hlam ↦ ?_⟩
  have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
  set G_lam : Set Euclid3 :=
    {Q ∈ frontier D.openSet |
      2 * lam < truncArea D 2 s H Q ∧ (ntMax D.openSet α u Q).toReal ≤ γ * lam}
  set E_lam : Set Euclid3 := {Q ∈ frontier D.openSet | lam < truncArea D 4 s H Q}
  set F : Set Euclid3 := {Q ∈ frontier D.openSet | (ntMax D.openSet α u Q).toReal ≤ γ * lam}
  rcases G_lam.eq_empty_or_nonempty with hG_emp | ⟨Q_g0, hQg0⟩
  · rw [hG_emp, measure_empty]; exact zero_le
  -- Uniform bound on `|u|` on `closure D.openSet` so `ntMax D.openSet α u < ⊤` everywhere
  obtain ⟨M_u, hMu⟩ := D.isCompact_closure_openSet.exists_bound_of_continuousOn hu_c
  have hMu_nn : 0 ≤ M_u := (norm_nonneg (u 0)).trans (hMu 0 (subset_closure D.zero_mem_openSet))
  have hntMax_ne_top : ∀ Q : Euclid3, ntMax D.openSet α u Q ≠ ⊤ := fun Q ↦
    ne_of_lt ((ntMax_le fun x hx ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (by
        simpa [Real.norm_eq_abs] using
          hMu x (subset_closure ((mem_ntCone_iff_norm D.openSet _ _ _).mp hx).1))).trans_lt
      ENNReal.ofReal_lt_top)
  have hF_eq :
      F = frontier D.openSet ∩ (ntMax D.openSet α u ⁻¹' Ioi (ENNReal.ofReal (γ * lam)))ᶜ := by
    ext Q
    simp only [F, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_preimage, mem_Ioi, not_lt]
    constructor
    · rintro ⟨hQ, hle⟩
      refine ⟨hQ, ?_⟩
      rw [← ENNReal.ofReal_toReal (hntMax_ne_top Q)]
      exact ENNReal.ofReal_le_ofReal hle
    · rintro ⟨hQ, hle⟩
      refine ⟨hQ, ?_⟩
      rw [← ENNReal.ofReal_toReal (hntMax_ne_top Q)] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  have hF_closed : IsClosed F := by
    rw [hF_eq]
    exact isClosed_frontier.inter
      ((lowerSemicontinuous_iff_isOpen_preimage.mp
        (lowerSemicontinuous_ntMax D.openSet α u) _).isClosed_compl)
  have hF_sub : F ⊆ frontier D.openSet := fun _ h ↦ h.1
  have hF_ne : F.Nonempty := ⟨Q_g0, hQg0.1, hQg0.2.2⟩
  have hG_m : MeasurableSet G_lam :=
    (isClosed_frontier.measurableSet.inter
      ((isOpen_setOf_lt_truncArea D (by norm_num) hs (by positivity) hH_c hH_m).measurableSet.inter
        ((ENNReal.measurable_toReal.comp (measurable_ntMax D.openSet α u)) measurableSet_Iic)))
  -- Construct the sawtooth domain `W ⊂⊂ D` associated with `(F, s)`
  obtain ⟨W, hWmin, hWmax, hWM, hW_cl_sub, hW_cones, hW_close, hW_nt⟩ :=
    hsaw D hDmin hDmax hDM hF_closed hF_ne hF_sub hs
  have hW_sub : W.openSet ⊆ D.openSet := subset_closure.trans hW_cl_sub
  have hu_W : HarmonicOnNhd u W.openSet := hu.mono hW_sub
  have hu_Wc : ContinuousOn u (closure W.openSet) := hu_c.mono (hW_cl_sub.trans subset_closure)
  have hH_Wc : ContinuousOn H (closure W.openSet) := hH_c.mono (hW_cl_sub.trans subset_closure)
  have hH_Weq : EqOn (gradReal u) H W.openSet := hH_eq.mono hW_sub
  have hu_W_bnd : ∀ y ∈ closure W.openSet, |u y| ≤ γ * lam := by
    have hu_open : ∀ y ∈ W.openSet, |u y| ≤ γ * lam := fun y hy ↦ by
      obtain ⟨Q, hQF, hyQ⟩ := mem_iUnion₂.mp (hW_cones hy)
      have hyQ' := (mem_ntCone_iff_norm D.openSet _ _ _).mp hyQ
      have hyα : y ∈ ntCone D.openSet α Q :=
        (mem_ntCone_iff_norm D.openSet _ _ _).mpr ⟨hyQ'.1, hyQ'.2.trans_le
          (mul_le_mul_of_nonneg_right hα₀_le Metric.infDist_nonneg)⟩
      have h1 : ENNReal.ofReal |u y| ≤ ntMax D.openSet α u Q := by
        rw [← Real.eNorm_eq_ofReal_abs]
        exact le_ntMax_of_mem_ntCone hyα
      have h2 : ntMax D.openSet α u Q ≤ ENNReal.ofReal (γ * lam) := by
        rw [← ENNReal.ofReal_toReal (hntMax_ne_top Q)]; exact ENNReal.ofReal_le_ofReal hQF.2
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h1.trans h2)
    have hcl : IsClosed (closure W.openSet ∩ u ⁻¹' Icc (-(γ * lam)) (γ * lam)) :=
      ContinuousOn.preimage_isClosed_of_isClosed hu_Wc isClosed_closure isClosed_Icc
    intro y hy
    have hsub_cl : W.openSet ⊆ closure W.openSet ∩ u ⁻¹' Icc (-(γ * lam)) (γ * lam) :=
      fun w hw ↦ ⟨subset_closure hw, abs_le.mp (hu_open w hw)⟩
    exact abs_le.mpr (closure_minimal hsub_cl hcl hy).2
  -- Helper: transferring `D.surfaceMeasure` of `S ⊆ frontier D.openSet` to `W.surfaceMeasure`
  have hjac_DW : ∀ {S : Set Euclid3}, MeasurableSet S → S ⊆ frontier D.openSet →
      D.surfaceMeasure S ≤
        ENNReal.ofReal C_jac_DW * W.surfaceMeasure (W.bdryMap '' (D.bdryMap ⁻¹' S)) :=
    fun {S} hS hSsub ↦ by
      have hA_m : MeasurableSet (D.bdryMap ⁻¹' S) := hS.preimage D.continuous_bdryMap.measurable
      have hS_eq : D.bdryMap '' (D.bdryMap ⁻¹' S) = S := by
        rw [image_preimage_eq_iff, D.range_bdryMap]; exact hSsub
      have hD_hi := (D.surfaceMeasure_bdryMap_image_bounds hA_m).2
      have hW_lo := (W.surfaceMeasure_bdryMap_image_bounds hA_m).1
      rw [hS_eq, hDmin, hDmax, hDM] at hD_hi
      rw [hWmin, hWmax] at hW_lo
      have hheq : ENNReal.ofReal J_D_hi = ENNReal.ofReal C_jac_DW * ENNReal.ofReal J_W_lo := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [C_jac_DW]; field_simp [hJWlo.ne']
      calc D.surfaceMeasure S
          ≤ ENNReal.ofReal J_D_hi * (volume : Measure Euclid3).toSphere (D.bdryMap ⁻¹' S) := hD_hi
        _ = ENNReal.ofReal C_jac_DW *
              (ENNReal.ofReal J_W_lo * (volume : Measure Euclid3).toSphere (D.bdryMap ⁻¹' S)) := by
            rw [hheq, mul_assoc]
        _ ≤ ENNReal.ofReal C_jac_DW * W.surfaceMeasure (W.bdryMap '' (D.bdryMap ⁻¹' S)) :=
            mul_le_mul_of_nonneg_left hW_lo zero_le
  -- Helper: applying `A_∞` + unified localized Green energy on any ball `ball Q_W R` in `W`
  have hball_step : ∀ {Q_W : Euclid3} (_ : Q_W ∈ frontier W.openSet) {R : ℝ} (_ : 0 < R)
      {E_W : Set Euclid3} (_ : MeasurableSet E_W) (_ : E_W ⊆ ball Q_W R),
      (∀ q ∈ E_W, ENNReal.ofReal (3 * lam ^ 2) ≤
        ∫⁻ y in (W.openSet ∩ ball Q_W R) ∩ ntCone W.openSet β' q,
          ENNReal.ofReal ((Metric.infDist y D.openSetᶜ)⁻¹ * ‖H y‖ ^ 2)) →
      W.surfaceMeasure E_W ≤
        ENNReal.ofReal (C_ai * (C_ωG * C_en / 3) ^ γ_ai * γ ^ (2 * γ_ai)) *
          W.surfaceMeasure (ball Q_W R) := by
    intro Q_W hQW R hR E_W hEW_m hEW_sub hcone_lo
    have : IsProbabilityMeasure (W.harmonicMeasure 0) :=
      W.isProbabilityMeasure_harmonicMeasure W.zero_mem_openSet
    have hV_open : IsOpen (W.openSet ∩ ball Q_W R) := W.isOpen_openSet.inter isOpen_ball
    have hhm1 := harmonicMeasure_le_green_integral_of_cone_lower D W hCωG hlam hW_sub
      (fun hyW hy0 ↦ hωG W hWmin hWmax hWM hyW hy0) hH_Wc hH_m hV_open inter_subset_left
      hEW_m hcone_lo
    have hen1 := hen W hWmin hWmax hWM hQW hR hu_W hu_Wc hH_Wc hH_Weq (by positivity) hu_W_bnd
    have hhm2 : W.harmonicMeasure 0 E_W ≤
        ENNReal.ofReal ((C_ωG * C_en / 3) * γ ^ 2) * W.harmonicMeasure 0 (ball Q_W R) := by
      have hle_real : (C_ωG / (3 * lam ^ 2)) *
            ∫ y in W.openSet ∩ ball Q_W R, W.green 0 y * ‖H y‖ ^ 2 ≤
          ((C_ωG * C_en / 3) * γ ^ 2) * (W.harmonicMeasure 0 (ball Q_W R)).toReal := by
        calc (C_ωG / (3 * lam ^ 2)) *
              ∫ y in W.openSet ∩ ball Q_W R, W.green 0 y * ‖H y‖ ^ 2
            ≤ (C_ωG / (3 * lam ^ 2)) *
                (C_en * (γ * lam) ^ 2 * (W.harmonicMeasure 0 (ball Q_W R)).toReal) :=
              mul_le_mul_of_nonneg_left hen1 (by positivity)
          _ = ((C_ωG * C_en / 3) * γ ^ 2) * (W.harmonicMeasure 0 (ball Q_W R)).toReal := by
              field_simp [hlam.ne']
      calc W.harmonicMeasure 0 E_W
          ≤ ENNReal.ofReal (((C_ωG * C_en / 3) * γ ^ 2) *
              (W.harmonicMeasure 0 (ball Q_W R)).toReal) :=
            hhm1.trans (ENNReal.ofReal_le_ofReal hle_real)
        _ = ENNReal.ofReal ((C_ωG * C_en / 3) * γ ^ 2) * W.harmonicMeasure 0 (ball Q_W R) := by
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hai1 := hai W hWmin hWmax hWM hQW hR hEW_m
    rw [inter_eq_left.mpr hEW_sub] at hai1
    have hhm_rpow : W.harmonicMeasure 0 E_W ^ γ_ai ≤
        ENNReal.ofReal ((C_ωG * C_en / 3) ^ γ_ai * γ ^ (2 * γ_ai)) *
          W.harmonicMeasure 0 (ball Q_W R) ^ γ_ai := by
      have hpow_eq : ((C_ωG * C_en / 3) * γ ^ 2) ^ γ_ai =
          (C_ωG * C_en / 3) ^ γ_ai * γ ^ (2 * γ_ai) := by
        rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast γ 2,
          ← Real.rpow_mul hγ.le]; norm_num
      calc W.harmonicMeasure 0 E_W ^ γ_ai
          ≤ (ENNReal.ofReal ((C_ωG * C_en / 3) * γ ^ 2) *
              W.harmonicMeasure 0 (ball Q_W R)) ^ γ_ai :=
            ENNReal.rpow_le_rpow hhm2 hγai.le
        _ = ENNReal.ofReal (((C_ωG * C_en / 3) * γ ^ 2) ^ γ_ai) *
              W.harmonicMeasure 0 (ball Q_W R) ^ γ_ai := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hγai.le,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hγai.le]
        _ = ENNReal.ofReal ((C_ωG * C_en / 3) ^ γ_ai * γ ^ (2 * γ_ai)) *
              W.harmonicMeasure 0 (ball Q_W R) ^ γ_ai := by rw [hpow_eq]
    have hmul : W.surfaceMeasure E_W * W.harmonicMeasure 0 (ball Q_W R) ^ γ_ai ≤
        (ENNReal.ofReal (C_ai * (C_ωG * C_en / 3) ^ γ_ai * γ ^ (2 * γ_ai)) *
          W.surfaceMeasure (ball Q_W R)) * W.harmonicMeasure 0 (ball Q_W R) ^ γ_ai := by
      calc W.surfaceMeasure E_W * W.harmonicMeasure 0 (ball Q_W R) ^ γ_ai
          ≤ ENNReal.ofReal C_ai * W.surfaceMeasure (ball Q_W R) *
              (ENNReal.ofReal ((C_ωG * C_en / 3) ^ γ_ai * γ ^ (2 * γ_ai)) *
                W.harmonicMeasure 0 (ball Q_W R) ^ γ_ai) :=
            hai1.trans (mul_le_mul_of_nonneg_left hhm_rpow zero_le)
        _ = (ENNReal.ofReal C_ai *
              ENNReal.ofReal ((C_ωG * C_en / 3) ^ γ_ai * γ ^ (2 * γ_ai)) *
              W.surfaceMeasure (ball Q_W R)) * W.harmonicMeasure 0 (ball Q_W R) ^ γ_ai := by ring
        _ = (ENNReal.ofReal (C_ai * (C_ωG * C_en / 3) ^ γ_ai * γ ^ (2 * γ_ai)) *
              W.surfaceMeasure (ball Q_W R)) * W.harmonicMeasure 0 (ball Q_W R) ^ γ_ai := by
            rw [← ENNReal.ofReal_mul hCai.le, mul_assoc C_ai]
    have hne0 : W.harmonicMeasure 0 (ball Q_W R) ^ γ_ai ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr (hhm_pos_W W hWmin hWmax hWM hQW hR).2)
        (measure_ne_top _ _)).ne'
    have hnetop : W.harmonicMeasure 0 (ball Q_W R) ^ γ_ai ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hγai.le (measure_ne_top _ _)
    exact (ENNReal.mul_le_mul_iff_left hne0 hnetop).mp hmul
  -- Split into Case 1 (`frontier D ⊆ E_lam`) and Case 2 (`frontier D \ E_lam` nonempty)
  by_cases hE_all : frontier D.openSet ⊆ E_lam
  · -- Case 1: global ball `ball Q_W (3 * rMax)` covers all of `closure W.openSet`
    obtain ⟨θ₀, hθ₀_eq⟩ := D.range_bdryMap ▸ hQg0.1
    let Q₀_W : Euclid3 := W.bdryMap θ₀
    have hQ₀W_fr : Q₀_W ∈ frontier W.openSet := W.bdryMap_mem_frontier θ₀
    have hW_in_ball : closure W.openSet ⊆ ball Q₀_W (3 * rMax) := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm]
      have hy_le : ‖y‖ ≤ rMax := by
        by_cases hy0 : y = 0
        · rw [hy0, norm_zero]; exact hrMax.le
        · have h1 : W.gauge y ≤ 1 := by rwa [W.closure_openSet_eq] at hy
          have h2 : ‖y‖ = W.gauge y * W.ρ y := by
            rw [W.gauge_apply, div_mul_cancel₀ _ (W.ρ_ne_zero hy0)]
          nlinarith only [h1, h2, hWmax ▸ W.hρ_hi y hy0, W.ρ_pos hy0]
      have hQ_le : ‖Q₀_W‖ ≤ rMax := by
        have h := W.norm_le_rMax_of_mem_frontier hQ₀W_fr; rwa [hWmax] at h
      calc ‖y - Q₀_W‖ ≤ ‖y‖ + ‖Q₀_W‖ := norm_sub_le _ _
        _ ≤ rMax + rMax := add_le_add hy_le hQ_le
        _ < 3 * rMax := by linarith only [hrMax]
    let E_W : Set Euclid3 := W.bdryMap '' (D.bdryMap ⁻¹' G_lam)
    have hEW_m : MeasurableSet E_W :=
      W.measurableEmbedding_bdryMap.measurableSet_image.mpr
        (hG_m.preimage D.continuous_bdryMap.measurable)
    have hEW_sub : E_W ⊆ ball Q₀_W (3 * rMax) := by
      rintro _ ⟨θ, _, rfl⟩
      exact hW_in_ball (frontier_subset_closure (W.bdryMap_mem_frontier θ))
    have hcone_lo : ∀ q ∈ E_W, ENNReal.ofReal (3 * lam ^ 2) ≤
        ∫⁻ y in (W.openSet ∩ ball Q₀_W (3 * rMax)) ∩ ntCone W.openSet β' q,
          ENNReal.ofReal ((Metric.infDist y D.openSetᶜ)⁻¹ * ‖H y‖ ^ 2) := by
      rintro _ ⟨θ, hθG, rfl⟩
      have h4lt : ENNReal.ofReal ((2 * lam) ^ 2) < truncAreaSq D 2 s H (D.bdryMap θ) :=
        (lt_truncArea_iff D hs (by positivity) hH_c _).mp hθG.2.1
      have h3le : ENNReal.ofReal (3 * lam ^ 2) ≤ truncAreaSq D 2 s H (D.bdryMap θ) :=
        (ENNReal.ofReal_le_ofReal (by nlinarith only [hlam])).trans h4lt.le
      refine h3le.trans (lintegral_mono_set fun y hy ↦ ?_)
      have hnt := hW_nt θ ⟨hθG.1, hθG.2.2⟩ y hy.1 hy.2
      exact ⟨⟨hnt.1, hW_in_ball (subset_closure hnt.1)⟩, hnt.2.2.2⟩
    have hW_surf := hball_step hQ₀W_fr (by positivity) hEW_m hEW_sub hcone_lo
    have hW_ball_le : W.surfaceMeasure (ball Q₀_W (3 * rMax)) ≤
        ENNReal.ofReal C_jac_WD * D.surfaceMeasure E_lam := by
      have hW_hi := (W.surfaceMeasure_bdryMap_image_bounds MeasurableSet.univ).2
      have hD_lo := (D.surfaceMeasure_bdryMap_image_bounds MeasurableSet.univ).1
      rw [image_univ, W.range_bdryMap, hWmin, hWmax, hWM] at hW_hi
      rw [image_univ, D.range_bdryMap, hDmin, hDmax] at hD_lo
      have hheq : ENNReal.ofReal J_W_hi = ENNReal.ofReal C_jac_WD * ENNReal.ofReal J_D_lo := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [C_jac_WD]; field_simp [hJDlo.ne']
      calc W.surfaceMeasure (ball Q₀_W (3 * rMax))
          = W.surfaceMeasure (ball Q₀_W (3 * rMax) ∩ frontier W.openSet) :=
            (surfaceMeasure_inter_frontier W isOpen_ball.measurableSet).symm
        _ ≤ W.surfaceMeasure (frontier W.openSet) := measure_mono inter_subset_right
        _ ≤ ENNReal.ofReal J_W_hi * (volume : Measure Euclid3).toSphere univ := hW_hi
        _ = ENNReal.ofReal C_jac_WD *
              (ENNReal.ofReal J_D_lo * (volume : Measure Euclid3).toSphere univ) := by
            rw [hheq, mul_assoc]
        _ ≤ ENNReal.ofReal C_jac_WD * D.surfaceMeasure (frontier D.openSet) :=
            mul_le_mul_of_nonneg_left hD_lo zero_le
        _ ≤ ENNReal.ofReal C_jac_WD * D.surfaceMeasure E_lam :=
            mul_le_mul_of_nonneg_left (measure_mono hE_all) zero_le
    calc D.surfaceMeasure G_lam
        ≤ ENNReal.ofReal C_jac_DW * W.surfaceMeasure E_W := hjac_DW hG_m (fun _ h ↦ h.1)
      _ ≤ ENNReal.ofReal C_jac_DW *
            (ENNReal.ofReal (C_ai * (C_ωG * C_en / 3) ^ γ_ai * γ ^ (2 * γ_ai)) *
              W.surfaceMeasure (ball Q₀_W (3 * rMax))) :=
          mul_le_mul_of_nonneg_left hW_surf zero_le
      _ ≤ ENNReal.ofReal C_jac_DW *
            (ENNReal.ofReal (C_ai * (C_ωG * C_en / 3) ^ γ_ai * γ ^ (2 * γ_ai)) *
              (ENNReal.ofReal C_jac_WD * D.surfaceMeasure E_lam)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW_ball_le zero_le) zero_le
      _ = ENNReal.ofReal (C_case1 * γ ^ (2 * γ_ai)) * D.surfaceMeasure E_lam := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; dsimp only [C_case1]; ring
      _ ≤ ENNReal.ofReal (C_gl * γ ^ (2 * γ_ai)) * D.surfaceMeasure E_lam := by
          refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
          gcongr; exact le_max_left _ _
  · -- Case 2: `F_out := frontier D.openSet \ E_lam` is closed and nonempty; apply Vitali covering
    set F_out : Set Euclid3 := frontier D.openSet \ E_lam
    have hFout_ne : F_out.Nonempty := not_subset.mp hE_all
    have hFout_eq : F_out = frontier D.openSet ∩ {Q | lam < truncArea D 4 s H Q}ᶜ := by
      ext Q; simp [F_out, E_lam]
    have hFout_closed : IsClosed F_out := by
      rw [hFout_eq]
      exact isClosed_frontier.inter
        (isOpen_setOf_lt_truncArea D (by norm_num) hs hlam hH_c hH_m).isClosed_compl
    have hFout_comp : IsCompact F_out :=
      (D.isCompact_closure_openSet.of_isClosed_subset isClosed_frontier frontier_subset_closure
        ).of_isClosed_subset hFout_closed sdiff_subset
    have hG_sub_E : G_lam ⊆ E_lam := fun Q hQ ↦ by
      refine ⟨hQ.1, ?_⟩
      have hmono : truncAreaSq D 2 s H Q ≤ truncAreaSq D 4 s H Q :=
        lintegral_mono_set fun y hy ↦
          let hnt := (mem_ntCone_iff_norm D.openSet _ _ _).mp hy.1
          ⟨(mem_ntCone_iff_norm D.openSet _ _ _).mpr ⟨hnt.1, hnt.2.trans_le
            (mul_le_mul_of_nonneg_right (by norm_num) Metric.infDist_nonneg)⟩, hy.2⟩
      have hle : truncArea D 2 s H Q ≤ truncArea D 4 s H Q :=
        Real.sqrt_le_sqrt (ENNReal.toReal_mono (truncAreaSq_ne_top D hs hH_c Q) hmono)
      linarith only [hQ.2.1, hle, hlam]
    let r : Euclid3 → ℝ := fun Q ↦ Metric.infDist Q F_out / 20
    have hr_pos : ∀ Q ∈ G_lam, 0 < r Q := fun Q hQ ↦ by
      have hnot : Q ∉ F_out := fun h ↦ h.2 (hG_sub_E hQ)
      exact div_pos ((hFout_closed.notMem_iff_infDist_pos hFout_ne).mp hnot) (by norm_num)
    have hr_le : ∀ Q ∈ G_lam, r Q ≤ rMax / 10 := fun Q hQ ↦ by
      obtain ⟨P, hP⟩ := hFout_ne
      have hd : Metric.infDist Q F_out ≤ 2 * rMax := by
        calc Metric.infDist Q F_out ≤ dist Q P := Metric.infDist_le_dist_of_mem hP
          _ = ‖Q - P‖ := dist_eq_norm Q P
          _ ≤ ‖Q‖ + ‖P‖ := norm_sub_le _ _
          _ ≤ rMax + rMax := add_le_add
              (by have h := D.norm_le_rMax_of_mem_frontier hQ.1; rwa [hDmax] at h)
              (by have h := D.norm_le_rMax_of_mem_frontier hP.1; rwa [hDmax] at h)
          _ = 2 * rMax := by ring
      dsimp only [r]; linarith only [hd]
    obtain ⟨U, hUG, hU_disj, hU_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_ball G_lam id r (rMax / 10) hr_le 5
        (by norm_num)
    have hU_cnt : U.Countable :=
      hU_disj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
        (fun Q hQ ↦ ⟨Q, mem_ball_self (hr_pos Q (hUG hQ))⟩)
    have : Countable U := hU_cnt.to_subtype
    -- Per-ball estimate for every Whitney center `Q_i ∈ U`
    have hper_ball : ∀ Q_i ∈ U,
        D.surfaceMeasure (G_lam ∩ ball Q_i (5 * r Q_i)) ≤
          ENNReal.ofReal (C_case2 * γ ^ (2 * γ_ai)) * D.surfaceMeasure (ball Q_i (r Q_i)) := by
      intro Q_i hQiU
      have hQiG : Q_i ∈ G_lam := hUG hQiU
      set r_i : ℝ := r Q_i
      have hri_pos : 0 < r_i := hr_pos Q_i hQiG
      have hri_le : r_i ≤ rMax / 10 := hr_le Q_i hQiG
      obtain ⟨θ_i, hθi_eq⟩ := D.range_bdryMap ▸ hQiG.1
      let Q_iW : Euclid3 := W.bdryMap θ_i
      have hQiW_fr : Q_iW ∈ frontier W.openSet := W.bdryMap_mem_frontier θ_i
      obtain ⟨Q_out, hQout, hQout_min⟩ :=
        hFout_comp.exists_isMinOn hFout_ne (continuous_const.dist continuous_id).continuousOn
      have hdist_out : ‖Q_i - Q_out‖ = 20 * r_i := by
        have h1 : dist Q_i Q_out = Metric.infDist Q_i F_out :=
          le_antisymm ((Metric.le_infDist hFout_ne).mpr fun z hz ↦ hQout_min hz)
            (Metric.infDist_le_dist_of_mem hQout)
        rw [← dist_eq_norm, h1]; dsimp only [r_i, r]; ring
      -- Automatic height bound `s ≤ 10 * r_i`
      have hs_le : s ≤ 10 * r_i := by
        by_contra! hlt
        have hsub : ntCone D.openSet 2 Q_i ∩ {y | s < Metric.infDist y D.openSetᶜ} ⊆
            ntCone D.openSet 4 Q_out ∩ {y | s < Metric.infDist y D.openSetᶜ} := fun y hy ↦ by
          have hnt := (mem_ntCone_iff_norm D.openSet _ _ _).mp hy.1
          refine ⟨(mem_ntCone_iff_norm D.openSet _ _ _).mpr ⟨hnt.1, ?_⟩, hy.2⟩
          have htri : ‖y - Q_out‖ ≤ ‖y - Q_i‖ + ‖Q_i - Q_out‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (y - Q_i) (Q_i - Q_out)
          have hsy : s < Metric.infDist y D.openSetᶜ := hy.2
          linarith only [htri, hnt.2, hdist_out, hlt, hsy]
        have hsq_le : truncAreaSq D 2 s H Q_i ≤ truncAreaSq D 4 s H Q_out :=
          lintegral_mono_set hsub
        have hS_le : truncArea D 2 s H Q_i ≤ truncArea D 4 s H Q_out :=
          Real.sqrt_le_sqrt (ENNReal.toReal_mono (truncAreaSq_ne_top D hs hH_c Q_out) hsq_le)
        have hQout_le : truncArea D 4 s H Q_out ≤ lam := by
          by_contra! hgt; exact hQout.2 ⟨hQout.1, hgt⟩
        linarith only [hQiG.2.1, hS_le, hQout_le, hlam]
      have hclose_i : ‖Q_i - Q_iW‖ ≤ (5 / 4) * r_i := by
        have h1 := hW_close θ_i (hθi_eq.symm ▸ ⟨hQiG.1, hQiG.2.2⟩)
        rw [hθi_eq] at h1
        linarith only [h1, hs_le]
      set R_i : ℝ := 33 * r_i
      have hRi_pos : 0 < R_i := by positivity
      let E_i : Set Euclid3 := G_lam ∩ ball Q_i (5 * r_i)
      let E_iW : Set Euclid3 := W.bdryMap '' (D.bdryMap ⁻¹' E_i)
      have hEi_m : MeasurableSet E_i := hG_m.inter isOpen_ball.measurableSet
      have hEiW_m : MeasurableSet E_iW :=
        W.measurableEmbedding_bdryMap.measurableSet_image.mpr
          (hEi_m.preimage D.continuous_bdryMap.measurable)
      have hEiW_sub : E_iW ⊆ ball Q_iW R_i := by
        rintro _ ⟨θ, hθE, rfl⟩
        rw [mem_ball, dist_eq_norm]
        have h1 : ‖W.bdryMap θ - D.bdryMap θ‖ ≤ (5 / 4) * r_i := by
          rw [norm_sub_rev]
          linarith only [hW_close θ ⟨hθE.1.1, hθE.1.2.2⟩, hs_le]
        have h2 : ‖D.bdryMap θ - Q_i‖ < 5 * r_i := by
          simpa [mem_ball, dist_eq_norm] using hθE.2
        have htri1 : ‖W.bdryMap θ - Q_iW‖ ≤
            ‖W.bdryMap θ - D.bdryMap θ‖ + ‖D.bdryMap θ - Q_i‖ + ‖Q_i - Q_iW‖ := by
          have ha : ‖W.bdryMap θ - Q_iW‖ ≤ ‖W.bdryMap θ - D.bdryMap θ‖ + ‖D.bdryMap θ - Q_iW‖ := by
            simpa [sub_add_sub_cancel] using
              norm_add_le (W.bdryMap θ - D.bdryMap θ) (D.bdryMap θ - Q_iW)
          have hb : ‖D.bdryMap θ - Q_iW‖ ≤ ‖D.bdryMap θ - Q_i‖ + ‖Q_i - Q_iW‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (D.bdryMap θ - Q_i) (Q_i - Q_iW)
          linarith only [ha, hb]
        dsimp only [R_i]
        linarith only [htri1, h1, h2, hclose_i, hri_pos]
      -- Lower bound on truncated cone inside `W ∩ ball Q_iW R_i` by splitting at `δ_D = 13 * r_i`
      have hcone_lo : ∀ q ∈ E_iW, ENNReal.ofReal (3 * lam ^ 2) ≤
          ∫⁻ y in (W.openSet ∩ ball Q_iW R_i) ∩ ntCone W.openSet β' q,
            ENNReal.ofReal ((Metric.infDist y D.openSetᶜ)⁻¹ * ‖H y‖ ^ 2) := by
        rintro _ ⟨θ, hθE, rfl⟩
        let Q := D.bdryMap θ
        have hQ_dist : ‖Q - Q_i‖ < 5 * r_i := by
          simpa [mem_ball, dist_eq_norm] using hθE.2
        let f : Euclid3 → ℝ≥0∞ :=
          fun y ↦ ENNReal.ofReal ((Metric.infDist y D.openSetᶜ)⁻¹ * ‖H y‖ ^ 2)
        let C_full := ntCone D.openSet 2 Q ∩ {y | s < Metric.infDist y D.openSetᶜ}
        let C_lo := C_full ∩ {y | Metric.infDist y D.openSetᶜ < 13 * r_i}
        let C_hi := C_full ∩ {y | 13 * r_i ≤ Metric.infDist y D.openSetᶜ}
        have hC_sub_union : C_full ⊆ C_lo ∪ C_hi := fun y hy ↦ by
          by_cases hlt : Metric.infDist y D.openSetᶜ < 13 * r_i
          · exact Or.inl ⟨hy, hlt⟩
          · exact Or.inr ⟨hy, not_lt.mp hlt⟩
        have hChi_sub :
            C_hi ⊆ ntCone D.openSet 4 Q_out ∩ {y | s < Metric.infDist y D.openSetᶜ} :=
          fun y hy ↦ by
            have hnt := (mem_ntCone_iff_norm D.openSet _ _ _).mp hy.1.1
            refine ⟨(mem_ntCone_iff_norm D.openSet _ _ _).mpr ⟨hnt.1, ?_⟩, hy.1.2⟩
            have htri1 : ‖y - Q_out‖ ≤ ‖y - Q‖ + ‖Q - Q_i‖ + ‖Q_i - Q_out‖ := by
              have ha : ‖y - Q_out‖ ≤ ‖y - Q‖ + ‖Q - Q_out‖ := by
                simpa [sub_add_sub_cancel] using norm_add_le (y - Q) (Q - Q_out)
              have hb : ‖Q - Q_out‖ ≤ ‖Q - Q_i‖ + ‖Q_i - Q_out‖ := by
                simpa [sub_add_sub_cancel] using norm_add_le (Q - Q_i) (Q_i - Q_out)
              linarith only [ha, hb]
            have h13 : 13 * r_i ≤ Metric.infDist y D.openSetᶜ := hy.2
            linarith only [htri1, hnt.2, hQ_dist, hdist_out, h13, hri_pos]
        have hClo_sub :
            C_lo ⊆ (W.openSet ∩ ball Q_iW R_i) ∩ ntCone W.openSet β' (W.bdryMap θ) :=
          fun y hy ↦ by
            have hnt := hW_nt θ ⟨hθE.1.1, hθE.1.2.2⟩ y hy.1.1 hy.1.2
            refine ⟨⟨hnt.1, ?_⟩, hnt.2.2.2⟩
            rw [mem_ball, dist_eq_norm]
            have htri1 : ‖y - Q_iW‖ ≤ ‖y - Q‖ + ‖Q - Q_i‖ + ‖Q_i - Q_iW‖ := by
              have ha : ‖y - Q_iW‖ ≤ ‖y - Q‖ + ‖Q - Q_iW‖ := by
                simpa [sub_add_sub_cancel] using norm_add_le (y - Q) (Q - Q_iW)
              have hb : ‖Q - Q_iW‖ ≤ ‖Q - Q_i‖ + ‖Q_i - Q_iW‖ := by
                simpa [sub_add_sub_cancel] using norm_add_le (Q - Q_i) (Q_i - Q_iW)
              linarith only [ha, hb]
            have h13 : Metric.infDist y D.openSetᶜ < 13 * r_i := hy.2
            have hnt2 := ((mem_ntCone_iff_norm D.openSet _ _ _).mp hy.1.1).2
            dsimp only [R_i]
            linarith only [htri1, hnt2, hQ_dist, hclose_i, h13, hri_pos]
        have hhi_le : ∫⁻ y in C_hi, f y ≤ ENNReal.ofReal (lam ^ 2) := by
          have hQout_le : truncArea D 4 s H Q_out ≤ lam := by
            by_contra! hgt; exact hQout.2 ⟨hQout.1, hgt⟩
          calc ∫⁻ y in C_hi, f y
              ≤ truncAreaSq D 4 s H Q_out := lintegral_mono_set hChi_sub
            _ = ENNReal.ofReal (truncArea D 4 s H Q_out ^ 2) :=
                (ofReal_truncArea_sq D hs hH_c Q_out).symm
            _ ≤ ENNReal.ofReal (lam ^ 2) :=
                ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Real.sqrt_nonneg _) hQout_le 2)
        have hfull_gt : ENNReal.ofReal (4 * lam ^ 2) ≤ ∫⁻ y in C_full, f y := by
          have h1 := (lt_truncArea_iff D hs (by positivity) hH_c Q).mp hθE.1.2.1
          rw [show (2 * lam) ^ 2 = 4 * lam ^ 2 by ring] at h1
          exact h1.le
        have hsum_ge : ENNReal.ofReal (4 * lam ^ 2) ≤
            (∫⁻ y in C_lo, f y) + ENNReal.ofReal (lam ^ 2) := by
          calc ENNReal.ofReal (4 * lam ^ 2)
              ≤ ∫⁻ y in C_full, f y := hfull_gt
            _ ≤ ∫⁻ y in C_lo ∪ C_hi, f y := lintegral_mono_set hC_sub_union
            _ ≤ (∫⁻ y in C_lo, f y) + ∫⁻ y in C_hi, f y := lintegral_union_le ..
            _ ≤ (∫⁻ y in C_lo, f y) + ENNReal.ofReal (lam ^ 2) :=
                add_le_add_right hhi_le _
        have h3_le : ENNReal.ofReal (3 * lam ^ 2) ≤ ∫⁻ y in C_lo, f y := by
          have hadd : ENNReal.ofReal (3 * lam ^ 2) + ENNReal.ofReal (lam ^ 2) =
              ENNReal.ofReal (4 * lam ^ 2) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
          rw [← hadd] at hsum_ge
          exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum_ge
        exact h3_le.trans (lintegral_mono_set hClo_sub)
      have hW_surf := hball_step hQiW_fr hRi_pos hEiW_m hEiW_sub hcone_lo
      -- Compare `W.surfaceMeasure (ball Q_iW R_i)` with `D.surfaceMeasure (ball Q_i r_i)`
      have hball_cmp : W.surfaceMeasure (ball Q_iW R_i) ≤
          ENNReal.ofReal C_ball_WD * D.surfaceMeasure (ball Q_i r_i) := by
        have : IsFiniteMeasure W.surfaceMeasure := W.isFiniteMeasure_surfaceMeasure
        have hW_up : W.surfaceMeasure.real (ball Q_iW R_i) ≤
            surfaceUpperConst rMin_W rMax_W M_W * R_i ^ 2 := by
          have h1 := W.surfaceMeasure_real_closedBall_le hQiW_fr hRi_pos
          rw [hWmin, hWmax, hWM] at h1
          exact (measureReal_mono ball_subset_closedBall (measure_ne_top _ _)).trans h1
        have hD_lo : surfaceLowerConst rMin rMax M * r_i ^ 2 ≤
            D.surfaceMeasure.real (ball Q_i r_i) := by
          have h1 := D.surfaceMeasure_real_ball_ge hQiG.1 hri_pos
            (by rw [hDmax]; linarith only [hri_le, hrMax])
          rwa [hDmin, hDmax, hDM] at h1
        have hreal : W.surfaceMeasure.real (ball Q_iW R_i) ≤
            C_ball_WD * D.surfaceMeasure.real (ball Q_i r_i) := by
          calc W.surfaceMeasure.real (ball Q_iW R_i)
              ≤ surfaceUpperConst rMin_W rMax_W M_W * R_i ^ 2 := hW_up
            _ = C_ball_WD * (surfaceLowerConst rMin rMax M * r_i ^ 2) := by
                change 0 < surfaceLowerConst rMin rMax M at hsloD
                dsimp only [C_ball_WD, R_i]; field_simp [hsloD.ne']
            _ ≤ C_ball_WD * D.surfaceMeasure.real (ball Q_i r_i) :=
                mul_le_mul_of_nonneg_left hD_lo hCball_pos.le
        rw [← ENNReal.ofReal_toReal (measure_ne_top W.surfaceMeasure _),
          ← ENNReal.ofReal_toReal (measure_ne_top D.surfaceMeasure _),
          ← ENNReal.ofReal_mul hCball_pos.le]
        exact ENNReal.ofReal_le_ofReal hreal
      calc D.surfaceMeasure E_i
          ≤ ENNReal.ofReal C_jac_DW * W.surfaceMeasure E_iW :=
            hjac_DW hEi_m (inter_subset_left.trans fun _ h ↦ h.1)
        _ ≤ ENNReal.ofReal C_jac_DW *
              (ENNReal.ofReal (C_ai * (C_ωG * C_en / 3) ^ γ_ai * γ ^ (2 * γ_ai)) *
                W.surfaceMeasure (ball Q_iW R_i)) :=
            mul_le_mul_of_nonneg_left hW_surf zero_le
        _ ≤ ENNReal.ofReal C_jac_DW *
              (ENNReal.ofReal (C_ai * (C_ωG * C_en / 3) ^ γ_ai * γ ^ (2 * γ_ai)) *
                (ENNReal.ofReal C_ball_WD * D.surfaceMeasure (ball Q_i r_i))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hball_cmp zero_le) zero_le
        _ = ENNReal.ofReal (C_case2 * γ ^ (2 * γ_ai)) * D.surfaceMeasure (ball Q_i r_i) := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; dsimp only [C_case2]; ring
    -- Sum over the countable disjoint Whitney family `U`
    have hG_cov : G_lam ⊆ ⋃ Q_i : U, (G_lam ∩ ball (Q_i : Euclid3) (5 * r Q_i)) := fun Q hQ ↦ by
      obtain ⟨Q_i, hQiU, hsub⟩ := hU_cov Q hQ
      exact mem_iUnion.mpr ⟨⟨Q_i, hQiU⟩, hQ, hsub (mem_ball_self (hr_pos Q hQ))⟩
    have hU_in_E : (⋃ Q_i : U, ball (Q_i : Euclid3) (r Q_i)) ∩ frontier D.openSet ⊆ E_lam := by
      rintro Q ⟨hQU, hQfr⟩
      obtain ⟨⟨Q_i, hQiU⟩, hQB⟩ := mem_iUnion.mp hQU
      by_contra hnotE
      have hQout : Q ∈ F_out := ⟨hQfr, hnotE⟩
      have hd1 : Metric.infDist Q_i F_out ≤ dist Q_i Q := Metric.infDist_le_dist_of_mem hQout
      have hd2 : dist Q_i Q < r Q_i := by rwa [mem_ball, dist_comm] at hQB
      have hri := hr_pos Q_i (hUG hQiU)
      dsimp only [r] at hd2 hri
      linarith only [hd1, hd2, hri]
    have htsum_le : ∑' Q_i : U, D.surfaceMeasure (ball (Q_i : Euclid3) (r Q_i)) ≤
        D.surfaceMeasure E_lam := by
      have hdisj_sub :
          Pairwise (Function.onFun Disjoint fun Q_i : U ↦ ball (Q_i : Euclid3) (r Q_i)) :=
        fun a b hab ↦ hU_disj a.2 b.2 (Subtype.coe_ne_coe.mpr hab)
      have hunion_m : MeasurableSet (⋃ Q_i : U, ball (Q_i : Euclid3) (r Q_i)) :=
        MeasurableSet.iUnion fun _ ↦ isOpen_ball.measurableSet
      rw [← measure_iUnion hdisj_sub (fun _ ↦ isOpen_ball.measurableSet),
        ← surfaceMeasure_inter_frontier D hunion_m]
      exact measure_mono hU_in_E
    calc D.surfaceMeasure G_lam
        ≤ D.surfaceMeasure (⋃ Q_i : U, (G_lam ∩ ball (Q_i : Euclid3) (5 * r Q_i))) :=
          measure_mono hG_cov
      _ ≤ ∑' Q_i : U, D.surfaceMeasure (G_lam ∩ ball (Q_i : Euclid3) (5 * r Q_i)) :=
          measure_iUnion_le _
      _ ≤ ∑' Q_i : U, ENNReal.ofReal (C_case2 * γ ^ (2 * γ_ai)) *
            D.surfaceMeasure (ball (Q_i : Euclid3) (r Q_i)) :=
          tsum_le_tsum fun Q_i ↦ hper_ball Q_i.1 Q_i.2
      _ = ENNReal.ofReal (C_case2 * γ ^ (2 * γ_ai)) *
            ∑' Q_i : U, D.surfaceMeasure (ball (Q_i : Euclid3) (r Q_i)) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (C_case2 * γ ^ (2 * γ_ai)) * D.surfaceMeasure E_lam :=
          mul_le_mul_of_nonneg_left htsum_le zero_le
      _ ≤ ENNReal.ofReal (C_gl * γ ^ (2 * γ_ai)) * D.surfaceMeasure E_lam := by
          refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
          gcongr; exact le_max_right _ _


end MeasureTheory
