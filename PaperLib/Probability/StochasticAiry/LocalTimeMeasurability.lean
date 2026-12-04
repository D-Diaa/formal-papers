module

public import PaperLib.Probability.StochasticAiry.LocalTime
public import PaperLib.Probability.StochasticAiry.ReflectedCoupling

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Joint Measurability of Reflected Bridge Local Times and Self-Intersection Energy

Establishes joint Borel measurability for the pathwise local-time constructions in
`PaperLib.Probability.StochasticAiry.LocalTime`:

1. Measurability of pathwise range intervals and `L²`-norm differences on countable rational clamps.
2. Joint Borel measurability of `reflectedLocalTimeEndpoints t x y B`,
   `reflectedLocalTime t x B`, and
   `fun q : ℝ × (Ω_B × ℝ) × ℝ ↦ reflectedLocalTime t q.1 B q.2.1 q.2.2`,
   together with Borel measurability into `SAOHalfLineL2` (`measurable_reflectedLocalTime_toLp`,
   `measurable_reflectedLocalTime_toLp_joint`).
3. Measurability of `halfLineL2NormSq (reflectedLocalTime t x B ω)` and `halfLineInner` pairings
   against the Airy potential `airyPotential` and between two independent reflected local times.
4. Borel measurability of `originBoundaryLocalTime` (including jointly in `(x, ω)`),
   `pathUnrefrLocalTime`, and `unitBrownianSelfInter`.

## Main declarations

* `ProbabilityTheory.measurable_uncurry_reflectedLocalTimeEndpoints`,
  `ProbabilityTheory.measurable_uncurry_reflectedLocalTime`,
  `ProbabilityTheory.measurable_reflectedLocalTime_prod`,
  `ProbabilityTheory.measurable_reflectedLocalTime_joint`,
  `ProbabilityTheory.measurable_reflectedLocalTime_toLp`,
  `ProbabilityTheory.stronglyMeasurable_reflectedLocalTime_toLp`,
  `ProbabilityTheory.measurable_reflectedLocalTime_toLp_joint`,
  `ProbabilityTheory.stronglyMeasurable_reflectedLocalTime_toLp_joint`.
* `ProbabilityTheory.measurable_halfLineL2NormSq_reflectedLocalTime`,
  `ProbabilityTheory.measurable_halfLineInner_reflectedLocalTime_airyPotential`,
  `ProbabilityTheory.measurable_halfLineInner_reflectedLocalTime_prod`,
  `ProbabilityTheory.measurable_halfLineInner_reflectedLocalTime_prod_at`.
* `ProbabilityTheory.measurable_originBoundaryLocalTime`,
  `ProbabilityTheory.measurable_originBoundaryLocalTime_joint`,
  `ProbabilityTheory.measurable_uncurry_pathUnrefrLocalTime`,
  `ProbabilityTheory.measurable_unitBrownianSelfInter`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace ProbabilityTheory

section JointMeasurability

private lemma summable_iff_iSup_sum_range_ennreal_lt_top {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) :
    Summable u ↔ (⨆ N : ℕ, ∑ n ∈ Finset.range N, ENNReal.ofReal (u n)) < ⊤ := by
  refine ⟨fun hs ↦ lt_of_le_of_lt (iSup_le fun N ↦ ?_)
      (ENNReal.ofReal_lt_top (r := ∑' n, u n)), fun hlt ↦ ?_⟩
  · rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hu n]
    exact ENNReal.ofReal_le_ofReal (hs.sum_le_tsum (Finset.range N) fun n _ ↦ hu n)
  · refine summable_of_sum_range_le
        (c := (⨆ N : ℕ, ∑ n ∈ Finset.range N, ENNReal.ofReal (u n)).toReal) hu fun N ↦ ?_
    have h1 : ENNReal.ofReal (∑ n ∈ Finset.range N, u n) ≤
        ⨆ M : ℕ, ∑ n ∈ Finset.range M, ENNReal.ofReal (u n) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hu n]
      exact le_iSup (fun M : ℕ ↦ ∑ n ∈ Finset.range M, ENNReal.ofReal (u n)) N
    have h2 := ENNReal.toReal_mono hlt.ne h1
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ hu n)] at h2

private lemma measurableSet_summable_of_nonneg {α : Type*} [MeasurableSpace α]
    {u : ℕ → α → ℝ} (hu_meas : ∀ n, Measurable (u n)) (hu_nn : ∀ n a, 0 ≤ u n a) :
    MeasurableSet {a : α | Summable (fun n ↦ u n a)} := by
  have heq : {a : α | Summable (fun n ↦ u n a)} =
      {a : α | (⨆ N : ℕ, ∑ n ∈ Finset.range N, ENNReal.ofReal (u n a)) < ⊤} := by
    ext a; exact summable_iff_iSup_sum_range_ennreal_lt_top fun n ↦ hu_nn n a
  rw [heq]
  exact measurableSet_lt
    (Measurable.iSup fun N ↦ Finset.measurable_sum _ fun n _ ↦ (hu_meas n).ennreal_ofReal)
    measurable_const

private def ratClamp (t : ℝ) (q : ℚ) : ℝ≥0 := (max 0 (min t (q : ℝ))).toNNReal

private lemma coe_ratClamp_mem_Icc {t : ℝ} (ht : 0 ≤ t) (q : ℚ) :
    ((ratClamp t q : ℝ≥0) : ℝ) ∈ Set.Icc 0 t := by
  have h : ((ratClamp t q : ℝ≥0) : ℝ) = max 0 (min t (q : ℝ)) := max_eq_left (le_max_left _ _)
  rw [h]; exact ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩

private lemma ratClamp_range_subset {X : ℝ≥0 → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    Set.range (fun q : ℚ ↦ X (ratClamp t q)) ⊆
      (fun s : ℝ ↦ X s.toNNReal) '' Set.Icc 0 t := by
  rintro _ ⟨q, rfl⟩; exact ⟨_, coe_ratClamp_mem_Icc ht q, by simp⟩

private lemma exists_ratClamp_dist_lt {X : ℝ≥0 → ℝ} (hX : Continuous X) {t s ε : ℝ}
    (hs : s ∈ Set.Icc 0 t) (hε : 0 < ε) :
    ∃ q : ℚ, |X (ratClamp t q) - X s.toNNReal| < ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp ((hX.comp continuous_real_toNNReal).continuousAt (x := s)) ε hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self s hδ_pos)
  have hcl : |((ratClamp t q : ℝ≥0) : ℝ) - s| ≤ |(q : ℝ) - s| := by
    rw [show ((ratClamp t q : ℝ≥0) : ℝ) = max 0 (min t (q : ℝ)) from
      max_eq_left (le_max_left _ _)]
    rcases le_or_gt (q : ℝ) 0 with hq0 | hq0
    · rw [min_eq_right ((hq0.trans hs.1).trans hs.2), max_eq_left hq0, abs_sub_comm 0 s,
        sub_zero, abs_of_nonneg hs.1, abs_sub_comm (q : ℝ) s,
        abs_of_nonneg (sub_nonneg.mpr (hq0.trans hs.1))]
      linarith
    · rcases le_or_gt (q : ℝ) t with hqt | hqt
      · rw [min_eq_right hqt, max_eq_right hq0.le]
      · rw [min_eq_left hqt.le, max_eq_right (hs.1.trans hs.2),
          abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg (sub_nonneg.mpr (hs.2.trans hqt.le))]
        linarith
  have hd : dist ((ratClamp t q : ℝ≥0) : ℝ) s < δ :=
    (Real.dist_eq _ _).symm ▸ hcl.trans_lt (by rw [abs_lt]; constructor <;> linarith)
  exact ⟨q, by simpa only [Function.comp_apply, Real.toNNReal_coe, Real.dist_eq] using hδ hd⟩

private lemma sInf_image_Icc_eq_iInf_rat {X : ℝ≥0 → ℝ} (hX : Continuous X) {t : ℝ} (ht : 0 ≤ t) :
    sInf ((fun s : ℝ ↦ X s.toNNReal) '' Set.Icc 0 t) = ⨅ q : ℚ, X (ratClamp t q) := by
  have hc : IsCompact ((fun s : ℝ ↦ X s.toNNReal) '' Set.Icc 0 t) :=
    isCompact_Icc.image (hX.comp continuous_real_toNNReal)
  refine le_antisymm
    (le_ciInf fun q ↦ csInf_le hc.bddBelow (ratClamp_range_subset ht ⟨q, rfl⟩))
    (le_csInf ((Set.nonempty_Icc.mpr ht).image _) ?_)
  rintro _ ⟨s, hs, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨q, hq⟩ := exists_ratClamp_dist_lt hX hs hε
  linarith [ciInf_le (hc.bddBelow.mono (ratClamp_range_subset ht)) q, (abs_lt.mp hq).2]

private lemma sSup_image_Icc_eq_iSup_rat {X : ℝ≥0 → ℝ} (hX : Continuous X) {t : ℝ} (ht : 0 ≤ t) :
    sSup ((fun s : ℝ ↦ X s.toNNReal) '' Set.Icc 0 t) = ⨆ q : ℚ, X (ratClamp t q) := by
  have hc : IsCompact ((fun s : ℝ ↦ X s.toNNReal) '' Set.Icc 0 t) :=
    isCompact_Icc.image (hX.comp continuous_real_toNNReal)
  refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr ht).image _) ?_)
    (ciSup_le fun q ↦ le_csSup hc.bddAbove (ratClamp_range_subset ht ⟨q, rfl⟩))
  rintro _ ⟨s, hs, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨q, hq⟩ := exists_ratClamp_dist_lt hX hs hε
  linarith [le_ciSup (hc.bddAbove.mono (ratClamp_range_subset ht)) q, (abs_lt.mp hq).1]

private lemma measurableSet_mem_range_Icc {α : Type*} [MeasurableSpace α]
    {Y : α → ℝ≥0 → ℝ} (hY_meas : Measurable (fun p : α × ℝ≥0 ↦ Y p.1 p.2))
    (hY_cont : ∀ a, Continuous (Y a)) {t : ℝ} (ht : 0 ≤ t) :
    MeasurableSet {p : α × ℝ |
      p.2 ∈ Set.Icc (sInf ((fun s : ℝ ↦ Y p.1 s.toNNReal) '' Set.Icc 0 t))
        (sSup ((fun s : ℝ ↦ Y p.1 s.toNNReal) '' Set.Icc 0 t))} := by
  have hm_c (q : ℚ) : Measurable (fun a : α ↦ Y a (ratClamp t q)) :=
    hY_meas.comp (measurable_id.prodMk measurable_const)
  have hcomp (a : α) : IsCompact ((fun s : ℝ ↦ Y a s.toNNReal) '' Set.Icc 0 t) :=
    isCompact_Icc.image ((hY_cont a).comp continuous_real_toNNReal)
  have hm_inf : Measurable (fun a : α ↦ ⨅ q : ℚ, Y a (ratClamp t q)) := by
    refine measurable_of_Iio fun c ↦ ?_
    have hpre : (fun a ↦ ⨅ q : ℚ, Y a (ratClamp t q)) ⁻¹' Set.Iio c =
        ⋃ q : ℚ, {a | Y a (ratClamp t q) < c} := by
      ext a; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ciInf_lt_iff ((hcomp a).bddBelow.mono (ratClamp_range_subset ht))
    rw [hpre]; exact MeasurableSet.iUnion fun q ↦ measurableSet_lt (hm_c q) measurable_const
  have hm_sup : Measurable (fun a : α ↦ ⨆ q : ℚ, Y a (ratClamp t q)) := by
    refine measurable_of_Ioi fun c ↦ ?_
    have hpre : (fun a ↦ ⨆ q : ℚ, Y a (ratClamp t q)) ⁻¹' Set.Ioi c =
        ⋃ q : ℚ, {a | c < Y a (ratClamp t q)} := by
      ext a; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact lt_ciSup_iff ((hcomp a).bddAbove.mono (ratClamp_range_subset ht))
    rw [hpre]; exact MeasurableSet.iUnion fun q ↦ measurableSet_lt measurable_const (hm_c q)
  have heq : {p : α × ℝ | p.2 ∈ Set.Icc (sInf ((fun s : ℝ ↦ Y p.1 s.toNNReal) '' Set.Icc 0 t))
        (sSup ((fun s : ℝ ↦ Y p.1 s.toNNReal) '' Set.Icc 0 t))} =
      {p : α × ℝ | (⨅ q : ℚ, Y p.1 (ratClamp t q)) ≤ p.2 ∧
        p.2 ≤ ⨆ q : ℚ, Y p.1 (ratClamp t q)} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_Icc, sInf_image_Icc_eq_iInf_rat (hY_cont p.1) ht,
      sSup_image_Icc_eq_iSup_rat (hY_cont p.1) ht]
  rw [heq]
  exact (measurableSet_le (hm_inf.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (hm_sup.comp measurable_fst))

private lemma measurable_l2DiffNorm {α : Type*} [MeasurableSpace α] {μ : Measure ℝ}
    [SFinite μ] {F : ℕ → α → ℝ → ℝ}
    (hF_meas : ∀ n, Measurable (fun p : α × ℝ ↦ F n p.1 p.2))
    (hF_lp : ∀ n a, MemLp (F n a) 2 μ) (n : ℕ) :
    Measurable (fun a : α ↦ Real.sqrt (∫ u, (F (n + 1) a u - F n a u) ^ 2 ∂μ)) := by
  have hm_lint : Measurable (fun a : α ↦
      ∫⁻ u, ENNReal.ofReal ((F (n + 1) a u - F n a u) ^ 2) ∂μ) :=
    ((((hF_meas (n + 1)).sub (hF_meas n)).pow_const 2).ennreal_ofReal).lintegral_prod_right'
  have heq (a : α) : Real.sqrt (∫ u, (F (n + 1) a u - F n a u) ^ 2 ∂μ) =
      Real.sqrt (∫⁻ u, ENNReal.ofReal ((F (n + 1) a u - F n a u) ^ 2) ∂μ).toReal := by
    have hlp : MemLp (fun u ↦ F (n + 1) a u - F n a u) 2 μ := (hF_lp (n + 1) a).sub (hF_lp n a)
    rw [← ofReal_integral_eq_lintegral_ofReal hlp.integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  simp_rw [heq]; exact Real.continuous_sqrt.measurable.comp hm_lint.ennreal_toReal

private lemma measurable_toLp_saoHalfLineL2 {α : Type*} [MeasurableSpace α]
    {F : α → ℝ → ℝ} (hF_meas : Measurable (Function.uncurry F))
    (hF_lp : ∀ q, MemLp (F q) 2 saoHalfLineMeasure) :
    @Measurable α SAOHalfLineL2 _ (borel SAOHalfLineL2) (fun q ↦ (hF_lp q).toLp (F q)) := by
  let _ : MeasurableSpace SAOHalfLineL2 := borel SAOHalfLineL2
  have : BorelSpace SAOHalfLineL2 := ⟨rfl⟩
  let φ : α → SAOHalfLineL2 := fun q ↦ (hF_lp q).toLp (F q)
  have hdist (g : SAOHalfLineL2) : Measurable (fun q ↦ dist (φ q) g) := by
    have hm_lint : Measurable (fun q : α ↦
        ∫⁻ a, ENNReal.ofReal ((F q a - g a) ^ 2) ∂saoHalfLineMeasure) :=
      (((hF_meas.sub ((Lp.stronglyMeasurable g).measurable.comp
        measurable_snd)).pow_const 2).ennreal_ofReal).lintegral_prod_right'
    have heq (q : α) : dist (φ q) g =
        Real.sqrt (∫⁻ a, ENNReal.ofReal ((F q a - g a) ^ 2) ∂saoHalfLineMeasure).toReal := by
      have hsub : MemLp (fun a ↦ F q a - g a) 2 saoHalfLineMeasure := (hF_lp q).sub (Lp.memLp g)
      have hto : φ q - g = hsub.toLp (fun a ↦ F q a - g a) := by
        apply Lp.ext
        filter_upwards [(hF_lp q).coeFn_toLp, Lp.coeFn_sub (φ q) g, hsub.coeFn_toLp]
          with a h1 h2 h3
        rw [h2, Pi.sub_apply, h1, h3]
      rw [dist_eq_norm, hto, norm_toLp_eq_halfLineL2Norm hsub, halfLineL2Norm_def,
        halfLineL2NormSq_def, ← ofReal_integral_eq_lintegral_ofReal hsub.integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
    simp_rw [heq]; exact Real.continuous_sqrt.measurable.comp hm_lint.ennreal_toReal
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have _ : SecondCountableTopology SAOHalfLineL2 :=
    Lp.SecondCountableTopology (μ := saoHalfLineMeasure) (E := ℝ) (p := 2)
  refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense SAOHalfLineL2
  have hUnion : U = ⋃ x ∈ D,
      ⋃ r ∈ {q : ℚ | 0 < q ∧ Metric.ball (x : SAOHalfLineL2) q ⊆ U},
        Metric.ball (x : SAOHalfLineL2) r := by
    refine Subset.antisymm (fun y hyU ↦ ?_)
      (iUnion₂_subset fun _ _ ↦ iUnion₂_subset fun _ hr ↦ hr.2)
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hU y hyU
    obtain ⟨q, hq_pos, _⟩ := exists_rat_btwn (half_pos hε_pos)
    obtain ⟨x, hxD, hx_ball⟩ :=
      hD_dense.exists_mem_open Metric.isOpen_ball ⟨y, Metric.mem_ball_self hq_pos⟩
    have hx_dist : dist y x < q := by rwa [Metric.mem_ball, dist_comm] at hx_ball
    refine mem_iUnion₂.mpr ⟨x, hxD, mem_iUnion₂.mpr ⟨q, ⟨by exact_mod_cast hq_pos,
      fun z hz ↦ hε_sub ?_⟩, hx_dist⟩⟩
    rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z x y, dist_comm x y]
  rw [hUnion, preimage_iUnion₂]
  refine MeasurableSet.biUnion hD_cnt fun x _ ↦ ?_
  rw [preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦
    measurableSet_lt (hdist x) measurable_const

private lemma measurable_reflectedMollifiedOcc_joint {α : Type*} [MeasurableSpace α]
    {Y : α → ℝ≥0 → ℝ} (hY_meas : Measurable (fun p : α × ℝ≥0 ↦ Y p.1 p.2)) (t : ℝ) (n : ℕ) :
    Measurable (fun p : α × ℝ ↦ reflectedMollifiedOcc (Y p.1) t n p.2) := by
  simp_rw [reflectedMollifiedOcc_def]
  exact (measurable_uncurry_reflectedHeatKernel.comp (measurable_const.prodMk
    ((hY_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_real_toNNReal.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_fst)))).stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_unrefrMollifiedOcc_joint {α : Type*} [MeasurableSpace α]
    {Y : α → ℝ≥0 → ℝ} (hY_meas : Measurable (fun p : α × ℝ≥0 ↦ Y p.1 p.2)) (t : ℝ) (n : ℕ) :
    Measurable (fun p : α × ℝ ↦ unrefrMollifiedOcc (Y p.1) t n p.2) := by
  simp_rw [unrefrMollifiedOcc_def]
  exact (measurable_uncurry_brownianHeatKernel.comp (measurable_const.prodMk
    ((hY_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_real_toNNReal.comp measurable_snd))).sub
      (measurable_snd.comp measurable_fst)))).stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_pathReflectedLocalTime_uncurry {α : Type*} [MeasurableSpace α]
    {Y : α → ℝ≥0 → ℝ} (hY_meas : Measurable (fun p : α × ℝ≥0 ↦ Y p.1 p.2))
    (hY_cont : ∀ a, Continuous (Y a)) (hY_nn : ∀ a s, 0 ≤ Y a s) (t : ℝ) :
    Measurable (fun p : α × ℝ ↦ pathReflectedLocalTime (Y p.1) t p.2) := by
  classical
  by_cases ht : 0 < t
  · have hm_occ := measurable_reflectedMollifiedOcc_joint hY_meas t
    have hm_diff := measurable_l2DiffNorm (μ := saoHalfLineMeasure) hm_occ
      (fun n a ↦ memLp_reflectedMollifiedOcc (hY_cont a).measurable t n)
    have hs_sum : MeasurableSet {a : α | Summable (fun n : ℕ ↦ halfLineL2Norm
        (fun u ↦ reflectedMollifiedOcc (Y a) t (n + 1) u -
          reflectedMollifiedOcc (Y a) t n u))} := by
      simp_rw [halfLineL2Norm_def, halfLineL2NormSq_def]
      exact measurableSet_summable_of_nonneg hm_diff fun _ _ ↦ Real.sqrt_nonneg _
    let S : Set (α × ℝ) := {p | 0 < p.2 ∧
      p.2 ∈ Set.Icc (sInf ((fun s : ℝ ↦ Y p.1 s.toNNReal) '' Set.Icc 0 t))
        (sSup ((fun s : ℝ ↦ Y p.1 s.toNNReal) '' Set.Icc 0 t)) ∧
      Summable (fun n : ℕ ↦ halfLineL2Norm
        (fun u ↦ reflectedMollifiedOcc (Y p.1) t (n + 1) u -
          reflectedMollifiedOcc (Y p.1) t n u))}
    have hS_meas : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_mem_range_Icc hY_meas hY_cont ht.le).inter (hs_sum.preimage measurable_fst))
    have hm_lim : Measurable (fun p : α × ℝ ↦ (Filter.liminf (fun n : ℕ ↦
        ENNReal.ofReal (reflectedMollifiedOcc (Y p.1) t n p.2)) atTop).toReal) :=
      (Measurable.liminf fun n ↦ (hm_occ n).ennreal_ofReal).ennreal_toReal
    have heq_ind : (fun p : α × ℝ ↦ pathReflectedLocalTime (Y p.1) t p.2) =
        S.indicator (fun p : α × ℝ ↦ (Filter.liminf (fun n : ℕ ↦
          ENNReal.ofReal (reflectedMollifiedOcc (Y p.1) t n p.2)) atTop).toReal) := by
      ext p; rw [pathReflectedLocalTime_def]
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp]; split_ifs with h
        · rfl
        · exact absurd ⟨ht, hY_cont p.1, hY_nn p.1, hp.1, hp.2.1, hp.2.2⟩ h
      · rw [Set.indicator_of_notMem hp]; split_ifs with h
        · exact absurd ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩ hp
        · rfl
    rw [heq_ind]; exact hm_lim.indicator hS_meas
  · have hzero : (fun p : α × ℝ ↦ pathReflectedLocalTime (Y p.1) t p.2) = 0 := by
      ext p; exact pathReflectedLocalTime_of_nonpos_time (not_lt.mp ht) _ _
    rw [hzero]; exact measurable_const

private lemma measurable_pathUnrefrLocalTime_uncurry {α : Type*} [MeasurableSpace α]
    {Y : α → ℝ≥0 → ℝ} (hY_meas : Measurable (fun p : α × ℝ≥0 ↦ Y p.1 p.2))
    (hY_cont : ∀ a, Continuous (Y a)) (t : ℝ) :
    Measurable (fun p : α × ℝ ↦ pathUnrefrLocalTime (Y p.1) t p.2) := by
  classical
  by_cases ht : 0 < t
  · have hm_occ := measurable_unrefrMollifiedOcc_joint hY_meas t
    have hm_diff := measurable_l2DiffNorm (μ := volume) hm_occ
      (fun n a ↦ memLp_unrefrMollifiedOcc (hY_cont a).measurable t n)
    have hs_sum : MeasurableSet {a : α | Summable (fun n : ℕ ↦ Real.sqrt (∫ u : ℝ,
        (unrefrMollifiedOcc (Y a) t (n + 1) u - unrefrMollifiedOcc (Y a) t n u) ^ 2))} :=
      measurableSet_summable_of_nonneg hm_diff fun _ _ ↦ Real.sqrt_nonneg _
    let S : Set (α × ℝ) := {p |
      p.2 ∈ Set.Icc (sInf ((fun s : ℝ ↦ Y p.1 s.toNNReal) '' Set.Icc 0 t))
        (sSup ((fun s : ℝ ↦ Y p.1 s.toNNReal) '' Set.Icc 0 t)) ∧
      Summable (fun n : ℕ ↦ Real.sqrt (∫ u : ℝ,
        (unrefrMollifiedOcc (Y p.1) t (n + 1) u - unrefrMollifiedOcc (Y p.1) t n u) ^ 2))}
    have hS_meas : MeasurableSet S :=
      (measurableSet_mem_range_Icc hY_meas hY_cont ht.le).inter (hs_sum.preimage measurable_fst)
    have hm_lim : Measurable (fun p : α × ℝ ↦ (Filter.liminf (fun n : ℕ ↦
        ENNReal.ofReal (unrefrMollifiedOcc (Y p.1) t n p.2)) atTop).toReal) :=
      (Measurable.liminf fun n ↦ (hm_occ n).ennreal_ofReal).ennreal_toReal
    have heq_ind : (fun p : α × ℝ ↦ pathUnrefrLocalTime (Y p.1) t p.2) =
        S.indicator (fun p : α × ℝ ↦ (Filter.liminf (fun n : ℕ ↦
          ENNReal.ofReal (unrefrMollifiedOcc (Y p.1) t n p.2)) atTop).toReal) := by
      ext p; rw [pathUnrefrLocalTime_def]
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp]; split_ifs with h
        · rfl
        · exact absurd ⟨ht, hY_cont p.1, hp.1, hp.2⟩ h
      · rw [Set.indicator_of_notMem hp]; split_ifs with h
        · exact absurd ⟨h.2.2.1, h.2.2.2⟩ hp
        · rfl
    rw [heq_ind]; exact hm_lim.indicator hS_meas
  · have hzero : (fun p : α × ℝ ↦ pathUnrefrLocalTime (Y p.1) t p.2) = 0 := by
      ext p; rw [pathUnrefrLocalTime_def]; split_ifs with h
      · exact absurd h.1 ht
      · rfl
    rw [hzero]; exact measurable_const

private lemma measurable_reflectedBrownianBridge_joint {Ω_B : Type*} [MeasurableSpace Ω_B]
    {B : ℝ≥0 → Ω_B → ℝ} (hB : ∀ s : ℝ≥0, Measurable (B s)) (t : ℝ) :
    Measurable (fun p : (ℝ × (Ω_B × ℝ)) × ℝ≥0 ↦
      reflectedBrownianBridge t p.1.1 B p.2 p.1.2) :=
  (measurable_uncurry_reflectedBrownianBridge hB).comp (measurable_const.prodMk
    ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))

/-- Joint Borel measurability of `reflectedLocalTimeEndpoints t x y B` on `(Ω_B × ℝ) × ℝ` when
every coordinate `B s` is Borel measurable. -/
theorem measurable_uncurry_reflectedLocalTimeEndpoints {Ω_B : Type*} [MeasurableSpace Ω_B]
    {B : ℝ≥0 → Ω_B → ℝ} (hB : ∀ s : ℝ≥0, Measurable (B s)) (t x y : ℝ) :
    Measurable (Function.uncurry (reflectedLocalTimeEndpoints t x y B)) := by
  have hm_br : Measurable (fun p : (Ω_B × ℝ) × ℝ≥0 ↦
      reflectedBrownianBridgeEndpoints t x y B p.2 p.1) :=
    (measurable_uncurry_reflectedBrownianBridgeEndpoints hB).comp
      (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))))
  simp_rw [Function.uncurry_def, reflectedLocalTimeEndpoints_def]
  exact measurable_pathReflectedLocalTime_uncurry hm_br
    (continuous_reflectedBrownianBridgeEndpoints t x y B)
    (fun ω s ↦ reflectedBrownianBridgeEndpoints_nonneg t x y B s ω) t

/-- Joint Borel measurability of `reflectedLocalTime t x B` on `(Ω_B × ℝ) × ℝ` when every
coordinate `B s` is Borel measurable. -/
theorem measurable_uncurry_reflectedLocalTime {Ω_B : Type*} [MeasurableSpace Ω_B]
    {B : ℝ≥0 → Ω_B → ℝ} (hB : ∀ s : ℝ≥0, Measurable (B s)) (t x : ℝ) :
    Measurable (Function.uncurry (reflectedLocalTime t x B)) := by
  simpa only [Function.uncurry_def, reflectedLocalTime_eq_endpoints] using
    measurable_uncurry_reflectedLocalTimeEndpoints hB t x x

/-- Joint Borel measurability of `fun p : (Ω_B × ℝ) × ℝ ↦ reflectedLocalTime t x B p.1 p.2`
when every coordinate `B s` is Borel measurable. -/
theorem measurable_reflectedLocalTime_prod {Ω_B : Type*} [MeasurableSpace Ω_B]
    {B : ℝ≥0 → Ω_B → ℝ} (hB : ∀ s : ℝ≥0, Measurable (B s)) (t x : ℝ) :
    Measurable (fun p : (Ω_B × ℝ) × ℝ ↦ reflectedLocalTime t x B p.1 p.2) :=
  measurable_uncurry_reflectedLocalTime hB t x

/-- Joint Borel measurability of `reflectedLocalTime t x B` in `(x, ω, a) : ℝ × (Ω_B × ℝ) × ℝ`
when every coordinate `B s` is Borel measurable. -/
theorem measurable_reflectedLocalTime_joint {Ω_B : Type*} [MeasurableSpace Ω_B]
    {B : ℝ≥0 → Ω_B → ℝ} (hB : ∀ s : ℝ≥0, Measurable (B s)) (t : ℝ) :
    Measurable (fun q : ℝ × (Ω_B × ℝ) × ℝ ↦ reflectedLocalTime t q.1 B q.2.1 q.2.2) := by
  have hm := measurable_pathReflectedLocalTime_uncurry
    (measurable_reflectedBrownianBridge_joint hB t)
    (fun (p : ℝ × (Ω_B × ℝ)) ↦ continuous_reflectedBrownianBridge t p.1 B p.2)
    (fun (p : ℝ × (Ω_B × ℝ)) s ↦ reflectedBrownianBridge_nonneg t p.1 B s p.2) t
  have heq : (fun q : ℝ × (Ω_B × ℝ) × ℝ ↦ reflectedLocalTime t q.1 B q.2.1 q.2.2) =
      fun q ↦ pathReflectedLocalTime
        (fun s ↦ reflectedBrownianBridge t q.1 B s q.2.1) t q.2.2 :=
    funext fun _ ↦ reflectedLocalTime_def _ _ _ _ _
  rw [heq]
  exact hm.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd))

/-- Borel measurability of
`ω ↦ (memLp_reflectedLocalTime t x B ω).toLp (reflectedLocalTime t x B ω)`
into `SAOHalfLineL2` (equipped with `borel SAOHalfLineL2`) when every coordinate `B s` is Borel
measurable. -/
theorem measurable_reflectedLocalTime_toLp {Ω_B : Type*} [MeasurableSpace Ω_B]
    {B : ℝ≥0 → Ω_B → ℝ} (hB : ∀ s : ℝ≥0, Measurable (B s)) (t x : ℝ) :
    @Measurable (Ω_B × ℝ) SAOHalfLineL2 _ (borel SAOHalfLineL2)
      (fun ω : Ω_B × ℝ ↦
        (memLp_reflectedLocalTime t x B ω).toLp (reflectedLocalTime t x B ω)) :=
  measurable_toLp_saoHalfLineL2 (measurable_uncurry_reflectedLocalTime hB t x)
    (memLp_reflectedLocalTime t x B)

/-- Strong Borel measurability of
`ω ↦ (memLp_reflectedLocalTime t x B ω).toLp (reflectedLocalTime t x B ω)` into `SAOHalfLineL2`
when every coordinate `B s` is Borel measurable. -/
theorem stronglyMeasurable_reflectedLocalTime_toLp {Ω_B : Type*} [MeasurableSpace Ω_B]
    {B : ℝ≥0 → Ω_B → ℝ} (hB : ∀ s : ℝ≥0, Measurable (B s)) (t x : ℝ) :
    StronglyMeasurable (fun ω : Ω_B × ℝ ↦
      (memLp_reflectedLocalTime t x B ω).toLp (reflectedLocalTime t x B ω)) := by
  let _ : MeasurableSpace SAOHalfLineL2 := borel SAOHalfLineL2
  have : BorelSpace SAOHalfLineL2 := ⟨rfl⟩
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have _ : SecondCountableTopology SAOHalfLineL2 :=
    Lp.SecondCountableTopology (μ := saoHalfLineMeasure) (E := ℝ) (p := 2)
  exact (measurable_reflectedLocalTime_toLp hB t x).stronglyMeasurable

/-- Joint Borel measurability of
`q ↦ (memLp_reflectedLocalTime t q.1 B q.2).toLp (reflectedLocalTime t q.1 B q.2)` on
`ℝ × (Ω_B × ℝ)` into `SAOHalfLineL2` (equipped with `borel SAOHalfLineL2`) when every coordinate
`B s` is Borel measurable. -/
theorem measurable_reflectedLocalTime_toLp_joint {Ω_B : Type*} [MeasurableSpace Ω_B]
    {B : ℝ≥0 → Ω_B → ℝ} (hB : ∀ s : ℝ≥0, Measurable (B s)) (t : ℝ) :
    @Measurable (ℝ × (Ω_B × ℝ)) SAOHalfLineL2 _ (borel SAOHalfLineL2)
      (fun q : ℝ × (Ω_B × ℝ) ↦
        (memLp_reflectedLocalTime t q.1 B q.2).toLp (reflectedLocalTime t q.1 B q.2)) :=
  measurable_toLp_saoHalfLineL2 (F := fun (q : ℝ × (Ω_B × ℝ)) (a : ℝ) ↦
      reflectedLocalTime t q.1 B q.2 a)
    ((measurable_reflectedLocalTime_joint hB t).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    (fun (q : ℝ × (Ω_B × ℝ)) ↦ memLp_reflectedLocalTime t q.1 B q.2)

/-- Joint strong Borel measurability of
`q ↦ (memLp_reflectedLocalTime t q.1 B q.2).toLp (reflectedLocalTime t q.1 B q.2)` on
`ℝ × (Ω_B × ℝ)` into `SAOHalfLineL2` when every coordinate `B s` is Borel measurable. -/
theorem stronglyMeasurable_reflectedLocalTime_toLp_joint {Ω_B : Type*} [MeasurableSpace Ω_B]
    {B : ℝ≥0 → Ω_B → ℝ} (hB : ∀ s : ℝ≥0, Measurable (B s)) (t : ℝ) :
    StronglyMeasurable (fun q : ℝ × (Ω_B × ℝ) ↦
      (memLp_reflectedLocalTime t q.1 B q.2).toLp (reflectedLocalTime t q.1 B q.2)) := by
  let _ : MeasurableSpace SAOHalfLineL2 := borel SAOHalfLineL2
  have : BorelSpace SAOHalfLineL2 := ⟨rfl⟩
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have _ : SecondCountableTopology SAOHalfLineL2 :=
    Lp.SecondCountableTopology (μ := saoHalfLineMeasure) (E := ℝ) (p := 2)
  exact (measurable_reflectedLocalTime_toLp_joint hB t).stronglyMeasurable

/-- Borel measurability of `ω ↦ halfLineL2NormSq (reflectedLocalTime t x B ω)` when every
coordinate `B s` is Borel measurable. -/
theorem measurable_halfLineL2NormSq_reflectedLocalTime {Ω_B : Type*} [MeasurableSpace Ω_B]
    {B : ℝ≥0 → Ω_B → ℝ} (hB : ∀ s : ℝ≥0, Measurable (B s)) (t x : ℝ) :
    Measurable (fun ω : Ω_B × ℝ ↦ halfLineL2NormSq (reflectedLocalTime t x B ω)) := by
  let _ : MeasurableSpace SAOHalfLineL2 := borel SAOHalfLineL2
  have : BorelSpace SAOHalfLineL2 := ⟨rfl⟩
  have heq : (fun ω : Ω_B × ℝ ↦ halfLineL2NormSq (reflectedLocalTime t x B ω)) =
      fun ω ↦ ‖(memLp_reflectedLocalTime t x B ω).toLp (reflectedLocalTime t x B ω)‖ ^ 2 := by
    ext ω; exact (norm_toLp_sq_eq_halfLineL2NormSq (memLp_reflectedLocalTime t x B ω)).symm
  rw [heq]
  exact (measurable_reflectedLocalTime_toLp hB t x).norm.pow_const 2

/-- Joint Borel measurability of `halfLineInner (reflectedLocalTime t q.1 B q.2) airyPotential` on
`ℝ × (Ω_B × ℝ)` when every coordinate `B s` is Borel measurable. -/
theorem measurable_halfLineInner_reflectedLocalTime_airyPotential
    {Ω_B : Type*} [MeasurableSpace Ω_B] {B : ℝ≥0 → Ω_B → ℝ}
    (hB : ∀ s : ℝ≥0, Measurable (B s)) (t : ℝ) :
    Measurable (fun q : ℝ × (Ω_B × ℝ) ↦
      halfLineInner (reflectedLocalTime t q.1 B q.2) airyPotential) := by
  have hm_f : Measurable (fun q : (ℝ × (Ω_B × ℝ)) × ℝ ↦
      reflectedLocalTime t q.1.1 B q.1.2 q.2 * airyPotential q.2) :=
    ((measurable_reflectedLocalTime_joint hB t).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
      (by simpa only [airyPotential_apply] using
        (measurable_snd : Measurable fun q : (ℝ × (Ω_B × ℝ)) × ℝ ↦ q.2))
  have hm_lint : Measurable (fun q : ℝ × (Ω_B × ℝ) ↦
      (∫⁻ a, ENNReal.ofReal (reflectedLocalTime t q.1 B q.2 a * airyPotential a)
        ∂saoHalfLineMeasure).toReal) :=
    (hm_f.ennreal_ofReal.lintegral_prod_right').ennreal_toReal
  have heq : (fun q : ℝ × (Ω_B × ℝ) ↦
        halfLineInner (reflectedLocalTime t q.1 B q.2) airyPotential) =
      fun q ↦ (∫⁻ a, ENNReal.ofReal (reflectedLocalTime t q.1 B q.2 a * airyPotential a)
        ∂saoHalfLineMeasure).toReal := by
    ext q
    rw [halfLineInner_def]
    let g : ℝ → ℝ := fun a ↦ reflectedLocalTime t q.1 B q.2 a * airyPotential a
    have hg_meas : Measurable g :=
      hm_f.comp ((measurable_const (a := q)).prodMk measurable_id)
    have hg_nn : ∀ᵐ a ∂saoHalfLineMeasure, 0 ≤ g a := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      dsimp [g]; rw [airyPotential_apply]
      exact mul_nonneg (reflectedLocalTime_nonneg t q.1 B q.2 a) ha.le
    by_cases hint : Integrable g saoHalfLineMeasure
    · rw [← ofReal_integral_eq_lintegral_ofReal hint hg_nn,
        ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nn)]
    · have htop : (∫⁻ a, ENNReal.ofReal (g a) ∂saoHalfLineMeasure) = ⊤ :=
        not_ne_iff.mp
          ((lintegral_ofReal_ne_top_iff_integrable hg_meas.aestronglyMeasurable hg_nn).not.mpr hint)
      rw [integral_undef hint, htop, ENNReal.toReal_top]
  rw [heq]; exact hm_lint

/-- Joint Borel measurability of the cross inner product
`halfLineInner (reflectedLocalTime t q.1.1 B q.2.1) (reflectedLocalTime u q.1.2 B q.2.2)` on
`(ℝ × ℝ) × ((Ω_B × ℝ) × (Ω_B × ℝ))` when every coordinate `B s` is Borel measurable. -/
theorem measurable_halfLineInner_reflectedLocalTime_prod {Ω_B : Type*} [MeasurableSpace Ω_B]
    {B : ℝ≥0 → Ω_B → ℝ} (hB : ∀ s : ℝ≥0, Measurable (B s)) (t u : ℝ) :
    Measurable (fun q : (ℝ × ℝ) × ((Ω_B × ℝ) × (Ω_B × ℝ)) ↦
      halfLineInner (reflectedLocalTime t q.1.1 B q.2.1) (reflectedLocalTime u q.1.2 B q.2.2)) := by
  let _ : MeasurableSpace SAOHalfLineL2 := borel SAOHalfLineL2
  have : BorelSpace SAOHalfLineL2 := ⟨rfl⟩
  have heq : (fun q : (ℝ × ℝ) × ((Ω_B × ℝ) × (Ω_B × ℝ)) ↦
        halfLineInner (reflectedLocalTime t q.1.1 B q.2.1) (reflectedLocalTime u q.1.2 B q.2.2)) =
      fun q ↦ ⟪(memLp_reflectedLocalTime t q.1.1 B q.2.1).toLp
          (reflectedLocalTime t q.1.1 B q.2.1),
        (memLp_reflectedLocalTime u q.1.2 B q.2.2).toLp
          (reflectedLocalTime u q.1.2 B q.2.2)⟫_ℝ := by
    ext q
    exact (inner_toLp_eq_halfLineInner (memLp_reflectedLocalTime t q.1.1 B q.2.1)
      (memLp_reflectedLocalTime u q.1.2 B q.2.2)).symm
  rw [heq]
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have _ : SecondCountableTopology SAOHalfLineL2 :=
    Lp.SecondCountableTopology (μ := saoHalfLineMeasure) (E := ℝ) (p := 2)
  have hp1 : Measurable (fun q : (ℝ × ℝ) × ((Ω_B × ℝ) × (Ω_B × ℝ)) ↦ (q.1.1, q.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have hp2 : Measurable (fun q : (ℝ × ℝ) × ((Ω_B × ℝ) × (Ω_B × ℝ)) ↦ (q.1.2, q.2.2)) :=
    (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have hm1 : Measurable (fun q : (ℝ × ℝ) × ((Ω_B × ℝ) × (Ω_B × ℝ)) ↦
      (memLp_reflectedLocalTime t q.1.1 B q.2.1).toLp
        (reflectedLocalTime t q.1.1 B q.2.1)) :=
    (measurable_reflectedLocalTime_toLp_joint hB t).comp hp1
  have hm2 : Measurable (fun q : (ℝ × ℝ) × ((Ω_B × ℝ) × (Ω_B × ℝ)) ↦
      (memLp_reflectedLocalTime u q.1.2 B q.2.2).toLp
        (reflectedLocalTime u q.1.2 B q.2.2)) :=
    (measurable_reflectedLocalTime_toLp_joint hB u).comp hp2
  exact continuous_inner.measurable.comp (hm1.prodMk hm2)

/-- Joint Borel measurability of
`halfLineInner (reflectedLocalTime t x B p.1) (reflectedLocalTime u y B p.2)` on
`(Ω_B × ℝ) × (Ω_B × ℝ)` when every coordinate `B s` is Borel measurable. -/
theorem measurable_halfLineInner_reflectedLocalTime_prod_at {Ω_B : Type*} [MeasurableSpace Ω_B]
    {B : ℝ≥0 → Ω_B → ℝ} (hB : ∀ s : ℝ≥0, Measurable (B s)) (t u x y : ℝ) :
    Measurable (fun p : (Ω_B × ℝ) × (Ω_B × ℝ) ↦
      halfLineInner (reflectedLocalTime t x B p.1) (reflectedLocalTime u y B p.2)) :=
  (measurable_halfLineInner_reflectedLocalTime_prod hB t u).comp
    ((measurable_const (a := (x, y))).prodMk measurable_id)

private lemma measurable_pathOriginBoundaryLocalTime {α : Type*} [MeasurableSpace α]
    {Y : α → ℝ≥0 → ℝ} (hY_meas : Measurable (fun p : α × ℝ≥0 ↦ Y p.1 p.2)) (t : ℝ) :
    Measurable (fun a : α ↦ pathOriginBoundaryLocalTime (Y a) t) := by
  by_cases ht : 0 < t
  · have hm_int (n : ℕ) : Measurable (fun a : α ↦ ∫ s in Set.Ioc (0 : ℝ) t,
        (Set.Ico (0 : ℝ) (localTimeScale n)).indicator (fun _ ↦ (1 : ℝ)) (Y a s.toNNReal)) :=
      ((measurable_const.indicator measurableSet_Ico).comp
        (hY_meas.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))))
        |>.stronglyMeasurable.integral_prod_right'.measurable
    have heq : (fun a : α ↦ pathOriginBoundaryLocalTime (Y a) t) = fun a ↦
        (Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((1 / (2 * localTimeScale n)) *
          ∫ s in Set.Ioc (0 : ℝ) t, (Set.Ico (0 : ℝ) (localTimeScale n)).indicator
            (fun _ ↦ (1 : ℝ)) (Y a s.toNNReal))) atTop).toReal := by
      ext a; rw [pathOriginBoundaryLocalTime_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
    rw [heq]
    exact (Measurable.liminf fun n ↦
      (measurable_const.mul (hm_int n)).ennreal_ofReal).ennreal_toReal
  · have hzero : (fun a : α ↦ pathOriginBoundaryLocalTime (Y a) t) = 0 := by
      ext a; exact pathOriginBoundaryLocalTime_of_nonpos (not_lt.mp ht) _
    rw [hzero]; exact measurable_const

/-- Borel measurability of `originBoundaryLocalTime t x B` on `Ω_B × ℝ` when every coordinate
`B s` is Borel measurable. -/
@[fun_prop]
theorem measurable_originBoundaryLocalTime {Ω_B : Type*} [MeasurableSpace Ω_B]
    {B : ℝ≥0 → Ω_B → ℝ} (hB : ∀ s : ℝ≥0, Measurable (B s)) (t x : ℝ) :
    Measurable (originBoundaryLocalTime t x B) := by
  have hm_br : Measurable (fun p : (Ω_B × ℝ) × ℝ≥0 ↦ reflectedBrownianBridge t x B p.2 p.1) :=
    (measurable_uncurry_reflectedBrownianBridge hB).comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))
  rw [show originBoundaryLocalTime t x B = fun ω ↦
      pathOriginBoundaryLocalTime (fun s ↦ reflectedBrownianBridge t x B s ω) t from
    funext fun ω ↦ originBoundaryLocalTime_def t x B ω]
  exact measurable_pathOriginBoundaryLocalTime hm_br t

/-- Joint Borel measurability of `originBoundaryLocalTime t q.1 B q.2` on `ℝ × (Ω_B × ℝ)` when
every coordinate `B s` is Borel measurable. -/
theorem measurable_originBoundaryLocalTime_joint {Ω_B : Type*} [MeasurableSpace Ω_B]
    {B : ℝ≥0 → Ω_B → ℝ} (hB : ∀ s : ℝ≥0, Measurable (B s)) (t : ℝ) :
    Measurable (fun q : ℝ × (Ω_B × ℝ) ↦ originBoundaryLocalTime t q.1 B q.2) := by
  have heq : (fun q : ℝ × (Ω_B × ℝ) ↦ originBoundaryLocalTime t q.1 B q.2) =
      fun q ↦ pathOriginBoundaryLocalTime (fun s ↦ reflectedBrownianBridge t q.1 B s q.2) t :=
    funext fun _ ↦ originBoundaryLocalTime_def _ _ _ _
  rw [heq]
  exact measurable_pathOriginBoundaryLocalTime (measurable_reflectedBrownianBridge_joint hB t) t

/-- Joint Borel measurability of
`fun p : Ω_B × ℝ ↦ pathUnrefrLocalTime (fun s ↦ reflectedContMod B s p.1) t p.2` when every
coordinate `B s` is Borel measurable. -/
theorem measurable_uncurry_pathUnrefrLocalTime {Ω_B : Type*} [MeasurableSpace Ω_B]
    {B : ℝ≥0 → Ω_B → ℝ} (hB : ∀ s : ℝ≥0, Measurable (B s)) (t : ℝ) :
    Measurable (fun p : Ω_B × ℝ ↦
      pathUnrefrLocalTime (fun s ↦ reflectedContMod B s p.1) t p.2) :=
  measurable_pathUnrefrLocalTime_uncurry
    ((measurable_uncurry_reflectedContMod hB).comp (measurable_snd.prodMk measurable_fst))
    (continuous_reflectedContMod B) t

/-- Borel measurability of `unitBrownianSelfInter B` on `Ω_B` when every coordinate `B s` is
Borel measurable. -/
@[fun_prop]
theorem measurable_unitBrownianSelfInter {Ω_B : Type*} [MeasurableSpace Ω_B]
    {B : ℝ≥0 → Ω_B → ℝ} (hB : ∀ s : ℝ≥0, Measurable (B s)) :
    Measurable (unitBrownianSelfInter B) := by
  have hm_sq : Measurable (fun p : Ω_B × ℝ ↦ ENNReal.ofReal
      (pathUnrefrLocalTime (fun s ↦ reflectedContMod B s p.1) 1 p.2 ^ 2)) :=
    ((measurable_uncurry_pathUnrefrLocalTime hB 1).pow_const 2).ennreal_ofReal
  have heq : unitBrownianSelfInter B = fun ω_B ↦ (∫⁻ b : ℝ, ENNReal.ofReal
      (pathUnrefrLocalTime (fun s ↦ reflectedContMod B s ω_B) 1 b ^ 2)).toReal := by
    ext ω_B; rw [unitBrownianSelfInter_def]
    have hlp := (memLp_pathUnrefrLocalTime (fun s ↦ reflectedContMod B s ω_B) 1).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hlp (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [heq]; exact hm_sq.lintegral_prod_right'.ennreal_toReal

end JointMeasurability

end ProbabilityTheory
