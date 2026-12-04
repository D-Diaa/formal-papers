module

public import PaperLib.Probability.Finance.ContinuousNFLVR.Basic
public import PaperLib.Probability.Finance.ContinuousNFLVR.JordanMeasure
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Continuous-Time BV-NFLVR Sufficiency Theorem and Witnesses

This module proves the main continuous-time bounded-variation No Free Lunch with Vanishing Risk
theorem (`ProbabilityTheory.satisfiesBVNFLVR_of_equivalent_martingale_sub_continuous`) and its
martingale corollary (`ProbabilityTheory.satisfiesBVNFLVR_of_martingale_sub_continuous`): if `Q` is
an equivalent probability measure (`Q ≪ P` and `P ≪ Q`) under which `V = S - A` is a martingale on
`[0, T]` with `S` adapted monotone right-continuous, `A` adapted monotone continuous, and
`S T, A T ∈ L¹(Q)`, then `SatisfiesBVNFLVR ℱ P V T` holds. It also supplies a nontrivial
continuous-time exponential jump martingale witness and sharpness counterexamples on `Bool`.

## Main declarations

* `ProbabilityTheory.satisfiesBVNFLVR_of_equivalent_martingale_sub_continuous`,
  `ProbabilityTheory.satisfiesBVNFLVR_of_martingale_sub_continuous`.
* `ProbabilityTheory.exists_nontrivial_satisfiesBVNFLVR_expOne`,
  `ProbabilityTheory.exists_not_satisfiesBVNoArbitrage_drift`,
  `ProbabilityTheory.exists_not_satisfiesBVNoArbitrage_not_ac`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section MainTheorem

private lemma stieltjesProcessIntegral_const_omega {Ω : Type*} (Y A : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    stieltjesProcessIntegral (fun s _ ↦ Y s ω) (fun s _ ↦ A s ω) t () =
      stieltjesProcessIntegral Y A t ω := by
  rw [stieltjesProcessIntegral_def, stieltjesProcessIntegral_def]

private lemma variation_vectorMeasureIcc_eq_jordan_add
    {S A V : ℝ≥0 → ℝ} (hS_mono : Monotone S) (hS_rc : ∀ t, ContinuousWithinAt S (Ici t) t)
    (hA_mono : Monotone A) (hA_rc : ∀ t, ContinuousWithinAt A (Ici t) t)
    {T : ℝ≥0} (hV_eq : ∀ s ≤ T, V s = S s - A s)
    (hV : BoundedVariationOn (fun r : ℝ ↦ V r.toNNReal) (Icc 0 (T : ℝ))) :
    let μS : Measure ℝ := (clampedStieltjes S hS_mono hS_rc T).measure.restrict (Ioc 0 (T : ℝ))
    let μA : Measure ℝ := (clampedStieltjes A hA_mono hA_rc T).measure.restrict (Ioc 0 (T : ℝ))
    (hV.vectorMeasureIcc T.coe_nonneg).variation = (μS - μA) + (μA - μS) := by
  intro μS μA
  have hfinS : IsFiniteMeasure μS := by
    have := isFiniteMeasure_clampedStieltjes S hS_mono hS_rc T; infer_instance
  have hfinA : IsFiniteMeasure μA := by
    have := isFiniteMeasure_clampedStieltjes A hA_mono hA_rc T; infer_instance
  have hfinPos : IsFiniteMeasure (μS - μA) := isFiniteMeasure_of_le μS Measure.sub_le
  have hfinNeg : IsFiniteMeasure (μA - μS) := isFiniteMeasure_of_le μA Measure.sub_le
  have hV_bv : BoundedVariationOn (fun r : ℝ ↦ S r.toNNReal - A r.toNNReal) (Icc 0 (T : ℝ)) :=
    (monotone_boundedVariationOn_Icc S hS_mono T).sub
      (monotone_boundedVariationOn_Icc A hA_mono T)
  rw [hV.vectorMeasureIcc_congr hV_bv T.coe_nonneg
    fun r hr ↦ hV_eq r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)]
  rw [vectorMeasureIcc_sub_eq_toSignedMeasure_sub hS_mono hS_rc hA_mono hA_rc T,
    ← SignedMeasure.totalVariation_eq_variation]
  have hjd : ((μS - μA).toSignedMeasure - (μA - μS).toSignedMeasure).toJordanDecomposition =
      ⟨μS - μA, μA - μS, Measure.mutually_singular_measure_sub (μ := μS) (ν := μA)⟩ := by
    apply JordanDecomposition.toSignedMeasure_injective
    rw [SignedMeasure.toSignedMeasure_toJordanDecomposition]; rfl
  rw [SignedMeasure.totalVariation, hjd]

private lemma isLeftContinuous_lintegral_Ioc_of_nullSingleton {ν : Measure ℝ}
    [NullSingletonClass ν] {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    IsLeftContinuous (fun s : ℝ≥0 ↦ ∫⁻ r in Ioc 0 (s : ℝ), g r ∂ν) := by
  intro s
  by_cases hs0 : s = 0
  · subst hs0
    simp [ContinuousWithinAt]
  have hs_pos : (0 : ℝ≥0) < s := pos_iff_ne_zero.mpr hs0
  obtain ⟨u, hu_mono, hu_lt, hu_tendsto⟩ := exists_seq_strictMono_tendsto' hs_pos
  have hu_iUnion : ⋃ k : ℕ, Ioc (0 : ℝ) (u k : ℝ) = Ioo (0 : ℝ) (s : ℝ) := by
    ext r; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨k, hr0, hrk⟩; exact ⟨hr0, hrk.trans_lt (NNReal.coe_lt_coe.mpr (hu_lt k).2)⟩
    · rintro ⟨hr0, hrs⟩
      have hev : ∀ᶠ k in atTop, r < (u k : ℝ) :=
        (NNReal.tendsto_coe.mpr hu_tendsto).eventually (lt_mem_nhds hrs)
      obtain ⟨k, hk⟩ := hev.exists
      exact ⟨k, hr0, hk.le⟩
  have hsup : (⨆ k : ℕ, ∫⁻ r in Ioc 0 (u k : ℝ), g r ∂ν) = ∫⁻ r in Ioc 0 (s : ℝ), g r ∂ν := by
    have hIoo : ∫⁻ r in Ioo 0 (s : ℝ), g r ∂ν = ∫⁻ r in Ioc 0 (s : ℝ), g r ∂ν := by
      have hunion : Ioo (0 : ℝ) (s : ℝ) ∪ {(s : ℝ)} = Ioc 0 (s : ℝ) :=
        Ioo_union_right (NNReal.coe_pos.mpr hs_pos)
      have hdisj : Disjoint (Ioo (0 : ℝ) (s : ℝ)) {(s : ℝ)} :=
        disjoint_singleton_right.mpr fun h ↦ h.2.ne rfl
      rw [← hunion, lintegral_union (measurableSet_singleton (s : ℝ)) hdisj,
        setLIntegral_measure_zero _ _ (measure_singleton (s : ℝ)), add_zero]
    rw [← hIoo]
    have h_iSup_ind : (fun r : ℝ ↦ (Ioo (0 : ℝ) (s : ℝ)).indicator g r) =
        fun r ↦ ⨆ k : ℕ, (Ioc (0 : ℝ) (u k : ℝ)).indicator g r := by
      ext r
      by_cases hr : r ∈ Ioo (0 : ℝ) (s : ℝ)
      · rw [Set.indicator_of_mem hr]
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hu_iUnion ▸ hr)
        refine le_antisymm (le_iSup_of_le k (by rw [Set.indicator_of_mem hk])) (iSup_le fun j ↦ ?_)
        by_cases hj : r ∈ Ioc (0 : ℝ) (u j : ℝ)
        · rw [Set.indicator_of_mem hj]
        · simp [Set.indicator_of_notMem hj]
      · rw [Set.indicator_of_notMem hr]
        have hnot (j : ℕ) : r ∉ Ioc (0 : ℝ) (u j : ℝ) := fun hj ↦
          hr (hu_iUnion ▸ Set.mem_iUnion.mpr ⟨j, hj⟩)
        simp [Set.indicator_of_notMem (hnot _)]
    have hmono_ind : Monotone (fun k (r : ℝ) ↦ (Ioc (0 : ℝ) (u k : ℝ)).indicator g r) := by
      intro j k hjk r
      dsimp only
      by_cases hj : r ∈ Ioc (0 : ℝ) (u j : ℝ)
      · have hk : r ∈ Ioc (0 : ℝ) (u k : ℝ) :=
          Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr (hu_mono.monotone hjk)) hj
        rw [Set.indicator_of_mem hj, Set.indicator_of_mem hk]
      · rw [Set.indicator_of_notMem hj]; exact bot_le
    rw [← lintegral_indicator measurableSet_Ioo, h_iSup_ind,
      lintegral_iSup (fun k ↦ hg.indicator measurableSet_Ioc) hmono_ind]
    exact iSup_congr fun k ↦ (lintegral_indicator measurableSet_Ioc _).symm
  have hmono : Monotone (fun r : ℝ≥0 ↦ ∫⁻ x in Ioc 0 (r : ℝ), g x ∂ν) := fun _ _ h ↦
    lintegral_mono_set (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr h))
  rw [ContinuousWithinAt, tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rw [← hsup, lt_iSup_iff] at hb
    obtain ⟨k, hk⟩ := hb
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [Ioi_mem_nhds (hu_lt k).2] with r hr _
    exact hk.trans_le (hmono hr.le)
  · exact eventually_nhdsWithin_iff.mpr (.of_forall fun r hr ↦ (hmono hr.le).trans_lt hb)

private lemma ae_all_Icc_ge_neg_of_jordan
    {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} (hQP : Q ≪ P)
    {H V S A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {a : ℝ}
    (hS_mono : ∀ ω, Monotone (fun t ↦ S t ω))
    (hS_rc : ∀ ω t, ContinuousWithinAt (fun s ↦ S s ω) (Ici t) t)
    (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hA_rc : ∀ ω t, ContinuousWithinAt (fun s ↦ A s ω) (Ici t) t)
    (hV_eq : ∀ t ≤ T, ∀ ω, V t ω = S t ω - A t ω)
    (hH_int_Q : IsPathwiseStieltjesIntegrable H V T Q)
    (hae_ge : ∀ t ≤ T, ∀ᵐ ω ∂P, -a ≤ stieltjesProcessIntegral H V t ω) :
    ∀ᵐ ω ∂Q, ∀ t ∈ Icc 0 T, -a ≤ stieltjesProcessIntegral H V t ω := by
  let D : Set ℝ≥0 := insert T (Real.toNNReal '' (Rat.cast '' (univ : Set ℚ)) ∩ Icc 0 T)
  have hD_cnt : D.Countable :=
    (((Set.countable_univ.image _).image _).mono inter_subset_left).insert T
  have hD_le : ∀ t ∈ D, t ≤ T := by
    rintro t (rfl | ⟨_, ht⟩); exacts [le_rfl, ht.2]
  have hae_D : ∀ᵐ ω ∂Q, ∀ t ∈ D, -a ≤ stieltjesProcessIntegral H V t ω :=
    (ae_ball_iff hD_cnt).mpr fun t ht ↦ hQP.ae_le (hae_ge t (hD_le t ht))
  filter_upwards [hae_D, hH_int_Q] with ω hωD ⟨hVω, hHω⟩
  let μS : Measure ℝ :=
    (clampedStieltjes (fun t ↦ S t ω) (hS_mono ω) (hS_rc ω) T).measure.restrict (Ioc 0 (T : ℝ))
  let μA : Measure ℝ :=
    (clampedStieltjes (fun t ↦ A t ω) (hA_mono ω) (hA_rc ω) T).measure.restrict (Ioc 0 (T : ℝ))
  rw [variation_vectorMeasureIcc_eq_jordan_add (hS_mono ω) (hS_rc ω) (hA_mono ω) (hA_rc ω)
    (fun s hs ↦ hV_eq s hs ω) hVω] at hHω
  have hH_pos : IntegrableOn (fun r : ℝ ↦ H r.toNNReal ω) (Ioc 0 (T : ℝ)) (μS - μA) :=
    hHω.mono_measure (Measure.le_add_right le_rfl)
  have hH_neg : IntegrableOn (fun r : ℝ ↦ H r.toNNReal ω) (Ioc 0 (T : ℝ)) (μA - μS) :=
    hHω.mono_measure (Measure.le_add_left le_rfl)
  have htend_q {t : ℝ≥0} (ht : t ∈ Icc 0 T) (q : ℕ → ℝ≥0) (hq_mem : ∀ k, q k ∈ Icc t T)
      (hq_lim : Tendsto q atTop (𝓝 t)) :
      Tendsto (fun k ↦ stieltjesProcessIntegral H V (q k) ω) atTop
        (𝓝 (stieltjesProcessIntegral H V t ω)) := by
    have htend_mu (μ : Measure ℝ)
        (hHμ : IntegrableOn (fun r : ℝ ↦ H r.toNNReal ω) (Ioc 0 (T : ℝ)) μ) :
        Tendsto (fun k ↦ ∫ r in Ioc 0 (q k : ℝ), H r.toNNReal ω ∂μ) atTop
          (𝓝 (∫ r in Ioc 0 (t : ℝ), H r.toNNReal ω ∂μ)) := by
      simp_rw [← integral_indicator measurableSet_Ioc]
      refine tendsto_integral_of_dominated_convergence
        (bound := (Ioc 0 (T : ℝ)).indicator (fun r ↦ ‖H r.toNNReal ω‖))
        (fun k ↦ ((integrable_indicator_iff measurableSet_Ioc).mpr
          (hHμ.mono_set (Set.Ioc_subset_Ioc_right
            (NNReal.coe_le_coe.mpr (hq_mem k).2)))).aestronglyMeasurable)
        ((integrable_indicator_iff measurableSet_Ioc).mpr hHμ.norm)
        (fun k ↦ .of_forall fun r ↦ by
          by_cases hr : r ∈ Ioc 0 (q k : ℝ)
          · have hrT : r ∈ Ioc 0 (T : ℝ) :=
              ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.mpr (hq_mem k).2)⟩
            simp [Set.indicator_of_mem hr, Set.indicator_of_mem hrT]
          · simp [Set.indicator_of_notMem hr, Set.indicator_nonneg])
        (.of_forall fun r ↦ ?_)
      by_cases hr : r ∈ Ioc 0 (t : ℝ)
      · have hev : ∀ k, (Ioc 0 (q k : ℝ)).indicator (fun r ↦ H r.toNNReal ω) r =
            (Ioc 0 (t : ℝ)).indicator (fun r ↦ H r.toNNReal ω) r := fun k ↦ by
          have hrk : r ∈ Ioc 0 (q k : ℝ) :=
            ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.mpr (hq_mem k).1)⟩
          rw [Set.indicator_of_mem hrk, Set.indicator_of_mem hr]
        exact tendsto_const_nhds.congr fun k ↦ (hev k).symm
      · have hev : ∀ᶠ k in atTop,
            (Ioc 0 (q k : ℝ)).indicator (fun r ↦ H r.toNNReal ω) r =
              (Ioc 0 (t : ℝ)).indicator (fun r ↦ H r.toNNReal ω) r := by
          by_cases hr0 : r ≤ 0
          · filter_upwards with k
            rw [Set.indicator_of_notMem (fun h : r ∈ Ioc 0 (q k : ℝ) ↦ hr0.not_gt h.1),
              Set.indicator_of_notMem (fun h : r ∈ Ioc 0 (t : ℝ) ↦ hr0.not_gt h.1)]
          · have htr : (t : ℝ) < r := lt_of_not_ge fun h ↦ hr ⟨lt_of_not_ge hr0, h⟩
            filter_upwards [(NNReal.tendsto_coe.mpr hq_lim).eventually (gt_mem_nhds htr)]
              with k hk
            rw [Set.indicator_of_notMem (fun h : r ∈ Ioc 0 (q k : ℝ) ↦ hk.not_ge h.2),
              Set.indicator_of_notMem hr]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have hsub_lim := (htend_mu (μS - μA) hH_pos).sub (htend_mu (μA - μS) hH_neg)
    have hst_t := stieltjesProcessIntegral_eq_sub_of_jordan (H := fun s ↦ H s ω)
      (V := fun s ↦ V s ω) (hS_mono ω) (hS_rc ω) (hA_mono ω) (hA_rc ω) ht.2
      (fun s hs ↦ hV_eq s hs ω) hHω
    have hc_t := stieltjesProcessIntegral_const_omega H V t ω
    rw [← hc_t, hst_t]
    refine hsub_lim.congr fun k ↦ ?_
    have hst_k := stieltjesProcessIntegral_eq_sub_of_jordan (H := fun s ↦ H s ω)
      (V := fun s ↦ V s ω) (hS_mono ω) (hS_rc ω) (hA_mono ω) (hA_rc ω) (hq_mem k).2
      (fun s hs ↦ hV_eq s hs ω) hHω
    have hc_k := stieltjesProcessIntegral_const_omega H V (q k) ω
    rw [← hc_k, hst_k]
  intro t ht
  by_cases htT : t = T
  · rw [htT]; exact hωD T (Set.mem_insert T _)
  have ht_lt : t < T := lt_of_le_of_ne ht.2 htT
  have hseq : ∃ q : ℕ → ℝ≥0, (∀ k, q k ∈ D ∧ q k ∈ Icc t T) ∧ Tendsto q atTop (𝓝 t) := by
    have hex (k : ℕ) : ∃ r : ℚ, (t : ℝ) < (r : ℝ) ∧
        (r : ℝ) < min (T : ℝ) ((t : ℝ) + 1 / ((k : ℝ) + 1)) :=
      exists_rat_btwn (lt_min (NNReal.coe_lt_coe.mpr ht_lt)
        (lt_add_of_pos_right (t : ℝ) (by positivity)))
    choose q hq1 hq2 using hex
    refine ⟨fun k ↦ (q k : ℝ).toNNReal, fun k ↦ ⟨Set.mem_insert_of_mem T ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact ⟨_, ⟨q k, Set.mem_univ _, rfl⟩, rfl⟩
    · exact ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr ((hq2 k).le.trans (min_le_left _ _))⟩
    · exact ⟨(Real.le_toNNReal_iff_coe_le (t.coe_nonneg.trans (hq1 k).le)).mpr (hq1 k).le,
        Real.toNNReal_le_iff_le_coe.mpr ((hq2 k).le.trans (min_le_left _ _))⟩
    · rw [← NNReal.tendsto_coe]
      have hlo : Tendsto (fun _ : ℕ ↦ (t : ℝ)) atTop (𝓝 (t : ℝ)) := tendsto_const_nhds
      have hhi : Tendsto (fun k : ℕ ↦ (t : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
        have h := (tendsto_const_nhds (x := (t : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [add_zero] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
        (fun k ↦ by
          rw [Real.coe_toNNReal _ (t.coe_nonneg.trans (hq1 k).le)]
          exact (hq1 k).le)
        (fun k ↦ by
          rw [Real.coe_toNNReal _ (t.coe_nonneg.trans (hq1 k).le)]
          exact (hq2 k).le.trans (min_le_right _ _))
  obtain ⟨q, hq_mem, hq_lim⟩ := hseq
  exact ge_of_tendsto (htend_q ht q (fun k ↦ (hq_mem k).2) hq_lim)
    (.of_forall fun k ↦ hωD (q k) (hq_mem k).1)

private lemma stieltjesProcessIntegral_zero_of_neg_lintegral_le
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m}
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {V S A G : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hS_adp : StronglyAdapted ℱ S) (hA_adp : StronglyAdapted ℱ A)
    (hS0 : ∀ ω, S 0 ω = 0) (hA0 : ∀ ω, A 0 ω = 0)
    (hS_mono : ∀ ω, Monotone (fun t ↦ S t ω))
    (hS_rc : ∀ ω t, ContinuousWithinAt (fun s ↦ S s ω) (Ici t) t)
    (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hA_cont : ∀ ω, Continuous (fun t ↦ A t ω))
    (hS_int : Integrable (S T) Q) (hA_int : Integrable (A T) Q)
    (hV_eq : ∀ t ≤ T, ∀ ω, V t ω = S t ω - A t ω)
    (hV_mart : ∀ ⦃u v : ℝ≥0⦄, u ≤ v → v ≤ T → Q[V v | ℱ u] =ᵐ[Q] V u)
    (hG_pred : IsStronglyPredictable ℱ G) (n : ℕ)
    (hG_neg_le : ∀ ω, (∫⁻ r in Ioc 0 (T : ℝ), ENNReal.ofReal |G r.toNNReal ω|
      ∂(((clampedStieltjes (fun t ↦ A t ω) (hA_mono ω)
          (fun _ ↦ (hA_cont ω).continuousAt.continuousWithinAt) T).measure.restrict
            (Ioc 0 (T : ℝ))) -
        ((clampedStieltjes (fun t ↦ S t ω) (hS_mono ω) (hS_rc ω) T).measure.restrict
          (Ioc 0 (T : ℝ))))) ≤ (n : ℝ≥0∞)) :
    Integrable (fun ω ↦ stieltjesProcessIntegral G V T ω) Q ∧
      ∫ ω, stieltjesProcessIntegral G V T ω ∂Q = 0 := by
  have hA_rc : ∀ ω t, ContinuousWithinAt (fun s ↦ A s ω) (Ici t) t := fun ω _ ↦
    (hA_cont ω).continuousAt.continuousWithinAt
  let μS (ω : Ω) : Measure ℝ :=
    (clampedStieltjes (fun t ↦ S t ω) (hS_mono ω) (hS_rc ω) T).measure.restrict (Ioc 0 (T : ℝ))
  let μA (ω : Ω) : Measure ℝ :=
    (clampedStieltjes (fun t ↦ A t ω) (hA_mono ω) (hA_rc ω) T).measure.restrict (Ioc 0 (T : ℝ))
  let νPos (ω : Ω) : Measure ℝ := μS ω - μA ω
  let νNeg (ω : Ω) : Measure ℝ := μA ω - μS ω
  have hpred {K₀ : ℝ≥0 × Ω → ℝ≥0∞} (hK₀ : Measurable[ℱ.predictable] K₀) :=
    predictable_measure_eq_and_measurable hS_adp hA_adp hS0 hA0 hS_mono hS_rc
      hA_mono hA_cont hS_int hA_int hV_eq hV_mart hK₀
  let Kp : ℝ≥0 × Ω → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (max (G p.1 p.2) 0)
  let Km : ℝ≥0 × Ω → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (max (-G p.1 p.2) 0)
  have hKp_m : Measurable[ℱ.predictable] Kp :=
    (((continuous_id.max continuous_const).comp_stronglyMeasurable
      hG_pred).measurable).ennreal_ofReal
  have hKm_m : Measurable[ℱ.predictable] Km :=
    (((continuous_neg.max continuous_const).comp_stronglyMeasurable
      hG_pred).measurable).ennreal_ofReal
  have hp := hpred hKp_m
  have hm := hpred hKm_m
  let IpPos (ω : Ω) : ℝ≥0∞ := ∫⁻ r in Ioc 0 (T : ℝ), Kp (r.toNNReal, ω) ∂(νPos ω)
  let IpNeg (ω : Ω) : ℝ≥0∞ := ∫⁻ r in Ioc 0 (T : ℝ), Kp (r.toNNReal, ω) ∂(νNeg ω)
  let ImPos (ω : Ω) : ℝ≥0∞ := ∫⁻ r in Ioc 0 (T : ℝ), Km (r.toNNReal, ω) ∂(νPos ω)
  let ImNeg (ω : Ω) : ℝ≥0∞ := ∫⁻ r in Ioc 0 (T : ℝ), Km (r.toNNReal, ω) ∂(νNeg ω)
  have hIpNeg_le (ω : Ω) : IpNeg ω ≤ (n : ℝ≥0∞) :=
    (setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun _ _ ↦
      ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _)))).trans
      (hG_neg_le ω)
  have hImNeg_le (ω : Ω) : ImNeg ω ≤ (n : ℝ≥0∞) :=
    (setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun _ _ ↦
      ENNReal.ofReal_le_ofReal (max_le (neg_le_abs _) (abs_nonneg _)))).trans
      (hG_neg_le ω)
  have hIpPos_lt : ∫⁻ ω, IpPos ω ∂Q < ⊤ := by
    rw [hp.2]; exact (lintegral_mono hIpNeg_le).trans_lt (by simp)
  have hImPos_lt : ∫⁻ ω, ImPos ω ∂Q < ⊤ := by
    rw [hm.2]; exact (lintegral_mono hImNeg_le).trans_lt (by simp)
  have hIpPos_int : Integrable (fun ω ↦ (IpPos ω).toReal) Q :=
    integrable_toReal_of_lintegral_ne_top
      ((hp.1 T).1.mono (ℱ.le T) le_rfl).aemeasurable hIpPos_lt.ne
  have hIpNeg_int : Integrable (fun ω ↦ (IpNeg ω).toReal) Q :=
    integrable_toReal_of_lintegral_ne_top
      ((hp.1 T).2.mono (ℱ.le T) le_rfl).aemeasurable
      ((lintegral_mono hIpNeg_le).trans_lt (by simp)).ne
  have hImPos_int : Integrable (fun ω ↦ (ImPos ω).toReal) Q :=
    integrable_toReal_of_lintegral_ne_top
      ((hm.1 T).1.mono (ℱ.le T) le_rfl).aemeasurable hImPos_lt.ne
  have hImNeg_int : Integrable (fun ω ↦ (ImNeg ω).toReal) Q :=
    integrable_toReal_of_lintegral_ne_top
      ((hm.1 T).2.mono (ℱ.le T) le_rfl).aemeasurable
      ((lintegral_mono hImNeg_le).trans_lt (by simp)).ne
  have hae_fin : ∀ᵐ ω ∂Q, IpPos ω < ⊤ ∧ ImPos ω < ⊤ :=
    (ae_lt_top ((hp.1 T).1.mono (ℱ.le T) le_rfl) hIpPos_lt.ne).and
      (ae_lt_top ((hm.1 T).1.mono (ℱ.le T) le_rfl) hImPos_lt.ne)
  have hae_eq : (fun ω ↦ stieltjesProcessIntegral G V T ω) =ᵐ[Q]
      fun ω ↦ ((IpPos ω).toReal - (ImPos ω).toReal) -
        ((IpNeg ω).toReal - (ImNeg ω).toReal) := by
    filter_upwards [hae_fin] with ω ⟨h1, h2⟩
    have hsec_m : Measurable (fun r : ℝ ↦ G r.toNNReal ω) :=
      (hG_pred.measurable.mono ℱ.predictable_le_prod le_rfl).comp
        (measurable_real_toNNReal.prodMk measurable_const)
    have hpos_int :
        IntegrableOn (fun r : ℝ ↦ G r.toNNReal ω) (Ioc 0 (T : ℝ)) (νPos ω) := by
      refine ⟨hsec_m.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hsum_ofReal : (fun r : ℝ ↦ (‖G r.toNNReal ω‖ₑ : ℝ≥0∞)) =
          fun r ↦ Kp (r.toNNReal, ω) + Km (r.toNNReal, ω) := by
        ext r
        rw [Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
        congr 1
        rcases le_total 0 (G r.toNNReal ω) with h0 | h0
        · simp [abs_of_nonneg h0, max_eq_left h0, max_eq_right (neg_nonpos.mpr h0)]
        · simp [abs_of_nonpos h0, max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)]
      rw [setLIntegral_congr_fun measurableSet_Ioc (fun r _ ↦ congrFun hsum_ofReal r),
        lintegral_add_left]
      · exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩
      · exact (hKp_m.mono ℱ.predictable_le_prod le_rfl).comp
          (measurable_real_toNNReal.prodMk measurable_const)
    have hneg_int :
        IntegrableOn (fun r : ℝ ↦ G r.toNNReal ω) (Ioc 0 (T : ℝ)) (νNeg ω) := by
      refine ⟨hsec_m.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hnorm : (fun r : ℝ ↦ (‖G r.toNNReal ω‖ₑ : ℝ≥0∞)) =
          fun r ↦ ENNReal.ofReal |G r.toNNReal ω| := by
        ext r; exact Real.eNorm_eq_ofReal_abs _
      rw [setLIntegral_congr_fun measurableSet_Ioc (fun r _ ↦ congrFun hnorm r)]
      exact (hG_neg_le ω).trans_lt ENNReal.coe_lt_top
    have hadd_int : IntegrableOn (fun r : ℝ ↦ G r.toNNReal ω) (Ioc 0 (T : ℝ))
        (νPos ω + νNeg ω) := hpos_int.add_measure hneg_int
    have hst := stieltjesProcessIntegral_eq_sub_of_jordan (H := fun s ↦ G s ω)
      (V := fun s ↦ V s ω) (hS_mono ω) (hS_rc ω) (hA_mono ω) (hA_rc ω) le_rfl
      (fun s hs ↦ hV_eq s hs ω) hadd_int
    have hcongr_p := stieltjesProcessIntegral_const_omega G V T ω
    rw [hcongr_p] at hst
    rw [hst]
    have hsplit (μ : Measure ℝ)
        (hμ : IntegrableOn (fun r : ℝ ↦ G r.toNNReal ω) (Ioc 0 (T : ℝ)) μ) :
        (∫ r in Ioc 0 (T : ℝ), G r.toNNReal ω ∂μ) =
          (∫⁻ r in Ioc 0 (T : ℝ), ENNReal.ofReal (max (G r.toNNReal ω) 0) ∂μ).toReal -
            (∫⁻ r in Ioc 0 (T : ℝ), ENNReal.ofReal (max (-G r.toNNReal ω) 0) ∂μ).toReal := by
      have hmax (y : ℝ) : ENNReal.ofReal (max y 0) = ENNReal.ofReal y := by
        rcases le_total 0 y with hy | hy
        · rw [max_eq_left hy]
        · rw [max_eq_right hy, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hy]
      simp_rw [hmax]
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hμ
    rw [hsplit (νPos ω) hpos_int, hsplit (νNeg ω) hneg_int]
  have hDiffPos_int : Integrable (fun ω ↦ (IpPos ω).toReal - (ImPos ω).toReal) Q :=
    hIpPos_int.sub hImPos_int
  have hDiffNeg_int : Integrable (fun ω ↦ (IpNeg ω).toReal - (ImNeg ω).toReal) Q :=
    hIpNeg_int.sub hImNeg_int
  have hint_main : Integrable (fun ω ↦ stieltjesProcessIntegral G V T ω) Q :=
    (hDiffPos_int.sub hDiffNeg_int).congr hae_eq.symm
  refine ⟨hint_main, ?_⟩
  rw [integral_congr_ae hae_eq, integral_sub hDiffPos_int hDiffNeg_int,
    integral_sub hIpPos_int hImPos_int, integral_sub hIpNeg_int hImNeg_int]
  have hIpNeg_lt : ∫⁻ ω, IpNeg ω ∂Q < ⊤ := (lintegral_mono hIpNeg_le).trans_lt (by simp)
  have hImNeg_lt : ∫⁻ ω, ImNeg ω ∂Q < ⊤ := (lintegral_mono hImNeg_le).trans_lt (by simp)
  have hIp_eq : ∫ ω, (IpPos ω).toReal ∂Q = ∫ ω, (IpNeg ω).toReal ∂Q := by
    rw [integral_toReal (((hp.1 T).1.mono (ℱ.le T) le_rfl).aemeasurable)
        (ae_lt_top ((hp.1 T).1.mono (ℱ.le T) le_rfl) hIpPos_lt.ne),
      integral_toReal (((hp.1 T).2.mono (ℱ.le T) le_rfl).aemeasurable)
        (ae_lt_top ((hp.1 T).2.mono (ℱ.le T) le_rfl) hIpNeg_lt.ne), hp.2]
  have hIm_eq : ∫ ω, (ImPos ω).toReal ∂Q = ∫ ω, (ImNeg ω).toReal ∂Q := by
    rw [integral_toReal (((hm.1 T).1.mono (ℱ.le T) le_rfl).aemeasurable)
        (ae_lt_top ((hm.1 T).1.mono (ℱ.le T) le_rfl) hImPos_lt.ne),
      integral_toReal (((hm.1 T).2.mono (ℱ.le T) le_rfl).aemeasurable)
        (ae_lt_top ((hm.1 T).2.mono (ℱ.le T) le_rfl) hImNeg_lt.ne), hm.2]
  linarith

private lemma cone_payoff_lintegral_add_le
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m}
    {P Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQP : Q ≪ P)
    {V S A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hS_adp : StronglyAdapted ℱ S) (hA_adp : StronglyAdapted ℱ A)
    (hS0 : ∀ ω, S 0 ω = 0) (hA0 : ∀ ω, A 0 ω = 0)
    (hS_mono : ∀ ω, Monotone (fun t ↦ S t ω))
    (hS_rc : ∀ ω t, ContinuousWithinAt (fun s ↦ S s ω) (Ici t) t)
    (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hA_cont : ∀ ω, Continuous (fun t ↦ A t ω))
    (hS_int : Integrable (S T) Q) (hA_int : Integrable (A T) Q)
    (hV_eq : ∀ t ≤ T, ∀ ω, V t ω = S t ω - A t ω)
    (hV_mart : ∀ ⦃u v : ℝ≥0⦄, u ≤ v → v ≤ T → Q[V v | ℱ u] =ᵐ[Q] V u)
    {K : Ω → ℝ} (hK : K ∈ admissibleTerminalCone ℱ P V T) :
    ∃ a : ℝ, 0 ≤ a ∧ (∀ᵐ ω ∂Q, 0 ≤ K ω + a) ∧
      ∫⁻ ω, ENNReal.ofReal (K ω + a) ∂Q ≤ ENNReal.ofReal a := by
  classical
  rcases hK with ⟨a, H, ⟨ha0, hH_pred, hH_int_P, hae_ge⟩, rfl⟩
  have hA_rc : ∀ ω t, ContinuousWithinAt (fun s ↦ A s ω) (Ici t) t := fun ω _ ↦
    (hA_cont ω).continuousAt.continuousWithinAt
  let μS (ω : Ω) : Measure ℝ :=
    (clampedStieltjes (fun t ↦ S t ω) (hS_mono ω) (hS_rc ω) T).measure.restrict (Ioc 0 (T : ℝ))
  let μA (ω : Ω) : Measure ℝ :=
    (clampedStieltjes (fun t ↦ A t ω) (hA_mono ω) (hA_rc ω) T).measure.restrict (Ioc 0 (T : ℝ))
  let νPos (ω : Ω) : Measure ℝ := μS ω - μA ω
  let νNeg (ω : Ω) : Measure ℝ := μA ω - μS ω
  have hNullNeg (ω : Ω) : NullSingletonClass (νNeg ω) := by
    refine ⟨fun x ↦ ?_⟩
    have h1 := Measure.sub_le (μ := μA ω) (ν := μS ω) {x}
    have h2 : μA ω {x} ≤
        (clampedStieltjes (fun t ↦ A t ω) (hA_mono ω) (hA_rc ω) T).measure {x} :=
      Measure.restrict_le_self _
    have h0 : (clampedStieltjes (fun t ↦ A t ω) (hA_mono ω) (hA_rc ω) T).measure {x} = 0 :=
      @measure_singleton _ _ _ (nullSingletonClass_clampedStieltjes_of_continuous (hA_mono ω)
        (hA_cont ω) T) x
    exact le_bot_iff.mp ((h1.trans h2).trans_eq h0)
  have hpred {K₀ : ℝ≥0 × Ω → ℝ≥0∞} (hK₀ : Measurable[ℱ.predictable] K₀) :=
    predictable_measure_eq_and_measurable hS_adp hA_adp hS0 hA0 hS_mono hS_rc
      hA_mono hA_cont hS_int hA_int hV_eq hV_mart hK₀
  have hH_int_Q : IsPathwiseStieltjesIntegrable H V T Q := hH_int_P.mono_ac hQP
  let Φ : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦
    ∫⁻ r in Ioc 0 (s : ℝ), ENNReal.ofReal |H r.toNNReal ω| ∂(νNeg ω)
  have hK_abs_m : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal |H p.1 p.2|) :=
    ((continuous_abs.comp_stronglyMeasurable hH_pred).measurable).ennreal_ofReal
  have hΦ_adp_m : ∀ s : ℝ≥0, Measurable[ℱ s] (Φ s) := fun s ↦ (hpred hK_abs_m).1 s |>.2
  have hΦ_mono (ω : Ω) : Monotone (fun s ↦ Φ s ω) := fun _ _ hs ↦
    lintegral_mono_set (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hs))
  have hΦ_zero (ω : Ω) : Φ 0 ω = 0 := by simp [Φ]
  have hΦ_lc (ω : Ω) : IsLeftContinuous (fun s ↦ Φ s ω) := by
    let : NullSingletonClass (νNeg ω) := hNullNeg ω
    exact isLeftContinuous_lintegral_Ioc_of_nullSingleton
      ((hK_abs_m.mono ℱ.predictable_le_prod le_rfl).comp
        (measurable_real_toNNReal.prodMk measurable_const))
  let ψ : ℝ≥0∞ → ℝ := fun x ↦ ((1 + x)⁻¹).toReal
  have hψ_cont : Continuous ψ := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hne : (1 + x)⁻¹ ≠ ⊤ := by
      rw [ne_eq, ENNReal.inv_eq_top]
      exact (zero_lt_one.trans_le le_self_add).ne'
    have h1 : Continuous (fun y : ℝ≥0∞ ↦ (1 + y)⁻¹) :=
      (continuous_add.comp (continuous_const.prodMk continuous_id) :
        Continuous fun y : ℝ≥0∞ ↦ 1 + y).fun_inv
    exact ContinuousAt.comp (f := fun y : ℝ≥0∞ ↦ (1 + y)⁻¹)
      (ENNReal.continuousAt_toReal hne) h1.continuousAt
  have hψΦ_pred : IsStronglyPredictable ℱ (fun s ω ↦ ψ (Φ s ω)) :=
    MeasureTheory.StronglyAdapted.isStronglyPredictable_of_isLeftContinuous
      (fun s ↦ (hψ_cont.measurable.comp (hΦ_adp_m s)).stronglyMeasurable)
      fun ω s ↦ hψ_cont.continuousAt.comp_continuousWithinAt (hΦ_lc ω s)
  have hψ_le_iff (x : ℝ≥0∞) (n : ℕ) :
      x ≤ (n : ℝ≥0∞) ↔ ψ (n : ℝ≥0∞) ≤ ψ x := by
    have hne1 : (1 + (n : ℝ≥0∞))⁻¹ ≠ ⊤ := by
      rw [ne_eq, ENNReal.inv_eq_top]; exact (zero_lt_one.trans_le le_self_add).ne'
    have hne2 : (1 + x)⁻¹ ≠ ⊤ := by
      rw [ne_eq, ENNReal.inv_eq_top]; exact (zero_lt_one.trans_le le_self_add).ne'
    rw [show ψ (n : ℝ≥0∞) = ((1 + (n : ℝ≥0∞))⁻¹).toReal from rfl,
      show ψ x = ((1 + x)⁻¹).toReal from rfl, ENNReal.toReal_le_toReal hne1 hne2,
      ENNReal.inv_le_inv, ENNReal.add_le_add_iff_left ENNReal.one_ne_top]
  let Hn (n : ℕ) : ℝ≥0 → Ω → ℝ := fun s ω ↦ if Φ s ω ≤ (n : ℝ≥0∞) then H s ω else 0
  have hHn_set (n : ℕ) :
      MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | Φ p.1 p.2 ≤ (n : ℝ≥0∞)} := by
    have heq : {p : ℝ≥0 × Ω | Φ p.1 p.2 ≤ (n : ℝ≥0∞)} =
        (fun p : ℝ≥0 × Ω ↦ ψ (Φ p.1 p.2)) ⁻¹' Ici (ψ (n : ℝ≥0∞)) := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, hψ_le_iff]
    rw [heq]
    exact hψΦ_pred.measurable measurableSet_Ici
  have hHn_pred (n : ℕ) : IsStronglyPredictable ℱ (Hn n) :=
    StronglyMeasurable.ite (hHn_set n) hH_pred stronglyMeasurable_zero
  let τ (n : ℕ) (ω : Ω) : ℝ≥0 := sSup ({s : ℝ≥0 | Φ s ω ≤ (n : ℝ≥0∞)} ∩ Icc 0 T)
  have hτ_mem (n : ℕ) (ω : Ω) :
      τ n ω ∈ Icc 0 T ∧ Φ (τ n ω) ω ≤ (n : ℝ≥0∞) := by
    let Sω : Set ℝ≥0 := {s : ℝ≥0 | Φ s ω ≤ (n : ℝ≥0∞)} ∩ Icc 0 T
    have h0 : (0 : ℝ≥0) ∈ Sω := ⟨by simp [hΦ_zero ω], ⟨le_rfl, bot_le⟩⟩
    have hτ_le_T : τ n ω ≤ T := csSup_le ⟨0, h0⟩ fun _ hs ↦ hs.2.2
    refine ⟨⟨bot_le, hτ_le_T⟩, ?_⟩
    by_cases hτ0 : τ n ω = 0
    · rw [hτ0, hΦ_zero ω]; exact bot_le
    have hτ_pos : (0 : ℝ≥0) < τ n ω := pos_iff_ne_zero.mpr hτ0
    obtain ⟨u, _, hu_lt, hu_tendsto⟩ := exists_seq_strictMono_tendsto' hτ_pos
    have hu_le (k : ℕ) : Φ (u k) ω ≤ (n : ℝ≥0∞) := by
      obtain ⟨s, hs, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (hu_lt k).2
      exact (hΦ_mono ω hlt.le).trans hs.1
    have htend : Tendsto (fun k ↦ Φ (u k) ω) atTop (𝓝 (Φ (τ n ω) ω)) :=
      (hΦ_lc ω (τ n ω)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hu_tendsto, .of_forall fun k ↦ (hu_lt k).2⟩)
    exact le_of_tendsto htend (.of_forall hu_le)
  have hτ_iff (n : ℕ) (ω : Ω) {r : ℝ} (hr : r ∈ Ioc 0 (T : ℝ)) :
      Φ r.toNNReal ω ≤ (n : ℝ≥0∞) ↔ r ≤ (τ n ω : ℝ) := by
    have hrT : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    constructor
    · intro hΦr
      have hmem : r.toNNReal ∈ {s : ℝ≥0 | Φ s ω ≤ (n : ℝ≥0∞)} ∩ Icc 0 T :=
        ⟨hΦr, bot_le, hrT⟩
      exact Real.toNNReal_le_iff_le_coe.mp (le_csSup ⟨T, fun _ hs ↦ hs.2.2⟩ hmem)
    · intro hrtau
      exact (hΦ_mono ω (Real.toNNReal_le_iff_le_coe.mpr hrtau)).trans (hτ_mem n ω).2
  have hHn_neg_le (n : ℕ) (ω : Ω) :
      (∫⁻ r in Ioc 0 (T : ℝ), ENNReal.ofReal |Hn n r.toNNReal ω| ∂(νNeg ω)) ≤ (n : ℝ≥0∞) := by
    have hind : EqOn (fun r : ℝ ↦ ENNReal.ofReal |Hn n r.toNNReal ω|)
        (fun r : ℝ ↦ (Ioc 0 (τ n ω : ℝ)).indicator
          (fun r ↦ ENNReal.ofReal |H r.toNNReal ω|) r) (Ioc 0 (T : ℝ)) := by
      intro r hr
      by_cases hle : r ≤ (τ n ω : ℝ)
      · have hΦle : Φ r.toNNReal ω ≤ (n : ℝ≥0∞) := (hτ_iff n ω hr).mpr hle
        have hmem_tau : r ∈ Ioc (0 : ℝ) (τ n ω : ℝ) := ⟨hr.1, hle⟩
        dsimp only
        rw [Set.indicator_of_mem hmem_tau]
        simp only [Hn, hΦle, ↓reduceIte]
      · have hnot : ¬ Φ r.toNNReal ω ≤ (n : ℝ≥0∞) := fun h ↦ hle ((hτ_iff n ω hr).mp h)
        have hnot_tau : r ∉ Ioc (0 : ℝ) (τ n ω : ℝ) := fun h ↦ hle h.2
        dsimp only
        rw [Set.indicator_of_notMem hnot_tau]
        simp only [Hn, hnot, ↓reduceIte, abs_zero, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioc hind, lintegral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioc, max_self,
      min_eq_left (NNReal.coe_le_coe.mpr (hτ_mem n ω).1.2)]
    exact (hτ_mem n ω).2
  have hHn_zero_int (n : ℕ) :
      Integrable (fun ω ↦ stieltjesProcessIntegral (Hn n) V T ω) Q ∧
        ∫ ω, stieltjesProcessIntegral (Hn n) V T ω ∂Q = 0 :=
    stieltjesProcessIntegral_zero_of_neg_lintegral_le hS_adp hA_adp hS0 hA0 hS_mono hS_rc
      hA_mono hA_cont hS_int hA_int hV_eq hV_mart (hHn_pred n) n (hHn_neg_le n)
  have hae_all_t : ∀ᵐ ω ∂Q, ∀ t ∈ Icc 0 T, -a ≤ stieltjesProcessIntegral H V t ω :=
    ae_all_Icc_ge_neg_of_jordan hQP hS_mono hS_rc hA_mono hA_rc hV_eq hH_int_Q hae_ge
  have hae_Hn_ge : ∀ n : ℕ, ∀ᵐ ω ∂Q, -a ≤ stieltjesProcessIntegral (Hn n) V T ω := by
    intro n
    filter_upwards [hae_all_t, hH_int_Q] with ω hω_ge ⟨hVω, hHω⟩
    rw [variation_vectorMeasureIcc_eq_jordan_add (hS_mono ω) (hS_rc ω) (hA_mono ω) (hA_rc ω)
      (fun s hs ↦ hV_eq s hs ω) hVω] at hHω
    have hHn_int : IntegrableOn (fun r : ℝ ↦ Hn n r.toNNReal ω) (Ioc 0 (T : ℝ))
        (νPos ω + νNeg ω) := by
      refine Integrable.mono hHω ((((hHn_pred n).measurable.mono ℱ.predictable_le_prod le_rfl).comp
        (measurable_real_toNNReal.prodMk measurable_const)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun r ↦ ?_)
      dsimp [Hn]
      split_ifs
      · exact le_rfl
      · simp
    have hst_T := stieltjesProcessIntegral_eq_sub_of_jordan (H := fun s ↦ Hn n s ω)
      (V := fun s ↦ V s ω) (hS_mono ω) (hS_rc ω) (hA_mono ω) (hA_rc ω) le_rfl
      (fun s hs ↦ hV_eq s hs ω) hHn_int
    have hst_tau := stieltjesProcessIntegral_eq_sub_of_jordan (H := fun s ↦ H s ω)
      (V := fun s ↦ V s ω) (hS_mono ω) (hS_rc ω) (hA_mono ω) (hA_rc ω) (hτ_mem n ω).1.2
      (fun s hs ↦ hV_eq s hs ω) hHω
    have heq_mu (μ : Measure ℝ) :
        (∫ r in Ioc 0 (T : ℝ), Hn n r.toNNReal ω ∂μ) =
          ∫ r in Ioc 0 (τ n ω : ℝ), H r.toNNReal ω ∂μ := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun r ↦ ?_)
      by_cases hr : r ∈ Ioc 0 (T : ℝ)
      · by_cases hle : r ≤ (τ n ω : ℝ)
        · have hΦle : Φ r.toNNReal ω ≤ (n : ℝ≥0∞) := (hτ_iff n ω hr).mpr hle
          have hmem_tau : r ∈ Ioc (0 : ℝ) (τ n ω : ℝ) := ⟨hr.1, hle⟩
          rw [Set.indicator_of_mem hr, Set.indicator_of_mem hmem_tau]
          simp [Hn, hΦle]
        · have hnot : ¬ Φ r.toNNReal ω ≤ (n : ℝ≥0∞) := fun h ↦ hle ((hτ_iff n ω hr).mp h)
          have hnot_tau : r ∉ Ioc (0 : ℝ) (τ n ω : ℝ) := fun h ↦ hle h.2
          rw [Set.indicator_of_mem hr, Set.indicator_of_notMem hnot_tau]
          simp [Hn, hnot]
      · have hnot2 : r ∉ Ioc 0 (τ n ω : ℝ) := fun h ↦
          hr ⟨h.1, h.2.trans (NNReal.coe_le_coe.mpr (hτ_mem n ω).1.2)⟩
        simp [Set.indicator_of_notMem hr, Set.indicator_of_notMem hnot2]
    have hc1 := stieltjesProcessIntegral_const_omega (Hn n) V T ω
    have hc2 := stieltjesProcessIntegral_const_omega H V (τ n ω) ω
    rw [← hc1, hst_T, heq_mu (νPos ω), heq_mu (νNeg ω), ← hst_tau, hc2]
    exact hω_ge (τ n ω) (hτ_mem n ω).1
  have hae_ev : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop,
      stieltjesProcessIntegral (Hn n) V T ω = stieltjesProcessIntegral H V T ω := by
    filter_upwards [hH_int_Q] with ω ⟨hVω, hHω⟩
    rw [variation_vectorMeasureIcc_eq_jordan_add (hS_mono ω) (hS_rc ω) (hA_mono ω) (hA_rc ω)
      (fun s hs ↦ hV_eq s hs ω) hVω] at hHω
    have hH_neg : IntegrableOn (fun r : ℝ ↦ H r.toNNReal ω) (Ioc 0 (T : ℝ)) (νNeg ω) :=
      hHω.mono_measure (Measure.le_add_left le_rfl)
    have hΦT_lt : Φ T ω < ⊤ := by
      have hnorm : (fun r : ℝ ↦ ENNReal.ofReal |H r.toNNReal ω|) =
          fun r ↦ (‖H r.toNNReal ω‖ₑ : ℝ≥0∞) := by
        ext r; exact (Real.eNorm_eq_ofReal_abs _).symm
      simp only [Φ]
      rw [setLIntegral_congr_fun measurableSet_Ioc (fun r _ ↦ congrFun hnorm r)]
      exact hH_neg.2
    obtain ⟨N₀, hN₀⟩ := ENNReal.exists_nat_gt hΦT_lt.ne
    rw [eventually_atTop]
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hΦn : Φ T ω ≤ (n : ℝ≥0∞) := hN₀.le.trans (Nat.cast_le.mpr hn)
    have hcongr : EqOn (fun s ↦ Hn n s ω) (fun s ↦ H s ω) (Icc 0 T) := fun s hs ↦ by
      have hΦs : Φ s ω ≤ (n : ℝ≥0∞) := (hΦ_mono ω hs.2).trans hΦn
      simp [Hn, hΦs]
    exact stieltjesProcessIntegral_congr_on_Icc hcongr (fun _ _ ↦ rfl)
  have hae_nonneg : ∀ᵐ ω ∂Q, 0 ≤ stieltjesProcessIntegral H V T ω + a := by
    filter_upwards [hQP.ae_le (hae_ge T le_rfl)] with ω hω; linarith
  have hfatou : ∫⁻ ω, ENNReal.ofReal (stieltjesProcessIntegral H V T ω + a) ∂Q ≤
      ENNReal.ofReal a := by
    let fn (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
      ENNReal.ofReal (stieltjesProcessIntegral (Hn n) V T ω + a)
    have hfn_m (n : ℕ) : AEMeasurable (fn n) Q :=
      ((hHn_zero_int n).1.aestronglyMeasurable.add_const a).aemeasurable.ennreal_ofReal
    have hfn_int (n : ℕ) : ∫⁻ ω, fn n ω ∂Q = ENNReal.ofReal a := by
      have hint_n : Integrable (fun ω ↦ stieltjesProcessIntegral (Hn n) V T ω + a) Q :=
        (hHn_zero_int n).1.add (integrable_const a)
      have hnn_n : ∀ᵐ ω ∂Q, 0 ≤ stieltjesProcessIntegral (Hn n) V T ω + a :=
        (hae_Hn_ge n).mono fun _ h ↦ by linarith
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n hnn_n,
        integral_add (hHn_zero_int n).1 (integrable_const a),
        (hHn_zero_int n).2, zero_add, integral_const, smul_eq_mul, probReal_univ,
        one_mul]
    have hlim_fn : ∀ᵐ ω ∂Q,
        ENNReal.ofReal (stieltjesProcessIntegral H V T ω + a) =
          liminf (fun n ↦ fn n ω) atTop := by
      filter_upwards [hae_ev] with ω hω
      have htend : Tendsto (fun n ↦ fn n ω) atTop
          (𝓝 (ENNReal.ofReal (stieltjesProcessIntegral H V T ω + a))) :=
        tendsto_const_nhds.congr' (hω.mono fun n hn ↦ by simp [fn, hn])
      exact htend.liminf_eq.symm
    rw [lintegral_congr_ae hlim_fn]
    refine (lintegral_liminf_le' hfn_m).trans_eq ?_
    simp [hfn_int]
  exact ⟨a, ha0, hae_nonneg, hfatou⟩

/-- **Main Continuous-Time BV-NFLVR Theorem (Equivalent Martingale Measure Implies BV-NFLVR)**:
Let `P` be a measure and `Q` be an equivalent probability measure on `(Ω, m)` (`Q ≪ P` and
`P ≪ Q`), let `S, A : ℝ≥0 → Ω → ℝ` be `ℱ`-strongly adapted processes starting at `0` with `S`
pathwise monotone and right-continuous, `A` pathwise monotone and continuous, and
`S T, A T ∈ L¹(Q)`. If `V` agrees with `S - A` on `[0, T]` and satisfies the `Q`-martingale
property on `[0, T]`, then `SatisfiesBVNFLVR ℱ P V T` holds. -/
theorem satisfiesBVNFLVR_of_equivalent_martingale_sub_continuous
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m}
    {P Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) (hPQ : P ≪ Q)
    {V S A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hS_adp : StronglyAdapted ℱ S) (hA_adp : StronglyAdapted ℱ A)
    (hS0 : ∀ ω, S 0 ω = 0) (hA0 : ∀ ω, A 0 ω = 0)
    (hS_mono : ∀ ω, Monotone (fun t ↦ S t ω))
    (hS_rc : ∀ ω t, ContinuousWithinAt (fun s ↦ S s ω) (Ici t) t)
    (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hA_cont : ∀ ω, Continuous (fun t ↦ A t ω))
    (hS_int : Integrable (S T) Q) (hA_int : Integrable (A T) Q)
    (hV_eq : ∀ t ≤ T, ∀ ω, V t ω = S t ω - A t ω)
    (hV_mart : ∀ ⦃u v : ℝ≥0⦄, u ≤ v → v ≤ T → Q[V v | ℱ u] =ᵐ[Q] V u) :
    SatisfiesBVNFLVR ℱ P V T := by
  have hcone_le_zero : ∀ K ∈ admissibleTerminalCone ℱ P V T,
      ∃ a : ℝ, 0 ≤ a ∧ (∀ᵐ ω ∂Q, 0 ≤ K ω + a) ∧
        ∫⁻ ω, ENNReal.ofReal (K ω + a) ∂Q ≤ ENNReal.ofReal a := fun _ hK ↦
    cone_payoff_lintegral_add_le hQP hS_adp hA_adp hS0 hA0 hS_mono hS_rc
      hA_mono hA_cont hS_int hA_int hV_eq hV_mart hK
  rw [← satisfiesBVNFLVR_iff_of_ac hQP hPQ]
  intro f _ hf_top hf0 ⟨u, hu_mem, hu_lim⟩
  have hf_int : Integrable f Q := MemLp.integrable le_top hf_top
  have hu_le_zero (n : ℕ) : ∫ ω, u n ω ∂Q ≤ 0 := by
    have hun_int : Integrable (u n) Q := MemLp.integrable le_top (hu_mem n).2.1
    obtain ⟨K, hK_mem, hu_le_K⟩ := (hu_mem n).2.2
    obtain ⟨a, ha0, hKa_nn, hKa_lint⟩ :=
      hcone_le_zero K (admissibleTerminalCone_eq_of_ac hQP hPQ ▸ hK_mem)
    have hpos_le : ∀ᵐ ω ∂Q,
        ENNReal.ofReal (max (u n ω + a) 0) ≤ ENNReal.ofReal (K ω + a) := by
      filter_upwards [hu_le_K, hKa_nn] with ω h1 h2
      exact ENNReal.ofReal_le_ofReal (max_le (by linarith) h2)
    have hmax_int : Integrable (fun ω ↦ max (u n ω + a) 0) Q :=
      (hun_int.add (integrable_const a)).pos_part
    have hint_pos_le : ∫ ω, max (u n ω + a) 0 ∂Q ≤ a := by
      rw [← ENNReal.ofReal_le_ofReal_iff ha0,
        ofReal_integral_eq_lintegral_ofReal hmax_int (.of_forall fun _ ↦ le_max_right _ _)]
      exact (lintegral_mono_ae hpos_le).trans hKa_lint
    have hint_ua : ∫ ω, (u n ω + a) ∂Q ≤ ∫ ω, max (u n ω + a) 0 ∂Q :=
      integral_mono_ae (hun_int.add (integrable_const a)) hmax_int
        (.of_forall fun _ ↦ le_max_left _ _)
    have hint_sum : ∫ ω, u n ω ∂Q + a = ∫ ω, (u n ω + a) ∂Q := by
      rw [integral_add hun_int (integrable_const a), integral_const, smul_eq_mul,
        probReal_univ, one_mul]
    linarith
  have hint_tendsto : Tendsto (fun n ↦ ∫ ω, u n ω ∂Q) atTop (𝓝 (∫ ω, f ω ∂Q)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hu_lim) (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle_eLp : eLpNorm (u n - f) ⊤ Q ≤ ENNReal.ofReal (ε / 2) := hN n hn
    have hu_n_int : Integrable (u n) Q := MemLp.integrable le_top (hu_mem n).2.1
    have hsub_int : Integrable (fun ω ↦ u n ω - f ω) Q := hu_n_int.sub hf_int
    have hae_bd : ∀ᵐ ω ∂Q, ‖u n ω - f ω‖ ≤ ε / 2 := by
      have h1 : ∀ᵐ ω ∂Q, (‖u n ω - f ω‖ₑ : ℝ≥0∞) ≤ eLpNorm (u n - f) ⊤ Q := by
        rw [eLpNorm_exponent_top (hu_n_int.sub hf_int).aestronglyMeasurable]
        exact ae_le_eLpNormEssSup
      filter_upwards [h1] with ω hω
      have hle' : (‖u n ω - f ω‖ₑ : ℝ≥0∞) ≤ ENNReal.ofReal (ε / 2) := hω.trans hle_eLp
      rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (half_pos hε).le] at hle'
    rw [Real.dist_eq, ← integral_sub hu_n_int hf_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    calc ∫ ω, ‖u n ω - f ω‖ ∂Q
      _ ≤ ∫ _ : Ω, (ε / 2) ∂Q := integral_mono_ae hsub_int.norm (integrable_const _) hae_bd
      _ = ε / 2 := by simp [probReal_univ]
      _ < ε := half_lt_self hε
  have hf_le_zero : ∫ ω, f ω ∂Q ≤ 0 := le_of_tendsto hint_tendsto (.of_forall hu_le_zero)
  have hf_eq_zero : ∫ ω, f ω ∂Q = 0 :=
    le_antisymm hf_le_zero (integral_nonneg_of_ae hf0)
  exact (integral_eq_zero_iff_of_nonneg_ae hf0 hf_int).mp hf_eq_zero

/-- **Martingale Corollary of Continuous-Time BV-NFLVR**: if `P` is a measure and `Q` is an
equivalent probability measure (`Q ≪ P` and `P ≪ Q`), and `V = S - A` is a `Q`-martingale on
`ℝ≥0` with `S` adapted monotone right-continuous starting at `0`, `A` adapted monotone continuous
starting at `0`, and `S T, A T ∈ L¹(Q)`, then `SatisfiesBVNFLVR ℱ P V T` holds. -/
theorem satisfiesBVNFLVR_of_martingale_sub_continuous
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m}
    {P Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) (hPQ : P ≪ Q)
    {S A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hS_adp : StronglyAdapted ℱ S) (hA_adp : StronglyAdapted ℱ A)
    (hS0 : ∀ ω, S 0 ω = 0) (hA0 : ∀ ω, A 0 ω = 0)
    (hS_mono : ∀ ω, Monotone (fun t ↦ S t ω))
    (hS_rc : ∀ ω t, ContinuousWithinAt (fun s ↦ S s ω) (Ici t) t)
    (hA_mono : ∀ ω, Monotone (fun t ↦ A t ω))
    (hA_cont : ∀ ω, Continuous (fun t ↦ A t ω))
    (hS_int : Integrable (S T) Q) (hA_int : Integrable (A T) Q)
    (hV_mart : Martingale (fun t ω ↦ S t ω - A t ω) ℱ Q) :
    SatisfiesBVNFLVR ℱ P (fun t ω ↦ S t ω - A t ω) T :=
  satisfiesBVNFLVR_of_equivalent_martingale_sub_continuous hQP hPQ hS_adp hA_adp hS0 hA0
    hS_mono hS_rc hA_mono hA_cont hS_int hA_int (fun _ _ _ ↦ rfl)
    (fun _ _ huv _ ↦ hV_mart.condExp_ae_eq huv)

end MainTheorem

section Witnesses

/-- **Non-vacuity witness on `ℝ`**: under `expMeasure 1` and its single-jump filtration, the
compensated exponential jump process `V t x = 1_{(0, t]}(x) - min t (max x 0)` is a nontrivial
jumping `P`-martingale of finite variation (`V 1 0 ≠ V 1 2`) satisfying `SatisfiesBVNFLVR` (and
hence `SatisfiesBVNoArbitrage`). -/
theorem exists_nontrivial_satisfiesBVNFLVR_expOne :
    ∃ (ℱ : Filtration ℝ≥0 Real.measurableSpace) (P : Measure ℝ) (V : ℝ≥0 → ℝ → ℝ),
      IsProbabilityMeasure P ∧ V 1 0 ≠ V 1 2 ∧
        SatisfiesBVNFLVR ℱ P V 1 ∧ SatisfiesBVNoArbitrage ℱ P V 1 := by
  let P : Measure ℝ := ProbabilityTheory.expMeasure 1
  have hPprob : IsProbabilityMeasure P := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  let ℱ : Filtration ℝ≥0 Real.measurableSpace :=
    { seq := fun t ↦
        { MeasurableSet' := fun B ↦
            MeasurableSet B ∧ ∀ x y : ℝ, (t : ℝ) < x → (t : ℝ) < y → (x ∈ B ↔ y ∈ B)
          measurableSet_empty := ⟨MeasurableSet.empty, fun _ _ _ _ ↦ Iff.rfl⟩
          measurableSet_compl := fun _ ⟨hm, hc⟩ ↦
            ⟨hm.compl, fun x y hx hy ↦ not_congr (hc x y hx hy)⟩
          measurableSet_iUnion := fun _ h ↦
            ⟨MeasurableSet.iUnion fun n ↦ (h n).1, fun x y hx hy ↦ by
              simp only [Set.mem_iUnion]; exact exists_congr fun n ↦ (h n).2 x y hx hy⟩ }
      mono' := fun s t hst B ⟨hm, hc⟩ ↦ ⟨hm, fun x y hx hy ↦
        hc x y ((NNReal.coe_le_coe.mpr hst).trans_lt hx)
          ((NNReal.coe_le_coe.mpr hst).trans_lt hy)⟩
      le' := fun _ _ ⟨hm, _⟩ ↦ hm }
  let S : ℝ≥0 → ℝ → ℝ := fun t x ↦ if 0 < x ∧ x ≤ (t : ℝ) then 1 else 0
  let A : ℝ≥0 → ℝ → ℝ := fun t x ↦ min (t : ℝ) (max x 0)
  let V : ℝ≥0 → ℝ → ℝ := fun t x ↦ S t x - A t x
  have hS_adp : StronglyAdapted ℱ S := fun t ↦ by
    have hmIoc : MeasurableSet[ℱ t] {x : ℝ | 0 < x ∧ x ≤ (t : ℝ)} :=
      ⟨measurableSet_Ioc, fun x y hx hy ↦ by
        simp only [Set.mem_ofPred_eq]
        exact iff_of_false (fun h ↦ hx.not_ge h.2) (fun h ↦ hy.not_ge h.2)⟩
    exact StronglyMeasurable.ite hmIoc stronglyMeasurable_const stronglyMeasurable_const
  have hA_adp : StronglyAdapted ℱ A := fun t ↦
    Measurable.stronglyMeasurable (mα := ℱ t) <| measurable_of_Iic (mδ := ℱ t) fun c ↦
      ⟨(measurable_const.min (measurable_id.max measurable_const)) measurableSet_Iic,
        fun x y hx hy ↦ by
          have hAx : A t x = (t : ℝ) := min_eq_left (hx.le.trans (le_max_left x 0))
          have hAy : A t y = (t : ℝ) := min_eq_left (hy.le.trans (le_max_left y 0))
          simp only [Set.mem_preimage, Set.mem_Iic, hAx, hAy]⟩
  have hS0 : ∀ x, S 0 x = 0 := fun x ↦ ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ (h1.not_ge h2).elim
  have hA0 : ∀ x, A 0 x = 0 := fun x ↦ by simp [A, le_max_right x 0]
  have hS_mono : ∀ x, Monotone (fun t ↦ S t x) := fun x s t hst ↦ by
    dsimp only [S]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, h1.2.trans (NNReal.coe_le_coe.mpr hst)⟩ h2
    · exact zero_le_one
    · exact le_rfl
  have hS_rc : ∀ x t, ContinuousWithinAt (fun s ↦ S s x) (Ici t) t := fun x t ↦ by
    by_cases hx : 0 < x ∧ x ≤ (t : ℝ)
    · refine continuousWithinAt_const.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun s hs ↦ ?_) (ite_eq_left_iff.mpr fun h ↦ (h hx).elim)
      exact ite_eq_left_iff.mpr fun h ↦
        (h ⟨hx.1, hx.2.trans (NNReal.coe_le_coe.mpr hs)⟩).elim
    · by_cases hgt : (t : ℝ) < x
      · have hev : ∀ᶠ s in 𝓝[Ici t] t, s < x.toNNReal :=
          eventually_nhdsWithin_of_eventually_nhds
            (Iio_mem_nhds (Real.lt_toNNReal_iff_coe_lt.mpr hgt))
        refine continuousWithinAt_const.congr_of_eventuallyEq (hev.mono fun s hs ↦ ?_)
          (ite_eq_right_iff.mpr fun h ↦ (hx h).elim)
        exact ite_eq_right_iff.mpr fun ⟨_, h2⟩ ↦
          (hs.not_ge (Real.toNNReal_le_iff_le_coe.mpr h2)).elim
      · refine continuousWithinAt_const.congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦
            (hx ⟨h.1, not_lt.mp hgt⟩).elim)
          (ite_eq_right_iff.mpr fun h ↦ (hx h).elim)
  have hA_mono : ∀ x, Monotone (fun t ↦ A t x) := fun x _ _ hst ↦
    min_le_min_right _ (NNReal.coe_le_coe.mpr hst)
  have hA_cont : ∀ x, Continuous (fun t ↦ A t x) := fun _ ↦
    NNReal.continuous_coe.min continuous_const
  have hS_bd (r : ℝ≥0) (x : ℝ) : ‖S r x‖ ≤ 1 := by
    rw [Real.norm_eq_abs]; dsimp only [S]; split_ifs <;> norm_num
  have hA_bd (r : ℝ≥0) (x : ℝ) : ‖A r x‖ ≤ (r : ℝ) := by
    rw [Real.norm_eq_abs]; dsimp only [A]
    rw [abs_of_nonneg (le_min r.coe_nonneg (le_max_right x 0))]
    exact min_le_left _ _
  have hS_int : Integrable (S 1) P :=
    Integrable.of_bound ((hS_adp 1).mono (ℱ.le 1)).aestronglyMeasurable 1 (.of_forall (hS_bd 1))
  have hA_int : Integrable (A 1) P :=
    Integrable.of_bound ((hA_adp 1).mono (ℱ.le 1)).aestronglyMeasurable (1 : ℝ≥0)
      (.of_forall (hA_bd 1))
  have hV_mart : Martingale V ℱ P := by
    refine ⟨fun t ↦ (hS_adp t).sub (hA_adp t), fun u v huv ↦ ?_⟩
    have hVu_int : Integrable (V u) P :=
      (Integrable.of_bound ((hS_adp u).mono (ℱ.le u)).aestronglyMeasurable 1
        (.of_forall (hS_bd u))).sub
        (Integrable.of_bound ((hA_adp u).mono (ℱ.le u)).aestronglyMeasurable (u : ℝ)
          (.of_forall (hA_bd u)))
    have hVv_int : Integrable (V v) P :=
      (Integrable.of_bound ((hS_adp v).mono (ℱ.le v)).aestronglyMeasurable 1
        (.of_forall (hS_bd v))).sub
        (Integrable.of_bound ((hA_adp v).mono (ℱ.le v)).aestronglyMeasurable (v : ℝ)
          (.of_forall (hA_bd v)))
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le u) hVv_int
      (fun _ _ _ ↦ hVu_int.integrableOn)
      (fun B hB _ ↦ ?_) ((hS_adp u).sub (hA_adp u)).aestronglyMeasurable).symm
    symm
    rw [← sub_eq_zero, ← integral_sub hVv_int.integrableOn hVu_int.integrableOn]
    have hdiff_Iic (x : ℝ) (hx : x ≤ (u : ℝ)) : V v x - V u x = 0 := by
      have hvx : S v x = S u x := by
        dsimp [S]
        have h1 : (0 < x ∧ x ≤ (v : ℝ)) ↔ (0 < x ∧ x ≤ (u : ℝ)) :=
          and_congr_right fun _ ↦ ⟨fun _ ↦ hx, fun h ↦ h.trans (NNReal.coe_le_coe.mpr huv)⟩
        simp [h1]
      have hAx : A v x = A u x := by
        dsimp [A]
        rw [min_eq_right (le_trans (max_le hx u.coe_nonneg) (NNReal.coe_le_coe.mpr huv)),
          min_eq_right (max_le hx u.coe_nonneg)]
      simp [V, hvx, hAx]
    by_cases hex : ∃ x₀ : ℝ, (u : ℝ) < x₀ ∧ x₀ ∈ B
    · obtain ⟨x₀, hx₀, hx₀B⟩ := hex
      have hIoi_sub : Ioi (u : ℝ) ⊆ B := fun x hx ↦ (hB.2 x x₀ hx hx₀).mpr hx₀B
      have hsplit : B = (B ∩ Iic (u : ℝ)) ∪ Ioi (u : ℝ) := by
        ext x; constructor
        · intro hxB
          by_cases hx : x ≤ (u : ℝ)
          · exact Or.inl ⟨hxB, hx⟩
          · exact Or.inr (not_le.mp hx)
        · rintro (⟨hxB, _⟩ | hx)
          · exact hxB
          · exact hIoi_sub hx
      have hdisj : Disjoint (B ∩ Iic (u : ℝ)) (Ioi (u : ℝ)) :=
        Set.disjoint_left.mpr fun (_ : ℝ) (h1 : _ ∈ B ∩ Iic (u : ℝ)) (h2 : _ ∈ Ioi (u : ℝ)) ↦
          h1.2.not_gt h2
      have hdiff_int : Integrable (fun a ↦ V v a - V u a) P := hVv_int.sub hVu_int
      rw [hsplit, setIntegral_union hdisj
        measurableSet_Ioi hdiff_int.integrableOn hdiff_int.integrableOn]
      have h0_left : ∫ x in B ∩ Iic (u : ℝ), (V v x - V u x) ∂P = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hdiff_Iic x hx.2
      rw [h0_left, zero_add, ← integral_indicator measurableSet_Ioi,
        TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
      have h_eq_Ioi : (fun x : ℝ ↦ (1 * Real.exp (-(1 * x))) •
          (Ioi (u : ℝ)).indicator (fun x ↦ V v x - V u x) x) =
          fun x ↦ (Ioc (u : ℝ) (v : ℝ)).indicator (fun x ↦ Real.exp (-x) * (1 - (x - u))) x +
            (Ioi (v : ℝ)).indicator (fun x ↦ -(v - u : ℝ) * Real.exp (-x)) x := by
        ext x
        simp only [one_mul, smul_eq_mul]
        by_cases hxu : (u : ℝ) < x
        · have hx0 : 0 ≤ x := u.coe_nonneg.trans hxu.le
          have hAu : A u x = (u : ℝ) := min_eq_left (hxu.le.trans (le_max_left x 0))
          by_cases hxv : x ≤ (v : ℝ)
          · have hSv : S v x = 1 :=
              ite_eq_left_iff.mpr fun h ↦ (h ⟨u.coe_nonneg.trans_lt hxu, hxv⟩).elim
            have hSu : S u x = 0 := ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ (hxu.not_ge h).elim
            have hAv : A v x = x :=
              (min_eq_right (max_le hxv (hx0.trans hxv))).trans (max_eq_left hx0)
            rw [Set.indicator_of_mem (show x ∈ Ioi (u : ℝ) from hxu),
              Set.indicator_of_mem (show x ∈ Ioc (u : ℝ) (v : ℝ) from ⟨hxu, hxv⟩),
              Set.indicator_of_notMem (Set.mem_Ioi.not.mpr (not_lt.mpr hxv)), add_zero]
            simp only [V, hSv, hSu, hAv, hAu]
            ring
          · have hxv_gt : (v : ℝ) < x := not_le.mp hxv
            have hSv : S v x = 0 := ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ (hxv_gt.not_ge h).elim
            have hSu : S u x = 0 := ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ (hxu.not_ge h).elim
            have hAv : A v x = (v : ℝ) := min_eq_left (hxv_gt.le.trans (le_max_left x 0))
            rw [Set.indicator_of_mem (show x ∈ Ioi (u : ℝ) from hxu),
              Set.indicator_of_notMem (fun h : x ∈ Ioc (u : ℝ) (v : ℝ) ↦ hxv_gt.not_ge h.2),
              Set.indicator_of_mem (show x ∈ Ioi (v : ℝ) from hxv_gt), zero_add]
            simp only [V, hSv, hSu, hAv, hAu]
            ring
        · have hnot0 : x ∉ Ioi (u : ℝ) := hxu
          have hnot1 : x ∉ Ioc (u : ℝ) (v : ℝ) := fun h ↦ hxu h.1
          have hnot2 : x ∉ Ioi (v : ℝ) := fun h ↦ hxu ((NNReal.coe_le_coe.mpr huv).trans_lt h)
          simp [Set.indicator_of_notMem hnot0, Set.indicator_of_notMem hnot1,
            Set.indicator_of_notMem hnot2]
      rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ congrFun h_eq_Ioi x)]
      have hint1 : IntegrableOn
          (fun x ↦ (Ioc (u : ℝ) (v : ℝ)).indicator (fun x ↦ Real.exp (-x) * (1 - (x - u))) x)
          (Ioi 0) :=
        ((integrable_indicator_iff measurableSet_Ioc).mpr
          ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self)).integrableOn
      have hint2 : IntegrableOn
          (fun x ↦ (Ioi (v : ℝ)).indicator (fun x ↦ -(v - u : ℝ) * Real.exp (-x)) x)
          (Ioi 0) := by
        have hconst_int : Integrable
            (fun x : ℝ ↦ (Ioi (v : ℝ)).indicator (fun _ ↦ -(v - u : ℝ)) x) P :=
          (integrable_const _).indicator measurableSet_Ioi
        rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi one_pos] at hconst_int
        refine hconst_int.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
        by_cases hx : x ∈ Ioi (v : ℝ)
        · simp [Set.indicator_of_mem hx, mul_comm]
        · simp [Set.indicator_of_notMem hx]
      have h_inter_Ioc : Ioi (0 : ℝ) ∩ Ioc (u : ℝ) (v : ℝ) = Ioc (u : ℝ) (v : ℝ) :=
        Set.inter_eq_right.mpr fun _ hx ↦ u.coe_nonneg.trans_lt hx.1
      rw [integral_add hint1 hint2,
        setIntegral_indicator measurableSet_Ioc, h_inter_Ioc,
        setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi,
        max_eq_right (NNReal.coe_nonneg v)]
      have hval1 : (∫ x in Ioc (u : ℝ) (v : ℝ), Real.exp (-x) * (1 - (x - u))) =
          ((v : ℝ) - u) * Real.exp (-(v : ℝ)) := by
        rw [← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr huv)]
        let F : ℝ → ℝ := fun x ↦ (x - u) * Real.exp (-x)
        have hderiv : ∀ x ∈ Set.uIcc (u : ℝ) (v : ℝ),
            HasDerivAt F (Real.exp (-x) * (1 - (x - u))) x := fun x _ ↦ by
          have hd1 : HasDerivAt (fun x : ℝ ↦ x - (u : ℝ)) 1 x := (hasDerivAt_id x).sub_const _
          have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-x) * -1) x :=
            (hasDerivAt_neg x).exp
          convert hd1.mul hd2 using 1
          ring
        have hintF : IntervalIntegrable (fun x ↦ Real.exp (-x) * (1 - (x - u))) volume
            (u : ℝ) (v : ℝ) :=
          (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x) * (1 - (x - u))).intervalIntegrable
            _ _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintF]
        simp [F]
      have hval2 : (∫ x in Ioi (v : ℝ), -(v - u : ℝ) * Real.exp (-x)) =
          -((v : ℝ) - u) * Real.exp (-(v : ℝ)) := by
        have hP_Ioi : (∫ x in Ioi (v : ℝ), -(v - u : ℝ) ∂P) =
            -((v : ℝ) - u) * Real.exp (-(v : ℝ)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real,
            TauCeti.Probability.measure_Ioi_expMeasure one_pos,
            ite_eq_left_iff.mpr (fun h ↦ (h v.coe_nonneg).elim), one_mul,
            ENNReal.toReal_ofReal (Real.exp_pos _).le]
          ring
        rw [← integral_indicator measurableSet_Ioi,
          TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos] at hP_Ioi
        have heq2 : (fun x ↦ (1 * Real.exp (-(1 * x))) •
            (Ioi (v : ℝ)).indicator (fun _ ↦ -((v : ℝ) - u)) x) =
            (Ioi (v : ℝ)).indicator (fun x ↦ -((v : ℝ) - u) * Real.exp (-x)) := by
          ext x
          by_cases hx : x ∈ Ioi (v : ℝ) <;> simp [hx, mul_comm]
        rw [heq2, setIntegral_indicator measurableSet_Ioi,
          Set.Ioi_inter_Ioi, max_eq_right v.coe_nonneg] at hP_Ioi
        exact hP_Ioi
      rw [hval1, hval2]
      ring
    · push Not at hex
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hxB ↦
        hdiff_Iic x (not_lt.mp fun hlt ↦ hex x hlt hxB)
  have hne : V 1 0 ≠ V 1 2 := by
    have hv0 : V 1 0 = 0 := by simp [V, S, A]
    have hv2 : V 1 2 = -1 := by simp [V, S, A]
    rw [hv0, hv2]; norm_num
  have : IsProbabilityMeasure P := hPprob
  have hnflvr := satisfiesBVNFLVR_of_martingale_sub_continuous (P := P) (Q := P)
    Measure.AbsolutelyContinuous.rfl Measure.AbsolutelyContinuous.rfl
    hS_adp hA_adp hS0 hA0 hS_mono hS_rc hA_mono hA_cont hS_int hA_int hV_mart
  exact ⟨ℱ, P, V, hPprob, hne, hnflvr, hnflvr.satisfiesBVNoArbitrage⟩

/-- **Sharpness counterexample (martingale property)**: dropping the martingale property allows a
deterministic upward BV drift `V t b = t` on `Bool` under the fair Bernoulli measure `P` to violate
`SatisfiesBVNoArbitrage` and `SatisfiesBVNFLVR`. -/
theorem exists_not_satisfiesBVNoArbitrage_drift :
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool)) (P : Measure Bool)
      (V : ℝ≥0 → Bool → ℝ),
      IsProbabilityMeasure P ∧ StronglyAdapted ℱ V ∧
        (∀ b, V 0 b = 0) ∧ (∀ b, Monotone (fun t ↦ V t b)) ∧
        (∀ b, Continuous (fun t ↦ V t b)) ∧
        ¬ SatisfiesBVNoArbitrage ℱ P V 1 ∧ ¬ SatisfiesBVNFLVR ℱ P V 1 := by
  let P : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  have : IsProbabilityMeasure P := inferInstance
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) :=
    Filtration.const ℝ≥0 (inferInstance : MeasurableSpace Bool) le_rfl
  let V : ℝ≥0 → Bool → ℝ := fun t _ ↦ (t : ℝ)
  have hV_cont_nn (b : Bool) (t : ℝ≥0) : ContinuousOn (fun s ↦ V s b) (Icc 0 t) :=
    NNReal.continuous_coe.continuousOn
  have hV_bv_nn (b : Bool) (t : ℝ≥0) : BoundedVariationOn (fun s ↦ V s b) (Icc 0 t) :=
    MonotoneOn.boundedVariationOn (C := (t : ℝ))
      (fun _ _ _ _ hle ↦ NNReal.coe_le_coe.mpr hle)
      fun s hs ↦ by
        dsimp only [V]
        rw [abs_of_nonneg s.coe_nonneg]
        exact NNReal.coe_le_coe.mpr hs.2
  have hnoNA : ¬ SatisfiesBVNoArbitrage ℱ P V 1 := by
    intro hna
    let H : ℝ≥0 → Bool → ℝ := fun _ _ ↦ 1
    have hadm : IsAdmissibleBVStrategy ℱ P V 1 0 H := by
      refine ⟨le_rfl, stronglyMeasurable_const, ?_, fun t _ ↦ .of_forall fun b ↦ ?_⟩
      · refine .of_forall fun _ ↦ ⟨monotone_boundedVariationOn_Icc (fun s ↦ (s : ℝ))
          (fun _ _ h ↦ NNReal.coe_le_coe.mpr h) 1, ?_⟩
        exact IntegrableOn.of_bound (measure_lt_top _ _) aestronglyMeasurable_const 1
          (.of_forall fun _ ↦ by simp [H])
      · dsimp only [H]
        rw [stieltjesProcessIntegral_const_left 1 (hV_cont_nn b t) (hV_bv_nn b t)]
        simp [V]
    have hcone : (fun _ : Bool ↦ (1 : ℝ)) ∈ admissibleTerminalCone ℱ P V 1 := by
      refine ⟨0, H, hadm, funext fun b ↦ ?_⟩
      dsimp only [H]
      rw [stieltjesProcessIntegral_const_left 1 (hV_cont_nn b 1) (hV_bv_nn b 1)]
      simp [V]
    have hpay : (fun _ : Bool ↦ (1 : ℝ)) ∈ dominatedBoundedPayoffs ℱ P V 1 :=
      ⟨aestronglyMeasurable_const, by
        rw [eLpNorm_exponent_top aestronglyMeasurable_const]
        exact (eLpNormEssSup_le_of_ae_bound (C := 1) (.of_forall fun _ ↦ by norm_num)).trans_lt
          (by simp),
        _, hcone, .of_forall fun _ ↦ le_rfl⟩
    have hzero := hna _ hpay (.of_forall fun _ ↦ zero_le_one)
    have h1 : P {b : Bool | (1 : ℝ) ≠ 0} = 0 := ae_iff.mp hzero
    have hUniv : {b : Bool | (1 : ℝ) ≠ 0} = univ := by ext; simp
    rw [hUniv, measure_univ] at h1
    exact one_ne_zero h1
  exact ⟨ℱ, P, V, inferInstance, fun _ ↦ stronglyMeasurable_const, fun _ ↦ rfl,
    fun _ _ _ h ↦ NNReal.coe_le_coe.mpr h, fun _ ↦ NNReal.continuous_coe, hnoNA,
    fun hfl ↦ hnoNA hfl.satisfiesBVNoArbitrage⟩

/-- **Sharpness counterexample (`P ≪ Q`)**: dropping `P ≪ Q` (while keeping `Q ≪ P` and all
martingale/regularity hypotheses) allows an arbitrage on `Bool` (`P = (1/2) δ_true + (1/2) δ_false`,
`Q = δ_true`, `V t b = if b then 0 else t`). -/
theorem exists_not_satisfiesBVNoArbitrage_not_ac :
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool)) (P Q : Measure Bool)
      (S A : ℝ≥0 → Bool → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ Q ≪ P ∧ ¬ P ≪ Q ∧
        StronglyAdapted ℱ S ∧ StronglyAdapted ℱ A ∧
        (∀ b, S 0 b = 0) ∧ (∀ b, A 0 b = 0) ∧
        (∀ b, Monotone (fun t ↦ S t b)) ∧
        (∀ b t, ContinuousWithinAt (fun s ↦ S s b) (Ici t) t) ∧
        (∀ b, Monotone (fun t ↦ A t b)) ∧ (∀ b, Continuous (fun t ↦ A t b)) ∧
        Integrable (S 1) Q ∧ Integrable (A 1) Q ∧
        Martingale (fun t b ↦ S t b - A t b) ℱ Q ∧
        ¬ SatisfiesBVNoArbitrage ℱ P (fun t b ↦ S t b - A t b) 1 ∧
        ¬ SatisfiesBVNFLVR ℱ P (fun t b ↦ S t b - A t b) 1 := by
  let P : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let Q : Measure Bool := Measure.dirac true
  have : IsProbabilityMeasure P := inferInstance
  have : IsProbabilityMeasure Q := inferInstance
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) :=
    Filtration.const ℝ≥0 (inferInstance : MeasurableSpace Bool) le_rfl
  let S : ℝ≥0 → Bool → ℝ := fun t b ↦ if b then 0 else (t : ℝ)
  let A : ℝ≥0 → Bool → ℝ := fun _ _ ↦ 0
  have hadp_bool (f : ℝ≥0 → Bool → ℝ) : StronglyAdapted ℱ f := fun t ↦ by
    rw [Filtration.const_apply]; exact Measurable.of_discrete.stronglyMeasurable
  have hQP : Q ≪ P := by
    intro s hs
    have htrue_ne : P {true} ≠ 0 := by
      simp [P, bernoulliMeasure, ← NNReal.coe_inj]
    have hnot : true ∉ s := fun ht ↦ htrue_ne <|
      le_bot_iff.mp ((measure_mono (Set.singleton_subset_iff.mpr ht)).trans hs.le)
    simp [Q, hnot]
  have hnotPQ : ¬ P ≪ Q := by
    intro h
    have hPf_ne : P {false} ≠ 0 := by
      simp [P, bernoulliMeasure, ← NNReal.coe_inj]; norm_num
    exact hPf_ne (h (by simp [Q]))
  have hmart : Martingale (fun t b ↦ S t b - A t b) ℱ Q := by
    refine ⟨hadp_bool _, fun u v _ ↦ ?_⟩
    have hQ0 (t : ℝ≥0) : (fun b ↦ S t b - A t b) =ᵐ[Q] 0 := by
      simp [Q, EventuallyEq, S, A]
    exact (condExp_congr_ae (hQ0 v)).trans ((EventuallyEq.of_eq condExp_zero).trans (hQ0 u).symm)
  have hnoNA : ¬ SatisfiesBVNoArbitrage ℱ P (fun t b ↦ S t b - A t b) 1 := by
    intro hna
    let V : ℝ≥0 → Bool → ℝ := fun t b ↦ S t b - A t b
    let H : ℝ≥0 → Bool → ℝ := fun _ _ ↦ 1
    have hV_bv (b : Bool) (t : ℝ≥0) :
        BoundedVariationOn (fun r : ℝ ↦ V r.toNNReal b) (Icc 0 (t : ℝ)) := by
      cases b
      · refine (monotone_boundedVariationOn_Icc (fun s ↦ (s : ℝ))
          (fun _ _ h ↦ NNReal.coe_le_coe.mpr h) t).congr fun r _ ↦ ?_
        simp [V, S, A]
      · refine (monotone_boundedVariationOn_Icc (fun _ ↦ (0 : ℝ))
          (fun _ _ _ ↦ le_rfl) t).congr fun r _ ↦ ?_
        simp [V, S, A]
    have hV_cont (b : Bool) (t : ℝ≥0) :
        ContinuousOn (fun s ↦ V s b) (Icc 0 t) := by
      cases b
      · exact (NNReal.continuous_coe.congr fun s ↦ by simp [V, S, A]).continuousOn
      · exact ((continuous_const (y := (0 : ℝ))).congr fun s ↦ by simp [V, S, A]).continuousOn
    have hV_bv_nn (b : Bool) (t : ℝ≥0) :
        BoundedVariationOn (fun s ↦ V s b) (Icc 0 t) := by
      cases b
      · have hmono : MonotoneOn (fun s : ℝ≥0 ↦ V s false) (Icc 0 t) :=
          fun _ _ _ _ hle ↦ by simp [V, S, A, NNReal.coe_le_coe.mpr hle]
        exact hmono.boundedVariationOn (C := (t : ℝ)) fun s hs ↦ by
          simp [V, S, A, abs_of_nonneg s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2]
      · exact (MonotoneOn.boundedVariationOn (C := 0)
          (fun _ _ _ _ _ ↦ by simp [V, S, A]) fun _ _ ↦ by simp [V, S, A])
    have hadm : IsAdmissibleBVStrategy ℱ P V 1 0 H := by
      refine ⟨le_rfl, stronglyMeasurable_const, ?_, fun t _ ↦ .of_forall fun b ↦ ?_⟩
      · refine .of_forall fun b ↦ ⟨hV_bv b 1, ?_⟩
        exact IntegrableOn.of_bound (measure_lt_top _ _) aestronglyMeasurable_const 1
          (.of_forall fun _ ↦ by simp [H])
      · dsimp only [H]
        rw [stieltjesProcessIntegral_const_left 1 (hV_cont b t) (hV_bv_nn b t)]
        cases b <;> simp [V, S, A]
    let g : Bool → ℝ := fun b ↦ stieltjesProcessIntegral H V 1 b
    have hg_eq (b : Bool) : g b = if b then 0 else 1 := by
      dsimp only [g, H]
      rw [stieltjesProcessIntegral_const_left 1 (hV_cont b 1) (hV_bv_nn b 1)]
      cases b <;> simp [V, S, A]
    have hcone : g ∈ admissibleTerminalCone ℱ P V 1 := ⟨0, H, hadm, rfl⟩
    have hpay : g ∈ dominatedBoundedPayoffs ℱ P V 1 :=
      ⟨Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable, by
        rw [eLpNorm_exponent_top Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable]
        exact (eLpNormEssSup_le_of_ae_bound (C := 1) (.of_forall fun b ↦ by
          rw [hg_eq b]; cases b <;> norm_num)).trans_lt (by simp),
        _, hcone, .of_forall fun _ ↦ le_rfl⟩
    have hzero := hna g hpay (.of_forall fun b ↦ by rw [hg_eq b]; cases b <;> norm_num)
    have hPf_ne : P {false} ≠ 0 := by
      simp [P, bernoulliMeasure, ← NNReal.coe_inj]; norm_num
    exact hPf_ne <| measure_mono_null (fun b hb ↦ by
      rw [Set.mem_singleton_iff.mp hb, Set.mem_ofPred_eq, hg_eq false]
      norm_num) (ae_iff.mp hzero)
  exact ⟨ℱ, P, Q, S, A, inferInstance, inferInstance, hQP, hnotPQ,
    hadp_bool S, hadp_bool A,
    fun b ↦ by cases b <;> simp [S], fun _ ↦ rfl,
    fun b _ _ h ↦ by cases b <;> simp [S, NNReal.coe_le_coe.mpr h],
    fun b _ ↦ by
      cases b
      · exact NNReal.continuous_coe.continuousAt.continuousWithinAt
      · exact continuousWithinAt_const,
    fun _ _ _ _ ↦ le_rfl, fun _ ↦ continuous_const, Integrable.of_finite, Integrable.of_finite,
    hmart, hnoNA, fun hfl ↦ hnoNA hfl.satisfiesBVNoArbitrage⟩

end Witnesses

end ProbabilityTheory
