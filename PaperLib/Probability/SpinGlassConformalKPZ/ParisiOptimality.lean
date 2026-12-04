module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiGradSq

import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section PushforwardTests

private lemma parisiCDF_map_eq (ζ₁ ζ : ParisiMeasure)
    {T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1} (hT : Measurable T)
    (hcoe : (ζ₁ : Measure (Set.Icc (0 : ℝ) 1)) = (ζ : Measure (Set.Icc (0 : ℝ) 1)).map T)
    (q : ℝ) :
    parisiCDF ζ₁ q =
      (ζ : Measure (Set.Icc (0 : ℝ) 1)).real {x : Set.Icc (0 : ℝ) 1 | (T x : ℝ) ≤ q} := by
  have hm : MeasurableSet {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ q} :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  rw [parisiCDF_def, hcoe, Measure.real, Measure.map_apply hT hm]
  rfl

private lemma integral_Icc_lt_zero_of_nonpos_negOn {f : ℝ → ℝ} {a c η : ℝ}
    (ha : 0 ≤ a) (hac : a < c) (hc : c ≤ 1) (hη : 0 < η)
    (hf_int : IntegrableOn f (Set.Icc (0 : ℝ) 1))
    (hf_nonpos : ∀ q ∈ Set.Icc (0 : ℝ) 1, f q ≤ 0)
    (hf_neg : ∀ q ∈ Set.Icc a c, f q ≤ -η) :
    ∫ q in Set.Icc (0 : ℝ) 1, f q < 0 := by
  have hsub : Set.Icc a c ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha hc
  have h1 : IntegrableOn f (Set.Icc a c) := hf_int.mono_set hsub
  have h2 : IntegrableOn f (Set.Icc (0 : ℝ) 1 \ Set.Icc a c) := hf_int.mono_set Set.sdiff_subset
  have hunion : Set.Icc a c ∪ (Set.Icc (0 : ℝ) 1 \ Set.Icc a c) = Set.Icc (0 : ℝ) 1 :=
    Set.union_sdiff_cancel hsub
  rw [← hunion, setIntegral_union disjoint_sdiff_self_right
    (measurableSet_Icc.diff measurableSet_Icc) h1 h2]
  have hle1 : ∫ q in Set.Icc a c, f q ≤ -η * (c - a) := by
    have hi : IntegrableOn (fun _ : ℝ ↦ -η) (Set.Icc a c) :=
      integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
    calc ∫ q in Set.Icc a c, f q ≤ ∫ _ in Set.Icc a c, -η :=
          setIntegral_mono_on h1 hi measurableSet_Icc hf_neg
      _ = -η * (c - a) := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hac.le), smul_eq_mul]; ring
  have hle2 : ∫ q in Set.Icc (0 : ℝ) 1 \ Set.Icc a c, f q ≤ 0 :=
    setIntegral_nonpos (measurableSet_Icc.diff measurableSet_Icc) fun q hq ↦ hf_nonpos q hq.1
  have hneg : -η * (c - a) < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hη) (sub_pos.mpr hac)
  linarith

private lemma measure_Ioc_eq_zero_of_u_lt {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (hpos : 0 < pSpinCovSeries β 1) (ζ₀ : ParisiMeasure) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_bd : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hel : ∀ ζ₁ : ParisiMeasure, 0 ≤ ∫ q in Set.Icc (0 : ℝ) 1,
      pSpinCovSecondDeriv β q * (u q - q) * (parisiCDF ζ₁ q - parisiCDF ζ₀ q))
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b ≤ 1)
    (hlt : ∀ t ∈ Set.Icc a b, u t < t) :
    (ζ₀ : Measure (Set.Icc (0 : ℝ) 1))
      {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ Set.Ioc a b} = 0 := by
  let μ := (ζ₀ : Measure (Set.Icc (0 : ℝ) 1))
  by_contra hne
  have hmu_pos : 0 < μ {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ Set.Ioc a b} :=
    pos_iff_ne_zero.mpr hne
  have hunion : {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ Set.Ioc a b} =
      ⋃ k : ℕ, {x : Set.Icc (0 : ℝ) 1 |
        (x : ℝ) ∈ Set.Ioc (a + (b - a) / ((k : ℝ) + 2)) b} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · rintro ⟨hax, hxb⟩
      obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / ((x : ℝ) - a))
      refine ⟨k, ?_, hxb⟩
      have hsub : 0 < (x : ℝ) - a := sub_pos.mpr hax
      have hdiv : (b - a) / ((k : ℝ) + 2) < (x : ℝ) - a := by
        rw [div_lt_iff₀ (by positivity)]
        have hk1 : (b - a) / ((x : ℝ) - a) < (k : ℝ) + 2 := hk.trans (by linarith)
        rw [div_lt_iff₀ hsub] at hk1; linarith
      linarith
    · rintro ⟨k, hkx, hxb⟩
      exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hkx, hxb⟩
  have hex : ∃ k : ℕ, μ {x : Set.Icc (0 : ℝ) 1 |
      (x : ℝ) ∈ Set.Ioc (a + (b - a) / ((k : ℝ) + 2)) b} ≠ 0 := by
    by_contra hnull; push Not at hnull
    have : μ {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ Set.Ioc a b} = 0 := by
      rw [hunion]; exact measure_iUnion_null hnull
    exact hne this
  obtain ⟨k, hk_ne⟩ := hex
  let c : ℝ := a + (b - a) / ((k : ℝ) + 2)
  have hac : a < c := by dsimp only [c]; linarith [show 0 < (b - a) / ((k : ℝ) + 2) by positivity]
  have hcb : c < b := by
    dsimp only [c]
    have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv : (b - a) / ((k : ℝ) + 2) < b - a := div_lt_self (sub_pos.mpr hab) hk2
    linarith
  let m₀ : ℝ := μ.real {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ Set.Ioc c b}
  have hm₀_pos : 0 < m₀ := by
    dsimp only [m₀, Measure.real]
    exact ENNReal.toReal_pos hk_ne (measure_ne_top μ _)
  let aPt : Set.Icc (0 : ℝ) 1 := ⟨a, ha0.le, (hab.trans_le hb1).le⟩
  let T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    fun x ↦ if a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b then aPt else x
  have hT_meas : Measurable T := Measurable.ite
    (((isClosed_le continuous_const continuous_subtype_val).measurableSet).inter
      ((isClosed_le continuous_subtype_val continuous_const).measurableSet))
    measurable_const measurable_id
  let ζ₁ : ParisiMeasure := ⟨(ζ₀ : Measure (Set.Icc (0 : ℝ) 1)).map T,
    ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  have hcdf_eq : ∀ q : ℝ, (q < a → parisiCDF ζ₁ q - parisiCDF ζ₀ q = 0) ∧
      (b ≤ q → parisiCDF ζ₁ q - parisiCDF ζ₀ q = 0) ∧
      (a ≤ q → q < b → parisiCDF ζ₁ q - parisiCDF ζ₀ q =
        μ.real {x : Set.Icc (0 : ℝ) 1 | q < (x : ℝ) ∧ (x : ℝ) ≤ b}) := by
    intro q
    rw [parisiCDF_map_eq ζ₁ ζ₀ hT_meas rfl q, parisiCDF_def]
    refine ⟨fun hqa ↦ ?_, fun hbq ↦ ?_, fun haq hqb ↦ ?_⟩
    · have hset : {x : Set.Icc (0 : ℝ) 1 | (T x : ℝ) ≤ q} =
          {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ q} := by
        ext x; dsimp only [Set.mem_ofPred_eq, T]; split_ifs with hx
        · exact iff_of_false (not_le_of_gt hqa) (not_le_of_gt (lt_of_lt_of_le hqa hx.1))
        · rfl
      rw [hset, sub_self]
    · have hset : {x : Set.Icc (0 : ℝ) 1 | (T x : ℝ) ≤ q} =
          {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ q} := by
        ext x; dsimp only [Set.mem_ofPred_eq, T]; split_ifs with hx
        · exact iff_of_true (hab.le.trans hbq) (hx.2.trans hbq)
        · rfl
      rw [hset, sub_self]
    · have hset : {x : Set.Icc (0 : ℝ) 1 | (T x : ℝ) ≤ q} =
          {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ b} := by
        ext x; dsimp only [Set.mem_ofPred_eq, T]; split_ifs with hx
        · exact iff_of_true haq hx.2
        · constructor
          · intro hxq; exact hxq.trans hqb.le
          · intro hxb; by_contra hnot
            exact hx ⟨le_of_not_gt fun hlt_a ↦ hnot (hlt_a.le.trans haq), hxb⟩
      rw [hset]
      have hsub : {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ q} ⊆
          {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ b} := fun _ hx ↦ le_trans hx hqb.le
      have hmS : MeasurableSet {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ q} :=
        (isClosed_le continuous_subtype_val continuous_const).measurableSet
      have hmB : MeasurableSet {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ b} :=
        (isClosed_le continuous_subtype_val continuous_const).measurableSet
      rw [← measureReal_sdiff hsub hmS (measure_ne_top μ _)]
      congr 1; ext x; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨lt_of_not_ge h.2, h.1⟩, fun h ↦ ⟨h.2, not_le_of_gt h.1⟩⟩
  let w : ℝ → ℝ := fun q ↦ pSpinCovSecondDeriv β q * (u q - q)
  have hw_cont : ContinuousOn w (Set.Icc 0 1) :=
    ((continuousOn_pSpinCovSecondDeriv hβ).mono (Set.Icc_subset_Icc (by norm_num) le_rfl)).mul
      (hu_cont.sub continuous_id).continuousOn
  have hw_neg_on : ∀ q ∈ Set.Icc a b, w q < 0 := fun q hq ↦
    mul_neg_of_pos_of_neg
      (pSpinCovSecondDeriv_pos_of_covSeries_pos hβ hpos (ha0.trans_le hq.1) (hq.2.trans hb1))
      (sub_neg.mpr (hlt q hq))
  obtain ⟨q₀, hq₀_mem, hq₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hac.le⟩
    (hw_cont.mono (Set.Icc_subset_Icc ha0.le (hcb.le.trans hb1)))
  let η : ℝ := -(w q₀)
  have hη_pos : 0 < η := neg_pos.mpr (hw_neg_on q₀ ⟨hq₀_mem.1, hq₀_mem.2.trans hcb.le⟩)
  let F : ℝ → ℝ := fun q ↦ w q * (parisiCDF ζ₁ q - parisiCDF ζ₀ q)
  have hF_nonpos : ∀ q ∈ Set.Icc (0 : ℝ) 1, F q ≤ 0 := fun q _ ↦ by
    dsimp only [F]
    by_cases hqa : q < a
    · rw [(hcdf_eq q).1 hqa, mul_zero]
    · by_cases hqb : b ≤ q
      · rw [(hcdf_eq q).2.1 hqb, mul_zero]
      · push Not at hqa hqb
        rw [(hcdf_eq q).2.2 hqa hqb]
        exact mul_nonpos_of_nonpos_of_nonneg (hw_neg_on q ⟨hqa, hqb.le⟩).le measureReal_nonneg
  have hF_neg : ∀ q ∈ Set.Icc a c, F q ≤ -(η * m₀) := fun q hq ↦ by
    have hqb : q < b := hq.2.trans_lt hcb
    dsimp only [F]
    rw [(hcdf_eq q).2.2 hq.1 hqb]
    have hw_le : w q ≤ -η := by dsimp only [η]; rw [neg_neg]; exact hq₀_max hq
    have hm_ge : m₀ ≤
        μ.real {x : Set.Icc (0 : ℝ) 1 | q < (x : ℝ) ∧ (x : ℝ) ≤ b} := by
      refine measureReal_mono (fun x hx ↦ ⟨hq.2.trans_lt hx.1, hx.2⟩) (measure_ne_top μ _)
    have h1 : w q * μ.real {x : Set.Icc (0 : ℝ) 1 | q < (x : ℝ) ∧ (x : ℝ) ≤ b} ≤
        (-η) * μ.real {x : Set.Icc (0 : ℝ) 1 | q < (x : ℝ) ∧ (x : ℝ) ≤ b} :=
      mul_le_mul_of_nonneg_right hw_le measureReal_nonneg
    have h2 : (-η) * μ.real {x : Set.Icc (0 : ℝ) 1 | q < (x : ℝ) ∧ (x : ℝ) ≤ b} ≤
        (-η) * m₀ := mul_le_mul_of_nonpos_left hm_ge (neg_nonpos.mpr hη_pos.le)
    linarith
  have hF_int : IntegrableOn F (Set.Icc (0 : ℝ) 1) := by
    refine IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      ((hw_cont.aestronglyMeasurable measurableSet_Icc).mul
        (((parisiCDF_monoGen ζ₁).measurable.sub
          (parisiCDF_monoGen ζ₀).measurable).aestronglyMeasurable.restrict))
      (2 * pSpinCovSecondDeriv β 1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    have h2le : pSpinCovSecondDeriv β q ≤ pSpinCovSecondDeriv β 1 := by
      rw [pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def]
      exact (hβ.summable_covSecondDeriv (abs_le.mpr ⟨by linarith [hq.1], hq.2⟩)).tsum_le_tsum
        (fun m ↦ mul_le_mul_of_nonneg_left
          ((pow_le_one₀ hq.1 hq.2).trans_eq (one_pow m).symm) (by positivity))
        (hβ.summable_covSecondDeriv (by norm_num))
    have huq : |u q - q| ≤ 2 := (abs_sub _ _).trans (by
      rw [abs_of_nonneg (hu_bd q).1, abs_of_nonneg hq.1]; linarith [(hu_bd q).2, hq.2])
    have hdF : |parisiCDF ζ₁ q - parisiCDF ζ₀ q| ≤ 1 := abs_le.mpr
      ⟨by linarith [parisiCDF_nonnegGen ζ₁ q, parisiCDF_le_oneGen ζ₀ q],
       by linarith [parisiCDF_le_oneGen ζ₁ q, parisiCDF_nonnegGen ζ₀ q]⟩
    rw [Real.norm_eq_abs, show F q = pSpinCovSecondDeriv β q * (u q - q) *
        (parisiCDF ζ₁ q - parisiCDF ζ₀ q) from rfl, abs_mul, abs_mul,
      abs_of_nonneg (pSpinCovSecondDeriv_nonneg hq.1)]
    calc pSpinCovSecondDeriv β q * |u q - q| * |parisiCDF ζ₁ q - parisiCDF ζ₀ q|
        ≤ pSpinCovSecondDeriv β 1 * 2 * 1 := mul_le_mul (mul_le_mul h2le huq (abs_nonneg _)
          (pSpinCovSecondDeriv_nonneg zero_le_one)) hdF (abs_nonneg _)
          (by have := pSpinCovSecondDeriv_nonneg (β := β) zero_le_one; positivity)
      _ = 2 * pSpinCovSecondDeriv β 1 := by ring
  have hlt_zero := integral_Icc_lt_zero_of_nonpos_negOn ha0.le hac (hcb.le.trans hb1)
    (mul_pos hη_pos hm₀_pos) hF_int hF_nonpos hF_neg
  linarith [hel ζ₁]

private lemma measure_Ico_eq_zero_of_lt_u {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (hpos : 0 < pSpinCovSeries β 1) (ζ₀ : ParisiMeasure) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_bd : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hel : ∀ ζ₁ : ParisiMeasure, 0 ≤ ∫ q in Set.Icc (0 : ℝ) 1,
      pSpinCovSecondDeriv β q * (u q - q) * (parisiCDF ζ₁ q - parisiCDF ζ₀ q))
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b ≤ 1)
    (hlt : ∀ t ∈ Set.Icc a b, t < u t) :
    (ζ₀ : Measure (Set.Icc (0 : ℝ) 1))
      {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ Set.Ico a b} = 0 := by
  let μ := (ζ₀ : Measure (Set.Icc (0 : ℝ) 1))
  by_contra hne
  have hunion : {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ Set.Ico a b} =
      ⋃ k : ℕ, {x : Set.Icc (0 : ℝ) 1 |
        (x : ℝ) ∈ Set.Icc a (b - (b - a) / ((k : ℝ) + 2))} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ico, Set.mem_Icc]
    constructor
    · rintro ⟨hax, hxb⟩
      obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / (b - (x : ℝ)))
      refine ⟨k, hax, ?_⟩
      have hsub : 0 < b - (x : ℝ) := sub_pos.mpr hxb
      have hdiv : (b - a) / ((k : ℝ) + 2) < b - (x : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]
        have hk1 : (b - a) / (b - (x : ℝ)) < (k : ℝ) + 2 := hk.trans (by linarith)
        rw [div_lt_iff₀ hsub] at hk1; linarith
      linarith
    · rintro ⟨k, hax, hxk⟩
      exact ⟨hax, lt_of_le_of_lt hxk (sub_lt_self b (by positivity))⟩
  have hex : ∃ k : ℕ, μ {x : Set.Icc (0 : ℝ) 1 |
      (x : ℝ) ∈ Set.Icc a (b - (b - a) / ((k : ℝ) + 2))} ≠ 0 := by
    by_contra hnull; push Not at hnull
    have : μ {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ Set.Ico a b} = 0 := by
      rw [hunion]; exact measure_iUnion_null hnull
    exact hne this
  obtain ⟨k, hk_ne⟩ := hex
  let c : ℝ := b - (b - a) / ((k : ℝ) + 2)
  have hac : a < c := by
    dsimp only [c]
    have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv : (b - a) / ((k : ℝ) + 2) < b - a := div_lt_self (sub_pos.mpr hab) hk2
    linarith
  have hcb : c < b := by dsimp only [c]; linarith [show 0 < (b - a) / ((k : ℝ) + 2) by positivity]
  let m₀ : ℝ := μ.real {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ Set.Icc a c}
  have hm₀_pos : 0 < m₀ := by
    dsimp only [m₀, Measure.real]
    exact ENNReal.toReal_pos hk_ne (measure_ne_top μ _)
  let bPt : Set.Icc (0 : ℝ) 1 := ⟨b, (ha0.trans hab).le, hb1⟩
  let T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    fun x ↦ if a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b then bPt else x
  have hT_meas : Measurable T := Measurable.ite
    (((isClosed_le continuous_const continuous_subtype_val).measurableSet).inter
      ((isClosed_le continuous_subtype_val continuous_const).measurableSet))
    measurable_const measurable_id
  let ζ₁ : ParisiMeasure := ⟨(ζ₀ : Measure (Set.Icc (0 : ℝ) 1)).map T,
    ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  have hcdf_eq : ∀ q : ℝ, (q < a → parisiCDF ζ₁ q - parisiCDF ζ₀ q = 0) ∧
      (b ≤ q → parisiCDF ζ₁ q - parisiCDF ζ₀ q = 0) ∧
      (a ≤ q → q < b → parisiCDF ζ₁ q - parisiCDF ζ₀ q =
        -μ.real {x : Set.Icc (0 : ℝ) 1 | a ≤ (x : ℝ) ∧ (x : ℝ) ≤ q}) := by
    intro q
    rw [parisiCDF_map_eq ζ₁ ζ₀ hT_meas rfl q, parisiCDF_def]
    refine ⟨fun hqa ↦ ?_, fun hbq ↦ ?_, fun haq hqb ↦ ?_⟩
    · have hset : {x : Set.Icc (0 : ℝ) 1 | (T x : ℝ) ≤ q} =
          {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ q} := by
        ext x; dsimp only [Set.mem_ofPred_eq, T]; split_ifs with hx
        · exact iff_of_false (not_le_of_gt (hqa.trans hab))
            (not_le_of_gt (lt_of_lt_of_le hqa hx.1))
        · rfl
      rw [hset, sub_self]
    · have hset : {x : Set.Icc (0 : ℝ) 1 | (T x : ℝ) ≤ q} =
          {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ q} := by
        ext x; dsimp only [Set.mem_ofPred_eq, T]; split_ifs with hx
        · exact iff_of_true hbq (hx.2.trans hbq)
        · rfl
      rw [hset, sub_self]
    · have hset : {x : Set.Icc (0 : ℝ) 1 | (T x : ℝ) ≤ q} =
          {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) < a} := by
        ext x; dsimp only [Set.mem_ofPred_eq, T]; split_ifs with hx
        · exact iff_of_false (not_le_of_gt hqb) (not_lt_of_ge hx.1)
        · constructor
          · intro hxq; by_contra hnot; push Not at hnot
            exact hx ⟨hnot, hxq.trans hqb.le⟩
          · intro hxa; exact hxa.le.trans haq
      rw [hset]
      have hsub : {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) < a} ⊆
          {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ q} := fun _ hx ↦ le_trans hx.le haq
      have hmA : MeasurableSet {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) < a} :=
        (isOpen_lt continuous_subtype_val continuous_const).measurableSet
      rw [← neg_sub (μ.real {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ q}), neg_inj]
      rw [← measureReal_sdiff hsub hmA (measure_ne_top μ _)]
      congr 1; ext x; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨not_lt.mp h.2, h.1⟩, fun h ↦ ⟨h.2, not_lt.mpr h.1⟩⟩
  let w : ℝ → ℝ := fun q ↦ pSpinCovSecondDeriv β q * (u q - q)
  have hw_cont : ContinuousOn w (Set.Icc 0 1) :=
    ((continuousOn_pSpinCovSecondDeriv hβ).mono (Set.Icc_subset_Icc (by norm_num) le_rfl)).mul
      (hu_cont.sub continuous_id).continuousOn
  have hw_pos_on : ∀ q ∈ Set.Icc a b, 0 < w q := fun q hq ↦
    mul_pos (pSpinCovSecondDeriv_pos_of_covSeries_pos hβ hpos (ha0.trans_le hq.1) (hq.2.trans hb1))
      (sub_pos.mpr (hlt q hq))
  let c' : ℝ := (c + b) / 2
  have hcc' : c < c' := by dsimp only [c']; linarith
  have hc'b : c' < b := by dsimp only [c']; linarith
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨c, le_rfl, hcc'.le⟩
    (hw_cont.mono (Set.Icc_subset_Icc (ha0.trans hac).le (hc'b.le.trans hb1)))
  let η : ℝ := w q₀
  have hη_pos : 0 < η := hw_pos_on q₀ ⟨hac.le.trans hq₀_mem.1, hq₀_mem.2.trans hc'b.le⟩
  let F : ℝ → ℝ := fun q ↦ w q * (parisiCDF ζ₁ q - parisiCDF ζ₀ q)
  have hF_nonpos : ∀ q ∈ Set.Icc (0 : ℝ) 1, F q ≤ 0 := fun q _ ↦ by
    dsimp only [F]
    by_cases hqa : q < a
    · rw [(hcdf_eq q).1 hqa, mul_zero]
    · by_cases hqb : b ≤ q
      · rw [(hcdf_eq q).2.1 hqb, mul_zero]
      · push Not at hqa hqb
        rw [(hcdf_eq q).2.2 hqa hqb]
        exact mul_nonpos_of_nonneg_of_nonpos (hw_pos_on q ⟨hqa, hqb.le⟩).le
          (neg_nonpos.mpr measureReal_nonneg)
  have hF_neg : ∀ q ∈ Set.Icc c c', F q ≤ -(η * m₀) := fun q hq ↦ by
    have hqb : q < b := hq.2.trans_lt hc'b
    dsimp only [F]
    rw [(hcdf_eq q).2.2 (hac.le.trans hq.1) hqb]
    have hw_ge : η ≤ w q := hq₀_min hq
    have hm_ge : m₀ ≤ μ.real {x : Set.Icc (0 : ℝ) 1 | a ≤ (x : ℝ) ∧ (x : ℝ) ≤ q} :=
      measureReal_mono (fun x hx ↦ ⟨hx.1, hx.2.trans hq.1⟩) (measure_ne_top μ _)
    nlinarith
  have hF_int : IntegrableOn F (Set.Icc (0 : ℝ) 1) := by
    refine IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      ((hw_cont.aestronglyMeasurable measurableSet_Icc).mul
        (((parisiCDF_monoGen ζ₁).measurable.sub
          (parisiCDF_monoGen ζ₀).measurable).aestronglyMeasurable.restrict))
      (2 * pSpinCovSecondDeriv β 1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    have h2le : pSpinCovSecondDeriv β q ≤ pSpinCovSecondDeriv β 1 := by
      rw [pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def]
      exact (hβ.summable_covSecondDeriv (abs_le.mpr ⟨by linarith [hq.1], hq.2⟩)).tsum_le_tsum
        (fun m ↦ mul_le_mul_of_nonneg_left
          ((pow_le_one₀ hq.1 hq.2).trans_eq (one_pow m).symm) (by positivity))
        (hβ.summable_covSecondDeriv (by norm_num))
    have huq : |u q - q| ≤ 2 := (abs_sub _ _).trans (by
      rw [abs_of_nonneg (hu_bd q).1, abs_of_nonneg hq.1]; linarith [(hu_bd q).2, hq.2])
    have hdF : |parisiCDF ζ₁ q - parisiCDF ζ₀ q| ≤ 1 := abs_le.mpr
      ⟨by linarith [parisiCDF_nonnegGen ζ₁ q, parisiCDF_le_oneGen ζ₀ q],
       by linarith [parisiCDF_le_oneGen ζ₁ q, parisiCDF_nonnegGen ζ₀ q]⟩
    rw [Real.norm_eq_abs, show F q = pSpinCovSecondDeriv β q * (u q - q) *
        (parisiCDF ζ₁ q - parisiCDF ζ₀ q) from rfl, abs_mul, abs_mul,
      abs_of_nonneg (pSpinCovSecondDeriv_nonneg hq.1)]
    calc pSpinCovSecondDeriv β q * |u q - q| * |parisiCDF ζ₁ q - parisiCDF ζ₀ q|
        ≤ pSpinCovSecondDeriv β 1 * 2 * 1 := mul_le_mul (mul_le_mul h2le huq (abs_nonneg _)
          (pSpinCovSecondDeriv_nonneg zero_le_one)) hdF (abs_nonneg _)
          (by have := pSpinCovSecondDeriv_nonneg (β := β) zero_le_one; positivity)
      _ = 2 * pSpinCovSecondDeriv β 1 := by ring
  have hlt_zero := integral_Icc_lt_zero_of_nonpos_negOn (ha0.trans hac).le hcc' (hc'b.le.trans hb1)
    (mul_pos hη_pos hm₀_pos) hF_int hF_nonpos hF_neg
  linarith [hel ζ₁]

lemma ae_zero_or_gradSq_eq_of_eulerLagrange {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (hpos : 0 < pSpinCovSeries β 1) (ζ₀ : ParisiMeasure) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_bd : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hel : ∀ ζ₁ : ParisiMeasure, 0 ≤ ∫ q in Set.Icc (0 : ℝ) 1,
      pSpinCovSecondDeriv β q * (u q - q) * (parisiCDF ζ₁ q - parisiCDF ζ₀ q)) :
    ∀ᵐ (x : Set.Icc (0 : ℝ) 1) ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1)),
      (x : ℝ) = 0 ∨ u (x : ℝ) = (x : ℝ) := by
  let μ := (ζ₀ : Measure (Set.Icc (0 : ℝ) 1))
  let P_neg := {p : ℚ × ℚ //
    0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 ∧
    ∀ t ∈ Set.Icc (p.1 : ℝ) (p.2 : ℝ), u t < t}
  let P_pos := {p : ℚ × ℚ //
    0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 ∧
    ∀ t ∈ Set.Icc (p.1 : ℝ) (p.2 : ℝ), t < u t}
  have hS_neg : μ (⋃ p : P_neg,
      {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ Set.Ioc (p.1.1 : ℝ) (p.1.2 : ℝ)}) = 0 :=
    measure_iUnion_null fun p ↦
      measure_Ioc_eq_zero_of_u_lt hβ hpos ζ₀ hu_cont hu_bd hel p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have hS_pos : μ (⋃ p : P_pos,
      {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ∈ Set.Ico (p.1.1 : ℝ) (p.1.2 : ℝ)}) = 0 :=
    measure_iUnion_null fun p ↦
      measure_Ico_eq_zero_of_lt_u hβ hpos ζ₀ hu_cont hu_bd hel p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have hnull := measure_union_null hS_neg hS_pos
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  by_contra hbad
  push Not at hbad
  have hx0 : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hbad.1)
  rcases lt_or_gt_of_ne hbad.2 with hlt | hgt
  · obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp
      (hu_cont.sub continuous_id).continuousAt ((x : ℝ) - u (x : ℝ)) (sub_pos.mpr hlt)
    have hlt_ball : ∀ t, |t - (x : ℝ)| < δ → u t < t := fun t ht ↦ by
      have h1 := hδ (by simpa [Real.dist_eq] using ht)
      rw [Real.dist_eq] at h1
      dsimp only [Pi.sub_apply, id_eq] at h1
      linarith [(abs_lt.mp h1).2]
    obtain ⟨a, ha_gt, ha_lt⟩ := exists_rat_btwn (max_lt hx0 (sub_lt_self (x : ℝ) hδ0))
    have ha0 : 0 < (a : ℝ) := lt_of_le_of_lt (le_max_left _ _) ha_gt
    have ha_d : (x : ℝ) - δ < (a : ℝ) := lt_of_le_of_lt (le_max_right _ _) ha_gt
    by_cases hx1 : (x : ℝ) = 1
    · have h_in : ∀ t ∈ Set.Icc (a : ℝ) (1 : ℚ), u t < t := fun t ht ↦
        hlt_ball t (abs_lt.mpr ⟨by linarith [ht.1],
          by push_cast at ht; linarith [ht.2, hδ0, hx1]⟩)
      let p : P_neg := ⟨(a, 1), ha0, by simpa [hx1] using ha_lt, by simp, h_in⟩
      exact hx (Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨p, ⟨by exact_mod_cast ha_lt,
        by norm_num [hx1]⟩⟩))
    · have hx_lt1 : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 hx1
      obtain ⟨b, hb_gt, hb_lt⟩ :=
        exists_rat_btwn (lt_min hx_lt1 (lt_add_of_pos_right (x : ℝ) hδ0))
      have hb1 : (b : ℝ) ≤ 1 := (hb_lt.trans_le (min_le_left _ _)).le
      have hb_d : (b : ℝ) < (x : ℝ) + δ := hb_lt.trans_le (min_le_right _ _)
      have h_in : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), u t < t := fun t ht ↦
        hlt_ball t (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      let p : P_neg := ⟨(a, b), ha0, ha_lt.trans hb_gt, hb1, h_in⟩
      exact hx (Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨p, ⟨ha_lt, hb_gt.le⟩⟩))
  · have hx_lt1 : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 fun h1 ↦ by
      linarith [h1 ▸ hgt, (hu_bd 1).2]
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp
      (hu_cont.sub continuous_id).continuousAt (u (x : ℝ) - (x : ℝ)) (sub_pos.mpr hgt)
    have hgt_ball : ∀ t, |t - (x : ℝ)| < δ → t < u t := fun t ht ↦ by
      have h1 := hδ (by simpa [Real.dist_eq] using ht)
      rw [Real.dist_eq] at h1
      dsimp only [Pi.sub_apply, id_eq] at h1
      linarith [(abs_lt.mp h1).1]
    obtain ⟨a, ha_gt, ha_lt⟩ := exists_rat_btwn (max_lt hx0 (sub_lt_self (x : ℝ) hδ0))
    obtain ⟨b, hb_gt, hb_lt⟩ :=
      exists_rat_btwn (lt_min hx_lt1 (lt_add_of_pos_right (x : ℝ) hδ0))
    have ha0 : 0 < (a : ℝ) := lt_of_le_of_lt (le_max_left _ _) ha_gt
    have ha_d : (x : ℝ) - δ < (a : ℝ) := lt_of_le_of_lt (le_max_right _ _) ha_gt
    have hb1 : (b : ℝ) ≤ 1 := (hb_lt.trans_le (min_le_left _ _)).le
    have hb_d : (b : ℝ) < (x : ℝ) + δ := hb_lt.trans_le (min_le_right _ _)
    have h_in : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), t < u t := fun t ht ↦
      hgt_ball t (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    let p : P_pos := ⟨(a, b), ha0, ha_lt.trans hb_gt, hb1, h_in⟩
    exact hx (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨p, ⟨ha_lt.le, hb_gt⟩⟩))

end PushforwardTests

section AbelLimit

private lemma pSpinCovDeriv_update_abs {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) {s : ℝ} (hs : |s| ≤ 1) :
    pSpinCovDeriv (Function.update β p (Real.sqrt ((β p) ^ 2))) s = pSpinCovDeriv β s := by
  rw [pSpinCovDeriv_update hβ hp _ hs, Real.sq_sqrt (sq_nonneg _), sub_self, mul_zero, zero_mul,
    add_zero]

private lemma parisiPullbackGradSq_update_sq_eq {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (ζ : ParisiMeasure) (n k : ℕ) (hk : k ≤ 2 ^ n) (x : ℝ) :
    parisiPullbackGradSq (Function.update β p (Real.sqrt ((β p) ^ 2))) ζ n k x =
      parisiPullbackGradSq β ζ n k x := by
  let β' := Function.update β p (Real.sqrt ((β p) ^ 2))
  have hcov_eq : ∀ q ∈ Set.Icc (0 : ℝ) 1, pSpinCovDeriv β' q = pSpinCovDeriv β q :=
    fun q hq ↦ pSpinCovDeriv_update_abs hβ hp (abs_le.mpr ⟨by linarith [hq.1], hq.2⟩)
  have hback : ∀ m ≤ 2 ^ n,
      parisiDyadicBackward β' ζ n m = parisiDyadicBackward β ζ n m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
      ext y
      simp only [parisiDyadicBackward_succ_lt _ ζ n m hlt]
      set r := 2 ^ n - 1 - m
      have hr0 : 0 ≤ (r : ℝ) / (2 : ℝ) ^ n := by positivity
      have hr1 : (r : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : r ≤ 2 ^ n)
      have hrn0 : 0 ≤ ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by positivity
      have hrn1 : ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
      rw [ih hlt.le, hcov_eq _ ⟨hrn0, hrn1⟩, hcov_eq _ ⟨hr0, hr1⟩]
  have hpb : ∀ (r m : ℕ) (hm : r + m ≤ 2 ^ n) (g : ℝ → ℝ) (y : ℝ),
      parisiTiltPullback β' ζ n r m g y = parisiTiltPullback β ζ n r m g y := by
    intro r m hm g y
    induction m generalizing r y with
    | zero => rw [parisiTiltPullback_zero, parisiTiltPullback_zero]
    | succ m ih =>
      have hlt : r < 2 ^ n := by omega
      rw [parisiTiltPullback_succ_left, parisiTiltPullback_succ_left]
      have hcov_r : pSpinCovDeriv β' ((r : ℝ) / (2 : ℝ) ^ n) =
          pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n) :=
        hcov_eq _ ⟨by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast hlt.le⟩
      have hcov_rn : pSpinCovDeriv β' (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) =
          pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) :=
        hcov_eq _ ⟨by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast hlt⟩
      simp only [hcov_r, hcov_rn, hback _ (Nat.sub_le _ _)]
      congr 1; ext z
      exact ih (r + 1) (by omega) z
  rw [parisiPullbackGradSq_def, parisiPullbackGradSq_def,
    hpb 0 k (by omega) _ x, hback (2 ^ n - k) (Nat.sub_le _ _)]

private lemma parisiCDF_sub_eq_measureReal_Ioc (ζ : ParisiMeasure) {a b : ℝ} (hab : a ≤ b) :
    parisiCDF ζ b - parisiCDF ζ a = (ζ : Measure (Set.Icc (0 : ℝ) 1)).real
      {x : Set.Icc (0 : ℝ) 1 | a < (x : ℝ) ∧ (x : ℝ) ≤ b} := by
  let μ := (ζ : Measure (Set.Icc (0 : ℝ) 1))
  rw [parisiCDF_def, parisiCDF_def]
  have hsub : {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ a} ⊆
      {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ b} := fun _ hx ↦ hx.trans hab
  have hmA : MeasurableSet {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) ≤ a} :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  rw [← measureReal_sdiff hsub hmA (measure_ne_top μ _)]
  congr 1; ext x; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨lt_of_not_ge h.2, h.1⟩, fun h ↦ ⟨h.2, not_le_of_gt h.1⟩⟩

theorem tendsto_parisiDyadicDt_of_isMin {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (hpos : 0 < pSpinCovSeries β 1) {p : ℕ} (hp : 2 ≤ p)
    {ζ₀ : ParisiMeasure} {h : ℝ}
    (hmin : ∀ ζ : ParisiMeasure, parisiFunctional β h ζ₀ ≤ parisiFunctional β h ζ) :
    Tendsto (fun n : ℕ ↦ parisiDyadicDt β p ζ₀ ((β p) ^ 2) n (2 ^ n) h) atTop
      (𝓝 ((1 / 2 : ℝ) * (p : ℝ) * (1 - ∫ q : Set.Icc (0 : ℝ) 1,
        (q : ℝ) ^ p ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1))))) := by
  let L_target := (1 / 2 : ℝ) * (p : ℝ) *
    (1 - ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ p ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1)))
  refine tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_
  have hstep : ∀ k : ℕ, ∃ n, k < n ∧ ψ k < ψ n := fun k ↦
    ((eventually_gt_atTop k).and (hψ.eventually (eventually_gt_atTop (ψ k)))).exists
  let next : ℕ → ℕ := fun k ↦ Classical.choose (hstep k)
  have hnext : ∀ k, k < next k ∧ ψ k < ψ (next k) := fun k ↦ Classical.choose_spec (hstep k)
  let ρ : ℕ → ℕ := Nat.rec 0 (fun _ k ↦ next k)
  have hψρ_mono : StrictMono (ψ ∘ ρ) := strictMono_nat_of_lt_succ fun k ↦ (hnext (ρ k)).2
  obtain ⟨φ, hφ_mono, u, hu_bd, _, hu_lip, hunif⟩ :=
    exists_subseq_tendsto_gradSqGrid hβ ζ₀ h (ψ ∘ ρ) hψρ_mono
  let s : ℕ → ℕ := (ψ ∘ ρ) ∘ φ
  have hs_mono : StrictMono s := hψρ_mono.comp hφ_mono
  have hs_top : Tendsto s atTop atTop := hs_mono.tendsto_atTop
  have hel : ∀ ζ₁ : ParisiMeasure, 0 ≤ ∫ q in Set.Icc (0 : ℝ) 1,
      pSpinCovSecondDeriv β q * (u q - q) * (parisiCDF ζ₁ q - parisiCDF ζ₀ q) :=
    euler_lagrange_ineq_of_isMin hβ hmin hs_top hu_bd hu_lip hunif
  let L := parisiCovBound (pSpinCovDeriv β 1) * pSpinCovSecondDeriv β 1
  have hL0 : 0 ≤ L :=
    mul_nonneg (parisiCovBound_nonneg _) (pSpinCovSecondDeriv_nonneg zero_le_one)
  have hu_cont : Continuous u := Metric.continuous_iff.mpr fun a ε hε ↦ by
    refine ⟨ε / (L + 1), by positivity, fun b hb ↦ (hu_lip b a).trans_lt ?_⟩
    rw [Real.dist_eq] at hb
    calc L * |b - a| ≤ L * (ε / (L + 1)) := by gcongr
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := by field_simp
  have hae := ae_zero_or_gradSq_eq_of_eulerLagrange hβ hpos ζ₀ hu_cont hu_bd hel
  have hint_eq : (∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ (p - 1) * u (q : ℝ)
      ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1))) =
      ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ p ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1)) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with q hq
    rcases hq with h0 | huq
    · rw [h0, zero_pow (by omega : p - 1 ≠ 0), zero_pow (by omega : p ≠ 0), zero_mul]
    · rw [huq, ← pow_succ, show p - 1 + 1 = p by omega]
  let g : Set.Icc (0 : ℝ) 1 → ℝ := fun q ↦ (q : ℝ) ^ (p - 1) * u (q : ℝ)
  have hg_cont : Continuous g :=
    (continuous_subtype_val.pow (p - 1)).mul (hu_cont.comp continuous_subtype_val)
  have h_sum_lim : Tendsto (fun k ↦ ∑ r ∈ Finset.range (2 ^ (s k)),
      (parisiCDF ζ₀ (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (s k)) -
        parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ (s k))) *
      (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (s k)) ^ (p - 1) *
      parisiPullbackGradSq (Function.update β p (Real.sqrt ((β p) ^ 2)))
        ζ₀ (s k) (r + 1) h) atTop
      (𝓝 (∫ q : Set.Icc (0 : ℝ) 1, g q ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1)))) := by
    let μ := (ζ₀ : Measure (Set.Icc (0 : ℝ) 1))
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    let f_r : ℝ → ℝ := fun x ↦ x ^ (p - 1) * u x
    have hf_cont : ContinuousOn f_r (Set.Icc (0 : ℝ) 1) :=
      ((continuous_pow (p - 1)).mul hu_cont).continuousOn
    have hf_uc : UniformContinuousOn f_r (Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hf_cont
    obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp hf_uc (ε / 3) (by positivity)
    obtain ⟨K₁, hK₁⟩ := hunif (ε / 3) (by positivity)
    have hp_pow : Tendsto (fun k ↦ (1 / 2 : ℝ) ^ (s k)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp hs_top
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hp_pow δ hδ0
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    let n := s k
    have hpow_lt : (1 / 2 : ℝ) ^ n < δ := by
      have hk2 := hK₂ k ((le_max_right _ _).trans hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk2
      exact hk2
    have hsup : ∀ x ∈ Set.Icc (0 : ℝ) 1, |gradSqGrid β ζ₀ n h x - u x| < ε / 3 :=
      hK₁ k ((le_max_left _ _).trans hk)
    let S₁ := ∑ r ∈ Finset.range (2 ^ n),
      (parisiCDF ζ₀ (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ n)) *
      (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) *
      parisiPullbackGradSq β ζ₀ n (r + 1) h
    let S₂ := ∑ r ∈ Finset.range (2 ^ n),
      (parisiCDF ζ₀ (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ n)) *
      f_r (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)
    have hS_eq : (∑ r ∈ Finset.range (2 ^ n),
        (parisiCDF ζ₀ (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ n)) *
        (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) *
        parisiPullbackGradSq (Function.update β p (Real.sqrt ((β p) ^ 2)))
          ζ₀ n (r + 1) h) = S₁ := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [parisiPullbackGradSq_update_sq_eq hβ hp ζ₀ n (r + 1) (Finset.mem_range.mp hr) h]
    have h12 : |S₁ - S₂| ≤ ε / 3 := by
      dsimp only [S₁, S₂, f_r]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ r ∈ Finset.range (2 ^ n),
          |(parisiCDF ζ₀ (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ n)) *
            (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) *
            parisiPullbackGradSq β ζ₀ n (r + 1) h -
          (parisiCDF ζ₀ (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ n)) *
            ((((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) *
              u (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n))| ≤
          (parisiCDF ζ₀ (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ n)) * (ε / 3) := by
        intro r hr
        have hr_lt := Finset.mem_range.mp hr
        let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
        let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        have hqLe : qR ≤ qNext := by dsimp only [qR, qNext]; gcongr; exact_mod_cast Nat.le_succ r
        have hqNext1 : qNext ≤ 1 := by
          dsimp only [qNext]; rw [div_le_one (by positivity)]; exact_mod_cast hr_lt
        have hdF0 : 0 ≤ parisiCDF ζ₀ qNext - parisiCDF ζ₀ qR :=
          sub_nonneg.mpr (parisiCDF_monoGen ζ₀ hqLe)
        have hpow1 : qNext ^ (p - 1) ≤ 1 := pow_le_one₀ (by positivity) hqNext1
        have hdiff_u : |parisiPullbackGradSq β ζ₀ n (r + 1) h - u qNext| ≤ ε / 3 := by
          rw [← gradSqGrid_grid_eq β ζ₀ n h hr_lt]
          exact (hsup qNext ⟨by positivity, hqNext1⟩).le
        have hfac : (parisiCDF ζ₀ qNext - parisiCDF ζ₀ qR) * qNext ^ (p - 1) *
              parisiPullbackGradSq β ζ₀ n (r + 1) h -
            (parisiCDF ζ₀ qNext - parisiCDF ζ₀ qR) * (qNext ^ (p - 1) * u qNext) =
            (parisiCDF ζ₀ qNext - parisiCDF ζ₀ qR) * qNext ^ (p - 1) *
              (parisiPullbackGradSq β ζ₀ n (r + 1) h - u qNext) := by ring
        change |(parisiCDF ζ₀ qNext - parisiCDF ζ₀ qR) * qNext ^ (p - 1) *
              parisiPullbackGradSq β ζ₀ n (r + 1) h -
            (parisiCDF ζ₀ qNext - parisiCDF ζ₀ qR) * (qNext ^ (p - 1) * u qNext)| ≤ _
        rw [hfac, abs_mul, abs_mul, abs_of_nonneg hdF0,
          abs_of_nonneg (pow_nonneg (by positivity) _)]
        calc (parisiCDF ζ₀ qNext - parisiCDF ζ₀ qR) * qNext ^ (p - 1) *
              |parisiPullbackGradSq β ζ₀ n (r + 1) h - u qNext|
            ≤ (parisiCDF ζ₀ qNext - parisiCDF ζ₀ qR) * 1 * (ε / 3) := by
              gcongr
          _ = (parisiCDF ζ₀ qNext - parisiCDF ζ₀ qR) * (ε / 3) := by ring
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [← Finset.sum_mul]
      have htel : (∑ r ∈ Finset.range (2 ^ n),
          (parisiCDF ζ₀ (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ n))) ≤ 1 := by
        have h1 := Finset.sum_range_sub
          (fun r : ℕ ↦ parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ n)) (2 ^ n)
        simp only [Nat.cast_zero, zero_div, show ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n = 1 by simp,
          parisiCDF_one] at h1
        linarith [parisiCDF_nonnegGen ζ₀ 0]
      exact (mul_le_mul_of_nonneg_right htel (by positivity)).trans (by linarith)
    have h2I : |S₂ - ∫ q : Set.Icc (0 : ℝ) 1, g q ∂μ| ≤ ε / 3 := by
      let A (r : ℕ) : Set (Set.Icc (0 : ℝ) 1) :=
        {x : Set.Icc (0 : ℝ) 1 | (r : ℝ) / (2 : ℝ) ^ n < (x : ℝ) ∧
          (x : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n}
      have hA_meas (r : ℕ) : MeasurableSet (A r) :=
        ((isOpen_lt continuous_const continuous_subtype_val).measurableSet).inter
          ((isClosed_le continuous_subtype_val continuous_const).measurableSet)
      let Z₀ : Set (Set.Icc (0 : ℝ) 1) := {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0}
      have hZ₀_meas : MeasurableSet Z₀ :=
        (isClosed_eq continuous_subtype_val continuous_const).measurableSet
      have hZ₀_int : ∫ x in Z₀, g x ∂μ = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        dsimp only [g, Z₀, Set.mem_ofPred_eq] at hx ⊢
        rw [hx, zero_pow (by omega : p - 1 ≠ 0), zero_mul]
      have hdisj : Set.Pairwise (↑(Finset.range (2 ^ n)) : Set ℕ)
          (Function.onFun Disjoint A) := by
        intro r₁ _ r₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro x h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hle :
              (((r₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤ (r₂ : ℝ) / (2 : ℝ) ^ n := by
            gcongr; exact_mod_cast hlt
          linarith [h1.2, h2.1]
        · have hle :
              (((r₂ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤ (r₁ : ℝ) / (2 : ℝ) ^ n := by
            gcongr; exact_mod_cast hlt
          linarith [h1.1, h2.2]
      have hunion : Z₀ ∪ (⋃ r ∈ Finset.range (2 ^ n), A r) = Set.univ := by
        ext x; simp only [Set.mem_union, Z₀, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
          exists_prop, A, Set.mem_univ, iff_true]
        by_cases hx0 : (x : ℝ) = 0
        · exact Or.inl hx0
        · refine Or.inr ?_
          have hxp : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          let r := min (Nat.ceil ((x : ℝ) * (2 : ℝ) ^ n) - 1) (2 ^ n - 1)
          have hcp : 0 < Nat.ceil ((x : ℝ) * (2 : ℝ) ^ n) :=
            Nat.ceil_pos.mpr (mul_pos hxp hpos2)
          have hcl : Nat.ceil ((x : ℝ) * (2 : ℝ) ^ n) ≤ 2 ^ n := Nat.ceil_le.mpr
            (show (x : ℝ) * (2 : ℝ) ^ n ≤ ((2 ^ n : ℕ) : ℝ) by
              push_cast; nlinarith [x.2.2, hpos2.le])
          have hreq : r = Nat.ceil ((x : ℝ) * (2 : ℝ) ^ n) - 1 :=
            min_eq_left (Nat.sub_le_sub_right hcl 1)
          have hr_lt : r < 2 ^ n := lt_of_le_of_lt (min_le_right _ _)
            (Nat.sub_lt (Nat.one_le_pow n 2 (by norm_num)) zero_lt_one)
          refine ⟨r, hr_lt, ?_, ?_⟩
          · rw [div_lt_iff₀ hpos2, hreq]
            by_contra hnot; push Not at hnot
            have hle_c : Nat.ceil ((x : ℝ) * (2 : ℝ) ^ n) ≤
                Nat.ceil ((x : ℝ) * (2 : ℝ) ^ n) - 1 := Nat.ceil_le.mpr hnot
            omega
          · rw [le_div_iff₀ hpos2, hreq, Nat.sub_add_cancel hcp]; exact Nat.le_ceil _
      have hg_int : Integrable g μ :=
        hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hdisjZ : Disjoint Z₀ (⋃ r ∈ Finset.range (2 ^ n), A r) := by
        rw [Set.disjoint_left]
        intro x hxZ hxU
        simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, A, Set.mem_ofPred_eq] at hxU
        rcases hxU with ⟨r, _, hr1, _⟩
        change (x : ℝ) = 0 at hxZ
        linarith [show (0 : ℝ) ≤ (r : ℝ) / (2 : ℝ) ^ n by positivity]
      have hInt_split : (∫ q : Set.Icc (0 : ℝ) 1, g q ∂μ) =
          ∑ r ∈ Finset.range (2 ^ n), ∫ q in A r, g q ∂μ := by
        rw [← setIntegral_univ, ← hunion, setIntegral_union hdisjZ
          (Finset.measurableSet_biUnion _ fun r _ ↦ hA_meas r)
          hg_int.integrableOn hg_int.integrableOn, hZ₀_int, zero_add]
        exact integral_biUnion_finset (Finset.range (2 ^ n)) (fun r _ ↦ hA_meas r) hdisj
          fun _ _ ↦ hg_int.integrableOn
      have hS2_eq : S₂ = ∑ r ∈ Finset.range (2 ^ n),
          ∫ _ in A r, f_r (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ∂μ := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [setIntegral_const, smul_eq_mul, parisiCDF_sub_eq_measureReal_Ioc ζ₀
          (by gcongr; exact_mod_cast Nat.le_succ r)]
      rw [hInt_split, hS2_eq, ← Finset.sum_sub_distrib]
      have hcell : ∀ r ∈ Finset.range (2 ^ n),
          |∫ _ in A r, f_r (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ∂μ -
              ∫ q in A r, g q ∂μ| ≤
            μ.real (A r) * (ε / 3) := by
        intro r hr
        have hr_lt := Finset.mem_range.mp hr
        let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        have hqNext_mem : qNext ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
          dsimp only [qNext]; rw [div_le_one (by positivity)]; exact_mod_cast hr_lt⟩
        have h1 : IntegrableOn (fun _ : Set.Icc (0 : ℝ) 1 ↦ f_r qNext) (A r) μ :=
          integrableOn_const (hs := measure_ne_top μ _)
        have h2 : IntegrableOn g (A r) μ := hg_int.integrableOn
        rw [← integral_sub h1 h2, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hb : ∀ q ∈ A r, ‖f_r qNext - g q‖ ≤ ε / 3 := fun q hq ↦ by
          rw [Real.norm_eq_abs]
          dsimp only [g]
          have hdist : dist qNext (q : ℝ) < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq.2)]
            have hqR : (r : ℝ) / (2 : ℝ) ^ n < (q : ℝ) := hq.1
            have hw : qNext - (r : ℝ) / (2 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
              dsimp only [qNext]; push_cast; rw [one_div, inv_pow]; ring
            linarith
          exact (hδ qNext hqNext_mem (q : ℝ) q.2 hdist).le
        have h3 : IntegrableOn (fun _ : Set.Icc (0 : ℝ) 1 ↦ ε / 3) (A r) μ :=
          integrableOn_const (hs := measure_ne_top μ _)
        calc ∫ q in A r, ‖f_r qNext - g q‖ ∂μ
            ≤ ∫ _ in A r, ε / 3 ∂μ := setIntegral_mono_on (h1.sub h2).norm h3 (hA_meas r) hb
          _ = μ.real (A r) * (ε / 3) := by rw [setIntegral_const, smul_eq_mul, Measure.real]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcell).trans ?_)
      rw [← Finset.sum_mul]
      have hsum_mu : ∑ r ∈ Finset.range (2 ^ n), μ.real (A r) ≤ 1 := by
        have heq : ∀ r, μ.real (A r) = parisiCDF ζ₀ (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ n) := fun r ↦
          (parisiCDF_sub_eq_measureReal_Ioc ζ₀
            (by gcongr; exact_mod_cast Nat.le_succ r)).symm
        simp_rw [heq]
        have h1 := Finset.sum_range_sub
          (fun r : ℕ ↦ parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ n)) (2 ^ n)
        simp only [Nat.cast_zero, zero_div, show ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n = 1 by simp,
          parisiCDF_one] at h1
        linarith [parisiCDF_nonnegGen ζ₀ 0]
      exact (mul_le_mul_of_nonneg_right hsum_mu (by positivity)).trans (by linarith)
    rw [Real.dist_eq, hS_eq]
    calc |S₁ - ∫ q : Set.Icc (0 : ℝ) 1, g q ∂μ|
        ≤ |S₁ - S₂| + |S₂ - ∫ q : Set.Icc (0 : ℝ) 1, g q ∂μ| := abs_sub_le _ _ _
      _ ≤ ε / 3 + ε / 3 := add_le_add h12 h2I
      _ < ε := by linarith
  have hdt_eq :
      (fun k ↦ parisiDyadicDt β p ζ₀ ((β p) ^ 2)
        (ψ ((ρ ∘ φ) k)) (2 ^ (ψ ((ρ ∘ φ) k))) h) =
      fun k ↦ (1 / 2 : ℝ) * (p : ℝ) * (1 - ∑ r ∈ Finset.range (2 ^ (s k)),
        (parisiCDF ζ₀ (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (s k)) -
          parisiCDF ζ₀ ((r : ℝ) / (2 : ℝ) ^ (s k))) *
        (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (s k)) ^ (p - 1) *
        parisiPullbackGradSq (Function.update β p (Real.sqrt ((β p) ^ 2)))
          ζ₀ (s k) (r + 1) h) := by
    ext k; exact parisiDyadicDt_abel_sum hβ hp ζ₀ ((β p) ^ 2) (s k) h
  refine ⟨ρ ∘ φ, ?_⟩
  rw [hdt_eq]
  have hfin : (1 / 2 : ℝ) * (p : ℝ) * (1 - ∫ q : Set.Icc (0 : ℝ) 1, g q
      ∂(ζ₀ : Measure (Set.Icc (0 : ℝ) 1))) = L_target := by
    dsimp only [L_target]; rw [hint_eq]
  dsimp only [L_target] at hfin
  rw [← hfin]
  exact ((tendsto_const_nhds.sub h_sum_lim).const_mul ((1 / 2 : ℝ) * (p : ℝ)))

end AbelLimit

end ProbabilityTheory
