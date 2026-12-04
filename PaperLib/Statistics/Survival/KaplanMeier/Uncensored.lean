module

public import PaperLib.Statistics.Survival.Defs
public import PaperLib.Statistics.Survival.KaplanMeier.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Uncensored Telescoping Reduction for Kaplan–Meier and Greenwood Estimators

Exact finite-sample telescoping reductions of the Kaplan–Meier product-limit estimator and
Greenwood's plug-in variance estimator under complete observation (`δ = fun _ ↦ true`, allowing
arbitrary ties) to the empirical survival function (`TauCeti.Probability.empiricalMeasureOfFintype`)
and binomial plug-in variance, together with measurability, exact unbiasedness, and exact binomial
variance under independent identically distributed sampling.

## Main declarations

- `ProbabilityTheory.kaplanMeier_true_eq_card_div`,
  `ProbabilityTheory.kaplanMeier_true_eq_sum_indicator_div`: exact telescoping reduction of the
  uncensored Kaplan–Meier estimator to the empirical survivor proportion and indicator average.
- `ProbabilityTheory.survivalFun_empiricalMeasureOfFintype`,
  `ProbabilityTheory.kaplanMeier_true_eq_survivalFun_empiricalMeasureOfFintype`: identification of
  the uncensored Kaplan–Meier estimator with `survivalFun` of
  `TauCeti.Probability.empiricalMeasureOfFintype`.
- `ProbabilityTheory.sum_greenwood_true_eq`, `ProbabilityTheory.greenwoodVar_true_eq`: partial-
  fraction telescoping reduction of Greenwood's variance estimator to the binomial plug-in variance
  wherever `0 < kaplanMeier t (fun _ ↦ true) x`.
- `ProbabilityTheory.measurable_kaplanMeier_true`,
  `ProbabilityTheory.aemeasurable_kaplanMeier_true`: measurability and a.e.-measurability of the
  uncensored Kaplan–Meier estimator for finite measurable sample families.
- `ProbabilityTheory.integral_kaplanMeier_true_eq_survivalFun`,
  `ProbabilityTheory.variance_kaplanMeier_true_eq`: exact unbiasedness and exact binomial variance
  under common marginal law and i.i.d. sampling.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Exact telescoping reduction under complete observation -/

section UncensoredReduction

private lemma filter_gt_eq_of_max {ι : Type*} [Fintype ι] (t : ι → ℝ) {x m : ℝ}
    (hs : ((eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x)).Nonempty)
    (hm : m = ((eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x)).max' hs) :
    (Finset.univ.filter fun i ↦ x < t i) = Finset.univ.filter fun i ↦ m < t i := by
  have hm_mem : m ∈ (eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x) := by
    rw [hm]; exact Finset.max'_mem _ hs
  have hmx : m ≤ x := (Finset.mem_filter.mp hm_mem).2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hxi ↦ hmx.trans_lt hxi, fun hmi ↦ lt_of_not_ge fun hle ↦ ?_⟩
  have hti : t i ∈ (eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x) :=
    Finset.mem_filter.mpr ⟨mem_eventTimeFinset_iff.mpr ⟨i, rfl, rfl⟩, hle⟩
  refine hmi.not_ge ?_
  rw [hm]
  exact Finset.le_max' _ (t i) hti

private lemma atRiskCount_eq_eventCountAt_true_add_card_gt {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (m : ℝ) :
    atRiskCount t m =
      eventCountAt t (fun _ ↦ true) m + (Finset.univ.filter fun i ↦ m < t i).card := by
  classical
  rw [atRiskCount_def, eventCountAt_true, ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun h ↦ h.eq_or_lt.imp Eq.symm id,
      by rintro (rfl | hlt) <;> [exact le_rfl; exact hlt.le]⟩
  · rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact ((Finset.mem_filter.mp hi₂).2).ne' (Finset.mem_filter.mp hi₁).2

private lemma atRiskCount_sub_eventCountAt_true {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (m : ℝ) :
    (atRiskCount t m : ℝ) - (eventCountAt t (fun _ ↦ true) m : ℝ) =
      ((Finset.univ.filter fun i ↦ m < t i).card : ℝ) := by
  have h : (atRiskCount t m : ℝ) = (eventCountAt t (fun _ ↦ true) m : ℝ) +
      ((Finset.univ.filter fun i ↦ m < t i).card : ℝ) := by
    exact_mod_cast atRiskCount_eq_eventCountAt_true_add_card_gt t m
  linarith

private lemma filter_le_max_erase_eq {ι : Type*} [Fintype ι] (t : ι → ℝ) {x m y : ℝ}
    (hs : ((eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x)).Nonempty)
    (hm : m = ((eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x)).max' hs)
    (hT : (((eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x)).erase m).Nonempty)
    (hy : y = (((eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x)).erase m).max' hT) :
    (eventTimeFinset t (fun _ ↦ true)).filter (· ≤ y) =
      ((eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x)).erase m ∧
    (Finset.univ.filter fun i ↦ y < t i).card = atRiskCount t m := by
  let S := (eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x)
  let T := S.erase m
  have hmS : m ∈ S := by rw [hm]; exact S.max'_mem hs
  have hmx : m ≤ x := (Finset.mem_filter.mp hmS).2
  have hyT : y ∈ T := by rw [hy]; exact T.max'_mem hT
  have hym : y < m := by
    refine lt_of_le_of_ne ?_ (Finset.ne_of_mem_erase hyT)
    rw [hm]
    exact S.le_max' y (Finset.mem_of_mem_erase hyT)
  refine ⟨?_, ?_⟩
  · ext u
    simp only [Finset.mem_filter, Finset.mem_erase]
    refine ⟨fun ⟨hu, huy⟩ ↦ ⟨(huy.trans_lt hym).ne, hu, (huy.trans hym.le).trans hmx⟩,
      fun ⟨hum, hu, hux⟩ ↦ ⟨hu, ?_⟩⟩
    rw [hy]
    exact T.le_max' u (Finset.mem_erase.mpr ⟨hum, Finset.mem_filter.mpr ⟨hu, hux⟩⟩)
  · rw [atRiskCount_def]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hyi ↦ le_of_not_gt fun hlt ↦ ?_, fun hmi ↦ hym.trans_le hmi⟩
    have htiS : t i ∈ S :=
      Finset.mem_filter.mpr ⟨mem_eventTimeFinset_iff.mpr ⟨i, rfl, rfl⟩, hlt.le.trans hmx⟩
    have htiT : t i ∈ T := Finset.mem_erase.mpr ⟨hlt.ne, htiS⟩
    refine hyi.not_ge ?_
    rw [hy]
    exact T.le_max' (t i) htiT

private lemma atRiskCount_eq_card_of_erase_eq_empty {ι : Type*} [Fintype ι] (t : ι → ℝ) {x m : ℝ}
    (hs : ((eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x)).Nonempty)
    (hm : m = ((eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x)).max' hs)
    (hT : ((eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x)).erase m = ∅) :
    atRiskCount t m = Fintype.card ι := by
  have hmS : m ∈ (eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x) := by
    rw [hm]; exact Finset.max'_mem _ hs
  have hmx : m ≤ x := (Finset.mem_filter.mp hmS).2
  rw [atRiskCount_def, ← Finset.card_univ]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  refine le_of_not_gt fun hlt ↦ ?_
  have htiS : t i ∈ (eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x) :=
    Finset.mem_filter.mpr ⟨mem_eventTimeFinset_iff.mpr ⟨i, rfl, rfl⟩, hlt.le.trans hmx⟩
  have htiT : t i ∈ ((eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x)).erase m :=
    Finset.mem_erase.mpr ⟨hlt.ne, htiS⟩
  simp [hT] at htiT

/-- Under complete observation (`δ = fun _ ↦ true`, allowing arbitrary ties), the Kaplan–Meier
product-limit estimator telescopes identically to the empirical survivor proportion
`#{i | x < t i} / card ι`. -/
theorem kaplanMeier_true_eq_card_div {ι : Type*} [Fintype ι] [Nonempty ι]
    (t : ι → ℝ) (x : ℝ) :
    kaplanMeier t (fun _ ↦ true) x =
      ((Finset.univ.filter fun i ↦ x < t i).card : ℝ) / (Fintype.card ι : ℝ) := by
  have hmain : ∀ n : ℕ, ∀ z : ℝ,
      ((eventTimeFinset t (fun _ ↦ true)).filter (· ≤ z)).card = n →
      kaplanMeier t (fun _ ↦ true) z =
        ((Finset.univ.filter fun i ↦ z < t i).card : ℝ) / (Fintype.card ι : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro z hcard
      have hemp : (eventTimeFinset t (fun _ ↦ true)).filter (· ≤ z) = ∅ :=
        Finset.card_eq_zero.mp hcard
      rw [kaplanMeier_eq_one_of_filter_eq_empty hemp]
      have hall : Finset.univ.filter (fun i ↦ z < t i) = Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine lt_of_not_ge fun hle ↦ ?_
        have hmem : t i ∈ (eventTimeFinset t (fun _ ↦ true)).filter (· ≤ z) :=
          Finset.mem_filter.mpr ⟨mem_eventTimeFinset_iff.mpr ⟨i, rfl, rfl⟩, hle⟩
        simp [hemp] at hmem
      have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [hall, Finset.card_univ, div_self hne]
    | succ k ih =>
      intro z hcard
      set S := (eventTimeFinset t (fun _ ↦ true)).filter (· ≤ z) with hS_def
      have hs : S.Nonempty := Finset.card_pos.mp (by omega)
      set m := S.max' hs with hm_def
      set T := S.erase m with hT_def
      have hmS : m ∈ S := S.max'_mem hs
      have hmD : m ∈ eventTimeFinset t (fun _ ↦ true) := (Finset.mem_filter.mp hmS).1
      have hYpos : (atRiskCount t m : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (atRiskCount_pos_of_mem_eventTimeFinset hmD).ne'
      have hcardT : T.card = k := by
        rw [hT_def, Finset.card_erase_of_mem hmS, hcard]
        rfl
      have hgt : (Finset.univ.filter fun i ↦ z < t i) = Finset.univ.filter fun i ↦ m < t i :=
        filter_gt_eq_of_max t hs hm_def
      have hfactor : 1 - (eventCountAt t (fun _ ↦ true) m : ℝ) / (atRiskCount t m : ℝ) =
          ((Finset.univ.filter fun i ↦ m < t i).card : ℝ) / (atRiskCount t m : ℝ) := by
        rw [one_sub_div hYpos, atRiskCount_sub_eventCountAt_true]
      rw [kaplanMeier_def, ← hS_def, ← Finset.insert_erase hmS,
        Finset.prod_insert (Finset.notMem_erase m S), ← hT_def, hgt, hfactor]
      rcases T.eq_empty_or_nonempty with hTe | hTne
      · have hTe' : ((eventTimeFinset t (fun _ ↦ true)).filter (· ≤ z)).erase m = ∅ := by
          rwa [← hS_def, ← hT_def]
        have hYm : atRiskCount t m = Fintype.card ι :=
          atRiskCount_eq_card_of_erase_eq_empty t hs hm_def hTe'
        rw [hTe, Finset.prod_empty, mul_one, hYm]
      · set y := T.max' hTne with hy_def
        obtain ⟨hSy, hcard_y⟩ := filter_le_max_erase_eq t hs hm_def hTne hy_def
        rw [← hS_def, ← hT_def] at hSy
        have hihy := ih y (by rw [hSy]; exact hcardT)
        rw [kaplanMeier_def] at hihy
        rw [← hSy, hihy, hcard_y, div_mul_div_cancel₀ hYpos]
  exact hmain _ x rfl

/-- Indicator-sum representation of the uncensored Kaplan–Meier estimator over `[Nonempty ι]`. -/
theorem kaplanMeier_true_eq_sum_indicator_div {ι : Type*} [Fintype ι] [Nonempty ι]
    (t : ι → ℝ) (x : ℝ) :
    kaplanMeier t (fun _ ↦ true) x =
      (∑ i : ι, (Set.Ioi x).indicator (1 : ℝ → ℝ) (t i)) / (Fintype.card ι : ℝ) := by
  rw [kaplanMeier_true_eq_card_div]
  congr 1
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : x < t i <;> simp [h]

/-- Survival function of `TauCeti.Probability.empiricalMeasureOfFintype t` at `x : ℝ`. -/
theorem survivalFun_empiricalMeasureOfFintype {ι : Type*} [Fintype ι] [Nonempty ι]
    (t : ι → ℝ) (x : ℝ) :
    survivalFun (TauCeti.Probability.empiricalMeasureOfFintype t : Measure ℝ) x =
      ((Finset.univ.filter fun i ↦ x < t i).card : ℝ) / (Fintype.card ι : ℝ) := by
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
    TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Ioi,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]
  congr 1
  rw [ENNReal.toReal_sum (fun i _ ↦ by by_cases h : x < t i <;> simp [h]), Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : x < t i <;> simp [h]

/-- Under complete observation (`δ = fun _ ↦ true`, allowing arbitrary ties), the Kaplan–Meier
product-limit estimator coincides identically with the empirical survival function
`survivalFun (TauCeti.Probability.empiricalMeasureOfFintype t : Measure ℝ)`. -/
theorem kaplanMeier_true_eq_survivalFun_empiricalMeasureOfFintype
    {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → ℝ) (x : ℝ) :
    kaplanMeier t (fun _ ↦ true) x =
      survivalFun (TauCeti.Probability.empiricalMeasureOfFintype t : Measure ℝ) x := by
  rw [kaplanMeier_true_eq_card_div, survivalFun_empiricalMeasureOfFintype]

/-- Partial-fraction telescoping identity for the inner Greenwood variance sum under complete
observation wherever `0 < kaplanMeier t (fun _ ↦ true) x`. -/
theorem sum_greenwood_true_eq {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → ℝ) {x : ℝ}
    (hpos : 0 < kaplanMeier t (fun _ ↦ true) x) :
    (∑ u ∈ (eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x),
        (eventCountAt t (fun _ ↦ true) u : ℝ) /
          ((atRiskCount t u : ℝ) *
            ((atRiskCount t u : ℝ) - (eventCountAt t (fun _ ↦ true) u : ℝ)))) =
      1 / ((Finset.univ.filter fun i ↦ x < t i).card : ℝ) - 1 / (Fintype.card ι : ℝ) := by
  have hmain : ∀ n : ℕ, ∀ z : ℝ,
      ((eventTimeFinset t (fun _ ↦ true)).filter (· ≤ z)).card = n →
      0 < kaplanMeier t (fun _ ↦ true) z →
      (∑ u ∈ (eventTimeFinset t (fun _ ↦ true)).filter (· ≤ z),
          (eventCountAt t (fun _ ↦ true) u : ℝ) /
            ((atRiskCount t u : ℝ) *
              ((atRiskCount t u : ℝ) - (eventCountAt t (fun _ ↦ true) u : ℝ)))) =
        1 / ((Finset.univ.filter fun i ↦ z < t i).card : ℝ) - 1 / (Fintype.card ι : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro z hcard
      refine imp_intro ?_
      have hemp : (eventTimeFinset t (fun _ ↦ true)).filter (· ≤ z) = ∅ :=
        Finset.card_eq_zero.mp hcard
      have hkm1 : kaplanMeier t (fun _ ↦ true) z = 1 := kaplanMeier_eq_one_of_filter_eq_empty hemp
      have hNne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hcard_eq : ((Finset.univ.filter fun i ↦ z < t i).card : ℝ) = Fintype.card ι := by
        have hkm := kaplanMeier_true_eq_card_div t z
        rwa [hkm1, eq_comm, div_eq_one_iff_eq hNne] at hkm
      rw [hemp, Finset.sum_empty, hcard_eq, sub_self]
    | succ k ih =>
      intro z hcard hzpos
      set S := (eventTimeFinset t (fun _ ↦ true)).filter (· ≤ z) with hS_def
      have hs : S.Nonempty := Finset.card_pos.mp (by omega)
      set m := S.max' hs with hm_def
      set T := S.erase m with hT_def
      have hmS : m ∈ S := S.max'_mem hs
      have hmD : m ∈ eventTimeFinset t (fun _ ↦ true) := (Finset.mem_filter.mp hmS).1
      have hYpos : (atRiskCount t m : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (atRiskCount_pos_of_mem_eventTimeFinset hmD).ne'
      have hcardT : T.card = k := by
        rw [hT_def, Finset.card_erase_of_mem hmS, hcard]
        rfl
      have hgt : (Finset.univ.filter fun i ↦ z < t i) = Finset.univ.filter fun i ↦ m < t i :=
        filter_gt_eq_of_max t hs hm_def
      have hNpos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hnm_pos : 0 < ((Finset.univ.filter fun i ↦ m < t i).card : ℝ) := by
        have hkm := kaplanMeier_true_eq_card_div t z
        rwa [hkm, hgt, div_pos_iff_of_pos_right hNpos] at hzpos
      have hnm_ne : ((Finset.univ.filter fun i ↦ m < t i).card : ℝ) ≠ 0 := hnm_pos.ne'
      have hpart := atRiskCount_sub_eventCountAt_true t m
      have hpart_d : (eventCountAt t (fun _ ↦ true) m : ℝ) =
          (atRiskCount t m : ℝ) - ((Finset.univ.filter fun i ↦ m < t i).card : ℝ) := by
        linarith
      have hterm : (eventCountAt t (fun _ ↦ true) m : ℝ) /
            ((atRiskCount t m : ℝ) *
              ((atRiskCount t m : ℝ) - (eventCountAt t (fun _ ↦ true) m : ℝ))) =
          1 / ((Finset.univ.filter fun i ↦ m < t i).card : ℝ) - 1 / (atRiskCount t m : ℝ) := by
        rw [hpart, hpart_d]
        field_simp [hYpos, hnm_ne]
      rw [← Finset.insert_erase hmS, Finset.sum_insert (Finset.notMem_erase m S),
        ← hT_def, hgt, hterm]
      rcases T.eq_empty_or_nonempty with hTe | hTne
      · have hTe' : ((eventTimeFinset t (fun _ ↦ true)).filter (· ≤ z)).erase m = ∅ := by
          rwa [← hS_def, ← hT_def]
        have hYm : atRiskCount t m = Fintype.card ι :=
          atRiskCount_eq_card_of_erase_eq_empty t hs hm_def hTe'
        rw [hTe, Finset.sum_empty, add_zero, hYm]
      · set y := T.max' hTne with hy_def
        obtain ⟨hSy, hcard_y⟩ := filter_le_max_erase_eq t hs hm_def hTne hy_def
        rw [← hS_def, ← hT_def] at hSy
        have hy_le_z : y ≤ z :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (T.max'_mem hTne))).2
        have hypos : 0 < kaplanMeier t (fun _ ↦ true) y :=
          hzpos.trans_le (antitone_kaplanMeier t (fun _ ↦ true) hy_le_z)
        have hihy := ih y (by rw [hSy]; exact hcardT) hypos
        rw [← hSy, hihy, hcard_y]
        ring
  exact hmain _ x rfl hpos

/-- Under complete observation (`δ = fun _ ↦ true`, allowing arbitrary ties), wherever
`0 < kaplanMeier t (fun _ ↦ true) x`, Greenwood's variance estimator telescopes to the exact
binomial plug-in variance `kaplanMeier * (1 - kaplanMeier) / card ι`. -/
theorem greenwoodVar_true_eq {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → ℝ) {x : ℝ}
    (hpos : 0 < kaplanMeier t (fun _ ↦ true) x) :
    greenwoodVar t (fun _ ↦ true) x =
      kaplanMeier t (fun _ ↦ true) x * (1 - kaplanMeier t (fun _ ↦ true) x) /
        (Fintype.card ι : ℝ) := by
  have hNpos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hNne : (Fintype.card ι : ℝ) ≠ 0 := hNpos.ne'
  have hkm := kaplanMeier_true_eq_card_div t x
  have hnm_pos : 0 < ((Finset.univ.filter fun i ↦ x < t i).card : ℝ) := by
    rwa [hkm, div_pos_iff_of_pos_right hNpos] at hpos
  have hnm_ne : ((Finset.univ.filter fun i ↦ x < t i).card : ℝ) ≠ 0 := hnm_pos.ne'
  rw [greenwoodVar_def, sum_greenwood_true_eq t hpos, hkm]
  field_simp [hNne, hnm_ne]

/-- Measurability of `ω ↦ kaplanMeier (fun i ↦ T i ω) (fun _ ↦ true) x` for any finite measurable
sample family `T`. -/
@[fun_prop]
theorem measurable_kaplanMeier_true {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {T : ι → Ω → ℝ} (hT : ∀ i, Measurable (T i)) (x : ℝ) :
    Measurable fun ω ↦ kaplanMeier (fun i ↦ T i ω) (fun _ ↦ true) x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp_rw [kaplanMeier_of_isEmpty]
    exact measurable_const
  · simp_rw [kaplanMeier_true_eq_sum_indicator_div]
    refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).div_const _
    exact (measurable_const.indicator measurableSet_Ioi).comp (hT i)

/-- Almost-everywhere measurability of `ω ↦ kaplanMeier (fun i ↦ T i ω) (fun _ ↦ true) x` for any
finite a.e.-measurable sample family `T`. -/
@[fun_prop]
theorem aemeasurable_kaplanMeier_true {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {T : ι → Ω → ℝ} (hT : ∀ i, AEMeasurable (T i) P) (x : ℝ) :
    AEMeasurable (fun ω ↦ kaplanMeier (fun i ↦ T i ω) (fun _ ↦ true) x) P := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp_rw [kaplanMeier_of_isEmpty]
    exact aemeasurable_const
  · simp_rw [kaplanMeier_true_eq_sum_indicator_div]
    refine (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_).div_const _
    exact (measurable_const.indicator measurableSet_Ioi).comp_aemeasurable (hT i)

/-- Exact unbiasedness of the uncensored Kaplan–Meier estimator: for any nonempty finite family
`T` of random variables with common marginal law `μ`, its expectation equals `survivalFun μ x`. -/
theorem integral_kaplanMeier_true_eq_survivalFun {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {T : ι → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (T i) μ P) (x : ℝ) :
    ∫ ω, kaplanMeier (fun i ↦ T i ω) (fun _ ↦ true) x ∂P = survivalFun μ x := by
  let g : ℝ → ℝ := (Set.Ioi x).indicator (1 : ℝ → ℝ)
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Ioi
  have hg_int : Integrable g μ := by
    refine (integrable_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    dsimp only [g]
    by_cases hy : x < y <;> simp [hy]
  have hB_int : ∀ i, Integrable (g ∘ T i) P := fun i ↦ (hlaw i).integrable_comp hg_int
  have hB_eq : ∀ i, ∫ ω, g (T i ω) ∂P = survivalFun μ x := fun i ↦ by
    change ∫ ω, (g ∘ T i) ω ∂P = survivalFun μ x
    rw [(hlaw i).integral_comp hg_meas.aestronglyMeasurable,
      integral_indicator_one measurableSet_Ioi, survivalFun_eq_measureReal_Ioi]
  simp_rw [kaplanMeier_true_eq_sum_indicator_div, integral_div]
  change (∫ ω, ∑ i : ι, (g ∘ T i) ω ∂P) / (Fintype.card ι : ℝ) = survivalFun μ x
  rw [integral_finsetSum Finset.univ fun i _ ↦ hB_int i]
  change (∑ i : ι, ∫ ω, g (T i ω) ∂P) / (Fintype.card ι : ℝ) = survivalFun μ x
  simp_rw [hB_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_div_cancel_left₀ _ hcard

/-- Exact binomial variance of the uncensored Kaplan–Meier estimator under independent identically
distributed sampling with common marginal law `μ`. -/
theorem variance_kaplanMeier_true_eq {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {μ : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] {T : ι → Ω → ℝ}
    (hindep : iIndepFun T P) (hlaw : ∀ i, HasLaw (T i) μ P) (x : ℝ) :
    ProbabilityTheory.variance
        (fun ω ↦ kaplanMeier (fun i ↦ T i ω) (fun _ ↦ true) x) P =
      survivalFun μ x * (1 - survivalFun μ x) / (Fintype.card ι : ℝ) := by
  let g : ℝ → ℝ := (Set.Ioi x).indicator (1 : ℝ → ℝ)
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Ioi
  have hg_lp : MemLp g 2 μ := by
    refine MemLp.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
    dsimp only [g]
    by_cases hy : x < y <;> simp [hy]
  have hB_lp : ∀ i, MemLp (g ∘ T i) 2 P := fun i ↦ (hlaw i).memLp_comp hg_lp
  have hB_int_eq : ∀ i, ∫ ω, (g ∘ T i) ω ∂P = survivalFun μ x := fun i ↦ by
    rw [(hlaw i).integral_comp hg_meas.aestronglyMeasurable,
      integral_indicator_one measurableSet_Ioi, survivalFun_eq_measureReal_Ioi]
  have hB_var : ∀ i, ProbabilityTheory.variance (g ∘ T i) P =
      survivalFun μ x * (1 - survivalFun μ x) := fun i ↦ by
    rw [variance_eq_sub (hB_lp i), hB_int_eq i]
    have hsq : (g ∘ T i) ^ 2 = g ∘ T i := by
      ext ω
      simp only [Pi.pow_apply, Function.comp_apply, g]
      by_cases h : x < T i ω <;> simp [h]
    rw [hsq, hB_int_eq i]
    ring
  have hfn : (fun ω ↦ kaplanMeier (fun i ↦ T i ω) (fun _ ↦ true) x) =
      fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, g ∘ T i) ω := by
    ext ω
    rw [kaplanMeier_true_eq_sum_indicator_div, div_eq_inv_mul]
    simp [g]
  rw [hfn, variance_const_mul, IndepFun.variance_sum (fun i _ ↦ hB_lp i)]
  · simp_rw [hB_var, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hcard]
  · intro i _ j _ hij
    exact (hindep.indepFun hij).comp hg_meas hg_meas

end UncensoredReduction

end ProbabilityTheory
