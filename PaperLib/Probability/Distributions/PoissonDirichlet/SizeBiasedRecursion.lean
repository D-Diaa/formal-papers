module

public import PaperLib.Probability.Distributions.PoissonDirichlet.Defs
public import PaperLib.Probability.Distributions.PoissonDirichlet.LevyTail
public import PaperLib.Probability.Distributions.PoissonDirichlet.PitmanYorSubordination
public import Mathlib.Probability.Distributions.Beta

import PaperLib.Probability.Distributions.PoissonDirichlet.PoissonKingman
import PaperLib.Probability.Distributions.PoissonDirichlet.StableTilting
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Size-Biased Stick-Breaking Recursion for Gamma-Subordinated Poisson–Kingman Laws

Size-biased deletion, `stickJoin` insertion-rearrangement, and the Campbell–Mecke invariance
recursion for $\mathrm{PK}_{\theta/\alpha}(L_{\mathrm{gg}, \alpha})$:

1. **Deletion and insertion-rearrangement operators**: `stickJoin b u` inserting weight `b` ahead
   of rescaled weights `(1 - b) * u` and sorting by `TauCeti.decreasingRearrangement`, plus recovery
   of a strictly decreasing sequence `w ∈ infiniteSimplex` from deleting atom `m`.
2. **Ranked atom extraction with deletion**: `rankedAtomsSkip x η n` extracting the `(n + 1)`-st
   largest point of a counting measure `η` after deleting one copy of atom `x`, together with joint
   measurability and exact atom-sum evaluations.
3. **Mecke recursion**: for `0 < α < 1` and `0 < θ`, `pkGammaLaw (θ / α) (genGammaLevyTail α)`
   equals the image under `stickJoin` of `(betaMeasure (1 - α) (θ + α)).prod (pkGammaLaw
   ((θ + α) / α) (genGammaLevyTail α))`.

## Main declarations

- `PaperLib.ProbabilityTheory.stickJoin`, `PaperLib.ProbabilityTheory.stickJoin_def`,
  `PaperLib.ProbabilityTheory.measurable_stickJoin`
- `PaperLib.ProbabilityTheory.pkGammaLaw_genGammaLevyTail_recursion`
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Ranked-atom deletion, insertion-rearrangement, and measurability -/

section SizeBiasedOperators

private def skipIdx (m k : ℕ) : ℕ :=
  if k < m then k else k + 1

private lemma skipIdx_strictMono (m : ℕ) : StrictMono (skipIdx m) := by
  intro i j hij
  unfold skipIdx; split_ifs <;> omega

private lemma skipIdx_ne (m k : ℕ) : skipIdx m k ≠ m := by
  unfold skipIdx; split_ifs <;> omega

private lemma skipIdx_injective (m : ℕ) : Function.Injective (skipIdx m) :=
  (skipIdx_strictMono m).injective

private def rankedAtomsSkip (x : ℝ) (η : Measure ℝ) (n : ℕ) : ℝ :=
  sSup (insert 0 {a : ℝ | (n + 1 : ℝ≥0∞) + (if a ≤ x then 1 else 0) ≤ η (Ici a)})

private lemma measurable_rankedAtomsSkip (n : ℕ) :
    Measurable fun q : ℝ × Measure ℝ ↦ rankedAtomsSkip q.1 q.2 n := by
  refine measurable_of_Ioi fun r ↦ ?_
  let S (q : ℝ × Measure ℝ) : Set ℝ :=
    {a : ℝ | (n + 1 : ℝ≥0∞) + (if a ≤ q.1 then 1 else 0) ≤ q.2 (Ici a)}
  have hrat_mem (q : ℝ × Measure ℝ) {a : ℝ} (ha : a ∈ S q) (hra : r < a) :
      ∃ q' : ℚ, r < (q' : ℝ) ∧ (q' : ℝ) ∈ S q := by
    by_cases hax : a ≤ q.1
    · obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn hra
      refine ⟨q', hq1, le_trans ?_ (ha.trans (measure_mono (Ici_subset_Ici.mpr hq2.le)))⟩
      simp [hax, hq2.le.trans hax]
    · obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn (max_lt hra (not_le.mp hax))
      have hqx : ¬ (q' : ℝ) ≤ q.1 := not_le.mpr ((le_max_right r q.1).trans_lt hq1)
      refine ⟨q', (le_max_left r q.1).trans_lt hq1,
        le_trans ?_ (ha.trans (measure_mono (Ici_subset_Ici.mpr hq2.le)))⟩
      simp [hax, hqx]
  have hbdd_iff (q : ℝ × Measure ℝ) :
      BddAbove (insert (0 : ℝ) (S q)) ↔
        ∃ N : ℕ, q.1 < (N : ℝ) ∧ q.2 (Ici (N : ℝ)) < (n + 1 : ℝ≥0∞) := by
    constructor
    · rintro ⟨M, hM⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (max M q.1)
      have hNq : q.1 < (N : ℝ) := (le_max_right M q.1).trans_lt hN
      refine ⟨N, hNq, lt_of_not_ge fun hge ↦ ?_⟩
      have hmem : (N : ℝ) ∈ insert (0 : ℝ) (S q) := Or.inr <| by
        dsimp only [S, mem_ofPred_eq]; simp [not_le.mpr hNq, hge]
      linarith [hM hmem, (le_max_left M q.1).trans_lt hN]
    · rintro ⟨N, hNq, hN⟩
      refine ⟨max 0 (N : ℝ), fun a ha ↦ ?_⟩
      rcases ha with rfl | ha
      · exact le_max_left _ _
      · by_contra! hgt
        have hN_le : (N : ℝ) ≤ a := (le_max_right _ _).trans hgt.le
        have hax : ¬ a ≤ q.1 := not_le.mpr (hNq.trans_le hN_le)
        have ha_le : (n + 1 : ℝ≥0∞) ≤ q.2 (Ici (N : ℝ)) := by
          have ha' := ha
          dsimp only [S, mem_ofPred_eq] at ha'
          simp only [hax, ↓reduceIte, add_zero] at ha'
          exact ha'.trans (measure_mono (Ici_subset_Ici.mpr hN_le))
        exact not_lt_of_ge ha_le hN
  have heq_set : {q : ℝ × Measure ℝ | r < rankedAtomsSkip q.1 q.2 n} =
      if r < 0 then univ else
        (⋃ N : ℕ, {q : ℝ × Measure ℝ | q.1 < (N : ℝ) ∧ q.2 (Ici (N : ℝ)) < (n + 1 : ℝ≥0∞)}) ∩
          (⋃ q' : ℚ, ⋃ (_ : r < (q' : ℝ)),
            {q : ℝ × Measure ℝ | (n + 1 : ℝ≥0∞) + (if (q' : ℝ) ≤ q.1 then 1 else 0) ≤
              q.2 (Ici (q' : ℝ))}) := by
    split_ifs with hr0
    · ext q; simp only [mem_ofPred_eq, mem_univ, iff_true, rankedAtomsSkip]
      by_cases hbdd : BddAbove (insert (0 : ℝ) (S q))
      · exact hr0.trans_le (le_csSup hbdd (mem_insert 0 _))
      · rw [Real.sSup_of_not_bddAbove hbdd]; exact hr0
    · push Not at hr0
      ext q
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, rankedAtomsSkip]
      constructor
      · intro hlt
        have hbdd : BddAbove (insert (0 : ℝ) (S q)) := by
          by_contra hnb
          rw [Real.sSup_of_not_bddAbove hnb] at hlt
          linarith
        refine ⟨(hbdd_iff q).mp hbdd, ?_⟩
        obtain ⟨a, ha, hra⟩ := (lt_csSup_iff hbdd (insert_nonempty 0 _)).mp hlt
        rcases ha with rfl | ha
        · linarith
        · obtain ⟨q', hq1, hq2⟩ := hrat_mem q ha hra
          exact ⟨q', hq1, hq2⟩
      · rintro ⟨hbdd_ex, q', hq1, hq2⟩
        exact lt_csSup_of_lt ((hbdd_iff q).mpr hbdd_ex) (Or.inr hq2) hq1
  change MeasurableSet {q : ℝ × Measure ℝ | r < rankedAtomsSkip q.1 q.2 n}
  rw [heq_set]
  split_ifs
  · exact MeasurableSet.univ
  · refine MeasurableSet.inter
      (MeasurableSet.iUnion fun N ↦ (measurableSet_lt measurable_fst measurable_const).inter
        (measurableSet_lt ((Measure.measurable_coe measurableSet_Ici).comp measurable_snd)
          measurable_const))
      (MeasurableSet.iUnion fun q' ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_le ?_ ?_)
    · have hm_ite : Measurable fun q : ℝ × Measure ℝ ↦
          if (q' : ℝ) ≤ q.1 then (1 : ℝ≥0∞) else 0 :=
        Measurable.ite (measurableSet_le measurable_const measurable_fst)
          measurable_const measurable_const
      exact Measurable.const_add hm_ite (n + 1 : ℝ≥0∞)
    · exact (Measure.measurable_coe measurableSet_Ici).comp measurable_snd

private lemma sum_dirac_Ici_of_strictAnti {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Tendsto a atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    (Measure.sum fun k : ℕ ↦ Measure.dirac (a k)) (Ici r) =
      ((Finset.filter (fun k ↦ r ≤ a k)
        (Finset.range (Classical.choose (Metric.tendsto_atTop.mp ha_lim r hr)))).card : ℝ≥0∞) := by
  let N := Classical.choose (Metric.tendsto_atTop.mp ha_lim r hr)
  have hN : ∀ k ≥ N, dist (a k) 0 < r :=
    Classical.choose_spec (Metric.tendsto_atTop.mp ha_lim r hr)
  rw [Measure.sum_apply _ measurableSet_Ici]
  have hterm (k : ℕ) : Measure.dirac (a k) (Ici r) =
      if r ≤ a k then (1 : ℝ≥0∞) else 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Ici]
    by_cases h : r ≤ a k <;> simp [h]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ ?_]
  · rw [Finset.sum_boole, Finset.card_filter]
  · have hge : N ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
    have hlt := hN k hge
    rw [Real.dist_eq, sub_zero, abs_of_pos (ha_pos k)] at hlt
    simp [not_le.mpr hlt]

private lemma rankedAtomsSkip_sum_dirac_self {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_anti : StrictAnti a) (ha_lim : Tendsto a atTop (𝓝 0)) (m n : ℕ) :
    rankedAtomsSkip (a m) (Measure.sum fun k : ℕ ↦ Measure.dirac (a k)) n =
      a (skipIdx m n) := by
  let η := Measure.sum fun k : ℕ ↦ Measure.dirac (a k)
  let S : Set ℝ := {r : ℝ | (n + 1 : ℝ≥0∞) + (if r ≤ a m then 1 else 0) ≤ η (Ici r)}
  have h_le_of_mem {r : ℝ} (hr : r ∈ S) : r ≤ a (skipIdx m n) := by
    by_contra! hgt
    have hr_pos : 0 < r := (ha_pos _).trans hgt
    change (n + 1 : ℝ≥0∞) + (if r ≤ a m then 1 else 0) ≤ η (Ici r) at hr
    rw [show η (Ici r) = _ from sum_dirac_Ici_of_strictAnti ha_pos ha_lim hr_pos] at hr
    let N := Classical.choose (Metric.tendsto_atTop.mp ha_lim r hr_pos)
    let F := Finset.filter (fun k ↦ r ≤ a k) (Finset.range N)
    by_cases hrm : r ≤ a m
    · simp only [hrm, ↓reduceIte] at hr
      have hcard : n + 2 ≤ F.card := by exact_mod_cast hr
      have hsub : F ⊆ Finset.range (skipIdx m n) := by
        intro k hk
        have hkr : r ≤ a k := (Finset.mem_filter.mp hk).2
        rw [Finset.mem_range]; by_contra! hge
        linarith [ha_anti.antitone hge]
      have hle_card := Finset.card_le_card hsub
      rw [Finset.card_range] at hle_card
      have hsucc_le : skipIdx m n ≤ n + 1 := by unfold skipIdx; split_ifs <;> omega
      omega
    · simp only [hrm, ↓reduceIte, add_zero] at hr
      have hcard : n + 1 ≤ F.card := by exact_mod_cast hr
      by_cases hm_lt : m < skipIdx m n
      · have hm_le_n : m ≤ n := by
          unfold skipIdx at hm_lt; split_ifs at hm_lt with hlt <;> omega
        have hsucc_eq : skipIdx m n = n + 1 := by
          unfold skipIdx; rw [ite_eq_right (by omega)]
        have hsub : F ⊆ Finset.erase (Finset.range (n + 1)) m := by
          intro k hk
          have hkr : r ≤ a k := (Finset.mem_filter.mp hk).2
          refine Finset.mem_erase.mpr ⟨fun hkm ↦ hrm (hkm ▸ hkr), Finset.mem_range.mpr ?_⟩
          by_contra! hge
          have hge2 : skipIdx m n ≤ k := by omega
          linarith [ha_anti.antitone hge2]
        have hle_card := (Finset.card_le_card hsub).trans_lt
          (Finset.card_erase_lt_of_mem (Finset.mem_range.mpr (by omega : m < n + 1)))
        rw [Finset.card_range] at hle_card
        omega
      · have hle_m : skipIdx m n ≤ m := not_lt.mp hm_lt
        have hn_lt_m : n < m := by
          unfold skipIdx at hle_m; split_ifs at hle_m with hlt <;> omega
        have hsucc_eq : skipIdx m n = n := by
          unfold skipIdx; rw [ite_eq_left hn_lt_m]
        have hsub : F ⊆ Finset.range n := by
          intro k hk
          have hkr : r ≤ a k := (Finset.mem_filter.mp hk).2
          rw [Finset.mem_range]; by_contra! hge
          have hge2 : skipIdx m n ≤ k := by omega
          linarith [ha_anti.antitone hge2]
        have hle_card := Finset.card_le_card hsub
        rw [Finset.card_range] at hle_card
        omega
  have hmem_self : a (skipIdx m n) ∈ S := by
    have hpos := ha_pos (skipIdx m n)
    change (n + 1 : ℝ≥0∞) + (if a (skipIdx m n) ≤ a m then 1 else 0) ≤ η (Ici (a (skipIdx m n)))
    rw [sum_dirac_Ici_of_strictAnti ha_pos ha_lim hpos]
    let N := Classical.choose (Metric.tendsto_atTop.mp ha_lim (a (skipIdx m n)) hpos)
    have hN := Classical.choose_spec (Metric.tendsto_atTop.mp ha_lim (a (skipIdx m n)) hpos)
    let F := Finset.filter (fun k ↦ a (skipIdx m n) ≤ a k) (Finset.range N)
    by_cases hma : a (skipIdx m n) ≤ a m
    · simp only [hma, ↓reduceIte]
      have hsub : insert m ((Finset.range (n + 1)).image (skipIdx m)) ⊆ F := by
        intro k hk
        rcases Finset.mem_insert.mp hk with hkm | hk
        · rw [hkm]
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hma⟩
          by_contra! hge
          have hlt := hN m hge
          rw [Real.dist_eq, sub_zero, abs_of_pos (ha_pos m)] at hlt
          linarith
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
          have hj_le : skipIdx m j ≤ skipIdx m n :=
            (skipIdx_strictMono m).monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          have hja : a (skipIdx m n) ≤ a (skipIdx m j) := ha_anti.antitone hj_le
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hja⟩
          by_contra! hge
          have hlt := hN _ hge
          rw [Real.dist_eq, sub_zero, abs_of_pos (ha_pos _)] at hlt
          linarith
      have hnotmem : m ∉ (Finset.range (n + 1)).image (skipIdx m) := by simp [skipIdx_ne]
      have hcard_eq : (insert m ((Finset.range (n + 1)).image (skipIdx m))).card = n + 2 := by
        rw [Finset.card_insert_of_notMem hnotmem,
          Finset.card_image_of_injective _ (skipIdx_injective m), Finset.card_range]
      have hle := Finset.card_le_card hsub
      rw [hcard_eq] at hle
      exact_mod_cast hle
    · simp only [hma, ↓reduceIte, add_zero]
      have hsub2 : (Finset.range (n + 1)).image (skipIdx m) ⊆ F := fun k hk ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
        have hj_le : skipIdx m j ≤ skipIdx m n :=
          (skipIdx_strictMono m).monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        have hja : a (skipIdx m n) ≤ a (skipIdx m j) := ha_anti.antitone hj_le
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hja⟩
        by_contra! hge
        have hlt := hN _ hge
        rw [Real.dist_eq, sub_zero, abs_of_pos (ha_pos _)] at hlt
        linarith
      have hle := Finset.card_le_card hsub2
      rw [Finset.card_image_of_injective _ (skipIdx_injective m), Finset.card_range] at hle
      exact_mod_cast hle
  have hbdd : BddAbove (insert (0 : ℝ) S) :=
    ⟨a (skipIdx m n), fun r hr ↦ hr.elim (fun h ↦ h ▸ (ha_pos _).le) h_le_of_mem⟩
  exact le_antisymm
    (csSup_le (insert_nonempty 0 S) fun r hr ↦ hr.elim (fun h ↦ h ▸ (ha_pos _).le) h_le_of_mem)
    (le_csSup hbdd (Or.inr hmem_self))

private lemma rankedAtomsSkip_sum_dirac_add_dirac {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_anti : StrictAnti a) (ha_lim : Tendsto a atTop (𝓝 0)) (x : ℝ) (n : ℕ) :
    rankedAtomsSkip x ((Measure.sum fun k : ℕ ↦ Measure.dirac (a k)) + Measure.dirac x) n =
      a n := by
  let η := (Measure.sum fun k : ℕ ↦ Measure.dirac (a k)) + Measure.dirac x
  let S : Set ℝ := {r : ℝ | (n + 1 : ℝ≥0∞) + (if r ≤ x then 1 else 0) ≤ η (Ici r)}
  have hη_Ici (r : ℝ) : η (Ici r) =
      (Measure.sum fun k : ℕ ↦ Measure.dirac (a k)) (Ici r) + (if r ≤ x then 1 else 0) := by
    simp only [η, add_apply, Measure.dirac_apply' _ measurableSet_Ici, indicator_apply, mem_Ici,
      Pi.one_apply]
  have h_le_of_mem {r : ℝ} (hr : r ∈ S) : r ≤ a n := by
    by_contra! hgt
    have hr_pos : 0 < r := (ha_pos n).trans hgt
    change (n + 1 : ℝ≥0∞) + (if r ≤ x then 1 else 0) ≤ η (Ici r) at hr
    rw [hη_Ici, sum_dirac_Ici_of_strictAnti ha_pos ha_lim hr_pos] at hr
    let N := Classical.choose (Metric.tendsto_atTop.mp ha_lim r hr_pos)
    let F := Finset.filter (fun k ↦ r ≤ a k) (Finset.range N)
    have hsub : F ⊆ Finset.range n := by
      intro k hk
      have hkr : r ≤ a k := (Finset.mem_filter.mp hk).2
      rw [Finset.mem_range]; by_contra! hge
      linarith [ha_anti.antitone hge]
    have hle_card := Finset.card_le_card hsub
    rw [Finset.card_range] at hle_card
    split_ifs at hr with hrx
    · have hcard : n + 2 ≤ F.card + 1 := by exact_mod_cast hr
      omega
    · have hcard : n + 1 ≤ F.card + 0 := by exact_mod_cast hr
      omega
  have hmem_self : a n ∈ S := by
    have hpos := ha_pos n
    change (n + 1 : ℝ≥0∞) + (if a n ≤ x then 1 else 0) ≤ η (Ici (a n))
    rw [hη_Ici, sum_dirac_Ici_of_strictAnti ha_pos ha_lim hpos]
    let N := Classical.choose (Metric.tendsto_atTop.mp ha_lim (a n) hpos)
    have hN := Classical.choose_spec (Metric.tendsto_atTop.mp ha_lim (a n) hpos)
    let F := Finset.filter (fun k ↦ a n ≤ a k) (Finset.range N)
    have hsub : Finset.range (n + 1) ⊆ F := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ha_anti.antitone hkn⟩
      by_contra! hge
      have hlt := hN k hge
      rw [Real.dist_eq, sub_zero, abs_of_pos (ha_pos k)] at hlt
      linarith [ha_anti.antitone hkn]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    have hcard_le : (n + 1 : ℝ≥0∞) ≤ (F.card : ℝ≥0∞) := by exact_mod_cast hle
    exact add_le_add_left hcard_le _
  have hbdd : BddAbove (insert (0 : ℝ) S) :=
    ⟨a n, fun r hr ↦ hr.elim (fun h ↦ h ▸ (ha_pos n).le) h_le_of_mem⟩
  exact le_antisymm
    (csSup_le (insert_nonempty 0 S) fun r hr ↦ hr.elim (fun h ↦ h ▸ (ha_pos n).le) h_le_of_mem)
    (le_csSup hbdd (Or.inr hmem_self))

private def massOf (η : Measure ℝ) : ℝ :=
  (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal u ∂η).toReal

private lemma measurable_massOf : Measurable massOf := by
  have heq : massOf = fun η : Measure ℝ ↦
      (∫⁻ u, (Ioi (0 : ℝ)).indicator ENNReal.ofReal u ∂η).toReal := by
    ext η; rw [massOf, ← lintegral_indicator measurableSet_Ioi]
  rw [heq]
  exact ENNReal.measurable_toReal.comp
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.indicator measurableSet_Ioi))

private lemma massOf_sum_dirac {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (hsum : Summable a) :
    massOf (Measure.sum fun k : ℕ ↦ Measure.dirac (a k)) = ∑' k, a k := by
  rw [massOf, ← lintegral_indicator measurableSet_Ioi, lintegral_sum_measure]
  have hterm (k : ℕ) :
      ∫⁻ u, (Ioi (0 : ℝ)).indicator ENNReal.ofReal u ∂Measure.dirac (a k) =
        ENNReal.ofReal (a k) := by
    rw [lintegral_dirac' _ (ENNReal.measurable_ofReal.indicator measurableSet_Ioi),
      indicator_of_mem (mem_Ioi.mpr (ha_pos k))]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (ha_pos k).le) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ (ha_pos k).le)]

private lemma massOf_sum_dirac_add_dirac {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (hsum : Summable a)
    {x : ℝ} (hx : 0 < x) :
    massOf ((Measure.sum fun k : ℕ ↦ Measure.dirac (a k)) + Measure.dirac x) =
      (∑' k, a k) + x := by
  rw [massOf, ← lintegral_indicator measurableSet_Ioi, lintegral_add_measure,
    lintegral_dirac' _ (ENNReal.measurable_ofReal.indicator measurableSet_Ioi),
    indicator_of_mem (mem_Ioi.mpr hx)]
  have h1 : ∫⁻ u, (Ioi (0 : ℝ)).indicator ENNReal.ofReal u
        ∂(Measure.sum fun k : ℕ ↦ Measure.dirac (a k)) =
      ENNReal.ofReal (∑' k, a k) := by
    rw [lintegral_sum_measure]
    have hterm (k : ℕ) :
        ∫⁻ u, (Ioi (0 : ℝ)).indicator ENNReal.ofReal u ∂Measure.dirac (a k) =
          ENNReal.ofReal (a k) := by
      rw [lintegral_dirac' _ (ENNReal.measurable_ofReal.indicator measurableSet_Ioi),
        indicator_of_mem (mem_Ioi.mpr (ha_pos k))]
    simp_rw [hterm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (ha_pos k).le) hsum).symm
  rw [h1, ← ENNReal.ofReal_add (tsum_nonneg fun k ↦ (ha_pos k).le) hx.le,
    ENNReal.toReal_ofReal (add_nonneg (tsum_nonneg fun k ↦ (ha_pos k).le) hx.le)]

private def deleteRenorm (w : ℕ → ℝ) (m : ℕ) : ℕ → ℝ :=
  TauCeti.decreasingRearrangement (fun k : ℕ ↦ w (skipIdx m k) / (1 - w m))

private def consSeq (b : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => b
  | k + 1 => u k

/-- Insert-and-rearrange stick-breaking operator `stickJoin b u` taking the decreasing
rearrangement of `(b, (1 - b) * u 0, (1 - b) * u 1, ...)`. -/
def stickJoin (b : ℝ) (u : ℕ → ℝ) : ℕ → ℝ :=
  TauCeti.decreasingRearrangement (consSeq b (fun k ↦ (1 - b) * u k))

/-- Defining equation for `PaperLib.ProbabilityTheory.stickJoin`. -/
theorem stickJoin_def (b : ℝ) (u : ℕ → ℝ) :
    stickJoin b u = TauCeti.decreasingRearrangement (fun k : ℕ ↦
      match k with | 0 => b | j + 1 => (1 - b) * u j) := by
  unfold stickJoin
  congr 1

/-- Joint product Borel measurability of `stickJoin`. -/
@[fun_prop]
theorem measurable_stickJoin : Measurable (Function.uncurry stickJoin) := by
  refine measurable_decreasingRearrangement_pi.comp (measurable_pi_iff.mpr fun k ↦ ?_)
  cases k with
  | zero => exact measurable_fst
  | succ j =>
    exact (measurable_const.sub measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd)

private lemma stickJoin_of_strictAnti_mem_infiniteSimplex {w : ℕ → ℝ}
    (hw : w ∈ infiniteSimplex) (hanti : StrictAnti w) (m : ℕ) :
    stickJoin (w m) (deleteRenorm w m) = w := by
  rw [mem_infiniteSimplex_iff] at hw
  have hw_pos (k : ℕ) : 0 < w k := by
    by_contra! hle
    have h1 : w (k + 1) < w k := hanti (Nat.lt_succ_self k)
    linarith [hw.1 (k + 1)]
  have hrem_pos : 0 < 1 - w m := by
    have hpair : w m + w (m + 1) ≤ ∑' k, w k := by
      have hsub := hw.2.summable.sum_le_tsum ({m, m + 1} : Finset ℕ) (fun _ _ ↦ hw.1 _)
      rwa [Finset.sum_pair (by omega)] at hsub
    rw [hw.2.tsum_eq] at hpair
    linarith [hw_pos (m + 1)]
  have hdel_eq : deleteRenorm w m = fun k : ℕ ↦ w (skipIdx m k) / (1 - w m) := by
    refine decreasingRearrangement_of_antitone
      (fun k ↦ div_nonneg (hw.1 _) hrem_pos.le) ?_
    intro i j hij
    exact div_le_div_of_nonneg_right
      (hanti.antitone ((skipIdx_strictMono m).monotone hij)) hrem_pos.le
  let e_m : Option ℕ ≃ ℕ :=
    { toFun := fun o ↦ match o with | none => m | some k => skipIdx m k
      invFun := fun k ↦ if k = m then none else some (if k < m then k else k - 1)
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some k =>
          dsimp only
          rw [ite_eq_right (skipIdx_ne m k)]
          unfold skipIdx
          by_cases hk : k < m
          · rw [ite_eq_left hk, ite_eq_left hk]
          · have hk2 : ¬ k + 1 < m := by omega
            rw [ite_eq_right hk, ite_eq_right hk2]
            simp
      right_inv := fun k ↦ by
        dsimp only
        split_ifs with h1 h2
        · exact h1.symm
        · dsimp only; unfold skipIdx; rw [ite_eq_left h2]
        · have hm_lt : m < k := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1)
          dsimp only; unfold skipIdx; rw [ite_eq_right (by omega)]; omega }
  let e_opt : Option ℕ ≃ ℕ :=
    { toFun := fun o ↦ match o with | none => 0 | some k => k + 1
      invFun := fun k ↦ match k with | 0 => none | k + 1 => some k
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun k ↦ by cases k <;> rfl }
  have hcases : consSeq (w m) (fun k ↦ (1 - w m) * deleteRenorm w m k) ∘ e_opt = w ∘ e_m := by
    ext o
    cases o with
    | none => simp [e_opt, e_m, consSeq]
    | some k =>
      simp only [Function.comp_apply, e_opt, e_m, Equiv.coe_fn_mk, consSeq, hdel_eq]
      exact mul_div_cancel₀ _ hrem_pos.ne'
  let e_comb : ℕ ≃ ℕ := e_opt.symm.trans e_m
  have hcomp_eq : consSeq (w m) (fun k ↦ (1 - w m) * deleteRenorm w m k) = w ∘ e_comb := by
    ext k
    have hk := congrFun hcases (e_opt.symm k)
    simpa [Function.comp_apply, e_comb] using hk
  rw [stickJoin, hcomp_eq, decreasingRearrangement_comp_equiv e_comb w,
    decreasingRearrangement_of_antitone hw.1 hanti.antitone]

end SizeBiasedOperators

/-! ### Section 2: Campbell–Mecke invariance recursion for `pkGammaLaw` -/

section MeckeRecursion

private lemma isProbabilityMeasure_expOne : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_gammaMeasure one_pos one_pos

private lemma measurable_tsum_nonneg {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ}
    (hf : ∀ n, Measurable (f n)) (hf0 : ∀ n x, 0 ≤ f n x) :
    Measurable fun x ↦ ∑' n, f n x := by
  have heq : (fun x ↦ ∑' n, f n x) = fun x ↦ (∑' n : ℕ, ENNReal.ofReal (f n x)).toReal := by
    ext x
    by_cases hs : Summable fun n ↦ f n x
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hf0 n x) hs,
        ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ hf0 n x)]
    · rw [tsum_eq_zero_of_not_summable hs]
      have htop : (∑' n : ℕ, ENNReal.ofReal (f n x)) = ∞ := by
        by_contra hnt
        have hst := ENNReal.summable_toReal hnt
        simp only [ENNReal.toReal_ofReal (hf0 _ _)] at hst; exact hs hst
      simp [htop]
  rw [heq]
  exact ENNReal.measurable_toReal.comp <| Measurable.tsum fun n ↦
    ENNReal.measurable_ofReal.comp (hf n)

private def jumpPointProcess (L : ℝ → ℝ) (t : ℝ) (e : ℕ → ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ Measure.dirac (levyTailInv L (expArrival e k / t))

private def jumpTotal (L : ℝ → ℝ) (t : ℝ) (e : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, levyTailInv L (expArrival e k / t)

private lemma measurable_jumpPointProcess {L : ℝ → ℝ} (hL : IsLevyTail L) (t : ℝ) :
    Measurable (jumpPointProcess L t) := by
  refine Measure.measurable_measure.mpr fun s hs ↦ ?_
  have hev (e : ℕ → ℝ) : jumpPointProcess L t e s =
      ∑' k : ℕ, s.indicator 1 (levyTailInv L (expArrival e k / t)) := by
    rw [jumpPointProcess, Measure.sum_apply _ hs]
    exact tsum_congr fun k ↦ Measure.dirac_apply' _ hs
  simp_rw [hev]
  exact Measurable.tsum fun k ↦ (measurable_const.indicator hs).comp
    (hL.measurable_levyTailInv.comp ((measurable_expArrival k).div measurable_const))

private lemma measurable_jumpTotal {L : ℝ → ℝ} (hL : IsLevyTail L) :
    Measurable fun p : ℝ × (ℕ → ℝ) ↦ jumpTotal L p.1 p.2 :=
  measurable_tsum_nonneg
    (fun k ↦ hL.measurable_levyTailInv.comp
      ((measurable_expArrival k |>.comp measurable_snd).div measurable_fst))
    (fun _ _ ↦ hL.levyTailInv_nonneg _)

private lemma isPoissonRandomMeasure_jumpPointProcess {L : ℝ → ℝ} (hL : IsLevyTail L)
    {t : ℝ} (ht : 0 < t) :
    IsPoissonRandomMeasure (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
      (jumpPointProcess L t) (ENNReal.ofReal t • levyTailMeasure L) := by
  let ψ : ℝ → ℝ := fun y ↦ levyTailInv L (y / t)
  have hψ : Measurable ψ := hL.measurable_levyTailInv.comp (measurable_id.div measurable_const)
  have hmap := isPoissonRandomMeasure_expArrival.map hψ
  have hmeas_eq : (fun e : ℕ → ℝ ↦
        (Measure.sum fun n : ℕ ↦ Measure.dirac (expArrival e n)).map ψ) =
      jumpPointProcess L t := by
    ext e s hs
    rw [Measure.map_apply hψ hs, Measure.sum_apply _ (hψ hs), jumpPointProcess,
      Measure.sum_apply _ hs]
    exact tsum_congr fun n ↦ by rw [Measure.dirac_apply' _ (hψ hs), Measure.dirac_apply' _ hs]; rfl
  have hdiv_map : ((volume : Measure ℝ).restrict (Ioi 0)).map (fun y : ℝ ↦ y / t) =
      ENNReal.ofReal t • (volume : Measure ℝ).restrict (Ioi 0) := by
    have heq_mul : (fun y : ℝ ↦ y / t) = (t⁻¹ * ·) := funext fun y ↦ by rw [div_eq_inv_mul]
    rw [heq_mul]
    ext s hs
    have hpre : (t⁻¹ * ·) ⁻¹' s ∩ Ioi (0 : ℝ) = (t⁻¹ * ·) ⁻¹' (s ∩ Ioi 0) := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_Ioi]
      exact ⟨fun ⟨hys, hy⟩ ↦ ⟨hys, mul_pos (inv_pos.mpr ht) hy⟩,
        fun ⟨hys, hy⟩ ↦ ⟨hys, pos_of_mul_pos_right hy (inv_nonneg.mpr ht.le)⟩⟩
    rw [Measure.map_apply (measurable_const_mul t⁻¹) hs, Measure.restrict_apply' measurableSet_Ioi,
      hpre, ← Measure.map_apply (measurable_const_mul t⁻¹) (hs.inter measurableSet_Ioi),
      Real.map_volume_mul_left (inv_ne_zero ht.ne'), smul_apply, smul_eq_mul, smul_apply,
      smul_eq_mul, Measure.restrict_apply' measurableSet_Ioi, inv_inv, abs_of_pos ht]
  have hint_eq : ((volume : Measure ℝ).restrict (Ioi 0)).map ψ =
      ENNReal.ofReal t • levyTailMeasure L := by
    have hm_div : Measurable fun y : ℝ ↦ y / t := by fun_prop
    have hcomp : ψ = levyTailInv L ∘ fun y : ℝ ↦ y / t := rfl
    rw [hcomp, ← Measure.map_map hL.measurable_levyTailInv hm_div,
      hdiv_map, Measure.map_smul, levyTailMeasure_def]
    exact hL.measurable_levyTailInv.aemeasurable
  rwa [hmeas_eq, hint_eq] at hmap

private def atomWeightsSkip (x : ℝ) (η : Measure ℝ) (k : ℕ) : ℝ :=
  rankedAtomsSkip x η k / (massOf η - x)

private lemma measurable_atomWeightsSkip_pi :
    Measurable fun q : ℝ × Measure ℝ ↦ atomWeightsSkip q.1 q.2 :=
  measurable_pi_iff.mpr fun k ↦
    (measurable_rankedAtomsSkip k).div ((measurable_massOf.comp measurable_snd).sub measurable_fst)

/-- **Size-biased stick-breaking recursion for Gamma-subordinated generalized gamma weights.**
For `0 < α < 1` and `0 < θ`, `pkGammaLaw (θ / α) (genGammaLevyTail α)` equals the pushforward
under `stickJoin` of `(betaMeasure (1 - α) (θ + α)).prod (pkGammaLaw ((θ + α) / α)
(genGammaLevyTail α))`. -/
theorem pkGammaLaw_genGammaLevyTail_recursion {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) :
    pkGammaLaw (θ / α) (genGammaLevyTail α) =
      ((betaMeasure (1 - α) (θ + α)).prod
          (pkGammaLaw ((θ + α) / α) (genGammaLevyTail α))).map
        (fun q : ℝ × (ℕ → ℝ) ↦ stickJoin q.1 q.2) := by
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure (1 : ℝ)) := fun _ ↦ isProbabilityMeasure_expOne
  let r := θ / α
  let r1 := (θ + α) / α
  have hr : 0 < r := div_pos hθ hα0
  have hr1 : 0 < r1 := div_pos (add_pos hθ hα0) hα0
  have hθa_pos : 0 < θ + α := add_pos hθ hα0
  have h1a_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hr1_eq : r1 = r + 1 := by dsimp [r, r1]; field_simp [hα0.ne']
  let L := genGammaLevyTail α
  have hL := isLevyTail_genGammaLevyTail hα0 hα1
  have hsum_nat := summable_levyTailInv_genGammaLevyTail hα0 hα1
  let P_E := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
  let _ : IsProbabilityMeasure (gammaMeasure r 1) := isProbabilityMeasure_gammaMeasure hr one_pos
  let _ : IsProbabilityMeasure (gammaMeasure r1 1) := isProbabilityMeasure_gammaMeasure hr1 one_pos
  let _ : IsProbabilityMeasure (gammaMeasure (θ + α) 1) :=
    isProbabilityMeasure_gammaMeasure hθa_pos one_pos
  let _ : IsProbabilityMeasure (betaMeasure (1 - α) (θ + α)) :=
    isProbabilityMeasureBeta h1a_pos hθa_pos
  let _ : IsProbabilityMeasure (pkGammaLaw r1 L) := isProbabilityMeasure_pkGammaLaw hr1 hL
  refine Measure.ext fun s hs ↦ ?_
  let G : (ℕ → ℝ) → ℝ≥0∞ := s.indicator (1 : (ℕ → ℝ) → ℝ≥0∞)
  have hG : Measurable G := measurable_const.indicator hs
  have hm_stick_prod : Measurable fun q : ℝ × (ℕ → ℝ) ↦ stickJoin q.1 q.2 := measurable_stickJoin
  have hLHS_id : pkGammaLaw r L s = ∫⁻ w, G w ∂pkGammaLaw r L :=
    (lintegral_indicator_one hs).symm
  have hRHS_id :
      (((betaMeasure (1 - α) (θ + α)).prod (pkGammaLaw r1 L)).map
          fun q : ℝ × (ℕ → ℝ) ↦ stickJoin q.1 q.2) s =
        ∫⁻ q, G (stickJoin q.1 q.2) ∂((betaMeasure (1 - α) (θ + α)).prod (pkGammaLaw r1 L)) := by
    rw [Measure.map_apply hm_stick_prod hs, ← lintegral_indicator_one (hm_stick_prod hs)]
    rfl
  rw [hLHS_id, hRHS_id]
  let g : ℝ × Measure ℝ → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (q.1 / massOf q.2) * G (stickJoin (q.1 / massOf q.2) (atomWeightsSkip q.1 q.2))
  have hg_meas : Measurable g := by
    have hm_rat : Measurable fun q : ℝ × Measure ℝ ↦ q.1 / massOf q.2 :=
      measurable_fst.div (measurable_massOf.comp measurable_snd)
    have hm_sj : Measurable fun q : ℝ × Measure ℝ ↦
        stickJoin (q.1 / massOf q.2) (atomWeightsSkip q.1 q.2) :=
      measurable_stickJoin.comp (hm_rat.prodMk measurable_atomWeightsSkip_pi)
    exact (ENNReal.measurable_ofReal.comp hm_rat).mul (hG.comp hm_sj)
  have hLHS_mecke :
      (∫⁻ w, G w ∂pkGammaLaw r L) =
        ∫⁻ t, ∫⁻ x, ∫⁻ e, g (x, jumpPointProcess L t e + Measure.dirac x) ∂P_E
          ∂(ENNReal.ofReal t • levyTailMeasure L) ∂gammaMeasure r 1 := by
    have hprod := lintegral_prod (μ := gammaMeasure r 1) (ν := P_E)
      (fun p : ℝ × (ℕ → ℝ) ↦ G (pkGammaWeight L p))
      (hG.comp (measurable_pkGammaWeight_pi hL)).aemeasurable
    rw [pkGammaLaw_def, lintegral_map hG (measurable_pkGammaWeight_pi hL), hprod]
    refine lintegral_congr_ae ((ae_pos_gammaMeasure r 1).mono fun t (ht : 0 < t) ↦ ?_)
    have hae_e :
        (fun e : ℕ → ℝ ↦ G (pkGammaWeight L (t, e))) =ᵐ[P_E]
          fun e : ℕ → ℝ ↦ ∫⁻ x, g (x, jumpPointProcess L t e) ∂jumpPointProcess L t e := by
      filter_upwards [ae_pos_expArrival, ae_tendsto_expArrival_div_atTop] with e he_pos he_div
      have he_sum : Summable fun k : ℕ ↦ levyTailInv L (expArrival e k / t) :=
        hL.summable_levyTailInv_div_of_summable_nat hsum_nat ht he_div
      let a : ℕ → ℝ := fun k ↦ levyTailInv L (expArrival e k / t)
      have ha_pos (k : ℕ) : 0 < a k := hL.levyTailInv_pos (div_pos (expArrival_pos he_pos k) ht)
      have ha_anti : StrictAnti a := fun m n hmn ↦
        hL.strictAntiOn_levyTailInv (div_pos (expArrival_pos he_pos m) ht)
          (div_pos (expArrival_pos he_pos n) ht)
          (div_lt_div_of_pos_right (strictMono_expArrival he_pos hmn) ht)
      have ha_lim : Tendsto a atTop (𝓝 0) := he_sum.tendsto_atTop_zero
      let w := pkGammaWeight L (t, e)
      have hw : w ∈ infiniteSimplex := pkGammaWeight_mem_infiniteSimplex hL ht he_pos he_sum
      have hw' := mem_infiniteSimplex_iff.mp hw
      have hw_anti : StrictAnti w := strictAnti_pkGammaWeight hL ht he_pos he_sum
      have hmass_eq : massOf (jumpPointProcess L t e) = ∑' k, a k :=
        massOf_sum_dirac ha_pos he_sum
      have hS_pos : 0 < ∑' k, a k := he_sum.tsum_pos (fun k ↦ (ha_pos k).le) 0 (ha_pos 0)
      have hterm_eq (m : ℕ) : g (a m, jumpPointProcess L t e) = ENNReal.ofReal (w m) * G w := by
        have hwm : a m / massOf (jumpPointProcess L t e) = w m := by
          rw [hmass_eq]; dsimp only [w, a]; rw [pkGammaWeight_apply]
        have hrem_pos : 0 < 1 - w m := by
          have hpair : w m + w (m + 1) ≤ ∑' k, w k := by
            have hsub := hw'.2.summable.sum_le_tsum ({m, m + 1} : Finset ℕ) (fun _ _ ↦ hw'.1 _)
            rwa [Finset.sum_pair (by omega)] at hsub
          rw [hw'.2.tsum_eq] at hpair
          have hwm1_pos : 0 < w (m + 1) := by
            dsimp only [w]; rw [pkGammaWeight_apply]; exact div_pos (ha_pos (m + 1)) hS_pos
          linarith
        have hdel_eq : atomWeightsSkip (a m) (jumpPointProcess L t e) = deleteRenorm w m := by
          have hden_eq : massOf (jumpPointProcess L t e) - a m = (∑' k, a k) * (1 - w m) := by
            rw [hmass_eq]; dsimp only [w, a]; rw [pkGammaWeight_apply]
            change (∑' k, a k) - a m = (∑' k, a k) * (1 - a m / ∑' k, a k)
            field_simp [hS_pos.ne']
          have hdel_self : deleteRenorm w m = fun k : ℕ ↦ w (skipIdx m k) / (1 - w m) :=
            decreasingRearrangement_of_antitone (fun k ↦ div_nonneg (hw'.1 _) hrem_pos.le)
              fun i j hij ↦ div_le_div_of_nonneg_right
                (hw_anti.antitone ((skipIdx_strictMono m).monotone hij)) hrem_pos.le
          ext k
          rw [atomWeightsSkip, hdel_self, hden_eq, jumpPointProcess,
            show (Measure.sum fun k : ℕ ↦ Measure.dirac (levyTailInv L (expArrival e k / t))) =
              Measure.sum (fun k : ℕ ↦ Measure.dirac (a k)) from rfl,
            rankedAtomsSkip_sum_dirac_self ha_pos ha_anti ha_lim m k]
          dsimp only [w, a]
          simp_rw [pkGammaWeight_apply]
          rw [div_div]
        dsimp only [g]
        rw [hwm, hdel_eq, stickJoin_of_strictAnti_mem_infiniteSimplex hw hw_anti m]
      rw [jumpPointProcess, lintegral_sum_measure]
      have hdir (m : ℕ) :
          ∫⁻ x, g (x, Measure.sum fun k ↦ Measure.dirac (a k)) ∂Measure.dirac (a m) =
            ENNReal.ofReal (w m) * G w := by
        have hdir_m := lintegral_dirac' (a m)
          (f := fun x : ℝ ↦ g (x, Measure.sum fun k ↦ Measure.dirac (a k)))
          (hg_meas.comp (measurable_id.prodMk measurable_const))
        rw [hdir_m]
        exact hterm_eq m
      rw [tsum_congr hdir, ENNReal.tsum_mul_right,
        ← ENNReal.ofReal_tsum_of_nonneg hw'.1 hw'.2.summable, hw'.2.tsum_eq, ENNReal.ofReal_one,
        one_mul]
    dsimp only
    rw [lintegral_congr_ae hae_e]
    let _ : SigmaFinite (ENNReal.ofReal t • levyTailMeasure L) := by
      refine ⟨⟨⟨fun n : ℕ ↦ Iic 0 ∪ Ioi (1 / ((n : ℝ) + 1)), fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
      · rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_union_le _ _).trans_lt (by
          rw [hL.levyTailMeasure_Iic_zero, zero_add, hL.levyTailMeasure_Ioi (by positivity)]
          exact ENNReal.ofReal_lt_top))
      · refine iUnion_eq_univ_iff.mpr fun x ↦ ?_
        rcases le_or_gt x 0 with hx | hx
        · exact ⟨0, Or.inl hx⟩
        · rcases exists_nat_one_div_lt hx with ⟨n, hn⟩
          exact ⟨n, Or.inr hn⟩
    exact (isPoissonRandomMeasure_jumpPointProcess hL ht).lintegral_mecke hg_meas
  rw [hLHS_mecke]
  have ht_step (t : ℝ) (ht : 0 < t) :
      (∫⁻ x, ∫⁻ e, g (x, jumpPointProcess L t e + Measure.dirac x) ∂P_E
          ∂(ENNReal.ofReal t • levyTailMeasure L)) =
        ENNReal.ofReal t * ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal ((α / Real.Gamma (1 - α)) * (x ^ (-α - 1) * Real.exp (-x))) *
            ∫⁻ e, ENNReal.ofReal (x / (jumpTotal L t e + x)) *
              G (stickJoin (x / (jumpTotal L t e + x)) (pkGammaWeight L (t, e))) ∂P_E := by
    have hm_inner_x : Measurable fun x : ℝ ↦
        ∫⁻ e, g (x, jumpPointProcess L t e + Measure.dirac x) ∂P_E := by
      let F_xe : ℝ × (ℕ → ℝ) → ℝ≥0∞ :=
        fun q ↦ g (q.1, jumpPointProcess L t q.2 + Measure.dirac q.1)
      have hm_Fxe : Measurable F_xe := by
        have hm_add : Measurable fun q : ℝ × (ℕ → ℝ) ↦
            jumpPointProcess L t q.2 + Measure.dirac q.1 :=
          ((measurable_jumpPointProcess hL t).comp measurable_snd).add
            (Measure.measurable_dirac.comp measurable_fst)
        exact hg_meas.comp (measurable_fst.prodMk hm_add)
      exact Measurable.lintegral_prod_right' (ν := P_E) hm_Fxe
    rw [lintegral_smul_measure, smul_eq_mul, levyTailMeasure_genGammaLevyTail hα0 hα1,
      lintegral_withDensity_eq_lintegral_mul _ (by
        exact ENNReal.measurable_ofReal.comp (Measurable.ite measurableSet_Ioi (by fun_prop)
          measurable_const)) hm_inner_x]
    congr 1
    dsimp only [Pi.mul_apply]
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x ↦ ?_
    rcases le_or_gt x 0 with hx | hx
    · simp [not_lt.mpr hx]
    · rw [indicator_of_mem (mem_Ioi.mpr hx), ite_eq_left hx]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [ae_pos_expArrival, ae_tendsto_expArrival_div_atTop] with e he_pos he_div
      have he_sum : Summable fun k : ℕ ↦ levyTailInv L (expArrival e k / t) :=
        hL.summable_levyTailInv_div_of_summable_nat hsum_nat ht he_div
      let a : ℕ → ℝ := fun k ↦ levyTailInv L (expArrival e k / t)
      have ha_pos (k : ℕ) : 0 < a k := hL.levyTailInv_pos (div_pos (expArrival_pos he_pos k) ht)
      have ha_anti : StrictAnti a := fun m n hmn ↦
        hL.strictAntiOn_levyTailInv (div_pos (expArrival_pos he_pos m) ht)
          (div_pos (expArrival_pos he_pos n) ht)
          (div_lt_div_of_pos_right (strictMono_expArrival he_pos hmn) ht)
      have ha_lim : Tendsto a atTop (𝓝 0) := he_sum.tendsto_atTop_zero
      have hmass_add :
          massOf (jumpPointProcess L t e + Measure.dirac x) = jumpTotal L t e + x :=
        massOf_sum_dirac_add_dirac ha_pos he_sum hx
      have hweights_eq :
          atomWeightsSkip x (jumpPointProcess L t e + Measure.dirac x) =
            pkGammaWeight L (t, e) := by
        ext k
        rw [atomWeightsSkip, hmass_add, add_sub_cancel_right, jumpPointProcess,
          rankedAtomsSkip_sum_dirac_add_dirac ha_pos ha_anti ha_lim x k, pkGammaWeight_apply]
        rfl
      dsimp only [g]
      rw [hmass_add, hweights_eq]
  have hm_gpdf_r : Measurable (gammaPDF r 1) := by
    have heq : gammaPDF r 1 = fun x : ℝ ↦
        ENNReal.ofReal (if 0 ≤ x then (1 : ℝ) ^ r / Real.Gamma r * x ^ (r - 1) *
          Real.exp (-(1 * x)) else 0) := funext (gammaPDF_eq r 1)
    rw [heq]
    exact ENNReal.measurable_ofReal.comp
      (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)
  have hm_x_e_kern : Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ) ↦
      ENNReal.ofReal (q.1.2 / (jumpTotal L q.1.1 q.2 + q.1.2)) *
        G (stickJoin (q.1.2 / (jumpTotal L q.1.1 q.2 + q.1.2))
          (pkGammaWeight L (q.1.1, q.2))) := by
    have hm_rat : Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ) ↦
        q.1.2 / (jumpTotal L q.1.1 q.2 + q.1.2) := by
      have hm_tot : Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ) ↦ jumpTotal L q.1.1 q.2 :=
        (measurable_jumpTotal hL).comp (measurable_fst.comp measurable_fst |>.prodMk measurable_snd)
      exact (measurable_snd.comp measurable_fst).div
        (hm_tot.add (measurable_snd.comp measurable_fst))
    have hm_pk : Measurable fun q : (ℝ × ℝ) × (ℕ → ℝ) ↦ pkGammaWeight L (q.1.1, q.2) :=
      (measurable_pkGammaWeight_pi hL).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact (ENNReal.measurable_ofReal.comp hm_rat).mul
      (hG.comp (measurable_stickJoin.comp (hm_rat.prodMk hm_pk)))
  let K_tx : ℝ → ℝ → ℝ≥0∞ := fun t x ↦
    ENNReal.ofReal ((α / Real.Gamma (1 - α)) * (x ^ (-α - 1) * Real.exp (-x))) *
      ∫⁻ e, ENNReal.ofReal (x / (jumpTotal L t e + x)) *
        G (stickJoin (x / (jumpTotal L t e + x)) (pkGammaWeight L (t, e))) ∂P_E
  have hm_tx_outer : Measurable (uncurry K_tx) := by
    have hm_int_e : Measurable fun p : ℝ × ℝ ↦
        ∫⁻ e, ENNReal.ofReal (p.2 / (jumpTotal L p.1 e + p.2)) *
          G (stickJoin (p.2 / (jumpTotal L p.1 e + p.2)) (pkGammaWeight L (p.1, e))) ∂P_E :=
      Measurable.lintegral_prod_right' (ν := P_E) hm_x_e_kern
    exact (ENNReal.measurable_ofReal.comp (by fun_prop)).mul hm_int_e
  have hm_int_x : Measurable fun t : ℝ ↦ ∫⁻ x in Ioi (0 : ℝ), K_tx t x :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi 0)) hm_tx_outer
  have hm_rhs_t : Measurable fun t : ℝ ↦ ENNReal.ofReal t * ∫⁻ x in Ioi (0 : ℝ), K_tx t x :=
    ENNReal.measurable_ofReal.mul hm_int_x
  have hae_gam :
      (fun t : ℝ ↦ ∫⁻ x, ∫⁻ e, g (x, jumpPointProcess L t e + Measure.dirac x) ∂P_E
          ∂(ENNReal.ofReal t • levyTailMeasure L)) =ᵐ[gammaMeasure r 1]
        fun t : ℝ ↦ ENNReal.ofReal t * ∫⁻ x in Ioi (0 : ℝ), K_tx t x :=
    (ae_pos_gammaMeasure r 1).mono fun t ht ↦ ht_step t ht
  have hgam_step (t : ℝ) (ht : 0 < t) :
      gammaPDF r 1 t * ENNReal.ofReal t = ENNReal.ofReal r * gammaPDF r1 1 t := by
    rw [gammaPDF_eq, gammaPDF_eq, ite_eq_left ht.le, ite_eq_left ht.le,
      Real.one_rpow, Real.one_rpow, one_div, one_div,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr.le]
    congr 1
    have hGr1 : Real.Gamma r1 = r * Real.Gamma r := by
      rw [hr1_eq, Real.Gamma_add_one hr.ne']
    have htr1 : t ^ (r1 - 1) = t ^ (r - 1) * t := by
      rw [hr1_eq, add_sub_cancel_right, ← Real.rpow_add_one ht.ne', sub_add_cancel]
    rw [hGr1, htr1]
    have hGr : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
    field_simp [hr.ne', hGr]
  have hm_gpdf_r1 : Measurable (gammaPDF r1 1) := by
    have heq : gammaPDF r1 1 = fun x : ℝ ↦
        ENNReal.ofReal (if 0 ≤ x then (1 : ℝ) ^ r1 / Real.Gamma r1 * x ^ (r1 - 1) *
          Real.exp (-(1 * x)) else 0) := funext (gammaPDF_eq r1 1)
    rw [heq]
    exact ENNReal.measurable_ofReal.comp
      (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)
  have hswap1 :
      (∫⁻ t, ∫⁻ x, ∫⁻ e, g (x, jumpPointProcess L t e + Measure.dirac x) ∂P_E
          ∂(ENNReal.ofReal t • levyTailMeasure L) ∂gammaMeasure r 1) =
        ENNReal.ofReal r * ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal ((α / Real.Gamma (1 - α)) * (x ^ (-α - 1) * Real.exp (-x))) *
            ∫⁻ q : ℝ × (ℕ → ℝ),
              ENNReal.ofReal (x / (q.1 + x)) * G (stickJoin (x / (q.1 + x)) q.2)
              ∂((gammaMeasure (θ + α) 1).prod (pkGammaLaw r1 L)) := by
    rw [lintegral_congr_ae hae_gam, gammaMeasure_eq_withDensity_restrict_Ioi,
      lintegral_withDensity_eq_lintegral_mul _ hm_gpdf_r hm_rhs_t]
    dsimp only [Pi.mul_apply]
    have hm_g_x : Measurable fun t : ℝ ↦ gammaPDF r1 1 t * ∫⁻ x in Ioi (0 : ℝ), K_tx t x := by
      fun_prop
    have hmatch :
        (∫⁻ t in Ioi (0 : ℝ), gammaPDF r 1 t * (ENNReal.ofReal t * ∫⁻ x in Ioi (0 : ℝ), K_tx t x)) =
          ENNReal.ofReal r * ∫⁻ t in Ioi (0 : ℝ), gammaPDF r1 1 t * ∫⁻ x in Ioi (0 : ℝ),
            K_tx t x := by
      rw [← lintegral_const_mul _ hm_g_x]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [← mul_assoc, hgam_step t ht, mul_assoc]
    rw [hmatch]
    congr 1
    have hdens := lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioi (0 : ℝ)))
      hm_gpdf_r1 hm_int_x
    simp only [Pi.mul_apply] at hdens
    rw [← hdens, ← gammaMeasure_eq_withDensity_restrict_Ioi,
      lintegral_lintegral_swap (μ := gammaMeasure r1 1) (ν := volume.restrict (Ioi (0 : ℝ)))
        hm_tx_outer.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x _hx ↦ ?_
    dsimp only [K_tx]
    have hm_t_slice : Measurable fun t : ℝ ↦
        ∫⁻ e, ENNReal.ofReal (x / (jumpTotal L t e + x)) *
          G (stickJoin (x / (jumpTotal L t e + x)) (pkGammaWeight L (t, e))) ∂P_E :=
      Measurable.lintegral_prod_right' (ν := P_E)
        (hm_x_e_kern.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
    rw [lintegral_const_mul _ hm_t_slice]
    congr 1
    let Φ : ℝ × (ℕ → ℝ) → ℝ × (ℕ → ℝ) := fun p ↦ (jumpTotal L p.1 p.2, pkGammaWeight L p)
    have hm_Φ : Measurable Φ := (measurable_jumpTotal hL).prodMk (measurable_pkGammaWeight_pi hL)
    let ψ_x : ℝ × (ℕ → ℝ) → ℝ≥0∞ :=
      fun q ↦ ENNReal.ofReal (x / (q.1 + x)) * G (stickJoin (x / (q.1 + x)) q.2)
    have hm_ψx : Measurable ψ_x :=
      (ENNReal.measurable_ofReal.comp
        (measurable_const.div (measurable_fst.add measurable_const))).mul
        (hG.comp (measurable_stickJoin.comp
          ((measurable_const.div (measurable_fst.add measurable_const)).prodMk measurable_snd)))
    have hlaw : HasLaw Φ ((gammaMeasure (θ + α) 1).prod (pkGammaLaw r1 L))
        ((gammaMeasure r1 1).prod P_E) :=
      hasLaw_tsum_prod_pkGammaWeight_genGammaLevyTail hα0 hα1 hθa_pos
    have hprod_Φ := lintegral_prod (μ := gammaMeasure r1 1) (ν := P_E)
      (fun a : ℝ × (ℕ → ℝ) ↦ ψ_x (Φ a)) (hm_ψx.comp hm_Φ).aemeasurable
    rw [← hlaw.map_eq, lintegral_map hm_ψx hm_Φ, hprod_Φ]
  rw [hswap1]
  let c₁ : ℝ := θ / Real.Gamma (1 - α)
  have hr_comb (x : ℝ) (_hx : 0 < x) :
      ENNReal.ofReal r *
          ENNReal.ofReal ((α / Real.Gamma (1 - α)) * (x ^ (-α - 1) * Real.exp (-x))) =
        ENNReal.ofReal (c₁ * (x ^ (-α - 1) * Real.exp (-x))) := by
    rw [← ENNReal.ofReal_mul hr.le]
    congr 1
    dsimp only [c₁, r]
    field_simp [hα0.ne']
  let K_xq : ℝ → ℝ × (ℕ → ℝ) → ℝ≥0∞ := fun x q ↦
    ENNReal.ofReal (c₁ * (x ^ (-α - 1) * Real.exp (-x))) *
      (ENNReal.ofReal (x / (q.1 + x)) * G (stickJoin (x / (q.1 + x)) q.2))
  have hm_pair_xq : Measurable (uncurry K_xq) := by
    have hm1 : Measurable fun z : ℝ × (ℝ × (ℕ → ℝ)) ↦
        ENNReal.ofReal (c₁ * (z.1 ^ (-α - 1) * Real.exp (-z.1))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul
        ((measurable_fst.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_fst.neg)))
    have hm_rat : Measurable fun z : ℝ × (ℝ × (ℕ → ℝ)) ↦ z.1 / (z.2.1 + z.1) :=
      measurable_fst.div ((measurable_fst.comp measurable_snd).add measurable_fst)
    have hm_sj : Measurable fun z : ℝ × (ℝ × (ℕ → ℝ)) ↦
        stickJoin (z.1 / (z.2.1 + z.1)) z.2.2 :=
      measurable_stickJoin.comp (hm_rat.prodMk (measurable_snd.comp measurable_snd))
    exact hm1.mul ((ENNReal.measurable_ofReal.comp hm_rat).mul (hG.comp hm_sj))
  have hpush_r :
      (ENNReal.ofReal r * ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal ((α / Real.Gamma (1 - α)) * (x ^ (-α - 1) * Real.exp (-x))) *
            ∫⁻ q : ℝ × (ℕ → ℝ),
              ENNReal.ofReal (x / (q.1 + x)) * G (stickJoin (x / (q.1 + x)) q.2)
              ∂((gammaMeasure (θ + α) 1).prod (pkGammaLaw r1 L))) =
        ∫⁻ q : ℝ × (ℕ → ℝ), (∫⁻ x in Ioi (0 : ℝ), K_xq x q)
          ∂((gammaMeasure (θ + α) 1).prod (pkGammaLaw r1 L)) := by
    let R_xq : ℝ → ℝ × (ℕ → ℝ) → ℝ≥0∞ := fun x q ↦
      ENNReal.ofReal (x / (q.1 + x)) * G (stickJoin (x / (q.1 + x)) q.2)
    have hm_Rxq : Measurable (uncurry R_xq) := by
      have hm_rat : Measurable fun z : ℝ × (ℝ × (ℕ → ℝ)) ↦ z.1 / (z.2.1 + z.1) :=
        measurable_fst.div ((measurable_fst.comp measurable_snd).add measurable_fst)
      have hm_sj : Measurable fun z : ℝ × (ℝ × (ℕ → ℝ)) ↦
          stickJoin (z.1 / (z.2.1 + z.1)) z.2.2 :=
        measurable_stickJoin.comp (hm_rat.prodMk (measurable_snd.comp measurable_snd))
      exact (ENNReal.measurable_ofReal.comp hm_rat).mul (hG.comp hm_sj)
    have hm_split : Measurable fun x : ℝ ↦
        ENNReal.ofReal ((α / Real.Gamma (1 - α)) * (x ^ (-α - 1) * Real.exp (-x))) *
          ∫⁻ q : ℝ × (ℕ → ℝ), R_xq x q
            ∂((gammaMeasure (θ + α) 1).prod (pkGammaLaw r1 L)) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
        (Measurable.lintegral_prod_right'
          (ν := (gammaMeasure (θ + α) 1).prod (pkGammaLaw r1 L)) hm_Rxq)
    rw [← lintegral_const_mul _ hm_split]
    have hcongr_x :
        (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal r *
            (ENNReal.ofReal ((α / Real.Gamma (1 - α)) * (x ^ (-α - 1) * Real.exp (-x))) *
              ∫⁻ q : ℝ × (ℕ → ℝ), R_xq x q
                ∂((gammaMeasure (θ + α) 1).prod (pkGammaLaw r1 L)))) =
          ∫⁻ x in Ioi (0 : ℝ), ∫⁻ q : ℝ × (ℕ → ℝ), K_xq x q
            ∂((gammaMeasure (θ + α) 1).prod (pkGammaLaw r1 L)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [← mul_assoc, hr_comb x hx, ← lintegral_const_mul _]
      exact hm_Rxq.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal r *
        (ENNReal.ofReal ((α / Real.Gamma (1 - α)) * (x ^ (-α - 1) * Real.exp (-x))) *
          ∫⁻ q : ℝ × (ℕ → ℝ), R_xq x q
            ∂((gammaMeasure (θ + α) 1).prod (pkGammaLaw r1 L)))) = _
    rw [hcongr_x, lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ)))
      (ν := (gammaMeasure (θ + α) 1).prod (pkGammaLaw r1 L)) hm_pair_xq.aemeasurable]
  rw [hpush_r]
  have hm_prod_su : Measurable fun q : ℝ × (ℕ → ℝ) ↦ ∫⁻ x in Ioi (0 : ℝ), K_xq x q :=
    Measurable.lintegral_prod_left' (μ := volume.restrict (Ioi (0 : ℝ))) hm_pair_xq
  have hrhs_swap := lintegral_prod_symm (μ := betaMeasure (1 - α) (θ + α)) (ν := pkGammaLaw r1 L)
    (fun q : ℝ × (ℕ → ℝ) ↦ G (stickJoin q.1 q.2)) (hG.comp hm_stick_prod).aemeasurable
  rw [lintegral_prod_symm _ hm_prod_su.aemeasurable, hrhs_swap]
  refine lintegral_congr fun u ↦ ?_
  change (∫⁻ s, (∫⁻ x in Ioi (0 : ℝ),
      ENNReal.ofReal (c₁ * (x ^ (-α - 1) * Real.exp (-x))) *
        (ENNReal.ofReal (x / (s + x)) * G (stickJoin (x / (s + x)) u)))
      ∂gammaMeasure (θ + α) 1) = _
  have hsub_s :
      (fun s : ℝ ↦ ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal (c₁ * (x ^ (-α - 1) * Real.exp (-x))) *
            (ENNReal.ofReal (x / (s + x)) *
              G (stickJoin (x / (s + x)) u))) =ᵐ[gammaMeasure (θ + α) 1]
        fun s : ℝ ↦ ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (s * (c₁ * ((s * y) ^ (-α - 1) * Real.exp (-(s * y)))) *
            (y / (1 + y))) * G (stickJoin (y / (1 + y)) u) := by
    filter_upwards [ae_pos_gammaMeasure (θ + α) 1] with s (hs_pos : 0 < s)
    let ψ_s : ℝ → ℝ := fun y ↦ s * y
    have hψ_deriv (y : ℝ) (_ : y ∈ Ioi (0 : ℝ)) : HasDerivWithinAt ψ_s s (Ioi 0) y := by
      simpa using ((hasDerivAt_id y).const_mul s).hasDerivWithinAt (s := Ioi (0 : ℝ))
    have hψ_inj : InjOn ψ_s (Ioi (0 : ℝ)) := fun y₁ _ y₂ _ heq ↦ mul_left_cancel₀ hs_pos.ne' heq
    have hψ_img : ψ_s '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact mul_pos hs_pos hy
      · intro hx; refine ⟨x / s, div_pos hx hs_pos, mul_div_cancel₀ x hs_pos.ne'⟩
    let F_x : ℝ → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal (c₁ * (x ^ (-α - 1) * Real.exp (-x))) *
        (ENNReal.ofReal (x / (s + x)) * G (stickJoin (x / (s + x)) u))
    have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hψ_deriv hψ_inj F_x
    rw [hψ_img] at hjac
    rw [hjac]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have hratio : s * y / (s + s * y) = y / (1 + y) := by
      rw [show s + s * y = s * (1 + y) by ring]
      exact mul_div_mul_left y (1 + y) hs_pos.ne'
    dsimp only [F_x, ψ_s]
    rw [abs_of_pos hs_pos, hratio, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul hs_pos.le,
      ← ENNReal.ofReal_mul (mul_nonneg hs_pos.le (by positivity))]
  have hm_y_kern : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (p.1 * (c₁ * ((p.1 * p.2) ^ (-α - 1) * Real.exp (-(p.1 * p.2)))) *
        (p.2 / (1 + p.2))) * G (stickJoin (p.2 / (1 + p.2)) u) := by
    have hm_r : Measurable fun p : ℝ × ℝ ↦ p.2 / (1 + p.2) :=
      measurable_snd.div (measurable_const.add measurable_snd)
    have hm_s : Measurable fun p : ℝ × ℝ ↦ stickJoin (p.2 / (1 + p.2)) u :=
      measurable_stickJoin.comp (hm_r.prodMk measurable_const)
    exact (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hG.comp hm_s)
  have hm_y_int : Measurable fun s : ℝ ↦ ∫⁻ y in Ioi (0 : ℝ),
      ENNReal.ofReal (s * (c₁ * ((s * y) ^ (-α - 1) * Real.exp (-(s * y)))) *
        (y / (1 + y))) * G (stickJoin (y / (1 + y)) u) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ))) hm_y_kern
  have hm_gpdf_θa : Measurable (gammaPDF (θ + α) 1) := by
    have heq : gammaPDF (θ + α) 1 = fun x : ℝ ↦
        ENNReal.ofReal (if 0 ≤ x then (1 : ℝ) ^ (θ + α) / Real.Gamma (θ + α) * x ^ (θ + α - 1) *
          Real.exp (-(1 * x)) else 0) := funext (gammaPDF_eq (θ + α) 1)
    rw [heq]
    exact ENNReal.measurable_ofReal.comp
      (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)
  have hsy_swap :
      (∫⁻ s, (∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal (c₁ * (x ^ (-α - 1) * Real.exp (-x))) *
            (ENNReal.ofReal (x / (s + x)) * G (stickJoin (x / (s + x)) u)))
          ∂gammaMeasure (θ + α) 1) =
        ∫⁻ y in Ioi (0 : ℝ),
          (∫⁻ s in Ioi (0 : ℝ),
            gammaPDF (θ + α) 1 s *
              ENNReal.ofReal (s * (c₁ * ((s * y) ^ (-α - 1) * Real.exp (-(s * y)))) *
                (y / (1 + y)))) * G (stickJoin (y / (1 + y)) u) := by
    rw [lintegral_congr_ae hsub_s, gammaMeasure_eq_withDensity_restrict_Ioi,
      lintegral_withDensity_eq_lintegral_mul _ hm_gpdf_θa hm_y_int]
    let K_sy : ℝ → ℝ → ℝ≥0∞ := fun s y ↦
      gammaPDF (θ + α) 1 s *
        (ENNReal.ofReal (s * (c₁ * ((s * y) ^ (-α - 1) * Real.exp (-(s * y)))) *
          (y / (1 + y))) * G (stickJoin (y / (1 + y)) u))
    have hm_sy_full : Measurable (uncurry K_sy) :=
      (hm_gpdf_θa.comp measurable_fst).mul hm_y_kern
    dsimp only [Pi.mul_apply]
    have hpull_s :
        (∫⁻ s in Ioi (0 : ℝ), gammaPDF (θ + α) 1 s * ∫⁻ y in Ioi (0 : ℝ),
            ENNReal.ofReal (s * (c₁ * ((s * y) ^ (-α - 1) * Real.exp (-(s * y)))) *
              (y / (1 + y))) * G (stickJoin (y / (1 + y)) u)) =
          ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), K_sy s y := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      have hm_y_sl : Measurable fun y : ℝ ↦
          ENNReal.ofReal (s * (c₁ * ((s * y) ^ (-α - 1) * Real.exp (-(s * y)))) *
            (y / (1 + y))) * G (stickJoin (y / (1 + y)) u) :=
        hm_y_kern.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_const_mul _ hm_y_sl]
    have hswap_sy := lintegral_lintegral_swap
      (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume.restrict (Ioi (0 : ℝ)))
      hm_sy_full.aemeasurable
    rw [hpull_s, hswap_sy]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    dsimp only [K_sy]
    have hm_s_sl : Measurable fun s : ℝ ↦
        gammaPDF (θ + α) 1 s *
          ENNReal.ofReal (s * (c₁ * ((s * y) ^ (-α - 1) * Real.exp (-(s * y)))) *
            (y / (1 + y))) :=
      hm_gpdf_θa.mul (ENNReal.measurable_ofReal.comp (by fun_prop))
    rw [← lintegral_mul_const _ hm_s_sl]
    exact setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ (mul_assoc _ _ _).symm
  rw [hsy_swap]
  let c_beta : ℝ := 1 / _root_.ProbabilityTheory.beta (1 - α) (θ + α)
  have hc_beta_eq : c₁ / Real.Gamma (θ + α) * Real.Gamma θ = c_beta := by
    dsimp only [c_beta, c₁]
    rw [_root_.ProbabilityTheory.beta, show (1 - α) + (θ + α) = θ + 1 by ring,
      Real.Gamma_add_one hθ.ne']
    have hG1a : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos h1a_pos).ne'
    have hGθa : Real.Gamma (θ + α) ≠ 0 := (Real.Gamma_pos_of_pos hθa_pos).ne'
    have hGθ : Real.Gamma θ ≠ 0 := (Real.Gamma_pos_of_pos hθ).ne'
    field_simp [hθ.ne', hG1a, hGθa, hGθ]
  have h_s_eval :
      (∫⁻ y in Ioi (0 : ℝ),
          (∫⁻ s in Ioi (0 : ℝ),
            gammaPDF (θ + α) 1 s *
              ENNReal.ofReal (s * (c₁ * ((s * y) ^ (-α - 1) * Real.exp (-(s * y)))) *
                (y / (1 + y)))) * G (stickJoin (y / (1 + y)) u)) =
        ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (c_beta * (y ^ ((1 - α) - 1) * (1 + y) ^ (-((1 - α) + (θ + α))))) *
            G (stickJoin (y / (1 + y)) u) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    congr 1
    have hrew :
        (∫⁻ s in Ioi (0 : ℝ),
          gammaPDF (θ + α) 1 s *
            ENNReal.ofReal (s * (c₁ * ((s * y) ^ (-α - 1) * Real.exp (-(s * y)))) *
              (y / (1 + y)))) =
          ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (c₁ / Real.Gamma (θ + α) * (y ^ ((1 - α) - 1) * (1 + y) ^ (-1 : ℝ))) *
              ENNReal.ofReal (s ^ (θ - 1) * Real.exp (-((1 + y) * s))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      rw [gammaPDF_eq, ite_eq_left hs.le, Real.one_rpow, one_div,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hsy_pow : (s * y) ^ (-α - 1) = s ^ (-α - 1) * y ^ (-α - 1) :=
        Real.mul_rpow hs.le hy.le
      have hs_pow : s ^ (θ + α - 1) * s * s ^ (-α - 1) = s ^ (θ - 1) := by
        conv_lhs => arg 1; arg 2; rw [← Real.rpow_one s]
        rw [← Real.rpow_add hs, ← Real.rpow_add hs]
        congr 1; ring
      have hy_pow : y ^ (-α - 1) * y = y ^ ((1 - α) - 1) := by
        conv_lhs => arg 2; rw [← Real.rpow_one y]
        rw [← Real.rpow_add hy]; congr 1; ring
      have h1y_pow : (1 + y)⁻¹ = (1 + y) ^ (-1 : ℝ) := (Real.rpow_neg_one (1 + y)).symm
      have hexp_s : Real.exp (-s) * Real.exp (-(s * y)) = Real.exp (-((1 + y) * s)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ((Real.Gamma (θ + α))⁻¹ * s ^ (θ + α - 1) * Real.exp (-(1 * s))) *
            (s * (c₁ * ((s * y) ^ (-α - 1) * Real.exp (-(s * y)))) * (y / (1 + y)))
          = (c₁ / Real.Gamma (θ + α)) * ((y ^ (-α - 1) * y) * (1 + y)⁻¹) *
              ((s ^ (θ + α - 1) * s * s ^ (-α - 1)) * (Real.exp (-s) * Real.exp (-(s * y)))) := by
                rw [hsy_pow, one_mul, div_eq_mul_inv]; ring
        _ = (c₁ / Real.Gamma (θ + α) * (y ^ ((1 - α) - 1) * (1 + y) ^ (-1 : ℝ))) *
              (s ^ (θ - 1) * Real.exp (-((1 + y) * s))) := by
                rw [hy_pow, h1y_pow, hs_pow, hexp_s]
    have h1y_pos : 0 < 1 + y := by linarith
    have hint_s : IntegrableOn (fun s : ℝ ↦ s ^ (θ - 1) * Real.exp (-((1 + y) * s))) (Ioi 0) :=
      IntegrableOn.congr_fun
        (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := θ - 1) (b := 1 + y)
          (by linarith) one_pos h1y_pos)
        (fun s _ ↦ by rw [Real.rpow_one, neg_mul]) measurableSet_Ioi
    have hval_s :
        ∫ s in Ioi (0 : ℝ), s ^ (θ - 1) * Real.exp (-((1 + y) * s)) =
          (1 + y) ^ (-θ) * Real.Gamma θ := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hθ h1y_pos, one_div,
        Real.inv_rpow h1y_pos.le, ← Real.rpow_neg h1y_pos.le]
    have heval_lin :
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (θ - 1) * Real.exp (-((1 + y) * s))) =
          ENNReal.ofReal ((1 + y) ^ (-θ) * Real.Gamma θ) := by
      rw [← hval_s, ofReal_integral_eq_lintegral_ofReal hint_s
        ((ae_restrict_iff' measurableSet_Ioi).mpr <| ae_of_all _ fun s (hs : 0 < s) ↦
          mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_nonneg _))]
    have hm_s_int :
        Measurable fun s : ℝ ↦ ENNReal.ofReal (s ^ (θ - 1) * Real.exp (-((1 + y) * s))) := by
      fun_prop
    rw [hrew, lintegral_const_mul _ hm_s_int,
      heval_lin, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1y_comb : (1 + y) ^ (-1 : ℝ) * (1 + y) ^ (-θ) = (1 + y) ^ (-((1 - α) + (θ + α))) := by
      rw [← Real.rpow_add h1y_pos]; congr 1; ring
    calc c₁ / Real.Gamma (θ + α) * (y ^ ((1 - α) - 1) * (1 + y) ^ (-1 : ℝ)) *
          ((1 + y) ^ (-θ) * Real.Gamma θ)
        = (c₁ / Real.Gamma (θ + α) * Real.Gamma θ) *
            (y ^ ((1 - α) - 1) * ((1 + y) ^ (-1 : ℝ) * (1 + y) ^ (-θ))) := by ring
      _ = c_beta * (y ^ ((1 - α) - 1) * (1 + y) ^ (-((1 - α) + (θ + α)))) := by
            rw [hc_beta_eq, h1y_comb]
  rw [h_s_eval]
  let φ : ℝ → ℝ := fun b ↦ b / (1 - b)
  let φ' : ℝ → ℝ := fun b ↦ ((1 - b) ^ 2)⁻¹
  have hφ_deriv (b : ℝ) (hb : b ∈ Ioo (0 : ℝ) 1) : HasDerivWithinAt φ (φ' b) (Ioo 0 1) b := by
    have h1b : 1 - b ≠ 0 := (sub_pos.mpr hb.2).ne'
    have hnum : HasDerivAt (fun x : ℝ ↦ x) 1 b := hasDerivAt_id b
    have hden : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) b := (hasDerivAt_id b).const_sub (1 : ℝ)
    have hdiv := hnum.div hden h1b
    convert hdiv.hasDerivWithinAt (s := Ioo (0 : ℝ) 1) using 1
    dsimp only [φ']; ring
  have hφ_inj : InjOn φ (Ioo (0 : ℝ) 1) := by
    intro b₁ hb₁ b₂ hb₂ heq
    dsimp only [φ] at heq
    have h1 : 1 - b₁ ≠ 0 := (sub_pos.mpr hb₁.2).ne'
    have h2 : 1 - b₂ ≠ 0 := (sub_pos.mpr hb₂.2).ne'
    field_simp [h1, h2] at heq
    linarith
  have hφ_img : φ '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    ext y; constructor
    · rintro ⟨b, hb, rfl⟩; exact div_pos hb.1 (sub_pos.mpr hb.2)
    · intro hy
      have hy_pos : 0 < y := mem_Ioi.mp hy
      refine ⟨y / (1 + y), ⟨div_pos hy_pos (by linarith),
        (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      have h1y : (0 : ℝ) < 1 + y := by linarith
      dsimp only [φ]
      rw [one_sub_div h1y.ne', add_sub_cancel_right, div_div_div_cancel_right₀ h1y.ne', div_one]
  let F_y : ℝ → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (c_beta * (y ^ ((1 - α) - 1) * (1 + y) ^ (-((1 - α) + (θ + α))))) *
      G (stickJoin (y / (1 + y)) u)
  have hjac_b := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hφ_deriv hφ_inj F_y
  rw [hφ_img] at hjac_b
  change ∫⁻ y in Ioi (0 : ℝ), F_y y = _
  rw [hjac_b]
  have hmatch_b :
      (∫⁻ b in Ioo (0 : ℝ) 1, ENNReal.ofReal |φ' b| * F_y (φ b)) =
        ∫⁻ b in Ioo (0 : ℝ) 1, betaPDF (1 - α) (θ + α) b * G (stickJoin b u) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun b (hb : b ∈ Ioo (0 : ℝ) 1) ↦ ?_
    have h1b : 1 - b ≠ 0 := (sub_pos.mpr hb.2).ne'
    have hb_ratio : φ b / (1 + φ b) = b := by
      dsimp only [φ]
      rw [one_add_div h1b, sub_add_cancel, div_div_div_cancel_right₀ h1b, div_one]
    have habs :
        |φ' b| * (c_beta * ((φ b) ^ ((1 - α) - 1) * (1 + φ b) ^ (-((1 - α) + (θ + α))))) =
          betaPDFReal (1 - α) (θ + α) b := by
      have hid := TauCeti.abs_deriv_smul_one_add_rpow (1 - α) (θ + α) hb.2
      rw [smul_eq_mul] at hid
      change |φ' b| * ((φ b) ^ ((1 - α) - 1) * (1 + φ b) ^ (-((1 - α) + (θ + α)))) =
        b ^ ((1 - α) - 1) * (1 - b) ^ ((θ + α) - 1) at hid
      rw [betaPDFReal, ite_eq_left (mem_Ioo.mp hb), one_div]
      calc |φ' b| * (c_beta * ((φ b) ^ ((1 - α) - 1) * (1 + φ b) ^ (-((1 - α) + (θ + α)))))
          = c_beta * (|φ' b| * ((φ b) ^ ((1 - α) - 1) * (1 + φ b) ^ (-((1 - α) + (θ + α))))) := by
              ring
        _ = c_beta * (b ^ ((1 - α) - 1) * (1 - b) ^ ((θ + α) - 1)) := by rw [hid]
        _ = (_root_.ProbabilityTheory.beta (1 - α) (θ + α))⁻¹ * b ^ ((1 - α) - 1) *
              (1 - b) ^ ((θ + α) - 1) := by dsimp only [c_beta]; rw [one_div]; ring
    dsimp only [F_y]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), habs, hb_ratio]
    rfl
  have hm_b_slice : Measurable fun b : ℝ ↦ G (stickJoin b u) :=
    hG.comp (measurable_stickJoin.comp (measurable_id.prodMk measurable_const))
  have hm_bpdf : Measurable (betaPDF (1 - α) (θ + α)) := by
    have heq : betaPDF (1 - α) (θ + α) = fun b : ℝ ↦
        ENNReal.ofReal (if 0 < b ∧ b < 1 then (1 / _root_.ProbabilityTheory.beta (1 - α) (θ + α)) *
          b ^ ((1 - α) - 1) * (1 - b) ^ ((θ + α) - 1) else 0) :=
      funext (betaPDF_eq (1 - α) (θ + α))
    rw [heq]
    exact ENNReal.measurable_ofReal.comp
      (Measurable.ite (measurableSet_Ioo) (by fun_prop) measurable_const)
  rw [hmatch_b]
  dsimp only
  have hbdens := lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioo (0 : ℝ) 1))
    hm_bpdf hm_b_slice
  simp only [Pi.mul_apply] at hbdens
  rw [← hbdens, ← betaMeasure_eq_withDensity_restrict_Ioo]

end MeckeRecursion

end PaperLib.ProbabilityTheory
