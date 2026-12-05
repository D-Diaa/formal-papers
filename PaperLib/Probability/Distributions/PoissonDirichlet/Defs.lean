module

public import PaperLib.Probability.RandomMeasure.PitmanYor
public import TauCeti.Topology.Order.DecreasingRearrangement

import PaperLib.Probability.Moments.MarkovKrein.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Infinite-Dimensional Simplex, Decreasing Rearrangements, and Two-Parameter Poisson–Dirichlet Laws

Measure-theoretic foundations of countable mass partitions and Pitman–Yor two-parameter
Poisson–Dirichlet laws on arbitrary measurable spaces: `infiniteSimplex` and Kingman's ordered
sub-simplex; Borel measurability, permutation invariance, and sum/product conservation of
`TauCeti.decreasingRearrangement`; weighted atomic measures `discreteSimplexMeasure`, i.i.d.
Laplace functionals, atom recovery, and diagonal collision mass; and `gemStickLaw`, `gemLaw`,
`poissonDirichletLaw`, `poissonDirichletProcessLaw`, squared-weight expectation
`(1 - α) / (1 + θ)`, non-monotonicity of `gemLaw`, and equivalence with `IsPitmanYorProcess`
and Sethuraman's `α = 0` canonical stick-breaking law.

## Main declarations

- `PaperLib.ProbabilityTheory.infiniteSimplex`,
  `PaperLib.ProbabilityTheory.measurableSet_infiniteSimplex`,
  `PaperLib.ProbabilityTheory.measurableSet_antitone_infiniteSimplex`
- `PaperLib.ProbabilityTheory.measurable_decreasingRearrangement`,
  `PaperLib.ProbabilityTheory.measurable_decreasingRearrangement_pi`,
  `PaperLib.ProbabilityTheory.exists_equiv_pos_decreasingRearrangement`,
  `PaperLib.ProbabilityTheory.tsum_decreasingRearrangement`,
  `PaperLib.ProbabilityTheory.tsum_sq_decreasingRearrangement`,
  `PaperLib.ProbabilityTheory.tprod_decreasingRearrangement`
- `PaperLib.ProbabilityTheory.discreteSimplexMeasure`,
  `PaperLib.ProbabilityTheory.map_discreteSimplexMeasure_decreasingRearrangement`,
  `PaperLib.ProbabilityTheory.decreasingRearrangement_real_singleton_discreteSimplexMeasure`,
  `PaperLib.ProbabilityTheory.prod_discreteSimplexMeasure_real_diagonal`
- `PaperLib.ProbabilityTheory.gemStickLaw`, `PaperLib.ProbabilityTheory.gemLaw`,
  `PaperLib.ProbabilityTheory.poissonDirichletLaw`,
  `PaperLib.ProbabilityTheory.poissonDirichletProcessLaw`,
  `PaperLib.ProbabilityTheory.integral_tsum_sq_poissonDirichletLaw`,
  `PaperLib.ProbabilityTheory.gemLaw_first_lt_second_pos`,
  `PaperLib.ProbabilityTheory.poissonDirichletProcessLaw_eq_gemLaw_map`,
  `PaperLib.ProbabilityTheory.poissonDirichletProcessLaw_eq_map_pitmanYorSampleLaw`,
  `PaperLib.ProbabilityTheory.isPitmanYorProcess_iff_hasLaw_poissonDirichletProcessLaw`
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Infinite-dimensional probability simplex -/

section InfiniteSimplex
/-- The infinite-dimensional probability simplex $\nabla_\infty \subseteq \mathbb{R}^{\mathbb{N}}$
of nonnegative sequences `w : ℕ → ℝ` satisfying `HasSum w 1`. -/
def infiniteSimplex : Set (ℕ → ℝ) := {w | (∀ n, 0 ≤ w n) ∧ HasSum w 1}

/-- Defining equation for `PaperLib.ProbabilityTheory.infiniteSimplex`. -/
theorem infiniteSimplex_def : infiniteSimplex = {w : ℕ → ℝ | (∀ n, 0 ≤ w n) ∧ HasSum w 1} := by rfl

@[grind =] theorem mem_infiniteSimplex_iff {w : ℕ → ℝ} :
    w ∈ infiniteSimplex ↔ (∀ n, 0 ≤ w n) ∧ HasSum w 1 := Iff.rfl

/-- Every coordinate of an element of `infiniteSimplex` is nonnegative. -/
theorem nonneg_of_mem_infiniteSimplex {w : ℕ → ℝ} (hw : w ∈ infiniteSimplex) (n : ℕ) : 0 ≤ w n :=
  hw.1 n

/-- Every element of `infiniteSimplex` has unconditional sum `1`. -/
theorem hasSum_of_mem_infiniteSimplex {w : ℕ → ℝ} (hw : w ∈ infiniteSimplex) : HasSum w 1 := hw.2

/-- Every element of `infiniteSimplex` is unconditionally summable. -/
theorem summable_of_mem_infiniteSimplex {w : ℕ → ℝ} (hw : w ∈ infiniteSimplex) : Summable w :=
  hw.2.summable

/-- The `tsum` of an element of `infiniteSimplex` equals `1`. -/
theorem tsum_eq_one_of_mem_infiniteSimplex {w : ℕ → ℝ} (hw : w ∈ infiniteSimplex) :
    ∑' n, w n = 1 := hw.2.tsum_eq

/-- Every coordinate of an element of `infiniteSimplex` is bounded above by `1`. -/
theorem le_one_of_mem_infiniteSimplex {w : ℕ → ℝ} (hw : w ∈ infiniteSimplex) (n : ℕ) : w n ≤ 1 :=
  (hw.2.summable.le_tsum n fun k _ ↦ hw.1 k).trans_eq hw.2.tsum_eq

/-- The range of any element of `infiniteSimplex` is bounded above in `ℝ`. -/
theorem bddAbove_range_of_mem_infiniteSimplex {w : ℕ → ℝ} (hw : w ∈ infiniteSimplex) :
    BddAbove (Set.range w) := ⟨1, forall_mem_range.mpr (le_one_of_mem_infiniteSimplex hw)⟩

/-- Every element of `infiniteSimplex` converges to `0` as `n → ∞`. -/
theorem tendsto_atTop_nhds_zero_of_mem_infiniteSimplex {w : ℕ → ℝ} (hw : w ∈ infiniteSimplex) :
    Tendsto w atTop (𝓝 0) := hw.2.summable.tendsto_atTop_zero

/-- Every element of `infiniteSimplex` has summable squares. -/
theorem summable_sq_of_mem_infiniteSimplex {w : ℕ → ℝ} (hw : w ∈ infiniteSimplex) :
    Summable fun n ↦ (w n) ^ 2 :=
  hw.2.summable.of_nonneg_of_le (fun n ↦ sq_nonneg (w n)) fun n ↦ by
    simpa only [sq] using mul_le_of_le_one_right (hw.1 n) (le_one_of_mem_infiniteSimplex hw n)

/-- Product Borel measurability of `infiniteSimplex`. -/
theorem measurableSet_infiniteSimplex : MeasurableSet infiniteSimplex := by
  have heq : infiniteSimplex = (⋂ n : ℕ, {w : ℕ → ℝ | 0 ≤ w n}) ∩
      {w : ℕ → ℝ | (∑' n : ℕ, ENNReal.ofReal (w n)) = 1} := by
    ext w; simp only [mem_infiniteSimplex_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine ⟨fun ⟨h0, hsum⟩ ↦ ⟨h0, ?_⟩, fun ⟨h0, htsum⟩ ↦ ⟨h0, ?_⟩⟩
    · rw [← ENNReal.ofReal_tsum_of_nonneg h0 hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]
    · have hs : Summable w := by
        simpa only [ENNReal.toReal_ofReal (h0 _)] using
          ENNReal.summable_toReal (by simp [htsum] : (∑' n : ℕ, ENNReal.ofReal (w n)) ≠ ∞)
      have h1 : ∑' n, w n = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg h0 hs] at htsum
        simpa [ENNReal.toReal_ofReal (tsum_nonneg h0)] using congrArg ENNReal.toReal htsum
      exact h1 ▸ hs.hasSum
  rw [heq]
  exact (MeasurableSet.iInter fun n ↦ measurableSet_le measurable_const (measurable_pi_apply n))
    |>.inter (measurableSet_eq_fun
      (Measurable.tsum fun n ↦ ENNReal.measurable_ofReal.comp (measurable_pi_apply n))
      measurable_const)

/-- Product Borel measurability of `{w : ℕ → ℝ | Antitone w}`. -/
theorem measurableSet_antitone : MeasurableSet {w : ℕ → ℝ | Antitone w} := by
  rw [show {w : ℕ → ℝ | Antitone w} = ⋂ (m : ℕ) (n : ℕ) (_ : m ≤ n), {w | w n ≤ w m} by
    ext; simp [Antitone]]
  exact .iInter fun m ↦ .iInter fun n ↦ .iInter fun _ ↦
    measurableSet_le (measurable_pi_apply n) (measurable_pi_apply m)

/-- Product Borel measurability of `{w : ℕ → ℝ | w ∈ infiniteSimplex ∧ Antitone w}`. -/
theorem measurableSet_antitone_infiniteSimplex :
    MeasurableSet {w : ℕ → ℝ | w ∈ infiniteSimplex ∧ Antitone w} :=
  measurableSet_infiniteSimplex.inter measurableSet_antitone
end InfiniteSimplex

/-! ### Section 2: Measurability, equivariance, and sum preservation of `decreasingRearrangement` -/

section DecreasingRearrangement

private def rearrangementLowerSet {ι : Type*} (r : ι → ℝ) (n : ℕ) : Set ℝ :=
  insert 0 {a | ∃ s : Finset ι, s.card = n + 1 ∧ ∀ i ∈ s, a ≤ r i}

private lemma bddAbove_rearrangementLowerSet_iff {ι : Type*} (r : ι → ℝ) (n : ℕ) :
    BddAbove (rearrangementLowerSet r n) ↔
      ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ ∃ s : Finset ι, s.card ≤ n ∧ ∀ i, i ∉ s → r i ≤ (q : ℝ) := by
  classical
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨q, hMq⟩ := exists_rat_gt M
    have hfin : {i : ι | (q : ℝ) < r i}.Finite := by
      by_contra hinf
      obtain ⟨t, htsub, htcard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
      exact (hM (Set.mem_insert_of_mem _ ⟨t, htcard, fun i hi ↦ (htsub hi).le⟩)).not_gt hMq
    have hcard : hfin.toFinset.card ≤ n := by
      by_contra! hlt
      obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
      exact (hM (Set.mem_insert_of_mem _
        ⟨t, htcard, fun i hi ↦ (hfin.mem_toFinset.mp (htsub hi)).le⟩)).not_gt hMq
    exact ⟨q, (hM (Set.mem_insert 0 _)).trans hMq.le, hfin.toFinset, hcard,
      fun i hi ↦ not_lt.mp fun hgt ↦ hi (hfin.mem_toFinset.mpr hgt)⟩
  · rintro ⟨q, hq0, s, hs, hrq⟩
    refine ⟨(q : ℝ), ?_⟩; rintro a (rfl | ⟨t, ht, ha⟩)
    · exact hq0
    · obtain ⟨i, hit, his⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : s.card < t.card)
      exact (ha i hit).trans (hrq i his)

/-- Coordinate measurability of `r ↦ TauCeti.decreasingRearrangement r n` for `[Countable ι]`. -/
theorem measurable_decreasingRearrangement {ι : Type*} [Countable ι] (n : ℕ) :
    Measurable fun r : ι → ℝ ↦ TauCeti.decreasingRearrangement r n := by
  have hE : MeasurableSet {r : ι → ℝ | BddAbove (rearrangementLowerSet r n)} := by
    have heq : {r : ι → ℝ | BddAbove (rearrangementLowerSet r n)} =
        ⋃ (q : ℚ) (_ : 0 ≤ (q : ℝ)) (s : Finset ι) (_ : s.card ≤ n),
          ⋂ (i : ι) (_ : i ∉ s), {r : ι → ℝ | r i ≤ (q : ℝ)} := by
      ext r; simp [bddAbove_rearrangementLowerSet_iff]
    rw [heq]
    exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_le (measurable_pi_apply i) measurable_const
  refine measurable_of_Ioi fun c ↦ ?_
  by_cases hc : c < 0
  · have huniv : (fun r : ι → ℝ ↦ TauCeti.decreasingRearrangement r n) ⁻¹' Ioi c = Set.univ := by
      ext r; simp only [mem_preimage, mem_Ioi, mem_univ, iff_true,
        TauCeti.decreasingRearrangement_def]
      change c < sSup (rearrangementLowerSet r n)
      by_cases hb : BddAbove (rearrangementLowerSet r n)
      · exact hc.trans_le (le_csSup hb (Set.mem_insert 0 _))
      · rw [Real.sSup_of_not_bddAbove hb]; exact hc
    rw [huniv]; exact MeasurableSet.univ
  · have hc0 : 0 ≤ c := not_lt.mp hc
    have hiff (r : ι → ℝ) : c < TauCeti.decreasingRearrangement r n ↔
        BddAbove (rearrangementLowerSet r n) ∧
          ∃ s : Finset ι, s.card = n + 1 ∧ ∀ i ∈ s, c < r i := by
      rw [TauCeti.decreasingRearrangement_def]
      change c < sSup (rearrangementLowerSet r n) ↔ _
      constructor
      · intro hlt
        have hb : BddAbove (rearrangementLowerSet r n) := by
          by_contra hnb; rw [Real.sSup_of_not_bddAbove hnb] at hlt; exact hc0.not_gt hlt
        obtain ⟨b, rfl | ⟨s, hs, hb_le⟩, hcb⟩ := (lt_csSup_iff hb ⟨0, Set.mem_insert 0 _⟩).mp hlt
        · exact (hc0.not_gt hcb).elim
        · exact ⟨hb, s, hs, fun i hi ↦ hcb.trans_le (hb_le i hi)⟩
      · rintro ⟨hb, s, hs, hcs⟩
        have hne : s.Nonempty := Finset.card_pos.mp (by omega)
        exact (lt_csSup_iff hb ⟨0, Set.mem_insert 0 _⟩).mpr
          ⟨s.inf' hne r, Set.mem_insert_of_mem _ ⟨s, hs, fun i hi ↦ Finset.inf'_le r hi⟩,
            (Finset.lt_inf'_iff hne).mpr hcs⟩
    have hinter : (fun r : ι → ℝ ↦ TauCeti.decreasingRearrangement r n) ⁻¹' Ioi c =
        {r : ι → ℝ | BddAbove (rearrangementLowerSet r n)} ∩
          ⋃ (s : Finset ι) (_ : s.card = n + 1), ⋂ i ∈ s, {r : ι → ℝ | c < r i} := by
      ext r; simp [hiff]
    rw [hinter]
    exact hE.inter <| MeasurableSet.iUnion fun s ↦ MeasurableSet.iUnion fun _ ↦
      s.measurableSet_biInter fun i _ ↦ measurableSet_lt measurable_const (measurable_pi_apply i)

/-- Joint product Borel measurability of `TauCeti.decreasingRearrangement` for `[Countable ι]`. -/
theorem measurable_decreasingRearrangement_pi {ι : Type*} [Countable ι] :
    Measurable (TauCeti.decreasingRearrangement (ι := ι)) :=
  measurable_pi_iff.mpr measurable_decreasingRearrangement

/-- Relabeling invariance of `TauCeti.decreasingRearrangement` along any equivalence `e : ι' ≃ ι`.
-/
theorem decreasingRearrangement_comp_equiv {ι ι' : Type*} (e : ι' ≃ ι) (r : ι → ℝ) :
    TauCeti.decreasingRearrangement (r ∘ e) = TauCeti.decreasingRearrangement r := by
  ext n; rw [TauCeti.decreasingRearrangement_def, TauCeti.decreasingRearrangement_def]
  congr 2; ext a; simp only [Set.mem_ofPred_eq, Function.comp_apply]
  exact ⟨fun ⟨s, hs, ha⟩ ↦ ⟨s.map e.toEmbedding, by simp [hs], fun i hi ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi; exact ha j hj⟩,
    fun ⟨s, hs, ha⟩ ↦ ⟨s.map e.symm.toEmbedding, by simp [hs], fun j hj ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj; simpa using ha i hi⟩⟩

/-- A nonnegative antitone sequence `w : ℕ → ℝ` equals its own decreasing rearrangement. -/
theorem decreasingRearrangement_of_antitone {w : ℕ → ℝ} (h0 : ∀ n, 0 ≤ w n) (hanti : Antitone w) :
    TauCeti.decreasingRearrangement w = w := by
  have hbdd : BddAbove (Set.range w) := ⟨w 0, by rintro _ ⟨k, rfl⟩; exact hanti (Nat.zero_le k)⟩
  ext n
  refine le_antisymm
    (TauCeti.decreasingRearrangement_le_of_card_le (h0 n) (s := Finset.range n) (by simp)
      fun k hk ↦ hanti (not_lt.mp (by simpa using hk)))
    (TauCeti.le_decreasingRearrangement hbdd (s := Finset.range (n + 1)) (by simp)
      fun k hk ↦ hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

/-- Positive scalar homogeneity of `TauCeti.decreasingRearrangement` for bounded-above families. -/
theorem decreasingRearrangement_const_mul {ι : Type*} {c : ℝ} (hc : 0 ≤ c) {r : ι → ℝ}
    (hr : BddAbove (Set.range r)) (n : ℕ) :
    TauCeti.decreasingRearrangement (fun i ↦ c * r i) n =
      c * TauCeti.decreasingRearrangement r n := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_mul]; exact TauCeti.decreasingRearrangement_zero (ι := ι) n
  · have ⟨M, hM⟩ := hr
    have hr' : BddAbove (Set.range fun i ↦ c * r i) :=
      ⟨c * M, by rintro _ ⟨i, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨i, rfl⟩) hc⟩
    have hkey (a : ℝ) (ha : 0 ≤ a) :
        a < TauCeti.decreasingRearrangement (fun i ↦ c * r i) n ↔
          a < c * TauCeti.decreasingRearrangement r n := by
      rw [TauCeti.lt_decreasingRearrangement_iff hr' ha n, ← div_lt_iff₀' hc_pos,
        TauCeti.lt_decreasingRearrangement_iff hr (div_nonneg ha hc) n]
      simp_rw [div_lt_iff₀' hc_pos]
    have h1 := TauCeti.decreasingRearrangement_nonneg (r := fun i ↦ c * r i) n
    have h2 := mul_nonneg hc (TauCeti.decreasingRearrangement_nonneg (r := r) n)
    rcases lt_trichotomy (TauCeti.decreasingRearrangement (fun i ↦ c * r i) n)
      (c * TauCeti.decreasingRearrangement r n) with h | h | h
    · exact absurd ((hkey _ h1).mpr h) (lt_irrefl _)
    · exact h
    · exact absurd ((hkey _ h2).mp h) (lt_irrefl _)

private lemma ncard_fiber_decreasingRearrangement_eq {ι : Type*} {r : ι → ℝ}
    (hr : Tendsto r cofinite (𝓝 0)) {v : ℝ} (hv : 0 < v) :
    {n : ℕ | TauCeti.decreasingRearrangement r n = v}.Finite ∧
      {i : ι | r i = v}.Finite ∧
      {n : ℕ | TauCeti.decreasingRearrangement r n = v}.ncard = {i : ι | r i = v}.ncard := by
  classical
  have hfin_half : {i : ι | v / 2 < r i}.Finite := by
    simpa only [Filter.eventually_cofinite, not_le] using hr.eventually_le_const (half_pos hv)
  let s : Finset ℝ := insert (v / 2) ((hfin_half.toFinset.filter fun i ↦ r i < v).image r)
  have hs_ne : s.Nonempty := ⟨v / 2, Finset.mem_insert_self _ _⟩
  let a : ℝ := s.max' hs_ne
  have hhalf_a : v / 2 ≤ a := Finset.le_max' s _ (Finset.mem_insert_self _ _)
  have hav : a < v := (Finset.max'_lt_iff s hs_ne).mpr fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact half_lt_self hv
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hi).2
  have hgap_r (i : ι) : a < r i ↔ v ≤ r i := by
    refine ⟨fun hai ↦ ?_, fun hvi ↦ hav.trans_le hvi⟩
    by_contra! hlt
    have hit : i ∈ hfin_half.toFinset := hfin_half.mem_toFinset.mpr (hhalf_a.trans_lt hai)
    exact hai.not_ge (Finset.le_max' s _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hit, hlt⟩, rfl⟩)))
  have hgap_dr (n : ℕ) :
      a < TauCeti.decreasingRearrangement r n ↔ v ≤ TauCeti.decreasingRearrangement r n := by
    refine ⟨fun han ↦ ?_, fun hvn ↦ hav.trans_le hvn⟩
    obtain ⟨i, hi⟩ := TauCeti.exists_eq_decreasingRearrangement hr
      ((half_pos hv).trans_le (hhalf_a.trans han.le))
    exact hi ▸ (hgap_r i).mp (hi.symm ▸ han)
  have hfin_a : {i : ι | a < r i}.Finite := hfin_half.subset fun _ hi ↦ hhalf_a.trans_lt hi
  have hfin_v : {i : ι | v < r i}.Finite := hfin_a.subset fun _ hi ↦ hav.trans hi
  have hcard_lt (c : ℝ) (hc : 0 ≤ c) (hf : {i : ι | c < r i}.Finite) :
      {n : ℕ | c < TauCeti.decreasingRearrangement r n}.Finite ∧
        {n : ℕ | c < TauCeti.decreasingRearrangement r n}.ncard = {i : ι | c < r i}.ncard := by
    rw [TauCeti.setOf_lt_decreasingRearrangement hc hf]
    refine ⟨Set.finite_Iio _, ?_⟩
    rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range,
      Set.ncard_eq_toFinset_card _ hf]
  obtain ⟨hfin_dr_a, hncard_a⟩ := hcard_lt a ((half_pos hv).le.trans hhalf_a) hfin_a
  obtain ⟨hfin_dr_v, hncard_v⟩ := hcard_lt v hv.le hfin_v
  have heq_r : {i : ι | r i = v} = {i : ι | a < r i} \ {i : ι | v < r i} := by
    ext i; simp only [mem_ofPred_eq, Set.mem_sdiff, hgap_r, not_lt]
    exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1⟩
  have heq_dr : {n : ℕ | TauCeti.decreasingRearrangement r n = v} =
      {n : ℕ | a < TauCeti.decreasingRearrangement r n} \
        {n : ℕ | v < TauCeti.decreasingRearrangement r n} := by
    ext n; simp only [mem_ofPred_eq, Set.mem_sdiff, hgap_dr, not_lt]
    exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1⟩
  have hsub_dr : {n : ℕ | v < TauCeti.decreasingRearrangement r n} ⊆
      {n : ℕ | a < TauCeti.decreasingRearrangement r n} := fun _ hn ↦ hav.trans hn
  have hsub_r : {i : ι | v < r i} ⊆ {i : ι | a < r i} := fun _ hi ↦ hav.trans hi
  refine ⟨heq_dr ▸ hfin_dr_a.sdiff, heq_r ▸ hfin_a.sdiff, ?_⟩
  rw [heq_dr, heq_r, Set.ncard_sdiff hsub_dr hfin_dr_v, Set.ncard_sdiff hsub_r hfin_v,
    hncard_a, hncard_v]

private def posFiberSigmaEquiv {α : Type*} (f : α → ℝ) :
    {x : α | 0 < f x} ≃ Σ v : {v : ℝ // 0 < v}, {x : α | f x = v.1} where
  toFun x := ⟨⟨f x.1, x.2⟩, ⟨x.1, rfl⟩⟩
  invFun p := ⟨p.2.1, by rw [Set.mem_ofPred_eq, p.2.2]; exact p.1.2⟩
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨v, hv⟩, ⟨x, hx⟩⟩
    have hfx : f x = v := hx
    cases hfx; rfl

/-- For any family `r : ι → ℝ` tending to `0` along `Filter.cofinite`, there exists an
entry-preserving bijection `{n : ℕ | 0 < decreasingRearrangement r n} ≃ {i : ι | 0 < r i}`. -/
theorem exists_equiv_pos_decreasingRearrangement_of_tendsto {ι : Type*} {r : ι → ℝ}
    (hr : Tendsto r cofinite (𝓝 0)) :
    ∃ e : {n : ℕ | 0 < TauCeti.decreasingRearrangement r n} ≃ {i : ι | 0 < r i},
      ∀ x, r (e x).1 = TauCeti.decreasingRearrangement r x.1 := by
  classical
  let efib (v : {v : ℝ // 0 < v}) :
      {n : ℕ | TauCeti.decreasingRearrangement r n = v.1} ≃ {i : ι | r i = v.1} := by
    obtain ⟨hf1, hf2, hcard⟩ := ncard_fiber_decreasingRearrangement_eq hr v.2
    let _ := hf1.fintype
    let _ := hf2.fintype
    exact Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq, Nat.card_coe_set_eq, hcard])
  exact ⟨(posFiberSigmaEquiv (TauCeti.decreasingRearrangement r)).trans
    ((Equiv.sigmaCongrRight efib).trans (posFiberSigmaEquiv r).symm),
    fun x ↦ (efib ⟨TauCeti.decreasingRearrangement r x.1, x.2⟩ ⟨x.1, rfl⟩).2⟩

/-- **Multiplicity-preserving positive-support bijection.** For any summable family `r : ι → ℝ`,
there exists a bijection `e : {n : ℕ | 0 < decreasingRearrangement r n} ≃ {i : ι | 0 < r i}`
such that `r (e x).1 = decreasingRearrangement r x.1` for every `x`. -/
theorem exists_equiv_pos_decreasingRearrangement {ι : Type*} {r : ι → ℝ} (hsum : Summable r) :
    ∃ e : {n : ℕ | 0 < TauCeti.decreasingRearrangement r n} ≃ {i : ι | 0 < r i},
      ∀ x, r (e x).1 = TauCeti.decreasingRearrangement r x.1 :=
  exists_equiv_pos_decreasingRearrangement_of_tendsto hsum.tendsto_cofinite_zero

private lemma hasSum_comp_decreasingRearrangement {ι : Type*} {r : ι → ℝ}
    (hr0 : ∀ i, 0 ≤ r i) (hsum : Summable r) {g : ℝ → ℝ} (hg0 : g 0 = 0) {s : ℝ}
    (hgs : HasSum (fun i ↦ g (r i)) s) :
    HasSum (fun n ↦ g (TauCeti.decreasingRearrangement r n)) s := by
  obtain ⟨e, he⟩ := exists_equiv_pos_decreasingRearrangement hsum
  have hdr0 (n : ℕ) : 0 ≤ TauCeti.decreasingRearrangement r n :=
    TauCeti.decreasingRearrangement_nonneg n
  have hsupp_dr : Function.support (fun n ↦ g (TauCeti.decreasingRearrangement r n)) ⊆
      {n : ℕ | 0 < TauCeti.decreasingRearrangement r n} :=
    fun n hn ↦ lt_of_le_of_ne (hdr0 n) fun h0 ↦ hn (by simp [← h0, hg0])
  have hsupp_r : Function.support (fun i ↦ g (r i)) ⊆ {i : ι | 0 < r i} :=
    fun i hi ↦ lt_of_le_of_ne (hr0 i) fun h0 ↦ hi (by simp [← h0, hg0])
  rw [← hasSum_subtype_iff_of_support_subset hsupp_dr, ← e.symm.hasSum_iff]
  refine ((hasSum_subtype_iff_of_support_subset hsupp_r).mpr hgs).congr_fun fun y ↦ ?_
  have hy := he (e.symm y); rw [Equiv.apply_symm_apply] at hy; exact congrArg g hy.symm

/-- For any nonnegative summable family `r : ι → ℝ`, `TauCeti.decreasingRearrangement r` has sum
`∑' i, r i`. -/
theorem hasSum_decreasingRearrangement {ι : Type*} {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    (hsum : Summable r) : HasSum (TauCeti.decreasingRearrangement r) (∑' i, r i) :=
  hasSum_comp_decreasingRearrangement hr0 hsum (g := id) rfl hsum.hasSum

/-- For any nonnegative summable family `r : ι → ℝ`, `TauCeti.decreasingRearrangement r` is
summable. -/
theorem summable_decreasingRearrangement {ι : Type*} {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    (hsum : Summable r) : Summable (TauCeti.decreasingRearrangement r) :=
  (hasSum_decreasingRearrangement hr0 hsum).summable

/-- **Sum preservation under `decreasingRearrangement`.** -/
theorem tsum_decreasingRearrangement {ι : Type*} {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    (hsum : Summable r) : ∑' n, TauCeti.decreasingRearrangement r n = ∑' i, r i :=
  (hasSum_decreasingRearrangement hr0 hsum).tsum_eq

/-- **Squared-sum ($\ell^2$) preservation under `decreasingRearrangement`.** -/
theorem tsum_sq_decreasingRearrangement {ι : Type*} {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    (hsum : Summable r) : ∑' n, (TauCeti.decreasingRearrangement r n) ^ 2 = ∑' i, (r i) ^ 2 := by
  have hsum_sq : Summable fun i ↦ (r i) ^ 2 :=
    (hsum.mul_left (∑' j, r j)).of_nonneg_of_le (fun i ↦ sq_nonneg (r i)) fun i ↦ by
      simpa only [sq] using mul_le_mul_of_nonneg_right (hsum.le_tsum i fun j _ ↦ hr0 j) (hr0 i)
  exact (hasSum_comp_decreasingRearrangement hr0 hsum (g := fun x ↦ x ^ 2) (by norm_num)
    hsum_sq.hasSum).tsum_eq

/-- `TauCeti.decreasingRearrangement` maps `infiniteSimplex` into `infiniteSimplex`. -/
theorem decreasingRearrangement_mem_infiniteSimplex {w : ℕ → ℝ} (hw : w ∈ infiniteSimplex) :
    TauCeti.decreasingRearrangement w ∈ infiniteSimplex :=
  ⟨TauCeti.decreasingRearrangement_nonneg,
    tsum_eq_one_of_mem_infiniteSimplex hw ▸ hasSum_decreasingRearrangement hw.1 hw.2.summable⟩

/-- **Infinite-product preservation under `decreasingRearrangement`.** For any nonnegative summable
family `r : ι → ℝ` and any `g : ℝ → ℝ≥0∞` satisfying `g 0 = 1`,
`∏' n, g (TauCeti.decreasingRearrangement r n) = ∏' i, g (r i)`. -/
theorem tprod_decreasingRearrangement {ι : Type*} {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    (hsum : Summable r) {g : ℝ → ℝ≥0∞} (hg0 : g 0 = 1) :
    ∏' n, g (TauCeti.decreasingRearrangement r n) = ∏' i, g (r i) := by
  obtain ⟨e, he⟩ := exists_equiv_pos_decreasingRearrangement hsum
  have hdr0 (n : ℕ) : 0 ≤ TauCeti.decreasingRearrangement r n :=
    TauCeti.decreasingRearrangement_nonneg n
  have hsupp_dr : Function.mulSupport (fun n ↦ g (TauCeti.decreasingRearrangement r n)) ⊆
      {n : ℕ | 0 < TauCeti.decreasingRearrangement r n} :=
    fun n hn ↦ lt_of_le_of_ne (hdr0 n) fun h0 ↦ hn (by simp [← h0, hg0])
  have hsupp_r : Function.mulSupport (fun i ↦ g (r i)) ⊆ {i : ι | 0 < r i} :=
    fun i hi ↦ lt_of_le_of_ne (hr0 i) fun h0 ↦ hi (by simp [← h0, hg0])
  rw [← tprod_subtype_eq_of_mulSupport_subset hsupp_dr,
    ← tprod_subtype_eq_of_mulSupport_subset hsupp_r, ← e.tprod_eq]
  exact tprod_congr fun x ↦ congrArg g (he x).symm

end DecreasingRearrangement

/-! ### Section 3: Weighted discrete probability measures (`discreteSimplexMeasure`) -/

section DiscreteSimplexMeasure
variable {E : Type*} [MeasurableSpace E]

/-- **Weighted discrete atomic measure** `∑_{n = 0}^∞ max(w_n, 0) • δ_{ζ_n}`, encoded via
`ENNReal.ofReal (w n)`. -/
def discreteSimplexMeasure (w : ℕ → ℝ) (ζ : ℕ → E) : Measure E :=
  Measure.sum fun n ↦ ENNReal.ofReal (w n) • Measure.dirac (ζ n)

/-- Defining equation for `PaperLib.ProbabilityTheory.discreteSimplexMeasure`. -/
theorem discreteSimplexMeasure_def (w : ℕ → ℝ) (ζ : ℕ → E) :
    discreteSimplexMeasure w ζ =
      Measure.sum fun n ↦ ENNReal.ofReal (w n) • Measure.dirac (ζ n) := by
  rfl

@[simp, grind =] theorem discreteSimplexMeasure_sethuramanWeight (v : ℕ → ℝ) (ζ : ℕ → E) :
    discreteSimplexMeasure (sethuramanWeight v) ζ = sethuramanMeasure v ζ := by
  rw [discreteSimplexMeasure_def, sethuramanMeasure_def]

@[simp, grind =] theorem discreteSimplexMeasure_apply (w : ℕ → ℝ) (ζ : ℕ → E) {B : Set E}
    (hB : MeasurableSet B) :
    discreteSimplexMeasure w ζ B = ∑' n, ENNReal.ofReal (w n) * B.indicator 1 (ζ n) := by
  simp [discreteSimplexMeasure_def, Measure.sum_apply _ hB, Measure.dirac_apply' _ hB]

/-- Lower Lebesgue integration against `discreteSimplexMeasure w ζ`. -/
theorem lintegral_discreteSimplexMeasure (w : ℕ → ℝ) (ζ : ℕ → E) {f : E → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂discreteSimplexMeasure w ζ = ∑' n, ENNReal.ofReal (w n) * f (ζ n) := by
  simp [discreteSimplexMeasure_def, lintegral_sum_measure, lintegral_smul_measure,
    lintegral_dirac' _ hf]

/-- Integrability criterion for measurable `f : E → ℝ` against `discreteSimplexMeasure w ζ`. -/
theorem integrable_discreteSimplexMeasure_iff {w : ℕ → ℝ} (hw0 : ∀ n, 0 ≤ w n) (ζ : ℕ → E)
    {f : E → ℝ} (hf : Measurable f) :
    Integrable f (discreteSimplexMeasure w ζ) ↔ Summable fun n ↦ w n * |f (ζ n)| := by
  rw [Integrable, and_iff_right hf.aestronglyMeasurable, hasFiniteIntegral_def,
    lintegral_discreteSimplexMeasure w ζ hf.eNorm]
  simp_rw [show ∀ n, ENNReal.ofReal (w n) * ‖f (ζ n)‖ₑ = ENNReal.ofReal (w n * |f (ζ n)|) from
    fun n ↦ by rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_mul (hw0 n)]]
  exact ⟨fun hlt ↦ by simpa only [ENNReal.toReal_ofReal (mul_nonneg (hw0 _) (abs_nonneg _))] using
    ENNReal.summable_toReal hlt.ne, fun hs ↦ hs.tsum_ofReal_lt_top⟩

/-- Bochner integration of measurable `f : E → ℝ` against `discreteSimplexMeasure w ζ`. -/
theorem integral_discreteSimplexMeasure {w : ℕ → ℝ} (hw0 : ∀ n, 0 ≤ w n) (ζ : ℕ → E)
    {f : E → ℝ} (hf : Measurable f) (hint : Integrable f (discreteSimplexMeasure w ζ)) :
    ∫ x, f x ∂discreteSimplexMeasure w ζ = ∑' n, w n * f (ζ n) := by
  rw [discreteSimplexMeasure_def, integral_sum_measure hint]
  exact tsum_congr fun n ↦ by rw [integral_smul_measure, integral_dirac' f (ζ n)
    hf.stronglyMeasurable, ENNReal.toReal_ofReal (hw0 n), smul_eq_mul]

/-- Joint Giry measurability of `(w, ζ) ↦ discreteSimplexMeasure w ζ`. -/
@[fun_prop] theorem measurable_discreteSimplexMeasure :
    Measurable fun p : (ℕ → ℝ) × (ℕ → E) ↦ discreteSimplexMeasure p.1 p.2 :=
  Measure.measurable_measure.mpr fun B hB ↦ by
    simp_rw [discreteSimplexMeasure_apply _ _ hB]
    exact Measurable.tsum fun n ↦
      (ENNReal.measurable_ofReal.comp ((measurable_pi_apply n).comp measurable_fst)).mul
        ((measurable_const.indicator hB).comp ((measurable_pi_apply n).comp measurable_snd))

/-- Giry measurability of `ζ ↦ discreteSimplexMeasure w ζ` for fixed weights `w : ℕ → ℝ`. -/
@[fun_prop] theorem measurable_discreteSimplexMeasure_right (w : ℕ → ℝ) :
    Measurable (discreteSimplexMeasure (E := E) w) :=
  measurable_discreteSimplexMeasure.comp (measurable_const.prodMk measurable_id)

/-- Whenever `w ∈ infiniteSimplex`, `discreteSimplexMeasure w ζ` is a probability measure. -/
theorem isProbabilityMeasure_discreteSimplexMeasure {w : ℕ → ℝ} (hw : w ∈ infiniteSimplex)
    (ζ : ℕ → E) : IsProbabilityMeasure (discreteSimplexMeasure w ζ) := ⟨by
  rw [discreteSimplexMeasure_apply _ _ MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (nonneg_of_mem_infiniteSimplex hw)
    (summable_of_mem_infiniteSimplex hw), tsum_eq_one_of_mem_infiniteSimplex hw,
    ENNReal.ofReal_one]⟩

private lemma lintegral_infinitePi_finset_prod (H : Measure E) [IsProbabilityMeasure H]
    {g : ℕ → E → ℝ≥0∞} (hg : ∀ n, Measurable (g n)) (N : ℕ) :
    ∫⁻ ζ, (∏ n ∈ Finset.range N, g n (ζ n)) ∂Measure.infinitePi (fun _ : ℕ ↦ H) =
      ∏ n ∈ Finset.range N, ∫⁻ x, g n x ∂H := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp_rw [Finset.prod_range_succ]
    have hind : IndepFun (fun ζ : ℕ → E ↦ ∏ n ∈ Finset.range N, g n (ζ n))
        (fun ζ : ℕ → E ↦ g N (ζ N)) (Measure.infinitePi fun _ : ℕ ↦ H) := by
      have hdisj : Disjoint (↑(Finset.range N) : Set ℕ) {N} := by simp
      let φ : (↥(↑(Finset.range N) : Set ℕ) → E) → ℝ≥0∞ :=
        fun y ↦ ∏ i : ↥(↑(Finset.range N) : Set ℕ), g i.1 (y i)
      have hφ : Measurable φ := Finset.measurable_prod Finset.univ fun i _ ↦
        (hg i.1).comp (measurable_pi_apply i)
      have hψ : Measurable fun y : ↥({N} : Set ℕ) → E ↦ g N (y ⟨N, rfl⟩) :=
        (hg N).comp (measurable_pi_apply _)
      refine (indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ H) hdisj).comp hφ hψ |>.congr
        (.of_forall fun ζ ↦ ?_) (.of_forall fun _ ↦ rfl)
      dsimp only [Function.comp_apply, φ, Set.domRestrict]
      exact Finset.prod_coe_sort (Finset.range N) fun n ↦ g n (ζ n)
    have hm1 : Measurable fun ζ : ℕ → E ↦ ∏ n ∈ Finset.range N, g n (ζ n) :=
      Finset.measurable_prod (Finset.range N) fun n _ ↦ (hg n).comp (measurable_pi_apply n)
    have hm2 : Measurable fun ζ : ℕ → E ↦ g N (ζ N) := (hg N).comp (measurable_pi_apply N)
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hm1 hm2 hind
    simp only [Pi.mul_apply] at hmul
    rw [hmul, ih, ← lintegral_map (hg N) (measurable_pi_apply N),
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ H) N]

/-- **Laplace functional of `discreteSimplexMeasure` under i.i.d. atom locations.** -/
theorem laplaceFunctional_infinitePi_discreteSimplexMeasure (H : Measure E)
    [IsProbabilityMeasure H] (w : ℕ → ℝ) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (Measure.infinitePi fun _ : ℕ ↦ H).laplaceFunctional (discreteSimplexMeasure w) f =
      ∏' n, ∫⁻ x, (ENNReal.expNeg (ENNReal.ofReal (w n) * f x) : ℝ≥0∞) ∂H := by
  let Q := Measure.infinitePi fun _ : ℕ ↦ H
  let g : ℕ → E → ℝ≥0∞ := fun n x ↦ (ENNReal.expNeg (ENNReal.ofReal (w n) * f x) : ℝ≥0∞)
  have hg_meas (n : ℕ) : Measurable (g n) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp (hf.const_mul _))
  have hg_le (n : ℕ) (x : E) : g n x ≤ 1 := ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
  rw [Measure.laplaceFunctional_def]
  have hlhs : (fun ζ : ℕ → E ↦ (ENNReal.expNeg (∫⁻ x, f x ∂discreteSimplexMeasure w ζ) : ℝ≥0∞)) =
      fun ζ ↦ ∏' n, g n (ζ n) := by
    ext ζ; rw [lintegral_discreteSimplexMeasure w ζ hf, ENNReal.coe_expNeg_tsum]
  rw [hlhs]
  have hdom : Tendsto (fun N ↦ ∫⁻ ζ, (∏ n ∈ Finset.range N, g n (ζ n)) ∂Q) atTop
      (𝓝 (∫⁻ ζ, (∏' n, g n (ζ n)) ∂Q)) :=
    tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1)
      (fun N ↦ Finset.measurable_prod (Finset.range N) fun n _ ↦
        (hg_meas n).comp (measurable_pi_apply n))
      (fun N ↦ ae_of_all _ fun ζ ↦ Finset.prod_le_one fun n _ ↦ hg_le n (ζ n))
      (by simp)
      (ae_of_all _ fun ζ ↦
        (ENNReal.multipliable_of_le_one fun n ↦ hg_le n (ζ n)).hasProd.tendsto_prod_nat)
  dsimp only [Q] at hdom
  simp_rw [lintegral_infinitePi_finset_prod H hg_meas] at hdom
  refine tendsto_nhds_unique hdom ?_
  exact (ENNReal.multipliable_of_le_one fun n ↦
    (lintegral_mono fun x ↦ hg_le n x).trans_eq (by simp)).hasProd.tendsto_prod_nat

/-- **Equal i.i.d.-atom Giry law under `decreasingRearrangement` (summable form).** -/
theorem map_discreteSimplexMeasure_decreasingRearrangement_of_summable (H : Measure E)
    [IsProbabilityMeasure H] {w : ℕ → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hsum : Summable w) :
    (Measure.infinitePi fun _ : ℕ ↦ H).map
        (discreteSimplexMeasure (TauCeti.decreasingRearrangement w)) =
      (Measure.infinitePi fun _ : ℕ ↦ H).map (discreteSimplexMeasure w) := by
  refine Measure.map_eq_of_laplaceFunctional_eq
    (measurable_discreteSimplexMeasure_right _).aemeasurable
    (measurable_discreteSimplexMeasure_right _).aemeasurable fun f hf ↦ ?_
  rw [laplaceFunctional_infinitePi_discreteSimplexMeasure H _ hf,
    laplaceFunctional_infinitePi_discreteSimplexMeasure H _ hf]
  exact tprod_decreasingRearrangement hw0 hsum
    (g := fun t ↦ ∫⁻ x, (ENNReal.expNeg (ENNReal.ofReal t * f x) : ℝ≥0∞) ∂H) (by simp)

/-- **Equal i.i.d.-atom Giry law on `infiniteSimplex`.** -/
theorem map_discreteSimplexMeasure_decreasingRearrangement (H : Measure E)
    [IsProbabilityMeasure H] {w : ℕ → ℝ} (hw : w ∈ infiniteSimplex) :
    (Measure.infinitePi fun _ : ℕ ↦ H).map
        (discreteSimplexMeasure (TauCeti.decreasingRearrangement w)) =
      (Measure.infinitePi fun _ : ℕ ↦ H).map (discreteSimplexMeasure w) :=
  map_discreteSimplexMeasure_decreasingRearrangement_of_summable H hw.1 hw.2.summable

/-- Singleton evaluation of `discreteSimplexMeasure w ζ` along injective `ζ : ℕ → E`. -/
theorem discreteSimplexMeasure_singleton_apply [MeasurableSingletonClass E] (w : ℕ → ℝ)
    {ζ : ℕ → E} (hζ : Function.Injective ζ) (n : ℕ) :
    discreteSimplexMeasure w ζ {ζ n} = ENNReal.ofReal (w n) := by
  rw [discreteSimplexMeasure_apply w ζ (measurableSet_singleton (ζ n)),
    tsum_eq_single n fun k hk ↦ by simp [hζ.ne hk]]; simp

/-- **Atom weight recovery** `(discreteSimplexMeasure w ζ).real {ζ n} = w n` for injective `ζ`. -/
theorem discreteSimplexMeasure_real_singleton_apply [MeasurableSingletonClass E] {w : ℕ → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) {ζ : ℕ → E} (hζ : Function.Injective ζ) (n : ℕ) :
    (discreteSimplexMeasure w ζ).real {ζ n} = w n := by
  rw [measureReal_def, discreteSimplexMeasure_singleton_apply w hζ n, ENNReal.toReal_ofReal (hw0 n)]

/-- **Singleton-mass rearrangement recovery.** For nonnegative summable weights `w` and injective
`ζ : ℕ → E`, `decreasingRearrangement (x ↦ (discreteSimplexMeasure w ζ).real {x}) =
decreasingRearrangement w`. -/
theorem decreasingRearrangement_real_singleton_discreteSimplexMeasure [MeasurableSingletonClass E]
    {w : ℕ → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hsum : Summable w) {ζ : ℕ → E} (hζ : Function.Injective ζ) :
    TauCeti.decreasingRearrangement (fun x : E ↦ (discreteSimplexMeasure w ζ).real {x}) =
      TauCeti.decreasingRearrangement w := by
  let r : E → ℝ := fun x ↦ (discreteSimplexMeasure w ζ).real {x}
  have hr_apply (n : ℕ) : r (ζ n) = w n := discreteSimplexMeasure_real_singleton_apply hw0 hζ n
  have hr_out {x : E} (hx : x ∉ Set.range ζ) : r x = 0 := by
    have h0 : discreteSimplexMeasure w ζ {x} = 0 := by
      rw [discreteSimplexMeasure_apply w ζ (measurableSet_singleton x), tsum_eq_zero_iff]
      exact fun n ↦ by simp [show ζ n ≠ x from fun h ↦ hx ⟨n, h⟩]
    rw [show r x = (discreteSimplexMeasure w ζ {x}).toReal from rfl, h0, ENNReal.toReal_zero]
  let _ := hsum
  have hsub : TauCeti.decreasingRearrangement (fun y : Set.range ζ ↦ r y.1) =
      TauCeti.decreasingRearrangement r :=
    funext <| TauCeti.decreasingRearrangement_comp_subtypeVal fun x hx ↦ by
      by_contra hnot; exact hx.ne' (hr_out hnot)
  rw [← hsub, ← decreasingRearrangement_comp_equiv (Equiv.ofInjective ζ hζ)]
  congr 1; ext n; exact hr_apply n

/-- **Product diagonal collision mass.** When `{p : E × E | p.1 = p.2}` is measurable,
`w ∈ infiniteSimplex`, and `ζ` is injective, `((discreteSimplexMeasure w ζ).prod
(discreteSimplexMeasure w ζ)).real {p | p.1 = p.2} = ∑' n, (w n) ^ 2`. -/
theorem prod_discreteSimplexMeasure_real_diagonal (hdiag : MeasurableSet {p : E × E | p.1 = p.2})
    {w : ℕ → ℝ} (hw : w ∈ infiniteSimplex) {ζ : ℕ → E} (hζ : Function.Injective ζ) :
    ((discreteSimplexMeasure w ζ).prod (discreteSimplexMeasure w ζ)).real
        {p : E × E | p.1 = p.2} = ∑' n, (w n) ^ 2 := by
  let μ := discreteSimplexMeasure w ζ
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_discreteSimplexMeasure hw ζ
  have hslice (n : ℕ) : μ (Prod.mk (ζ n) ⁻¹' {p : E × E | p.1 = p.2}) = ENNReal.ofReal (w n) := by
    rw [discreteSimplexMeasure_apply w ζ (measurable_prodMk_left hdiag),
      tsum_eq_single n fun k hk ↦ ?_]
    · simp
    · rw [Set.indicator_of_notMem (fun h ↦ hk (hζ h).symm), mul_zero]
  have hprod : (μ.prod μ) {p : E × E | p.1 = p.2} = ENNReal.ofReal (∑' n, (w n) ^ 2) := by
    rw [Measure.prod_apply hdiag,
      lintegral_discreteSimplexMeasure w ζ (measurable_measure_prodMk_left hdiag)]
    simp_rw [hslice, ← ENNReal.ofReal_mul (hw.1 _), ← sq]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ sq_nonneg (w n))
      (summable_sq_of_mem_infiniteSimplex hw)).symm
  rw [measureReal_def, hprod, ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ sq_nonneg (w n))]
end DiscreteSimplexMeasure

/-! ### Section 4: Two-parameter GEM and Poisson–Dirichlet distributions and processes -/

section GemAndPoissonDirichlet

/-- Joint measurability of `sethuramanWeight : (ℕ → ℝ) → (ℕ → ℝ)`. -/
@[fun_prop] theorem measurable_sethuramanWeight_pi : Measurable sethuramanWeight :=
  measurable_pi_iff.mpr measurable_sethuramanWeight

/-- **GEM stick-proportion product law.** Infinite product of
`betaMeasure (1 - α) (θ + ((n : ℝ) + 1) * α)` when `0 ≤ α < 1` and `-α < θ`, and `0` otherwise. -/
def gemStickLaw (α θ : ℝ) : Measure (ℕ → ℝ) :=
  if 0 ≤ α ∧ α < 1 ∧ -α < θ then
    Measure.infinitePi (fun n : ℕ ↦ betaMeasure (1 - α) (θ + ((n : ℝ) + 1) * α)) else 0

/-- Defining equation for `PaperLib.ProbabilityTheory.gemStickLaw`. -/
theorem gemStickLaw_def (α θ : ℝ) :
    gemStickLaw α θ = if 0 ≤ α ∧ α < 1 ∧ -α < θ then
      Measure.infinitePi (fun n : ℕ ↦ betaMeasure (1 - α) (θ + ((n : ℝ) + 1) * α)) else 0 := by
  rfl

/-- Evaluation of `gemStickLaw α θ` for `0 ≤ α < 1` and `-α < θ`. -/
theorem gemStickLaw_of_valid {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    gemStickLaw α θ = Measure.infinitePi fun n : ℕ ↦ betaMeasure (1 - α) (θ + ((n : ℝ) + 1) * α) :=
  ite_eq_left ⟨hα0, hα1, hθ⟩

@[simp] theorem gemStickLaw_of_not_valid {α θ : ℝ} (h : ¬ (0 ≤ α ∧ α < 1 ∧ -α < θ)) :
    gemStickLaw α θ = 0 := ite_eq_right h

/-- **Griffiths–Engen–McCloskey distribution** `(gemStickLaw α θ).map sethuramanWeight`. -/
def gemLaw (α θ : ℝ) : Measure (ℕ → ℝ) := (gemStickLaw α θ).map sethuramanWeight

/-- Defining equation for `PaperLib.ProbabilityTheory.gemLaw`. -/
theorem gemLaw_def (α θ : ℝ) : gemLaw α θ = (gemStickLaw α θ).map sethuramanWeight := by rfl

/-- Evaluation of `gemLaw α θ` for `0 ≤ α < 1` and `-α < θ`. -/
theorem gemLaw_of_valid {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    gemLaw α θ = (Measure.infinitePi fun n : ℕ ↦ betaMeasure (1 - α) (θ + ((n : ℝ) + 1) * α)).map
      sethuramanWeight := by rw [gemLaw_def, gemStickLaw_of_valid hα0 hα1 hθ]

@[simp] theorem gemLaw_of_not_valid {α θ : ℝ} (h : ¬ (0 ≤ α ∧ α < 1 ∧ -α < θ)) :
    gemLaw α θ = 0 := by rw [gemLaw_def, gemStickLaw_of_not_valid h, Measure.map_zero]

/-- **Two-parameter Poisson–Dirichlet distribution**
`(gemLaw α θ).map TauCeti.decreasingRearrangement`. -/
def poissonDirichletLaw (α θ : ℝ) : Measure (ℕ → ℝ) :=
  (gemLaw α θ).map TauCeti.decreasingRearrangement

/-- Defining equation for `PaperLib.ProbabilityTheory.poissonDirichletLaw`. -/
theorem poissonDirichletLaw_def (α θ : ℝ) :
    poissonDirichletLaw α θ = (gemLaw α θ).map TauCeti.decreasingRearrangement := by rfl

/-- Direct pushforward formula for `poissonDirichletLaw α θ` from `gemStickLaw α θ`. -/
theorem poissonDirichletLaw_of_valid {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    poissonDirichletLaw α θ =
      (gemStickLaw α θ).map (TauCeti.decreasingRearrangement ∘ sethuramanWeight) := by
  let _ : ∀ n : ℕ, IsProbabilityMeasure (betaMeasure (1 - α) (θ + ((n : ℝ) + 1) * α)) := fun n ↦
    isProbabilityMeasureBeta (by linarith)
      (by have : 0 ≤ (n : ℝ) * α := mul_nonneg (Nat.cast_nonneg n) hα0; linarith)
  rw [poissonDirichletLaw_def, gemLaw_def,
    Measure.map_map measurable_decreasingRearrangement_pi measurable_sethuramanWeight_pi]

@[simp] theorem poissonDirichletLaw_of_not_valid {α θ : ℝ} (h : ¬ (0 ≤ α ∧ α < 1 ∧ -α < θ)) :
    poissonDirichletLaw α θ = 0 := by
  rw [poissonDirichletLaw_def, gemLaw_of_not_valid h, Measure.map_zero]

/-- **Two-parameter Poisson–Dirichlet process law** on `Measure E`. -/
def poissonDirichletProcessLaw {E : Type*} [MeasurableSpace E] (α θ : ℝ) (H : Measure E) :
    Measure (Measure E) :=
  ((poissonDirichletLaw α θ).prod (Measure.infinitePi fun _ : ℕ ↦ H)).map
    (fun p ↦ discreteSimplexMeasure p.1 p.2)

/-- Defining equation for `PaperLib.ProbabilityTheory.poissonDirichletProcessLaw`. -/
theorem poissonDirichletProcessLaw_def {E : Type*} [MeasurableSpace E] (α θ : ℝ) (H : Measure E) :
    poissonDirichletProcessLaw α θ H =
      ((poissonDirichletLaw α θ).prod (Measure.infinitePi fun _ : ℕ ↦ H)).map
        (fun p ↦ discreteSimplexMeasure p.1 p.2) := by rfl

/-- Direct pushforward formula for `poissonDirichletProcessLaw α θ H` when `0 ≤ α < 1`, `-α < θ`. -/
theorem poissonDirichletProcessLaw_of_valid {E : Type*} [MeasurableSpace E] {α θ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) (H : Measure E) :
    poissonDirichletProcessLaw α θ H =
      (((gemStickLaw α θ).map (TauCeti.decreasingRearrangement ∘ sethuramanWeight)).prod
        (Measure.infinitePi fun _ : ℕ ↦ H)).map (fun p ↦ discreteSimplexMeasure p.1 p.2) := by
  rw [poissonDirichletProcessLaw_def, poissonDirichletLaw_of_valid hα0 hα1 hθ]

@[simp] theorem poissonDirichletProcessLaw_of_not_valid {E : Type*} [MeasurableSpace E] {α θ : ℝ}
    (h : ¬ (0 ≤ α ∧ α < 1 ∧ -α < θ)) (H : Measure E) : poissonDirichletProcessLaw α θ H = 0 := by
  rw [poissonDirichletProcessLaw_def, poissonDirichletLaw_of_not_valid h, Measure.zero_prod,
    Measure.map_zero]

private lemma beta_second_shape_pos {α θ : ℝ} (hα0 : 0 ≤ α) (hθ : -α < θ) (n : ℕ) :
    0 < θ + ((n : ℝ) + 1) * α := by
  have : 0 ≤ (n : ℝ) * α := mul_nonneg (Nat.cast_nonneg n) hα0; linarith

/-- For `0 ≤ α < 1` and `-α < θ`, `gemStickLaw α θ` is a probability measure. -/
theorem isProbabilityMeasure_gemStickLaw {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    IsProbabilityMeasure (gemStickLaw α θ) := by
  let _ : ∀ n : ℕ, IsProbabilityMeasure (betaMeasure (1 - α) (θ + ((n : ℝ) + 1) * α)) :=
    fun n ↦ isProbabilityMeasureBeta (by linarith) (beta_second_shape_pos hα0 hθ n)
  rw [gemStickLaw_of_valid hα0 hα1 hθ]; infer_instance

/-- For `0 ≤ α < 1` and `-α < θ`, `gemLaw α θ` is a probability measure. -/
theorem isProbabilityMeasure_gemLaw {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    IsProbabilityMeasure (gemLaw α θ) := by
  let _ := isProbabilityMeasure_gemStickLaw hα0 hα1 hθ
  exact ⟨by rw [gemLaw_def, Measure.map_apply measurable_sethuramanWeight_pi MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- For `0 ≤ α < 1` and `-α < θ`, `poissonDirichletLaw α θ` is a probability measure. -/
theorem isProbabilityMeasure_poissonDirichletLaw {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : -α < θ) : IsProbabilityMeasure (poissonDirichletLaw α θ) := by
  let _ := isProbabilityMeasure_gemLaw hα0 hα1 hθ
  exact ⟨by rw [poissonDirichletLaw_def,
    Measure.map_apply measurable_decreasingRearrangement_pi MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- For `0 ≤ α < 1`, `-α < θ`, and `[IsProbabilityMeasure H]`,
`poissonDirichletProcessLaw α θ H` is a probability measure. -/
theorem isProbabilityMeasure_poissonDirichletProcessLaw {E : Type*} [MeasurableSpace E]
    {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) (H : Measure E) [IsProbabilityMeasure H] :
    IsProbabilityMeasure (poissonDirichletProcessLaw α θ H) := by
  let _ := isProbabilityMeasure_poissonDirichletLaw hα0 hα1 hθ
  exact ⟨by rw [poissonDirichletProcessLaw_def,
    Measure.map_apply measurable_discreteSimplexMeasure MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

private lemma tendsto_prod_mean_one_sub_gemStickLaw {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : -α < θ) :
    Tendsto (fun N ↦ ∏ j ∈ Finset.range N,
      ((θ + ((j : ℝ) + 1) * α) / (1 + θ + (j : ℝ) * α))) atTop (𝓝 0) := by
  let C : ℝ := max (1 + θ) 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have hlog_le (N : ℕ) : ((N : ℝ) + 1) ≤ Real.exp (∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Real.exp_add]
      have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hstep : (((N : ℝ) + 1 + 1) / ((N : ℝ) + 1)) ≤ Real.exp (1 / ((N : ℝ) + 1)) := by
        rw [show ((N : ℝ) + 1 + 1) / ((N : ℝ) + 1) = 1 / ((N : ℝ) + 1) + 1 by
          field_simp [hposN.ne']; ring]
        exact Real.add_one_le_exp _
      calc ((N + 1 : ℕ) : ℝ) + 1
          = ((N : ℝ) + 1) * (((N : ℝ) + 1 + 1) / ((N : ℝ) + 1)) := by
            push_cast; field_simp [hposN.ne']
        _ ≤ Real.exp (∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1)) * Real.exp (1 / ((N : ℝ) + 1)) :=
            mul_le_mul ih hstep (by positivity) (Real.exp_nonneg _)
  have hharm : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_mono (fun N ↦ (Real.log_le_iff_le_exp (by positivity)).mpr (hlog_le N))
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hprod_bound (N : ℕ) :
      ∏ j ∈ Finset.range N, ((θ + ((j : ℝ) + 1) * α) / (1 + θ + (j : ℝ) * α)) ≤
        Real.exp (-((1 - α) / C) * ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1)) := by
    have hfac (j : ℕ) : ((θ + ((j : ℝ) + 1) * α) / (1 + θ + (j : ℝ) * α)) ≤
        Real.exp (-((1 - α) / C * (1 / ((j : ℝ) + 1)))) := by
      have hden_pos : 0 < 1 + θ + (j : ℝ) * α := by
        have : 0 ≤ (j : ℝ) * α := mul_nonneg (Nat.cast_nonneg j) hα0; linarith
      have hden_le : 1 + θ + (j : ℝ) * α ≤ C * ((j : ℝ) + 1) := by
        have h1 : 1 + θ ≤ C := le_max_left _ _
        have h2 : (j : ℝ) * α ≤ C * (j : ℝ) := by
          simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hα1.le.trans hC1)
            (Nat.cast_nonneg j)
        linarith
      have hquot_ge : (1 - α) / (C * ((j : ℝ) + 1)) ≤ (1 - α) / (1 + θ + (j : ℝ) * α) :=
        div_le_div_of_nonneg_left (by linarith) hden_pos hden_le
      rw [show (θ + ((j : ℝ) + 1) * α) / (1 + θ + (j : ℝ) * α) =
          -(1 - α) / (1 + θ + (j : ℝ) * α) + 1 by field_simp [hden_pos.ne']; ring]
      refine (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr ?_)
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      rw [show -((1 - α) / C * (1 / ((j : ℝ) + 1))) = -(1 - α) / (C * ((j : ℝ) + 1)) by
        field_simp [hCpos.ne', hj1], neg_div, neg_div]
      exact neg_le_neg hquot_ge
    refine (Finset.prod_le_prod₀ (fun j _ ↦ div_nonneg (beta_second_shape_pos hα0 hθ j).le
        (by have : 0 ≤ (j : ℝ) * α := mul_nonneg (Nat.cast_nonneg j) hα0; linarith))
      fun j _ ↦ hfac j).trans_eq ?_
    rw [← Real.exp_sum]; congr 1
    rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine squeeze_zero (fun N ↦ Finset.prod_nonneg fun j _ ↦ div_nonneg
      (beta_second_shape_pos hα0 hθ j).le
      (by have : 0 ≤ (j : ℝ) * α := mul_nonneg (Nat.cast_nonneg j) hα0; linarith)) hprod_bound ?_
  exact Real.tendsto_exp_atBot.comp <|
    hharm.const_mul_atTop_of_neg (neg_neg_of_pos (div_pos (by linarith) hCpos))

private lemma ae_mem_infiniteSimplex_sethuramanWeight_gemStickLaw {α θ : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hθ : -α < θ) :
    ∀ᵐ v ∂gemStickLaw α θ, sethuramanWeight v ∈ infiniteSimplex := by
  let μ : ℕ → Measure ℝ := fun n ↦ betaMeasure (1 - α) (θ + ((n : ℝ) + 1) * α)
  have ha_pos : 0 < 1 - α := by linarith
  have hb_pos (n : ℕ) : 0 < θ + ((n : ℝ) + 1) * α := beta_second_shape_pos hα0 hθ n
  let _ : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ isProbabilityMeasureBeta ha_pos (hb_pos n)
  rw [gemStickLaw_of_valid hα0 hα1 hθ]
  let P := Measure.infinitePi μ
  have hVl (n : ℕ) : HasLaw (fun v : ℕ → ℝ ↦ v n) (μ n) P :=
    (measurePreserving_eval_infinitePi μ n).hasLaw
  have hmem : ∀ᵐ v ∂P, ∀ n, v n ∈ Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun n ↦ (ae_map_iff (hVl n).aemeasurable measurableSet_Ioo).mp
      ((hVl n).map_eq ▸ ae_mem_Ioo_betaMeasure _ _)
  let U : ℕ → (ℕ → ℝ) → ℝ := fun j v ↦ 1 - v j
  have hU_ind : iIndepFun U P :=
    (iIndepFun_eval_infinitePi μ).comp (fun _ x ↦ 1 - x) fun _ ↦ by fun_prop
  have hU_law (j : ℕ) : HasLaw (U j) (betaMeasure (θ + ((j : ℝ) + 1) * α) (1 - α)) P :=
    (hVl j).one_sub_betaMeasure
  have hU_int (j : ℕ) : ∫ v, U j v ∂P = (θ + ((j : ℝ) + 1) * α) / (1 + θ + (j : ℝ) * α) := by
    have h1 := (hU_law j).integral_comp (f := id) aestronglyMeasurable_id
    simp only [Function.comp_def, id_eq] at h1
    rw [h1, integral_id_betaMeasure (hb_pos j) ha_pos]; congr 1; ring
  let R : ℕ → (ℕ → ℝ) → ℝ := fun N v ↦ ∏ j ∈ Finset.range N, U j v
  have hR_meas (N : ℕ) : Measurable (R N) :=
    Finset.measurable_prod (Finset.range N) fun j _ ↦ measurable_const.sub (measurable_pi_apply j)
  have hR_int (N : ℕ) : ∫ v, R N v ∂P =
      ∏ j ∈ Finset.range N, ((θ + ((j : ℝ) + 1) * α) / (1 + θ + (j : ℝ) * α)) := by
    rw [show (fun v ↦ R N v) = fun v ↦ ∏ j : Finset.range N, U j v from
        funext fun v ↦ (Finset.prod_coe_sort (Finset.range N) fun j ↦ U j v).symm,
      (hU_ind.precomp Subtype.val_injective).integral_fun_prod_eq_prod_integral
        fun j ↦ (hU_law j).aemeasurable.aestronglyMeasurable]
    simpa only [hU_int] using
      Finset.prod_coe_sort (Finset.range N) fun j ↦ (θ + ((j : ℝ) + 1) * α) / (1 + θ + (j : ℝ) * α)
  let Rlim : (ℕ → ℝ) → ℝ := fun v ↦ ⨅ N : ℕ, R N v
  have hRlim_meas : Measurable Rlim := .iInf hR_meas
  have hR_int_bound (N : ℕ) :
      ∫⁻ v, ENNReal.ofReal (Rlim v) ∂P ≤ ENNReal.ofReal (∫ v, R N v ∂P) := by
    have hRN_int : Integrable (R N) P := Integrable.of_bound (hR_meas N).aestronglyMeasurable 1 <|
      hmem.mono fun v hv ↦ by
        have hnn : 0 ≤ R N v := Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hv j).2.le
        rw [Real.norm_of_nonneg hnn]
        exact Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (hv j).2.le)
          fun j _ ↦ sub_le_self 1 (hv j).1.le
    rw [ofReal_integral_eq_lintegral_ofReal hRN_int (hmem.mono fun v hv ↦
      Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hv j).2.le)]
    exact lintegral_mono_ae (hmem.mono fun v hv ↦ ENNReal.ofReal_le_ofReal <|
      ciInf_le ⟨0, forall_mem_range.mpr fun k ↦ Finset.prod_nonneg fun j _ ↦
        sub_nonneg.mpr (hv j).2.le⟩ N)
  have ht0 : Tendsto (fun N ↦ ENNReal.ofReal (∫ v, R N v ∂P)) atTop (𝓝 0) := by
    simp_rw [hR_int]
    have hc := (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_prod_mean_one_sub_gemStickLaw hα0 hα1 hθ)
    rwa [ENNReal.ofReal_zero] at hc
  have hRlim_zero_int : ∫⁻ v, ENNReal.ofReal (Rlim v) ∂P = 0 :=
    le_antisymm (ge_of_tendsto' ht0 hR_int_bound) bot_le
  have hRlim_ae : ∀ᵐ v ∂P, ENNReal.ofReal (Rlim v) = 0 :=
    (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hRlim_meas)).mp hRlim_zero_int
  filter_upwards [hmem, hRlim_ae] with v hv h0
  have h01 (N : ℕ) : R N v ∈ Icc (0 : ℝ) 1 :=
    ⟨Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hv j).2.le,
      Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (hv j).2.le)
        fun j _ ↦ sub_le_self 1 (hv j).1.le⟩
  have hanti : Antitone (fun N ↦ R N v) := antitone_nat_of_succ_le fun N ↦ by
    change (∏ j ∈ Finset.range (N + 1), U j v) ≤ R N v
    rw [Finset.prod_range_succ]; exact mul_le_of_le_one_right (h01 N).1 (sub_le_self 1 (hv N).1.le)
  have hlim_eq : ⨅ N : ℕ, R N v = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp h0) (le_ciInf fun N ↦ (h01 N).1)
  have hw_nn : ∀ n, 0 ≤ sethuramanWeight v n :=
    sethuramanWeight_nonneg fun k ↦ ⟨(hv k).1.le, (hv k).2.le⟩
  refine ⟨hw_nn, (hasSum_iff_tendsto_nat_of_nonneg hw_nn 1).mpr ?_⟩
  simp_rw [sum_sethuramanWeight_range]
  have hrem0 : Tendsto (fun N ↦ R N v) atTop (𝓝 0) := by
    rw [← hlim_eq]; exact tendsto_atTop_ciInf hanti ⟨0, forall_mem_range.mpr fun N ↦ (h01 N).1⟩
  simpa using tendsto_const_nhds.sub hrem0

/-- **Almost-sure simplex support of `gemLaw`.** -/
theorem ae_mem_infiniteSimplex_gemLaw {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    ∀ᵐ w ∂gemLaw α θ, w ∈ infiniteSimplex :=
  (ae_map_iff measurable_sethuramanWeight_pi.aemeasurable measurableSet_infiniteSimplex).mpr
    (ae_mem_infiniteSimplex_sethuramanWeight_gemStickLaw hα0 hα1 hθ)

/-- **Almost-sure simplex support of `poissonDirichletLaw`.** -/
theorem ae_mem_infiniteSimplex_poissonDirichletLaw {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : -α < θ) : ∀ᵐ w ∂poissonDirichletLaw α θ, w ∈ infiniteSimplex :=
  (ae_map_iff measurable_decreasingRearrangement_pi.aemeasurable measurableSet_infiniteSimplex).mpr
    ((ae_mem_infiniteSimplex_gemLaw hα0 hα1 hθ).mono fun _ ↦
      decreasingRearrangement_mem_infiniteSimplex)

/-- **Almost-sure monotonicity under `poissonDirichletLaw`.** -/
theorem ae_antitone_poissonDirichletLaw {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    ∀ᵐ w ∂poissonDirichletLaw α θ, Antitone w :=
  (ae_map_iff measurable_decreasingRearrangement_pi.aemeasurable measurableSet_antitone).mpr
    ((ae_mem_infiniteSimplex_gemLaw hα0 hα1 hθ).mono fun _ _ ↦
      TauCeti.antitone_decreasingRearrangement)

private lemma measurable_tsum_sq : Measurable fun w : ℕ → ℝ ↦ ∑' n, (w n) ^ 2 := by
  have heq : (fun w : ℕ → ℝ ↦ ∑' n, (w n) ^ 2) =
      fun w ↦ (∑' n : ℕ, ENNReal.ofReal ((w n) ^ 2)).toReal := by
    ext w
    by_cases hs : Summable fun n ↦ (w n) ^ 2
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ sq_nonneg (w n)) hs,
        ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ sq_nonneg (w n))]
    · rw [tsum_eq_zero_of_not_summable hs]
      have htop : (∑' n : ℕ, ENNReal.ofReal ((w n) ^ 2)) = ∞ := by
        by_contra hnt
        have hst := ENNReal.summable_toReal hnt
        simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at hst
        exact hs hst
      simp [htop]
  rw [heq]
  exact ENNReal.measurable_toReal.comp <| Measurable.tsum fun n ↦
    ENNReal.measurable_ofReal.comp ((measurable_pi_apply n).pow_const 2)

private lemma integral_sq_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, x ^ 2 ∂betaMeasure a b = a * (a + 1) / ((a + b) * (a + b + 1)) := by
  rw [integral_pow_betaMeasure_eq_prod ha hb 2, Finset.prod_range_succ, Finset.prod_range_one]
  simp only [Nat.cast_zero, add_zero, Nat.cast_one]
  field_simp [(add_pos ha hb).ne', (by positivity : a + b + 1 ≠ 0)]

/-- **Expected sum of squared weights under `gemLaw`.** For `0 ≤ α < 1` and `-α < θ`,
`∫ w, (∑' n, (w n) ^ 2) ∂gemLaw α θ = (1 - α) / (1 + θ)`. -/
theorem integral_tsum_sq_gemLaw {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    ∫ w, (∑' n, (w n) ^ 2) ∂gemLaw α θ = (1 - α) / (1 + θ) := by
  let μ : ℕ → Measure ℝ := fun n ↦ betaMeasure (1 - α) (θ + ((n : ℝ) + 1) * α)
  have ha_pos : 0 < 1 - α := by linarith
  have hb_pos (n : ℕ) : 0 < θ + ((n : ℝ) + 1) * α := beta_second_shape_pos hα0 hθ n
  have h1θ_pos : 0 < 1 + θ := by linarith [ha_pos, hb_pos 0]
  let _ : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ isProbabilityMeasureBeta ha_pos (hb_pos n)
  let P := Measure.infinitePi μ
  have hP_eq : gemStickLaw α θ = P := gemStickLaw_of_valid hα0 hα1 hθ
  rw [gemLaw_def, integral_map measurable_sethuramanWeight_pi.aemeasurable
    measurable_tsum_sq.aestronglyMeasurable, hP_eq]
  have hae_simplex : ∀ᵐ v ∂P, sethuramanWeight v ∈ infiniteSimplex :=
    hP_eq ▸ ae_mem_infiniteSimplex_sethuramanWeight_gemStickLaw hα0 hα1 hθ
  have hf_int : Integrable (fun v : ℕ → ℝ ↦ ∑' n, (sethuramanWeight v n) ^ 2) P :=
    Integrable.of_bound
      (measurable_tsum_sq.comp measurable_sethuramanWeight_pi).aestronglyMeasurable 1 <|
        hae_simplex.mono fun v hv ↦ by
          rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
          exact (Summable.tsum_le_tsum (fun n ↦ by
              simpa only [sq] using
                mul_le_of_le_one_right (hv.1 n) (le_one_of_mem_infiniteSimplex hv n))
            (summable_sq_of_mem_infiniteSimplex hv) hv.2.summable).trans_eq hv.2.tsum_eq
  have hVl (n : ℕ) : HasLaw (fun v : ℕ → ℝ ↦ v n) (μ n) P :=
    (measurePreserving_eval_infinitePi μ n).hasLaw
  have hW2_int (n : ℕ) : Integrable (fun v ↦ (sethuramanWeight v n) ^ 2) P :=
    Integrable.of_bound ((measurable_sethuramanWeight n).pow_const 2).aestronglyMeasurable 1 <|
      hae_simplex.mono fun v hv ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (hv.1 n) (le_one_of_mem_infiniteSimplex hv n)
  let q : ℕ → ℝ := fun j ↦
    (θ + ((j : ℝ) + 1) * α) * (1 + θ + ((j : ℝ) + 1) * α) /
      ((1 + θ + (j : ℝ) * α) * (2 + θ + (j : ℝ) * α))
  let T : ℕ → ℝ := fun n ↦ ((1 - α) / (1 + θ + (n : ℝ) * α)) * ∏ j ∈ Finset.range n, q j
  have hm_eq (n : ℕ) : ∫ v, (sethuramanWeight v n) ^ 2 ∂P = T n - T (n + 1) := by
    let Z : ℕ → (ℕ → ℝ) → ℝ := fun j v ↦ if j = n then (v n) ^ 2 else (1 - v j) ^ 2
    have hZ_ind : iIndepFun Z P :=
      (iIndepFun_eval_infinitePi μ).comp (fun j x ↦ if j = n then x ^ 2 else (1 - x) ^ 2)
        (fun j ↦ by split_ifs <;> fun_prop) |>.congr
        fun j ↦ .of_forall fun v ↦ by dsimp [Z]; split_ifs with hj <;> simp [hj]
    have hZ_meas (j : ℕ) : AEStronglyMeasurable (Z j) P := by
      dsimp only [Z]; split_ifs
      · exact ((measurable_pi_apply n).pow_const 2).aestronglyMeasurable
      · exact ((measurable_const.sub (measurable_pi_apply j)).pow_const 2).aestronglyMeasurable
    have hW2_Z : (fun v ↦ (sethuramanWeight v n) ^ 2) =
        fun v ↦ ∏ j ∈ insert n (Finset.range n), Z j v := by
      ext v; rw [sethuramanWeight_def, mul_pow, ← Finset.prod_pow,
        Finset.prod_insert Finset.notMem_range_self]
      simp only [Z, ite_true]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by simp [Nat.ne_of_lt (Finset.mem_range.mp hj)]
    rw [hW2_Z, show (fun v ↦ ∏ j ∈ insert n (Finset.range n), Z j v) =
        fun v ↦ ∏ j : ↥(insert n (Finset.range n)), Z j.1 v from
          funext fun v ↦ (Finset.prod_coe_sort _ fun j ↦ Z j v).symm,
      (hZ_ind.precomp Subtype.val_injective).integral_fun_prod_eq_prod_integral fun j ↦ hZ_meas j.1,
      Finset.prod_coe_sort (insert n (Finset.range n)) fun j ↦ ∫ v, Z j v ∂P,
      Finset.prod_insert Finset.notMem_range_self]
    have hint_n : ∫ v, Z n v ∂P =
        (1 - α) * (2 - α) / ((1 + θ + (n : ℝ) * α) * (2 + θ + (n : ℝ) * α)) := by
      simp only [Z, ite_true]
      have h1 := (hVl n).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
      simp only [Function.comp_def] at h1
      rw [h1, integral_sq_betaMeasure ha_pos (hb_pos n)]; congr 1 <;> ring
    have hint_j (j : ℕ) (hj : j ∈ Finset.range n) : ∫ v, Z j v ∂P = q j := by
      simp only [Z, ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hj))]
      have h1 := (hVl j).one_sub_betaMeasure.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
      simp only [Function.comp_def] at h1
      rw [h1, integral_sq_betaMeasure (hb_pos j) ha_pos]; dsimp only [q]; congr 1 <;> ring
    rw [hint_n, Finset.prod_congr rfl hint_j]; dsimp only [T]
    rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one]
    set Pprod := ∏ j ∈ Finset.range n, q j
    let D1 : ℝ := 1 + θ + (n : ℝ) * α
    let D2 : ℝ := 2 + θ + (n : ℝ) * α
    let D3 : ℝ := 1 + θ + ((n : ℝ) + 1) * α
    have hna : 0 ≤ (n : ℝ) * α := mul_nonneg (Nat.cast_nonneg n) hα0
    have hd1 : D1 ≠ 0 := by dsimp [D1]; linarith
    have hd2 : D2 ≠ 0 := by dsimp [D2]; linarith
    have hd3 : D3 ≠ 0 := by dsimp [D3]; linarith [hα0]
    change ((1 - α) * (2 - α) / (D1 * D2)) * Pprod =
      (1 - α) / D1 * Pprod -
        (1 - α) / D3 * (Pprod * ((θ + ((n : ℝ) + 1) * α) * D3 / (D1 * D2)))
    have hrel : (2 - α) + (θ + ((n : ℝ) + 1) * α) = D2 := by dsimp [D2]; ring
    field_simp [hd1, hd2, hd3]
    linear_combination (1 - α) * Pprod * D3 * hrel
  have hT_tendsto : Tendsto T atTop (𝓝 0) := by
    have hq_nn (j : ℕ) : 0 ≤ q j := by
      dsimp only [q]
      have hd1 : 0 < 1 + θ + (j : ℝ) * α := by
        have : 0 ≤ (j : ℝ) * α := mul_nonneg (Nat.cast_nonneg j) hα0; linarith
      exact div_nonneg (mul_nonneg (hb_pos j).le (by linarith [hα0]))
        (mul_nonneg hd1.le (by linarith))
    have hq_le (j : ℕ) : q j ≤ (θ + ((j : ℝ) + 1) * α) / (1 + θ + (j : ℝ) * α) := by
      have hd1 : 0 < 1 + θ + (j : ℝ) * α := by
        have : 0 ≤ (j : ℝ) * α := mul_nonneg (Nat.cast_nonneg j) hα0; linarith
      have hd2 : 0 < 2 + θ + (j : ℝ) * α := by linarith
      have hrw : q j = ((θ + ((j : ℝ) + 1) * α) / (1 + θ + (j : ℝ) * α)) *
          ((1 + θ + ((j : ℝ) + 1) * α) / (2 + θ + (j : ℝ) * α)) := by
        dsimp only [q]; field_simp [hd1.ne', hd2.ne']
      rw [hrw]
      exact mul_le_of_le_one_right (div_nonneg (hb_pos j).le hd1.le)
        ((div_le_one hd2).mpr (by linarith))
    refine squeeze_zero (fun n ↦ mul_nonneg (div_nonneg ha_pos.le
        (by have : 0 ≤ (n : ℝ) * α := mul_nonneg (Nat.cast_nonneg n) hα0; linarith))
        (Finset.prod_nonneg fun j _ ↦ hq_nn j))
      (fun n ↦ mul_le_mul (div_le_div_of_nonneg_left ha_pos.le h1θ_pos
          (by have : 0 ≤ (n : ℝ) * α := mul_nonneg (Nat.cast_nonneg n) hα0; linarith))
        (Finset.prod_le_prod₀ (fun j _ ↦ hq_nn j) fun j _ ↦ hq_le j)
        (Finset.prod_nonneg fun j _ ↦ hq_nn j) (div_nonneg ha_pos.le h1θ_pos.le)) ?_
    simpa using (tendsto_prod_mean_one_sub_gemStickLaw hα0 hα1 hθ).const_mul ((1 - α) / (1 + θ))
  have hsum_m : HasSum (fun n ↦ ∫ v, (sethuramanWeight v n) ^ 2 ∂P) ((1 - α) / (1 + θ)) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg
      (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) _).mpr ?_
    have htel (N : ℕ) :
        (∑ n ∈ Finset.range N, ∫ v, (sethuramanWeight v n) ^ 2 ∂P) = T 0 - T N := by
      rw [Finset.sum_congr rfl fun n _ ↦ hm_eq n, Finset.sum_range_sub']
    simp_rw [htel]
    have hT0 : T 0 = (1 - α) / (1 + θ) := by simp [T]
    simpa [hT0] using tendsto_const_nhds.sub hT_tendsto
  have hofReal : ENNReal.ofReal (∫ v, (∑' n, (sethuramanWeight v n) ^ 2) ∂P) =
      ENNReal.ofReal ((1 - α) / (1 + θ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ ↦ tsum_nonneg fun _ ↦
        sq_nonneg _),
      lintegral_congr_ae (hae_simplex.mono fun v hv ↦
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
          (summable_sq_of_mem_infiniteSimplex hv)),
      lintegral_tsum fun n ↦
        ((measurable_sethuramanWeight n).pow_const 2).ennreal_ofReal.aemeasurable]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hW2_int _) (ae_of_all _ fun _ ↦ sq_nonneg _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      hsum_m.summable, hsum_m.tsum_eq]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
    (div_nonneg ha_pos.le h1θ_pos.le)).mp hofReal

/-- **Expected sum of squared weights under `poissonDirichletLaw`.** For `0 ≤ α < 1` and `-α < θ`,
`∫ w, (∑' n, (w n) ^ 2) ∂poissonDirichletLaw α θ = (1 - α) / (1 + θ)`. -/
theorem integral_tsum_sq_poissonDirichletLaw {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ : -α < θ) : ∫ w, (∑' n, (w n) ^ 2) ∂poissonDirichletLaw α θ = (1 - α) / (1 + θ) := by
  rw [poissonDirichletLaw_def, integral_map measurable_decreasingRearrangement_pi.aemeasurable
    measurable_tsum_sq.aestronglyMeasurable,
    integral_congr_ae ((ae_mem_infiniteSimplex_gemLaw hα0 hα1 hθ).mono fun w hw ↦
      tsum_sq_decreasingRearrangement hw.1 hw.2.summable),
    integral_tsum_sq_gemLaw hα0 hα1 hθ]

/-- **Strict reversal event under `gemLaw` (Al-Labadi & Zarepour 2014, Lemma 2.1).** For all
`0 ≤ α < 1` and `-α < θ`, `0 < gemLaw α θ {w | w 0 < w 1}`. -/
theorem gemLaw_first_lt_second_pos {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    0 < gemLaw α θ {w | w 0 < w 1} := by
  let μ : ℕ → Measure ℝ := fun n ↦ betaMeasure (1 - α) (θ + ((n : ℝ) + 1) * α)
  have ha_pos : 0 < 1 - α := by linarith
  have hb_pos (n : ℕ) : 0 < θ + ((n : ℝ) + 1) * α := beta_second_shape_pos hα0 hθ n
  let _ : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ isProbabilityMeasureBeta ha_pos (hb_pos n)
  have hm_ev : MeasurableSet {w : ℕ → ℝ | w 0 < w 1} :=
    measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)
  rw [gemLaw_of_valid hα0 hα1 hθ, Measure.map_apply measurable_sethuramanWeight_pi hm_ev]
  let pair : (ℕ → ℝ) → ℝ × ℝ := fun v ↦ (v 0, v 1)
  have hpair : Measurable pair := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hsub : pair ⁻¹' (Ioo (0 : ℝ) (1 / 3) ×ˢ Ioo (1 / 2 : ℝ) 1) ⊆
      sethuramanWeight ⁻¹' {w : ℕ → ℝ | w 0 < w 1} := by
    rintro v ⟨⟨_, h0u⟩, ⟨h1l, _⟩⟩
    simp only [mem_preimage, mem_ofPred_eq, sethuramanWeight_zero, sethuramanWeight_succ]
    nlinarith
  have hpos0 : 0 < μ 0 (Ioo 0 (1 / 3)) := by
    have hx : (1 / 6 : ℝ) ∈ Measure.support (μ 0) := by
      rw [support_betaMeasure ha_pos (hb_pos 0)]; constructor <;> norm_num
    exact (Measure.mem_support_iff_forall _).mp hx _
      (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
  have hpos1 : 0 < μ 1 (Ioo (1 / 2) 1) := by
    have hx : (3 / 4 : ℝ) ∈ Measure.support (μ 1) := by
      rw [support_betaMeasure ha_pos (hb_pos 1)]; constructor <;> norm_num
    exact (Measure.mem_support_iff_forall _).mp hx _
      (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
  have heval := Measure.infinitePi_map_eval_prod (P := μ) (show (0 : ℕ) ≠ 1 by decide)
  calc 0 < μ 0 (Ioo 0 (1 / 3)) * μ 1 (Ioo (1 / 2) 1) := ENNReal.mul_pos hpos0.ne' hpos1.ne'
    _ = ((μ 0).prod (μ 1)) (Ioo 0 (1 / 3) ×ˢ Ioo (1 / 2) 1) := (Measure.prod_prod _ _).symm
    _ = (Measure.infinitePi μ) (pair ⁻¹' (Ioo 0 (1 / 3) ×ˢ Ioo (1 / 2) 1)) := by
        rw [← heval, Measure.map_apply hpair (measurableSet_Ioo.prod measurableSet_Ioo)]
    _ ≤ (Measure.infinitePi μ) (sethuramanWeight ⁻¹' {w | w 0 < w 1}) := measure_mono hsub

/-- **Failure of almost-sure monotonicity under `gemLaw`.** For every `0 ≤ α < 1` and `-α < θ`,
`¬ ∀ᵐ w ∂gemLaw α θ, Antitone w`. -/
theorem not_ae_antitone_gemLaw {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) :
    ¬ ∀ᵐ w ∂gemLaw α θ, Antitone w := fun hanti ↦
  (gemLaw_first_lt_second_pos hα0 hα1 hθ).ne' <| measure_mono_null
    (show {w : ℕ → ℝ | w 0 < w 1} ⊆ {w | ¬ Antitone w} from
      fun _ hw ha ↦ hw.not_ge (ha (Nat.zero_le 1)))
    (ae_iff.mp hanti)

/-- **Unranked vs. ranked Poisson–Dirichlet process law.** For `[IsProbabilityMeasure H]`,
`0 ≤ α < 1`, and `-α < θ`, `poissonDirichletProcessLaw α θ H` coincides with the pushforward of
`(gemLaw α θ).prod (Measure.infinitePi fun _ : ℕ ↦ H)` along `discreteSimplexMeasure`. -/
theorem poissonDirichletProcessLaw_eq_gemLaw_map {E : Type*} [MeasurableSpace E] {α θ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) (H : Measure E) [IsProbabilityMeasure H] :
    poissonDirichletProcessLaw α θ H =
      ((gemLaw α θ).prod (Measure.infinitePi fun _ : ℕ ↦ H)).map
        (fun p ↦ discreteSimplexMeasure p.1 p.2) := by
  let Q := Measure.infinitePi fun _ : ℕ ↦ H
  let _ := isProbabilityMeasure_gemLaw hα0 hα1 hθ
  have hprod : ((gemLaw α θ).map TauCeti.decreasingRearrangement).prod Q =
      ((gemLaw α θ).prod Q).map (Prod.map TauCeti.decreasingRearrangement id) := by
    rw [← Measure.map_prod_map (gemLaw α θ) Q measurable_decreasingRearrangement_pi measurable_id,
      Measure.map_id]
  rw [poissonDirichletProcessLaw_def, poissonDirichletLaw_def, hprod,
    Measure.map_map measurable_discreteSimplexMeasure
      (measurable_decreasingRearrangement_pi.prodMap measurable_id)]
  simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]
  ext B hB
  have hm1 : Measurable fun p : (ℕ → ℝ) × (ℕ → E) ↦
      discreteSimplexMeasure (TauCeti.decreasingRearrangement p.1) p.2 :=
    measurable_discreteSimplexMeasure.comp
      (measurable_decreasingRearrangement_pi.prodMap measurable_id)
  rw [Measure.map_apply hm1 hB, Measure.map_apply measurable_discreteSimplexMeasure hB,
    Measure.prod_apply (hm1 hB), Measure.prod_apply (measurable_discreteSimplexMeasure hB)]
  refine lintegral_congr_ae ((ae_mem_infiniteSimplex_gemLaw hα0 hα1 hθ).mono fun w hw ↦ ?_)
  have heq := congrArg (fun ν : Measure (Measure E) ↦ ν B)
    (map_discreteSimplexMeasure_decreasingRearrangement H hw)
  rw [Measure.map_apply (measurable_discreteSimplexMeasure_right _) hB,
    Measure.map_apply (measurable_discreteSimplexMeasure_right _) hB] at heq
  exact heq

/-- **Identity with Sethuraman's canonical Dirichlet-process law at `α = 0`.** -/
theorem poissonDirichletProcessLaw_zero_eq {E : Type*} [MeasurableSpace E] {θ : ℝ} (hθ : 0 < θ)
    (H : Measure E) [IsProbabilityMeasure H] :
    poissonDirichletProcessLaw 0 θ H =
      (sethuramanSampleLaw (ENNReal.ofReal θ • H)).map
        (fun p ↦ sethuramanMeasure p.1 p.2) := by
  let α₀ : Measure E := ENNReal.ofReal θ • H
  have hα₀_real : α₀.real Set.univ = θ := by
    simp [α₀, measureReal_def, ENNReal.toReal_ofReal hθ.le]
  have hα₀_norm : (α₀ Set.univ)⁻¹ • α₀ = H := by
    have huniv : α₀ Set.univ = ENNReal.ofReal θ := by simp [α₀]
    rw [huniv, smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hθ).ne'
      ENNReal.ofReal_ne_top, one_smul]
  let _ := isProbabilityMeasureBeta one_pos hθ
  let Q := Measure.infinitePi fun _ : ℕ ↦ H
  let PV := Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 θ
  have hstick : gemStickLaw 0 θ = PV := by
    rw [gemStickLaw_of_valid le_rfl zero_lt_one (by linarith)]; simp [PV]
  have hprod : (PV.map sethuramanWeight).prod Q =
      (PV.prod Q).map (Prod.map sethuramanWeight id) := by
    rw [← Measure.map_prod_map PV Q measurable_sethuramanWeight_pi measurable_id, Measure.map_id]
  rw [poissonDirichletProcessLaw_eq_gemLaw_map le_rfl zero_lt_one (by linarith) H,
    gemLaw_def, hstick, hprod,
    Measure.map_map measurable_discreteSimplexMeasure
      (measurable_sethuramanWeight_pi.prodMap measurable_id),
    sethuramanSampleLaw_def, hα₀_real, hα₀_norm]
  rfl

section PitmanYorBridge
/-- **Identity with Pitman–Yor's canonical stick-breaking law.** Whenever `0 ≤ α < 1`,
`-α < θ`, and `[IsProbabilityMeasure H]`, `poissonDirichletProcessLaw α θ H` equals the
pushforward of `pitmanYorSampleLaw α θ H` along `(v, ζ) ↦ sethuramanMeasure v ζ`. -/
theorem poissonDirichletProcessLaw_eq_map_pitmanYorSampleLaw {E : Type*} [MeasurableSpace E]
    {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ) (H : Measure E)
    [IsProbabilityMeasure H] :
    poissonDirichletProcessLaw α θ H =
      (pitmanYorSampleLaw α θ H).map (fun p ↦ sethuramanMeasure p.1 p.2) := by
  let Q := Measure.infinitePi fun _ : ℕ ↦ H
  let PV := Measure.infinitePi (pitmanYorBetaLaw α θ)
  have hstick : gemStickLaw α θ = PV := by
    rw [gemStickLaw_of_valid hα0 hα1 hθ]
    congr 1; ext n; rw [pitmanYorBetaLaw_def]
  have hprod : (PV.map sethuramanWeight).prod Q =
      (PV.prod Q).map (Prod.map sethuramanWeight id) := by
    rw [← Measure.map_prod_map PV Q measurable_sethuramanWeight_pi measurable_id, Measure.map_id]
  rw [poissonDirichletProcessLaw_eq_gemLaw_map hα0 hα1 hθ H,
    gemLaw_def, hstick, hprod,
    Measure.map_map measurable_discreteSimplexMeasure
      (measurable_sethuramanWeight_pi.prodMap measurable_id),
    pitmanYorSampleLaw_def]
  congr 1

/-- **Equivalence with `ProbabilityTheory.IsPitmanYorProcess`.** A map `D : Ω → Measure E` is a
Pitman–Yor process `PY(α, θ, H)` under `P` if and only if `P` and `H` are probability measures,
`0 ≤ α < 1`, `-α < θ`, `D` is Giry-measurable, and `D` has law `poissonDirichletProcessLaw α θ H`
under `P`. -/
theorem isPitmanYorProcess_iff_hasLaw_poissonDirichletProcessLaw
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {D : Ω → Measure E} {α θ : ℝ} {H : Measure E} :
    IsPitmanYorProcess P D α θ H ↔
      IsProbabilityMeasure P ∧ IsProbabilityMeasure H ∧ 0 ≤ α ∧ α < 1 ∧ -α < θ ∧
        Measurable D ∧ HasLaw D (poissonDirichletProcessLaw α θ H) P := by
  rw [isPitmanYorProcess_iff]
  constructor
  · rintro ⟨hP, hD, hH, hα0, hα1, hθ, hmap⟩
    refine ⟨hP, hH, hα0, hα1, hθ, hD, ⟨hD.aemeasurable, ?_⟩⟩
    rwa [poissonDirichletProcessLaw_eq_map_pitmanYorSampleLaw hα0 hα1 hθ H]
  · rintro ⟨hP, hH, hα0, hα1, hθ, hD, hlaw⟩
    refine ⟨hP, hD, hH, hα0, hα1, hθ, ?_⟩
    rw [← poissonDirichletProcessLaw_eq_map_pitmanYorSampleLaw hα0 hα1 hθ H]
    exact hlaw.map_eq

end PitmanYorBridge
end GemAndPoissonDirichlet

section
private lemma isProbabilityMeasure_restrict_Icc_zero_one :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc 0 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

example :
    let H : Measure ℝ := volume.restrict (Icc 0 1)
    let P := (poissonDirichletLaw (1 / 2) (1 / 2)).prod (Measure.infinitePi fun _ : ℕ ↦ H)
    IsPitmanYorProcess P (fun p ↦ discreteSimplexMeasure p.1 p.2) (1 / 2) (1 / 2) H ∧
      ∫ w, (∑' n, (w n) ^ 2) ∂poissonDirichletLaw (1 / 2) (1 / 2) = 1 / 3 := by
  intro H P
  let _ : IsProbabilityMeasure H := isProbabilityMeasure_restrict_Icc_zero_one
  let _ := isProbabilityMeasure_poissonDirichletLaw (α := 1 / 2) (θ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨isPitmanYorProcess_iff_hasLaw_poissonDirichletProcessLaw.mpr
    ⟨inferInstance, inferInstance, by norm_num, by norm_num, by norm_num,
      measurable_discreteSimplexMeasure, ⟨measurable_discreteSimplexMeasure.aemeasurable, rfl⟩⟩, ?_⟩
  rw [integral_tsum_sq_poissonDirichletLaw (by norm_num) (by norm_num) (by norm_num)]; norm_num
end

end PaperLib.ProbabilityTheory
