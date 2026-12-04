module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Lions' Reverse Hölder Atomic Measure Theorem

This module proves Lions' measure-theoretic reverse Hölder atomic decomposition theorem (the
measure-theoretic core of the second concentration-compactness principle) and its continuous
test-function criteria under standard Lean axioms.

## Main results

- `MeasureTheory.exists_measurableSet_subset_measure_pos_le` and
  `MeasureTheory.exists_disjoint_iUnion_measure_le`: halving and countable exhaustion of any
  finite-measure set for an atomless measure (`NoAtoms`).
- `MeasureTheory.countable_setOf_measure_singleton_pos`: any finite measure has at most countably
  many singletons of positive measure.
- `MeasureTheory.noAtoms_of_nullSingletonClass`: every finite measure with null singletons on a
  countably separated measurable space has `NoAtoms`.
- `MeasureTheory.measure_eq_zero_of_reverseHolder_of_noAtoms`: if finite measures `μ, ν` satisfy
  `ν.real E ^ (1 / q) ≤ C * μ.real E ^ (1 / p)` for all measurable `E` with `0 < p < q` and
  `NoAtoms μ`, then `ν = 0`.
- `MeasureTheory.reverseHolder_atomic_decomposition`: on a countably separated measurable space,
  finite measures satisfying the reverse Hölder inequality with `0 < p < q` yield a countable
  atomic set `J = {x | 0 < ν {x}}`, the pure atomic representation
  `ν = Measure.sum (fun x : J ↦ ν {x.1} • Measure.dirac x.1)`, the pointwise bound
  `ν.real {x} ^ (p / q) ≤ C ^ p * μ.real {x}`, and the measure domination
  `Measure.sum (fun x : J ↦ ENNReal.ofReal (ν.real {x.1} ^ (p / q)) • Measure.dirac x.1) ≤
    ENNReal.ofReal (C ^ p) • μ`.
- `MeasureTheory.reverseHolder_of_boundedContinuous`,
  `MeasureTheory.reverseHolder_atomic_decomposition_of_boundedContinuous`,
  `MeasureTheory.reverseHolder_of_compactlySupported`, and
  `MeasureTheory.reverseHolder_atomic_decomposition_of_compactlySupported`: continuous and
  compactly-supported test-function criteria implying the measurable-set reverse Hölder inequality
  and the resulting atomic decomposition on metric Borel spaces.
- `MeasureTheory.reverseHolder_positive_witness_dirac_real` and
  `MeasureTheory.reverseHolder_sharpness_witness_eq_exp_real`: non-degenerate positive and
  exponent-sharpness witnesses on `ℝ`.
-/

open Set Filter Topology Function
open scoped ENNReal NNReal CompactlySupported

public section

namespace MeasureTheory

section NoAtomsExhaustion

variable {α : Type*} [MeasurableSpace α]

private lemma exists_measurableSet_subset_measure_pos_le_half {μ : Measure α} [NoAtoms μ]
    {s : Set α} (hs : MeasurableSet s) (hpos : 0 < μ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t ≤ μ s / 2 := by
  obtain ⟨u, hus, hu, hu_pos, hu_lt⟩ := NoAtoms.exists_measurable_subset_lt hs hpos
  have hdiff : μ u + μ (s \ u) = μ s := by
    rw [← measure_union disjoint_sdiff_self_right (hs.diff hu), union_sdiff_cancel hus]
  have hcompl_pos : 0 < μ (s \ u) := by
    by_contra h
    have h0 : μ (s \ u) = 0 := le_antisymm (not_lt.mp h) bot_le
    rw [h0, add_zero] at hdiff
    exact hu_lt.ne hdiff
  by_cases hle : μ u ≤ μ (s \ u)
  · refine ⟨u, hus, hu, hu_pos, ?_⟩
    rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    calc μ u * 2 = μ u + μ u := by rw [mul_two]
      _ ≤ μ u + μ (s \ u) := add_le_add_right hle _
      _ = μ s := hdiff
  · refine ⟨s \ u, sdiff_subset, hs.diff hu, hcompl_pos, ?_⟩
    have hle' : μ (s \ u) ≤ μ u := le_of_not_ge hle
    rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    calc μ (s \ u) * 2 = μ (s \ u) + μ (s \ u) := by rw [mul_two]
      _ ≤ μ u + μ (s \ u) := add_le_add_left hle' _
      _ = μ s := hdiff

private lemma exists_measurableSet_subset_measure_pos_le_div_pow {μ : Measure α} [NoAtoms μ]
    {s : Set α} (hs : MeasurableSet s) (hpos : 0 < μ s) (n : ℕ) :
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t ≤ μ s / 2 ^ n := by
  induction n with
  | zero => exact ⟨s, Subset.rfl, hs, hpos, by simp⟩
  | succ k ih =>
    obtain ⟨u, hus, hu, hu_pos, hu_le⟩ := ih
    obtain ⟨v, hvu, hv, hv_pos, hv_le⟩ :=
      exists_measurableSet_subset_measure_pos_le_half hu hu_pos
    refine ⟨v, hvu.trans hus, hv, hv_pos, ?_⟩
    calc μ v ≤ μ u / 2 := hv_le
      _ ≤ (μ s / 2 ^ k) / 2 := ENNReal.div_le_div_right hu_le 2
      _ = μ s / 2 ^ (k + 1) := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ← mul_assoc, ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
            pow_succ']

/-- For an atomless measure, any measurable set of positive finite measure contains measurable
subsets of arbitrarily small positive measure. -/
theorem exists_measurableSet_subset_measure_pos_le {μ : Measure α} [NoAtoms μ]
    {s : Set α} (hs : MeasurableSet s) (hpos : 0 < μ s) (hfin : μ s ≠ ∞)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t ≤ η := by
  by_cases hη_top : η = ∞
  · exact ⟨s, Subset.rfl, hs, hpos, hη_top ▸ le_top⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, μ s / 2 ^ n ≤ η := by
    have hpow : Tendsto (fun n : ℕ ↦ (μ s).toReal / 2 ^ n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      simpa [div_eq_mul_inv, one_div, inv_pow] using h1.const_mul (μ s).toReal
    have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    obtain ⟨n, hn⟩ := (hpow.eventually (gt_mem_nhds hη_pos)).exists
    refine ⟨n, ?_⟩
    have h2n_ne : (2 : ℝ≥0∞) ^ n ≠ 0 := by positivity
    rw [← ENNReal.ofReal_toReal (ENNReal.div_ne_top hfin h2n_ne), ← ENNReal.ofReal_toReal hη_top]
    apply ENNReal.ofReal_le_ofReal
    rw [ENNReal.toReal_div, ENNReal.toReal_pow]
    simpa using hn.le
  obtain ⟨t, hts, ht, ht_pos, ht_le⟩ :=
    exists_measurableSet_subset_measure_pos_le_div_pow hs hpos n
  exact ⟨t, hts, ht, ht_pos, ht_le.trans hn⟩

/-- Countable exhaustion of a finite-measure set by pairwise disjoint measurable subsets of
measure at most `η`, up to a null remainder, for any atomless measure. -/
theorem exists_disjoint_iUnion_measure_le {μ : Measure α} [NoAtoms μ]
    {s : Set α} (hs : MeasurableSet s) (hfin : μ s ≠ ∞) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ (E : ℕ → Set α) (R : Set α),
      (∀ n, MeasurableSet (E n)) ∧
      (∀ n, E n ⊆ s) ∧
      Pairwise (Disjoint on E) ∧
      (∀ n, μ (E n) ≤ η) ∧
      MeasurableSet R ∧
      R ⊆ s ∧
      Disjoint (⋃ n, E n) R ∧
      (⋃ n, E n) ∪ R = s ∧
      μ R = 0 := by
  classical
  let pick : Set α → Set α := fun A ↦
    let M : ℝ≥0∞ := ⨆ (t : Set α) (_ : MeasurableSet t) (_ : t ⊆ A) (_ : μ t ≤ η), μ t
    if h : ∃ t, MeasurableSet t ∧ t ⊆ A ∧ μ t ≤ η ∧ M / 2 ≤ μ t then
      Classical.choose h
    else ∅
  let U : ℕ → Set α := Nat.rec ∅ fun _ prev ↦ prev ∪ pick (s \ prev)
  let E : ℕ → Set α := fun n ↦ pick (s \ U n)
  have hU_succ : ∀ n, U (n + 1) = U n ∪ E n := fun _ ↦ rfl
  have hU_eq : ∀ n, U n = ⋃ k < n, E k := by
    intro n
    induction n with
    | zero => ext x; simp [U]
    | succ k ih =>
      rw [hU_succ, ih]
      ext x
      simp only [mem_union, mem_iUnion, exists_prop]
      constructor
      · rintro (⟨j, hj, hx⟩ | hx)
        · exact ⟨j, Nat.lt_succ_of_lt hj, hx⟩
        · exact ⟨k, Nat.lt_succ_self k, hx⟩
      · rintro ⟨j, hj, hx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact Or.inl ⟨j, hlt, hx⟩
        · exact Or.inr hx
  have hpick_prop : ∀ A : Set α, MeasurableSet (pick A) ∧ pick A ⊆ A ∧ μ (pick A) ≤ η := by
    intro A
    dsimp only [pick]
    split_ifs with h
    · obtain ⟨h1, h2, h3, _⟩ := Classical.choose_spec h
      exact ⟨h1, h2, h3⟩
    · exact ⟨MeasurableSet.empty, empty_subset _, by simp⟩
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦ (hpick_prop (s \ U n)).1
  have hE_sub_diff : ∀ n, E n ⊆ s \ U n := fun n ↦ (hpick_prop (s \ U n)).2.1
  have hE_sub : ∀ n, E n ⊆ s := fun n ↦ (hE_sub_diff n).trans sdiff_subset
  have hE_le : ∀ n, μ (E n) ≤ η := fun n ↦ (hpick_prop (s \ U n)).2.2
  have hE_disj : Pairwise (Disjoint on E) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      have hxU : x ∈ U j := by
        rw [hU_eq j]
        exact mem_iUnion₂.mpr ⟨i, hlt, hxi⟩
      exact (hE_sub_diff j hxj).2 hxU
    · rw [Function.onFun, Set.disjoint_right]
      intro x hxj hxi
      have hxU : x ∈ U i := by
        rw [hU_eq i]
        exact mem_iUnion₂.mpr ⟨j, hgt, hxj⟩
      exact (hE_sub_diff i hxi).2 hxU
  let R : Set α := s \ ⋃ n, E n
  have hR_meas : MeasurableSet R := hs.diff (MeasurableSet.iUnion hE_meas)
  have hR_sub : R ⊆ s := sdiff_subset
  have hR_disj : Disjoint (⋃ n, E n) R := disjoint_sdiff_self_right
  have hR_union : (⋃ n, E n) ∪ R = s := by
    rw [union_sdiff_cancel (iUnion_subset hE_sub)]
  have hR_zero : μ R = 0 := by
    by_contra hR_ne
    have hR_pos : 0 < μ R := pos_iff_ne_zero.mpr hR_ne
    have hR_fin : μ R ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono hR_sub)
    obtain ⟨t, htR, ht_meas, ht_pos, ht_le⟩ :=
      exists_measurableSet_subset_measure_pos_le hR_meas hR_pos hR_fin hη
    have hlb : ∀ n, μ t / 2 ≤ μ (E n) := by
      intro n
      let A := s \ U n
      let M : ℝ≥0∞ := ⨆ (u : Set α) (_ : MeasurableSet u) (_ : u ⊆ A) (_ : μ u ≤ η), μ u
      have hU_sub : U n ⊆ ⋃ k, E k := by
        rw [hU_eq n]
        exact iUnion₂_subset fun k _ ↦ subset_iUnion E k
      have htA : t ⊆ A := htR.trans (sdiff_subset_sdiff_right hU_sub)
      have htM : μ t ≤ M :=
        le_iSup_of_le t (le_iSup_of_le ht_meas (le_iSup_of_le htA (le_iSup_of_le ht_le le_rfl)))
      have hM_le : M ≤ μ s := by
        refine iSup_le fun u ↦ iSup_le fun _ ↦ iSup_le fun huA ↦ iSup_le fun _ ↦ ?_
        exact measure_mono (huA.trans sdiff_subset)
      have hM_pos : 0 < M := ht_pos.trans_le htM
      have hM_fin : M ≠ ∞ := ne_top_of_le_ne_top hfin hM_le
      have hex : ∃ u, MeasurableSet u ∧ u ⊆ A ∧ μ u ≤ η ∧ M / 2 ≤ μ u := by
        have hlt : M / 2 < M := ENNReal.half_lt_self hM_pos.ne' hM_fin
        obtain ⟨u, hu⟩ := lt_iSup_iff.mp hlt
        obtain ⟨hu_m, hu⟩ := lt_iSup_iff.mp hu
        obtain ⟨hu_A, hu⟩ := lt_iSup_iff.mp hu
        obtain ⟨hu_le, hu⟩ := lt_iSup_iff.mp hu
        exact ⟨u, hu_m, hu_A, hu_le, hu.le⟩
      have hEn : M / 2 ≤ μ (E n) := by
        change M / 2 ≤ μ (pick A)
        dsimp only [pick]
        split_ifs with h'
        · exact (Classical.choose_spec h').2.2.2
        · exact absurd hex h'
      exact (ENNReal.div_le_div_right htM 2).trans hEn
    have hhalf_pos : 0 < μ t / 2 := ENNReal.div_pos ht_pos.ne' ENNReal.ofNat_ne_top
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hhalf_pos.ne' hfin
    have hsum_le : (N : ℝ≥0∞) * (μ t / 2) ≤ μ s := by
      calc (N : ℝ≥0∞) * (μ t / 2)
          = ∑ _ ∈ Finset.range N, (μ t / 2) := by simp
        _ ≤ ∑ n ∈ Finset.range N, μ (E n) := Finset.sum_le_sum fun n _ ↦ hlb n
        _ = μ (⋃ n ∈ Finset.range N, E n) := by
            rw [measure_biUnion_finset (fun i _ j _ hij ↦ hE_disj hij) (fun n _ ↦ hE_meas n)]
        _ ≤ μ s := measure_mono (iUnion₂_subset fun n _ ↦ hE_sub n)
    exact not_lt_of_ge hsum_le hN
  exact ⟨E, R, hE_meas, hE_sub, hE_disj, hE_le, hR_meas, hR_sub, hR_disj, hR_union, hR_zero⟩

end NoAtomsExhaustion

section CountableAtomsAndSeparation

variable {α : Type*} [MeasurableSpace α]

/-- Any finite measure has at most countably many singletons of positive measure. -/
theorem countable_setOf_measure_singleton_pos [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] :
    {x : α | 0 < μ {x}}.Countable := by
  have hEq : {x : α | 0 < μ {x}} = ⋃ n : ℕ, {x : α | (1 / (n + 1 : ℝ≥0∞)) ≤ μ {x}} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx.ne'
      refine ⟨n, ?_⟩
      have hinv : (1 / (n + 1 : ℝ≥0∞)) ≤ (n : ℝ≥0∞)⁻¹ := by
        rw [one_div]
        exact ENNReal.inv_le_inv.mpr le_self_add
      exact hinv.trans hn.le
    · rintro ⟨n, hn⟩
      exact (ENNReal.div_pos one_ne_zero (by simp)).trans_le hn
  rw [hEq]
  refine Set.countable_iUnion fun n ↦ Set.Finite.countable ?_
  by_contra hinf
  have h1 : (1 / (n + 1 : ℝ≥0∞)) ≠ 0 :=
    (ENNReal.div_pos one_ne_zero (by simp)).ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt h1 (measure_ne_top μ univ)
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have hle : (N : ℝ≥0∞) * (1 / (n + 1 : ℝ≥0∞)) ≤ μ univ := by
    calc (N : ℝ≥0∞) * (1 / (n + 1 : ℝ≥0∞))
        = ∑ _ ∈ F, (1 / (n + 1 : ℝ≥0∞)) := by simp [hFcard]
      _ ≤ ∑ x ∈ F, μ {x} := Finset.sum_le_sum fun x hx ↦ hFsub hx
      _ = μ (⋃ x ∈ F, ({x} : Set α)) := by
          rw [measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
            (fun _ _ ↦ measurableSet_singleton _)]
      _ ≤ μ univ := measure_mono (subset_univ _)
  exact not_lt_of_ge hle hN

/-- On a countably separated measurable space, every finite measure with null singletons has
no measurable atoms (`NoAtoms`). -/
theorem noAtoms_of_nullSingletonClass [MeasurableSpace.CountablySeparated α]
    (μ : Measure α) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    NoAtoms μ := by
  classical
  constructor
  intro A hA
  obtain ⟨S, hS_count, hS_meas, hS_sep⟩ :=
    (MeasurableSpace.countablySeparated_def (α := α)).mp inferInstance
  let B : Set α → Set α := fun s ↦ if μ (A ∩ s) = 0 then sᶜ else s
  let T : Set α := A ∩ ⋂ s ∈ S, B s
  have hnull : ∀ s ∈ S, μ (A \ B s) = 0 := by
    intro s hs
    dsimp only [B]
    split_ifs with h0
    · simpa [sdiff_compl] using h0
    · have hEq : μ (A ∩ s) = μ A :=
        (hA.measure_eq_zero_or_eq inter_subset_left).resolve_left h0
      have hdisj : Disjoint (A ∩ s) (A \ s) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
      have hdiff : μ A + μ (A \ s) = μ A + 0 := by
        calc μ A + μ (A \ s)
            = μ (A ∩ s) + μ (A \ s) := by rw [hEq]
          _ = μ (A ∩ s ∪ A \ s) :=
              (measure_union hdisj (hA.measurableSet.diff (hS_meas s hs))).symm
          _ = μ A + 0 := by rw [inter_union_sdiff, add_zero]
      exact (ENNReal.add_right_inj (measure_ne_top μ A)).mp hdiff
  have hdiff_null : μ (A \ T) = 0 := by
    have hsub : A \ T ⊆ ⋃ s ∈ S, A \ B s := by
      intro x ⟨hxA, hxT⟩
      have : ¬ ∀ s ∈ S, x ∈ B s := fun h ↦ hxT ⟨hxA, mem_iInter₂.mpr h⟩
      push Not at this
      obtain ⟨s, hs, hxs⟩ := this
      exact mem_biUnion hs ⟨hxA, hxs⟩
    exact measure_mono_null hsub ((measure_biUnion_null_iff hS_count).mpr hnull)
  have hT_pos : 0 < μ T := by
    have h1 : μ A ≤ μ T + μ (A \ T) := by
      calc μ A ≤ μ (T ∪ (A \ T)) := measure_mono (fun x hx ↦ by
              by_cases h : x ∈ T
              · exact Or.inl h
              · exact Or.inr ⟨hx, h⟩)
        _ ≤ μ T + μ (A \ T) := measure_union_le _ _
    rw [hdiff_null, add_zero] at h1
    exact hA.pos.trans_le h1
  have hT_sub : T.Subsingleton := by
    intro x hx y hy
    apply hS_sep x (mem_univ x) y (mem_univ y)
    intro s hs
    have hxB : x ∈ B s := mem_iInter₂.mp hx.2 s hs
    have hyB : y ∈ B s := mem_iInter₂.mp hy.2 s hs
    dsimp only [B] at hxB hyB
    split_ifs at hxB hyB
    · exact ⟨fun h ↦ (hxB h).elim, fun h ↦ (hyB h).elim⟩
    · exact ⟨fun _ ↦ hyB, fun _ ↦ hxB⟩
  exact hT_pos.ne' (hT_sub.measure_zero μ)

end CountableAtomsAndSeparation

section ReverseHolderMeasurable

variable {α : Type*} [MeasurableSpace α]

private lemma rpow_q_of_reverseHolder {a b C p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 0 < q) (hC : 0 ≤ C) (h : a ^ (1 / q) ≤ C * b ^ (1 / p)) :
    a ≤ C ^ q * b ^ (q / p) := by
  have h1 : (a ^ (1 / q)) ^ q ≤ (C * b ^ (1 / p)) ^ q :=
    Real.rpow_le_rpow (Real.rpow_nonneg ha _) h hq.le
  rw [← Real.rpow_mul ha, one_div_mul_cancel hq.ne', Real.rpow_one] at h1
  rw [Real.mul_rpow hC (Real.rpow_nonneg hb _), ← Real.rpow_mul hb, one_div_mul_eq_div] at h1
  exact h1

/-- If two finite measures satisfy a reverse Hölder inequality with `0 < p < q` on all measurable
sets and the dominating measure `μ` is atomless (`NoAtoms μ`), then `ν = 0`. -/
theorem measure_eq_zero_of_reverseHolder_of_noAtoms {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NoAtoms μ]
    {p q C : ℝ} (hp : 0 < p) (hpq : p < q) (hC : 0 ≤ C)
    (hRH : ∀ E : Set α, MeasurableSet E → ν.real E ^ (1 / q) ≤ C * μ.real E ^ (1 / p)) :
    ν = 0 := by
  have hq : 0 < q := hp.trans hpq
  have hAC : ∀ E : Set α, MeasurableSet E → μ E = 0 → ν E = 0 := by
    intro E hE hμE
    have h1 := rpow_q_of_reverseHolder measureReal_nonneg measureReal_nonneg hq hC (hRH E hE)
    have hμr : μ.real E = 0 := by simp [Measure.real, hμE]
    rw [hμr, Real.zero_rpow (div_pos hq hp).ne', mul_zero] at h1
    have hνr : ν.real E = 0 := le_antisymm h1 measureReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff (ν E)).mp hνr |>.resolve_right (measure_ne_top ν E)
  have hbound : ∀ η : ℝ, 0 < η →
      ν.real univ ≤ C ^ q * η ^ (q / p - 1) * μ.real univ := by
    intro η hη
    obtain ⟨E, R, hE_meas, _, hE_disj, hE_le, hR_meas, _, hR_disj, hR_union, hR_zero⟩ :=
      exists_disjoint_iUnion_measure_le MeasurableSet.univ (measure_ne_top μ univ)
        (ENNReal.ofReal_pos.mpr hη)
    have hνR : ν R = 0 := hAC R hR_meas hR_zero
    have hν_univ : ν.real univ = ∑' n, ν.real (E n) := by
      have hU : ν univ = ν (⋃ n, E n) := by
        rw [← hR_union, measure_union hR_disj hR_meas, hνR, add_zero]
      rw [Measure.real, hU, measure_iUnion hE_disj hE_meas,
        ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top ν (E n))]
      rfl
    have hμ_univ : μ.real univ = ∑' n, μ.real (E n) := by
      have hU : μ univ = μ (⋃ n, E n) := by
        rw [← hR_union, measure_union hR_disj hR_meas, hR_zero, add_zero]
      rw [Measure.real, hU, measure_iUnion hE_disj hE_meas,
        ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top μ (E n))]
      rfl
    have hsum_μ : Summable (fun n ↦ μ.real (E n)) := by
      apply ENNReal.summable_toReal
      rw [← measure_iUnion hE_disj hE_meas]
      exact measure_ne_top μ _
    have hsum_ν : Summable (fun n ↦ ν.real (E n)) := by
      apply ENNReal.summable_toReal
      rw [← measure_iUnion hE_disj hE_meas]
      exact measure_ne_top ν _
    have hexp_pos : 0 < q / p - 1 := by
      rw [sub_pos, one_lt_div hp]
      exact hpq
    have hterm : ∀ n, ν.real (E n) ≤ (C ^ q * η ^ (q / p - 1)) * μ.real (E n) := by
      intro n
      have h1 := rpow_q_of_reverseHolder measureReal_nonneg measureReal_nonneg hq hC
        (hRH (E n) (hE_meas n))
      have hμ_le : μ.real (E n) ≤ η := by
        rw [Measure.real]
        exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr
          (hE_le n) |>.trans_eq (ENNReal.toReal_ofReal hη.le)
      have hpow_split : μ.real (E n) ^ (q / p) =
          μ.real (E n) ^ (q / p - 1) * μ.real (E n) := by
        by_cases h0 : μ.real (E n) = 0
        · rw [h0, Real.zero_rpow (div_pos hq hp).ne', mul_zero]
        · have hpos : 0 < μ.real (E n) := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
          rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
      rw [hpow_split] at h1
      calc ν.real (E n)
          ≤ C ^ q * (μ.real (E n) ^ (q / p - 1) * μ.real (E n)) := h1
        _ ≤ C ^ q * (η ^ (q / p - 1) * μ.real (E n)) := by
            gcongr
        _ = (C ^ q * η ^ (q / p - 1)) * μ.real (E n) := by ring
    rw [hν_univ, hμ_univ, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hterm hsum_ν (hsum_μ.mul_left _)
  have hν_real_le : ν.real univ ≤ 0 := by
    have hexp_pos : 0 < q / p - 1 := by
      rw [sub_pos, one_lt_div hp]
      exact hpq
    have htend : Tendsto (fun n : ℕ ↦ C ^ q * ((1 / (n + 1 : ℝ)) ^ (q / p - 1)) * μ.real univ)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ))) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hr : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ)) ^ (q / p - 1)) atTop
          (𝓝 (0 ^ (q / p - 1))) :=
        (Real.continuous_rpow_const hexp_pos.le).continuousAt.tendsto.comp h0
      rw [Real.zero_rpow hexp_pos.ne'] at hr
      simpa using (hr.const_mul (C ^ q)).mul_const (μ.real univ)
    exact ge_of_tendsto' htend fun n ↦ hbound (1 / (n + 1 : ℝ)) (by positivity)
  have hν_real_zero : ν.real univ = 0 := le_antisymm hν_real_le measureReal_nonneg
  have hν_univ_zero : ν univ = 0 :=
    (ENNReal.toReal_eq_zero_iff (ν univ)).mp hν_real_zero |>.resolve_right (measure_ne_top ν univ)
  exact Measure.measure_univ_eq_zero.mp hν_univ_zero

/-- Pointwise reverse Hölder bound on singletons:
`ν {x} ^ (p / q) ≤ ENNReal.ofReal (C ^ p) * μ {x}`. -/
theorem reverseHolder_singleton_rpow_le [MeasurableSingletonClass α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p q C : ℝ} (hp : 0 < p) (hq : 0 < q) (hC : 0 ≤ C)
    (hRH : ∀ E : Set α, MeasurableSet E → ν.real E ^ (1 / q) ≤ C * μ.real E ^ (1 / p))
    (x : α) :
    ν {x} ^ (p / q) ≤ ENNReal.ofReal (C ^ p) * μ {x} := by
  have h1 := rpow_q_of_reverseHolder measureReal_nonneg measureReal_nonneg hq hC
    (hRH {x} (measurableSet_singleton x))
  have h2 : ν.real {x} ^ (p / q) ≤ (C ^ q * μ.real {x} ^ (q / p)) ^ (p / q) :=
    Real.rpow_le_rpow measureReal_nonneg h1 (div_pos hp hq).le
  have hqp : q / p * (p / q) = 1 := by field_simp [hp.ne', hq.ne']
  rw [Real.mul_rpow (Real.rpow_nonneg hC q) (Real.rpow_nonneg measureReal_nonneg _),
    ← Real.rpow_mul hC, mul_div_cancel₀ p hq.ne', ← Real.rpow_mul measureReal_nonneg, hqp,
    Real.rpow_one] at h2
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν {x}),
    ← ENNReal.ofReal_toReal (measure_ne_top μ {x}),
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (div_pos hp hq).le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hC p)]
  exact ENNReal.ofReal_le_ofReal h2

/-- Under Lions' reverse Hölder inequality with `0 < p < q` on a countably separated measurable
space, `ν` vanishes on the complement of its atomic set `{x | 0 < ν {x}}`. -/
theorem reverseHolder_measure_compl_atoms_eq_zero [MeasurableSpace.CountablySeparated α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p q C : ℝ} (hp : 0 < p) (hpq : p < q) (hC : 0 ≤ C)
    (hRH : ∀ E : Set α, MeasurableSet E → ν.real E ^ (1 / q) ≤ C * μ.real E ^ (1 / p)) :
    ν {x : α | 0 < ν {x}}ᶜ = 0 := by
  have : MeasurableSingletonClass α :=
    MeasurableSpace.measurableSingletonClass_of_countablySeparated
  let Jμ : Set α := {x : α | 0 < μ {x}}
  let Jν : Set α := {x : α | 0 < ν {x}}
  have hJμ_count : Jμ.Countable := countable_setOf_measure_singleton_pos μ
  have hJμ_meas : MeasurableSet Jμ := hJμ_count.measurableSet
  have hNull : NullSingletonClass (μ.restrict Jμᶜ) := by
    constructor
    intro x
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    by_cases hx : x ∈ Jμ
    · have : ({x} : Set α) ∩ Jμᶜ = ∅ := by
        ext y; simp only [mem_inter_iff, mem_singleton_iff, mem_compl_iff, mem_empty_iff_false,
          iff_false, not_and, not_not]
        rintro rfl; exact hx
      rw [this, measure_empty]
    · have h0 : μ {x} = 0 := le_antisymm (not_lt.mp hx) bot_le
      exact measure_mono_null inter_subset_left h0
  have : NoAtoms (μ.restrict Jμᶜ) := noAtoms_of_nullSingletonClass (μ.restrict Jμᶜ)
  have hRH_res : ∀ E : Set α, MeasurableSet E →
      (ν.restrict Jμᶜ).real E ^ (1 / q) ≤ C * (μ.restrict Jμᶜ).real E ^ (1 / p) := by
    intro E hE
    simpa [Measure.real, Measure.restrict_apply hE] using hRH (E ∩ Jμᶜ) (hE.inter hJμ_meas.compl)
  have hν_res : ν.restrict Jμᶜ = 0 :=
    measure_eq_zero_of_reverseHolder_of_noAtoms hp hpq hC hRH_res
  have hν_Jμc : ν Jμᶜ = 0 := by
    have := congrArg (fun m : Measure α ↦ m univ) hν_res
    simpa [Measure.restrict_apply MeasurableSet.univ] using this
  have hdiff_zero : ν (Jμ \ Jν) = 0 := by
    have hsub : Jμ \ Jν = ⋃ x ∈ Jμ \ Jν, ({x} : Set α) := by ext x; simp
    rw [hsub, measure_biUnion_null_iff (hJμ_count.mono sdiff_subset)]
    intro x hx
    exact le_antisymm (not_lt.mp hx.2) bot_le
  have hcover : Jνᶜ ⊆ Jμᶜ ∪ (Jμ \ Jν) := by
    intro x hx
    by_cases hxμ : x ∈ Jμ
    · exact Or.inr ⟨hxμ, hx⟩
    · exact Or.inl hxμ
  exact measure_mono_null hcover (measure_union_null hν_Jμc hdiff_zero)

/-- Under Lions' reverse Hölder inequality with `0 < p < q` on a countably separated measurable
space, `ν` is purely atomic and equals the countable sum of its Dirac masses. -/
theorem reverseHolder_eq_sum_dirac [MeasurableSpace.CountablySeparated α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p q C : ℝ} (hp : 0 < p) (hpq : p < q) (hC : 0 ≤ C)
    (hRH : ∀ E : Set α, MeasurableSet E → ν.real E ^ (1 / q) ≤ C * μ.real E ^ (1 / p)) :
    ν = Measure.sum (fun x : {x : α | 0 < ν {x}} ↦ ν {x.1} • Measure.dirac x.1) := by
  classical
  have : MeasurableSingletonClass α :=
    MeasurableSpace.measurableSingletonClass_of_countablySeparated
  let J : Set α := {x : α | 0 < ν {x}}
  have hJ_count : J.Countable := countable_setOf_measure_singleton_pos ν
  have : Countable J := hJ_count.to_subtype
  have hJ_meas : MeasurableSet J := hJ_count.measurableSet
  have hJc : ν Jᶜ = 0 := reverseHolder_measure_compl_atoms_eq_zero hp hpq hC hRH
  ext E hE
  rw [Measure.sum_apply _ hE]
  have hEq : ν E = ν (E ∩ J) := by
    have hdisj : Disjoint (E ∩ J) (E ∩ Jᶜ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have h1 : ν (E ∩ J) + ν (E ∩ Jᶜ) = ν E := by
      rw [← measure_union hdisj (hE.inter hJ_meas.compl), inter_union_compl]
    have h2 : ν (E ∩ Jᶜ) = 0 := measure_mono_null inter_subset_right hJc
    rw [h2, add_zero] at h1
    exact h1.symm
  rw [hEq]
  have hU : E ∩ J = ⋃ x : J, (if x.1 ∈ E then ({x.1} : Set α) else ∅) := by
    ext y
    simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨hyE, hyJ⟩
      exact ⟨⟨y, hyJ⟩, by simp [hyE]⟩
    · rintro ⟨⟨x, hxJ⟩, hy⟩
      split_ifs at hy with hxE
      · rw [mem_singleton_iff.mp hy]
        exact ⟨hxE, hxJ⟩
      · exact (notMem_empty y hy).elim
  rw [hU, measure_iUnion]
  · refine tsum_congr fun x ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' x.1 hE]
    split_ifs with hxE
    · simp [Set.indicator_of_mem hxE]
    · simp [Set.indicator_of_notMem hxE]
  · intro x y hxy
    have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    dsimp only [Function.onFun]
    split_ifs
    · exact Set.disjoint_singleton.mpr hne
    · exact disjoint_empty _
    · exact empty_disjoint _
    · exact disjoint_empty _
  · intro x
    split_ifs
    · exact measurableSet_singleton x.1
    · exact MeasurableSet.empty

/-- Measure domination in Lions' reverse Hölder atomic theorem:
`∑ x ∈ J, (ν {x})^(p/q) δ_x ≤ C^p μ`. -/
theorem reverseHolder_sum_rpow_dirac_le [MeasurableSingletonClass α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p q C : ℝ} (hp : 0 < p) (hq : 0 < q) (hC : 0 ≤ C)
    (hRH : ∀ E : Set α, MeasurableSet E → ν.real E ^ (1 / q) ≤ C * μ.real E ^ (1 / p)) :
    Measure.sum (fun x : {x : α | 0 < ν {x}} ↦
      ENNReal.ofReal (ν.real {x.1} ^ (p / q)) • Measure.dirac x.1) ≤
      ENNReal.ofReal (C ^ p) • μ := by
  classical
  let J : Set α := {x : α | 0 < ν {x}}
  have hJ_count : J.Countable := countable_setOf_measure_singleton_pos ν
  have : Countable J := hJ_count.to_subtype
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  rw [Measure.sum_apply _ hE, smul_apply, smul_eq_mul]
  have hterm : ∀ x : J,
      (ENNReal.ofReal (ν.real {x.1} ^ (p / q)) • Measure.dirac x.1) E ≤
        ENNReal.ofReal (C ^ p) * μ (if x.1 ∈ E then ({x.1} : Set α) else ∅) := by
    intro x
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' x.1 hE]
    split_ifs with hxE
    · rw [Set.indicator_of_mem hxE, Pi.one_apply, mul_one]
      have hpt := reverseHolder_singleton_rpow_le hp hq hC hRH x.1
      have hlhs : ENNReal.ofReal (ν.real {x.1} ^ (p / q)) = ν {x.1} ^ (p / q) := by
        rw [Measure.real, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (div_pos hp hq).le,
          ENNReal.ofReal_toReal (measure_ne_top ν _)]
      exact hlhs.symm ▸ hpt
    · simp [Set.indicator_of_notMem hxE]
  calc ∑' x : J, (ENNReal.ofReal (ν.real {x.1} ^ (p / q)) • Measure.dirac x.1) E
      ≤ ∑' x : J, ENNReal.ofReal (C ^ p) * μ (if x.1 ∈ E then ({x.1} : Set α) else ∅) :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (C ^ p) * ∑' x : J, μ (if x.1 ∈ E then ({x.1} : Set α) else ∅) := by
        rw [ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal (C ^ p) * μ (⋃ x : J, if x.1 ∈ E then ({x.1} : Set α) else ∅) := by
        rw [measure_iUnion]
        · intro x y hxy
          have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
          dsimp only [Function.onFun]
          split_ifs
          · exact Set.disjoint_singleton.mpr hne
          · exact disjoint_empty _
          · exact empty_disjoint _
          · exact disjoint_empty _
        · intro x
          split_ifs
          · exact measurableSet_singleton x.1
          · exact MeasurableSet.empty
    _ ≤ ENNReal.ofReal (C ^ p) * μ E := by
        gcongr
        refine iUnion_subset fun x ↦ ?_
        split_ifs with hxE
        · exact singleton_subset_iff.mpr hxE
        · exact empty_subset E

/-- **Lions' Reverse Hölder Atomic Measure Theorem (Measurable-Set Form)**:
For finite measures `μ, ν` on a countably separated measurable space satisfying
`ν.real E ^ (1 / q) ≤ C * μ.real E ^ (1 / p)` for all measurable `E` with `0 < p < q`,
the atomic set `J = {x | 0 < ν {x}}` is countable, `ν` is the countable sum of its Dirac masses,
each atom satisfies `ν.real {x} ^ (p / q) ≤ C ^ p * μ.real {x}`, and
`∑ x ∈ J, (ν {x})^(p / q) δ_x ≤ C^p μ`. -/
theorem reverseHolder_atomic_decomposition [MeasurableSpace.CountablySeparated α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p q C : ℝ} (hp : 0 < p) (hpq : p < q) (hC : 0 ≤ C)
    (hRH : ∀ E : Set α, MeasurableSet E → ν.real E ^ (1 / q) ≤ C * μ.real E ^ (1 / p)) :
    let J := {x : α | 0 < ν {x}}
    J.Countable ∧ ν = Measure.sum (fun x : J ↦ ν {x.1} • Measure.dirac x.1) ∧
    (∀ x : α, ν.real {x} ^ (p / q) ≤ C ^ p * μ.real {x}) ∧
    Measure.sum (fun x : J ↦ ENNReal.ofReal (ν.real {x.1} ^ (p / q)) • Measure.dirac x.1) ≤
      ENNReal.ofReal (C ^ p) • μ := by
  have : MeasurableSingletonClass α :=
    MeasurableSpace.measurableSingletonClass_of_countablySeparated
  have hq : 0 < q := hp.trans hpq
  exact ⟨countable_setOf_measure_singleton_pos ν,
    reverseHolder_eq_sum_dirac hp hpq hC hRH,
    fun x ↦ by
      have hpt := reverseHolder_singleton_rpow_le hp hq hC hRH x
      rw [Measure.real, Measure.real, ENNReal.toReal_rpow,
        ← ENNReal.toReal_ofReal (Real.rpow_nonneg hC p), ← ENNReal.toReal_mul]
      exact (ENNReal.toReal_le_toReal
        (ENNReal.rpow_ne_top_of_nonneg (div_pos hp hq).le (measure_ne_top ν _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))).mpr hpt,
    reverseHolder_sum_rpow_dirac_le hp hq hC hRH⟩

end ReverseHolderMeasurable

section ContinuousTestFunctionCriteria

variable {α : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]

private lemma reverseHolder_closed_of_distance_cutoffs
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p q C : ℝ} (hp : 0 < p) (hq : 0 < q)
    {F : Set α} (hF : IsClosed F)
    {c : ℝ} (hc : 0 < c)
    (hcut : ∀ n : ℕ,
      let φ : α → ℝ := fun x ↦ max 0 (1 - c * (n + 1 : ℝ) * Metric.infDist x F)
      (∫ x, |φ x| ^ q ∂ν) ^ (1 / q) ≤ C * (∫ x, |φ x| ^ p ∂μ) ^ (1 / p)) :
    ν.real F ^ (1 / q) ≤ C * μ.real F ^ (1 / p) := by
  by_cases hFne : F.Nonempty
  · let φ : ℕ → α → ℝ := fun n x ↦ max 0 (1 - c * (n + 1 : ℝ) * Metric.infDist x F)
    have hφ_nonneg : ∀ n x, 0 ≤ φ n x := fun n x ↦ le_max_left 0 _
    have hφ_le_one : ∀ n x, φ n x ≤ 1 := fun n x ↦ max_le zero_le_one <| by
      have : 0 ≤ c * (n + 1 : ℝ) * Metric.infDist x F :=
        mul_nonneg (mul_nonneg hc.le (by positivity)) Metric.infDist_nonneg
      linarith
    have hφ_one : ∀ n, ∀ x ∈ F, φ n x = 1 := fun n x hx ↦ by
      simp [φ, Metric.infDist_zero_of_mem hx]
    have hφ_cont : ∀ n, Continuous (φ n) := fun n ↦
      continuous_const.max
        (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt F)))
    have hφ_int_ν : ∀ n, Integrable (fun x ↦ |φ n x| ^ q) ν := fun n ↦ by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        (((hφ_cont n).abs.rpow_const (fun _ ↦ Or.inr hq.le)).measurable.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg (hφ_nonneg n x)]
      exact Real.rpow_le_one (hφ_nonneg n x) (hφ_le_one n x) hq.le
    have hν_le : ∀ n, ν.real F ≤ ∫ x, |φ n x| ^ q ∂ν := fun n ↦ by
      have hind : ∫ x, F.indicator (fun _ ↦ (1 : ℝ)) x ∂ν = ν.real F := by
        rw [integral_indicator_const _ hF.measurableSet, smul_eq_mul, mul_one]
      rw [← hind]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hF.measurableSet) (hφ_int_ν n) ?_
      intro x
      by_cases hx : x ∈ F
      · simp [Set.indicator_of_mem hx, hφ_one n x hx]
      · rw [Set.indicator_of_notMem hx]
        exact Real.rpow_nonneg (abs_nonneg _) _
    have htend_μ : Tendsto (fun n ↦ ∫ x, |φ n x| ^ p ∂μ) atTop (𝓝 (μ.real F)) := by
      have hind : ∫ x, F.indicator (fun _ ↦ (1 : ℝ)) x ∂μ = μ.real F := by
        rw [integral_indicator_const _ hF.measurableSet, smul_eq_mul, mul_one]
      rw [← hind]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦
          ((hφ_cont n).abs.rpow_const (fun _ ↦ Or.inr hp.le)).measurable.aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg (hφ_nonneg n x)]
        exact Real.rpow_le_one (hφ_nonneg n x) (hφ_le_one n x) hp.le
      · by_cases hx : x ∈ F
        · simp [Set.indicator_of_mem hx, hφ_one _ x hx]
        · rw [Set.indicator_of_notMem hx]
          have hd_pos : 0 < Metric.infDist x F :=
            (Metric.infDist_pos_iff_notMem_closure hFne).mp (by rwa [hF.closure_eq])
          have hev : ∀ᶠ n : ℕ in atTop, |φ n x| ^ p = 0 := by
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / (c * Metric.infDist x F))
            filter_upwards [eventually_ge_atTop N] with n hn
            have hge : 1 ≤ c * (n + 1 : ℝ) * Metric.infDist x F := by
              have h1 : 1 / (c * Metric.infDist x F) < (n + 1 : ℝ) :=
                hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
              have hcm : 0 < c * Metric.infDist x F := mul_pos hc hd_pos
              have h2 := (div_lt_iff₀ hcm).mp h1
              linarith
            have hφ0 : φ n x = 0 := max_eq_left (by linarith)
            rw [hφ0, abs_zero, Real.zero_rpow hp.ne']
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have hrhs : Tendsto (fun n ↦ C * (∫ x, |φ n x| ^ p ∂μ) ^ (1 / p))
        atTop (𝓝 (C * μ.real F ^ (1 / p))) :=
      ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / p)).continuousAt.tendsto.comp
        htend_μ).const_mul C
    refine ge_of_tendsto' hrhs fun n ↦ ?_
    calc ν.real F ^ (1 / q)
        ≤ (∫ x, |φ n x| ^ q ∂ν) ^ (1 / q) :=
          Real.rpow_le_rpow measureReal_nonneg (hν_le n) (by positivity)
      _ ≤ C * (∫ x, |φ n x| ^ p ∂μ) ^ (1 / p) := hcut n
  · rw [not_nonempty_iff_eq_empty.mp hFne]
    simp only [measureReal_empty]
    rw [Real.zero_rpow (one_div_pos.mpr hq).ne', Real.zero_rpow (one_div_pos.mpr hp).ne', mul_zero]

private lemma reverseHolder_of_rpow_q {a b C p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < p) (hq : 0 < q) (hC : 0 ≤ C) (h : a ≤ C ^ q * b ^ (q / p)) :
    a ^ (1 / q) ≤ C * b ^ (1 / p) := by
  have h1 := Real.rpow_le_rpow ha h (one_div_pos.mpr hq).le
  have hqp : q / p * (1 / q) = 1 / p := by field_simp [hp.ne', hq.ne']
  rw [Real.mul_rpow (Real.rpow_nonneg hC q) (Real.rpow_nonneg hb _),
    ← Real.rpow_mul hC, mul_one_div_cancel hq.ne', Real.rpow_one,
    ← Real.rpow_mul hb, hqp] at h1
  exact h1

omit [MetricSpace α] [BorelSpace α] in
private lemma reverseHolder_of_inner_approx
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p q C : ℝ} (hp : 0 < p) (hq : 0 < q) (hC : 0 ≤ C) {P : Set α → Prop}
    (hP : ∀ K : Set α, P K → ν.real K ^ (1 / q) ≤ C * μ.real K ^ (1 / p))
    (happrox : ∀ E : Set α, MeasurableSet E → ∀ ε : ℝ≥0∞, ε ≠ 0 →
      ∃ K ⊆ E, P K ∧ ν E < ν K + ε)
    {E : Set α} (hE : MeasurableSet E) :
    ν.real E ^ (1 / q) ≤ C * μ.real E ^ (1 / p) := by
  have hν_le : ν.real E ≤ C ^ q * μ.real E ^ (q / p) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K, hKE, hPK, hK_lt⟩ := happrox E hE _ (ENNReal.ofReal_pos.mpr hε).ne'
    have hν_real_lt : ν.real E ≤ ν.real K + ε := by
      have h1 := (ENNReal.toReal_le_toReal (measure_ne_top ν E)
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν K, ENNReal.ofReal_ne_top⟩)).mpr hK_lt.le
      rw [ENNReal.toReal_add (measure_ne_top ν K) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hε.le] at h1
      exact h1
    have hKq := rpow_q_of_reverseHolder measureReal_nonneg measureReal_nonneg hq hC (hP K hPK)
    have hμ_mono : μ.real K ≤ μ.real E := measureReal_mono hKE
    have hK_bound : ν.real K ≤ C ^ q * μ.real E ^ (q / p) := hKq.trans (by gcongr)
    linarith
  exact reverseHolder_of_rpow_q measureReal_nonneg measureReal_nonneg hp hq hC hν_le

/-- **Bounded Continuous Test-Function Criterion**:
If finite Borel measures `μ, ν` on a metric space satisfy the reverse Hölder inequality on all
nonnegative bounded continuous functions, then the inequality holds on all measurable sets. -/
theorem reverseHolder_of_boundedContinuous
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p q C : ℝ} (hp : 0 < p) (hq : 0 < q) (hC : 0 ≤ C)
    (hRH : ∀ φ : BoundedContinuousFunction α ℝ, (∀ x, 0 ≤ φ x) →
      (∫ x, |φ x| ^ q ∂ν) ^ (1 / q) ≤ C * (∫ x, |φ x| ^ p ∂μ) ^ (1 / p)) :
    ∀ E : Set α, MeasurableSet E → ν.real E ^ (1 / q) ≤ C * μ.real E ^ (1 / p) := by
  have hclosed : ∀ F : Set α, IsClosed F → ν.real F ^ (1 / q) ≤ C * μ.real F ^ (1 / p) := by
    intro F hF
    refine reverseHolder_closed_of_distance_cutoffs hp hq hF one_pos fun n ↦ ?_
    let f : α → ℝ := fun x ↦ max 0 (1 - 1 * (n + 1 : ℝ) * Metric.infDist x F)
    have hf_cont : Continuous f :=
      continuous_const.max
        (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt F)))
    have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ le_max_left 0 _
    have hf_le_one : ∀ x, f x ≤ 1 := fun x ↦ max_le zero_le_one <| by
      have : 0 ≤ 1 * (n + 1 : ℝ) * Metric.infDist x F :=
        mul_nonneg (by positivity) Metric.infDist_nonneg
      linarith
    let φ : BoundedContinuousFunction α ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨f, hf_cont⟩ 1 fun x y ↦ by
        rw [Real.dist_eq, abs_le]
        dsimp only [ContinuousMap.coe_mk]
        constructor <;> linarith [hf_nonneg x, hf_nonneg y, hf_le_one x, hf_le_one y]
    exact hRH φ hf_nonneg
  intro E hE
  exact reverseHolder_of_inner_approx hp hq hC hclosed
    (fun s hs ε hε ↦ hs.exists_isClosed_lt_add (measure_ne_top ν s) hε) hE

/-- **Lions' Reverse Hölder Atomic Measure Theorem (Bounded Continuous Test-Function Form)**:
On a second-countable metric Borel space, the reverse Hölder inequality for nonnegative bounded
continuous functions with `0 < p < q` implies the full atomic decomposition of `ν`. -/
theorem reverseHolder_atomic_decomposition_of_boundedContinuous [SecondCountableTopology α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p q C : ℝ} (hp : 0 < p) (hpq : p < q) (hC : 0 ≤ C)
    (hRH : ∀ φ : BoundedContinuousFunction α ℝ, (∀ x, 0 ≤ φ x) →
      (∫ x, |φ x| ^ q ∂ν) ^ (1 / q) ≤ C * (∫ x, |φ x| ^ p ∂μ) ^ (1 / p)) :
    {x : α | 0 < ν {x}}.Countable ∧
    ν = Measure.sum (fun x : {x : α | 0 < ν {x}} ↦ ν {x.1} • Measure.dirac x.1) ∧
    (∀ x : α, ν.real {x} ^ (p / q) ≤ C ^ p * μ.real {x}) ∧
    Measure.sum (fun x : {x : α | 0 < ν {x}} ↦
      ENNReal.ofReal (ν.real {x.1} ^ (p / q)) • Measure.dirac x.1) ≤
      ENNReal.ofReal (C ^ p) • μ :=
  reverseHolder_atomic_decomposition hp hpq hC
    (reverseHolder_of_boundedContinuous hp (hp.trans hpq) hC hRH)

/-- **Compactly-Supported Continuous Test-Function Criterion**:
On a locally compact metric Borel space, if finite measures `μ, ν` with `ν.InnerRegularCompactLTTop`
satisfy the reverse Hölder inequality on all nonnegative compactly-supported continuous functions
`C_c(α, ℝ)`, then the inequality holds on all measurable sets. -/
theorem reverseHolder_of_compactlySupported [LocallyCompactSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop]
    {p q C : ℝ} (hp : 0 < p) (hq : 0 < q) (hC : 0 ≤ C)
    (hRH : ∀ φ : C_c(α, ℝ), (∀ x, 0 ≤ φ x) →
      (∫ x, |φ x| ^ q ∂ν) ^ (1 / q) ≤ C * (∫ x, |φ x| ^ p ∂μ) ^ (1 / p)) :
    ∀ E : Set α, MeasurableSet E → ν.real E ^ (1 / q) ≤ C * μ.real E ^ (1 / p) := by
  have hcompact : ∀ K : Set α, IsCompact K → ν.real K ^ (1 / q) ≤ C * μ.real K ^ (1 / p) := by
    intro K hK
    by_cases hKne : K.Nonempty
    · obtain ⟨δ, hδ_pos, hδ_comp⟩ := hK.exists_isCompact_cthickening
      refine reverseHolder_closed_of_distance_cutoffs hp hq hK.isClosed
        (one_div_pos.mpr hδ_pos) fun n ↦ ?_
      let f : α → ℝ := fun x ↦ max 0 (1 - (1 / δ) * (n + 1 : ℝ) * Metric.infDist x K)
      have hf_cont : Continuous f :=
        continuous_const.max
          (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt K)))
      have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ le_max_left 0 _
      have hf_supp : Function.support f ⊆ Metric.cthickening δ K := by
        intro x hx
        rw [Function.mem_support] at hx
        have hpos : 0 < 1 - (1 / δ) * (n + 1 : ℝ) * Metric.infDist x K := by
          by_contra hle
          exact hx (max_eq_left (not_lt.mp hle))
        have hlt : Metric.infDist x K < δ := by
          have h1 : (1 / δ) * (n + 1 : ℝ) * Metric.infDist x K < 1 := by linarith
          have h2 : (1 / δ) * Metric.infDist x K < 1 := by
            have : (1 / δ) * Metric.infDist x K ≤ (1 / δ) * (n + 1 : ℝ) * Metric.infDist x K := by
              have hnn : 0 ≤ (1 / δ) * Metric.infDist x K :=
                mul_nonneg (one_div_pos.mpr hδ_pos).le Metric.infDist_nonneg
              have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith
              calc (1 / δ) * Metric.infDist x K
                  = (1 / δ) * Metric.infDist x K * 1 := (mul_one _).symm
                _ ≤ (1 / δ) * Metric.infDist x K * (n + 1 : ℝ) :=
                    mul_le_mul_of_nonneg_left hn1 hnn
                _ = (1 / δ) * (n + 1 : ℝ) * Metric.infDist x K := by ring
            exact this.trans_lt h1
          rwa [one_div, inv_mul_lt_iff₀ hδ_pos, mul_one] at h2
        obtain ⟨z, hzK, hxz⟩ := (Metric.infDist_lt_iff hKne).mp hlt
        exact Metric.thickening_subset_cthickening δ K (Metric.mem_thickening_iff.mpr ⟨z, hzK, hxz⟩)
      have hf_hcs : HasCompactSupport f :=
        HasCompactSupport.of_support_subset_isCompact hδ_comp hf_supp
      let φ : C_c(α, ℝ) := ⟨⟨f, hf_cont⟩, hf_hcs⟩
      exact hRH φ hf_nonneg
    · rw [not_nonempty_iff_eq_empty.mp hKne]
      simp only [measureReal_empty]
      rw [Real.zero_rpow (one_div_pos.mpr hq).ne',
        Real.zero_rpow (one_div_pos.mpr hp).ne', mul_zero]
  intro E hE
  exact reverseHolder_of_inner_approx hp hq hC hcompact
    (fun s hs ε hε ↦ hs.exists_isCompact_lt_add (measure_ne_top ν s) hε) hE

/-- **Lions' Reverse Hölder Atomic Measure Theorem (Compactly-Supported Test-Function Form)**:
On a locally compact, second-countable metric Borel space (such as `ℝⁿ` or any open domain
`Ω ⊆ ℝⁿ`, or any proper metric space), the reverse Hölder inequality for nonnegative compactly
supported continuous functions `C_c(α, ℝ)` with `0 < p < q` implies the full atomic decomposition
of `ν`. -/
theorem reverseHolder_atomic_decomposition_of_compactlySupported
    [LocallyCompactSpace α] [SecondCountableTopology α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p q C : ℝ} (hp : 0 < p) (hpq : p < q) (hC : 0 ≤ C)
    (hRH : ∀ φ : C_c(α, ℝ), (∀ x, 0 ≤ φ x) →
      (∫ x, |φ x| ^ q ∂ν) ^ (1 / q) ≤ C * (∫ x, |φ x| ^ p ∂μ) ^ (1 / p)) :
    {x : α | 0 < ν {x}}.Countable ∧
    ν = Measure.sum (fun x : {x : α | 0 < ν {x}} ↦ ν {x.1} • Measure.dirac x.1) ∧
    (∀ x : α, ν.real {x} ^ (p / q) ≤ C ^ p * μ.real {x}) ∧
    Measure.sum (fun x : {x : α | 0 < ν {x}} ↦
      ENNReal.ofReal (ν.real {x.1} ^ (p / q)) • Measure.dirac x.1) ≤
      ENNReal.ofReal (C ^ p) • μ :=
  reverseHolder_atomic_decomposition hp hpq hC
    (reverseHolder_of_compactlySupported hp (hp.trans hpq) hC hRH)

end ContinuousTestFunctionCriteria

section Witnesses

/-- Non-degenerate positive witness on `ℝ`: with `p = 2`, `q = 4`, `C = 2`,
`μ = δ₀ + δ₁`, and `ν = 2 δ₀ + 3 δ₁`, the reverse Hölder inequality holds on all compactly
supported continuous functions (hence all measurable sets) and `ν` has two distinct atoms
`{0, 1}`. -/
theorem reverseHolder_positive_witness_dirac_real :
    let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
    let ν : Measure ℝ := (2 : ℝ≥0∞) • Measure.dirac 0 + (3 : ℝ≥0∞) • Measure.dirac 1
    IsFiniteMeasure μ ∧
    IsFiniteMeasure ν ∧
    (∀ φ : C_c(ℝ, ℝ), (∀ x, 0 ≤ φ x) →
      (∫ x, |φ x| ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ) ≤
        2 * (∫ x, |φ x| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ∧
    {x : ℝ | 0 < ν {x}} = {0, 1} ∧
    ν ≠ 0 := by
  let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
  let ν : Measure ℝ := (2 : ℝ≥0∞) • Measure.dirac 0 + (3 : ℝ≥0∞) • Measure.dirac 1
  have hμ_fin : IsFiniteMeasure μ := by
    constructor
    simp [μ]
  have hν_fin : IsFiniteMeasure ν := by
    constructor
    simp [ν]
  have hRH : ∀ φ : C_c(ℝ, ℝ), (∀ x, 0 ≤ φ x) →
      (∫ x, |φ x| ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ) ≤
        2 * (∫ x, |φ x| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    intro φ _
    have hν_int : ∫ x, |φ x| ^ (4 : ℝ) ∂ν =
        2 * |φ 0| ^ (4 : ℝ) + 3 * |φ 1| ^ (4 : ℝ) := by
      change ∫ x, |φ x| ^ (4 : ℝ) ∂((2 : ℝ≥0∞) • Measure.dirac 0 +
          (3 : ℝ≥0∞) • Measure.dirac 1) = _
      have hi0 : Integrable (fun x ↦ |φ x| ^ (4 : ℝ)) ((2 : ℝ≥0∞) • Measure.dirac 0) :=
        (integrable_dirac (by simp)).smul_measure (by simp)
      have hi1 : Integrable (fun x ↦ |φ x| ^ (4 : ℝ)) ((3 : ℝ≥0∞) • Measure.dirac 1) :=
        (integrable_dirac (by simp)).smul_measure (by simp)
      rw [integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      simp [ENNReal.toReal_ofNat]
    have hμ_int : ∫ x, |φ x| ^ (2 : ℝ) ∂μ =
        |φ 0| ^ (2 : ℝ) + |φ 1| ^ (2 : ℝ) := by
      change ∫ x, |φ x| ^ (2 : ℝ) ∂(Measure.dirac 0 + Measure.dirac 1) = _
      rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
        integral_dirac, integral_dirac]
    rw [hν_int, hμ_int]
    set a := |φ 0|
    set b := |φ 1|
    have ha : 0 ≤ a := abs_nonneg _
    have hb : 0 ≤ b := abs_nonneg _
    have hpow4 : (2 * a ^ (4 : ℝ) + 3 * b ^ (4 : ℝ)) ≤
        (2 * (a ^ (2 : ℝ) + b ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (4 : ℝ) := by
      have h1 : (2 * (a ^ (2 : ℝ) + b ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (4 : ℝ) =
          16 * (a ^ (2 : ℝ) + b ^ (2 : ℝ)) ^ (2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity)]
        norm_num
      rw [h1]
      have ha4 : a ^ (4 : ℝ) = a ^ (4 : ℕ) := by norm_cast
      have hb4 : b ^ (4 : ℝ) = b ^ (4 : ℕ) := by norm_cast
      have ha2 : a ^ (2 : ℝ) = a ^ (2 : ℕ) := by norm_cast
      have hb2 : b ^ (2 : ℝ) = b ^ (2 : ℕ) := by norm_cast
      have hab2 : (a ^ (2 : ℕ) + b ^ (2 : ℕ)) ^ (2 : ℝ) = (a ^ 2 + b ^ 2) ^ 2 := by
        norm_cast
      rw [ha4, hb4, ha2, hb2, hab2]
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a ^ 2), sq_nonneg (b ^ 2)]
    have h2 := Real.rpow_le_rpow (by positivity) hpow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
      Real.rpow_one] at h2
    exact h2
  have hJ : {x : ℝ | 0 < ν {x}} = {0, 1} := by
    ext x
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, ν, add_apply,
      smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton x)]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · by_cases hx1 : x = 1
      · subst hx1; simp
      · simp [hx0, hx1]
  have hν_ne : ν ≠ 0 := by
    intro h0
    have := congrArg (fun m : Measure ℝ ↦ m {0}) h0
    simp [ν] at this
  exact ⟨hμ_fin, hν_fin, hRH, hJ, hν_ne⟩

/-- Exponent-sharpness witness on `ℝ`: when `p = q = 2`, Lebesgue measure restricted to `(0, 1)`
satisfies the reverse Hölder inequality with `C = 1` on all measurable sets and all compactly
supported continuous functions, yet has no atoms (`{x | 0 < ν {x}} = ∅`) and `ν ≠ 0`. Thus the
strict exponent condition `p < q` is essential. -/
theorem reverseHolder_sharpness_witness_eq_exp_real :
    let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    IsFiniteMeasure μ ∧
    (∀ E : Set ℝ, MeasurableSet E →
      μ.real E ^ (1 / 2 : ℝ) ≤ 1 * μ.real E ^ (1 / 2 : ℝ)) ∧
    (∀ φ : C_c(ℝ, ℝ), (∀ x, 0 ≤ φ x) →
      (∫ x, |φ x| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
        1 * (∫ x, |φ x| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ∧
    {x : ℝ | 0 < μ {x}} = ∅ ∧
    μ ≠ 0 := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := by
    constructor
    simp [μ, Real.volume_Ioo]
  have hRH_meas : ∀ E : Set ℝ, MeasurableSet E →
      μ.real E ^ (1 / 2 : ℝ) ≤ 1 * μ.real E ^ (1 / 2 : ℝ) := fun _ _ ↦ by rw [one_mul]
  have hRH_cc : ∀ φ : C_c(ℝ, ℝ), (∀ x, 0 ≤ φ x) →
      (∫ x, |φ x| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
        1 * (∫ x, |φ x| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := fun _ _ ↦ by rw [one_mul]
  have hJ : {x : ℝ | 0 < μ {x}} = ∅ := by
    ext x
    simp [μ]
  have hne : μ ≠ 0 := by
    intro h0
    have := congrArg (fun m : Measure ℝ ↦ m univ) h0
    simp [μ, Real.volume_Ioo] at this
  exact ⟨hfin, hRH_meas, hRH_cc, hJ, hne⟩

end Witnesses

end MeasureTheory
