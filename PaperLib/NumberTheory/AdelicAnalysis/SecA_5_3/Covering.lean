module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_3.Defs

import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Vitali-Type Covering Theorems for D-Sequences and Local-Null Promotion

This module establishes the Hewitt–Ross Vitali-type covering theorems for D-sequences on
groups with a left-invariant measure, together with the promotion of locally null sets and
locally almost-everywhere properties to global ones on second-countable spaces.

## Main declarations

- `MeasureTheory.IsDSequence.exists_countable_disjoint_covering`: countable Vitali-type
  covering theorem for a D-sequence, extracting a countable pairwise disjoint subfamily whose
  enlargements `x_i • (U_{k_i} * (U_{k_i})⁻¹)` cover `B` and satisfy
  `μ B ≤ C * ∑' i, μ (U (k i))` and `∑' i, μ (U (k i)) ≤ μ (B * U 0)`.
- `MeasureTheory.IsDSequence.exists_fin_disjoint_covering_of_lt_div`: finite Vitali-type
  subfamily exceeding any strict lower bound `r < μ B / C`.
- `MeasureTheory.IsDSequence.exists_fin_disjoint_covering_of_strict`: finite Vitali-type
  subfamily achieving the strict bound `μ B / C < ∑ i, μ (U (k i))` whenever `B` is nonempty
  and the doubling inequality is strict at every index.
- `MeasureTheory.IsDSequence.exists_fin_disjoint_covering_of_const_lt`: finite Vitali-type
  subfamily achieving `μ B / C' < ∑ i, μ (U (k i))` for every `C' > C` and nonempty `B`.
- `MeasureTheory.IsLocallyNull.measure_eq_zero`,
  `MeasureTheory.IsLocallyNull.nullMeasurableSet`,
  `MeasureTheory.isLocallyNull_iff_measure_eq_zero`: every locally `μ`-negligible subset of a
  second-countable space is `μ`-null and `μ`-null-measurable.
- `MeasureTheory.ae_of_locally_ae`, `MeasureTheory.ae_of_ae_restrict_isCompact`: promotion of
  locally almost-everywhere (or compact-restricted almost-everywhere) properties to global
  almost-everywhere properties on second-countable (locally compact) spaces.
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

namespace MeasureTheory

/-! ### Greedy Vitali selection for D-sequences -/

section VitaliCovering

variable {G : Type*} [Group G]

/-- Eligibility predicate at step `n` of the greedy Vitali selection given earlier selections. -/
private def greedyEligible (U : ℕ → Set G) (B : Set G) (F' : Set (Set G))
    (n : ℕ) (prev : ∀ j, j < n → Option (G × ℕ)) (k : ℕ) : Prop :=
  ∃ x ∈ B, x • U k ∈ F' ∧
    ∀ j (hj : j < n), ∀ q, prev j hj = some q → Disjoint (x • U k) (q.1 • U q.2)

/-- One step of the greedy Vitali selection: choose the smallest eligible index `k` and a
corresponding center `x ∈ B`, or terminate with `none` if no eligible pair remains. -/
private def greedyStep (U : ℕ → Set G) (B : Set G) (F' : Set (Set G))
    (n : ℕ) (prev : ∀ j, j < n → Option (G × ℕ)) : Option (G × ℕ) := by
  classical
  exact if h : ∃ k, greedyEligible U B F' n prev k then
    let k₀ := Nat.find h
    let x₀ := Classical.choose (Nat.find_spec h)
    some (x₀, k₀)
  else
    none

/-- Full greedy Vitali selection sequence indexed by `ℕ`. -/
private def greedySeq (U : ℕ → Set G) (B : Set G) (F' : Set (Set G)) : ℕ → Option (G × ℕ) :=
  WellFounded.fix Nat.lt_wfRel.wf (greedyStep U B F')

private lemma greedySeq_eq (U : ℕ → Set G) (B : Set G) (F' : Set (Set G)) (n : ℕ) :
    greedySeq U B F' n = greedyStep U B F' n (fun j _ ↦ greedySeq U B F' j) :=
  WellFounded.fix_eq Nat.lt_wfRel.wf (greedyStep U B F') n

private lemma greedySeq_spec {U : ℕ → Set G} {B : Set G} {F' : Set (Set G)}
    {n : ℕ} {p : G × ℕ} (hp : greedySeq U B F' n = some p) :
    p.1 ∈ B ∧ p.1 • U p.2 ∈ F' ∧
      (∀ j < n, ∀ q, greedySeq U B F' j = some q → Disjoint (p.1 • U p.2) (q.1 • U q.2)) ∧
      (∀ k' < p.2,
        ¬ ∃ y ∈ B, y • U k' ∈ F' ∧
          ∀ j < n, ∀ q, greedySeq U B F' j = some q → Disjoint (y • U k') (q.1 • U q.2)) := by
  classical
  rw [greedySeq_eq, greedyStep] at hp
  split_ifs at hp with h
  simp only [Option.some.injEq] at hp
  have hspec := Classical.choose_spec (Nat.find_spec h)
  have hmin : ∀ k' < Nat.find h,
      ¬ greedyEligible U B F' n (fun j _ ↦ greedySeq U B F' j) k' :=
    fun k' hk' ↦ Nat.find_min h hk'
  rw [← hp]
  exact ⟨hspec.1, hspec.2.1, fun j hj q hq ↦ hspec.2.2 j hj q hq,
    fun k' hk' h' ↦ hmin k' hk' h'⟩

private lemma greedySeq_eq_none_iff {U : ℕ → Set G} {B : Set G} {F' : Set (Set G)} {n : ℕ} :
    greedySeq U B F' n = none ↔
      ¬ ∃ k, ∃ y ∈ B, y • U k ∈ F' ∧
        ∀ j < n, ∀ q, greedySeq U B F' j = some q → Disjoint (y • U k) (q.1 • U q.2) := by
  classical
  rw [greedySeq_eq, greedyStep]
  split_ifs with h
  · simp only [false_iff, not_not]
    exact h
  · simp only [true_iff]
    exact h

private lemma greedySeq_pairwise_disjoint {U : ℕ → Set G} {B : Set G} {F' : Set (Set G)}
    {i j : ℕ} (hij : i ≠ j) {p q : G × ℕ}
    (hp : greedySeq U B F' i = some p) (hq : greedySeq U B F' j = some q) :
    Disjoint (p.1 • U p.2) (q.1 • U q.2) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ((greedySeq_spec hq).2.2.1 i hlt p hp).symm
  · exact (greedySeq_spec hp).2.2.1 j hgt q hq

private lemma nullMeasurableSet_smul_left [MeasurableSpace G] [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] {s : Set G} (hs : NullMeasurableSet s μ) (x : G) :
    NullMeasurableSet (x • s) μ := by
  have hpre : x • s = (fun y ↦ x⁻¹ * y) ⁻¹' s := by
    ext y
    simp [Set.mem_smul_set_iff_inv_smul_mem]
  rw [hpre]
  have hmp : MeasurePreserving (fun y ↦ x⁻¹ * y) μ μ := measurePreserving_mul_left μ x⁻¹
  exact hs.preimage hmp.quasiMeasurePreserving

variable [MeasurableSpace G] [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
  {U : ℕ → Set G} {C : ℝ≥0}

/-- **Countable Hewitt–Ross Vitali covering theorem for D-sequences.**
Given a D-sequence `{U_k}` with doubling constant `C`, a subset `B ⊆ G` with `μ (B * U 0) < ⊤`,
and a family `F'` containing some translate `x • U k` for every `x ∈ B`, there exists a
countable pairwise disjoint subfamily `{x_i • U_{k_i} | i ∈ I} ⊆ F'` with `x_i ∈ B` whose
enlargements `x_i • (U_{k_i} * (U_{k_i})⁻¹)` cover `B`, satisfying
`μ B ≤ C * ∑' i : I, μ (U (k i))` and `∑' i : I, μ (U (k i)) ≤ μ (B * U 0)`. -/
theorem IsDSequence.exists_countable_disjoint_covering (hU : IsDSequence μ U C)
    {B : Set G} (hBU : μ (B * U 0) ≠ ⊤) {F' : Set (Set G)}
    (hcov : ∀ x ∈ B, ∃ k : ℕ, x • U k ∈ F') :
    ∃ (I : Set ℕ) (x : ℕ → G) (k : ℕ → ℕ),
      (∀ i ∈ I, x i ∈ B ∧ x i • U (k i) ∈ F') ∧
      I.PairwiseDisjoint (fun i ↦ x i • U (k i)) ∧
      B ⊆ ⋃ i ∈ I, x i • (U (k i) * (U (k i))⁻¹) ∧
      (∑' i : I, μ (U (k i)) ≤ μ (B * U 0)) ∧
      μ B ≤ (C : ℝ≥0∞) * ∑' i : I, μ (U (k i)) := by
  classical
  let seq := greedySeq U B F'
  let I : Set ℕ := {n : ℕ | (seq n).isSome}
  let x : ℕ → G := fun n ↦ match seq n with | some p => p.1 | none => 1
  let k : ℕ → ℕ := fun n ↦ match seq n with | some p => p.2 | none => 0
  have hseq_some : ∀ {i : ℕ}, i ∈ I → seq i = some (x i, k i) := by
    intro i hi
    rcases h : seq i with _ | ⟨a, m⟩
    · simp [I, h] at hi
    · simp [x, k, h]
  have hmem : ∀ i ∈ I, x i ∈ B ∧ x i • U (k i) ∈ F' := by
    intro i hi
    have hs := greedySeq_spec (hseq_some hi)
    exact ⟨hs.1, hs.2.1⟩
  have hdisj : I.PairwiseDisjoint (fun i ↦ x i • U (k i)) := by
    intro i hi j hj hij
    exact greedySeq_pairwise_disjoint hij (hseq_some hi) (hseq_some hj)
  have htsum_le : ∑' i : I, μ (U (k i)) ≤ μ (B * U 0) := by
    have hdisjSub : Pairwise fun a b : I ↦ Disjoint (x a • U (k a)) (x b • U (k b)) :=
      fun a b hab ↦ hdisj a.2 b.2 (Subtype.coe_ne_coe.2 hab)
    have hnull : ∀ a : I, NullMeasurableSet (x a • U (k a)) μ :=
      fun a ↦ nullMeasurableSet_smul_left (hU.nullMeasurableSet (k a)) (x a)
    have hsubBU : (⋃ a : I, x a • U (k a)) ⊆ B * U 0 := by
      refine iUnion_subset fun a ↦ ?_
      rintro _ ⟨u, hu, rfl⟩
      exact Set.mul_mem_mul (hmem a a.2).1 (hU.subset_zero (k a) hu)
    calc
      ∑' a : I, μ (U (k a))
          = ∑' a : I, μ (x a • U (k a)) := by
              refine tsum_congr fun a ↦ (measure_smul μ (x a) (U (k a))).symm
      _ = μ (⋃ a : I, x a • U (k a)) :=
            (measure_iUnion₀ (hdisjSub.mono fun _ _ h ↦ h.aedisjoint) hnull).symm
      _ ≤ μ (B * U 0) := measure_mono hsubBU
  have hcover : B ⊆ ⋃ i ∈ I, x i • (U (k i) * (U (k i))⁻¹) := by
    intro y hyB
    obtain ⟨m, hmF⟩ := hcov y hyB
    have hinter : ∃ i, i ∈ I ∧ ¬ Disjoint (y • U m) (x i • U (k i)) := by
      by_cases hall : ∀ n : ℕ, n ∈ I
      · have hunb : ∃ n : ℕ, m < k n := by
          by_contra hbdd
          push Not at hbdd
          have hge : ∀ n : ℕ, μ (U m) ≤ μ (U (k n)) :=
            fun n ↦ measure_mono (hU.antitone (hbdd n))
          have htop : (⊤ : ℝ≥0∞) ≤ ∑' a : I, μ (U (k a)) := by
            have heq : (∑' a : I, μ (U (k a))) = ∑' n : ℕ, μ (U (k n)) := by
              let e : I ≃ ℕ :=
                { toFun := Subtype.val
                  invFun := fun n ↦ ⟨n, hall n⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
              exact e.tsum_eq (fun n ↦ μ (U (k n)))
            rw [heq]
            have hconst : (∑' _ : ℕ, μ (U m)) = ⊤ :=
              ENNReal.tsum_const_eq_top_of_ne_zero (hU.measure_ne_zero m)
            rw [← hconst]
            exact tsum_le_tsum hge
          exact hBU (top_unique (htop.trans htsum_le))
        obtain ⟨n, hmn⟩ := hunb
        by_contra hnone
        push Not at hnone
        have hnot := (greedySeq_spec (hseq_some (hall n))).2.2.2 m hmn
        refine hnot ⟨y, hyB, hmF, fun j _ q hq ↦ ?_⟩
        have hjI : j ∈ I := hall j
        have hqeq : q = (x j, k j) := Option.some.inj (hq.symm.trans (hseq_some hjI))
        rw [hqeq]
        exact hnone j hjI
      · push Not at hall
        let n₀ := Nat.find hall
        have hn₀ : n₀ ∉ I := Nat.find_spec hall
        have hnone : seq n₀ = none := by
          rcases h : seq n₀ with _ | p
          · rfl
          · exfalso
            exact hn₀ (by simp [I, h])
        have hnot := greedySeq_eq_none_iff.1 hnone
        by_contra hdisjAll
        push Not at hdisjAll
        refine hnot ⟨m, y, hyB, hmF, fun j _ q hq ↦ ?_⟩
        have hjI : j ∈ I := by simp [I, seq, hq]
        have hqeq : q = (x j, k j) := Option.some.inj (hq.symm.trans (hseq_some hjI))
        rw [hqeq]
        exact hdisjAll j hjI
    let i₀ := Nat.find hinter
    have hi₀ : i₀ ∈ I ∧ ¬ Disjoint (y • U m) (x i₀ • U (k i₀)) := Nat.find_spec hinter
    have hki₀ : k i₀ ≤ m := by
      by_contra hlt
      push Not at hlt
      have hmin := (greedySeq_spec (hseq_some hi₀.1)).2.2.2 m hlt
      refine hmin ⟨y, hyB, hmF, fun j hj q hq ↦ ?_⟩
      have hjI : j ∈ I := by simp [I, seq, hq]
      have hqeq : q = (x j, k j) := Option.some.inj (hq.symm.trans (hseq_some hjI))
      rw [hqeq]
      have hnotj : ¬ (j ∈ I ∧ ¬ Disjoint (y • U m) (x j • U (k j))) := Nat.find_min hinter hj
      push Not at hnotj
      exact hnotj hjI
    rw [Set.not_disjoint_iff] at hi₀
    obtain ⟨z, ⟨u, hu, hzu⟩, ⟨v, hv, hzv⟩⟩ := hi₀.2
    have hu' : u ∈ U (k i₀) := hU.antitone hki₀ hu
    refine Set.mem_biUnion hi₀.1 ?_
    refine ⟨v * u⁻¹, Set.mul_mem_mul hv (Set.inv_mem_inv.2 hu'), ?_⟩
    have heq : x i₀ * v = y * u := hzv.trans hzu.symm
    calc
      x i₀ * (v * u⁻¹) = (x i₀ * v) * u⁻¹ := (mul_assoc _ _ _).symm
      _ = (y * u) * u⁻¹ := by rw [heq]
      _ = y := mul_inv_cancel_right y u
  have hmeas : μ B ≤ (C : ℝ≥0∞) * ∑' i : I, μ (U (k i)) := by
    have hcover' : B ⊆ ⋃ i : I, x i • (U (k i) * (U (k i))⁻¹) := by
      simpa only [iUnion_coe_set] using hcover
    calc
      μ B ≤ μ (⋃ i : I, x i • (U (k i) * (U (k i))⁻¹)) := measure_mono hcover'
      _ ≤ ∑' i : I, μ (x i • (U (k i) * (U (k i))⁻¹)) := measure_iUnion_le _
      _ = ∑' i : I, μ (U (k i) * (U (k i))⁻¹) :=
            tsum_congr fun i ↦ measure_smul μ (x i) _
      _ ≤ ∑' i : I, (C : ℝ≥0∞) * μ (U (k i)) :=
            tsum_le_tsum fun i ↦ hU.measure_mul_inv_le (k i)
      _ = (C : ℝ≥0∞) * ∑' i : I, μ (U (k i)) := ENNReal.tsum_mul_left
  exact ⟨I, x, k, hmem, hdisj, hcover, htsum_le, hmeas⟩

/-- **Finite Hewitt–Ross Vitali covering theorem (lower-bound form).**
For any strict lower bound `r < μ B / C`, there exists a finite pairwise disjoint subfamily
`{x_i • U_{k_i}}_{i : Fin N} ⊆ F'` with `x_i ∈ B` and `r < ∑ i, μ (U (k i))`. -/
theorem IsDSequence.exists_fin_disjoint_covering_of_lt_div (hU : IsDSequence μ U C)
    {B : Set G} (hBU : μ (B * U 0) ≠ ⊤) {F' : Set (Set G)}
    (hcov : ∀ x ∈ B, ∃ k : ℕ, x • U k ∈ F') {r : ℝ≥0∞} (hr : r < μ B / (C : ℝ≥0∞)) :
    ∃ (N : ℕ) (x : Fin N → G) (k : Fin N → ℕ),
      (∀ i, x i ∈ B ∧ x i • U (k i) ∈ F') ∧
      Pairwise (fun i j ↦ Disjoint (x i • U (k i)) (x j • U (k j))) ∧
      r < ∑ i : Fin N, μ (U (k i)) := by
  classical
  obtain ⟨I, x, k, hmem, hdisj, -, -, hmeas⟩ :=
    hU.exists_countable_disjoint_covering hBU hcov
  have hdiv_le : μ B / (C : ℝ≥0∞) ≤ ∑' i : I, μ (U (k i)) := by
    rcases eq_or_ne C 0 with rfl | hC0
    · simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] at hmeas
      simp [hmeas]
    · rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.coe_ne_zero.2 hC0))
        (Or.inl ENNReal.coe_ne_top), mul_comm]
      exact hmeas
  have hr_lt : r < ∑' i : I, μ (U (k i)) := hr.trans_le hdiv_le
  rw [tsum_eq_iSup_sum] at hr_lt
  obtain ⟨s, hs⟩ := lt_iSup_iff.1 hr_lt
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine ⟨s.card, fun i ↦ x (e i).1.1, fun i ↦ k (e i).1.1, ?_, ?_, ?_⟩
  · intro i
    exact hmem (e i).1.1 (e i).1.2
  · intro i j hij
    have hne : ((e i).1 : ℕ) ≠ ((e j).1 : ℕ) := by
      intro h
      exact hij (e.injective (Subtype.ext (Subtype.ext h)))
    exact hdisj (e i).1.2 (e j).1.2 hne
  · have hsum : (∑ i : Fin s.card, μ (U (k (e i).1.1))) = ∑ i ∈ s, μ (U (k i.1)) := by
      rw [← Finset.sum_attach s (fun i ↦ μ (U (k i.1)))]
      exact Equiv.sum_comp e (fun i : s ↦ μ (U (k i.1.1)))
    rwa [hsum]

/-- **Finite Hewitt–Ross Vitali covering theorem (strict doubling constant form).**
When `B` is nonempty and the doubling bound `μ (U k * (U k)⁻¹) < C * μ (U k)` holds strictly
at every index `k`, there exists a finite pairwise disjoint subfamily
`{x_i • U_{k_i}}_{i : Fin N} ⊆ F'` with `x_i ∈ B` and `μ B / C < ∑ i, μ (U (k i))`. -/
theorem IsDSequence.exists_fin_disjoint_covering_of_strict (hU : IsDSequence μ U C)
    (hstrict : ∀ k, μ (U k * (U k)⁻¹) < (C : ℝ≥0∞) * μ (U k))
    {B : Set G} (hBne : B.Nonempty) (hBU : μ (B * U 0) ≠ ⊤) {F' : Set (Set G)}
    (hcov : ∀ x ∈ B, ∃ k : ℕ, x • U k ∈ F') :
    ∃ (N : ℕ) (x : Fin N → G) (k : Fin N → ℕ),
      (∀ i, x i ∈ B ∧ x i • U (k i) ∈ F') ∧
      Pairwise (fun i j ↦ Disjoint (x i • U (k i)) (x j • U (k j))) ∧
      μ B / (C : ℝ≥0∞) < ∑ i : Fin N, μ (U (k i)) := by
  classical
  have hC0 : C ≠ 0 := by
    intro hC
    have h0 := hstrict 0
    simp [hC] at h0
  rcases eq_or_ne (μ B) 0 with hB0 | hBpos
  · obtain ⟨x₀, hx₀⟩ := hBne
    obtain ⟨k₀, hk₀⟩ := hcov x₀ hx₀
    refine ⟨1, fun _ ↦ x₀, fun _ ↦ k₀, fun _ ↦ ⟨hx₀, hk₀⟩, fun i j hij ↦ ?_, ?_⟩
    · exact absurd (Subsingleton.elim i j) hij
    · simp [hB0, hU.measure_pos k₀]
  · obtain ⟨I, x, k, hmem, hdisj, hcover, htsum_le, -⟩ :=
      hU.exists_countable_disjoint_covering hBU hcov
    have hIne : I.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hBsub : B ⊆ ∅ := by simpa [hempty] using hcover
      exact hBpos (measure_mono_null hBsub measure_empty)
    obtain ⟨i₀, hi₀⟩ := hIne
    let a₀ : I := ⟨i₀, hi₀⟩
    have hfin : ∑' i : I, (C : ℝ≥0∞) * μ (U (k i)) ≠ ⊤ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top hBU htsum_le)
    have hcover' : B ⊆ ⋃ i : I, x i • (U (k i) * (U (k i))⁻¹) := by
      simpa only [iUnion_coe_set] using hcover
    have hB_le : μ B ≤ ∑' i : I, μ (U (k i) * (U (k i))⁻¹) := by
      calc
        μ B ≤ μ (⋃ i : I, x i • (U (k i) * (U (k i))⁻¹)) := measure_mono hcover'
        _ ≤ ∑' i : I, μ (x i • (U (k i) * (U (k i))⁻¹)) := measure_iUnion_le _
        _ = ∑' i : I, μ (U (k i) * (U (k i))⁻¹) := tsum_congr fun i ↦ measure_smul μ (x i) _
    have htsum_lt :
        ∑' i : I, μ (U (k i) * (U (k i))⁻¹) < ∑' i : I, (C : ℝ≥0∞) * μ (U (k i)) := by
      rw [tsum_eq_add_tsum_ite a₀ (f := fun i : I ↦ μ (U (k i) * (U (k i))⁻¹)),
        tsum_eq_add_tsum_ite a₀ (f := fun i : I ↦ (C : ℝ≥0∞) * μ (U (k i)))]
      rw [tsum_eq_add_tsum_ite a₀ (f := fun i : I ↦ (C : ℝ≥0∞) * μ (U (k i)))] at hfin
      refine ENNReal.add_lt_add_of_lt_of_le ?_ (hstrict (k a₀)) ?_
      · refine ne_top_of_le_ne_top (ENNReal.add_ne_top.1 hfin).2 (tsum_le_tsum fun i ↦ ?_)
        split_ifs
        · exact le_rfl
        · exact hU.measure_mul_inv_le (k i)
      · refine tsum_le_tsum fun i ↦ ?_
        split_ifs
        · exact le_rfl
        · exact hU.measure_mul_inv_le (k i)
    have hB_lt : μ B < (C : ℝ≥0∞) * ∑' i : I, μ (U (k i)) := by
      rw [← ENNReal.tsum_mul_left]
      exact hB_le.trans_lt htsum_lt
    have hdiv_lt : μ B / (C : ℝ≥0∞) < ∑' i : I, μ (U (k i)) := by
      rw [ENNReal.div_lt_iff (Or.inl (ENNReal.coe_ne_zero.2 hC0)) (Or.inl ENNReal.coe_ne_top),
        mul_comm]
      exact hB_lt
    rw [tsum_eq_iSup_sum] at hdiv_lt
    obtain ⟨s, hs⟩ := lt_iSup_iff.1 hdiv_lt
    let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    refine ⟨s.card, fun i ↦ x (e i).1.1, fun i ↦ k (e i).1.1, ?_, ?_, ?_⟩
    · intro i
      exact hmem (e i).1.1 (e i).1.2
    · intro i j hij
      have hne : ((e i).1 : ℕ) ≠ ((e j).1 : ℕ) := by
        intro h
        exact hij (e.injective (Subtype.ext (Subtype.ext h)))
      exact hdisj (e i).1.2 (e j).1.2 hne
    · have hsum : (∑ i : Fin s.card, μ (U (k (e i).1.1))) = ∑ i ∈ s, μ (U (k i.1)) := by
        rw [← Finset.sum_attach s (fun i ↦ μ (U (k i.1)))]
        exact Equiv.sum_comp e (fun i : s ↦ μ (U (k i.1.1)))
      rwa [hsum]

/-- **Finite Hewitt–Ross Vitali covering theorem (relaxed constant form).**
For any D-sequence with doubling constant `C`, any `C' > C`, and any nonempty `B` with
`μ (B * U 0) < ⊤`, there exists a finite pairwise disjoint subfamily
`{x_i • U_{k_i}}_{i : Fin N} ⊆ F'` with `x_i ∈ B` and `μ B / C' < ∑ i, μ (U (k i))`. -/
theorem IsDSequence.exists_fin_disjoint_covering_of_const_lt (hU : IsDSequence μ U C)
    {C' : ℝ≥0} (hC : C < C') {B : Set G} (hBne : B.Nonempty) (hBU : μ (B * U 0) ≠ ⊤)
    {F' : Set (Set G)} (hcov : ∀ x ∈ B, ∃ k : ℕ, x • U k ∈ F') :
    ∃ (N : ℕ) (x : Fin N → G) (k : Fin N → ℕ),
      (∀ i, x i ∈ B ∧ x i • U (k i) ∈ F') ∧
      Pairwise (fun i j ↦ Disjoint (x i • U (k i)) (x j • U (k j))) ∧
      μ B / (C' : ℝ≥0∞) < ∑ i : Fin N, μ (U (k i)) :=
  (hU.mono_const hC.le).exists_fin_disjoint_covering_of_strict
    (hU.measure_mul_inv_lt_of_lt hC) hBne hBU hcov

end VitaliCovering

/-! ### Promotion of locally null sets on second-countable spaces -/

section SecondCountableLocallyNull

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]

/-- On a second-countable space, every locally `μ`-negligible set has `μ`-measure zero. -/
theorem IsLocallyNull.measure_eq_zero {μ : Measure X} {A : Set X} (hA : IsLocallyNull μ A) :
    μ A = 0 := by
  have hopen := (isLocallyNull_iff_exists_isOpen μ A).1 hA
  choose U hUopen hxU hUzero using hopen
  obtain ⟨s, hsCount, hsUnion⟩ := isOpen_iUnion_countable U hUopen
  have hcov : Set.univ ⊆ ⋃ x ∈ s, U x := by
    rw [hsUnion]
    intro x _
    exact Set.mem_iUnion.2 ⟨x, hxU x⟩
  have hsub : A ⊆ ⋃ x ∈ s, (A ∩ U x) := by
    intro y hyA
    obtain ⟨x, hxs, hyU⟩ := Set.mem_iUnion₂.1 (hcov (Set.mem_univ y))
    exact Set.mem_biUnion hxs ⟨hyA, hyU⟩
  refine measure_mono_null hsub ?_
  exact measure_biUnion_null_iff hsCount |>.2 fun x _ ↦ hUzero x

/-- On a second-countable space, every locally `μ`-negligible set is `μ`-null-measurable. -/
theorem IsLocallyNull.nullMeasurableSet {μ : Measure X} {A : Set X} (hA : IsLocallyNull μ A) :
    NullMeasurableSet A μ :=
  NullMeasurableSet.of_null hA.measure_eq_zero

/-- On a second-countable space, a set is locally `μ`-negligible if and only if it is `μ`-null. -/
theorem isLocallyNull_iff_measure_eq_zero (μ : Measure X) (A : Set X) :
    IsLocallyNull μ A ↔ μ A = 0 :=
  ⟨IsLocallyNull.measure_eq_zero, IsLocallyNull.of_measure_zero⟩

/-- On a second-countable space, a property holding almost everywhere on a neighborhood of
every point holds almost everywhere globally. -/
theorem ae_of_locally_ae {μ : Measure X} {P : X → Prop}
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ᵐ y ∂(μ.restrict U), P y) : ∀ᵐ y ∂μ, P y := by
  rw [ae_iff]
  refine IsLocallyNull.measure_eq_zero ((isLocallyNull_def _ _).2 fun x ↦ ?_)
  obtain ⟨U, hU, hP⟩ := h x
  rw [ae_iff] at hP
  exact ⟨U, hU, nonpos_iff_eq_zero.1 (hP ▸ Measure.le_restrict_apply U _)⟩

/-- On a second-countable locally compact space, a property holding almost everywhere on every
compact subset holds almost everywhere globally. -/
theorem ae_of_ae_restrict_isCompact [LocallyCompactSpace X] {μ : Measure X} {P : X → Prop}
    (h : ∀ K : Set X, IsCompact K → ∀ᵐ y ∂(μ.restrict K), P y) : ∀ᵐ y ∂μ, P y := by
  let K : CompactExhaustion X := CompactExhaustion.choice X
  rw [ae_iff]
  have hsub : {y | ¬ P y} ⊆ ⋃ n : ℕ, ({y | ¬ P y} ∩ K n) := by
    intro y hy
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (K.iUnion_eq ▸ Set.mem_univ y)
    exact Set.mem_iUnion.2 ⟨n, hy, hn⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
  have hn := h (K n) (K.isCompact n)
  rw [ae_iff] at hn
  exact nonpos_iff_eq_zero.1 (hn ▸ Measure.le_restrict_apply (K n) _)

end SecondCountableLocallyNull

end MeasureTheory

end
