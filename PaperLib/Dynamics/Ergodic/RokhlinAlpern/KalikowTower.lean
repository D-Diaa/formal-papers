/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.Basic
public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.DiscreteFlow
public import PaperLib.Dynamics.Ergodic.TwoDimOseledets

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic

/-!
# Shift-Join Partitions, Kakutani Realization of Alpern Flows, and Ergodic Independent Alpern Towers

This module bridges the finite combinatorial DAG-flow engine
(`PaperLib.Dynamics.Ergodic.RokhlinAlpern.DiscreteFlow`) and the Kakutani-tower and Alpern
multitower infrastructure (`PaperLib.Dynamics.Ergodic.RokhlinAlpern.Basic`) to construct Alpern
`(N, N + 1)` multitowers whose bases `B_N` and `B_succ` are individually independent of an
arbitrary finite measurable mod-`0` partition `P` with prescribed tower masses `(1 - α, α)`.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `MeasureTheory.shiftJoinPartition`: the `(N + 1)`-fold forward-shift join partition
  `σ ↦ ⋂ r : Fin (N + 1), T^[r.1] '' P (σ r)`, together with `shiftJoinPartition_def`,
  `mem_shiftJoinPartition_iff`, and `measurableSet_shiftJoinPartition`.

## Main results

* `MeasureTheory.isMeasurableModZeroPartition_shiftJoinPartition`: stability of measurable mod-`0`
  partitions under forward-shift joins.
* `MeasureTheory.IsAlpernMultitower.indep_of_union_indep_shiftJoin`: complement independence
  upgrade from independence of `B_N ∪ B_succ` from `shiftJoinPartition T N P` to individual
  independence of both `B_N` and `B_succ` from `P`.
* `MeasureTheory.exists_alpernMultitower_union_indep_of_kakutani`,
  `MeasureTheory.exists_indep_alpernMultitower_mass_of_shiftJoin_kakutani`: Kakutani-tower
  realization of color-balanced Alpern flows on atomless probability spaces with prescribed tower
  masses `(1 - α, α)`.
* `MeasureTheory.exists_pos_return_visit_gt_of_ergodic`,
  `MeasureTheory.exists_kakutani_tower_visit_gt_of_ergodic`: ergodic positive-measure return-visit
  subsets and exhaustive Kakutani towers via Birkhoff's pointwise ergodic theorem and Halmos's
  anti-collision lemma.
* `MeasureTheory.exists_indep_alpernMultitower_mass_of_ergodic`,
  `MeasureTheory.exists_indep_alpernMultitower_half_of_ergodic`: ergodic independent Alpern
  `(N, N + 1)` multitowers with arbitrary tower masses `(1 - α, α)` (`0 < α < 1`) and equal tower
  masses `(1 / 2, 1 / 2)`.
* `MeasureTheory.mem_shiftJoinPartition_boolNot_true`,
  `MeasureTheory.shiftJoinPartition_boolNot_const_eq_empty`: nontrivial witnesses for
  `shiftJoinPartition`.

## References

* S. Alpern, *Generic properties of measure preserving homeomorphisms*, in *Ergodic Theory*,
  Lecture Notes in Mathematics, Vol. 729, Springer, 1979, `doi:10.1007/bfb0063279`.
* S. Alpern, *Return times and conjugates of an antiperiodic transformation*, Ergodic Theory
  Dynam. Systems **1** (1981), 135–143, `doi:10.1017/s0143385700009172`.
* S. Alpern and V. S. Prasad, *Typical Dynamics of Volume Preserving Homeomorphisms*, Cambridge
  University Press, 2001, `doi:10.1017/cbo9780511543180`.
* S. A. Kalikow, *$T, T^{-1}$ transformation is not loosely Bernoulli*, Ann. of Math. **115**
  (1982), 393–409, `doi:10.2307/1971397`.
* D. J. Rudolph, *Fundamentals of Measurable Dynamics: Ergodic Theory on Lebesgue Spaces*,
  Clarendon Press, Oxford, 1990.
* P. C. Shields, *The Ergodic Theory of Discrete Sample Paths*, Graduate Studies in Mathematics,
  Vol. 13, American Mathematical Society, 1996, `doi:10.1090/gsm/013`.
-/

public section

open Filter Function Set
open scoped ENNReal ProbabilityTheory Topology

namespace MeasureTheory

/-! ### 0. Internal Measure-Equivalence and Measure Helpers -/

section Helpers

private lemma measurableEmbedding_iterate {X : Type*} [MeasurableSpace X] {f : X → X}
    (hf : MeasurableEmbedding f) (n : ℕ) : MeasurableEmbedding f^[n] :=
  Nat.rec MeasurableEmbedding.id (fun _ ih ↦ by simpa only [iterate_succ] using ih.comp hf) n

private lemma measurableEquiv_iterate_symm_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (n : ℕ) (x : X) : (T : X → X)^[n] ((T.symm : X → X)^[n] x) = x :=
  Function.RightInverse.iterate T.apply_symm_apply n x

private lemma measurableEquiv_symm_iterate_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (n : ℕ) (x : X) : (T.symm : X → X)^[n] ((T : X → X)^[n] x) = x :=
  Function.LeftInverse.iterate T.symm_apply_apply n x

private lemma measurableEquiv_iterate_image_eq_preimage {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) (n : ℕ) (B : Set X) :
    (T : X → X)^[n] '' B = (T.symm : X → X)^[n] ⁻¹' B := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨(T.symm : X → X)^[n] x, hx, measurableEquiv_iterate_symm_apply T n x⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa only [mem_preimage, measurableEquiv_symm_iterate_apply] using hy

private lemma measurableSet_image_iterate {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℕ)
    {B : Set X} (hB : MeasurableSet B) : MeasurableSet ((T : X → X)^[n] '' B) :=
  (measurableEmbedding_iterate T.measurableEmbedding n).measurableSet_image.mpr hB

private lemma measurePreserving_image_iterate {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X}
    {μ : Measure X} (hT : MeasurePreserving T μ μ) {B : Set X} (hB : MeasurableSet B) (n : ℕ) :
    μ ((T : X → X)^[n] '' B) = μ B := by
  rw [measurableEquiv_iterate_image_eq_preimage,
    ((hT.symm T).iterate n).measure_preimage hB.nullMeasurableSet]

private lemma measure_iterate_image_null {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X}
    {μ : Measure X} (hT : MeasurePreserving T μ μ) {B : Set X} (hB : μ B = 0) (n : ℕ) :
    μ ((T : X → X)^[n] '' B) = 0 := by
  rw [measurableEquiv_iterate_image_eq_preimage]
  exact ((hT.symm T).iterate n).quasiMeasurePreserving.preimage_null hB

private lemma measure_eq_of_subset_of_diff_null {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A B : Set X} (hAB : A ⊆ B) (hdiff : μ (B \ A) = 0) : μ A = μ B := by
  refine le_antisymm (measure_mono hAB) ?_
  calc
    μ B ≤ μ (A ∪ (B \ A)) := measure_mono fun x hxB ↦ by_cases Or.inl fun hxA ↦ Or.inr ⟨hxB, hxA⟩
    _ ≤ μ A + μ (B \ A) := measure_union_le _ _
    _ = μ A := by rw [hdiff, add_zero]

private lemma measure_ne_zero_of_compl_null {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {A : Set X} (hcompl : μ (Set.univ \ A) = 0) : μ A ≠ 0 := by
  intro hA0
  have h1 : (1 : ℝ≥0∞) = 0 := by
    rw [← measure_univ (μ := μ), ← measure_eq_of_subset_of_diff_null (subset_univ A) hcompl, hA0]
  exact one_ne_zero h1

private lemma tsum_measure_inter_eq {X κ : Type*} [MeasurableSpace X] [Countable κ]
    {μ : Measure X} {Q : κ → Set X} (hQ : IsMeasurableModZeroPartition μ Q)
    {B : Set X} (hB : MeasurableSet B) : ∑' k : κ, μ (B ∩ Q k) = μ B := by
  rcases isMeasurableModZeroPartition_iff.mp hQ with ⟨hQm, hQd, hQcov⟩
  have hdisj : Pairwise (AEDisjoint μ on fun k ↦ B ∩ Q k) :=
    fun _ _ hne ↦ (hQd hne).mono inter_subset_right inter_subset_right
  have hsum : μ (⋃ k, (B ∩ Q k)) = ∑' k : κ, μ (B ∩ Q k) :=
    measure_iUnion₀ hdisj fun k ↦ (hB.inter (hQm k)).nullMeasurableSet
  have hdiff : μ (B \ ⋃ k, (B ∩ Q k)) = 0 := by
    refine measure_mono_null ?_ hQcov
    rintro x ⟨hxB, hxU⟩
    refine ⟨trivial, fun hxQ ↦ hxU ?_⟩
    rcases mem_iUnion.mp hxQ with ⟨k, hk⟩
    exact mem_iUnion.mpr ⟨k, hxB, hk⟩
  exact hsum.symm.trans (measure_eq_of_subset_of_diff_null
    (iUnion_subset fun _ ↦ inter_subset_left) hdiff)

private lemma aedisjoint_alpern_bases {X : Type*} [MeasurableSpace X] {T : X → X}
    {μ : Measure X} {N : ℕ} (hN : 1 ≤ N) {B_N B_succ : Set X}
    (hAlp : IsAlpernMultitower T μ N B_N B_succ) : AEDisjoint μ B_N B_succ := by
  have h0 := (isMeasurableModZeroPartition_iff.mp (isAlpernMultitower_iff.mp hAlp).2.2).2.1
    (i := (Sum.inl ⟨0, hN⟩ : Fin N ⊕ Fin (N + 1))) (j := Sum.inr 0) (by simp)
  change AEDisjoint μ (alpernTowerPiece T N B_N B_succ (Sum.inl ⟨0, hN⟩))
    (alpernTowerPiece T N B_N B_succ (Sum.inr 0)) at h0
  simpa [alpernTowerPiece_inl, alpernTowerPiece_inr] using h0

end Helpers

/-! ### 1. Shift-Join Partition -/

section ShiftJoin

variable {X ι : Type*} [MeasurableSpace X]

/-- The `(N + 1)`-fold forward-shift join partition of `P : ι → Set X` under `T : X ≃ᵐ X`:
each word `σ : Fin (N + 1) → ι` indexes `⋂ r : Fin (N + 1), T^[r.1] '' P (σ r)`. -/
@[expose] def shiftJoinPartition (T : X ≃ᵐ X) (N : ℕ) (P : ι → Set X) : (Fin (N + 1) → ι) → Set X :=
  fun σ ↦ ⋂ r : Fin (N + 1), (T : X → X)^[r.1] '' P (σ r)

/-- Definitional unfolding of `MeasureTheory.shiftJoinPartition`. -/
lemma shiftJoinPartition_def (T : X ≃ᵐ X) (N : ℕ) (P : ι → Set X) (σ : Fin (N + 1) → ι) :
    shiftJoinPartition T N P σ = ⋂ r : Fin (N + 1), (T : X → X)^[r.1] '' P (σ r) := rfl

/-- Membership characterization for `MeasureTheory.shiftJoinPartition`. -/
@[simp, grind =] lemma mem_shiftJoinPartition_iff {T : X ≃ᵐ X} {N : ℕ} {P : ι → Set X}
    {σ : Fin (N + 1) → ι} {x : X} :
    x ∈ shiftJoinPartition T N P σ ↔ ∀ r : Fin (N + 1), x ∈ (T : X → X)^[r.1] '' P (σ r) :=
  mem_iInter

/-- Each atom of `shiftJoinPartition T N P` is measurable whenever every `P i` is measurable. -/
lemma measurableSet_shiftJoinPartition (T : X ≃ᵐ X) (N : ℕ) {P : ι → Set X}
    (hP : ∀ i, MeasurableSet (P i)) (σ : Fin (N + 1) → ι) :
    MeasurableSet (shiftJoinPartition T N P σ) :=
  MeasurableSet.iInter fun r ↦ measurableSet_image_iterate T r.1 (hP (σ r))

/-- The forward-shift join `shiftJoinPartition T N P` of a measurable mod-`0` partition under a
measure-preserving measurable automorphism `T : X ≃ᵐ X` is again a measurable mod-`0` partition. -/
theorem isMeasurableModZeroPartition_shiftJoinPartition {T : X ≃ᵐ X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) (N : ℕ) {P : ι → Set X}
    (hP : IsMeasurableModZeroPartition μ P) :
    IsMeasurableModZeroPartition μ (shiftJoinPartition T N P) := by
  rcases isMeasurableModZeroPartition_iff.mp hP with ⟨hPm, hPd, hPcov⟩
  refine isMeasurableModZeroPartition_iff.mpr
    ⟨measurableSet_shiftJoinPartition T N hPm, fun σ₁ σ₂ hne ↦ ?_, ?_⟩
  · have hex : ∃ r : Fin (N + 1), σ₁ r ≠ σ₂ r := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨r, hr⟩ := hex
    have hsub : shiftJoinPartition T N P σ₁ ∩ shiftJoinPartition T N P σ₂ ⊆
        (T : X → X)^[r.1] '' (P (σ₁ r) ∩ P (σ₂ r)) := by
      rintro x ⟨h1, h2⟩
      obtain ⟨y₁, hy₁, rfl⟩ := mem_shiftJoinPartition_iff.mp h1 r
      obtain ⟨y₂, hy₂, hEq⟩ := mem_shiftJoinPartition_iff.mp h2 r
      have hy : y₂ = y₁ := (T.injective.iterate r.1) hEq
      exact ⟨y₁, ⟨hy₁, hy ▸ hy₂⟩, rfl⟩
    exact measure_mono_null hsub (measure_iterate_image_null hT (hPd hr).eq r.1)
  · have hsub : Set.univ \ ⋃ σ : Fin (N + 1) → ι, shiftJoinPartition T N P σ ⊆
        ⋃ r : Fin (N + 1), (T : X → X)^[r.1] '' (Set.univ \ ⋃ i : ι, P i) := by
      rintro x ⟨_, hx⟩
      have hnot : ¬ ∀ r : Fin (N + 1), ∃ i : ι, x ∈ (T : X → X)^[r.1] '' P i := by
        intro hall
        choose σ hσ using hall
        exact hx (mem_iUnion.mpr ⟨σ, mem_shiftJoinPartition_iff.mpr hσ⟩)
      push Not at hnot
      obtain ⟨r, hr⟩ := hnot
      refine mem_iUnion.mpr ⟨r, (T.symm : X → X)^[r.1] x, ⟨trivial, fun hmem ↦ ?_⟩,
        measurableEquiv_iterate_symm_apply T r.1 x⟩
      rcases mem_iUnion.mp hmem with ⟨i, hi⟩
      exact hr i ⟨(T.symm : X → X)^[r.1] x, hi, measurableEquiv_iterate_symm_apply T r.1 x⟩
    exact measure_mono_null hsub <|
      measure_iUnion_null fun r ↦ measure_iterate_image_null hT hPcov r.1

end ShiftJoin

/-! ### 2. Complement Independence Upgrade Lemma -/

section IndependenceUpgrade

variable {X ι : Type*} [MeasurableSpace X] [Finite ι]

private lemma measure_inter_iterate_image_of_indep_shiftJoin
    {T : X ≃ᵐ X} {μ : Measure X} (hT : MeasurePreserving T μ μ) {N : ℕ}
    {B : Set X} (hBm : MeasurableSet B) {P : ι → Set X}
    (hP : IsMeasurableModZeroPartition μ P)
    (hIndep : IsIndepOfPartition μ B (shiftJoinPartition T N P))
    (r : Fin (N + 1)) (i : ι) :
    μ (B ∩ (T : X → X)^[r.1] '' P i) = μ B * μ (P i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rcases isMeasurableModZeroPartition_iff.mp hP with ⟨hPm, hPd, _⟩
  have hQ : IsMeasurableModZeroPartition μ (shiftJoinPartition T N P) :=
    isMeasurableModZeroPartition_shiftJoinPartition hT N hP
  have hTi_m : MeasurableSet ((T : X → X)^[r.1] '' P i) :=
    measurableSet_image_iterate T r.1 (hPm i)
  have hnull_ne : ∀ σ : Fin (N + 1) → ι, σ r ≠ i →
      μ (((T : X → X)^[r.1] '' P i) ∩ shiftJoinPartition T N P σ) = 0 := fun σ hne ↦ by
    have hsub : ((T : X → X)^[r.1] '' P i) ∩ shiftJoinPartition T N P σ ⊆
        (T : X → X)^[r.1] '' (P i ∩ P (σ r)) := by
      rintro x ⟨⟨y₁, hy₁, rfl⟩, hxσ⟩
      obtain ⟨y₂, hy₂, hEq⟩ := mem_shiftJoinPartition_iff.mp hxσ r
      have hy : y₂ = y₁ := (T.injective.iterate r.1) hEq
      exact ⟨y₁, ⟨hy₁, hy ▸ hy₂⟩, rfl⟩
    exact measure_mono_null hsub (measure_iterate_image_null hT (hPd hne.symm).eq r.1)
  have hsub_eq : ∀ σ : Fin (N + 1) → ι, σ r = i →
      shiftJoinPartition T N P σ ⊆ (T : X → X)^[r.1] '' P i := fun σ heq x hx ↦
    heq ▸ mem_shiftJoinPartition_iff.mp hx r
  have hsum1 : μ (B ∩ (T : X → X)^[r.1] '' P i) =
      ∑ σ : Fin (N + 1) → ι,
        if σ r = i then μ B * μ (shiftJoinPartition T N P σ) else 0 := by
    rw [← hQ.sum_measure_inter_eq (hBm.inter hTi_m)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : σ r = i
    · have heq : (B ∩ (T : X → X)^[r.1] '' P i) ∩ shiftJoinPartition T N P σ =
          B ∩ shiftJoinPartition T N P σ := by
        rw [inter_assoc, inter_eq_right.mpr (hsub_eq σ hσ)]
      rw [heq, ite_eq_left_iff.mpr (fun hnot ↦ absurd hσ hnot)]
      exact isIndepOfPartition_iff.mp hIndep σ
    · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hσ)]
      exact measure_mono_null (fun x hx ↦ mem_inter hx.1.2 hx.2) (hnull_ne σ hσ)
  have hsum2 : μ (P i) =
      ∑ σ : Fin (N + 1) → ι, if σ r = i then μ (shiftJoinPartition T N P σ) else 0 := by
    rw [← measurePreserving_image_iterate hT (hPm i) r.1, ← hQ.sum_measure_inter_eq hTi_m]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : σ r = i
    · rw [inter_eq_right.mpr (hsub_eq σ hσ), ite_eq_left_iff.mpr (fun hnot ↦ absurd hσ hnot)]
    · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hσ)]; exact hnull_ne σ hσ
  rw [hsum1, hsum2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  split_ifs <;> simp

/-- **Complement independence upgrade**: if `(B_N, B_succ)` is an Alpern `(N, N + 1)` multitower
(`1 ≤ N`) for a measure-preserving measurable automorphism `T : X ≃ᵐ X` on a probability space
`(X, μ)`, `P` is a finite measurable mod-`0` partition, and the combined base `B_N ∪ B_succ` is
independent of `shiftJoinPartition T N P`, then BOTH `B_N` and `B_succ` are individually
independent of `P`. -/
theorem IsAlpernMultitower.indep_of_union_indep_shiftJoin
    {T : X ≃ᵐ X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {N : ℕ} (hN : 1 ≤ N) {B_N B_succ : Set X}
    (hAlp : IsAlpernMultitower T μ N B_N B_succ)
    {P : ι → Set X} (hP : IsMeasurableModZeroPartition μ P)
    (hIndep : IsIndepOfPartition μ (B_N ∪ B_succ) (shiftJoinPartition T N P)) :
    IsIndepOfPartition μ B_N P ∧ IsIndepOfPartition μ B_succ P := by
  classical
  rcases isAlpernMultitower_iff.mp hAlp with ⟨hBNm, hBSm, hPart⟩
  have hPm : ∀ i, MeasurableSet (P i) := (isMeasurableModZeroPartition_iff.mp hP).1
  let B : Set X := B_N ∪ B_succ
  have hBm : MeasurableSet B := hBNm.union hBSm
  have hdisj_NS : AEDisjoint μ B_N B_succ := aedisjoint_alpern_bases hN hAlp
  have hμB : μ B = μ B_N + μ B_succ := measure_union₀ hBSm.nullMeasurableSet hdisj_NS
  -- Step 1: `B` is independent of `T^[r.1] '' P i` for every `r : Fin (N + 1)` and `i : ι`.
  have hB_indep_shift := measure_inter_iterate_image_of_indep_shiftJoin hT hBm hP hIndep
  -- Step 2: deduce `μ (B_succ ∩ P i) = μ B_succ * μ (P i)` by complement cancellation at level `N`.
  have hB_succ_indep : IsIndepOfPartition μ B_succ P :=
    isIndepOfPartition_iff.mpr fun i ↦ by
      let A : Set X := (T : X → X)^[N] '' P i
      have hAm : MeasurableSet A := measurableSet_image_iterate T N (hPm i)
      have hμA : μ A = μ (P i) := measurePreserving_image_iterate hT (hPm i) N
      have hpart_sum := hPart.sum_measure_inter_eq hAm
      rw [Fintype.sum_sum_type, Fin.sum_univ_castSucc] at hpart_sum
      simp only [alpernTowerPiece_inl, alpernTowerPiece_inr, Fin.val_castSucc,
        Fin.val_last] at hpart_sum
      have hcomb : (∑ j : Fin N, μ (A ∩ (T : X → X)^[j.1] '' B_N)) +
            (∑ j : Fin N, μ (A ∩ (T : X → X)^[j.1] '' B_succ)) =
          (N : ℝ≥0∞) * (μ B * μ (P i)) := by
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ j : Fin N,
            μ (A ∩ (T : X → X)^[j.1] '' B_N) + μ (A ∩ (T : X → X)^[j.1] '' B_succ) =
              μ B * μ (P i) := fun j ↦ by
          have hd_j : AEDisjoint μ ((T : X → X)^[j.1] '' B_N) ((T : X → X)^[j.1] '' B_succ) := by
            have h0 := (isMeasurableModZeroPartition_iff.mp hPart).2.1
              (i := (Sum.inl j : Fin N ⊕ Fin (N + 1))) (j := Sum.inr j.castSucc) (by simp)
            change AEDisjoint μ (alpernTowerPiece T N B_N B_succ (Sum.inl j))
              (alpernTowerPiece T N B_N B_succ (Sum.inr j.castSucc)) at h0
            simpa [alpernTowerPiece_inl, alpernTowerPiece_inr] using h0
          have hunion : μ (A ∩ (T : X → X)^[j.1] '' B_N) + μ (A ∩ (T : X → X)^[j.1] '' B_succ) =
              μ (A ∩ (T : X → X)^[j.1] '' B) := by
            have hBSj : NullMeasurableSet (A ∩ (T : X → X)^[j.1] '' B_succ) μ :=
              (hAm.inter (measurableSet_image_iterate T j.1 hBSm)).nullMeasurableSet
            rw [← measure_union₀ hBSj (hd_j.mono inter_subset_right inter_subset_right),
              ← inter_union_distrib_left, ← Set.image_union]
          rw [hunion]
          have hpull : A ∩ (T : X → X)^[j.1] '' B =
              (T : X → X)^[j.1] '' (B ∩ (T : X → X)^[N - j.1] '' P i) := by
            have hAeq : A = (T : X → X)^[j.1] '' ((T : X → X)^[N - j.1] '' P i) := by
              rw [← Set.image_comp, ← Function.iterate_add, Nat.add_sub_of_le j.2.le]
            rw [hAeq, ← Set.image_inter (T.injective.iterate j.1), inter_comm]
          rw [hpull, measurePreserving_image_iterate hT
            (hBm.inter (measurableSet_image_iterate T (N - j.1) (hPm i))) j.1]
          exact hB_indep_shift ⟨N - j.1, by omega⟩ i
        simp [hterm]
      have htop : μ (A ∩ (T : X → X)^[N] '' B_succ) = μ (B_succ ∩ P i) := by
        rw [show A ∩ (T : X → X)^[N] '' B_succ = (T : X → X)^[N] '' (B_succ ∩ P i) by
          rw [Set.image_inter (T.injective.iterate N), inter_comm]]
        exact measurePreserving_image_iterate hT (hBSm.inter (hPm i)) N
      have heq1 : (N : ℝ≥0∞) * (μ B * μ (P i)) + μ (B_succ ∩ P i) = μ (P i) := by
        calc
          (N : ℝ≥0∞) * (μ B * μ (P i)) + μ (B_succ ∩ P i)
              = ((∑ j : Fin N, μ (A ∩ (T : X → X)^[j.1] '' B_N)) +
                  (∑ j : Fin N, μ (A ∩ (T : X → X)^[j.1] '' B_succ))) +
                μ (A ∩ (T : X → X)^[N] '' B_succ) := by rw [hcomb, htop]
          _ = (∑ j : Fin N, μ (A ∩ (T : X → X)^[j.1] '' B_N)) +
                ((∑ j : Fin N, μ (A ∩ (T : X → X)^[j.1] '' B_succ)) +
                  μ (A ∩ (T : X → X)^[N] '' B_succ)) := add_assoc _ _ _
          _ = μ A := hpart_sum
          _ = μ (P i) := hμA
      have hmass : (N : ℝ≥0∞) * μ B + μ B_succ = 1 := by
        have hm := hAlp.measure_eq hT
        rw [measure_univ] at hm
        rw [hμB, mul_add, add_assoc, ← hm]
        congr 1
        push_cast
        ring
      have heq2 : (N : ℝ≥0∞) * (μ B * μ (P i)) + μ B_succ * μ (P i) = μ (P i) := by
        calc
          (N : ℝ≥0∞) * (μ B * μ (P i)) + μ B_succ * μ (P i)
              = ((N : ℝ≥0∞) * μ B + μ B_succ) * μ (P i) := by ring
          _ = 1 * μ (P i) := by rw [hmass]
          _ = μ (P i) := one_mul _
      have hfin : (N : ℝ≥0∞) * (μ B * μ (P i)) ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top N)
          (ENNReal.mul_ne_top (measure_ne_top μ B) (measure_ne_top μ (P i)))
      exact (ENNReal.add_right_inj hfin).mp (heq1.trans heq2.symm)
  -- Step 3: subtract `B_succ` from `B = B_N ∪ B_succ` using `r = 0`.
  refine ⟨isIndepOfPartition_iff.mpr fun i ↦ ?_, hB_succ_indep⟩
  have h0 : μ (B ∩ P i) = μ B * μ (P i) := by
    simpa using hB_indep_shift ⟨0, Nat.succ_pos N⟩ i
  have hsplit : μ (B_N ∩ P i) + μ (B_succ ∩ P i) = μ B_N * μ (P i) + μ B_succ * μ (P i) := by
    rw [← measure_union₀ (hBSm.inter (hPm i)).nullMeasurableSet
      (hdisj_NS.mono inter_subset_left inter_subset_left), ← union_inter_distrib_right,
      h0, hμB, add_mul]
  rw [isIndepOfPartition_iff.mp hB_succ_indep i] at hsplit
  have hfin : μ B_succ * μ (P i) ≠ ∞ :=
    ENNReal.mul_ne_top (measure_ne_top μ B_succ) (measure_ne_top μ (P i))
  exact (ENNReal.add_left_inj hfin).mp hsplit

end IndependenceUpgrade

/-! ### 3. Kakutani-Tower Realization of Color-Balanced Alpern Flows -/

section KakutaniRealization

variable {X : Type*} [MeasurableSpace X]

private lemma alpern_base_measures_of_union_eq {T : X ≃ᵐ X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) {N : ℕ} (hN : 1 ≤ N)
    {c : ℝ} (hc_pos : 0 < c) {B_N B_succ : Set X}
    (hAlp : IsAlpernMultitower T μ N B_N B_succ) (hμU : μ (B_N ∪ B_succ) = ENNReal.ofReal c) :
    μ B_N = ENNReal.ofReal (((N : ℝ) + 1) * c - 1) ∧
      μ B_succ = ENNReal.ofReal (1 - (N : ℝ) * c) := by
  have hBS_m : MeasurableSet B_succ := (isAlpernMultitower_iff.mp hAlp).2.1
  have hdisj_NS : AEDisjoint μ B_N B_succ := aedisjoint_alpern_bases hN hAlp
  have hsum_real : (μ B_N).toReal + (μ B_succ).toReal = c := by
    have hadd : μ B_N + μ B_succ = ENNReal.ofReal c :=
      (measure_union₀ hBS_m.nullMeasurableSet hdisj_NS).symm.trans hμU
    have htr := congrArg ENNReal.toReal hadd
    rwa [ENNReal.toReal_add (measure_ne_top μ B_N) (measure_ne_top μ B_succ),
      ENNReal.toReal_ofReal hc_pos.le] at htr
  have hmass_real : (N : ℝ) * (μ B_N).toReal + ((N : ℝ) + 1) * (μ B_succ).toReal = 1 := by
    have hm := hAlp.measure_eq hT
    rw [measure_univ] at hm
    have htr := congrArg ENNReal.toReal hm
    rw [ENNReal.toReal_add
          (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (measure_ne_top μ B_N))
          (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (N + 1)) (measure_ne_top μ B_succ)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_one] at htr
    simpa only [Nat.cast_add, Nat.cast_one] using htr
  refine ⟨?_, ?_⟩
  · have htr : (μ B_N).toReal = ((N : ℝ) + 1) * c - 1 := by
      calc (μ B_N).toReal
          = ((N : ℝ) + 1) * ((μ B_N).toReal + (μ B_succ).toReal) -
              ((N : ℝ) * (μ B_N).toReal + ((N : ℝ) + 1) * (μ B_succ).toReal) := by ring
        _ = ((N : ℝ) + 1) * c - 1 := by rw [hsum_real, hmass_real]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ B_N), htr]
  · have htr : (μ B_succ).toReal = 1 - (N : ℝ) * c := by
      calc (μ B_succ).toReal
          = ((N : ℝ) * (μ B_N).toReal + ((N : ℝ) + 1) * (μ B_succ).toReal) -
              (N : ℝ) * ((μ B_N).toReal + (μ B_succ).toReal) := by ring
        _ = 1 - (N : ℝ) * c := by rw [hmass_real, hsum_real]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ B_succ), htr]

/-- **Kakutani-tower realization of color-balanced Alpern flows**: on an atomless probability space
with a measure-preserving measurable automorphism `T : X ≃ᵐ X`, given `1 ≤ N`,
`1 / (N + 1) < c < 1 / N`, a countable measurable mod-`0` partition `Q : κ → Set X` supported on a
finite color set `colors : Finset κ`, and an exhaustive Kakutani tower base `S` whose return orbits
visit every `Q k` (`k ∈ colors`) strictly more than `Dynamics.alpernFlowThreshold N c` times, there
exists an Alpern `(N, N + 1)` multitower `(B_N, B_succ)` whose combined base `B_N ∪ B_succ` is
independent of `Q` with `μ (B_N ∪ B_succ) = ENNReal.ofReal c`,
`μ B_N = ENNReal.ofReal (((N : ℝ) + 1) * c - 1)`, and `μ B_succ = ENNReal.ofReal (1 - N * c)`. -/
theorem exists_alpernMultitower_union_indep_of_kakutani {κ : Type*} [Countable κ]
    {T : X ≃ᵐ X} {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    (hT : MeasurePreserving T μ μ) {N : ℕ} (hN : 1 ≤ N)
    {c : ℝ} (hc_lo : 1 / ((N + 1 : ℕ) : ℝ) < c) (hc_hi : c < 1 / (N : ℝ))
    {Q : κ → Set X} (hQ : IsMeasurableModZeroPartition μ Q)
    (colors : Finset κ) (hcolors : ∀ k ∉ colors, μ (Q k) = 0)
    {S : Set X} (hS : IsExhaustiveSet T μ S)
    (hvisit : ∀ l : ℕ, ∀ x ∈ returnTimeSlice T S l, ∀ k ∈ colors,
      Dynamics.alpernFlowThreshold N c < ({r : ℕ | r < l ∧ (T : X → X)^[r] x ∈ Q k}).ncard) :
    ∃ B_N B_succ : Set X,
      IsAlpernMultitower T μ N B_N B_succ ∧
      IsIndepOfPartition μ (B_N ∪ B_succ) Q ∧
      μ (B_N ∪ B_succ) = ENNReal.ofReal c ∧
      μ B_N = ENNReal.ofReal (((N : ℝ) + 1) * c - 1) ∧
      μ B_succ = ENNReal.ofReal (1 - (N : ℝ) * c) := by
  classical
  rcases isMeasurableModZeroPartition_iff.mp hQ with ⟨hQm, hQd, hQcov⟩
  have hSm : MeasurableSet S := (isExhaustiveSet_iff.mp hS).1
  have hc_pos : 0 < c := lt_trans (div_pos one_pos (Nat.cast_pos.mpr (Nat.succ_pos N))) hc_lo
  -- Step 1: build a `T`-saturated measurable null set removing uncovered points, overlaps, and
  -- zero-measure colors.
  let Bad₀ : Set X :=
    (Set.univ \ ⋃ k : κ, Q k) ∪
      (⋃ k₁ : κ, ⋃ k₂ : κ, ⋃ (_ : k₁ ≠ k₂), Q k₁ ∩ Q k₂) ∪
      (⋃ k : κ, ⋃ (_ : k ∉ colors), Q k)
  have hBad₀_m : MeasurableSet Bad₀ :=
    ((MeasurableSet.univ.diff (MeasurableSet.iUnion hQm)).union
      (MeasurableSet.iUnion fun k₁ ↦ MeasurableSet.iUnion fun k₂ ↦
        MeasurableSet.iUnion fun _ ↦ (hQm k₁).inter (hQm k₂))).union
      (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hQm k)
  have hBad₀_null : μ Bad₀ = 0 :=
    measure_union_null
      (measure_union_null hQcov <|
        measure_iUnion_null fun _ ↦ measure_iUnion_null fun _ ↦
          measure_iUnion_null fun hne ↦ (hQd hne).eq)
      (measure_iUnion_null fun k ↦ measure_iUnion_null fun hk ↦ hcolors k hk)
  let Bad : Set X := orbitSaturation T Bad₀
  have hBad_m : MeasurableSet Bad := measurableSet_orbitSaturation T hBad₀_m
  have hBad_null : μ Bad = 0 := by
    change μ (orbitSaturation T Bad₀) = 0
    rw [orbitSaturation_def]
    exact measure_union_null
      (measure_iUnion_null fun n ↦ measure_iterate_image_null hT hBad₀_null n)
      (measure_iUnion_null fun n ↦ measure_iterate_image_null (hT.symm T) hBad₀_null n)
  have hnotBad₀_of_notBad : ∀ {x : X}, x ∉ Bad → ∀ n : ℕ, (T : X → X)^[n] x ∉ Bad₀ :=
    fun hx n hmem ↦ hx (mem_orbitSaturation_iff.mpr (Or.inl ⟨n, hmem⟩))
  have huniq_color : ∀ {y : X}, y ∉ Bad₀ → ∃! k : κ, k ∈ colors ∧ y ∈ Q k := fun {y} hy ↦ by
    have hcov_y : y ∈ ⋃ k : κ, Q k := by_contra fun hnot ↦ hy (Or.inl (Or.inl ⟨trivial, hnot⟩))
    obtain ⟨k, hk⟩ := mem_iUnion.mp hcov_y
    have hkc : k ∈ colors := by_contra fun hnot ↦
      hy (Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hnot, hk⟩⟩))
    refine ⟨k, ⟨hkc, hk⟩, fun k' ⟨_, hk'⟩ ↦ by_contra fun hne ↦ ?_⟩
    exact hy (Or.inl (Or.inr
      (mem_iUnion.mpr ⟨k', mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hne, hk', hk⟩⟩⟩)))
  have hcolors_ne : colors.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact measure_ne_zero_of_compl_null hQcov
      (measure_iUnion_null fun k ↦ hcolors k (by simp [hemp]))
  obtain ⟨k₀, _⟩ := hcolors_ne
  -- Step 2: remove `Bad` from each Kakutani return slice and refine by finite color words.
  let G : ℕ → Set X := fun l ↦ returnTimeSlice T S l \ Bad
  have hG_m : ∀ l, MeasurableSet (G l) := fun l ↦
    (measurableSet_returnTimeSlice T.measurable hSm l).diff hBad_m
  have hG_cov : μ (Set.univ \ ⋃ p : Σ l : ℕ, Fin l, (T : X → X)^[p.2.1] '' G p.1) = 0 := by
    refine measure_mono_null ?_
      (measure_union_null (hT.measure_compl_iUnion_kakutaniTower_eq_zero hS) hBad_null)
    rintro x ⟨_, hx⟩
    by_cases hmem : x ∈ ⋃ p : Σ l : ℕ, Fin l, (T : X → X)^[p.2.1] '' returnTimeSlice T S p.1
    · right
      rcases mem_iUnion.mp hmem with ⟨⟨l, j⟩, y, hyS, rfl⟩
      have hyBad : y ∈ Bad := by_contra fun hyNot ↦
        hx (mem_iUnion.mpr ⟨⟨l, j⟩, y, ⟨hyS, hyNot⟩, rfl⟩)
      have hiter : ∀ n : ℕ, ∀ z ∈ Bad, (T : X → X)^[n] z ∈ Bad := fun n ↦
        Nat.rec (fun _ h ↦ h) (fun _ ih z hz ↦ by
          rw [iterate_succ_apply']
          have himg : T ((T : X → X)^[_] z) ∈ T '' Bad := ⟨_, ih z hz, rfl⟩
          rwa [image_orbitSaturation] at himg) n
      exact hiter j.1 y hyBad
    · exact Or.inl ⟨trivial, hmem⟩
  let Color := {k : κ // k ∈ colors}
  let piece : ∀ l : ℕ, (Fin l → Color) → Set X := fun l w ↦
    G l ∩ ⋂ j : Fin l, (T : X → X)^[j.1] ⁻¹' Q (w j).1
  have hpiece_m : ∀ l w, MeasurableSet (piece l w) := fun l w ↦
    (hG_m l).inter (MeasurableSet.iInter fun j ↦ (T.measurable.iterate j.1) (hQm (w j).1))
  have hpiece_mem_Q : ∀ {l w x}, x ∈ piece l w → ∀ (j : Fin l) (k : κ),
      (T : X → X)^[j.1] x ∈ Q k ↔ (w j).1 = k := fun {l w x} hx j k ↦ by
    refine ⟨fun hk ↦ ?_, fun hEq ↦ hEq ▸ mem_iInter.mp hx.2 j⟩
    have hnb : (T : X → X)^[j.1] x ∉ Bad₀ := hnotBad₀_of_notBad hx.1.2 j.1
    have hkc : k ∈ colors := by_contra fun hnot ↦
      hnb (Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hnot, hk⟩⟩))
    obtain ⟨_, _, huniq⟩ := huniq_color hnb
    exact (huniq (w j).1 ⟨(w j).2, mem_iInter.mp hx.2 j⟩).trans (huniq k ⟨hkc, hk⟩).symm
  have hpiece_disj : ∀ l, Pairwise (Disjoint on piece l) := fun l w₁ w₂ hne ↦
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne <| funext fun j ↦ Subtype.ext <|
      (hpiece_mem_Q hx₁ j (w₂ j).1).mp (mem_iInter.mp hx₂.2 j)
  have hpiece_union : ∀ l, (⋃ w : Fin l → Color, piece l w) = G l := fun l ↦
    Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun x hx ↦ by
      have hex : ∀ j : Fin l, ∃ c : Color, (T : X → X)^[j.1] x ∈ Q c.1 := fun j ↦ by
        obtain ⟨k, ⟨hkc, hkQ⟩, _⟩ := huniq_color (hnotBad₀_of_notBad hx.2 j.1)
        exact ⟨⟨k, hkc⟩, hkQ⟩
      choose w hw using hex
      exact mem_iUnion.mpr ⟨w, hx, mem_iInter.mpr hw⟩
  -- Step 3: apply `DiscreteFlow` and Sierpiński splitting on every nonempty word piece.
  let U := Σ l : ℕ, {w : Fin l → Color // (piece l w).Nonempty}
  have hU_cnt : Countable U := inferInstance
  let wNat : U → ℕ → κ := fun u j ↦ if hj : j < u.1 then (u.2.1 ⟨j, hj⟩).1 else k₀
  have hsplit_u : ∀ u : U,
      ∃ (R : ℕ) (wt : Fin R → ℝ) (JN JS : Fin R → Finset ℕ) (A : Fin R → Set X),
        (∀ r, 0 ≤ wt r) ∧ (∑ r, wt r = 1) ∧
        (∀ r, Dynamics.IsAlpernWordTiling N u.1 (JN r) (JS r)) ∧
        (∀ k ∈ colors,
          ∑ r, wt r * ((((JN r ∪ JS r).filter (fun j ↦ wNat u j = k)).card : ℕ) : ℝ) =
            c * ((((Finset.range u.1).filter (fun j ↦ wNat u j = k)).card : ℕ) : ℝ)) ∧
        (∀ r, MeasurableSet (A r)) ∧ Pairwise (Disjoint on A) ∧
        (⋃ r, A r) = piece u.1 u.2.1 ∧
        ∀ r, μ (A r) = ENNReal.ofReal (wt r) * μ (piece u.1 u.2.1) := by
    rintro ⟨l, w, ⟨x₀, hx₀⟩⟩
    have hw_mem : ∀ j < l, wNat ⟨l, w, ⟨x₀, hx₀⟩⟩ j ∈ colors := fun j hj ↦ by
      simp only [wNat, hj, ↓reduceDIte]; exact (w ⟨j, hj⟩).2
    have hw_count : ∀ k ∈ colors,
        Dynamics.alpernFlowThreshold N c <
          ((Finset.range l).filter (fun j ↦ wNat ⟨l, w, ⟨x₀, hx₀⟩⟩ j = k)).card := fun k hk ↦ by
      have hset : {r : ℕ | r < l ∧ (T : X → X)^[r] x₀ ∈ Q k} =
          (((Finset.range l).filter
            (fun j ↦ wNat ⟨l, w, ⟨x₀, hx₀⟩⟩ j = k) : Finset ℕ) : Set ℕ) := by
        ext r
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        refine and_congr_right fun hr ↦ ?_
        simp only [wNat, hr, ↓reduceDIte]
        exact hpiece_mem_Q hx₀ ⟨r, hr⟩ k
      have hv := hvisit l x₀ hx₀.1.1 k hk
      rwa [hset, Set.ncard_coe_finset] at hv
    obtain ⟨R, wt, JN, JS, hwt_nonneg, hwt_sum, htil, hbal⟩ :=
      Dynamics.exists_convex_comb_isAlpernWordTiling_color_balanced hN hc_lo hc_hi
        (wNat ⟨l, w, ⟨x₀, hx₀⟩⟩) colors hw_mem hw_count
    have hR_ne : (Finset.univ : Finset (Fin R)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hwt_sum
    have hsum_t : ∑ r ∈ (Finset.univ : Finset (Fin R)),
        ENNReal.ofReal (wt r) * μ (piece l w) = μ (piece l w) := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hwt_nonneg r,
        hwt_sum, ENNReal.ofReal_one, one_mul]
    obtain ⟨A, hAm, hAdisj, hAunion, hAmeas⟩ :=
      IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq (hpiece_m l w) (measure_lt_top μ _)
        hR_ne hsum_t
    refine ⟨R, wt, JN, JS, A, hwt_nonneg, hwt_sum, htil, hbal,
      fun r ↦ hAm r (Finset.mem_univ r),
      fun r₁ r₂ hne ↦ hAdisj (Finset.mem_univ r₁) (Finset.mem_univ r₂) hne,
      by simpa using hAunion, fun r ↦ hAmeas r (Finset.mem_univ r)⟩
  choose R wt JN JS A hwt_nonneg _ htil hbal hAm hAdisj hAunion hAmeas using hsplit_u
  have hA_sub : ∀ u r, A u r ⊆ piece u.1 u.2.1 := fun u r ↦ by
    rw [← hAunion u]; exact subset_iUnion (A u) r
  -- Fundamental cell disjointness across `(u, r, k)` with `k < u.1`.
  have hpiece_cell_disj : ∀ {u₁ u₂ : U} {k₁ k₂ : ℕ}, k₁ < u₁.1 → k₂ < u₂.1 →
      (u₁ ≠ u₂ ∨ k₁ ≠ k₂) →
      Disjoint ((T : X → X)^[k₁] '' piece u₁.1 u₁.2.1)
        ((T : X → X)^[k₂] '' piece u₂.1 u₂.2.1) := by
    intro u₁ u₂ k₁ k₂ hk₁ hk₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    by_cases hlk : (⟨u₁.1, ⟨k₁, hk₁⟩⟩ : Σ l : ℕ, Fin l) = ⟨u₂.1, ⟨k₂, hk₂⟩⟩
    · cases u₁ with
      | mk l₁ w₁ =>
        cases u₂ with
        | mk l₂ w₂ =>
          have hl : l₁ = l₂ := congrArg Sigma.fst hlk
          subst hl
          have hk : k₁ = k₂ := by
            have h2 := congrArg (fun p : Σ l : ℕ, Fin l ↦ p.2.1) hlk
            simpa using h2
          subst hk
          have hx : x₂ = x₁ := (T.injective.iterate k₁) hEq
          have hw : w₁.1 = w₂.1 := by_contra fun hwne ↦
            Set.disjoint_left.mp (hpiece_disj l₁ hwne) hx₁ (hx ▸ hx₂)
          exact hne.elim (fun h ↦ h (by congr 1; exact Subtype.ext hw)) fun h ↦ h rfl
    · exact Set.disjoint_left.mp (pairwise_disjoint_kakutaniTower T.injective S hlk)
        ⟨x₁, hx₁.1.1, rfl⟩ ⟨x₂, hx₂.1.1, hEq⟩
  have hcell_disj : ∀ {u₁ u₂ : U} {r₁ : Fin (R u₁)} {r₂ : Fin (R u₂)} {k₁ k₂ : ℕ},
      k₁ < u₁.1 → k₂ < u₂.1 → (u₁ ≠ u₂ ∨ k₁ ≠ k₂ ∨ (∃ h : u₁ = u₂, h ▸ r₁ ≠ r₂)) →
      Disjoint ((T : X → X)^[k₁] '' A u₁ r₁) ((T : X → X)^[k₂] '' A u₂ r₂) := by
    intro u₁ u₂ r₁ r₂ k₁ k₂ hk₁ hk₂ hne
    rcases hne with hu | hk | ⟨rfl, hr⟩
    · exact (hpiece_cell_disj hk₁ hk₂ (Or.inl hu)).mono
        (Set.image_mono (hA_sub u₁ r₁)) (Set.image_mono (hA_sub u₂ r₂))
    · exact (hpiece_cell_disj hk₁ hk₂ (Or.inr hk)).mono
        (Set.image_mono (hA_sub u₁ r₁)) (Set.image_mono (hA_sub u₂ r₂))
    · by_cases hkeq : k₁ = k₂
      · subst hkeq
        exact Set.disjoint_image_of_injective (T.injective.iterate k₁) (hAdisj u₁ hr)
      · exact (hpiece_cell_disj (u₁ := u₁) (u₂ := u₁) hk₁ hk₂ (Or.inr hkeq)).mono
          (Set.image_mono (hA_sub u₁ r₁)) (Set.image_mono (hA_sub u₁ r₂))
  -- Step 4: define `B_N` and `B_succ` and prove `IsAlpernMultitower`.
  let B_N : Set X := ⋃ u : U, ⋃ r : Fin (R u), ⋃ j ∈ JN u r, (T : X → X)^[j] '' A u r
  let B_succ : Set X := ⋃ u : U, ⋃ r : Fin (R u), ⋃ j ∈ JS u r, (T : X → X)^[j] '' A u r
  have hBN_m : MeasurableSet B_N :=
    MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun r ↦
      Finset.measurableSet_biUnion (JN u r) fun j _ ↦ measurableSet_image_iterate T j (hAm u r)
  have hBS_m : MeasurableSet B_succ :=
    MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun r ↦
      Finset.measurableSet_biUnion (JS u r) fun j _ ↦ measurableSet_image_iterate T j (hAm u r)
  have himg_BN : ∀ m : Fin N, (T : X → X)^[m.1] '' B_N =
      ⋃ u : U, ⋃ r : Fin (R u), ⋃ j ∈ JN u r, (T : X → X)^[j + m.1] '' A u r := fun m ↦ by
    simp only [B_N, Set.image_iUnion, ← Set.image_comp, ← Function.iterate_add, add_comm m.1]
  have himg_BS : ∀ m : Fin (N + 1), (T : X → X)^[m.1] '' B_succ =
      ⋃ u : U, ⋃ r : Fin (R u), ⋃ j ∈ JS u r, (T : X → X)^[j + m.1] '' A u r := fun m ↦ by
    simp only [B_succ, Set.image_iUnion, ← Set.image_comp, ← Function.iterate_add, add_comm m.1]
  have hAlp : IsAlpernMultitower T μ N B_N B_succ := by
    refine isAlpernMultitower_iff.mpr ⟨hBN_m, hBS_m, isMeasurableModZeroPartition_iff.mpr
      ⟨fun a ↦ ?_, fun a₁ a₂ hne ↦ ?_, ?_⟩⟩
    · rcases a with m | m
      · rw [alpernTowerPiece_inl]; exact measurableSet_image_iterate T m.1 hBN_m
      · rw [alpernTowerPiece_inr]; exact measurableSet_image_iterate T m.1 hBS_m
    · refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_)
      have hextract : ∀ (a : Fin N ⊕ Fin (N + 1)), y ∈ alpernTowerPiece T N B_N B_succ a →
          ∃ (u : U) (r : Fin (R u)) (j k : ℕ), k < u.1 ∧ y ∈ (T : X → X)^[k] '' A u r ∧
            match a with
            | Sum.inl m => j ∈ JN u r ∧ k = j + m.1 ∧ j ≤ k ∧ k < j + N
            | Sum.inr m => j ∈ JS u r ∧ k = j + m.1 ∧ j ≤ k ∧ k < j + (N + 1) := by
        rintro (m | m) hy
        · rw [alpernTowerPiece_inl, himg_BN m] at hy
          rcases mem_iUnion.mp hy with ⟨u, hu⟩
          rcases mem_iUnion.mp hu with ⟨r, hr⟩
          rcases mem_iUnion₂.mp hr with ⟨j, hj, hyj⟩
          have hjN : j + N ≤ u.1 :=
            ((Dynamics.isAlpernWordTiling_iff _ _ _ _).mp (htil u r)).2.1 j hj
          exact ⟨u, r, j, j + m.1, by omega, hyj, hj, rfl, by omega, by omega⟩
        · rw [alpernTowerPiece_inr, himg_BS m] at hy
          rcases mem_iUnion.mp hy with ⟨u, hu⟩
          rcases mem_iUnion.mp hu with ⟨r, hr⟩
          rcases mem_iUnion₂.mp hr with ⟨j, hj, hyj⟩
          have hjS : j + (N + 1) ≤ u.1 :=
            (Dynamics.isAlpernWordTiling_iff _ _ _ _).mp (htil u r) |>.2.2.1 j hj
          exact ⟨u, r, j, j + m.1, by omega, hyj, hj, rfl, by omega, by omega⟩
      obtain ⟨u₁, r₁, j₁, k₁, hk₁, hyk₁, ha₁⟩ := hextract a₁ hy₁
      obtain ⟨u₂, r₂, j₂, k₂, hk₂, hyk₂, ha₂⟩ := hextract a₂ hy₂
      have hu_eq : u₁ = u₂ := by_contra fun hu ↦
        Set.disjoint_left.mp (hcell_disj hk₁ hk₂ (Or.inl hu)) hyk₁ hyk₂
      subst hu_eq
      have hk_eq : k₁ = k₂ := by_contra fun hk ↦
        Set.disjoint_left.mp (hcell_disj hk₁ hk₂ (Or.inr (Or.inl hk))) hyk₁ hyk₂
      subst hk_eq
      have hr_eq : r₁ = r₂ := by_contra fun hr ↦
        Set.disjoint_left.mp (hcell_disj hk₁ hk₂ (Or.inr (Or.inr ⟨rfl, hr⟩))) hyk₁ hyk₂
      subst hr_eq
      rcases (Dynamics.isAlpernWordTiling_iff _ _ _ _).mp (htil u₁ r₁) with ⟨hJdisj, _, _, hcov⟩
      obtain ⟨_, _, huniq⟩ := hcov k₁ hk₁
      rcases a₁ with m₁ | m₁ <;> rcases a₂ with m₂ | m₂
      · have hj_eq : j₁ = j₂ :=
          (huniq j₁ (Or.inl ⟨ha₁.1, ha₁.2.2⟩)).trans (huniq j₂ (Or.inl ⟨ha₂.1, ha₂.2.2⟩)).symm
        exact hne (congrArg Sum.inl (Fin.ext (by omega)))
      · have hj_eq : j₁ = j₂ :=
          (huniq j₁ (Or.inl ⟨ha₁.1, ha₁.2.2⟩)).trans (huniq j₂ (Or.inr ⟨ha₂.1, ha₂.2.2⟩)).symm
        exact Finset.disjoint_left.mp hJdisj ha₁.1 (hj_eq ▸ ha₂.1)
      · have hj_eq : j₁ = j₂ :=
          (huniq j₁ (Or.inr ⟨ha₁.1, ha₁.2.2⟩)).trans (huniq j₂ (Or.inl ⟨ha₂.1, ha₂.2.2⟩)).symm
        exact Finset.disjoint_left.mp hJdisj ha₂.1 (hj_eq ▸ ha₁.1)
      · have hj_eq : j₁ = j₂ :=
          (huniq j₁ (Or.inr ⟨ha₁.1, ha₁.2.2⟩)).trans (huniq j₂ (Or.inr ⟨ha₂.1, ha₂.2.2⟩)).symm
        exact hne (congrArg Sum.inr (Fin.ext (by omega)))
    · refine measure_mono_null ?_ hG_cov
      rintro y ⟨_, hy⟩
      refine ⟨trivial, fun hGmem ↦ hy ?_⟩
      rcases mem_iUnion.mp hGmem with ⟨⟨l, k⟩, x, hxG, rfl⟩
      rw [← hpiece_union l] at hxG
      rcases mem_iUnion.mp hxG with ⟨w, hxw⟩
      let u : U := ⟨l, w, ⟨x, hxw⟩⟩
      have hxA : x ∈ ⋃ r : Fin (R u), A u r := (hAunion u).symm ▸ hxw
      rcases mem_iUnion.mp hxA with ⟨r, hxr⟩
      obtain ⟨j, (⟨hj, hle, hlt⟩ | ⟨hj, hle, hlt⟩), _⟩ :=
        ((Dynamics.isAlpernWordTiling_iff _ _ _ _).mp (htil u r)).2.2.2 k.1 k.2
      · refine mem_iUnion.mpr ⟨Sum.inl ⟨k.1 - j, by omega⟩, ?_⟩
        rw [alpernTowerPiece_inl, himg_BN]
        refine mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨r, mem_iUnion₂.mpr ⟨j, hj, ?_⟩⟩⟩
        exact ⟨x, hxr, by rw [show j + (k.1 - j) = k.1 by omega]⟩
      · refine mem_iUnion.mpr ⟨Sum.inr ⟨k.1 - j, by omega⟩, ?_⟩
        rw [alpernTowerPiece_inr, himg_BS]
        refine mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨r, mem_iUnion₂.mpr ⟨j, hj, ?_⟩⟩⟩
        exact ⟨x, hxr, by rw [show j + (k.1 - j) = k.1 by omega]⟩
  -- Step 5: compute `μ ((B_N ∪ B_succ) ∩ Q k) = ENNReal.ofReal c * μ (Q k)` for all `k : κ`.
  have hmeas_cells : ∀ F : (u : U) → Fin (R u) → Finset ℕ,
      (∀ u r, F u r ⊆ Finset.range u.1) →
      μ (⋃ u : U, ⋃ r : Fin (R u), ⋃ j ∈ F u r, (T : X → X)^[j] '' A u r) =
        ∑' u : U, ∑ r : Fin (R u), ((F u r).card : ℝ≥0∞) * μ (A u r) := fun F hF ↦ by
    have hdisj_u : Pairwise (Disjoint on fun u : U ↦
        ⋃ r : Fin (R u), ⋃ j ∈ F u r, (T : X → X)^[j] '' A u r) := fun u₁ u₂ hu ↦
      Set.disjoint_iUnion_left.mpr fun r₁ ↦ Set.disjoint_iUnion₂_left.mpr fun j₁ hj₁ ↦
        Set.disjoint_iUnion_right.mpr fun r₂ ↦ Set.disjoint_iUnion₂_right.mpr fun j₂ hj₂ ↦
          hcell_disj (Finset.mem_range.mp (hF u₁ r₁ hj₁)) (Finset.mem_range.mp (hF u₂ r₂ hj₂))
            (Or.inl hu)
    have hm_u : ∀ u : U, MeasurableSet
        (⋃ r : Fin (R u), ⋃ j ∈ F u r, (T : X → X)^[j] '' A u r) := fun u ↦
      MeasurableSet.iUnion fun r ↦ Finset.measurableSet_biUnion (F u r) fun j _ ↦
        measurableSet_image_iterate T j (hAm u r)
    rw [measure_iUnion hdisj_u hm_u]
    refine tsum_congr fun u ↦ ?_
    have hdisj_r : Pairwise (Disjoint on fun r : Fin (R u) ↦
        ⋃ j ∈ F u r, (T : X → X)^[j] '' A u r) := fun r₁ r₂ hr ↦
      Set.disjoint_iUnion₂_left.mpr fun j₁ hj₁ ↦ Set.disjoint_iUnion₂_right.mpr fun j₂ hj₂ ↦
        by_cases (fun hjeq : j₁ = j₂ ↦ hjeq ▸ hcell_disj (Finset.mem_range.mp (hF u r₁ hj₁))
          (Finset.mem_range.mp (hF u r₂ (hjeq ▸ hj₂))) (Or.inr (Or.inr ⟨rfl, hr⟩)))
          fun hjne ↦ hcell_disj (Finset.mem_range.mp (hF u r₁ hj₁))
            (Finset.mem_range.mp (hF u r₂ hj₂)) (Or.inr (Or.inl hjne))
    have hm_r : ∀ r : Fin (R u), MeasurableSet (⋃ j ∈ F u r, (T : X → X)^[j] '' A u r) := fun r ↦
      Finset.measurableSet_biUnion (F u r) fun j _ ↦ measurableSet_image_iterate T j (hAm u r)
    rw [measure_iUnion hdisj_r hm_r, tsum_fintype]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [measure_biUnion_finset
      (fun j₁ hj₁ j₂ hj₂ hne ↦ hcell_disj (Finset.mem_range.mp (hF u r hj₁))
        (Finset.mem_range.mp (hF u r hj₂)) (Or.inr (Or.inl hne)))
      (fun j _ ↦ measurableSet_image_iterate T j (hAm u r))]
    simp [measurePreserving_image_iterate hT (hAm u r)]
  have hmeas_pieces : ∀ F : U → Finset ℕ, (∀ u, F u ⊆ Finset.range u.1) →
      μ (⋃ u : U, ⋃ j ∈ F u, (T : X → X)^[j] '' piece u.1 u.2.1) =
        ∑' u : U, ((F u).card : ℝ≥0∞) * μ (piece u.1 u.2.1) := fun F hF ↦ by
    have hdisj_u : Pairwise (Disjoint on fun u : U ↦
        ⋃ j ∈ F u, (T : X → X)^[j] '' piece u.1 u.2.1) := fun u₁ u₂ hu ↦
      Set.disjoint_iUnion₂_left.mpr fun j₁ hj₁ ↦ Set.disjoint_iUnion₂_right.mpr fun j₂ hj₂ ↦
        hpiece_cell_disj (Finset.mem_range.mp (hF u₁ hj₁)) (Finset.mem_range.mp (hF u₂ hj₂))
          (Or.inl hu)
    have hm_u : ∀ u : U, MeasurableSet (⋃ j ∈ F u, (T : X → X)^[j] '' piece u.1 u.2.1) := fun u ↦
      Finset.measurableSet_biUnion (F u) fun j _ ↦
        measurableSet_image_iterate T j (hpiece_m u.1 u.2.1)
    rw [measure_iUnion hdisj_u hm_u]
    refine tsum_congr fun u ↦ ?_
    rw [measure_biUnion_finset
      (fun j₁ hj₁ j₂ hj₂ hne ↦ hpiece_cell_disj (Finset.mem_range.mp (hF u hj₁))
        (Finset.mem_range.mp (hF u hj₂)) (Or.inr hne))
      (fun j _ ↦ measurableSet_image_iterate T j (hpiece_m u.1 u.2.1))]
    simp [measurePreserving_image_iterate hT (hpiece_m u.1 u.2.1)]
  have hinter_c : ∀ k : κ, μ ((B_N ∪ B_succ) ∩ Q k) = ENNReal.ofReal c * μ (Q k) := fun k ↦ by
    by_cases hk : k ∈ colors
    · have hL_set : (B_N ∪ B_succ) ∩ Q k =
          ⋃ u : U, ⋃ r : Fin (R u), ⋃ j ∈ (JN u r ∪ JS u r).filter (fun j ↦ wNat u j = k),
            (T : X → X)^[j] '' A u r := by
        ext y
        simp only [mem_inter_iff, mem_union, B_N, B_succ, mem_iUnion, Finset.mem_filter,
          Finset.mem_union]
        constructor
        · rintro ⟨(⟨u, r, j, hj, x, hx, rfl⟩ | ⟨u, r, j, hj, x, hx, rfl⟩), hyQ⟩
          · have hjl : j < u.1 := Finset.mem_range.mp ((htil u r).subset_range_left hN hj)
            refine ⟨u, r, j, ⟨Or.inl hj, ?_⟩, x, hx, rfl⟩
            simp only [wNat, hjl, ↓reduceDIte]
            exact (hpiece_mem_Q (hA_sub u r hx) ⟨j, hjl⟩ k).mp hyQ
          · have hjl : j < u.1 := Finset.mem_range.mp ((htil u r).subset_range_right hj)
            refine ⟨u, r, j, ⟨Or.inr hj, ?_⟩, x, hx, rfl⟩
            simp only [wNat, hjl, ↓reduceDIte]
            exact (hpiece_mem_Q (hA_sub u r hx) ⟨j, hjl⟩ k).mp hyQ
        · rintro ⟨u, r, j, ⟨hjN | hjS, hwk⟩, x, hx, rfl⟩
          · have hjl : j < u.1 := Finset.mem_range.mp ((htil u r).subset_range_left hN hjN)
            simp only [wNat, hjl, ↓reduceDIte] at hwk
            exact ⟨Or.inl ⟨u, r, j, hjN, x, hx, rfl⟩,
              (hpiece_mem_Q (hA_sub u r hx) ⟨j, hjl⟩ k).mpr hwk⟩
          · have hjl : j < u.1 := Finset.mem_range.mp ((htil u r).subset_range_right hjS)
            simp only [wNat, hjl, ↓reduceDIte] at hwk
            exact ⟨Or.inr ⟨u, r, j, hjS, x, hx, rfl⟩,
              (hpiece_mem_Q (hA_sub u r hx) ⟨j, hjl⟩ k).mpr hwk⟩
      have hR_set : (⋃ p : Σ l : ℕ, Fin l, (T : X → X)^[p.2.1] '' G p.1) ∩ Q k =
          ⋃ u : U, ⋃ j ∈ (Finset.range u.1).filter (fun j ↦ wNat u j = k),
            (T : X → X)^[j] '' piece u.1 u.2.1 := by
        ext y
        simp only [mem_inter_iff, mem_iUnion, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨p, x, hxG, rfl⟩, hyQ⟩
          rcases p with ⟨l, j⟩
          rw [← hpiece_union l] at hxG
          rcases mem_iUnion.mp hxG with ⟨w, hxw⟩
          refine ⟨⟨l, w, ⟨x, hxw⟩⟩, j.1, ⟨j.2, ?_⟩, x, hxw, rfl⟩
          simp only [wNat, j.2, ↓reduceDIte]
          exact (hpiece_mem_Q hxw j k).mp hyQ
        · rintro ⟨u, j, ⟨hjl, hwk⟩, x, hxw, rfl⟩
          simp only [wNat, hjl, ↓reduceDIte] at hwk
          exact ⟨⟨⟨u.1, ⟨j, hjl⟩⟩, x, hxw.1, rfl⟩, (hpiece_mem_Q hxw ⟨j, hjl⟩ k).mpr hwk⟩
      have hμQ_eq : μ ((⋃ p : Σ l : ℕ, Fin l, (T : X → X)^[p.2.1] '' G p.1) ∩ Q k) = μ (Q k) :=
        measure_eq_of_subset_of_diff_null inter_subset_right <| measure_mono_null
          (fun x hx ↦ And.intro (mem_univ x) fun hxU ↦ hx.2 (mem_inter hxU hx.1)) hG_cov
      rw [hL_set, hmeas_cells _ (fun u r ↦
        (Finset.filter_subset _ _).trans ((htil u r).subset_range_union hN))]
      rw [← hμQ_eq, hR_set, hmeas_pieces _ (fun u ↦ Finset.filter_subset _ _),
        ← ENNReal.tsum_mul_left]
      refine tsum_congr fun u ↦ ?_
      have hinner : ∑ r : Fin (R u),
            ((((JN u r ∪ JS u r).filter (fun j ↦ wNat u j = k)).card : ℕ) : ℝ≥0∞) * μ (A u r) =
          ENNReal.ofReal (∑ r : Fin (R u), wt u r *
            ((((JN u r ∪ JS u r).filter (fun j ↦ wNat u j = k)).card : ℕ) : ℝ)) *
            μ (piece u.1 u.2.1) := by
        have hterm_nn : ∀ r ∈ (Finset.univ : Finset (Fin (R u))),
            0 ≤ wt u r * ((((JN u r ∪ JS u r).filter (fun j ↦ wNat u j = k)).card : ℕ) : ℝ) :=
          fun r _ ↦ mul_nonneg (hwt_nonneg u r) (Nat.cast_nonneg _)
        rw [ENNReal.ofReal_sum_of_nonneg hterm_nn, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hAmeas u r, ENNReal.ofReal_mul (hwt_nonneg u r), ENNReal.ofReal_natCast]
        ring
      rw [hinner, hbal u k hk, ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_natCast, mul_assoc]
    · have hQ0 : μ (Q k) = 0 := hcolors k hk
      rw [measure_mono_null inter_subset_right hQ0, hQ0, mul_zero]
  -- Step 6: sum over `k : κ` for `μ (B_N ∪ B_succ) = ENNReal.ofReal c` and independence from `Q`,
  -- then solve the 2x2 linear system for `μ B_N` and `μ B_succ`.
  have hμU : μ (B_N ∪ B_succ) = ENNReal.ofReal c := by
    rw [← tsum_measure_inter_eq hQ (hBN_m.union hBS_m)]
    simp_rw [hinter_c]
    rw [ENNReal.tsum_mul_left, show ∑' k : κ, μ (Q k) = μ Set.univ by
      simpa only [univ_inter] using tsum_measure_inter_eq hQ MeasurableSet.univ, measure_univ,
      mul_one]
  have hIndep : IsIndepOfPartition μ (B_N ∪ B_succ) Q :=
    isIndepOfPartition_iff.mpr fun k ↦ by rw [hinter_c k, hμU]
  obtain ⟨hBN_eq, hBS_eq⟩ := alpern_base_measures_of_union_eq hT hN hc_pos hAlp hμU
  exact ⟨B_N, B_succ, hAlp, hIndep, hμU, hBN_eq, hBS_eq⟩

/-- **Combined independent Alpern multitower engine with arbitrary prescribed masses `(1 - α, α)`**:
given an exhaustive Kakutani tower base `S` whose return orbits visit every positive-measure atom
of `shiftJoinPartition T N P` strictly more than `Dynamics.alpernFlowThreshold N c` times (where
`c = (1 - α) / N + α / (N + 1)`), there exists an Alpern `(N, N + 1)` multitower `(B_N, B_succ)`
with both `B_N` and `B_succ` individually independent of `P`, `N`-tower mass `1 - α`, and
`(N + 1)`-tower mass `α`. -/
theorem exists_indep_alpernMultitower_mass_of_shiftJoin_kakutani {ι : Type*} [Finite ι]
    {T : X ≃ᵐ X} {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    (hT : MeasurePreserving T μ μ) {N : ℕ} (hN : 1 ≤ N)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {P : ι → Set X} (hP : IsMeasurableModZeroPartition μ P)
    (colors : Finset (Fin (N + 1) → ι))
    (hcolors : ∀ σ ∉ colors, μ (shiftJoinPartition T N P σ) = 0)
    {S : Set X} (hS : IsExhaustiveSet T μ S)
    (hvisit : ∀ l : ℕ, ∀ x ∈ returnTimeSlice T S l, ∀ σ ∈ colors,
      Dynamics.alpernFlowThreshold N ((1 - α) / (N : ℝ) + α / ((N + 1 : ℕ) : ℝ)) <
        ({r : ℕ | r < l ∧ (T : X → X)^[r] x ∈ shiftJoinPartition T N P σ}).ncard) :
    ∃ B_N B_succ : Set X,
      IsAlpernMultitower T μ N B_N B_succ ∧
      IsIndepOfPartition μ B_N P ∧
      IsIndepOfPartition μ B_succ P ∧
      μ (⋃ j : Fin N, (T : X → X)^[j.1] '' B_N) = ENNReal.ofReal (1 - α) ∧
      μ (⋃ j : Fin (N + 1), (T : X → X)^[j.1] '' B_succ) = ENNReal.ofReal α := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let c : ℝ := (1 - α) / (N : ℝ) + α / ((N + 1 : ℕ) : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hinv_lt : 1 / ((N + 1 : ℕ) : ℝ) < 1 / (N : ℝ) := by
    rw [one_div_lt_one_div hN1pos hNpos]; exact_mod_cast Nat.lt_succ_self N
  have hc_lo : 1 / ((N + 1 : ℕ) : ℝ) < c := by
    have hdiff : c - 1 / ((N + 1 : ℕ) : ℝ) = (1 - α) * (1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ)) := by
      dsimp only [c]; ring
    linarith [mul_pos (sub_pos.mpr hα1) (sub_pos.mpr hinv_lt)]
  have hc_hi : c < 1 / (N : ℝ) := by
    have hdiff : 1 / (N : ℝ) - c = α * (1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ)) := by
      dsimp only [c]; ring
    linarith [mul_pos hα0 (sub_pos.mpr hinv_lt)]
  obtain ⟨B_N, B_succ, hAlp, hU_indep, _, hBN_eq, hBS_eq⟩ :=
    exists_alpernMultitower_union_indep_of_kakutani hT hN hc_lo hc_hi
      (isMeasurableModZeroPartition_shiftJoinPartition hT N hP) colors hcolors hS hvisit
  obtain ⟨hBN_indep, hBS_indep⟩ := hAlp.indep_of_union_indep_shiftJoin hT hN hP hU_indep
  have hBN_alg : ((N : ℝ) + 1) * c - 1 = (1 - α) / (N : ℝ) := by
    dsimp only [c]; push_cast; field_simp; ring
  have hBS_alg : 1 - (N : ℝ) * c = α / ((N + 1 : ℕ) : ℝ) := by
    dsimp only [c]; push_cast; field_simp; ring
  refine ⟨B_N, B_succ, hAlp, hBN_indep, hBS_indep, ?_, ?_⟩
  · rw [hAlp.measure_iUnion_left hT, hBN_eq, hBN_alg, ← ENNReal.ofReal_natCast N,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg N), mul_div_cancel₀ _ hNpos.ne']
  · rw [hAlp.measure_iUnion_right hT, hBS_eq, hBS_alg, ← ENNReal.ofReal_natCast (N + 1),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg (N + 1)), mul_div_cancel₀ _ hN1pos.ne']

end KakutaniRealization

/-! ### 4. Ergodic Return-Visit Towers and Independent Alpern Multitowers -/

section ErgodicAlpern

variable {X : Type*} [MeasurableSpace X]

private lemma measurableSet_periodicPts [MeasurableSpace.CountablySeparated X] {T : X → X}
    (hT : Measurable T) : MeasurableSet (Function.periodicPts T) := by
  obtain ⟨f, hf_meas, hf_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  have hEq : Function.periodicPts T =
      ⋃ n : ℕ, ⋂ k : ℕ,
        (({x : X | f (T^[n + 1] x) k = true} ∩ {x : X | f x k = true}) ∪
          ({x : X | f (T^[n + 1] x) k = false} ∩ {x : X | f x k = false})) := by
    ext x
    simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt, mem_iUnion,
      mem_iInter, mem_union, mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn, hnx⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      refine ⟨m, fun k ↦ ?_⟩
      cases hfx : f x k
      · right; exact ⟨by rw [hnx, hfx], rfl⟩
      · left; exact ⟨by rw [hnx, hfx], rfl⟩
    · rintro ⟨m, hm⟩
      refine ⟨m + 1, Nat.succ_pos m, hf_inj (funext fun k ↦ ?_)⟩
      rcases hm k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1.trans h2.symm
  rw [hEq]
  refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iInter fun k ↦ ?_
  have h1 : ∀ b : Bool, MeasurableSet {x : X | f (T^[n + 1] x) k = b} := fun b ↦
    ((measurable_pi_apply k).comp (hf_meas.comp (hT.iterate (n + 1)))) (measurableSet_singleton b)
  have h2 : ∀ b : Bool, MeasurableSet {x : X | f x k = b} := fun b ↦
    ((measurable_pi_apply k).comp hf_meas) (measurableSet_singleton b)
  exact ((h1 true).inter (h2 true)).union ((h1 false).inter (h2 false))

private lemma measurable_birkhoffSum_indicator {T : X → X} (hT : Measurable T) {Q : Set X}
    (hQ : MeasurableSet Q) (K : ℕ) :
    Measurable (birkhoffSum T (Q.indicator (1 : X → ℝ)) K) := by
  have hind : Measurable (Q.indicator (1 : X → ℝ)) := measurable_const.indicator hQ
  change Measurable fun x ↦ ∑ r ∈ Finset.range K, Q.indicator (1 : X → ℝ) (T^[r] x)
  exact Finset.measurable_sum _ fun r _ ↦ hind.comp (hT.iterate r)

omit [MeasurableSpace X] in
private lemma birkhoffSum_indicator_eq_ncard {T : X → X} (Q : Set X) (n : ℕ) (x : X) :
    birkhoffSum T (Q.indicator (1 : X → ℝ)) n x =
      (({k : ℕ | k < n ∧ T^[k] x ∈ Q}).ncard : ℝ) := by
  classical
  have hset : {k : ℕ | k < n ∧ T^[k] x ∈ Q} =
      (((Finset.range n).filter (fun k ↦ T^[k] x ∈ Q) : Finset ℕ) : Set ℕ) := by
    ext k; simp
  rw [hset, Set.ncard_coe_finset]
  change ∑ k ∈ Finset.range n, Q.indicator (1 : X → ℝ) (T^[k] x) = _
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hmem : T^[k] x ∈ Q <;> simp [hmem]

omit [MeasurableSpace X] in
private lemma ncard_visit_mono {T : X → X} {Q : Set X} {x : X} {K l : ℕ} (hKl : K ≤ l) :
    ({r : ℕ | r < K ∧ T^[r] x ∈ Q}).ncard ≤ ({r : ℕ | r < l ∧ T^[r] x ∈ Q}).ncard :=
  Set.ncard_le_ncard (fun _ hr ↦ ⟨lt_of_lt_of_le hr.1 hKl, hr.2⟩)
    ((Set.finite_lt_nat l).subset fun _ hr ↦ hr.1)

omit [MeasurableSpace X] in
private lemma injective_iterate_of_not_mem_periodicPts {T : X → X} (hInj : Injective T)
    {x : X} (hnper : x ∉ Function.periodicPts T) : Injective fun r : ℕ ↦ T^[r] x := by
  intro a b hab
  dsimp only at hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exfalso
    have hsub : b = a + (b - a) := (Nat.add_sub_of_le hlt.le).symm
    rw [hsub, iterate_add_apply] at hab
    have hper : T^[b - a] x = x := (hInj.iterate a) hab.symm
    exact hnper ⟨b - a, Nat.sub_pos_of_lt hlt, hper⟩
  · rfl
  · exfalso
    have hsub : a = b + (a - b) := (Nat.add_sub_of_le hgt.le).symm
    rw [hsub, iterate_add_apply] at hab
    have hper : T^[a - b] x = x := (hInj.iterate b) hab
    exact hnper ⟨a - b, Nat.sub_pos_of_lt hgt, hper⟩

omit [MeasurableSpace X] in
private lemma ncard_image_Iio_inter_eq_ncard_visit {T : X → X} (hInj : Injective T) {x : X}
    (hnper : x ∉ Function.periodicPts T) (Q : Set X) (l : ℕ) :
    (((fun r : ℕ ↦ T^[r] x) '' Set.Iio l) ∩ Q).ncard =
      ({r : ℕ | r < l ∧ T^[r] x ∈ Q}).ncard := by
  have himg : ((fun r : ℕ ↦ T^[r] x) '' Set.Iio l) ∩ Q =
      (fun r : ℕ ↦ T^[r] x) '' {r : ℕ | r < l ∧ T^[r] x ∈ Q} := by
    ext y
    simp only [mem_image, Set.mem_ofPred_eq, mem_inter_iff, mem_Iio]
    exact ⟨fun ⟨⟨r, hr, hEq⟩, hyQ⟩ ↦ ⟨r, ⟨hr, hEq.symm ▸ hyQ⟩, hEq⟩,
      fun ⟨r, ⟨hr, hrQ⟩, hEq⟩ ↦ ⟨⟨r, hr, hEq⟩, hEq ▸ hrQ⟩⟩
  rw [himg, Set.ncard_image_of_injective _ (injective_iterate_of_not_mem_periodicPts hInj hnper)]

omit [MeasurableSpace X] in
private lemma exists_visit_gt_of_tendsto_pos {T : X → X} {Q : Set X} {x : X} {L : ℝ} (hL : 0 < L)
    (htend : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T (Q.indicator 1) n x) atTop (𝓝 L)) (M : ℕ) :
    ∀ᶠ n in atTop, M < ({r : ℕ | r < n ∧ T^[r] x ∈ Q}).ncard := by
  have hgt : ∀ᶠ n in atTop, L / 2 < birkhoffAverage ℝ T (Q.indicator 1) n x :=
    htend.eventually (Ioi_mem_nhds (half_lt_self hL))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (M : ℝ) / L)
  filter_upwards [hgt, eventually_ge_atTop (max N₀ 1)] with n hng hnN
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_of_max_le_right hnN))
  have hMlt : (M : ℝ) < (n : ℝ) * (L / 2) := by
    have h1 : 2 * (M : ℝ) / L < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_of_max_le_left hnN))
    have h2 : 2 * (M : ℝ) < (n : ℝ) * L := (div_lt_iff₀ hL).mp h1
    linarith
  have havg : birkhoffAverage ℝ T (Q.indicator 1) n x =
      (({r : ℕ | r < n ∧ T^[r] x ∈ Q}).ncard : ℝ) / (n : ℝ) := by
    rw [birkhoffAverage, smul_eq_mul, birkhoffSum_indicator_eq_ncard, inv_mul_eq_div]
  rw [havg] at hng
  have h3 : (n : ℝ) * (L / 2) < (({r : ℕ | r < n ∧ T^[r] x ∈ Q}).ncard : ℝ) := by
    have := (lt_div_iff₀ hn_pos).mp hng
    linarith
  exact Nat.cast_lt.mp (hMlt.trans h3)

/-- **Ergodic positive-measure return-visit subset**: for an ergodic aperiodic measurable
automorphism `T : X ≃ᵐ X` on a countably separated probability space `(X, μ)`, any finite family
`P : ι → Set X` of positive-measure measurable sets, and any `M : ℕ`, there exists a measurable
set `S` with `0 < μ S` such that every `x ∈ S` with finite return time `l` visits every `P i`
strictly more than `M` times before returning to `S` (both in index count and orbit-set
cardinality). -/
theorem exists_pos_return_visit_gt_of_ergodic [MeasurableSpace.CountablySeparated X] {ι : Type*}
    [Finite ι] {T : X ≃ᵐ X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hErg : Ergodic T μ) [IsAperiodic T μ] {P : ι → Set X}
    (hP : ∀ i, MeasurableSet (P i)) (hP_pos : ∀ i, 0 < μ (P i)) (M : ℕ) :
    ∃ S : Set X, MeasurableSet S ∧ 0 < μ S ∧
      (∀ l : ℕ, ∀ x ∈ returnTimeSlice T S l, ∀ i : ι,
        M < ({r : ℕ | r < l ∧ (T : X → X)^[r] x ∈ P i}).ncard) ∧
      (∀ l : ℕ, ∀ x ∈ returnTimeSlice T S l, ∀ i : ι,
        M < (((fun r : ℕ ↦ (T : X → X)^[r] x) '' Set.Iio l) ∩ P i).ncard) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let A_seq : ℕ → Set X := fun K ↦
    ⋂ i : ι, {x : X | (M : ℝ) < birkhoffSum (T : X → X) ((P i).indicator (1 : X → ℝ)) K x}
  have hA_meas : ∀ K, MeasurableSet (A_seq K) := fun K ↦
    MeasurableSet.iInter fun i ↦
      (measurable_birkhoffSum_indicator T.measurable (hP i) K) measurableSet_Ioi
  have hcov_ae : ∀ᵐ x ∂μ, ∃ K : ℕ, x ∈ A_seq K := by
    have hall_i : ∀ᵐ x ∂μ, ∀ i : ι,
        Tendsto (fun n ↦ birkhoffAverage ℝ (T : X → X) ((P i).indicator 1) n x)
          atTop (𝓝 (μ.real (P i))) :=
      ae_all_iff.mpr fun i ↦ hErg.ae_tendsto_birkhoffAverage_indicator_prob (hP i)
    filter_upwards [hall_i] with x hx
    have hev : ∀ i : ι, ∀ᶠ n in atTop,
        M < ({r : ℕ | r < n ∧ (T : X → X)^[r] x ∈ P i}).ncard := fun i ↦ by
      have hpos_real : 0 < μ.real (P i) := by
        rw [measureReal_def]
        exact ENNReal.toReal_pos (hP_pos i).ne' (measure_ne_top μ (P i))
      exact exists_visit_gt_of_tendsto_pos hpos_real (hx i) M
    obtain ⟨K, hK⟩ := (Filter.eventually_all.mpr hev).exists
    refine ⟨K, mem_iInter.mpr fun i ↦ ?_⟩
    rw [Set.mem_ofPred_eq, birkhoffSum_indicator_eq_ncard]
    exact Nat.cast_lt.mpr (hK i)
  have hex_K : ∃ K : ℕ, 0 < μ (A_seq K) := by
    by_contra hall
    push Not at hall
    have hdiff0 : μ (Set.univ \ ⋃ K : ℕ, A_seq K) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hcov_ae] with x hx ⟨_, hxU⟩
      exact hxU (mem_iUnion.mpr hx)
    exact measure_ne_zero_of_compl_null hdiff0
      (measure_iUnion_null fun K ↦ nonpos_iff_eq_zero.mp (hall K))
  obtain ⟨K, hK_pos⟩ := hex_K
  have hper_meas : MeasurableSet (Function.periodicPts (T : X → X)) :=
    measurableSet_periodicPts T.measurable
  have hAK_pos : 0 < μ (A_seq K \ Function.periodicPts (T : X → X)) := by
    rwa [measure_sdiff_null (IsAperiodic.measure_periodicPts (T := (T : X → X)) (μ := μ))]
  obtain ⟨S, hS_meas, hS_sub, hS_pos, hS_ret⟩ :=
    exists_measurable_subset_pos_le_firstReturnTime T.measurable K
      ((hA_meas K).diff hper_meas) hAK_pos
  have hvisit : ∀ l : ℕ, ∀ x ∈ returnTimeSlice T S l, ∀ i : ι,
      M < ({r : ℕ | r < l ∧ (T : X → X)^[r] x ∈ P i}).ncard := fun l x hx i ↦ by
    have hxS := (mem_returnTimeSlice_iff.mp hx).1
    have hret := (mem_returnTimeSlice_iff.mp hx).2
    have hKl : K ≤ l := Nat.cast_le.mp (hret ▸ hS_ret x hxS)
    have hxK := mem_iInter.mp (hS_sub hxS).1 i
    rw [Set.mem_ofPred_eq, birkhoffSum_indicator_eq_ncard] at hxK
    exact lt_of_lt_of_le (Nat.cast_lt.mp hxK) (ncard_visit_mono hKl)
  refine ⟨S, hS_meas, hS_pos, hvisit, fun l x hx i ↦ ?_⟩
  rw [ncard_image_Iio_inter_eq_ncard_visit T.injective (hS_sub (mem_returnTimeSlice_iff.mp hx).1).2]
  exact hvisit l x hx i

/-- **Ergodic exhaustive Kakutani tower with prescribed return visits**: for an ergodic aperiodic
measurable automorphism `T : X ≃ᵐ X` on a countably separated probability space `(X, μ)`, any
finite family `P : ι → Set X` of positive-measure measurable sets, and any `M : ℕ`, there exists
an exhaustive base `S` whose forward Kakutani tower is a measurable mod-`0` partition of `(X, μ)`,
has empty slices `returnTimeSlice T S l = ∅` for all `l < M * Fintype.card ι`, and visits every
`P i` strictly more than `M` times on every return orbit. -/
theorem exists_kakutani_tower_visit_gt_of_ergodic [MeasurableSpace.CountablySeparated X] {ι : Type*}
    [Fintype ι] {T : X ≃ᵐ X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hErg : Ergodic T μ) [IsAperiodic T μ] {P : ι → Set X}
    (hP : ∀ i, MeasurableSet (P i)) (hP_pos : ∀ i, 0 < μ (P i)) (M : ℕ) :
    ∃ S : Set X, IsExhaustiveSet T μ S ∧
      IsMeasurableModZeroPartition μ
        (fun p : Σ l : ℕ, Fin l ↦ (T : X → X)^[p.2.1] '' returnTimeSlice T S p.1) ∧
      (∀ l < M * Fintype.card ι, returnTimeSlice T S l = ∅) ∧
      (∀ l : ℕ, ∀ x ∈ returnTimeSlice T S l, ∀ i : ι,
        M < ({r : ℕ | r < l ∧ (T : X → X)^[r] x ∈ P i}).ncard) ∧
      (∀ l : ℕ, ∀ x ∈ returnTimeSlice T S l, ∀ i : ι,
        M < (((fun r : ℕ ↦ (T : X → X)^[r] x) '' Set.Iio l) ∩ P i).ncard) := by
  by_cases hι : IsEmpty ι
  · have hExh : IsExhaustiveSet T μ Set.univ :=
      hErg.isExhaustiveSet_of_pos MeasurableSet.univ (by simp)
    refine ⟨Set.univ, hExh,
      hErg.toMeasurePreserving.isMeasurableModZeroPartition_kakutaniTower hExh,
      fun l hl ↦ by simp [Fintype.card_eq_zero] at hl,
      fun _ _ _ i ↦ (hι.false i).elim, fun _ _ _ i ↦ (hι.false i).elim⟩
  · have hne : Nonempty ι := not_isEmpty_iff.mp hι
    obtain ⟨i₀⟩ := hne
    have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
    have hM_le : M ≤ M * Fintype.card ι := Nat.le_mul_of_pos_right M hcard_pos
    obtain ⟨S, hS_meas, hS_pos, hvisit, horbit⟩ :=
      exists_pos_return_visit_gt_of_ergodic hErg hP hP_pos (M * Fintype.card ι)
    have hExh : IsExhaustiveSet T μ S := hErg.isExhaustiveSet_of_pos hS_meas hS_pos.ne'
    refine ⟨S, hExh, hErg.toMeasurePreserving.isMeasurableModZeroPartition_kakutaniTower hExh,
      fun l hl ↦ eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_,
      fun l x hx i ↦ lt_of_le_of_lt hM_le (hvisit l x hx i),
      fun l x hx i ↦ lt_of_le_of_lt hM_le (horbit l x hx i)⟩
    have hlt := hvisit l x hx i₀
    have hle : ({r : ℕ | r < l ∧ (T : X → X)^[r] x ∈ P i₀}).ncard ≤ l := by
      have hsub : {r : ℕ | r < l ∧ (T : X → X)^[r] x ∈ P i₀} ⊆
          ((Finset.range l : Finset ℕ) : Set ℕ) := fun _ hr ↦ by simp [hr.1]
      have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rwa [Set.ncard_coe_finset, Finset.card_range] at hcard
    omega

/-- **Ergodic independent Alpern multitower theorem with arbitrary tower masses `(1 - α, α)`**:
for an ergodic aperiodic measurable automorphism `T : X ≃ᵐ X` on a countably separated probability
space `(X, μ)`, any `1 ≤ N`, any `α ∈ (0, 1)`, and any finite measurable mod-`0` partition `P`,
there exist measurable bases `B_N` and `B_succ` forming an Alpern `(N, N + 1)` multitower such
that both `B_N` and `B_succ` are independent of `P`, the `N`-tower has measure `1 - α`, and the
`(N + 1)`-tower has measure `α`. -/
theorem exists_indep_alpernMultitower_mass_of_ergodic [MeasurableSpace.CountablySeparated X]
    {ι : Type*} [Finite ι] {T : X ≃ᵐ X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hErg : Ergodic T μ) [IsAperiodic T μ] {N : ℕ} (hN : 1 ≤ N)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {P : ι → Set X} (hP : IsMeasurableModZeroPartition μ P) :
    ∃ B_N B_succ : Set X,
      IsAlpernMultitower T μ N B_N B_succ ∧
      IsIndepOfPartition μ B_N P ∧
      IsIndepOfPartition μ B_succ P ∧
      μ (⋃ j : Fin N, (T : X → X)^[j.1] '' B_N) = ENNReal.ofReal (1 - α) ∧
      μ (⋃ j : Fin (N + 1), (T : X → X)^[j.1] '' B_succ) = ENNReal.ofReal α := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have : IsAtomless μ := IsAperiodic.isAtomless hErg.toMeasurePreserving
  let Q := shiftJoinPartition T N P
  let colors : Finset (Fin (N + 1) → ι) := Finset.univ.filter (fun σ ↦ μ (Q σ) ≠ 0)
  have hcolors : ∀ σ ∉ colors, μ (Q σ) = 0 := fun σ hσ ↦ by
    simpa [colors] using hσ
  have hQm : ∀ σ : colors, MeasurableSet (Q σ.1) := fun σ ↦
    measurableSet_shiftJoinPartition T N (isMeasurableModZeroPartition_iff.mp hP).1 σ.1
  have hQpos : ∀ σ : colors, 0 < μ (Q σ.1) := fun σ ↦
    pos_iff_ne_zero.mpr (Finset.mem_filter.mp σ.2).2
  let M : ℕ := Dynamics.alpernFlowThreshold N ((1 - α) / (N : ℝ) + α / ((N + 1 : ℕ) : ℝ))
  obtain ⟨S, hExh, _, _, hvisit, _⟩ :=
    exists_kakutani_tower_visit_gt_of_ergodic hErg hQm hQpos M
  exact exists_indep_alpernMultitower_mass_of_shiftJoin_kakutani hErg.toMeasurePreserving hN
    hα0 hα1 hP colors hcolors hExh (fun l x hx σ hσ ↦ hvisit l x hx ⟨σ, hσ⟩)

/-- **Ergodic independent Alpern multitower theorem with equal tower masses `(1 / 2, 1 / 2)`**:
specialization of `exists_indep_alpernMultitower_mass_of_ergodic` at `α = 1 / 2`. -/
theorem exists_indep_alpernMultitower_half_of_ergodic [MeasurableSpace.CountablySeparated X]
    {ι : Type*} [Finite ι] {T : X ≃ᵐ X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hErg : Ergodic T μ) [IsAperiodic T μ] {N : ℕ} (hN : 1 ≤ N)
    {P : ι → Set X} (hP : IsMeasurableModZeroPartition μ P) :
    ∃ B_N B_succ : Set X,
      IsAlpernMultitower T μ N B_N B_succ ∧
      IsIndepOfPartition μ B_N P ∧
      IsIndepOfPartition μ B_succ P ∧
      μ (⋃ j : Fin N, (T : X → X)^[j.1] '' B_N) = (2 : ℝ≥0∞)⁻¹ ∧
      μ (⋃ j : Fin (N + 1), (T : X → X)^[j.1] '' B_succ) = (2 : ℝ≥0∞)⁻¹ := by
  obtain ⟨B_N, B_succ, hAlp, hBN, hBS, hL, hR⟩ :=
    exists_indep_alpernMultitower_mass_of_ergodic hErg hN (α := (1 : ℝ) / 2)
      (by norm_num) (by norm_num) hP
  have hhalf : ENNReal.ofReal ((1 : ℝ) / 2) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  refine ⟨B_N, B_succ, hAlp, hBN, hBS, ?_, ?_⟩
  · rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hhalf] at hL
  · rwa [hhalf] at hR

end ErgodicAlpern

/-! ### 5. Domain-Authentic Nontrivial Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `shiftJoinPartition`: under Boolean negation on `Bool`
with the singleton partition, `true` lies in the alternating shift-join atom `(true, false)`. -/
theorem mem_shiftJoinPartition_boolNot_true :
    true ∈ shiftJoinPartition boolNotMeasurableEquiv 1 (fun b : Bool ↦ ({b} : Set Bool))
      (fun r : Fin 2 ↦ r.1 == 0) := by
  rw [mem_shiftJoinPartition_iff]
  intro r
  fin_cases r
  · exact ⟨true, rfl, rfl⟩
  · exact ⟨false, rfl, rfl⟩

/-- Negative `[Nontrivial]` witness for `shiftJoinPartition`: under Boolean negation on `Bool`
with the singleton partition, the constant shift-join atom `(true, true)` is empty. -/
theorem shiftJoinPartition_boolNot_const_eq_empty :
    shiftJoinPartition boolNotMeasurableEquiv 1 (fun b : Bool ↦ ({b} : Set Bool))
      (fun _ : Fin 2 ↦ true) = ∅ := by
  ext x
  simp only [mem_shiftJoinPartition_iff, mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨y₀, hy₀, hEq₀⟩ := h 0
  obtain ⟨y₁, hy₁, hEq₁⟩ := h 1
  simp only [mem_singleton_iff] at hy₀ hy₁
  subst hy₀; subst hy₁
  have hx0 : x = true := hEq₀.symm
  have hx1 : x = false := hEq₁.symm
  exact Bool.noConfusion (hx0.symm.trans hx1)

end Witnesses

end MeasureTheory
