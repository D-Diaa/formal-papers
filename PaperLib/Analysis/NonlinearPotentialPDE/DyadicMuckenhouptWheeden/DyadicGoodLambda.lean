/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.DyadicMuckenhouptWheeden.TruncatedOperators

import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Good-$\lambda$ Inequalities and $L^q$ Estimates on Shifted Dyadic Grids

This module proves the dyadic Muckenhoupt–Wheeden good-$\lambda$ measure decay inequalities for
both the dyadic truncated Riesz potential (`dyadicRieszPotential`) and the dyadic truncated
Hedberg–Wolff grid potential (`dyadicWolffGridPotential`), together with the resulting $L^{s'}$ and
$L^{s'(p - 1)}$ potential-to-fractional-maximal bounds on a single shifted dyadic grid
`e : Fin N → Fin 3`.

## Main declarations

* `TauCeti.PDE.dyadicRieszPotential_goodLambda`: good-$\lambda$ decay of
  `dyadicRieszPotential e p R_cut ν` controlled by `dyadicFracMax e p R_cut ν` for $p > 0$.
* `TauCeti.PDE.dyadicWolffGridPotential_goodLambda`: good-$\lambda$ decay of
  `dyadicWolffGridPotential e p R_cut ν` controlled by
  `dyadicFracMax e p R_cut ν ^ (1 / (p - 1))` with exponent $\min(1, p - 1)$ for $p > 1$.
* `TauCeti.PDE.dyadicRieszPotential_lp_le_dyadicFracMax`: $L^{s'}(\mathbb{R}^N)$ bound for
  `dyadicRieszPotential` by `dyadicFracMax` ($p > 0$, $s' > 1$).
* `TauCeti.PDE.dyadicWolffGridPotential_lq_le_dyadicFracMax`: $L^{s'(p - 1)}(\mathbb{R}^N)$
  bound for `dyadicWolffGridPotential` by `dyadicFracMax` ($p > 1$, $s' > 1$).
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Dyadic Stopping-Time Decomposition -/

section StoppingTime

private lemma zpow_le_iff_le_of_mem_Ico {R_cut : ℝ} {k₀ : ℤ}
    (hk₀ : (2 : ℝ) ^ k₀ ≤ R_cut ∧ R_cut < (2 : ℝ) ^ (k₀ + 1)) (k : ℤ) :
    (2 : ℝ) ^ k ≤ R_cut ↔ k ≤ k₀ :=
  ⟨fun hk ↦ by_contra fun hlt ↦ by
    have hpow : (2 : ℝ) ^ (k₀ + 1) ≤ (2 : ℝ) ^ k :=
      zpow_le_zpow_right₀ one_le_two (not_le.mp hlt)
    linarith [hk₀.2],
   fun hk ↦ (zpow_le_zpow_right₀ one_le_two hk).trans hk₀.1⟩

private def dyadicSum {N : ℕ} (e : Fin N → Fin 3) (a : ℤ → (Fin N → ℤ) → ℝ≥0∞)
    (k₀ : ℤ) (x : EuclideanSpace ℝ (Fin N)) : ℝ≥0∞ :=
  ∑' k : ℤ, if k ≤ k₀ then a k (shiftedDyadicIndex e k x) else 0

private def dyadicTail {N : ℕ} (e : Fin N → Fin 3) (a : ℤ → (Fin N → ℤ) → ℝ≥0∞)
    (k₀ k : ℤ) (x : EuclideanSpace ℝ (Fin N)) : ℝ≥0∞ :=
  ∑ j ∈ Finset.Icc k k₀, a j (shiftedDyadicIndex e j x)

private def dyadicLower {N : ℕ} (e : Fin N → Fin 3) (a : ℤ → (Fin N → ℤ) → ℝ≥0∞)
    (k : ℤ) (x : EuclideanSpace ℝ (Fin N)) : ℝ≥0∞ :=
  ∑' j : ℤ, if j < k then a j (shiftedDyadicIndex e j x) else 0

private lemma dyadicTail_eq_of_mem_cube {N : ℕ} (e : Fin N → Fin 3)
    (a : ℤ → (Fin N → ℤ) → ℝ≥0∞) (k₀ k : ℤ) {m : Fin N → ℤ}
    {x y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ shiftedDyadicCube e k m)
    (hy : y ∈ shiftedDyadicCube e k m) :
    dyadicTail e a k₀ k x = dyadicTail e a k₀ k y := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hkj : k ≤ j := (Finset.mem_Icc.mp hj).1
  have hsub : shiftedDyadicCube e k m ⊆ shiftedDyadicCube e j (shiftedDyadicIndex e j x) :=
    shiftedDyadicCube_subset_of_le hkj hx
  rw [mem_shiftedDyadicCube.mp (hsub hy)]

private lemma dyadicTail_eq_add_succ {N : ℕ} (e : Fin N → Fin 3)
    (a : ℤ → (Fin N → ℤ) → ℝ≥0∞) {k₀ k : ℤ} (hk : k ≤ k₀) {m : Fin N → ℤ}
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ shiftedDyadicCube e k m) :
    dyadicTail e a k₀ k y = a k m + dyadicTail e a k₀ (k + 1) y := by
  have hIcc : Finset.Icc k k₀ = insert k (Finset.Icc (k + 1) k₀) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hk_notMem : k ∉ Finset.Icc (k + 1) k₀ := by
    simp only [Finset.mem_Icc]
    omega
  rw [dyadicTail, hIcc, Finset.sum_insert hk_notMem, mem_shiftedDyadicCube.mp hy, dyadicTail]

private lemma dyadicSum_eq_lower_add_tail {N : ℕ} (e : Fin N → Fin 3)
    (a : ℤ → (Fin N → ℤ) → ℝ≥0∞) {k₀ k : ℤ} (hk : k ≤ k₀ + 1)
    (x : EuclideanSpace ℝ (Fin N)) :
    dyadicSum e a k₀ x = dyadicLower e a k x + dyadicTail e a k₀ k x := by
  have htail : dyadicTail e a k₀ k x =
      ∑' j : ℤ, if k ≤ j ∧ j ≤ k₀ then a j (shiftedDyadicIndex e j x) else 0 := by
    rw [dyadicTail, tsum_eq_sum (s := Finset.Icc k k₀) fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj
      simp [hj]]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).symm
    simp only [Finset.mem_Icc] at hj
    simp [hj]
  rw [dyadicSum, dyadicLower, htail, ← tsum_add]
  refine tsum_congr fun j ↦ ?_
  by_cases hjk : j < k
  · have hnot_le : ¬ k ≤ j := not_le_of_gt hjk
    have hjk0 : j ≤ k₀ := by omega
    simp [hjk, hnot_le, hjk0]
  · have hkj : k ≤ j := not_lt.mp hjk
    by_cases hj0 : j ≤ k₀
    · simp [hjk, hkj, hj0]
    · simp [hjk, hj0]

private lemma dyadicTail_le_dyadicSum {N : ℕ} (e : Fin N → Fin 3)
    (a : ℤ → (Fin N → ℤ) → ℝ≥0∞) {k₀ k : ℤ} (hk : k ≤ k₀ + 1)
    (x : EuclideanSpace ℝ (Fin N)) :
    dyadicTail e a k₀ k x ≤ dyadicSum e a k₀ x := by
  rw [dyadicSum_eq_lower_add_tail e a hk x]
  exact le_add_self

private lemma dyadicTail_antitone {N : ℕ} (e : Fin N → Fin 3)
    (a : ℤ → (Fin N → ℤ) → ℝ≥0∞) (k₀ : ℤ) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂)
    (x : EuclideanSpace ℝ (Fin N)) :
    dyadicTail e a k₀ k₂ x ≤ dyadicTail e a k₀ k₁ x :=
  Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left hk)

private lemma exists_max_dyadicTail_gt {N : ℕ} (e : Fin N → Fin 3)
    (a : ℤ → (Fin N → ℤ) → ℝ≥0∞) (k₀ : ℤ) {L : ℝ≥0∞} {x : EuclideanSpace ℝ (Fin N)}
    (hx : L < dyadicSum e a k₀ x) :
    ∃ k ≤ k₀, L < dyadicTail e a k₀ k x ∧ dyadicTail e a k₀ (k + 1) x ≤ L := by
  rw [dyadicSum, tsum_eq_iSup_sum] at hx
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp hx
  let s' : Finset ℤ := s.filter (fun j ↦ j ≤ k₀)
  have hs' : L < ∑ j ∈ s', a j (shiftedDyadicIndex e j x) := by
    refine hs.trans_le ?_
    rw [Finset.sum_filter]
  have hs'_ne : s'.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne] at hs'
  let k₁ : ℤ := s'.min' hs'_ne
  have hk₁_mem : k₁ ∈ s' := Finset.min'_mem s' hs'_ne
  have hk₁_le : k₁ ≤ k₀ := (Finset.mem_filter.mp hk₁_mem).2
  have hs'_sub : s' ⊆ Finset.Icc k₁ k₀ := fun j hj ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le s' j hj, (Finset.mem_filter.mp hj).2⟩
  have hk₁_gt : L < dyadicTail e a k₀ k₁ x :=
    hs'.trans_le (Finset.sum_le_sum_of_subset hs'_sub)
  obtain ⟨k, ⟨hk_le, hk_gt⟩, hk_max⟩ := Int.exists_greatest_of_bdd
    (P := fun j ↦ j ≤ k₀ ∧ L < dyadicTail e a k₀ j x)
    ⟨k₀, fun j hj ↦ hj.1⟩ ⟨k₁, hk₁_le, hk₁_gt⟩
  refine ⟨k, hk_le, hk_gt, ?_⟩
  by_cases hk_eq : k = k₀
  · subst hk_eq
    have hemp : Finset.Icc (k + 1) k = ∅ := Finset.Icc_eq_empty (by omega)
    rw [dyadicTail, hemp, Finset.sum_empty]
    exact zero_le
  · have hk1_le : k + 1 ≤ k₀ := by omega
    by_contra hgt
    rw [not_le] at hgt
    have hle := hk_max (k + 1) ⟨hk1_le, hgt⟩
    omega

private def dyadicStoppingSet {N : ℕ} (e : Fin N → Fin 3) (a : ℤ → (Fin N → ℤ) → ℝ≥0∞)
    (k₀ : ℤ) (L : ℝ≥0∞) : Set (ℤ × (Fin N → ℤ)) :=
  {q | q.1 ≤ k₀ ∧
    (∀ y ∈ shiftedDyadicCube e q.1 q.2, L < dyadicTail e a k₀ q.1 y) ∧
    (∀ y ∈ shiftedDyadicCube e q.1 q.2, dyadicTail e a k₀ (q.1 + 1) y ≤ L)}

private lemma dyadicStoppingSet_pairwiseDisjoint {N : ℕ} (e : Fin N → Fin 3)
    (a : ℤ → (Fin N → ℤ) → ℝ≥0∞) (k₀ : ℤ) (L : ℝ≥0∞) :
    (dyadicStoppingSet e a k₀ L).PairwiseDisjoint (fun q ↦ shiftedDyadicCube e q.1 q.2) := by
  intro q hq q' hq' hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro z hz hz'
  rcases lt_trichotomy q.1 q'.1 with hlt | heq | hgt
  · have h1 : q.1 + 1 ≤ q'.1 := by omega
    have hL1 : L < dyadicTail e a k₀ q'.1 z := hq'.2.1 z hz'
    have hL2 : dyadicTail e a k₀ q'.1 z ≤ dyadicTail e a k₀ (q.1 + 1) z :=
      dyadicTail_antitone e a k₀ h1 z
    have hL3 : dyadicTail e a k₀ (q.1 + 1) z ≤ L := hq.2.2 z hz
    exact absurd (hL1.trans_le (hL2.trans hL3)) (lt_irrefl L)
  · have hm : q.2 = q'.2 := by
      rw [mem_shiftedDyadicCube] at hz hz'
      rw [heq] at hz
      exact hz.symm.trans hz'
    exact hne (Prod.ext heq hm)
  · have h1 : q'.1 + 1 ≤ q.1 := by omega
    have hL1 : L < dyadicTail e a k₀ q.1 z := hq.2.1 z hz
    have hL2 : dyadicTail e a k₀ q.1 z ≤ dyadicTail e a k₀ (q'.1 + 1) z :=
      dyadicTail_antitone e a k₀ h1 z
    have hL3 : dyadicTail e a k₀ (q'.1 + 1) z ≤ L := hq'.2.2 z hz'
    exact absurd (hL1.trans_le (hL2.trans hL3)) (lt_irrefl L)

private lemma volume_le_mul_of_stopping_cube_bound {N : ℕ} (e : Fin N → Fin 3)
    (a : ℤ → (Fin N → ℤ) → ℝ≥0∞) (k₀ : ℤ) (L C : ℝ≥0∞)
    {B : Set (EuclideanSpace ℝ (Fin N))}
    (hB : B ⊆ {x | L < dyadicSum e a k₀ x})
    (hcube : ∀ q ∈ dyadicStoppingSet e a k₀ L,
      volume (shiftedDyadicCube e q.1 q.2 ∩ B) ≤ C * volume (shiftedDyadicCube e q.1 q.2)) :
    volume B ≤ C * volume {x | L < dyadicSum e a k₀ x} := by
  let T := dyadicStoppingSet e a k₀ L
  have hcov : B ⊆ ⋃ q : T, (shiftedDyadicCube e q.1.1 q.1.2 ∩ B) := by
    intro x hx
    obtain ⟨k, hk_le, hk_gt, hk1_le⟩ := exists_max_dyadicTail_gt e a k₀ (hB hx)
    let m : Fin N → ℤ := shiftedDyadicIndex e k x
    have hxQ : x ∈ shiftedDyadicCube e k m := mem_shiftedDyadicCube_self e k x
    have hqT : (k, m) ∈ T := by
      refine ⟨hk_le, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · rwa [← dyadicTail_eq_of_mem_cube e a k₀ k hxQ hy]
      · have hsub : shiftedDyadicCube e k m ⊆
            shiftedDyadicCube e (k + 1) (shiftedDyadicIndex e (k + 1) x) :=
          shiftedDyadicCube_subset_of_le (by omega) hxQ
        have hy1 : y ∈ shiftedDyadicCube e (k + 1) (shiftedDyadicIndex e (k + 1) x) := hsub hy
        have hx1 : x ∈ shiftedDyadicCube e (k + 1) (shiftedDyadicIndex e (k + 1) x) :=
          mem_shiftedDyadicCube_self e (k + 1) x
        rwa [← dyadicTail_eq_of_mem_cube e a k₀ (k + 1) hx1 hy1]
    exact Set.mem_iUnion.mpr ⟨⟨(k, m), hqT⟩, hxQ, hx⟩
  have hsub_gt : (⋃ q : T, shiftedDyadicCube e q.1.1 q.1.2) ⊆ {x | L < dyadicSum e a k₀ x} := by
    intro x hx
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx
    exact (q.2.2.1 x hq).trans_le (dyadicTail_le_dyadicSum e a (Int.le_add_one q.2.1) x)
  have hdisj : Pairwise (Disjoint on fun q : T ↦ shiftedDyadicCube e q.1.1 q.1.2) :=
    fun q₁ q₂ hne ↦
      dyadicStoppingSet_pairwiseDisjoint e a k₀ L q₁.2 q₂.2 (Subtype.coe_ne_coe.mpr hne)
  calc volume B
      ≤ volume (⋃ q : T, (shiftedDyadicCube e q.1.1 q.1.2 ∩ B)) := measure_mono hcov
    _ ≤ ∑' q : T, volume (shiftedDyadicCube e q.1.1 q.1.2 ∩ B) := measure_iUnion_le _
    _ ≤ ∑' q : T, C * volume (shiftedDyadicCube e q.1.1 q.1.2) :=
        tsum_le_tsum fun q ↦ hcube q.1 q.2
    _ = C * ∑' q : T, volume (shiftedDyadicCube e q.1.1 q.1.2) := ENNReal.tsum_mul_left
    _ = C * volume (⋃ q : T, shiftedDyadicCube e q.1.1 q.1.2) := by
        rw [measure_iUnion hdisj fun q ↦ measurableSet_shiftedDyadicCube e q.1.1 q.1.2]
    _ ≤ C * volume {x | L < dyadicSum e a k₀ x} := by gcongr

private lemma lt_lower_of_tail_and_two_mul_lt {N : ℕ} (e : Fin N → Fin 3)
    (a : ℤ → (Fin N → ℤ) → ℝ≥0∞) {k₀ k : ℤ} (hk_le : k ≤ k₀) {m : Fin N → ℤ}
    {lam : ℝ} (hlam : 0 < lam) (hak : a k m ≤ ENNReal.ofReal (lam / 2))
    (hk1_le : ∀ y ∈ shiftedDyadicCube e k m, dyadicTail e a k₀ (k + 1) y ≤ ENNReal.ofReal lam)
    {y : EuclideanSpace ℝ (Fin N)} (hyQ : y ∈ shiftedDyadicCube e k m)
    (hy_gt : ENNReal.ofReal (2 * lam) < dyadicSum e a k₀ y) :
    ENNReal.ofReal (lam / 2) ≤ dyadicLower e a k y := by
  have htail_k : dyadicTail e a k₀ k y ≤ ENNReal.ofReal (3 / 2 * lam) := by
    calc dyadicTail e a k₀ k y = a k m + dyadicTail e a k₀ (k + 1) y :=
          dyadicTail_eq_add_succ e a hk_le hyQ
      _ ≤ ENNReal.ofReal (lam / 2) + ENNReal.ofReal lam := add_le_add hak (hk1_le y hyQ)
      _ = ENNReal.ofReal (3 / 2 * lam) := by
          rw [← ENNReal.ofReal_add (by linarith) hlam.le]
          congr 1; ring
  have hsum_gt : ENNReal.ofReal (lam / 2) + ENNReal.ofReal (3 / 2 * lam) <
      dyadicLower e a k y + ENNReal.ofReal (3 / 2 * lam) := by
    calc ENNReal.ofReal (lam / 2) + ENNReal.ofReal (3 / 2 * lam)
        = ENNReal.ofReal (2 * lam) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1; ring
      _ < dyadicSum e a k₀ y := hy_gt
      _ = dyadicLower e a k y + dyadicTail e a k₀ k y :=
          dyadicSum_eq_lower_add_tail e a (by omega) y
      _ ≤ dyadicLower e a k y + ENNReal.ofReal (3 / 2 * lam) := add_le_add le_rfl htail_k
  exact ((ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp hsum_gt).le

end StoppingTime

/-! ### 2. Good-$\lambda$ Decay for `dyadicRieszPotential` -/

section RieszGoodLambda

private lemma dyadicRieszPotential_eq_dyadicSum {N : ℕ} (e : Fin N → Fin 3) {p R_cut : ℝ}
    {k₀ : ℤ} (hk₀ : (2 : ℝ) ^ k₀ ≤ R_cut ∧ R_cut < (2 : ℝ) ^ (k₀ + 1))
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    dyadicRieszPotential e p R_cut ν x =
      dyadicSum e
        (fun k m ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * ν (shiftedDyadicCube e k m))
        k₀ x := by
  rw [dyadicRieszPotential_def, dyadicSum]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : k ≤ k₀
  · have hk' : (2 : ℝ) ^ k ≤ R_cut := (zpow_le_iff_le_of_mem_Ico hk₀ k).mpr hk
    simp [hk, hk']
  · have hk' : ¬ (2 : ℝ) ^ k ≤ R_cut := fun h ↦ hk ((zpow_le_iff_le_of_mem_Ico hk₀ k).mp h)
    simp [hk, hk']

private lemma dyadicLower_riesz_eq_restrict {N : ℕ} (e : Fin N → Fin 3) {p : ℝ}
    (ν : Measure (EuclideanSpace ℝ (Fin N))) {k : ℤ} {m : Fin N → ℤ}
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ shiftedDyadicCube e k m) :
    dyadicLower e
        (fun j m' ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ (p - (N : ℝ))) * ν (shiftedDyadicCube e j m'))
        k y =
      dyadicRieszPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict (shiftedDyadicCube e k m)) y := by
  rw [dyadicLower, dyadicRieszPotential_def]
  refine tsum_congr fun j ↦ ?_
  have hj_iff : j < k ↔ (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k - 1) := by
    rw [zpow_le_zpow_iff_right₀ one_lt_two]
    omega
  by_cases hj : j < k
  · have hj' : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k - 1) := hj_iff.mp hj
    have hsub : shiftedDyadicCube e j (shiftedDyadicIndex e j y) ⊆ shiftedDyadicCube e k m := by
      rw [← mem_shiftedDyadicCube.mp hy]
      exact shiftedDyadicCube_subset_of_le hj.le (mem_shiftedDyadicCube_self e j y)
    simp only [hj, hj', ↓reduceIte]
    rw [Measure.restrict_apply (measurableSet_shiftedDyadicCube e j _), Set.inter_eq_left.mpr hsub]
  · have hj' : ¬ (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k - 1) := fun h ↦ hj (hj_iff.mpr h)
    simp [hj, hj']

/-- Good-$\lambda$ measure decay inequality for `dyadicRieszPotential` controlled by
`dyadicFracMax` on a single shifted dyadic grid `e`. -/
theorem dyadicRieszPotential_goodLambda {N : ℕ} (e : Fin N → Fin 3) {p R_cut : ℝ}
    (hp : 0 < p) (hR : 0 < R_cut) (ν : Measure (EuclideanSpace ℝ (Fin N)))
    {lam gamma : ℝ} (hlam : 0 < lam) (hgamma0 : 0 < gamma)
    (hgamma1 : gamma ≤ 1 / 2) :
    volume {x | ENNReal.ofReal (2 * lam) < dyadicRieszPotential e p R_cut ν x ∧
        dyadicFracMax e p R_cut ν x ≤ ENNReal.ofReal (gamma * lam)} ≤
      ENNReal.ofReal (2 / (1 - (2 : ℝ) ^ (-p)) * gamma) *
        volume {x | ENNReal.ofReal lam < dyadicRieszPotential e p R_cut ν x} := by
  obtain ⟨k₀, hk₀⟩ := exists_mem_Ico_zpow hR one_lt_two
  let a : ℤ → (Fin N → ℤ) → ℝ≥0∞ := fun k m ↦
    ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * ν (shiftedDyadicCube e k m)
  have heq_sum : ∀ x, dyadicRieszPotential e p R_cut ν x = dyadicSum e a k₀ x :=
    dyadicRieszPotential_eq_dyadicSum e hk₀ ν
  simp_rw [heq_sum]
  let B : Set (EuclideanSpace ℝ (Fin N)) :=
    {x | ENNReal.ofReal (2 * lam) < dyadicSum e a k₀ x ∧
      dyadicFracMax e p R_cut ν x ≤ ENNReal.ofReal (gamma * lam)}
  refine volume_le_mul_of_stopping_cube_bound e a k₀ (ENNReal.ofReal lam)
    (ENNReal.ofReal (2 / (1 - (2 : ℝ) ^ (-p)) * gamma)) ?_ ?_
  · intro x hx
    have hlt : ENNReal.ofReal lam < ENNReal.ofReal (2 * lam) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact hlt.trans hx.1
  · rintro ⟨k, m⟩ ⟨hk_le, _, hk1_le⟩
    let Q : Set (EuclideanSpace ℝ (Fin N)) := shiftedDyadicCube e k m
    change volume (Q ∩ B) ≤ ENNReal.ofReal (2 / (1 - (2 : ℝ) ^ (-p)) * gamma) * volume Q
    by_cases hne : (Q ∩ B).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
      exact zero_le
    obtain ⟨y₀, hy₀Q, hy₀B⟩ := hne
    have hak : a k m ≤ ENNReal.ofReal (gamma * lam) := by
      have h2k_le : (2 : ℝ) ^ k ≤ R_cut := (zpow_le_iff_le_of_mem_Ico hk₀ k).mpr hk_le
      have hy₀_idx : shiftedDyadicIndex e k y₀ = m := mem_shiftedDyadicCube.mp hy₀Q
      calc a k m = ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
            ν (shiftedDyadicCube e k (shiftedDyadicIndex e k y₀)) := by rw [hy₀_idx]
        _ ≤ dyadicFracMax e p R_cut ν y₀ := by
            rw [dyadicFracMax_def]
            exact le_iSup₂_of_le k h2k_le le_rfl
        _ ≤ ENNReal.ofReal (gamma * lam) := hy₀B.2
    have hak_half : a k m ≤ ENNReal.ofReal (lam / 2) :=
      hak.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
    have hlower : ∀ y ∈ Q ∩ B,
        ENNReal.ofReal (lam / 2) ≤
          dyadicRieszPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y := by
      intro y ⟨hyQ, hyB⟩
      rw [← dyadicLower_riesz_eq_restrict e ν hyQ]
      exact lt_lower_of_tail_and_two_mul_lt e a hk_le hlam hak_half hk1_le hyQ hyB.1
    have hmarkov : ENNReal.ofReal (lam / 2) * volume (Q ∩ B) ≤
        ∫⁻ y in Q, dyadicRieszPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y ∂volume := by
      have hsub_meas : Q ∩ B ⊆ {y | ENNReal.ofReal (lam / 2) ≤
          dyadicRieszPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y} ∩ Q :=
        fun y hy ↦ ⟨hlower y hy, hy.1⟩
      calc ENNReal.ofReal (lam / 2) * volume (Q ∩ B)
          ≤ ENNReal.ofReal (lam / 2) * (volume.restrict Q) {y | ENNReal.ofReal (lam / 2) ≤
              dyadicRieszPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y} := by
            refine mul_le_mul' le_rfl ?_
            rw [Measure.restrict_apply (measurableSet_le measurable_const
              (measurable_dyadicRieszPotential e p _ _))]
            exact measure_mono hsub_meas
        _ ≤ ∫⁻ y in Q, dyadicRieszPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y ∂volume :=
            mul_meas_ge_le_lintegral₀ (measurable_dyadicRieszPotential e p _ _).aemeasurable _
    have h2km : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := zpow_pos two_pos (k - 1)
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
    have h1m : 0 < 1 - (2 : ℝ) ^ (-p) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp))
    have hint : ∫⁻ y in Q, dyadicRieszPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y ∂volume ≤
        ENNReal.ofReal (1 / (1 - (2 : ℝ) ^ (-p)) * (gamma * lam)) * volume Q := by
      have hpow_le : ((2 : ℝ) ^ (k - 1)) ^ p ≤ ((2 : ℝ) ^ k) ^ p :=
        Real.rpow_le_rpow h2km.le (zpow_le_zpow_right₀ one_le_two (by omega)) hp.le
      calc ∫⁻ y in Q, dyadicRieszPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y ∂volume
          ≤ ∫⁻ y, dyadicRieszPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y ∂volume :=
            setLIntegral_le_lintegral _ _
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (k - 1)) ^ p / (1 - (2 : ℝ) ^ (-p))) *
              (ν.restrict Q) Set.univ := lintegral_dyadicRieszPotential_le e hp h2km _
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ p / (1 - (2 : ℝ) ^ (-p))) * ν Q := by
            rw [Measure.restrict_apply_univ]
            gcongr
        _ = ENNReal.ofReal (1 / (1 - (2 : ℝ) ^ (-p))) * (volume Q * a k m) := by
            rw [volume_shiftedDyadicCube]
            dsimp only [a]
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [← Real.rpow_natCast ((2 : ℝ) ^ k) N, mul_assoc, ← Real.rpow_add h2k]
            ring_nf
        _ ≤ ENNReal.ofReal (1 / (1 - (2 : ℝ) ^ (-p))) *
              (volume Q * ENNReal.ofReal (gamma * lam)) := by gcongr
        _ = ENNReal.ofReal (1 / (1 - (2 : ℝ) ^ (-p)) * (gamma * lam)) * volume Q := by
            rw [mul_comm (volume Q), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hlam2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (lam / 2) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    calc volume (Q ∩ B)
        = (ENNReal.ofReal (lam / 2))⁻¹ * (ENNReal.ofReal (lam / 2) * volume (Q ∩ B)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hlam2_pos.ne' ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (lam / 2))⁻¹ *
            (ENNReal.ofReal (1 / (1 - (2 : ℝ) ^ (-p)) * (gamma * lam)) * volume Q) :=
          mul_le_mul' le_rfl (hmarkov.trans hint)
      _ = ENNReal.ofReal (2 / (1 - (2 : ℝ) ^ (-p)) * gamma) * volume Q := by
          rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp [hlam.ne']

end RieszGoodLambda

/-! ### 3. Good-$\lambda$ Decay for `dyadicWolffGridPotential` -/

section WolffGoodLambda

private lemma rpow_tsum_le_tsum_rpow {α : Type*} (f : α → ℝ≥0∞) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑' i, f i) ^ r ≤ ∑' i, f i ^ r := by
  have hfin : ∀ s : Finset α, (∑ i ∈ s, f i) ^ r ≤ ∑ i ∈ s, f i ^ r := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos hr0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hr0.le hr1).trans (add_le_add le_rfl ih)
  have htend : Tendsto (fun s : Finset α ↦ (∑ i ∈ s, f i) ^ r) atTop (𝓝 ((∑' i, f i) ^ r)) :=
    (ENNReal.continuous_rpow_const.continuousAt.tendsto).comp CompleteLattice.summable.hasSum
  exact le_of_tendsto htend (Eventually.of_forall fun s ↦ (hfin s).trans (sum_le_tsum s))

private lemma dyadicWolffGridPotential_eq_dyadicSum {N : ℕ} (e : Fin N → Fin 3) {p R_cut : ℝ}
    {k₀ : ℤ} (hk₀ : (2 : ℝ) ^ k₀ ≤ R_cut ∧ R_cut < (2 : ℝ) ^ (k₀ + 1))
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    dyadicWolffGridPotential e p R_cut ν x =
      dyadicSum e
        (fun k m ↦ (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
          ν (shiftedDyadicCube e k m)) ^ (1 / (p - 1)))
        k₀ x := by
  rw [dyadicWolffGridPotential_def, dyadicSum]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : k ≤ k₀
  · have hk' : (2 : ℝ) ^ k ≤ R_cut := (zpow_le_iff_le_of_mem_Ico hk₀ k).mpr hk
    simp [hk, hk']
  · have hk' : ¬ (2 : ℝ) ^ k ≤ R_cut := fun h ↦ hk ((zpow_le_iff_le_of_mem_Ico hk₀ k).mp h)
    simp [hk, hk']

private lemma dyadicLower_wolff_eq_restrict {N : ℕ} (e : Fin N → Fin 3) {p : ℝ}
    (ν : Measure (EuclideanSpace ℝ (Fin N))) {k : ℤ} {m : Fin N → ℤ}
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ shiftedDyadicCube e k m) :
    dyadicLower e
        (fun j m' ↦ (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (p - (N : ℝ))) *
          ν (shiftedDyadicCube e j m')) ^ (1 / (p - 1)))
        k y =
      dyadicWolffGridPotential e p ((2 : ℝ) ^ (k - 1))
        (ν.restrict (shiftedDyadicCube e k m)) y := by
  rw [dyadicLower, dyadicWolffGridPotential_def]
  refine tsum_congr fun j ↦ ?_
  have hj_iff : j < k ↔ (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k - 1) := by
    rw [zpow_le_zpow_iff_right₀ one_lt_two]
    omega
  by_cases hj : j < k
  · have hj' : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k - 1) := hj_iff.mp hj
    have hsub : shiftedDyadicCube e j (shiftedDyadicIndex e j y) ⊆ shiftedDyadicCube e k m := by
      rw [← mem_shiftedDyadicCube.mp hy]
      exact shiftedDyadicCube_subset_of_le hj.le (mem_shiftedDyadicCube_self e j y)
    simp only [hj, hj', ↓reduceIte]
    rw [Measure.restrict_apply (measurableSet_shiftedDyadicCube e j _), Set.inter_eq_left.mpr hsub]
  · have hj' : ¬ (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k - 1) := fun h ↦ hj (hj_iff.mpr h)
    simp [hj, hj']

private lemma finite_shiftedDyadicCube_subset {N : ℕ} (e : Fin N → Fin 3) {j k : ℤ}
    (m : Fin N → ℤ) :
    {m' : Fin N → ℤ | shiftedDyadicCube e j m' ⊆ shiftedDyadicCube e k m}.Finite := by
  let L : Fin N → ℤ := fun i ↦ ⌊((m i : ℝ) * (2 : ℝ) ^ (k - j))⌋ - 2
  let U : Fin N → ℤ := fun i ↦ ⌈((m i : ℝ) + 2) * (2 : ℝ) ^ (k - j)⌉ + 2
  have hpi : {m' : Fin N → ℤ | ∀ i, m' i ∈ Set.Icc (L i) (U i)}.Finite :=
    Set.Finite.pi' fun i ↦ Set.finite_Icc (L i) (U i)
  refine hpi.subset fun m' hm' i ↦ ?_
  obtain ⟨z, hz⟩ := shiftedDyadicCube_nonempty e j m'
  have hzQ : z ∈ shiftedDyadicCube e k m := hm' hz
  rw [mem_shiftedDyadicCube_iff_Ico] at hz hzQ
  have hzi := hz i
  have hzQi := hzQ i
  have hsj0 : 0 ≤ shiftFrac (e i) j := shiftFrac_nonneg (e i) j
  have hsj1 : shiftFrac (e i) j < 1 := shiftFrac_lt_one (e i) j
  have hsk0 : 0 ≤ shiftFrac (e i) k := shiftFrac_nonneg (e i) k
  have hsk1 : shiftFrac (e i) k < 1 := shiftFrac_lt_one (e i) k
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (two_pos : (0 : ℝ) < 2) j
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (two_pos : (0 : ℝ) < 2) k
  have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - j) * (2 : ℝ) ^ j := by
    rw [← zpow_add₀ two_ne_zero, sub_add_cancel]
  have hlo_mul : (m i : ℝ) * (2 : ℝ) ^ (k - j) * (2 : ℝ) ^ j < ((m' i : ℝ) + 2) * (2 : ℝ) ^ j := by
    calc (m i : ℝ) * (2 : ℝ) ^ (k - j) * (2 : ℝ) ^ j = (m i : ℝ) * (2 : ℝ) ^ k := by
          rw [mul_assoc, h2k]
      _ ≤ ((m i : ℝ) + shiftFrac (e i) k) * (2 : ℝ) ^ k := by nlinarith
      _ ≤ z i := hzQi.1
      _ < ((m' i : ℝ) + 1 + shiftFrac (e i) j) * (2 : ℝ) ^ j := hzi.2
      _ < ((m' i : ℝ) + 2) * (2 : ℝ) ^ j := by nlinarith
  have hhi_mul : (m' i : ℝ) * (2 : ℝ) ^ j < ((m i : ℝ) + 2) * (2 : ℝ) ^ (k - j) * (2 : ℝ) ^ j := by
    calc (m' i : ℝ) * (2 : ℝ) ^ j
        ≤ ((m' i : ℝ) + shiftFrac (e i) j) * (2 : ℝ) ^ j := by nlinarith
      _ ≤ z i := hzi.1
      _ < ((m i : ℝ) + 1 + shiftFrac (e i) k) * (2 : ℝ) ^ k := hzQi.2
      _ < ((m i : ℝ) + 2) * (2 : ℝ) ^ k := by nlinarith
      _ = ((m i : ℝ) + 2) * (2 : ℝ) ^ (k - j) * (2 : ℝ) ^ j := by rw [mul_assoc, h2k]
  have hlo : (m i : ℝ) * (2 : ℝ) ^ (k - j) - 2 < (m' i : ℝ) := by
    linarith [(mul_lt_mul_iff_left₀ h2j).mp hlo_mul]
  have hhi : (m' i : ℝ) < ((m i : ℝ) + 2) * (2 : ℝ) ^ (k - j) :=
    (mul_lt_mul_iff_left₀ h2j).mp hhi_mul
  refine ⟨?_, ?_⟩
  · have hfl : (⌊(m i : ℝ) * (2 : ℝ) ^ (k - j)⌋ : ℝ) ≤ (m i : ℝ) * (2 : ℝ) ^ (k - j) :=
      Int.floor_le _
    have hlt_r : (L i : ℝ) < (m' i : ℝ) := by
      simp only [L, Int.cast_sub, Int.cast_ofNat]
      linarith
    exact_mod_cast hlt_r.le
  · have hcl : ((m i : ℝ) + 2) * (2 : ℝ) ^ (k - j) ≤ ⌈((m i : ℝ) + 2) * (2 : ℝ) ^ (k - j)⌉ :=
      Int.le_ceil _
    have hlt_r : (m' i : ℝ) < (U i : ℝ) := by
      simp only [U, Int.cast_add, Int.cast_ofNat]
      linarith
    exact_mod_cast hlt_r.le

private lemma rpow_shiftedDyadicCube_coeff {N n : ℕ} {p : ℝ} (hp : 2 < p) {j k : ℤ}
    (hkj_nat : k = j + (n : ℤ)) :
    let θ : ℝ := 1 / (p - 1)
    ((2 : ℝ) ^ j) ^ N * (((2 : ℝ) ^ j) ^ (p - (N : ℝ))) ^ θ * ((2 : ℝ) ^ (n * N)) ^ (1 - θ) =
      ((2 : ℝ) ^ (-(p / (p - 1)))) ^ n * ((2 : ℝ) ^ k) ^ N *
        (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) ^ θ := by
  intro θ
  have hj_rpow : (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_intCast 2 j).symm
  have hk_rpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_intCast 2 k).symm
  have ha1 : ((2 : ℝ) ^ j) ^ N = (2 : ℝ) ^ ((j : ℝ) * N) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ j) N, hj_rpow, ← Real.rpow_mul zero_le_two]
  have ha2 : (((2 : ℝ) ^ j) ^ (p - (N : ℝ))) ^ θ = (2 : ℝ) ^ ((j : ℝ) * (p - N) * θ) := by
    rw [hj_rpow, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, mul_assoc]
  have ha3 : ((2 : ℝ) ^ (n * N)) ^ (1 - θ) = (2 : ℝ) ^ (((n * N : ℕ) : ℝ) * (1 - θ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (n * N), ← Real.rpow_mul zero_le_two]
  have hb1 : ((2 : ℝ) ^ (-(p / (p - 1)))) ^ n = (2 : ℝ) ^ (-(p / (p - 1)) * n) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(p / (p - 1)))) n, ← Real.rpow_mul zero_le_two]
  have hb2 : ((2 : ℝ) ^ k) ^ N = (2 : ℝ) ^ ((k : ℝ) * N) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ k) N, hk_rpow, ← Real.rpow_mul zero_le_two]
  have hb3 : (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) ^ θ = (2 : ℝ) ^ ((k : ℝ) * (p - N) * θ) := by
    rw [hk_rpow, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, mul_assoc]
  rw [ha1, ha2, ha3, hb1, hb2, hb3, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
    ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  congr 1
  have hkj_real : (k : ℝ) = (j : ℝ) + (n : ℝ) := by exact_mod_cast hkj_nat
  rw [hkj_real]
  dsimp only [θ]
  push_cast
  field_simp [show p - 1 ≠ 0 by linarith]
  ring

private lemma lintegral_shiftedDyadicCube_rpow_le {N : ℕ} (e : Fin N → Fin 3) {p : ℝ}
    (hp : 2 < p) (ν : Measure (EuclideanSpace ℝ (Fin N))) {j k : ℤ} (hjk : j < k)
    (m : Fin N → ℤ) :
    ∫⁻ y in shiftedDyadicCube e k m,
        (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (p - (N : ℝ))) *
          ν (shiftedDyadicCube e j (shiftedDyadicIndex e j y))) ^ (1 / (p - 1)) ∂volume ≤
      ENNReal.ofReal (((2 : ℝ) ^ (-(p / (p - 1)))) ^ (k - j).toNat) *
        volume (shiftedDyadicCube e k m) *
        (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
          ν (shiftedDyadicCube e k m)) ^ (1 / (p - 1)) := by
  let Q := shiftedDyadicCube e k m
  let θ : ℝ := 1 / (p - 1)
  have hp1 : 1 < p - 1 := by linarith
  have hθ_pos : 0 < θ := div_pos zero_lt_one (by linarith)
  have hS_fin := finite_shiftedDyadicCube_subset e (j := j) (k := k) m
  let F : Finset (Fin N → ℤ) := hS_fin.toFinset
  have hF_iff : ∀ m', m' ∈ F ↔ shiftedDyadicCube e j m' ⊆ Q := fun m' ↦
    hS_fin.mem_toFinset
  have hQ_eq : Q = ⋃ m' ∈ F, shiftedDyadicCube e j m' := by
    ext y
    simp only [Set.mem_iUnion, hF_iff]
    constructor
    · intro hy
      exact ⟨shiftedDyadicIndex e j y, shiftedDyadicCube_subset_of_le hjk.le
        (mem_shiftedDyadicCube_self e j y) |>.trans fun z hz ↦ by
          rwa [mem_shiftedDyadicCube.mp hy] at hz, mem_shiftedDyadicCube_self e j y⟩
    · rintro ⟨m', hm', hy⟩
      exact hm' hy
  have hdisj : (F : Set (Fin N → ℤ)).PairwiseDisjoint (shiftedDyadicCube e j) :=
    fun _ _ _ _ hne ↦ disjoint_shiftedDyadicCube.mpr hne
  let n : ℕ := (k - j).toNat
  have hkj_nat : k = j + (n : ℤ) := by
    have hn : ((k - j).toNat : ℤ) = k - j := Int.toNat_of_nonneg (by omega)
    dsimp only [n]
    omega
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (two_pos : (0 : ℝ) < 2) j
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (two_pos : (0 : ℝ) < 2) k
  have hcard : (F.card : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ (n * N)) := by
    have hvol_eq : ENNReal.ofReal (((2 : ℝ) ^ j) ^ N) * (F.card : ℝ≥0∞) =
        ENNReal.ofReal (((2 : ℝ) ^ j) ^ N) * ENNReal.ofReal ((2 : ℝ) ^ (n * N)) := by
      calc ENNReal.ofReal (((2 : ℝ) ^ j) ^ N) * (F.card : ℝ≥0∞)
          = ∑ _m' ∈ F, volume (shiftedDyadicCube e j _m') := by
            simp_rw [volume_shiftedDyadicCube, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = volume (⋃ m' ∈ F, shiftedDyadicCube e j m') :=
            (measure_biUnion_finset hdisj fun m' _ ↦ measurableSet_shiftedDyadicCube e j m').symm
        _ = volume Q := by rw [← hQ_eq]
        _ = ENNReal.ofReal (((2 : ℝ) ^ k) ^ N) := volume_shiftedDyadicCube e k m
        _ = ENNReal.ofReal (((2 : ℝ) ^ j) ^ N) * ENNReal.ofReal ((2 : ℝ) ^ (n * N)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [hkj_nat, zpow_add₀ two_ne_zero, zpow_natCast, mul_pow, ← pow_mul]
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (((2 : ℝ) ^ j) ^ N) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact (ENNReal.mul_right_inj hpos.ne' ENNReal.ofReal_ne_top).mp hvol_eq
  have hnu_sum : ∑ m' ∈ F, ν (shiftedDyadicCube e j m') = ν Q := by
    rw [← measure_biUnion_finset hdisj fun m' _ ↦ measurableSet_shiftedDyadicCube e j m', ← hQ_eq]
  have hholder : ∑ m' ∈ F, ν (shiftedDyadicCube e j m') ^ θ ≤
      ν Q ^ θ * (F.card : ℝ≥0∞) ^ (1 - θ) := by
    let p₁ : ℝ := p - 1
    let q₁ : ℝ := p₁ / (p₁ - 1)
    have hpq : p₁.HolderConjugate q₁ := .conjExponent hp1
    have h1_p : 1 / p₁ = θ := rfl
    have h1_q : 1 / q₁ = 1 - θ := by
      have hsum := hpq.inv_add_inv_eq_one
      rw [← one_div, ← one_div, h1_p] at hsum
      linarith
    have hle := ENNReal.inner_le_Lp_mul_Lq F
      (fun m' ↦ ν (shiftedDyadicCube e j m') ^ θ) (fun _ ↦ (1 : ℝ≥0∞)) hpq
    simp only [mul_one, ENNReal.one_rpow, Finset.sum_const, nsmul_eq_mul, h1_p, h1_q] at hle
    refine hle.trans_eq ?_
    congr 2
    · rw [← hnu_sum]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
  have hsplit_int :
      ∫⁻ y in Q,
          (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (p - (N : ℝ))) *
            ν (shiftedDyadicCube e j (shiftedDyadicIndex e j y))) ^ θ ∂volume =
        ∑ m' ∈ F, ENNReal.ofReal (((2 : ℝ) ^ j) ^ N) *
          (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (p - (N : ℝ))) *
            ν (shiftedDyadicCube e j m')) ^ θ := by
    rw [hQ_eq, lintegral_biUnion_finset hdisj fun m' _ ↦ measurableSet_shiftedDyadicCube e j m']
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    have hcongr : ∫⁻ y in shiftedDyadicCube e j m',
        (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (p - (N : ℝ))) *
          ν (shiftedDyadicCube e j (shiftedDyadicIndex e j y))) ^ θ ∂volume =
        ∫⁻ _y in shiftedDyadicCube e j m',
          (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (p - (N : ℝ))) *
            ν (shiftedDyadicCube e j m')) ^ θ ∂volume :=
      setLIntegral_congr_fun (measurableSet_shiftedDyadicCube e j m') fun y hy ↦ by
        rw [mem_shiftedDyadicCube.mp hy]
    rw [hcongr, setLIntegral_const, volume_shiftedDyadicCube, mul_comm]
  have hof_j : (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (p - (N : ℝ)))) ^ θ =
      ENNReal.ofReal ((((2 : ℝ) ^ j) ^ (p - (N : ℝ))) ^ θ) :=
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h2j _)
  have hof_k : (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ)))) ^ θ =
      ENNReal.ofReal ((((2 : ℝ) ^ k) ^ (p - (N : ℝ))) ^ θ) :=
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h2k _)
  have hof_card : (ENNReal.ofReal ((2 : ℝ) ^ (n * N))) ^ (1 - θ) =
      ENNReal.ofReal (((2 : ℝ) ^ (n * N)) ^ (1 - θ)) :=
    ENNReal.ofReal_rpow_of_pos (by positivity)
  calc ∫⁻ y in Q,
        (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (p - (N : ℝ))) *
          ν (shiftedDyadicCube e j (shiftedDyadicIndex e j y))) ^ θ ∂volume
      = ENNReal.ofReal (((2 : ℝ) ^ j) ^ N) *
          (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (p - (N : ℝ)))) ^ θ *
            ∑ m' ∈ F, ν (shiftedDyadicCube e j m') ^ θ := by
          rw [hsplit_int]
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le, ← mul_assoc, ← Finset.mul_sum]
    _ ≤ ENNReal.ofReal (((2 : ℝ) ^ j) ^ N) *
          (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (p - (N : ℝ)))) ^ θ *
            (ν Q ^ θ * (F.card : ℝ≥0∞) ^ (1 - θ)) := by gcongr
    _ = ENNReal.ofReal (((2 : ℝ) ^ (-(p / (p - 1)))) ^ n) * volume Q *
          (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * ν Q) ^ θ := by
          rw [hcard, volume_shiftedDyadicCube,
            ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le, hof_j, hof_k, hof_card]
          have hreorder :
              ENNReal.ofReal (((2 : ℝ) ^ j) ^ N) *
                  ENNReal.ofReal ((((2 : ℝ) ^ j) ^ (p - (N : ℝ))) ^ θ) *
                  (ν Q ^ θ * ENNReal.ofReal (((2 : ℝ) ^ (n * N)) ^ (1 - θ))) =
                (ENNReal.ofReal (((2 : ℝ) ^ j) ^ N) *
                  ENNReal.ofReal ((((2 : ℝ) ^ j) ^ (p - (N : ℝ))) ^ θ) *
                  ENNReal.ofReal (((2 : ℝ) ^ (n * N)) ^ (1 - θ))) * ν Q ^ θ := by ring
          have hreorder2 :
              ENNReal.ofReal (((2 : ℝ) ^ (-(p / (p - 1)))) ^ n) *
                  ENNReal.ofReal (((2 : ℝ) ^ k) ^ N) *
                  (ENNReal.ofReal ((((2 : ℝ) ^ k) ^ (p - (N : ℝ))) ^ θ) * ν Q ^ θ) =
                (ENNReal.ofReal (((2 : ℝ) ^ (-(p / (p - 1)))) ^ n) *
                  ENNReal.ofReal (((2 : ℝ) ^ k) ^ N) *
                  ENNReal.ofReal ((((2 : ℝ) ^ k) ^ (p - (N : ℝ))) ^ θ)) * ν Q ^ θ := by ring
          rw [hreorder, hreorder2]
          congr 1
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            rpow_shiftedDyadicCube_coeff hp hkj_nat]

private lemma dyadicWolffGridPotential_goodLambda_cube_le_two {N : ℕ} (e : Fin N → Fin 3)
    {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (ν : Measure (EuclideanSpace ℝ (Fin N)))
    {lam gamma : ℝ} (hlam : 0 < lam) (hgamma0 : 0 < gamma)
    {k : ℤ} {m : Fin N → ℤ} {B : Set (EuclideanSpace ℝ (Fin N))}
    (hak : (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
      ν (shiftedDyadicCube e k m)) ^ (1 / (p - 1)) ≤ ENNReal.ofReal (gamma * lam))
    (hlower : ∀ y ∈ shiftedDyadicCube e k m ∩ B,
      ENNReal.ofReal (lam / 2) ≤
        dyadicWolffGridPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict (shiftedDyadicCube e k m)) y) :
    volume (shiftedDyadicCube e k m ∩ B) ≤
      ENNReal.ofReal (2 ^ (p - 1) / (1 - (2 : ℝ) ^ (-p)) * gamma ^ (p - 1)) *
        volume (shiftedDyadicCube e k m) := by
  let Q := shiftedDyadicCube e k m
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hp1_le : p - 1 ≤ 1 := by linarith
  have hlower_riesz : ∀ y ∈ Q ∩ B,
      ENNReal.ofReal ((lam / 2) ^ (p - 1)) ≤
        dyadicRieszPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y := by
    intro y hy
    have h1 : ENNReal.ofReal ((lam / 2) ^ (p - 1)) ≤
        dyadicWolffGridPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y ^ (p - 1) := by
      rw [← ENNReal.ofReal_rpow_of_pos (x := lam / 2) (by positivity)]
      exact ENNReal.rpow_le_rpow (hlower y hy) hp1_pos.le
    refine h1.trans ?_
    rw [dyadicWolffGridPotential_def, dyadicRieszPotential_def]
    refine (rpow_tsum_le_tsum_rpow _ hp1_pos hp1_le).trans (tsum_le_tsum fun j ↦ ?_)
    split_ifs
    · rw [← ENNReal.rpow_mul, one_div_mul_cancel hp1_pos.ne', ENNReal.rpow_one]
    · rw [ENNReal.zero_rpow_of_pos hp1_pos]
  have hmarkov : ENNReal.ofReal ((lam / 2) ^ (p - 1)) * volume (Q ∩ B) ≤
      ∫⁻ y in Q, dyadicRieszPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y ∂volume := by
    have hsub_meas : Q ∩ B ⊆ {y | ENNReal.ofReal ((lam / 2) ^ (p - 1)) ≤
        dyadicRieszPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y} ∩ Q :=
      fun y hy ↦ ⟨hlower_riesz y hy, hy.1⟩
    calc ENNReal.ofReal ((lam / 2) ^ (p - 1)) * volume (Q ∩ B)
        ≤ ENNReal.ofReal ((lam / 2) ^ (p - 1)) * (volume.restrict Q)
            {y | ENNReal.ofReal ((lam / 2) ^ (p - 1)) ≤
              dyadicRieszPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y} := by
          refine mul_le_mul' le_rfl ?_
          rw [Measure.restrict_apply (measurableSet_le measurable_const
            (measurable_dyadicRieszPotential e p _ _))]
          exact measure_mono hsub_meas
      _ ≤ ∫⁻ y in Q, dyadicRieszPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y ∂volume :=
          mul_meas_ge_le_lintegral₀ (measurable_dyadicRieszPotential e p _ _).aemeasurable _
  have h2km : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := zpow_pos two_pos (k - 1)
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have h1m : 0 < 1 - (2 : ℝ) ^ (-p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (by linarith)))
  have hak_p1 : ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * ν Q ≤
      ENNReal.ofReal ((gamma * lam) ^ (p - 1)) := by
    have hpow := ENNReal.rpow_le_rpow hak hp1_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp1_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos (by positivity)] at hpow
    exact hpow
  have hint : ∫⁻ y in Q, dyadicRieszPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y ∂volume ≤
      ENNReal.ofReal (1 / (1 - (2 : ℝ) ^ (-p)) * (gamma * lam) ^ (p - 1)) * volume Q := by
    have hpow_le : ((2 : ℝ) ^ (k - 1)) ^ p ≤ ((2 : ℝ) ^ k) ^ p :=
      Real.rpow_le_rpow h2km.le (zpow_le_zpow_right₀ one_le_two (by omega)) (by linarith)
    calc ∫⁻ y in Q, dyadicRieszPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y ∂volume
        ≤ ∫⁻ y, dyadicRieszPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y ∂volume :=
          setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (k - 1)) ^ p / (1 - (2 : ℝ) ^ (-p))) *
            (ν.restrict Q) Set.univ :=
          lintegral_dyadicRieszPotential_le e (by linarith) h2km _
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ p / (1 - (2 : ℝ) ^ (-p))) * ν Q := by
          rw [Measure.restrict_apply_univ]
          gcongr
      _ = ENNReal.ofReal (1 / (1 - (2 : ℝ) ^ (-p))) *
            (volume Q * (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * ν Q)) := by
          rw [volume_shiftedDyadicCube, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [← Real.rpow_natCast ((2 : ℝ) ^ k) N, mul_assoc, ← Real.rpow_add h2k]
          ring_nf
      _ ≤ ENNReal.ofReal (1 / (1 - (2 : ℝ) ^ (-p))) *
            (volume Q * ENNReal.ofReal ((gamma * lam) ^ (p - 1))) := by gcongr
      _ = ENNReal.ofReal (1 / (1 - (2 : ℝ) ^ (-p)) * (gamma * lam) ^ (p - 1)) * volume Q := by
          rw [mul_comm (volume Q), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hlam2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((lam / 2) ^ (p - 1)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  calc volume (Q ∩ B)
      = (ENNReal.ofReal ((lam / 2) ^ (p - 1)))⁻¹ *
          (ENNReal.ofReal ((lam / 2) ^ (p - 1)) * volume (Q ∩ B)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hlam2_pos.ne' ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal ((lam / 2) ^ (p - 1)))⁻¹ *
          (ENNReal.ofReal (1 / (1 - (2 : ℝ) ^ (-p)) * (gamma * lam) ^ (p - 1)) * volume Q) :=
        mul_le_mul' le_rfl (hmarkov.trans hint)
    _ = ENNReal.ofReal (2 ^ (p - 1) / (1 - (2 : ℝ) ^ (-p)) * gamma ^ (p - 1)) * volume Q := by
        rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [Real.div_rpow hlam.le zero_le_two, Real.mul_rpow hgamma0.le hlam.le]
        have hlam_p : (lam ^ (p - 1)) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
        have h2_p : ((2 : ℝ) ^ (p - 1)) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
        field_simp [hlam_p, h2_p]

private lemma dyadicWolffGridPotential_goodLambda_cube_two_lt {N : ℕ} (e : Fin N → Fin 3)
    {p : ℝ} (hp2 : 2 < p) (ν : Measure (EuclideanSpace ℝ (Fin N)))
    {lam gamma : ℝ} (hlam : 0 < lam)
    {k : ℤ} {m : Fin N → ℤ} {B : Set (EuclideanSpace ℝ (Fin N))}
    (hak : (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
      ν (shiftedDyadicCube e k m)) ^ (1 / (p - 1)) ≤ ENNReal.ofReal (gamma * lam))
    (hlower : ∀ y ∈ shiftedDyadicCube e k m ∩ B,
      ENNReal.ofReal (lam / 2) ≤
        dyadicWolffGridPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict (shiftedDyadicCube e k m)) y) :
    volume (shiftedDyadicCube e k m ∩ B) ≤
      ENNReal.ofReal (2 / (1 - (2 : ℝ) ^ (-(p / (p - 1)))) * gamma) *
        volume (shiftedDyadicCube e k m) := by
  let Q := shiftedDyadicCube e k m
  let θ : ℝ := 1 / (p - 1)
  have hmarkov : ENNReal.ofReal (lam / 2) * volume (Q ∩ B) ≤
      ∫⁻ y in Q, dyadicWolffGridPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y ∂volume := by
    have hsub_meas : Q ∩ B ⊆ {y | ENNReal.ofReal (lam / 2) ≤
        dyadicWolffGridPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y} ∩ Q :=
      fun y hy ↦ ⟨hlower y hy, hy.1⟩
    calc ENNReal.ofReal (lam / 2) * volume (Q ∩ B)
        ≤ ENNReal.ofReal (lam / 2) * (volume.restrict Q)
            {y | ENNReal.ofReal (lam / 2) ≤
              dyadicWolffGridPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y} := by
          refine mul_le_mul' le_rfl ?_
          rw [Measure.restrict_apply (measurableSet_le measurable_const
            (measurable_dyadicWolffGridPotential e p _ _))]
          exact measure_mono hsub_meas
      _ ≤ ∫⁻ y in Q, dyadicWolffGridPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y ∂volume :=
          mul_meas_ge_le_lintegral₀ (measurable_dyadicWolffGridPotential e p _ _).aemeasurable _
  let a : ℤ → (Fin N → ℤ) → ℝ≥0∞ := fun j m' ↦
    (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (p - (N : ℝ))) * ν (shiftedDyadicCube e j m')) ^ θ
  have hwolff_eq : ∫⁻ y in Q,
      dyadicWolffGridPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y ∂volume =
      ∑' j : ℤ, if j < k then
        ∫⁻ y in Q, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (p - (N : ℝ))) *
          ν (shiftedDyadicCube e j (shiftedDyadicIndex e j y))) ^ θ ∂volume
      else 0 := by
    have hcongr : ∫⁻ y in Q,
        dyadicWolffGridPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y ∂volume =
        ∫⁻ y in Q, dyadicLower e a k y ∂volume := by
      refine setLIntegral_congr_fun (measurableSet_shiftedDyadicCube e k m) fun y hy ↦ ?_
      exact (dyadicLower_wolff_eq_restrict e ν hy).symm
    rw [hcongr]
    simp_rw [dyadicLower]
    rw [lintegral_tsum fun j ↦ ?_]
    · refine tsum_congr fun j ↦ ?_
      by_cases hj : j < k <;> simp [hj, a, θ]
    · by_cases hj : j < k
      · simp only [hj, ↓reduceIte]
        have hmeas_cube : Measurable fun y : EuclideanSpace ℝ (Fin N) ↦
            ν (shiftedDyadicCube e j (shiftedDyadicIndex e j y)) := by
          have heq : (fun y ↦ ν (shiftedDyadicCube e j (shiftedDyadicIndex e j y))) =
              fun y ↦ ∑' m' : Fin N → ℤ,
                (shiftedDyadicCube e j m').indicator (fun _ ↦ ν (shiftedDyadicCube e j m')) y := by
            ext y; symm
            refine (tsum_eq_single (shiftedDyadicIndex e j y) fun m' hm' ↦
              indicator_of_notMem (fun hy ↦ hm' (mem_shiftedDyadicCube.1 hy).symm) _).trans ?_
            exact indicator_of_mem (mem_shiftedDyadicCube_self e j y) _
          rw [heq]
          have hsup : (fun y ↦ ∑' m' : Fin N → ℤ,
              (shiftedDyadicCube e j m').indicator
                (fun _ ↦ ν (shiftedDyadicCube e j m')) y) =
              fun y ↦ ⨆ s : Finset (Fin N → ℤ), ∑ m' ∈ s,
                (shiftedDyadicCube e j m').indicator
                  (fun _ ↦ ν (shiftedDyadicCube e j m')) y := by
            ext y; exact tsum_eq_iSup_sum
          rw [hsup]
          exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun m' _ ↦
            measurable_const.indicator (measurableSet_shiftedDyadicCube e j m')
        exact (measurable_const.mul hmeas_cube).pow_const _ |>.aemeasurable
      · simp only [hj, ↓reduceIte]
        exact aemeasurable_const
  let r : ℝ := (2 : ℝ) ^ (-(p / (p - 1)))
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (neg_lt_zero.mpr (div_pos (by linarith) (by linarith)))
  have hterm_le : ∀ j : ℤ,
      (if j < k then
        ∫⁻ y in Q, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (p - (N : ℝ))) *
          ν (shiftedDyadicCube e j (shiftedDyadicIndex e j y))) ^ θ ∂volume
      else 0) ≤
      (if j < k then
        ENNReal.ofReal (r ^ (k - j).toNat) * (volume Q * ENNReal.ofReal (gamma * lam))
      else 0) := fun j ↦ by
    by_cases hj : j < k
    · simp only [hj, ↓reduceIte]
      dsimp only [a, r]
      calc ∫⁻ y in Q, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ (p - (N : ℝ))) *
              ν (shiftedDyadicCube e j (shiftedDyadicIndex e j y))) ^ θ ∂volume
          ≤ ENNReal.ofReal (((2 : ℝ) ^ (-(p / (p - 1)))) ^ (k - j).toNat) * volume Q *
              (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
                ν (shiftedDyadicCube e k m)) ^ θ :=
            lintegral_shiftedDyadicCube_rpow_le e hp2 ν hj m
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (-(p / (p - 1)))) ^ (k - j).toNat) * volume Q *
              ENNReal.ofReal (gamma * lam) := by gcongr
        _ = ENNReal.ofReal (((2 : ℝ) ^ (-(p / (p - 1)))) ^ (k - j).toNat) *
              (volume Q * ENNReal.ofReal (gamma * lam)) := by ring
    · simp [hj]
  have hreidx : (∑' j : ℤ, if j < k then ENNReal.ofReal (r ^ (k - j).toNat) else 0) =
      ∑' n : ℕ, ENNReal.ofReal (r ^ (n + 1)) := by
    let S : Set ℤ := {j : ℤ | j < k}
    let φ : ℕ ≃ S :=
      { toFun := fun n ↦ ⟨k - (n + 1 : ℤ), by simp only [S, mem_ofPred_eq]; omega⟩
        invFun := fun j ↦ (k - j.1 - 1).toNat
        left_inv := fun n ↦ by simp
        right_inv := fun j ↦ by
          ext; dsimp
          have hj : j.1 < k := j.2
          omega }
    have hind : (fun j : ℤ ↦ if j < k then ENNReal.ofReal (r ^ (k - j).toNat) else 0) =
        S.indicator fun j ↦ ENNReal.ofReal (r ^ (k - j).toNat) := by
      ext j; simp [S, Set.indicator]
    rw [hind, (tsum_subtype S fun j ↦ ENNReal.ofReal (r ^ (k - j).toNat)).symm, ← φ.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    congr 2
    dsimp [φ]
    omega
  have hgeom : Summable fun n : ℕ ↦ r ^ (n + 1) :=
    (summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective
  have hsum_geom : (∑' n : ℕ, ENNReal.ofReal (r ^ (n + 1))) ≤ ENNReal.ofReal (1 / (1 - r)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg hr0 _) hgeom]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : (fun n : ℕ ↦ r ^ (n + 1)) = fun n ↦ r * r ^ n := by ext n; ring
    rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith [show r < 1 from hr1]) (by linarith)
  have hint : ∫⁻ y in Q, dyadicWolffGridPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y ∂volume ≤
      ENNReal.ofReal (1 / (1 - r) * (gamma * lam)) * volume Q := by
    calc ∫⁻ y in Q, dyadicWolffGridPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y ∂volume
        ≤ ∑' j : ℤ, if j < k then
            ENNReal.ofReal (r ^ (k - j).toNat) * (volume Q * ENNReal.ofReal (gamma * lam))
          else 0 := by
          rw [hwolff_eq]
          exact tsum_le_tsum hterm_le
      _ = (∑' j : ℤ, if j < k then ENNReal.ofReal (r ^ (k - j).toNat) else 0) *
            (volume Q * ENNReal.ofReal (gamma * lam)) := by
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun j ↦ ?_
          split_ifs <;> simp
      _ ≤ ENNReal.ofReal (1 / (1 - r)) * (volume Q * ENNReal.ofReal (gamma * lam)) := by
          rw [hreidx]
          gcongr
      _ = ENNReal.ofReal (1 / (1 - r) * (gamma * lam)) * volume Q := by
          rw [mul_comm (volume Q), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hlam2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (lam / 2) := ENNReal.ofReal_pos.mpr (by positivity)
  calc volume (Q ∩ B)
      = (ENNReal.ofReal (lam / 2))⁻¹ * (ENNReal.ofReal (lam / 2) * volume (Q ∩ B)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hlam2_pos.ne' ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal (lam / 2))⁻¹ *
          (ENNReal.ofReal (1 / (1 - r) * (gamma * lam)) * volume Q) :=
        mul_le_mul' le_rfl (hmarkov.trans hint)
    _ = ENNReal.ofReal (2 / (1 - r) * gamma) * volume Q := by
        rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp [hlam.ne']

/-- Good-$\lambda$ measure decay inequality for `dyadicWolffGridPotential` controlled by
`dyadicFracMax ^ (1 / (p - 1))` on a single shifted dyadic grid `e` ($p > 1$). -/
theorem dyadicWolffGridPotential_goodLambda {N : ℕ} (e : Fin N → Fin 3) {p R_cut : ℝ}
    (hp : 1 < p) (hR : 0 < R_cut) (ν : Measure (EuclideanSpace ℝ (Fin N)))
    {lam gamma : ℝ} (hlam : 0 < lam) (hgamma0 : 0 < gamma)
    (hgamma1 : gamma ≤ 1 / 2) :
    volume {x | ENNReal.ofReal (2 * lam) < dyadicWolffGridPotential e p R_cut ν x ∧
        dyadicFracMax e p R_cut ν x ^ (1 / (p - 1)) ≤ ENNReal.ofReal (gamma * lam)} ≤
      ENNReal.ofReal
          (max (2 ^ (p - 1) / (1 - (2 : ℝ) ^ (-p))) (2 / (1 - (2 : ℝ) ^ (-(p / (p - 1))))) *
            gamma ^ min 1 (p - 1)) *
        volume {x | ENNReal.ofReal lam < dyadicWolffGridPotential e p R_cut ν x} := by
  obtain ⟨k₀, hk₀⟩ := exists_mem_Ico_zpow hR one_lt_two
  let θ : ℝ := 1 / (p - 1)
  have hθ_pos : 0 < θ := div_pos zero_lt_one (sub_pos.mpr hp)
  let a : ℤ → (Fin N → ℤ) → ℝ≥0∞ := fun k m ↦
    (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) * ν (shiftedDyadicCube e k m)) ^ θ
  have heq_sum : ∀ x, dyadicWolffGridPotential e p R_cut ν x = dyadicSum e a k₀ x :=
    dyadicWolffGridPotential_eq_dyadicSum e hk₀ ν
  simp_rw [heq_sum]
  let C_p : ℝ := max (2 ^ (p - 1) / (1 - (2 : ℝ) ^ (-p))) (2 / (1 - (2 : ℝ) ^ (-(p / (p - 1)))))
  let B : Set (EuclideanSpace ℝ (Fin N)) :=
    {x | ENNReal.ofReal (2 * lam) < dyadicSum e a k₀ x ∧
      dyadicFracMax e p R_cut ν x ^ θ ≤ ENNReal.ofReal (gamma * lam)}
  refine volume_le_mul_of_stopping_cube_bound e a k₀ (ENNReal.ofReal lam)
    (ENNReal.ofReal (C_p * gamma ^ min 1 (p - 1))) ?_ ?_
  · intro x hx
    have hlt : ENNReal.ofReal lam < ENNReal.ofReal (2 * lam) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact hlt.trans hx.1
  · rintro ⟨k, m⟩ ⟨hk_le, _, hk1_le⟩
    let Q : Set (EuclideanSpace ℝ (Fin N)) := shiftedDyadicCube e k m
    change volume (Q ∩ B) ≤ ENNReal.ofReal (C_p * gamma ^ min 1 (p - 1)) * volume Q
    by_cases hne : (Q ∩ B).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
      exact zero_le
    obtain ⟨y₀, hy₀Q, hy₀B⟩ := hne
    have hak : a k m ≤ ENNReal.ofReal (gamma * lam) := by
      have h2k_le : (2 : ℝ) ^ k ≤ R_cut := (zpow_le_iff_le_of_mem_Ico hk₀ k).mpr hk_le
      have hy₀_idx : shiftedDyadicIndex e k y₀ = m := mem_shiftedDyadicCube.mp hy₀Q
      calc a k m = (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
            ν (shiftedDyadicCube e k (shiftedDyadicIndex e k y₀))) ^ θ := by rw [hy₀_idx]
        _ ≤ dyadicFracMax e p R_cut ν y₀ ^ θ := by
            refine ENNReal.rpow_le_rpow ?_ hθ_pos.le
            rw [dyadicFracMax_def]
            exact le_iSup₂_of_le k h2k_le le_rfl
        _ ≤ ENNReal.ofReal (gamma * lam) := hy₀B.2
    have hak_half : a k m ≤ ENNReal.ofReal (lam / 2) :=
      hak.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
    have hlower : ∀ y ∈ Q ∩ B,
        ENNReal.ofReal (lam / 2) ≤
          dyadicWolffGridPotential e p ((2 : ℝ) ^ (k - 1)) (ν.restrict Q) y := by
      intro y ⟨hyQ, hyB⟩
      rw [← dyadicLower_wolff_eq_restrict e ν hyQ]
      exact lt_lower_of_tail_and_two_mul_lt e a hk_le hlam hak_half hk1_le hyQ hyB.1
    rcases le_or_gt p 2 with hp2 | hp2
    · refine (dyadicWolffGridPotential_goodLambda_cube_le_two e hp hp2 ν hlam hgamma0
        hak hlower).trans ?_
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      rw [min_eq_right (by linarith)]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · refine (dyadicWolffGridPotential_goodLambda_cube_two_lt e hp2 ν hlam hak hlower).trans ?_
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      rw [min_eq_left (by linarith), Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hgamma0.le

end WolffGoodLambda

/-! ### 4. Layer-Cake $L^{s'}$ and $L^{s'(p - 1)}$ Bounds -/

section LayerCakeBounds

private lemma lintegral_rpow_le_of_goodLambda {N : ℕ}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v)
    {q K₀ γ α : ℝ} (hq : 0 < q) (hK₀ : 0 < K₀) (hγ : 0 < γ)
    (hgood : ∀ lam : ℝ, 0 < lam →
      volume {x | ENNReal.ofReal (2 * lam) < u x ∧ v x ≤ ENNReal.ofReal (γ * lam)} ≤
        ENNReal.ofReal (K₀ * γ ^ α) * volume {x | ENNReal.ofReal lam < u x})
    (hconst : (2 : ℝ) ^ q * (K₀ * γ ^ α) = 1 / 2)
    (hfin : ∀ M : ℝ, 0 ≤ M →
      ∫⁻ t in Ioo (0 : ℝ) M, volume {x | ENNReal.ofReal t < u x} *
        ENNReal.ofReal (t ^ (q - 1)) < ∞) :
    ∫⁻ x, u x ^ q ∂volume ≤ ENNReal.ofReal (2 * (2 / γ) ^ q) * ∫⁻ x, v x ^ q ∂volume := by
  let m : ℝ → ℝ≥0∞ := fun t ↦ volume {x | ENNReal.ofReal t < u x}
  let σ : ℝ → ℝ≥0∞ := fun t ↦ volume {x | ENNReal.ofReal t < v x}
  have hσ : Measurable σ := by
    refine Antitone.measurable fun t₁ t₂ ht ↦ measure_mono fun x hx ↦ ?_
    exact (ENNReal.ofReal_le_ofReal ht).trans_lt hx
  let K : ℝ≥0∞ := ENNReal.ofReal (K₀ * γ ^ (α - 1))
  let J : ℝ≥0∞ := ∫⁻ t in Ioi (0 : ℝ), σ t * ENNReal.ofReal (t ^ (q - 1))
  have hlevel : ∀ s : ℝ, 0 < s → m (2 * s) ≤ K * ENNReal.ofReal γ * m s + σ (γ * s) := by
    intro s hs
    have hcov : {x | ENNReal.ofReal (2 * s) < u x} ⊆
        {x | ENNReal.ofReal (2 * s) < u x ∧ v x ≤ ENNReal.ofReal (γ * s)} ∪
          {x | ENNReal.ofReal (γ * s) < v x} := fun x hx ↦ by
      rcases le_or_gt (v x) (ENNReal.ofReal (γ * s)) with hv_le | hv_gt
      · exact Or.inl ⟨hx, hv_le⟩
      · exact Or.inr hv_gt
    have hKγ : K * ENNReal.ofReal γ = ENNReal.ofReal (K₀ * γ ^ α) := by
      dsimp only [K]
      rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add_one hγ.ne',
        sub_add_cancel]
    calc m (2 * s)
        ≤ volume ({x | ENNReal.ofReal (2 * s) < u x ∧ v x ≤ ENNReal.ofReal (γ * s)} ∪
            {x | ENNReal.ofReal (γ * s) < v x}) := measure_mono hcov
      _ ≤ volume {x | ENNReal.ofReal (2 * s) < u x ∧ v x ≤ ENNReal.ofReal (γ * s)} +
            σ (γ * s) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (K₀ * γ ^ α) * m s + σ (γ * s) :=
            add_le_add (hgood s hs) le_rfl
      _ = K * ENNReal.ofReal γ * m s + σ (γ * s) := by rw [hKγ]
  have hJ : ∫⁻ s in Ioi (0 : ℝ), σ (γ * s) * ENNReal.ofReal (s ^ (q - 1)) =
      ENNReal.ofReal (γ ^ (-q)) * J := by
    have h := TauCeti.setLIntegral_comp_mul_left_mul_rpow σ hγ measurableSet_Ioi
      (S := Ioi 0) (T := Ioi 0) (fun s ↦ by
        simp only [mem_Ioi]
        exact ⟨fun hs ↦ mul_pos hγ hs, fun hgs ↦ (mul_pos_iff_of_pos_left hγ).mp hgs⟩)
      (fun _ hs ↦ le_of_lt hs) (q - 1)
    simpa only [sub_add_cancel] using h
  have hconst_enn : ENNReal.ofReal (2 ^ q) * (K * ENNReal.ofReal γ) = 2⁻¹ := by
    have hKγ : K * ENNReal.ofReal γ = ENNReal.ofReal (K₀ * γ ^ α) := by
      dsimp only [K]
      rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add_one hγ.ne',
        sub_add_cancel]
    rw [hKγ, ← ENNReal.ofReal_mul (by positivity), hconst, ENNReal.ofReal_div_of_pos zero_lt_two]
    simp [one_div]
  have hI_bound : ∀ M : ℝ, 0 ≤ M →
      ∫⁻ t in Ioo (0 : ℝ) M, m t * ENNReal.ofReal (t ^ (q - 1)) ≤
        2 * (ENNReal.ofReal (2 ^ q) * (ENNReal.ofReal (γ ^ (-q)) * J)) := by
    intro M hM
    let I_M : ℝ≥0∞ := ∫⁻ t in Ioo (0 : ℝ) M, m t * ENNReal.ofReal (t ^ (q - 1))
    let B_term : ℝ≥0∞ := ENNReal.ofReal (2 ^ q) * (ENNReal.ofReal (γ ^ (-q)) * J)
    have hstep : I_M ≤ 2⁻¹ * I_M + B_term :=
      TauCeti.setLIntegral_Ioo_mul_rpow_le_inv_two_mul_add hγ hM hσ hlevel hJ hconst_enn
    have hhalves : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
      simpa [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)
    have hhalf : 2⁻¹ * I_M + 2⁻¹ * I_M ≤ 2⁻¹ * I_M + B_term := by
      calc 2⁻¹ * I_M + 2⁻¹ * I_M = (2⁻¹ + 2⁻¹) * I_M := by rw [add_mul]
        _ = I_M := by rw [hhalves, one_mul]
        _ ≤ 2⁻¹ * I_M + B_term := hstep
    have hhalf_ne_top : 2⁻¹ * I_M ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero) (hfin M hM).ne
    have hle : 2⁻¹ * I_M ≤ B_term := (ENNReal.add_le_add_iff_left hhalf_ne_top).mp hhalf
    calc I_M = 2 * (2⁻¹ * I_M) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ 2 * B_term := by gcongr
  have hIoi_bound : ∫⁻ t in Ioi (0 : ℝ), m t * ENNReal.ofReal (t ^ (q - 1)) ≤
      2 * (ENNReal.ofReal (2 ^ q) * (ENNReal.ofReal (γ ^ (-q)) * J)) := by
    have hm_meas : Measurable fun t : ℝ ↦ m t * ENNReal.ofReal (t ^ (q - 1)) := by
      have hm : Measurable m := Antitone.measurable fun t₁ t₂ ht ↦ measure_mono fun x hx ↦
        (ENNReal.ofReal_le_ofReal ht).trans_lt hx
      exact hm.mul (by fun_prop)
    have h_eq_sup : (∫⁻ t in Ioi (0 : ℝ), m t * ENNReal.ofReal (t ^ (q - 1))) =
        ⨆ n : ℕ, ∫⁻ t in Ioo (0 : ℝ) (n : ℝ), m t * ENNReal.ofReal (t ^ (q - 1)) := by
      simp_rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      have hsup_fn : (Ioi (0 : ℝ)).indicator (fun t ↦ m t * ENNReal.ofReal (t ^ (q - 1))) =
          fun t ↦ ⨆ n : ℕ, (Ioo (0 : ℝ) (n : ℝ)).indicator
            (fun t ↦ m t * ENNReal.ofReal (t ^ (q - 1))) t := by
        ext t
        by_cases ht : 0 < t
        · obtain ⟨n, hn⟩ := exists_nat_gt t
          have hmem : t ∈ Ioo (0 : ℝ) (n : ℝ) := ⟨ht, hn⟩
          refine le_antisymm ?_ (iSup_le fun k ↦ by
            by_cases hk : t ∈ Ioo (0 : ℝ) (k : ℝ) <;> simp [ht, hk])
          rw [indicator_of_mem ht]
          exact le_iSup_of_le n (by simp [hmem])
        · simp [ht]
      rw [hsup_fn]
      refine lintegral_iSup (f := fun (n : ℕ) (t : ℝ) ↦
          (Ioo (0 : ℝ) (n : ℝ)).indicator (fun t ↦ m t * ENNReal.ofReal (t ^ (q - 1))) t)
        (fun n ↦ hm_meas.indicator measurableSet_Ioo) fun n₁ n₂ hle t ↦ ?_
      exact indicator_le_indicator_of_subset
        (Ioo_subset_Ioo_right (by exact_mod_cast hle)) (fun _ ↦ zero_le) t
    rw [h_eq_sup]
    exact iSup_le fun n ↦ hI_bound n (Nat.cast_nonneg n)
  calc ∫⁻ x, u x ^ q ∂volume
      = ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ), m t * ENNReal.ofReal (t ^ (q - 1)) :=
        TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul volume hu.aemeasurable hq
    _ ≤ ENNReal.ofReal q * (2 * (ENNReal.ofReal (2 ^ q) * (ENNReal.ofReal (γ ^ (-q)) * J))) := by
        gcongr
    _ = 2 * ENNReal.ofReal (2 ^ q) * ENNReal.ofReal (γ ^ (-q)) * (ENNReal.ofReal q * J) := by ring
    _ = ENNReal.ofReal (2 * (2 / γ) ^ q) * ∫⁻ x, v x ^ q ∂volume := by
        rw [← TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul volume hv.aemeasurable hq]
        congr 1
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_eq_mul_inv, Real.mul_rpow zero_le_two (inv_nonneg.mpr hγ.le),
          Real.inv_rpow hγ.le, ← Real.rpow_neg hγ.le]
        ring

/-- $L^{s'}(\mathbb{R}^N)$ domination of `dyadicRieszPotential` by `dyadicFracMax` on a single
shifted dyadic grid `e` (`0 < p`, `1 < s'`), with a constant independent of `R_cut` and `ν`. -/
theorem dyadicRieszPotential_lp_le_dyadicFracMax {N : ℕ} (e : Fin N → Fin 3) {p s' : ℝ}
    (hp : 0 < p) (hs' : 1 < s') :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R_cut : ℝ}, 0 < R_cut → ∀ (ν : Measure (EuclideanSpace ℝ (Fin N)))
        [IsFiniteMeasure ν],
        ∫⁻ x, dyadicRieszPotential e p R_cut ν x ^ s' ∂volume ≤
          ENNReal.ofReal C * ∫⁻ x, dyadicFracMax e p R_cut ν x ^ s' ∂volume := by
  let K₀ : ℝ := 2 / (1 - (2 : ℝ) ^ (-p))
  have h1m : 0 < 1 - (2 : ℝ) ^ (-p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp))
  have hK₀ : 2 < K₀ := by
    dsimp only [K₀]
    rw [lt_div_iff₀ h1m]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-p) := by positivity
    linarith
  let γ : ℝ := 1 / (2 ^ (s' + 1) * K₀)
  have hγ_pos : 0 < γ := by positivity
  have hγ_le : γ ≤ 1 / 2 := by
    have h2s : 2 < (2 : ℝ) ^ (s' + 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ < (2 : ℝ) ^ (s' + 1) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
    have hprod : 2 ≤ 2 ^ (s' + 1) * K₀ := by nlinarith
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hprod
  refine ⟨2 * (2 / γ) ^ s', by positivity, fun {R_cut} hR ν _ ↦ ?_⟩
  have hconst : (2 : ℝ) ^ s' * (K₀ * γ ^ (1 : ℝ)) = 1 / 2 := by
    dsimp only [γ]
    rw [Real.rpow_one, Real.rpow_add two_pos, Real.rpow_one]
    field_simp
  refine lintegral_rpow_le_of_goodLambda (measurable_dyadicRieszPotential e p R_cut ν)
    (measurable_dyadicFracMax e p R_cut ν) (by linarith) (by linarith) hγ_pos
    (fun lam hlam ↦ ?_) hconst (fun M hM ↦ ?_)
  · simpa [Real.rpow_one, K₀] using
      dyadicRieszPotential_goodLambda e hp hR ν hlam hγ_pos hγ_le
  · let L1 : ℝ≥0∞ := ∫⁻ x, dyadicRieszPotential e p R_cut ν x ∂volume
    have hL1 : L1 < ∞ := lintegral_dyadicRieszPotential_lt_top e hp hR (measure_lt_top ν Set.univ)
    have hmarkov : ∀ t ∈ Ioo (0 : ℝ) M,
        volume {x | ENNReal.ofReal t < dyadicRieszPotential e p R_cut ν x} ≤
          L1 * ENNReal.ofReal t⁻¹ := fun t ht ↦ by
      have ht_pos : (0 : ℝ≥0∞) < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht.1
      have hle : ENNReal.ofReal t *
          volume {x | ENNReal.ofReal t ≤ dyadicRieszPotential e p R_cut ν x} ≤ L1 :=
        mul_meas_ge_le_lintegral₀
          (measurable_dyadicRieszPotential e p R_cut ν).aemeasurable _
      calc volume {x | ENNReal.ofReal t < dyadicRieszPotential e p R_cut ν x}
          ≤ volume {x | ENNReal.ofReal t ≤ dyadicRieszPotential e p R_cut ν x} :=
            measure_mono fun _ (hx : ENNReal.ofReal t < _) ↦ le_of_lt hx
        _ = (ENNReal.ofReal t)⁻¹ * (ENNReal.ofReal t *
              volume {x | ENNReal.ofReal t ≤ dyadicRieszPotential e p R_cut ν x}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel ht_pos.ne' ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal t)⁻¹ * L1 := by gcongr
        _ = L1 * ENNReal.ofReal t⁻¹ := by
            rw [mul_comm, ENNReal.ofReal_inv_of_pos ht.1]
    have hpt : ∀ t ∈ Ioo (0 : ℝ) M,
        volume {x | ENNReal.ofReal t < dyadicRieszPotential e p R_cut ν x} *
            ENNReal.ofReal (t ^ (s' - 1)) ≤
          L1 * ENNReal.ofReal (t ^ (s' - 2)) := fun t ht ↦ by
      calc volume {x | ENNReal.ofReal t < dyadicRieszPotential e p R_cut ν x} *
              ENNReal.ofReal (t ^ (s' - 1))
          ≤ L1 * ENNReal.ofReal t⁻¹ * ENNReal.ofReal (t ^ (s' - 1)) := by
            gcongr; exact hmarkov t ht
        _ = L1 * ENNReal.ofReal (t ^ (s' - 2)) := by
            rw [mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.1.le)]
            congr 2
            rw [← Real.rpow_neg_one, ← Real.rpow_add ht.1]
            congr 1; ring
    calc ∫⁻ t in Ioo (0 : ℝ) M,
            volume {x | ENNReal.ofReal t < dyadicRieszPotential e p R_cut ν x} *
              ENNReal.ofReal (t ^ (s' - 1))
        ≤ ∫⁻ t in Ioo (0 : ℝ) M, L1 * ENNReal.ofReal (t ^ (s' - 2)) :=
          setLIntegral_mono' measurableSet_Ioo hpt
      _ = L1 * ∫⁻ t in Ioo (0 : ℝ) M, ENNReal.ofReal (t ^ (s' - 2)) :=
          lintegral_const_mul _ (by fun_prop)
      _ = L1 * ENNReal.ofReal (M ^ (s' - 1) / (s' - 1)) := by
          rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hM,
            show s' - 2 + 1 = s' - 1 by ring]
      _ < ∞ := ENNReal.mul_lt_top hL1 ENNReal.ofReal_lt_top

private lemma dyadicWolffGridPotential_restrict_ball_eq_zero {N : ℕ} (e : Fin N → Fin 3)
    {p R_cut : ℝ} (hp : 1 < p) (ν : Measure (EuclideanSpace ℝ (Fin N)))
    (m : ℕ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) ((m : ℝ) + Real.sqrt N * R_cut + 1)) :
    dyadicWolffGridPotential e p R_cut (ν.restrict (Metric.ball 0 m)) x = 0 := by
  rw [dyadicWolffGridPotential_def, tsum_eq_zero_iff]
  intro k
  split_ifs with hk
  · have hdisj : Disjoint (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) (Metric.ball 0 m) := by
      rw [Set.disjoint_left]
      intro z hz hzm
      have hz_ball : z ∈ Metric.closedBall x (Real.sqrt N * (2 : ℝ) ^ k) :=
        shiftedDyadicCube_subset_closedBall (mem_shiftedDyadicCube_self e k x) hz
      rw [Metric.mem_closedBall] at hz_ball
      rw [Metric.mem_ball] at hzm hx
      have hdist_x : dist x 0 < (m : ℝ) + Real.sqrt N * R_cut + 1 := by
        calc dist x 0 ≤ dist x z + dist z 0 := dist_triangle x z 0
          _ = dist z x + dist z 0 := by rw [dist_comm x z]
          _ < Real.sqrt N * (2 : ℝ) ^ k + (m : ℝ) := by linarith
          _ ≤ Real.sqrt N * R_cut + (m : ℝ) := by gcongr
          _ < (m : ℝ) + Real.sqrt N * R_cut + 1 := by linarith
      exact hx hdist_x
    rw [Measure.restrict_apply (measurableSet_shiftedDyadicCube e k _), hdisj.inter_eq,
      measure_empty, mul_zero, ENNReal.zero_rpow_of_pos (div_pos one_pos (sub_pos.mpr hp))]
  · rfl

private lemma iSup_dyadicWolffGridPotential_restrict_ball {N : ℕ} (e : Fin N → Fin 3)
    {p R_cut : ℝ} (hp : 1 < p) (ν : Measure (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) :
    (⨆ m : ℕ, dyadicWolffGridPotential e p R_cut (ν.restrict (Metric.ball 0 m)) x) =
      dyadicWolffGridPotential e p R_cut ν x := by
  have hθ : 0 < 1 / (p - 1) := div_pos zero_lt_one (sub_pos.mpr hp)
  have hmeas_sup : ∀ s : Set (EuclideanSpace ℝ (Fin N)),
      (⨆ m : ℕ, (ν.restrict (Metric.ball 0 m)) s) = ν s := by
    intro s
    have hmono : Monotone fun m : ℕ ↦ s ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) m := by
      intro m₁ m₂ hm
      exact Set.inter_subset_inter_right s (Metric.ball_subset_ball (by exact_mod_cast hm))
    have hunion : (⋃ m : ℕ, s ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) m) = s := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_ball]
      constructor
      · rintro ⟨m, hzs, _⟩; exact hzs
      · intro hzs
        obtain ⟨m, hm⟩ := exists_nat_gt (dist z 0)
        exact ⟨m, hzs, hm⟩
    simp_rw [Measure.restrict_apply' measurableSet_ball]
    rw [← hmono.measure_iUnion, hunion]
  have hterm_sup : ∀ k : ℤ,
      (⨆ m : ℕ, (if (2 : ℝ) ^ k ≤ R_cut then
        (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
          (ν.restrict (Metric.ball 0 m)) (shiftedDyadicCube e k (shiftedDyadicIndex e k x))) ^
            (1 / (p - 1))
      else 0)) =
        (if (2 : ℝ) ^ k ≤ R_cut then
          (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
            ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))) ^ (1 / (p - 1))
        else 0) := by
    intro k
    by_cases hk : (2 : ℝ) ^ k ≤ R_cut
    · simp only [hk, ↓reduceIte]
      have hmono_cube : Monotone fun m : ℕ ↦
          (ν.restrict (Metric.ball 0 m)) (shiftedDyadicCube e k (shiftedDyadicIndex e k x)) :=
        fun m₁ m₂ hm ↦ Measure.restrict_mono
          (Metric.ball_subset_ball (by exact_mod_cast hm)) le_rfl _
      have htend_cube : Tendsto (fun m : ℕ ↦
          (ν.restrict (Metric.ball 0 m)) (shiftedDyadicCube e k (shiftedDyadicIndex e k x)))
          atTop (𝓝 (ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x)))) := by
        rw [← hmeas_sup (shiftedDyadicCube e k (shiftedDyadicIndex e k x))]
        exact tendsto_atTop_iSup hmono_cube
      have htend_term : Tendsto (fun m : ℕ ↦
          (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
            (ν.restrict (Metric.ball 0 m)) (shiftedDyadicCube e k (shiftedDyadicIndex e k x))) ^
              (1 / (p - 1)))
          atTop (𝓝 ((ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
            ν (shiftedDyadicCube e k (shiftedDyadicIndex e k x))) ^ (1 / (p - 1)))) :=
        (ENNReal.continuous_rpow_const.continuousAt.tendsto).comp
          ((ENNReal.Tendsto.const_mul htend_cube (Or.inr ENNReal.ofReal_ne_top)))
      have hmono_term : Monotone fun m : ℕ ↦
          (ENNReal.ofReal (((2 : ℝ) ^ k) ^ (p - (N : ℝ))) *
            (ν.restrict (Metric.ball 0 m)) (shiftedDyadicCube e k (shiftedDyadicIndex e k x))) ^
              (1 / (p - 1)) := fun m₁ m₂ hm ↦
        ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (hmono_cube hm)) hθ.le
      exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_term) htend_term
    · simp [hk]
  simp_rw [dyadicWolffGridPotential_def, ← lintegral_count]
  rw [← lintegral_iSup]
  · refine lintegral_congr fun k ↦ hterm_sup k
  · intro m; exact measurable_from_top
  · intro m₁ m₂ hm k
    by_cases hk : (2 : ℝ) ^ k ≤ R_cut
    · simp only [hk, ↓reduceIte]
      refine ENNReal.rpow_le_rpow (mul_le_mul' le_rfl ?_) hθ.le
      exact Measure.restrict_mono (Metric.ball_subset_ball (by exact_mod_cast hm)) le_rfl _
    · simp [hk]

/-- $L^{s'(p - 1)}(\mathbb{R}^N)$ domination of `dyadicWolffGridPotential` by `dyadicFracMax` on a
single shifted dyadic grid `e` (`1 < p`, `1 < s'`), with a constant independent of `R_cut` and
`ν`. -/
theorem dyadicWolffGridPotential_lq_le_dyadicFracMax {N : ℕ} (e : Fin N → Fin 3) {p s' : ℝ}
    (hp : 1 < p) (hs' : 1 < s') :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R_cut : ℝ}, 0 < R_cut → ∀ (ν : Measure (EuclideanSpace ℝ (Fin N))),
        ∫⁻ x, dyadicWolffGridPotential e p R_cut ν x ^ (s' * (p - 1)) ∂volume ≤
          ENNReal.ofReal C * ∫⁻ x, dyadicFracMax e p R_cut ν x ^ s' ∂volume := by
  let q : ℝ := s' * (p - 1)
  have hq : 0 < q := mul_pos (by linarith) (sub_pos.mpr hp)
  let K₀ : ℝ :=
    max (2 ^ (p - 1) / (1 - (2 : ℝ) ^ (-p))) (2 / (1 - (2 : ℝ) ^ (-(p / (p - 1)))))
  have h1mr : 0 < 1 - (2 : ℝ) ^ (-(p / (p - 1))) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (neg_lt_zero.mpr (div_pos (by linarith) (sub_pos.mpr hp))))
  have hK₀ : 2 < K₀ := by
    have hlt : 2 < 2 / (1 - (2 : ℝ) ^ (-(p / (p - 1)))) := by
      rw [lt_div_iff₀ h1mr]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(p / (p - 1))) := by positivity
      linarith
    exact hlt.trans_le (le_max_right _ _)
  let α : ℝ := min 1 (p - 1)
  have hα_pos : 0 < α := lt_min zero_lt_one (sub_pos.mpr hp)
  have hα_le1 : α ≤ 1 := min_le_left 1 (p - 1)
  let γ : ℝ := (1 / (2 ^ (q + 1) * K₀)) ^ (1 / α)
  have hbase_pos : 0 < 1 / (2 ^ (q + 1) * K₀) := by positivity
  have hbase_lt : 1 / (2 ^ (q + 1) * K₀) < 1 / 2 := by
    have h2q : 2 < (2 : ℝ) ^ (q + 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ < (2 : ℝ) ^ (q + 1) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
    have hprod : 2 < 2 ^ (q + 1) * K₀ := by nlinarith
    exact div_lt_div_of_pos_left zero_lt_one zero_lt_two hprod
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hbase_pos _
  have hγ_le : γ ≤ 1 / 2 := by
    have hexp : 1 ≤ 1 / α := (one_le_div hα_pos).mpr hα_le1
    calc γ ≤ (1 / (2 ^ (q + 1) * K₀)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hbase_pos (by linarith) hexp
      _ = 1 / (2 ^ (q + 1) * K₀) := Real.rpow_one _
      _ ≤ 1 / 2 := hbase_lt.le
  refine ⟨2 * (2 / γ) ^ q, by positivity, fun {R_cut} hR ν ↦ ?_⟩
  have hconst : (2 : ℝ) ^ q * (K₀ * γ ^ α) = 1 / 2 := by
    have hγα : γ ^ α = 1 / (2 ^ (q + 1) * K₀) := by
      dsimp only [γ]
      rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    rw [hγα, Real.rpow_add two_pos, Real.rpow_one]
    field_simp
  have happrox : ∀ m : ℕ,
      ∫⁻ x, dyadicWolffGridPotential e p R_cut (ν.restrict (Metric.ball 0 m)) x ^ q ∂volume ≤
        ENNReal.ofReal (2 * (2 / γ) ^ q) * ∫⁻ x, dyadicFracMax e p R_cut ν x ^ s' ∂volume := by
    intro m
    let νm := ν.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) m)
    have hv_meas : Measurable fun x ↦ dyadicFracMax e p R_cut νm x ^ (1 / (p - 1)) :=
      (measurable_dyadicFracMax e p R_cut νm).pow_const _
    have hgood_m : ∀ lam : ℝ, 0 < lam →
        volume {x | ENNReal.ofReal (2 * lam) < dyadicWolffGridPotential e p R_cut νm x ∧
            dyadicFracMax e p R_cut νm x ^ (1 / (p - 1)) ≤ ENNReal.ofReal (γ * lam)} ≤
          ENNReal.ofReal (K₀ * γ ^ α) *
            volume {x | ENNReal.ofReal lam < dyadicWolffGridPotential e p R_cut νm x} :=
      fun lam hlam ↦ dyadicWolffGridPotential_goodLambda e hp hR νm hlam hγ_pos hγ_le
    have hfin_m : ∀ M : ℝ, 0 ≤ M →
        ∫⁻ t in Ioo (0 : ℝ) M,
            volume {x | ENNReal.ofReal t < dyadicWolffGridPotential e p R_cut νm x} *
              ENNReal.ofReal (t ^ (q - 1)) < ∞ := by
      intro M hM
      let R_m : ℝ := (m : ℝ) + Real.sqrt N * R_cut + 1
      have hsub : ∀ t : ℝ, 0 < t →
          {x | ENNReal.ofReal t < dyadicWolffGridPotential e p R_cut νm x} ⊆
            Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R_m := by
        intro t ht x hx
        by_contra hx_not
        have hz := dyadicWolffGridPotential_restrict_ball_eq_zero e hp ν m hx_not
        change ENNReal.ofReal t < dyadicWolffGridPotential e p R_cut νm x at hx
        rw [hz] at hx
        exact not_lt_zero hx
      calc ∫⁻ t in Ioo (0 : ℝ) M,
              volume {x | ENNReal.ofReal t < dyadicWolffGridPotential e p R_cut νm x} *
                ENNReal.ofReal (t ^ (q - 1))
          ≤ ∫⁻ t in Ioo (0 : ℝ) M,
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R_m) *
                ENNReal.ofReal (t ^ (q - 1)) := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
            gcongr
            exact hsub t ht.1
        _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R_m) *
              ∫⁻ t in Ioo (0 : ℝ) M, ENNReal.ofReal (t ^ (q - 1)) :=
            lintegral_const_mul _ (by fun_prop)
        _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R_m) *
              ENNReal.ofReal (M ^ q / q) := by
            rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hM, show q - 1 + 1 = q by ring]
        _ < ∞ := ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top
    have hbound := lintegral_rpow_le_of_goodLambda
      (measurable_dyadicWolffGridPotential e p R_cut νm) hv_meas hq (by linarith) hγ_pos
      hgood_m hconst hfin_m
    refine hbound.trans ?_
    refine mul_le_mul' le_rfl (lintegral_mono fun x ↦ ?_)
    rw [← ENNReal.rpow_mul, show 1 / (p - 1) * q = s' by
      dsimp only [q]; field_simp [show p - 1 ≠ 0 by linarith]]
    refine ENNReal.rpow_le_rpow ?_ (by linarith)
    rw [dyadicFracMax_def, dyadicFracMax_def]
    refine iSup₂_le fun k hk ↦ le_iSup₂_of_le k hk ?_
    exact mul_le_mul' le_rfl (Measure.restrict_le_self _)
  have hmono_x : ∀ x, Monotone fun m : ℕ ↦
      dyadicWolffGridPotential e p R_cut (ν.restrict (Metric.ball 0 m)) x := by
    intro x m₁ m₂ hm
    dsimp only
    rw [dyadicWolffGridPotential_def, dyadicWolffGridPotential_def]
    refine tsum_le_tsum fun k ↦ ?_
    split_ifs
    · refine ENNReal.rpow_le_rpow (mul_le_mul' le_rfl ?_) (by positivity)
      exact Measure.restrict_mono (Metric.ball_subset_ball (by exact_mod_cast hm)) le_rfl _
    · exact le_rfl
  have hmono_fn : Monotone fun m : ℕ ↦
      fun x ↦ dyadicWolffGridPotential e p R_cut (ν.restrict (Metric.ball 0 m)) x ^ q :=
    fun _ _ hm x ↦ ENNReal.rpow_le_rpow (hmono_x x hm) hq.le
  have hsup_eq : (fun x ↦ dyadicWolffGridPotential e p R_cut ν x ^ q) =
      fun x ↦ ⨆ m : ℕ, dyadicWolffGridPotential e p R_cut (ν.restrict (Metric.ball 0 m)) x ^ q := by
    ext x
    have htend : Tendsto (fun m : ℕ ↦
        dyadicWolffGridPotential e p R_cut (ν.restrict (Metric.ball 0 m)) x)
        atTop (𝓝 (dyadicWolffGridPotential e p R_cut ν x)) := by
      have hsup_val := iSup_dyadicWolffGridPotential_restrict_ball e (R_cut := R_cut) hp ν x
      rw [← hsup_val]
      exact tendsto_atTop_iSup (hmono_x x)
    have htend_q : Tendsto (fun m : ℕ ↦
        dyadicWolffGridPotential e p R_cut (ν.restrict (Metric.ball 0 m)) x ^ q)
        atTop (𝓝 (dyadicWolffGridPotential e p R_cut ν x ^ q)) :=
      (ENNReal.continuous_rpow_const.continuousAt.tendsto).comp htend
    exact (tendsto_nhds_unique
      (tendsto_atTop_iSup fun m₁ m₂ hm ↦ hmono_fn hm x) htend_q).symm
  rw [hsup_eq, lintegral_iSup
    (fun m ↦ (measurable_dyadicWolffGridPotential e p R_cut _).pow_const q) hmono_fn]
  exact iSup_le happrox

end LayerCakeBounds

end TauCeti.PDE
