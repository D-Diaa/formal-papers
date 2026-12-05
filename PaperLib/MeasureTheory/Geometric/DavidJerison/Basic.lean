/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.DavidJerison.Defs
public import PaperLib.MeasureTheory.Geometric.DavidJerison.MergeTrace
public import PaperLib.MeasureTheory.Geometric.DavidJerison.Cylinder
public import PaperLib.MeasureTheory.Geometric.DavidJerison.SliceEstimate
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Topology.MetricSpace.Lipschitz
import PaperLib.MeasureTheory.Geometric.PurelyUnrectifiable

/-!
# The David--Jerison Theorem for Ahlfors--David Regular Two-Sided Corkscrew Domains

This module completes the proof of the David--Jerison theorem (1990) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. Canonical alternating jump lists on `goodBaseSet`
   (`PaperLib.MeasureTheory.exists_canonicalJumpList`,
   `PaperLib.MeasureTheory.integral_abs_altStep_canonicalJumpList_le`).
2. Quantitative Big Pieces of Lipschitz Graphs (BPLG) theorem
   (`PaperLib.MeasureTheory.hasBigPiecesLipschitzGraphsWith_of_twoSidedCorkscrew`).
3. Quantitative Uniform Rectifiability (BPLI) theorem
   (`PaperLib.MeasureTheory.isUniformlyRectifiableWith_of_twoSidedCorkscrew`).
4. Deduction of countable $n$-rectifiability from uniform $n$-rectifiability
   (`PaperLib.MeasureTheory.countablyRectifiable_of_isUniformlyRectifiable`).
5. Qualitative corollary and upper half-space non-vacuity example
   (`PaperLib.MeasureTheory.hasBigPiecesLipschitzGraphs_and_isUniformlyRectifiable`,
   `PaperLib.MeasureTheory.halfSpace_isGlobalAhlforsRegular_and_hasTwoSidedCorkscrew`).

## Main results

- `PaperLib.MeasureTheory.exists_canonicalJumpList`
- `PaperLib.MeasureTheory.integral_abs_altStep_canonicalJumpList_le`
- `PaperLib.MeasureTheory.hasBigPiecesLipschitzGraphsWith_of_twoSidedCorkscrew`
- `PaperLib.MeasureTheory.isUniformlyRectifiableWith_of_twoSidedCorkscrew`
- `PaperLib.MeasureTheory.countablyRectifiable_of_isUniformlyRectifiable`
- `PaperLib.MeasureTheory.hasBigPiecesLipschitzGraphs_and_isUniformlyRectifiable`
- `PaperLib.MeasureTheory.halfSpace_isGlobalAhlforsRegular_and_hasTwoSidedCorkscrew`

## References

- G. David and D. Jerison, "Lipschitz approximation to hypersurfaces, harmonic measure, and
  singular integrals", *Indiana Univ. Math. J.* **39** (1990), no. 3, 831–845.
- S. Semmes, "Analysis vs. geometry on a class of rectifiable hypersurfaces in $\mathbb{R}^n$",
  *Indiana Univ. Math. J.* **39** (1990), 1005–1035.
- G. David and S. Semmes, *Analysis of and on Uniformly Rectifiable Sets*, Mathematical Surveys
  and Monographs **38**, American Mathematical Society (1993), `doi:10.1090/surv/038`.
-/

public section

open Filter MeasureTheory Module Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Canonical Alternating Jump List on `goodBaseSet` -/

section CanonicalJumpList

private theorem verticalProfile_eq_of_isPreconnected {n : ℕ}
    {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ' : IsOpen Ω')
    (u : EuclideanSpace ℝ (Fin n)) {K : Set ℝ} (hK : IsPreconnected K)
    (hKS : ∀ t ∈ K, euclidPair n u t ∉ frontier Ω') {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ K)
    (ht₂ : t₂ ∈ K) :
    verticalProfile n Ω' u t₁ = verticalProfile n Ω' u t₂ := by
  by_contra hne
  let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ euclidPair n u t
  have hγ_cont : Continuous γ :=
    (continuous_euclidPair n).comp (continuous_const.prodMk continuous_id)
  have hcov : K ⊆ γ ⁻¹' Ω' ∪ γ ⁻¹' (closure Ω')ᶜ := by
    intro t ht
    by_cases h1 : γ t ∈ Ω'
    · exact Or.inl h1
    · right
      intro hcl
      exact hKS t ht (hΩ'.frontier_eq ▸ ⟨hcl, h1⟩)
  have hdisj : K ∩ (γ ⁻¹' Ω' ∩ γ ⁻¹' (closure Ω')ᶜ) = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro _ h1 h2
    exact h2 (subset_closure h1)
  have hmem_one_or : ∀ t ∈ K,
      (verticalProfile n Ω' u t = 1 ∧ t ∈ γ ⁻¹' Ω') ∨
        (verticalProfile n Ω' u t = 0 ∧ t ∈ γ ⁻¹' (closure Ω')ᶜ) := by
    intro t ht
    by_cases h1 : γ t ∈ Ω'
    · exact Or.inl ⟨verticalProfile_of_mem h1, h1⟩
    · refine Or.inr ⟨verticalProfile_of_notMem h1, fun hcl ↦ hKS t ht (hΩ'.frontier_eq ▸ ⟨hcl, h1⟩)⟩
  have hex_both : (K ∩ γ ⁻¹' Ω').Nonempty ∧ (K ∩ γ ⁻¹' (closure Ω')ᶜ).Nonempty := by
    rcases hmem_one_or t₁ ht₁ with ⟨hv1, hp1⟩ | ⟨hv1, hp1⟩ <;>
      rcases hmem_one_or t₂ ht₂ with ⟨hv2, hp2⟩ | ⟨hv2, hp2⟩
    · exact absurd (hv1.trans hv2.symm) hne
    · exact ⟨⟨t₁, ht₁, hp1⟩, ⟨t₂, ht₂, hp2⟩⟩
    · exact ⟨⟨t₂, ht₂, hp2⟩, ⟨t₁, ht₁, hp1⟩⟩
    · exact absurd (hv1.trans hv2.symm) hne
  have hpre := hK (γ ⁻¹' Ω') (γ ⁻¹' (closure Ω')ᶜ) (hΩ'.preimage hγ_cont)
    (isClosed_closure.isOpen_compl.preimage hγ_cont) hcov hex_both.1 hex_both.2
  rw [hdisj] at hpre
  exact hpre.ne_empty rfl

private theorem countP_lt_bound_of_pairwise {L : List ℝ} (hL : L.Pairwise (· < ·)) (t : ℝ) :
    (∀ i : ℕ, (hi : i < L.countP (· < t)) → L[i]'(by
      have := List.countP_le_length (p := fun x ↦ decide (x < t)) (l := L)
      omega) < t) ∧
    (∀ i : ℕ, (hi1 : L.countP (· < t) ≤ i) → (hi2 : i < L.length) → t ≤ L[i]) := by
  induction L with
  | nil =>
    simp
  | cons a L ih =>
    have hL_tail : L.Pairwise (· < ·) := hL.tail
    have ha_lt : ∀ x ∈ L, a < x := fun x hx ↦ List.rel_of_pairwise_cons hL hx
    have ih' := ih hL_tail
    by_cases hat : a < t
    · have hcnt : (a :: L).countP (· < t) = L.countP (· < t) + 1 := by
        simp [hat]
      refine ⟨?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simpa using hat
        | succ i =>
          have hi' : i < L.countP (· < t) := by omega
          simpa using ih'.1 i hi'
      · intro i hi1 hi2
        cases i with
        | zero => omega
        | succ i =>
          have hi1' : L.countP (· < t) ≤ i := by omega
          have hi2' : i < L.length := by simpa using hi2
          simpa using ih'.2 i hi1' hi2'
    · have hcnt : (a :: L).countP (· < t) = L.countP (· < t) := by
        simp [hat]
      have hL_ge : ∀ x ∈ L, t ≤ x := fun x hx ↦ le_trans (le_of_not_gt hat) (ha_lt x hx).le
      have hcnt0 : L.countP (· < t) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        simp [not_lt.mpr (hL_ge x hx)]
      refine ⟨?_, ?_⟩
      · intro i hi; omega
      · intro i _ hi2
        cases i with
        | zero => simpa using le_of_not_gt hat
        | succ i =>
          have hi2' : i < L.length := by simpa using hi2
          exact hL_ge L[i] (List.getElem_mem hi2')

private theorem range_countP_mod_two (v : ℕ → ℝ) (hv0 : v 0 = 0)
    (hv01 : ∀ k, v k = 0 ∨ v k = 1) (j : ℕ) :
    ((List.range j).filter (fun i ↦ decide (v i ≠ v (i + 1)))).length % 2 =
      if v j = 0 then 0 else 1 := by
  induction j with
  | zero =>
    simp [hv0]
  | succ j ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    rcases hv01 j with hj0 | hj1 <;> rcases hv01 (j + 1) with hjs0 | hjs1
    · have h0 : [j].filter (fun i ↦ decide (v i ≠ v (i + 1))) = [] := by
        simp [hj0, hjs0]
      simp only [hj0, ↓reduceIte] at ih
      simp only [h0, List.length_nil, add_zero, hjs0, ↓reduceIte, ih]
    · have h1 : [j].filter (fun i ↦ decide (v i ≠ v (i + 1))) = [j] := by
        simp [hj0, hjs1]
      simp only [hj0, ↓reduceIte] at ih
      simp only [h1, List.length_singleton, hjs1, one_ne_zero, ↓reduceIte]
      omega
    · have h1 : [j].filter (fun i ↦ decide (v i ≠ v (i + 1))) = [j] := by
        simp [hj1, hjs0]
      simp only [hj1, one_ne_zero, ↓reduceIte] at ih
      simp only [h1, List.length_singleton, hjs0, ↓reduceIte]
      omega
    · have h0 : [j].filter (fun i ↦ decide (v i ≠ v (i + 1))) = [] := by
        simp [hj1, hjs1]
      simp only [hj1, one_ne_zero, ↓reduceIte] at ih
      simp only [h0, List.length_nil, add_zero, hjs1, one_ne_zero, ↓reduceIte, ih]

/-- Canonical alternating jump list on `goodBaseSet`: for every `u ∈ goodBaseSet`, there
exist `r : ℕ` with `2 * r + 1 ≤ ⌊C * K⌋₊` and a strictly increasing list `J` of length `2 * r + 1`
contained in `fiberSlice ⊆ (tMinus, tPlus)` such that `verticalProfile = altStep J` on
`I₀ \ fiberSlice`. -/
theorem exists_canonicalJumpList {n : ℕ} {C R ρ K tMinus tPlus : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hρ : 0 < ρ)
    (ht_lt : tPlus - tMinus < R) (ht_le : tMinus ≤ tPlus)
    {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ' : IsOpen Ω')
    {x₀' : EuclideanSpace ℝ (Fin (n + 1))} {u₀ : EuclideanSpace ℝ (Fin n)}
    (hE' : IsGlobalAhlforsRegularWith n C (frontier Ω'))
    (hRd : ENNReal.ofReal R ≤ Metric.ediam (frontier Ω'))
    (hbot : ∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc (tMinus - ρ / 2) tMinus →
        euclidPair n w t ∈ (closure Ω')ᶜ)
    (htop : ∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc tPlus (tPlus + ρ / 2) →
        euclidPair n w t ∈ Ω')
    (hcyl : ∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2) →
        euclidPair n w t ∈ Metric.ball x₀' (R / 2))
    {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ goodBaseSet n (projADRMeasure n (frontier Ω') x₀' R) u₀ ρ K) :
    let I₀ := Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2)
    let S := fiberSlice n (frontier Ω') I₀ u
    ∃ (r : ℕ) (J : List ℝ),
      J.length = 2 * r + 1 ∧ J.length ≤ Nat.floor (C * K) ∧ J.Pairwise (· < ·) ∧
        (∀ t ∈ J, t ∈ S) ∧ (∀ t ∈ J, t ∈ Set.Ioo tMinus tPlus) ∧
        (∀ t ∈ I₀ \ S, verticalProfile n Ω' u t = altStep J t) := by
  intro I₀ S
  have hu_core : u ∈ Metric.ball u₀ (ρ / 10) := (mem_goodBaseSet_iff.mp hu).1
  have hu_cl : u ∈ Metric.closedBall u₀ (ρ / 2) := by
    rw [Metric.mem_ball] at hu_core; rw [Metric.mem_closedBall]; linarith only [hu_core, hρ]
  have ht_strict : tMinus < tPlus := by
    by_contra hge
    rw [not_lt] at hge
    have hbot0 := hbot u tMinus hu_cl ⟨by linarith only [hρ], le_rfl⟩
    have htop0 := htop u tMinus hu_cl ⟨hge, by linarith only [hρ, ht_le]⟩
    exact hbot0 (subset_closure htop0)
  have hS_sub : S ⊆ Set.Ioo tMinus tPlus := fiberSlice_subset_Ioo hΩ' hρ hbot htop hu_core
  have hS_ne : S.Nonempty := fiberSlice_nonempty hΩ' hρ ht_strict hbot htop hu_core
  obtain ⟨hS_fin, hS_card⟩ :=
    fiberSlice_finite_and_ncard_le hC hR hρ ht_lt hΩ' hE' hRd hbot htop hcyl hu
  obtain ⟨sList, hs_len, hs_sorted, hs_mem⟩ :
      ∃ sList : List ℝ, sList.length = S.ncard ∧ sList.Pairwise (· < ·) ∧
        ∀ t, t ∈ sList ↔ t ∈ S := by
    refine ⟨hS_fin.toFinset.sort (· ≤ ·), ?_, ?_, ?_⟩
    · rw [Finset.length_sort, Set.ncard_eq_toFinset_card _ hS_fin]
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      exact lt_of_le_of_ne
        (List.pairwise_iff_getElem.mp (hS_fin.toFinset.pairwise_sort (· ≤ ·)) i j hi hj hij)
        ((hS_fin.toFinset.sort_nodup (· ≤ ·)).getElem_inj_iff.ne.mpr (Nat.ne_of_lt hij))
    · intro t
      simp only [Finset.mem_sort, hS_fin.mem_toFinset]
      rfl
  let p : ℕ := sList.length
  have hp_pos : 1 ≤ p := by
    rcases hS_ne with ⟨t₀, ht₀⟩
    have ht₀' : t₀ ∈ sList := (hs_mem t₀).2 ht₀
    have := List.length_pos_of_mem ht₀'
    omega
  have hp_le : p ≤ Nat.floor (C * K) := by
    dsimp [p]
    rw [hs_len]
    exact hS_card
  let rep : ℕ → ℝ := fun j ↦
    if hj0 : j = 0 then tMinus
    else if hj : j < p then (sList[j - 1]'(by omega) + sList[j]'hj) / 2
    else tPlus
  let v : ℕ → ℝ := fun j ↦ verticalProfile n Ω' u (rep j)
  have hv0 : v 0 = 0 := by
    have hrep0 : rep 0 = tMinus := by simp [rep]
    have hmem := hbot u tMinus hu_cl ⟨by linarith only [hρ], le_rfl⟩
    have hnot : euclidPair n u tMinus ∉ Ω' := fun h ↦ hmem (subset_closure h)
    rw [show v 0 = verticalProfile n Ω' u (rep 0) from rfl, hrep0, verticalProfile_of_notMem hnot]
  have hvp : v p = 1 := by
    have hrepp : rep p = tPlus := by simp [rep, show p ≠ 0 by omega]
    have hmem := htop u tPlus hu_cl ⟨le_rfl, by linarith only [hρ]⟩
    rw [show v p = verticalProfile n Ω' u (rep p) from rfl, hrepp, verticalProfile_of_mem hmem]
  have hv01 : ∀ k, v k = 0 ∨ v k = 1 := fun k ↦ verticalProfile_eq_zero_or_one n Ω' u (rep k)
  let flips : List ℕ := (List.range p).filter (fun i ↦ decide (v i ≠ v (i + 1)))
  let J : List ℝ := flips.map (fun i ↦ if hi : i < p then sList[i]'hi else 0)
  have hflips_mem : ∀ i ∈ flips, i < p ∧ v i ≠ v (i + 1) := by
    intro i hi
    simp only [flips, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
    exact hi
  have hflips_sorted : flips.Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have hJ_sorted : J.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine hflips_sorted.imp_of_mem fun {i j} hi hj hij ↦ ?_
    have hip : i < p := (hflips_mem i hi).1
    have hjp : j < p := (hflips_mem j hj).1
    simp only [hip, hjp, ↓reduceDIte]
    exact List.pairwise_iff_getElem.mp hs_sorted i j hip hjp hij
  have hJ_len_le : J.length ≤ Nat.floor (C * K) := by
    have hfl : flips.length ≤ (List.range p).length := List.length_filter_le _ _
    rw [List.length_map]
    rw [List.length_range] at hfl
    exact hfl.trans hp_le
  have hJ_mem_S : ∀ t ∈ J, t ∈ S := by
    intro t ht
    rw [List.mem_map] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    have hip : i < p := (hflips_mem i hi).1
    simp only [hip, ↓reduceDIte]
    exact (hs_mem _).1 (List.getElem_mem hip)
  have hJ_odd : J.length % 2 = 1 := by
    have hmod := range_countP_mod_two v hv0 hv01 p
    simp only [hvp, one_ne_zero, ↓reduceIte] at hmod
    simpa [J, flips] using hmod
  have hrep_bound : ∀ (j : ℕ) (_hj : j ≤ p),
      rep j ∈ I₀ ∧
        (∀ (i : ℕ) (hi : i < j), sList[i]'(Nat.lt_of_lt_of_le hi _hj) < rep j) ∧
        (∀ i : ℕ, (hi1 : j ≤ i) → (hi2 : i < p) → rep j < sList[i]'hi2) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      have hrep0 : rep 0 = tMinus := by simp [rep]
      rw [hrep0]
      refine ⟨⟨by linarith only [hρ], by linarith only [ht_strict, hρ]⟩, fun _ hi ↦ by omega, ?_⟩
      intro i _ hi2
      have h0S : sList[0]'(by omega) ∈ S := (hs_mem _).1 (List.getElem_mem (by omega))
      have ht_lo := (hS_sub h0S).1
      have hs0_le : sList[0]'(by omega) ≤ sList[i]'hi2 := by
        rcases Nat.eq_or_lt_of_le (Nat.zero_le i) with h0i | h0i
        · subst h0i; rfl
        · exact (List.pairwise_iff_getElem.mp hs_sorted 0 i (by omega) hi2 h0i).le
      exact lt_of_lt_of_le ht_lo hs0_le
    · by_cases hjp : j < p
      · have hrep_eq : rep j = (sList[j - 1]'(by omega) + sList[j]'hjp) / 2 := by
          simp [rep, hj0, hjp]
        have hgap : sList[j - 1]'(by omega) < sList[j]'hjp :=
          List.pairwise_iff_getElem.mp hs_sorted (j - 1) j (by omega) hjp (by omega)
        have hmem_jm1 : sList[j - 1]'(by omega) ∈ Set.Ioo tMinus tPlus :=
          hS_sub ((hs_mem _).1 (List.getElem_mem (by omega)))
        have hmem_j : sList[j]'hjp ∈ Set.Ioo tMinus tPlus :=
          hS_sub ((hs_mem _).1 (List.getElem_mem hjp))
        rw [hrep_eq]
        refine ⟨⟨by linarith only [hmem_jm1.1, hmem_j.1, hρ],
          by linarith only [hmem_jm1.2, hmem_j.2, hρ]⟩, ?_, ?_⟩
        · intro i hi
          have hle : sList[i]'(by omega) ≤ sList[j - 1]'(by omega) := by
            rcases Nat.eq_or_lt_of_le (by omega : i ≤ j - 1) with heq | hlt
            · subst heq; rfl
            · exact (List.pairwise_iff_getElem.mp hs_sorted i (j - 1)
                (by omega) (by omega) hlt).le
          linarith only [hle, hgap]
        · intro i hi1 hi2
          have hle : sList[j]'hjp ≤ sList[i]'hi2 := by
            rcases Nat.eq_or_lt_of_le hi1 with heq | hlt
            · subst heq; rfl
            · exact (List.pairwise_iff_getElem.mp hs_sorted j i hjp hi2 hlt).le
          linarith only [hle, hgap]
      · have hj_eq : j = p := by omega
        subst hj_eq
        have hrep_eq : rep p = tPlus := by simp [rep, hj0]
        rw [hrep_eq]
        refine ⟨⟨by linarith only [ht_strict, hρ], by linarith only [hρ]⟩, ?_,
          fun _ hi1 hi2 ↦ by omega⟩
        intro i hi
        have hpm1 : sList[p - 1]'(by omega) ∈ Set.Ioo tMinus tPlus :=
          hS_sub ((hs_mem _).1 (List.getElem_mem (by omega)))
        have hle : sList[i]'hi ≤ sList[p - 1]'(by omega) := by
          rcases Nat.eq_or_lt_of_le (by omega : i ≤ p - 1) with heq | hlt
          · subst heq; rfl
          · exact (List.pairwise_iff_getElem.mp hs_sorted i (p - 1) hi (by omega) hlt).le
        exact lt_of_le_of_lt hle hpm1.2
  have hprof_eq : ∀ t ∈ I₀ \ S, verticalProfile n Ω' u t = altStep J t := by
    intro t ⟨htI, htS⟩
    let j : ℕ := sList.countP (· < t)
    have hj_le : j ≤ p := List.countP_le_length
    let Kset : Set ℝ := {x ∈ I₀ | (∀ i : ℕ, (hi : i < j) →
        sList[i]'(Nat.lt_of_lt_of_le hi hj_le) < x) ∧
      (∀ i : ℕ, (hi1 : j ≤ i) → (hi2 : i < p) → x < sList[i]'hi2)}
    have hK_conv : Convex ℝ Kset := by
      intro x hx y hy a b ha hb hab
      refine ⟨convex_Icc _ _ hx.1 hy.1 ha hb hab, ?_, ?_⟩
      · intro i hi
        have hx' := hx.2.1 i hi
        have hy' := hy.2.1 i hi
        simp only [smul_eq_mul]
        rcases lt_or_eq_of_le ha with ha_pos | rfl
        · have h1 : a * sList[i]'(Nat.lt_of_lt_of_le hi hj_le) < a * x :=
            mul_lt_mul_of_pos_left hx' ha_pos
          have h2 : b * sList[i]'(Nat.lt_of_lt_of_le hi hj_le) ≤ b * y :=
            mul_le_mul_of_nonneg_left hy'.le hb
          have hcomb : sList[i]'(Nat.lt_of_lt_of_le hi hj_le) =
              a * sList[i]'(Nat.lt_of_lt_of_le hi hj_le) +
                b * sList[i]'(Nat.lt_of_lt_of_le hi hj_le) := by
            rw [← add_mul, hab, one_mul]
          linarith only [h1, h2, hcomb]
        · have hb1 : b = 1 := by linarith only [hab]
          simp [hb1, hy']
      · intro i hi1 hi2
        have hx' := hx.2.2 i hi1 hi2
        have hy' := hy.2.2 i hi1 hi2
        simp only [smul_eq_mul]
        rcases lt_or_eq_of_le ha with ha_pos | rfl
        · have h1 : a * x < a * sList[i]'hi2 := mul_lt_mul_of_pos_left hx' ha_pos
          have h2 : b * y ≤ b * sList[i]'hi2 := mul_le_mul_of_nonneg_left hy'.le hb
          have hcomb : sList[i]'hi2 = a * sList[i]'hi2 + b * sList[i]'hi2 := by
            rw [← add_mul, hab, one_mul]
          linarith only [h1, h2, hcomb]
        · have hb1 : b = 1 := by linarith only [hab]
          simp [hb1, hy']
    have ht_K : t ∈ Kset := by
      have hcb := countP_lt_bound_of_pairwise hs_sorted t
      refine ⟨htI, fun i hi ↦ hcb.1 i hi, fun i hi1 hi2 ↦ ?_⟩
      refine lt_of_le_of_ne (hcb.2 i hi1 hi2) ?_
      intro heq
      apply htS
      rw [heq]
      exact (hs_mem _).1 (List.getElem_mem hi2)
    have hrep_K : rep j ∈ Kset := hrep_bound j hj_le
    have hKS : ∀ x ∈ Kset, euclidPair n u x ∉ frontier Ω' := by
      intro x hx hfr
      have hxS : x ∈ S := mem_fiberSlice_iff.mpr ⟨hx.1, hfr⟩
      obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp ((hs_mem x).2 hxS)
      by_cases hij : i < j
      · exact (hx.2.1 i hij).ne hix
      · exact (hx.2.2 i (by omega) hi).ne hix.symm
    have hv_eq : verticalProfile n Ω' u t = v j :=
      verticalProfile_eq_of_isPreconnected hΩ' u hK_conv.isPreconnected hKS ht_K hrep_K
    have hJ_cnt : J.countP (· < t) =
        ((List.range j).filter (fun i ↦ decide (v i ≠ v (i + 1)))).length := by
      have hcnt_map : J.countP (· < t) =
          flips.countP (fun i ↦ decide ((if hi : i < p then sList[i]'hi else 0) < t)) :=
        List.countP_map
      rw [hcnt_map]
      have hcongr : ∀ i ∈ flips,
          (decide ((if hi : i < p then sList[i]'hi else 0) < t) = true) ↔
            (decide (i < j) = true) := by
        intro i hi
        have hip : i < p := (hflips_mem i hi).1
        simp only [hip, ↓reduceDIte, decide_eq_true_eq]
        refine ⟨fun hlt ↦ ?_, fun hij ↦ (countP_lt_bound_of_pairwise hs_sorted t).1 i hij⟩
        by_contra hge
        exact absurd hlt
          (not_lt_of_ge ((countP_lt_bound_of_pairwise hs_sorted t).2 i (by omega) hip))
      rw [List.countP_congr hcongr, List.countP_eq_length_filter]
      have hflt : flips.filter (fun i ↦ decide (i < j)) =
          (List.range j).filter (fun i ↦ decide (v i ≠ v (i + 1))) := by
        dsimp [flips]
        rw [List.filter_filter]
        have hr_eq : (List.range p).filter (fun i ↦ decide (i < j) && decide (v i ≠ v (i + 1))) =
            ((List.range p).filter (fun i ↦ decide (i < j))).filter
              (fun i ↦ decide (v i ≠ v (i + 1))) := by
          rw [List.filter_filter]
          refine List.filter_congr fun i _ ↦ ?_
          simp [Bool.and_comm]
        rw [hr_eq]
        congr 1
        have hp_eq : List.range p = List.range j ++ (List.range (p - j)).map (j + ·) := by
          conv_lhs => rw [← Nat.add_sub_of_le hj_le, List.range_add]
        rw [hp_eq, List.filter_append]
        have hf1 : (List.range j).filter (fun i ↦ decide (i < j)) = List.range j :=
          List.filter_eq_self.mpr fun i hi ↦ decide_eq_true (List.mem_range.mp hi)
        have hf2 : ((List.range (p - j)).map (j + ·)).filter (fun i ↦ decide (i < j)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro i hi
          rw [List.mem_map] at hi
          obtain ⟨k, _, rfl⟩ := hi
          simp
        rw [hf1, hf2, List.append_nil]
      rw [hflt]
    have halt_eq : altStep J t = v j := by
      rw [altStep_def, hJ_cnt, range_countP_mod_two v hv0 hv01 j]
      rcases hv01 j with hj0 | hj1
      · simp [hj0]
      · simp [hj1]
    exact hv_eq.trans halt_eq.symm
  refine ⟨J.length / 2, J, by omega, hJ_len_le, hJ_sorted, hJ_mem_S,
    fun t ht ↦ hS_sub (hJ_mem_S t ht), hprof_eq⟩

/-- The $L^1$ norm of `|altStep Ju - altStep Jv|` on `I₀` equals the $L^1$ norm of
`|verticalProfile n Ω' u - verticalProfile n Ω' v|` and is bounded by
`6 * sliceLipConst n K * ‖u - v‖`. -/
theorem integral_abs_altStep_canonicalJumpList_le {n : ℕ} (hn : 1 ≤ n)
    {C R ρ K tMinus tPlus : ℝ} (hC : 0 < C) (hK : 0 < K) (hR : 0 < R) (hρ : 0 < ρ)
    (ht_lt : tPlus - tMinus < R)
    {Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ' : IsOpen Ω')
    {x₀' : EuclideanSpace ℝ (Fin (n + 1))} {u₀ : EuclideanSpace ℝ (Fin n)}
    (hE' : IsGlobalAhlforsRegularWith n C (frontier Ω'))
    (hRd : ENNReal.ofReal R ≤ Metric.ediam (frontier Ω'))
    (hbot : ∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc (tMinus - ρ / 2) tMinus →
        euclidPair n w t ∈ (closure Ω')ᶜ)
    (htop : ∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc tPlus (tPlus + ρ / 2) →
        euclidPair n w t ∈ Ω')
    (hcyl : ∀ (w : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      w ∈ Metric.closedBall u₀ (ρ / 2) → t ∈ Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2) →
        euclidPair n w t ∈ Metric.ball x₀' (R / 2))
    {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ goodBaseSet n (projADRMeasure n (frontier Ω') x₀' R) u₀ ρ K)
    (hv : v ∈ goodBaseSet n (projADRMeasure n (frontier Ω') x₀' R) u₀ ρ K)
    {Ju Jv : List ℝ}
    (hJu : ∀ t ∈ Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2) \
      fiberSlice n (frontier Ω') (Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2)) u,
        verticalProfile n Ω' u t = altStep Ju t)
    (hJv : ∀ t ∈ Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2) \
      fiberSlice n (frontier Ω') (Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2)) v,
        verticalProfile n Ω' v t = altStep Jv t) :
    let I₀ := Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2)
    (∫ t in I₀, |altStep Ju t - altStep Jv t| =
      ∫ t in I₀, |verticalProfile n Ω' u t - verticalProfile n Ω' v t|) ∧
    ∫ t in I₀, |altStep Ju t - altStep Jv t| ≤ 6 * sliceLipConst n K * ‖u - v‖ := by
  intro I₀
  have hSu_fin := (fiberSlice_finite_and_ncard_le hC hR hρ ht_lt hΩ' hE' hRd
    hbot htop hcyl hu).1
  have hSv_fin := (fiberSlice_finite_and_ncard_le hC hR hρ ht_lt hΩ' hE' hRd
    hbot htop hcyl hv).1
  have hSu_null : volume (fiberSlice n (frontier Ω') I₀ u) = 0 :=
    hSu_fin.countable.measure_zero volume
  have hSv_null : volume (fiberSlice n (frontier Ω') I₀ v) = 0 :=
    hSv_fin.countable.measure_zero volume
  have hae : (fun t ↦ |altStep Ju t - altStep Jv t|) =ᵐ[volume.restrict I₀]
      fun t ↦ |verticalProfile n Ω' u t - verticalProfile n Ω' v t| := by
    have h1 : ∀ᵐ t ∂volume.restrict I₀, t ∈ I₀ := ae_restrict_mem measurableSet_Icc
    have h2 : ∀ᵐ t ∂volume.restrict I₀, t ∉ fiberSlice n (frontier Ω') I₀ u := by
      rw [ae_iff]
      have hsub : {t | ¬ t ∉ fiberSlice n (frontier Ω') I₀ u} = fiberSlice n (frontier Ω') I₀ u :=
        by ext t; simp
      rw [hsub, Measure.restrict_apply']
      · exact measure_mono_null Set.inter_subset_left hSu_null
      · exact measurableSet_Icc
    have h3 : ∀ᵐ t ∂volume.restrict I₀, t ∉ fiberSlice n (frontier Ω') I₀ v := by
      rw [ae_iff]
      have hsub : {t | ¬ t ∉ fiberSlice n (frontier Ω') I₀ v} = fiberSlice n (frontier Ω') I₀ v :=
        by ext t; simp
      rw [hsub, Measure.restrict_apply']
      · exact measure_mono_null Set.inter_subset_left hSv_null
      · exact measurableSet_Icc
    filter_upwards [h1, h2, h3] with t htI htSu htSv
    rw [hJu t ⟨htI, htSu⟩, hJv t ⟨htI, htSv⟩]
  have hint_eq : ∫ t in I₀, |altStep Ju t - altStep Jv t| =
      ∫ t in I₀, |verticalProfile n Ω' u t - verticalProfile n Ω' v t| :=
    setIntegral_congr_ae measurableSet_Icc ((ae_restrict_iff' measurableSet_Icc).mp hae)
  refine ⟨hint_eq, hint_eq.symm ▸ ?_⟩
  exact integral_abs_verticalProfile_sub_le hn hC hK hR hρ ht_lt hΩ' hE' hRd
    hbot htop hcyl hu hv

end CanonicalJumpList

/-! ### Quantitative BPLG Theorem -/

section QuantitativeBPLG

private theorem isGlobalAhlforsRegularWith_image_linearIsometryEquiv {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsGlobalAhlforsRegularWith n C E)
    (T : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    IsGlobalAhlforsRegularWith n C (T '' E) := by
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵢ EuclideanSpace ℝ (Fin (n + 1)) := T.toIsometryEquiv
  refine ⟨T.toHomeomorph.isClosed_image.mpr hE.isClosed, ?_, hE.const_pos, ?_⟩
  · change μH[(n : ℝ)] (e '' E) ≠ 0
    rw [e.hausdorffMeasure_image]
    exact hE.hausdorffMeasure_ne_zero
  · rintro _ ⟨x, hx, rfl⟩ r hr hle
    have hdiam : Metric.ediam (T '' E) = Metric.ediam E := e.ediam_image E
    rw [hdiam] at hle
    have hinter : (T '' E) ∩ Metric.ball (T x) r = e '' (E ∩ Metric.ball x r) := by
      ext z
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨w, hw, rfl⟩, hball⟩
        refine ⟨w, ⟨hw, ?_⟩, rfl⟩
        rw [Metric.mem_ball, dist_eq_norm, ← map_sub, T.norm_map] at hball
        simpa [Metric.mem_ball, dist_eq_norm] using hball
      · rintro ⟨w, ⟨hw, hball⟩, rfl⟩
        refine ⟨⟨w, hw, rfl⟩, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm] at hball ⊢
        change ‖T w - T x‖ < r
        rwa [← map_sub, T.norm_map]
    rw [hinter, e.hausdorffMeasure_image]
    exact ⟨hE.le_hausdorffMeasure hx hr hle, hE.hausdorffMeasure_le hx hr hle⟩

private theorem exists_finset_mem_measure_ge_div {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (S : Finset ι) (hSne : S.Nonempty) (F : ι → Set α) {A : Set α}
    (hcov : A ⊆ ⋃ i ∈ S, F i) (hA_fin : μ A ≠ ⊤) {target : ℝ≥0∞}
    (hA_ge : (S.card : ℝ≥0∞) * target ≤ μ A) :
    ∃ i ∈ S, target ≤ μ (F i) := by
  by_contra hno
  push Not at hno
  have htarget_ne_top : target ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (Nat.cast_ne_zero.mpr hSne.card_pos.ne')] at hA_ge
    exact hA_fin (top_unique hA_ge)
  have hsum_le : μ A ≤ ∑ i ∈ S, μ (F i) := (measure_mono hcov).trans (measure_biUnion_finset_le S F)
  have hF_ne_top : ∀ i ∈ S, μ (F i) ≠ ⊤ := fun i hi ↦
    ((hno i hi).trans (lt_top_iff_ne_top.mpr htarget_ne_top)).ne
  have hlt_real : ∀ i ∈ S, (μ (F i)).toReal < target.toReal := fun i hi ↦
    (ENNReal.toReal_lt_toReal (hF_ne_top i hi) htarget_ne_top).mpr (hno i hi)
  have hsum_real_lt : ∑ i ∈ S, (μ (F i)).toReal < ∑ _i ∈ S, target.toReal :=
    Finset.sum_lt_sum_of_nonempty hSne hlt_real
  have hsum_eq : (∑ i ∈ S, μ (F i)).toReal = ∑ i ∈ S, (μ (F i)).toReal :=
    ENNReal.toReal_sum hF_ne_top
  have hprod_eq : (∑ _i ∈ S, target.toReal) = ((S.card : ℝ≥0∞) * target).toReal := by
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hsum_ne_top : ∑ i ∈ S, μ (F i) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun i hi ↦ (hF_ne_top i hi).lt_top).ne
  have hA_toReal_le : (μ A).toReal ≤ (∑ i ∈ S, μ (F i)).toReal :=
    ENNReal.toReal_mono hsum_ne_top hsum_le
  have hprod_toReal_le : ((S.card : ℝ≥0∞) * target).toReal ≤ (μ A).toReal :=
    ENNReal.toReal_mono hA_fin hA_ge
  linarith only [hprod_toReal_le, hA_toReal_le, hsum_eq, hsum_real_lt, hprod_eq]

/-- David--Jerison quantitative Big Pieces of Lipschitz Graphs (BPLG) theorem: for every dimension
`n ≥ 1` and constants `C, c > 0`, there exist `ε > 0` and `M > 0` depending only on `n, C, c` such
that for every open set `Ω ⊆ ℝⁿ⁺¹` whose frontier is `(n, C)`-ADR and which satisfies the two-sided
corkscrew condition with constant `c`, `frontier Ω` satisfies
`HasBigPiecesLipschitzGraphsWith n C ε M (frontier Ω)`. -/
theorem hasBigPiecesLipschitzGraphsWith_of_twoSidedCorkscrew
    {n : ℕ} (hn : 1 ≤ n) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ (ε : ℝ) (M : ℝ≥0), 0 < ε ∧ 0 < M ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        IsOpen Ω → IsGlobalAhlforsRegularWith n C (frontier Ω) →
          HasTwoSidedCorkscrewWith c Ω →
            HasBigPiecesLipschitzGraphsWith n C ε M (frontier Ω) := by
  by_cases hregime : C < 1 ∨ 1 / 2 < c
  · refine ⟨1, 1, one_pos, one_pos, fun Ω _ hADR hCork ↦ ?_⟩
    exfalso
    rcases hregime with hC1 | hc2
    · exact absurd (hADR.one_le_const hn) (not_le_of_gt hC1)
    · exact absurd (hADR.corkscrew_le_half hn hCork) (not_le_of_gt hc2)
  rw [not_or, not_lt, not_lt] at hregime
  obtain ⟨hC_one, hc_half⟩ := hregime
  let K : ℝ := 2 * C * (100 / c) ^ n
  have hK_pos : 0 < K := by positivity
  let N₀ : ℕ := Nat.floor (C * K)
  have hN₀_pos : 1 ≤ N₀ := by
    have hc200 : 1 ≤ 100 / c := by
      rw [one_le_div hc]; linarith only [hc_half]
    have hK_ge : 2 ≤ K := by
      have hpow : 1 ≤ (100 / c) ^ n := one_le_pow₀ hc200
      nlinarith only [hC_one, hpow]
    have hCK_ge : 1 ≤ C * K := by nlinarith only [hC_one, hK_ge]
    exact Nat.le_floor (by norm_num; exact hCK_ge)
  let M₀ : ℝ := sliceLipConst n K
  have hM₀_pos : 0 < M₀ := sliceLipConst_pos n hK_pos
  let Mreal : ℝ := (8 / c) ^ N₀ * (6 * M₀)
  have hMreal_pos : 0 < Mreal := by positivity
  let M : ℝ≥0 := ⟨Mreal, hMreal_pos.le⟩
  have hM_pos : 0 < M := hMreal_pos
  let Ntr : ℕ := (validMergeTraces N₀).card
  have hNtr_pos : 1 ≤ Ntr := Finset.Nonempty.card_pos (validMergeTraces_nonempty hN₀_pos)
  let ε : ℝ := euclidUnitBallVol n / (2 * euclidHaarRatio n * Ntr) * (c / 20) ^ n
  have hω_pos : 0 < euclidUnitBallVol n := euclidUnitBallVol_pos n
  have hα_pos : 0 < euclidHaarRatio n := euclidHaarRatio_pos n
  have hε_pos : 0 < ε := by positivity
  refine ⟨ε, M, hε_pos, hM_pos, fun Ω hΩ hADR hCork ↦ ?_⟩
  refine ⟨hADR, hε_pos, hM_pos, ?_⟩
  intro x₀ hx₀ R hR hRd
  have hR2_le : ENNReal.ofReal (R / 2) ≤ Metric.ediam (frontier Ω) :=
    (ENNReal.ofReal_le_ofReal (by linarith only [hR])).trans hRd
  obtain ⟨⟨yPlus, hyPlus⟩, ⟨yMinus, hyMinus⟩⟩ := hCork.exists_balls hx₀ (by positivity) hR2_le
  have hyPlus' : Metric.ball yPlus (c * R / 2) ⊆ Ω ∩ Metric.ball x₀ (R / 2) := by
    have heq : c * (R / 2) = c * R / 2 := by ring
    rwa [← heq]
  have hyMinus' : Metric.ball yMinus (c * R / 2) ⊆ (closure Ω)ᶜ ∩ Metric.ball x₀ (R / 2) := by
    have heq : c * (R / 2) = c * R / 2 := by ring
    rwa [← heq]
  obtain ⟨T, u₀, tMinus, tPlus, ht_lt, _, ht_ltR, hbot, htop, hcyl⟩ :=
    exists_corkscrewCylinder hc hR hyPlus' hyMinus'
  let ρ : ℝ := c * R / 2
  have hρ : 0 < ρ := by positivity
  let Ω' : Set (EuclideanSpace ℝ (Fin (n + 1))) := T '' Ω
  have hΩ' : IsOpen Ω' := T.toHomeomorph.isOpen_image.mpr hΩ
  have hfr_eq : frontier Ω' = T '' frontier Ω := (T.toHomeomorph.image_frontier Ω).symm
  have hE' : IsGlobalAhlforsRegularWith n C (frontier Ω') := by
    rw [hfr_eq]
    exact isGlobalAhlforsRegularWith_image_linearIsometryEquiv hADR T
  have hRd' : ENNReal.ofReal R ≤ Metric.ediam (frontier Ω') := by
    rw [hfr_eq]
    change ENNReal.ofReal R ≤ Metric.ediam (T.toIsometryEquiv '' frontier Ω)
    rw [T.toIsometryEquiv.ediam_image]
    exact hRd
  let x₀' : EuclideanSpace ℝ (Fin (n + 1)) := T x₀
  let ν : Measure (EuclideanSpace ℝ (Fin n)) := projADRMeasure n (frontier Ω') x₀' R
  have hx₀' : x₀' ∈ frontier Ω' := hfr_eq ▸ ⟨x₀, hx₀, rfl⟩
  have hν_le : ν Set.univ ≤ ENNReal.ofReal (C * R ^ n) :=
    projADRMeasure_univ_le hE' hx₀' hR hRd'
  let G₀ : Set (EuclideanSpace ℝ (Fin n)) := goodBaseSet n ν u₀ ρ K
  have hG₀_vol :
      ENNReal.ofReal ((1 / 2) * euclidUnitBallVol n * (c / 20) ^ n * R ^ n) ≤ volume G₀ :=
    volume_goodBaseSet_ge hc hC hR rfl rfl hν_le u₀
  have hG₀_fin : volume G₀ ≠ ⊤ :=
    ((measure_mono (fun _ hu ↦ (mem_goodBaseSet_iff.mp hu).1 :
      G₀ ⊆ Metric.ball u₀ (ρ / 10))).trans_lt measure_ball_lt_top).ne
  let I₀ : Set ℝ := Set.Icc (tMinus - ρ / 2) (tPlus + ρ / 2)
  have hjump : ∀ u ∈ G₀, ∃ (r : ℕ) (J : List ℝ),
      J.length = 2 * r + 1 ∧ J.length ≤ N₀ ∧ J.Pairwise (· < ·) ∧
        (∀ t ∈ J, t ∈ fiberSlice n (frontier Ω') I₀ u) ∧
        (∀ t ∈ J, t ∈ Set.Ioo tMinus tPlus) ∧
        (∀ t ∈ I₀ \ fiberSlice n (frontier Ω') I₀ u, verticalProfile n Ω' u t = altStep J t) :=
    fun u hu ↦ exists_canonicalJumpList hC hR hρ ht_ltR ht_lt.le hΩ' hE' hRd'
      hbot htop hcyl hu
  classical
  let J : EuclideanSpace ℝ (Fin n) → List ℝ := fun u ↦
    if hu : u ∈ G₀ then (hjump u hu).choose_spec.choose else []
  have hJ_spec : ∀ u (hu : u ∈ G₀),
      (∃ r, (J u).length = 2 * r + 1) ∧ (J u).length ≤ N₀ ∧ (J u).Pairwise (· < ·) ∧
        (∀ t ∈ J u, t ∈ fiberSlice n (frontier Ω') I₀ u) ∧
        (∀ t ∈ J u, t ∈ Set.Ioo tMinus tPlus) ∧
        (∀ t ∈ I₀ \ fiberSlice n (frontier Ω') I₀ u,
          verticalProfile n Ω' u t = altStep (J u) t) := by
    intro u hu
    have hsp := (hjump u hu).choose_spec.choose_spec
    simp only [J, hu, ↓reduceDIte]
    exact ⟨⟨(hjump u hu).choose, hsp.1⟩, hsp.2⟩
  let F : List ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun σ ↦
    {u ∈ G₀ | mergeTrace (J u) = σ}
  have hG₀_cov : G₀ ⊆ ⋃ σ ∈ validMergeTraces N₀, F σ := by
    intro u hu
    obtain ⟨⟨r, hr⟩, hN, _⟩ := hJ_spec u hu
    exact Set.mem_biUnion (mergeTrace_mem_validMergeTraces hr hN) ⟨hu, rfl⟩
  let target : ℝ≥0∞ := ENNReal.ofReal (euclidUnitBallVol n / (2 * Ntr) * (c / 20) ^ n * R ^ n)
  have hG₀_ge_prod : (Ntr : ℝ≥0∞) * target ≤ volume G₀ := by
    have heq : (Ntr : ℝ≥0∞) * target =
        ENNReal.ofReal ((1 / 2) * euclidUnitBallVol n * (c / 20) ^ n * R ^ n) := by
      have hNtr_ne : (Ntr : ℝ) ≠ 0 := by exact_mod_cast (by omega : Ntr ≠ 0)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      field_simp [hNtr_ne]
    exact heq.symm ▸ hG₀_vol
  obtain ⟨σ, _, hFσ_vol⟩ := exists_finset_mem_measure_ge_div volume (validMergeTraces N₀)
    (validMergeTraces_nonempty hN₀_pos) F hG₀_cov hG₀_fin hG₀_ge_prod
  let tStar : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ survivingJump (J u)
  have htStar_lip : LipschitzOnWith M tStar (F σ) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    obtain ⟨⟨ru, hru⟩, hNu, hJu_pw, _, hJu_oo, hJu_prof⟩ := hJ_spec u hu.1
    obtain ⟨⟨rv, hrv⟩, _, hJv_pw, _, hJv_oo, hJv_prof⟩ := hJ_spec v hv.1
    have htrace : mergeTrace (J u) = mergeTrace (J v) := hu.2.trans hv.2.symm
    have h1 := abs_survivingJump_sub_le hc hc_half hR ht_ltR hJu_pw hJv_pw
      (by omega) (by omega) hNu hJu_oo hJv_oo htrace
    have h2 := (integral_abs_altStep_canonicalJumpList_le hn hC hK_pos hR hρ ht_ltR
      hΩ' hE' hRd' hbot htop hcyl hu.1 hv.1 hJu_prof hJv_prof).2
    have h3 : |tStar u - tStar v| ≤ (8 / c) ^ N₀ * (6 * M₀ * ‖u - v‖) := by
      calc |tStar u - tStar v|
          ≤ (8 / c) ^ N₀ * ∫ t in I₀, |altStep (J u) t - altStep (J v) t| := h1
        _ ≤ (8 / c) ^ N₀ * (6 * M₀ * ‖u - v‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hMval : (M : ℝ) = Mreal := rfl
    rw [Real.dist_eq, dist_eq_norm, hMval]
    dsimp [Mreal]
    linarith only [h3]
  obtain ⟨φ, hφ_lip, hφ_eq⟩ := htStar_lip.extend_real
  let Γ₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) := Set.range (fun u ↦ euclidPair n u (φ u))
  let Γ : Set (EuclideanSpace ℝ (Fin (n + 1))) := T.symm '' Γ₀
  refine ⟨Γ, ⟨T.symm, φ, hφ_lip, rfl⟩, ?_⟩
  have hF_img_sub : F σ ⊆ (euclidProj n) '' (frontier Ω' ∩ Metric.ball x₀' R ∩ Γ₀) := by
    intro u hu
    obtain ⟨⟨ru, hru⟩, _, _, hJu_S, _, _⟩ := hJ_spec u hu.1
    have hmem_J : tStar u ∈ J u := survivingJump_mem hru
    have hmem_S := mem_fiberSlice_iff.mp (hJu_S (tStar u) hmem_J)
    have hu_cl : u ∈ Metric.closedBall u₀ (ρ / 2) := by
      have hu_ball : u ∈ Metric.ball u₀ (ρ / 10) := (mem_goodBaseSet_iff.mp hu.1).1
      rw [Metric.mem_ball] at hu_ball; rw [Metric.mem_closedBall]; linarith only [hu_ball, hρ]
    have hmem_ball_half : euclidPair n u (tStar u) ∈ Metric.ball x₀' (R / 2) :=
      hcyl u (tStar u) hu_cl hmem_S.1
    have hmem_ball : euclidPair n u (tStar u) ∈ Metric.ball x₀' R := by
      rw [Metric.mem_ball] at hmem_ball_half ⊢; linarith only [hmem_ball_half, hR]
    have hφu : φ u = tStar u := (hφ_eq hu).symm
    refine ⟨euclidPair n u (φ u), ⟨⟨hφu ▸ hmem_S.2, hφu ▸ hmem_ball⟩, ⟨u, rfl⟩⟩,
      euclidProj_euclidPair n u (φ u)⟩
  have hproj_haus : μH[(n : ℝ)] (F σ) ≤
      μH[(n : ℝ)] (frontier Ω' ∩ Metric.ball x₀' R ∩ Γ₀) := by
    have h1 := (lipschitzWith_euclidProj n).hausdorffMeasure_image_le
      (Nat.cast_nonneg n) (frontier Ω' ∩ Metric.ball x₀' R ∩ Γ₀)
    simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h1
    exact (measure_mono hF_img_sub).trans h1
  have hT_inter : T '' (frontier Ω ∩ Metric.ball x₀ R ∩ Γ) =
      frontier Ω' ∩ Metric.ball x₀' R ∩ Γ₀ := by
    ext p
    refine ⟨?_, ?_⟩
    · rintro ⟨q, ⟨⟨hq_fr, hq_ball⟩, hq_Γ⟩, rfl⟩
      refine ⟨⟨hfr_eq ▸ ⟨q, hq_fr, rfl⟩, ?_⟩, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm] at hq_ball ⊢
        change ‖T q - T x₀‖ < R
        rwa [← map_sub, T.norm_map]
      · rcases hq_Γ with ⟨p₀, hp₀, hTp⟩
        rw [← hTp, T.apply_symm_apply]
        exact hp₀
    · rintro ⟨⟨hp_fr, hp_ball⟩, hp_Γ⟩
      rw [hfr_eq] at hp_fr
      obtain ⟨q, hq_fr, hTq⟩ := hp_fr
      refine ⟨q, ⟨⟨hq_fr, ?_⟩, ?_⟩, hTq⟩
      · rw [Metric.mem_ball, dist_eq_norm] at hp_ball ⊢
        have hball' : ‖T q - T x₀‖ < R := by rwa [hTq]
        rwa [← map_sub, T.norm_map] at hball'
      · exact ⟨p, hp_Γ, by simp [← hTq]⟩
  have hT_haus : μH[(n : ℝ)] (frontier Ω ∩ Metric.ball x₀ R ∩ Γ) =
      μH[(n : ℝ)] (frontier Ω' ∩ Metric.ball x₀' R ∩ Γ₀) := by
    rw [← hT_inter]
    exact (T.toIsometryEquiv.hausdorffMeasure_image n _).symm
  have hF_haus_eq : ENNReal.ofReal (euclidHaarRatio n) * μH[(n : ℝ)] (F σ) = volume (F σ) :=
    (euclideanSpace_volume_apply n (F σ)).symm
  have hε_le_prod : ENNReal.ofReal (euclidHaarRatio n) * ENNReal.ofReal (ε * R ^ n) ≤ target := by
    rw [← ENNReal.ofReal_mul hα_pos.le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    dsimp [ε]
    field_simp [hα_pos.ne']
  have hprod_le_haus :
      ENNReal.ofReal (euclidHaarRatio n) * ENNReal.ofReal (ε * R ^ n) ≤
        ENNReal.ofReal (euclidHaarRatio n) * μH[(n : ℝ)] (F σ) :=
    hε_le_prod.trans (hFσ_vol.trans_eq hF_haus_eq.symm)
  have hε_le_F : ENNReal.ofReal (ε * R ^ n) ≤ μH[(n : ℝ)] (F σ) := by
    have hpos_α : ENNReal.ofReal (euclidHaarRatio n) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hα_pos).ne'
    have hne_top_α : ENNReal.ofReal (euclidHaarRatio n) ≠ ⊤ := ENNReal.ofReal_ne_top
    rwa [← ENNReal.mul_le_mul_iff_right hpos_α hne_top_α]
  exact hε_le_F.trans (hproj_haus.trans_eq hT_haus.symm)

end QuantitativeBPLG

/-! ### Quantitative Uniform Rectifiability Theorem -/

section QuantitativeUR

/-- David--Jerison quantitative uniform rectifiability theorem: for every dimension `n ≥ 1` and
constants `C, c > 0`, there exist `ε > 0` and `M' > 0` depending only on `n, C, c` such that for
every open set `Ω ⊆ ℝⁿ⁺¹` whose frontier is `(n, C)`-ADR and which satisfies the two-sided
corkscrew condition with constant `c`, `frontier Ω` is uniformly `n`-rectifiable with parameters
`(C, ε, M')`. -/
theorem isUniformlyRectifiableWith_of_twoSidedCorkscrew
    {n : ℕ} (hn : 1 ≤ n) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ (ε : ℝ) (M' : ℝ≥0), 0 < ε ∧ 0 < M' ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        IsOpen Ω → IsGlobalAhlforsRegularWith n C (frontier Ω) →
          HasTwoSidedCorkscrewWith c Ω →
            IsUniformlyRectifiableWith n C ε M' (frontier Ω) := by
  obtain ⟨ε, M, hε_pos, hM_pos, hBPLG⟩ :=
    hasBigPiecesLipschitzGraphsWith_of_twoSidedCorkscrew
      hn hC hc
  let M'real : ℝ := 2 * Real.sqrt (1 + (M : ℝ) ^ 2)
  have hsqrt_ge : 1 ≤ Real.sqrt (1 + (M : ℝ) ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith only [sq_nonneg (M : ℝ)])
  have hM'_pos_real : 0 < M'real := by dsimp [M'real]; linarith only [hsqrt_ge]
  let M' : ℝ≥0 := ⟨M'real, hM'_pos_real.le⟩
  have hM'_pos : 0 < M' := hM'_pos_real
  refine ⟨ε, M', hε_pos, hM'_pos, fun Ω hΩ hADR hCork ↦ ?_⟩
  have hb := hBPLG Ω hΩ hADR hCork
  refine ⟨hb.1, hε_pos, hM'_pos, ?_⟩
  intro x₀ hx₀ R hR hRd
  obtain ⟨Γ, ⟨T, φ, hφ_lip, rfl⟩, hΓ_meas⟩ := hb.2.2.2 x₀ hx₀ R hR hRd
  have hne : (frontier Ω ∩ Metric.ball x₀ R ∩
      T '' Set.range (fun u ↦ euclidPair n u (φ u))).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty] at hΓ_meas
    have hpos : 0 < ENNReal.ofReal (ε * R ^ n) := ENNReal.ofReal_pos.mpr (by positivity)
    exact absurd (hpos.trans_le hΓ_meas) (lt_irrefl 0)
  obtain ⟨p, hp_mem, hp_Γ⟩ := hne
  obtain ⟨up, hup, rfl⟩ := hp_Γ
  obtain ⟨u₀, rfl⟩ := hup
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun w ↦ T (euclidPair n (u₀ + (2 : ℝ) • w) (φ (u₀ + (2 : ℝ) • w)))
  have hg_lip : LipschitzWith M' g := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖g w₁ - g w₂‖ ^ 2 ≤ ((M' : ℝ) * ‖w₁ - w₂‖) ^ 2 := by
      have hdiff : g w₁ - g w₂ =
          T (euclidPair n ((2 : ℝ) • (w₁ - w₂))
            (φ (u₀ + (2 : ℝ) • w₁) - φ (u₀ + (2 : ℝ) • w₂))) := by
        dsimp [g]
        rw [← map_sub, ← euclidPair_sub]
        congr 2
        ext i; simp; ring
      rw [hdiff, T.norm_map, norm_sq_euclidPair]
      have h2w : ‖(2 : ℝ) • (w₁ - w₂)‖ ^ 2 = 4 * ‖w₁ - w₂‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
        norm_num
      have hφ_diff : |φ (u₀ + (2 : ℝ) • w₁) - φ (u₀ + (2 : ℝ) • w₂)| ≤
          (M : ℝ) * (2 * ‖w₁ - w₂‖) := by
        have hd := hφ_lip.dist_le_mul (u₀ + (2 : ℝ) • w₁) (u₀ + (2 : ℝ) • w₂)
        rw [Real.dist_eq, dist_eq_norm] at hd
        have hsub : u₀ + (2 : ℝ) • w₁ - (u₀ + (2 : ℝ) • w₂) = (2 : ℝ) • (w₁ - w₂) := by
          ext i; simp; ring
        rwa [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)] at hd
      have hφ_sq : (φ (u₀ + (2 : ℝ) • w₁) - φ (u₀ + (2 : ℝ) • w₂)) ^ 2 ≤
          4 * (M : ℝ) ^ 2 * ‖w₁ - w₂‖ ^ 2 := by
        rw [← sq_abs]
        have h1 := sq_le_sq' (by linarith only [abs_nonneg (φ (u₀ + (2 : ℝ) • w₁) -
          φ (u₀ + (2 : ℝ) • w₂)), hφ_diff]) hφ_diff
        linarith only [h1]
      have hM'sq : (M' : ℝ) ^ 2 = 4 * (1 + (M : ℝ) ^ 2) := by
        have hM'val : (M' : ℝ) = M'real := rfl
        rw [hM'val]
        dsimp [M'real]
        rw [mul_pow, Real.sq_sqrt (by linarith only [sq_nonneg (M : ℝ)])]
        norm_num
      rw [h2w, mul_pow, hM'sq]
      linarith only [hφ_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg M'.2 (norm_nonneg _))).mp hsq
  have hcov : Metric.ball x₀ R ∩ T '' Set.range (fun u ↦ euclidPair n u (φ u)) ⊆
      g '' Metric.ball 0 R := by
    rintro q ⟨hq_ball, ⟨_, ⟨u, rfl⟩, rfl⟩⟩
    let w : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (u - u₀)
    refine ⟨w, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hproj_le : ‖u - u₀‖ ≤ ‖T (euclidPair n u (φ u)) - T (euclidPair n u₀ (φ u₀))‖ := by
        rw [← map_sub, T.norm_map, ← euclidPair_sub]
        have heq := euclidProj_euclidPair n (u - u₀) (φ u - φ u₀)
        calc ‖u - u₀‖ = ‖euclidProj n (euclidPair n (u - u₀) (φ u - φ u₀))‖ := by rw [heq]
          _ ≤ ‖euclidPair n (u - u₀) (φ u - φ u₀)‖ := norm_euclidProj_le n _
      have hq_dist : ‖T (euclidPair n u (φ u)) - x₀‖ < R := by
        simpa [Metric.mem_ball, dist_eq_norm] using hq_ball
      have hp_dist : ‖x₀ - T (euclidPair n u₀ (φ u₀))‖ < R := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hp_mem.2
      have htri : ‖T (euclidPair n u (φ u)) - T (euclidPair n u₀ (φ u₀))‖ < 2 * R := by
        calc ‖T (euclidPair n u (φ u)) - T (euclidPair n u₀ (φ u₀))‖
            = ‖(T (euclidPair n u (φ u)) - x₀) + (x₀ - T (euclidPair n u₀ (φ u₀)))‖ := by
              rw [sub_add_sub_cancel]
          _ ≤ ‖T (euclidPair n u (φ u)) - x₀‖ + ‖x₀ - T (euclidPair n u₀ (φ u₀))‖ :=
              norm_add_le _ _
          _ < R + R := add_lt_add hq_dist hp_dist
          _ = 2 * R := by ring
      linarith only [hproj_le, htri]
    · dsimp [g, w]
      have hu_eq : u₀ + (2 : ℝ) • ((1 / 2 : ℝ) • (u - u₀)) = u := by
        ext i; simp
      rw [hu_eq]
  have hsub : frontier Ω ∩ Metric.ball x₀ R ∩ T '' Set.range (fun u ↦ euclidPair n u (φ u)) ⊆
      frontier Ω ∩ Metric.ball x₀ R ∩ g '' Metric.ball 0 R := by
    intro q ⟨⟨hq_fr, hq_ball⟩, hq_Γ⟩
    exact ⟨⟨hq_fr, hq_ball⟩, hcov ⟨hq_ball, hq_Γ⟩⟩
  exact ⟨g, hg_lip.lipschitzOnWith, hΓ_meas.trans (measure_mono hsub)⟩

end QuantitativeUR

/-! ### Uniform Rectifiability Implies Countable Rectifiability -/

section CountableRectifiability

private theorem hausdorffMeasure_inter_ball_lt_top {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hADR : IsGlobalAhlforsRegularWith n C E)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀_le : ENNReal.ofReal r₀ ≤ Metric.ediam E) (k : ℕ) :
    μH[(n : ℝ)] (E ∩ Metric.ball 0 (k + 1)) < ⊤ := by
  let F : Set (EuclideanSpace ℝ (Fin (n + 1))) := E ∩ Metric.closedBall 0 (k + 1)
  have hF_compact : IsCompact F := (isCompact_closedBall 0 ((k : ℝ) + 1)).inter_left hADR.isClosed
  obtain ⟨s, hs_sub, hs_cov⟩ := hF_compact.elim_nhds_subcover (fun x ↦ Metric.ball x r₀)
    (fun x _ ↦ Metric.ball_mem_nhds x hr₀)
  have hF_le : μH[(n : ℝ)] F ≤ (s.card : ℝ≥0∞) * ENNReal.ofReal (C * r₀ ^ n) := by
    have hcov' : F ⊆ ⋃ x ∈ s, E ∩ Metric.ball x r₀ := by
      intro y hy
      have hy_cov := hs_cov hy
      simp only [Set.mem_iUnion, exists_prop] at hy_cov
      obtain ⟨x, hx, hyx⟩ := hy_cov
      exact Set.mem_biUnion hx ⟨hy.1, hyx⟩
    calc
      μH[(n : ℝ)] F
          ≤ μH[(n : ℝ)] (⋃ x ∈ s, E ∩ Metric.ball x r₀) := measure_mono hcov'
      _ ≤ ∑ x ∈ s, μH[(n : ℝ)] (E ∩ Metric.ball x r₀) := measure_biUnion_finset_le s _
      _ ≤ ∑ _x ∈ s, ENNReal.ofReal (C * r₀ ^ n) :=
          Finset.sum_le_sum fun x hx ↦ hADR.hausdorffMeasure_le (hs_sub x hx).1 hr₀ hr₀_le
      _ = (s.card : ℝ≥0∞) * ENNReal.ofReal (C * r₀ ^ n) := by simp [Finset.sum_const]
  have hE_sub : E ∩ Metric.ball 0 (k + 1) ⊆ F :=
    Set.inter_subset_inter_right E Metric.ball_subset_closedBall
  exact (measure_mono hE_sub).trans_lt (hF_le.trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top))

private theorem hausdorffMeasure_purelyUnrectifiable_slice_eq_zero {n : ℕ}
    {C ε : ℝ} {M' : ℝ≥0} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hUR : IsUniformlyRectifiableWith n C ε M' E)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀_le : r₀ ≤ 1) (hEdiam : ENNReal.ofReal r₀ ≤ Metric.ediam E)
    (k : ℕ) :
    let E_k := E ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (k + 1)
    ∃ R_k U_k : Set (EuclideanSpace ℝ (Fin (n + 1))),
      E_k = R_k ∪ U_k ∧ TauCeti.CountablyRectifiable n R_k ∧ μH[(n : ℝ)] U_k = 0 := by
  intro E_k
  have hADR := hUR.1
  have hε := hUR.2.1
  have hBPLI := hUR.2.2.2
  have hEm : MeasurableSet E_k := hADR.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hE_fin : μH[(n : ℝ)] E_k < ⊤ := hausdorffMeasure_inter_ball_lt_top hADR hr₀ hEdiam k
  have hE_he_ne_top : μHE[n] E_k ≠ ⊤ := by
    rw [euclideanHausdorffMeasure_eq_euclidHaarRatio_smul n]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE_fin).ne
  obtain ⟨R_k, U_k, hEU, hdisj, hRm, hUm, hRk, hUk⟩ :=
    MeasureTheory.exists_measurableSet_rectifiable_purelyUnrectifiable_union hEm hE_he_ne_top
  refine ⟨R_k, U_k, hEU, hRk, ?_⟩
  by_contra hUk_ne0
  have hUk_fin : μH[(n : ℝ)] U_k < ⊤ :=
    (measure_mono (hEU ▸ Set.subset_union_right)).trans_lt hE_fin
  have hUk_pos : 0 < (μH[(n : ℝ)] U_k).toReal :=
    ENNReal.toReal_pos hUk_ne0 hUk_fin.ne
  let η : ℝ := ε / (C * 6 ^ n) * (μH[(n : ℝ)] U_k).toReal
  have hC := hADR.const_pos
  have hη_pos : 0 < η := by positivity
  let μ_k : Measure (EuclideanSpace ℝ (Fin (n + 1))) := (μH[(n : ℝ)]).restrict E_k
  have hfin_μk : IsFiniteMeasure μ_k := ⟨by simpa [μ_k] using hE_fin⟩
  have hwr_μk : Measure.WeaklyRegular μ_k :=
    Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure μ_k
  have hor_μk : Measure.OuterRegular μ_k := hwr_μk.toOuterRegular
  obtain ⟨V, hUV, hV_open, hV_sdiff⟩ :=
    hUm.exists_isOpen_sdiff_lt (μ := μ_k) (measure_ne_top μ_k U_k)
      (ENNReal.ofReal_pos.mpr hη_pos).ne'
  have hS_meas : MeasurableSet ((E_k ∩ V) \ U_k) :=
    (hEm.inter hV_open.measurableSet).diff hUm
  have hS_lt : μH[(n : ℝ)] ((E_k ∩ V) \ U_k) < ENNReal.ofReal η := by
    have heq : (E_k ∩ V) \ U_k = (V \ U_k) ∩ E_k := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    rw [heq, ← Measure.restrict_apply (hV_open.measurableSet.diff hUm)]
    exact hV_sdiff.2
  have hr_ex : ∀ x ∈ U_k, ∃ r : ℝ,
      0 < r ∧ 6 * r ≤ r₀ ∧ Metric.ball x (6 * r) ⊆ V ∩ Metric.ball 0 (k + 1) := by
    intro x hx
    have hx_V : x ∈ V ∩ Metric.ball 0 (k + 1) :=
      ⟨hUV hx, (hEU ▸ Set.subset_union_right : U_k ⊆ E_k) hx |>.2⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      Metric.isOpen_iff.mp (hV_open.inter Metric.isOpen_ball) x hx_V
    refine ⟨min δ r₀ / 7, by positivity, ?_, ?_⟩
    · have : min δ r₀ ≤ r₀ := min_le_right _ _
      linarith only [this, hr₀]
    · intro z hz
      apply hδ_sub
      rw [Metric.mem_ball] at hz ⊢
      have h1 : min δ r₀ ≤ δ := min_le_left _ _
      linarith only [hz, h1, hδ_pos, hr₀]
  choose r_fun hr_pos hr_le_r₀ hr_sub using hr_ex
  classical
  let r : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun x ↦ if hx : x ∈ U_k then r_fun x hx else 0
  have hr_bdd : ∀ x ∈ U_k, r x ≤ 1 / 6 := fun x hx ↦ by
    simp only [r, hx, ↓reduceDIte]
    have := hr_le_r₀ x hx
    linarith only [this, hr₀_le]
  obtain ⟨J, hJ_sub, hJ_disj, hJ_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall U_k id r (1 / 6) hr_bdd 5
      (by norm_num)
  have hJ_pos : ∀ x ∈ J, 0 < r x := fun x hx ↦ by
    simp only [r, hJ_sub hx, ↓reduceDIte]; exact hr_pos x (hJ_sub hx)
  have hJ_count : J.Countable := by
    refine Set.PairwiseDisjoint.countable_of_isOpen ?_ (fun _ _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ ⟨x, Metric.mem_ball_self (hJ_pos x hx)⟩)
    intro x₁ hx₁ x₂ hx₂ hne
    exact (hJ_disj hx₁ hx₂ hne).mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  have hU_sub : U_k ⊆ ⋃ x ∈ J, Metric.closedBall x (5 * r x) := by
    intro x hx
    obtain ⟨y, hyJ, hcov_y⟩ := hJ_cov x hx
    have hrx_pos : 0 < r x := by simp only [r, hx, ↓reduceDIte]; exact hr_pos x hx
    exact Set.mem_biUnion hyJ (hcov_y (Metric.mem_closedBall_self hrx_pos.le))
  have : Countable J := hJ_count.to_subtype
  have hU_sum_le : μH[(n : ℝ)] U_k ≤ ∑' x : J, ENNReal.ofReal (C * 6 ^ n * (r x) ^ n) := by
    have hterm : ∀ x : J, μH[(n : ℝ)] (Metric.closedBall (x : EuclideanSpace ℝ (Fin (n + 1)))
        (5 * r x) ∩ E) ≤ ENNReal.ofReal (C * 6 ^ n * (r x) ^ n) := by
      intro x
      have hxU : (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ U_k := hJ_sub x.2
      have hxE : (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ E :=
        ((hEU ▸ Set.subset_union_right : U_k ⊆ E_k) hxU).1
      have hrx_pos : 0 < r x := hJ_pos x x.2
      have h6_pos : 0 < 6 * r x := by positivity
      have h6_le : ENNReal.ofReal (6 * r x) ≤ Metric.ediam E := by
        have h6' : 6 * r x ≤ r₀ := by
          have := hr_le_r₀ x hxU
          simpa [r, hxU] using this
        exact (ENNReal.ofReal_le_ofReal h6').trans hEdiam
      have hsub_b : Metric.closedBall (x : EuclideanSpace ℝ (Fin (n + 1))) (5 * r x) ∩ E ⊆
          E ∩ Metric.ball x (6 * r x) := by
        intro z ⟨hz_cl, hzE⟩
        refine ⟨hzE, ?_⟩
        rw [Metric.mem_closedBall] at hz_cl
        rw [Metric.mem_ball]
        linarith only [hz_cl, hrx_pos]
      calc μH[(n : ℝ)] (Metric.closedBall (x : EuclideanSpace ℝ (Fin (n + 1))) (5 * r x) ∩ E)
          ≤ μH[(n : ℝ)] (E ∩ Metric.ball x (6 * r x)) := measure_mono hsub_b
        _ ≤ ENNReal.ofReal (C * (6 * r x) ^ n) := hADR.hausdorffMeasure_le hxE h6_pos h6_le
        _ = ENNReal.ofReal (C * 6 ^ n * (r x) ^ n) := by rw [mul_pow]; ring_nf
    have hU_eq : U_k ⊆ ⋃ x : J, Metric.closedBall (x : EuclideanSpace ℝ (Fin (n + 1)))
        (5 * r x) ∩ E := by
      intro z hz
      have hz_cov := hU_sub hz
      simp only [Set.mem_iUnion, exists_prop] at hz_cov
      obtain ⟨x, hxJ, hzx⟩ := hz_cov
      have hzE : z ∈ E := ((hEU ▸ Set.subset_union_right : U_k ⊆ E_k) hz).1
      exact Set.mem_iUnion.mpr ⟨⟨x, hxJ⟩, hzx, hzE⟩
    calc μH[(n : ℝ)] U_k
        ≤ μH[(n : ℝ)] (⋃ x : J, Metric.closedBall (x : EuclideanSpace ℝ (Fin (n + 1)))
            (5 * r x) ∩ E) := measure_mono hU_eq
      _ ≤ ∑' x : J, μH[(n : ℝ)] (Metric.closedBall (x : EuclideanSpace ℝ (Fin (n + 1)))
            (5 * r x) ∩ E) := measure_iUnion_le _
      _ ≤ ∑' x : J, ENNReal.ofReal (C * 6 ^ n * (r x) ^ n) := tsum_le_tsum hterm
  let S_k := (E_k ∩ V) \ U_k
  have hS_term : ∀ x : J, ENNReal.ofReal (ε * (r x) ^ n) ≤
      μH[(n : ℝ)] (S_k ∩ Metric.closedBall (x : EuclideanSpace ℝ (Fin (n + 1))) (r x)) := by
    intro x
    have hxU : (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ U_k := hJ_sub x.2
    have hxE : (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ E :=
      ((hEU ▸ Set.subset_union_right : U_k ⊆ E_k) hxU).1
    have hrx_pos : 0 < r x := hJ_pos x x.2
    have hrx_le : ENNReal.ofReal (r x) ≤ Metric.ediam E := by
      have h6' : 6 * r x ≤ r₀ := by simpa [r, hxU] using hr_le_r₀ x hxU
      exact (ENNReal.ofReal_le_ofReal (by linarith only [h6', hrx_pos])).trans hEdiam
    obtain ⟨gx, hgx_lip, hgx_meas⟩ := hBPLI x hxE (r x) hrx_pos hrx_le
    let Γx := gx '' Metric.ball 0 (r x)
    have hΓx_cr : TauCeti.CountablyRectifiable n Γx :=
      TauCeti.CountablyRectifiable.of_lipschitzOnWith hgx_lip
    have hU_inter_null : μH[(n : ℝ)] (U_k ∩ Γx) = 0 := by
      have hhe : μHE[n] (U_k ∩ Γx) = 0 := hUk.measure_inter_eq_zero hΓx_cr
      rw [euclideanHausdorffMeasure_eq_euclidHaarRatio_smul n, smul_apply, smul_eq_mul,
        mul_eq_zero] at hhe
      rcases hhe with h0 | h0
      · exact absurd h0 (ENNReal.ofReal_pos.mpr (euclidHaarRatio_pos n)).ne'
      · exact h0
    have hinc : E ∩ Metric.ball x (r x) ∩ Γx ⊆
        (U_k ∩ Γx) ∪ (S_k ∩ Metric.closedBall x (r x)) := by
      intro z ⟨⟨hzE, hz_ball⟩, hzΓ⟩
      by_cases hzU : z ∈ U_k
      · exact Or.inl ⟨hzU, hzΓ⟩
      · right
        have hz_cl : z ∈ Metric.closedBall (x : EuclideanSpace ℝ (Fin (n + 1))) (r x) :=
          Metric.ball_subset_closedBall hz_ball
        have hz_6 : z ∈ Metric.ball (x : EuclideanSpace ℝ (Fin (n + 1))) (6 * r x) := by
          rw [Metric.mem_ball] at hz_ball ⊢; linarith only [hz_ball, hrx_pos]
        have hz_sub : z ∈ V ∩ Metric.ball 0 (k + 1) := by
          have hsub_r := hr_sub x hxU
          simp only [r, hxU, ↓reduceDIte] at hz_6
          exact hsub_r hz_6
        exact ⟨⟨⟨⟨hzE, hz_sub.2⟩, hz_sub.1⟩, hzU⟩, hz_cl⟩
    calc ENNReal.ofReal (ε * (r x) ^ n)
        ≤ μH[(n : ℝ)] (E ∩ Metric.ball x (r x) ∩ Γx) := hgx_meas
      _ ≤ μH[(n : ℝ)] ((U_k ∩ Γx) ∪ (S_k ∩ Metric.closedBall x (r x))) := measure_mono hinc
      _ ≤ μH[(n : ℝ)] (U_k ∩ Γx) + μH[(n : ℝ)] (S_k ∩ Metric.closedBall x (r x)) :=
          measure_union_le _ _
      _ = μH[(n : ℝ)] (S_k ∩ Metric.closedBall x (r x)) := by rw [hU_inter_null, zero_add]
  have hsum_rx_lt : ∑' x : J, ENNReal.ofReal (ε * (r x) ^ n) < ENNReal.ofReal η := by
    have hdisj_S : Pairwise (fun x₁ x₂ : J ↦
        Disjoint (S_k ∩ Metric.closedBall (x₁ : EuclideanSpace ℝ (Fin (n + 1))) (r x₁))
          (S_k ∩ Metric.closedBall (x₂ : EuclideanSpace ℝ (Fin (n + 1))) (r x₂))) := by
      intro x₁ x₂ hne
      exact (hJ_disj x₁.2 x₂.2 (fun heq ↦ hne (Subtype.ext heq))).mono
        Set.inter_subset_right Set.inter_subset_right
    have hmeas_S : ∀ x : J, MeasurableSet
        (S_k ∩ Metric.closedBall (x : EuclideanSpace ℝ (Fin (n + 1))) (r x)) :=
      fun _ ↦ hS_meas.inter measurableSet_closedBall
    calc ∑' x : J, ENNReal.ofReal (ε * (r x) ^ n)
        ≤ ∑' x : J, μH[(n : ℝ)] (S_k ∩ Metric.closedBall (x : EuclideanSpace ℝ (Fin (n + 1)))
            (r x)) := tsum_le_tsum hS_term
      _ = μH[(n : ℝ)] (⋃ x : J, S_k ∩ Metric.closedBall (x : EuclideanSpace ℝ (Fin (n + 1)))
            (r x)) := (measure_iUnion hdisj_S hmeas_S).symm
      _ ≤ μH[(n : ℝ)] S_k := measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)
      _ < ENNReal.ofReal η := hS_lt
  have hscale : ∀ x : J, ENNReal.ofReal (C * 6 ^ n * (r x) ^ n) =
      ENNReal.ofReal (C * 6 ^ n / ε) * ENNReal.ofReal (ε * (r x) ^ n) := by
    intro x
    have hrx_pos : 0 < r x := hJ_pos x x.2
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hε.ne']
  have hU_lt : μH[(n : ℝ)] U_k < μH[(n : ℝ)] U_k := by
    have hU_eq : ENNReal.ofReal (C * 6 ^ n / ε) * ENNReal.ofReal η = μH[(n : ℝ)] U_k := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have hval : C * 6 ^ n / ε * η = (μH[(n : ℝ)] U_k).toReal := by
        dsimp [η]
        field_simp [hC.ne', hε.ne']
      rw [hval, ENNReal.ofReal_toReal hUk_fin.ne]
    have hc_ne0 : ENNReal.ofReal (C * 6 ^ n / ε) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    calc μH[(n : ℝ)] U_k
        ≤ ∑' x : J, ENNReal.ofReal (C * 6 ^ n * (r x) ^ n) := hU_sum_le
      _ = ∑' x : J, ENNReal.ofReal (C * 6 ^ n / ε) * ENNReal.ofReal (ε * (r x) ^ n) := by
          simp_rw [hscale]
      _ = ENNReal.ofReal (C * 6 ^ n / ε) * ∑' x : J, ENNReal.ofReal (ε * (r x) ^ n) :=
          ENNReal.tsum_mul_left
      _ < ENNReal.ofReal (C * 6 ^ n / ε) * ENNReal.ofReal η :=
          lt_of_le_of_ne (mul_le_mul_of_nonneg_left hsum_rx_lt.le zero_le) fun heq ↦
            hsum_rx_lt.ne ((ENNReal.mul_right_inj hc_ne0 ENNReal.ofReal_ne_top).mp heq)
      _ = μH[(n : ℝ)] U_k := hU_eq
  exact lt_irrefl _ hU_lt

/-- Uniform $n$-rectifiability implies countable $n$-rectifiability: for `n ≥ 1`, every uniformly
`n`-rectifiable subset `E ⊆ ℝⁿ⁺¹` is countably `n`-rectifiable with respect to the canonical
normalized Euclidean Hausdorff measure `μHE[n]`. -/
theorem countablyRectifiable_of_isUniformlyRectifiable {n : ℕ} (hn : 1 ≤ n)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsUniformlyRectifiable n E) :
    TauCeti.CountablyRectifiable n E := by
  obtain ⟨C, ε, M', hUR⟩ := hE
  have hADR := hUR.1
  have hediam_pos : 0 < Metric.ediam E := hADR.ediam_pos hn
  obtain ⟨r₀, hr₀_pos, hr₀_le, hEdiam⟩ :
      ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ENNReal.ofReal r₀ ≤ Metric.ediam E := by
    by_cases htop : Metric.ediam E = ⊤
    · exact ⟨1, one_pos, le_rfl, htop ▸ le_top⟩
    · have hpos_real : 0 < (Metric.ediam E).toReal := ENNReal.toReal_pos hediam_pos.ne' htop
      refine ⟨min 1 (Metric.ediam E).toReal, lt_min one_pos hpos_real, min_le_left _ _, ?_⟩
      exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq (ENNReal.ofReal_toReal htop)
  have hEk_cr : ∀ k : ℕ,
      TauCeti.CountablyRectifiable n
        (E ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (k + 1)) := by
    intro k
    obtain ⟨R_k, U_k, hEU, hRk, hUk_zero⟩ :=
      hausdorffMeasure_purelyUnrectifiable_slice_eq_zero hUR hr₀_pos hr₀_le hEdiam k
    have hUk_he_zero : μHE[n] U_k = 0 := by
      rw [euclideanHausdorffMeasure_eq_euclidHaarRatio_smul n, smul_apply, smul_eq_mul,
        hUk_zero, mul_zero]
    rw [hEU]
    exact hRk.union (TauCeti.CountablyRectifiable.of_null hUk_he_zero)
  have hcov_E : E = ⋃ k : ℕ, E ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (k + 1) := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      refine Set.mem_iUnion.mpr ⟨k, hx, ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      linarith only [hk]
    · obtain ⟨k, hk, _⟩ := Set.mem_iUnion.mp hx
      exact hk
  rw [hcov_E]
  exact TauCeti.CountablyRectifiable.iUnion hEk_cr

end CountableRectifiability

/-! ### Qualitative Corollary and Upper Half-Space Witness -/

section QualitativeAndWitness

/-- Qualitative David--Jerison theorem: for `n ≥ 1`, if `Ω ⊆ ℝⁿ⁺¹` is open with `n`-ADR boundary
`frontier Ω` and satisfies the two-sided corkscrew condition, then `frontier Ω` has Big Pieces of
Lipschitz Graphs, is uniformly `n`-rectifiable, and is countably `n`-rectifiable. -/
theorem hasBigPiecesLipschitzGraphs_and_isUniformlyRectifiable
    {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω)
    (hADR : IsGlobalAhlforsRegular n (frontier Ω)) (hCork : HasTwoSidedCorkscrew Ω) :
    HasBigPiecesLipschitzGraphs n (frontier Ω) ∧
      IsUniformlyRectifiable n (frontier Ω) ∧
      TauCeti.CountablyRectifiable n (frontier Ω) := by
  obtain ⟨C, hC, hADR_with⟩ := hADR
  obtain ⟨c, hc, hCork_with⟩ := hCork
  obtain ⟨ε₁, M, _, _, hBPLG_fn⟩ :=
    hasBigPiecesLipschitzGraphsWith_of_twoSidedCorkscrew
      hn hC hc
  obtain ⟨ε₂, M', _, _, hUR_fn⟩ :=
    isUniformlyRectifiableWith_of_twoSidedCorkscrew
      hn hC hc
  have hBPLG : HasBigPiecesLipschitzGraphs n (frontier Ω) :=
    ⟨C, ε₁, M, hBPLG_fn Ω hΩ hADR_with hCork_with⟩
  have hUR : IsUniformlyRectifiable n (frontier Ω) :=
    ⟨C, ε₂, M', hUR_fn Ω hΩ hADR_with hCork_with⟩
  exact ⟨hBPLG, hUR, countablyRectifiable_of_isUniformlyRectifiable hn hUR⟩

/-- Upper half-space non-vacuity witness: for every `n ≥ 1`, the open upper half-space
`{x : ℝⁿ⁺¹ | 0 < x (Fin.last n)}` is open, has frontier `{x | x (Fin.last n) = 0}` with
`Metric.ediam (frontier Ω) = ⊤` and `n`-ADR regularity, and satisfies the two-sided corkscrew
condition with constant `c = 1 / 2`. -/
theorem halfSpace_isGlobalAhlforsRegular_and_hasTwoSidedCorkscrew {n : ℕ} (hn : 1 ≤ n) :
    let Ω : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | 0 < x (Fin.last n)}
    IsOpen Ω ∧ frontier Ω = {x | x (Fin.last n) = 0} ∧ Metric.ediam (frontier Ω) = ⊤ ∧
      IsGlobalAhlforsRegular n (frontier Ω) ∧ HasTwoSidedCorkscrew Ω ∧
      HasTwoSidedCorkscrewWith (1 / 2) Ω := by
  intro Ω
  have hΩ_open : IsOpen Ω :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (Fin.last n))
  have hΩ_cl : closure Ω = {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ x (Fin.last n)} := by
    refine Set.Subset.antisymm ?_ ?_
    · exact closure_minimal (fun x (hx : 0 < x (Fin.last n)) ↦ hx.le)
        (isClosed_le continuous_const (PiLp.continuous_apply 2 _ (Fin.last n)))
    · intro x hx
      have hx' : 0 ≤ x (Fin.last n) := hx
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨x + (ε / 2) • eLast n, ?_, ?_⟩
      · change 0 < (x + (ε / 2) • eLast n) (Fin.last n)
        rw [← euclidPair_zero_one]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclidPair_last, mul_one]
        linarith only [hx', hε]
      · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_eLast, mul_one,
          Real.norm_of_nonneg (by linarith only [hε])]
        linarith only [hε]
  have hfr_eq : frontier Ω = {x : EuclideanSpace ℝ (Fin (n + 1)) | x (Fin.last n) = 0} := by
    rw [hΩ_open.frontier_eq, hΩ_cl]
    ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Ω, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
  let ι : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) := fun u ↦ euclidPair n u 0
  have hι_iso : Isometry ι := by
    rw [isometry_iff_dist_eq]
    intro u v
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : ι u - ι v = euclidPair n (u - v) 0 := by
      dsimp [ι]; rw [← euclidPair_sub, sub_zero]
    rw [hsub]
    have hsq : ‖euclidPair n (u - v) 0‖ ^ 2 = ‖u - v‖ ^ 2 := by
      rw [norm_sq_euclidPair, zero_pow two_ne_zero, add_zero]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hι_range : Set.range ι = frontier Ω := by
    ext x
    rw [hfr_eq, Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, rfl⟩
      simp [ι]
    · intro hx
      refine ⟨euclidProj n x, ?_⟩
      dsimp [ι]
      rw [← hx]
      exact euclidPair_eta n x
  have hfr_ediam : Metric.ediam (frontier Ω) = ⊤ := by
    by_contra hne_top
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    let r : ℝ := (Metric.ediam (frontier Ω)).toReal + 1
    have hr_pos : 0 < r := by
      dsimp [r]; linarith only [ENNReal.toReal_nonneg (a := Metric.ediam (frontier Ω))]
    have h0_mem : ι 0 ∈ frontier Ω := hι_range ▸ ⟨0, rfl⟩
    have hr_mem : ι (r • e₀) ∈ frontier Ω := hι_range ▸ ⟨r • e₀, rfl⟩
    have hed_le : edist (ι (r • e₀)) (ι 0) ≤ Metric.ediam (frontier Ω) :=
      Metric.edist_le_ediam_of_mem hr_mem h0_mem
    rw [hι_iso.edist_eq, edist_dist, dist_zero_right, norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg hr_pos.le] at hed_le
    have hle_real : r ≤ (Metric.ediam (frontier Ω)).toReal := by
      simpa [ENNReal.toReal_ofReal hr_pos.le] using ENNReal.toReal_mono hne_top hed_le
    dsimp [r] at hle_real
    linarith only [hle_real]
  let h_n : ℝ := euclidUnitBallVol n / euclidHaarRatio n
  have hω_pos : 0 < euclidUnitBallVol n := euclidUnitBallVol_pos n
  have hα_pos : 0 < euclidHaarRatio n := euclidHaarRatio_pos n
  have h_n_pos : 0 < h_n := by positivity
  let C : ℝ := max h_n h_n⁻¹
  have hC_pos : 0 < C := lt_of_lt_of_le h_n_pos (le_max_left _ _)
  have hC_lo : C⁻¹ ≤ h_n := by
    have : h_n⁻¹ ≤ C := le_max_right _ _
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr h_n_pos) this
  have hC_hi : h_n ≤ C := le_max_left _ _
  have hball_meas : ∀ (x : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ), x ∈ frontier Ω → 0 < r →
      μH[(n : ℝ)] (frontier Ω ∩ Metric.ball x r) = ENNReal.ofReal (h_n * r ^ n) := by
    intro x r hx hr
    rw [← hι_range] at hx ⊢
    obtain ⟨u, rfl⟩ := hx
    have hinter : Set.range ι ∩ Metric.ball (ι u) r = ι '' Metric.ball u r := by
      ext z
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨w, rfl⟩, hzw⟩
        refine ⟨w, ?_, rfl⟩
        rw [Metric.mem_ball, hι_iso.dist_eq] at hzw
        exact hzw
      · rintro ⟨w, hwu, rfl⟩
        refine ⟨⟨w, rfl⟩, ?_⟩
        rw [Metric.mem_ball, hι_iso.dist_eq]
        exact hwu
    rw [hinter, hι_iso.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n))]
    have hvol := euclideanSpace_volume_ball n u hr
    rw [euclideanSpace_volume_apply n (Metric.ball u r)] at hvol
    have heq : ENNReal.ofReal (euclidHaarRatio n) * μH[(n : ℝ)] (Metric.ball u r) =
        ENNReal.ofReal (euclidHaarRatio n) * ENNReal.ofReal (h_n * r ^ n) := by
      rw [hvol, ← ENNReal.ofReal_mul hα_pos.le]
      congr 1
      dsimp [h_n]
      field_simp [hα_pos.ne']
    exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hα_pos).ne' ENNReal.ofReal_ne_top).mp heq
  have hfr_closed : IsClosed (frontier Ω) := isClosed_frontier
  have hfr_ne_zero : μH[(n : ℝ)] (frontier Ω) ≠ 0 := by
    have h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ frontier Ω := by rw [hfr_eq]; simp
    have hm := hball_meas 0 1 h0 one_pos
    have hpos : 0 < μH[(n : ℝ)] (frontier Ω ∩ Metric.ball 0 1) := by
      rw [hm]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    exact (lt_of_lt_of_le hpos (measure_mono Set.inter_subset_left)).ne'
  have hADR_with : IsGlobalAhlforsRegularWith n C (frontier Ω) := by
    refine ⟨hfr_closed, hfr_ne_zero, hC_pos, ?_⟩
    intro x hx r hr _
    rw [hball_meas x r hx hr]
    refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
    · exact mul_le_mul_of_nonneg_right hC_lo (pow_nonneg hr.le n)
    · exact mul_le_mul_of_nonneg_right hC_hi (pow_nonneg hr.le n)
  have hCork_with : HasTwoSidedCorkscrewWith (1 / 2) Ω := by
    refine ⟨by norm_num, ?_⟩
    intro x hx r hr _
    rw [hfr_eq, Set.mem_ofPred_eq] at hx
    let yPlus : EuclideanSpace ℝ (Fin (n + 1)) := x + (r / 2) • eLast n
    let yMinus : EuclideanSpace ℝ (Fin (n + 1)) := x - (r / 2) • eLast n
    refine ⟨⟨yPlus, ?_⟩, ⟨yMinus, ?_⟩⟩
    · intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hcoord : |z (Fin.last n) - yPlus (Fin.last n)| < 1 / 2 * r := by
        have hcomp : |z (Fin.last n) - yPlus (Fin.last n)| ≤ ‖z - yPlus‖ :=
          PiLp.norm_apply_le (z - yPlus) (Fin.last n)
        exact hcomp.trans_lt hz
      have hy_last : yPlus (Fin.last n) = r / 2 := by
        dsimp [yPlus]
        rw [← euclidPair_zero_one]
        simp [hx]
      rw [hy_last, abs_lt] at hcoord
      refine ⟨?_, ?_⟩
      · change 0 < z (Fin.last n)
        linarith only [hcoord.1]
      · rw [Metric.mem_ball, dist_eq_norm]
        have hyx : ‖yPlus - x‖ = r / 2 := by
          dsimp [yPlus]
          rw [add_sub_cancel_left, norm_smul, norm_eLast, mul_one,
            Real.norm_of_nonneg (by linarith only [hr])]
        calc ‖z - x‖ = ‖(z - yPlus) + (yPlus - x)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖z - yPlus‖ + ‖yPlus - x‖ := norm_add_le _ _
          _ < 1 / 2 * r + r / 2 := add_lt_add_of_lt_of_le hz hyx.le
          _ = r := by ring
    · intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hcoord : |z (Fin.last n) - yMinus (Fin.last n)| < 1 / 2 * r := by
        have hcomp : |z (Fin.last n) - yMinus (Fin.last n)| ≤ ‖z - yMinus‖ :=
          PiLp.norm_apply_le (z - yMinus) (Fin.last n)
        exact hcomp.trans_lt hz
      have hy_last : yMinus (Fin.last n) = -(r / 2) := by
        dsimp [yMinus]
        rw [← euclidPair_zero_one]
        simp [hx]
      rw [hy_last, abs_lt] at hcoord
      refine ⟨?_, ?_⟩
      · rw [hΩ_cl, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
        linarith only [hcoord.2]
      · rw [Metric.mem_ball, dist_eq_norm]
        have hyx : ‖yMinus - x‖ = r / 2 := by
          dsimp [yMinus]
          rw [sub_sub_cancel_left, norm_neg, norm_smul, norm_eLast, mul_one,
            Real.norm_of_nonneg (by linarith only [hr])]
        calc ‖z - x‖ = ‖(z - yMinus) + (yMinus - x)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖z - yMinus‖ + ‖yMinus - x‖ := norm_add_le _ _
          _ < 1 / 2 * r + r / 2 := add_lt_add_of_lt_of_le hz hyx.le
          _ = r := by ring
  exact ⟨hΩ_open, hfr_eq, hfr_ediam, ⟨C, hC_pos, hADR_with⟩, ⟨1 / 2, by norm_num, hCork_with⟩,
    hCork_with⟩

example :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x (Fin.last 1)}
    HasBigPiecesLipschitzGraphs 1 (frontier Ω) ∧
      IsUniformlyRectifiable 1 (frontier Ω) ∧
      TauCeti.CountablyRectifiable 1 (frontier Ω) := by
  obtain ⟨hΩ_open, _, _, hADR, hCork, _⟩ :=
    halfSpace_isGlobalAhlforsRegular_and_hasTwoSidedCorkscrew (n := 1) le_rfl
  exact hasBigPiecesLipschitzGraphs_and_isUniformlyRectifiable le_rfl hΩ_open hADR hCork

end QualitativeAndWitness

end PaperLib.MeasureTheory

