/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Branch Multiplicity Combinatorics

Combinatorics of finite contact multiplicity tuples `n : Fin h → ℕ` arising from fibers of
generic projections of algebraic surfaces onto `ℙ²`. Under such projections, simple branch points
correspond to ordinary tangents of branching weight `1`, double points of the branch curve arise as
either bitangent nodes (`(2, 2, 1, …, 1)`) or simple asymptotic cusps (`(3, 1, …, 1)`) of
branching weight `2`, and higher singularities require branching weight at least `3`. All results
are proved under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.branchingWeight`: total branching excess `∑ i, (n i - 1)`.
* `PaperLib.AlgebraicGeometry.asymptoticWeight`: excess contact `∑ i, (n i - 2)` beyond ordinary
  tangency.
* `PaperLib.AlgebraicGeometry.tangencyCount`: number of indices `i` with `2 ≤ n i`.
* `PaperLib.AlgebraicGeometry.IsKTangent`: predicate `k ≤ tangencyCount n`.
* `PaperLib.AlgebraicGeometry.IsAsymptoticTangent`: predicate `∃ i, 3 ≤ n i`.
* `PaperLib.AlgebraicGeometry.IsSimpleAsymptotic`: predicate `asymptoticWeight n = 1`.

## Main results

* `PaperLib.AlgebraicGeometry.asymptoticWeight_add_tangencyCount`: weight decomposition
  `asymptoticWeight n + tangencyCount n = branchingWeight n`.
* `PaperLib.AlgebraicGeometry.branchingWeight_add_length_eq_sum`: degree conservation
  `branchingWeight n + h = ∑ i, n i` for positive tuples.
* `PaperLib.AlgebraicGeometry.asymptoticWeight_le_branchingWeight`,
  `PaperLib.AlgebraicGeometry.tangencyCount_le_branchingWeight`: domination by branching weight.
* `PaperLib.AlgebraicGeometry.isAsymptoticTangent_iff_asymptoticWeight_pos`,
  `PaperLib.AlgebraicGeometry.IsSimpleAsymptotic.isAsymptoticTangent`,
  `PaperLib.AlgebraicGeometry.exists_ge_two_iff_branchingWeight_pos`: positivity criteria.
* `PaperLib.AlgebraicGeometry.branchingWeight_eq_two_iff`,
  `PaperLib.AlgebraicGeometry.length_add_two_eq_sum_of_branchingWeight_eq_two`: double-branch
  contact dichotomy and degree relation.
* `PaperLib.AlgebraicGeometry.three_le_branchingWeight_iff`: triple-branch contact trichotomy.

## References

* Robin Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  DOI: 10.1007/978-1-4757-3849-0.
* Phillip Griffiths and Joseph Harris, *Principles of Algebraic Geometry*, Wiley, 1994,
  DOI: 10.1002/9781118032527.
* C. T. C. Wall, *Singular Points of Plane Curves*, Cambridge University Press, 2004,
  DOI: 10.1017/cbo9780511617560.
* Eduardo Casas-Alvero, *Singularities of Plane Curves*, Cambridge University Press, 2000,
  DOI: 10.1017/cbo9780511569326.

## Tags

branch curve, surface projection, contact multiplicity, bitangent, asymptotic tangent
-/

namespace PaperLib.AlgebraicGeometry

section BranchMultiplicity

section Definitions

variable {h : ℕ}

/-- The branching weight `∑ i, (n i - 1)` of a finite multiplicity tuple `n : Fin h → ℕ`,
measuring the total ramification excess over simple (multiplicity-`1`) intersection points. -/
public def branchingWeight (n : Fin h → ℕ) : ℕ := ∑ i, (n i - 1)

/-- The asymptotic weight `∑ i, (n i - 2)` of a finite multiplicity tuple `n : Fin h → ℕ`,
measuring excess contact beyond ordinary tangency (`n i = 2`). -/
public def asymptoticWeight (n : Fin h → ℕ) : ℕ := ∑ i, (n i - 2)

/-- The number of indices `i` where `n i ≥ 2` (tangent contact points of a fiber). -/
public def tangencyCount (n : Fin h → ℕ) : ℕ := (Finset.univ.filter fun i ↦ 2 ≤ n i).card

/-- A multiplicity tuple `n` is `k`-tangent if it has at least `k` contact points of
multiplicity `≥ 2`. -/
public def IsKTangent (k : ℕ) (n : Fin h → ℕ) : Prop := k ≤ tangencyCount n

/-- A multiplicity tuple `n` is asymptotically tangent if some contact point has
multiplicity `≥ 3`. -/
public def IsAsymptoticTangent (n : Fin h → ℕ) : Prop := ∃ i, 3 ≤ n i

/-- A multiplicity tuple `n` is simple asymptotic if its asymptotic weight equals `1`. -/
public def IsSimpleAsymptotic (n : Fin h → ℕ) : Prop := asymptoticWeight n = 1

/-- Unfolding lemma for `branchingWeight`. -/
public lemma branchingWeight_def (n : Fin h → ℕ) :
    branchingWeight n = ∑ i, (n i - 1) := by rfl

/-- Unfolding lemma for `asymptoticWeight`. -/
public lemma asymptoticWeight_def (n : Fin h → ℕ) :
    asymptoticWeight n = ∑ i, (n i - 2) := by rfl

/-- Unfolding lemma for `tangencyCount`. -/
public lemma tangencyCount_def (n : Fin h → ℕ) :
    tangencyCount n = (Finset.univ.filter fun i ↦ 2 ≤ n i).card := by rfl

/-- Characterization of `IsKTangent` in terms of `tangencyCount`. -/
@[grind =] public lemma isKTangent_iff (k : ℕ) (n : Fin h → ℕ) :
    IsKTangent k n ↔ k ≤ tangencyCount n := Iff.rfl

/-- Characterization of `IsAsymptoticTangent` as existence of an entry `≥ 3`. -/
@[grind =] public lemma isAsymptoticTangent_iff (n : Fin h → ℕ) :
    IsAsymptoticTangent n ↔ ∃ i, 3 ≤ n i := Iff.rfl

/-- Characterization of `IsSimpleAsymptotic` as `asymptoticWeight n = 1`. -/
@[grind =] public lemma isSimpleAsymptotic_iff (n : Fin h → ℕ) :
    IsSimpleAsymptotic n ↔ asymptoticWeight n = 1 := Iff.rfl

end Definitions

section Simplification

/-- The constant-`1` multiplicity tuple has branching weight `0`. -/
@[simp, grind =] public lemma branchingWeight_const_one (h : ℕ) :
    branchingWeight (fun _ : Fin h ↦ 1) = 0 := by simp [branchingWeight_def]

/-- The constant-`1` multiplicity tuple has asymptotic weight `0`. -/
@[simp, grind =] public lemma asymptoticWeight_const_one (h : ℕ) :
    asymptoticWeight (fun _ : Fin h ↦ 1) = 0 := by simp [asymptoticWeight_def]

/-- The constant-`1` multiplicity tuple has tangency count `0`. -/
@[simp, grind =] public lemma tangencyCount_const_one (h : ℕ) :
    tangencyCount (fun _ : Fin h ↦ 1) = 0 := by simp [tangencyCount_def]

/-- An empty multiplicity tuple (`h = 0`) has branching weight `0`. -/
@[simp, grind =] public lemma branchingWeight_zero_len (n : Fin 0 → ℕ) :
    branchingWeight n = 0 := by simp [branchingWeight_def]

/-- An empty multiplicity tuple (`h = 0`) has asymptotic weight `0`. -/
@[simp, grind =] public lemma asymptoticWeight_zero_len (n : Fin 0 → ℕ) :
    asymptoticWeight n = 0 := by simp [asymptoticWeight_def]

/-- An empty multiplicity tuple (`h = 0`) has tangency count `0`. -/
@[simp, grind =] public lemma tangencyCount_zero_len (n : Fin 0 → ℕ) :
    tangencyCount n = 0 := by simp [tangencyCount_def]

/-- Branching weight is invariant under reindexing by an equivalence `Fin h₁ ≃ Fin h₂`. -/
@[simp, grind =] public lemma branchingWeight_comp_equiv {h₁ h₂ : ℕ} (e : Fin h₁ ≃ Fin h₂)
    (n : Fin h₂ → ℕ) : branchingWeight (n ∘ e) = branchingWeight n := by
  simpa only [branchingWeight_def, Function.comp_apply] using Equiv.sum_comp e fun i ↦ n i - 1

/-- Asymptotic weight is invariant under reindexing by an equivalence `Fin h₁ ≃ Fin h₂`. -/
@[simp, grind =] public lemma asymptoticWeight_comp_equiv {h₁ h₂ : ℕ} (e : Fin h₁ ≃ Fin h₂)
    (n : Fin h₂ → ℕ) : asymptoticWeight (n ∘ e) = asymptoticWeight n := by
  simpa only [asymptoticWeight_def, Function.comp_apply] using Equiv.sum_comp e fun i ↦ n i - 2

/-- Tangency count is invariant under reindexing by an equivalence `Fin h₁ ≃ Fin h₂`. -/
@[simp, grind =] public lemma tangencyCount_comp_equiv {h₁ h₂ : ℕ} (e : Fin h₁ ≃ Fin h₂)
    (n : Fin h₂ → ℕ) : tangencyCount (n ∘ e) = tangencyCount n := by
  simp only [tangencyCount_def, Function.comp_apply, Finset.card_filter]
  exact Equiv.sum_comp e fun i ↦ if 2 ≤ n i then 1 else 0

end Simplification

section Theorems

variable {h : ℕ}

/-- Fundamental decomposition of the branching weight into asymptotic weight plus tangency count:
`asymptoticWeight n + tangencyCount n = branchingWeight n`. -/
public theorem asymptoticWeight_add_tangencyCount (n : Fin h → ℕ) :
    asymptoticWeight n + tangencyCount n = branchingWeight n := by
  rw [asymptoticWeight_def, tangencyCount_def, branchingWeight_def, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> omega

/-- For any positive multiplicity tuple `n : Fin h → ℕ`, the branching weight plus the number
of contact points equals the total multiplicity sum `∑ i, n i`. -/
public theorem branchingWeight_add_length_eq_sum {n : Fin h → ℕ} (hn : ∀ i, 1 ≤ n i) :
    branchingWeight n + h = ∑ i, n i := by
  calc branchingWeight n + h = (∑ i, (n i - 1)) + ∑ _ : Fin h, 1 := by simp [branchingWeight_def]
    _ = ∑ i, (n i - 1 + 1) := Finset.sum_add_distrib.symm
    _ = ∑ i, n i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hn i)

/-- The asymptotic weight never exceeds the branching weight. -/
public theorem asymptoticWeight_le_branchingWeight (n : Fin h → ℕ) :
    asymptoticWeight n ≤ branchingWeight n := by
  have := asymptoticWeight_add_tangencyCount n; omega

/-- The tangency count never exceeds the branching weight. -/
public theorem tangencyCount_le_branchingWeight (n : Fin h → ℕ) :
    tangencyCount n ≤ branchingWeight n := by
  have := asymptoticWeight_add_tangencyCount n; omega

/-- A multiplicity tuple has an asymptotic contact (`∃ i, 3 ≤ n i`) if and only if its
asymptotic weight is strictly positive. -/
public theorem isAsymptoticTangent_iff_asymptoticWeight_pos (n : Fin h → ℕ) :
    IsAsymptoticTangent n ↔ 0 < asymptoticWeight n := by
  rw [isAsymptoticTangent_iff, asymptoticWeight_def,
    Finset.sum_pos_iff_of_nonneg fun _ _ ↦ Nat.zero_le _]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, by omega⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, by omega⟩⟩

/-- Every simple asymptotic tuple is asymptotically tangent. -/
public theorem IsSimpleAsymptotic.isAsymptoticTangent {n : Fin h → ℕ}
    (hsa : IsSimpleAsymptotic n) : IsAsymptoticTangent n :=
  (isAsymptoticTangent_iff_asymptoticWeight_pos n).mpr
    (by rw [isSimpleAsymptotic_iff] at hsa; omega)

/-- A multiplicity tuple has a tangent contact (`∃ i, 2 ≤ n i`) if and only if its branching
weight is strictly positive. -/
public theorem exists_ge_two_iff_branchingWeight_pos (n : Fin h → ℕ) :
    (∃ i, 2 ≤ n i) ↔ 0 < branchingWeight n := by
  rw [branchingWeight_def, Finset.sum_pos_iff_of_nonneg fun _ _ ↦ Nat.zero_le _]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, by omega⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, by omega⟩⟩

private lemma tangencyCount_pos_of_branchingWeight_pos {n : Fin h → ℕ}
    (hb : 0 < branchingWeight n) : 0 < tangencyCount n := by
  obtain ⟨i, hi⟩ := (exists_ge_two_iff_branchingWeight_pos n).mpr hb
  rw [tangencyCount_def]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

private lemma asymptoticWeight_eq_of_filter_singleton {n : Fin h → ℕ} {i : Fin h}
    (hs : (Finset.univ.filter fun k ↦ 2 ≤ n k) = {i}) : asymptoticWeight n = n i - 2 := by
  rw [asymptoticWeight_def]
  refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
  have hk : k ∉ Finset.univ.filter fun k ↦ 2 ≤ n k := by rw [hs]; simpa using hki
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
  omega

/-- **Double-branch contact classification**: a positive multiplicity tuple `n : Fin h → ℕ` has
branching weight `2` if and only if either it is bitangent (`n i = n j = 2` for two distinct
indices and `1` elsewhere) or it has a unique triple contact (`n i = 3` and `1` elsewhere). -/
public theorem branchingWeight_eq_two_iff {n : Fin h → ℕ} (hn : ∀ i, 1 ≤ n i) :
    branchingWeight n = 2 ↔
      (∃ i j, i ≠ j ∧ n i = 2 ∧ n j = 2 ∧ ∀ k, k ≠ i → k ≠ j → n k = 1) ∨
      (∃ i, n i = 3 ∧ ∀ k, k ≠ i → n k = 1) := by
  constructor
  · intro hb
    have hsplit := asymptoticWeight_add_tangencyCount n
    have htpos := tangencyCount_pos_of_branchingWeight_pos (by omega : 0 < branchingWeight n)
    set S := Finset.univ.filter fun i ↦ 2 ≤ n i with hS_def
    have hS_card : S.card = tangencyCount n := rfl
    rcases (by omega : S.card = 1 ∨ S.card = 2) with h1 | h2
    · right
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp h1
      have hni := asymptoticWeight_eq_of_filter_singleton hi_eq
      refine ⟨i, by omega, fun k hki ↦ ?_⟩
      have hk : k ∉ S := by rw [hi_eq]; simpa using hki
      simp only [hS_def, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
      have := hn k; omega
    · left
      obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.mp h2
      have hle2 : ∀ k, n k ≤ 2 := fun k ↦ by
        by_contra hk
        have := (isAsymptoticTangent_iff_asymptoticWeight_pos n).mp ⟨k, by omega⟩
        omega
      have hi_mem : i ∈ S := by rw [hij_eq]; simp
      have hj_mem : j ∈ S := by rw [hij_eq]; simp
      simp only [hS_def, Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem hj_mem
      refine ⟨i, j, hij, by have := hle2 i; omega, by have := hle2 j; omega, fun k hki hkj ↦ ?_⟩
      have hk : k ∉ S := by rw [hij_eq]; simp [hki, hkj]
      simp only [hS_def, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
      have := hn k; omega
  · rintro (⟨i, j, hij, hni, hnj, hrest⟩ | ⟨i, hni, hrest⟩)
    · rw [branchingWeight_def, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin h)))]
      · rw [Finset.sum_pair hij, hni, hnj]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [hrest k hk.1 hk.2]; rfl
    · rw [branchingWeight_def, Finset.sum_eq_single i]
      · omega
      · intro k _ hki; rw [hrest k hki]; rfl
      · intro hi; exact absurd (Finset.mem_univ i) hi

/-- If a positive multiplicity tuple `n : Fin h → ℕ` has branching weight `2`, then its length
and multiplicity sum satisfy `h + 2 = ∑ i, n i`. -/
public theorem length_add_two_eq_sum_of_branchingWeight_eq_two {n : Fin h → ℕ}
    (hn : ∀ i, 1 ≤ n i) (hb : branchingWeight n = 2) : h + 2 = ∑ i, n i := by
  have := branchingWeight_add_length_eq_sum hn; omega

/-- **Triple-branch contact trichotomy**: a multiplicity tuple `n : Fin h → ℕ` has branching
weight at least `3` if and only if either some point has multiplicity `≥ 4`, or at least `3`
points have multiplicity `≥ 2`, or two distinct points have multiplicities `≥ 3` and `≥ 2`. -/
public theorem three_le_branchingWeight_iff (n : Fin h → ℕ) :
    3 ≤ branchingWeight n ↔
      (∃ i, 4 ≤ n i) ∨ 3 ≤ tangencyCount n ∨ (∃ i j, i ≠ j ∧ 3 ≤ n i ∧ 2 ≤ n j) := by
  constructor
  · intro hb
    have hsplit := asymptoticWeight_add_tangencyCount n
    have htpos := tangencyCount_pos_of_branchingWeight_pos (by omega : 0 < branchingWeight n)
    set S := Finset.univ.filter fun i ↦ 2 ≤ n i with hS_def
    have hS_card : S.card = tangencyCount n := rfl
    by_cases h3 : 3 ≤ tangencyCount n
    · exact Or.inr (Or.inl h3)
    · by_cases h2 : tangencyCount n = 2
      · right; right
        obtain ⟨i, hi⟩ := (isAsymptoticTangent_iff_asymptoticWeight_pos n).mpr (by omega)
        have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
        obtain ⟨j, hj⟩ : (S.erase i).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hi_mem]; omega
        rw [Finset.mem_erase, hS_def, Finset.mem_filter] at hj
        exact ⟨i, j, hj.1.symm, hi, hj.2.2⟩
      · left
        obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
        have hni := asymptoticWeight_eq_of_filter_singleton hi_eq
        exact ⟨i, by omega⟩
  · rintro (⟨i, hi⟩ | h3 | ⟨i, j, hij, hi, hj⟩)
    · have hle : n i - 1 ≤ branchingWeight n := by
        rw [branchingWeight_def]
        exact Finset.single_le_sum (f := fun k ↦ n k - 1) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    · exact h3.trans (tangencyCount_le_branchingWeight n)
    · have hle : (n i - 1) + (n j - 1) ≤ branchingWeight n := by
        rw [branchingWeight_def, ← Finset.sum_pair (f := fun k ↦ n k - 1) hij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ Nat.zero_le _
      omega

end Theorems

end BranchMultiplicity

end PaperLib.AlgebraicGeometry
