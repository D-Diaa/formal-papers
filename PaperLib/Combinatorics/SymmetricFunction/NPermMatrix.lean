/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.BoundedString
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith

/-!
# Generalized Permutation Matrices with Prescribed Column Profile

This module defines generalized permutation matrices (`Combinatorics.NPermMatrix n N S`), whose
$N$ rows are `BoundedString n` sequences of weight $n$ whose column sums equal a prescribed
bounded string $S : \mathrm{BoundedString}\,n$.

It establishes support-bound domination by $S$, the weight constraint $S.\mathrm{weight} = n N$,
a constructive `Fintype` instance, the symmetric group action permuting rows (`permAct`), the
classification of weight-$1$ and weight-$2$ bounded strings
(`BoundedString.existsUnique_of_weight_one`,
`BoundedString.eq_single_two_or_two_ones_of_weight_two`), and the canonical bijection
`Combinatorics.NPermMatrix.equivPerm` identifying $n = 1$ matrices over the length-$N$ all-ones
prefix with `Equiv.Perm (Fin N)`.

## Main declarations

- `Combinatorics.BoundedString.existsUnique_of_weight_one`: every weight-$1$ binary string is a
  unique singleton `single 1 k 1`.
- `Combinatorics.BoundedString.eq_single_two_or_two_ones_of_weight_two`: every weight-$2$ ternary
  string is either a single entry $2$ or two distinct entries $1$.
- `Combinatorics.NPermMatrix`: $N$-row matrices of weight-$n$ bounded strings with column sum $S$.
- `Combinatorics.NPermMatrix.row_le_profile`, `Combinatorics.NPermMatrix.row_supportBound_le`,
  `Combinatorics.NPermMatrix.weight_eq_mul_of_nonempty`,
  `Combinatorics.NPermMatrix.isEmpty_of_weight_ne`: basic profile constraints.
- `Combinatorics.NPermMatrix.instFintype`: constructive finiteness of `NPermMatrix n N S`.
- `Combinatorics.NPermMatrix.permAct`: row-permutation action of `Equiv.Perm (Fin N)`.
- `Combinatorics.NPermMatrix.equivPerm`, `Combinatorics.NPermMatrix.card_one_constPrefix`:
  bijection with `Equiv.Perm (Fin N)` and cardinality $N!$ for $n = 1$ and column profile $1^N$.
-/

public section

namespace Combinatorics

namespace BoundedString

/-- Every binary bounded string of weight `1` is `single 1 k 1` for a unique index `k`. -/
theorem existsUnique_of_weight_one {U : BoundedString 1} (h : U.weight = 1) :
    ∃! k : ℕ, U = BoundedString.single 1 k 1 (le_refl 1) := by
  have hcount : U.count 1 = 1 := by
    rw [← weight_one_eq_count]
    exact h
  rw [count_def, Finset.card_eq_one] at hcount
  rcases hcount with ⟨k, hk⟩
  refine ⟨k, ?_, ?_⟩
  · ext i
    rw [single_apply]
    by_cases hik : i = k
    · subst hik
      have hmem : i ∈ U.support.filter fun j ↦ U j = 1 := by
        rw [hk]
        exact Finset.mem_singleton_self i
      rw [ite_eq_left_iff.mpr (fun h' ↦ (h' rfl).elim)]
      exact (Finset.mem_filter.mp hmem).2
    · rw [ite_eq_right_iff.mpr (fun h' ↦ (hik h').elim)]
      by_contra hne
      have hle : U i ≤ 1 := U.apply_le i
      have h1 : U i = 1 := by omega
      have hmem : i ∈ U.support.filter fun j ↦ U j = 1 :=
        Finset.mem_filter.mpr ⟨(mem_support_iff U i).mpr hne, h1⟩
      rw [hk, Finset.mem_singleton] at hmem
      exact hik hmem
  · intro k' hk'
    have hval : U k' = 1 := by
      rw [hk', single_apply]
      simp
    have hmem : k' ∈ U.support.filter fun j ↦ U j = 1 :=
      Finset.mem_filter.mpr ⟨(mem_support_iff U k').mpr (by omega), hval⟩
    rw [hk, Finset.mem_singleton] at hmem
    exact hmem

/-- Every ternary bounded string of weight `2` is either a single entry `2` at some index `k`,
or two entries `1` at distinct indices `k < l`. -/
theorem eq_single_two_or_two_ones_of_weight_two {U : BoundedString 2} (h : U.weight = 2) :
    (∃ k : ℕ, U = BoundedString.single 2 k 2 (le_refl 2)) ∨
      (∃ k l : ℕ, k < l ∧ ∀ i : ℕ, U i = (if i = k then 1 else 0) + (if i = l then 1 else 0)) := by
  have hsum : U.count 1 + 2 * U.count 2 = 2 := by
    rw [← weight_two_eq_count]
    exact h
  have hcases : (U.count 1 = 0 ∧ U.count 2 = 1) ∨ (U.count 1 = 2 ∧ U.count 2 = 0) := by
    omega
  rcases hcases with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · left
    rw [count_def, Finset.card_eq_one] at hc2
    rcases hc2 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    ext i
    rw [single_apply]
    by_cases hik : i = k
    · subst hik
      have hmem : i ∈ U.support.filter fun j ↦ U j = 2 := by
        rw [hk]
        exact Finset.mem_singleton_self i
      rw [ite_eq_left_iff.mpr (fun h' ↦ (h' rfl).elim)]
      exact (Finset.mem_filter.mp hmem).2
    · rw [ite_eq_right_iff.mpr (fun h' ↦ (hik h').elim)]
      by_contra hne
      have hle : U i ≤ 2 := U.apply_le i
      have h12 : U i = 1 ∨ U i = 2 := by omega
      rcases h12 with h1 | h2
      · rw [count_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc1
        exact hc1 ((mem_support_iff U i).mpr hne) h1
      · have hmem : i ∈ U.support.filter fun j ↦ U j = 2 :=
          Finset.mem_filter.mpr ⟨(mem_support_iff U i).mpr hne, h2⟩
        rw [hk, Finset.mem_singleton] at hmem
        exact hik hmem
  · right
    rw [count_def, Finset.card_eq_two] at hc1
    rcases hc1 with ⟨a, b, hab, hpair⟩
    have hlt : min a b < max a b := by
      rcases lt_or_gt_of_ne hab with h1 | h2
      · rw [min_eq_left h1.le, max_eq_right h1.le]
        exact h1
      · rw [min_eq_right h2.le, max_eq_left h2.le]
        exact h2
    have hset : ({a, b} : Finset ℕ) = {min a b, max a b} := by
      rcases lt_or_gt_of_ne hab with h1 | h2
      · rw [min_eq_left h1.le, max_eq_right h1.le]
      · rw [min_eq_right h2.le, max_eq_left h2.le, Finset.pair_comm]
    rw [hset] at hpair
    refine ⟨min a b, max a b, hlt, fun i ↦ ?_⟩
    by_cases h1 : i = min a b
    · have h2 : i ≠ max a b := by omega
      have hmem : i ∈ U.support.filter fun j ↦ U j = 1 := by
        rw [hpair, h1]
        simp
      have hUi : U i = 1 := (Finset.mem_filter.mp hmem).2
      rw [hUi, ite_eq_left_iff.mpr (fun hn ↦ (hn h1).elim),
          ite_eq_right_iff.mpr (fun he ↦ (h2 he).elim)]
    · by_cases h2 : i = max a b
      · have hmem : i ∈ U.support.filter fun j ↦ U j = 1 := by
          rw [hpair, h2]
          simp
        have hUi : U i = 1 := (Finset.mem_filter.mp hmem).2
        rw [hUi, ite_eq_right_iff.mpr (fun he ↦ (h1 he).elim),
            ite_eq_left_iff.mpr (fun hn ↦ (hn h2).elim)]
      · rw [ite_eq_right_iff.mpr (fun he ↦ (h1 he).elim),
            ite_eq_right_iff.mpr (fun he ↦ (h2 he).elim), add_zero]
        by_contra hne
        have hle : U i ≤ 2 := U.apply_le i
        have h12 : U i = 1 ∨ U i = 2 := by omega
        rcases h12 with hU1 | hU2
        · have hmem : i ∈ U.support.filter fun j ↦ U j = 1 :=
            Finset.mem_filter.mpr ⟨(mem_support_iff U i).mpr hne, hU1⟩
          rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact h1 rfl
          · exact h2 rfl
        · rw [count_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc2
          exact hc2 ((mem_support_iff U i).mpr hne) hU2

end BoundedString

/-- A generalized permutation matrix with `N` rows of weight `n` (each a `BoundedString n`)
whose column sums equal the profile string `S`. -/
structure NPermMatrix (n N : ℕ) (S : BoundedString n) where
  /-- The `r`-th row, a bounded string in `{0, …, n}`. -/
  row : Fin N → BoundedString n
  /-- Every row has total weight `n`. -/
  row_weight : ∀ r : Fin N, (row r).weight = n
  /-- The sum of the `j`-th entries across all rows equals `S j`. -/
  col_sum : ∀ j : ℕ, ∑ r : Fin N, row r j = S j

namespace NPermMatrix

variable {n N : ℕ} {S : BoundedString n}

/-- Extensionality for `NPermMatrix`: two matrices are equal iff all their rows agree. -/
@[ext]
theorem ext {σ τ : NPermMatrix n N S} (h : ∀ r : Fin N, σ.row r = τ.row r) : σ = τ := by
  cases σ
  cases τ
  congr
  funext r
  exact h r

/-- Decidable equality on `NPermMatrix n N S`. -/
instance instDecidableEq : DecidableEq (NPermMatrix n N S) :=
  fun σ τ ↦ decidable_of_iff (∀ r : Fin N, σ.row r = τ.row r)
    ⟨ext, fun h _ ↦ h ▸ rfl⟩

/-- Every matrix entry is bounded above by the corresponding column-sum profile entry `S j`. -/
theorem row_le_profile (σ : NPermMatrix n N S) (r : Fin N) (j : ℕ) : σ.row r j ≤ S j := by
  rw [← σ.col_sum j]
  exact Finset.single_le_sum (f := fun r' ↦ σ.row r' j)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)

/-- Every row's support bound is bounded above by `S.supportBound`. -/
theorem row_supportBound_le (σ : NPermMatrix n N S) (r : Fin N) :
    (σ.row r).supportBound ≤ S.supportBound := by
  rw [BoundedString.supportBound_le_iff]
  intro j hj
  have hSj : S j = 0 := BoundedString.apply_eq_zero_of_supportBound_le hj
  have hle : σ.row r j ≤ S j := σ.row_le_profile r j
  omega

/-- If `NPermMatrix n N S` is nonempty, then `S.weight = n * N`. -/
theorem weight_eq_mul_of_nonempty (h : Nonempty (NPermMatrix n N S)) : S.weight = n * N := by
  rcases h with ⟨σ⟩
  rw [BoundedString.weight_eq_sum_range (le_refl S.supportBound)]
  have hcol :
      ∑ j ∈ Finset.range S.supportBound, S j =
        ∑ j ∈ Finset.range S.supportBound, ∑ r : Fin N, σ.row r j := by
    refine Finset.sum_congr rfl fun j _ ↦ (σ.col_sum j).symm
  rw [hcol, Finset.sum_comm]
  have hrow :
      ∑ r : Fin N, ∑ j ∈ Finset.range S.supportBound, σ.row r j = ∑ _r : Fin N, n := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← BoundedString.weight_eq_sum_range (σ.row_supportBound_le r), σ.row_weight r]
  rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- If `S.weight ≠ n * N`, then `NPermMatrix n N S` is empty. -/
theorem isEmpty_of_weight_ne (h : S.weight ≠ n * N) : IsEmpty (NPermMatrix n N S) :=
  ⟨fun σ ↦ h (weight_eq_mul_of_nonempty ⟨σ⟩)⟩

/-- Constructive `Fintype` instance on `NPermMatrix n N S`, obtained by embedding rows into
`{ U : BoundedString n // U.supportBound ≤ S.supportBound }`. -/
instance instFintype (n N : ℕ) (S : BoundedString n) : Fintype (NPermMatrix n N S) :=
  Fintype.ofEquiv
    { f : Fin N → { U : BoundedString n // U.supportBound ≤ S.supportBound } //
        (∀ r : Fin N, (f r).1.weight = n) ∧
          (∀ j : Fin S.supportBound, ∑ r : Fin N, (f r).1 j = S j) }
    { toFun := fun f ↦
        { row := fun r ↦ (f.1 r).1
          row_weight := f.2.1
          col_sum := fun j ↦ by
            by_cases hj : j < S.supportBound
            · exact f.2.2 ⟨j, hj⟩
            · have hge : S.supportBound ≤ j := Nat.le_of_not_lt hj
              rw [BoundedString.apply_eq_zero_of_supportBound_le hge]
              refine Finset.sum_eq_zero fun r _ ↦ ?_
              exact BoundedString.apply_eq_zero_of_supportBound_le (le_trans (f.1 r).2 hge) }
      invFun := fun σ ↦
        ⟨fun r ↦ ⟨σ.row r, σ.row_supportBound_le r⟩,
          ⟨fun r ↦ σ.row_weight r, fun j ↦ σ.col_sum j⟩⟩
      left_inv := fun f ↦ by
        ext r
        rfl
      right_inv := fun σ ↦ by
        ext r
        rfl }

/-- Row-permutation equivalence induced by `π : Equiv.Perm (Fin N)`. -/
def permAct (π : Equiv.Perm (Fin N)) : NPermMatrix n N S ≃ NPermMatrix n N S where
  toFun σ :=
    { row := fun r ↦ σ.row (π r)
      row_weight := fun r ↦ σ.row_weight (π r)
      col_sum := fun j ↦ by
        rw [Equiv.sum_comp π (fun r ↦ σ.row r j)]
        exact σ.col_sum j }
  invFun σ :=
    { row := fun r ↦ σ.row (π.symm r)
      row_weight := fun r ↦ σ.row_weight (π.symm r)
      col_sum := fun j ↦ by
        rw [Equiv.sum_comp π.symm (fun r ↦ σ.row r j)]
        exact σ.col_sum j }
  left_inv σ := by
    ext r
    simp
  right_inv σ := by
    ext r
    simp

@[simp]
theorem permAct_apply (π : Equiv.Perm (Fin N)) (σ : NPermMatrix n N S) (r : Fin N) :
    (permAct π σ).row r = σ.row (π r) := by
  rfl

@[simp]
theorem permAct_symm_apply (π : Equiv.Perm (Fin N)) (σ : NPermMatrix n N S) (r : Fin N) :
    ((permAct π).symm σ).row r = σ.row (π.symm r) := by
  rfl

/-- The identity permutation acts trivially on `NPermMatrix n N S`. -/
@[simp]
theorem permAct_one (σ : NPermMatrix n N S) : permAct (1 : Equiv.Perm (Fin N)) σ = σ := by
  ext r
  simp

/-- Composition law for the right action `permAct`. -/
theorem permAct_mul (π₁ π₂ : Equiv.Perm (Fin N)) (σ : NPermMatrix n N S) :
    permAct (π₁ * π₂) σ = permAct π₂ (permAct π₁ σ) := by
  ext r
  simp

private theorem row_support_nonempty (N : ℕ)
    (σ : NPermMatrix 1 N (BoundedString.constPrefix 1 N 1 (le_refl 1))) (r : Fin N) :
    (σ.row r).support.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have h0 : σ.row r = 0 := BoundedString.support_eq_empty_iff.mp hemp
  have hw := σ.row_weight r
  rw [h0, BoundedString.weight_zero] at hw
  omega

/-- Extract the unique nonzero column index in row `r` of a `1`-permutation matrix over
`constPrefix 1 N 1`. -/
private def rowPos (N : ℕ)
    (σ : NPermMatrix 1 N (BoundedString.constPrefix 1 N 1 (le_refl 1))) (r : Fin N) : Fin N :=
  let hne := row_support_nonempty N σ r
  let k := (σ.row r).support.min' hne
  have hk_mem : k ∈ (σ.row r).support := Finset.min'_mem _ hne
  have hk_ne : σ.row r k ≠ 0 := (BoundedString.mem_support_iff (σ.row r) k).mp hk_mem
  have hk_lt : k < N := by
    have hle := σ.row_le_profile r k
    rw [BoundedString.constPrefix_apply] at hle
    by_contra hnot
    rw [ite_eq_right_iff.mpr (fun hlt ↦ (hnot hlt).elim)] at hle
    omega
  ⟨k, hk_lt⟩

private theorem row_eq_single_rowPos (N : ℕ)
    (σ : NPermMatrix 1 N (BoundedString.constPrefix 1 N 1 (le_refl 1))) (r : Fin N) :
    σ.row r = BoundedString.single 1 (rowPos N σ r) 1 (le_refl 1) := by
  rcases BoundedString.existsUnique_of_weight_one (σ.row_weight r) with ⟨k, hk, _⟩
  have hpos : (rowPos N σ r : ℕ) = k := by
    have hmem : (rowPos N σ r : ℕ) ∈ (σ.row r).support :=
      Finset.min'_mem _ (row_support_nonempty N σ r)
    have hne : σ.row r (rowPos N σ r) ≠ 0 :=
      (BoundedString.mem_support_iff (σ.row r) _).mp hmem
    rw [hk, BoundedString.single_apply] at hne
    by_contra hdiff
    rw [ite_eq_right_iff.mpr (fun heq ↦ (hdiff heq).elim)] at hne
    exact hne rfl
  rw [hpos]
  exact hk

private theorem rowPos_bijective (N : ℕ)
    (σ : NPermMatrix 1 N (BoundedString.constPrefix 1 N 1 (le_refl 1))) :
    Function.Bijective (rowPos N σ) := by
  have hfiber : ∀ j : Fin N, (Finset.univ.filter fun r : Fin N ↦ rowPos N σ r = j).card = 1 := by
    intro j
    have hcol := σ.col_sum j
    rw [BoundedString.constPrefix_apply,
        ite_eq_left_iff.mpr (fun hnot ↦ (hnot j.isLt).elim)] at hcol
    calc
      (Finset.univ.filter fun r : Fin N ↦ rowPos N σ r = j).card
          = ∑ r : Fin N, if rowPos N σ r = j then (1 : ℕ) else 0 := Finset.card_filter _ _
      _ = ∑ r : Fin N, σ.row r j := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [row_eq_single_rowPos N σ r, BoundedString.single_apply]
          by_cases heq : rowPos N σ r = j
          · rw [heq]
            simp
          · have hne : (j : ℕ) ≠ (rowPos N σ r : ℕ) := fun h ↦ heq (Fin.ext h.symm)
            simp [heq, hne]
      _ = 1 := hcol
  have hsurj : Function.Surjective (rowPos N σ) := by
    intro j
    have hcard := hfiber j
    rcases Finset.card_eq_one.mp hcard with ⟨r, hr⟩
    have hmem : r ∈ Finset.univ.filter fun r' : Fin N ↦ rowPos N σ r' = j := by
      rw [hr]
      exact Finset.mem_singleton_self r
    exact ⟨r, (Finset.mem_filter.mp hmem).2⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- Construct a `1`-permutation matrix over `constPrefix 1 N 1` from a permutation
`π : Equiv.Perm (Fin N)`. -/
private def ofPerm (N : ℕ) (π : Equiv.Perm (Fin N)) :
    NPermMatrix 1 N (BoundedString.constPrefix 1 N 1 (le_refl 1)) where
  row r := BoundedString.single 1 (π r) 1 (le_refl 1)
  row_weight r := BoundedString.weight_single 1 (π r) 1 (le_refl 1)
  col_sum j := by
    rw [BoundedString.constPrefix_apply]
    by_cases hj : j < N
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hj).elim)]
      have hsum :
          ∑ r : Fin N, BoundedString.single 1 (π r) 1 (le_refl 1) j =
            ∑ r : Fin N, if r = π.symm ⟨j, hj⟩ then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [BoundedString.single_apply]
        by_cases hr : r = π.symm ⟨j, hj⟩
        · subst hr
          simp
        · have hne : j ≠ (π r : ℕ) := by
            intro h
            apply hr
            apply π.injective
            rw [Equiv.apply_symm_apply]
            exact Fin.ext h.symm
          simp [hr, hne]
      rw [hsum, Finset.sum_ite_eq']
      simp
    · rw [ite_eq_right_iff.mpr (fun hlt ↦ (hj hlt).elim)]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [BoundedString.single_apply, ite_eq_right_iff]
      intro hEq
      have hlt : (π r : ℕ) < N := (π r).isLt
      omega

/-- Canonical equivalence between `1`-permutation matrices with column profile `1^N` and
permutations `Equiv.Perm (Fin N)`. -/
noncomputable def equivPerm (N : ℕ) :
    NPermMatrix 1 N (BoundedString.constPrefix 1 N 1 (le_refl 1)) ≃ Equiv.Perm (Fin N) where
  toFun σ := Equiv.ofBijective (rowPos N σ) (rowPos_bijective N σ)
  invFun π := ofPerm N π
  left_inv σ := by
    refine ext fun r ↦ ?_
    exact (row_eq_single_rowPos N σ r).symm
  right_inv π := by
    ext r
    change (rowPos N (ofPerm N π) r : ℕ) = (π r : ℕ)
    have hrow := row_eq_single_rowPos N (ofPerm N π) r
    have h1 : BoundedString.single 1 (π r) 1 (le_refl 1) (π r) =
        BoundedString.single 1 (rowPos N (ofPerm N π) r) 1 (le_refl 1) (π r) := by
      exact congrArg (fun S : BoundedString 1 ↦ S (π r)) hrow
    simp only [BoundedString.single_apply, ite_true] at h1
    by_contra hne
    have hne' : (π r : ℕ) ≠ (rowPos N (ofPerm N π) r : ℕ) := Ne.symm hne
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne' h).elim)] at h1
    omega

@[simp]
theorem equivPerm_symm_row (N : ℕ) (π : Equiv.Perm (Fin N)) (r : Fin N) :
    ((equivPerm N).symm π).row r = BoundedString.single 1 (π r) 1 (le_refl 1) := by
  rfl

/-- Row `r` of a `1`-permutation matrix `σ` over `1^N` is the singleton at `equivPerm N σ r`. -/
theorem equivPerm_apply_row (N : ℕ)
    (σ : NPermMatrix 1 N (BoundedString.constPrefix 1 N 1 (le_refl 1))) (r : Fin N) :
    σ.row r = BoundedString.single 1 (equivPerm N σ r) 1 (le_refl 1) :=
  row_eq_single_rowPos N σ r

/-- The number of `1`-permutation matrices over the length-`N` all-ones prefix is `N!`. -/
theorem card_one_constPrefix (N : ℕ) :
    Fintype.card (NPermMatrix 1 N (BoundedString.constPrefix 1 N 1 (le_refl 1))) =
      N.factorial := by
  rw [Fintype.card_congr (equivPerm N), Fintype.card_perm, Fintype.card_fin]

end NPermMatrix

end Combinatorics
