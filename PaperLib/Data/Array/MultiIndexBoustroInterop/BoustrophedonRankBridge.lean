module

public import PaperLib.Data.Fin.GradedMultiIndex
public import PaperLib.Data.Nat.BoustrophedonPairing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interoperability Bridge: Colex Graded Multi-Index Arrays and Boustrophedon Diagonal Ranks

This module unifies homogeneous exact-degree multi-index strata (`MultiIndex.DegreeEqIndex`,
`MultiIndex.card_degreeEqIndex`, `MultiIndex.colexEqSimplexFinset`, `MultiIndex.colexEqRank`,
`MultiIndex.gradedDegreeLeRank` from `PaperLib.Data.Fin.GradedMultiIndex`) with boustrophedon
diagonal shell enumeration (`Nat.boustrophedonPair`, `Nat.boustrophedonUnpair`,
`Nat.cantorDiag_boustrophedonPair` from `PaperLib.Data.Nat.BoustrophedonPairing`) via concrete
`Array` layouts and cumulative hockey-stick offsets.

## Main results

1. **Stars-and-bars slice decomposition and recurrence**:
   `PaperLib.Data.MultiIndexTaylorSiloInterop.degreeEqFinset_succ_succ_eq_union` and
   `PaperLib.Data.MultiIndexTaylorSiloInterop.degreeEqFinset_starsBars_recurrence` decompose
   `MultiIndex.degreeEqFinset (d + 1) (k + 1)` into zero-extended degree-`(k + 1)` multi-indices
   and last-coordinate incremented degree-`k` multi-indices, recovering the Pascal-type recurrence
   for exact-degree strata.
2. **Homogeneous graded multi-index arrays and hockey-stick jet offsets**:
   `PaperLib.Data.MultiIndexTaylorSiloInterop.gradedJetOffset` computes the cumulative offset
   $\sum_{i < k} \binom{d + i - 1}{i}$ (equal to $0$ at $k = 0$, $\binom{k - 1 + d}{d}$ for
   $k \ge 1$, and $\binom{k + 1}{2}$ for $d = 2$),
   `PaperLib.Data.MultiIndexTaylorSiloInterop.colexEqSimplexArray` and
   `PaperLib.Data.MultiIndexTaylorSiloInterop.gradedDegreeLeArray` store exact-degree and
   bounded-degree multi-index strata in `Array` form with `@[simp]` size identity
   `PaperLib.Data.MultiIndexTaylorSiloInterop.colexEqSimplex_degreeEqIndex_card_simp` and
   prefix truncation compatibility.
3. **Bivariate shell bijection and degree-bound equivalence**:
   `PaperLib.Data.MultiIndexTaylorSiloInterop.bivariateDegreeEqBoustrophedonShellEquiv`
   establishes the canonical bijection between `MultiIndex.DegreeEqIndex 2 d` and the triangular
   shell interval `Finset.Ico ((d + 1).choose 2) ((d + 2).choose 2)`, complemented by the
   degree-bound `@[simp]` characterization
   `PaperLib.Data.MultiIndexTaylorSiloInterop.boustrophedonPair_unpair_degreeBound_simp` and the
   bounded-degree bijection
   `PaperLib.Data.MultiIndexTaylorSiloInterop.bivariateDegreeLeBoustrophedonEquiv`.
4. **Alternating parity reversal and Chebyshev step continuity**:
   Proves that `Nat.boustrophedonPair` agrees identically with `MultiIndex.colexEqRank` (and
   `MultiIndex.gradedDegreeLeRank`) on even degree shells `d % 2 = 0` and reverses colexicographical
   order on odd degree shells `d % 2 = 1`, expressed both elementwise and at the `Array` level via
   `boustrophedonShellArray_even_eq_colexEqSimplexArray` and
   `boustrophedonShellArray_odd_eq_reverse_colexEqSimplexArray`, along with unit-Chebyshev step
   continuity on `bivariateDegreeLeBoustroArray` and concrete even/odd/Cantor-contrast witnesses.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace PaperLib.Data.MultiIndexTaylorSiloInterop

open Finset

/-! ### Section 1: Exact-degree stars-and-bars slice decomposition and recurrence -/

section StarsBarsRecurrence

/-- Decomposition of the `(d + 1)`-variable exact-degree-`(k + 1)` stratum into zero-extended
multi-indices of degree `k + 1` and last-coordinate-incremented multi-indices of degree `k`. -/
theorem degreeEqFinset_succ_succ_eq_union (d k : ℕ) :
    MultiIndex.degreeEqFinset (d + 1) (k + 1) =
      (MultiIndex.degreeEqFinset d (k + 1)).image MultiIndex.snocZero ∪
        (MultiIndex.degreeEqFinset (d + 1) k).image
          (fun α ↦ α + Pi.single (Fin.last d) 1) := by
  ext α
  simp only [MultiIndex.mem_degreeEqFinset_iff, Finset.mem_union, Finset.mem_image]
  constructor
  · intro hdeg
    by_cases hlast : α (Fin.last d) = 0
    · left
      refine ⟨Fin.init α, ?_, ?_⟩
      · rw [MultiIndex.degree_def] at hdeg
        rw [Fin.sum_univ_castSucc, hlast, add_zero] at hdeg
        simpa [MultiIndex.degree_def, Fin.init] using hdeg
      · ext j
        cases j using Fin.lastCases with
        | last => simpa [MultiIndex.snocZero_apply_last] using hlast.symm
        | cast j => simp [MultiIndex.snocZero_apply_castSucc, Fin.init]
    · right
      have hpos : 1 ≤ α (Fin.last d) := Nat.pos_of_ne_zero hlast
      have hle : (Pi.single (Fin.last d) 1 : MultiIndex (d + 1)) ≤ α := by
        intro j
        rcases eq_or_ne j (Fin.last d) with rfl | hj
        · simpa using hpos
        · simp [hj]
      refine ⟨α - Pi.single (Fin.last d) 1, ?_, MultiIndex.sub_add_cancel hle⟩
      rw [MultiIndex.degree_sub hle, MultiIndex.degree_single]
      omega
  · rintro (⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩)
    · rw [MultiIndex.degree_snocZero]
      exact hβ
    · rw [MultiIndex.degree_add, MultiIndex.degree_single]
      omega

/-- The two strata pieces in `degreeEqFinset_succ_succ_eq_union` are disjoint because elements of
the first have vanishing last coordinate whereas elements of the second have positive last
coordinate. -/
theorem disjoint_degreeEqFinset_snocZero_add_single (d k : ℕ) :
    Disjoint
      ((MultiIndex.degreeEqFinset d (k + 1)).image MultiIndex.snocZero)
      ((MultiIndex.degreeEqFinset (d + 1) k).image
        (fun α ↦ α + Pi.single (Fin.last d) 1)) := by
  rw [Finset.disjoint_left]
  intro α h1 h2
  rcases Finset.mem_image.mp h1 with ⟨β, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨γ, _, heq⟩
  have hlast := congr_fun heq (Fin.last d)
  simp [MultiIndex.snocZero_apply_last] at hlast

/-- Stars-and-bars recurrence for exact-degree multi-index strata:
`|Σ_{k+1}^{d+1}| = |Σ_{k+1}^{d}| + |Σ_{k}^{d+1}|`. -/
theorem degreeEqFinset_starsBars_recurrence (d k : ℕ) :
    (MultiIndex.degreeEqFinset (d + 1) (k + 1)).card =
      (MultiIndex.degreeEqFinset d (k + 1)).card +
        (MultiIndex.degreeEqFinset (d + 1) k).card := by
  rw [degreeEqFinset_succ_succ_eq_union,
    Finset.card_union_of_disjoint (disjoint_degreeEqFinset_snocZero_add_single d k),
    Finset.card_image_of_injective _ MultiIndex.snocZero_injective,
    Finset.card_image_of_injective _ (add_left_injective _)]

/-- Type-level cardinality recurrence for `MultiIndex.DegreeEqIndex`. -/
theorem card_degreeEqIndex_succ_succ (d k : ℕ) :
    Fintype.card (MultiIndex.DegreeEqIndex (d + 1) (k + 1)) =
      Fintype.card (MultiIndex.DegreeEqIndex d (k + 1)) +
        Fintype.card (MultiIndex.DegreeEqIndex (d + 1) k) := by
  simp only [MultiIndex.card_degreeEqIndex]
  simpa only [MultiIndex.card_degreeEqFinset] using degreeEqFinset_starsBars_recurrence d k

/-- In `d = 2` variables, the exact-degree-`k` stars-and-bars binomial coefficient simplifies to
`k + 1`. -/
theorem choose_two_add_sub_one_eq (k : ℕ) : Nat.choose (2 + k - 1) k = k + 1 := by
  have h1 : 2 + k - 1 = k + 1 := by omega
  rw [h1, Nat.choose_succ_self_right k]

/-- In `d = 2` variables, `MultiIndex.DegreeEqIndex 2 k` has exact cardinality `k + 1`. -/
theorem card_degreeEqIndex_two (k : ℕ) :
    Fintype.card (MultiIndex.DegreeEqIndex 2 k) = k + 1 := by
  rw [MultiIndex.card_degreeEqIndex, choose_two_add_sub_one_eq]

end StarsBarsRecurrence

/-! ### Section 2: Hockey-stick cumulative jet-array offsets and graded `Array` layouts -/

section GradedArraysAndOffsets

/-- Cumulative hockey-stick offset of the degree-`k` slice inside the graded `d`-variable jet
layout: `gradedJetOffset d k = ∑ i ∈ Finset.range k, Nat.choose (d + i - 1) i`. -/
def gradedJetOffset (d k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, Nat.choose (d + i - 1) i

/-- Defining summation formula for `gradedJetOffset`. -/
theorem gradedJetOffset_def (d k : ℕ) :
    gradedJetOffset d k = ∑ i ∈ Finset.range k, Nat.choose (d + i - 1) i := by
  rfl

/-- Base hockey-stick offset at degree `0` vanishes. -/
@[simp, grind =]
theorem gradedJetOffset_zero (d : ℕ) : gradedJetOffset d 0 = 0 := by
  simp [gradedJetOffset_def]

/-- Hockey-stick evaluation at `k + 1`: `gradedJetOffset d (k + 1) = Nat.choose (k + d) d`. -/
@[simp, grind =]
theorem gradedJetOffset_succ (d k : ℕ) :
    gradedJetOffset d (k + 1) = Nat.choose (k + d) d := by
  rw [gradedJetOffset_def, MultiIndex.sum_choose_degreeEq d k]

/-- One-step recurrence connecting `gradedJetOffset d k` and `gradedJetOffset d (k + 1)`. -/
theorem gradedJetOffset_add_choose (d k : ℕ) :
    gradedJetOffset d k + Nat.choose (d + k - 1) k = Nat.choose (k + d) d := by
  rw [← gradedJetOffset_succ d k, gradedJetOffset_def, gradedJetOffset_def, Finset.sum_range_succ]

/-- Monotonicity of `gradedJetOffset d` in the degree index `k`. -/
theorem gradedJetOffset_mono {d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    gradedJetOffset d k₁ ≤ gradedJetOffset d k₂ := by
  rw [gradedJetOffset_def, gradedJetOffset_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun _ _ _ ↦ Nat.zero_le _

/-- In `d = 2` variables, the cumulative hockey-stick offset equals the triangular number
`(k + 1).choose 2`. -/
@[simp, grind =]
theorem gradedJetOffset_two (k : ℕ) : gradedJetOffset 2 k = (k + 1).choose 2 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [gradedJetOffset_succ, show k + 2 = k + 1 + 1 by omega]

/-- Expressing `MultiIndex.gradedDegreeLeRank` as the sum of the slice offset `gradedJetOffset` and
the within-stratum colexicographical rank `MultiIndex.colexEqRank`. -/
theorem val_gradedDegreeLeRank_eq_gradedJetOffset_add {d l : ℕ}
    (α : MultiIndex.DegreeLeIndex d l) :
    (MultiIndex.gradedDegreeLeRank α).val =
      gradedJetOffset d α.1.degree +
        (MultiIndex.colexEqRank
          (⟨α.1, MultiIndex.mem_degreeEqFinset_iff.mpr rfl⟩ :
            MultiIndex.DegreeEqIndex d α.1.degree)).val := by
  rw [MultiIndex.val_gradedDegreeLeRank, gradedJetOffset_def]

/-- Every `α : MultiIndex.DegreeLeIndex d l` of degree `k` has graded colex rank lying in the
slice interval `Finset.Ico (gradedJetOffset d k) (gradedJetOffset d (k + 1))`. -/
theorem val_gradedDegreeLeRank_mem_Ico {d l : ℕ} (α : MultiIndex.DegreeLeIndex d l) :
    (MultiIndex.gradedDegreeLeRank α).val ∈
      Finset.Ico (gradedJetOffset d α.1.degree) (gradedJetOffset d (α.1.degree + 1)) := by
  rw [Finset.mem_Ico, val_gradedDegreeLeRank_eq_gradedJetOffset_add, gradedJetOffset_succ]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have hlt := (MultiIndex.colexEqRank
    (⟨α.1, MultiIndex.mem_degreeEqFinset_iff.mpr rfl⟩ :
      MultiIndex.DegreeEqIndex d α.1.degree)).isLt
  rw [← gradedJetOffset_add_choose d α.1.degree]
  omega

/-- Concrete `Array` enumeration of the exact-degree stratum `MultiIndex.DegreeEqIndex d k` in
within-stratum colexicographical order. -/
noncomputable def colexEqSimplexArray (d k : ℕ) : Array (MultiIndex.DegreeEqIndex d k) :=
  Array.ofFn (MultiIndex.colexEqUnrank d k)

/-- Defining formula for `colexEqSimplexArray`. -/
theorem colexEqSimplexArray_def (d k : ℕ) :
    colexEqSimplexArray d k = Array.ofFn (MultiIndex.colexEqUnrank d k) := by
  rfl

/-- The `Array` length of `colexEqSimplexArray d k` matches the stars-and-bars cardinality of
`MultiIndex.colexEqSimplexFinset d k` and `MultiIndex.DegreeEqIndex d k`. -/
@[simp, grind =]
theorem colexEqSimplex_degreeEqIndex_card_simp (d k : ℕ) :
    (colexEqSimplexArray d k).size = Nat.choose (d + k - 1) k := by
  rw [colexEqSimplexArray_def, Array.size_ofFn]

/-- Element lookup in `colexEqSimplexArray d k` returns `MultiIndex.colexEqUnrank`. -/
@[simp, grind =]
theorem getElem_colexEqSimplexArray (d k i : ℕ) (hi : i < (colexEqSimplexArray d k).size) :
    (colexEqSimplexArray d k)[i]'hi =
      MultiIndex.colexEqUnrank d k ⟨i, (colexEqSimplex_degreeEqIndex_card_simp d k) ▸ hi⟩ := by
  simp [colexEqSimplexArray_def]

/-- Equality of cardinalities between `MultiIndex.colexEqSimplexFinset d k` and
`MultiIndex.DegreeEqIndex d k`. -/
theorem card_colexEqSimplex_eq_card_degreeEqIndex (d k : ℕ) :
    (MultiIndex.colexEqSimplexFinset d k).card = Fintype.card (MultiIndex.DegreeEqIndex d k) := by
  rw [MultiIndex.card_colexEqSimplexFinset, MultiIndex.card_degreeEqIndex]

/-- The size of `colexEqSimplexArray d k` equals `Fintype.card (MultiIndex.DegreeEqIndex d k)`. -/
theorem size_colexEqSimplexArray_eq_card_degreeEqIndex (d k : ℕ) :
    (colexEqSimplexArray d k).size = Fintype.card (MultiIndex.DegreeEqIndex d k) := by
  rw [colexEqSimplex_degreeEqIndex_card_simp, MultiIndex.card_degreeEqIndex]

/-- Every element of `MultiIndex.DegreeEqIndex d k` occurs in `colexEqSimplexArray d k`. -/
theorem mem_colexEqSimplexArray {d k : ℕ} (α : MultiIndex.DegreeEqIndex d k) :
    α ∈ colexEqSimplexArray d k := by
  rw [colexEqSimplexArray_def, ← Array.mem_toList_iff, Array.toList_ofFn, List.mem_ofFn]
  exact ⟨MultiIndex.colexEqRank α, MultiIndex.colexEqUnrank_colexEqRank α⟩

/-- `colexEqSimplexArray d k` has no duplicate entries. -/
theorem nodup_colexEqSimplexArray (d k : ℕ) : (colexEqSimplexArray d k).toList.Nodup := by
  rw [colexEqSimplexArray_def, Array.toList_ofFn, List.nodup_ofFn]
  exact (MultiIndex.colexEqRankEquiv d k).symm.injective

/-- Indexing `colexEqSimplexArray d k` is strictly monotone in colexicographical order. -/
theorem colexEqSimplexArray_getElem_lt_iff {d k i j : ℕ}
    (hi : i < (colexEqSimplexArray d k).size) (hj : j < (colexEqSimplexArray d k).size) :
    toColex ((colexEqSimplexArray d k)[i]'hi).1 <
        toColex ((colexEqSimplexArray d k)[j]'hj).1 ↔
      i < j := by
  rw [getElem_colexEqSimplexArray, getElem_colexEqSimplexArray, ← MultiIndex.colexEqRank_lt_iff,
    MultiIndex.colexEqRank_colexEqUnrank, MultiIndex.colexEqRank_colexEqUnrank]
  rfl

/-- Concrete `Array` enumeration of the bounded-degree simplex `MultiIndex.DegreeLeIndex d l` in
graded colexicographical order. -/
noncomputable def gradedDegreeLeArray (d l : ℕ) : Array (MultiIndex.DegreeLeIndex d l) :=
  Array.ofFn (MultiIndex.gradedDegreeLeUnrank d l)

/-- Defining formula for `gradedDegreeLeArray`. -/
theorem gradedDegreeLeArray_def (d l : ℕ) :
    gradedDegreeLeArray d l = Array.ofFn (MultiIndex.gradedDegreeLeUnrank d l) := by
  rfl

/-- Length of `gradedDegreeLeArray d l`. -/
@[simp, grind =]
theorem size_gradedDegreeLeArray (d l : ℕ) :
    (gradedDegreeLeArray d l).size = Nat.choose (l + d) d := by
  rw [gradedDegreeLeArray_def, Array.size_ofFn]

/-- Element lookup in `gradedDegreeLeArray d l`. -/
@[simp, grind =]
theorem getElem_gradedDegreeLeArray (d l i : ℕ) (hi : i < (gradedDegreeLeArray d l).size) :
    (gradedDegreeLeArray d l)[i]'hi =
      MultiIndex.gradedDegreeLeUnrank d l ⟨i, (size_gradedDegreeLeArray d l) ▸ hi⟩ := by
  simp [gradedDegreeLeArray_def]

/-- Initial-segment prefix compatibility of `gradedDegreeLeArray`: the first `Nat.choose (l + d) d`
entries of `gradedDegreeLeArray d (l + 1)` are the embeddings of `gradedDegreeLeArray d l`. -/
theorem gradedDegreeLeArray_prefix_getElem {d l i : ℕ} (hi : i < Nat.choose (l + d) d) :
    (gradedDegreeLeArray d (l + 1))[i]'((size_gradedDegreeLeArray d (l + 1)).symm ▸
        Nat.lt_of_lt_of_le hi (Nat.choose_le_choose d (Nat.add_le_add_right (Nat.le_succ l) d))) =
      MultiIndex.degreeLeCastLe d l
        ((gradedDegreeLeArray d l)[i]'((size_gradedDegreeLeArray d l).symm ▸ hi)) := by
  rw [getElem_gradedDegreeLeArray, getElem_gradedDegreeLeArray]
  apply (MultiIndex.gradedDegreeLeRankEquiv d (l + 1)).injective
  rw [MultiIndex.gradedDegreeLeRankEquiv_apply, MultiIndex.gradedDegreeLeRankEquiv_apply,
    MultiIndex.gradedDegreeLeRank_gradedDegreeLeUnrank,
    MultiIndex.gradedDegreeLeRank_degreeLeCastLe,
    MultiIndex.gradedDegreeLeRank_gradedDegreeLeUnrank]
  rfl

private lemma val_colexEqRank_cast {d k₁ k₂ : ℕ} (hk : k₁ = k₂) (α : MultiIndex d)
    (h₁ : α ∈ MultiIndex.degreeEqFinset d k₁) (h₂ : α ∈ MultiIndex.degreeEqFinset d k₂) :
    (MultiIndex.colexEqRank (⟨α, h₁⟩ : MultiIndex.DegreeEqIndex d k₁)).val =
      (MultiIndex.colexEqRank (⟨α, h₂⟩ : MultiIndex.DegreeEqIndex d k₂)).val := by
  subst hk
  rfl

/-- Slice-offset lookup in `gradedDegreeLeArray`: for `k ≤ l` and
`r < Nat.choose (d + k - 1) k`, the entry at `gradedJetOffset d k + r` has underlying multi-index
equal to `(colexEqSimplexArray d k)[r]`. -/
theorem gradedDegreeLeArray_slice_getElem {d l k r : ℕ} (hk : k ≤ l)
    (hr : r < Nat.choose (d + k - 1) k) :
    let idx := gradedJetOffset d k + r
    have hidx : idx < (gradedDegreeLeArray d l).size := by
      rw [size_gradedDegreeLeArray]
      calc
        gradedJetOffset d k + r < gradedJetOffset d k + Nat.choose (d + k - 1) k :=
          Nat.add_lt_add_left hr _
        _ = Nat.choose (k + d) d := gradedJetOffset_add_choose d k
        _ ≤ Nat.choose (l + d) d := Nat.choose_le_choose d (Nat.add_le_add_right hk d)
    ((gradedDegreeLeArray d l)[idx]'hidx).1 =
      ((colexEqSimplexArray d k)[r]'
        ((colexEqSimplex_degreeEqIndex_card_simp d k).symm ▸ hr)).1 := by
  intro idx hidx
  have hdeg : ((colexEqSimplexArray d k)[r]'
      ((colexEqSimplex_degreeEqIndex_card_simp d k).symm ▸ hr)).1.degree = k :=
    MultiIndex.mem_degreeEqFinset_iff.mp
      ((colexEqSimplexArray d k)[r]'
        ((colexEqSimplex_degreeEqIndex_card_simp d k).symm ▸ hr)).2
  let β : MultiIndex.DegreeLeIndex d l :=
    ⟨((colexEqSimplexArray d k)[r]'
      ((colexEqSimplex_degreeEqIndex_card_simp d k).symm ▸ hr)).1,
      MultiIndex.mem_degreeLeFinset_iff.mpr (hdeg.le.trans hk)⟩
  have hrank : (MultiIndex.gradedDegreeLeRank β).val = idx := by
    rw [val_gradedDegreeLeRank_eq_gradedJetOffset_add]
    have hcolex_eq :
        (MultiIndex.colexEqRank
          (⟨β.1, MultiIndex.mem_degreeEqFinset_iff.mpr rfl⟩ :
            MultiIndex.DegreeEqIndex d β.1.degree)).val = r := by
      rw [val_colexEqRank_cast hdeg β.1 (MultiIndex.mem_degreeEqFinset_iff.mpr rfl)
        ((colexEqSimplexArray d k)[r]'
          ((colexEqSimplex_degreeEqIndex_card_simp d k).symm ▸ hr)).2]
      change (MultiIndex.colexEqRank
        ((colexEqSimplexArray d k)[r]'
          ((colexEqSimplex_degreeEqIndex_card_simp d k).symm ▸ hr))).val = r
      rw [getElem_colexEqSimplexArray, MultiIndex.colexEqRank_colexEqUnrank]
    rw [hcolex_eq, hdeg]
  have hfin : MultiIndex.gradedDegreeLeRank β =
      ⟨idx, (size_gradedDegreeLeArray d l) ▸ hidx⟩ := Fin.ext hrank
  have hunr : MultiIndex.gradedDegreeLeUnrank d l
      ⟨idx, (size_gradedDegreeLeArray d l) ▸ hidx⟩ = β := by
    rw [← hfin, MultiIndex.gradedDegreeLeUnrank_gradedDegreeLeRank]
  rw [getElem_gradedDegreeLeArray, hunr]

end GradedArraysAndOffsets

/-! ### Section 3: Bivariate colex closed forms and boustrophedon shell bijection -/

section BivariateShellBijection

/-- On the bivariate exact-degree-`d` stratum `MultiIndex.DegreeEqIndex 2 d`, colexicographical
order reduces strictly to comparison of the second coordinate `α.1 1 < β.1 1`. -/
theorem bivariateDegreeEq_toColex_lt_iff {d : ℕ} {α β : MultiIndex.DegreeEqIndex 2 d} :
    toColex α.1 < toColex β.1 ↔ α.1 1 < β.1 1 := by
  have hα : α.1 0 + α.1 1 = d := by
    simpa [MultiIndex.degree_def, Fin.sum_univ_two] using
      MultiIndex.mem_degreeEqFinset_iff.mp α.2
  have hβ : β.1 0 + β.1 1 = d := by
    simpa [MultiIndex.degree_def, Fin.sum_univ_two] using
      MultiIndex.mem_degreeEqFinset_iff.mp β.2
  rw [MultiIndex.toColex_lt_toColex_iff]
  constructor
  · rintro ⟨k, hgt, hlt⟩
    fin_cases k
    · have h0 : α.1 0 < β.1 0 := hlt
      have h1 : α.1 1 = β.1 1 := hgt 1 (by decide)
      omega
    · exact hlt
  · intro h1
    refine ⟨1, ?_, h1⟩
    intro j hj
    fin_cases j <;> exact absurd hj (by decide)

private lemma strictMono_fin_eq_id {m : ℕ} (g : Fin m → Fin m) (hg : StrictMono g)
    (i : Fin m) : (g i).val = i.val := by
  have hge : ∀ {n : ℕ} (f : Fin n → Fin n), StrictMono f → ∀ k : Fin n, k.val ≤ (f k).val := by
    intro n f hf k
    rcases k with ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have h1 : k ≤ (f ⟨k, hk'⟩).val := ih hk'
      have h2 : (f ⟨k, hk'⟩).val < (f ⟨k + 1, hk⟩).val := hf (Nat.lt_succ_self k)
      change k + 1 ≤ (f ⟨k + 1, hk⟩).val
      omega
  have hrev : StrictMono (fun x : Fin m ↦ (g x.rev).rev) := by
    intro a b hab
    rw [Fin.rev_lt_rev]
    exact hg (Fin.rev_lt_rev.mpr hab)
  have h1 := hge g hg i
  have h2 := hge (fun x : Fin m ↦ (g x.rev).rev) hrev i.rev
  simp only [Fin.rev_rev, Fin.val_rev] at h2
  have _hgi := (g i).isLt
  have _hi := i.isLt
  omega

private lemma mem_degreeEqFinset_two_sub_pair (d i : ℕ) (hi : i ≤ d) :
    (![d - i, i] : MultiIndex 2) ∈ MultiIndex.degreeEqFinset 2 d := by
  rw [MultiIndex.mem_degreeEqFinset_iff, MultiIndex.degree_def, Fin.sum_univ_two]
  dsimp
  omega

/-- Closed-form colex rank on `MultiIndex.DegreeEqIndex 2 d`:
`(MultiIndex.colexEqRank α).val = α.1 1`. -/
theorem val_colexEqRank_bivariate {d : ℕ} (α : MultiIndex.DegreeEqIndex 2 d) :
    (MultiIndex.colexEqRank α).val = α.1 1 := by
  let e := finCongr (choose_two_add_sub_one_eq d)
  let f : Fin (d + 1) → MultiIndex.DegreeEqIndex 2 d :=
    fun i ↦ ⟨![d - i.1, i.1], mem_degreeEqFinset_two_sub_pair d i.1 (Nat.lt_succ_iff.mp i.isLt)⟩
  let g : Fin (d + 1) → Fin (d + 1) := fun i ↦ e (MultiIndex.colexEqRank (f i))
  have hg : StrictMono g := by
    intro i j hij
    change (e (MultiIndex.colexEqRank (f i))).val < (e (MultiIndex.colexEqRank (f j))).val
    rw [finCongr_apply, Fin.val_cast, finCongr_apply, Fin.val_cast, ← Fin.lt_def,
      MultiIndex.colexEqRank_lt_iff, bivariateDegreeEq_toColex_lt_iff]
    exact hij
  have hα : α.1 0 + α.1 1 = d := by
    simpa [MultiIndex.degree_def, Fin.sum_univ_two] using
      MultiIndex.mem_degreeEqFinset_iff.mp α.2
  have hα1 : α.1 1 < d + 1 := by omega
  have hfeq : f ⟨α.1 1, hα1⟩ = α := by
    ext j
    fin_cases j
    · dsimp [f]; omega
    · dsimp [f]
  have hgid := strictMono_fin_eq_id g hg ⟨α.1 1, hα1⟩
  simpa [g, e, hfeq] using hgid

/-- Closed-form colex unranking formula on `MultiIndex.DegreeEqIndex 2 d`:
`(MultiIndex.colexEqUnrank 2 d i).1 = ![d - i.1, i.1]`. -/
theorem coe_colexEqUnrank_bivariate (d : ℕ) (i : Fin (Nat.choose (2 + d - 1) d)) :
    (MultiIndex.colexEqUnrank 2 d i).1 = ![d - i.1, i.1] := by
  have hi : i.1 ≤ d := by
    have hlt : i.1 < d + 1 := (choose_two_add_sub_one_eq d) ▸ i.isLt
    omega
  let β : MultiIndex.DegreeEqIndex 2 d :=
    ⟨![d - i.1, i.1], mem_degreeEqFinset_two_sub_pair d i.1 hi⟩
  have hrank : MultiIndex.colexEqRank β = i := by
    apply Fin.ext
    rw [val_colexEqRank_bivariate]
    rfl
  have hunr : MultiIndex.colexEqUnrank 2 d i = β := by
    rw [← hrank, MultiIndex.colexEqUnrank_colexEqRank]
  exact congrArg Subtype.val hunr

/-- Bivariate degree-`d` shell bijection unifying `MultiIndex.DegreeEqIndex 2 d` with the
boustrophedon triangular interval `Finset.Ico ((d + 1).choose 2) ((d + 2).choose 2)`. -/
def bivariateDegreeEqBoustrophedonShellEquiv (d : ℕ) :
    MultiIndex.DegreeEqIndex 2 d ≃
      {n : ℕ // n ∈ Finset.Ico ((d + 1).choose 2) ((d + 2).choose 2)} where
  toFun α :=
    ⟨Nat.boustrophedonPair (α.1 0, α.1 1), by
      have hdeg : α.1 0 + α.1 1 = d := by
        simpa [MultiIndex.degree_def, Fin.sum_univ_two] using
          MultiIndex.mem_degreeEqFinset_iff.mp α.2
      rw [Finset.mem_Ico]
      have h1 := Nat.choose_add_succ_two_le_boustrophedonPair (α.1 0, α.1 1)
      have h2 := Nat.boustrophedonPair_lt_choose_add_two_two (α.1 0, α.1 1)
      rw [hdeg] at h1 h2
      exact ⟨h1, h2⟩⟩
  invFun n :=
    ⟨![(Nat.boustrophedonUnpair n.1).1, (Nat.boustrophedonUnpair n.1).2], by
      rw [MultiIndex.mem_degreeEqFinset_iff, MultiIndex.degree_def, Fin.sum_univ_two]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [Nat.boustrophedonUnpair_fst_add_snd]
      exact Nat.cantorDiag_eq_iff.mpr (Finset.mem_Ico.mp n.2)⟩
  left_inv α := by
    ext i
    fin_cases i <;> simp
  right_inv n := by
    ext
    exact Nat.boustrophedonPair_boustrophedonUnpair n.1

/-- Forward evaluation of `bivariateDegreeEqBoustrophedonShellEquiv`. -/
@[simp, grind =]
theorem bivariateDegreeEqBoustrophedonShellEquiv_apply (d : ℕ)
    (α : MultiIndex.DegreeEqIndex 2 d) :
    (bivariateDegreeEqBoustrophedonShellEquiv d α : ℕ) =
      Nat.boustrophedonPair (α.1 0, α.1 1) := by
  rfl

/-- Inverse evaluation of `bivariateDegreeEqBoustrophedonShellEquiv`. -/
@[simp, grind =]
theorem bivariateDegreeEqBoustrophedonShellEquiv_symm_apply (d : ℕ)
    (n : {n : ℕ // n ∈ Finset.Ico ((d + 1).choose 2) ((d + 2).choose 2)}) :
    ((bivariateDegreeEqBoustrophedonShellEquiv d).symm n : MultiIndex 2) =
      ![(Nat.boustrophedonUnpair n.1).1, (Nat.boustrophedonUnpair n.1).2] := by
  rfl

/-- `Nat.cantorDiag` of `Nat.boustrophedonPair (α 0, α 1)` equals the total degree `α.degree`. -/
theorem cantorDiag_boustrophedonPair_bivariate (α : MultiIndex 2) :
    Nat.cantorDiag (Nat.boustrophedonPair (α 0, α 1)) = α.degree := by
  rw [Nat.cantorDiag_boustrophedonPair, MultiIndex.degree_def, Fin.sum_univ_two]

/-- Characterization of `Nat.cantorDiag n ≤ l` by the triangular threshold `(l + 2).choose 2`. -/
@[simp, grind =]
theorem cantorDiag_le_iff_lt_choose_add_two (n l : ℕ) :
    Nat.cantorDiag n ≤ l ↔ n < (l + 2).choose 2 := by
  exact (Nat.lt_choose_succ_two_iff_cantorDiag_lt (s := l + 1) (z :=
    n)).trans Nat.lt_succ_iff |>.symm

/-- Bivariate degree-bound `@[simp]` identity bridging `Nat.boustrophedonPair`,
`Nat.boustrophedonUnpair` (via `Nat.cantorDiag`), and the triangular simplex cutoff
`(l + 2).choose 2`: `boustrophedonPair (x, y) < (l + 2).choose 2 ↔ x + y ≤ l`. -/
@[simp, grind =]
theorem boustrophedonPair_unpair_degreeBound_simp (x y l : ℕ) :
    Nat.boustrophedonPair (x, y) < (l + 2).choose 2 ↔ x + y ≤ l := by
  rw [← cantorDiag_le_iff_lt_choose_add_two, Nat.cantorDiag_boustrophedonPair]

/-- Bivariate `MultiIndex 2` specialization of `boustrophedonPair_unpair_degreeBound_simp`. -/
theorem boustrophedonPair_lt_choose_iff_degree_le (α : MultiIndex 2) (l : ℕ) :
    Nat.boustrophedonPair (α 0, α 1) < (l + 2).choose 2 ↔ α.degree ≤ l := by
  rw [boustrophedonPair_unpair_degreeBound_simp, MultiIndex.degree_def, Fin.sum_univ_two]

/-- Lower triangular degree bound for `Nat.boustrophedonPair`. -/
@[simp, grind =]
theorem choose_succ_two_le_boustrophedonPair_iff (x y d : ℕ) :
    (d + 1).choose 2 ≤ Nat.boustrophedonPair (x, y) ↔ d ≤ x + y := by
  rw [Nat.choose_succ_two_le_iff_le_cantorDiag, Nat.cantorDiag_boustrophedonPair]

/-- Degree of the multi-index recovered from `Nat.boustrophedonUnpair n` equals `Nat.cantorDiag n`.
-/
@[simp, grind =]
theorem degree_boustrophedonUnpair_multiIndex (n : ℕ) :
    MultiIndex.degree (![(Nat.boustrophedonUnpair n).1, (Nat.boustrophedonUnpair n).2] :
      MultiIndex 2) = Nat.cantorDiag n := by
  rw [MultiIndex.degree_def, Fin.sum_univ_two]
  exact Nat.boustrophedonUnpair_fst_add_snd n

/-- Coordinate upper bounds on `Nat.boustrophedonUnpair n` inside the triangular prefix
`n < (l + 2).choose 2`. -/
theorem boustrophedonUnpair_coord_le_of_lt_choose {n l : ℕ} (hn : n < (l + 2).choose 2) :
    (Nat.boustrophedonUnpair n).1 ≤ l ∧ (Nat.boustrophedonUnpair n).2 ≤ l := by
  have hdiag : Nat.cantorDiag n ≤ l := (cantorDiag_le_iff_lt_choose_add_two n l).mpr hn
  have hsum := Nat.boustrophedonUnpair_fst_add_snd n
  omega

/-- Bounded-degree bijection between `MultiIndex.DegreeLeIndex 2 l` and `Fin ((l + 2).choose 2)`
induced by `Nat.boustrophedonPair` and `Nat.boustrophedonUnpair`. -/
def bivariateDegreeLeBoustrophedonEquiv (l : ℕ) :
    MultiIndex.DegreeLeIndex 2 l ≃ Fin ((l + 2).choose 2) where
  toFun α :=
    ⟨Nat.boustrophedonPair (α.1 0, α.1 1),
      (boustrophedonPair_lt_choose_iff_degree_le α.1 l).mpr
        (MultiIndex.mem_degreeLeFinset_iff.mp α.2)⟩
  invFun k :=
    ⟨![(Nat.boustrophedonUnpair k.1).1, (Nat.boustrophedonUnpair k.1).2], by
      rw [MultiIndex.mem_degreeLeFinset_iff, degree_boustrophedonUnpair_multiIndex,
        cantorDiag_le_iff_lt_choose_add_two]
      exact k.isLt⟩
  left_inv α := by
    ext i
    fin_cases i <;> simp
  right_inv k := by
    apply Fin.ext
    exact Nat.boustrophedonPair_boustrophedonUnpair k.1

/-- Forward evaluation of `bivariateDegreeLeBoustrophedonEquiv`. -/
@[simp, grind =]
theorem bivariateDegreeLeBoustrophedonEquiv_apply (l : ℕ) (α : MultiIndex.DegreeLeIndex 2 l) :
    (bivariateDegreeLeBoustrophedonEquiv l α).val = Nat.boustrophedonPair (α.1 0, α.1 1) := by
  rfl

/-- Inverse evaluation of `bivariateDegreeLeBoustrophedonEquiv`. -/
@[simp, grind =]
theorem bivariateDegreeLeBoustrophedonEquiv_symm_apply (l : ℕ) (k : Fin ((l + 2).choose 2)) :
    ((bivariateDegreeLeBoustrophedonEquiv l).symm k : MultiIndex 2) =
      ![(Nat.boustrophedonUnpair k.1).1, (Nat.boustrophedonUnpair k.1).2] := by
  rfl

end BivariateShellBijection

/-! ### Section 4: Alternating parity reversal, shell arrays, and Chebyshev continuity -/

section ParityReversalAndBoustroArrays

/-- On an even degree shell `d % 2 = 0`, `Nat.boustrophedonPair` equals the cumulative offset
`gradedJetOffset 2 d` plus the within-stratum colex rank `MultiIndex.colexEqRank`. -/
theorem boustrophedonPair_even_eq_offset_add_colexRank {d : ℕ} (hd : d % 2 = 0)
    (α : MultiIndex.DegreeEqIndex 2 d) :
    Nat.boustrophedonPair (α.1 0, α.1 1) =
      gradedJetOffset 2 d + (MultiIndex.colexEqRank α).val := by
  have hdeg : α.1 0 + α.1 1 = d := by
    simpa [MultiIndex.degree_def, Fin.sum_univ_two] using
      MultiIndex.mem_degreeEqFinset_iff.mp α.2
  rw [Nat.boustrophedonPair_def, hdeg, gradedJetOffset_two, val_colexEqRank_bivariate]
  simp only [hd, ↓reduceIte]

/-- On an odd degree shell `d % 2 = 1`, `Nat.boustrophedonPair` equals `gradedJetOffset 2 d` plus
the reversed within-stratum colex rank `d - (MultiIndex.colexEqRank α).val`. -/
theorem boustrophedonPair_odd_eq_offset_add_revColexRank {d : ℕ} (hd : d % 2 = 1)
    (α : MultiIndex.DegreeEqIndex 2 d) :
    Nat.boustrophedonPair (α.1 0, α.1 1) =
      gradedJetOffset 2 d + (d - (MultiIndex.colexEqRank α).val) := by
  have hdeg : α.1 0 + α.1 1 = d := by
    simpa [MultiIndex.degree_def, Fin.sum_univ_two] using
      MultiIndex.mem_degreeEqFinset_iff.mp α.2
  have hne : d % 2 ≠ 0 := by omega
  rw [Nat.boustrophedonPair_def, hdeg, gradedJetOffset_two, val_colexEqRank_bivariate]
  simp only [hne, ↓reduceIte]
  have h0 : α.1 0 = d - α.1 1 := by omega
  rw [h0]

/-- On an even degree shell `d % 2 = 0`, `Nat.boustrophedonPair` strictly preserves colex order. -/
theorem boustrophedonPair_even_lt_iff_colex {d : ℕ} (hd : d % 2 = 0)
    {α β : MultiIndex.DegreeEqIndex 2 d} :
    Nat.boustrophedonPair (α.1 0, α.1 1) < Nat.boustrophedonPair (β.1 0, β.1 1) ↔
      toColex α.1 < toColex β.1 := by
  rw [boustrophedonPair_even_eq_offset_add_colexRank hd,
    boustrophedonPair_even_eq_offset_add_colexRank hd,
    Nat.add_lt_add_iff_left, ← Fin.lt_def, MultiIndex.colexEqRank_lt_iff]

/-- On an odd degree shell `d % 2 = 1`, `Nat.boustrophedonPair` strictly reverses colex order. -/
theorem boustrophedonPair_odd_lt_iff_colex_rev {d : ℕ} (hd : d % 2 = 1)
    {α β : MultiIndex.DegreeEqIndex 2 d} :
    Nat.boustrophedonPair (α.1 0, α.1 1) < Nat.boustrophedonPair (β.1 0, β.1 1) ↔
      toColex β.1 < toColex α.1 := by
  have hαle : (MultiIndex.colexEqRank α).val ≤ d := by
    rw [val_colexEqRank_bivariate]
    have hdeg : α.1 0 + α.1 1 = d := by
      simpa [MultiIndex.degree_def, Fin.sum_univ_two] using
        MultiIndex.mem_degreeEqFinset_iff.mp α.2
    omega
  have hβle : (MultiIndex.colexEqRank β).val ≤ d := by
    rw [val_colexEqRank_bivariate]
    have hdeg : β.1 0 + β.1 1 = d := by
      simpa [MultiIndex.degree_def, Fin.sum_univ_two] using
        MultiIndex.mem_degreeEqFinset_iff.mp β.2
    omega
  rw [boustrophedonPair_odd_eq_offset_add_revColexRank hd,
    boustrophedonPair_odd_eq_offset_add_revColexRank hd,
    Nat.add_lt_add_iff_left, ← MultiIndex.colexEqRank_lt_iff, Fin.lt_def]
  omega

/-- On any even-degree element `α : MultiIndex.DegreeLeIndex 2 l`, `Nat.boustrophedonPair` agrees
exactly with the global graded colex rank `MultiIndex.gradedDegreeLeRank α`. -/
theorem boustrophedonPair_gradedRank_even_eq {l : ℕ} (α : MultiIndex.DegreeLeIndex 2 l)
    (hd : α.1.degree % 2 = 0) :
    Nat.boustrophedonPair (α.1 0, α.1 1) = (MultiIndex.gradedDegreeLeRank α).val := by
  let α' : MultiIndex.DegreeEqIndex 2 α.1.degree := ⟨α.1, MultiIndex.mem_degreeEqFinset_iff.mpr rfl⟩
  rw [val_gradedDegreeLeRank_eq_gradedJetOffset_add]
  exact boustrophedonPair_even_eq_offset_add_colexRank hd α'

/-- On any odd-degree element `α : MultiIndex.DegreeLeIndex 2 l`, the sum of
`Nat.boustrophedonPair` and `MultiIndex.gradedDegreeLeRank α` equals
`2 * gradedJetOffset 2 α.1.degree + α.1.degree`. -/
theorem boustrophedonPair_gradedRank_odd_add {l : ℕ} (α : MultiIndex.DegreeLeIndex 2 l)
    (hd : α.1.degree % 2 = 1) :
    Nat.boustrophedonPair (α.1 0, α.1 1) + (MultiIndex.gradedDegreeLeRank α).val =
      2 * gradedJetOffset 2 α.1.degree + α.1.degree := by
  let α' : MultiIndex.DegreeEqIndex 2 α.1.degree := ⟨α.1, MultiIndex.mem_degreeEqFinset_iff.mpr rfl⟩
  have h1 : Nat.boustrophedonPair (α.1 0, α.1 1) =
      gradedJetOffset 2 α.1.degree + (α.1.degree - (MultiIndex.colexEqRank α').val) :=
    boustrophedonPair_odd_eq_offset_add_revColexRank hd α'
  have h2 : (MultiIndex.gradedDegreeLeRank α).val =
      gradedJetOffset 2 α.1.degree + (MultiIndex.colexEqRank α').val :=
    val_gradedDegreeLeRank_eq_gradedJetOffset_add α
  have hle : (MultiIndex.colexEqRank α').val ≤ α.1.degree := by
    have hval : (MultiIndex.colexEqRank α').val = α.1 1 := val_colexEqRank_bivariate α'
    have hdeg : α.1 0 + α.1 1 = α.1.degree := by
      rw [MultiIndex.degree_def, Fin.sum_univ_two]
    omega
  omega

/-- Concrete `Array` listing the `d + 1` elements of `MultiIndex.DegreeEqIndex 2 d` in
boustrophedon triangular-interval order. -/
noncomputable def boustrophedonShellArray (d : ℕ) : Array (MultiIndex.DegreeEqIndex 2 d) :=
  Array.ofFn fun i : Fin (d + 1) ↦
    (bivariateDegreeEqBoustrophedonShellEquiv d).symm
      ⟨(d + 1).choose 2 + i.1, by
        rw [Finset.mem_Ico]
        have htri : (d + 2).choose 2 = (d + 1).choose 2 + (d + 1) := by
          rw [show d + 2 = (d + 1) + 1 by omega, Nat.choose_succ_succ (d + 1) 1,
            Nat.choose_one_right, add_comm]
        exact ⟨Nat.le_add_right _ _, htri ▸ Nat.add_lt_add_left i.isLt _⟩⟩

/-- Defining formula for `boustrophedonShellArray`. -/
theorem boustrophedonShellArray_def (d : ℕ) :
    boustrophedonShellArray d = Array.ofFn fun i : Fin (d + 1) ↦
      (bivariateDegreeEqBoustrophedonShellEquiv d).symm
        ⟨(d + 1).choose 2 + i.1, by
          rw [Finset.mem_Ico]
          have htri : (d + 2).choose 2 = (d + 1).choose 2 + (d + 1) := by
            rw [show d + 2 = (d + 1) + 1 by omega, Nat.choose_succ_succ (d + 1) 1,
              Nat.choose_one_right, add_comm]
          exact ⟨Nat.le_add_right _ _, htri ▸ Nat.add_lt_add_left i.isLt _⟩⟩ := by
  rfl

/-- Length of `boustrophedonShellArray d` is `d + 1`. -/
@[simp, grind =]
theorem size_boustrophedonShellArray (d : ℕ) : (boustrophedonShellArray d).size = d + 1 := by
  rw [boustrophedonShellArray_def, Array.size_ofFn]

/-- Element lookup in `boustrophedonShellArray d`. -/
@[simp, grind =]
theorem getElem_boustrophedonShellArray (d i : ℕ) (hi : i < (boustrophedonShellArray d).size) :
    ((boustrophedonShellArray d)[i]'hi).1 =
      ![(Nat.boustrophedonUnpair ((d + 1).choose 2 + i)).1,
        (Nat.boustrophedonUnpair ((d + 1).choose 2 + i)).2] := by
  simp [boustrophedonShellArray_def]

/-- Even-degree array identity: for `d % 2 = 0`, `boustrophedonShellArray d` equals
`colexEqSimplexArray 2 d`. -/
theorem boustrophedonShellArray_even_eq_colexEqSimplexArray {d : ℕ} (hd : d % 2 = 0) :
    boustrophedonShellArray d = colexEqSimplexArray 2 d := by
  refine Array.ext ?_ ?_
  · rw [size_boustrophedonShellArray, colexEqSimplex_degreeEqIndex_card_simp,
      choose_two_add_sub_one_eq]
  · intro i hi1 hi2
    have hi : i ≤ d := by
      rw [size_boustrophedonShellArray] at hi1
      omega
    apply Subtype.ext
    rw [getElem_boustrophedonShellArray, getElem_colexEqSimplexArray, coe_colexEqUnrank_bivariate]
    have hp : Nat.boustrophedonPair (d - i, i) = (d + 1).choose 2 + i := by
      rw [Nat.boustrophedonPair_def, show d - i + i = d by omega]
      simp [hd]
    rw [← hp, Nat.boustrophedonUnpair_boustrophedonPair]

/-- Odd-degree array identity: for `d % 2 = 1`, `boustrophedonShellArray d` equals
`(colexEqSimplexArray 2 d).reverse`. -/
theorem boustrophedonShellArray_odd_eq_reverse_colexEqSimplexArray {d : ℕ} (hd : d % 2 = 1) :
    boustrophedonShellArray d = (colexEqSimplexArray 2 d).reverse := by
  refine Array.ext ?_ ?_
  · rw [size_boustrophedonShellArray, Array.size_reverse,
      colexEqSimplex_degreeEqIndex_card_simp, choose_two_add_sub_one_eq]
  · intro i hi1 hi2
    have hi : i ≤ d := by
      rw [size_boustrophedonShellArray] at hi1
      omega
    have hsz : (colexEqSimplexArray 2 d).size = d + 1 := by
      rw [colexEqSimplex_degreeEqIndex_card_simp, choose_two_add_sub_one_eq]
    apply Subtype.ext
    rw [getElem_boustrophedonShellArray, Array.getElem_reverse, getElem_colexEqSimplexArray,
      coe_colexEqUnrank_bivariate]
    have hrev : (colexEqSimplexArray 2 d).size - 1 - i = d - i := by omega
    simp only [hrev]
    have hp : Nat.boustrophedonPair (i, d - i) = (d + 1).choose 2 + i := by
      rw [Nat.boustrophedonPair_def, show i + (d - i) = d by omega]
      simp [show d % 2 ≠ 0 by omega]
    rw [← hp, Nat.boustrophedonUnpair_boustrophedonPair]
    have hsub : d - (d - i) = i := by omega
    rw [hsub]

/-- Concrete `Array` listing all `Nat.choose (l + 2) 2` bivariate multi-indices of degree at
most `l` in serpentine boustrophedon order. -/
noncomputable def bivariateDegreeLeBoustroArray (l : ℕ) : Array (MultiIndex.DegreeLeIndex 2 l) :=
  Array.ofFn (bivariateDegreeLeBoustrophedonEquiv l).symm

/-- Defining formula for `bivariateDegreeLeBoustroArray`. -/
theorem bivariateDegreeLeBoustroArray_def (l : ℕ) :
    bivariateDegreeLeBoustroArray l =
      Array.ofFn (bivariateDegreeLeBoustrophedonEquiv l).symm := by
  rfl

/-- Length of `bivariateDegreeLeBoustroArray l` equals `Nat.choose (l + 2) 2`. -/
@[simp, grind =]
theorem size_bivariateDegreeLeBoustroArray (l : ℕ) :
    (bivariateDegreeLeBoustroArray l).size = (l + 2).choose 2 := by
  rw [bivariateDegreeLeBoustroArray_def, Array.size_ofFn]

/-- Element lookup in `bivariateDegreeLeBoustroArray l`. -/
@[simp, grind =]
theorem getElem_bivariateDegreeLeBoustroArray (l i : ℕ)
    (hi : i < (bivariateDegreeLeBoustroArray l).size) :
    ((bivariateDegreeLeBoustroArray l)[i]'hi).1 =
      ![(Nat.boustrophedonUnpair i).1, (Nat.boustrophedonUnpair i).2] := by
  simp [bivariateDegreeLeBoustroArray_def]

/-- Every consecutive pair in `bivariateDegreeLeBoustroArray l` takes a step of exact Chebyshev
(`ℓ^∞`) length `1`. -/
theorem bivariateDegreeLeBoustroArray_chebyshev_step {l i : ℕ}
    (hi : i + 1 < (bivariateDegreeLeBoustroArray l).size) :
    max (Int.natAbs (((bivariateDegreeLeBoustroArray l)[i + 1]'hi).1 0 -
          ((bivariateDegreeLeBoustroArray l)[i]'(Nat.lt_of_succ_lt hi)).1 0))
        (Int.natAbs (((bivariateDegreeLeBoustroArray l)[i + 1]'hi).1 1 -
          ((bivariateDegreeLeBoustroArray l)[i]'(Nat.lt_of_succ_lt hi)).1 1)) = 1 := by
  rw [getElem_bivariateDegreeLeBoustroArray, getElem_bivariateDegreeLeBoustroArray]
  exact Nat.boustrophedonUnpair_succ_chebyshev_eq_one i

end ParityReversalAndBoustroArrays

/-! ### Section 5: Concrete witnesses and parity-reversal separation -/

section ConcreteWitnesses

/-- Concrete even-shell witness (`d = 2`): `boustrophedonShellArray 2` and `colexEqSimplexArray 2 2`
agree identically on `[(2, 0), (1, 1), (0, 2)]` over the triangular interval `[3, 6)`. -/
private theorem bivariate_evenShell_two_witness :
    boustrophedonShellArray 2 = colexEqSimplexArray 2 2 ∧
      (boustrophedonShellArray 2).map Subtype.val =
        #[((![2, 0] : MultiIndex 2)), ![1, 1], ![0, 2]] ∧
      (boustrophedonShellArray 2).map (fun α ↦ Nat.boustrophedonPair (α.1 0, α.1 1)) =
        #[3, 4, 5] := by
  have heq : boustrophedonShellArray 2 = colexEqSimplexArray 2 2 :=
    boustrophedonShellArray_even_eq_colexEqSimplexArray (by decide)
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    refine Array.ext (by simp) fun i hi1 hi2 ↦ ?_
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi1; omega
    rcases hi with rfl | rfl | rfl <;>
      simp [coe_colexEqUnrank_bivariate]
  · rw [heq]
    refine Array.ext (by simp) fun i hi1 hi2 ↦ ?_
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi1; omega
    rcases hi with rfl | rfl | rfl <;>
      simp [coe_colexEqUnrank_bivariate, Nat.boustrophedonPair_def]

/-- Concrete odd-shell separation witness (`d = 3`): `boustrophedonShellArray 3` reverses
`colexEqSimplexArray 2 3`, mapping `(0, 3), (1, 2), (2, 1), (3, 0)` onto `[6, 10)` while colex
orders `(3, 0) < (2, 1) < (1, 2) < (0, 3)`. -/
private theorem bivariate_oddShell_three_separation_witness :
    boustrophedonShellArray 3 = (colexEqSimplexArray 2 3).reverse ∧
      (boustrophedonShellArray 3).map Subtype.val =
        #[((![0, 3] : MultiIndex 2)), ![1, 2], ![2, 1], ![3, 0]] ∧
      Nat.boustrophedonPair (0, 3) < Nat.boustrophedonPair (3, 0) ∧
      toColex (![3, 0] : MultiIndex 2) < toColex (![0, 3] : MultiIndex 2) := by
  have hrev : boustrophedonShellArray 3 = (colexEqSimplexArray 2 3).reverse :=
    boustrophedonShellArray_odd_eq_reverse_colexEqSimplexArray (by decide)
  refine ⟨hrev, ?_, by decide, MultiIndex.colexLtBool_eq_true_iff.mp rfl⟩
  rw [hrev]
  refine Array.ext (by simp) fun i hi1 hi2 ↦ ?_
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi1; omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp [Array.getElem_reverse, coe_colexEqUnrank_bivariate]

end ConcreteWitnesses

end PaperLib.Data.MultiIndexTaylorSiloInterop
