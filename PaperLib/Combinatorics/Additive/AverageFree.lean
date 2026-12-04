module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Average-Free Integer Sets, Iterated Sumsets, and Translation Separation

This module develops the foundational theory of $D$-average-free integer sets, extremal
cardinalities in $\{1, \dots, N\}$, iterated finite sumsets, translation interval separation,
pure-multiple uniqueness, and concrete separating witnesses:

1. **$D$-average-free integer sets (`Set.IsAverageFree`)**:
   a subset `S : Set ℤ` is $D$-average-free (`Set.IsAverageFree D S`) when for every order
   `2 ≤ j ≤ D` and every `a ∈ S`, no `j`-tuple `f : Fin j → ℤ` in `S` with sum `j * a` can be
   nonconstant. We establish unfolding and logical characterizations (`Set.isAverageFree_def`,
   `Set.isAverageFree_iff`, `Set.not_isAverageFree_iff`), base cases (`Set.isAverageFree_zero`,
   `Set.isAverageFree_one`, `Set.isAverageFree_empty`, `Set.isAverageFree_singleton`), closure
   under subsets, degree monotonicity, and integer translation (`Set.IsAverageFree.subset`,
   `Set.IsAverageFree.mono_degree`, `Set.IsAverageFree.translate`,
   `Set.isAverageFree_translate_iff`), and equivalence with three-term arithmetic progression
   freeness at `D = 2` (`Set.isAverageFree_two_iff_threeAPFree`).
2. **Extremal cardinalities in `{1, ..., N}` (`Finset.maxAverageFreeCard`)**:
   the maximum cardinality `Finset.maxAverageFreeCard D N` of a $D$-average-free subset of
   `{1, ..., N}`, together with upper bounds (`Finset.card_le_maxAverageFreeCard`,
   `Finset.maxAverageFreeCard_le`, `Finset.maxAverageFreeCard_zero`), attainment
   (`Finset.exists_isAverageFree_card_eq_maxAverageFreeCard`), and monotonicity in both parameters.
3. **Iterated finite sumsets (`Finset.sumsetIter`)**:
   recursive `j`-fold pointwise sumsets `Finset.sumsetIter j S` on `Finset ℤ` with base and step
   equations (`Finset.sumsetIter_zero`, `Finset.sumsetIter_one`, `Finset.sumsetIter_succ`),
   tuple-sum characterization (`Finset.mem_sumsetIter_iff`), translation equivariance and
   cardinality invariance (`Finset.sumsetIter_translate`, `Finset.card_sumsetIter_translate`),
   singleton evaluation, sumset additivity, and power bounds.
4. **Translation interval separation and pure-multiple uniqueness**:
   shifting `S ⊆ {1, ..., N}` by `(D - 1) * N` produces `A = S.image (· + (D - 1) * N)` inside
   `[(D - 1) * N + 1, D * N]` (`Finset.mem_translate_Icc_of_mem_Icc`), placing `sumsetIter j A`
   inside `[j * ((D - 1) * N + 1), j * (D * N)]` (`Finset.mem_sumsetIter_translate_Icc`). For
   `2 ≤ D` and `1 ≤ N`, these intervals strictly separate (`Finset.lt_of_mem_sumsetIter_translate`),
   making `{sumsetIter j A | 1 ≤ j ≤ D}` pairwise disjoint
   (`Finset.pairwiseDisjoint_sumsetIter_translate`), forcing pure-multiple uniqueness
   (`Finset.eq_of_sum_mem_sumsetIter_translate`), and yielding `∑ j ∈ Icc 1 D, #(sumsetIter j S) ≤
   D * (D * N)` (`Finset.sum_card_sumsetIter_le`).
5. **Concrete witnesses**:
   every two-element set `{x, y}` is $D$-average-free for every `D` (`Set.isAverageFree_pair`,
   in particular `{1, 2}` via `Set.isAverageFree_pair_one_two`), while `{1, 2, 4}` is
   `2`-average-free (`Set.isAverageFree_two_one_two_four`) yet fails `3`-average-freeness via
   `1 + 1 + 4 = 3 * 2` (`Set.not_isAverageFree_three_one_two_four`).

## Main declarations

* `Set.IsAverageFree`, `Set.isAverageFree_def`, `Set.isAverageFree_iff`,
  `Set.not_isAverageFree_iff`, `Set.isAverageFree_zero`, `Set.isAverageFree_one`,
  `Set.isAverageFree_empty`, `Set.isAverageFree_singleton`, `Set.IsAverageFree.subset`,
  `Set.IsAverageFree.mono_degree`, `Set.IsAverageFree.translate`,
  `Set.isAverageFree_translate_iff`, `Set.isAverageFree_two_iff_threeAPFree`:
  $D$-average-free integer sets, basic closure properties, and $D = 2$ equivalence with
  three-term arithmetic progression freeness.
* `Finset.maxAverageFreeCard`, `Finset.maxAverageFreeCard_def`, `Finset.card_le_maxAverageFreeCard`,
  `Finset.exists_isAverageFree_card_eq_maxAverageFreeCard`, `Finset.maxAverageFreeCard_le`,
  `Finset.maxAverageFreeCard_zero`, `Finset.maxAverageFreeCard_mono_degree`,
  `Finset.maxAverageFreeCard_mono_bound`: extremal $D$-average-free set cardinality in
  `{1, ..., N}`.
* `Finset.sumsetIter`, `Finset.sumsetIter_zero`, `Finset.sumsetIter_one`, `Finset.sumsetIter_succ`,
  `Finset.mem_sumsetIter_iff`, `Finset.sumsetIter_translate`, `Finset.card_sumsetIter_translate`,
  `Finset.card_sumsetIter_preimage_add`, `Finset.sumsetIter_singleton`, `Finset.sumsetIter_add`,
  `Finset.card_sumsetIter_le`: iterated finite integer sumsets and their translation invariants.
* `Finset.mem_translate_Icc_of_mem_Icc`, `Finset.mem_sumsetIter_translate_Icc`,
  `Finset.lt_of_mem_sumsetIter_translate`, `Finset.pairwiseDisjoint_sumsetIter_translate`,
  `Finset.eq_of_sum_mem_sumsetIter_translate`, `Finset.sum_card_sumsetIter_le`:
  translation interval separation, pairwise disjointness of iterated sumsets, pure-multiple
  uniqueness, and the quadratic sumset cardinality bound.
* `Set.isAverageFree_pair_one_two`, `Set.isAverageFree_two_one_two_four`,
  `Set.not_isAverageFree_three_one_two_four`, `Finset.two_le_maxAverageFreeCard`,
  `Finset.three_le_maxAverageFreeCard_two`: concrete positive and negative witnesses.
-/

@[expose] public section

namespace Set

section AverageFree

/-- A set `S : Set ℤ` is `D`-average-free (`Set.IsAverageFree D S`) if for every order `j` with
`2 ≤ j ≤ D` and every `a ∈ S`, any `j`-tuple `f : Fin j → ℤ` of elements of `S` summing to
`(j : ℤ) * a` must be constantly equal to `a`. -/
def IsAverageFree (D : ℕ) (S : Set ℤ) : Prop :=
  ∀ j : ℕ, 2 ≤ j → j ≤ D → ∀ a ∈ S, ∀ f : Fin j → ℤ,
    (∀ i, f i ∈ S) → (∑ i, f i = (j : ℤ) * a) → ∀ i, f i = a

/-- Definitional equality unfolding `Set.IsAverageFree`. -/
theorem isAverageFree_def (D : ℕ) (S : Set ℤ) :
    IsAverageFree D S =
      (∀ j : ℕ, 2 ≤ j → j ≤ D → ∀ a ∈ S, ∀ f : Fin j → ℤ,
        (∀ i, f i ∈ S) → (∑ i, f i = (j : ℤ) * a) → ∀ i, f i = a) :=
  rfl

/-- Logical characterization of `Set.IsAverageFree`. -/
@[grind =]
theorem isAverageFree_iff {D : ℕ} {S : Set ℤ} :
    IsAverageFree D S ↔
      ∀ j : ℕ, 2 ≤ j → j ≤ D → ∀ a ∈ S, ∀ f : Fin j → ℤ,
        (∀ i, f i ∈ S) → (∑ i, f i = (j : ℤ) * a) → ∀ i, f i = a :=
  Iff.rfl

/-- A set `S : Set ℤ` fails to be `D`-average-free if and only if some `a ∈ S` is the arithmetic
mean of a nonconstant `j`-tuple of elements of `S` for some `2 ≤ j ≤ D`. -/
theorem not_isAverageFree_iff {D : ℕ} {S : Set ℤ} :
    ¬ IsAverageFree D S ↔
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ D ∧ ∃ a ∈ S, ∃ f : Fin j → ℤ,
        (∀ i, f i ∈ S) ∧ (∑ i, f i = (j : ℤ) * a) ∧ ∃ i, f i ≠ a := by
  simp only [isAverageFree_iff]
  push Not
  rfl

/-- Every set of integers is vacuously `0`-average-free. -/
@[simp]
theorem isAverageFree_zero (S : Set ℤ) : IsAverageFree 0 S :=
  fun _ hj2 hj0 ↦ absurd (hj2.trans hj0) (by decide)

/-- Every set of integers is vacuously `1`-average-free. -/
@[simp]
theorem isAverageFree_one (S : Set ℤ) : IsAverageFree 1 S :=
  fun _ hj2 hj1 ↦ absurd (hj2.trans hj1) (by decide)

/-- The empty set of integers is `D`-average-free for every `D`. -/
@[simp]
theorem isAverageFree_empty (D : ℕ) : IsAverageFree D (∅ : Set ℤ) :=
  fun _ _ _ _ ha ↦ False.elim ha

/-- Every singleton `{x} : Set ℤ` is `D`-average-free for every `D`. -/
@[simp]
theorem isAverageFree_singleton (D : ℕ) (x : ℤ) : IsAverageFree D ({x} : Set ℤ) := by
  intro j _ _ a ha f hf _ i
  rw [Set.mem_singleton_iff] at ha
  rw [ha]
  exact Set.mem_singleton_iff.mp (hf i)

/-- Every subset of a `D`-average-free set is `D`-average-free. -/
theorem IsAverageFree.subset {D : ℕ} {S T : Set ℤ}
    (hS : IsAverageFree D S) (hTS : T ⊆ S) : IsAverageFree D T :=
  fun j hj2 hjD a ha f hf hsum i ↦
    hS j hj2 hjD a (hTS ha) f (fun k ↦ hTS (hf k)) hsum i

/-- If `D₁ ≤ D₂`, every `D₂`-average-free set is `D₁`-average-free. -/
theorem IsAverageFree.mono_degree {D₁ D₂ : ℕ} {S : Set ℤ}
    (hS : IsAverageFree D₂ S) (hD : D₁ ≤ D₂) : IsAverageFree D₁ S :=
  fun j hj2 hjD₁ ↦ hS j hj2 (hjD₁.trans hD)

/-- Integer translation preserves `D`-average-freeness. -/
theorem IsAverageFree.translate {D : ℕ} {S : Set ℤ}
    (hS : IsAverageFree D S) (c : ℤ) : IsAverageFree D (S.image (· + c)) := by
  intro j hj2 hjD a ha f hf hsum i
  rcases ha with ⟨a₀, ha₀, rfl⟩
  choose g hg_mem hg_eq using hf
  have hsum_g : ∑ k, g k = (j : ℤ) * a₀ := by
    have h1 : ∑ k, (g k + c) = (∑ k, g k) + (j : ℤ) * c := by
      simp [Finset.sum_add_distrib]
    have h2 : ∑ k, f k = ∑ k, (g k + c) := Finset.sum_congr rfl fun k _ ↦ (hg_eq k).symm
    linarith
  have hga := hS j hj2 hjD a₀ ha₀ g hg_mem hsum_g i
  rw [← hg_eq i, hga]

/-- A set `S : Set ℤ` is `D`-average-free after translation by `c` if and only if `S` is
`D`-average-free. -/
@[grind =]
theorem isAverageFree_translate_iff {D : ℕ} {S : Set ℤ} (c : ℤ) :
    IsAverageFree D (S.image (· + c)) ↔ IsAverageFree D S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.translate c⟩
  have hsub : S ⊆ (S.image (· + c)).image (· + -c) := fun x hx ↦
    ⟨x + c, ⟨x, hx, rfl⟩, add_neg_cancel_right x c⟩
  exact (h.translate (-c)).subset hsub

/-- A set `S : Set ℤ` is `2`-average-free if and only if it contains no nontrivial three-term
arithmetic progression `a + c = 2 * b`. -/
@[grind =]
theorem isAverageFree_two_iff_threeAPFree (S : Set ℤ) :
    S.IsAverageFree 2 ↔
      ∀ a b c : ℤ, a ∈ S → b ∈ S → c ∈ S → a + c = 2 * b → a = b ∧ c = b := by
  refine ⟨fun hS a b c ha hb hc hac ↦ ?_, fun h3 j hj2 hjD b hb f hf hsum i ↦ ?_⟩
  · let f : Fin 2 → ℤ := ![a, c]
    have hf : ∀ i : Fin 2, f i ∈ S := Fin.forall_fin_two.mpr ⟨ha, hc⟩
    have hsum : ∑ i : Fin 2, f i = (2 : ℤ) * b := by
      rw [Fin.sum_univ_two]
      exact hac
    have hconst := hS 2 le_rfl le_rfl b hb f hf hsum
    exact ⟨hconst 0, hconst 1⟩
  · obtain rfl : j = 2 := by omega
    rw [Fin.sum_univ_two] at hsum
    obtain ⟨h0, h1⟩ := h3 (f 0) b (f 1) (hf 0) hb (hf 1) (by simpa using hsum)
    fin_cases i
    · exact h0
    · exact h1

end AverageFree

end Set

namespace Finset

section MaxAverageFreeCard

/-- The maximum cardinality of a `D`-average-free subset `S ⊆ {1, ..., N}` of integers. -/
noncomputable def maxAverageFreeCard (D N : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ S : Finset ℤ,
    (∀ x ∈ S, 1 ≤ x ∧ x ≤ (N : ℤ)) ∧ Set.IsAverageFree D (S : Set ℤ) ∧ S.card = k }

/-- Definitional equality unfolding `Finset.maxAverageFreeCard`. -/
theorem maxAverageFreeCard_def (D N : ℕ) :
    maxAverageFreeCard D N =
      sSup { k : ℕ | ∃ S : Finset ℤ,
        (∀ x ∈ S, 1 ≤ x ∧ x ≤ (N : ℤ)) ∧ Set.IsAverageFree D (S : Set ℤ) ∧ S.card = k } :=
  rfl

private theorem card_le_of_subset_Icc_one {N : ℕ} {S : Finset ℤ}
    (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ (N : ℤ)) : S.card ≤ N := by
  have hsub : S ⊆ Finset.Icc (1 : ℤ) (N : ℤ) := fun x hx ↦ Finset.mem_Icc.mpr (hS x hx)
  have hcard : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by
    rw [Int.card_Icc]
    omega
  exact (Finset.card_le_card hsub).trans_eq hcard

private theorem bddAbove_averageFreeCard (D N : ℕ) :
    BddAbove { k : ℕ | ∃ S : Finset ℤ,
      (∀ x ∈ S, 1 ≤ x ∧ x ≤ (N : ℤ)) ∧ Set.IsAverageFree D (S : Set ℤ) ∧ S.card = k } := by
  refine ⟨N, ?_⟩
  rintro k ⟨S, hS, _, rfl⟩
  exact card_le_of_subset_Icc_one hS

/-- Any `D`-average-free finite subset `S ⊆ {1, ..., N}` has cardinality at most
`Finset.maxAverageFreeCard D N`. -/
theorem card_le_maxAverageFreeCard {D N : ℕ} {S : Finset ℤ}
    (hS_bound : ∀ x ∈ S, 1 ≤ x ∧ x ≤ (N : ℤ))
    (hS_free : Set.IsAverageFree D (S : Set ℤ)) :
    S.card ≤ maxAverageFreeCard D N :=
  le_csSup (bddAbove_averageFreeCard D N) ⟨S, hS_bound, hS_free, rfl⟩

/-- There exists a `D`-average-free finite subset `S ⊆ {1, ..., N}` attaining
`Finset.maxAverageFreeCard D N`. -/
theorem exists_isAverageFree_card_eq_maxAverageFreeCard (D N : ℕ) :
    ∃ S : Finset ℤ, (∀ x ∈ S, 1 ≤ x ∧ x ≤ (N : ℤ)) ∧
      Set.IsAverageFree D (S : Set ℤ) ∧ S.card = maxAverageFreeCard D N := by
  have hne : { k : ℕ | ∃ S : Finset ℤ,
      (∀ x ∈ S, 1 ≤ x ∧ x ≤ (N : ℤ)) ∧ Set.IsAverageFree D (S : Set ℤ) ∧ S.card = k }.Nonempty :=
    ⟨0, ∅, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx), by simp, Finset.card_empty⟩
  exact Nat.sSup_mem hne (bddAbove_averageFreeCard D N)

/-- Every `D`-average-free subset of `{1, ..., N}` has cardinality at most `N`. -/
theorem maxAverageFreeCard_le (D N : ℕ) : maxAverageFreeCard D N ≤ N := by
  obtain ⟨S, hS_bound, _, hcard⟩ := exists_isAverageFree_card_eq_maxAverageFreeCard D N
  rw [← hcard]
  exact card_le_of_subset_Icc_one hS_bound

/-- On the empty interval `N = 0`, `Finset.maxAverageFreeCard D 0 = 0`. -/
@[simp, grind =]
theorem maxAverageFreeCard_zero (D : ℕ) : maxAverageFreeCard D 0 = 0 :=
  Nat.eq_zero_of_le_zero (maxAverageFreeCard_le D 0)

/-- Enlarging the degree parameter `D` cannot increase `Finset.maxAverageFreeCard`. -/
theorem maxAverageFreeCard_mono_degree {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) (N : ℕ) :
    maxAverageFreeCard D₂ N ≤ maxAverageFreeCard D₁ N := by
  obtain ⟨S, hS_bound, hS_free, hcard⟩ := exists_isAverageFree_card_eq_maxAverageFreeCard D₂ N
  rw [← hcard]
  exact card_le_maxAverageFreeCard hS_bound (hS_free.mono_degree hD)

/-- Enlarging the ambient interval `{1, ..., N}` cannot decrease `Finset.maxAverageFreeCard`. -/
theorem maxAverageFreeCard_mono_bound (D : ℕ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    maxAverageFreeCard D N₁ ≤ maxAverageFreeCard D N₂ := by
  obtain ⟨S, hS_bound, hS_free, hcard⟩ := exists_isAverageFree_card_eq_maxAverageFreeCard D N₁
  rw [← hcard]
  refine card_le_maxAverageFreeCard (fun x hx ↦ ?_) hS_free
  exact ⟨(hS_bound x hx).1, (hS_bound x hx).2.trans (Int.ofNat_le.mpr hN)⟩

end MaxAverageFreeCard

section SumsetIter

open Pointwise in
/-- The `j`-fold iterated pointwise sumset `S + ⋯ + S` (`j` summands) of a finite set
`S : Finset ℤ`, with `sumsetIter 0 S = {0}`. -/
def sumsetIter (j : ℕ) (S : Finset ℤ) : Finset ℤ :=
  match j with
  | 0 => {0}
  | k + 1 => sumsetIter k S + S

/-- Base case `j = 0`: `Finset.sumsetIter 0 S = {0}`. -/
@[simp, grind =]
theorem sumsetIter_zero (S : Finset ℤ) : sumsetIter 0 S = {0} :=
  rfl

/-- Base case `j = 1`: `Finset.sumsetIter 1 S = S`. -/
@[simp, grind =]
theorem sumsetIter_one (S : Finset ℤ) : sumsetIter 1 S = S := by
  open Pointwise in
  rw [sumsetIter, sumsetIter_zero, Finset.singleton_zero, zero_add]

open Pointwise in
/-- Recursive step for the `j`-fold iterated sumset:
`Finset.sumsetIter (j + 1) S = Finset.sumsetIter j S + S`. -/
theorem sumsetIter_succ (j : ℕ) (S : Finset ℤ) :
    sumsetIter (j + 1) S = sumsetIter j S + S :=
  rfl

/-- An integer `x` lies in `Finset.sumsetIter j S` if and only if `x` is the sum of some
`j`-tuple of elements of `S`. -/
@[grind =]
theorem mem_sumsetIter_iff {j : ℕ} {S : Finset ℤ} {x : ℤ} :
    x ∈ sumsetIter j S ↔ ∃ f : Fin j → ℤ, (∀ i, f i ∈ S) ∧ ∑ i, f i = x := by
  induction j generalizing x with
  | zero =>
    rw [sumsetIter_zero, Finset.mem_singleton]
    refine ⟨fun hx ↦ ⟨Fin.elim0, fun i ↦ i.elim0, by simp [hx]⟩, ?_⟩
    rintro ⟨f, _, hsum⟩
    simpa using hsum.symm
  | succ k ih =>
    open Pointwise in
    rw [sumsetIter_succ, Finset.mem_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨g, hg, rfl⟩ := ih.mp hy
      refine ⟨Fin.snoc g z, fun i ↦ ?_, ?_⟩
      · induction i using Fin.lastCases with
        | last => simpa using hz
        | cast j => simpa using hg j
      · rw [Fin.sum_univ_castSucc]
        simp
    · rintro ⟨f, hf, rfl⟩
      refine ⟨∑ i : Fin k, f i.castSucc, ih.mpr ⟨fun i ↦ f i.castSucc, fun i ↦ hf _, rfl⟩,
        f (Fin.last k), hf _, ?_⟩
      rw [Fin.sum_univ_castSucc]

/-- Translating `S` by `c : ℤ` translates its `j`-fold iterated sumset by `(j : ℤ) * c`. -/
theorem sumsetIter_translate (j : ℕ) (S : Finset ℤ) (c : ℤ) :
    sumsetIter j (S.image (· + c)) = (sumsetIter j S).image (· + (j : ℤ) * c) := by
  ext x
  rw [mem_sumsetIter_iff, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, rfl⟩
    choose g hg_mem hg_eq using fun i ↦ Finset.mem_image.mp (hf i)
    refine ⟨∑ i, g i, mem_sumsetIter_iff.mpr ⟨g, hg_mem, rfl⟩, ?_⟩
    have hsum : ∑ i, f i = ∑ i, (g i + c) := Finset.sum_congr rfl fun i _ ↦ (hg_eq i).symm
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨g, hg, rfl⟩ := mem_sumsetIter_iff.mp hy
    refine ⟨fun i ↦ g i + c, fun i ↦ Finset.mem_image_of_mem _ (hg i), ?_⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- The cardinality of the `j`-fold iterated sumset is invariant under integer translation. -/
@[grind =]
theorem card_sumsetIter_translate (j : ℕ) (S : Finset ℤ) (c : ℤ) :
    (sumsetIter j (S.image (· + c))).card = (sumsetIter j S).card := by
  rw [sumsetIter_translate, Finset.card_image_of_injective _ (add_left_injective _)]

/-- The cardinality of the `j`-fold iterated sumset is invariant under translation preimage. -/
@[simp, grind =]
theorem card_sumsetIter_preimage_add (j : ℕ) (S : Finset ℤ) (c : ℤ)
    (h : Set.InjOn (· + c) ((· + c) ⁻¹' (S : Set ℤ))) :
    (sumsetIter j (S.preimage (· + c) h)).card = (sumsetIter j S).card := by
  have himg : S.preimage (· + c) h = S.image (· + -c) := by
    rw [Finset.image_add_right, neg_neg]
  rw [himg, card_sumsetIter_translate]

/-- The `j`-fold iterated sumset of a singleton `{a}` is `{(j : ℤ) * a}`. -/
@[simp, grind =]
theorem sumsetIter_singleton (j : ℕ) (a : ℤ) :
    sumsetIter j ({a} : Finset ℤ) = {(j : ℤ) * a} := by
  ext x
  rw [mem_sumsetIter_iff, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, rfl⟩
    have hcongr : ∑ i : Fin j, f i = ∑ _ : Fin j, a :=
      Finset.sum_congr rfl fun i _ ↦ Finset.mem_singleton.mp (hf i)
    rw [hcongr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  · rintro rfl
    exact ⟨fun _ ↦ a, fun _ ↦ Finset.mem_singleton_self a, by simp⟩

open Pointwise in
/-- Iterated sumsets are additive in the iteration count:
`Finset.sumsetIter (j₁ + j₂) S = Finset.sumsetIter j₁ S + Finset.sumsetIter j₂ S`. -/
theorem sumsetIter_add (j₁ j₂ : ℕ) (S : Finset ℤ) :
    sumsetIter (j₁ + j₂) S = sumsetIter j₁ S + sumsetIter j₂ S := by
  induction j₂ with
  | zero =>
    rw [add_zero, sumsetIter_zero, Finset.singleton_zero, add_zero]
  | succ k ih =>
    rw [← add_assoc, sumsetIter_succ, ih, sumsetIter_succ, add_assoc]

/-- The `j`-fold iterated sumset of `S` has cardinality at most `S.card ^ j`. -/
theorem card_sumsetIter_le (j : ℕ) (S : Finset ℤ) :
    (sumsetIter j S).card ≤ S.card ^ j := by
  induction j with
  | zero =>
    simp
  | succ k ih =>
    open Pointwise in
    rw [sumsetIter_succ, pow_succ]
    exact Finset.card_add_le.trans (Nat.mul_le_mul_right S.card ih)

end SumsetIter

section TranslationSeparation

/-- Shifting a subset `S ⊆ {1, ..., N}` by `((D - 1 : ℕ) : ℤ) * N` for `2 ≤ D` places every
element in `Finset.Icc (((D - 1 : ℕ) : ℤ) * N + 1) ((D : ℤ) * N)`. -/
theorem mem_translate_Icc_of_mem_Icc {D N : ℕ} (hD : 2 ≤ D)
    {S : Finset ℤ} (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ (N : ℤ)) {y : ℤ}
    (hy : y ∈ S.image (· + ((D - 1 : ℕ) : ℤ) * N)) :
    y ∈ Finset.Icc (((D - 1 : ℕ) : ℤ) * N + 1) ((D : ℤ) * N) := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hx1, hxN⟩ := hS x hx
  have hD_cast : ((D - 1 : ℕ) : ℤ) = (D : ℤ) - 1 := by omega
  rw [Finset.mem_Icc]
  refine ⟨by linarith, ?_⟩
  rw [hD_cast]
  have hmul : ((D : ℤ) - 1) * N = (D : ℤ) * N - N := by ring
  linarith

/-- Every element of the `j`-fold iterated sumset of `S.image (· + ((D - 1 : ℕ) : ℤ) * N)`
lies in `Finset.Icc ((j : ℤ) * (((D - 1 : ℕ) : ℤ) * N + 1)) ((j : ℤ) * ((D : ℤ) * N))`. -/
theorem mem_sumsetIter_translate_Icc {D N : ℕ} (hD : 2 ≤ D)
    {S : Finset ℤ} (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ (N : ℤ)) {j : ℕ} {z : ℤ}
    (hz : z ∈ sumsetIter j (S.image (· + ((D - 1 : ℕ) : ℤ) * N))) :
    z ∈ Finset.Icc ((j : ℤ) * (((D - 1 : ℕ) : ℤ) * N + 1)) ((j : ℤ) * ((D : ℤ) * N)) := by
  obtain ⟨f, hf, rfl⟩ := mem_sumsetIter_iff.mp hz
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin j)),
      ((D - 1 : ℕ) : ℤ) * N + 1 ≤ f i ∧ f i ≤ (D : ℤ) * N := fun i _ ↦
    Finset.mem_Icc.mp (mem_translate_Icc_of_mem_Icc hD hS (hf i))
  rw [Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · have hlow := Finset.sum_le_sum fun i hi ↦ (hmem i hi).1
    simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using hlow
  · have hhigh := Finset.sum_le_sum fun i hi ↦ (hmem i hi).2
    simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using hhigh

/-- For `2 ≤ D`, `1 ≤ N`, and `j₁ < j₂ ≤ D`, every element of the `j₁`-fold iterated sumset of
`S.image (· + ((D - 1 : ℕ) : ℤ) * N)` is strictly less than every element of the `j₂`-fold
iterated sumset. -/
theorem lt_of_mem_sumsetIter_translate {D N : ℕ} (hD : 2 ≤ D) (hN : 1 ≤ N)
    {S : Finset ℤ} (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ (N : ℤ))
    {j₁ j₂ : ℕ} (hj : j₁ < j₂) (hj₂ : j₂ ≤ D) {z₁ z₂ : ℤ}
    (hz₁ : z₁ ∈ sumsetIter j₁ (S.image (· + ((D - 1 : ℕ) : ℤ) * N)))
    (hz₂ : z₂ ∈ sumsetIter j₂ (S.image (· + ((D - 1 : ℕ) : ℤ) * N))) :
    z₁ < z₂ := by
  have hz₁_le : z₁ ≤ (j₁ : ℤ) * ((D : ℤ) * N) :=
    (Finset.mem_Icc.mp (mem_sumsetIter_translate_Icc hD hS hz₁)).2
  have hz₂_ge : (j₂ : ℤ) * (((D - 1 : ℕ) : ℤ) * N + 1) ≤ z₂ :=
    (Finset.mem_Icc.mp (mem_sumsetIter_translate_Icc hD hS hz₂)).1
  have hstep_pos : (0 : ℤ) < ((D - 1 : ℕ) : ℤ) * N + 1 := by
    have hD1 : (1 : ℤ) ≤ ((D - 1 : ℕ) : ℤ) := by omega
    have hN1 : (1 : ℤ) ≤ (N : ℤ) := by omega
    nlinarith
  have hj_le : (j₁ : ℤ) + 1 ≤ (j₂ : ℤ) := by omega
  have hmid : ((j₁ : ℤ) + 1) * (((D - 1 : ℕ) : ℤ) * N + 1) ≤
      (j₂ : ℤ) * (((D - 1 : ℕ) : ℤ) * N + 1) :=
    mul_le_mul_of_nonneg_right hj_le hstep_pos.le
  have hD_cast : ((D - 1 : ℕ) : ℤ) = (D : ℤ) - 1 := by omega
  have hrem : 0 ≤ ((D : ℤ) - 1 - (j₁ : ℤ)) * (N : ℤ) :=
    mul_nonneg (by omega) (by omega)
  have hexpand : ((j₁ : ℤ) + 1) * (((D - 1 : ℕ) : ℤ) * N + 1) =
      (j₁ : ℤ) * ((D : ℤ) * N) + ((D : ℤ) - 1 - (j₁ : ℤ)) * (N : ℤ) + ((j₁ : ℤ) + 1) := by
    rw [hD_cast]
    ring
  have hgap : (j₁ : ℤ) * ((D : ℤ) * N) <
      ((j₁ : ℤ) + 1) * (((D - 1 : ℕ) : ℤ) * N + 1) := by
    linarith
  exact hz₁_le.trans_lt (hgap.trans_le (hmid.trans hz₂_ge))

/-- For `2 ≤ D` and `1 ≤ N`, the iterated sumsets `Finset.sumsetIter j A` for `1 ≤ j ≤ D` of
`A := S.image (· + ((D - 1 : ℕ) : ℤ) * N)` are pairwise disjoint. -/
theorem pairwiseDisjoint_sumsetIter_translate {D N : ℕ} (hD : 2 ≤ D) (hN : 1 ≤ N)
    {S : Finset ℤ} (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ (N : ℤ)) :
    ((Finset.Icc 1 D : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j ↦ sumsetIter j (S.image (· + ((D - 1 : ℕ) : ℤ) * N))) := by
  intro j₁ hj₁ j₂ hj₂ hne
  rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (lt_of_mem_sumsetIter_translate hD hN hS hlt hj₂.2 hz₁ hz₂).ne rfl
  · exact (lt_of_mem_sumsetIter_translate hD hN hS hgt hj₁.2 hz₂ hz₁).ne rfl

/-- Pure-multiple uniqueness for translated `D`-average-free sets: if `S ⊆ {1, ..., N}` is
`D`-average-free (`2 ≤ D`, `1 ≤ N`) and `A := S.image (· + ((D - 1 : ℕ) : ℤ) * N)`, then any
`j`-tuple `f : Fin j → ℤ` in `A` (`1 ≤ j ≤ D`) whose sum equals `(j' : ℤ) * a` for some
`a ∈ A` and `1 ≤ j' ≤ D` must have `j = j'` and `f i = a` for all `i`. -/
theorem eq_of_sum_mem_sumsetIter_translate {D N : ℕ} (hD : 2 ≤ D) (hN : 1 ≤ N)
    {S : Finset ℤ} (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ (N : ℤ))
    (hfree : Set.IsAverageFree D (S : Set ℤ))
    {j j' : ℕ} (hj1 : 1 ≤ j) (hjD : j ≤ D) (hj'1 : 1 ≤ j') (hj'D : j' ≤ D)
    {a : ℤ} (ha : a ∈ S.image (· + ((D - 1 : ℕ) : ℤ) * N))
    {f : Fin j → ℤ} (hf : ∀ i, f i ∈ S.image (· + ((D - 1 : ℕ) : ℤ) * N))
    (hsum : ∑ i, f i = (j' : ℤ) * a) :
    j = j' ∧ ∀ i, f i = a := by
  set A := S.image (· + ((D - 1 : ℕ) : ℤ) * N)
  have hmem_j : (j' : ℤ) * a ∈ sumsetIter j A :=
    mem_sumsetIter_iff.mpr ⟨f, hf, hsum⟩
  have hmem_j' : (j' : ℤ) * a ∈ sumsetIter j' A :=
    mem_sumsetIter_iff.mpr ⟨fun _ ↦ a, fun _ ↦ ha, by simp⟩
  have hjj' : j = j' := by
    by_contra hne
    have hdisj := pairwiseDisjoint_sumsetIter_translate hD hN hS
      (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hj1, hjD⟩))
      (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hj'1, hj'D⟩)) hne
    exact Finset.disjoint_left.mp hdisj hmem_j hmem_j'
  refine ⟨hjj', ?_⟩
  subst hjj'
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · intro i
    rw [Fin.eq_zero i]
    simpa using hsum
  · have hA_free : Set.IsAverageFree D (A : Set ℤ) := by
      rw [show (A : Set ℤ) = (S : Set ℤ).image (· + ((D - 1 : ℕ) : ℤ) * N) by
        simp [A]]
      exact hfree.translate _
    exact hA_free j hj2 hjD a (Finset.mem_coe.mpr ha) f
      (fun i ↦ Finset.mem_coe.mpr (hf i)) hsum

/-- Total iterated-sumset cardinality bound: for `2 ≤ D`, `1 ≤ N`, and `S ⊆ {1, ..., N}`, the
sum of cardinalities `∑ j ∈ Finset.Icc 1 D, (Finset.sumsetIter j S).card` is at most
`D * (D * N)`. -/
theorem sum_card_sumsetIter_le {D N : ℕ} (hD : 2 ≤ D) (hN : 1 ≤ N)
    {S : Finset ℤ} (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ (N : ℤ)) :
    ∑ j ∈ Finset.Icc 1 D, (sumsetIter j S).card ≤ D * (D * N) := by
  let c : ℤ := ((D - 1 : ℕ) : ℤ) * N
  let A : Finset ℤ := S.image (· + c)
  have hsum_eq : ∑ j ∈ Finset.Icc 1 D, (sumsetIter j S).card =
      ((Finset.Icc 1 D).biUnion (fun j ↦ sumsetIter j A)).card := by
    rw [Finset.card_biUnion (pairwiseDisjoint_sumsetIter_translate hD hN hS)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (card_sumsetIter_translate j S c).symm
  have hsub : (Finset.Icc 1 D).biUnion (fun j ↦ sumsetIter j A) ⊆
      Finset.Icc (1 : ℤ) ((D * (D * N) : ℕ) : ℤ) := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    rcases hz with ⟨j, hj, hz_mem⟩
    rw [Finset.mem_Icc] at hj
    obtain ⟨hz_lo, hz_hi⟩ := Finset.mem_Icc.mp (mem_sumsetIter_translate_Icc hD hS hz_mem)
    rw [Finset.mem_Icc]
    have hj1 : (1 : ℤ) ≤ j := by omega
    have hjD : (j : ℤ) ≤ D := by omega
    have hstep : (1 : ℤ) ≤ c + 1 := by
      have hc0 : (0 : ℤ) ≤ c := mul_nonneg (by omega) (by omega)
      omega
    have h1 : (1 : ℤ) ≤ (j : ℤ) * (c + 1) := one_le_mul_of_one_le_of_one_le hj1 hstep
    have hDN0 : (0 : ℤ) ≤ (D : ℤ) * N := by positivity
    have h2 : (j : ℤ) * ((D : ℤ) * N) ≤ (D : ℤ) * ((D : ℤ) * N) :=
      mul_le_mul_of_nonneg_right hjD hDN0
    have hcast : ((D * (D * N) : ℕ) : ℤ) = (D : ℤ) * ((D : ℤ) * N) := by push_cast; ring
    exact ⟨h1.trans hz_lo, hz_hi.trans h2 |>.trans_eq hcast.symm⟩
  have hcard_Icc : (Finset.Icc (1 : ℤ) ((D * (D * N) : ℕ) : ℤ)).card = D * (D * N) := by
    rw [Int.card_Icc]
    omega
  exact hsum_eq.trans_le ((Finset.card_le_card hsub).trans_eq hcard_Icc)

end TranslationSeparation

end Finset

namespace Set

section ConcreteWitnesses

/-- Positive witness: `{1, 2} : Set ℤ` is `D`-average-free for every `D : ℕ`. -/
theorem isAverageFree_pair_one_two (D : ℕ) : Set.IsAverageFree D ({1, 2} : Set ℤ) := by
  intro j _ _ a ha f hf hsum i
  have hbounds : ∀ k : Fin j, 1 ≤ f k ∧ f k ≤ 2 := by
    intro k
    have hk := hf k
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with h1 | h2 <;> omega
  rcases ha with rfl | rfl
  · have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin j)), (0 : ℤ) ≤ f k - 1 :=
      fun k _ ↦ by linarith [(hbounds k).1]
    have hzero : ∑ k ∈ (Finset.univ : Finset (Fin j)), (f k - 1) = 0 := by
      simp [Finset.sum_sub_distrib, hsum]
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i (Finset.mem_univ i)
    omega
  · have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin j)), (0 : ℤ) ≤ 2 - f k :=
      fun k _ ↦ by linarith [(hbounds k).2]
    have hzero : ∑ k ∈ (Finset.univ : Finset (Fin j)), (2 - f k) = 0 := by
      simp [Finset.sum_sub_distrib, hsum]
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i (Finset.mem_univ i)
    omega

/-- Positive witness: `{1, 2, 4} : Set ℤ` is `2`-average-free. -/
theorem isAverageFree_two_one_two_four : Set.IsAverageFree 2 ({1, 2, 4} : Set ℤ) := by
  rw [isAverageFree_two_iff_threeAPFree]
  rintro a b c (rfl | rfl | rfl) (rfl | rfl | rfl) (rfl | rfl | rfl) <;> omega

/-- Negative witness: `{1, 2, 4} : Set ℤ` is not `3`-average-free because `1 + 1 + 4 = 3 * 2`. -/
theorem not_isAverageFree_three_one_two_four : ¬ Set.IsAverageFree 3 ({1, 2, 4} : Set ℤ) := by
  intro hfree
  let f : Fin 3 → ℤ := ![1, 1, 4]
  have hf : ∀ i : Fin 3, f i ∈ ({1, 2, 4} : Set ℤ) := by
    intro i
    fin_cases i <;> simp [f]
  have hsum : ∑ i : Fin 3, f i = (3 : ℤ) * 2 := by
    decide
  have h0 : f 0 = 2 := hfree 3 (by decide) le_rfl 2 (by simp) f hf hsum 0
  simp [f] at h0

end ConcreteWitnesses

end Set

namespace Finset

section ConcreteMaxWitnesses

/-- Lower bound witness: for `2 ≤ N`, `2 ≤ Finset.maxAverageFreeCard D N` via `{1, 2}`. -/
theorem two_le_maxAverageFreeCard (D : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    2 ≤ maxAverageFreeCard D N := by
  have hbound : ∀ x ∈ ({1, 2} : Finset ℤ), 1 ≤ x ∧ x ≤ (N : ℤ) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega
  have hfree : Set.IsAverageFree D (({1, 2} : Finset ℤ) : Set ℤ) := by
    simpa using Set.isAverageFree_pair_one_two D
  have hcard : ({1, 2} : Finset ℤ).card = 2 := by decide
  exact hcard ▸ card_le_maxAverageFreeCard hbound hfree

/-- Lower bound witness at `D = 2`: for `4 ≤ N`, `3 ≤ Finset.maxAverageFreeCard 2 N` via
`{1, 2, 4}`. -/
theorem three_le_maxAverageFreeCard_two {N : ℕ} (hN : 4 ≤ N) :
    3 ≤ maxAverageFreeCard 2 N := by
  have hbound : ∀ x ∈ ({1, 2, 4} : Finset ℤ), 1 ≤ x ∧ x ≤ (N : ℤ) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have hfree : Set.IsAverageFree 2 (({1, 2, 4} : Finset ℤ) : Set ℤ) := by
    simpa using Set.isAverageFree_two_one_two_four
  have hcard : ({1, 2, 4} : Finset ℤ).card = 3 := by decide
  exact hcard ▸ card_le_maxAverageFreeCard hbound hfree

end ConcreteMaxWitnesses

end Finset
