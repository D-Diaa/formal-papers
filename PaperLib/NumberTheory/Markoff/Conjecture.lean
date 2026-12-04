module

public import Mathlib.Data.Fintype.Lattice
public import TauCeti.NumberTheory.Markoff.Descent

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.Markoff.Tree

/-!
# Markoff Numbers and Frobenius's Uniqueness Conjecture

This module defines the Markoff numbers (`Markoff.IsMarkovNumber` and `Markoff.markovNumbers`),
establishes their basic unconditional properties and characterizations via maximal coordinates and
ordered integer/natural Markoff triples, and formalizes Frobenius's Markoff Uniqueness Conjecture
(`Markoff.IsMarkovUniqueAt` and `Markoff.MarkovUniquenessConjecture`) following Mathlib's
`RiemannHypothesis` pattern.

Using the Vieta descent machinery from `TauCeti.NumberTheory.Markoff`, we prove unconditionally
that every Markoff number appears as the largest coordinate of some positive Markoff triple,
that there are infinitely many Markoff numbers, that Frobenius's uniqueness conjecture is
equivalent to both unique-ordered-pair and permutation-uniqueness formulations, that all ordered
positive Markoff triples with `c ≤ 6` are `(1, 1, 1)`, `(1, 1, 2)`, and `(1, 2, 5)` (yielding
unconditional uniqueness for `c ≤ 5` and non-membership of `3`, `4`, and `6`), and that both
positivity and coordinate maximality are essential via explicit counterexamples.

## Main declarations

* `Markoff.IsMarkovNumber`, `Markoff.isMarkovNumber_def`, `Markoff.isMarkovNumber_iff`,
  `Markoff.markovNumbers`, `Markoff.markovNumbers_def`, `Markoff.mem_markovNumbers_iff`:
  predicate and set of Markoff numbers (coordinates of `TauCeti.positiveMarkoffTriples`).
* `Markoff.IsMarkovNumber.pos`, `Markoff.IsMarkovNumber.exists_positiveMarkoffTriple_forall_le`,
  `Markoff.isMarkovNumber_iff_exists_sup'`, `Markoff.isMarkovNumber_iff_exists_ordered`,
  `Markoff.isMarkovNumber_iff_exists_ordered_nat`, `Markoff.infinite_markovNumbers`:
  positivity, descent to a maximal coordinate, ordered characterizations, and infinitude.
* `Markoff.IsMarkovUniqueAt`, `Markoff.isMarkovUniqueAt_def`, `Markoff.isMarkovUniqueAt_iff`,
  `Markoff.isMarkovUniqueAt_iff_ordered`, `Markoff.isMarkovUniqueAt_iff_subsingleton`,
  `Markoff.IsMarkovNumber.isMarkovUniqueAt_iff_existsUnique`,
  `Markoff.isMarkovUniqueAt_of_not_isMarkovNumber`,
  `Markoff.MarkovUniquenessConjecture`, `Markoff.markovUniquenessConjecture_def`,
  `Markoff.markovUniquenessConjecture_iff`,
  `Markoff.markovUniquenessConjecture_iff_existsUnique`,
  `Markoff.markovUniquenessConjecture_iff_exists_perm`,
  `Markoff.MarkovUniquenessConjecture.existsUnique`,
  `Markoff.MarkovUniquenessConjecture.exists_perm`:
  canonical open-conjecture `Prop` statements, equivalences, and conditional corollaries.
* `Markoff.one_mem_markovNumbers`, `Markoff.two_mem_markovNumbers`,
  `Markoff.five_mem_markovNumbers`, `Markoff.thirteen_mem_markovNumbers`,
  `Markoff.twentyNine_mem_markovNumbers`, `Markoff.thirtyFour_mem_markovNumbers`,
  `Markoff.not_mem_markovNumbers_of_nonpos`, `Markoff.three_not_mem_markovNumbers`,
  `Markoff.four_not_mem_markovNumbers`, `Markoff.six_not_mem_markovNumbers`,
  `Markoff.ordered_markoff_eq_of_le_six`, `Markoff.isMarkovUniqueAt_of_le_five`,
  `Markoff.exists_markoffSet_distinct_same_max`,
  `Markoff.exists_positiveMarkoffTriples_mem_not_perm`:
  positive and negative witnesses, small-`c` classification and base-case uniqueness, and
  positivity/maximality sharpness witnesses.
-/

public section

namespace Markoff

open Finset TauCeti

/-! ### 1. Markoff numbers and descent to maximal coordinates -/

/-- An integer `c` is a **Markoff number** if it occurs as a coordinate of some positive Markoff
triple `x ∈ positiveMarkoffTriples`. -/
def IsMarkovNumber (c : ℤ) : Prop :=
  ∃ x ∈ positiveMarkoffTriples, ∃ i, x i = c

/-- Definitional equality for `Markoff.IsMarkovNumber`. -/
lemma isMarkovNumber_def (c : ℤ) :
    IsMarkovNumber c = (∃ x ∈ positiveMarkoffTriples, ∃ i, x i = c) := by
  rw [IsMarkovNumber]

/-- Unfolding characterization for `Markoff.IsMarkovNumber`. -/
theorem isMarkovNumber_iff {c : ℤ} :
    IsMarkovNumber c ↔ ∃ x ∈ positiveMarkoffTriples, ∃ i, x i = c := by
  rfl

/-- The set `Markoff.markovNumbers` of all Markoff numbers. -/
def markovNumbers : Set ℤ :=
  {c | IsMarkovNumber c}

/-- Definitional equality for `Markoff.markovNumbers`. -/
lemma markovNumbers_def : markovNumbers = {c | IsMarkovNumber c} := by
  rw [markovNumbers]

/-- Membership characterization for `Markoff.markovNumbers`. -/
@[simp, grind =]
theorem mem_markovNumbers_iff {c : ℤ} : c ∈ markovNumbers ↔ IsMarkovNumber c := by
  rfl

/-- Every Markoff number is strictly positive. -/
theorem IsMarkovNumber.pos {c : ℤ} (hc : IsMarkovNumber c) : 0 < c := by
  obtain ⟨x, hx, i, rfl⟩ := hc
  exact (mem_positiveMarkoffTriples.mp hx).2 i

private lemma markoff_rotate {x : Fin 3 → ℤ} (hx : x ∈ markoffSet ℤ) (i : Fin 3) :
    x (i + 1) ^ 2 + x (i + 2) ^ 2 + x i ^ 2 = 3 * x (i + 1) * x (i + 2) * x i := by
  rw [mem_markoffSet] at hx
  fin_cases i <;> simp <;> linear_combination hx

private lemma sup'_comp_perm (x : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)) :
    univ.sup' univ_nonempty (x ∘ σ) = univ.sup' univ_nonempty x := by
  refine le_antisymm (sup'_le _ _ fun k _ ↦ le_sup' x (mem_univ (σ k))) ?_
  refine sup'_le _ _ fun k _ ↦ ?_
  calc
    x k = (x ∘ σ) (σ.symm k) := by simp
    _ ≤ univ.sup' univ_nonempty (x ∘ σ) := le_sup' (x ∘ σ) (mem_univ (σ.symm k))

private lemma exists_perm_monotone (x : Fin 3 → ℤ) :
    ∃ τ : Equiv.Perm (Fin 3), (x ∘ τ) 0 ≤ (x ∘ τ) 1 ∧ (x ∘ τ) 1 ≤ (x ∘ τ) 2 := by
  rcases le_total (x 0) (x 1) with h01 | h10
  · rcases le_total (x 1) (x 2) with h12 | h21
    · exact ⟨1, h01, h12⟩
    · rcases le_total (x 0) (x 2) with h02 | h20
      · let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
        refine ⟨τ, ?_, ?_⟩
        · rw [Function.comp_apply, Function.comp_apply,
            show τ 0 = 0 by decide, show τ 1 = 2 by decide]; exact h02
        · rw [Function.comp_apply, Function.comp_apply,
            show τ 1 = 2 by decide, show τ 2 = 1 by decide]; exact h21
      · let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
        refine ⟨τ, ?_, ?_⟩
        · rw [Function.comp_apply, Function.comp_apply,
            show τ 0 = 2 by decide, show τ 1 = 0 by decide]; exact h20
        · rw [Function.comp_apply, Function.comp_apply,
            show τ 1 = 0 by decide, show τ 2 = 1 by decide]; exact h01
  · rcases le_total (x 0) (x 2) with h02 | h20
    · let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      refine ⟨τ, ?_, ?_⟩
      · rw [Function.comp_apply, Function.comp_apply,
          show τ 0 = 1 by decide, show τ 1 = 0 by decide]; exact h10
      · rw [Function.comp_apply, Function.comp_apply,
          show τ 1 = 0 by decide, show τ 2 = 2 by decide]; exact h02
    · rcases le_total (x 1) (x 2) with h12 | h21
      · let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
        refine ⟨τ, ?_, ?_⟩
        · rw [Function.comp_apply, Function.comp_apply,
            show τ 0 = 1 by decide, show τ 1 = 2 by decide]; exact h12
        · rw [Function.comp_apply, Function.comp_apply,
            show τ 1 = 2 by decide, show τ 2 = 0 by decide]; exact h20
      · let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
        refine ⟨τ, ?_, ?_⟩
        · rw [Function.comp_apply, Function.comp_apply,
            show τ 0 = 2 by decide, show τ 1 = 1 by decide]; exact h21
        · rw [Function.comp_apply, Function.comp_apply,
            show τ 1 = 1 by decide, show τ 2 = 0 by decide]; exact h10

private lemma eq_of_comp_perm_of_monotone {f g : Fin 3 → ℤ} (hf01 : f 0 ≤ f 1) (hf12 : f 1 ≤ f 2)
    (hg01 : g 0 ≤ g 1) (hg12 : g 1 ≤ g 2) {σ : Equiv.Perm (Fin 3)} (hσ : f ∘ σ = g) :
    f = g := by
  have hfmin : ∀ k : Fin 3, f 0 ≤ f k := fun k ↦ by fin_cases k <;> simp <;> omega
  have hfmax : ∀ k : Fin 3, f k ≤ f 2 := fun k ↦ by fin_cases k <;> simp <;> omega
  have hgmin : ∀ k : Fin 3, g 0 ≤ g k := fun k ↦ by fin_cases k <;> simp <;> omega
  have hgmax : ∀ k : Fin 3, g k ≤ g 2 := fun k ↦ by fin_cases k <;> simp <;> omega
  have h0 : f 0 = g 0 := le_antisymm
    (by simpa [← hσ] using hfmin (σ 0)) (by simpa [← hσ] using hgmin (σ.symm 0))
  have h2 : f 2 = g 2 := le_antisymm
    (by simpa [← hσ] using hgmax (σ.symm 2)) (by simpa [← hσ] using hfmax (σ 2))
  have hsum : ∑ i, f i = ∑ i, g i := by
    rw [← Equiv.sum_comp σ f]
    exact Finset.sum_congr rfl fun i _ ↦ congrFun hσ i
  simp only [Fin.sum_univ_three] at hsum
  have h1 : f 1 = g 1 := by omega
  ext i
  fin_cases i <;> assumption

private lemma sup'_eq_of_monotone {f : Fin 3 → ℤ} (hf01 : f 0 ≤ f 1) (hf12 : f 1 ≤ f 2) :
    univ.sup' univ_nonempty f = f 2 :=
  le_antisymm (sup'_le _ _ fun k _ ↦ by fin_cases k <;> simp <;> omega) (le_sup' f (mem_univ 2))

/-- Every Markoff number `c` appears as a largest coordinate of some positive Markoff triple:
if `x` contains `c`, descending along the largest coordinate preserves `c` until `c` itself
becomes a largest coordinate. -/
theorem IsMarkovNumber.exists_positiveMarkoffTriple_forall_le {c : ℤ} (hc : IsMarkovNumber c) :
    ∃ x ∈ positiveMarkoffTriples, ∃ i, x i = c ∧ ∀ j, x j ≤ c := by
  obtain ⟨x, hx, i, rfl⟩ := hc
  induction hn : (univ.sup' univ_nonempty x).toNat using Nat.strong_induction_on
      generalizing x i with
  | _ n ih =>
    by_cases hle : ∀ j, x j ≤ x i
    · exact ⟨x, hx, i, rfl, hle⟩
    · push Not at hle
      obtain ⟨k, hlt⟩ := hle
      obtain ⟨m, hm⟩ := Finite.exists_max x
      have him : i ≠ m := fun heq ↦ (hlt.trans_le (hm k)).ne (by rw [heq])
      have hpos_i : 0 < x i := (mem_positiveMarkoffTriples.mp hx).2 i
      have hne1 : x ≠ 1 := fun h1 ↦ by
        have hm1 : x m = 1 := by simp [h1]
        have := hlt.trans_le (hm k)
        omega
      have hx' : markoffVieta m x ∈ positiveMarkoffTriples :=
        markoffVieta_mem_positiveMarkoffTriples hx m
      have hsup_lt : univ.sup' univ_nonempty (markoffVieta m x) < univ.sup' univ_nonempty x :=
        sup'_markoffVieta_lt hx hm hne1
      have hsup_pos : 0 < univ.sup' univ_nonempty (markoffVieta m x) :=
        lt_of_lt_of_le ((mem_positiveMarkoffTriples.mp hx').2 0) (le_sup' _ (mem_univ 0))
      have hnat_lt : (univ.sup' univ_nonempty (markoffVieta m x)).toNat < n := by
        rw [← hn]
        omega
      obtain ⟨y, hy, j, hj, hjle⟩ := ih _ hnat_lt (markoffVieta m x) hx' i rfl
      refine ⟨y, hy, j, ?_, ?_⟩
      · rwa [markoffVieta_apply_of_ne him] at hj
      · simpa [markoffVieta_apply_of_ne him] using hjle

/-- A positive integer `c` is a Markoff number if and only if it is the largest coordinate of some
positive Markoff triple. -/
theorem isMarkovNumber_iff_exists_sup' {c : ℤ} :
    IsMarkovNumber c ↔ ∃ x ∈ positiveMarkoffTriples, univ.sup' univ_nonempty x = c := by
  constructor
  · intro hc
    obtain ⟨x, hx, i, hi, hle⟩ := hc.exists_positiveMarkoffTriple_forall_le
    exact ⟨x, hx, le_antisymm (sup'_le _ _ fun j _ ↦ hle j) (hi ▸ le_sup' x (mem_univ i))⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty x
    exact ⟨x, hx, i, hi.symm⟩

/-- An integer `c` is a Markoff number if and only if there exist integers `0 < a ≤ b ≤ c` solving
`a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c`. -/
theorem isMarkovNumber_iff_exists_ordered {c : ℤ} :
    IsMarkovNumber c ↔
      ∃ a b : ℤ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c := by
  constructor
  · intro hc
    obtain ⟨x, hx, i, rfl, hle⟩ := hc.exists_positiveMarkoffTriple_forall_le
    have hpos := (mem_positiveMarkoffTriples.mp hx).2
    have heq := markoff_rotate (mem_positiveMarkoffTriples.mp hx).1 i
    rcases le_total (x (i + 1)) (x (i + 2)) with huv | hvu
    · exact ⟨x (i + 1), x (i + 2), hpos _, huv, hle _, heq⟩
    · exact ⟨x (i + 2), x (i + 1), hpos _, hvu, hle _, by linear_combination heq⟩
  · rintro ⟨a, b, ha, hab, hbc, heq⟩
    refine ⟨![a, b, c], mem_positiveMarkoffTriples.mpr
      ⟨mem_markoffSet.mpr (by simpa using heq), fun j ↦ by
        fin_cases j <;> simp <;> omega⟩, 2, by simp⟩

/-- A natural number `c` is a Markoff number if and only if there exist natural numbers
`0 < a ≤ b ≤ c` solving `a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c`. -/
theorem isMarkovNumber_iff_exists_ordered_nat {c : ℕ} :
    IsMarkovNumber (c : ℤ) ↔
      ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c := by
  rw [isMarkovNumber_iff_exists_ordered]
  constructor
  · rintro ⟨a, b, ha, hab, hbc, heq⟩
    obtain ⟨a₀, rfl⟩ := Int.eq_ofNat_of_zero_le ha.le
    obtain ⟨b₀, rfl⟩ := Int.eq_ofNat_of_zero_le (ha.trans_le hab).le
    exact ⟨a₀, b₀, by exact_mod_cast ha, by exact_mod_cast hab, by exact_mod_cast hbc,
      by exact_mod_cast heq⟩
  · rintro ⟨a, b, ha, hab, hbc, heq⟩
    exact ⟨a, b, by exact_mod_cast ha, by exact_mod_cast hab, by exact_mod_cast hbc,
      by exact_mod_cast heq⟩

/-- Every Markoff number is strictly bounded above by another Markoff number (via Vieta ascent away
from a largest coordinate). In particular, the set of Markoff numbers is infinite. -/
theorem infinite_markovNumbers : markovNumbers.Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
  have hnext : ∀ c ∈ markovNumbers, ∃ c' ∈ markovNumbers, c < c' := by
    intro c hc
    have hcm : IsMarkovNumber c := mem_markovNumbers_iff.mp hc
    obtain ⟨x, hx, i, rfl, hle⟩ := hcm.exists_positiveMarkoffTriple_forall_le
    have hij : i + 1 ≠ i := by fin_cases i <;> decide
    have hlt := sup'_lt_sup'_markoffVieta (mem_positiveMarkoffTriples.mp hx).2 hle hij
    have hy : markoffVieta (i + 1) x ∈ positiveMarkoffTriples :=
      markoffVieta_mem_positiveMarkoffTriples hx (i + 1)
    have hsup_le : x i ≤ univ.sup' univ_nonempty x := le_sup' x (mem_univ i)
    refine ⟨univ.sup' univ_nonempty (markoffVieta (i + 1) x), ?_, hsup_le.trans_lt hlt⟩
    exact mem_markovNumbers_iff.mpr (isMarkovNumber_iff_exists_sup'.mpr ⟨_, hy, rfl⟩)
  have h1 : (1 : ℤ) ∈ markovNumbers := ⟨1, one_mem_positiveMarkoffTriples, 0, rfl⟩
  have hchain : ∀ n : ℕ, ∃ c ∈ markovNumbers, (n : ℤ) ≤ c := by
    intro n
    induction n with
    | zero => exact ⟨1, h1, by omega⟩
    | succ n ih =>
      obtain ⟨c₀, hc₀, hnc⟩ := ih
      obtain ⟨c₁, hc₁, hlt₁⟩ := hnext c₀ hc₀
      exact ⟨c₁, hc₁, by omega⟩
  obtain ⟨c₀, hc₀, hMc⟩ := hchain (M.toNat + 1)
  have := hM hc₀
  omega

/-! ### 2. Frobenius's Markoff Uniqueness Conjecture -/

/-- **Markoff uniqueness at `c`**: any two positive Markoff triples whose largest coordinate equals
`c` are coordinate permutations of each other. -/
def IsMarkovUniqueAt (c : ℤ) : Prop :=
  ∀ x ∈ positiveMarkoffTriples, ∀ y ∈ positiveMarkoffTriples,
    univ.sup' univ_nonempty x = c → univ.sup' univ_nonempty y = c →
    ∃ σ : Equiv.Perm (Fin 3), x ∘ σ = y

/-- Definitional equality for `Markoff.IsMarkovUniqueAt`. -/
lemma isMarkovUniqueAt_def (c : ℤ) :
    IsMarkovUniqueAt c =
      (∀ x ∈ positiveMarkoffTriples, ∀ y ∈ positiveMarkoffTriples,
        univ.sup' univ_nonempty x = c → univ.sup' univ_nonempty y = c →
        ∃ σ : Equiv.Perm (Fin 3), x ∘ σ = y) := by
  rfl

/-- Unfolding characterization for `Markoff.IsMarkovUniqueAt`. -/
theorem isMarkovUniqueAt_iff {c : ℤ} :
    IsMarkovUniqueAt c ↔
      ∀ x ∈ positiveMarkoffTriples, ∀ y ∈ positiveMarkoffTriples,
        univ.sup' univ_nonempty x = c → univ.sup' univ_nonempty y = c →
        ∃ σ : Equiv.Perm (Fin 3), x ∘ σ = y := by
  rfl

/-- Equivalence between `Markoff.IsMarkovUniqueAt c` and uniqueness of ordered pairs `(a, b)`
with `0 < a ≤ b ≤ c` and `a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c`. -/
theorem isMarkovUniqueAt_iff_ordered {c : ℤ} :
    IsMarkovUniqueAt c ↔
      ∀ a₁ b₁ a₂ b₂ : ℤ,
        0 < a₁ → a₁ ≤ b₁ → b₁ ≤ c → a₁ ^ 2 + b₁ ^ 2 + c ^ 2 = 3 * a₁ * b₁ * c →
        0 < a₂ → a₂ ≤ b₂ → b₂ ≤ c → a₂ ^ 2 + b₂ ^ 2 + c ^ 2 = 3 * a₂ * b₂ * c →
        a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h a₁ b₁ a₂ b₂ ha₁ hab₁ hbc₁ heq₁ ha₂ hab₂ hbc₂ heq₂
    let x : Fin 3 → ℤ := ![a₁, b₁, c]
    let y : Fin 3 → ℤ := ![a₂, b₂, c]
    have hx : x ∈ positiveMarkoffTriples := mem_positiveMarkoffTriples.mpr
      ⟨mem_markoffSet.mpr (by simpa [x] using heq₁),
        fun j ↦ by fin_cases j <;> simp [x] <;> omega⟩
    have hy : y ∈ positiveMarkoffTriples := mem_positiveMarkoffTriples.mpr
      ⟨mem_markoffSet.mpr (by simpa [y] using heq₂),
        fun j ↦ by fin_cases j <;> simp [y] <;> omega⟩
    have hxsup : univ.sup' univ_nonempty x = c :=
      sup'_eq_of_monotone (by simpa [x] using hab₁) (by simpa [x] using hbc₁)
    have hysup : univ.sup' univ_nonempty y = c :=
      sup'_eq_of_monotone (by simpa [y] using hab₂) (by simpa [y] using hbc₂)
    obtain ⟨σ, hσ⟩ := h x hx y hy hxsup hysup
    have hxy := eq_of_comp_perm_of_monotone hab₁ hbc₁ hab₂ hbc₂ hσ
    exact ⟨by simpa [x, y] using congrFun hxy 0, by simpa [x, y] using congrFun hxy 1⟩
  · intro h x hx y hy hxsup hysup
    obtain ⟨τ₁, hτ₁01, hτ₁12⟩ := exists_perm_monotone x
    obtain ⟨τ₂, hτ₂01, hτ₂12⟩ := exists_perm_monotone y
    have hx' : x ∘ τ₁ ∈ positiveMarkoffTriples := comp_perm_mem_positiveMarkoffTriples_iff.mpr hx
    have hy' : y ∘ τ₂ ∈ positiveMarkoffTriples := comp_perm_mem_positiveMarkoffTriples_iff.mpr hy
    have hx2 : (x ∘ τ₁) 2 = c := by
      rw [← sup'_eq_of_monotone hτ₁01 hτ₁12, sup'_comp_perm, hxsup]
    have hy2 : (y ∘ τ₂) 2 = c := by
      rw [← sup'_eq_of_monotone hτ₂01 hτ₂12, sup'_comp_perm, hysup]
    have hxpos := (mem_positiveMarkoffTriples.mp hx').2
    have hypos := (mem_positiveMarkoffTriples.mp hy').2
    have hxeq := mem_markoffSet.mp (mem_positiveMarkoffTriples.mp hx').1
    have hyeq := mem_markoffSet.mp (mem_positiveMarkoffTriples.mp hy').1
    rw [hx2] at hxeq hτ₁12
    rw [hy2] at hyeq hτ₂12
    obtain ⟨h0, h1⟩ := h ((x ∘ τ₁) 0) ((x ∘ τ₁) 1) ((y ∘ τ₂) 0) ((y ∘ τ₂) 1)
      (hxpos 0) hτ₁01 hτ₁12 hxeq (hypos 0) hτ₂01 hτ₂12 hyeq
    have heq : x ∘ τ₁ = y ∘ τ₂ := by
      ext j
      fin_cases j
      · exact h0
      · exact h1
      · exact hx2.trans hy2.symm
    refine ⟨τ₁ * τ₂.symm, ?_⟩
    ext j
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    simpa [Function.comp_apply] using congrFun heq (τ₂.symm j)

/-- Set-subsingleton reformulation of `Markoff.IsMarkovUniqueAt c`. -/
theorem isMarkovUniqueAt_iff_subsingleton {c : ℤ} :
    IsMarkovUniqueAt c ↔
      {p : ℤ × ℤ | 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ c ∧
        p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = 3 * p.1 * p.2 * c}.Subsingleton := by
  rw [isMarkovUniqueAt_iff_ordered]
  constructor
  · rintro h ⟨a₁, b₁⟩ ⟨ha₁, hab₁, hbc₁, heq₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hab₂, hbc₂, heq₂⟩
    obtain ⟨rfl, rfl⟩ := h a₁ b₁ a₂ b₂ ha₁ hab₁ hbc₁ heq₁ ha₂ hab₂ hbc₂ heq₂
    rfl
  · intro h a₁ b₁ a₂ b₂ ha₁ hab₁ hbc₁ heq₁ ha₂ hab₂ hbc₂ heq₂
    have heq := h (x := (a₁, b₁)) ⟨ha₁, hab₁, hbc₁, heq₁⟩ (y := (a₂, b₂)) ⟨ha₂, hab₂, hbc₂, heq₂⟩
    exact Prod.ext_iff.mp heq

/-- If `c` is not a Markoff number, then `Markoff.IsMarkovUniqueAt c` holds vacuously. -/
theorem isMarkovUniqueAt_of_not_isMarkovNumber {c : ℤ} (hc : ¬ IsMarkovNumber c) :
    IsMarkovUniqueAt c := by
  intro x hx _ _ hxsup _
  exact absurd (isMarkovNumber_iff_exists_sup'.mpr ⟨x, hx, hxsup⟩) hc

/-- For a Markoff number `c`, `Markoff.IsMarkovUniqueAt c` is equivalent to the unique existence
of an ordered pair `(a, b)` with `0 < a ≤ b ≤ c` and `a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c`. -/
theorem IsMarkovNumber.isMarkovUniqueAt_iff_existsUnique {c : ℤ} (hc : IsMarkovNumber c) :
    IsMarkovUniqueAt c ↔
      ∃! p : ℤ × ℤ, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ c ∧
        p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = 3 * p.1 * p.2 * c := by
  rw [isMarkovUniqueAt_iff_subsingleton]
  obtain ⟨a, b, ha, hab, hbc, heq⟩ := isMarkovNumber_iff_exists_ordered.mp hc
  constructor
  · intro hsub
    exact ⟨(a, b), ⟨ha, hab, hbc, heq⟩, fun p hp ↦ hsub hp ⟨ha, hab, hbc, heq⟩⟩
  · rintro ⟨p, -, hp⟩ q₁ hq₁ q₂ hq₂
    exact (hp q₁ hq₁).trans (hp q₂ hq₂).symm

/-- **Frobenius's Markoff Uniqueness Conjecture (1913)**: every Markoff number determines the other
two coordinates of a positive Markoff triple in which it is the largest coordinate uniquely up to
permutation.

Stated as a canonical `Prop` following Mathlib's `RiemannHypothesis` pattern. -/
def MarkovUniquenessConjecture : Prop :=
  ∀ c : ℤ, IsMarkovUniqueAt c

/-- Definitional equality for `Markoff.MarkovUniquenessConjecture`. -/
lemma markovUniquenessConjecture_def :
    MarkovUniquenessConjecture = (∀ c : ℤ, IsMarkovUniqueAt c) := by
  rw [MarkovUniquenessConjecture]

/-- Unfolding characterization for `Markoff.MarkovUniquenessConjecture`. -/
theorem markovUniquenessConjecture_iff :
    MarkovUniquenessConjecture ↔ ∀ c : ℤ, IsMarkovUniqueAt c := by
  rfl

/-- Equivalent unique-existence formulation of `Markoff.MarkovUniquenessConjecture`: for every
Markoff number `c`, there exists a unique ordered pair `(p.1, p.2)` with `0 < p.1 ≤ p.2 ≤ c` and
`p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = 3 * p.1 * p.2 * c`. -/
theorem markovUniquenessConjecture_iff_existsUnique :
    MarkovUniquenessConjecture ↔
      ∀ c, IsMarkovNumber c →
        ∃! p : ℤ × ℤ, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ c ∧
          p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = 3 * p.1 * p.2 * c := by
  constructor
  · intro h c hc
    exact hc.isMarkovUniqueAt_iff_existsUnique.mp (h c)
  · intro h c
    by_cases hc : IsMarkovNumber c
    · exact hc.isMarkovUniqueAt_iff_existsUnique.mpr (h c hc)
    · exact isMarkovUniqueAt_of_not_isMarkovNumber hc

/-- Equivalent permutation formulation of `Markoff.MarkovUniquenessConjecture`: any two positive
Markoff triples with the same largest coordinate are coordinate permutations of each other. -/
theorem markovUniquenessConjecture_iff_exists_perm :
    MarkovUniquenessConjecture ↔
      ∀ x ∈ positiveMarkoffTriples, ∀ y ∈ positiveMarkoffTriples,
        univ.sup' univ_nonempty x = univ.sup' univ_nonempty y →
        ∃ σ : Equiv.Perm (Fin 3), x ∘ σ = y := by
  constructor
  · intro h x hx y hy hxy
    exact h (univ.sup' univ_nonempty x) x hx y hy rfl hxy.symm
  · intro h c x hx y hy hxsup hysup
    exact h x hx y hy (hxsup.trans hysup.symm)

/-- Conditional consequence: under `Markoff.MarkovUniquenessConjecture`, every Markoff number `c`
admits a unique ordered pair `(p.1, p.2)` with `0 < p.1 ≤ p.2 ≤ c` and
`p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = 3 * p.1 * p.2 * c`. -/
theorem MarkovUniquenessConjecture.existsUnique (h : MarkovUniquenessConjecture) {c : ℤ}
    (hc : IsMarkovNumber c) :
    ∃! p : ℤ × ℤ, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ c ∧
      p.1 ^ 2 + p.2 ^ 2 + c ^ 2 = 3 * p.1 * p.2 * c :=
  markovUniquenessConjecture_iff_existsUnique.mp h c hc

/-- Conditional consequence: under `Markoff.MarkovUniquenessConjecture`, any two positive Markoff
triples with equal largest coordinate are coordinate permutations of each other. -/
theorem MarkovUniquenessConjecture.exists_perm (h : MarkovUniquenessConjecture)
    {x y : Fin 3 → ℤ} (hx : x ∈ positiveMarkoffTriples) (hy : y ∈ positiveMarkoffTriples)
    (hmax : univ.sup' univ_nonempty x = univ.sup' univ_nonempty y) :
    ∃ σ : Equiv.Perm (Fin 3), x ∘ σ = y :=
  markovUniquenessConjecture_iff_exists_perm.mp h x hx y hy hmax

/-! ### 3. Unconditional Witnesses, Small-`c` Classification, and Sharpness -/

private lemma mem_markovNumbers_of_ordered {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (heq : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c) : c ∈ markovNumbers :=
  mem_markovNumbers_iff.mpr (isMarkovNumber_iff_exists_ordered.mpr ⟨a, b, ha, hab, hbc, heq⟩)

/-- Positive witness: `1` is a Markoff number, via `(1, 1, 1)`. -/
theorem one_mem_markovNumbers : (1 : ℤ) ∈ markovNumbers :=
  mem_markovNumbers_of_ordered (a := 1) (b := 1) (by omega) (by omega) (by omega) (by norm_num)

/-- Positive witness: `2` is a Markoff number, via `(1, 1, 2)`. -/
theorem two_mem_markovNumbers : (2 : ℤ) ∈ markovNumbers :=
  mem_markovNumbers_of_ordered (a := 1) (b := 1) (by omega) (by omega) (by omega) (by norm_num)

/-- Positive witness: `5` is a Markoff number, via `(1, 2, 5)`. -/
theorem five_mem_markovNumbers : (5 : ℤ) ∈ markovNumbers :=
  mem_markovNumbers_of_ordered (a := 1) (b := 2) (by omega) (by omega) (by omega) (by norm_num)

/-- Positive witness: `13` is a Markoff number, via `(1, 5, 13)`. -/
theorem thirteen_mem_markovNumbers : (13 : ℤ) ∈ markovNumbers :=
  mem_markovNumbers_of_ordered (a := 1) (b := 5) (by omega) (by omega) (by omega) (by norm_num)

/-- Positive witness: `29` is a Markoff number, via `(2, 5, 29)`. -/
theorem twentyNine_mem_markovNumbers : (29 : ℤ) ∈ markovNumbers :=
  mem_markovNumbers_of_ordered (a := 2) (b := 5) (by omega) (by omega) (by omega) (by norm_num)

/-- Positive witness: `34` is a Markoff number, via `(1, 13, 34)`. -/
theorem thirtyFour_mem_markovNumbers : (34 : ℤ) ∈ markovNumbers :=
  mem_markovNumbers_of_ordered (a := 1) (b := 13) (by omega) (by omega) (by omega) (by norm_num)

/-- Negative witness: no nonpositive integer `c ≤ 0` is a Markoff number. -/
theorem not_mem_markovNumbers_of_nonpos {c : ℤ} (hc : c ≤ 0) : c ∉ markovNumbers :=
  fun h ↦ absurd (mem_markovNumbers_iff.mp h).pos (not_lt.mpr hc)

/-- Complete classification of ordered positive Markoff triples `(a, b, c)` with `c ≤ 6`:
the only solutions are `(1, 1, 1)`, `(1, 1, 2)`, and `(1, 2, 5)`. -/
theorem ordered_markoff_eq_of_le_six {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 6) (heq : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c) :
    (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 5) := by
  by_cases h1 : a = 1 ∧ b = 1 ∧ c = 1
  · exact Or.inl h1
  · have hlt := lt_of_markoff heq ha hab hbc h1
    have hdesc := three_mul_mul_sub_le_of_markoff heq ha hab hbc h1
    have hab_le : a * b ≤ 3 := by nlinarith
    have ha_sq : a ^ 2 ≤ 3 := by nlinarith
    have ha1 : a = 1 := by nlinarith
    subst ha1
    have hb_le : b ≤ 3 := by omega
    have hb_cases : b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases hb_cases with rfl | rfl | rfl
    · have hfac : (c - 1) * (c - 2) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp hfac with hc1 | hc2
      · omega
      · exact Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)
    · have hfac : (c - 1) * (c - 5) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp hfac with hc1 | hc5
      · omega
      · exact Or.inr (Or.inr ⟨rfl, rfl, by omega⟩)
    · have hc_cases : c = 4 ∨ c = 5 ∨ c = 6 := by omega
      rcases hc_cases with rfl | rfl | rfl <;> norm_num at heq

/-- Negative witness: `3` is not a Markoff number. -/
theorem three_not_mem_markovNumbers : (3 : ℤ) ∉ markovNumbers := by
  intro h
  obtain ⟨a, b, ha, hab, hbc, heq⟩ :=
    isMarkovNumber_iff_exists_ordered.mp (mem_markovNumbers_iff.mp h)
  rcases ordered_markoff_eq_of_le_six ha hab hbc (by omega) heq with h1 | h2 | h3 <;> omega

/-- Negative witness: `4` is not a Markoff number. -/
theorem four_not_mem_markovNumbers : (4 : ℤ) ∉ markovNumbers := by
  intro h
  obtain ⟨a, b, ha, hab, hbc, heq⟩ :=
    isMarkovNumber_iff_exists_ordered.mp (mem_markovNumbers_iff.mp h)
  rcases ordered_markoff_eq_of_le_six ha hab hbc (by omega) heq with h1 | h2 | h3 <;> omega

/-- Negative witness: `6` is not a Markoff number. -/
theorem six_not_mem_markovNumbers : (6 : ℤ) ∉ markovNumbers := by
  intro h
  obtain ⟨a, b, ha, hab, hbc, heq⟩ :=
    isMarkovNumber_iff_exists_ordered.mp (mem_markovNumbers_iff.mp h)
  rcases ordered_markoff_eq_of_le_six ha hab hbc (by omega) heq with h1 | h2 | h3 <;> omega

/-- Base-case uniqueness: `Markoff.IsMarkovUniqueAt c` holds unconditionally for every
integer `c ≤ 5`. -/
theorem isMarkovUniqueAt_of_le_five {c : ℤ} (hc : c ≤ 5) : IsMarkovUniqueAt c := by
  rw [isMarkovUniqueAt_iff_ordered]
  intro a₁ b₁ a₂ b₂ ha₁ hab₁ hbc₁ heq₁ ha₂ hab₂ hbc₂ heq₂
  rcases ordered_markoff_eq_of_le_six ha₁ hab₁ hbc₁ (by omega) heq₁ with
      ⟨rfl, rfl, hc1⟩ | ⟨rfl, rfl, hc2⟩ | ⟨rfl, rfl, hc5⟩ <;>
    rcases ordered_markoff_eq_of_le_six ha₂ hab₂ hbc₂ (by omega) heq₂ with
      ⟨rfl, rfl, h'⟩ | ⟨rfl, rfl, h'⟩ | ⟨rfl, rfl, h'⟩ <;>
    omega

/-- Sharpness witness for the positivity hypothesis in `Markoff.MarkovUniquenessConjecture`:
on the full integer Markoff surface `TauCeti.markoffSet ℤ` without requiring positive coordinates,
`(-1, -1, 1)` and `(1, 1, 1)` both lie on `markoffSet ℤ` and both have largest coordinate `1`,
yet are not coordinate permutations of each other. -/
theorem exists_markoffSet_distinct_same_max :
    ∃ x ∈ markoffSet ℤ, ∃ y ∈ markoffSet ℤ,
      univ.sup' univ_nonempty x = 1 ∧ univ.sup' univ_nonempty y = 1 ∧
      ∀ σ : Equiv.Perm (Fin 3), x ∘ σ ≠ y := by
  refine ⟨![(-1 : ℤ), -1, 1], ?_, ![(1 : ℤ), 1, 1], ?_, ?_, ?_, fun σ hσ ↦ ?_⟩
  · rw [mem_markoffSet]
    norm_num
  · rw [mem_markoffSet]
    norm_num
  · refine le_antisymm (sup'_le _ _ fun j _ ↦ by fin_cases j <;> norm_num) ?_
    exact le_trans (by norm_num) (le_sup' (![(-1 : ℤ), -1, 1]) (mem_univ (2 : Fin 3)))
  · refine le_antisymm (sup'_le _ _ fun j _ ↦ by fin_cases j <;> norm_num) ?_
    exact le_trans (by norm_num) (le_sup' (![(1 : ℤ), 1, 1]) (mem_univ (0 : Fin 3)))
  · have h0 := congrFun hσ (σ.symm 0)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h0
    have h1 : ![(1 : ℤ), 1, 1] (σ.symm 0) = 1 := by
      generalize σ.symm 0 = k
      fin_cases k <;> rfl
    rw [h1] at h0
    norm_num at h0

/-- Sharpness witness for the maximal-coordinate hypothesis in `Markoff.IsMarkovUniqueAt`:
`(1, 1, 1)` and `(1, 1, 2)` are both positive Markoff triples containing `1`, yet are not
coordinate permutations of each other. -/
theorem exists_positiveMarkoffTriples_mem_not_perm :
    ∃ x ∈ positiveMarkoffTriples, ∃ y ∈ positiveMarkoffTriples,
      x 0 = 1 ∧ y 0 = 1 ∧ ∀ σ : Equiv.Perm (Fin 3), x ∘ σ ≠ y := by
  refine ⟨![(1 : ℤ), 1, 1], ?_, ![(1 : ℤ), 1, 2], ?_, rfl, rfl, fun σ hσ ↦ ?_⟩
  · exact mem_positiveMarkoffTriples.mpr
      ⟨mem_markoffSet.mpr (by norm_num), fun j ↦ by fin_cases j <;> norm_num⟩
  · exact mem_positiveMarkoffTriples.mpr
      ⟨mem_markoffSet.mpr (by norm_num), fun j ↦ by fin_cases j <;> norm_num⟩
  · have h2 := congrFun hσ 2
    simp only [Function.comp_apply] at h2
    have h1 : ![(1 : ℤ), 1, 1] (σ 2) = 1 := by
      generalize σ 2 = k
      fin_cases k <;> rfl
    rw [h1] at h2
    norm_num at h2

end Markoff
