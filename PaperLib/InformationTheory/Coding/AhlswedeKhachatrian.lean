/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.Anticode

import PaperLib.Combinatorics.SetFamily.WeightedUnionIntersection

/-!
# The Ahlswede–Khachatrian Diametric Theorem for $q$-ary Hamming Spaces

This module formalizes the optimal parameter `TauCeti.akOptRadius`, codimension-one and
small-diameter exact cases, hypothesis-sharpness counterexamples, and the Ahlswede–Khachatrian
(1998) diametric theorem determining the exact maximum cardinality `TauCeti.maxAnticodeCard ι α d`
of a `d`-anticode in any `q`-ary Hamming space `ι → α` (`q ≥ 3`, `0 ≤ d < |ι|`):

1. **Optimal radius parameter and exact base cases**: defines
   `TauCeti.akOptRadius n q d := min (d / 2) ((n - d - 2) / (q - 2))`, establishes boundary
   evaluations and the lower bound
   `#(akAnticode n α d (akOptRadius n (Fintype.card α) d)) ≤ maxAnticodeCard (Fin n) α d`,
   proves the codimension-one identity
   `maxAnticodeCard ι α (Fintype.card ι - 1) = Fintype.card α ^ (Fintype.card ι - 1)` via
   group-valued difference projection, and matches `akAnticode` at `d = 0, 1, 2`.
2. **Hypothesis-sharpness counterexamples**: witnesses failure of the `akOptRadius` formula at
   `q = 2` (`Fin 4 → ZMod 2` at `d = 2` and `Fin 5 → ZMod 2` at `d = 3`) and at `d > n`
   (`Fin 2 → ZMod 3` at `d = 3`).
3. **Ahlswede–Khachatrian Diametric Theorem and unified corollaries**: proves
   `TauCeti.maxAnticodeCard_eq_of_le_sub_two` for `3 ≤ Fintype.card α` and
   `d + 2 ≤ Fintype.card ι` via `0`-down-shifting, support projection into an
   `(n - d)`-intersecting family weighted by `q - 1`, and the weighted Ahlswede–Khachatrian
   $t$-intersection theorem (`Finset.complPowCardSum_le_of_isTIntersecting`), together with
   explicit binomial-sum formulas, `akAnticode` attainment for all `0 ≤ d < n`, and the sharp
   upper bound `TauCeti.IsAnticode.card_le_of_le_sub_two`.

## Main definitions

- `TauCeti.akOptRadius`: optimal parameter `min (d / 2) ((n - d - 2) / (q - 2))` selecting the
  extremal Ahlswede–Khachatrian `d`-anticode family `akAnticode n α d r`.

## Main results

- `TauCeti.akOptRadius_def`, `TauCeti.akOptRadius_zero_right`, `TauCeti.akOptRadius_one_right`,
  `TauCeti.akOptRadius_eq_zero_of_le_add_two`, `TauCeti.akOptRadius_sub_one`,
  `TauCeti.akOptRadius_le_half`, `TauCeti.two_mul_akOptRadius_le`,
  `TauCeti.isAnticode_akAnticode_akOptRadius`,
  `TauCeti.card_akAnticode_akOptRadius_le_maxAnticodeCard`: radius bounds, anticode property,
  and lower bound.
- `TauCeti.maxAnticodeCard_sub_one`, `TauCeti.maxAnticodeCard_sub_one_eq_card_akAnticode`,
  `TauCeti.maxAnticodeCard_zero_eq_card_akAnticode`,
  `TauCeti.maxAnticodeCard_one_eq_card_akAnticode`,
  `TauCeti.maxAnticodeCard_two_eq_card_akAnticode`: codimension-one and small-diameter (`d = 0,
  1, 2`) exact attainment identities.
- `TauCeti.maxAnticodeCard_fin_four_zmod_two_two_ne_opt`,
  `TauCeti.maxAnticodeCard_fin_five_zmod_two_three_ne_opt`,
  `TauCeti.maxAnticodeCard_fin_two_zmod_three_three_ne_formula`: sharpness counterexamples for
  `3 ≤ Fintype.card α` and `d < Fintype.card ι`.
- `TauCeti.maxAnticodeCard_eq_of_le_sub_two`, `TauCeti.maxAnticodeCard_eq_sum_akOptRadius`,
  `TauCeti.maxAnticodeCard_eq_card_akAnticode_of_le_sub_two`,
  `TauCeti.maxAnticodeCard_eq_card_akAnticode_of_lt`,
  `TauCeti.maxAnticodeCard_eq_sum_akOptRadius_of_lt`, `TauCeti.IsAnticode.card_le_of_le_sub_two`:
  the Ahlswede–Khachatrian diametric theorem, unified `0 ≤ d < |ι|` formulations, and sharp
  anticode cardinality bound.

## References

- R. Ahlswede and L. H. Khachatrian, *The Diametric Theorem in Hamming Spaces—Optimal Anticodes*,
  Adv. in Appl. Math. **20** (1998), no. 4, 429–449, `doi:10.1006/aama.1998.0588`.
- G. Cohen, I. Honkala, S. Litsyn, and A. Lobstein, *Covering Codes*, North-Holland Mathematical
  Library **54**, North-Holland, Amsterdam, 1997, `doi:10.1016/s0924-6509(97)x8001-8`.
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library **16**, North-Holland, Amsterdam, 1977, ISBN 0-444-85193-3.

## Tags

coding theory, Hamming space, anticode, diametric theorem, Ahlswede-Khachatrian theorem
-/

public section

open Finset Function
open scoped FinsetFamily

namespace TauCeti

/-! ### 1. Optimal Ahlswede–Khachatrian parameter and exact base cases -/

section RadiusAndExactCases

/-- The optimal Ahlswede–Khachatrian parameter
`r = min ⌊d / 2⌋ ⌊(n - d - 2) / (q - 2)⌋` selecting the extremal `d`-anticode `K_r(n, d)` in a
`q`-ary Hamming space of length `n` when `0 ≤ d ≤ n - 2` and `q ≥ 3` (taking value `0` when
`d ≥ n - 1`). -/
@[expose] def akOptRadius (n q d : ℕ) : ℕ :=
  min (d / 2) ((n - d - 2) / (q - 2))

/-- Definitional expansion of `TauCeti.akOptRadius`. -/
theorem akOptRadius_def (n q d : ℕ) :
    akOptRadius n q d = min (d / 2) ((n - d - 2) / (q - 2)) := rfl

/-- At diameter `0`, `akOptRadius n q 0 = 0`. -/
@[simp]
theorem akOptRadius_zero_right (n q : ℕ) : akOptRadius n q 0 = 0 := by
  simp [akOptRadius]

/-- At diameter `1`, `akOptRadius n q 1 = 0`. -/
@[simp]
theorem akOptRadius_one_right (n q : ℕ) : akOptRadius n q 1 = 0 := by
  simp [akOptRadius]

/-- Whenever `n ≤ d + 2`, the second branch vanishes so `akOptRadius n q d = 0`. -/
@[simp]
theorem akOptRadius_eq_zero_of_le_add_two {n q d : ℕ} (h : n ≤ d + 2) :
    akOptRadius n q d = 0 := by
  have h0 : n - d - 2 = 0 := by omega
  simp [akOptRadius, h0]

/-- In codimension one (`d = n - 1`), `akOptRadius n q (n - 1) = 0`. -/
@[simp]
theorem akOptRadius_sub_one (n q : ℕ) : akOptRadius n q (n - 1) = 0 :=
  akOptRadius_eq_zero_of_le_add_two (by omega)

/-- The optimal radius `akOptRadius n q d` always satisfies `akOptRadius n q d ≤ d / 2`. -/
theorem akOptRadius_le_half (n q d : ℕ) : akOptRadius n q d ≤ d / 2 :=
  min_le_left _ _

/-- Twice `akOptRadius n q d` never exceeds `d`. -/
theorem two_mul_akOptRadius_le (n q d : ℕ) : 2 * akOptRadius n q d ≤ d := by
  have h := akOptRadius_le_half n q d
  omega

/-- For `d ≤ n`, `akAnticode n α d (akOptRadius n (Fintype.card α) d)` is a `d`-anticode in
`Fin n → α`. -/
theorem isAnticode_akAnticode_akOptRadius {n : ℕ} (α : Type*) [Fintype α] [DecidableEq α]
    [Zero α] {d : ℕ} (hd : d ≤ n) :
    IsAnticode (akAnticode n α d (akOptRadius n (Fintype.card α) d)) d :=
  isAnticode_akAnticode (two_mul_akOptRadius_le n (Fintype.card α) d) hd

/-- Lower bound: for `d ≤ n`, the Ahlswede–Khachatrian family at
`akOptRadius n (Fintype.card α) d` has cardinality at most `maxAnticodeCard (Fin n) α d`. -/
theorem card_akAnticode_akOptRadius_le_maxAnticodeCard {n : ℕ} (α : Type*) [Fintype α]
    [DecidableEq α] [Zero α] {d : ℕ} (hd : d ≤ n) :
    #(akAnticode n α d (akOptRadius n (Fintype.card α) d)) ≤ maxAnticodeCard (Fin n) α d :=
  card_le_maxAnticodeCard (isAnticode_akAnticode_akOptRadius α hd)

/-- **Codimension-one diametric identity**: for every finite coordinate set `ι` and nonempty finite
alphabet `α`, the maximum cardinality of a `(Fintype.card ι - 1)`-anticode in `ι → α` is
`Fintype.card α ^ (Fintype.card ι - 1)`. -/
theorem maxAnticodeCard_sub_one (ι α : Type*) [Fintype ι] [Fintype α] [DecidableEq α]
    [Nonempty α] :
    maxAnticodeCard ι α (Fintype.card ι - 1) = Fintype.card α ^ (Fintype.card ι - 1) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hι0 | hι_pos
  · simp [hι0, maxAnticodeCard_zero]
  · refine le_antisymm ?_ (pow_le_maxAnticodeCard (Nat.sub_le _ _))
    set m := Fintype.card ι - 1
    set q := Fintype.card α
    have hm : Fintype.card ι = m + 1 := by omega
    have hq : NeZero q := ⟨Fintype.card_ne_zero⟩
    let eι : Fin (m + 1) ≃ ι := (Fintype.equivFinOfCardEq hm).symm
    let eα : ZMod q ≃ α := Fintype.equivOfCardEq (by simp [q, ZMod.card])
    rw [← maxAnticodeCard_congr eι eα m, maxAnticodeCard_le_iff]
    intro A hA
    let proj : (Fin (m + 1) → ZMod q) → (Fin m → ZMod q) := fun x j ↦ x j.succ - x 0
    have hinj : Set.InjOn proj (A : Set (Fin (m + 1) → ZMod q)) := by
      intro x hx y hy hxy
      by_contra hne
      have h0 : x 0 ≠ y 0 := by
        intro h0eq
        apply hne
        ext i
        refine Fin.cases h0eq (fun j ↦ ?_) i
        have hj := congrFun hxy j
        dsimp only [proj] at hj
        exact sub_left_inj.mp (h0eq ▸ hj)
      have hall : ∀ i : Fin (m + 1), x i ≠ y i := by
        refine Fin.cases h0 fun j hjeq ↦ h0 ?_
        have hj := congrFun hxy j
        dsimp only [proj] at hj
        rw [hjeq] at hj
        exact sub_right_inj.mp hj
      have hfull : hammingDist x y = m + 1 := by
        rw [hammingDist, filter_true_of_mem fun i _ ↦ hall i, card_univ, Fintype.card_fin]
      have hle : hammingDist x y ≤ m := isAnticode_iff.mp hA x (mem_coe.mp hx) y (mem_coe.mp hy)
      omega
    calc #A = #(A.image proj) := (card_image_of_injOn hinj).symm
      _ ≤ #(Finset.univ : Finset (Fin m → ZMod q)) := card_le_card (subset_univ _)
      _ = q ^ m := by simp [ZMod.card]

/-- Codimension-one Ahlswede–Khachatrian attainment: for every `n : ℕ` and any finite alphabet `α`
with `[Zero α]`, `maxAnticodeCard (Fin n) α (n - 1)` equals
`#(akAnticode n α (n - 1) (akOptRadius n (Fintype.card α) (n - 1)))`. -/
theorem maxAnticodeCard_sub_one_eq_card_akAnticode (n : ℕ) (α : Type*) [Fintype α]
    [DecidableEq α] [Zero α] :
    maxAnticodeCard (Fin n) α (n - 1) =
      #(akAnticode n α (n - 1) (akOptRadius n (Fintype.card α) (n - 1))) := by
  have h1 := maxAnticodeCard_sub_one (Fin n) α
  rw [Fintype.card_fin] at h1
  rw [akOptRadius_sub_one, h1,
    card_akAnticode (d := n - 1) (i := 0) (Nat.zero_le _) (Nat.sub_le n 1),
    hammingBallVolume_def]
  simp

/-- Base case `d = 0`: `maxAnticodeCard (Fin n) α 0` coincides with
`#(akAnticode n α 0 (akOptRadius n (Fintype.card α) 0))`. -/
theorem maxAnticodeCard_zero_eq_card_akAnticode (n : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    [Zero α] :
    maxAnticodeCard (Fin n) α 0 =
      #(akAnticode n α 0 (akOptRadius n (Fintype.card α) 0)) := by
  rw [akOptRadius_zero_right, maxAnticodeCard_zero,
    card_akAnticode (d := 0) (i := 0) le_rfl (Nat.zero_le n), hammingBallVolume_def]
  simp

/-- Base case `d = 1`: for `1 ≤ n`, `maxAnticodeCard (Fin n) α 1` coincides with
`#(akAnticode n α 1 (akOptRadius n (Fintype.card α) 1))`. -/
theorem maxAnticodeCard_one_eq_card_akAnticode {n : ℕ} (hn : 1 ≤ n) (α : Type*) [Fintype α]
    [DecidableEq α] [Zero α] :
    maxAnticodeCard (Fin n) α 1 =
      #(akAnticode n α 1 (akOptRadius n (Fintype.card α) 1)) := by
  rw [akOptRadius_one_right, maxAnticodeCard_one (by simpa using hn),
    card_akAnticode (d := 1) (i := 0) (Nat.zero_le _) hn, hammingBallVolume_def]
  simp

/-- Base case `d = 2`: for `3 ≤ Fintype.card α` and `Fintype.card α + 2 ≤ n`, we have
`akOptRadius n (Fintype.card α) 2 = 1` and `maxAnticodeCard (Fin n) α 2` coincides with
`#(akAnticode n α 2 (akOptRadius n (Fintype.card α) 2))`. -/
theorem maxAnticodeCard_two_eq_card_akAnticode {n : ℕ} (α : Type*) [Fintype α] [DecidableEq α]
    [Zero α] (hα : 3 ≤ Fintype.card α) (hn : Fintype.card α + 2 ≤ n) :
    maxAnticodeCard (Fin n) α 2 =
      #(akAnticode n α 2 (akOptRadius n (Fintype.card α) 2)) := by
  have hr : akOptRadius n (Fintype.card α) 2 = 1 := by
    rw [akOptRadius_def]
    have h1 : 1 ≤ (n - 2 - 2) / (Fintype.card α - 2) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  rw [hr, maxAnticodeCard_two (by omega : 2 ≤ Fintype.card α) (by simpa using by omega),
    card_akAnticode (d := 2) (i := 1) le_rfl (by omega), hammingBallVolume_def,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [Fintype.card_fin, show n - 2 + 2 * 1 = n by omega, mul_comm]

end RadiusAndExactCases

/-! ### 2. Hypothesis-sharpness counterexamples -/

section SharpnessCounterexamples

/-- **Sharpness of `3 ≤ Fintype.card α` at even diameter**: on `Fin 4 → ZMod 2` (`q = 2 < 3`) at
`d = 2 ≤ 4 - 2`, `akOptRadius 4 2 2 = 0` yields `#(akAnticode 4 (ZMod 2) 2 0) = 4`, strictly
smaller than `maxAnticodeCard (Fin 4) (ZMod 2) 2 = 5`. -/
theorem maxAnticodeCard_fin_four_zmod_two_two_ne_opt :
    maxAnticodeCard (Fin 4) (ZMod 2) 2 ≠
      #(akAnticode 4 (ZMod 2) 2 (akOptRadius 4 (Fintype.card (ZMod 2)) 2)) := by
  have hmax : maxAnticodeCard (Fin 4) (ZMod 2) 2 = 5 := by
    have h := maxAnticodeCard_binary_even (ι := Fin 4) (α := ZMod 2) (by decide) (r := 1)
      (by decide)
    rw [Fintype.card_fin] at h
    exact h.trans (by decide)
  have hr : akOptRadius 4 (Fintype.card (ZMod 2)) 2 = 0 := by decide
  rw [hmax, hr, card_akAnticode (d := 2) (i := 0) (by decide) (by decide), hammingBallVolume_def]
  decide

/-- **Sharpness of `3 ≤ Fintype.card α` at odd diameter**: on `Fin 5 → ZMod 2` (`q = 2 < 3`) at
`d = 3 ≤ 5 - 2`, `akOptRadius 5 2 3 = 0` yields `#(akAnticode 5 (ZMod 2) 3 0) = 8`, strictly
smaller than `maxAnticodeCard (Fin 5) (ZMod 2) 3 = 10`. -/
theorem maxAnticodeCard_fin_five_zmod_two_three_ne_opt :
    maxAnticodeCard (Fin 5) (ZMod 2) 3 ≠
      #(akAnticode 5 (ZMod 2) 3 (akOptRadius 5 (Fintype.card (ZMod 2)) 3)) := by
  have hmax : maxAnticodeCard (Fin 5) (ZMod 2) 3 = 10 := by
    have h := maxAnticodeCard_binary_odd (ι := Fin 5) (α := ZMod 2) (by decide) (r := 1)
      (by decide)
    rw [Fintype.card_fin] at h
    exact h.trans (by decide)
  have hr : akOptRadius 5 (Fintype.card (ZMod 2)) 3 = 0 := by decide
  rw [hmax, hr, card_akAnticode (d := 3) (i := 0) (by decide) (by decide), hammingBallVolume_def]
  decide

/-- **Sharpness of `d + 2 ≤ Fintype.card ι` / `d < n`**: on the ternary space `Fin 2 → ZMod 3`
(`q = 3`, `n = 2`) at `d = 3 > n`, every subset is a `3`-anticode so
`maxAnticodeCard (Fin 2) (ZMod 3) 3 = 9`, whereas the `akOptRadius` formula evaluates to `27`. -/
theorem maxAnticodeCard_fin_two_zmod_three_three_ne_formula :
    maxAnticodeCard (Fin 2) (ZMod 3) 3 ≠
      Fintype.card (ZMod 3) ^ (3 - 2 * akOptRadius 2 (Fintype.card (ZMod 3)) 3) *
        hammingBallVolume (Fintype.card (ZMod 3))
          (2 - 3 + 2 * akOptRadius 2 (Fintype.card (ZMod 3)) 3)
          (akOptRadius 2 (Fintype.card (ZMod 3)) 3) := by
  have hmax : maxAnticodeCard (Fin 2) (ZMod 3) 3 = 9 := by
    refine le_antisymm ?_ ?_
    · rw [maxAnticodeCard_le_iff]
      intro A _
      exact (card_le_card (subset_univ A)).trans_eq (by simp [ZMod.card])
    · simpa [ZMod.card] using card_le_maxAnticodeCard
        (isAnticode_of_card_le (Finset.univ : Finset (Fin 2 → ZMod 3)) (d := 3) (by decide))
  have hr : akOptRadius 2 (Fintype.card (ZMod 3)) 3 = 0 := by decide
  rw [hmax, hr, hammingBallVolume_def]
  simp [ZMod.card]

end SharpnessCounterexamples

/-! ### 3. The Ahlswede–Khachatrian Diametric Theorem and unified corollaries -/

section DiametricTheorem

private lemma apply_ne_zero_of_update_notMem {n q : ℕ} [NeZero q]
    {C : Finset (Fin n → Fin q)} {x : Fin n → Fin q} {i : Fin n}
    (hx : x ∈ C) (hx0 : Function.update x i 0 ∉ C) : x i ≠ 0 := by
  intro h0
  apply hx0
  rwa [← h0, Function.update_eq_self]

private def zeroShift {n q : ℕ} [NeZero q] (i : Fin n) (a : Fin q)
    (C : Finset (Fin n → Fin q)) : Finset (Fin n → Fin q) :=
  C.image fun x ↦ if x i = a ∧ Function.update x i 0 ∉ C then Function.update x i 0 else x

private lemma zeroShift_injOn {n q : ℕ} [NeZero q] (i : Fin n) (a : Fin q)
    (C : Finset (Fin n → Fin q)) :
    Set.InjOn
      (fun x ↦ if x i = a ∧ Function.update x i 0 ∉ C then Function.update x i 0 else x)
      (C : Set (Fin n → Fin q)) := by
  intro x hx y hy hxy
  dsimp only at hxy
  split_ifs at hxy with hx1 hy1 hy2
  · funext j
    by_cases hj : j = i
    · exact hj ▸ hx1.1.trans hy1.1.symm
    · have := congrFun hxy j
      simpa [Function.update_of_ne hj] using this
  · exact False.elim (hx1.2 (hxy ▸ mem_coe.mp hy))
  · exact False.elim (hy2.2 (hxy.symm ▸ mem_coe.mp hx))
  · exact hxy

private lemma card_zeroShift {n q : ℕ} [NeZero q] (i : Fin n) (a : Fin q)
    (C : Finset (Fin n → Fin q)) :
    #(zeroShift i a C) = #C :=
  card_image_of_injOn (zeroShift_injOn i a C)

private lemma hammingDist_update_eq_of_ne_iff {n q : ℕ} (i : Fin n)
    (x y u v : Fin n → Fin q)
    (hother : ∀ j ≠ i, (x j ≠ y j ↔ u j ≠ v j))
    (hi : x i ≠ y i ↔ u i ≠ v i) :
    hammingDist x y = hammingDist u v := by
  rw [hammingDist, hammingDist]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and]
  by_cases hj : j = i
  · subst hj; exact hi
  · exact hother j hj

private lemma hammingDist_update_zero_le_of_isAnticode {n q d : ℕ} [NeZero q] (i : Fin n)
    (a : Fin q) {C : Finset (Fin n → Fin q)} (hC : IsAnticode C d)
    {x y : Fin n → Fin q} (hx : x ∈ C) (hy : y ∈ C)
    (hxi : x i = a) (hx0 : Function.update x i 0 ∉ C)
    (hnot : ¬ (y i = a ∧ Function.update y i 0 ∉ C)) :
    hammingDist (Function.update x i 0) y ≤ d := by
  rw [isAnticode_iff] at hC
  have ha0 : a ≠ 0 := hxi ▸ apply_ne_zero_of_update_notMem hx hx0
  by_cases hy0 : y i = 0
  · have hsub : (univ.filter fun j ↦ Function.update x i 0 j ≠ y j) ⊆
        univ.filter fun j ↦ x j ≠ y j := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_cases hji : j = i
      · subst hji; simp [hy0] at hj
      · simpa [Function.update_of_ne hji] using hj
    exact (card_le_card hsub).trans (hC x hx y hy)
  · by_cases hya : y i = a
    · have hy0_mem : Function.update y i 0 ∈ C := by tauto
      have hdist : hammingDist (Function.update x i 0) y =
          hammingDist x (Function.update y i 0) :=
        hammingDist_update_eq_of_ne_iff i _ _ _ _
          (fun j hj ↦ by simp [Function.update_of_ne hj])
          (by simp [hxi, hya, ha0, ha0.symm])
      exact hdist ▸ hC x hx _ hy0_mem
    · have hdist : hammingDist (Function.update x i 0) y = hammingDist x y :=
        hammingDist_update_eq_of_ne_iff i _ _ _ _
          (fun j hj ↦ by simp [Function.update_of_ne hj])
          (by rw [Function.update_self, hxi]; exact iff_of_true (Ne.symm hy0) (Ne.symm hya))
      exact hdist ▸ hC x hx y hy

private lemma isAnticode_zeroShift {n q d : ℕ} [NeZero q] (i : Fin n) (a : Fin q)
    {C : Finset (Fin n → Fin q)} (hC : IsAnticode C d) :
    IsAnticode (zeroShift i a C) d := by
  rw [isAnticode_iff]
  intro u hu v hv
  rcases mem_image.mp hu with ⟨x, hx, rfl⟩
  rcases mem_image.mp hv with ⟨y, hy, rfl⟩
  split_ifs with hx1 hy1 hy2
  · have hdist : hammingDist (Function.update x i 0) (Function.update y i 0) =
        hammingDist x y :=
      hammingDist_update_eq_of_ne_iff i _ _ _ _
        (fun j hj ↦ by simp [Function.update_of_ne hj])
        (by simp [hx1.1, hy1.1])
    exact hdist ▸ isAnticode_iff.mp hC x hx y hy
  · exact hammingDist_update_zero_le_of_isAnticode i a hC hx hy hx1.1 hx1.2 hy1
  · rw [hammingDist_comm]
    exact hammingDist_update_zero_le_of_isAnticode i a hC hy hx hy2.1 hy2.2 hx1
  · exact isAnticode_iff.mp hC x hx y hy

private def wordWeight {n q : ℕ} [NeZero q] (x : Fin n → Fin q) : ℕ :=
  #(univ.filter fun i : Fin n ↦ x i ≠ 0)

private def zeroWeight {n q : ℕ} [NeZero q] (C : Finset (Fin n → Fin q)) : ℕ :=
  ∑ x ∈ C, wordWeight x

private lemma wordWeight_update_zero_lt {n q : ℕ} [NeZero q] {x : Fin n → Fin q} {i : Fin n}
    (hxi : x i ≠ 0) :
    wordWeight (Function.update x i 0) < wordWeight x := by
  have hsub : (univ.filter fun j : Fin n ↦ Function.update x i 0 j ≠ 0) =
      (univ.filter fun j : Fin n ↦ x j ≠ 0).erase i := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have himem : i ∈ univ.filter fun j : Fin n ↦ x j ≠ 0 := mem_filter.mpr ⟨mem_univ i, hxi⟩
  rw [wordWeight, wordWeight, hsub, card_erase_of_mem himem]
  exact Nat.pred_lt (card_ne_zero.mpr ⟨i, himem⟩)

private lemma zeroWeight_zeroShift_lt {n q : ℕ} [NeZero q] {i : Fin n} {a : Fin q}
    {C : Finset (Fin n → Fin q)} {x₀ : Fin n → Fin q} (hx₀ : x₀ ∈ C)
    (hx₀i : x₀ i = a) (hx₀not : Function.update x₀ i 0 ∉ C) :
    zeroWeight (zeroShift i a C) < zeroWeight C := by
  rw [zeroWeight, zeroShift, sum_image (zeroShift_injOn i a C), zeroWeight]
  refine sum_lt_sum (fun x hx ↦ ?_) ⟨x₀, hx₀, ?_⟩
  · split_ifs with h
    · exact (wordWeight_update_zero_lt (apply_ne_zero_of_update_notMem hx h.2)).le
    · exact le_rfl
  · split_ifs with h
    · exact wordWeight_update_zero_lt (apply_ne_zero_of_update_notMem hx₀ hx₀not)
    · exact False.elim (h ⟨hx₀i, hx₀not⟩)

private lemma exists_zeroDownShifted_of_isAnticode {n q d : ℕ} [NeZero q]
    (C : Finset (Fin n → Fin q)) (hC : IsAnticode C d) :
    ∃ C' : Finset (Fin n → Fin q),
      #C' = #C ∧ IsAnticode C' d ∧ ∀ x ∈ C', ∀ i : Fin n, Function.update x i 0 ∈ C' := by
  let w := zeroWeight C
  have hw : zeroWeight C = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing C with
  | ind w ih =>
    by_cases hdown : ∀ x ∈ C, ∀ i : Fin n, Function.update x i 0 ∈ C
    · exact ⟨C, rfl, hC, hdown⟩
    · push Not at hdown
      rcases hdown with ⟨x₀, hx₀, i, hx₀not⟩
      have hlt : zeroWeight (zeroShift i (x₀ i) C) < w :=
        hw ▸ zeroWeight_zeroShift_lt hx₀ rfl hx₀not
      obtain ⟨C', hcard, hanti, hdown'⟩ :=
        ih _ hlt (zeroShift i (x₀ i) C) (isAnticode_zeroShift i (x₀ i) hC) rfl
      exact ⟨C', hcard.trans (card_zeroShift i (x₀ i) C), hanti, hdown'⟩

private lemma update_subset_zero_mem {n q : ℕ} [NeZero q] {C' : Finset (Fin n → Fin q)}
    (hdown : ∀ x ∈ C', ∀ i : Fin n, Function.update x i 0 ∈ C') :
    ∀ S : Finset (Fin n), ∀ x ∈ C', (fun i ↦ if i ∈ S then 0 else x i) ∈ C' := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro x hx
    simpa using hx
  | insert a S _ ih =>
    intro x hx
    have hx' := ih x hx
    have heq : Function.update (fun i ↦ if i ∈ S then 0 else x i) a 0 =
        fun i ↦ if i ∈ insert a S then 0 else x i := by
      funext i
      by_cases hi : i = a
      · subst hi; simp
      · simp [hi]
    rw [← heq]
    exact hdown _ hx' a

private def wordSupp {n q : ℕ} [NeZero q] (x : Fin n → Fin q) : Finset (Fin n) :=
  univ.filter fun i ↦ x i ≠ 0

private lemma isTIntersecting_compls_image_wordSupp {n q d : ℕ} [NeZero q] (hd : d ≤ n)
    {C' : Finset (Fin n → Fin q)} (hC'anti : IsAnticode C' d)
    (hC'down : ∀ x ∈ C', ∀ i : Fin n, Function.update x i 0 ∈ C') :
    (((C'.image wordSupp)ᶜˢ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).IsTIntersecting
      (n - d) := by
  rw [Set.isTIntersecting_iff]
  intro A hA B hB
  rw [mem_coe, mem_compls] at hA hB
  obtain ⟨x, hx, hAx⟩ := mem_image.mp hA
  obtain ⟨y, hy, hBy⟩ := mem_image.mp hB
  let S : Finset (Fin n) := univ.filter fun i ↦ x i = y i
  let z : Fin n → Fin q := fun i ↦ if i ∈ S then 0 else x i
  have hz : z ∈ C' := update_subset_zero_mem hC'down S x hx
  have hsub : wordSupp x ∪ wordSupp y ⊆ univ.filter fun i ↦ z i ≠ y i := by
    intro i hi
    simp only [mem_union, wordSupp, mem_filter, mem_univ, true_and] at hi ⊢
    by_cases hxy : x i = y i
    · have hiS : i ∈ S := mem_filter.mpr ⟨mem_univ i, hxy⟩
      have hzi : z i = 0 := by simp [z, hiS]
      rw [hzi]
      intro h0
      rcases hi with hx0 | hy0
      · exact hx0 (hxy.trans h0.symm)
      · exact hy0 h0.symm
    · have hiS : i ∉ S := fun h ↦ hxy (mem_filter.mp h).2
      have hzi : z i = x i := by simp [z, hiS]
      rwa [hzi]
  have hunion : #(wordSupp x ∪ wordSupp y) ≤ d :=
    (card_le_card hsub).trans (isAnticode_iff.mp hC'anti z hz y hy)
  have hAB : A ∩ B = (wordSupp x ∪ wordSupp y)ᶜ := by
    rw [compl_union, hAx, hBy, compl_compl, compl_compl]
  rw [hAB, card_compl, Fintype.card_fin]
  omega

private lemma card_le_powCardSum_image_wordSupp {n q : ℕ} [NeZero q]
    (C' : Finset (Fin n → Fin q)) :
    #C' ≤ Finset.powCardSum (q - 1) (C'.image wordSupp) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := wordSupp) (t := C'.image wordSupp)
    (fun x hx ↦ mem_image_of_mem wordSupp hx), Finset.powCardSum_def]
  refine sum_le_sum fun S _ ↦ ?_
  have hsub : C'.filter (fun x ↦ wordSupp x = S) ⊆ Fintype.piFinset fun i : Fin n ↦
      if i ∈ S then (univ : Finset (Fin q)).erase 0 else {0} := by
    intro x hx
    rw [mem_filter] at hx
    rw [Fintype.mem_piFinset]
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, mem_erase, mem_univ, and_true]
      have hi' : i ∈ wordSupp x := hx.2.symm ▸ hi
      exact (mem_filter.mp hi').2
    · simp only [hi, ↓reduceIte, mem_singleton]
      by_contra hne
      have hi' : i ∈ wordSupp x := mem_filter.mpr ⟨mem_univ i, hne⟩
      exact hi (hx.2 ▸ hi')
  refine (card_le_card hsub).trans_eq ?_
  rw [Fintype.card_piFinset]
  have hterm : ∀ i : Fin n,
      #(if i ∈ S then (univ : Finset (Fin q)).erase 0 else {0}) =
        if i ∈ S then q - 1 else 1 := by
    intro i
    split_ifs <;> simp [card_erase_of_mem (mem_univ (0 : Fin q))]
  simp_rw [hterm, prod_ite, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter, prod_const]

private lemma card_le_of_isAnticode_fin {n q d : ℕ} (hq : 3 ≤ q) (hd : d + 2 ≤ n)
    {C : Finset (Fin n → Fin q)} (hC : IsAnticode C d) :
    #C ≤ q ^ (d - 2 * akOptRadius n q d) *
      hammingBallVolume q (n - d + 2 * akOptRadius n q d) (akOptRadius n q d) := by
  have hq0 : NeZero q := ⟨by omega⟩
  -- Step 1: Pass to a `0`-down-closed `d`-anticode `C'` of the same cardinality.
  obtain ⟨C', hC'card, hC'anti, hC'down⟩ := exists_zeroDownShifted_of_isAnticode C hC
  let ℱ : Finset (Finset (Fin n)) := C'.image wordSupp
  let L : Finset (Finset (Fin n)) := ℱᶜˢ
  -- Step 2: Complement supports form an `(n - d)`-intersecting family `L`.
  have hL_int : (L : Set (Finset (Fin n))).IsTIntersecting (n - d) :=
    isTIntersecting_compls_image_wordSupp (by omega) hC'anti hC'down
  -- Step 3: Bound `#C'` by `powCardSum (q - 1) ℱ` and apply the weighted AK theorem.
  have hC'_le : #C' ≤ Finset.powCardSum (q - 1) ℱ := card_le_powCardSum_image_wordSupp C'
  have hpow_compl : Finset.powCardSum (q - 1) ℱ = Finset.complPowCardSum (q - 1) L :=
    (Finset.complPowCardSum_compls (q - 1) ℱ).symm
  have hwi := Finset.complPowCardSum_le_of_isTIntersecting (α := Fin n) (w := q - 1) (t := n - d)
    (by omega) (by rw [Fintype.card_fin]; omega) hL_int
  rw [Fintype.card_fin] at hwi
  have hr_eq : Finset.akWeightedOptRadius n (q - 1) (n - d) = akOptRadius n q d := by
    rw [Finset.akWeightedOptRadius_def, akOptRadius_def,
      show n - (n - d) = d by omega, show q - 1 - 1 = q - 2 by omega]
  have h2r : 2 * akOptRadius n q d ≤ d := two_mul_akOptRadius_le n q d
  rw [hr_eq, show q - 1 + 1 = q by omega,
    show n - (n - d + 2 * akOptRadius n q d) = d - 2 * akOptRadius n q d by omega,
    ← hammingBallVolume_def] at hwi
  exact hC'card.symm.trans_le (hC'_le.trans (hpow_compl ▸ hwi))

/-- **Ahlswede–Khachatrian Diametric Theorem** (Ahlswede & Khachatrian, 1998, Theorem 1): for every
finite coordinate set `ι`, every finite alphabet `α` of cardinality `q = Fintype.card α ≥ 3`, and
every diameter `d` with `d + 2 ≤ Fintype.card ι` (i.e. `0 ≤ d ≤ n - 2`), the maximum cardinality
of a `d`-anticode in `ι → α` equals
`q ^ (d - 2 * r) * hammingBallVolume q (n - d + 2 * r) r`, where
`r = akOptRadius n q d = min (d / 2) ((n - d - 2) / (q - 2))` and `n = Fintype.card ι`. -/
theorem maxAnticodeCard_eq_of_le_sub_two {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] {d : ℕ} (hα : 3 ≤ Fintype.card α) (hd : d + 2 ≤ Fintype.card ι) :
    maxAnticodeCard ι α d =
      Fintype.card α ^ (d - 2 * akOptRadius (Fintype.card ι) (Fintype.card α) d) *
        hammingBallVolume (Fintype.card α)
          (Fintype.card ι - d + 2 * akOptRadius (Fintype.card ι) (Fintype.card α) d)
          (akOptRadius (Fintype.card ι) (Fintype.card α) d) := by
  set n := Fintype.card ι
  set q := Fintype.card α
  have hq0 : NeZero q := ⟨by omega⟩
  let eι : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let eα : Fin q ≃ α := (Fintype.equivFin α).symm
  rw [← maxAnticodeCard_congr eι eα d]
  refine le_antisymm ?_ ?_
  · rw [maxAnticodeCard_le_iff]
    intro C hC
    exact card_le_of_isAnticode_fin hα hd hC
  · have hlb := card_akAnticode_akOptRadius_le_maxAnticodeCard (Fin q) (n := n) (d := d) (by omega)
    rwa [card_akAnticode (two_mul_akOptRadius_le n (Fintype.card (Fin q)) d) (by omega),
      Fintype.card_fin] at hlb

/-- Explicit binomial-sum form of the Ahlswede–Khachatrian diametric theorem when
`3 ≤ Fintype.card α` and `d + 2 ≤ Fintype.card ι`. -/
theorem maxAnticodeCard_eq_sum_akOptRadius {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {d : ℕ} (hα : 3 ≤ Fintype.card α) (hd : d + 2 ≤ Fintype.card ι) :
    maxAnticodeCard ι α d =
      Fintype.card α ^ (d - 2 * akOptRadius (Fintype.card ι) (Fintype.card α) d) *
        ∑ j ∈ Finset.range (akOptRadius (Fintype.card ι) (Fintype.card α) d + 1),
          (Fintype.card ι - d +
              2 * akOptRadius (Fintype.card ι) (Fintype.card α) d).choose j *
            (Fintype.card α - 1) ^ j := by
  rw [maxAnticodeCard_eq_of_le_sub_two hα hd, hammingBallVolume_def]

/-- **Attainment by `akAnticode` for `d + 2 ≤ n`**: when `3 ≤ Fintype.card α` and `d + 2 ≤ n`,
the Ahlswede–Khachatrian family `akAnticode n α d (akOptRadius n (Fintype.card α) d)` achieves the
maximum `d`-anticode cardinality in `Fin n → α`. -/
theorem maxAnticodeCard_eq_card_akAnticode_of_le_sub_two {n : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] [Zero α] {d : ℕ} (hα : 3 ≤ Fintype.card α) (hd : d + 2 ≤ n) :
    maxAnticodeCard (Fin n) α d =
      #(akAnticode n α d (akOptRadius n (Fintype.card α) d)) := by
  have h1 := maxAnticodeCard_eq_of_le_sub_two (ι := Fin n) hα (by simpa using hd)
  rw [Fintype.card_fin] at h1
  exact h1.trans (card_akAnticode (two_mul_akOptRadius_le n (Fintype.card α) d) (by omega)).symm

/-- **Unified Ahlswede–Khachatrian Diametric Theorem for all `0 ≤ d < n`**: when
`3 ≤ Fintype.card α` and `d < n`, `maxAnticodeCard (Fin n) α d` equals
`#(akAnticode n α d (akOptRadius n (Fintype.card α) d))` (combining the `0 ≤ d ≤ n - 2` case with
the codimension-one theorem at `d = n - 1`). -/
theorem maxAnticodeCard_eq_card_akAnticode_of_lt {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    [Zero α] {d : ℕ} (hα : 3 ≤ Fintype.card α) (hd : d < n) :
    maxAnticodeCard (Fin n) α d =
      #(akAnticode n α d (akOptRadius n (Fintype.card α) d)) := by
  rcases le_or_gt (d + 2) n with hd2 | hd1
  · exact maxAnticodeCard_eq_card_akAnticode_of_le_sub_two hα hd2
  · have heq : d = n - 1 := by omega
    subst heq
    exact maxAnticodeCard_sub_one_eq_card_akAnticode n α

/-- **Unified Ahlswede–Khachatrian binomial-sum formula for all `0 ≤ d < |ι|`**: for `3 ≤ |α|` and
`d < |ι|`, `maxAnticodeCard ι α d` equals
`|α| ^ (d - 2 * r) * ∑_{j = 0}^r C(|ι| - d + 2 * r, j) * (|α| - 1) ^ j` at
`r = akOptRadius |ι| |α| d` (extending `maxAnticodeCard_eq_sum_akOptRadius` to `d = |ι| - 1` via
the codimension-one theorem). -/
theorem maxAnticodeCard_eq_sum_akOptRadius_of_lt {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] {d : ℕ} (hα : 3 ≤ Fintype.card α) (hd : d < Fintype.card ι) :
    maxAnticodeCard ι α d =
      Fintype.card α ^ (d - 2 * akOptRadius (Fintype.card ι) (Fintype.card α) d) *
        ∑ j ∈ Finset.range (akOptRadius (Fintype.card ι) (Fintype.card α) d + 1),
          (Fintype.card ι - d +
              2 * akOptRadius (Fintype.card ι) (Fintype.card α) d).choose j *
            (Fintype.card α - 1) ^ j := by
  rcases le_or_gt (d + 2) (Fintype.card ι) with hd2 | hd1
  · exact maxAnticodeCard_eq_sum_akOptRadius hα hd2
  · have heq : d = Fintype.card ι - 1 := by omega
    have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    subst heq
    rw [maxAnticodeCard_sub_one, akOptRadius_sub_one]
    simp

/-- Sharp Ahlswede–Khachatrian cardinality upper bound for any `d`-anticode `A ⊆ ι → α` when
`3 ≤ Fintype.card α` and `d + 2 ≤ Fintype.card ι`. -/
theorem IsAnticode.card_le_of_le_sub_two {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {A : Finset (ι → α)} {d : ℕ} (hA : IsAnticode A d) (hα : 3 ≤ Fintype.card α)
    (hd : d + 2 ≤ Fintype.card ι) :
    #A ≤ Fintype.card α ^ (d - 2 * akOptRadius (Fintype.card ι) (Fintype.card α) d) *
      hammingBallVolume (Fintype.card α)
        (Fintype.card ι - d + 2 * akOptRadius (Fintype.card ι) (Fintype.card α) d)
        (akOptRadius (Fintype.card ι) (Fintype.card α) d) :=
  (card_le_maxAnticodeCard hA).trans_eq (maxAnticodeCard_eq_of_le_sub_two hα hd)

end DiametricTheorem

end TauCeti
