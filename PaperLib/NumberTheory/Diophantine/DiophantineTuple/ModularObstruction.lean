module

public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.Basic
public import PaperLib.NumberTheory.SmoothNumbers.Pell

import Mathlib.Data.Nat.Squarefree

/-!
# Modular Residue Rigidity, Zero-Shift Classification, and Square-Product Finiteness

This module establishes the modulo-$4$ and modulo-$8$ residue rigidity of $D(n)$-sets across the
shift classes $n \equiv 1 \pmod{4}$, $n \equiv 1 \pmod{8}$, $n \equiv 5 \pmod{8}$,
$n \equiv 3 \pmod{4}$, and $n \equiv 0 \pmod{4}$, the complete squarefree-core classification of
$D(0)$-sets, and the extension finiteness of square-product $D(n)$-pairs when $n \ne 0$ (with the
sharp $n = 5$ uniqueness and quadruple-impossibility theorems for $\{1, 4\}$).

## Main declarations

- `PaperLib.Finset.IsDiophantineSet.not_odd_of_emod_four_eq_two_of_emod_four_eq_one`,
  `PaperLib.Finset.IsDiophantineSet.not_exists_emod_four_eq_two_and_odd_of_emod_four_eq_one`,
  `PaperLib.Finset.IsDiophantineSet.card_filter_emod_four_eq_one_le_one_of_emod_four_eq_one`,
  `PaperLib.Finset.IsDiophantineSet.card_filter_emod_four_eq_three_le_one_of_emod_four_eq_one`:
  modulo-$4$ residue bounds when $n \equiv 1 \pmod{4}$.
- `PaperLib.Finset.IsDiophantineSet.not_odd_of_emod_four_eq_two_of_emod_eight_eq_one`,
  `PaperLib.Finset.IsDiophantineSet.not_exists_emod_four_eq_two_and_odd_of_emod_eight_eq_one`,
  `PaperLib.Finset.IsDiophantineSet.card_filter_emod_four_eq_one_le_one_of_emod_eight_eq_one`,
  `PaperLib.Finset.IsDiophantineSet.card_filter_emod_four_eq_two_le_one_of_emod_eight_eq_one`,
  `PaperLib.Finset.IsDiophantineSet.card_filter_emod_four_eq_three_le_one_of_emod_eight_eq_one`,
  `PaperLib.Finset.IsDiophantineSet.card_filter_not_four_dvd_le_two_of_emod_eight_eq_one`,
  `PaperLib.Finset.IsDiophantineSet.card_le_card_filter_four_dvd_add_two_of_emod_eight_eq_one`,
  `PaperLib.Finset.IsDiophantineSet.card_sub_two_le_card_filter_four_dvd_of_emod_eight_eq_one`
  (and `Int.ModEq` counterparts): modulo-$4$ and modulo-$8$ residue bounds when
  $n \equiv 1 \pmod{8}$.
- `PaperLib.Finset.IsDiophantineTuple.two_le_card_filter_four_dvd_of_one`,
  `PaperLib.Finset.isDiophantineTuple_two_four_twelve_420`,
  `PaperLib.Finset.card_filter_fermat_residues`,
  `PaperLib.Finset.card_filter_two_four_twelve_420_residues`:
  at least two multiples of $4$ in every classical $D(1)$-quadruple ($Q_1 = \{1, 3, 8, 120\}$,
  $Q_2 = \{2, 4, 12, 420\}$).
- `PaperLib.Finset.isDiophantineTuple_two_ten_22`,
  `PaperLib.Finset.emod_four_eq_two_of_mem_two_ten_22`,
  `PaperLib.Finset.card_filter_not_four_dvd_two_ten_22`:
  sharpness witness $\{2, 10, 22\}$ for $D(5)$ ($5 \equiv 5 \pmod{8}$).
- `PaperLib.Finset.IsDiophantineSet.not_four_dvd_of_emod_four_eq_three`,
  `PaperLib.Finset.IsDiophantineSet.card_filter_even_le_one_of_emod_four_eq_three`,
  `PaperLib.Finset.IsDiophantineSet.emod_four_eq_two_of_even_of_emod_four_eq_three`,
  `PaperLib.Finset.IsDiophantineSet.emod_four_eq_of_odd_of_emod_four_eq_three`,
  `PaperLib.Finset.IsDiophantineSet.mod_four_rigidity_of_emod_four_eq_three` (and `Int.ModEq`
  counterparts): modulo-$4$ residue structure of $D(n)$-sets when $n \equiv 3 \pmod{4}$.
- `PaperLib.Finset.IsDiophantineSet.even_or_not_emod_four_eq_two_of_emod_four_eq_zero`,
  `PaperLib.Finset.IsDiophantineSet.even_or_not_emod_four_eq_two_of_modEq_four_zero`:
  modulo-$4$ dichotomy for $D(n)$-sets when $n \equiv 0 \pmod{4}$.
- `PaperLib.Nat.existsUnique_squarefree_mul_sq`,
  `PaperLib.Nat.isSquare_mul_iff_squarefreeCore_eq`,
  `PaperLib.Finset.isDiophantineSet_zero_image_mul_sq`,
  `PaperLib.Finset.isDiophantineSet_zero_iff_of_nonempty`,
  `PaperLib.Finset.isDiophantineSet_zero_iff_of_two_le_card`,
  `PaperLib.Finset.isDiophantineTuple_zero_image_Icc_sq`:
  unique positive squarefree-core decomposition and complete classification of $D(0)$-sets.
- `PaperLib.Int.mul_sub_mul_add_eq_of_sq_prod`,
  `PaperLib.Int.mul_sub_mul_add_ne_zero_of_sq_prod`,
  `PaperLib.Finset.exists_nat_sq_factor_eq_of_isDiophantineTuple_triple`,
  `PaperLib.Finset.finite_isDiophantineTuple_triple_of_mul_eq_sq`,
  `PaperLib.Finset.isDiophantineTuple_one_four_iff`,
  `PaperLib.Finset.isDiophantineTuple_five_three_superset_one_four_iff`,
  `PaperLib.Finset.not_exists_isDiophantineTuple_five_four_superset_one_four`:
  difference-of-squares obstruction, finiteness of extensions of square-product $D(n)$-pairs for
  $n \ne 0$, uniqueness of $\{1, 4, 11\}$ at $n = 5$, and non-extendability of $\{1, 4\}$ to a
  $D(5)$-quadruple.
-/

public section

/-! ### Residue rigidity modulo 4 and 8 across shift classes -/

namespace PaperLib.Finset

private lemma int_mul_self_emod_four (r : ℤ) : (r * r) % 4 = 0 ∨ (r * r) % 4 = 1 := by
  rcases (by omega : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3) with h | h | h | h <;>
    rw [Int.mul_emod, h] <;> decide

private lemma int_mul_self_emod_eight (r : ℤ) :
    (r * r) % 8 = 0 ∨ (r * r) % 8 = 1 ∨ (r * r) % 8 = 4 := by
  rcases (by omega :
      r % 8 = 0 ∨ r % 8 = 1 ∨ r % 8 = 2 ∨ r % 8 = 3 ∨
        r % 8 = 4 ∨ r % 8 = 5 ∨ r % 8 = 6 ∨ r % 8 = 7) with
      h | h | h | h | h | h | h | h <;>
    rw [Int.mul_emod, h] <;> decide

private lemma not_isSquare_of_emod_four {z : ℤ} (hz : z % 4 = 2 ∨ z % 4 = 3) : ¬ IsSquare z := by
  rintro ⟨r, rfl⟩
  have hr := int_mul_self_emod_four r
  omega

private lemma not_isSquare_of_emod_eight_eq_five {z : ℤ} (hz : z % 8 = 5) : ¬ IsSquare z := by
  rintro ⟨r, rfl⟩
  have hr := int_mul_self_emod_eight r
  omega

section ResidueRigidity

variable {S : Finset ℕ} {n : ℤ}

/-- If $n \bmod 4 = 1$ and $S$ is a $D(n)$-set containing an element $a \equiv 2 \pmod{4}$, then no
element of $S$ is odd. -/
theorem IsDiophantineSet.not_odd_of_emod_four_eq_two_of_emod_four_eq_one
    (hS : IsDiophantineSet S n) (hn : n % 4 = 1) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (ha4 : a % 4 = 2) : ¬ Odd b := by
  intro hb_odd
  have hb2 : b % 2 = 1 := Nat.odd_iff.mp hb_odd
  refine not_isSquare_of_emod_four (Or.inr ?_) (hS.isSquare_of_ne ha hb (by omega))
  have haZ : (a : ℤ) % 4 = 2 := by omega
  rw [Int.add_emod, Int.mul_emod, haZ, hn]
  rcases (by omega : (b : ℤ) % 4 = 1 ∨ (b : ℤ) % 4 = 3) with hbZ | hbZ <;> rw [hbZ] <;> decide

/-- If $n \bmod 8 = 1$ and $S$ is a $D(n)$-set containing an element $a \equiv 2 \pmod{4}$, then no
element of $S$ is odd. -/
theorem IsDiophantineSet.not_odd_of_emod_four_eq_two_of_emod_eight_eq_one
    (hS : IsDiophantineSet S n) (hn : n % 8 = 1) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (ha4 : a % 4 = 2) : ¬ Odd b :=
  hS.not_odd_of_emod_four_eq_two_of_emod_four_eq_one (by omega) ha hb ha4

/-- Modulo-$8$ `Int.ModEq` form: if $n \equiv 1 \pmod{8}$ and $S$ is a $D(n)$-set containing an
element $a \equiv 2 \pmod{4}$, then no element of $S$ is odd. -/
theorem IsDiophantineSet.not_odd_of_emod_four_eq_two_of_modEq_eight
    (hS : IsDiophantineSet S n) (hn : n ≡ 1 [ZMOD 8]) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (ha4 : a % 4 = 2) : ¬ Odd b :=
  hS.not_odd_of_emod_four_eq_two_of_emod_eight_eq_one hn ha hb ha4

/-- When $n \bmod 4 = 1$, a $D(n)$-set cannot contain both an element congruent to $2 \pmod{4}$ and
an odd element. -/
theorem IsDiophantineSet.not_exists_emod_four_eq_two_and_odd_of_emod_four_eq_one
    (hS : IsDiophantineSet S n) (hn : n % 4 = 1) :
    ¬ ((∃ a ∈ S, a % 4 = 2) ∧ ∃ b ∈ S, Odd b) := by
  rintro ⟨⟨a, ha, ha4⟩, ⟨b, hb, hb_odd⟩⟩
  exact hS.not_odd_of_emod_four_eq_two_of_emod_four_eq_one hn ha hb ha4 hb_odd

/-- When $n \bmod 8 = 1$, a $D(n)$-set cannot contain both an element congruent to $2 \pmod{4}$ and
an odd element. -/
theorem IsDiophantineSet.not_exists_emod_four_eq_two_and_odd_of_emod_eight_eq_one
    (hS : IsDiophantineSet S n) (hn : n % 8 = 1) :
    ¬ ((∃ a ∈ S, a % 4 = 2) ∧ ∃ b ∈ S, Odd b) :=
  hS.not_exists_emod_four_eq_two_and_odd_of_emod_four_eq_one (by omega)

/-- Modulo-$8$ `Int.ModEq` form: when $n \equiv 1 \pmod{8}$, a $D(n)$-set cannot contain both an
element congruent to $2 \pmod{4}$ and an odd element. -/
theorem IsDiophantineSet.not_exists_emod_four_eq_two_and_odd_of_modEq_eight
    (hS : IsDiophantineSet S n) (hn : n ≡ 1 [ZMOD 8]) :
    ¬ ((∃ a ∈ S, a % 4 = 2) ∧ ∃ b ∈ S, Odd b) :=
  hS.not_exists_emod_four_eq_two_and_odd_of_emod_eight_eq_one hn

private lemma card_filter_emod_four_odd_le_one
    (hS : IsDiophantineSet S n) (hn : n % 4 = 1) {j : ℕ} (hj : j = 1 ∨ j = 3) :
    (S.filter fun x ↦ x % 4 = j).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  by_contra hab
  obtain ⟨haS, ha4⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbS, hb4⟩ := Finset.mem_filter.mp hb
  refine not_isSquare_of_emod_four (Or.inl ?_) (hS.isSquare_of_ne haS hbS hab)
  have haZ : (a : ℤ) % 4 = j := by omega
  have hbZ : (b : ℤ) % 4 = j := by omega
  rw [Int.add_emod, Int.mul_emod, haZ, hbZ, hn]
  rcases hj with rfl | rfl <;> decide

/-- When $n \bmod 4 = 1$, a $D(n)$-set contains at most one element congruent to $1 \pmod{4}$. -/
theorem IsDiophantineSet.card_filter_emod_four_eq_one_le_one_of_emod_four_eq_one
    (hS : IsDiophantineSet S n) (hn : n % 4 = 1) : (S.filter fun x ↦ x % 4 = 1).card ≤ 1 :=
  card_filter_emod_four_odd_le_one hS hn (Or.inl rfl)

/-- When $n \bmod 8 = 1$, a $D(n)$-set contains at most one element congruent to $1 \pmod{4}$. -/
theorem IsDiophantineSet.card_filter_emod_four_eq_one_le_one_of_emod_eight_eq_one
    (hS : IsDiophantineSet S n) (hn : n % 8 = 1) : (S.filter fun x ↦ x % 4 = 1).card ≤ 1 :=
  hS.card_filter_emod_four_eq_one_le_one_of_emod_four_eq_one (by omega)

/-- When $n \equiv 1 \pmod{8}$, a $D(n)$-set has at most one element congruent to $1 \pmod{4}$. -/
theorem IsDiophantineSet.card_filter_emod_four_eq_one_le_one_of_modEq_eight
    (hS : IsDiophantineSet S n) (hn : n ≡ 1 [ZMOD 8]) : (S.filter fun x ↦ x % 4 = 1).card ≤ 1 :=
  hS.card_filter_emod_four_eq_one_le_one_of_emod_eight_eq_one hn

/-- When $n \bmod 8 = 1$, a $D(n)$-set contains at most one element congruent to $2 \pmod{4}$. -/
theorem IsDiophantineSet.card_filter_emod_four_eq_two_le_one_of_emod_eight_eq_one
    (hS : IsDiophantineSet S n) (hn : n % 8 = 1) : (S.filter fun x ↦ x % 4 = 2).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  by_contra hab
  obtain ⟨haS, ha4⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbS, hb4⟩ := Finset.mem_filter.mp hb
  refine not_isSquare_of_emod_eight_eq_five ?_ (hS.isSquare_of_ne haS hbS hab)
  rw [Int.add_emod, Int.mul_emod, hn]
  rcases (by omega : (a : ℤ) % 8 = 2 ∨ (a : ℤ) % 8 = 6) with ha8 | ha8 <;>
    rcases (by omega : (b : ℤ) % 8 = 2 ∨ (b : ℤ) % 8 = 6) with hb8 | hb8 <;>
    rw [ha8, hb8] <;> decide

/-- When $n \equiv 1 \pmod{8}$, a $D(n)$-set has at most one element congruent to $2 \pmod{4}$. -/
theorem IsDiophantineSet.card_filter_emod_four_eq_two_le_one_of_modEq_eight
    (hS : IsDiophantineSet S n) (hn : n ≡ 1 [ZMOD 8]) : (S.filter fun x ↦ x % 4 = 2).card ≤ 1 :=
  hS.card_filter_emod_four_eq_two_le_one_of_emod_eight_eq_one hn

/-- When $n \bmod 4 = 1$, a $D(n)$-set contains at most one element congruent to $3 \pmod{4}$. -/
theorem IsDiophantineSet.card_filter_emod_four_eq_three_le_one_of_emod_four_eq_one
    (hS : IsDiophantineSet S n) (hn : n % 4 = 1) : (S.filter fun x ↦ x % 4 = 3).card ≤ 1 :=
  card_filter_emod_four_odd_le_one hS hn (Or.inr rfl)

/-- When $n \bmod 8 = 1$, a $D(n)$-set contains at most one element congruent to $3 \pmod{4}$. -/
theorem IsDiophantineSet.card_filter_emod_four_eq_three_le_one_of_emod_eight_eq_one
    (hS : IsDiophantineSet S n) (hn : n % 8 = 1) : (S.filter fun x ↦ x % 4 = 3).card ≤ 1 :=
  hS.card_filter_emod_four_eq_three_le_one_of_emod_four_eq_one (by omega)

/-- When $n \equiv 1 \pmod{8}$, a $D(n)$-set has at most one element congruent to $3 \pmod{4}$. -/
theorem IsDiophantineSet.card_filter_emod_four_eq_three_le_one_of_modEq_eight
    (hS : IsDiophantineSet S n) (hn : n ≡ 1 [ZMOD 8]) : (S.filter fun x ↦ x % 4 = 3).card ≤ 1 :=
  hS.card_filter_emod_four_eq_three_le_one_of_emod_eight_eq_one hn

/-- When $n \bmod 8 = 1$, at most two elements of a $D(n)$-set fail to be divisible by $4$. -/
theorem IsDiophantineSet.card_filter_not_four_dvd_le_two_of_emod_eight_eq_one
    (hS : IsDiophantineSet S n) (hn : n % 8 = 1) : (S.filter fun x ↦ ¬ 4 ∣ x).card ≤ 2 := by
  by_cases h2 : ∃ a ∈ S, a % 4 = 2
  · obtain ⟨a, haS, ha4⟩ := h2
    have hsub : (S.filter fun x ↦ ¬ 4 ∣ x) ⊆ S.filter fun x ↦ x % 4 = 2 := by
      intro x hx
      obtain ⟨hxS, hx4⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
      have hnot_odd : ¬ Odd x :=
        hS.not_odd_of_emod_four_eq_two_of_emod_eight_eq_one hn haS hxS ha4
      rw [Nat.odd_iff] at hnot_odd
      omega
    exact (Finset.card_le_card hsub).trans
      ((hS.card_filter_emod_four_eq_two_le_one_of_emod_eight_eq_one hn).trans (by decide))
  · push Not at h2
    have hsub : (S.filter fun x ↦ ¬ 4 ∣ x) ⊆
        (S.filter fun x ↦ x % 4 = 1) ∪ (S.filter fun x ↦ x % 4 = 3) := by
      intro x hx
      obtain ⟨hxS, hx4⟩ := Finset.mem_filter.mp hx
      have hx2 : x % 4 ≠ 2 := h2 x hxS
      rw [Finset.mem_union]
      exact (by omega : x % 4 = 1 ∨ x % 4 = 3).imp
        (fun h1 ↦ Finset.mem_filter.mpr ⟨hxS, h1⟩)
        (fun h3 ↦ Finset.mem_filter.mpr ⟨hxS, h3⟩)
    have hcard_u := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1 := hS.card_filter_emod_four_eq_one_le_one_of_emod_eight_eq_one hn
    have h3 := hS.card_filter_emod_four_eq_three_le_one_of_emod_eight_eq_one hn
    omega

/-- Modulo-$8$ `Int.ModEq` form: when $n \equiv 1 \pmod{8}$, at most two elements of a $D(n)$-set
fail to be divisible by $4$. -/
theorem IsDiophantineSet.card_filter_not_four_dvd_le_two_of_modEq_eight
    (hS : IsDiophantineSet S n) (hn : n ≡ 1 [ZMOD 8]) : (S.filter fun x ↦ ¬ 4 ∣ x).card ≤ 2 :=
  hS.card_filter_not_four_dvd_le_two_of_emod_eight_eq_one hn

/-- Additive lower bound on multiples of $4$ in a $D(n)$-set when $n \bmod 8 = 1$:
$|S| \le |\{x \in S : 4 \mid x\}| + 2$. -/
theorem IsDiophantineSet.card_le_card_filter_four_dvd_add_two_of_emod_eight_eq_one
    (hS : IsDiophantineSet S n) (hn : n % 8 = 1) : S.card ≤ (S.filter (4 ∣ ·)).card + 2 := by
  have hpart := Finset.card_filter_add_card_filter_not (s := S) (4 ∣ ·)
  have hbound := hS.card_filter_not_four_dvd_le_two_of_emod_eight_eq_one hn
  omega

/-- Modulo-$8$ `Int.ModEq` form of $|S| \le |\{x \in S : 4 \mid x\}| + 2$ for $D(n)$-sets when
$n \equiv 1 \pmod{8}$. -/
theorem IsDiophantineSet.card_le_card_filter_four_dvd_add_two_of_modEq_eight
    (hS : IsDiophantineSet S n) (hn : n ≡ 1 [ZMOD 8]) : S.card ≤ (S.filter (4 ∣ ·)).card + 2 :=
  hS.card_le_card_filter_four_dvd_add_two_of_emod_eight_eq_one hn

/-- Subtracted lower bound $|S| - 2 \le |\{x \in S : 4 \mid x\}|$ for $D(n)$-sets when
$n \bmod 8 = 1$. -/
theorem IsDiophantineSet.card_sub_two_le_card_filter_four_dvd_of_emod_eight_eq_one
    (hS : IsDiophantineSet S n) (hn : n % 8 = 1) : S.card - 2 ≤ (S.filter (4 ∣ ·)).card := by
  have hle := hS.card_le_card_filter_four_dvd_add_two_of_emod_eight_eq_one hn
  omega

/-- Modulo-$8$ `Int.ModEq` form of $|S| - 2 \le |\{x \in S : 4 \mid x\}|$ for $D(n)$-sets when
$n \equiv 1 \pmod{8}$. -/
theorem IsDiophantineSet.card_sub_two_le_card_filter_four_dvd_of_modEq_eight
    (hS : IsDiophantineSet S n) (hn : n ≡ 1 [ZMOD 8]) : S.card - 2 ≤ (S.filter (4 ∣ ·)).card :=
  hS.card_sub_two_le_card_filter_four_dvd_of_emod_eight_eq_one hn

/-- Every classical $D(1)$-quadruple contains at least two multiples of $4$. -/
theorem IsDiophantineTuple.two_le_card_filter_four_dvd_of_one (hS : IsDiophantineTuple S 1 4) :
    2 ≤ (S.filter (4 ∣ ·)).card := by
  have hle := hS.isDiophantineSet.card_le_card_filter_four_dvd_add_two_of_emod_eight_eq_one rfl
  have hcard := hS.card_eq
  omega

/-- When $n \bmod 4 = 3$ and $|S| \ge 2$, no element of a $D(n)$-set $S$ is divisible by $4$. -/
theorem IsDiophantineSet.not_four_dvd_of_emod_four_eq_three
    (hS : IsDiophantineSet S n) (hn : n % 4 = 3) (hcard : 2 ≤ S.card) {a : ℕ} (ha : a ∈ S) :
    ¬ 4 ∣ a := by
  intro ha4
  have herase_pos : 0 < (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb_erase⟩ := Finset.card_pos.mp herase_pos
  obtain ⟨hba, hbS⟩ := Finset.mem_erase.mp hb_erase
  refine not_isSquare_of_emod_four (Or.inr ?_) (hS.isSquare_of_ne ha hbS hba.symm)
  have haZ : (a : ℤ) % 4 = 0 := by omega
  rw [Int.add_emod, Int.mul_emod, haZ, zero_mul, Int.zero_emod, zero_add, hn]; decide

/-- Modulo-$4$ `Int.ModEq` form: when $n \equiv 3 \pmod{4}$ and $|S| \ge 2$, no element of a
$D(n)$-set $S$ is divisible by $4$. -/
theorem IsDiophantineSet.not_four_dvd_of_modEq_four
    (hS : IsDiophantineSet S n) (hn : n ≡ 3 [ZMOD 4]) (hcard : 2 ≤ S.card) {a : ℕ} (ha : a ∈ S) :
    ¬ 4 ∣ a :=
  hS.not_four_dvd_of_emod_four_eq_three hn hcard ha

/-- When $n \bmod 4 = 3$, at most one element of a $D(n)$-set is even. -/
theorem IsDiophantineSet.card_filter_even_le_one_of_emod_four_eq_three
    (hS : IsDiophantineSet S n) (hn : n % 4 = 3) : (S.filter Even).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  by_contra hab
  obtain ⟨haS, ha_even⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbS, hb_even⟩ := Finset.mem_filter.mp hb
  have ha2 : a % 2 = 0 := Nat.even_iff.mp ha_even
  have hb2 : b % 2 = 0 := Nat.even_iff.mp hb_even
  refine not_isSquare_of_emod_four (Or.inr ?_) (hS.isSquare_of_ne haS hbS hab)
  rw [Int.add_emod, Int.mul_emod, hn]
  rcases (by omega : (a : ℤ) % 4 = 0 ∨ (a : ℤ) % 4 = 2) with haZ | haZ <;>
    rcases (by omega : (b : ℤ) % 4 = 0 ∨ (b : ℤ) % 4 = 2) with hbZ | hbZ <;>
    rw [haZ, hbZ] <;> decide

/-- Modulo-$4$ `Int.ModEq` form: when $n \equiv 3 \pmod{4}$, at most one element of a $D(n)$-set is
even. -/
theorem IsDiophantineSet.card_filter_even_le_one_of_modEq_four
    (hS : IsDiophantineSet S n) (hn : n ≡ 3 [ZMOD 4]) : (S.filter Even).card ≤ 1 :=
  hS.card_filter_even_le_one_of_emod_four_eq_three hn

/-- When $n \bmod 4 = 3$ and $|S| \ge 2$, any even element of a $D(n)$-set $S$ satisfies
$a \bmod 4 = 2$. -/
theorem IsDiophantineSet.emod_four_eq_two_of_even_of_emod_four_eq_three
    (hS : IsDiophantineSet S n) (hn : n % 4 = 3) (hcard : 2 ≤ S.card) {a : ℕ} (ha : a ∈ S)
    (heven : Even a) : a % 4 = 2 := by
  have hnot4 : ¬ 4 ∣ a := hS.not_four_dvd_of_emod_four_eq_three hn hcard ha
  have ha2 : a % 2 = 0 := Nat.even_iff.mp heven
  omega

/-- Modulo-$4$ `Int.ModEq` form: when $n \equiv 3 \pmod{4}$ and $|S| \ge 2$, any even element of a
$D(n)$-set $S$ satisfies $a \bmod 4 = 2$. -/
theorem IsDiophantineSet.emod_four_eq_two_of_even_of_modEq_four
    (hS : IsDiophantineSet S n) (hn : n ≡ 3 [ZMOD 4]) (hcard : 2 ≤ S.card) {a : ℕ} (ha : a ∈ S)
    (heven : Even a) : a % 4 = 2 :=
  hS.emod_four_eq_two_of_even_of_emod_four_eq_three hn hcard ha heven

private lemma emod_four_eq_of_odd_aux
    (hS : IsDiophantineSet S n) (hn : n % 4 = 0 ∨ n % 4 = 3) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (ha_odd : Odd a) (hb_odd : Odd b) : a % 4 = b % 4 := by
  by_cases hab : a = b
  · rw [hab]
  · by_contra hmod
    have ha2 : a % 2 = 1 := Nat.odd_iff.mp ha_odd
    have hb2 : b % 2 = 1 := Nat.odd_iff.mp hb_odd
    refine not_isSquare_of_emod_four ?_ (hS.isSquare_of_ne ha hb hab)
    rw [Int.add_emod, Int.mul_emod]
    rcases hn with hn0 | hn3 <;>
      rcases (by omega : ((a : ℤ) % 4 = 1 ∧ (b : ℤ) % 4 = 3) ∨
          ((a : ℤ) % 4 = 3 ∧ (b : ℤ) % 4 = 1)) with ⟨haZ, hbZ⟩ | ⟨haZ, hbZ⟩
    · right; rw [haZ, hbZ, hn0]; decide
    · right; rw [haZ, hbZ, hn0]; decide
    · left; rw [haZ, hbZ, hn3]; decide
    · left; rw [haZ, hbZ, hn3]; decide

/-- When $n \bmod 4 = 3$, all odd elements of a $D(n)$-set share a single residue modulo $4$. -/
theorem IsDiophantineSet.emod_four_eq_of_odd_of_emod_four_eq_three
    (hS : IsDiophantineSet S n) (hn : n % 4 = 3) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (ha_odd : Odd a) (hb_odd : Odd b) : a % 4 = b % 4 :=
  emod_four_eq_of_odd_aux hS (Or.inr hn) ha hb ha_odd hb_odd

/-- Modulo-$4$ `Int.ModEq` form: when $n \equiv 3 \pmod{4}$, all odd elements of a $D(n)$-set share
a single residue modulo $4$. -/
theorem IsDiophantineSet.emod_four_eq_of_odd_of_modEq_four
    (hS : IsDiophantineSet S n) (hn : n ≡ 3 [ZMOD 4]) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (ha_odd : Odd a) (hb_odd : Odd b) : a % 4 = b % 4 :=
  hS.emod_four_eq_of_odd_of_emod_four_eq_three hn ha hb ha_odd hb_odd

/-- Combined modulo-$4$ rigidity of $D(n)$-sets for $n \bmod 4 = 3$ and $|S| \ge 2$: no element is
divisible by $4$, at most one element is even (with residue $2 \pmod{4}$), and all odd elements
share a single residue modulo $4$. -/
theorem IsDiophantineSet.mod_four_rigidity_of_emod_four_eq_three
    (hS : IsDiophantineSet S n) (hn : n % 4 = 3) (hcard : 2 ≤ S.card) :
    (∀ a ∈ S, ¬ 4 ∣ a) ∧ (S.filter Even).card ≤ 1 ∧
      (∀ a ∈ S, Even a → a % 4 = 2) ∧ ∀ a ∈ S, ∀ b ∈ S, Odd a → Odd b → a % 4 = b % 4 :=
  ⟨fun _ ha ↦ hS.not_four_dvd_of_emod_four_eq_three hn hcard ha,
    hS.card_filter_even_le_one_of_emod_four_eq_three hn,
    fun _ ha he ↦ hS.emod_four_eq_two_of_even_of_emod_four_eq_three hn hcard ha he,
    fun _ ha _ hb hoa hob ↦ hS.emod_four_eq_of_odd_of_emod_four_eq_three hn ha hb hoa hob⟩

/-- Modulo-$4$ `Int.ModEq` form of combined modulo-$4$ rigidity for $D(n)$-sets when
$n \equiv 3 \pmod{4}$ and $|S| \ge 2$. -/
theorem IsDiophantineSet.mod_four_rigidity_of_modEq_four_three
    (hS : IsDiophantineSet S n) (hn : n ≡ 3 [ZMOD 4]) (hcard : 2 ≤ S.card) :
    (∀ a ∈ S, ¬ 4 ∣ a) ∧ (S.filter Even).card ≤ 1 ∧
      (∀ a ∈ S, Even a → a % 4 = 2) ∧ ∀ a ∈ S, ∀ b ∈ S, Odd a → Odd b → a % 4 = b % 4 :=
  hS.mod_four_rigidity_of_emod_four_eq_three hn hcard

/-- When $n \bmod 4 = 0$, either every element of a $D(n)$-set $S$ is even, or $S$ has no element
congruent to $2 \pmod{4}$ and all odd elements of $S$ share a single residue modulo $4$. -/
theorem IsDiophantineSet.even_or_not_emod_four_eq_two_of_emod_four_eq_zero
    (hS : IsDiophantineSet S n) (hn : n % 4 = 0) :
    (∀ a ∈ S, Even a) ∨
      ((∀ a ∈ S, a % 4 ≠ 2) ∧ ∀ a ∈ S, ∀ b ∈ S, Odd a → Odd b → a % 4 = b % 4) := by
  by_cases heven : ∀ a ∈ S, Even a
  · exact Or.inl heven
  · push Not at heven
    obtain ⟨a₀, ha₀S, ha₀_not_even⟩ := heven
    have ha₀2 : a₀ % 2 = 1 := Nat.odd_iff.mp ha₀_not_even
    refine Or.inr ⟨fun b hbS hb4 ↦ ?_,
      fun _ haS _ hbS hoa hob ↦ emod_four_eq_of_odd_aux hS (Or.inl hn) haS hbS hoa hob⟩
    refine not_isSquare_of_emod_four (Or.inl ?_) (hS.isSquare_of_ne ha₀S hbS (by omega))
    have hbZ : (b : ℤ) % 4 = 2 := by omega
    rw [Int.add_emod, Int.mul_emod, hbZ, hn]
    rcases (by omega : (a₀ : ℤ) % 4 = 1 ∨ (a₀ : ℤ) % 4 = 3) with haZ | haZ <;>
      rw [haZ] <;> decide

/-- Modulo-$4$ `Int.ModEq` form: when $n \equiv 0 \pmod{4}$, either every element of a $D(n)$-set
$S$ is even, or $S$ has no element congruent to $2 \pmod{4}$ and all odd elements of $S$ share a
single residue modulo $4$. -/
theorem IsDiophantineSet.even_or_not_emod_four_eq_two_of_modEq_four_zero
    (hS : IsDiophantineSet S n) (hn : n ≡ 0 [ZMOD 4]) :
    (∀ a ∈ S, Even a) ∨
      ((∀ a ∈ S, a % 4 ≠ 2) ∧ ∀ a ∈ S, ∀ b ∈ S, Odd a → Odd b → a % 4 = b % 4) :=
  hS.even_or_not_emod_four_eq_two_of_emod_four_eq_zero hn

end ResidueRigidity

/-- The classical $D(1)$-quadruple $Q_2 = \{2, 4, 12, 420\}$ realizing the residue pattern of one
element congruent to $2 \pmod{4}$ and three multiples of $4$. -/
theorem isDiophantineTuple_two_four_twelve_420 :
    IsDiophantineTuple ({2, 4, 12, 420} : Finset ℕ) 1 4 := by
  simpa using isDiophantineTuple_arkin_hoggatt_bergum (a := 2) (b := 4) (c := 12)
    (r := 3) (s := 5) (t := 7) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Fermat's $D(1)$-quadruple $Q_1 = \{1, 3, 8, 120\}$ contains two odd elements ($1 \equiv 1$ and
$3 \equiv 3 \pmod{4}$) and two multiples of $4$. -/
theorem card_filter_fermat_residues :
    (({1, 3, 8, 120} : Finset ℕ).filter Odd).card = 2 ∧
      (({1, 3, 8, 120} : Finset ℕ).filter (4 ∣ ·)).card = 2 := by decide

/-- The $D(1)$-quadruple $Q_2 = \{2, 4, 12, 420\}$ contains one element congruent to $2 \pmod{4}$
and three multiples of $4$. -/
theorem card_filter_two_four_twelve_420_residues :
    (({2, 4, 12, 420} : Finset ℕ).filter fun x ↦ x % 4 = 2).card = 1 ∧
      (({2, 4, 12, 420} : Finset ℕ).filter (4 ∣ ·)).card = 3 := by decide

/-- Sharpness witness at $n = 5 \equiv 5 \pmod{8}$: $\{2, 10, 22\}$ is a $D(5)$-triple. -/
theorem isDiophantineTuple_two_ten_22 :
    IsDiophantineTuple ({2, 10, 22} : Finset ℕ) 5 3 := by
  simpa using isDiophantineTuple_euler_triple
    (a := 2) (b := 10) (r := 5) (n := 5) (by decide) (by decide) (by decide) (by decide)

/-- Every element of the $D(5)$-triple $\{2, 10, 22\}$ is congruent to $2 \pmod{4}$. -/
theorem emod_four_eq_two_of_mem_two_ten_22 :
    ∀ x ∈ ({2, 10, 22} : Finset ℕ), x % 4 = 2 := by decide

/-- All three elements of the $D(5)$-triple $\{2, 10, 22\}$ fail to be divisible by $4$, showing
that $|\{x \in S : 4 \nmid x\}| \le 2$ fails when $n \equiv 1 \pmod{8}$ is weakened to
$n \equiv 1 \pmod{4}$. -/
theorem card_filter_not_four_dvd_two_ten_22 :
    (({2, 10, 22} : Finset ℕ).filter fun x ↦ ¬ 4 ∣ x).card = 3 := by decide

end PaperLib.Finset

/-! ### Squarefree-core decomposition and classification of D(0)-sets -/

namespace PaperLib.Nat

/-- Every positive integer $a$ admits a unique pair $(d, y)$ of positive integers with $d$
squarefree and $a = d y^2$, namely $(d, y) = (\mathrm{squarefreeCore}(a),
\mathrm{squareRootPart}(a))$. -/
theorem existsUnique_squarefree_mul_sq {a : ℕ} (ha : 0 < a) :
    ∃! p : ℕ × ℕ, 0 < p.1 ∧ Squarefree p.1 ∧ 0 < p.2 ∧ a = p.1 * p.2 ^ 2 := by
  refine ⟨(a.squarefreeCore, a.squareRootPart),
    ⟨Nat.squarefreeCore_pos ha, Nat.squarefree_squarefreeCore ha.ne', Nat.squareRootPart_pos ha,
      (Nat.squarefreeCore_mul_sq_squareRootPart a).symm⟩, ?_⟩
  rintro ⟨d, y⟩ ⟨_, hd_sf, hy_pos, h_eq⟩
  obtain ⟨rfl, rfl⟩ :=
    Nat.eq_squarefreeCore_and_squareRootPart_of_mul_sq_eq ha.ne' hd_sf hy_pos h_eq.symm
  rfl

/-- For positive integers $a$ and $b$, the product $a b$ is a square if and only if $a$ and $b$
have the same squarefree core. -/
theorem isSquare_mul_iff_squarefreeCore_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsSquare (a * b) ↔ a.squarefreeCore = b.squarefreeCore := by
  refine ⟨fun hsq ↦ ?_, fun hcore ↦ ?_⟩
  · have hy_pos : 0 < a.squareRootPart * b.squareRootPart :=
      Nat.mul_pos (Nat.squareRootPart_pos ha) (Nat.squareRootPart_pos hb)
    have hprod : (a.squarefreeCore * b.squarefreeCore) *
        (a.squareRootPart * b.squareRootPart) ^ 2 = a * b := by
      calc (a.squarefreeCore * b.squarefreeCore) * (a.squareRootPart * b.squareRootPart) ^ 2
        _ = (a.squarefreeCore * a.squareRootPart ^ 2) *
            (b.squarefreeCore * b.squareRootPart ^ 2) := by ring
        _ = a * b := by
            rw [Nat.squarefreeCore_mul_sq_squareRootPart,
              Nat.squarefreeCore_mul_sq_squareRootPart]
    rw [← hprod] at hsq
    have hsq_core : IsSquare (a.squarefreeCore * b.squarefreeCore) :=
      hsq.of_mul_right (pow_ne_zero 2 hy_pos.ne')
        ⟨a.squareRootPart * b.squareRootPart, sq _⟩
    exact associated_iff_eq.mp
      ((Nat.squarefree_squarefreeCore ha.ne').associated_of_isSquare_mul
        (Nat.squarefree_squarefreeCore hb.ne') hsq_core)
  · refine ⟨a.squarefreeCore * a.squareRootPart * b.squareRootPart, ?_⟩
    calc a * b
      _ = (a.squarefreeCore * a.squareRootPart ^ 2) *
          (b.squarefreeCore * b.squareRootPart ^ 2) := by
          rw [Nat.squarefreeCore_mul_sq_squareRootPart,
            Nat.squarefreeCore_mul_sq_squareRootPart]
      _ = (a.squarefreeCore * a.squareRootPart ^ 2) *
          (a.squarefreeCore * b.squareRootPart ^ 2) := by rw [← hcore]
      _ = (a.squarefreeCore * a.squareRootPart * b.squareRootPart) *
          (a.squarefreeCore * a.squareRootPart * b.squareRootPart) := by ring

end PaperLib.Nat

namespace PaperLib.Finset

private lemma isSquare_natCast_mul_add_zero_iff {a b : ℕ} :
    IsSquare ((a : ℤ) * (b : ℤ) + 0) ↔ IsSquare (a * b) := by
  rw [add_zero]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r.natAbs, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨(r : ℤ), ?_⟩⟩
  · have habs : (r.natAbs : ℤ) * (r.natAbs : ℤ) = r * r := by
      rw [← Int.natCast_mul, Int.natAbs_mul_self]
    exact_mod_cast hr.trans habs.symm
  · rw [← Nat.cast_mul, hr, Nat.cast_mul]

/-- For any positive integer $d$ and finite set $Y \subseteq \mathbb{N}$ of positive integers,
$\{d y^2 : y \in Y\}$ is a $D(0)$-set. -/
theorem isDiophantineSet_zero_image_mul_sq {d : ℕ} (hd : 0 < d) {Y : Finset ℕ}
    (hY : ∀ y ∈ Y, 0 < y) :
    IsDiophantineSet (Y.image fun y ↦ d * y ^ 2) 0 := by
  rw [isDiophantineSet_iff]
  refine ⟨fun a ha ↦ ?_, fun a ha b hb _ ↦ ?_⟩
  · rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
    exact Nat.mul_pos hd (pow_pos (hY y hy) 2)
  · rcases Finset.mem_image.mp ha with ⟨y₁, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y₂, _, rfl⟩
    rw [isSquare_natCast_mul_add_zero_iff]
    exact ⟨d * y₁ * y₂, by ring⟩

/-- Complete squarefree-core classification of nonempty $D(0)$-sets: a nonempty finite set
$S \subseteq \mathbb{N}$ is a $D(0)$-set if and only if there exists a unique positive squarefree
integer $d$ together with a finite set $Y \subseteq \mathbb{N}$ of positive integers of cardinality
$|Y| = |S|$ such that $S = \{d y^2 : y \in Y\}$. -/
theorem isDiophantineSet_zero_iff_of_nonempty {S : Finset ℕ} (hS_ne : S.Nonempty) :
    IsDiophantineSet S 0 ↔
      ∃! d : ℕ, 0 < d ∧ Squarefree d ∧
        ∃ Y : Finset ℕ, (∀ y ∈ Y, 0 < y) ∧ Y.card = S.card ∧
          S = Y.image (fun y ↦ d * y ^ 2) := by
  refine ⟨fun hS ↦ ?_, fun ⟨d, ⟨hd_pos, _, Y, hY_pos, _, hS_eq⟩, _⟩ ↦ ?_⟩
  · obtain ⟨a₀, ha₀S⟩ := hS_ne
    have ha₀_pos : 0 < a₀ := hS.pos ha₀S
    let d := a₀.squarefreeCore
    have hcore_eq : ∀ a ∈ S, a.squarefreeCore = d := by
      intro a haS
      by_cases hab : a = a₀
      · rw [hab]
      · have hsq : IsSquare (a * a₀) :=
          isSquare_natCast_mul_add_zero_iff.mp (hS.isSquare_of_ne haS ha₀S hab)
        exact (PaperLib.Nat.isSquare_mul_iff_squarefreeCore_eq (hS.pos haS) ha₀_pos).mp hsq
    let Y := S.image Nat.squareRootPart
    have hS_img : S = Y.image (fun y ↦ d * y ^ 2) := by
      ext x
      simp only [Y, Finset.mem_image, exists_exists_and_eq_and]
      refine ⟨fun hxS ↦ ⟨x, hxS, ?_⟩, ?_⟩
      · rw [← hcore_eq x hxS, Nat.squarefreeCore_mul_sq_squareRootPart]
      · rintro ⟨a, haS, rfl⟩
        rwa [← hcore_eq a haS, Nat.squarefreeCore_mul_sq_squareRootPart]
    have hY_card : Y.card = S.card := by
      apply Nat.le_antisymm (Finset.card_image_le)
      conv_lhs => rw [hS_img]
      exact Finset.card_image_le
    refine ⟨d, ⟨Nat.squarefreeCore_pos ha₀_pos, Nat.squarefree_squarefreeCore ha₀_pos.ne',
      Y, ?_, hY_card, hS_img⟩, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨a, haS, rfl⟩
      exact Nat.squareRootPart_pos (hS.pos haS)
    · rintro d' ⟨_, hd'_sf, Y', hY'_pos, _, hS_eq'⟩
      have ha₀_mem : a₀ ∈ Y'.image (fun y ↦ d' * y ^ 2) := hS_eq' ▸ ha₀S
      rcases Finset.mem_image.mp ha₀_mem with ⟨y₀, hy₀Y', hy₀_eq⟩
      exact (Nat.eq_squarefreeCore_and_squareRootPart_of_mul_sq_eq
        ha₀_pos.ne' hd'_sf (hY'_pos y₀ hy₀Y') hy₀_eq).1
  · rw [hS_eq]
    exact isDiophantineSet_zero_image_mul_sq hd_pos hY_pos

/-- Classification of $D(0)$-sets of cardinality $|S| \ge 2$: a finite set $S \subseteq \mathbb{N}$
with $2 \le |S|$ is a $D(0)$-set if and only if there exists a unique positive squarefree integer
$d$ together with a finite set $Y \subseteq \mathbb{N}$ of positive integers of cardinality
$|Y| = |S|$ such that $S = \{d y^2 : y \in Y\}$. -/
theorem isDiophantineSet_zero_iff_of_two_le_card {S : Finset ℕ} (hcard : 2 ≤ S.card) :
    IsDiophantineSet S 0 ↔
      ∃! d : ℕ, 0 < d ∧ Squarefree d ∧
        ∃ Y : Finset ℕ, (∀ y ∈ Y, 0 < y) ∧ Y.card = S.card ∧
          S = Y.image (fun y ↦ d * y ^ 2) :=
  isDiophantineSet_zero_iff_of_nonempty (Finset.card_pos.mp (by omega))

/-- For every natural number $m$, the set of squares $\{k^2 : 1 \le k \le m\}$ is a
$D(0)$-$m$-tuple. -/
theorem isDiophantineTuple_zero_image_Icc_sq (m : ℕ) :
    IsDiophantineTuple ((Finset.Icc 1 m).image (· ^ 2)) 0 m := by
  rw [isDiophantineTuple_iff]
  refine ⟨?_, ?_⟩
  · have h1 : ((Finset.Icc 1 m).image (· ^ 2)) =
        (Finset.Icc 1 m).image (fun y ↦ 1 * y ^ 2) := by
      simp only [one_mul]
    rw [h1]
    exact isDiophantineSet_zero_image_mul_sq Nat.one_pos fun y hy ↦ (Finset.mem_Icc.mp hy).1
  · rw [Finset.card_image_of_injective _ (Nat.pow_left_injective (by decide : 2 ≠ 0)),
      Nat.card_Icc]
    omega

end PaperLib.Finset

/-! ### Extension finiteness for square-product D(n)-pairs when n ≠ 0 -/

namespace PaperLib.Int

/-- Difference-of-squares elimination for square-product pairs: if $a b = k^2$, $a c + n = s^2$,
and $b c + n = t^2$ in $\mathbb{Z}$, then $(k s - a t)(k s + a t) = a(b - a)n$. -/
theorem mul_sub_mul_add_eq_of_sq_prod {a b c n k s t : ℤ}
    (hk : a * b = k ^ 2) (hs : a * c + n = s ^ 2) (ht : b * c + n = t ^ 2) :
    (k * s - a * t) * (k * s + a * t) = a * (b - a) * n := by
  calc (k * s - a * t) * (k * s + a * t)
    _ = k ^ 2 * s ^ 2 - a ^ 2 * t ^ 2 := by ring
    _ = (a * b) * (a * c + n) - a ^ 2 * (b * c + n) := by rw [← hk, ← hs, ← ht]
    _ = a * (b - a) * n := by ring

/-- Nonvanishing of $(k s - a t)(k s + a t) = a(b - a)n$ when $0 < a$, $a \ne b$, and $n \ne 0$. -/
theorem mul_sub_mul_add_ne_zero_of_sq_prod {a b c n k s t : ℤ}
    (ha : 0 < a) (hab : a ≠ b) (hn : n ≠ 0)
    (hk : a * b = k ^ 2) (hs : a * c + n = s ^ 2) (ht : b * c + n = t ^ 2) :
    (k * s - a * t) * (k * s + a * t) ≠ 0 := by
  rw [mul_sub_mul_add_eq_of_sq_prod hk hs ht]
  exact mul_ne_zero (mul_ne_zero ha.ne' (sub_ne_zero.mpr hab.symm)) hn

end PaperLib.Int

namespace PaperLib.Finset

/-- Every $D(n)$-triple $\{a, b, c\}$ ($n \ne 0$) extending a square-product pair $a b = k^2$
admits nonnegative roots $s, t \in \mathbb{N}$ satisfying $a c + n = s^2$, $b c + n = t^2$, and
$(k s - a t)(k s + a t) = a(b - a)n \ne 0$. -/
theorem exists_nat_sq_factor_eq_of_isDiophantineTuple_triple {n : ℤ} {a b c k : ℕ}
    (hn : n ≠ 0) (htrip : IsDiophantineTuple ({a, b, c} : Finset ℕ) n 3) (hk : a * b = k ^ 2) :
    ∃ s t : ℕ, (a : ℤ) * (c : ℤ) + n = (s : ℤ) ^ 2 ∧
      (b : ℤ) * (c : ℤ) + n = (t : ℤ) ^ 2 ∧
      ((k : ℤ) * (s : ℤ) - (a : ℤ) * (t : ℤ)) * ((k : ℤ) * (s : ℤ) + (a : ℤ) * (t : ℤ)) =
        (a : ℤ) * ((b : ℤ) - (a : ℤ)) * n ∧
      ((k : ℤ) * (s : ℤ) - (a : ℤ) * (t : ℤ)) * ((k : ℤ) * (s : ℤ) + (a : ℤ) * (t : ℤ)) ≠ 0 := by
  obtain ⟨ha, _, _, hab, hac, hbc, _, _, _⟩ := isDiophantineTuple_triple_iff.mp htrip
  obtain ⟨s, hs⟩ := htrip.exists_nat_sq_of_ne (by simp) (by simp) hac
  obtain ⟨t, ht⟩ := htrip.exists_nat_sq_of_ne (by simp) (by simp) hbc
  have hkZ : (a : ℤ) * (b : ℤ) = (k : ℤ) ^ 2 := by exact_mod_cast hk
  refine ⟨s, t, hs, ht, PaperLib.Int.mul_sub_mul_add_eq_of_sq_prod hkZ hs ht,
    PaperLib.Int.mul_sub_mul_add_ne_zero_of_sq_prod (Nat.cast_pos.mpr ha) (by omega) hn hkZ hs ht⟩

/-- Finiteness of extensions of square-product $D(n)$-pairs for $n \ne 0$: if $\{a, b\}$ is a
$D(n)$-pair with $a b = k^2$ ($k > 0$), then only finitely many $c \in \mathbb{N}$ extend
$\{a, b\}$ to a $D(n)$-triple $\{a, b, c\}$. -/
theorem finite_isDiophantineTuple_triple_of_mul_eq_sq {n : ℤ} {a b k : ℕ}
    (hn : n ≠ 0) (hk_pos : 0 < k) (hab : IsDiophantineTuple ({a, b} : Finset ℕ) n 2)
    (hk : a * b = k ^ 2) :
    {c : ℕ | IsDiophantineTuple ({a, b, c} : Finset ℕ) n 3}.Finite := by
  obtain ⟨ha, _, hab_ne, _⟩ := isDiophantineTuple_pair_iff.mp hab
  let M : ℤ := (a : ℤ) * ((b : ℤ) - (a : ℤ)) * n
  have hM_ne : M ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_pos.mpr ha).ne' (sub_ne_zero.mpr (by omega))) hn
  have hM_pos : 0 < M.natAbs := Int.natAbs_pos.mpr hM_ne
  have hkZ : (a : ℤ) * (b : ℤ) = (k : ℤ) ^ 2 := by exact_mod_cast hk
  refine (Set.finite_le_nat (M.natAbs ^ 2 + n.natAbs)).subset fun c hc ↦ ?_
  change c ≤ M.natAbs ^ 2 + n.natAbs
  obtain ⟨_, _, _, _, hac, hbc, _, _, _⟩ := isDiophantineTuple_triple_iff.mp hc
  obtain ⟨s, hs⟩ := hc.exists_nat_sq_of_ne (by simp) (by simp) hac
  obtain ⟨t, ht⟩ := hc.exists_nat_sq_of_ne (by simp) (by simp) hbc
  let u : ℤ := (k : ℤ) * (s : ℤ) - (a : ℤ) * (t : ℤ)
  let v : ℤ := (k : ℤ) * (s : ℤ) + (a : ℤ) * (t : ℤ)
  have huv : u * v = M := PaperLib.Int.mul_sub_mul_add_eq_of_sq_prod hkZ hs ht
  have hu_le : u.natAbs ≤ M.natAbs :=
    Nat.le_of_dvd hM_pos (Int.natAbs_dvd_natAbs.mpr ⟨v, huv.symm⟩)
  have hv_le : v.natAbs ≤ M.natAbs :=
    Nat.le_of_dvd hM_pos (Int.natAbs_dvd_natAbs.mpr ⟨u, by rw [← huv, mul_comm]⟩)
  have h2ks : 2 * k * s ≤ 2 * M.natAbs := by
    have hsum : u + v = ((2 * k * s : ℕ) : ℤ) := by dsimp only [u, v]; push_cast; ring
    have habs := Int.natAbs_add_le u v
    rw [hsum, Int.natAbs_natCast] at habs
    omega
  have hs_le : s ≤ M.natAbs := by
    have hks : s ≤ k * s := Nat.le_mul_of_pos_left s hk_pos
    omega
  have hac_le : a * c ≤ s ^ 2 + n.natAbs := by
    have hZ : ((a * c : ℕ) : ℤ) ≤ ((s ^ 2 + n.natAbs : ℕ) : ℤ) := by
      cases n with
      | ofNat m =>
        change (a : ℤ) * (c : ℤ) + (m : ℤ) = (s : ℤ) ^ 2 at hs
        change ((a * c : ℕ) : ℤ) ≤ ((s ^ 2 + m : ℕ) : ℤ)
        push_cast; omega
      | negSucc m =>
        rw [Int.negSucc_eq] at hs
        change ((a * c : ℕ) : ℤ) ≤ ((s ^ 2 + (m + 1) : ℕ) : ℤ)
        push_cast; omega
    exact_mod_cast hZ
  have hs_sq : s ^ 2 ≤ M.natAbs ^ 2 := Nat.pow_le_pow_left hs_le 2
  have hc_le_ac : c ≤ a * c := Nat.le_mul_of_pos_left c ha
  omega

/-- At $n = 5$, $\{1, 4, c\}$ is a $D(5)$-triple if and only if $c = 11$. -/
theorem isDiophantineTuple_one_four_iff {c : ℕ} :
    IsDiophantineTuple ({1, 4, c} : Finset ℕ) 5 3 ↔ c = 11 := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · obtain ⟨_, _, hc_pos, _, h1c, h4c, _, _, _⟩ := isDiophantineTuple_triple_iff.mp hc
    obtain ⟨s, hs⟩ := hc.exists_nat_sq_of_ne (by simp) (by simp) h1c
    obtain ⟨t, ht⟩ := hc.exists_nat_sq_of_ne (by simp) (by simp) h4c
    have hs_nat : 1 * c + 5 = s ^ 2 := by exact_mod_cast hs
    have ht_nat : 4 * c + 5 = t ^ 2 := by exact_mod_cast ht
    have h15 : (2 * (s : ℤ) - (t : ℤ)) * (2 * (s : ℤ) + (t : ℤ)) = 15 := by
      calc (2 * (s : ℤ) - (t : ℤ)) * (2 * (s : ℤ) + (t : ℤ))
        _ = 4 * ((s : ℤ) ^ 2) - (t : ℤ) ^ 2 := by ring
        _ = 4 * (((1 : ℕ) : ℤ) * (c : ℤ) + 5) - (((4 : ℕ) : ℤ) * (c : ℤ) + 5) := by rw [← hs, ← ht]
        _ = 15 := by push_cast; ring
    have hv_le : 2 * s + t ≤ 15 := by
      have hv_dvd : ((2 * s + t : ℕ) : ℤ) ∣ 15 :=
        ⟨2 * (s : ℤ) - (t : ℤ), by push_cast; rw [← h15, mul_comm]⟩
      have habs := Nat.le_of_dvd (by decide : 0 < (15 : ℤ).natAbs)
        (Int.natAbs_dvd_natAbs.mpr hv_dvd)
      rwa [Int.natAbs_natCast] at habs
    by_cases hs2 : s ≤ 2
    · have hsq4 : s ^ 2 ≤ 4 := Nat.pow_le_pow_left hs2 2
      omega
    · by_cases hs5 : 5 ≤ s
      · have ht_sq : t ^ 2 ≤ 25 := Nat.pow_le_pow_left (by omega : t ≤ 5) 2
        have hs_sq : 25 ≤ s ^ 2 := Nat.pow_le_pow_left hs5 2
        omega
      · rcases (by omega : s = 3 ∨ s = 4) with rfl | rfl <;> omega
  · rintro rfl
    simpa using isDiophantineTuple_euler_triple
      (a := 1) (b := 4) (r := 3) (n := 5) (by decide) (by decide) (by decide) (by decide)

/-- Set-level uniqueness at $n = 5$: $\{1, 4, 11\}$ is the unique $D(5)$-triple containing
$\{1, 4\}$. -/
theorem isDiophantineTuple_five_three_superset_one_four_iff {S : Finset ℕ} :
    IsDiophantineTuple S 5 3 ∧ ({1, 4} : Finset ℕ) ⊆ S ↔ S = {1, 4, 11} := by
  refine ⟨fun ⟨hS, hsub⟩ ↦ ?_, ?_⟩
  · have hdiff_card : (S \ {1, 4}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hS.card_eq]; decide
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hS_eq : S = {1, 4, c} := by
      ext x
      have hx_sdiff : x ∈ S \ {1, 4} ↔ x = c := by rw [hc_eq, Finset.mem_singleton]
      rw [Finset.mem_sdiff] at hx_sdiff
      have h1S : 1 ∈ S := hsub (by simp)
      have h4S : 4 ∈ S := hsub (by simp)
      rcases eq_or_ne x 1 with rfl | hx1
      · simp [h1S]
      · rcases eq_or_ne x 4 with rfl | hx4
        · simp [h4S]
        · simp only [Finset.mem_insert, Finset.mem_singleton, hx1, hx4, or_self,
            not_false_eq_true, and_true, false_or] at hx_sdiff ⊢
          exact hx_sdiff
    rw [hS_eq] at hS ⊢
    rw [isDiophantineTuple_one_four_iff.mp hS]
  · rintro rfl
    exact ⟨isDiophantineTuple_one_four_iff.mpr rfl, by decide⟩

/-- No $D(5)$-quadruple contains $\{1, 4\}$. -/
theorem not_exists_isDiophantineTuple_five_four_superset_one_four :
    ¬ ∃ S : Finset ℕ, IsDiophantineTuple S 5 4 ∧ ({1, 4} : Finset ℕ) ⊆ S := by
  rintro ⟨S, hS, hsub⟩
  have hdiff_card : (S \ {1, 4}).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub, hS.card_eq]; decide
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp (show 1 < (S \ {1, 4}).card by omega)
  have htrip : ∀ x ∈ S \ {1, 4}, IsDiophantineTuple ({1, 4, x} : Finset ℕ) 5 3 := by
    intro x hx
    obtain ⟨hxS, hx_not⟩ := Finset.mem_sdiff.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not
    have hsub_x : ({1, 4, x} : Finset ℕ) ⊆ S := by
      intro y hy
      rcases (by simpa using hy : y = 1 ∨ y = 4 ∨ y = x) with rfl | rfl | rfl
      · exact hsub (by simp)
      · exact hsub (by simp)
      · exact hxS
    refine ⟨hS.isDiophantineSet.mono hsub_x, ?_⟩
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  exact hcd ((isDiophantineTuple_one_four_iff.mp (htrip c hc)).trans
    (isDiophantineTuple_one_four_iff.mp (htrip d hd)).symm)

end PaperLib.Finset
