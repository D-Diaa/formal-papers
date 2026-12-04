module

public import PaperLib.NumberTheory.NonzeroSquares.FourSquares

import Mathlib.Algebra.BigOperators.Fin

/-!
# Dubouis's Theorem for Five or More Nonzero Squares

This module defines the higher nonzero-square exceptional sets `Nat.dubouisFiveExceptionalFinset`
for $m = 5$ and `Nat.isDubouisHigherExceptional` for $m \ge 6$, proves non-representability of
every exceptional integer via the $3a + 8b$ obstruction, establishes **Dubouis's theorem for
$m \ge 5$ nonzero squares** by reduction to $m = 4$ and induction, and deduces the sharp
representability thresholds $n \ge 20$, $n \ge 22$, and $n \ge 2k + 14$ ($k \ge 3$) for $6$, $8$,
and $2k$ nonzero squares as well as $n \ge 34$ for $m = 5$.

## Main declarations

* `Nat.dubouisFiveExceptionalFinset`, `Nat.dubouisFiveExceptionalFinset_def`,
  `Nat.mem_dubouisFiveExceptionalFinset_iff`, `Nat.isDubouisHigherExceptional`,
  `Nat.isDubouisHigherExceptional_def`, `Nat.isDubouisHigherExceptional_iff`,
  `Nat.not_isDubouisHigherExceptional_of_add_fourteen_le`,
  `Nat.isDubouisHigherExceptional_succ_iff`, `Nat.isDubouisHigherExceptional_add_thirteen`,
  `Nat.pos_of_isDubouisHigherExceptional`:
  the exceptional set $E_5 = \{1, 2, 3, 4, 6, 7, 9, 10, 12, 15, 18, 33\}$ and the general shifted
  pattern $E_m = \{1, \dots, m - 1\} \cup \{m + 1, m + 2, m + 4, m + 5, m + 7, m + 10, m + 13\}$.
* `Nat.exists_three_mul_add_eight_mul_of_isSumNonzeroSquares`,
  `Nat.not_isSumNonzeroSquares_of_add_mem_obstruction`,
  `Nat.not_isSumNonzeroSquares_thirtyThree_five`,
  `Nat.not_isSumNonzeroSquares_five_of_mem_dubouisFiveExceptionalFinset`,
  `Nat.not_isSumNonzeroSquares_of_isDubouisHigherExceptional`:
  the $3a + 8b$ obstruction and non-representability of $E_m$ for all $m \ge 5$.
* `Nat.isSumNonzeroSquares_five_of_not_mem_dubouisFiveExceptionalFinset`,
  `Nat.isSumNonzeroSquares_five_iff_not_mem`, `Nat.sumNonzeroSquaresSet_five`,
  `Nat.isSumNonzeroSquares_six_of_not_isDubouisHigherExceptional`,
  `Nat.isSumNonzeroSquares_of_six_le_of_not_isDubouisHigherExceptional`,
  `Nat.isSumNonzeroSquares_iff_not_isDubouisHigherExceptional`,
  `Nat.sumNonzeroSquaresSet_of_six_le`, `Nat.isSumNonzeroSquares_of_six_le_of_add_fourteen_le`:
  Dubouis's theorem classifying $\mathcal{S}_m = \mathbb{N}_{\ge 1} \setminus E_m$ for $m \ge 5$.
* `Nat.isSumNonzeroSquares_six_of_twenty_le`, `Nat.isSumNonzeroSquares_eight_of_twenty_two_le`,
  `Nat.isSumNonzeroSquares_two_mul_of_three_le`,
  `Nat.exists_fin_sum_mem_sumNonzeroSquaresSet_two_of_three_le`,
  `Nat.isSumNonzeroSquares_five_of_thirtyFour_le`,
  `Nat.not_isSumNonzeroSquares_nineteen_six`, `Nat.not_isSumNonzeroSquares_twentyOne_eight`,
  `Nat.not_isSumNonzeroSquares_add_thirteen`, `Nat.isSumNonzeroSquares_thirtyFour_five`:
  sharp representability thresholds for $6$, $8$, $2k$ ($k \ge 3$), and $5$ nonzero squares.
-/

namespace Nat

/-! ### Higher nonzero-square exceptional sets -/

/-- The twelve-element exceptional finite set `{1, 2, 3, 4, 6, 7, 9, 10, 12, 15, 18, 33}` of
positive natural numbers not representable as a sum of five nonzero squares. -/
@[expose] public def dubouisFiveExceptionalFinset : Finset ℕ :=
  {1, 2, 3, 4, 6, 7, 9, 10, 12, 15, 18, 33}

/-- Defining formula for `Nat.dubouisFiveExceptionalFinset`. -/
public theorem dubouisFiveExceptionalFinset_def :
    dubouisFiveExceptionalFinset = {1, 2, 3, 4, 6, 7, 9, 10, 12, 15, 18, 33} :=
  rfl

/-- Membership characterization for `Nat.dubouisFiveExceptionalFinset`. -/
@[simp, grind =]
public theorem mem_dubouisFiveExceptionalFinset_iff (n : ℕ) :
    n ∈ dubouisFiveExceptionalFinset ↔
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ n = 9 ∨
        n = 10 ∨ n = 12 ∨ n = 15 ∨ n = 18 ∨ n = 33 := by
  simp [dubouisFiveExceptionalFinset]

/-- The shifted higher nonzero-square exceptional predicate for `m` summands: `n` satisfies
`1 ≤ n < m` or `n ∈ {m + 1, m + 2, m + 4, m + 5, m + 7, m + 10, m + 13}`. -/
@[expose] public def isDubouisHigherExceptional (m n : ℕ) : Prop :=
  (1 ≤ n ∧ n < m) ∨ n ∈ ({m + 1, m + 2, m + 4, m + 5, m + 7, m + 10, m + 13} : Finset ℕ)

/-- Defining formula for `Nat.isDubouisHigherExceptional`. -/
public theorem isDubouisHigherExceptional_def (m n : ℕ) :
    isDubouisHigherExceptional m n =
      ((1 ≤ n ∧ n < m) ∨
        n ∈ ({m + 1, m + 2, m + 4, m + 5, m + 7, m + 10, m + 13} : Finset ℕ)) :=
  rfl

/-- Characterization of `Nat.isDubouisHigherExceptional`. -/
@[simp, grind =]
public theorem isDubouisHigherExceptional_iff (m n : ℕ) :
    isDubouisHigherExceptional m n ↔
      (1 ≤ n ∧ n < m) ∨
        n = m + 1 ∨ n = m + 2 ∨ n = m + 4 ∨ n = m + 5 ∨ n = m + 7 ∨
          n = m + 10 ∨ n = m + 13 := by
  simp [isDubouisHigherExceptional]

/-- Every natural number `n ≥ m + 14` lies outside `Nat.isDubouisHigherExceptional m`. -/
public theorem not_isDubouisHigherExceptional_of_add_fourteen_le {m n : ℕ} (hn : m + 14 ≤ n) :
    ¬ isDubouisHigherExceptional m n := by
  simp only [isDubouisHigherExceptional_iff]
  omega

/-- For `1 ≤ m`, `n` satisfies `Nat.isDubouisHigherExceptional (m + 1)` if and only if
`n = 1` or `n = e + 1` for some `e` satisfying `Nat.isDubouisHigherExceptional m`. -/
public theorem isDubouisHigherExceptional_succ_iff {m n : ℕ} (hm : 1 ≤ m) :
    isDubouisHigherExceptional (m + 1) n ↔
      n = 1 ∨ ∃ e, isDubouisHigherExceptional m e ∧ n = e + 1 := by
  simp only [isDubouisHigherExceptional_iff]
  constructor
  · rintro (⟨hn1, hnm⟩ | hmem)
    · rcases eq_or_lt_of_le hn1 with rfl | hn2
      · exact Or.inl rfl
      · exact Or.inr ⟨n - 1, Or.inl ⟨by omega, by omega⟩, by omega⟩
    · refine Or.inr ⟨n - 1, Or.inr ?_, by omega⟩
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rintro (rfl | ⟨e, he, rfl⟩)
    · exact Or.inl ⟨le_rfl, by omega⟩
    · rcases he with ⟨he1, hem⟩ | hmem
      · exact Or.inl ⟨by omega, by omega⟩
      · refine Or.inr ?_
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- For every `m : ℕ`, `m + 13` satisfies `Nat.isDubouisHigherExceptional m`. -/
public theorem isDubouisHigherExceptional_add_thirteen (m : ℕ) :
    isDubouisHigherExceptional m (m + 13) := by
  simp [isDubouisHigherExceptional_iff]

/-- Every natural number satisfying `Nat.isDubouisHigherExceptional m` is strictly positive. -/
public theorem pos_of_isDubouisHigherExceptional {m n : ℕ}
    (hn : isDubouisHigherExceptional m n) : 0 < n := by
  rw [isDubouisHigherExceptional_iff] at hn
  omega

/-! ### The $3a + 8b$ obstruction and non-representability -/

private lemma sum_sq_sub_one_eq {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℕ)
    (hx_pos : ∀ i, 0 < x i) (hsum : (∑ i, x i ^ 2) = n) :
    (∑ i : Fin m, (x i ^ 2 - 1)) = n - m := by
  have hsub_add : (∑ i : Fin m, (x i ^ 2 - 1)) + m = n := by
    calc
      (∑ i : Fin m, (x i ^ 2 - 1)) + m
        = ∑ i : Fin m, (x i ^ 2 - 1) + ∑ _i : Fin m, 1 := by simp
      _ = ∑ i : Fin m, (x i ^ 2 - 1 + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin m, x i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : 1 ≤ x i ^ 2 := Nat.one_le_pow 2 (x i) (hx_pos i)
        omega
      _ = n := hsum
  exact ((Nat.sub_eq_iff_eq_add hmn).mpr hsub_add.symm).symm

private lemma exists_three_mul_add_eight_mul_of_le_three {m n : ℕ} (hmn : m ≤ n)
    (x : Fin m → ℕ) (hx_pos : ∀ i, 0 < x i) (hx_le : ∀ i, x i ≤ 3)
    (hsum : (∑ i, x i ^ 2) = n) :
    ∃ a b : ℕ, a + b ≤ m ∧ 3 * a + 8 * b = n - m := by
  let A : Finset (Fin m) := Finset.univ.filter (fun i ↦ x i = 2)
  let B : Finset (Fin m) := Finset.univ.filter (fun i ↦ x i = 3)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
    omega
  have hcard : A.card + B.card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdisj]
    calc
      (A ∪ B).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  have hterm : ∀ i : Fin m,
      x i ^ 2 - 1 = (if x i = 2 then 3 else 0) + (if x i = 3 then 8 else 0) := by
    intro i
    have h1 := hx_pos i
    have h3 := hx_le i
    rcases (by omega : x i = 1 ∨ x i = 2 ∨ x i = 3) with h | h | h <;> simp [h]
  have hsub := sum_sq_sub_one_eq hmn x hx_pos hsum
  refine ⟨A.card, B.card, hcard, ?_⟩
  rw [← hsub]
  calc
    3 * A.card + 8 * B.card
      = ∑ _i ∈ A, 3 + ∑ _i ∈ B, 8 := by simp [Nat.mul_comm]
    _ = ∑ i : Fin m, (if x i = 2 then 3 else 0) +
          ∑ i : Fin m, (if x i = 3 then 8 else 0) := by
        simp only [A, B, Finset.sum_filter]
    _ = ∑ i : Fin m, ((if x i = 2 then 3 else 0) + (if x i = 3 then 8 else 0)) :=
        (Finset.sum_add_distrib).symm
    _ = ∑ i : Fin m, (x i ^ 2 - 1) :=
        Finset.sum_congr rfl fun i _ ↦ (hterm i).symm

/-- If `m ≤ n`, `n - m ≤ 14`, and `n` is a sum of `m` nonzero squares, then `n - m = 3 * a + 8 * b`
for some `a, b : ℕ` with `a + b ≤ m`. -/
theorem exists_three_mul_add_eight_mul_of_isSumNonzeroSquares {m n : ℕ}
    (hmn : m ≤ n) (hle : n - m ≤ 14) (hn : n.IsSumNonzeroSquares m) :
    ∃ a b : ℕ, a + b ≤ m ∧ 3 * a + 8 * b = n - m := by
  rcases hn with ⟨x, hx_pos, hsum⟩
  have hsub := sum_sq_sub_one_eq hmn x hx_pos hsum
  have hx_le : ∀ i : Fin m, x i ≤ 3 := by
    intro i
    have hi : x i ^ 2 - 1 ≤ n - m := by
      rw [← hsub]
      exact Finset.single_le_sum (f := fun j ↦ x j ^ 2 - 1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    by_contra hx4
    have h16 : 16 ≤ x i ^ 2 := by nlinarith
    omega
  exact exists_three_mul_add_eight_mul_of_le_three hmn x hx_pos hx_le hsum

/-- For every `d ∈ {1, 2, 4, 5, 7, 10, 13}`, `m + d` is not a sum of `m` nonzero squares. -/
theorem not_isSumNonzeroSquares_of_add_mem_obstruction {m d : ℕ}
    (hd : d ∈ ({1, 2, 4, 5, 7, 10, 13} : Finset ℕ)) :
    ¬ (m + d).IsSumNonzeroSquares m := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  intro h
  obtain ⟨a, b, _, hab⟩ := exists_three_mul_add_eight_mul_of_isSumNonzeroSquares
    (Nat.le_add_right m d) (by omega) h
  omega

/-- `33` is not a sum of five nonzero squares. -/
theorem not_isSumNonzeroSquares_thirtyThree_five : ¬ Nat.IsSumNonzeroSquares 33 5 := by
  rintro ⟨x, hx_pos, hsum⟩
  have hsub_sq : ∀ i : Fin 5, (33 - x i ^ 2).IsSumNonzeroSquares 4 := by
    intro i
    have hsplit : x i ^ 2 + ∑ j : Fin 4, x (i.succAbove j) ^ 2 = 33 := by
      rw [← Fin.sum_univ_succAbove (fun k ↦ x k ^ 2) i]
      exact hsum
    refine ⟨fun j ↦ x (i.succAbove j), fun j ↦ hx_pos _, ?_⟩
    exact Nat.eq_sub_of_add_eq' hsplit
  have hx_le3 : ∀ i : Fin 5, x i ≤ 3 := by
    intro i
    have h4 : 4 ≤ 33 - x i ^ 2 := (hsub_sq i).le
    have h29 : x i ^ 2 ≤ 29 := by omega
    have hx5 : x i ≤ 5 := by nlinarith
    have hx1 := hx_pos i
    rcases (by omega : x i ≤ 3 ∨ x i = 4 ∨ x i = 5) with h3 | h4eq | h5eq
    · exact h3
    · exfalso
      have hsub_i := hsub_sq i
      rw [h4eq] at hsub_i
      exact not_isSumNonzeroSquares_of_add_mem_obstruction (m := 4) (d := 13) (by decide)
        (by simpa using hsub_i)
    · exfalso
      have hsub_i := hsub_sq i
      rw [h5eq] at hsub_i
      exact not_isSumNonzeroSquares_of_add_mem_obstruction (m := 4) (d := 4) (by decide)
        (by simpa using hsub_i)
  obtain ⟨a, b, hab_le, hab_eq⟩ :=
    exists_three_mul_add_eight_mul_of_le_three (by decide) x hx_pos hx_le3 hsum
  omega

/-- No element satisfying `Nat.isDubouisHigherExceptional m` is a sum of `m` nonzero squares. -/
theorem not_isSumNonzeroSquares_of_isDubouisHigherExceptional {m n : ℕ}
    (hn : isDubouisHigherExceptional m n) : ¬ n.IsSumNonzeroSquares m := by
  rw [isDubouisHigherExceptional_iff] at hn
  rcases hn with ⟨_, hnm⟩ | hmem
  · exact IsSumNonzeroSquares.not_of_lt hnm
  · rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact not_isSumNonzeroSquares_of_add_mem_obstruction (by decide)

/-- No element of `Nat.dubouisFiveExceptionalFinset` is a sum of five nonzero squares. -/
theorem not_isSumNonzeroSquares_five_of_mem_dubouisFiveExceptionalFinset {n : ℕ}
    (hn : n ∈ dubouisFiveExceptionalFinset) : ¬ n.IsSumNonzeroSquares 5 := by
  rw [mem_dubouisFiveExceptionalFinset_iff] at hn
  rcases eq_or_ne n 33 with rfl | h33
  · exact not_isSumNonzeroSquares_thirtyThree_five
  · exact not_isSumNonzeroSquares_of_isDubouisHigherExceptional (by
      rw [isDubouisHigherExceptional_iff]
      omega)

/-! ### Dubouis's theorem for $m \ge 5$ nonzero squares -/

private lemma mem_small_odd_of_odd_of_isDubouisFourExceptional {k : ℕ}
    (hk_odd : k % 2 = 1) (hk : k.isDubouisFourExceptional) :
    k ∈ ({1, 3, 5, 9, 11, 17, 29, 41} : Finset ℕ) := by
  rw [isDubouisFourExceptional_iff] at hk
  rcases hk with hmem | ⟨r, hr | hr | hr⟩
  · exact hmem
  all_goals omega

/-- Every positive natural number outside `Nat.dubouisFiveExceptionalFinset` is a sum of five
nonzero squares. -/
theorem isSumNonzeroSquares_five_of_not_mem_dubouisFiveExceptionalFinset {n : ℕ}
    (hn_pos : 0 < n) (hn_not : n ∉ dubouisFiveExceptionalFinset) :
    n.IsSumNonzeroSquares 5 := by
  rw [mem_dubouisFiveExceptionalFinset_iff] at hn_not
  have hn5 : 5 ≤ n := by omega
  by_cases h1 : ¬ (n - 1).isDubouisFourExceptional
  · have h4 := isSumNonzeroSquares_four_of_not_isDubouisFourExceptional (by omega) h1
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n), one_pow] using
      h4.succ_add_sq (a := 1) (by decide)
  · have hn6 : 6 ≤ n := by
      by_contra hlt
      have hn5eq : n = 5 := by omega
      subst hn5eq
      exact h1 (by simpa using not_isDubouisFourExceptional_four_mul_of_odd (m := 1) odd_one)
    by_cases h4 : ¬ (n - 4).isDubouisFourExceptional
    · have h4sq := isSumNonzeroSquares_four_of_not_isDubouisFourExceptional (by omega) h4
      simpa only [Nat.sub_add_cancel (by omega : 4 ≤ n), show 2 ^ 2 = 4 by decide] using
        h4sq.succ_add_sq (a := 2) (by decide)
    · exfalso
      push Not at h1 h4
      rcases Nat.mod_two_eq_zero_or_one n with hn_even | hn_odd
      · have hmem := mem_small_odd_of_odd_of_isDubouisFourExceptional (by omega) h1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        have hn_cand : n = 30 ∨ n = 42 := by omega
        rcases hn_cand with rfl | rfl
        · have h26 := (mod_four_eq_two_mul_four_pow_isDubouisFourExceptional_iff
            (m := 26) (by decide) 0).mp (by simpa using h4)
          omega
        · have h38 := (mod_four_eq_two_mul_four_pow_isDubouisFourExceptional_iff
            (m := 38) (by decide) 0).mp (by simpa using h4)
          omega
      · have hmem := mem_small_odd_of_odd_of_isDubouisFourExceptional (by omega) h4
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        have hn_cand : n = 13 ∨ n = 21 ∨ n = 45 := by omega
        rcases hn_cand with rfl | rfl | rfl
        · exact not_isDubouisFourExceptional_four_mul_of_odd (m := 3) (by decide)
            (by simpa using h1)
        · exact not_isDubouisFourExceptional_four_mul_of_odd (m := 5) (by decide)
            (by simpa using h1)
        · exact not_isDubouisFourExceptional_four_mul_of_odd (m := 11) (by decide)
            (by simpa using h1)

/-- **Dubouis's theorem for five nonzero squares**: a positive natural number `n` is a sum of
five nonzero squares if and only if `n ∉ Nat.dubouisFiveExceptionalFinset`. -/
theorem isSumNonzeroSquares_five_iff_not_mem {n : ℕ} (hn : 0 < n) :
    n.IsSumNonzeroSquares 5 ↔ n ∉ dubouisFiveExceptionalFinset :=
  ⟨fun h hmem ↦ not_isSumNonzeroSquares_five_of_mem_dubouisFiveExceptionalFinset hmem h,
    isSumNonzeroSquares_five_of_not_mem_dubouisFiveExceptionalFinset hn⟩

/-- Set form of Dubouis's theorem for five nonzero squares:
`sumNonzeroSquaresSet 5 = {n | 0 < n ∧ n ∉ Nat.dubouisFiveExceptionalFinset}`. -/
theorem sumNonzeroSquaresSet_five :
    sumNonzeroSquaresSet 5 = {n : ℕ | 0 < n ∧ n ∉ dubouisFiveExceptionalFinset} := by
  ext n
  rw [mem_sumNonzeroSquaresSet]
  exact ⟨fun h ↦ ⟨h.pos (by decide),
      (isSumNonzeroSquares_five_iff_not_mem (h.pos (by decide))).mp h⟩,
    fun ⟨hn, hex⟩ ↦ (isSumNonzeroSquares_five_iff_not_mem hn).mpr hex⟩

/-- Every positive natural number outside `Nat.isDubouisHigherExceptional 6` is a sum of six
nonzero squares. -/
theorem isSumNonzeroSquares_six_of_not_isDubouisHigherExceptional {n : ℕ}
    (hn_pos : 0 < n) (hn_not : ¬ isDubouisHigherExceptional 6 n) :
    n.IsSumNonzeroSquares 6 := by
  rw [isDubouisHigherExceptional_iff] at hn_not
  have hn6 : 6 ≤ n := by omega
  rcases eq_or_ne n 34 with rfl | h34
  · have h4 : (21 : ℕ).IsSumNonzeroSquares 4 :=
      isSumNonzeroSquares_four_iff.mpr
        ⟨3, 2, 2, 2, by decide, by decide, by decide, by decide, by decide⟩
    exact (h4.succ_add_sq (a := 2) (by decide)).succ_add_sq (a := 3) (by decide)
  · have h5not : n - 1 ∉ dubouisFiveExceptionalFinset := by
      rw [mem_dubouisFiveExceptionalFinset_iff]
      omega
    have h5 := isSumNonzeroSquares_five_of_not_mem_dubouisFiveExceptionalFinset (by omega) h5not
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n), one_pow] using
      h5.succ_add_sq (a := 1) (by decide)

/-- For every `m ≥ 6`, every positive natural number outside `Nat.isDubouisHigherExceptional m`
is a sum of `m` nonzero squares. -/
theorem isSumNonzeroSquares_of_six_le_of_not_isDubouisHigherExceptional {m n : ℕ}
    (hm : 6 ≤ m) (hn_pos : 0 < n) (hn_not : ¬ isDubouisHigherExceptional m n) :
    n.IsSumNonzeroSquares m := by
  induction m, hm using Nat.le_induction generalizing n with
  | base => exact isSumNonzeroSquares_six_of_not_isDubouisHigherExceptional hn_pos hn_not
  | succ m hm ih =>
    rw [isDubouisHigherExceptional_succ_iff (by omega)] at hn_not
    push Not at hn_not
    have hpred := ih (by omega) fun h ↦ hn_not.2 (n - 1) h (by omega)
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n), one_pow] using
      hpred.succ_add_sq (a := 1) (by decide)

/-- **Dubouis's theorem for `m ≥ 6` nonzero squares**: for every `m ≥ 6` and positive `n`, `n` is
a sum of `m` nonzero squares if and only if `¬ Nat.isDubouisHigherExceptional m n`. -/
theorem isSumNonzeroSquares_iff_not_isDubouisHigherExceptional {m n : ℕ}
    (hm : 6 ≤ m) (hn : 0 < n) :
    n.IsSumNonzeroSquares m ↔ ¬ isDubouisHigherExceptional m n :=
  ⟨fun h hex ↦ not_isSumNonzeroSquares_of_isDubouisHigherExceptional hex h,
    isSumNonzeroSquares_of_six_le_of_not_isDubouisHigherExceptional hm hn⟩

/-- Set form of Dubouis's theorem for `m ≥ 6`:
`sumNonzeroSquaresSet m = {n | 0 < n ∧ ¬ Nat.isDubouisHigherExceptional m n}`. -/
theorem sumNonzeroSquaresSet_of_six_le {m : ℕ} (hm : 6 ≤ m) :
    sumNonzeroSquaresSet m = {n : ℕ | 0 < n ∧ ¬ isDubouisHigherExceptional m n} := by
  ext n
  rw [mem_sumNonzeroSquaresSet]
  exact ⟨fun h ↦ ⟨h.pos (by omega),
      (isSumNonzeroSquares_iff_not_isDubouisHigherExceptional hm (h.pos (by omega))).mp h⟩,
    fun ⟨hn, hex⟩ ↦ (isSumNonzeroSquares_iff_not_isDubouisHigherExceptional hm hn).mpr hex⟩

/-- For every `m ≥ 6` and every `n ≥ m + 14`, `n` is a sum of `m` nonzero squares. -/
theorem isSumNonzeroSquares_of_six_le_of_add_fourteen_le {m n : ℕ}
    (hm : 6 ≤ m) (hn : m + 14 ≤ n) : n.IsSumNonzeroSquares m :=
  isSumNonzeroSquares_of_six_le_of_not_isDubouisHigherExceptional
    hm (by omega) (not_isDubouisHigherExceptional_of_add_fourteen_le hn)

/-! ### Representability thresholds and sharpness witnesses -/

/-- Every integer `n ≥ 20` is a sum of `6` nonzero squares. -/
theorem isSumNonzeroSquares_six_of_twenty_le {n : ℕ} (hn : 20 ≤ n) :
    n.IsSumNonzeroSquares 6 :=
  isSumNonzeroSquares_of_six_le_of_add_fourteen_le (by decide) hn

/-- Every integer `n ≥ 22` is a sum of `8` nonzero squares. -/
theorem isSumNonzeroSquares_eight_of_twenty_two_le {n : ℕ} (hn : 22 ≤ n) :
    n.IsSumNonzeroSquares 8 :=
  isSumNonzeroSquares_of_six_le_of_add_fourteen_le (by decide) hn

/-- For every `k ≥ 3` and every `n ≥ 2 * k + 14`, `n` is a sum of `2 * k` nonzero squares. -/
theorem isSumNonzeroSquares_two_mul_of_three_le {k n : ℕ}
    (hk : 3 ≤ k) (hn : 2 * k + 14 ≤ n) : n.IsSumNonzeroSquares (2 * k) :=
  isSumNonzeroSquares_of_six_le_of_add_fourteen_le (by omega) hn

/-- For every `k ≥ 3` and every `n ≥ 2 * k + 14`, `n` is a sum of `k` elements of
`Nat.sumNonzeroSquaresSet 2`. -/
theorem exists_fin_sum_mem_sumNonzeroSquaresSet_two_of_three_le {k n : ℕ}
    (hk : 3 ≤ k) (hn : 2 * k + 14 ≤ n) :
    ∃ A : Fin k → ℕ, (∀ i, A i ∈ sumNonzeroSquaresSet 2) ∧ (∑ i, A i) = n := by
  simpa only [mem_sumNonzeroSquaresSet] using
    isSumNonzeroSquares_two_mul_iff_exists_fin_sum.mp
      (isSumNonzeroSquares_two_mul_of_three_le hk hn)

/-- Every integer `n ≥ 34` is a sum of `5` nonzero squares. -/
theorem isSumNonzeroSquares_five_of_thirtyFour_le {n : ℕ} (hn : 34 ≤ n) :
    n.IsSumNonzeroSquares 5 := by
  refine isSumNonzeroSquares_five_of_not_mem_dubouisFiveExceptionalFinset (by omega) ?_
  simp only [mem_dubouisFiveExceptionalFinset_iff]
  omega

/-- `19` is not a sum of `6` nonzero squares (sharpness of `20 ≤ n` for `m = 6`). -/
theorem not_isSumNonzeroSquares_nineteen_six : ¬ Nat.IsSumNonzeroSquares 19 6 :=
  not_isSumNonzeroSquares_of_isDubouisHigherExceptional (isDubouisHigherExceptional_add_thirteen 6)

/-- `21` is not a sum of `8` nonzero squares (sharpness of `22 ≤ n` for `m = 8`). -/
theorem not_isSumNonzeroSquares_twentyOne_eight : ¬ Nat.IsSumNonzeroSquares 21 8 :=
  not_isSumNonzeroSquares_of_isDubouisHigherExceptional (isDubouisHigherExceptional_add_thirteen 8)

/-- For every `m : ℕ`, `m + 13` is not a sum of `m` nonzero squares (sharpness of `m + 14 ≤ n`). -/
theorem not_isSumNonzeroSquares_add_thirteen (m : ℕ) : ¬ Nat.IsSumNonzeroSquares (m + 13) m :=
  not_isSumNonzeroSquares_of_isDubouisHigherExceptional (isDubouisHigherExceptional_add_thirteen m)

/-- `34 = 4 ^ 2 + 3 ^ 2 + 2 ^ 2 + 2 ^ 2 + 1 ^ 2` is a sum of five nonzero squares (sharpness of
`33 ∉ S₅`). -/
theorem isSumNonzeroSquares_thirtyFour_five : Nat.IsSumNonzeroSquares 34 5 := by
  have h4 : (33 : ℕ).IsSumNonzeroSquares 4 :=
    isSumNonzeroSquares_four_iff.mpr
      ⟨4, 3, 2, 2, by decide, by decide, by decide, by decide, by decide⟩
  exact h4.succ_add_sq (a := 1) (by decide)

end Nat
