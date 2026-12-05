module

public import PaperLib.Combinatorics.Matroid.Catalan
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Dyck Path Area, Prefix Height, Area-Loss Bound, and Ballot Numbers

This module extends Mathlib's `DyckWord` and `PaperLib.Combinatorics.Matroid.Catalan`'s
`DyckWord.returnCount` with core enumerative statistics on Dyck paths under standard Lean axioms:

1. **Area and return count**: recursive first-return definition `DyckWord.area`, additivity
   under concatenation, nesting laws, and characterization via the prefix height profile
   `DyckWord.prefixHeight`, including the exact height-sum identity
   $\sum_{k=1}^{2N} h_k(w) = 2 a(w) + N$.
2. **Extremal paths and area-loss bound**: `DyckWord.zigzag` ($(\mathrm{UD})^N$) and
   `DyckWord.mountain` ($\mathrm{U}^N\mathrm{D}^N$), sharp bounds $0 \le a(w) \le \binom{N}{2}$
   and $1 \le m(w) \le N$, equality characterizations, and the return-count area-loss bound
   $(m(w) - 1)(2N - m(w)) \le 2\bigl(\binom{N}{2} - a(w)\bigr)$.
3. **Ballot enumeration**: first-return recurrence and closed-form Ballot formulas for
   `DyckWord.ballotCount N m` ($1 \le m \le N$).

## Main declarations

* `DyckWord.area`, `DyckWord.firstReturnRec`, `DyckWord.prefixHeight`.
* `DyckWord.sum_prefixHeight_eq`, `DyckWord.area_eq_half_sum_prefixHeight`,
  `DyckWord.returnCount_eq_card_prefixHeight_eq_zero`.
* `DyckWord.zigzag`, `DyckWord.mountain`, `DyckWord.area_le_choose_two`,
  `DyckWord.area_eq_zero_iff`, `DyckWord.returnCount_eq_semilength_iff`,
  `DyckWord.area_eq_choose_two_iff`, `DyckWord.two_mul_choose_two_sub_area_ge`.
* `DyckWord.ballotCount`, `DyckWord.ballotCount_eq_sub_choose`, `DyckWord.mul_ballotCount_eq`,
  `DyckWord.ballotCount_eq_mul_div`.
-/

public section

namespace DyckWord

open DyckStep List

private lemma toList_zero : (0 : DyckWord).toList = [] := rfl

section AreaAndReturn

/-- The area under a Dyck word, defined recursively on the first-return decomposition by
`a(0) = 0`, `a(u.nest) = u.semilength + a(u)`, and `a(u + v) = a(u) + a(v)`. -/
def area (p : DyckWord) : ℕ :=
  if _ : p = 0 then 0 else p.insidePart.semilength + p.insidePart.area + p.outsidePart.area
termination_by p.semilength
decreasing_by
  · exact semilength_insidePart_lt ‹_›
  · exact semilength_outsidePart_lt ‹_›

/-- Definitional unfolding lemma for `DyckWord.area`. -/
theorem area_def (p : DyckWord) :
    p.area =
      if p = 0 then 0 else p.insidePart.semilength + p.insidePart.area + p.outsidePart.area := by
  rw [area]; split_ifs <;> rfl

@[simp]
theorem area_zero : area 0 = 0 := by rw [area_def]; simp

@[simp]
theorem area_nest (p : DyckWord) : p.nest.area = p.semilength + p.area := by
  rw [area_def]; simp [nest_ne_zero]

@[simp]
theorem area_add (p q : DyckWord) : (p + q).area = p.area + q.area := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hpq : p + q ≠ 0 := fun h ↦ hp (add_eq_zero.mp h).1
    have hlt : p.outsidePart.semilength < p.semilength := semilength_outsidePart_lt hp
    rw [area_def (p + q), ite_eq_right_iff.mpr (fun h ↦ absurd h hpq),
      insidePart_add hp, outsidePart_add hp, area_add p.outsidePart q,
      area_def p, ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
    ring
termination_by p.semilength

/-- A Dyck word has positive return count if and only if it is nonempty. -/
theorem returnCount_pos_iff {p : DyckWord} : 0 < p.returnCount ↔ p ≠ 0 :=
  ⟨fun h hp ↦ by simp [hp] at h, fun hp ↦ one_le_returnCount hp⟩

/-- A Dyck word has zero return count if and only if it is empty. -/
theorem returnCount_eq_zero_iff {p : DyckWord} : p.returnCount = 0 ↔ p = 0 := by
  rw [← not_iff_not, ← Ne.eq_def, ← Nat.pos_iff_ne_zero]
  exact returnCount_pos_iff

/-- First-return structural induction principle on `DyckWord`: to prove `P p` for all Dyck words,
it suffices to prove `P 0` and `P (u.nest + v)` from `P u` and `P v`. -/
theorem firstReturnRec {P : DyckWord → Prop} (h0 : P 0)
    (hstep : ∀ u v : DyckWord, P u → P v → P (u.nest + v)) (p : DyckWord) : P p := by
  by_cases hp : p = 0
  · subst hp; exact h0
  · have hlt_u : p.insidePart.semilength < p.semilength := semilength_insidePart_lt hp
    have hlt_v : p.outsidePart.semilength < p.semilength := semilength_outsidePart_lt hp
    rw [← nest_insidePart_add_outsidePart hp]
    exact hstep p.insidePart p.outsidePart
      (firstReturnRec h0 hstep p.insidePart) (firstReturnRec h0 hstep p.outsidePart)
termination_by p.semilength

end AreaAndReturn

section PrefixHeight

/-- The prefix height of a Dyck word `p` after `k` steps, equal to the excess of up-steps `U`
over down-steps `D` in the first `k` letters. -/
def prefixHeight (p : DyckWord) (k : ℕ) : ℕ :=
  (p.toList.take k).count U - (p.toList.take k).count D

/-- Definitional unfolding lemma for `DyckWord.prefixHeight`. -/
theorem prefixHeight_def (p : DyckWord) (k : ℕ) :
    p.prefixHeight k = (p.toList.take k).count U - (p.toList.take k).count D := by rfl

@[simp]
theorem prefixHeight_zero_word (k : ℕ) : (0 : DyckWord).prefixHeight k = 0 := by
  simp [prefixHeight_def, toList_zero]

@[simp]
theorem prefixHeight_zero (p : DyckWord) : p.prefixHeight 0 = 0 := by
  simp [prefixHeight_def]

/-- Beyond the end of `p`, the prefix height vanishes identically. -/
theorem prefixHeight_eq_zero_of_le {p : DyckWord} {k : ℕ} (hk : 2 * p.semilength ≤ k) :
    p.prefixHeight k = 0 := by
  rw [prefixHeight_def, take_of_length_le (by simpa [two_mul_semilength_eq_length] using hk),
    p.count_U_eq_count_D, Nat.sub_self]

/-- At the end of `p`, the prefix height `p.prefixHeight p.toList.length` vanishes. -/
@[simp]
theorem prefixHeight_length (p : DyckWord) :
    p.prefixHeight p.toList.length = 0 := by
  rw [← p.two_mul_semilength_eq_length]
  exact prefixHeight_eq_zero_of_le le_rfl

/-- At `2 * p.semilength`, the prefix height vanishes. -/
theorem prefixHeight_two_mul_semilength (p : DyckWord) :
    p.prefixHeight (2 * p.semilength) = 0 :=
  prefixHeight_eq_zero_of_le le_rfl

/-- Prefix height of a concatenation `p + q`. -/
theorem prefixHeight_add (p q : DyckWord) (k : ℕ) :
    (p + q).prefixHeight k =
      if k ≤ 2 * p.semilength then p.prefixHeight k
      else q.prefixHeight (k - 2 * p.semilength) := by
  have hlen : p.toList.length = 2 * p.semilength := p.two_mul_semilength_eq_length.symm
  have hU := p.count_U_eq_count_D
  rw [prefixHeight_def]
  have hlist : (p + q).toList = p.toList ++ q.toList := rfl
  rw [hlist, take_append, count_append, count_append]
  split_ifs with hk
  · have hsub : k - p.toList.length = 0 := by omega
    simp [hsub, prefixHeight_def]
  · rw [take_of_length_le (by omega), hU, hlen, prefixHeight_def]
    omega

/-- Prefix height of a nested word `p.nest`. -/
theorem prefixHeight_nest (p : DyckWord) (k : ℕ) :
    p.nest.prefixHeight k =
      if k = 0 then 0
      else if k ≤ 2 * p.semilength + 1 then p.prefixHeight (k - 1) + 1
      else 0 := by
  rcases k with _ | k
  · simp
  · have hlen : p.toList.length = 2 * p.semilength := p.two_mul_semilength_eq_length.symm
    have hle : (p.toList.take k).count D ≤ (p.toList.take k).count U := p.count_D_le_count_U k
    have hnest_list : p.nest.toList = U :: (p.toList ++ [D]) := by simp [nest]
    rw [prefixHeight_def, hnest_list]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    split_ifs with hk
    · have hk' : k ≤ p.toList.length := by omega
      rw [take_succ_cons, take_append_of_le_length hk', count_cons_self,
        count_cons_of_ne (by decide), prefixHeight_def]
      omega
    · have hlen_nest : (U :: (p.toList ++ [D])).length ≤ k + 1 := by
        rw [List.length_cons, List.length_append, hlen, List.length_singleton]
        omega
      rw [take_of_length_le hlen_nest, ← hnest_list, p.nest.count_U_eq_count_D, Nat.sub_self]

private lemma list_length_eq_count_U_add_count_D :
    ∀ l : List DyckStep, l.length = l.count U + l.count D
  | [] => rfl
  | U :: xs => by
    have ih := list_length_eq_count_U_add_count_D xs
    rw [List.length_cons, List.count_cons_self, List.count_cons_of_ne (by decide)]
    omega
  | D :: xs => by
    have ih := list_length_eq_count_U_add_count_D xs
    rw [List.length_cons, List.count_cons_of_ne (by decide), List.count_cons_self]
    omega

/-- Every intermediate prefix height at an odd index is nonzero. -/
theorem prefixHeight_odd_ne_zero (p : DyckWord) {k : ℕ} (hk : k < p.semilength) :
    p.prefixHeight (2 * k + 1) ≠ 0 := by
  have hlen_p : p.toList.length = 2 * p.semilength := p.two_mul_semilength_eq_length.symm
  have hlen : (p.toList.take (2 * k + 1)).length = 2 * k + 1 := by
    rw [length_take, hlen_p]; omega
  have hsum := list_length_eq_count_U_add_count_D (p.toList.take (2 * k + 1))
  have hle := p.count_D_le_count_U (2 * k + 1)
  rw [hlen] at hsum
  rw [prefixHeight_def]
  omega

/-- **Height-sum identity**: summing the prefix heights `h_k(w)` for `1 ≤ k ≤ 2N` yields
`2 * a(w) + N`. -/
theorem sum_prefixHeight_eq (p : DyckWord) :
    ∑ k ∈ Finset.Icc 1 (2 * p.semilength), p.prefixHeight k = 2 * p.area + p.semilength := by
  induction p using firstReturnRec with
  | h0 => simp
  | hstep u v ih_u ih_v =>
    set r := u.semilength
    set s := v.semilength
    have hsplit : Finset.Icc 1 (2 * (u.nest + v).semilength) =
        Finset.Icc 1 (2 * r + 2) ∪ Finset.Icc (2 * r + 3) (2 * r + 2 + 2 * s) := by
      rw [semilength_add, semilength_nest]
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (2 * r + 2))
        (Finset.Icc (2 * r + 3) (2 * r + 2 + 2 * s)) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have h2r : 2 * u.nest.semilength = 2 * r + 2 := by rw [semilength_nest]; ring
    have hfirst : ∑ k ∈ Finset.Icc 1 (2 * r + 2), (u.nest + v).prefixHeight k =
        2 * u.nest.area + u.nest.semilength := by
      have hsub1 : Finset.Icc 1 (2 * r + 2) =
          insert (2 * r + 2) (Finset.Icc 1 (2 * r + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub1, Finset.sum_insert (by simp)]
      have hlast : (u.nest + v).prefixHeight (2 * r + 2) = 0 := by
        have hle : 2 * r + 2 ≤ 2 * u.nest.semilength := by omega
        rw [prefixHeight_add, ite_eq_left_iff.mpr (fun h ↦ absurd hle h), ← h2r,
          u.nest.prefixHeight_two_mul_semilength]
      rw [hlast, zero_add]
      have hsub2 : Finset.Icc 1 (2 * r + 1) = insert 1 (Finset.Icc 2 (2 * r + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub2, Finset.sum_insert (by simp)]
      have h1 : (u.nest + v).prefixHeight 1 = 1 := by
        rw [prefixHeight_add, ite_eq_left_iff.mpr (fun h ↦ by omega), prefixHeight_nest]
        simp
      rw [h1]
      have hshift : ∑ k ∈ Finset.Icc 2 (2 * r + 1), (u.nest + v).prefixHeight k =
          ∑ j ∈ Finset.Icc 1 (2 * r), (u.prefixHeight j + 1) := by
        refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢
          exact ⟨j + 1, ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; simp only [Finset.mem_Icc] at hk
          rw [prefixHeight_add, ite_eq_left_iff.mpr (fun h ↦ by omega), prefixHeight_nest]
          split_ifs <;> omega
      rw [hshift, Finset.sum_add_distrib, ih_u, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      simp only [area_nest, semilength_nest, r]
      omega
    have hsecond : ∑ k ∈ Finset.Icc (2 * r + 3) (2 * r + 2 + 2 * s), (u.nest + v).prefixHeight k =
        2 * v.area + v.semilength := by
      have hshift : ∑ k ∈ Finset.Icc (2 * r + 3) (2 * r + 2 + 2 * s), (u.nest + v).prefixHeight k =
          ∑ j ∈ Finset.Icc 1 (2 * s), v.prefixHeight j := by
        refine Finset.sum_bij (fun k _ ↦ k - (2 * r + 2)) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢
          exact ⟨j + (2 * r + 2), ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; simp only [Finset.mem_Icc] at hk
          rw [prefixHeight_add]
          split_ifs with hle
          · rw [h2r] at hle; omega
          · rw [h2r]
      rw [hshift, ih_v]
    rw [hfirst, hsecond, area_add, semilength_add]
    ring

/-- Real-valued half-integer height-sum identity:
`a(w) = (1 / 2) * ∑ k ∈ Icc 1 (2N), (h_k(w) - 1 / 2)`. -/
theorem area_eq_half_sum_prefixHeight (p : DyckWord) :
    (p.area : ℝ) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (2 * p.semilength), ((p.prefixHeight k : ℝ) - 1 / 2) := by
  have hnat : (∑ k ∈ Finset.Icc 1 (2 * p.semilength), (p.prefixHeight k : ℝ)) =
      2 * (p.area : ℝ) + (p.semilength : ℝ) := by
    exact_mod_cast p.sum_prefixHeight_eq
  rw [Finset.sum_sub_distrib, hnat, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hcard : ((2 * p.semilength + 1 - 1 : ℕ) : ℝ) = 2 * (p.semilength : ℝ) := by
    simp only [Nat.add_sub_cancel]; push_cast; ring
  rw [hcard]
  ring

/-- The return count `m(w)` equals the number of positive indices `1 ≤ k ≤ 2N` at which the
prefix height `h_k(w)` vanishes. -/
theorem returnCount_eq_card_prefixHeight_eq_zero (p : DyckWord) :
    p.returnCount =
      ((Finset.Icc 1 (2 * p.semilength)).filter (fun k ↦ p.prefixHeight k = 0)).card := by
  induction p using firstReturnRec with
  | h0 => simp
  | hstep u v _ ih_v =>
    set r := u.semilength
    set s := v.semilength
    have h2r : 2 * u.nest.semilength = 2 * r + 2 := by rw [semilength_nest]; ring
    have hsplit : Finset.Icc 1 (2 * (u.nest + v).semilength) =
        Finset.Icc 1 (2 * r + 2) ∪ Finset.Icc (2 * r + 3) (2 * r + 2 + 2 * s) := by
      rw [semilength_add, semilength_nest]
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (2 * r + 2))
        (Finset.Icc (2 * r + 3) (2 * r + 2 + 2 * s)) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj)]
    have hfirst : ((Finset.Icc 1 (2 * r + 2)).filter
        (fun k ↦ (u.nest + v).prefixHeight k = 0)) = {2 * r + 2} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hk1, hk2⟩, hk0⟩
        by_contra hne
        have hk2' : k ≤ 2 * r + 1 := by omega
        rw [prefixHeight_add, ite_eq_left_iff.mpr (fun h ↦ by omega), prefixHeight_nest] at hk0
        split_ifs at hk0; omega
      · rintro rfl
        have hle : 2 * r + 2 ≤ 2 * u.nest.semilength := by omega
        refine ⟨⟨by omega, le_rfl⟩, ?_⟩
        rw [prefixHeight_add, ite_eq_left_iff.mpr (fun h ↦ absurd hle h), ← h2r,
          u.nest.prefixHeight_two_mul_semilength]
    have hsecond : ((Finset.Icc (2 * r + 3) (2 * r + 2 + 2 * s)).filter
        (fun k ↦ (u.nest + v).prefixHeight k = 0)).card =
        ((Finset.Icc 1 (2 * s)).filter (fun j ↦ v.prefixHeight j = 0)).card := by
      refine Finset.card_bij (fun k _ ↦ k - (2 * r + 2)) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        have hkw := hk.2
        rw [prefixHeight_add] at hkw
        split_ifs at hkw with hle
        · rw [h2r] at hle; omega
        · rw [h2r] at hkw; exact ⟨⟨by omega, by omega⟩, hkw⟩
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        refine ⟨j + (2 * r + 2), ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rw [prefixHeight_add]
        split_ifs with hle
        · rw [h2r] at hle; omega
        · rw [h2r]; simpa using hj.2
    rw [hfirst, Finset.card_singleton, hsecond, ← ih_v, returnCount_add, returnCount_nest]

end PrefixHeight

section ExtremalPaths

/-- The zigzag Dyck word `(UD)^N` of semilength `N`, attaining minimum area `0` and maximum
return count `N`. -/
def zigzag : ℕ → DyckWord
  | 0 => 0
  | n + 1 => zigzag n + (0 : DyckWord).nest

@[simp] theorem zigzag_zero : zigzag 0 = 0 := by rfl

@[simp] theorem zigzag_succ (n : ℕ) : zigzag (n + 1) = zigzag n + (0 : DyckWord).nest := by rfl

@[simp]
theorem semilength_zigzag (n : ℕ) : (zigzag n).semilength = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

@[simp]
theorem area_zigzag (n : ℕ) : (zigzag n).area = 0 := by
  induction n with
  | zero => rw [zigzag_zero, area_zero]
  | succ n ih => simp [ih]

@[simp]
theorem returnCount_zigzag (n : ℕ) : (zigzag n).returnCount = n := by
  induction n with
  | zero => rw [zigzag_zero, returnCount_zero]
  | succ n ih => simp [ih]

/-- The elevated mountain Dyck word `U^N D^N` of semilength `N`, attaining maximum area `choose N 2`
and minimum return count `1` (for `N ≥ 1`). -/
def mountain : ℕ → DyckWord
  | 0 => 0
  | n + 1 => (mountain n).nest

@[simp] theorem mountain_zero : mountain 0 = 0 := by rfl

@[simp] theorem mountain_succ (n : ℕ) : mountain (n + 1) = (mountain n).nest := by rfl

@[simp]
theorem semilength_mountain (n : ℕ) : (mountain n).semilength = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

@[simp]
theorem area_mountain (n : ℕ) : (mountain n).area = Nat.choose n 2 := by
  induction n with
  | zero => rw [mountain_zero, area_zero]; rfl
  | succ n ih =>
    rw [mountain_succ, area_nest, semilength_mountain, ih, Nat.choose_succ_succ,
      Nat.choose_one_right, add_comm]

/-- For `N ≥ 1`, the mountain Dyck word `U^N D^N` has return count `1`. -/
theorem returnCount_mountain {n : ℕ} (hn : 0 < n) : (mountain n).returnCount = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp

private lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]

private lemma choose_two_add_choose_two_le (a b : ℕ) :
    Nat.choose a 2 + Nat.choose b 2 ≤ Nat.choose (a + b) 2 := by
  have h1 := two_mul_choose_two a
  have h2 := two_mul_choose_two b
  have h3 := two_mul_choose_two (a + b)
  rcases a with _ | a
  · simp
  · rcases b with _ | b
    · simp
    · simp at h1 h2 h3 ⊢; nlinarith

/-- Sharp upper bound on the area of a Dyck word of semilength `N`: `a(w) ≤ choose N 2`. -/
theorem area_le_choose_two (p : DyckWord) : p.area ≤ Nat.choose p.semilength 2 := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hlt_u : p.insidePart.semilength < p.semilength := semilength_insidePart_lt hp
    have hlt_v : p.outsidePart.semilength < p.semilength := semilength_outsidePart_lt hp
    have ih_u := area_le_choose_two p.insidePart
    have ih_v := area_le_choose_two p.outsidePart
    have hdecomp := nest_insidePart_add_outsidePart hp
    rw [← hdecomp, area_add, area_nest, semilength_add, semilength_nest]
    have hnest : p.insidePart.semilength + Nat.choose p.insidePart.semilength 2 =
        Nat.choose (p.insidePart.semilength + 1) 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    calc p.insidePart.semilength + p.insidePart.area + p.outsidePart.area
        ≤ (p.insidePart.semilength + Nat.choose p.insidePart.semilength 2) +
            Nat.choose p.outsidePart.semilength 2 := by omega
      _ = Nat.choose (p.insidePart.semilength + 1) 2 + Nat.choose p.outsidePart.semilength 2 := by
          rw [hnest]
      _ ≤ Nat.choose (p.insidePart.semilength + 1 + p.outsidePart.semilength) 2 :=
          choose_two_add_choose_two_le _ _
termination_by p.semilength

private lemma nest_zero_add_zigzag :
    ∀ n : ℕ, (0 : DyckWord).nest + zigzag n = zigzag n + (0 : DyckWord).nest
  | 0 => by simp
  | n + 1 => by rw [zigzag_succ, ← add_assoc, nest_zero_add_zigzag n]

private lemma eq_zigzag_of_area_eq_zero (p : DyckWord) (ha : p.area = 0) :
    p = zigzag p.semilength := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hlt_v : p.outsidePart.semilength < p.semilength := semilength_outsidePart_lt hp
    have hdecomp := nest_insidePart_add_outsidePart hp
    rw [← hdecomp, area_add, area_nest] at ha
    have hu0 : p.insidePart.semilength = 0 := by omega
    have hu : p.insidePart = 0 := by
      rw [← toList_eq_nil, ← length_eq_zero_iff, ← two_mul_semilength_eq_length, hu0]
    have hv0 : p.outsidePart.area = 0 := by omega
    have ih_v := eq_zigzag_of_area_eq_zero p.outsidePart hv0
    have hlen : p.semilength = p.outsidePart.semilength + 1 := by
      have h := semilength_insidePart_add_semilength_outsidePart_add_one hp
      omega
    rw [hlen, zigzag_succ]
    nth_rw 1 [← hdecomp]
    rw [hu, ih_v, semilength_zigzag, nest_zero_add_zigzag]
termination_by p.semilength

/-- A Dyck word has area `0` if and only if it is the zigzag path `(UD)^N`. -/
theorem area_eq_zero_iff (p : DyckWord) : p.area = 0 ↔ p = zigzag p.semilength :=
  ⟨eq_zigzag_of_area_eq_zero p, fun h ↦ by nth_rw 1 [h]; rw [area_zigzag]⟩

private lemma eq_zigzag_of_returnCount_eq_semilength (p : DyckWord)
    (hm : p.returnCount = p.semilength) : p = zigzag p.semilength := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hlt_v : p.outsidePart.semilength < p.semilength := semilength_outsidePart_lt hp
    have hdecomp := nest_insidePart_add_outsidePart hp
    have hle_v := returnCount_le_semilength p.outsidePart
    have hlen := semilength_insidePart_add_semilength_outsidePart_add_one hp
    have hret : p.returnCount = 1 + p.outsidePart.returnCount := by
      conv_lhs => rw [← hdecomp, returnCount_add, returnCount_nest]
    have hu0 : p.insidePart.semilength = 0 := by omega
    have hu : p.insidePart = 0 := by
      rw [← toList_eq_nil, ← length_eq_zero_iff, ← two_mul_semilength_eq_length, hu0]
    have hv : p.outsidePart = zigzag p.outsidePart.semilength :=
      eq_zigzag_of_returnCount_eq_semilength p.outsidePart (by omega)
    have hlen' : p.semilength = p.outsidePart.semilength + 1 := by omega
    rw [hlen', zigzag_succ]
    nth_rw 1 [← hdecomp]
    rw [hu, hv, semilength_zigzag, nest_zero_add_zigzag]
termination_by p.semilength

/-- A Dyck word has return count equal to its semilength if and only if it is the zigzag path. -/
theorem returnCount_eq_semilength_iff (p : DyckWord) :
    p.returnCount = p.semilength ↔ p = zigzag p.semilength :=
  ⟨eq_zigzag_of_returnCount_eq_semilength p, fun h ↦ by nth_rw 1 [h]; rw [returnCount_zigzag]⟩

private lemma eq_mountain_of_area_eq_choose_two (p : DyckWord)
    (ha : p.area = Nat.choose p.semilength 2) : p = mountain p.semilength := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hlt_u : p.insidePart.semilength < p.semilength := semilength_insidePart_lt hp
    have hdecomp := nest_insidePart_add_outsidePart hp
    have hle_u := area_le_choose_two p.insidePart
    have hle_v := area_le_choose_two p.outsidePart
    obtain ⟨a, ha_eq⟩ : ∃ a, a = p.insidePart.semilength + 1 := ⟨_, rfl⟩
    obtain ⟨b, hb_eq⟩ : ∃ b, b = p.outsidePart.semilength := ⟨_, rfl⟩
    have hle_v' : p.outsidePart.area ≤ Nat.choose b 2 := hb_eq ▸ hle_v
    have hnest : p.insidePart.semilength + Nat.choose p.insidePart.semilength 2 =
        Nat.choose a 2 := by
      rw [ha_eq, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hlen : p.semilength = a + b := by
      rw [← hdecomp, semilength_add, semilength_nest, ha_eq, hb_eq]
    have harea : p.area = p.insidePart.semilength + p.insidePart.area + p.outsidePart.area := by
      conv_lhs => rw [← hdecomp, area_add, area_nest]
    rw [harea, hlen] at ha
    have hle_sum := choose_two_add_choose_two_le a b
    have hsum : Nat.choose a 2 + Nat.choose b 2 = Nat.choose (a + b) 2 := by omega
    have h2a := two_mul_choose_two a
    have h2b := two_mul_choose_two b
    have h2ab := two_mul_choose_two (a + b)
    have hb0 : b = 0 := by
      rcases b with _ | b
      · rfl
      · exfalso
        have ha1 : 1 ≤ a := by omega
        rcases a with _ | a
        · omega
        · simp at h2a h2b h2ab
          nlinarith
    have hb0' : p.outsidePart.semilength = 0 := hb_eq.symm.trans hb0
    have hv0 : p.outsidePart = 0 :=
      toList_eq_nil.mp (length_eq_zero_iff.mp (by rw [← two_mul_semilength_eq_length, hb0']))
    have hv0_area : p.outsidePart.area = 0 := by rw [hv0, area_zero]
    rw [hv0_area, add_zero, hb0, add_zero] at ha
    have hu_area : p.insidePart.area = Nat.choose p.insidePart.semilength 2 := by omega
    have ih_u := eq_mountain_of_area_eq_choose_two p.insidePart hu_area
    have hlen' : p.semilength = p.insidePart.semilength + 1 := by omega
    rw [hlen', mountain_succ, ← ih_u]
    nth_rw 1 [← hdecomp]
    rw [hv0, add_zero]
termination_by p.semilength

/-- A Dyck word of semilength `N` attains the maximum area `choose N 2` if and only if it is the
elevated mountain path `U^N D^N`. -/
theorem area_eq_choose_two_iff (p : DyckWord) :
    p.area = Nat.choose p.semilength 2 ↔ p = mountain p.semilength :=
  ⟨eq_mountain_of_area_eq_choose_two p, fun h ↦ by nth_rw 1 [h]; rw [area_mountain, h]⟩

/-- **Dyck-path return-count area-loss bound.** Every Dyck word `p` of semilength `N` and return
count `m` satisfies `(m - 1) * (2N - m) ≤ 2 * (choose N 2 - a(p))`. -/
theorem two_mul_choose_two_sub_area_ge (p : DyckWord) :
    (p.returnCount - 1) * (2 * p.semilength - p.returnCount) ≤
      2 * (Nat.choose p.semilength 2 - p.area) := by
  induction p using firstReturnRec with
  | h0 => simp
  | hstep u v _ ih_v =>
    by_cases hv : v = 0
    · subst hv; simp
    · have hm_pos : 1 ≤ v.returnCount := one_le_returnCount hv
      have hm_le : v.returnCount ≤ v.semilength := returnCount_le_semilength v
      have hu_le : u.area ≤ Nat.choose u.semilength 2 := area_le_choose_two u
      have hv_le : v.area ≤ Nat.choose v.semilength 2 := area_le_choose_two v
      have hp_le : (u.nest + v).area ≤ Nat.choose (u.nest + v).semilength 2 :=
        area_le_choose_two (u.nest + v)
      rw [returnCount_add, returnCount_nest, semilength_add, semilength_nest, area_add, area_nest]
      rw [semilength_add, semilength_nest, area_add, area_nest] at hp_le
      set a := u.semilength
      set s := v.semilength
      set m := v.returnCount
      have h2a := two_mul_choose_two a
      have h2s := two_mul_choose_two s
      have h2tot := two_mul_choose_two (a + 1 + s)
      have hsub1 : 1 + m - 1 = m := Nat.add_sub_cancel_left 1 m
      rw [hsub1, Nat.mul_sub_left_distrib 2, h2tot]
      rw [Nat.mul_sub_left_distrib 2, h2s] at ih_v
      have h2u : 2 * u.area ≤ a * (a - 1) := by linarith
      have h2v : 2 * v.area ≤ s * (s - 1) := by linarith
      have hs1 : 1 ≤ s := hm_pos.trans hm_le
      have h2m_le1 : m ≤ 2 * s := by omega
      have h2m_le2 : 1 + m ≤ 2 * (a + 1 + s) := by omega
      have hprod_le : 2 * (a + u.area + v.area) ≤ (a + 1 + s) * (a + 1 + s - 1) := by linarith
      have htot_sub : a + 1 + s - 1 = a + s := by omega
      rw [htot_sub] at hprod_le ⊢
      zify [hm_pos, hs1, h2m_le1, h2m_le2, h2v, hprod_le] at ih_v h2u ⊢
      have ha_prod : (a : ℤ) * ((a - 1 : ℕ) : ℤ) = (a : ℤ) * ((a : ℤ) - 1) := by
        rcases a with _ | a' <;> simp
      rw [ha_prod] at h2u
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) a) (show (0 : ℤ) ≤ (s : ℤ) - m by omega)]

end ExtremalPaths

section BallotNumbers

/-- The number of Dyck words of semilength `N` with exactly `m` returns to the horizontal axis. -/
def ballotCount (N m : ℕ) : ℕ :=
  Fintype.card {p : {p : DyckWord // p.semilength = N} // p.1.returnCount = m}

/-- Definitional unfolding lemma for `DyckWord.ballotCount`. -/
theorem ballotCount_def (N m : ℕ) :
    ballotCount N m =
      Fintype.card {p : {p : DyckWord // p.semilength = N} // p.1.returnCount = m} := by rfl

private def ballotSubtypeEquiv (N m : ℕ) :
    {p : {p : DyckWord // p.semilength = N} // p.1.returnCount = m} ≃
      {p : DyckWord // p.semilength = N ∧ p.returnCount = m} where
  toFun p := ⟨p.1.1, p.1.2, p.2⟩
  invFun p := ⟨⟨p.1, p.2.1⟩, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For `m = 0`, `ballotCount N 0` is `1` if `N = 0` and `0` otherwise. -/
theorem ballotCount_zero_right (N : ℕ) : ballotCount N 0 = if N = 0 then 1 else 0 := by
  rw [ballotCount_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [↓reduceIte, Fintype.card_eq_one_iff]
    refine ⟨⟨⟨0, rfl⟩, returnCount_zero⟩, fun ⟨⟨p, hp⟩, _⟩ ↦ Subtype.ext (Subtype.ext ?_)⟩
    exact toList_eq_nil.mp (length_eq_zero_iff.mp (by rw [← two_mul_semilength_eq_length, hp]))
  · simp only [hN.ne', ↓reduceIte, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨⟨p, hp1⟩, hp2⟩ ↦ ?_⟩
    have hp0 := returnCount_eq_zero_iff.mp hp2
    subst hp0
    simp at hp1
    omega

/-- When `m = N`, the unique Dyck path of semilength `N` with `N` returns is the zigzag path,
so `ballotCount N N = 1`. -/
theorem ballotCount_self (N : ℕ) : ballotCount N N = 1 := by
  rw [ballotCount_def, Fintype.card_eq_one_iff]
  refine ⟨⟨⟨zigzag N, semilength_zigzag N⟩, returnCount_zigzag N⟩,
    fun ⟨⟨p, hp1⟩, hp2⟩ ↦ Subtype.ext (Subtype.ext ?_)⟩
  have h := (returnCount_eq_semilength_iff p).mp (hp2.trans hp1.symm)
  rwa [hp1] at h

/-- When `m > N`, there are no Dyck words of semilength `N` with `m` returns. -/
theorem ballotCount_lt {N m : ℕ} (hm : N < m) : ballotCount N m = 0 := by
  rw [ballotCount_def, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨⟨p, hp1⟩, hp2⟩ ↦ ?_⟩
  have hle : p.returnCount ≤ p.semilength := returnCount_le_semilength p
  dsimp only at hp2
  omega

private def ballotSplitEquiv {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) :
    {p : DyckWord // p.semilength = N ∧ p.returnCount = m} ≃
      {v : DyckWord // v.semilength = N - 1 ∧ v.returnCount = m - 1} ⊕
        {w : DyckWord // w.semilength = N ∧ w.returnCount = m + 1} where
  toFun p :=
    if h0 : p.1.insidePart = 0 then
      Sum.inl ⟨p.1.outsidePart, by
        have hp_ne : p.1 ≠ 0 := returnCount_pos_iff.mp (by omega)
        have hlen := semilength_insidePart_add_semilength_outsidePart_add_one hp_ne
        have hret := congrArg returnCount (nest_insidePart_add_outsidePart hp_ne)
        rw [returnCount_add, returnCount_nest] at hret
        have hu0 : p.1.insidePart.semilength = 0 := by rw [h0]; rfl
        exact ⟨by omega, by omega⟩⟩
    else
      let a := p.1.insidePart.insidePart
      let b := p.1.insidePart.outsidePart
      let v := p.1.outsidePart
      Sum.inr ⟨a.nest + (b.nest + v), by
        have hp_ne : p.1 ≠ 0 := returnCount_pos_iff.mp (by omega)
        have hdecomp := nest_insidePart_add_outsidePart hp_ne
        have hdecomp_in := nest_insidePart_add_outsidePart h0
        have hlen1 := congrArg semilength hdecomp
        have hlen2 := congrArg semilength hdecomp_in
        have hret1 := congrArg returnCount hdecomp
        simp only [semilength_add, semilength_nest] at hlen1 hlen2
        rw [returnCount_add, returnCount_nest] at hret1
        simp only [semilength_add, semilength_nest, returnCount_add, returnCount_nest]
        dsimp only [a, b, v]
        exact ⟨by omega, by omega⟩⟩
  invFun
    | Sum.inl v =>
      ⟨(0 : DyckWord).nest + v.1, by
        simp only [semilength_add, semilength_nest, semilength_zero, zero_add,
          returnCount_add, returnCount_nest]
        exact ⟨by omega, by omega⟩⟩
    | Sum.inr w =>
      let a := w.1.insidePart
      let b := w.1.outsidePart.insidePart
      let v := w.1.outsidePart.outsidePart
      ⟨(a.nest + b).nest + v, by
        have hw_ne : w.1 ≠ 0 := returnCount_pos_iff.mp (by omega)
        have hdecomp1 := nest_insidePart_add_outsidePart hw_ne
        have hw_out_ne : w.1.outsidePart ≠ 0 := by
          intro h0
          have hret := congrArg returnCount hdecomp1
          rw [returnCount_add, returnCount_nest, h0, returnCount_zero, add_zero] at hret
          omega
        have hdecomp2 := nest_insidePart_add_outsidePart hw_out_ne
        have hlen1 := congrArg semilength hdecomp1
        have hlen2 := congrArg semilength hdecomp2
        have hret1 := congrArg returnCount hdecomp1
        have hret2 := congrArg returnCount hdecomp2
        simp only [semilength_add, semilength_nest] at hlen1 hlen2
        rw [returnCount_add, returnCount_nest] at hret1 hret2
        simp only [semilength_add, semilength_nest, returnCount_add, returnCount_nest]
        dsimp only [a, b, v]
        exact ⟨by omega, by omega⟩⟩
  left_inv p := by
    have hp_ne : p.1 ≠ 0 := returnCount_pos_iff.mp (by omega)
    have hdecomp := nest_insidePart_add_outsidePart hp_ne
    dsimp only
    split_ifs with h0
    · ext1; dsimp only; rw [← h0, hdecomp]
    · ext1; dsimp only
      simp only [insidePart_nest, outsidePart_nest, zero_add, insidePart_add nest_ne_zero,
        outsidePart_add nest_ne_zero]
      rw [nest_insidePart_add_outsidePart h0, hdecomp]
  right_inv x := by
    rcases x with v | w
    · dsimp only
      have hne : (0 : DyckWord).nest ≠ 0 := nest_ne_zero
      have hin : ((0 : DyckWord).nest + v.1).insidePart = 0 := by
        rw [insidePart_add hne, insidePart_nest]
      simp only [hin, ↓reduceDIte]
      congr 1; ext1; dsimp only; rw [outsidePart_add hne, outsidePart_nest, zero_add]
    · dsimp only
      have hne : (w.1.insidePart.nest + w.1.outsidePart.insidePart).nest ≠ 0 := nest_ne_zero
      have hne_in :
          ((w.1.insidePart.nest + w.1.outsidePart.insidePart).nest +
            w.1.outsidePart.outsidePart).insidePart ≠ 0 := by
        rw [insidePart_add hne, insidePart_nest]
        intro h
        exact nest_ne_zero (add_eq_zero.mp h).1
      simp only [hne_in, ↓reduceDIte]
      congr 1
      ext1
      have hw_ne : w.1 ≠ 0 := returnCount_pos_iff.mp (by omega)
      have hw_out_ne : w.1.outsidePart ≠ 0 := by
        intro h0
        have hret := congrArg returnCount (nest_insidePart_add_outsidePart hw_ne)
        rw [returnCount_add, returnCount_nest, h0, returnCount_zero, add_zero] at hret
        omega
      simp only [insidePart_add hne, insidePart_nest, insidePart_add nest_ne_zero,
        outsidePart_add nest_ne_zero, outsidePart_nest, zero_add]
      rw [nest_insidePart_add_outsidePart hw_out_ne, nest_insidePart_add_outsidePart hw_ne]

/-- First-return Ballot recurrence for `1 ≤ m < N`:
`ballotCount N m = ballotCount (N - 1) (m - 1) + ballotCount N (m + 1)`. -/
theorem ballotCount_recurrence {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) :
    ballotCount N m = ballotCount (N - 1) (m - 1) + ballotCount N (m + 1) := by
  have e : {p : {p : DyckWord // p.semilength = N} // p.1.returnCount = m} ≃
      {v : {v : DyckWord // v.semilength = N - 1} // v.1.returnCount = m - 1} ⊕
        {w : {w : DyckWord // w.semilength = N} // w.1.returnCount = m + 1} :=
    (ballotSubtypeEquiv N m).trans
      ((ballotSplitEquiv hm1 hmN).trans
        (Equiv.sumCongr (ballotSubtypeEquiv (N - 1) (m - 1)).symm
          (ballotSubtypeEquiv N (m + 1)).symm))
  rw [ballotCount_def, Fintype.card_congr e, Fintype.card_sum]
  rfl

private def ballotSpec (N m : ℕ) : ℕ :=
  if m = 0 then (if N = 0 then 1 else 0)
  else if N < m then 0
  else if m = N then 1
  else Nat.choose (2 * N - m - 1) (N - m) - Nat.choose (2 * N - m - 1) (N - m - 1)

private lemma choose_mul_succ_right {n k : ℕ} (hn : 1 ≤ n) :
    n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have h1 := Nat.choose_mul (n := n' + 1) (k := k + 1) (s := 1) (by omega)
  simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h1
  have h2 := Nat.choose_mul_succ_eq n' k
  have hmul : (n' + 1) * ((n' + 1).choose (k + 1) * (k + 1)) =
      (n' + 1) * ((n' + 1).choose k * (n' + 1 - k)) := by
    calc (n' + 1) * ((n' + 1).choose (k + 1) * (k + 1))
        = (n' + 1) * ((n' + 1) * n'.choose k) := by rw [h1]
      _ = (n' + 1) * (n'.choose k * (n' + 1)) := by ring
      _ = (n' + 1) * ((n' + 1).choose k * (n' + 1 - k)) := by rw [h2]
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

private lemma mul_ballotSpec_eq {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    N * ballotSpec N m = m * Nat.choose (2 * N - m - 1) (N - m) := by
  have hm0 : m ≠ 0 := by omega
  have hNm : ¬ N < m := by omega
  simp only [ballotSpec, hm0, ↓reduceIte, hNm]
  rcases eq_or_lt_of_le hmN with rfl | hmN_lt
  · simp
  · simp only [hmN_lt.ne, ↓reduceIte]
    set n := 2 * N - m - 1
    set k := N - m - 1
    have hn1 : 1 ≤ n := by omega
    have hk1 : k + 1 = N - m := by omega
    have hnk : n - k = N := by omega
    have h1 : n.choose (N - m) * (N - m) = n.choose k * N := by
      rw [← hk1, choose_mul_succ_right hn1, hnk]
    have hNm' : (N - m) + m = N := Nat.sub_add_cancel hmN
    calc N * (n.choose (N - m) - n.choose k)
        = n.choose (N - m) * N - n.choose k * N := by
          rw [Nat.mul_sub_left_distrib, mul_comm N, mul_comm N]
      _ = n.choose (N - m) * ((N - m) + m) - n.choose k * N := by
          congr 2; exact hNm'.symm
      _ = (n.choose (N - m) * (N - m) + m * n.choose (N - m)) - n.choose k * N := by ring_nf
      _ = (n.choose k * N + m * n.choose (N - m)) - n.choose k * N := by rw [h1]
      _ = m * n.choose (N - m) := Nat.add_sub_cancel_left _ _

private lemma nat_ballot_alg (N m' : ℕ) (hN : m' + 2 ≤ N) :
    (m' + 1) * (2 * N - m' - 2) = N * m' + (m' + 2) * (N - m' - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have he1 : 2 * (m' + 2 + k) - m' - 2 = m' + 2 * k + 2 := by omega
  have he2 : m' + 2 + k - m' - 1 = k + 1 := by omega
  rw [he1, he2]
  ring

private lemma ballotSpec_recurrence {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) :
    ballotSpec N m = ballotSpec (N - 1) (m - 1) + ballotSpec N (m + 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm1)
  have hN2 : 2 ≤ N := by omega
  have hmain := mul_ballotSpec_eq hm1 hmN.le
  have hrec2 := mul_ballotSpec_eq (show 1 ≤ m' + 1 + 1 by omega) hmN
  set A := Nat.choose (2 * N - m' - 3) (N - m' - 1)
  set B := Nat.choose (2 * N - m' - 3) (N - m' - 2)
  have hmain' : N * ballotSpec N (m' + 1) =
      (m' + 1) * Nat.choose (2 * N - m' - 2) (N - m' - 1) := by
    have he1 : 2 * N - (m' + 1) - 1 = 2 * N - m' - 2 := by omega
    have he2 : N - (m' + 1) = N - m' - 1 := by omega
    rwa [he1, he2] at hmain
  have hrec2' : N * ballotSpec N (m' + 1 + 1) = (m' + 2) * B := by
    have he1 : 2 * N - (m' + 1 + 1) - 1 = 2 * N - m' - 3 := by omega
    have he2 : N - (m' + 1 + 1) = N - m' - 2 := by omega
    rwa [he1, he2] at hrec2
  have hrec1' : (N - 1) * ballotSpec (N - 1) m' = m' * A := by
    rcases m' with _ | m''
    · have h0 : ballotSpec (N - 1) 0 = 0 := by
        simp [ballotSpec, show N - 1 ≠ 0 by omega]
      simp [h0]
    · have h1 := mul_ballotSpec_eq (show 1 ≤ m'' + 1 by omega) (show m'' + 1 ≤ N - 1 by omega)
      have he1 : 2 * (N - 1) - (m'' + 1) - 1 = 2 * N - (m'' + 1) - 3 := by omega
      have he2 : N - 1 - (m'' + 1) = N - (m'' + 1) - 1 := by omega
      rwa [he1, he2] at h1
  have hpas : Nat.choose (2 * N - m' - 2) (N - m' - 1) * (N - 1) = A * (2 * N - m' - 2) := by
    have h := Nat.choose_mul_succ_eq (2 * N - m' - 3) (N - m' - 1)
    have he1 : (2 * N - m' - 3) + 1 = 2 * N - m' - 2 := by omega
    have he2 : (2 * N - m' - 2) - (N - m' - 1) = N - 1 := by omega
    rw [he1] at h
    rw [he2] at h
    exact h.symm
  have hmul_ab : (N - 1) * B = A * (N - m' - 1) := by
    have h := choose_mul_succ_right (n := 2 * N - m' - 3) (k := N - m' - 2) (by omega)
    have he1 : (N - m' - 2) + 1 = N - m' - 1 := by omega
    have he2 : 2 * N - m' - 3 - (N - m' - 2) = N - 1 := by omega
    rw [he1, he2] at h
    rw [mul_comm (N - 1) B, h]
  have halg := nat_ballot_alg N m' (by omega)
  have hprod : N * (N - 1) * ballotSpec N (m' + 1) =
      N * (N - 1) * (ballotSpec (N - 1) m' + ballotSpec N (m' + 1 + 1)) := by
    calc N * (N - 1) * ballotSpec N (m' + 1)
        = (N - 1) * (N * ballotSpec N (m' + 1)) := by ring
      _ = (m' + 1) * (Nat.choose (2 * N - m' - 2) (N - m' - 1) * (N - 1)) := by
          rw [hmain']; ring
      _ = (m' + 1) * (A * (2 * N - m' - 2)) := by rw [hpas]
      _ = A * ((m' + 1) * (2 * N - m' - 2)) := by ring
      _ = A * (N * m' + (m' + 2) * (N - m' - 1)) := by rw [halg]
      _ = N * (m' * A) + (m' + 2) * (A * (N - m' - 1)) := by ring
      _ = N * ((N - 1) * ballotSpec (N - 1) m') + (m' + 2) * ((N - 1) * B) := by
          rw [hrec1', hmul_ab]
      _ = N * ((N - 1) * ballotSpec (N - 1) m') + (N - 1) * (N * ballotSpec N (m' + 1 + 1)) := by
          rw [hrec2']; ring
      _ = N * (N - 1) * (ballotSpec (N - 1) m' + ballotSpec N (m' + 1 + 1)) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) hprod

private lemma ballotCount_eq_ballotSpec_aux :
    ∀ k N m : ℕ, 2 * N - m ≤ k → 1 ≤ m → m ≤ N →
      ballotCount N m = ballotSpec N m := by
  intro k
  induction k with
  | zero =>
    intro N m hk hm1 hmN
    omega
  | succ k ih =>
    intro N m hk hm1 hmN
    rcases eq_or_lt_of_le hmN with rfl | hmN_lt
    · have hm0 : m ≠ 0 := by omega
      rw [ballotCount_self m]
      simp [ballotSpec, hm0]
    · rw [ballotCount_recurrence hm1 hmN_lt, ballotSpec_recurrence hm1 hmN_lt]
      have hrec2 := ih N (m + 1) (by omega) (by omega) hmN_lt
      have hrec1 : ballotCount (N - 1) (m - 1) = ballotSpec (N - 1) (m - 1) := by
        rcases eq_or_lt_of_le hm1 with rfl | hm1_gt
        · rw [ballotCount_zero_right]
          simp [ballotSpec, show N - 1 ≠ 0 by omega]
        · exact ih (N - 1) (m - 1) (by omega) (by omega) (by omega)
      rw [hrec1, hrec2]

/-- Difference-of-binomials Ballot formula for `1 ≤ m < N`:
`ballotCount N m = choose (2N - m - 1) (N - m) - choose (2N - m - 1) (N - m - 1)`. -/
theorem ballotCount_eq_sub_choose {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) :
    ballotCount N m =
      Nat.choose (2 * N - m - 1) (N - m) - Nat.choose (2 * N - m - 1) (N - m - 1) := by
  have hm0 : m ≠ 0 := by omega
  have hNm : ¬ N < m := by omega
  rw [ballotCount_eq_ballotSpec_aux (2 * N - m) N m le_rfl hm1 hmN.le]
  simp only [ballotSpec, hm0, ↓reduceIte, hNm, hmN.ne]

/-- Exact multiplicative Ballot identity for all `1 ≤ m ≤ N`:
`N * ballotCount N m = m * choose (2N - m - 1) (N - m)`. -/
theorem mul_ballotCount_eq {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    N * ballotCount N m = m * Nat.choose (2 * N - m - 1) (N - m) := by
  rw [ballotCount_eq_ballotSpec_aux (2 * N - m) N m le_rfl hm1 hmN, mul_ballotSpec_eq hm1 hmN]

/-- Closed-form Ballot formula for `1 ≤ m ≤ N`:
`ballotCount N m = (m * choose (2N - m - 1) (N - m)) / N`. -/
theorem ballotCount_eq_mul_div {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ballotCount N m = (m * Nat.choose (2 * N - m - 1) (N - m)) / N := by
  rw [← mul_ballotCount_eq hm1 hmN, Nat.mul_div_cancel_left _ (by omega)]

end BallotNumbers

end DyckWord
