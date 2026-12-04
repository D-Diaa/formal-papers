module

public import PaperLib.Combinatorics.Words.Antipower.Basic
public import PaperLib.Combinatorics.Words.Antipower.ThueMorseOverlap
public import Mathlib.Data.Nat.Log

/-!
# Thue–Morse Equivalence, Dyadic Block Structure, Congruence Rigidity, and Extremal Bounds

This module develops block-level antipower theory for the canonical Thue–Morse sequence
`TauCeti.thueMorse : ℕ → Bool`:
1. **Thue–Morse equivalence**: `ThueMorseEquiv` and its kernel setoid
   `thueMorseSetoid = Setoid.ker thueMorse`.
2. **Dyadic digit-chopping block equivalence**: equality of length-`n` blocks at indices `c` and
   `c + d * 2 ^ i` reduced to `thueMorse x = thueMorse (x + d * n)` on
   `[c * n / 2 ^ i, ((c + 1) * n - 1) / 2 ^ i]`, with repeated-block existence bridges.
3. **Doubling invariance**: invariance of block equality,
   `PaperLib.List.antipowerPrefixLengths thueMorse k`, and
   `PaperLib.List.minNonAntipowerOrder thueMorse n` under scaling `n` by `2` and `2 ^ m`.
4. **Dyadic congruence rigidity and lower bounds**: for odd `n` and `3 * 2 ^ i < 2 * n`, equal
   length-`n` blocks at indices `c` and `c'` satisfy `c ≡ c' [MOD 2 ^ i]`, giving dyadic and
   logarithmic lower bounds and exact evaluations at `n = 1, 3` for
   `PaperLib.List.minNonAntipowerOrder thueMorse`.
5. **Odd antipower prefix set and extremal functions**: `thueMorseOddAntipowerSet k`, its least
   element `thueMorseMinOddAntipower k`, and the greatest odd non-member
   `thueMorseMaxOddNonAntipower k`, together with order-theoretic API and upper bounds.

## Main declarations

- `PaperLib.ThueMorse.ThueMorseEquiv`, `PaperLib.ThueMorse.thueMorseEquiv_iff`,
  `PaperLib.ThueMorse.thueMorseEquiv_iff_digits_sum_modEq`,
  `PaperLib.ThueMorse.equivalence_thueMorseEquiv`, `PaperLib.ThueMorse.thueMorseSetoid`,
  `PaperLib.ThueMorse.thueMorseSetoid_def`, `PaperLib.ThueMorse.thueMorseSetoid_r_iff`,
  `PaperLib.ThueMorse.thueMorseSetoid_eq_ker`, `PaperLib.ThueMorse.thueMorseEquiv_zero_three`,
  `PaperLib.ThueMorse.not_thueMorseEquiv_zero_one`.
- `PaperLib.ThueMorse.infSlice_thueMorse_eq_add_mul_two_pow_mul_iff`,
  `PaperLib.ThueMorse.infSlice_thueMorse_eq_add_two_pow_mul_iff`,
  `PaperLib.ThueMorse.infBlock_thueMorse_eq_add_mul_two_pow_iff`,
  `PaperLib.ThueMorse.infBlock_thueMorse_eq_add_two_pow_iff`,
  `PaperLib.ThueMorse.exists_le_infSlice_thueMorse_eq_of_forall_le_two`,
  `PaperLib.ThueMorse.exists_le_infSlice_thueMorse_eq_of_forall_le_one`.
- `PaperLib.ThueMorse.infSlice_thueMorse_two_mul_eq_iff`,
  `PaperLib.ThueMorse.infBlock_thueMorse_two_mul_eq_iff`,
  `PaperLib.ThueMorse.isAntipower_infPrefix_thueMorse_two_mul_iff`,
  `PaperLib.ThueMorse.two_mul_mem_antipowerPrefixLengths_thueMorse_iff`,
  `PaperLib.ThueMorse.two_pow_mul_mem_antipowerPrefixLengths_thueMorse_iff`,
  `PaperLib.ThueMorse.minNonAntipowerOrder_thueMorse_two_mul`,
  `PaperLib.ThueMorse.minNonAntipowerOrder_thueMorse_two_pow_mul`.
- `PaperLib.ThueMorse.modEq_two_pow_of_infSlice_thueMorse_eq`,
  `PaperLib.ThueMorse.modEq_two_pow_of_infBlock_thueMorse_eq`,
  `PaperLib.ThueMorse.two_pow_add_one_le_minNonAntipowerOrder_thueMorse`,
  `PaperLib.ThueMorse.one_add_two_pow_one_add_log_le_minNonAntipowerOrder_thueMorse`,
  `PaperLib.ThueMorse.infSlice_thueMorse_zero_ne_self`,
  `PaperLib.ThueMorse.three_le_minNonAntipowerOrder_thueMorse_of_pos`,
  `PaperLib.ThueMorse.minNonAntipowerOrder_thueMorse_one`,
  `PaperLib.ThueMorse.minNonAntipowerOrder_thueMorse_three`.
- `PaperLib.ThueMorse.thueMorseOddAntipowerSet`, `PaperLib.ThueMorse.thueMorseMinOddAntipower`,
  `PaperLib.ThueMorse.thueMorseMaxOddNonAntipower`,
  `PaperLib.ThueMorse.mem_thueMorseOddAntipowerSet_of_three_mul_le`,
  `PaperLib.ThueMorse.isLeast_thueMorseOddAntipowerSet`,
  `PaperLib.ThueMorse.isGreatest_odd_diff_thueMorseOddAntipowerSet`,
  `PaperLib.ThueMorse.monotone_thueMorseMinOddAntipower`,
  `PaperLib.ThueMorse.monotone_thueMorseMaxOddNonAntipower`,
  `PaperLib.ThueMorse.thueMorseMaxOddNonAntipower_lt_three_mul`,
  `PaperLib.ThueMorse.thueMorseMaxOddNonAntipower_le_three_mul_two_pow_sub_one`,
  `PaperLib.ThueMorse.thueMorseMinOddAntipower_le_thueMorseMaxOddNonAntipower_add_two`.

## References

- Colin Defant, *Anti-power prefixes of the Thue–Morse word*, Electronic Journal of Combinatorics
  24(1) (2017), #P1.32.
- Jean-Paul Allouche and Jeffrey Shallit, *Automatic Sequences: Theory, Applications,
  Generalizations*, Cambridge University Press, 2003.
- M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002.
-/

public section

namespace PaperLib.ThueMorse

open TauCeti

/-! ### Thue–Morse equivalence and kernel setoid -/

section ThueMorseEquivalence

/-- Two natural numbers `n` and `m` are **Thue–Morse equivalent** if `thueMorse n = thueMorse m`.
-/
@[expose]
def ThueMorseEquiv (n m : ℕ) : Prop := thueMorse n = thueMorse m

@[simp, grind =]
lemma thueMorseEquiv_iff {n m : ℕ} : ThueMorseEquiv n m ↔ thueMorse n = thueMorse m := Iff.rfl

/-- Two indices are Thue–Morse equivalent iff their binary digit sums are congruent modulo `2`. -/
lemma thueMorseEquiv_iff_digits_sum_modEq {n m : ℕ} :
    ThueMorseEquiv n m ↔ (Nat.digits 2 n).sum ≡ (Nat.digits 2 m).sum [MOD 2] :=
  thueMorse_eq_iff_digits_sum_modEq n m

/-- `ThueMorseEquiv` is an equivalence relation on `ℕ`. -/
lemma equivalence_thueMorseEquiv : Equivalence ThueMorseEquiv where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- The setoid on `ℕ` induced by `ThueMorseEquiv`. -/
@[instance_reducible, expose]
def thueMorseSetoid : Setoid ℕ where
  r := ThueMorseEquiv
  iseqv := equivalence_thueMorseEquiv

lemma thueMorseSetoid_def : thueMorseSetoid = ⟨ThueMorseEquiv, equivalence_thueMorseEquiv⟩ := rfl

@[simp, grind =]
lemma thueMorseSetoid_r_iff {n m : ℕ} : thueMorseSetoid.r n m ↔ thueMorse n = thueMorse m :=
  Iff.rfl

/-- `thueMorseSetoid` coincides with the kernel setoid `Setoid.ker thueMorse`. -/
lemma thueMorseSetoid_eq_ker : thueMorseSetoid = Setoid.ker thueMorse := by ext _ _; rfl

lemma thueMorseEquiv_two_mul_iff {n m : ℕ} :
    ThueMorseEquiv (2 * n) (2 * m) ↔ ThueMorseEquiv n m := by
  simp only [thueMorseEquiv_iff, thueMorse_two_mul]

lemma thueMorseEquiv_two_pow_mul_iff (k : ℕ) {n m : ℕ} :
    ThueMorseEquiv (2 ^ k * n) (2 ^ k * m) ↔ ThueMorseEquiv n m := by
  simp only [thueMorseEquiv_iff, thueMorse_two_pow_mul]

/-- Positive witness for `ThueMorseEquiv`: `0` and `3` have the same Thue–Morse letter (`false`). -/
lemma thueMorseEquiv_zero_three : ThueMorseEquiv 0 3 := by
  rw [thueMorseEquiv_iff, thueMorse_zero, show (3 : ℕ) = 2 * 1 + 1 by decide,
    thueMorse_two_mul_add_one, thueMorse_one]
  rfl

/-- Negative witness for `ThueMorseEquiv`: `0` and `1` have distinct Thue–Morse letters. -/
lemma not_thueMorseEquiv_zero_one : ¬ ThueMorseEquiv 0 1 := by
  rw [thueMorseEquiv_iff, thueMorse_zero, thueMorse_one]; decide

end ThueMorseEquivalence

/-! ### Dyadic digit-chopping block equivalence -/

section DyadicBlockEquivalence

/-- Every integer `x ∈ [a / m, b / m]` (`a ≤ b`, `0 < m`) is attained as `y / m` for some
`y ∈ [a, b]`. -/
private lemma exists_div_eq_of_le_of_le {a b m x : ℕ} (hab : a ≤ b) (hm : 0 < m)
    (hlo : a / m ≤ x) (hhi : x ≤ b / m) : ∃ y, a ≤ y ∧ y ≤ b ∧ y / m = x := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · exact ⟨a, le_rfl, hab, rfl⟩
  · refine ⟨x * m, ?_, le_trans (Nat.mul_le_mul_right m hhi) (Nat.div_mul_le_self b m),
      Nat.mul_div_left x hm⟩
    have h2 : a < (a / m + 1) * m := by
      have := Nat.div_add_mod a m
      have := Nat.mod_lt a hm
      rw [Nat.add_mul, Nat.one_mul, mul_comm (a / m) m]
      omega
    exact le_of_lt (lt_of_lt_of_le h2 (Nat.mul_le_mul_right m hlt))

/-- **Dyadic digit-chopping block equivalence**: for `0 < n`, the length-`n` Thue–Morse slices
starting at `c * n` and `(c + d * 2 ^ i) * n` coincide iff `thueMorse x = thueMorse (x + d * n)`
for every integer `x ∈ [c * n / 2 ^ i, ((c + 1) * n - 1) / 2 ^ i]`. -/
theorem infSlice_thueMorse_eq_add_mul_two_pow_mul_iff {n c d i : ℕ} (hn : 0 < n) :
    List.infSlice thueMorse (c * n) n = List.infSlice thueMorse ((c + d * 2 ^ i) * n) n ↔
      ∀ x, c * n / 2 ^ i ≤ x → x ≤ ((c + 1) * n - 1) / 2 ^ i →
        thueMorse x = thueMorse (x + d * n) := by
  have hpow : 0 < 2 ^ i := by positivity
  have hshift : ∀ j : ℕ, (c + d * 2 ^ i) * n + j = (c * n + j) + 2 ^ i * (d * n) :=
    fun j ↦ by ring
  constructor
  · intro heq x hlo hhi
    have hab : c * n ≤ (c + 1) * n - 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
    obtain ⟨y, hy_lo, hy_hi, hy_div⟩ := exists_div_eq_of_le_of_le hab hpow hlo hhi
    set j := y - c * n
    have hj_lt : j < n := by rw [Nat.add_mul, Nat.one_mul] at hy_hi; omega
    have hget := congrArg (fun l ↦ l[j]?) heq
    simp only [List.getElem?_infSlice, hj_lt, ↓reduceIte, Option.some.injEq] at hget
    rw [hshift j, Nat.add_sub_cancel' hy_lo] at hget
    have hiff := (thueMorse_div_two_pow_add_iff i y (d * n)).mp hget.symm
    rw [hy_div] at hiff
    exact hiff.symm
  · intro hx
    refine List.ext_getElem (by simp only [List.length_infSlice]) fun j hj _ ↦ ?_
    rw [List.length_infSlice] at hj
    simp only [List.getElem_infSlice]
    rw [hshift j]
    have hlo : c * n / 2 ^ i ≤ (c * n + j) / 2 ^ i :=
      Nat.div_le_div_right (Nat.le_add_right (c * n) j)
    have hhi : (c * n + j) / 2 ^ i ≤ ((c + 1) * n - 1) / 2 ^ i :=
      Nat.div_le_div_right (by rw [Nat.add_mul, Nat.one_mul]; omega)
    exact ((thueMorse_div_two_pow_add_iff i (c * n + j) (d * n)).mpr (hx _ hlo hhi).symm).symm

/-- Specialized dyadic digit-chopping equivalence for block offset `2 ^ i` (`d = 1`). -/
theorem infSlice_thueMorse_eq_add_two_pow_mul_iff {n c i : ℕ} (hn : 0 < n) :
    List.infSlice thueMorse (c * n) n = List.infSlice thueMorse ((c + 2 ^ i) * n) n ↔
      ∀ x, c * n / 2 ^ i ≤ x → x ≤ ((c + 1) * n - 1) / 2 ^ i →
        thueMorse x = thueMorse (x + n) := by
  simpa only [one_mul] using
    infSlice_thueMorse_eq_add_mul_two_pow_mul_iff (n := n) (c := c) (d := 1) (i := i) hn

/-- Block-level dyadic digit-chopping equivalence for `List.infBlock thueMorse n`. -/
theorem infBlock_thueMorse_eq_add_mul_two_pow_iff {n c d i : ℕ} (hn : 0 < n) :
    List.infBlock thueMorse n c = List.infBlock thueMorse n (c + d * 2 ^ i) ↔
      ∀ x, c * n / 2 ^ i ≤ x → x ≤ ((c + 1) * n - 1) / 2 ^ i →
        thueMorse x = thueMorse (x + d * n) := by
  rw [List.infBlock_def, List.infBlock_def]
  exact infSlice_thueMorse_eq_add_mul_two_pow_mul_iff hn

/-- Block-level dyadic digit-chopping equivalence for offset `2 ^ i`. -/
theorem infBlock_thueMorse_eq_add_two_pow_iff {n c i : ℕ} (hn : 0 < n) :
    List.infBlock thueMorse n c = List.infBlock thueMorse n (c + 2 ^ i) ↔
      ∀ x, c * n / 2 ^ i ≤ x → x ≤ ((c + 1) * n - 1) / 2 ^ i →
        thueMorse x = thueMorse (x + n) := by
  rw [List.infBlock_def, List.infBlock_def]
  exact infSlice_thueMorse_eq_add_two_pow_mul_iff hn

/-- Minimal-index construction producing a repeated length-`n` block at offset `2 ^ i` from `m + 1`
consecutive matching indices `x, ..., x + m`. -/
private lemma exists_le_infSlice_thueMorse_eq_of_forall_le {i n x B m : ℕ}
    (hn : 0 < n) (hB : x ≤ B * n / 2 ^ i) (h2n : 2 * n < (m + 1) * 2 ^ i)
    (hx : ∀ s ≤ m, thueMorse (x + s) = thueMorse (x + s + n)) :
    ∃ c ≤ B, List.infSlice thueMorse (c * n) n = List.infSlice thueMorse ((c + 2 ^ i) * n) n := by
  have hpow : 0 < 2 ^ i := by positivity
  have hex : ∃ c, x ≤ c * n / 2 ^ i := ⟨B, hB⟩
  let c := Nat.find hex
  have hc_ge : x ≤ c * n / 2 ^ i := Nat.find_spec hex
  have hc_hi : ((c + 1) * n - 1) / 2 ^ i ≤ x + m := by
    have hlt : (c + 1) * n - 1 < (x + m + 1) * 2 ^ i := by
      rcases Nat.eq_zero_or_pos c with hc0 | hc_pos
      · rw [hc0, zero_add, one_mul]
        have hx0 : x = 0 := by rw [hc0, zero_mul, Nat.zero_div] at hc_ge; omega
        subst hx0; rw [zero_add]; omega
      · have hprev : (c - 1) * n < x * 2 ^ i := (Nat.div_lt_iff_lt_mul hpow).mp
          (lt_of_not_ge (Nat.find_min hex (by omega : c - 1 < c)))
        have hsum : (c + 1) * n = (c - 1) * n + 2 * n := by
          rw [show c + 1 = (c - 1) + 2 by omega, Nat.add_mul]
        have : (c + 1) * n < (x + (m + 1)) * 2 ^ i := by rw [hsum, Nat.add_mul]; omega
        rw [add_assoc]; omega
    have := (Nat.div_lt_iff_lt_mul hpow).mpr hlt
    omega
  refine ⟨c, Nat.find_min' hex hB, (infSlice_thueMorse_eq_add_two_pow_mul_iff hn).mpr ?_⟩
  intro y hy_lo hy_hi
  have hy_x : x ≤ y := le_trans hc_ge hy_lo
  have hstep := hx (y - x) (by omega)
  rwa [Nat.add_sub_cancel' hy_x] at hstep

/-- If `2 ^ i < n` and `2 * n < 3 * 2 ^ i`, and `thueMorse` matches at `x, x + 1, x + 2` under
shift `n`, then some `c ≤ x + 2` satisfies
`List.infSlice thueMorse (c * n) n = List.infSlice thueMorse ((c + 2 ^ i) * n) n`. -/
theorem exists_le_infSlice_thueMorse_eq_of_forall_le_two {i n x : ℕ}
    (hn₁ : 2 ^ i < n) (hn₂ : 2 * n < 3 * 2 ^ i)
    (hx : ∀ s ≤ 2, thueMorse (x + s) = thueMorse (x + s + n)) :
    ∃ c ≤ x + 2,
      List.infSlice thueMorse (c * n) n = List.infSlice thueMorse ((c + 2 ^ i) * n) n := by
  have hpow : 0 < 2 ^ i := by positivity
  have hB : x ≤ x * n / 2 ^ i := (Nat.le_div_iff_mul_le hpow).mpr (Nat.mul_le_mul_left x hn₁.le)
  obtain ⟨c, hc, heq⟩ :=
    exists_le_infSlice_thueMorse_eq_of_forall_le (lt_trans hpow hn₁) hB hn₂ hx
  exact ⟨c, by omega, heq⟩

/-- If `2 ^ (i - 1) < n < 2 ^ i` and `thueMorse` matches at `x` and `x + 1` under shift `n`, then
some `c ≤ 2 * x + 1` satisfies
`List.infSlice thueMorse (c * n) n = List.infSlice thueMorse ((c + 2 ^ i) * n) n`. -/
theorem exists_le_infSlice_thueMorse_eq_of_forall_le_one {i n x : ℕ}
    (hn₁ : 2 ^ (i - 1) < n) (hn₂ : n < 2 ^ i)
    (hx : ∀ s ≤ 1, thueMorse (x + s) = thueMorse (x + s + n)) :
    ∃ c ≤ 2 * x + 1,
      List.infSlice thueMorse (c * n) n = List.infSlice thueMorse ((c + 2 ^ i) * n) n := by
  have hi : 1 ≤ i := by
    by_contra h
    have hi0 : i = 0 := by omega
    subst hi0; simp only [Nat.zero_sub, pow_zero] at hn₁ hn₂; omega
  have hpow : 0 < 2 ^ i := by positivity
  have hpow_le : 2 ^ i ≤ 2 * n := by
    have : 2 ^ i = 2 * 2 ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
    omega
  have hB : x ≤ 2 * x * n / 2 ^ i := (Nat.le_div_iff_mul_le hpow).mpr <| by
    calc x * 2 ^ i ≤ x * (2 * n) := Nat.mul_le_mul_left x hpow_le
      _ = 2 * x * n := by ring
  obtain ⟨c, hc, heq⟩ := exists_le_infSlice_thueMorse_eq_of_forall_le
    (lt_trans (by positivity : 0 < 2 ^ (i - 1)) hn₁) hB (by omega) hx
  exact ⟨c, by omega, heq⟩

end DyadicBlockEquivalence

/-! ### Doubling invariance -/

section DoublingInvariance

/-- Doubling the block length preserves equality of consecutive Thue–Morse slices. -/
theorem infSlice_thueMorse_two_mul_eq_iff (c c' n : ℕ) :
    List.infSlice thueMorse (c * (2 * n)) (2 * n) =
        List.infSlice thueMorse (c' * (2 * n)) (2 * n) ↔
      List.infSlice thueMorse (c * n) n = List.infSlice thueMorse (c' * n) n := by
  constructor
  · intro heq
    refine List.ext_getElem (by simp only [List.length_infSlice]) fun j hj _ ↦ ?_
    rw [List.length_infSlice] at hj
    simp only [List.getElem_infSlice]
    have h2j : 2 * j < 2 * n := by omega
    have hget := congrArg (fun l ↦ l[2 * j]?) heq
    simp only [List.getElem?_infSlice, h2j, ↓reduceIte, Option.some.injEq] at hget
    have hL : c * (2 * n) + 2 * j = 2 * (c * n + j) := by ring
    have hR : c' * (2 * n) + 2 * j = 2 * (c' * n + j) := by ring
    rwa [hL, hR, thueMorse_two_mul, thueMorse_two_mul] at hget
  · intro heq
    refine List.ext_getElem (by simp only [List.length_infSlice]) fun k hk _ ↦ ?_
    rw [List.length_infSlice] at hk
    simp only [List.getElem_infSlice]
    set q := k / 2
    have hq : q < n := by omega
    have hget := congrArg (fun l ↦ l[q]?) heq
    simp only [List.getElem?_infSlice, hq, ↓reduceIte, Option.some.injEq] at hget
    rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
    · have hk_eq : k = 2 * q := by omega
      have hL : c * (2 * n) + k = 2 * (c * n + q) := by rw [hk_eq]; ring
      have hR : c' * (2 * n) + k = 2 * (c' * n + q) := by rw [hk_eq]; ring
      rw [hL, hR, thueMorse_two_mul, thueMorse_two_mul, hget]
    · have hk_eq : k = 2 * q + 1 := by omega
      have hL : c * (2 * n) + k = 2 * (c * n + q) + 1 := by rw [hk_eq]; ring
      have hR : c' * (2 * n) + k = 2 * (c' * n + q) + 1 := by rw [hk_eq]; ring
      rw [hL, hR, thueMorse_two_mul_add_one, thueMorse_two_mul_add_one, hget]

/-- Doubling the block length preserves equality of blocks `List.infBlock thueMorse`. -/
theorem infBlock_thueMorse_two_mul_eq_iff (c c' n : ℕ) :
    List.infBlock thueMorse (2 * n) c = List.infBlock thueMorse (2 * n) c' ↔
      List.infBlock thueMorse n c = List.infBlock thueMorse n c' := by
  rw [List.infBlock_def, List.infBlock_def, List.infBlock_def, List.infBlock_def]
  exact infSlice_thueMorse_two_mul_eq_iff c c' n

/-- Doubling the block length preserves the `k`-antipower property of prefixes of `thueMorse`. -/
theorem isAntipower_infPrefix_thueMorse_two_mul_iff (k n : ℕ) :
    List.IsAntipower k (List.infPrefix thueMorse (k * (2 * n))) ↔
      List.IsAntipower k (List.infPrefix thueMorse (k * n)) := by
  rw [List.isAntipower_infPrefix_iff, List.isAntipower_infPrefix_iff]
  exact ⟨fun hinj i j hij ↦ hinj ((infBlock_thueMorse_two_mul_eq_iff i j n).mpr hij),
    fun hinj i j hij ↦ hinj ((infBlock_thueMorse_two_mul_eq_iff i j n).mp hij)⟩

/-- Doubling preserves membership in `List.antipowerPrefixLengths thueMorse k`. -/
theorem two_mul_mem_antipowerPrefixLengths_thueMorse_iff (k n : ℕ) :
    2 * n ∈ List.antipowerPrefixLengths thueMorse k ↔
      n ∈ List.antipowerPrefixLengths thueMorse k := by
  rw [List.mem_antipowerPrefixLengths_iff_isAntipower,
    List.mem_antipowerPrefixLengths_iff_isAntipower, isAntipower_infPrefix_thueMorse_two_mul_iff]
  constructor <;> rintro ⟨hpos, hap⟩ <;> exact ⟨by omega, hap⟩

/-- Scaling by `2 ^ m` preserves membership in `List.antipowerPrefixLengths thueMorse k`. -/
theorem two_pow_mul_mem_antipowerPrefixLengths_thueMorse_iff (m k n : ℕ) :
    2 ^ m * n ∈ List.antipowerPrefixLengths thueMorse k ↔
      n ∈ List.antipowerPrefixLengths thueMorse k := by
  induction m with
  | zero => simp only [pow_zero, one_mul]
  | succ m ih => rw [pow_succ', mul_assoc, two_mul_mem_antipowerPrefixLengths_thueMorse_iff, ih]

/-- Doubling the block length preserves the minimal non-antipower order of `thueMorse`. -/
theorem minNonAntipowerOrder_thueMorse_two_mul (n : ℕ) :
    List.minNonAntipowerOrder thueMorse (2 * n) = List.minNonAntipowerOrder thueMorse n := by
  simp only [List.minNonAntipowerOrder_def, isAntipower_infPrefix_thueMorse_two_mul_iff]

/-- Scaling the block length by `2 ^ m` preserves the minimal non-antipower order of `thueMorse`. -/
theorem minNonAntipowerOrder_thueMorse_two_pow_mul (m n : ℕ) :
    List.minNonAntipowerOrder thueMorse (2 ^ m * n) = List.minNonAntipowerOrder thueMorse n := by
  induction m with
  | zero => simp only [pow_zero, one_mul]
  | succ m ih => rw [pow_succ', mul_assoc, minNonAntipowerOrder_thueMorse_two_mul, ih]

end DoublingInvariance

/-! ### Dyadic congruence rigidity and lower bounds on minimal non-antipower orders -/

section CongruenceRigidity

/-- Every positive natural number factors as an odd number times a power of two. -/
private lemma exists_odd_mul_two_pow {m : ℕ} (hm : 0 < m) : ∃ d ℓ, Odd d ∧ m = d * 2 ^ ℓ := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.even_or_odd m with ⟨m', rfl⟩ | hm_odd
    · obtain ⟨d, ℓ, hd, hd_eq⟩ := ih m' (by omega) (by omega)
      exact ⟨d, ℓ + 1, hd, by rw [pow_succ, ← mul_assoc, ← hd_eq]; omega⟩
    · exact ⟨m, 0, hm_odd, by simp only [pow_zero, mul_one]⟩

/-- Evaluating a slice of `thueMorse` within the first `16` positions reduces to a concrete slice
of the explicit `16`-letter prefix word. -/
private lemma infSlice_thueMorse_eq_of_add_le_sixteen {i m : ℕ} (h : i + m ≤ 16) :
    List.infSlice thueMorse i m =
      (([false, true, true, false, true, false, false, true,
         true, false, false, true, false, true, true, false] : List Bool).drop i).take m := by
  rw [← infPrefix_thueMorse_sixteen, List.infPrefix_drop, List.infSlice_take,
    Nat.min_eq_left (by omega)]

/-- Distinctness of the first two length-`n` blocks implies `2 < minNonAntipowerOrder thueMorse n`.
-/
private lemma two_lt_minNonAntipowerOrder_of_infSlice_ne {n : ℕ}
    (hne : List.infSlice thueMorse 0 n ≠ List.infSlice thueMorse n n) :
    2 < List.minNonAntipowerOrder thueMorse n := by
  rw [← List.isAntipower_infPrefix_iff_lt_minNonAntipowerOrder, List.isAntipower_infPrefix_iff]
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  change List.infBlock thueMorse n i = List.infBlock thueMorse n j at hij
  rw [List.infBlock_def, List.infBlock_def] at hij
  refine Fin.ext ?_; dsimp only; by_contra hne_ij
  rcases (show (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [zero_mul, one_mul] at hij; exact hne hij
  · simp only [zero_mul, one_mul] at hij; exact hne hij.symm

/-- Ordered (`c < c'`) case of dyadic congruence rigidity. -/
private lemma modEq_two_pow_of_infSlice_thueMorse_eq_of_lt {n c c' i : ℕ}
    (hn : Odd n) (hbound : 3 * 2 ^ i < 2 * n) (hlt : c < c')
    (heq : List.infSlice thueMorse (c * n) n = List.infSlice thueMorse (c' * n) n) :
    c ≡ c' [MOD 2 ^ i] := by
  by_contra hnot
  obtain ⟨d, ℓ, hd, hdiff⟩ := exists_odd_mul_two_pow (show 0 < c' - c by omega)
  have hc' : c' = c + d * 2 ^ ℓ := by omega
  have hℓ_lt : ℓ < i := by
    by_contra hge
    have hdvd : 2 ^ i ∣ d * 2 ^ ℓ := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) d
    exact hnot (by
      rw [hc', Nat.ModEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod])
  have h3l : 3 * 2 ^ ℓ < n := by
    have : 2 ^ (ℓ + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ']
    omega
  rw [hc'] at heq
  have hmatch := (infSlice_thueMorse_eq_add_mul_two_pow_mul_iff hn.pos).mp heq
  set r := c * n / 2 ^ ℓ
  set r' := r + d * n
  have hr3 : r + 3 ≤ ((c + 1) * n - 1) / 2 ^ ℓ := by
    refine (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ ℓ)).mpr ?_
    have hdiv : r * 2 ^ ℓ ≤ c * n := Nat.div_mul_le_self (c * n) (2 ^ ℓ)
    rw [Nat.add_mul, Nat.add_mul, one_mul]; omega
  have heq4 : ∀ j ≤ 3, thueMorse (r + j) = thueMorse (r' + j) := fun j hj ↦ by
    have h1 := hmatch (r + j) (Nat.le_add_right r j) (by omega)
    rwa [show r + j + d * n = r' + j by omega] at h1
  have hdn_odd : Odd (d * n) := hd.mul hn
  have halt : ∀ j ≤ 2,
      thueMorse (r + j) ≠ thueMorse (r + j + 1) ∧
        thueMorse (r' + j) ≠ thueMorse (r' + j + 1) := fun j hj ↦ by
    have h0 := heq4 j (by omega)
    have h1 := heq4 (j + 1) (by omega)
    rw [show r + (j + 1) = r + j + 1 by omega, show r' + (j + 1) = r' + j + 1 by omega] at h1
    rcases Nat.even_or_odd (r + j) with hev | hodd
    · have hne := thueMorse_ne_succ_of_even hev
      exact ⟨hne, by rwa [← h0, ← h1]⟩
    · have hev' : Even (r' + j) := by
        rw [show r' + j = (r + j) + d * n by omega]; exact hodd.add_odd hdn_odd
      have hne' := thueMorse_ne_succ_of_even hev'
      exact ⟨by rwa [h0, h1], hne'⟩
  rcases Nat.even_or_odd r with hrev | ⟨k, hk⟩
  · rcases hrev.add_odd hdn_odd with ⟨k, hk⟩
    have hk' : r' = 2 * k + 1 := hk
    have h0 := (halt 0 (by omega)).2; have h1 := (halt 1 (by omega)).2
    have h2 := (halt 2 (by omega)).2
    rw [hk'] at h0 h1 h2; exact not_thueMorse_odd_alt_four k ⟨h0, h1, h2⟩
  · have h0 := (halt 0 (by omega)).1; have h1 := (halt 1 (by omega)).1
    have h2 := (halt 2 (by omega)).1
    rw [hk] at h0 h1 h2; exact not_thueMorse_odd_alt_four k ⟨h0, h1, h2⟩

/-- **Dyadic congruence rigidity**: for odd `n` and `3 * 2 ^ i < 2 * n`, if the length-`n`
Thue–Morse slices at block indices `c` and `c'` coincide, then `c ≡ c' [MOD 2 ^ i]`. -/
theorem modEq_two_pow_of_infSlice_thueMorse_eq {n c c' i : ℕ}
    (hn : Odd n) (hbound : 3 * 2 ^ i < 2 * n)
    (heq : List.infSlice thueMorse (c * n) n = List.infSlice thueMorse (c' * n) n) :
    c ≡ c' [MOD 2 ^ i] := by
  rcases lt_trichotomy c c' with hlt | rfl | hgt
  · exact modEq_two_pow_of_infSlice_thueMorse_eq_of_lt hn hbound hlt heq
  · exact Nat.ModEq.refl c
  · exact (modEq_two_pow_of_infSlice_thueMorse_eq_of_lt hn hbound hgt heq.symm).symm

/-- Block-level dyadic congruence rigidity for `List.infBlock thueMorse`. -/
theorem modEq_two_pow_of_infBlock_thueMorse_eq {n c c' i : ℕ}
    (hn : Odd n) (hbound : 3 * 2 ^ i < 2 * n)
    (heq : List.infBlock thueMorse n c = List.infBlock thueMorse n c') : c ≡ c' [MOD 2 ^ i] := by
  rw [List.infBlock_def, List.infBlock_def] at heq
  exact modEq_two_pow_of_infSlice_thueMorse_eq hn hbound heq

/-- Dyadic lower bound on the minimal non-antipower order: for odd `n` with `3 * 2 ^ i < 2 * n`,
`2 ^ i + 1 ≤ List.minNonAntipowerOrder thueMorse n`. -/
theorem two_pow_add_one_le_minNonAntipowerOrder_thueMorse {n i : ℕ}
    (hn : Odd n) (hbound : 3 * 2 ^ i < 2 * n) :
    2 ^ i + 1 ≤ List.minNonAntipowerOrder thueMorse n := by
  set K := List.minNonAntipowerOrder thueMorse n
  have hK2 := List.two_le_minNonAntipowerOrder thueMorse n
  obtain ⟨c, hc_lt, hc_eq⟩ := List.exists_infBlock_eq_sub_one_minNonAntipowerOrder thueMorse n
  have hmod : c % 2 ^ i = (K - 1) % 2 ^ i :=
    modEq_two_pow_of_infBlock_thueMorse_eq hn hbound hc_eq
  have hdiv_c := Nat.div_add_mod c (2 ^ i)
  have hdiv_K := Nat.div_add_mod (K - 1) (2 ^ i)
  have hq_lt : c / 2 ^ i < (K - 1) / 2 ^ i := by
    by_contra hge
    have := Nat.mul_le_mul_left (2 ^ i) (show (K - 1) / 2 ^ i ≤ c / 2 ^ i by omega)
    omega
  have hstep : 2 ^ i * (c / 2 ^ i) + 2 ^ i ≤ 2 ^ i * ((K - 1) / 2 ^ i) := by
    have := Nat.mul_le_mul_left (2 ^ i) (show c / 2 ^ i + 1 ≤ (K - 1) / 2 ^ i by omega)
    rwa [mul_add, mul_one] at this
  omega

/-- Exact evaluation at `n = 1`: `List.minNonAntipowerOrder thueMorse 1 = 3`. -/
theorem minNonAntipowerOrder_thueMorse_one : List.minNonAntipowerOrder thueMorse 1 = 3 := by
  have hle : List.minNonAntipowerOrder thueMorse 1 ≤ 3 :=
    List.minNonAntipowerOrder_le_of_infSlice_eq (c := 1) (c' := 2) (by omega) <| by
      rw [one_mul, show 2 * 1 = 2 by decide, infSlice_thueMorse_eq_of_add_le_sixteen (by decide),
        infSlice_thueMorse_eq_of_add_le_sixteen (by decide)]
      rfl
  have hgt : 2 < List.minNonAntipowerOrder thueMorse 1 :=
    two_lt_minNonAntipowerOrder_of_infSlice_ne <| by
      rw [infSlice_thueMorse_eq_of_add_le_sixteen (by decide),
        infSlice_thueMorse_eq_of_add_le_sixteen (by decide)]; decide
  omega

/-- Exact evaluation at `n = 3`: `List.minNonAntipowerOrder thueMorse 3 = 3`. -/
theorem minNonAntipowerOrder_thueMorse_three : List.minNonAntipowerOrder thueMorse 3 = 3 := by
  have hle : List.minNonAntipowerOrder thueMorse 3 ≤ 3 :=
    List.minNonAntipowerOrder_le_of_infSlice_eq (c := 0) (c' := 2) (by omega) <| by
      rw [zero_mul, show 2 * 3 = 6 by decide, infSlice_thueMorse_eq_of_add_le_sixteen (by decide),
        infSlice_thueMorse_eq_of_add_le_sixteen (by decide)]
      rfl
  have hgt : 2 < List.minNonAntipowerOrder thueMorse 3 :=
    two_lt_minNonAntipowerOrder_of_infSlice_ne <| by
      rw [infSlice_thueMorse_eq_of_add_le_sixteen (by decide),
        infSlice_thueMorse_eq_of_add_le_sixteen (by decide)]; decide
  omega

/-- Logarithmic lower bound on the minimal non-antipower order: for every odd `n ≥ 3`,
`1 + 2 ^ (1 + Nat.log 2 (n / 3)) ≤ List.minNonAntipowerOrder thueMorse n`. -/
theorem one_add_two_pow_one_add_log_le_minNonAntipowerOrder_thueMorse {n : ℕ}
    (hn : Odd n) (hn3 : 3 ≤ n) :
    1 + 2 ^ (1 + Nat.log 2 (n / 3)) ≤ List.minNonAntipowerOrder thueMorse n := by
  rcases eq_or_lt_of_le hn3 with rfl | hn_gt
  · rw [minNonAntipowerOrder_thueMorse_three, Nat.div_self (by decide : 0 < 3), Nat.log_one_right]
    decide
  · set m := Nat.log 2 (n / 3)
    have hpow_le : 2 ^ m ≤ n / 3 := Nat.pow_log_le_self 2 (by omega)
    have h3_lt : 3 * 2 ^ m < n := by
      rcases eq_or_lt_of_le (show 3 * 2 ^ m ≤ n by omega) with heq | hlt
      · exfalso
        rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · rw [hm0, pow_zero, mul_one] at heq; omega
        · have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
          have heven : Even n := by rw [← heq, h2m]; exact ⟨3 * 2 ^ (m - 1), by ring⟩
          exact (Nat.not_odd_iff_even.mpr heven) hn
      · exact hlt
    have hbound : 3 * 2 ^ (1 + m) < 2 * n := by rw [add_comm 1 m, pow_succ']; omega
    have := two_pow_add_one_le_minNonAntipowerOrder_thueMorse hn hbound
    omega

/-- No nonempty prefix of `thueMorse` is a square: `infSlice thueMorse 0 n ≠ infSlice thueMorse n n`
for every `n > 0`. -/
theorem infSlice_thueMorse_zero_ne_self {n : ℕ} (hn : 0 < n) :
    List.infSlice thueMorse 0 n ≠ List.infSlice thueMorse n n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hn_odd
    · rw [show m + m = 2 * m by omega]; intro heq
      have h0 : List.infSlice thueMorse (0 * (2 * m)) (2 * m) =
          List.infSlice thueMorse (1 * (2 * m)) (2 * m) := by
        simpa only [zero_mul, one_mul] using heq
      have hred := (infSlice_thueMorse_two_mul_eq_iff 0 1 m).mp h0
      simp only [zero_mul, one_mul] at hred
      exact ih m (by omega) (by omega) hred
    · by_cases h1 : n = 1
      · subst h1
        rw [infSlice_thueMorse_eq_of_add_le_sixteen (by decide),
          infSlice_thueMorse_eq_of_add_le_sixteen (by decide)]; decide
      · by_cases h3 : n = 3
        · subst h3
          rw [infSlice_thueMorse_eq_of_add_le_sixteen (by decide),
            infSlice_thueMorse_eq_of_add_le_sixteen (by decide)]; decide
        · have hn5 : 5 ≤ n := by rcases hn_odd with ⟨k, rfl⟩; omega
          intro heq
          have h0 : List.infSlice thueMorse (0 * n) n = List.infSlice thueMorse (1 * n) n := by
            simpa only [zero_mul, one_mul] using heq
          have hmod := modEq_two_pow_of_infSlice_thueMorse_eq (i := 1) hn_odd (by omega) h0
          rw [Nat.ModEq, pow_one] at hmod; norm_num at hmod

/-- For every positive block length `n`, the minimal non-antipower order of `thueMorse` is at least
`3` (equivalently, every length-`2 * n` prefix of `thueMorse` is a `2`-antipower). -/
theorem three_le_minNonAntipowerOrder_thueMorse_of_pos {n : ℕ} (hn : 0 < n) :
    3 ≤ List.minNonAntipowerOrder thueMorse n :=
  two_lt_minNonAntipowerOrder_of_infSlice_ne (infSlice_thueMorse_zero_ne_self hn)

end CongruenceRigidity

/-! ### Odd antipower prefix set and extremal functions -/

section OddAntipowerExtremal

/-- The set of odd block lengths `n` for which the prefix of length `k * n` of `thueMorse` is a
`k`-antipower. -/
@[expose]
def thueMorseOddAntipowerSet (k : ℕ) : Set ℕ :=
  { n : ℕ | Odd n ∧ n ∈ List.antipowerPrefixLengths thueMorse k }

lemma thueMorseOddAntipowerSet_def (k : ℕ) :
    thueMorseOddAntipowerSet k =
      { n : ℕ | Odd n ∧ n ∈ List.antipowerPrefixLengths thueMorse k } := rfl

@[simp, grind =]
lemma mem_thueMorseOddAntipowerSet_iff {k n : ℕ} :
    n ∈ thueMorseOddAntipowerSet k ↔ Odd n ∧ n ∈ List.antipowerPrefixLengths thueMorse k := Iff.rfl

/-- Threshold characterization of `thueMorseOddAntipowerSet k` via `List.minNonAntipowerOrder`. -/
lemma mem_thueMorseOddAntipowerSet_iff_lt_minNonAntipowerOrder {k n : ℕ} :
    n ∈ thueMorseOddAntipowerSet k ↔ Odd n ∧ k < List.minNonAntipowerOrder thueMorse n := by
  rw [mem_thueMorseOddAntipowerSet_iff, List.mem_antipowerPrefixLengths_iff_lt_minNonAntipowerOrder]
  exact ⟨fun ⟨ho, _, hk⟩ ↦ ⟨ho, hk⟩, fun ⟨ho, hk⟩ ↦ ⟨ho, ho.pos, hk⟩⟩

lemma thueMorseOddAntipowerSet_zero : thueMorseOddAntipowerSet 0 = { n : ℕ | Odd n } := by
  ext n; rw [mem_thueMorseOddAntipowerSet_iff_lt_minNonAntipowerOrder, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.1, fun ho ↦ ⟨ho, List.minNonAntipowerOrder_pos thueMorse n⟩⟩

lemma thueMorseOddAntipowerSet_one : thueMorseOddAntipowerSet 1 = { n : ℕ | Odd n } := by
  ext n; rw [mem_thueMorseOddAntipowerSet_iff_lt_minNonAntipowerOrder, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.1, fun ho ↦ ⟨ho, lt_of_lt_of_le (by decide)
    (List.two_le_minNonAntipowerOrder thueMorse n)⟩⟩

lemma thueMorseOddAntipowerSet_two : thueMorseOddAntipowerSet 2 = { n : ℕ | Odd n } := by
  ext n; rw [mem_thueMorseOddAntipowerSet_iff_lt_minNonAntipowerOrder, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.1, fun ho ↦ ⟨ho, lt_of_lt_of_le (by decide)
    (three_le_minNonAntipowerOrder_thueMorse_of_pos ho.pos)⟩⟩

lemma thueMorseOddAntipowerSet_anti {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    thueMorseOddAntipowerSet k₂ ⊆ thueMorseOddAntipowerSet k₁ :=
  fun _ ⟨ho, hmem⟩ ↦ ⟨ho, List.antipowerPrefixLengths_anti thueMorse h hmem⟩

/-- Positive witness for `thueMorseOddAntipowerSet`: `1 ∈ thueMorseOddAntipowerSet 2`. -/
lemma one_mem_thueMorseOddAntipowerSet_two : 1 ∈ thueMorseOddAntipowerSet 2 := by
  rw [thueMorseOddAntipowerSet_two]; exact odd_one

/-- Negative witness for `thueMorseOddAntipowerSet`: `1 ∉ thueMorseOddAntipowerSet k` for `k ≥ 3`.
-/
lemma one_notMem_thueMorseOddAntipowerSet_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    1 ∉ thueMorseOddAntipowerSet k := by
  rw [mem_thueMorseOddAntipowerSet_iff_lt_minNonAntipowerOrder, minNonAntipowerOrder_thueMorse_one]
  omega

/-- Every odd block length `n ≥ 3 * k` belongs to `thueMorseOddAntipowerSet k`. -/
theorem mem_thueMorseOddAntipowerSet_of_three_mul_le {k n : ℕ} (hn : Odd n) (h : 3 * k ≤ n) :
    n ∈ thueMorseOddAntipowerSet k := by
  rw [mem_thueMorseOddAntipowerSet_iff_lt_minNonAntipowerOrder]
  refine ⟨hn, ?_⟩
  by_cases hk : k ≤ 2
  · have := three_le_minNonAntipowerOrder_thueMorse_of_pos hn.pos; omega
  · have hlog := one_add_two_pow_one_add_log_le_minNonAntipowerOrder_thueMorse hn (by omega)
    have hlt : n / 3 < 2 ^ (Nat.log 2 (n / 3) + 1) := Nat.lt_pow_succ_log_self one_lt_two (n / 3)
    rw [add_comm (Nat.log 2 (n / 3)) 1] at hlt; omega

/-- `thueMorseOddAntipowerSet k` is nonempty for every `k : ℕ`. -/
lemma nonempty_thueMorseOddAntipowerSet (k : ℕ) : (thueMorseOddAntipowerSet k).Nonempty :=
  ⟨2 * (3 * k) + 1, mem_thueMorseOddAntipowerSet_of_three_mul_le ⟨3 * k, rfl⟩ (by omega)⟩

/-- Only finitely many odd numbers fail to belong to `thueMorseOddAntipowerSet k`. -/
lemma finite_odd_diff_thueMorseOddAntipowerSet (k : ℕ) :
    ({ n : ℕ | Odd n } \ thueMorseOddAntipowerSet k).Finite := by
  refine (Set.finite_lt_nat (3 * k)).subset fun n ⟨hodd, hnot⟩ ↦ ?_
  change n < 3 * k; by_contra hge
  exact hnot (mem_thueMorseOddAntipowerSet_of_three_mul_le hodd (by omega))

/-- The least odd block length `n` for which the length-`k * n` prefix of `thueMorse` is a
`k`-antipower. -/
noncomputable def thueMorseMinOddAntipower (k : ℕ) : ℕ := sInf (thueMorseOddAntipowerSet k)

lemma thueMorseMinOddAntipower_def (k : ℕ) :
    thueMorseMinOddAntipower k = sInf (thueMorseOddAntipowerSet k) := by
  rw [thueMorseMinOddAntipower]

/-- The greatest odd block length `n` for which the length-`k * n` prefix of `thueMorse` fails to
be a `k`-antipower, defaulting to `0` for `k ≤ 2` when no such odd number exists. -/
noncomputable def thueMorseMaxOddNonAntipower (k : ℕ) : ℕ :=
  sSup ({ n : ℕ | Odd n } \ thueMorseOddAntipowerSet k)

lemma thueMorseMaxOddNonAntipower_def (k : ℕ) :
    thueMorseMaxOddNonAntipower k = sSup ({ n : ℕ | Odd n } \ thueMorseOddAntipowerSet k) := by
  rw [thueMorseMaxOddNonAntipower]

/-- `thueMorseMinOddAntipower k` is the least element of `thueMorseOddAntipowerSet k`. -/
lemma isLeast_thueMorseOddAntipowerSet (k : ℕ) :
    IsLeast (thueMorseOddAntipowerSet k) (thueMorseMinOddAntipower k) :=
  ⟨Nat.sInf_mem (nonempty_thueMorseOddAntipowerSet k), fun _ hn ↦ Nat.sInf_le hn⟩

lemma thueMorseMinOddAntipower_mem (k : ℕ) :
    thueMorseMinOddAntipower k ∈ thueMorseOddAntipowerSet k :=
  (isLeast_thueMorseOddAntipowerSet k).1

lemma odd_thueMorseMinOddAntipower (k : ℕ) : Odd (thueMorseMinOddAntipower k) :=
  (thueMorseMinOddAntipower_mem k).1

lemma thueMorseMinOddAntipower_pos (k : ℕ) : 0 < thueMorseMinOddAntipower k :=
  (odd_thueMorseMinOddAntipower k).pos

lemma lt_minNonAntipowerOrder_thueMorseMinOddAntipower (k : ℕ) :
    k < List.minNonAntipowerOrder thueMorse (thueMorseMinOddAntipower k) :=
  (mem_thueMorseOddAntipowerSet_iff_lt_minNonAntipowerOrder.mp (thueMorseMinOddAntipower_mem k)).2

lemma thueMorseMinOddAntipower_le_of_mem {k n : ℕ} (hn : n ∈ thueMorseOddAntipowerSet k) :
    thueMorseMinOddAntipower k ≤ n := (isLeast_thueMorseOddAntipowerSet k).2 hn

lemma thueMorseMinOddAntipower_le_of_lt_minNonAntipowerOrder {k n : ℕ}
    (hn : Odd n) (hk : k < List.minNonAntipowerOrder thueMorse n) :
    thueMorseMinOddAntipower k ≤ n :=
  thueMorseMinOddAntipower_le_of_mem
    (mem_thueMorseOddAntipowerSet_iff_lt_minNonAntipowerOrder.mpr ⟨hn, hk⟩)

/-- `thueMorseMinOddAntipower` is monotone in `k`. -/
lemma monotone_thueMorseMinOddAntipower : Monotone thueMorseMinOddAntipower :=
  fun _ _ h ↦ thueMorseMinOddAntipower_le_of_mem
    (thueMorseOddAntipowerSet_anti h (thueMorseMinOddAntipower_mem _))

lemma thueMorseMinOddAntipower_eq_one_of_le_two {k : ℕ} (hk : k ≤ 2) :
    thueMorseMinOddAntipower k = 1 := by
  have := thueMorseMinOddAntipower_le_of_mem
    (thueMorseOddAntipowerSet_anti hk one_mem_thueMorseOddAntipowerSet_two)
  have := thueMorseMinOddAntipower_pos k; omega

lemma thueMorseMaxOddNonAntipower_eq_zero_of_le_two {k : ℕ} (hk : k ≤ 2) :
    thueMorseMaxOddNonAntipower k = 0 := by
  rw [thueMorseMaxOddNonAntipower_def]
  have hempty : { n : ℕ | Odd n } \ thueMorseOddAntipowerSet k = ∅ := by
    ext n
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      not_not]
    exact fun ho ↦ thueMorseOddAntipowerSet_anti hk (by rwa [thueMorseOddAntipowerSet_two])
  rw [hempty, csSup_empty, Nat.bot_eq_zero]

/-- For `k ≥ 3`, `thueMorseMaxOddNonAntipower k` is the greatest odd natural number outside
`thueMorseOddAntipowerSet k`. -/
lemma isGreatest_odd_diff_thueMorseOddAntipowerSet {k : ℕ} (hk : 3 ≤ k) :
    IsGreatest ({ n : ℕ | Odd n } \ thueMorseOddAntipowerSet k)
      (thueMorseMaxOddNonAntipower k) := by
  have hne : ({ n : ℕ | Odd n } \ thueMorseOddAntipowerSet k).Nonempty :=
    ⟨1, odd_one, one_notMem_thueMorseOddAntipowerSet_of_three_le hk⟩
  have hbdd := (finite_odd_diff_thueMorseOddAntipowerSet k).bddAbove
  exact ⟨Nat.sSup_mem hne hbdd, fun _ hn ↦ le_csSup hbdd hn⟩

lemma thueMorseMaxOddNonAntipower_mem_diff {k : ℕ} (hk : 3 ≤ k) :
    thueMorseMaxOddNonAntipower k ∈ { n : ℕ | Odd n } \ thueMorseOddAntipowerSet k :=
  (isGreatest_odd_diff_thueMorseOddAntipowerSet hk).1

lemma odd_thueMorseMaxOddNonAntipower {k : ℕ} (hk : 3 ≤ k) :
    Odd (thueMorseMaxOddNonAntipower k) := (thueMorseMaxOddNonAntipower_mem_diff hk).1

lemma minNonAntipowerOrder_thueMorseMaxOddNonAntipower_le {k : ℕ} (hk : 3 ≤ k) :
    List.minNonAntipowerOrder thueMorse (thueMorseMaxOddNonAntipower k) ≤ k := by
  obtain ⟨ho, hnot⟩ := thueMorseMaxOddNonAntipower_mem_diff hk
  rw [mem_thueMorseOddAntipowerSet_iff_lt_minNonAntipowerOrder] at hnot
  by_contra hlt; exact hnot ⟨ho, by omega⟩

lemma le_thueMorseMaxOddNonAntipower_of_notMem {k n : ℕ}
    (hn : Odd n) (hnot : n ∉ thueMorseOddAntipowerSet k) : n ≤ thueMorseMaxOddNonAntipower k :=
  le_csSup (finite_odd_diff_thueMorseOddAntipowerSet k).bddAbove ⟨hn, hnot⟩

lemma le_thueMorseMaxOddNonAntipower_of_minNonAntipowerOrder_le {k n : ℕ}
    (hn : Odd n) (hk : List.minNonAntipowerOrder thueMorse n ≤ k) :
    n ≤ thueMorseMaxOddNonAntipower k :=
  le_thueMorseMaxOddNonAntipower_of_notMem hn
    (by rw [mem_thueMorseOddAntipowerSet_iff_lt_minNonAntipowerOrder]; omega)

lemma mem_thueMorseOddAntipowerSet_of_thueMorseMaxOddNonAntipower_lt {k n : ℕ}
    (hn : Odd n) (hgt : thueMorseMaxOddNonAntipower k < n) : n ∈ thueMorseOddAntipowerSet k := by
  by_contra hnot; exact not_le_of_gt hgt (le_thueMorseMaxOddNonAntipower_of_notMem hn hnot)

/-- `thueMorseMaxOddNonAntipower` is monotone in `k`. -/
lemma monotone_thueMorseMaxOddNonAntipower : Monotone thueMorseMaxOddNonAntipower := by
  intro k₁ k₂ h
  by_cases hk₁ : k₁ ≤ 2
  · rw [thueMorseMaxOddNonAntipower_eq_zero_of_le_two hk₁]; exact Nat.zero_le _
  · obtain ⟨ho, hnot⟩ := thueMorseMaxOddNonAntipower_mem_diff (by omega : 3 ≤ k₁)
    exact le_thueMorseMaxOddNonAntipower_of_notMem ho
      (fun hmem ↦ hnot (thueMorseOddAntipowerSet_anti h hmem))

/-- Linear upper bound on `thueMorseMaxOddNonAntipower`: for `k ≥ 1`,
`thueMorseMaxOddNonAntipower k < 3 * k`. -/
theorem thueMorseMaxOddNonAntipower_lt_three_mul {k : ℕ} (hk : 1 ≤ k) :
    thueMorseMaxOddNonAntipower k < 3 * k := by
  by_cases hk2 : k ≤ 2
  · rw [thueMorseMaxOddNonAntipower_eq_zero_of_le_two hk2]; omega
  · obtain ⟨ho, hnot⟩ := thueMorseMaxOddNonAntipower_mem_diff (by omega : 3 ≤ k)
    by_contra hge
    exact hnot (mem_thueMorseOddAntipowerSet_of_three_mul_le ho (by omega))

/-- Dyadic upper bound on `thueMorseMaxOddNonAntipower`: whenever `k ≤ 2 ^ i`,
`thueMorseMaxOddNonAntipower k ≤ 3 * 2 ^ (i - 1) - 1`. -/
theorem thueMorseMaxOddNonAntipower_le_three_mul_two_pow_sub_one {i k : ℕ} (hk : k ≤ 2 ^ i) :
    thueMorseMaxOddNonAntipower k ≤ 3 * 2 ^ (i - 1) - 1 := by
  by_cases hk2 : k ≤ 2
  · rw [thueMorseMaxOddNonAntipower_eq_zero_of_le_two hk2]; exact Nat.zero_le _
  · have hk3 : 3 ≤ k := by omega
    have hi2 : 2 ≤ i := by
      by_contra hlt
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> norm_num at hk <;> omega
    set n := thueMorseMaxOddNonAntipower k
    have hn_odd : Odd n := odd_thueMorseMaxOddNonAntipower hk3
    have hK_le : List.minNonAntipowerOrder thueMorse n ≤ k :=
      minNonAntipowerOrder_thueMorseMaxOddNonAntipower_le hk3
    have hn_lt : n < 3 * 2 ^ (i - 1) := by
      by_contra hge
      have hne : n ≠ 3 * 2 ^ (i - 1) := by
        intro heq
        have hpow : 2 ^ (i - 1) = 2 * 2 ^ (i - 2) := by
          conv_lhs => rw [show i - 1 = (i - 2) + 1 by omega, pow_succ']
        exact (Nat.not_odd_iff_even.mpr
          (by rw [heq, hpow]; exact ⟨3 * 2 ^ (i - 2), by ring⟩)) hn_odd
      have hbound : 3 * 2 ^ i < 2 * n := by
        have : 2 ^ i = 2 * 2 ^ (i - 1) := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
        omega
      have := two_pow_add_one_le_minNonAntipowerOrder_thueMorse hn_odd hbound
      omega
    omega

/-- For every `k : ℕ`, the least odd `k`-antipower block length exceeds the greatest odd
non-`k`-antipower block length by at most `2`. -/
theorem thueMorseMinOddAntipower_le_thueMorseMaxOddNonAntipower_add_two (k : ℕ) :
    thueMorseMinOddAntipower k ≤ thueMorseMaxOddNonAntipower k + 2 := by
  by_cases hk : k ≤ 2
  · rw [thueMorseMinOddAntipower_eq_one_of_le_two hk]; omega
  · have hodd : Odd (thueMorseMaxOddNonAntipower k + 2) :=
      (odd_thueMorseMaxOddNonAntipower (by omega : 3 ≤ k)).add_even even_two
    exact thueMorseMinOddAntipower_le_of_mem
      (mem_thueMorseOddAntipowerSet_of_thueMorseMaxOddNonAntipower_lt hodd (by omega))

end OddAntipowerExtremal

end PaperLib.ThueMorse
