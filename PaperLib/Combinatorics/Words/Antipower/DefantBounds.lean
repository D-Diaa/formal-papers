module

public import PaperLib.Combinatorics.Words.Antipower.ThueMorseBlock
public import Mathlib.Basic.Real.Basic

import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Sharp Dyadic Bounds on Thue–Morse Minimal Non-Antipower Orders

This module establishes sharp dyadic upper and lower bounds for the minimal non-antipower order
`PaperLib.List.minNonAntipowerOrder thueMorse n` of the canonical Thue–Morse sequence
`TauCeti.thueMorse : ℕ → Bool` and the induced asymptotic bounds on the extremal odd antipower
functions `PaperLib.ThueMorse.thueMorseMinOddAntipower` and
`PaperLib.ThueMorse.thueMorseMaxOddNonAntipower`:

1. **Odd lengths near `3 * 2 ^ m`**: explicit repeated-block constructions at odd lengths
   `3 * 2 ^ m - 2 ^ (m / 2) + 1` showing that `PaperLib.List.minNonAntipowerOrder thueMorse n`
   stays within `O(2 ^ (m / 2))` of the dyadic threshold `2 ^ m`, yielding a lower bound on
   `thueMorseMaxOddNonAntipower`.
2. **Lower bound at `3 * 2 ^ (i - 1) + 1`**: for every `i ≥ 2`,
   `5 * 2 ^ (2 * i - 1) < (3 * 2 ^ (i - 1) + 1) * K`, where
   `K = PaperLib.List.minNonAntipowerOrder thueMorse (3 * 2 ^ (i - 1) + 1)`, with its
   real-division form and the induced upper bound on `thueMorseMinOddAntipower`.
3. **Uniform upper bounds below `2 ^ i`**: explicit `2 ^ i + 10` bounds at `2 ^ i - 1` and
   `2 ^ i - 3`, the uniform dyadic upper bound
   `PaperLib.List.minNonAntipowerOrder thueMorse n ≤ 2 ^ i + 2 ^ ((i + 8) / 2) + 15` for odd
   `n ∈ (2 ^ (i - 1), 2 ^ i)` (`i ≥ 12`), its eventual full-range extension to all odd
   `n < 2 ^ i`, and the resulting eventual lower bound `2 ^ i < thueMorseMinOddAntipower k`
   whenever `2 ^ i + 2 ^ ((i + 8) / 2) + 15 ≤ k`.

## Main declarations

- `PaperLib.ThueMorse.minNonAntipowerOrder_thueMorse_three_mul_two_pow_even_sub_le`,
  `PaperLib.ThueMorse.minNonAntipowerOrder_thueMorse_three_mul_two_pow_odd_sub_le`,
  `PaperLib.ThueMorse.exists_odd_near_three_mul_two_pow_minNonAntipowerOrder_le`,
  `PaperLib.ThueMorse.three_mul_two_pow_sub_add_one_le_thueMorseMaxOddNonAntipower`:
  upper bounds on `PaperLib.List.minNonAntipowerOrder thueMorse` near `3 * 2 ^ m` and lower
  bounds on `thueMorseMaxOddNonAntipower`.
- `PaperLib.ThueMorse.five_mul_two_pow_lt_mul_minNonAntipowerOrder_three_mul_two_pow_add_one`,
  `PaperLib.ThueMorse.div_lt_minNonAntipowerOrder_thueMorse_three_mul_two_pow_add_one`,
  `PaperLib.ThueMorse.thueMorseMinOddAntipower_le_three_mul_two_pow_add_one`:
  sharp lower bound on `PaperLib.List.minNonAntipowerOrder thueMorse (3 * 2 ^ (i - 1) + 1)` and
  upper bound on `thueMorseMinOddAntipower`.
- `PaperLib.ThueMorse.minNonAntipowerOrder_thueMorse_two_pow_sub_one_le`,
  `PaperLib.ThueMorse.minNonAntipowerOrder_thueMorse_two_pow_sub_three_le`,
  `PaperLib.ThueMorse.minNonAntipowerOrder_thueMorse_le_two_pow_add_of_odd`,
  `PaperLib.ThueMorse.eventually_forall_odd_lt_two_pow_minNonAntipowerOrder_le`,
  `PaperLib.ThueMorse.two_pow_lt_thueMorseMinOddAntipower_eventually`:
  dyadic upper bounds on `PaperLib.List.minNonAntipowerOrder thueMorse` for odd `n < 2 ^ i` and
  eventual lower bounds on `thueMorseMinOddAntipower`.

## References

- Colin Defant, *Anti-power prefixes of the Thue–Morse word*, Electronic Journal of Combinatorics
  24(1) (2017), #P1.32.
- Jean-Paul Allouche and Jeffrey Shallit, *Automatic Sequences: Theory, Applications,
  Generalizations*, Cambridge University Press, 2003.
-/

public section

namespace PaperLib.ThueMorse

open TauCeti

/-! ### Private arithmetic and Thue–Morse evaluation helpers -/

section Helpers

private lemma thueMorse_eval {n : ℕ} {b : Bool}
    (h : decide ((Nat.digits 2 n).sum % 2 = 1) = b) : thueMorse n = b := by
  rw [thueMorse_def]; exact h

private lemma nat_div_eq_of_eq_mul_add {m q d r : ℕ} (heq : m = q * d + r) (hr : r < d) :
    m / d = q := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le r) hr
  rw [heq, mul_comm q d, Nat.mul_add_div hd, Nat.div_eq_of_lt hr, add_zero]

private lemma bool_xor_eq_cancel {a b c d : Bool} (h : xor b c = a) :
    xor d b = xor a (xor d c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private lemma bool_xor_eq_of_ne {a b c d : Bool} (hab : a ≠ b) (hcd : c ≠ d) :
    xor a c = xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private lemma exists_odd_mul_two_pow {m : ℕ} (hm : 0 < m) :
    ∃ a s, Odd a ∧ m = a * 2 ^ s := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.even_or_odd m with ⟨m', rfl⟩ | hm_odd
    · obtain ⟨a, s, ha, ha_eq⟩ := ih m' (by omega) (by omega)
      exact ⟨a, s + 1, ha, by rw [pow_succ, ← mul_assoc, ← ha_eq]; omega⟩
    · exact ⟨m, 0, hm_odd, by simp only [pow_zero, mul_one]⟩

private lemma exists_mod_eight_mul_odd {a r : ℕ} (ha : Odd a) (hr1 : 1 ≤ r) (hr7 : r ≤ 7) :
    ∃ b, 1 ≤ b ∧ b ≤ 7 ∧ (b * a) % 8 = r := by
  refine ⟨(a * r) % 8, ?_, by omega, ?_⟩
  · have hmod : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by rcases ha with ⟨k, rfl⟩; omega
    have hmul : (a * r) % 8 = ((a % 8) * r) % 8 := by
      rw [Nat.mul_mod, Nat.mod_eq_of_lt (by omega : r < 8)]
    rcases hmod with h | h | h | h <;> rw [hmul, h] <;> omega
  · have ha2 : (a * a) % 8 = 1 := by
      rcases ha with ⟨k, rfl⟩
      have h1 : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by ring
      rw [h1]
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rw [show 4 * ((t + t) * (t + t + 1)) + 1 = 8 * (t * (2 * t + 1)) + 1 by ring]; omega
      · rw [show 4 * ((2 * t + 1) * (2 * t + 1 + 1)) + 1 = 8 * ((2 * t + 1) * (t + 1)) + 1 by ring]
        omega
    calc
      ((a * r) % 8 * a) % 8 = ((a * r) * a) % 8 := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((a * a) * r) % 8 := by ring_nf
      _ = ((a * a) % 8 * (r % 8)) % 8 := Nat.mul_mod (a * a) r 8
      _ = r := by rw [ha2, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

private lemma minNonAntipowerOrder_thueMorse_le_of_forall_div {n c i lo hi : ℕ}
    (hn : 0 < n) (hlo : c * n / 2 ^ i = lo) (hhi : ((c + 1) * n - 1) / 2 ^ i = hi)
    (hx : ∀ x, lo ≤ x → x ≤ hi → thueMorse x = thueMorse (x + n)) :
    List.minNonAntipowerOrder thueMorse n ≤ c + 2 ^ i + 1 := by
  have heq : List.infSlice thueMorse (c * n) n = List.infSlice thueMorse ((c + 2 ^ i) * n) n :=
    (infSlice_thueMorse_eq_add_two_pow_mul_iff hn).mpr fun x hxlo hxhi ↦
      hx x (hlo ▸ hxlo) (hhi ▸ hxhi)
  exact List.minNonAntipowerOrder_le_of_infSlice_eq (Nat.lt_add_of_pos_right (by positivity)) heq

private lemma exists_minNonAntipowerOrder_thueMorse_le_of_lt :
    ∀ N : ℕ, ∃ C : ℕ, ∀ n < N, List.minNonAntipowerOrder thueMorse n ≤ C
  | 0 => ⟨0, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | N + 1 => by
    obtain ⟨C, hC⟩ := exists_minNonAntipowerOrder_thueMorse_le_of_lt N
    refine ⟨max C (List.minNonAntipowerOrder thueMorse N), fun n hn ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h | rfl
    · exact le_trans (hC n h) (le_max_left _ _)
    · exact le_max_right _ _

end Helpers

/-! ### Odd lengths near `3 * 2 ^ m` -/

section NearThreeMulTwoPow

/-- For every `r ≥ 3`, the odd block length `n = 3 * 2 ^ (2 * r) - 2 ^ r + 1` satisfies
`List.minNonAntipowerOrder thueMorse n ≤ 2 ^ (2 * r) + 2 ^ r + 2`. -/
theorem minNonAntipowerOrder_thueMorse_three_mul_two_pow_even_sub_le {r : ℕ} (hr : 3 ≤ r) :
    List.minNonAntipowerOrder thueMorse (3 * 2 ^ (2 * r) - 2 ^ r + 1) ≤
      2 ^ (2 * r) + 2 ^ r + 2 := by
  set n := 3 * 2 ^ (2 * r) - 2 ^ r + 1
  set c := 2 ^ r + 1
  have hr8 : 8 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hpow2 : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [two_mul, pow_add]
  have hpow2Z : (2 : ℤ) ^ (2 * r) = (2 : ℤ) ^ r * (2 : ℤ) ^ r := by exact_mod_cast hpow2
  have hle_pow : 2 ^ r ≤ 2 ^ (2 * r) := by rw [hpow2]; nlinarith
  have hcn : c * n = (3 * 2 ^ r + 2) * 2 ^ (2 * r) + 1 := by
    dsimp only [c, n]; zify [show 2 ^ r ≤ 3 * 2 ^ (2 * r) by omega]; rw [hpow2Z]; ring
  have hc1n : (c + 1) * n - 1 =
      (3 * 2 ^ r + 4) * 2 ^ (2 * r) + (2 ^ (2 * r) - 2 ^ r + 1) := by
    have h1 : 1 ≤ (c + 1) * n := by nlinarith
    dsimp only [c, n] at h1 ⊢
    zify [h1, hle_pow, show 2 ^ r ≤ 3 * 2 ^ (2 * r) by omega]
    rw [hpow2Z]; ring
  have hlo : c * n / 2 ^ (2 * r) = 3 * 2 ^ r + 2 := nat_div_eq_of_eq_mul_add hcn (by omega)
  have hhi : ((c + 1) * n - 1) / 2 ^ (2 * r) = 3 * 2 ^ r + 4 :=
    nat_div_eq_of_eq_mul_add hc1n (by omega)
  have hbound : List.minNonAntipowerOrder thueMorse n ≤ c + 2 ^ (2 * r) + 1 := by
    refine minNonAntipowerOrder_thueMorse_le_of_forall_div (by omega) hlo hhi fun x hxlo hxhi ↦ ?_
    set s := x - 3 * 2 ^ r
    have hs4 : s ≤ 4 := by omega
    have hpow_r1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
    have hmid_lt : 2 ^ (r + 1) + (s + 1) < 2 ^ (2 * r) := by rw [hpow_r1, hpow2]; nlinarith
    have hxn : x + n = 3 * 2 ^ (2 * r) + (2 ^ (r + 1) + (s + 1)) := by omega
    have ht3 : thueMorse 3 = false := thueMorse_eval (by decide)
    have hL : thueMorse x = thueMorse s := by
      rw [show x = 3 * 2 ^ r + s by omega, thueMorse_mul_two_pow_add (by omega), ht3,
        Bool.false_xor]
    have hR : thueMorse (x + n) = !thueMorse (s + 1) := by
      rw [hxn, thueMorse_mul_two_pow_add hmid_lt, ht3, Bool.false_xor,
        thueMorse_two_pow_add (by omega)]
    rw [hL, hR]
    rcases (show s = 2 ∨ s = 3 ∨ s = 4 by omega) with hs | hs | hs <;> rw [hs]
    · rw [thueMorse_eval (n := 2) (b := true) (by decide),
        thueMorse_eval (n := 3) (b := false) (by decide)]; rfl
    · rw [thueMorse_eval (n := 3) (b := false) (by decide),
        thueMorse_eval (n := 4) (b := true) (by decide)]; rfl
    · rw [thueMorse_eval (n := 4) (b := true) (by decide),
        thueMorse_eval (n := 5) (b := false) (by decide)]; rfl
  omega

/-- For every `r ≥ 4`, the odd block length `n = 3 * 2 ^ (2 * r + 1) - 2 ^ r + 1` satisfies
`List.minNonAntipowerOrder thueMorse n ≤ 2 ^ (2 * r + 1) + 2 ^ (r + 2) + 5`. -/
theorem minNonAntipowerOrder_thueMorse_three_mul_two_pow_odd_sub_le {r : ℕ} (hr : 4 ≤ r) :
    List.minNonAntipowerOrder thueMorse (3 * 2 ^ (2 * r + 1) - 2 ^ r + 1) ≤
      2 ^ (2 * r + 1) + 2 ^ (r + 2) + 5 := by
  set n := 3 * 2 ^ (2 * r + 1) - 2 ^ r + 1
  set c := 2 ^ (r + 2) + 4
  have hr16 : 16 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hpow_odd : 2 ^ (2 * r + 1) = 2 * (2 ^ r * 2 ^ r) := by
    rw [pow_succ', show 2 * r = r + r by omega, pow_add]
  have hpow_r2 : 2 ^ (r + 2) = 4 * 2 ^ r := by rw [pow_add]; ring
  have hpow_oddZ : (2 : ℤ) ^ (2 * r + 1) = 2 * ((2 : ℤ) ^ r * (2 : ℤ) ^ r) := by
    exact_mod_cast hpow_odd
  have hpow_r2Z : (2 : ℤ) ^ (r + 2) = 4 * (2 : ℤ) ^ r := by exact_mod_cast hpow_r2
  have hle_pow : 2 ^ r ≤ 2 ^ (2 * r + 1) := by rw [hpow_odd]; nlinarith
  have hcn : c * n = (3 * 2 ^ (r + 2) + 10) * 2 ^ (2 * r + 1) + 4 := by
    dsimp only [c, n]
    zify [show 2 ^ r ≤ 3 * 2 ^ (2 * r + 1) by omega]
    rw [hpow_oddZ, hpow_r2Z]; ring
  have hc1n : (c + 1) * n - 1 =
      (3 * 2 ^ (r + 2) + 12) * 2 ^ (2 * r + 1) + (2 ^ (2 * r + 1) - 2 ^ r + 4) := by
    have h1 : 1 ≤ (c + 1) * n := by nlinarith
    dsimp only [c, n] at h1 ⊢
    zify [h1, hle_pow, show 2 ^ r ≤ 3 * 2 ^ (2 * r + 1) by omega]
    rw [hpow_oddZ, hpow_r2Z]; ring
  have hlo : c * n / 2 ^ (2 * r + 1) = 3 * 2 ^ (r + 2) + 10 :=
    nat_div_eq_of_eq_mul_add hcn (by omega)
  have hhi : ((c + 1) * n - 1) / 2 ^ (2 * r + 1) = 3 * 2 ^ (r + 2) + 12 :=
    nat_div_eq_of_eq_mul_add hc1n (by omega)
  have hbound : List.minNonAntipowerOrder thueMorse n ≤ c + 2 ^ (2 * r + 1) + 1 := by
    refine minNonAntipowerOrder_thueMorse_le_of_forall_div (by omega) hlo hhi fun x hxlo hxhi ↦ ?_
    set s := x - 3 * 2 ^ (r + 2)
    have hs12 : s ≤ 12 := by omega
    have hmid_lt : 11 * 2 ^ r + (s + 1) < 2 ^ (2 * r + 1) := by rw [hpow_odd]; nlinarith
    have hxn : x + n = 3 * 2 ^ (2 * r + 1) + (11 * 2 ^ r + (s + 1)) := by
      have : 3 * 2 ^ (r + 2) = 12 * 2 ^ r := by rw [hpow_r2]; ring
      omega
    have ht3 : thueMorse 3 = false := thueMorse_eval (by decide)
    have ht11 : thueMorse 11 = true := thueMorse_eval (by decide)
    have hL : thueMorse x = thueMorse s := by
      rw [show x = 3 * 2 ^ (r + 2) + s by omega, thueMorse_mul_two_pow_add (by omega), ht3,
        Bool.false_xor]
    have hR : thueMorse (x + n) = !thueMorse (s + 1) := by
      rw [hxn, thueMorse_mul_two_pow_add hmid_lt, ht3, Bool.false_xor,
        thueMorse_mul_two_pow_add (by omega), ht11, Bool.true_xor]
    rw [hL, hR]
    rcases (show s = 10 ∨ s = 11 ∨ s = 12 by omega) with hs | hs | hs <;> rw [hs]
    · rw [thueMorse_eval (n := 10) (b := false) (by decide),
        thueMorse_eval (n := 11) (b := true) (by decide)]; rfl
    · rw [thueMorse_eval (n := 11) (b := true) (by decide),
        thueMorse_eval (n := 12) (b := false) (by decide)]; rfl
    · rw [thueMorse_eval (n := 12) (b := false) (by decide),
        thueMorse_eval (n := 13) (b := true) (by decide)]; rfl
  omega

/-- Unified upper bound near `3 * 2 ^ m`: for every `m ≥ 6`, the integer
`n = 3 * 2 ^ m - 2 ^ (m / 2) + 1` is odd and satisfies
`List.minNonAntipowerOrder thueMorse n ≤ 2 ^ m + 2 ^ (m / 2 + 2) + 5`. -/
theorem exists_odd_near_three_mul_two_pow_minNonAntipowerOrder_le {m : ℕ} (hm : 6 ≤ m) :
    ∃ n : ℕ, Odd n ∧ 3 * 2 ^ m - 2 ^ (m / 2) + 1 = n ∧
      List.minNonAntipowerOrder thueMorse n ≤ 2 ^ m + 2 ^ (m / 2 + 2) + 5 := by
  refine ⟨3 * 2 ^ m - 2 ^ (m / 2) + 1, ?_, rfl, ?_⟩
  · obtain ⟨a, ha⟩ : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    obtain ⟨b, hb⟩ : 2 ∣ 2 ^ (m / 2) := dvd_pow_self 2 (by omega)
    have hle : 2 ^ (m / 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨3 * a - b, by omega⟩
  · rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [show (r + r) / 2 = r by omega, show r + r = 2 * r by omega]
      have hle := minNonAntipowerOrder_thueMorse_three_mul_two_pow_even_sub_le (by omega : 3 ≤ r)
      have hpow : 2 ^ r ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · rw [show (2 * r + 1) / 2 = r by omega]
      by_cases hr4 : 4 ≤ r
      · exact minNonAntipowerOrder_thueMorse_three_mul_two_pow_odd_sub_le hr4
      · obtain rfl : r = 3 := by omega
        have hlo : 36 * (3 * 2 ^ (2 * 3 + 1) - 2 ^ 3 + 1) / 2 ^ (2 * 3 + 1) = 106 := by decide
        have hhi :
            ((36 + 1) * (3 * 2 ^ (2 * 3 + 1) - 2 ^ 3 + 1) - 1) / 2 ^ (2 * 3 + 1) = 108 := by
          decide
        have hbound := minNonAntipowerOrder_thueMorse_le_of_forall_div (by decide) hlo hhi
          fun x hxlo hxhi ↦ by
            rcases (show x = 106 ∨ x = 107 ∨ x = 108 by omega) with rfl | rfl | rfl <;>
              rw [thueMorse_eq_iff_digits_sum_modEq] <;> decide
        omega

/-- Lower bound on `thueMorseMaxOddNonAntipower`: for every `m ≥ 6` and
`k ≥ 2 ^ m + 2 ^ (m / 2 + 2) + 5`, we have
`3 * 2 ^ m - 2 ^ (m / 2) + 1 ≤ thueMorseMaxOddNonAntipower k`. -/
theorem three_mul_two_pow_sub_add_one_le_thueMorseMaxOddNonAntipower {m k : ℕ}
    (hm : 6 ≤ m) (hk : 2 ^ m + 2 ^ (m / 2 + 2) + 5 ≤ k) :
    3 * 2 ^ m - 2 ^ (m / 2) + 1 ≤ thueMorseMaxOddNonAntipower k := by
  obtain ⟨n, hodd, hn_eq, hK_le⟩ :=
    exists_odd_near_three_mul_two_pow_minNonAntipowerOrder_le hm
  rw [hn_eq]
  exact le_thueMorseMaxOddNonAntipower_of_minNonAntipowerOrder_le hodd (le_trans hK_le hk)

end NearThreeMulTwoPow

/-! ### Sharp lower bound at `3 * 2 ^ (i - 1) + 1` -/

section LowerBoundThreeMulTwoPowAddOne

private lemma thueMorse_add_three_mul_two_pow_add_one_lt {i x : ℕ} (hx : x + 1 < 2 ^ (i - 1)) :
    thueMorse (x + (3 * 2 ^ (i - 1) + 1)) = thueMorse (x + 1) := by
  rw [show x + (3 * 2 ^ (i - 1) + 1) = 3 * 2 ^ (i - 1) + (x + 1) by omega,
    thueMorse_mul_two_pow_add hx, thueMorse_eval (n := 3) (b := false) (by decide), Bool.false_xor]

private lemma thueMorse_ne_add_at_two_pow_sub_one {i : ℕ} (hi : 2 ≤ i) :
    thueMorse (2 ^ (i - 1)) ≠ thueMorse (2 ^ (i - 1) + (3 * 2 ^ (i - 1) + 1)) := by
  have hpow : 2 ^ (i + 1) = 4 * 2 ^ (i - 1) := by
    conv_lhs => rw [show i + 1 = (i - 1) + 2 by omega, pow_add]
    ring
  have h1lt : 1 < 2 ^ (i + 1) := by
    have : 2 ^ 3 ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [thueMorse_two_pow, show 2 ^ (i - 1) + (3 * 2 ^ (i - 1) + 1) = 2 ^ (i + 1) + 1 by omega,
    thueMorse_two_pow_add h1lt, thueMorse_one]
  decide

private lemma thueMorse_eq_add_mid_iff {i x : ℕ} (hi : 2 ≤ i)
    (hlo : 2 ^ (i - 1) ≤ x) (hhi : x + 2 < 2 ^ i) :
    thueMorse x = thueMorse (x + (3 * 2 ^ (i - 1) + 1)) ↔
      thueMorse (x - 2 ^ (i - 1)) = thueMorse (x - 2 ^ (i - 1) + 1) := by
  set r := x - 2 ^ (i - 1)
  have hpow_i : 2 ^ i = 2 * 2 ^ (i - 1) := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
  have : 2 ^ (i + 1) = 4 * 2 ^ (i - 1) := by
    conv_lhs => rw [show i + 1 = (i - 1) + 2 by omega, pow_add]
    ring
  have hxn : x + (3 * 2 ^ (i - 1) + 1) = 2 ^ (i + 1) + (r + 1) := by omega
  have hx_eq : x = 2 ^ (i - 1) + r := by omega
  rw [hxn, hx_eq, thueMorse_two_pow_add (by omega), thueMorse_two_pow_add (by omega)]
  cases thueMorse r <;> cases thueMorse (r + 1) <;> decide

private lemma thueMorse_ne_add_at_two_pow_sub_two {i : ℕ} (hi : 2 ≤ i) :
    thueMorse (2 ^ i - 2) ≠ thueMorse (2 ^ i - 2 + (3 * 2 ^ (i - 1) + 1)) := by
  have hpow_i : 2 ^ i = 2 * 2 ^ (i - 1) := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
  have : 2 ^ (i + 1) = 4 * 2 ^ (i - 1) := by
    conv_lhs => rw [show i + 1 = (i - 1) + 2 by omega, pow_add]
    ring
  have h4le : 4 ≤ 2 ^ i := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hi
  have hL : thueMorse (2 ^ i - 2) = !decide (i % 2 = 1) := by
    rw [thueMorse_two_pow_sub (by decide) (by omega), show (2 : ℕ) - 1 = 1 by decide,
      thueMorse_one]
    cases decide (i % 2 = 1) <;> rfl
  have hR : thueMorse (2 ^ i - 2 + (3 * 2 ^ (i - 1) + 1)) = decide (i % 2 = 1) := by
    rw [show 2 ^ i - 2 + (3 * 2 ^ (i - 1) + 1) = 2 ^ (i + 1) + (2 ^ (i - 1) - 1) by omega,
      thueMorse_two_pow_add (by omega), thueMorse_two_pow_sub_one]
    by_cases h : i % 2 = 1
    · simp [h, show (i - 1) % 2 ≠ 1 by omega]
    · simp [h, show (i - 1) % 2 = 1 by omega]
  rw [hL, hR]
  cases decide (i % 2 = 1) <;> decide

private lemma two_pow_sub_one_le_div_of_infSlice_eq {i c : ℕ} (hi : 2 ≤ i)
    (heq : List.infSlice thueMorse (c * (3 * 2 ^ (i - 1) + 1)) (3 * 2 ^ (i - 1) + 1) =
      List.infSlice thueMorse ((c + 2 ^ i) * (3 * 2 ^ (i - 1) + 1)) (3 * 2 ^ (i - 1) + 1)) :
    2 ^ i - 1 ≤ c * (3 * 2 ^ (i - 1) + 1) / 2 ^ i := by
  set n := 3 * 2 ^ (i - 1) + 1
  set lo := c * n / 2 ^ i
  set hi_idx := ((c + 1) * n - 1) / 2 ^ i
  have hmatch := (infSlice_thueMorse_eq_add_two_pow_mul_iff (by positivity : 0 < n)).mp heq
  have hpow_i : 2 ^ i = 2 * 2 ^ (i - 1) := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
  have hpow_ge : 2 ≤ 2 ^ (i - 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ i - 1)
  have hlo1_le_hi : lo + 1 ≤ hi_idx := by
    refine (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ i)).mpr ?_
    have hdiv : lo * 2 ^ i ≤ c * n := Nat.div_mul_le_self (c * n) (2 ^ i)
    rw [Nat.add_mul, one_mul, Nat.add_mul, one_mul]; omega
  have h0 : thueMorse lo = thueMorse (lo + n) := hmatch lo le_rfl (by omega)
  have h1 : thueMorse (lo + 1) = thueMorse (lo + 1 + n) := hmatch (lo + 1) (by omega) hlo1_le_hi
  by_contra hlt
  have hle : lo ≤ 2 ^ i - 2 := by omega
  by_cases hc1 : lo + 2 < 2 ^ (i - 1)
  · rw [thueMorse_add_three_mul_two_pow_add_one_lt (by omega)] at h0
    rw [thueMorse_add_three_mul_two_pow_add_one_lt (by omega)] at h1
    exact not_thueMorse_three_consec lo ⟨h0, h1⟩
  · by_cases hc2 : lo + 2 = 2 ^ (i - 1)
    · rw [thueMorse_add_three_mul_two_pow_add_one_lt (by omega)] at h0
      obtain ⟨k, hk⟩ : 2 ∣ 2 ^ (i - 1) := dvd_pow_self 2 (by omega)
      exact thueMorse_ne_succ_of_even ⟨k - 1, by omega⟩ h0
    · by_cases hc3 : lo + 1 = 2 ^ (i - 1)
      · rw [hc3] at h1; exact thueMorse_ne_add_at_two_pow_sub_one hi h1
      · by_cases hc4 : lo = 2 ^ (i - 1)
        · rw [hc4] at h0; exact thueMorse_ne_add_at_two_pow_sub_one hi h0
        · by_cases hc5 : lo + 3 < 2 ^ i
          · have hr0 := (thueMorse_eq_add_mid_iff hi (by omega) (by omega)).mp h0
            have hr1 := (thueMorse_eq_add_mid_iff hi (by omega) (by omega)).mp h1
            rw [show lo + 1 - 2 ^ (i - 1) = lo - 2 ^ (i - 1) + 1 by omega] at hr1
            exact not_thueMorse_three_consec (lo - 2 ^ (i - 1)) ⟨hr0, hr1⟩
          · by_cases hc6 : lo + 3 = 2 ^ i
            · rw [show lo + 1 = 2 ^ i - 2 by omega] at h1
              exact thueMorse_ne_add_at_two_pow_sub_two hi h1
            · rw [show lo = 2 ^ i - 2 by omega] at h0
              exact thueMorse_ne_add_at_two_pow_sub_two hi h0

/-- For every `i ≥ 2`, the minimal non-antipower order of `thueMorse` at `n = 3 * 2 ^ (i - 1) + 1`
satisfies `5 * 2 ^ (2 * i - 1) < (3 * 2 ^ (i - 1) + 1) * List.minNonAntipowerOrder thueMorse n`.
-/
theorem five_mul_two_pow_lt_mul_minNonAntipowerOrder_three_mul_two_pow_add_one {i : ℕ}
    (hi : 2 ≤ i) :
    5 * 2 ^ (2 * i - 1) <
      (3 * 2 ^ (i - 1) + 1) * List.minNonAntipowerOrder thueMorse (3 * 2 ^ (i - 1) + 1) := by
  set n := 3 * 2 ^ (i - 1) + 1
  set K := List.minNonAntipowerOrder thueMorse n
  have hpow_i : 2 ^ i = 2 * 2 ^ (i - 1) := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
  have hpow_2i1 : 2 ^ (2 * i - 1) = 2 ^ i * 2 ^ (i - 1) := by
    rw [← pow_add, show i + (i - 1) = 2 * i - 1 by omega]
  have hpow_2i : 2 ^ i * 2 ^ i = 2 * 2 ^ (2 * i - 1) := by rw [hpow_2i1, hpow_i]; ring
  have hn_odd : Odd n := by
    obtain ⟨t, ht⟩ : 2 ∣ 2 ^ (i - 1) := dvd_pow_self 2 (by omega)
    exact ⟨3 * t, by omega⟩
  have hK2 : 2 ≤ K := List.two_le_minNonAntipowerOrder thueMorse n
  obtain ⟨c, hc_lt, hc_blk⟩ := List.exists_infBlock_eq_sub_one_minNonAntipowerOrder thueMorse n
  rw [List.infBlock_def, List.infBlock_def] at hc_blk
  have hmod : c ≡ K - 1 [MOD 2 ^ i] :=
    modEq_two_pow_of_infSlice_thueMorse_eq hn_odd (by omega) hc_blk
  obtain ⟨d, hd_eq⟩ := (Nat.modEq_iff_dvd' (by omega)).mp hmod
  have hK_eq : K = c + d * 2 ^ i + 1 := by have := mul_comm (2 ^ i) d; omega
  have hd_pos : 1 ≤ d := by
    by_contra h0; rw [show d = 0 by omega, zero_mul] at hK_eq; omega
  rcases eq_or_lt_of_le hd_pos with rfl | hd2
  · rw [one_mul] at hK_eq
    rw [show K - 1 = c + 2 ^ i by omega] at hc_blk
    have hcn_ge : (2 ^ i - 1) * 2 ^ i ≤ c * n :=
      (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ i)).mp
        (two_pow_sub_one_le_div_of_infSlice_eq hi hc_blk)
    have hmul_sub : (2 ^ i - 1) * 2 ^ i + 2 ^ i = 2 ^ i * 2 ^ i := by
      zify [Nat.one_le_two_pow (n := i)]; ring
    have hKn : n * K = c * n + 2 ^ i * n + n := by rw [hK_eq]; ring
    have h2in : 2 ^ i * n = 3 * 2 ^ (2 * i - 1) + 2 ^ i := by
      dsimp only [n]; rw [mul_add, mul_one, ← mul_assoc, mul_comm (2 ^ i) 3, mul_assoc, hpow_2i1]
    omega
  · have hK_ge : 2 * 2 ^ i + 1 ≤ K := by
      have : 2 * 2 ^ i ≤ d * 2 ^ i := Nat.mul_le_mul_right (2 ^ i) (by omega)
      omega
    have hprod : (3 * 2 ^ (i - 1) + 1) * (2 * 2 ^ i + 1) ≤ n * K := Nat.mul_le_mul_left n hK_ge
    have hexpand : (3 * 2 ^ (i - 1) + 1) * (2 * 2 ^ i + 1) =
        6 * 2 ^ (2 * i - 1) + 3 * 2 ^ (i - 1) + 2 * 2 ^ i + 1 := by
      calc
        (3 * 2 ^ (i - 1) + 1) * (2 * 2 ^ i + 1) =
            6 * (2 ^ i * 2 ^ (i - 1)) + 3 * 2 ^ (i - 1) + 2 * 2 ^ i + 1 := by ring
        _ = 6 * 2 ^ (2 * i - 1) + 3 * 2 ^ (i - 1) + 2 * 2 ^ i + 1 := by rw [← hpow_2i1]
    have : 0 < 2 ^ (2 * i - 1) := by positivity
    omega

/-- Real-division form of the lower bound at `3 * 2 ^ (i - 1) + 1`: for every `i ≥ 2`,
`5 * 2 ^ (2 * i - 1) / (3 * 2 ^ (i - 1) + 1) < K`, where
`K = List.minNonAntipowerOrder thueMorse (3 * 2 ^ (i - 1) + 1)`. -/
theorem div_lt_minNonAntipowerOrder_thueMorse_three_mul_two_pow_add_one {i : ℕ} (hi : 2 ≤ i) :
    5 * (2 : ℝ) ^ (2 * i - 1) / (3 * (2 : ℝ) ^ (i - 1) + 1) <
      (List.minNonAntipowerOrder thueMorse (3 * 2 ^ (i - 1) + 1) : ℝ) := by
  have hpos : (0 : ℝ) < 3 * (2 : ℝ) ^ (i - 1) + 1 := by positivity
  rw [div_lt_iff₀ hpos]
  have hcast : ((5 * 2 ^ (2 * i - 1) : ℕ) : ℝ) <
      (((3 * 2 ^ (i - 1) + 1) *
        List.minNonAntipowerOrder thueMorse (3 * 2 ^ (i - 1) + 1) : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (five_mul_two_pow_lt_mul_minNonAntipowerOrder_three_mul_two_pow_add_one hi)
  push_cast at hcast
  rwa [mul_comm (List.minNonAntipowerOrder _ _ : ℝ)]

/-- Upper bound on `thueMorseMinOddAntipower`: for every `i ≥ 2` and `k` satisfying
`(3 * 2 ^ (i - 1) + 1) * k ≤ 5 * 2 ^ (2 * i - 1)`, we have
`thueMorseMinOddAntipower k ≤ 3 * 2 ^ (i - 1) + 1`. -/
theorem thueMorseMinOddAntipower_le_three_mul_two_pow_add_one {i k : ℕ} (hi : 2 ≤ i)
    (hk : (3 * 2 ^ (i - 1) + 1) * k ≤ 5 * 2 ^ (2 * i - 1)) :
    thueMorseMinOddAntipower k ≤ 3 * 2 ^ (i - 1) + 1 := by
  refine thueMorseMinOddAntipower_le_of_lt_minNonAntipowerOrder ?_ ?_
  · obtain ⟨t, ht⟩ : 2 ∣ 2 ^ (i - 1) := dvd_pow_self 2 (by omega)
    exact ⟨3 * t, by omega⟩
  · have hlt := five_mul_two_pow_lt_mul_minNonAntipowerOrder_three_mul_two_pow_add_one hi
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hk hlt)

end LowerBoundThreeMulTwoPowAddOne

/-! ### Uniform upper bounds for odd `n < 2 ^ i` -/

section UpperBoundOddLtTwoPow

/-- For every `i ≥ 4`, `List.minNonAntipowerOrder thueMorse (2 ^ i - 1) ≤ 2 ^ i + 10`. -/
theorem minNonAntipowerOrder_thueMorse_two_pow_sub_one_le {i : ℕ} (hi : 4 ≤ i) :
    List.minNonAntipowerOrder thueMorse (2 ^ i - 1) ≤ 2 ^ i + 10 := by
  set n := 2 ^ i - 1
  have hpow16 : 16 ≤ 2 ^ i := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hi
  have hlo : 4 * n / 2 ^ i = 3 :=
    nat_div_eq_of_eq_mul_add (show 4 * n = 3 * 2 ^ i + (2 ^ i - 4) by omega) (by omega)
  have hhi : ((4 + 1) * n - 1) / 2 ^ i = 4 :=
    nat_div_eq_of_eq_mul_add (show (4 + 1) * n - 1 = 4 * 2 ^ i + (2 ^ i - 6) by omega) (by omega)
  have hbound := minNonAntipowerOrder_thueMorse_le_of_forall_div (by omega) hlo hhi
    fun x hxlo hxhi ↦ by
      rcases (show x = 3 ∨ x = 4 by omega) with rfl | rfl
      · rw [show 3 + n = 2 ^ i + 2 by omega, thueMorse_two_pow_add (by omega),
          thueMorse_eval (n := 3) (b := false) (by decide),
          thueMorse_eval (n := 2) (b := true) (by decide)]; rfl
      · rw [show 4 + n = 2 ^ i + 3 by omega, thueMorse_two_pow_add (by omega),
          thueMorse_eval (n := 4) (b := true) (by decide),
          thueMorse_eval (n := 3) (b := false) (by decide)]; rfl
  omega

/-- For every `i ≥ 5`, `List.minNonAntipowerOrder thueMorse (2 ^ i - 3) ≤ 2 ^ i + 10`. -/
theorem minNonAntipowerOrder_thueMorse_two_pow_sub_three_le {i : ℕ} (hi : 5 ≤ i) :
    List.minNonAntipowerOrder thueMorse (2 ^ i - 3) ≤ 2 ^ i + 10 := by
  rcases eq_or_lt_of_le hi with rfl | hi6
  · have hlo : 0 * (2 ^ 5 - 3) / 2 ^ 5 = 0 := by decide
    have hhi : ((0 + 1) * (2 ^ 5 - 3) - 1) / 2 ^ 5 = 0 := by decide
    have hbound := minNonAntipowerOrder_thueMorse_le_of_forall_div (by decide) hlo hhi
      fun x hxlo hxhi ↦ by
        obtain rfl : x = 0 := by omega
        rw [thueMorse_eq_iff_digits_sum_modEq]; decide
    omega
  · set n := 2 ^ i - 3
    set c := 2 ^ (i - 1) + 9
    have hpow_i : 2 ^ i = 2 * 2 ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
    have hpow_iZ : (2 : ℤ) ^ i = 2 * (2 : ℤ) ^ (i - 1) := by exact_mod_cast hpow_i
    have : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
    have hpow32 : 32 ≤ 2 ^ (i - 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ i - 1)
    have hcn : c * n = (2 ^ i + 14) * 2 ^ (i - 1) + (2 ^ (i - 1) - 27) := by
      dsimp only [c, n]
      zify [show 3 ≤ 2 ^ i by omega, show 27 ≤ 2 ^ (i - 1) by omega]
      rw [hpow_iZ]; ring
    have hc1n : (c + 1) * n - 1 = (2 ^ i + 16) * 2 ^ (i - 1) + (2 ^ (i - 1) - 31) := by
      have h1 : 1 ≤ (c + 1) * n := by nlinarith
      dsimp only [c, n] at h1 ⊢
      zify [h1, show 3 ≤ 2 ^ i by omega, show 31 ≤ 2 ^ (i - 1) by omega]
      rw [hpow_iZ]; ring
    have hlo : c * n / 2 ^ (i - 1) = 2 ^ i + 14 := nat_div_eq_of_eq_mul_add hcn (by omega)
    have hhi : ((c + 1) * n - 1) / 2 ^ (i - 1) = 2 ^ i + 16 :=
      nat_div_eq_of_eq_mul_add hc1n (by omega)
    have hbound := minNonAntipowerOrder_thueMorse_le_of_forall_div (by omega) hlo hhi
      fun x hxlo hxhi ↦ by
        set s := x - 2 ^ i
        have hxn : x + n = 2 ^ (i + 1) + (s - 3) := by omega
        have hx_eq : x = 2 ^ i + s := by omega
        rw [hxn, hx_eq, thueMorse_two_pow_add (by omega), thueMorse_two_pow_add (by omega)]
        congr 1
        rcases (show s = 14 ∨ s = 15 ∨ s = 16 by omega) with hs | hs | hs <;>
          rw [hs, thueMorse_eq_iff_digits_sum_modEq] <;> decide
    omega

private lemma minNonAntipowerOrder_thueMorse_le_of_small_val {i n M a s : ℕ} (hi : 2 ≤ i)
    (hlo : 2 ^ (i - 1) < n) (hhi : n < 2 ^ i) (ha : Odd a) (hM : M = a * 2 ^ s)
    (hs : s ≤ (i - 2) / 2)
    (hmod : n = 8 * M + 1 ∨ n = 8 * M + 3 ∨ n + 3 = 8 * M ∨ n + 1 = 8 * M) :
    List.minNonAntipowerOrder thueMorse n ≤ 2 ^ i + 2 ^ ((i + 8) / 2) + 15 := by
  have hex : ∃ x ≤ 16 * 2 ^ s + 6, ∀ t ≤ 1, thueMorse (x + t) = thueMorse (x + t + n) := by
    rcases hmod with h1 | h3 | hm3 | hm1
    · obtain ⟨y, hy, hne⟩ := exists_le_two_mul_two_pow_thueMorse_ne_add ha s
      rw [← hM] at hne
      refine ⟨8 * y + 2, by omega, fun t ht ↦ ?_⟩
      rw [show 8 * y + 2 + t + n = 2 ^ 3 * (y + M) + (3 + t) by omega,
        show 8 * y + 2 + t = 2 ^ 3 * y + (2 + t) by omega,
        thueMorse_two_pow_mul_add (by omega), thueMorse_two_pow_mul_add (by omega)]
      refine bool_xor_eq_of_ne hne ?_
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · rw [thueMorse_eval (n := 2) (b := true) (by decide),
          thueMorse_eval (n := 3) (b := false) (by decide)]; decide
      · rw [thueMorse_eval (n := 3) (b := false) (by decide),
          thueMorse_eval (n := 4) (b := true) (by decide)]; decide
    · obtain ⟨y, hy, heq⟩ := exists_le_two_mul_two_pow_thueMorse_eq_add ha s
      rw [← hM] at heq
      refine ⟨8 * y, by omega, fun t ht ↦ ?_⟩
      rw [show 8 * y + t + n = 2 ^ 3 * (y + M) + (3 + t) by omega,
        show 8 * y + t = 2 ^ 3 * y + t by omega,
        thueMorse_two_pow_mul_add (by omega), thueMorse_two_pow_mul_add (by omega), heq]
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · rw [thueMorse_zero, thueMorse_eval (n := 3) (b := false) (by decide)]
      · rw [thueMorse_one, thueMorse_eval (n := 4) (b := true) (by decide)]
    · obtain ⟨y, hy, heq⟩ := exists_le_two_mul_two_pow_thueMorse_eq_add ha s
      rw [← hM] at heq
      refine ⟨8 * y + 6, by omega, fun t ht ↦ ?_⟩
      rw [show 8 * y + 6 + t + n = 2 ^ 3 * (y + M) + (3 + t) by omega,
        show 8 * y + 6 + t = 2 ^ 3 * y + (6 + t) by omega,
        thueMorse_two_pow_mul_add (by omega), thueMorse_two_pow_mul_add (by omega), heq]
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · rw [thueMorse_eval (n := 6) (b := false) (by decide),
          thueMorse_eval (n := 3) (b := false) (by decide)]
      · rw [thueMorse_eval (n := 7) (b := true) (by decide),
          thueMorse_eval (n := 4) (b := true) (by decide)]
    · obtain ⟨y, hy, hne⟩ := exists_le_two_mul_two_pow_thueMorse_ne_add ha s
      rw [← hM] at hne
      refine ⟨8 * y + 3, by omega, fun t ht ↦ ?_⟩
      rw [show 8 * y + 3 + t + n = 2 ^ 3 * (y + M) + (2 + t) by omega,
        show 8 * y + 3 + t = 2 ^ 3 * y + (3 + t) by omega,
        thueMorse_two_pow_mul_add (by omega), thueMorse_two_pow_mul_add (by omega)]
      refine bool_xor_eq_of_ne hne ?_
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · rw [thueMorse_eval (n := 3) (b := false) (by decide),
          thueMorse_eval (n := 2) (b := true) (by decide)]; decide
      · rw [thueMorse_eval (n := 4) (b := true) (by decide),
          thueMorse_eval (n := 3) (b := false) (by decide)]; decide
  obtain ⟨x, hx_le, hmatch⟩ := hex
  obtain ⟨c, hc_le, hslice⟩ := exists_le_infSlice_thueMorse_eq_of_forall_le_one hlo hhi hmatch
  have hK_le : List.minNonAntipowerOrder thueMorse n ≤ c + 2 ^ i + 1 :=
    List.minNonAntipowerOrder_le_of_infSlice_eq (Nat.lt_add_of_pos_right (by positivity)) hslice
  have h32 : 32 * 2 ^ s ≤ 2 ^ ((i + 8) / 2) := by
    calc
      32 * 2 ^ s = 2 ^ (s + 5) := by rw [pow_add]; ring
      _ ≤ 2 ^ ((i + 8) / 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private lemma minNonAntipowerOrder_thueMorse_le_of_pos_offset {i j a d : ℕ}
    (ha : Odd a) (hj_lt : j < i) (hjk : i - j + 5 ≤ j) (haj : a * 2 ^ j < 2 ^ i)
    (hd : d = 1 ∨ d = 3) :
    List.minNonAntipowerOrder thueMorse (a * 2 ^ j + d) ≤ 2 ^ i + 2 ^ ((i + 8) / 2) + 15 := by
  set k := i - j
  set n := a * 2 ^ j + d
  have hd3 : d ≤ 3 := by omega
  have hpow_i : 2 ^ i = 2 ^ k * 2 ^ j := by rw [← pow_add, show k + j = i by omega]
  have h32k : 32 * 2 ^ k ≤ 2 ^ j := by
    calc
      32 * 2 ^ k = 2 ^ (k + 5) := by rw [pow_add]; ring
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hjk
  have ha_lt : a < 2 ^ k :=
    Nat.lt_of_mul_lt_mul_right (by rwa [← hpow_i] : a * 2 ^ j < 2 ^ k * 2 ^ j)
  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hc0 : ∃ c₀, 1 ≤ c₀ ∧ c₀ ≤ 2 ∧
      xor (thueMorse c₀) (thueMorse (c₀ + d)) = thueMorse a := by
    rcases hd with rfl | rfl <;> cases hta : thueMorse a
    · exact ⟨1, by omega, by omega, by
        rw [thueMorse_one, thueMorse_eval (n := 2) (b := true) (by decide)]; rfl⟩
    · exact ⟨2, by omega, by omega, by
        rw [thueMorse_eval (n := 2) (b := true) (by decide),
          thueMorse_eval (n := 3) (b := false) (by decide)]; rfl⟩
    · exact ⟨1, by omega, by omega, by
        rw [thueMorse_one, thueMorse_eval (n := 4) (b := true) (by decide)]; rfl⟩
    · exact ⟨2, by omega, by omega, by
        rw [thueMorse_eval (n := 2) (b := true) (by decide),
          thueMorse_eval (n := 5) (b := false) (by decide)]; rfl⟩
  obtain ⟨c₀, hc0_1, hc0_2, hc0_xor⟩ := hc0
  obtain ⟨b, hb1, hb7, hba_mod⟩ := exists_mod_eight_mul_odd ha hc0_1 (by omega)
  set c := b * 2 ^ k
  have hbd2k : b * d * 2 ^ k ≤ 21 * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) (by nlinarith)
  have ha_gap : a * 2 ^ j + 2 ^ j ≤ 2 ^ i := by
    have : (a + 1) * 2 ^ j ≤ 2 ^ i := by rw [hpow_i]; exact Nat.mul_le_mul_right (2 ^ j) ha_lt
    rwa [Nat.add_mul, one_mul] at this
  have hcn : c * n = (b * a) * 2 ^ i + b * d * 2 ^ k := by dsimp only [c, n]; rw [hpow_i]; ring
  have hc1n : (c + 1) * n - 1 = (b * a) * 2 ^ i + (b * d * 2 ^ k + a * 2 ^ j + d - 1) := by
    have h1 : 1 ≤ d := by omega
    have h2 : (c + 1) * n = (b * a) * 2 ^ i + (b * d * 2 ^ k + a * 2 ^ j + d) := by
      dsimp only [c, n]; rw [hpow_i]; ring
    omega
  have hlo : c * n / 2 ^ i = b * a := nat_div_eq_of_eq_mul_add hcn (by omega)
  have hhi : ((c + 1) * n - 1) / 2 ^ i = b * a := nat_div_eq_of_eq_mul_add hc1n (by omega)
  have hK_le := minNonAntipowerOrder_thueMorse_le_of_forall_div (by omega) hlo hhi
    fun x hxlo hxhi ↦ by
      obtain rfl : x = b * a := by omega
      set q := (b * a) / 8
      have hba_eq : b * a = 2 ^ 3 * q + c₀ := by have := Nat.div_add_mod (b * a) 8; omega
      have hba_lt : b * a + d < 2 ^ j := by
        have : b * a ≤ 7 * 2 ^ k := by nlinarith
        omega
      rw [show b * a + n = a * 2 ^ j + (b * a + d) by dsimp only [n]; omega,
        thueMorse_mul_two_pow_add hba_lt, show b * a + d = 2 ^ 3 * q + (c₀ + d) by omega,
        thueMorse_two_pow_mul_add (by omega), hba_eq, thueMorse_two_pow_mul_add (by omega)]
      exact bool_xor_eq_cancel hc0_xor
  have hc_bound : c ≤ 2 ^ ((i + 8) / 2) := by
    calc
      c = b * 2 ^ k := rfl
      _ ≤ 8 * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) (by omega)
      _ = 2 ^ (k + 3) := by rw [pow_add]; ring
      _ ≤ 2 ^ ((i + 8) / 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private lemma minNonAntipowerOrder_thueMorse_le_of_neg_offset {i j a e : ℕ}
    (ha : Odd a) (hj_lt : j < i) (hjk : i - j + 5 ≤ j) (haj : a * 2 ^ j < 2 ^ i)
    (he : e = 1 ∨ e = 3) :
    List.minNonAntipowerOrder thueMorse (a * 2 ^ j - e) ≤ 2 ^ i + 2 ^ ((i + 8) / 2) + 15 := by
  set k := i - j
  set n := a * 2 ^ j - e
  have he3 : e ≤ 3 := by omega
  have hpow_i : 2 ^ i = 2 ^ k * 2 ^ j := by rw [← pow_add, show k + j = i by omega]
  have hpow_iZ : (2 : ℤ) ^ i = (2 : ℤ) ^ k * (2 : ℤ) ^ j := by exact_mod_cast hpow_i
  have h32k : 32 * 2 ^ k ≤ 2 ^ j := by
    calc
      32 * 2 ^ k = 2 ^ (k + 5) := by rw [pow_add]; ring
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hjk
  have ha_pos : 1 ≤ a := ha.pos
  have ha_lt : a < 2 ^ k :=
    Nat.lt_of_mul_lt_mul_right (by rwa [← hpow_i] : a * 2 ^ j < 2 ^ k * 2 ^ j)
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2j_ge : 32 ≤ 2 ^ j := by omega
  have he_le : e ≤ a * 2 ^ j := by nlinarith
  have hn_pos : 0 < n := by
    have : 32 ≤ a * 2 ^ j := by nlinarith
    omega
  have hc0 : ∃ c₀, e ≤ c₀ ∧ c₀ ≤ 5 ∧
      xor (thueMorse c₀) (thueMorse (c₀ - e)) = thueMorse a := by
    rcases he with rfl | rfl <;> cases hta : thueMorse a
    · exact ⟨2, by omega, by omega, by
        rw [thueMorse_eval (n := 2) (b := true) (by decide), thueMorse_one]; rfl⟩
    · exact ⟨1, by omega, by omega, by rw [thueMorse_one, thueMorse_zero]; rfl⟩
    · exact ⟨3, by omega, by omega, by
        rw [thueMorse_eval (n := 3) (b := false) (by decide), thueMorse_zero]; rfl⟩
    · exact ⟨5, by omega, by omega, by
        rw [thueMorse_eval (n := 5) (b := false) (by decide),
          thueMorse_eval (n := 2) (b := true) (by decide)]; rfl⟩
  obtain ⟨c₀, hc0_ge, hc0_le, hc0_xor⟩ := hc0
  obtain ⟨b, hb1, hb7, hba_mod⟩ :=
    exists_mod_eight_mul_odd ha (by omega : 1 ≤ c₀ + 1) (by omega : c₀ + 1 ≤ 7)
  set c := b * 2 ^ k - 1
  have hba_pos : 1 ≤ b * a := by nlinarith
  have h1_b2k : 1 ≤ b * 2 ^ k := by nlinarith
  have hbd2k : b * e * 2 ^ k ≤ 21 * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) (by nlinarith)
  have ha_gap : a * 2 ^ j + 2 ^ j ≤ 2 ^ i := by
    have : (a + 1) * 2 ^ j ≤ 2 ^ i := by rw [hpow_i]; exact Nat.mul_le_mul_right (2 ^ j) ha_lt
    rwa [Nat.add_mul, one_mul] at this
  have hcn : c * n = (b * a - 1) * 2 ^ i + (2 ^ i - a * 2 ^ j - b * e * 2 ^ k + e) := by
    dsimp only [c, n]
    zify [h1_b2k, he_le, hba_pos, show a * 2 ^ j ≤ 2 ^ i by omega,
      show b * e * 2 ^ k ≤ 2 ^ i - a * 2 ^ j by omega]
    rw [hpow_iZ]; ring
  have hc1n : (c + 1) * n - 1 = (b * a - 1) * 2 ^ i + (2 ^ i - b * e * 2 ^ k - 1) := by
    rw [show c + 1 = b * 2 ^ k by omega]
    have hprod1 : 1 ≤ b * 2 ^ k * n := by nlinarith
    dsimp only [n] at hprod1 ⊢
    zify [hprod1, he_le, hba_pos, show b * e * 2 ^ k ≤ 2 ^ i by omega,
      show 1 ≤ 2 ^ i - b * e * 2 ^ k by omega]
    rw [hpow_iZ]; ring
  have hlo : c * n / 2 ^ i = b * a - 1 := by
    refine nat_div_eq_of_eq_mul_add hcn ?_
    have : e < a * 2 ^ j := by nlinarith
    omega
  have hhi : ((c + 1) * n - 1) / 2 ^ i = b * a - 1 :=
    nat_div_eq_of_eq_mul_add hc1n (by omega)
  have hK_le := minNonAntipowerOrder_thueMorse_le_of_forall_div hn_pos hlo hhi
    fun x hxlo hxhi ↦ by
      obtain rfl : x = b * a - 1 := by omega
      set q := (b * a - 1) / 8
      have hmod_x : (b * a - 1) % 8 = c₀ := by omega
      have hx_decomp : b * a - 1 = 2 ^ 3 * q + c₀ := by
        have := Nat.div_add_mod (b * a - 1) 8; omega
      have hx_lt : b * a - 1 - e < 2 ^ j := by
        have : b * a ≤ 7 * 2 ^ k := by nlinarith
        omega
      rw [show b * a - 1 + n = a * 2 ^ j + (b * a - 1 - e) by dsimp only [n]; omega,
        thueMorse_mul_two_pow_add hx_lt, show b * a - 1 - e = 2 ^ 3 * q + (c₀ - e) by omega,
        thueMorse_two_pow_mul_add (by omega), hx_decomp, thueMorse_two_pow_mul_add (by omega)]
      exact bool_xor_eq_cancel hc0_xor
  have hc_bound : c ≤ 2 ^ ((i + 8) / 2) := by
    calc
      c ≤ b * 2 ^ k := Nat.sub_le _ 1
      _ ≤ 8 * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) (by omega)
      _ = 2 ^ (k + 3) := by rw [pow_add]; ring
      _ ≤ 2 ^ ((i + 8) / 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Uniform dyadic upper bound on `List.minNonAntipowerOrder thueMorse`: for every `i ≥ 12` and
every odd `n` with `2 ^ (i - 1) < n < 2 ^ i`,
`List.minNonAntipowerOrder thueMorse n ≤ 2 ^ i + 2 ^ ((i + 8) / 2) + 15`. -/
theorem minNonAntipowerOrder_thueMorse_le_two_pow_add_of_odd {i n : ℕ} (hi : 12 ≤ i)
    (hn : Odd n) (hlo : 2 ^ (i - 1) < n) (hhi : n < 2 ^ i) :
    List.minNonAntipowerOrder thueMorse n ≤ 2 ^ i + 2 ^ ((i + 8) / 2) + 15 := by
  have hn8 : 8 ≤ n := by
    have : 2 ^ 11 ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set M := (n + 3) / 8
  have hmod : n = 8 * M + 1 ∨ n = 8 * M + 3 ∨ n + 3 = 8 * M ∨ n + 1 = 8 * M := by
    rcases hn with ⟨t, rfl⟩; omega
  obtain ⟨a, s, ha, hM_eq⟩ := exists_odd_mul_two_pow (by omega : 0 < M)
  by_cases hs : s ≤ (i - 2) / 2
  · exact minNonAntipowerOrder_thueMorse_le_of_small_val (by omega) hlo hhi ha hM_eq hs hmod
  · set j := s + 3
    have h8M : 8 * M = a * 2 ^ j := by rw [hM_eq]; dsimp only [j]; rw [pow_add]; ring
    have h2j_ge : 8 ≤ 2 ^ j := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ j)
    have haj_le : a * 2 ^ j ≤ 2 ^ i := by
      by_contra hgt
      by_cases hji : j ≤ i
      · obtain ⟨q, hq⟩ : 2 ^ j ∣ 2 ^ i := Nat.pow_dvd_pow 2 hji
        have hlt_q : q < a := by
          by_contra hle
          have := Nat.mul_le_mul_right (2 ^ j) (show a ≤ q by omega)
          rw [mul_comm q (2 ^ j)] at this; omega
        have hstep := Nat.mul_le_mul_right (2 ^ j) hlt_q
        rw [Nat.succ_mul, mul_comm q (2 ^ j), ← hq] at hstep
        omega
      · have h2ij : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
        have : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
        have h1 : 2 ^ j ≤ a * 2 ^ j := Nat.le_mul_of_pos_left (2 ^ j) ha.pos
        have : 8 ≤ 2 ^ i := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ i)
        omega
    rcases eq_or_lt_of_le haj_le with haj_eq | haj_lt
    · have hpow_pos : 1 ≤ 2 ^ ((i + 8) / 2) := Nat.one_le_two_pow
      rcases hmod with h1 | h3 | hm3 | hm1
      · omega
      · omega
      · rw [show n = 2 ^ i - 3 by omega]
        have := minNonAntipowerOrder_thueMorse_two_pow_sub_three_le (by omega : 5 ≤ i)
        omega
      · rw [show n = 2 ^ i - 1 by omega]
        have := minNonAntipowerOrder_thueMorse_two_pow_sub_one_le (by omega : 4 ≤ i)
        omega
    · have hj_lt : j < i := by
        by_contra hge
        have : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
        have : 2 ^ j ≤ a * 2 ^ j := Nat.le_mul_of_pos_left (2 ^ j) ha.pos
        omega
      have hjk : i - j + 5 ≤ j := by omega
      rcases hmod with h1 | h3 | hm3 | hm1
      · rw [h1, h8M]
        exact minNonAntipowerOrder_thueMorse_le_of_pos_offset ha hj_lt hjk haj_lt (Or.inl rfl)
      · rw [h3, h8M]
        exact minNonAntipowerOrder_thueMorse_le_of_pos_offset ha hj_lt hjk haj_lt (Or.inr rfl)
      · rw [show n = a * 2 ^ j - 3 by omega]
        exact minNonAntipowerOrder_thueMorse_le_of_neg_offset ha hj_lt hjk haj_lt (Or.inr rfl)
      · rw [show n = a * 2 ^ j - 1 by omega]
        exact minNonAntipowerOrder_thueMorse_le_of_neg_offset ha hj_lt hjk haj_lt (Or.inl rfl)

/-- Eventually in `i`, every odd block length `n < 2 ^ i` satisfies
`List.minNonAntipowerOrder thueMorse n ≤ 2 ^ i + 2 ^ ((i + 8) / 2) + 15`. -/
theorem eventually_forall_odd_lt_two_pow_minNonAntipowerOrder_le :
    ∀ᶠ i in Filter.atTop, ∀ n : ℕ, Odd n → n < 2 ^ i →
      List.minNonAntipowerOrder thueMorse n ≤ 2 ^ i + 2 ^ ((i + 8) / 2) + 15 := by
  obtain ⟨C, hC⟩ := exists_minNonAntipowerOrder_thueMorse_le_of_lt (2 ^ 11)
  refine Filter.eventually_atTop.mpr ⟨max 12 C, fun i hi n hn_odd hn_lt ↦ ?_⟩
  have : 12 ≤ i := le_trans (le_max_left 12 C) hi
  have hiC : C ≤ i := le_trans (le_max_right 12 C) hi
  by_cases hsmall : n < 2 ^ 11
  · have h1 : List.minNonAntipowerOrder thueMorse n ≤ C := hC n hsmall
    have h2 : i < 2 ^ i := Nat.lt_two_pow_self
    have h3 : 1 ≤ 2 ^ ((i + 8) / 2) := Nat.one_le_two_pow
    omega
  · set j := Nat.log 2 n + 1
    have hlog_ge : 11 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by omega)
    have hj_le : j ≤ i := by
      have : Nat.log 2 n < i := Nat.log_lt_of_lt_pow (by omega) hn_lt
      omega
    have hpow_le : 2 ^ (j - 1) ≤ n := by
      rw [show j - 1 = Nat.log 2 n by omega]; exact Nat.pow_log_le_self 2 (by omega)
    have hpow_lt : 2 ^ (j - 1) < n := by
      rcases eq_or_lt_of_le hpow_le with heq | hlt
      · exfalso
        obtain ⟨t, ht⟩ : 2 ∣ 2 ^ (j - 1) := dvd_pow_self 2 (by omega)
        exact (Nat.not_odd_iff_even.mpr ⟨t, by omega⟩) hn_odd
      · exact hlt
    have hbound := minNonAntipowerOrder_thueMorse_le_two_pow_add_of_odd (by omega) hn_odd hpow_lt
      (Nat.lt_pow_succ_log_self one_lt_two n)
    have hpow1 : 2 ^ j ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hj_le
    have hpow2 : 2 ^ ((j + 8) / 2) ≤ 2 ^ ((i + 8) / 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Eventually in `i`, every `k ≥ 2 ^ i + 2 ^ ((i + 8) / 2) + 15` satisfies
`2 ^ i < thueMorseMinOddAntipower k`. -/
theorem two_pow_lt_thueMorseMinOddAntipower_eventually :
    ∀ᶠ i in Filter.atTop, ∀ k : ℕ, 2 ^ i + 2 ^ ((i + 8) / 2) + 15 ≤ k →
      2 ^ i < thueMorseMinOddAntipower k := by
  filter_upwards [eventually_forall_odd_lt_two_pow_minNonAntipowerOrder_le,
    Filter.eventually_ge_atTop 1] with i hi hi1 k hk
  by_contra hle
  set m := thueMorseMinOddAntipower k
  have hm_odd : Odd m := odd_thueMorseMinOddAntipower k
  have hm_ne : m ≠ 2 ^ i := by
    intro heq
    obtain ⟨t, ht⟩ : 2 ∣ 2 ^ i := dvd_pow_self 2 (by omega)
    exact (Nat.not_odd_iff_even.mpr ⟨t, by omega⟩) hm_odd
  have hK_le : List.minNonAntipowerOrder thueMorse m ≤ k := le_trans (hi m hm_odd (by omega)) hk
  have hK_gt : k < List.minNonAntipowerOrder thueMorse m :=
    lt_minNonAntipowerOrder_thueMorseMinOddAntipower k
  omega

end UpperBoundOddLtTwoPow

end PaperLib.ThueMorse
