module

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Prefix Complementation, Dyadic Arithmetic, and Overlap-Freeness of the Thue–Morse Sequence

This module develops combinatorial properties of the canonical Thue–Morse sequence
`TauCeti.thueMorse : ℕ → Bool` (`PaperLib.Computability.AutomaticSequence.ThueMorse`) and its
finite prefixes and factors (`PaperLib.Combinatorics.Words.Bifix`), establishing:
1. **Recursive prefix complementation words**: the family `thueMorsePrefixWord n` defined by
   `A_0 = [false]` and `A_{n+1} = A_n ++ A_n.map (!·)`, its identification with
   `List.infPrefix thueMorse (2 ^ n)`, stabilization along `Filter.atTop`, and explicit length-`16`
   evaluation.
2. **Binary digit-sum and dyadic `xor` arithmetic**: `Nat.digits 2` parity characterizations of
   `thueMorse`, the dyadic decomposition
   `thueMorse (2 ^ m * q + r) = xor (thueMorse q) (thueMorse r)` for `r < 2 ^ m`, dyadic shift
   invariance modulo `2 ^ i`, complementation at `2 ^ m - r`, leading-bit complementation on
   `[2 ^ i, 2 ^ (i + 1))`, and existence of matching and mismatching pairs at odd and dyadically
   scaled odd offsets.
3. **Thue's 1912 overlap-freeness and cube-freeness theorems**: `thueMorse` contains no overlaps
   `a ++ b ++ a ++ b ++ a` (`a ≠ []`) and hence no cubes `u ++ u ++ u` (`u ≠ []`), no three equal
   consecutive letters, no length-`5` alternating blocks (`[false, true, false, true, false]` or
   `[true, false, true, false, true]`), and no four consecutive alternating steps starting at an
   odd index, together with sharpness witnesses showing that squares do occur.

## Main declarations

- `PaperLib.ThueMorse.thueMorsePrefixWord`, `PaperLib.ThueMorse.thueMorsePrefixWord_def`,
  `PaperLib.ThueMorse.thueMorsePrefixWord_zero`, `PaperLib.ThueMorse.thueMorsePrefixWord_succ`,
  `PaperLib.ThueMorse.thueMorsePrefixWord_eq_append_sub_one`,
  `PaperLib.ThueMorse.length_thueMorsePrefixWord`,
  `PaperLib.ThueMorse.thueMorsePrefixWord_eq_infPrefix`,
  `PaperLib.ThueMorse.getElem_thueMorsePrefixWord`,
  `PaperLib.ThueMorse.getElem?_thueMorsePrefixWord_of_lt`,
  `PaperLib.ThueMorse.eventually_getElem?_thueMorsePrefixWord`,
  `PaperLib.ThueMorse.eventually_take_thueMorsePrefixWord_eq_infPrefix`,
  `PaperLib.ThueMorse.thueMorsePrefixWord_four`,
  `PaperLib.ThueMorse.infPrefix_thueMorse_sixteen`,
  `PaperLib.ThueMorse.thueMorsePrefixWord_ne_nil`,
  `PaperLib.ThueMorse.thueMorsePrefixWord_prefix_of_le`,
  `PaperLib.ThueMorse.isFactorOfInf_thueMorsePrefixWord`,
  `PaperLib.ThueMorse.isFactorOfInf_thueMorse_iff_exists_infix_prefixWord`: recursive prefix
  complementation words and convergence to `thueMorse`.
- `PaperLib.ThueMorse.thueMorse_eq_true_iff`, `PaperLib.ThueMorse.thueMorse_eq_false_iff`,
  `PaperLib.ThueMorse.toNat_thueMorse`, `PaperLib.ThueMorse.thueMorse_eq_iff_digits_sum_modEq`,
  `PaperLib.ThueMorse.thueMorse_two_pow_mul_add`, `PaperLib.ThueMorse.thueMorse_mul_two_pow_add`,
  `PaperLib.ThueMorse.thueMorse_div_two_pow_add_iff`,
  `PaperLib.ThueMorse.thueMorse_two_pow_sub_one`, `PaperLib.ThueMorse.thueMorse_two_pow_sub`,
  `PaperLib.ThueMorse.thueMorse_eq_not_sub_two_pow`,
  `PaperLib.ThueMorse.thueMorse_ne_succ_of_even`, `PaperLib.ThueMorse.thueMorse_two_mul_ne_succ`,
  `PaperLib.ThueMorse.exists_one_or_two_thueMorse_eq_add`,
  `PaperLib.ThueMorse.exists_one_or_two_thueMorse_ne_add`,
  `PaperLib.ThueMorse.exists_le_two_mul_two_pow_thueMorse_eq_add`,
  `PaperLib.ThueMorse.exists_le_two_mul_two_pow_thueMorse_ne_add`: binary digit-sum and dyadic
  `xor` laws.
- `PaperLib.ThueMorse.not_thueMorse_overlap`,
  `PaperLib.ThueMorse.not_isFactorOfInf_overlap_thueMorse`,
  `PaperLib.ThueMorse.not_isFactorOfInf_cube_thueMorse`,
  `PaperLib.ThueMorse.not_thueMorse_three_consec`, `PaperLib.ThueMorse.not_thueMorse_alt_five`,
  `PaperLib.ThueMorse.not_thueMorse_odd_alt_four`,
  `PaperLib.ThueMorse.not_isFactorOfInf_zero_one_zero_one_zero_thueMorse`,
  `PaperLib.ThueMorse.not_isFactorOfInf_one_zero_one_zero_one_thueMorse`: Thue's overlap-freeness
  and cube-freeness theorems, with sharpness witnesses
  `PaperLib.ThueMorse.isFactorOfInf_zero_zero_thueMorse`,
  `PaperLib.ThueMorse.isFactorOfInf_one_one_thueMorse`, and
  `PaperLib.ThueMorse.isFactorOfInf_zero_one_zero_one_thueMorse`.

## References

- Jean-Paul Allouche and Jeffrey Shallit, *Automatic Sequences: Theory, Applications,
  Generalizations*, Cambridge University Press, 2003.
- M. Lothaire, *Applied Combinatorics on Words*, Cambridge University Press, 2005.
- Axel Thue, *Über die gegenseitige Lage gleicher Teile gewisser Zeichenreihen*,
  Norske Vid. Selsk. Skr. I. Mat.-Nat. Kl. Christiana 1 (1912), 1–67.
-/

public section

namespace PaperLib.ThueMorse

open TauCeti

/-! ### Recursive prefix complementation words -/

section PrefixWords

/-- The `n`-th recursive prefix complementation word `A_n` of the Thue–Morse sequence, defined by
`A_0 = [false]` and `A_{n+1} = A_n ++ A_n.map (!·)`. -/
@[expose]
def thueMorsePrefixWord : ℕ → List Bool
  | 0 => [false]
  | n + 1 => thueMorsePrefixWord n ++ (thueMorsePrefixWord n).map (!·)

/-- Explicit recursive characterization of `thueMorsePrefixWord`. -/
theorem thueMorsePrefixWord_def (n : ℕ) :
    thueMorsePrefixWord n = match n with
      | 0 => [false]
      | m + 1 => thueMorsePrefixWord m ++ (thueMorsePrefixWord m).map (!·) := by
  cases n <;> rfl

/-- The base Thue–Morse prefix word is `[false]`. -/
@[simp, grind =]
theorem thueMorsePrefixWord_zero : thueMorsePrefixWord 0 = [false] :=
  rfl

/-- Successor recurrence `thueMorsePrefixWord (n + 1) = A_n ++ A_n.map (!·)`. -/
@[simp, grind =]
theorem thueMorsePrefixWord_succ (n : ℕ) :
    thueMorsePrefixWord (n + 1) = thueMorsePrefixWord n ++ (thueMorsePrefixWord n).map (!·) :=
  rfl

/-- For `1 ≤ n`, `thueMorsePrefixWord n` splits into `thueMorsePrefixWord (n - 1)` followed by its
bitwise complement. -/
theorem thueMorsePrefixWord_eq_append_sub_one {n : ℕ} (hn : 1 ≤ n) :
    thueMorsePrefixWord n =
      thueMorsePrefixWord (n - 1) ++ (thueMorsePrefixWord (n - 1)).map (!·) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rfl

/-- The `n`-th Thue–Morse prefix word has length `2 ^ n`. -/
@[simp, grind =]
theorem length_thueMorsePrefixWord (n : ℕ) : (thueMorsePrefixWord n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [thueMorsePrefixWord_succ, List.length_append, List.length_map, ih, pow_succ, mul_two]

/-- Every Thue–Morse prefix word `thueMorsePrefixWord n` is nonempty. -/
theorem thueMorsePrefixWord_ne_nil (n : ℕ) : thueMorsePrefixWord n ≠ [] :=
  List.ne_nil_of_length_pos (by rw [length_thueMorsePrefixWord]; positivity)

/-- The `n`-th recursive prefix complementation word coincides with
`List.infPrefix thueMorse (2 ^ n)`. -/
theorem thueMorsePrefixWord_eq_infPrefix (n : ℕ) :
    thueMorsePrefixWord n = List.infPrefix thueMorse (2 ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, List.infPrefix_one, thueMorse_zero, thueMorsePrefixWord_zero]
  | succ n ih =>
    rw [thueMorsePrefixWord_succ, ih, pow_succ, mul_two, List.infPrefix_add]
    congr 1
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    have hj' : j < 2 ^ n := by simpa using hj
    simp [thueMorse_two_pow_add hj']

/-- Indexing into `thueMorsePrefixWord n` recovers `thueMorse`. -/
@[simp, grind =]
theorem getElem_thueMorsePrefixWord (n k : ℕ) (hk : k < (thueMorsePrefixWord n).length) :
    (thueMorsePrefixWord n)[k] = thueMorse k := by
  simp only [thueMorsePrefixWord_eq_infPrefix, List.getElem_infPrefix]

/-- For `k < 2 ^ n`, optional indexing into `thueMorsePrefixWord n` yields `some (thueMorse k)`. -/
theorem getElem?_thueMorsePrefixWord_of_lt {n k : ℕ} (hk : k < 2 ^ n) :
    (thueMorsePrefixWord n)[k]? = some (thueMorse k) := by
  simp only [thueMorsePrefixWord_eq_infPrefix, List.getElem?_infPrefix, hk, ↓reduceIte]

/-- For every index `k`, `(thueMorsePrefixWord m)[k]?` is eventually equal to `some (thueMorse k)`.
-/
theorem eventually_getElem?_thueMorsePrefixWord (k : ℕ) :
    ∀ᶠ m in Filter.atTop, (thueMorsePrefixWord m)[k]? = some (thueMorse k) := by
  refine Filter.eventually_atTop.mpr ⟨k, fun m hm ↦ ?_⟩
  exact getElem?_thueMorsePrefixWord_of_lt
    (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) hm))

/-- For every length `k`, `(thueMorsePrefixWord m).take k` eventually stabilizes to
`List.infPrefix thueMorse k`. -/
theorem eventually_take_thueMorsePrefixWord_eq_infPrefix (k : ℕ) :
    ∀ᶠ m in Filter.atTop, (thueMorsePrefixWord m).take k = List.infPrefix thueMorse k := by
  refine Filter.eventually_atTop.mpr ⟨k, fun m hm ↦ ?_⟩
  have hk : k ≤ 2 ^ m :=
    Nat.le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by decide) hm)
  rw [thueMorsePrefixWord_eq_infPrefix, List.infPrefix_take, Nat.min_eq_left hk]

/-- If `m ≤ n`, then `thueMorsePrefixWord m` is a prefix of `thueMorsePrefixWord n`. -/
theorem thueMorsePrefixWord_prefix_of_le {m n : ℕ} (h : m ≤ n) :
    thueMorsePrefixWord m <+: thueMorsePrefixWord n := by
  rw [thueMorsePrefixWord_eq_infPrefix, thueMorsePrefixWord_eq_infPrefix]
  exact List.infPrefix_prefix_of_le (Nat.pow_le_pow_right (by decide) h)

/-- Every prefix complementation word `thueMorsePrefixWord n` is a factor of `thueMorse`. -/
theorem isFactorOfInf_thueMorsePrefixWord (n : ℕ) :
    List.IsFactorOfInf (thueMorsePrefixWord n) thueMorse := by
  rw [thueMorsePrefixWord_eq_infPrefix]
  exact List.isFactorOfInf_infPrefix thueMorse (2 ^ n)

/-- A finite binary word is a factor of `thueMorse` iff it is an infix of some
`thueMorsePrefixWord n`. -/
theorem isFactorOfInf_thueMorse_iff_exists_infix_prefixWord {u : List Bool} :
    List.IsFactorOfInf u thueMorse ↔ ∃ n, u <:+: thueMorsePrefixWord n := by
  rw [List.isFactorOfInf_iff_exists_infix_infPrefix]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨2 ^ n, ?_⟩⟩
  · rw [thueMorsePrefixWord_eq_infPrefix]
    exact hk.trans (List.infPrefix_prefix_of_le Nat.lt_two_pow_self.le).isInfix
  · rwa [← thueMorsePrefixWord_eq_infPrefix]

/-- Explicit expansion of `thueMorsePrefixWord 4` (the first `16` letters of Thue–Morse). -/
theorem thueMorsePrefixWord_four :
    thueMorsePrefixWord 4 =
      [false, true, true, false, true, false, false, true,
       true, false, false, true, false, true, true, false] :=
  rfl

/-- Explicit expansion of the length-`16` prefix of `thueMorse`. -/
theorem infPrefix_thueMorse_sixteen :
    List.infPrefix thueMorse 16 =
      [false, true, true, false, true, false, false, true,
       true, false, false, true, false, true, true, false] := by
  rw [show (16 : ℕ) = 2 ^ 4 by decide, ← thueMorsePrefixWord_eq_infPrefix, thueMorsePrefixWord_four]

end PrefixWords

/-! ### Binary digit-sum and dyadic `xor` arithmetic -/

section DyadicArithmetic

/-- `thueMorse n = true` iff the binary digit sum of `n` is odd. -/
theorem thueMorse_eq_true_iff (n : ℕ) : thueMorse n = true ↔ (Nat.digits 2 n).sum % 2 = 1 := by
  rw [thueMorse_def, decide_eq_true_eq]

/-- `thueMorse n = false` iff the binary digit sum of `n` is even. -/
theorem thueMorse_eq_false_iff (n : ℕ) : thueMorse n = false ↔ (Nat.digits 2 n).sum % 2 = 0 := by
  rw [thueMorse_def, decide_eq_false_iff_not]
  omega

/-- Converting `thueMorse n` to `ℕ` yields `(Nat.digits 2 n).sum % 2`. -/
theorem toNat_thueMorse (n : ℕ) : (thueMorse n).toNat = (Nat.digits 2 n).sum % 2 := by
  rw [thueMorse_def]
  rcases Nat.mod_two_eq_zero_or_one (Nat.digits 2 n).sum with h | h <;> simp [h]

/-- Two indices have the same Thue–Morse letter iff their binary digit sums are congruent modulo
`2`. -/
theorem thueMorse_eq_iff_digits_sum_modEq (n m : ℕ) :
    thueMorse n = thueMorse m ↔ (Nat.digits 2 n).sum ≡ (Nat.digits 2 m).sum [MOD 2] := by
  rw [Nat.ModEq, ← toNat_thueMorse, ← toNat_thueMorse]
  cases thueMorse n <;> cases thueMorse m <;> decide

/-- Dyadic `xor` decomposition: for `r < 2 ^ m`,
`thueMorse (2 ^ m * q + r) = xor (thueMorse q) (thueMorse r)`. -/
theorem thueMorse_two_pow_mul_add {m q r : ℕ} (hr : r < 2 ^ m) :
    thueMorse (2 ^ m * q + r) = xor (thueMorse q) (thueMorse r) := by
  induction m generalizing q r with
  | zero =>
    obtain rfl : r = 0 := by simpa using hr
    simp
  | succ m ih =>
    have hq : r / 2 < 2 ^ m := by
      rw [pow_succ] at hr
      omega
    rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
    · have hr0 : r = 2 * (r / 2) := by omega
      have hsum : 2 ^ (m + 1) * q + r = 2 * (2 ^ m * q + r / 2) := by
        rw [pow_succ', mul_assoc]
        omega
      rw [hsum, thueMorse_two_mul, ih hq]
      conv_rhs => rw [hr0, thueMorse_two_mul]
    · have hr1 : r = 2 * (r / 2) + 1 := by omega
      have hsum : 2 ^ (m + 1) * q + r = 2 * (2 ^ m * q + r / 2) + 1 := by
        rw [pow_succ', mul_assoc]
        omega
      rw [hsum, thueMorse_two_mul_add_one, ih hq]
      conv_rhs => rw [hr1, thueMorse_two_mul_add_one]
      cases thueMorse q <;> cases thueMorse (r / 2) <;> rfl

/-- Commuted dyadic `xor` decomposition: for `r < 2 ^ m`,
`thueMorse (q * 2 ^ m + r) = xor (thueMorse q) (thueMorse r)`. -/
theorem thueMorse_mul_two_pow_add {m q r : ℕ} (hr : r < 2 ^ m) :
    thueMorse (q * 2 ^ m + r) = xor (thueMorse q) (thueMorse r) := by
  rw [mul_comm, thueMorse_two_pow_mul_add hr]

/-- Adding a multiple `2 ^ i * m` preserves `thueMorse y` iff adding `m` preserves
`thueMorse (y / 2 ^ i)`. -/
theorem thueMorse_div_two_pow_add_iff (i y m : ℕ) :
    thueMorse (y + 2 ^ i * m) = thueMorse y ↔
      thueMorse (y / 2 ^ i + m) = thueMorse (y / 2 ^ i) := by
  have hr : y % 2 ^ i < 2 ^ i := Nat.mod_lt y (by positivity)
  have hdiv : 2 ^ i * (y / 2 ^ i) + y % 2 ^ i = y := Nat.div_add_mod y (2 ^ i)
  have hshift : y + 2 ^ i * m = 2 ^ i * (y / 2 ^ i + m) + y % 2 ^ i := by
    rw [mul_add]
    omega
  have hy : thueMorse y = xor (thueMorse (y / 2 ^ i)) (thueMorse (y % 2 ^ i)) := by
    conv_lhs => rw [← hdiv]
    exact thueMorse_two_pow_mul_add hr
  rw [hshift, thueMorse_two_pow_mul_add hr, hy]
  cases thueMorse (y / 2 ^ i + m) <;> cases thueMorse (y / 2 ^ i) <;>
    cases thueMorse (y % 2 ^ i) <;> decide

/-- At Mersenne numbers `2 ^ m - 1`, `thueMorse (2 ^ m - 1)` equals the parity of `m`. -/
theorem thueMorse_two_pow_sub_one (m : ℕ) : thueMorse (2 ^ m - 1) = decide (m % 2 = 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      rw [pow_succ']
      omega
    rw [h, thueMorse_two_mul_add_one, ih]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [Nat.add_mod, hm]

/-- Complementation below a power of two: for `1 ≤ r ≤ 2 ^ m`,
`thueMorse (2 ^ m - r) = xor (decide (m % 2 = 1)) (thueMorse (r - 1))`. -/
theorem thueMorse_two_pow_sub {m r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 2 ^ m) :
    thueMorse (2 ^ m - r) = xor (decide (m % 2 = 1)) (thueMorse (r - 1)) := by
  induction m generalizing r with
  | zero =>
    obtain rfl : r = 1 := by omega
    simp
  | succ m ih =>
    have hparity : decide ((m + 1) % 2 = 1) = !decide (m % 2 = 1) := by
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [Nat.add_mod, hm]
    by_cases hle : r ≤ 2 ^ m
    · have hsub : 2 ^ (m + 1) - r = 2 ^ m + (2 ^ m - r) := by
        rw [pow_succ']
        omega
      have hlt : 2 ^ m - r < 2 ^ m := by omega
      rw [hsub, thueMorse_two_pow_add hlt, ih hr hle, hparity]
      cases decide (m % 2 = 1) <;> cases thueMorse (r - 1) <;> rfl
    · have h1 : 1 ≤ r - 2 ^ m := by omega
      have h2 : r - 2 ^ m ≤ 2 ^ m := by
        rw [pow_succ'] at hr'
        omega
      have hsub : 2 ^ (m + 1) - r = 2 ^ m - (r - 2 ^ m) := by
        rw [pow_succ']
        omega
      have hlt : r - 2 ^ m - 1 < 2 ^ m := by omega
      have hr1 : r - 1 = 2 ^ m + (r - 2 ^ m - 1) := by omega
      rw [hsub, ih h1 h2, hr1, thueMorse_two_pow_add hlt, hparity]
      cases decide (m % 2 = 1) <;> cases thueMorse (r - 2 ^ m - 1) <;> rfl

/-- Subtracting the leading power of two `2 ^ i` for `2 ^ i ≤ n < 2 ^ (i + 1)` negates
`thueMorse n`. -/
theorem thueMorse_eq_not_sub_two_pow {i n : ℕ} (hlo : 2 ^ i ≤ n) (hhi : n < 2 ^ (i + 1)) :
    thueMorse n = !thueMorse (n - 2 ^ i) := by
  have hsub : n - 2 ^ i < 2 ^ i := by
    rw [pow_succ'] at hhi
    omega
  conv_lhs => rw [← Nat.add_sub_cancel' hlo]
  exact thueMorse_two_pow_add hsub

/-- Consecutive Thue–Morse values starting at an even index are distinct. -/
theorem thueMorse_ne_succ_of_even {y : ℕ} (hy : Even y) : thueMorse y ≠ thueMorse (y + 1) := by
  rcases hy with ⟨k, rfl⟩
  rw [← two_mul, thueMorse_two_mul, thueMorse_two_mul_add_one]
  cases thueMorse k <;> decide

/-- For every `k : ℕ`, `thueMorse (2 * k) ≠ thueMorse (2 * k + 1)`. -/
theorem thueMorse_two_mul_ne_succ (k : ℕ) : thueMorse (2 * k) ≠ thueMorse (2 * k + 1) :=
  thueMorse_ne_succ_of_even (even_two_mul k)

/-- For every odd shift `a`, some `p ∈ {1, 2}` satisfies `thueMorse (a + p) = thueMorse p`. -/
theorem exists_one_or_two_thueMorse_eq_add {a : ℕ} (ha : Odd a) :
    ∃ p ∈ ({1, 2} : Set ℕ), thueMorse (a + p) = thueMorse p := by
  have h2 : thueMorse 2 = true := by
    simpa only [pow_one] using thueMorse_two_pow 1
  have hne : thueMorse (a + 1) ≠ thueMorse (a + 2) :=
    thueMorse_ne_succ_of_even (ha.add_odd odd_one)
  cases h1 : thueMorse (a + 1)
  · refine ⟨2, by simp, ?_⟩
    rw [h2]
    cases h2' : thueMorse (a + 2)
    · exact False.elim (hne (h1.trans h2'.symm))
    · rfl
  · exact ⟨1, by simp, by rw [h1, thueMorse_one]⟩

/-- For every odd shift `a`, some `p ∈ {1, 2}` satisfies `thueMorse (a + p) ≠ thueMorse p`. -/
theorem exists_one_or_two_thueMorse_ne_add {a : ℕ} (ha : Odd a) :
    ∃ p ∈ ({1, 2} : Set ℕ), thueMorse (a + p) ≠ thueMorse p := by
  have h2 : thueMorse 2 = true := by
    simpa only [pow_one] using thueMorse_two_pow 1
  have hne : thueMorse (a + 1) ≠ thueMorse (a + 2) :=
    thueMorse_ne_succ_of_even (ha.add_odd odd_one)
  cases h1 : thueMorse (a + 1)
  · exact ⟨1, by simp, by rw [h1, thueMorse_one]; decide⟩
  · refine ⟨2, by simp, ?_⟩
    rw [h2]
    cases h2' : thueMorse (a + 2)
    · decide
    · exact False.elim (hne (h1.trans h2'.symm))

/-- For every odd `a` and exponent `r`, some `y ≤ 2 * 2 ^ r` satisfies
`thueMorse y = thueMorse (y + a * 2 ^ r)`. -/
theorem exists_le_two_mul_two_pow_thueMorse_eq_add {a : ℕ} (ha : Odd a) (r : ℕ) :
    ∃ y ≤ 2 * 2 ^ r, thueMorse y = thueMorse (y + a * 2 ^ r) := by
  obtain ⟨p, hp, heq⟩ := exists_one_or_two_thueMorse_eq_add ha
  have hp2 : p ≤ 2 := by
    rcases hp with rfl | rfl <;> omega
  refine ⟨p * 2 ^ r, Nat.mul_le_mul_right (2 ^ r) hp2, ?_⟩
  have hsum : p * 2 ^ r + a * 2 ^ r = 2 ^ r * (a + p) := by ring
  rw [hsum, mul_comm p (2 ^ r), thueMorse_two_pow_mul, thueMorse_two_pow_mul, heq]

/-- For every odd `a` and exponent `r`, some `y ≤ 2 * 2 ^ r` satisfies
`thueMorse y ≠ thueMorse (y + a * 2 ^ r)`. -/
theorem exists_le_two_mul_two_pow_thueMorse_ne_add {a : ℕ} (ha : Odd a) (r : ℕ) :
    ∃ y ≤ 2 * 2 ^ r, thueMorse y ≠ thueMorse (y + a * 2 ^ r) := by
  obtain ⟨p, hp, hne⟩ := exists_one_or_two_thueMorse_ne_add ha
  have hp2 : p ≤ 2 := by
    rcases hp with rfl | rfl <;> omega
  refine ⟨p * 2 ^ r, Nat.mul_le_mul_right (2 ^ r) hp2, ?_⟩
  have hsum : p * 2 ^ r + a * 2 ^ r = 2 ^ r * (a + p) := by ring
  rw [hsum, mul_comm p (2 ^ r), thueMorse_two_pow_mul, thueMorse_two_pow_mul]
  exact hne.symm

end DyadicArithmetic

/-! ### Thue's 1912 overlap-freeness and cube-freeness theorems -/

section OverlapFreeness

/-- **Thue's 1912 overlap-freeness theorem (indexed form)**: for every positive shift `m > 0` and
starting index `s`, `thueMorse` never satisfies `thueMorse (s + j) = thueMorse (s + m + j)` for all
`j ≤ m`. -/
theorem not_thueMorse_overlap {m : ℕ} (hm : 0 < m) (s : ℕ) :
    ¬ ∀ j ≤ m, thueMorse (s + j) = thueMorse (s + m + j) := by
  induction m using Nat.strong_induction_on generalizing s with
  | ind m ih =>
    intro h
    rcases Nat.even_or_odd m with ⟨m', rfl⟩ | hm_odd
    · have hm'_pos : 0 < m' := by omega
      have hm'_lt : m' < m' + m' := by omega
      rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · refine ih m' hm'_lt hm'_pos k fun j hj ↦ ?_
        have hstep := h (2 * j) (by omega)
        have hL : k + k + 2 * j = 2 * (k + j) := by omega
        have hR : k + k + (m' + m') + 2 * j = 2 * (k + m' + j) := by omega
        rw [hL, hR, thueMorse_two_mul, thueMorse_two_mul] at hstep
        exact hstep
      · refine ih m' hm'_lt hm'_pos k fun j hj ↦ ?_
        have hstep := h (2 * j) (by omega)
        have hL : 2 * k + 1 + 2 * j = 2 * (k + j) + 1 := by omega
        have hR : 2 * k + 1 + (m' + m') + 2 * j = 2 * (k + m' + j) + 1 := by omega
        rw [hL, hR, thueMorse_two_mul_add_one, thueMorse_two_mul_add_one] at hstep
        simpa using hstep
    · have hstep_not : ∀ j < m, thueMorse (s + j + 1) = !thueMorse (s + j) := by
        intro j hj
        have hne : thueMorse (s + j) ≠ thueMorse (s + j + 1) := by
          rcases Nat.even_or_odd (s + j) with hev | hodd
          · exact thueMorse_ne_succ_of_even hev
          · have hev' : Even (s + m + j) := by
              rw [show s + m + j = (s + j) + m by omega]
              exact hodd.add_odd hm_odd
            have h0 := h j (by omega)
            have h1 := h (j + 1) (by omega)
            rw [h0, show s + j + 1 = s + (j + 1) by omega, h1,
              show s + m + (j + 1) = s + m + j + 1 by omega]
            exact thueMorse_ne_succ_of_even hev'
        cases h1 : thueMorse (s + j) <;> cases h2 : thueMorse (s + j + 1) <;> simp_all
      have halt : ∀ j ≤ m,
          thueMorse (s + j) = if j % 2 = 0 then thueMorse s else !thueMorse s := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ihj =>
          intro hj
          have hlt : j < m := by omega
          rw [show s + (j + 1) = s + j + 1 by omega, hstep_not j hlt, ihj hlt.le]
          rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod <;>
            simp [Nat.add_mod, hmod]
      have hm_mod : m % 2 = 1 := Nat.odd_iff.mp hm_odd
      have hm_eq := halt m le_rfl
      simp only [hm_mod, Nat.one_ne_zero, ↓reduceIte] at hm_eq
      have h0 : thueMorse s = thueMorse (s + m) := by
        simpa using h 0 (Nat.zero_le m)
      rw [← h0] at hm_eq
      cases hts : thueMorse s <;> simp [hts] at hm_eq

/-- **Thue's 1912 overlap-freeness theorem (factor form)**: no overlap word
`a ++ b ++ a ++ b ++ a` with `a ≠ []` occurs as a factor of `thueMorse`. -/
theorem not_isFactorOfInf_overlap_thueMorse {a b : List Bool} (ha : a ≠ []) :
    ¬ List.IsFactorOfInf (a ++ b ++ a ++ b ++ a) thueMorse := by
  rintro ⟨s, hs⟩
  let u : List Bool := a ++ b
  let w : List Bool := a ++ b ++ a ++ b ++ a
  have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha
  have hu_pos : 0 < u.length := by simp only [u, List.length_append]; omega
  have hw_eq : w = u ++ (u ++ a) := by simp only [w, u, List.append_assoc]
  have hw_len : w.length = u.length + (u.length + a.length) := by
    simp only [hw_eq, List.length_append]
  have hget_hs : ∀ (k : ℕ) (hk : k < w.length), thueMorse (s + k) = w[k] := by
    intro k hk
    have hq := congrArg (fun l ↦ l[k]?) hs
    change (List.infSlice thueMorse s w.length)[k]? = w[k]? at hq
    simp only [List.getElem?_infSlice, hk, ↓reduceIte, List.getElem?_eq_getElem hk,
      Option.some.injEq] at hq
    exact hq
  refine not_thueMorse_overlap hu_pos s fun j hj ↦ ?_
  have hj_lt : j < w.length := by omega
  have hmj_lt : u.length + j < w.length := by omega
  rw [hget_hs j hj_lt, Nat.add_assoc, hget_hs (u.length + j) hmj_lt]
  have hget : ∀ (k : ℕ) (hk : k < w.length), w[k] = (u ++ (u ++ a))[k]'(by rwa [← hw_eq]) := by
    intro k hk
    simp only [hw_eq]
  rw [hget j hj_lt, hget (u.length + j) hmj_lt]
  rcases lt_or_eq_of_le hj with hj_strict | rfl
  · rw [List.getElem_append_left hj_strict,
      List.getElem_append_right (Nat.le_add_right u.length j)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_append_left hj_strict]
  · rw [List.getElem_append_right le_rfl,
      List.getElem_append_right (Nat.le_add_right u.length u.length)]
    simp only [Nat.sub_self, Nat.add_sub_cancel_left]
    rw [List.getElem_append_left hu_pos, List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, u]
    exact List.getElem_append_left ha_pos

/-- **Thue's 1912 cube-freeness theorem**: no nonempty cube `u ++ u ++ u` occurs as a factor of
`thueMorse`. -/
theorem not_isFactorOfInf_cube_thueMorse {u : List Bool} (hu : u ≠ []) :
    ¬ List.IsFactorOfInf (u ++ u ++ u) thueMorse := by
  simpa using not_isFactorOfInf_overlap_thueMorse (a := u) (b := []) hu

/-- No three consecutive letters of `thueMorse` are equal. -/
theorem not_thueMorse_three_consec (s : ℕ) :
    ¬ (thueMorse s = thueMorse (s + 1) ∧ thueMorse (s + 1) = thueMorse (s + 2)) := by
  rintro ⟨h0, h1⟩
  refine not_thueMorse_overlap one_pos s fun j hj ↦ ?_
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · simpa using h0
  · exact h1

/-- `thueMorse` never contains a length-`5` alternating block
(`t_s = t_{s+2} = t_{s+4}` and `t_{s+1} = t_{s+3}`). -/
theorem not_thueMorse_alt_five (s : ℕ) :
    ¬ (thueMorse s = thueMorse (s + 2) ∧ thueMorse (s + 1) = thueMorse (s + 3) ∧
      thueMorse (s + 2) = thueMorse (s + 4)) := by
  rintro ⟨h0, h1, h2⟩
  refine not_thueMorse_overlap two_pos s fun j hj ↦ ?_
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj' with rfl | rfl | rfl
  · simpa using h0
  · exact h1
  · exact h2

/-- Starting at an odd index `2 * k + 1`, `thueMorse` cannot alternate for three consecutive steps
(`t_{2k+1} ≠ t_{2k+2} ≠ t_{2k+3} ≠ t_{2k+4}`). -/
theorem not_thueMorse_odd_alt_four (k : ℕ) :
    ¬ (thueMorse (2 * k + 1) ≠ thueMorse (2 * k + 2) ∧
      thueMorse (2 * k + 2) ≠ thueMorse (2 * k + 3) ∧
      thueMorse (2 * k + 3) ≠ thueMorse (2 * k + 4)) := by
  rintro ⟨h1, h2, h3⟩
  have h0 : thueMorse (2 * k) ≠ thueMorse (2 * k + 1) := thueMorse_two_mul_ne_succ k
  have hbool : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by
    intro a b c hab hbc
    cases a <;> cases b <;> cases c <;> simp_all
  exact not_thueMorse_alt_five (2 * k) ⟨hbool _ _ _ h0 h1, hbool _ _ _ h1 h2, hbool _ _ _ h2 h3⟩

/-- `[false, true, false, true, false]` is not a factor of `thueMorse`. -/
theorem not_isFactorOfInf_zero_one_zero_one_zero_thueMorse :
    ¬ List.IsFactorOfInf [false, true, false, true, false] thueMorse :=
  not_isFactorOfInf_overlap_thueMorse (a := [false]) (b := [true]) (List.cons_ne_nil _ _)

/-- `[true, false, true, false, true]` is not a factor of `thueMorse`. -/
theorem not_isFactorOfInf_one_zero_one_zero_one_thueMorse :
    ¬ List.IsFactorOfInf [true, false, true, false, true] thueMorse :=
  not_isFactorOfInf_overlap_thueMorse (a := [true]) (b := [false]) (List.cons_ne_nil _ _)

/-- Sharpness witness: the square `[false, false]` occurs as a factor of `thueMorse` (at index `5`).
-/
theorem isFactorOfInf_zero_zero_thueMorse :
    List.IsFactorOfInf [false, false] thueMorse := by
  refine List.isFactorOfInf_iff_exists_infix_infPrefix.mpr ⟨16, ?_⟩
  rw [infPrefix_thueMorse_sixteen]
  exact ⟨[false, true, true, false, true],
    [true, true, false, false, true, false, true, true, false], rfl⟩

/-- Sharpness witness: the square `[true, true]` occurs as a factor of `thueMorse` (at index `1`).
-/
theorem isFactorOfInf_one_one_thueMorse :
    List.IsFactorOfInf [true, true] thueMorse := by
  refine List.isFactorOfInf_iff_exists_infix_infPrefix.mpr ⟨16, ?_⟩
  rw [infPrefix_thueMorse_sixteen]
  exact ⟨[false],
    [false, true, false, false, true, true, false, false, true, false, true, true, false], rfl⟩

/-- Sharpness witness: the length-`4` alternating square `[false, true, false, true]` occurs as a
factor of `thueMorse` (at index `10`), showing the length `5` bound in
`not_isFactorOfInf_zero_one_zero_one_zero_thueMorse` is sharp. -/
theorem isFactorOfInf_zero_one_zero_one_thueMorse :
    List.IsFactorOfInf [false, true, false, true] thueMorse := by
  refine List.isFactorOfInf_iff_exists_infix_infPrefix.mpr ⟨16, ?_⟩
  rw [infPrefix_thueMorse_sixteen]
  exact ⟨[false, true, true, false, true, false, false, true, true, false], [true, false], rfl⟩

end OverlapFreeness

end PaperLib.ThueMorse
