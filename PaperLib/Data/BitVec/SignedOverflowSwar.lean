module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.BitVec
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two's-Complement Signed Overflow, Kernighan/SWAR Bit-Tricks, and Barrett Division

This module develops fixed-width bit-vector arithmetic identities and tree-parallel algorithms
under standard Lean axioms:

1. **Two's-complement signed overflow**: Warren's sign-xor criteria for signed addition and
   subtraction overflow (`PaperLib.BitVec.twosComplement_signedOverflow_carryXor_iff` and
   `PaperLib.BitVec.twosComplement_signedSubOverflow_carryXor_iff`), bridged to
   `BitVec.saddOverflow` and `BitVec.ssubOverflow`.
2. **Population count and Kernighan lowest-bit tricks**: computable bit-vector population count
   `PaperLib.BitVec.bitVecPopcount` with complement, modular valuation, and reversal identities,
   Kernighan's lowest-set-bit clearing recurrence
   (`PaperLib.BitVec.kernighanLowestBit_clear_popcountPred_simp`), power-of-two characterization,
   and lowest-set-bit isolation (`x &&& -x`) decomposition.
3. **Tree-parallel SWAR popcount and bit-reversal**: function-to-bitvector constructor
   `PaperLib.BitVec.bitVecOfFn`, power-of-two mask hierarchy `PaperLib.BitVec.swarMask`,
   tree-parallel `PaperLib.BitVec.swarPopcount` proved equal to `bitVecPopcount` via
   non-overflowing lane sums, tree-parallel `PaperLib.BitVec.swarBitRev` proved equal to
   `BitVec.reverse`, and Warren's five 32-bit magic masks
   (`PaperLib.BitVec.warren32_swarMask_eq`).
4. **Barrett / Granlund–Montgomery unsigned division by constant**: exact division theorem
   `PaperLib.BitVec.granlundMontgomery_magicDiv_eq`, remainder identity
   `PaperLib.BitVec.granlundMontgomery_magicRem_eq`, wide-multiply `BitVec` realization
   `PaperLib.BitVec.granlundMontgomery_wideMul_eq`, and universal parameter existence
   `PaperLib.BitVec.exists_granlundMontgomery_magicParams` for every `d > 0`.

## Main definitions

- `PaperLib.BitVec.bitVecPopcount`: Hamming weight of a `w`-bit vector `x : BitVec w`.
- `PaperLib.BitVec.bitVecOfFn`: constructs `BitVec w` from a Boolean index function `Fin w → Bool`.
- `PaperLib.BitVec.swarMask`: stage-`j` tree-parallel SWAR mask on `2 ^ k` bits.
- `PaperLib.BitVec.swarPopcountStep`, `PaperLib.BitVec.swarPopcount`: single reduction stage and
  full log-depth SWAR population count on `BitVec (2 ^ k)`.
- `PaperLib.BitVec.swarBitRevStep`, `PaperLib.BitVec.swarBitRev`: single butterfly stage and
  full log-depth SWAR bit-reversal on `BitVec (2 ^ k)`.

## Main results

- `PaperLib.BitVec.twosComplement_signedOverflow_saddOverflow_iff`,
  `PaperLib.BitVec.twosComplement_signedOverflow_carryXor_iff`,
  `PaperLib.BitVec.twosComplement_toInt_add_eq_iff`: two's-complement addition wrap-around and
  Warren's sign-xor criterion.
- `PaperLib.BitVec.twosComplement_signedSubOverflow_ssubOverflow_iff`,
  `PaperLib.BitVec.twosComplement_signedSubOverflow_carryXor_iff`,
  `PaperLib.BitVec.twosComplement_toInt_sub_eq_iff`: two's-complement subtraction wrap-around and
  Warren's sign-xor criterion.
- `PaperLib.BitVec.bitVecPopcount_or_of_and_eq_zero`, `PaperLib.BitVec.bitVecPopcount_reverse`:
  disjoint-or additivity and reversal invariance for `bitVecPopcount`.
- `PaperLib.BitVec.kernighanLowestBit_clear_popcount_add_one`,
  `PaperLib.BitVec.kernighanLowestBit_clear_popcountPred_simp`,
  `PaperLib.BitVec.kernighanLowestBit_clear_eq_zero_iff_popcount_le_one`,
  `PaperLib.BitVec.isolateLowestBit_popcount_eq_one`,
  `PaperLib.BitVec.kernighan_isolateLowestBit_add_eq`: Kernighan lowest-bit clearing and isolation.
- `PaperLib.BitVec.swarPopcount_toNat_eq_bitVecPopcount`,
  `PaperLib.BitVec.swarBitRev_eq_reverse`, `PaperLib.BitVec.swarBitRev_involutive`,
  `PaperLib.BitVec.bitVecPopcount_swarBitRev`, `PaperLib.BitVec.warren32_swarMask_eq`:
  correctness of tree-parallel SWAR population count and bit-reversal.
- `PaperLib.BitVec.granlundMontgomery_magicDiv_eq`,
  `PaperLib.BitVec.granlundMontgomery_magicRem_eq`,
  `PaperLib.BitVec.granlundMontgomery_wideMul_eq`,
  `PaperLib.BitVec.exists_granlundMontgomery_magicParams`: Granlund–Montgomery / Barrett magic
  multiplication theorems and existence of magic parameters.

## References

* T. Granlund and P. L. Montgomery, *Division by invariant integers using multiplication* (1994),
  ACM SIGPLAN Notices 29(6), 61--72, doi:10.1145/178243.178249.
* D. E. Knuth, *The Art of Computer Programming, Volume 4A: Combinatorial Algorithms, Part 1*
  (2011), Addison-Wesley, Upper Saddle River, NJ, Section 7.1.3 (Bitwise Tricks and Techniques),
  ISBN 978-0-201-03804-0.
* H. S. Warren, *Hacker's Delight* (2012), Addison-Wesley, Upper Saddle River, NJ, Ch. 2, Ch. 5, Ch.
  7, Ch. 10, ISBN 978-0-321-84268-8.

## Tags

bit-vector, signed overflow, two's complement, population count, Kernighan, SWAR, bit-reversal,
Barrett division, Granlund-Montgomery
-/

public section

namespace PaperLib.BitVec

/-! ### 1. Two's-Complement Signed Addition and Subtraction Overflow -/

section TwosComplementOverflow

private lemma toInt_bitVec_zero {x : BitVec 0} : x.toInt = 0 := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hx : x.toNat = 0 := Nat.lt_one_iff.mp x.isLt
  simp [hx]

private lemma bmod_two_pow_eq_self_iff {w : ℕ} (hw : 1 ≤ w) {z : ℤ} :
    z.bmod (2 ^ w) = z ↔ -(2 ^ (w - 1) : ℤ) ≤ z ∧ z < 2 ^ (w - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hw
  have hpow_pos : (0 : ℤ) < 2 ^ k := by positivity
  have hhalf : ((2 ^ (k + 1) : ℤ) + 1) / 2 = 2 ^ k := by rw [pow_succ', two_mul]; omega
  refine ⟨fun hz ↦ hz ▸ ⟨?_, ?_⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · have := Int.le_bmod (x := z) (m := 2 ^ (k + 1)) (by positivity)
    have hdiv : ((2 ^ (k + 1) : ℕ) / 2 : ℤ) = 2 ^ k := by push_cast; omega
    simpa only [Nat.add_sub_cancel, hdiv] using this
  · simpa only [Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat, hhalf] using
      Int.bmod_lt (x := z) (m := 2 ^ (k + 1)) (by positivity)
  · rw [Int.bmod_def]
    simp only [Nat.cast_pow, Nat.cast_ofNat, hhalf, Nat.add_sub_cancel] at *
    by_cases hz0 : 0 ≤ z
    · rw [Int.emod_eq_of_lt hz0 (by omega)]
      split_ifs; omega
    · have hmod : z % (2 ^ (k + 1) : ℤ) = z + 2 ^ (k + 1) := by
        rw [← Int.add_emod_right]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod]
      split_ifs <;> omega

/-- Signed addition two's-complement wrap-around `(x + y).toInt ≠ x.toInt + y.toInt` holds if and
only if `BitVec.saddOverflow x y = true`. -/
theorem twosComplement_signedOverflow_saddOverflow_iff {w : ℕ} (x y : BitVec w) :
    (x + y).toInt ≠ x.toInt + y.toInt ↔ x.saddOverflow y = true := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [toInt_bitVec_zero, BitVec.saddOverflow]
  · rw [BitVec.toInt_add, ne_eq, bmod_two_pow_eq_self_iff hw]
    simp only [BitVec.saddOverflow, Bool.or_eq_true, decide_eq_true_eq]
    omega

/-- **Warren's signed addition overflow criterion**: `(x + y).toInt ≠ x.toInt + y.toInt` holds if
and only if `((x ^^^ (x + y)) &&& (y ^^^ (x + y))).msb = true`. -/
theorem twosComplement_signedOverflow_carryXor_iff {w : ℕ} (x y : BitVec w) :
    (x + y).toInt ≠ x.toInt + y.toInt ↔
      ((x ^^^ (x + y)) &&& (y ^^^ (x + y))).msb = true := by
  rw [twosComplement_signedOverflow_saddOverflow_iff, BitVec.saddOverflow_eq,
    BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]
  cases x.msb <;> cases y.msb <;> cases (x + y).msb <;> rfl

/-- Exact signed addition `(x + y).toInt = x.toInt + y.toInt` holds if and only if
`BitVec.saddOverflow x y = false`. -/
theorem twosComplement_toInt_add_eq_iff {w : ℕ} (x y : BitVec w) :
    (x + y).toInt = x.toInt + y.toInt ↔ x.saddOverflow y = false := by
  rw [← not_iff_not, Bool.not_eq_false]
  exact twosComplement_signedOverflow_saddOverflow_iff x y

/-- Signed subtraction two's-complement wrap-around `(x - y).toInt ≠ x.toInt - y.toInt` holds if
and only if `BitVec.ssubOverflow x y = true`. -/
theorem twosComplement_signedSubOverflow_ssubOverflow_iff {w : ℕ} (x y : BitVec w) :
    (x - y).toInt ≠ x.toInt - y.toInt ↔ x.ssubOverflow y = true := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [toInt_bitVec_zero, BitVec.ssubOverflow]
  · rw [BitVec.toInt_sub, ne_eq, bmod_two_pow_eq_self_iff hw]
    simp only [BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq]
    omega

/-- **Warren's signed subtraction overflow criterion**: `(x - y).toInt ≠ x.toInt - y.toInt` holds
if and only if `((x ^^^ y) &&& (x ^^^ (x - y))).msb = true`. -/
theorem twosComplement_signedSubOverflow_carryXor_iff {w : ℕ} (x y : BitVec w) :
    (x - y).toInt ≠ x.toInt - y.toInt ↔
      ((x ^^^ y) &&& (x ^^^ (x - y))).msb = true := by
  rw [twosComplement_signedSubOverflow_ssubOverflow_iff, BitVec.ssubOverflow_eq,
    BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]
  cases x.msb <;> cases y.msb <;> cases (x - y).msb <;> rfl

/-- Exact signed subtraction `(x - y).toInt = x.toInt - y.toInt` holds if and only if
`BitVec.ssubOverflow x y = false`. -/
theorem twosComplement_toInt_sub_eq_iff {w : ℕ} (x y : BitVec w) :
    (x - y).toInt = x.toInt - y.toInt ↔ x.ssubOverflow y = false := by
  rw [← not_iff_not, Bool.not_eq_false]
  exact twosComplement_signedSubOverflow_ssubOverflow_iff x y

-- Sanity checks: 4-bit positive/negative overflow and non-overflow examples.
example :
    (7#4 + 1#4).toInt ≠ (7#4).toInt + (1#4).toInt ∧
      ((7#4 ^^^ (7#4 + 1#4)) &&& (1#4 ^^^ (7#4 + 1#4))).msb = true :=
  have h : ((7#4 ^^^ (7#4 + 1#4)) &&& (1#4 ^^^ (7#4 + 1#4))).msb = true := by decide
  ⟨(twosComplement_signedOverflow_carryXor_iff 7#4 1#4).mpr h, h⟩

example :
    ((-8#4) + (-1#4)).toInt ≠ (-8#4).toInt + (-1#4).toInt ∧
      (((-8#4) ^^^ ((-8#4) + (-1#4))) &&& ((-1#4) ^^^ ((-8#4) + (-1#4)))).msb = true :=
  have h : (((-8#4) ^^^ ((-8#4) + (-1#4))) &&& ((-1#4) ^^^ ((-8#4) + (-1#4)))).msb = true := by
    decide
  ⟨(twosComplement_signedOverflow_carryXor_iff (-8#4) (-1#4)).mpr h, h⟩

example :
    (3#4 + 4#4).toInt = (3#4).toInt + (4#4).toInt ∧
      ((3#4 ^^^ (3#4 + 4#4)) &&& (4#4 ^^^ (3#4 + 4#4))).msb = false :=
  have h : ((3#4 ^^^ (3#4 + 4#4)) &&& (4#4 ^^^ (3#4 + 4#4))).msb = false := by decide
  ⟨not_not.mp fun hne ↦ by
    simpa [h] using (twosComplement_signedOverflow_carryXor_iff 3#4 4#4).mp hne, h⟩

example :
    (7#4 - (-1#4)).toInt ≠ (7#4).toInt - (-1#4).toInt ∧
      ((7#4 ^^^ (-1#4)) &&& (7#4 ^^^ (7#4 - (-1#4)))).msb = true :=
  have h : ((7#4 ^^^ (-1#4)) &&& (7#4 ^^^ (7#4 - (-1#4)))).msb = true := by decide
  ⟨(twosComplement_signedSubOverflow_carryXor_iff 7#4 (-1#4)).mpr h, h⟩

example :
    ((-8#4) - 1#4).toInt ≠ (-8#4).toInt - (1#4).toInt ∧
      (((-8#4) ^^^ 1#4) &&& ((-8#4) ^^^ ((-8#4) - 1#4))).msb = true :=
  have h : (((-8#4) ^^^ 1#4) &&& ((-8#4) ^^^ ((-8#4) - 1#4))).msb = true := by decide
  ⟨(twosComplement_signedSubOverflow_carryXor_iff (-8#4) 1#4).mpr h, h⟩

end TwosComplementOverflow

/-! ### 2. Population Count, Kernighan Lowest-Bit Clearing, and Lowest-Bit Isolation -/

section KernighanPopcount

/-- Population count (Hamming weight) of a bit-vector `x : BitVec w`, counting the set bits
among indices `0, ..., w - 1`. -/
@[expose] def bitVecPopcount {w : ℕ} (x : BitVec w) : ℕ :=
  (List.finRange w).countP fun i ↦ x.getLsbD i.1

private lemma list_countP_eq_sum {α : Type*} (p : α → Bool) (l : List α) :
    l.countP p = (l.map fun a ↦ if p a then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
    cases p a <;> simp [Nat.add_comm]

/-- Sum-of-indicators characterization of `bitVecPopcount`. -/
theorem bitVecPopcount_eq_sum {w : ℕ} (x : BitVec w) :
    bitVecPopcount x = ∑ i : Fin w, if x.getLsbD i.1 then 1 else 0 := by
  rw [bitVecPopcount, list_countP_eq_sum, Fin.sum_univ_def]

/-- The population count of the zero bit-vector `0#w` is `0`. -/
@[simp]
theorem bitVecPopcount_zero (w : ℕ) : bitVecPopcount (0#w) = 0 := by
  simp [bitVecPopcount_eq_sum]

/-- The population count of `BitVec.allOnes w` is `w`. -/
@[simp]
theorem bitVecPopcount_allOnes (w : ℕ) : bitVecPopcount (BitVec.allOnes w) = w := by
  simp [bitVecPopcount_eq_sum]

/-- Every `w`-bit vector has population count at most `w`. -/
theorem bitVecPopcount_le {w : ℕ} (x : BitVec w) : bitVecPopcount x ≤ w := by
  rw [bitVecPopcount_eq_sum]
  exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by split_ifs <;> omega).trans_eq (by simp)

/-- A bit-vector has population count `0` if and only if it equals `0#w`. -/
@[simp]
theorem bitVecPopcount_eq_zero_iff {w : ℕ} {x : BitVec w} :
    bitVecPopcount x = 0 ↔ x = 0#w := by
  rw [bitVecPopcount_eq_sum, Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_, fun h i _ ↦ by subst h; simp⟩
  have h0 := h ⟨i, hi⟩ (Finset.mem_univ _)
  by_cases hb : x.getLsbD i = true
  · simp [hb] at h0
  · exact (Bool.eq_false_iff.mpr hb).trans BitVec.getLsbD_zero.symm

/-- A bit-vector has positive population count if and only if it is nonzero. -/
theorem bitVecPopcount_pos_iff {w : ℕ} {x : BitVec w} :
    0 < bitVecPopcount x ↔ x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, bitVecPopcount_eq_zero_iff, show (0#w : BitVec w) = 0 from rfl]

/-- Casting the width of a bit-vector preserves `bitVecPopcount`. -/
@[simp]
theorem bitVecPopcount_cast {w v : ℕ} (h : w = v) (x : BitVec w) :
    bitVecPopcount (x.cast h) = bitVecPopcount x := by
  subst h; rfl

/-- Additivity of `bitVecPopcount` over bitwise disjunction of disjoint bit-vectors. -/
theorem bitVecPopcount_or_of_and_eq_zero {w : ℕ} {x y : BitVec w} (h : x &&& y = 0) :
    bitVecPopcount (x ||| y) = bitVecPopcount x + bitVecPopcount y := by
  simp only [bitVecPopcount_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi0 := congrArg (fun z : BitVec w ↦ z.getLsbD i.1) h
  simp only [BitVec.getLsbD_and] at hi0
  rw [BitVec.getLsbD_or]
  cases hx : x.getLsbD i.1 <;> cases hy : y.getLsbD i.1 <;> simp_all

/-- Bitwise reversal preserves `bitVecPopcount`. -/
@[simp]
theorem bitVecPopcount_reverse {w : ℕ} (x : BitVec w) :
    bitVecPopcount x.reverse = bitVecPopcount x := by
  rw [bitVecPopcount_eq_sum, bitVecPopcount_eq_sum]
  refine Finset.sum_bij (fun i _ ↦ ⟨w - 1 - i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun b _ ↦ ⟨⟨w - 1 - b.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    fun i _ ↦ by
      rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
      simp [show w - 1 - i.1 < w by omega]

private lemma exists_lowestSetBit {w : ℕ} {x : BitVec w} (hx : x ≠ 0) :
    ∃ p < w, x.getLsbD p = true ∧ ∀ j < p, x.getLsbD j = false := by
  classical
  have hex : ∃ i : ℕ, i < w ∧ x.getLsbD i = true := by
    by_contra h
    push Not at h
    exact hx <| BitVec.eq_of_getLsbD_eq fun i hi ↦
      (Bool.eq_false_iff.mpr (h i hi)).trans BitVec.getLsbD_zero.symm
  let p := Nat.find hex
  have hp : p < w ∧ x.getLsbD p = true := Nat.find_spec hex
  refine ⟨p, hp.1, hp.2, fun j hj ↦ Bool.eq_false_iff.mpr fun hxj ↦
    Nat.find_min hex hj ⟨hj.trans hp.1, hxj⟩⟩

private lemma getLsbD_neg_at {w : ℕ} {x : BitVec w} {p i : ℕ}
    (hp : p < w) (hxp : x.getLsbD p = true) (hmin : ∀ j < p, x.getLsbD j = false)
    (hi : i < w) :
    (-x).getLsbD i = if i ≤ p then decide (i = p) else !x.getLsbD i := by
  rw [BitVec.getLsbD_neg, decide_eq_true hi, Bool.true_and]
  rcases lt_trichotomy i p with hlt | heq | hgt
  · simp [hlt.le, Nat.ne_of_lt hlt, hmin i hlt,
      show ¬ ∃ j < i, x.getLsbD j = true from fun ⟨j, hj, hxj⟩ ↦ by
        have := hmin j (hj.trans hlt); simp_all]
  · subst heq
    simp [hxp, show ¬ ∃ j < i, x.getLsbD j = true from fun ⟨j, hj, hxj⟩ ↦ by
      have := hmin j hj; simp_all]
  · simp [Nat.not_le.mpr hgt, show ∃ j < i, x.getLsbD j = true from ⟨p, hgt, hxp⟩]

private lemma getLsbD_kernighan_clear_at {w : ℕ} {x : BitVec w} {p i : ℕ}
    (hp : p < w) (hxp : x.getLsbD p = true) (hmin : ∀ j < p, x.getLsbD j = false)
    (hi : i < w) :
    (x &&& (x - 1)).getLsbD i = (x.getLsbD i && decide (i ≠ p)) := by
  rw [show x - 1 = ~~~(-x) from (BitVec.not_neg x).symm, BitVec.getLsbD_and, BitVec.getLsbD_not,
    getLsbD_neg_at hp hxp hmin hi]
  split_ifs with hle
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · simp [hxp]
    · simp [hmin i hlt, Nat.ne_of_lt hlt]
  · cases x.getLsbD i <;> simp [show i ≠ p from fun h ↦ hle h.le, hi]

private lemma getLsbD_isolate_lowest_at {w : ℕ} {x : BitVec w} {p i : ℕ}
    (hp : p < w) (hxp : x.getLsbD p = true) (hmin : ∀ j < p, x.getLsbD j = false)
    (hi : i < w) :
    (x &&& -x).getLsbD i = decide (i = p) := by
  rw [BitVec.getLsbD_and, getLsbD_neg_at hp hxp hmin hi]
  split_ifs with hle
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · simp [hxp]
    · simp [hmin i hlt, Nat.ne_of_lt hlt]
  · cases x.getLsbD i <;> simp <;> omega

/-- Isolating the lowest set bit `x &&& -x` of a nonzero bit-vector gives population count `1`. -/
theorem isolateLowestBit_popcount_eq_one {w : ℕ} {x : BitVec w} (hx : x ≠ 0) :
    bitVecPopcount (x &&& -x) = 1 := by
  rcases exists_lowestSetBit hx with ⟨p, hp, hxp, hmin⟩
  let pFin : Fin w := ⟨p, hp⟩
  rw [bitVecPopcount_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pFin)]
  have hp_bit : (x &&& -x).getLsbD p = true := by
    rw [getLsbD_isolate_lowest_at hp hxp hmin hp]; simp
  have hrest : ∑ i ∈ Finset.univ.erase pFin, (if (x &&& -x).getLsbD i.1 then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [getLsbD_isolate_lowest_at hp hxp hmin i.2]
      simp [show i.1 ≠ p from fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)]
  simp only [pFin, hp_bit, ↓reduceIte, hrest, add_zero]

/-- The cleared upper bits `x &&& (x - 1)` and isolated lowest bit `x &&& -x` are bitwise
disjoint. -/
theorem kernighan_isolateLowestBit_disjoint {w : ℕ} (x : BitVec w) :
    (x &&& (x - 1)) &&& (x &&& -x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rcases exists_lowestSetBit hx with ⟨p, hp, hxp, hmin⟩
    refine BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_
    rw [BitVec.getLsbD_and, getLsbD_kernighan_clear_at hp hxp hmin hi,
      getLsbD_isolate_lowest_at hp hxp hmin hi]
    by_cases hip : i = p <;> simp [hip]

/-- Disjoining the cleared upper bits `x &&& (x - 1)` and isolated lowest bit `x &&& -x` recovers
`x`. -/
theorem kernighan_isolateLowestBit_or_eq {w : ℕ} (x : BitVec w) :
    (x &&& (x - 1)) ||| (x &&& -x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rcases exists_lowestSetBit hx with ⟨p, hp, hxp, hmin⟩
    refine BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_
    rw [BitVec.getLsbD_or, getLsbD_kernighan_clear_at hp hxp hmin hi,
      getLsbD_isolate_lowest_at hp hxp hmin hi]
    by_cases hip : i = p
    · subst hip; simp [hxp]
    · simp [hip]

/-- Summing `x &&& (x - 1)` and `x &&& -x` recovers `x`. -/
theorem kernighan_isolateLowestBit_add_eq {w : ℕ} (x : BitVec w) :
    (x &&& (x - 1)) + (x &&& -x) = x := by
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ (kernighan_isolateLowestBit_disjoint x),
    kernighan_isolateLowestBit_or_eq]

/-- For a nonzero bit-vector `x`, clearing the lowest set bit via `x &&& (x - 1)` reduces the
population count by `1` (addition form). -/
theorem kernighanLowestBit_clear_popcount_add_one {w : ℕ} {x : BitVec w} (hx : x ≠ 0) :
    bitVecPopcount (x &&& (x - 1)) + 1 = bitVecPopcount x := by
  have hsum := bitVecPopcount_or_of_and_eq_zero (kernighan_isolateLowestBit_disjoint x)
  rw [kernighan_isolateLowestBit_or_eq, isolateLowestBit_popcount_eq_one hx] at hsum
  exact hsum.symm

/-- **Kernighan lowest-bit clearing**: for any nonzero bit-vector `x : BitVec w`,
`bitVecPopcount (x &&& (x - 1#w)) = bitVecPopcount x - 1`. -/
@[simp]
theorem kernighanLowestBit_clear_popcountPred_simp {w : ℕ} {x : BitVec w} (hx : x ≠ 0#w) :
    bitVecPopcount (x &&& (x - 1#w)) = bitVecPopcount x - 1 := by
  have h := kernighanLowestBit_clear_popcount_add_one (show x ≠ 0 from hx)
  rw [show (1#w : BitVec w) = 1 from rfl]; omega

/-- A bit-vector satisfies `x &&& (x - 1) = 0` if and only if it has at most one set bit
(i.e. `x = 0` or `x` is a power of two). -/
theorem kernighanLowestBit_clear_eq_zero_iff_popcount_le_one {w : ℕ} (x : BitVec w) :
    x &&& (x - 1) = 0 ↔ bitVecPopcount x ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have := bitVecPopcount_pos_iff.mpr hx
    rw [show (0 : BitVec w) = 0#w from rfl, ← bitVecPopcount_eq_zero_iff,
      show (1 : BitVec w) = 1#w from rfl, kernighanLowestBit_clear_popcountPred_simp hx]
    omega

end KernighanPopcount

/-! ### 3. Tree-Parallel SWAR Popcount and Bit-Reversal -/

section SWARPopcountAndBitRev

/-- Construct a `w`-bit vector from a Boolean function `f : Fin w → Bool` indexed from LSB (`0`)
to MSB (`w - 1`). -/
@[expose] def bitVecOfFn {w : ℕ} (f : Fin w → Bool) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

/-- Least-significant-first bit lookup on `bitVecOfFn`. -/
@[simp]
theorem getLsbD_bitVecOfFn {w : ℕ} (f : Fin w → Bool) (i : ℕ) :
    (bitVecOfFn f).getLsbD i = if hi : i < w then f ⟨i, hi⟩ else false := by
  rw [bitVecOfFn, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

/-- Most-significant-first bit lookup on `bitVecOfFn`. -/
theorem getMsbD_bitVecOfFn {w : ℕ} (f : Fin w → Bool) (i : ℕ) :
    (bitVecOfFn f).getMsbD i = if hi : i < w then f ⟨w - 1 - i, by omega⟩ else false := by
  rw [BitVec.getMsbD_eq_getLsbD, getLsbD_bitVecOfFn]
  by_cases hi : i < w
  · have hlt : w - 1 - i < w := by omega
    simp [hi, hlt]
  · simp [hi]

/-- Constructing a bit-vector from the constant `false` function yields `0#w`. -/
@[simp]
theorem bitVecOfFn_const_false (w : ℕ) : bitVecOfFn (fun _ : Fin w ↦ false) = 0#w :=
  BitVec.eq_of_getLsbD_eq fun i hi ↦ by
    rw [getLsbD_bitVecOfFn, dite_eq_left hi, BitVec.getLsbD_zero]

/-- Constructing a bit-vector from the constant `true` function yields `BitVec.allOnes w`. -/
@[simp]
theorem bitVecOfFn_const_true (w : ℕ) : bitVecOfFn (fun _ : Fin w ↦ true) = BitVec.allOnes w :=
  BitVec.eq_of_getLsbD_eq fun i hi ↦ by
    rw [getLsbD_bitVecOfFn, dite_eq_left hi, BitVec.getLsbD_allOnes, decide_eq_true hi]

/-- `bitVecOfFn` is injective on `Fin w → Bool`. -/
theorem bitVecOfFn_injective {w : ℕ} : Function.Injective (bitVecOfFn (w := w)) := by
  intro f g hfg
  ext i
  have h := congrArg (fun x : BitVec w ↦ x.getLsbD i.1) hfg
  simpa only [getLsbD_bitVecOfFn, dite_eq_left i.2] using h

/-- Tree-parallel SWAR mask at stage `j` on `2 ^ k` bits: bit `i` is set iff `(i / 2 ^ j) % 2 = 0`.
For `k = 5`, `j = 0, 1, 2, 3, 4` recovers `0x55555555`, `0x33333333`, `0x0F0F0F0F`,
`0x00FF00FF`, and `0x0000FFFF`. -/
@[expose] def swarMask (k j : ℕ) : BitVec (2 ^ k) :=
  bitVecOfFn fun i : Fin (2 ^ k) ↦ (i.1 / 2 ^ j) % 2 == 0

/-- Bitwise characterization of `swarMask k j`. -/
@[simp]
theorem getLsbD_swarMask (k j i : ℕ) :
    (swarMask k j).getLsbD i = (decide (i < 2 ^ k) && ((i / 2 ^ j) % 2 == 0)) := by
  rw [swarMask, getLsbD_bitVecOfFn]
  split_ifs with hi <;> simp [hi]

/-- When `k ≤ j`, every bit index `i < 2 ^ k` satisfies `i / 2 ^ j = 0`, so `swarMask k j` is
all-ones. -/
theorem swarMask_eq_allOnes_of_le {k j : ℕ} (hkj : k ≤ j) :
    swarMask k j = BitVec.allOnes (2 ^ k) := by
  refine BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_
  have hlt : i < 2 ^ j := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) hkj)
  simp [hi, Nat.div_eq_of_lt hlt]

/-- Single tree-parallel SWAR popcount reduction step at level `j` on `2 ^ k` bits. -/
@[expose] def swarPopcountStep (k j : ℕ) (x : BitVec (2 ^ k)) : BitVec (2 ^ k) :=
  (x &&& swarMask k j) + ((x >>> (2 ^ j)) &&& swarMask k j)

/-- A single SWAR popcount reduction step fixes `0#(2 ^ k)`. -/
@[simp]
theorem swarPopcountStep_zero (k j : ℕ) : swarPopcountStep k j 0#(2 ^ k) = 0#(2 ^ k) := by
  simp [swarPopcountStep]

/-- Tree-parallel SWAR popcount folding `swarPopcountStep` across stages `j = 0, ..., k - 1`. -/
@[expose] def swarPopcount (k : ℕ) (x : BitVec (2 ^ k)) : BitVec (2 ^ k) :=
  (List.range k).foldl (fun acc j ↦ swarPopcountStep k j acc) x

/-- At width `2 ^ 0 = 1`, `swarPopcount 0` is the identity. -/
@[simp]
theorem swarPopcount_zero_width (x : BitVec (2 ^ 0)) : swarPopcount 0 x = x :=
  rfl

/-- Tree-parallel SWAR popcount maps `0#(2 ^ k)` to `0#(2 ^ k)`. -/
@[simp]
theorem swarPopcount_zero (k : ℕ) : swarPopcount k 0#(2 ^ k) = 0#(2 ^ k) := by
  have hfold (l : List ℕ) :
      l.foldl (fun acc j ↦ swarPopcountStep k j acc) 0#(2 ^ k) = 0#(2 ^ k) := by
    induction l with
    | nil => rfl
    | cons j l ih => rw [List.foldl_cons, swarPopcountStep_zero, ih]
  exact hfold (List.range k)

private lemma bitVec_toNat_eq_sum {w : ℕ} (x : BitVec w) :
    x.toNat = ∑ i ∈ Finset.range w, if x.getLsbD i then 2 ^ i else 0 := by
  induction w with
  | zero => simp [Nat.lt_one_iff.mp x.isLt]
  | succ w ih =>
    have hdiv_lt : x.toNat / 2 ^ w < 2 := Nat.div_lt_of_lt_mul (x.isLt.trans_eq (pow_succ _ _))
    have htb : x.toNat.testBit w = decide ((x.toNat / 2 ^ w) % 2 = 1) := by
      rw [← Nat.testBit_zero, Nat.testBit_div_two_pow, Nat.zero_add]
    have hdiv_eq : x.toNat / 2 ^ w = if x.getLsbD w then 1 else 0 := by
      rw [← BitVec.testBit_toNat x (i := w), htb]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hdiv_lt with h0 | h1 <;>
        [simp [Nat.lt_one_iff.mp h0]; simp [h1]]
    have hsum : ∑ i ∈ Finset.range w, (if (x.setWidth w).getLsbD i then 2 ^ i else 0) =
        ∑ i ∈ Finset.range w, (if x.getLsbD i then 2 ^ i else 0) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [BitVec.getLsbD_setWidth]; simp [Finset.mem_range.mp hi]
    rw [Finset.sum_range_succ, ← hsum, ← ih (x.setWidth w), BitVec.toNat_setWidth w x]
    conv_lhs => rw [← Nat.mod_add_div x.toNat (2 ^ w)]
    rw [hdiv_eq]; split_ifs <;> ring

private def swarLaneVal {W : ℕ} (acc : BitVec W) (w m : ℕ) : ℕ :=
  ∑ t ∈ Finset.range w, if acc.getLsbD (m * w + t) then 2 ^ t else 0

private lemma swarLaneVal_lt {W : ℕ} (acc : BitVec W) (w m : ℕ) :
    swarLaneVal acc w m < 2 ^ w := by
  have hgeom (u : ℕ) : (∑ t ∈ Finset.range u, 2 ^ t) + 1 = 2 ^ u := by
    induction u with
    | zero => simp
    | succ u ih => rw [Finset.sum_range_succ, pow_succ']; omega
  have hle : swarLaneVal acc w m ≤ ∑ t ∈ Finset.range w, 2 ^ t :=
    Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp
  have := hgeom w; omega

private lemma sum_range_mul_split (M w : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (M * w), f i =
      ∑ m ∈ Finset.range M, ∑ t ∈ Finset.range w, f (m * w + t) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma bitVec_toNat_eq_sum_swarLaneVal {W M w : ℕ} (hW : W = M * w) (acc : BitVec W) :
    acc.toNat = ∑ m ∈ Finset.range M, swarLaneVal acc w m * (2 ^ w) ^ m := by
  subst hW; rw [bitVec_toNat_eq_sum, sum_range_mul_split]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [swarLaneVal, Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp [show 2 ^ (m * w + t) = 2 ^ t * (2 ^ w) ^ m by
    rw [pow_add, Nat.mul_comm m w, pow_mul, Nat.mul_comm]]

private lemma sum_mul_pow_lt {M B : ℕ} (c : ℕ → ℕ) (hc : ∀ m < M, c m < B) :
    ∑ m ∈ Finset.range M, c m * B ^ m < B ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hM := ih fun m hm ↦ hc m (Nat.lt_succ_of_lt hm)
    have hcM : c M + 1 ≤ B := hc M (Nat.lt_succ_self M)
    have h1 : ∑ m ∈ Finset.range M, c m * B ^ m + c M * B ^ M < (c M + 1) * B ^ M := by nlinarith
    exact lt_of_lt_of_le h1 (by rw [Nat.mul_comm (B ^ M) B]; exact Nat.mul_le_mul_right _ hcM)

private lemma sum_mul_pow_inj {M B : ℕ} (c d : ℕ → ℕ)
    (hc : ∀ m < M, c m < B) (hd : ∀ m < M, d m < B)
    (heq : ∑ m ∈ Finset.range M, c m * B ^ m = ∑ m ∈ Finset.range M, d m * B ^ m) :
    ∀ m < M, c m = d m := by
  induction M generalizing c d with
  | zero => intro m hm; omega
  | succ M ih =>
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hc 0 (Nat.zero_lt_succ M))
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at heq
    have hsplit (f : ℕ → ℕ) : ∑ x ∈ Finset.range M, f (x + 1) * B ^ (x + 1) =
        B * ∑ x ∈ Finset.range M, f (x + 1) * B ^ x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [pow_succ']; ring
    rw [hsplit c, hsplit d, pow_zero, mul_one, mul_one] at heq
    have hmod : c 0 = d 0 := by
      simpa [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (hc 0 (Nat.zero_lt_succ M)),
        Nat.mod_eq_of_lt (hd 0 (Nat.zero_lt_succ M))] using congrArg (· % B) heq
    have hih := ih (fun x ↦ c (x + 1)) (fun x ↦ d (x + 1)) (fun x hx ↦ hc (x + 1)
        (Nat.succ_lt_succ hx)) (fun x hx ↦ hd (x + 1) (Nat.succ_lt_succ hx))
      (Nat.eq_of_mul_eq_mul_left hB (Nat.add_right_cancel (hmod ▸ heq)))
    rintro (_ | m) hm; exacts [hmod, hih m (Nat.lt_of_succ_lt_succ hm)]

private lemma swarLaneVal_mask_half {k j : ℕ} (hj : j + 1 ≤ k)
    (acc : BitVec (2 ^ k)) {m s b : ℕ} (hm : m < 2 ^ (k - (j + 1))) (hs : s = b * 2 ^ j) :
    swarLaneVal ((acc >>> s) &&& swarMask k j) (2 ^ (j + 1)) m =
      swarLaneVal acc (2 ^ j) (2 * m + b) := by
  have hk_split : 2 ^ k = 2 ^ (k - (j + 1)) * 2 ^ (j + 1) := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have hdiv (q t : ℕ) (ht : t < 2 ^ j) : (t + q * 2 ^ j) / 2 ^ j = q := by
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ht, zero_add]
  rw [swarLaneVal, pow_succ', two_mul, Finset.sum_range_add, swarLaneVal]
  -- Step 1: The lower half of each `(j + 1)`-lane passes the mask and selects sub-lane `2 * m + b`.
  have hlo : ∑ t ∈ Finset.range (2 ^ j), (if ((acc >>> s) &&& swarMask k j).getLsbD
      (m * (2 ^ j + 2 ^ j) + t) then 2 ^ t else 0) = ∑ t ∈ Finset.range (2 ^ j),
      if acc.getLsbD ((2 * m + b) * 2 ^ j + t) then 2 ^ t else 0 :=
    Finset.sum_congr rfl fun t ht ↦ by
      have ht' := Finset.mem_range.mp ht
      have hlt_pow : m * (2 ^ j + 2 ^ j) + t < 2 ^ k := by
        have : (m + 1) * (2 ^ j + 2 ^ j) ≤ 2 ^ (k - (j + 1)) * 2 ^ (j + 1) := by
          rw [← two_mul, ← pow_succ']; exact Nat.mul_le_mul_right _ hm
        nlinarith
      have hq : (m * (2 ^ j + 2 ^ j) + t) / 2 ^ j = 2 * m := by
        rw [show m * (2 ^ j + 2 ^ j) + t = t + (2 * m) * 2 ^ j by ring]
        exact hdiv (2 * m) t ht'
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, getLsbD_swarMask, decide_eq_true hlt_pow,
        hq, show s + (m * (2 ^ j + 2 ^ j) + t) = (2 * m + b) * 2 ^ j + t by rw [hs]; ring]
      simp
  -- Step 2: The upper half of each `(j + 1)`-lane is cleared by `swarMask k j`.
  have hhi : ∑ t ∈ Finset.range (2 ^ j), (if ((acc >>> s) &&& swarMask k j).getLsbD
      (m * (2 ^ j + 2 ^ j) + (2 ^ j + t)) then 2 ^ (2 ^ j + t) else 0) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      have hq : (m * (2 ^ j + 2 ^ j) + (2 ^ j + t)) / 2 ^ j = 2 * m + 1 := by
        rw [show m * (2 ^ j + 2 ^ j) + (2 ^ j + t) = t + (2 * m + 1) * 2 ^ j by ring]
        exact hdiv (2 * m + 1) t (Finset.mem_range.mp ht)
      rw [BitVec.getLsbD_and, getLsbD_swarMask]; simp [hq]
  rw [hlo, hhi, add_zero]

private def swarPopcountIter (k j : ℕ) (x : BitVec (2 ^ k)) : BitVec (2 ^ k) :=
  (List.range j).foldl (fun acc t ↦ swarPopcountStep k t acc) x

private lemma swarPopcountIter_spec (k j : ℕ) (hj : j ≤ k) (x : BitVec (2 ^ k)) :
    ∀ m < 2 ^ (k - j), swarLaneVal (swarPopcountIter k j x) (2 ^ j) m =
        ∑ t ∈ Finset.range (2 ^ j), if x.getLsbD (m * 2 ^ j + t) then 1 else 0 := by
  induction j with
  | zero =>
    intro m _
    simp only [swarPopcountIter, List.range_zero, List.foldl_nil, swarLaneVal, pow_zero,
      mul_one, Finset.sum_range_one, add_zero]
  | succ j ih =>
    have ihj := ih (Nat.le_of_succ_le hj)
    set acc := swarPopcountIter k j x
    set a := acc &&& swarMask k j
    set b := (acc >>> (2 ^ j)) &&& swarMask k j
    set M' := 2 ^ (k - (j + 1))
    set w' := 2 ^ (j + 1)
    have hk_split : 2 ^ k = M' * w' := by dsimp [M', w']; rw [← pow_add, Nat.sub_add_cancel hj]
    -- Step 1: Express each `(j + 1)`-stage lane sum as the sum of its two `j`-stage sub-lanes.
    have hlane (m : ℕ) (hm : m < M') : swarLaneVal a w' m + swarLaneVal b w' m =
        ∑ t ∈ Finset.range w', if x.getLsbD (m * w' + t) then 1 else 0 := by
      have h2mb (d : ℕ) (hd : d < 2) : 2 * m + d < 2 ^ (k - j) := by
        rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ']; omega
      have he := swarLaneVal_mask_half hj acc hm (s := 0) (b := 0) (by simp)
      have ho := swarLaneVal_mask_half hj acc hm (s := 2 ^ j) (b := 1) (by simp)
      simp only [BitVec.ushiftRight_zero, Nat.add_zero] at he
      rw [he, ho, ihj (2 * m) (h2mb 0 (by decide)), ihj (2 * m + 1) (h2mb 1 (by decide))]
      conv_rhs => simp only [w', pow_succ', two_mul]; rw [Finset.sum_range_add]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ ↦ by
          rw [show 2 * m * 2 ^ j + t = m * (2 ^ j + 2 ^ j) + t by ring])
        (Finset.sum_congr rfl fun t _ ↦ by
          rw [show (2 * m + 1) * 2 ^ j + t = m * (2 ^ j + 2 ^ j) + (2 ^ j + t) by ring])
    have hsum_bound (m : ℕ) (hm : m < M') : swarLaneVal a w' m + swarLaneVal b w' m < 2 ^ w' := by
      rw [hlane m hm]
      exact lt_of_le_of_lt ((Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ by
        split_ifs <;> omega).trans_eq (by simp)) Nat.lt_two_pow_self
    -- Step 2: Show the lane addition `a + b` does not overflow any `(j + 1)`-stage lane.
    have ha_sum := bitVec_toNat_eq_sum_swarLaneVal hk_split a
    have hb_sum := bitVec_toNat_eq_sum_swarLaneVal hk_split b
    have hadd_no_wrap : (a + b).toNat = a.toNat + b.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt]
      rw [show a.toNat + b.toNat = ∑ m ∈ Finset.range M',
          (swarLaneVal a w' m + swarLaneVal b w' m) * (2 ^ w') ^ m by
        rw [ha_sum, hb_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact (sum_mul_pow_lt _ hsum_bound).trans_eq <| by
        rw [← pow_mul, Nat.mul_comm w' M', ← hk_split]
    -- Step 3: Extract the per-lane values of `a + b` by base-`2 ^ w'` digit uniqueness.
    have hnext_sum := bitVec_toNat_eq_sum_swarLaneVal hk_split (a + b)
    rw [hadd_no_wrap, ha_sum, hb_sum, ← Finset.sum_add_distrib] at hnext_sum
    have hinj := sum_mul_pow_inj _ _ (fun m _ ↦ swarLaneVal_lt (a + b) w' m) hsum_bound <| by
      rw [← hnext_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    intro m hm
    rw [show swarPopcountIter k (j + 1) x = a + b by
      simp [swarPopcountIter, List.range_succ, List.foldl_append, swarPopcountStep, acc, a, b],
      hinj m hm, hlane m hm]

/-- **Correctness of tree-parallel SWAR popcount**: for every `k : ℕ` and `x : BitVec (2 ^ k)`,
`(swarPopcount k x).toNat = bitVecPopcount x`. -/
theorem swarPopcount_toNat_eq_bitVecPopcount (k : ℕ) (x : BitVec (2 ^ k)) :
    (swarPopcount k x).toNat = bitVecPopcount x := by
  have hpop : swarPopcount k x = swarPopcountIter k k x := rfl
  have hspec : swarLaneVal (swarPopcount k x) (2 ^ k) 0 =
      ∑ t ∈ Finset.range (2 ^ k), if x.getLsbD t then 1 else 0 := by
    have h0 := swarPopcountIter_spec k k (le_refl k) x 0 (by simp)
    rw [← hpop] at h0; simpa only [zero_mul, zero_add] using h0
  have htoNat : (swarPopcount k x).toNat = swarLaneVal (swarPopcount k x) (2 ^ k) 0 := by
    simpa using bitVec_toNat_eq_sum_swarLaneVal (W := 2 ^ k) (M := 1) (w := 2 ^ k) (one_mul _).symm
      (swarPopcount k x)
  rw [htoNat, hspec, bitVecPopcount_eq_sum,
    Fin.sum_univ_eq_sum_range (fun t ↦ if x.getLsbD t then 1 else 0)]

/-- Single tree-parallel SWAR bit-reversal butterfly step at level `j` on `2 ^ k` bits. -/
@[expose] def swarBitRevStep (k j : ℕ) (x : BitVec (2 ^ k)) : BitVec (2 ^ k) :=
  ((x &&& swarMask k j) <<< (2 ^ j)) ||| ((x >>> (2 ^ j)) &&& swarMask k j)

/-- A single SWAR bit-reversal butterfly step fixes `0#(2 ^ k)`. -/
@[simp]
theorem swarBitRevStep_zero (k j : ℕ) : swarBitRevStep k j 0#(2 ^ k) = 0#(2 ^ k) := by
  simp [swarBitRevStep]

/-- Tree-parallel SWAR bit-reversal folding `swarBitRevStep` across `j = 0, ..., k - 1`. -/
@[expose] def swarBitRev (k : ℕ) (x : BitVec (2 ^ k)) : BitVec (2 ^ k) :=
  (List.range k).foldl (fun acc j ↦ swarBitRevStep k j acc) x

/-- At width `2 ^ 0 = 1`, `swarBitRev 0` is the identity. -/
@[simp]
theorem swarBitRev_zero_width (x : BitVec (2 ^ 0)) : swarBitRev 0 x = x :=
  rfl

/-- Tree-parallel SWAR bit-reversal maps `0#(2 ^ k)` to `0#(2 ^ k)`. -/
@[simp]
theorem swarBitRev_zero (k : ℕ) : swarBitRev k 0#(2 ^ k) = 0#(2 ^ k) := by
  have hfold (l : List ℕ) :
      l.foldl (fun acc j ↦ swarBitRevStep k j acc) 0#(2 ^ k) = 0#(2 ^ k) := by
    induction l with
    | nil => rfl
    | cons j l ih => rw [List.foldl_cons, swarBitRevStep_zero, ih]
  exact hfold (List.range k)

private lemma testBit_eq_decide_div_mod (i j : ℕ) :
    i.testBit j = decide ((i / 2 ^ j) % 2 = 1) := by
  rw [← Nat.testBit_zero, Nat.testBit_div_two_pow, Nat.zero_add]

private lemma or_eq_xor_of_and_eq_zero {w : ℕ} (u v : BitVec w) (h : u &&& v = 0#w) :
    u ||| v = u ^^^ v := by
  refine BitVec.eq_of_getLsbD_eq fun m _ ↦ ?_
  have h0 := congrArg (fun z : BitVec w ↦ z.getLsbD m) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h0
  rw [BitVec.getLsbD_or, BitVec.getLsbD_xor]
  cases hu : u.getLsbD m <;> cases hv : v.getLsbD m <;> simp_all

private lemma xor_lt_two_pow {k j i : ℕ} (hi : i < 2 ^ k) (hj : j < k) :
    i ^^^ 2 ^ j < 2 ^ k := by
  have h2j : 2 ^ j < 2 ^ k := Nat.pow_lt_pow_right (by decide) hj
  simpa [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt h2j] using (BitVec.ofNat k i ^^^ BitVec.ofNat k (2 ^ j)).isLt

private lemma xor_two_pow_of_testBit_false {k j i : ℕ} (hi : i < 2 ^ k) (hj : j < k)
    (hb : i.testBit j = false) : i ^^^ 2 ^ j = i + 2 ^ j := by
  have h2j : 2 ^ j < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hi_lt : i < 2 ^ (k + 1) := lt_trans hi (Nat.pow_lt_pow_right (by decide) (by omega))
  let bi := BitVec.ofNat (k + 1) i; let ej := BitVec.ofNat (k + 1) (2 ^ j)
  have hand : bi &&& ej = 0#(k + 1) := BitVec.eq_of_getLsbD_eq fun m _ ↦ by
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
    exact if hjm : j = m then by subst hjm; simp [hb] else by simp [hjm]
  have htoNat := congrArg BitVec.toNat
    ((BitVec.add_eq_or_of_and_eq_zero bi ej hand).trans (or_eq_xor_of_and_eq_zero bi ej hand))
  have hsum : i + 2 ^ j < 2 ^ (k + 1) := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj.le; rw [pow_succ']; omega
  simpa [bi, ej, BitVec.toNat_add, BitVec.toNat_xor, Nat.mod_eq_of_lt hi_lt,
    Nat.mod_eq_of_lt h2j, Nat.mod_eq_of_lt hsum] using htoNat.symm

private lemma xor_two_pow_of_testBit_true {k j i : ℕ} (hi : i < 2 ^ k) (hj : j < k)
    (hb : i.testBit j = true) : i ^^^ 2 ^ j = i - 2 ^ j := by
  have hadd := xor_two_pow_of_testBit_false (xor_lt_two_pow hi hj) hj
    (by simp [Nat.testBit_xor, hb])
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at hadd; omega

/-- Bitwise butterfly action of `swarBitRevStep`: for `j < k` and `i < 2 ^ k`, stage `j` flips
bit `j` of the index `i`. -/
theorem getLsbD_swarBitRevStep {k j i : ℕ} (hj : j < k) (hi : i < 2 ^ k)
    (x : BitVec (2 ^ k)) :
    (swarBitRevStep k j x).getLsbD i = x.getLsbD (i ^^^ 2 ^ j) := by
  rw [swarBitRevStep, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    getLsbD_swarMask, getLsbD_swarMask]
  have htb := testBit_eq_decide_div_mod i j
  have hdiv_sub : 2 ^ j ≤ i → ((i - 2 ^ j) / 2 ^ j) % 2 = 1 - (i / 2 ^ j) % 2 := fun hge ↦ by
    have hdiv : i / 2 ^ j = (i - 2 ^ j) / 2 ^ j + 1 := by
      conv_lhs => rw [← Nat.sub_add_cancel hge, Nat.add_div_right _ (by positivity)]
    omega
  -- Step 1: When bit `j` of `i` is `1`, select the shifted-left lower half (`i - 2 ^ j`).
  by_cases hbit : i.testBit j = true
  · have hmod1 : (i / 2 ^ j) % 2 = 1 := by simpa [hbit] using htb
    have hge : 2 ^ j ≤ i := by_contra fun hlt ↦ by
      rw [Nat.div_eq_of_lt (lt_of_not_ge hlt)] at hmod1; omega
    simp [hi, hge, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi, hmod1, hdiv_sub hge,
      xor_two_pow_of_testBit_true hi hj hbit]
  -- Step 2: When bit `j` of `i` is `0`, select the shifted-right upper half (`i + 2 ^ j`).
  · have hbitf : i.testBit j = false := Bool.eq_false_of_not_eq_true hbit
    have hmod0 : (i / 2 ^ j) % 2 = 0 := by
      have : (i / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hne1 : (i / 2 ^ j) % 2 ≠ 1 := by simpa [hbitf] using htb
      omega
    have hxor := xor_two_pow_of_testBit_false hi hj hbitf
    by_cases hlt : i < 2 ^ j
    · simp [hi, hlt, hmod0, hxor, Nat.add_comm]
    · simp [hi, hlt, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi, hmod0, hdiv_sub (le_of_not_gt hlt),
        hxor, Nat.add_comm]

private def swarBitRevIter (k r : ℕ) (x : BitVec (2 ^ k)) : BitVec (2 ^ k) :=
  (List.range r).foldl (fun acc j ↦ swarBitRevStep k j acc) x

private lemma swarBitRevIter_spec (k r : ℕ) (hr : r ≤ k) (x : BitVec (2 ^ k)) :
    ∀ i < 2 ^ k, (swarBitRevIter k r x).getLsbD i = x.getLsbD (i ^^^ (2 ^ r - 1)) := by
  induction r with
  | zero => intro i _; simp [swarBitRevIter]
  | succ r ih =>
    intro i hi
    have hstep : swarBitRevIter k (r + 1) x = swarBitRevStep k r (swarBitRevIter k r x) := by
      simp [swarBitRevIter, List.range_succ, List.foldl_append]
    rw [hstep, getLsbD_swarBitRevStep hr hi,
      ih (Nat.le_of_succ_le hr) (i ^^^ 2 ^ r) (xor_lt_two_pow hi hr), Nat.xor_assoc]
    congr 2; refine Nat.eq_of_testBit_eq fun m ↦ ?_
    have hm (u : ℕ) : (2 ^ u - 1).testBit m = decide (m < u) := by
      rw [← BitVec.toNat_allOnes (v := u), BitVec.testBit_toNat, BitVec.getLsbD_allOnes]
    rw [Nat.testBit_xor, Nat.testBit_two_pow, hm r, hm (r + 1)]
    by_cases hmr : m < r
    · simp [hmr, show r ≠ m by omega, show m < r + 1 by omega]
    · by_cases heq : r = m <;> simp [hmr, heq, show m < r + 1 ↔ m = r by omega]; omega

/-- **Correctness of tree-parallel SWAR bit-reversal**: for every `k : ℕ` and
`x : BitVec (2 ^ k)`, `swarBitRev k x = x.reverse`. -/
theorem swarBitRev_eq_reverse (k : ℕ) (x : BitVec (2 ^ k)) :
    swarBitRev k x = x.reverse := by
  refine BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_
  rw [show swarBitRev k x = swarBitRevIter k k x from rfl,
    swarBitRevIter_spec k k (le_refl k) x i hi, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  simp only [hi, decide_true, Bool.true_and]; congr 1
  have hto := congrArg BitVec.toNat (show BitVec.ofNat k i ^^^ BitVec.allOnes k =
    ~~~(BitVec.ofNat k i) from BitVec.eq_of_getLsbD_eq fun m hm ↦ by simp [hm])
  rwa [BitVec.toNat_xor, BitVec.toNat_allOnes, BitVec.toNat_not, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi] at hto

/-- `swarBitRev k` is an involution on `BitVec (2 ^ k)`. -/
theorem swarBitRev_involutive (k : ℕ) (x : BitVec (2 ^ k)) :
    swarBitRev k (swarBitRev k x) = x := by
  rw [swarBitRev_eq_reverse, swarBitRev_eq_reverse]
  exact BitVec.eq_of_getLsbD_eq fun i _ ↦ by rw [BitVec.getLsbD_reverse, BitVec.getMsbD_reverse]

/-- Bit-reversal preserves population count. -/
@[simp]
theorem bitVecPopcount_swarBitRev (k : ℕ) (x : BitVec (2 ^ k)) :
    bitVecPopcount (swarBitRev k x) = bitVecPopcount x := by
  rw [swarBitRev_eq_reverse, bitVecPopcount_reverse]

/-- Verification of Warren's five 32-bit SWAR masks (`k = 5`, stages `j = 0, 1, 2, 3, 4`). -/
theorem warren32_swarMask_eq :
    swarMask 5 0 = 0x55555555#32 ∧ swarMask 5 1 = 0x33333333#32 ∧
      swarMask 5 2 = 0x0F0F0F0F#32 ∧ swarMask 5 3 = 0x00FF00FF#32 ∧
      swarMask 5 4 = 0x0000FFFF#32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact BitVec.eq_of_toNat_eq (by decide)

-- Sanity checks: 8-bit SWAR popcount and bit-reversal examples.
example :
    (swarPopcount 3 0b10110101#8).toNat = 5 ∧
      bitVecPopcount 0b10110101#8 = 5 ∧
      swarBitRev 3 0b10110101#8 = 0b10101101#8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [swarPopcount_toNat_eq_bitVecPopcount]; decide
  · decide
  · rw [swarBitRev_eq_reverse]; decide

end SWARPopcountAndBitRev

/-! ### 4. Barrett / Granlund–Montgomery Unsigned Division by Constant -/

section GranlundMontgomery

/-- **Granlund–Montgomery / Barrett magic-multiplier division theorem**: if `0 < d`,
`2 ^ (w + s) ≤ m * d ≤ 2 ^ (w + s) + 2 ^ s`, and `x : BitVec w`, then unsigned division by `d`
equals `(m * x.toNat) / 2 ^ (w + s)`. -/
theorem granlundMontgomery_magicDiv_eq {w d s m : ℕ} (hd : 0 < d)
    (hlo : 2 ^ (w + s) ≤ m * d) (hhi : m * d ≤ 2 ^ (w + s) + 2 ^ s) (x : BitVec w) :
    (m * x.toNat) / 2 ^ (w + s) = x.toNat / d := by
  set n := x.toNat
  set q := n / d
  set r := n % d
  have hqr : n = q * d + r := (Nat.div_add_mod' n d).symm
  have hr_lt : r < d := Nat.mod_lt n hd
  set e := m * d - 2 ^ (w + s)
  have he_eq : m * d = 2 ^ (w + s) + e := (Nat.add_sub_of_le hlo).symm
  have he_le : e ≤ 2 ^ s := by omega
  -- Step 1: Lower bound `q * 2 ^ (w + s) ≤ m * n` via cancellation of `d > 0`.
  have hlo_d : q * 2 ^ (w + s) * d ≤ (m * n) * d := by
    rw [show (m * n) * d = (m * d) * n by ring, he_eq, hqr, show (2 ^ (w + s) + e) * (q * d + r) =
      q * 2 ^ (w + s) * d + (r * 2 ^ (w + s) + e * (q * d + r)) by ring]
    exact Nat.le_add_right _ _
  have hlo_mn : q * 2 ^ (w + s) ≤ m * n := Nat.le_of_mul_le_mul_right hlo_d hd
  -- Step 2: Upper bound `(m * n) * d < (q + 1) * 2 ^ (w + s) * d` using `e * n < 2 ^ (w + s)`.
  have hen_lt : e * n < 2 ^ (w + s) := lt_of_le_of_lt (Nat.mul_le_mul_right n he_le)
    ((Nat.mul_lt_mul_of_pos_left x.isLt (by positivity)).trans_eq (by rw [← pow_add, add_comm]))
  have hdr_ge : 2 ^ (w + s) ≤ (d - r) * 2 ^ (w + s) :=
    Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hr_lt)
  have h1 : (q + 1) * 2 ^ (w + s) * d =
      q * d * 2 ^ (w + s) + r * 2 ^ (w + s) + (d - r) * 2 ^ (w + s) := by
    rw [show (q + 1) * 2 ^ (w + s) * d = q * d * 2 ^ (w + s) + d * 2 ^ (w + s) by ring,
      show d * 2 ^ (w + s) = (r + (d - r)) * 2 ^ (w + s) by rw [Nat.add_sub_of_le hr_lt.le]]
    ring
  have h2 : (m * n) * d = q * d * 2 ^ (w + s) + r * 2 ^ (w + s) + e * n := by
    rw [show (m * n) * d = (m * d) * n by ring, he_eq, hqr]; ring
  exact Nat.div_eq_of_lt_le (by simpa [Nat.mul_comm q] using hlo_mn)
    (Nat.lt_of_mul_lt_mul_right (by rw [h1, h2]; omega))

/-- Barrett remainder formula paired with `granlundMontgomery_magicDiv_eq`. -/
theorem granlundMontgomery_magicRem_eq {w d s m : ℕ} (hd : 0 < d)
    (hlo : 2 ^ (w + s) ≤ m * d) (hhi : m * d ≤ 2 ^ (w + s) + 2 ^ s) (x : BitVec w) :
    x.toNat - ((m * x.toNat) / 2 ^ (w + s)) * d = x.toNat % d := by
  rw [granlundMontgomery_magicDiv_eq hd hlo hhi x]
  have := Nat.div_add_mod' x.toNat d; omega

/-- Wide-multiply `BitVec` realization of Granlund–Montgomery division on `2 * w + s + 2` bits. -/
theorem granlundMontgomery_wideMul_eq {w d s m : ℕ} (hd : 0 < d)
    (hlo : 2 ^ (w + s) ≤ m * d) (hhi : m * d ≤ 2 ^ (w + s) + 2 ^ s) (x : BitVec w) :
    ((BitVec.ofNat (2 * w + s + 2) m * x.setWidth (2 * w + s + 2)) >>> (w + s)).setWidth w =
      BitVec.ofNat w (x.toNat / d) := by
  have hm_lt : m < 2 ^ (w + s + 2) := by
    have hpow1 : 2 ^ (w + s) + 2 ^ s ≤ 2 * 2 ^ (w + s) := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : s ≤ w + s); omega
    have hpow2 : 2 * 2 ^ (w + s) < 2 ^ (w + s + 2) := by
      have hpos : 0 < 2 ^ (w + s) := by positivity
      rw [pow_succ', pow_succ']; omega
    exact Nat.lt_of_mul_lt_mul_right <|
      lt_of_lt_of_le (lt_of_le_of_lt (le_trans hhi hpow1) hpow2) (Nat.le_mul_of_pos_right _ hd)
  have hm_wide : m < 2 ^ (2 * w + s + 2) :=
    lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by decide) (by omega))
  have hx_wide : x.toNat < 2 ^ (2 * w + s + 2) :=
    lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  have hprod : m * x.toNat < 2 ^ (2 * w + s + 2) :=
    (Nat.mul_lt_mul'' hm_lt x.isLt).trans_eq (by rw [← pow_add]; ring_nf)
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hm_wide,
    Nat.mod_eq_of_lt hx_wide, Nat.mod_eq_of_lt hprod, Nat.shiftRight_eq_div_pow,
    granlundMontgomery_magicDiv_eq hd hlo hhi x, BitVec.toNat_ofNat]

/-- **Universal existence of Granlund–Montgomery magic parameters**: for every bit width `w` and
nonzero divisor `d > 0`, taking `s = Nat.clog 2 d` and `m = (2 ^ (w + s) + d - 1) / d` satisfies
`2 ^ (w + s) ≤ m * d ≤ 2 ^ (w + s) + 2 ^ s`. -/
theorem exists_granlundMontgomery_magicParams (w d : ℕ) (hd : 0 < d) :
    ∃ s m : ℕ, 2 ^ (w + s) ≤ m * d ∧ m * d ≤ 2 ^ (w + s) + 2 ^ s := by
  refine ⟨Nat.clog 2 d, (2 ^ (w + Nat.clog 2 d) + d - 1) / d, ?_, ?_⟩
  · have hmod := Nat.div_add_mod' (2 ^ (w + Nat.clog 2 d) + d - 1) d
    have hr := Nat.mod_lt (2 ^ (w + Nat.clog 2 d) + d - 1) hd
    omega
  · have hd_le : d ≤ 2 ^ Nat.clog 2 d := Nat.le_pow_clog (by decide) d
    have hmul_le := Nat.div_mul_le_self (2 ^ (w + Nat.clog 2 d) + d - 1) d
    exact le_trans hmul_le (le_trans (Nat.sub_le _ _) (Nat.add_le_add_left hd_le _))

-- Sanity check: 8-bit exact division by `3` with `s = 2`, `m = 342`.
example :
    ((BitVec.ofNat (2 * 8 + 2 + 2) 342 * (200#8).setWidth (2 * 8 + 2 + 2)) >>> 10).setWidth 8 =
      BitVec.ofNat 8 (200 / 3) :=
  granlundMontgomery_wideMul_eq (w := 8) (d := 3) (s := 2) (m := 342)
    (by decide) (by decide) (by decide) 200#8

end GranlundMontgomery

end PaperLib.BitVec
