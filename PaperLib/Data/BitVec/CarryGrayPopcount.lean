module

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Logic.Equiv.Defs

import Batteries.Data.Nat.Bitwise
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.BitVec
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE
import TauCeti.Data.Nat.BitIndices

/-!
# Bit-Vector Two's-Complement Carry Algebra, Gray Codes, and Kernighan Popcount

This module formalizes foundational bit-vector identities from Warren's *Hacker's Delight* over
`BitVec w` for arbitrary bit-width `w : ℕ`, using standard Lean axioms and reusing
`PaperLib.Data.Nat.Popcount` for natural-number binary Hamming weight and Hamming distance.

## Main definitions

* `PaperLib.Data.BitVec.CarryGrayPopcount.bitVecAvgFloor`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVecAvgCeil`: overflow-free floor and ceiling
  averages on `BitVec w`.
* `PaperLib.Data.BitVec.CarryGrayPopcount.bitVecPopcount`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVecHammingDist`: population count and Hamming
  distance on `BitVec w`.
* `PaperLib.Data.BitVec.CarryGrayPopcount.bitVecToGray`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVecGrayPrefixXor`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVecFromGray`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVecGrayEquiv`: binary-reflected Gray code encoder,
  log-depth prefix-XOR decoder, and equivalence on `BitVec w`.
* `PaperLib.Data.BitVec.CarryGrayPopcount.bitVecClearLowest`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVecLowestSetBit`: Kernighan lowest-set-bit
  clearing and isolation operators.

## Main results

* Carry-save, borrow-save, overflow-free averages, and complement identities:
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_addEqXorPlusDoubleCarry_identity`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_add_eq_or_add_and`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_or_eq_xor_add_and`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_sub_eq_xor_sub_doubleBorrow`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVecAvgFloor_toNat`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVecAvgCeil_toNat`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_add_not_eq_allOnes`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_xor_not_eq_allOnes`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_neg_eq_not_add_one`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_allOnes_add_one`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_allOnes_eq_neg_one`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_sub_one_eq_add_allOnes`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_not_neg`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_neg_not`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_not_sub_one_eq_neg`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_sub_eq_add_not_add_one`, and
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_xor_eq_sub_sub_double_and`.
* Exact unsigned and signed addition-overflow characterizations (`w > 0`):
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_uaddOverflow_tfae` and
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_saddOverflow_tfae` together with individual
  equivalences relating `BitVec.uaddOverflow` / `BitVec.saddOverflow` to arithmetic range
  bounds, wrap-around order, MSB sign comparison, and pure bitwise MSB carry/overflow
  formulas.
* Population count, Hamming distance, and binary-reflected Gray code theorems:
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVecPopcount_eq_toNat_popcount`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVecPopcount_eq_card_filter_fin`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVecPopcount_not`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVecPopcount_xor_add_two_mul_and`, and
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_binaryToGray_bijective_hammingOne`.
* Kernighan's lowest-set-bit recurrence and power-of-two classification:
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_popcount_kernighanClearLowest_rec`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVecPopcount_lowestSetBit_of_ne_zero`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_isPowerOfTwo_iff_clearLowest_eq_zero`,
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_isPowerOfTwo_iff_lowestSetBit_eq_self`, and
  `PaperLib.Data.BitVec.CarryGrayPopcount.bitVec_isPowerOfTwo_iff_popcount_eq_one`.

## References

* James R. Bitner, Gideon Ehrlich, and Edward M. Reingold, *Efficient generation of the binary
  reflected gray code and its applications*, Communications of the ACM **19** (1976), 517–521,
  DOI `10.1145/360336.360343`.
* Donald E. Knuth, *The Art of Computer Programming, Volume 4A: Combinatorial Algorithms, Part 1*,
  Addison-Wesley, Upper Saddle River, NJ (2011), ISBN `978-0-201-03804-0`.
* Henry S. Warren, Jr., *Hacker's Delight*, 2nd ed., Addison-Wesley (2012),
  ISBN `978-0-321-84268-8`.
-/

public section

namespace PaperLib.Data.BitVec.CarryGrayPopcount

/-! ### Carry-save, borrow-save, overflow-free averages, and complement algebra -/

/-- Carry-save addition identity on `BitVec w`:
`x + y = (x ^^^ y) + ((x &&& y) <<< 1)`. -/
theorem bitVec_addEqXorPlusDoubleCarry_identity {w : ℕ} (x y : BitVec w) :
    x + y = (x ^^^ y) + ((x &&& y) <<< 1) := by
  apply BitVec.toNat_injective
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_shiftLeft,
    BitVec.toNat_and, Nat.shiftLeft_eq, pow_one, mul_comm (x.toNat &&& y.toNat) 2,
    Nat.add_mod_mod, Nat.xor_add_two_mul_land]

/-- Addition splits across bitwise inclusive-or and bitwise conjunction on `BitVec w`:
`x + y = (x ||| y) + (x &&& y)`. -/
theorem bitVec_add_eq_or_add_and {w : ℕ} (x y : BitVec w) :
    x + y = (x ||| y) + (x &&& y) := by
  apply BitVec.toNat_injective
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_or, BitVec.toNat_and,
    Nat.lor_add_land]

/-- Bitwise inclusive-or splits as bitwise exclusive-or plus bitwise conjunction on `BitVec w`:
`x ||| y = (x ^^^ y) + (x &&& y)`. -/
theorem bitVec_or_eq_xor_add_and {w : ℕ} (x y : BitVec w) :
    x ||| y = (x ^^^ y) + (x &&& y) := by
  apply BitVec.toNat_injective
  rw [BitVec.toNat_or, BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_and,
    Nat.xor_add_land, Nat.mod_eq_of_lt]
  rw [← BitVec.toNat_or]
  exact (x ||| y).isLt

private theorem shiftLeft_one_eq_add_self {w : ℕ} (z : BitVec w) : z <<< 1 = z + z := by
  apply BitVec.toNat_injective
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq, pow_one, Nat.mul_two]

private theorem and_not_and_and {w : ℕ} (x y : BitVec w) :
    (x &&& ~~~y) &&& (x &&& y) = 0#w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem and_not_or_and {w : ℕ} (x y : BitVec w) :
    (x &&& ~~~y) ||| (x &&& y) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> rfl

private theorem and_not_and_not_and {w : ℕ} (x y : BitVec w) :
    (x &&& ~~~y) &&& (~~~x &&& y) = 0#w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

private theorem and_not_or_not_and {w : ℕ} (x y : BitVec w) :
    (x &&& ~~~y) ||| (~~~x &&& y) = x ^^^ y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, hi,
    decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- Borrow-save subtraction identity on `BitVec w`:
`x - y = (x ^^^ y) - (((~~~x) &&& y) <<< 1)`. -/
theorem bitVec_sub_eq_xor_sub_doubleBorrow {w : ℕ} (x y : BitVec w) :
    x - y = (x ^^^ y) - (((~~~x) &&& y) <<< 1) := by
  let a := x &&& ~~~y
  let b := ~~~x &&& y
  let c := x &&& y
  have hx : x = a + c := by
    calc
      x = a ||| c := (and_not_or_and x y).symm
      _ = (a ||| c) + (a &&& c) := by rw [and_not_and_and, BitVec.add_zero]
      _ = a + c := (bitVec_add_eq_or_add_and _ _).symm
  have hy : y = b + c := by
    calc
      y = (y &&& ~~~x) ||| (y &&& x) := (and_not_or_and y x).symm
      _ = ((y &&& ~~~x) ||| (y &&& x)) + ((y &&& ~~~x) &&& (y &&& x)) := by
          rw [and_not_and_and, BitVec.add_zero]
      _ = (y &&& ~~~x) + (y &&& x) := (bitVec_add_eq_or_add_and _ _).symm
      _ = b + c := by rw [BitVec.and_comm y (~~~x), BitVec.and_comm y x]
  have hxor : x ^^^ y = a + b := by
    calc
      x ^^^ y = a ||| b := (and_not_or_not_and x y).symm
      _ = (a ||| b) + (a &&& b) := by rw [and_not_and_not_and, BitVec.add_zero]
      _ = a + b := (bitVec_add_eq_or_add_and _ _).symm
  rw [shiftLeft_one_eq_add_self]
  calc
    x - y = (a + c) - (b + c) := by rw [hx, hy]
    _ = (a + b) - (b + b) := by ring
    _ = (x ^^^ y) - (b + b) := by rw [← hxor]

/-- Floor average of two bit-vectors without intermediate overflow:
`(x &&& y) + ((x ^^^ y) >>> 1)`. -/
def bitVecAvgFloor {w : ℕ} (x y : BitVec w) : BitVec w :=
  (x &&& y) + ((x ^^^ y) >>> 1)

/-- Definitional expansion of `bitVecAvgFloor`. -/
theorem bitVecAvgFloor_def {w : ℕ} (x y : BitVec w) :
    bitVecAvgFloor x y = (x &&& y) + ((x ^^^ y) >>> 1) := by rfl

/-- Exact integer semantics of `bitVecAvgFloor`:
`(bitVecAvgFloor x y).toNat = (x.toNat + y.toNat) / 2` without overflow for any width `w : ℕ`. -/
theorem bitVecAvgFloor_toNat {w : ℕ} (x y : BitVec w) :
    (bitVecAvgFloor x y).toNat = (x.toNat + y.toNat) / 2 := by
  rw [bitVecAvgFloor_def, BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.toNat_xor, Nat.shiftRight_eq_div_pow, pow_one]
  have hsplit := Nat.xor_add_two_mul_land x.toNat y.toNat
  have hsum : (x.toNat &&& y.toNat) + (x.toNat ^^^ y.toNat) / 2 = (x.toNat + y.toNat) / 2 := by
    omega
  have _hx := x.isLt
  have _hy := y.isLt
  have hlt : (x.toNat &&& y.toNat) + (x.toNat ^^^ y.toNat) / 2 < 2 ^ w := by omega
  rw [hsum] at hlt ⊢
  exact Nat.mod_eq_of_lt hlt

/-- Commutativity of `bitVecAvgFloor`. -/
theorem bitVecAvgFloor_comm {w : ℕ} (x y : BitVec w) :
    bitVecAvgFloor x y = bitVecAvgFloor y x := by
  simp only [bitVecAvgFloor_def, BitVec.and_comm, BitVec.xor_comm]

/-- Idempotence of `bitVecAvgFloor`. -/
@[simp]
theorem bitVecAvgFloor_self {w : ℕ} (x : BitVec w) : bitVecAvgFloor x x = x := by
  apply BitVec.toNat_injective
  rw [bitVecAvgFloor_toNat]
  omega

/-- Ceiling average of two bit-vectors without intermediate overflow:
`(x ||| y) - ((x ^^^ y) >>> 1)`. -/
def bitVecAvgCeil {w : ℕ} (x y : BitVec w) : BitVec w :=
  (x ||| y) - ((x ^^^ y) >>> 1)

/-- Definitional expansion of `bitVecAvgCeil`. -/
theorem bitVecAvgCeil_def {w : ℕ} (x y : BitVec w) :
    bitVecAvgCeil x y = (x ||| y) - ((x ^^^ y) >>> 1) := by rfl

/-- Exact integer semantics of `bitVecAvgCeil`:
`(bitVecAvgCeil x y).toNat = (x.toNat + y.toNat + 1) / 2` without overflow for any width
`w : ℕ`. -/
theorem bitVecAvgCeil_toNat {w : ℕ} (x y : BitVec w) :
    (bitVecAvgCeil x y).toNat = (x.toNat + y.toNat + 1) / 2 := by
  rw [bitVecAvgCeil_def, BitVec.toNat_sub, BitVec.toNat_or, BitVec.toNat_ushiftRight,
    BitVec.toNat_xor, Nat.shiftRight_eq_div_pow, pow_one]
  have hsplit := Nat.xor_add_two_mul_land x.toNat y.toNat
  have hor := Nat.xor_add_land x.toNat y.toNat
  have hor_lt : x.toNat ||| y.toNat < 2 ^ w := by
    rw [← BitVec.toNat_or]
    exact (x ||| y).isLt
  have _hx := x.isLt
  have _hy := y.isLt
  have hmod : (2 ^ w - (x.toNat ^^^ y.toNat) / 2 + (x.toNat ||| y.toNat)) % 2 ^ w =
      (x.toNat ||| y.toNat) - (x.toNat ^^^ y.toNat) / 2 := by
    have heq : 2 ^ w - (x.toNat ^^^ y.toNat) / 2 + (x.toNat ||| y.toNat) =
        2 ^ w + ((x.toNat ||| y.toNat) - (x.toNat ^^^ y.toNat) / 2) := by omega
    rw [heq, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  omega

/-- Commutativity of `bitVecAvgCeil`. -/
theorem bitVecAvgCeil_comm {w : ℕ} (x y : BitVec w) :
    bitVecAvgCeil x y = bitVecAvgCeil y x := by
  simp only [bitVecAvgCeil_def, BitVec.or_comm, BitVec.xor_comm]

/-- Idempotence of `bitVecAvgCeil`. -/
@[simp]
theorem bitVecAvgCeil_self {w : ℕ} (x : BitVec w) : bitVecAvgCeil x x = x := by
  apply BitVec.toNat_injective
  rw [bitVecAvgCeil_toNat]
  omega

/-- Floor average never exceeds ceiling average. -/
theorem bitVecAvgFloor_le_bitVecAvgCeil {w : ℕ} (x y : BitVec w) :
    bitVecAvgFloor x y ≤ bitVecAvgCeil x y := by
  rw [BitVec.le_def, bitVecAvgFloor_toNat, bitVecAvgCeil_toNat]
  omega

/-- Adding a bit-vector to its bitwise complement produces `BitVec.allOnes w`. -/
theorem bitVec_add_not_eq_allOnes {w : ℕ} (x : BitVec w) :
    x + ~~~x = BitVec.allOnes w := by
  apply BitVec.toNat_injective
  rw [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_allOnes]
  have hx := x.isLt
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have heq : x.toNat + (2 ^ w - 1 - x.toNat) = 2 ^ w - 1 := by omega
  rw [heq]
  exact Nat.mod_eq_of_lt (by omega)

/-- Exclusive-or of a bit-vector with its bitwise complement produces `BitVec.allOnes w`. -/
theorem bitVec_xor_not_eq_allOnes {w : ℕ} (x : BitVec w) :
    x ^^^ ~~~x = BitVec.allOnes w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

/-- Two's-complement negation equals bitwise complement plus one: `-x = ~~~x + 1#w`. -/
theorem bitVec_neg_eq_not_add_one {w : ℕ} (x : BitVec w) : -x = ~~~x + 1#w :=
  BitVec.neg_eq_not_add x

/-- Adding `1#w` to `BitVec.allOnes w` wraps to `0#w`. -/
theorem bitVec_allOnes_add_one {w : ℕ} : BitVec.allOnes w + 1#w = 0#w := by
  apply BitVec.toNat_injective
  rw [BitVec.toNat_add, BitVec.toNat_allOnes, BitVec.toNat_ofNat, BitVec.toNat_zero]
  cases w with
  | zero => simp
  | succ k =>
    have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
    have hlt : 1 < 2 ^ (k + 1) := by
      calc 1 < 2 ^ 1 := by omega
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hpos, Nat.mod_self]

/-- `BitVec.allOnes w` equals `-(1#w)`. -/
theorem bitVec_allOnes_eq_neg_one {w : ℕ} : BitVec.allOnes w = -(1#w) := by
  have h : BitVec.allOnes w + 1#w = 0#w := bitVec_allOnes_add_one
  calc
    BitVec.allOnes w = BitVec.allOnes w + 1#w - 1#w := by ring
    _ = 0#w - 1#w := by rw [h]
    _ = -(1#w) := by simp

/-- Subtracting `1#w` equals adding `BitVec.allOnes w`. -/
theorem bitVec_sub_one_eq_add_allOnes {w : ℕ} (x : BitVec w) :
    x - 1#w = x + BitVec.allOnes w := by
  rw [bitVec_allOnes_eq_neg_one, sub_eq_add_neg]

/-- Complement of two's-complement negation equals decrement: `~~~(-x) = x - 1#w`. -/
theorem bitVec_not_neg {w : ℕ} (x : BitVec w) : ~~~(-x) = x - 1#w := by
  rw [← BitVec.allOnes_sub_eq_not, bitVec_allOnes_eq_neg_one]
  ring

/-- Negation of bitwise complement equals increment: `-(~~~x) = x + 1#w`. -/
theorem bitVec_neg_not {w : ℕ} (x : BitVec w) : -(~~~x) = x + 1#w := by
  rw [← BitVec.allOnes_sub_eq_not, bitVec_allOnes_eq_neg_one]
  ring

/-- Complement of decrement equals two's-complement negation: `~~~(x - 1#w) = -x`. -/
theorem bitVec_not_sub_one_eq_neg {w : ℕ} (x : BitVec w) : ~~~(x - 1#w) = -x := by
  rw [← BitVec.allOnes_sub_eq_not, bitVec_allOnes_eq_neg_one]
  ring

/-- Two's-complement subtraction via complement and add-one: `x - y = x + ~~~y + 1#w`. -/
theorem bitVec_sub_eq_add_not_add_one {w : ℕ} (x y : BitVec w) : x - y = x + ~~~y + 1#w := by
  rw [sub_eq_add_neg, BitVec.neg_eq_not_add, add_assoc]

/-- Recovery of bitwise exclusive-or from modular sum and double carry:
`x ^^^ y = (x + y) - ((x &&& y) <<< 1)`. -/
theorem bitVec_xor_eq_sub_sub_double_and {w : ℕ} (x y : BitVec w) :
    x ^^^ y = (x + y) - ((x &&& y) <<< 1) := by
  rw [bitVec_addEqXorPlusDoubleCarry_identity x y]
  ring

/-! ### Exact unsigned and signed addition-overflow bit characterizations -/

/-- Unsigned addition overflow holds if and only if `2 ^ w ≤ x.toNat + y.toNat`. -/
theorem bitVec_uaddOverflow_iff_two_pow_le {w : ℕ} (x y : BitVec w) :
    BitVec.uaddOverflow x y = true ↔ 2 ^ w ≤ x.toNat + y.toNat := by
  rw [BitVec.uaddOverflow_eq, BitVec.msb_eq_decide, Nat.add_sub_cancel, decide_eq_true_eq,
    BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have hx : x.toNat < 2 ^ (w + 1) := BitVec.toNat_lt_twoPow_of_le (Nat.le_succ w)
  have hy : y.toNat < 2 ^ (w + 1) := BitVec.toNat_lt_twoPow_of_le (Nat.le_succ w)
  have hxy : x.toNat + y.toNat < 2 ^ (w + 1) := by
    have _hx0 := x.isLt
    have _hy0 := y.isLt
    rw [pow_succ']
    omega
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hxy]

/-- Unsigned addition wraps below the first summand if and only if `2 ^ w ≤ x.toNat + y.toNat`. -/
theorem bitVec_two_pow_le_iff_add_lt {w : ℕ} (x y : BitVec w) :
    2 ^ w ≤ x.toNat + y.toNat ↔ x + y < x := by
  rw [BitVec.lt_def, BitVec.toNat_add]
  have hx := x.isLt
  have hy := y.isLt
  by_cases h : 2 ^ w ≤ x.toNat + y.toNat
  · have hlt : x.toNat + y.toNat - 2 ^ w < 2 ^ w := by omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hlt]
    constructor <;> intro <;> omega
  · have hlt : x.toNat + y.toNat < 2 ^ w := by omega
    rw [Nat.mod_eq_of_lt hlt]
    constructor <;> intro <;> omega

/-- Unsigned addition overflow holds if and only if `x + y < x`. -/
theorem bitVec_uaddOverflow_iff_add_lt {w : ℕ} (x y : BitVec w) :
    BitVec.uaddOverflow x y = true ↔ x + y < x :=
  (bitVec_uaddOverflow_iff_two_pow_le x y).trans (bitVec_two_pow_le_iff_add_lt x y)

private theorem msb_or {w : ℕ} (a b : BitVec w) :
    (a ||| b).msb = (a.msb || b.msb) := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_or]

private theorem msb_and {w : ℕ} (a b : BitVec w) :
    (a &&& b).msb = (a.msb && b.msb) := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_and]

private theorem msb_xor {w : ℕ} (a b : BitVec w) :
    (a ^^^ b).msb = (a.msb ^^ b.msb) := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_xor]

private theorem msb_not {w : ℕ} (hw : 0 < w) (a : BitVec w) :
    (~~~a).msb = !a.msb := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_not,
    decide_eq_true (Nat.sub_lt hw Nat.one_pos), Bool.true_and]

private theorem mod_two_mul_of_ge {a M : ℕ} (h1 : 2 * M ≤ a) (h2 : a < 4 * M) :
    a % (2 * M) = a - 2 * M := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

private theorem msb_eq_true_iff_le {w : ℕ} (z : BitVec w) :
    z.msb = true ↔ 2 ^ (w - 1) ≤ z.toNat := by
  rw [BitVec.msb_eq_decide, decide_eq_true_eq]

/-- Warren's pure bitwise carry-out MSB test for unsigned addition overflow (`0 < w`):
`BitVec.uaddOverflow x y = true ↔ (((x &&& y) ||| ((x ||| y) &&& ~~~(x + y))).msb = true)`. -/
theorem bitVec_uaddOverflow_iff_carryMsb {w : ℕ} (hw : 0 < w) (x y : BitVec w) :
    BitVec.uaddOverflow x y = true ↔
      (((x &&& y) ||| ((x ||| y) &&& ~~~(x + y))).msb = true) := by
  rw [bitVec_uaddOverflow_iff_two_pow_le, msb_or, msb_and, msb_and, msb_or, msb_not hw]
  set M := 2 ^ (w - 1)
  have h2w : 2 ^ w = 2 * M := by
    conv_lhs => rw [show w = (w - 1) + 1 by omega, pow_succ']
  have hx_lt : x.toNat < 2 * M := h2w ▸ x.isLt
  have hy_lt : y.toNat < 2 * M := h2w ▸ y.isLt
  have hadd : (x + y).toNat = (x.toNat + y.toNat) % (2 * M) := by
    rw [BitVec.toNat_add, h2w]
  have hmx : x.msb = true ↔ M ≤ x.toNat := msb_eq_true_iff_le x
  have hmy : y.msb = true ↔ M ≤ y.toNat := msb_eq_true_iff_le y
  have hms : (x + y).msb = true ↔ M ≤ (x + y).toNat := msb_eq_true_iff_le (x + y)
  rw [h2w]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, hmx, hmy, hms, hadd]
  by_cases hsum : x.toNat + y.toNat < 2 * M
  · rw [Nat.mod_eq_of_lt hsum]
    omega
  · have hge : 2 * M ≤ x.toNat + y.toNat := by omega
    rw [mod_two_mul_of_ge hge (by omega)]
    omega

/-- Four-way equivalence characterizing unsigned addition overflow (`0 < w`). -/
theorem bitVec_uaddOverflow_tfae {w : ℕ} (hw : 0 < w) (x y : BitVec w) :
    List.TFAE [BitVec.uaddOverflow x y = true,
      2 ^ w ≤ x.toNat + y.toNat,
      x + y < x,
      ((x &&& y) ||| ((x ||| y) &&& ~~~(x + y))).msb = true] := by
  tfae_have 1 ↔ 2 := bitVec_uaddOverflow_iff_two_pow_le x y
  tfae_have 1 ↔ 3 := bitVec_uaddOverflow_iff_add_lt x y
  tfae_have 1 ↔ 4 := bitVec_uaddOverflow_iff_carryMsb hw x y
  tfae_finish

/-- Signed addition overflow holds if and only if the two inputs share the same sign bit while the
sum flips sign: `x.msb = y.msb ∧ (x + y).msb ≠ x.msb`. -/
theorem bitVec_saddOverflow_iff_msb {w : ℕ} (x y : BitVec w) :
    BitVec.saddOverflow x y = true ↔ x.msb = y.msb ∧ (x + y).msb ≠ x.msb := by
  rw [BitVec.saddOverflow_eq]
  cases x.msb <;> cases y.msb <;> cases (x + y).msb <;> decide

/-- Warren's pure bitwise MSB sign-flip formula for signed addition overflow:
`BitVec.saddOverflow x y = true ↔ ((x ^^^ (x + y)) &&& (y ^^^ (x + y))).msb = true`. -/
theorem bitVec_saddOverflow_iff_xorAndMsb {w : ℕ} (x y : BitVec w) :
    BitVec.saddOverflow x y = true ↔ ((x ^^^ (x + y)) &&& (y ^^^ (x + y))).msb = true := by
  rw [bitVec_saddOverflow_iff_msb, msb_and, msb_xor, msb_xor]
  cases x.msb <;> cases y.msb <;> cases (x + y).msb <;> decide

private theorem saddOverflow_aux (M : ℕ) (hM : 0 < M) (x y s : ℕ)
    (hx : x < 2 * M) (hy : y < 2 * M) (hs : s = (x + y) % (2 * M)) :
    ((M ≤ x ↔ M ≤ y) ∧ ¬ (M ≤ s ↔ M ≤ x)) ↔
      ((if M ≤ x then (x : ℤ) - 2 * M else (x : ℤ)) +
       (if M ≤ y then (y : ℤ) - 2 * M else (y : ℤ)) ≠
       (if M ≤ s then (s : ℤ) - 2 * M else (s : ℤ))) := by
  by_cases hsum : x + y < 2 * M
  · have h : s = x + y := by rw [hs, Nat.mod_eq_of_lt hsum]
    subst h
    by_cases a : M ≤ x <;> by_cases b : M ≤ y <;> by_cases c : M ≤ x + y <;>
      simp [a, b, c] <;> omega
  · have hge : 2 * M ≤ x + y := by omega
    have h : s = x + y - 2 * M := by rw [hs, mod_two_mul_of_ge hge (by omega)]
    have hs_iff : M ≤ s ↔ 3 * M ≤ x + y := by rw [h]; omega
    have hs_int : (s : ℤ) = (x : ℤ) + (y : ℤ) - 2 * (M : ℤ) := by rw [h]; omega
    simp only [hs_iff, hs_int]
    by_cases a : M ≤ x <;> by_cases b : M ≤ y <;> by_cases c : 3 * M ≤ x + y <;>
      simp [a, b, c] <;> omega

/-- Signed addition overflow holds (`0 < w`) if and only if two's-complement integer addition does
not agree with exact integer addition: `x.toInt + y.toInt ≠ (x + y).toInt`. -/
theorem bitVec_saddOverflow_iff_toInt_ne {w : ℕ} (hw : 0 < w) (x y : BitVec w) :
    BitVec.saddOverflow x y = true ↔ x.toInt + y.toInt ≠ (x + y).toInt := by
  rw [bitVec_saddOverflow_iff_msb, BitVec.toInt_eq_msb_cond x, BitVec.toInt_eq_msb_cond y,
    BitVec.toInt_eq_msb_cond (x + y)]
  set M := 2 ^ (w - 1)
  have h2w : 2 ^ w = 2 * M := by
    conv_lhs => rw [show w = (w - 1) + 1 by omega, pow_succ']
  have hM : 0 < M := Nat.two_pow_pos _
  have hx_lt : x.toNat < 2 * M := h2w ▸ x.isLt
  have hy_lt : y.toNat < 2 * M := h2w ▸ y.isLt
  have hadd : (x + y).toNat = (x.toNat + y.toNat) % (2 * M) := by
    rw [BitVec.toNat_add, h2w]
  simp only [BitVec.msb_eq_decide, decide_eq_true_eq, ne_eq, decide_eq_decide, h2w,
    Nat.cast_mul, Nat.cast_ofNat]
  exact saddOverflow_aux M hM x.toNat y.toNat (x + y).toNat hx_lt hy_lt hadd

/-- Four-way equivalence characterizing signed addition overflow (`0 < w`). -/
theorem bitVec_saddOverflow_tfae {w : ℕ} (hw : 0 < w) (x y : BitVec w) :
    List.TFAE [BitVec.saddOverflow x y = true,
      x.toInt + y.toInt ≠ (x + y).toInt,
      x.msb = y.msb ∧ (x + y).msb ≠ x.msb,
      ((x ^^^ (x + y)) &&& (y ^^^ (x + y))).msb = true] := by
  tfae_have 1 ↔ 2 := bitVec_saddOverflow_iff_toInt_ne hw x y
  tfae_have 1 ↔ 3 := bitVec_saddOverflow_iff_msb x y
  tfae_have 1 ↔ 4 := bitVec_saddOverflow_iff_xorAndMsb x y
  tfae_finish

/-- When signed addition does not overflow (`0 < w`), two's-complement addition agrees with
exact integer addition. -/
theorem bitVec_toInt_add_eq_of_saddOverflow_false {w : ℕ} (hw : 0 < w) {x y : BitVec w}
    (h : BitVec.saddOverflow x y = false) : (x + y).toInt = x.toInt + y.toInt := by
  have hne : ¬ (BitVec.saddOverflow x y = true) := by simp [h]
  rw [bitVec_saddOverflow_iff_toInt_ne hw x y] at hne
  exact (not_not.mp hne).symm

/-! ### Bit-vector population count and Hamming distance -/

/-- Population count (binary Hamming weight) of `x : BitVec w`, defined via
`PaperLib.Data.Nat.Popcount` as `x.toNat.popcount`. -/
def bitVecPopcount {w : ℕ} (x : BitVec w) : ℕ := x.toNat.popcount

/-- Unapplied definitional equality for `bitVecPopcount`. -/
theorem bitVecPopcount_def (w : ℕ) :
    (bitVecPopcount (w := w)) = fun x ↦ x.toNat.popcount := by rfl

/-- `bitVecPopcount` equals `x.toNat.popcount`. -/
theorem bitVecPopcount_eq_toNat_popcount {w : ℕ} (x : BitVec w) :
    bitVecPopcount x = x.toNat.popcount := by rfl

/-- `bitVecPopcount` equals the number of indices `i : Fin w` where `x.getLsbD i.1 = true`. -/
theorem bitVecPopcount_eq_card_filter_fin {w : ℕ} (x : BitVec w) :
    bitVecPopcount x =
      ((Finset.univ : Finset (Fin w)).filter fun i ↦ x.getLsbD i.1 = true).card := by
  rw [bitVecPopcount_eq_toNat_popcount, Nat.popcount_def]
  symm
  refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices]
    simpa [BitVec.getLsbD] using hi
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro j hj
    rw [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices] at hj
    have hlt : j < w := by
      by_contra hge
      have hge' : w ≤ j := Nat.le_of_not_lt hge
      have hpow : 2 ^ w ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hge'
      have hx := Nat.ge_two_pow_of_testBit hj
      have _hxlt := x.isLt
      omega
    exact ⟨⟨j, hlt⟩, by simpa [BitVec.getLsbD] using hj, rfl⟩

/-- The population count of `0#w` is `0`. -/
@[simp]
theorem bitVecPopcount_zero {w : ℕ} : bitVecPopcount 0#w = 0 := by
  simp [bitVecPopcount_eq_toNat_popcount]

/-- The population count of `BitVec.allOnes w` equals `w`. -/
@[simp]
theorem bitVecPopcount_allOnes (w : ℕ) : bitVecPopcount (BitVec.allOnes w) = w := by
  rw [bitVecPopcount_eq_toNat_popcount, BitVec.toNat_allOnes, Nat.popcount_two_pow_sub_one]

/-- Complementary population count identity:
`bitVecPopcount (~~~x) + bitVecPopcount x = w`. -/
theorem bitVecPopcount_not_add {w : ℕ} (x : BitVec w) :
    bitVecPopcount (~~~x) + bitVecPopcount x = w := by
  rw [bitVecPopcount_eq_toNat_popcount, bitVecPopcount_eq_toNat_popcount, BitVec.toNat_not]
  exact Nat.popcount_two_pow_sub_one_sub x.isLt

/-- Bitwise complement population count: `bitVecPopcount (~~~x) = w - bitVecPopcount x`. -/
theorem bitVecPopcount_not {w : ℕ} (x : BitVec w) :
    bitVecPopcount (~~~x) = w - bitVecPopcount x := by
  have h := bitVecPopcount_not_add x
  omega

/-- The population count of `x : BitVec w` never exceeds the bit-width `w`. -/
theorem bitVecPopcount_le_width {w : ℕ} (x : BitVec w) : bitVecPopcount x ≤ w := by
  have h := bitVecPopcount_not_add x
  omega

/-- The population count of `x : BitVec w` vanishes if and only if `x = 0`. -/
@[simp]
theorem bitVecPopcount_eq_zero_iff {w : ℕ} {x : BitVec w} :
    bitVecPopcount x = 0 ↔ x = 0 := by
  rw [bitVecPopcount_eq_toNat_popcount, Nat.popcount_eq_zero_iff]
  constructor
  · intro h
    apply BitVec.toNat_injective
    simpa using h
  · intro h
    simp [h]

/-- The population count of `x : BitVec w` is positive if and only if `x ≠ 0#w`. -/
theorem bitVecPopcount_pos_iff {w : ℕ} {x : BitVec w} :
    0 < bitVecPopcount x ↔ x ≠ 0#w := by
  rw [Nat.pos_iff_ne_zero, ne_eq, bitVecPopcount_eq_zero_iff, BitVec.ofNat_eq_ofNat]

/-- Symmetric-difference identity for bit-vector population count:
`bitVecPopcount (x ^^^ y) + 2 * bitVecPopcount (x &&& y) = bitVecPopcount x + bitVecPopcount y`. -/
theorem bitVecPopcount_xor_add_two_mul_and {w : ℕ} (x y : BitVec w) :
    bitVecPopcount (x ^^^ y) + 2 * bitVecPopcount (x &&& y) =
      bitVecPopcount x + bitVecPopcount y := by
  simp only [bitVecPopcount_eq_toNat_popcount, BitVec.toNat_xor, BitVec.toNat_and]
  exact Nat.popcount_xor_add_two_mul_popcount_land x.toNat y.toNat

/-- Modular valuation identity for bit-vector population count:
`bitVecPopcount (x ||| y) + bitVecPopcount (x &&& y) = bitVecPopcount x + bitVecPopcount y`. -/
theorem bitVecPopcount_or_add_and {w : ℕ} (x y : BitVec w) :
    bitVecPopcount (x ||| y) + bitVecPopcount (x &&& y) =
      bitVecPopcount x + bitVecPopcount y := by
  simp only [bitVecPopcount_eq_toNat_popcount, BitVec.toNat_or, BitVec.toNat_and]
  exact Nat.popcount_lor_add_popcount_land x.toNat y.toNat

/-- Every in-range shifted unit bit `1#w <<< k` (`k < w`) has population count `1`. -/
theorem bitVecPopcount_one_shiftLeft {w k : ℕ} (hk : k < w) :
    bitVecPopcount (1#w <<< k) = 1 := by
  rw [bitVecPopcount_eq_toNat_popcount, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have h1 : 1 < 2 ^ w := by
    calc 1 < 2 ^ 1 := by omega
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : 2 ^ k < 2 ^ w := Nat.pow_lt_pow_right (by omega) hk
  rw [Nat.mod_eq_of_lt h1, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt hpow, Nat.popcount_two_pow]

/-- Hamming distance between `x, y : BitVec w`, defined as `bitVecPopcount (x ^^^ y)`. -/
def bitVecHammingDist {w : ℕ} (x y : BitVec w) : ℕ := bitVecPopcount (x ^^^ y)

/-- Definitional expansion of `bitVecHammingDist`. -/
theorem bitVecHammingDist_def {w : ℕ} (x y : BitVec w) :
    bitVecHammingDist x y = bitVecPopcount (x ^^^ y) := by rfl

/-- `bitVecHammingDist` agrees with `Nat.bitHammingDist` on `.toNat`. -/
theorem bitVecHammingDist_eq_toNat_bitHammingDist {w : ℕ} (x y : BitVec w) :
    bitVecHammingDist x y = Nat.bitHammingDist x.toNat y.toNat := by
  rw [bitVecHammingDist_def, bitVecPopcount_eq_toNat_popcount, BitVec.toNat_xor,
    Nat.bitHammingDist_def]

/-- Hamming distance from any bit-vector to itself is `0`. -/
@[simp]
theorem bitVecHammingDist_self {w : ℕ} (x : BitVec w) : bitVecHammingDist x x = 0 := by
  simp [bitVecHammingDist_def]

/-- Hamming distance from `0#w` to `x` equals `bitVecPopcount x`. -/
@[simp]
theorem bitVecHammingDist_zero_left {w : ℕ} (x : BitVec w) :
    bitVecHammingDist 0#w x = bitVecPopcount x := by
  simp [bitVecHammingDist_def]

/-- Hamming distance from `x` to `0#w` equals `bitVecPopcount x`. -/
@[simp]
theorem bitVecHammingDist_zero_right {w : ℕ} (x : BitVec w) :
    bitVecHammingDist x 0#w = bitVecPopcount x := by
  simp [bitVecHammingDist_def]

/-- Symmetry of bit-vector Hamming distance. -/
theorem bitVecHammingDist_comm {w : ℕ} (x y : BitVec w) :
    bitVecHammingDist x y = bitVecHammingDist y x := by
  rw [bitVecHammingDist_def, bitVecHammingDist_def, BitVec.xor_comm]

/-- Hamming distance vanishes if and only if the two bit-vectors are equal. -/
@[simp]
theorem bitVecHammingDist_eq_zero_iff {w : ℕ} {x y : BitVec w} :
    bitVecHammingDist x y = 0 ↔ x = y := by
  rw [bitVecHammingDist_eq_toNat_bitHammingDist, Nat.bitHammingDist_eq_zero_iff]
  exact ⟨fun h ↦ BitVec.toNat_injective h, fun h ↦ congrArg BitVec.toNat h⟩

/-- Triangle inequality for bit-vector Hamming distance. -/
theorem bitVecHammingDist_triangle {w : ℕ} (x y z : BitVec w) :
    bitVecHammingDist x z ≤ bitVecHammingDist x y + bitVecHammingDist y z := by
  simp only [bitVecHammingDist_eq_toNat_bitHammingDist]
  exact Nat.bitHammingDist_triangle x.toNat y.toNat z.toNat

/-- Left XOR-translation invariance of bit-vector Hamming distance. -/
@[simp]
theorem bitVecHammingDist_xor_left {w : ℕ} (z x y : BitVec w) :
    bitVecHammingDist (z ^^^ x) (z ^^^ y) = bitVecHammingDist x y := by
  simp only [bitVecHammingDist_eq_toNat_bitHammingDist, BitVec.toNat_xor]
  exact Nat.bitHammingDist_xor_left z.toNat x.toNat y.toNat

/-- Right XOR-translation invariance of bit-vector Hamming distance. -/
@[simp]
theorem bitVecHammingDist_xor_right {w : ℕ} (x y z : BitVec w) :
    bitVecHammingDist (x ^^^ z) (y ^^^ z) = bitVecHammingDist x y := by
  simp only [bitVecHammingDist_eq_toNat_bitHammingDist, BitVec.toNat_xor]
  exact Nat.bitHammingDist_xor_right x.toNat y.toNat z.toNat

/-! ### Binary-reflected Gray code, log-depth inverse, and unit-step property -/

/-- Binary-reflected Gray code encoder on `BitVec w`: `x ↦ x ^^^ (x >>> 1)`. -/
def bitVecToGray {w : ℕ} (x : BitVec w) : BitVec w := x ^^^ (x >>> 1)

/-- Definitional expansion of `bitVecToGray`. -/
theorem bitVecToGray_def {w : ℕ} (x : BitVec w) : bitVecToGray x = x ^^^ (x >>> 1) := by rfl

/-- The Gray code of `0#w` is `0#w`. -/
@[simp]
theorem bitVecToGray_zero {w : ℕ} : bitVecToGray 0#w = 0#w := by
  simp [bitVecToGray_def]

/-- `bitVecToGray` is linear over bitwise exclusive-or. -/
@[simp]
theorem bitVecToGray_xor {w : ℕ} (x y : BitVec w) :
    bitVecToGray (x ^^^ y) = bitVecToGray x ^^^ bitVecToGray y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [bitVecToGray_def, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  cases x.getLsbD i <;> cases y.getLsbD i <;>
    cases x.getLsbD (1 + i) <;> cases y.getLsbD (1 + i) <;> rfl

/-- Bit-level formula for `bitVecToGray`: bit `i` of `bitVecToGray x` is
`x.getLsbD i ^^ x.getLsbD (i + 1)`. -/
@[simp]
theorem bitVecToGray_getLsbD {w : ℕ} (x : BitVec w) (i : ℕ) :
    (bitVecToGray x).getLsbD i = (x.getLsbD i ^^ x.getLsbD (i + 1)) := by
  rw [bitVecToGray_def, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, Nat.add_comm 1 i]

/-- Log-depth prefix-XOR iteration for Gray-to-binary decoding: applies `h ↦ h ^^^ (h >>> 2 ^ j)`
for `j = 0, ..., k - 1`. -/
@[expose] def bitVecGrayPrefixXor {w : ℕ} : ℕ → BitVec w → BitVec w
  | 0, g => g
  | k + 1, g =>
    let h := bitVecGrayPrefixXor k g
    h ^^^ (h >>> 2 ^ k)

/-- Base case of `bitVecGrayPrefixXor`. -/
@[simp]
theorem bitVecGrayPrefixXor_zero {w : ℕ} (g : BitVec w) :
    bitVecGrayPrefixXor 0 g = g := by rfl

/-- Recursive step of `bitVecGrayPrefixXor`. -/
theorem bitVecGrayPrefixXor_succ {w : ℕ} (k : ℕ) (g : BitVec w) :
    bitVecGrayPrefixXor (k + 1) g =
      bitVecGrayPrefixXor k g ^^^ (bitVecGrayPrefixXor k g >>> 2 ^ k) := by rfl

private theorem ushiftRight_xor {w : ℕ} (x y : BitVec w) (s : ℕ) :
    (x ^^^ y) >>> s = (x >>> s) ^^^ (y >>> s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]

private theorem ushiftRight_ushiftRight {w : ℕ} (x : BitVec w) (a b : ℕ) :
    (x >>> a) >>> b = x >>> (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp [BitVec.getLsbD_ushiftRight, Nat.add_assoc]

private theorem ushiftRight_eq_zero_of_le {w n : ℕ} (hn : w ≤ n) (x : BitVec w) :
    x >>> n = 0#w := by
  apply BitVec.toNat_injective
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_zero, Nat.shiftRight_eq_div_pow]
  have hlt : x.toNat < 2 ^ n :=
    lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hn)
  exact Nat.div_eq_of_lt hlt

/-- `bitVecGrayPrefixXor k` is linear over bitwise exclusive-or. -/
@[simp]
theorem bitVecGrayPrefixXor_xor {w : ℕ} (k : ℕ) (x y : BitVec w) :
    bitVecGrayPrefixXor k (x ^^^ y) = bitVecGrayPrefixXor k x ^^^ bitVecGrayPrefixXor k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bitVecGrayPrefixXor_succ, ih, ushiftRight_xor, bitVecGrayPrefixXor_succ,
      bitVecGrayPrefixXor_succ]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor]
    cases (bitVecGrayPrefixXor k x).getLsbD i <;>
      cases (bitVecGrayPrefixXor k y).getLsbD i <;>
      cases (bitVecGrayPrefixXor k x >>> 2 ^ k).getLsbD i <;>
      cases (bitVecGrayPrefixXor k y >>> 2 ^ k).getLsbD i <;> rfl

/-- `bitVecGrayPrefixXor k` commutes with logical right shifts. -/
theorem bitVecGrayPrefixXor_ushiftRight {w : ℕ} (k s : ℕ) (g : BitVec w) :
    bitVecGrayPrefixXor k (g >>> s) = bitVecGrayPrefixXor k g >>> s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bitVecGrayPrefixXor_succ, ih, bitVecGrayPrefixXor_succ, ushiftRight_xor,
      ushiftRight_ushiftRight, ushiftRight_ushiftRight, Nat.add_comm s (2 ^ k)]

/-- Telescoping prefix-XOR identity on Gray codes:
`bitVecGrayPrefixXor k (bitVecToGray x) = x ^^^ (x >>> 2 ^ k)`. -/
theorem bitVecGrayPrefixXor_bitVecToGray {w : ℕ} (k : ℕ) (x : BitVec w) :
    bitVecGrayPrefixXor k (bitVecToGray x) = x ^^^ (x >>> 2 ^ k) := by
  induction k with
  | zero => simp [bitVecToGray_def]
  | succ k ih =>
    rw [bitVecGrayPrefixXor_succ, ih, ushiftRight_xor, ushiftRight_ushiftRight,
      show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [pow_succ, Nat.mul_two]]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor]
    cases x.getLsbD i <;> cases (x >>> 2 ^ k).getLsbD i <;>
      cases (x >>> 2 ^ (k + 1)).getLsbD i <;> rfl

/-- Dual telescoping identity applying `bitVecToGray` after `bitVecGrayPrefixXor k`:
`bitVecToGray (bitVecGrayPrefixXor k g) = g ^^^ (g >>> 2 ^ k)`. -/
theorem bitVecToGray_bitVecGrayPrefixXor {w : ℕ} (k : ℕ) (g : BitVec w) :
    bitVecToGray (bitVecGrayPrefixXor k g) = g ^^^ (g >>> 2 ^ k) := by
  rw [bitVecToGray_def, ← bitVecGrayPrefixXor_ushiftRight, ← bitVecGrayPrefixXor_xor,
    ← bitVecToGray_def, bitVecGrayPrefixXor_bitVecToGray]

/-- Explicit log-depth Gray-to-binary decoder on `BitVec w`. -/
def bitVecFromGray {w : ℕ} (g : BitVec w) : BitVec w :=
  bitVecGrayPrefixXor (Nat.log 2 w + 1) g

/-- Definitional expansion of `bitVecFromGray`. -/
theorem bitVecFromGray_def {w : ℕ} (g : BitVec w) :
    bitVecFromGray g = bitVecGrayPrefixXor (Nat.log 2 w + 1) g := by rfl

/-- `bitVecFromGray` is a left inverse to `bitVecToGray`. -/
@[simp]
theorem bitVecFromGray_bitVecToGray {w : ℕ} (x : BitVec w) :
    bitVecFromGray (bitVecToGray x) = x := by
  rw [bitVecFromGray_def, bitVecGrayPrefixXor_bitVecToGray]
  have hw : w ≤ 2 ^ (Nat.log 2 w + 1) :=
    le_of_lt (Nat.lt_pow_succ_log_self (by omega) w)
  rw [ushiftRight_eq_zero_of_le hw, BitVec.xor_zero]

/-- `bitVecFromGray` is a right inverse to `bitVecToGray`. -/
@[simp]
theorem bitVecToGray_bitVecFromGray {w : ℕ} (g : BitVec w) :
    bitVecToGray (bitVecFromGray g) = g := by
  rw [bitVecFromGray_def, bitVecToGray_bitVecGrayPrefixXor]
  have hw : w ≤ 2 ^ (Nat.log 2 w + 1) :=
    le_of_lt (Nat.lt_pow_succ_log_self (by omega) w)
  rw [ushiftRight_eq_zero_of_le hw, BitVec.xor_zero]

/-- The binary-reflected Gray code equivalence `BitVec w ≃ BitVec w`. -/
def bitVecGrayEquiv (w : ℕ) : BitVec w ≃ BitVec w where
  toFun := bitVecToGray
  invFun := bitVecFromGray
  left_inv := bitVecFromGray_bitVecToGray
  right_inv := bitVecToGray_bitVecFromGray

/-- Forward evaluation of `bitVecGrayEquiv`. -/
@[simp]
theorem bitVecGrayEquiv_apply (w : ℕ) (x : BitVec w) :
    bitVecGrayEquiv w x = bitVecToGray x := by rfl

/-- Inverse evaluation of `bitVecGrayEquiv`. -/
@[simp]
theorem bitVecGrayEquiv_symm_apply (w : ℕ) (g : BitVec w) :
    (bitVecGrayEquiv w).symm g = bitVecFromGray g := by rfl

/-- `bitVecToGray` is bijective on `BitVec w` for every width `w : ℕ`. -/
theorem bitVecToGray_bijective (w : ℕ) : Function.Bijective (bitVecToGray (w := w)) :=
  (bitVecGrayEquiv w).bijective

private theorem getLsbD_of_le {w i : ℕ} (x : BitVec w) (hi : w ≤ i) : x.getLsbD i = false := by
  cases h : x.getLsbD i
  · rfl
  · have hpow : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
    have hge := Nat.ge_two_pow_of_testBit (by simpa [BitVec.getLsbD] using h)
    have _hlt := x.isLt
    omega

private theorem carry_one_eq_decide {w : ℕ} (y : BitVec w) :
    ∀ i : ℕ, BitVec.carry i y (1#w) false =
      (decide (0 < i) && decide (0 < w) && decide (∀ j < i, y.getLsbD j = true))
  | 0 => by simp
  | i + 1 => by
    rw [BitVec.carry_succ]
    cases i with
    | zero =>
      simp only [BitVec.carry_zero, BitVec.getLsbD_one, decide_true, Bool.true_and,
        Nat.zero_lt_succ, Bool.atLeastTwo_false_right]
      by_cases hw : 0 < w
      · simp [hw]
      · simp [hw]
    | succ m =>
      have ih := carry_one_eq_decide y (m + 1)
      have hone : (1#w).getLsbD (m + 1) = false := by
        simp [BitVec.getLsbD_one]
      rw [hone, ih, Bool.atLeastTwo_false_mid]
      by_cases hw : 0 < w
      · simp only [hw, decide_true, Nat.zero_lt_succ, Bool.true_and]
        by_cases hprev : ∀ j < m + 1, y.getLsbD j = true
        · have hall : (∀ j < m + 2, y.getLsbD j = true) ↔ y.getLsbD (m + 1) = true := by
            constructor
            · intro h; exact h (m + 1) (Nat.lt_succ_self _)
            · intro h j hj
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
              · exact hprev j hlt
              · exact h
          rw [decide_eq_true hprev, Bool.and_true]
          cases hbit : y.getLsbD (m + 1)
          · have hnot : ¬ (∀ j < m + 2, y.getLsbD j = true) := fun h ↦ by
              have hb := hall.mp h
              rw [hbit] at hb
              cases hb
            rw [decide_eq_false hnot]
          · rw [decide_eq_true (hall.mpr hbit)]
        · have hnall : ¬ (∀ j < m + 2, y.getLsbD j = true) := fun h ↦
            hprev fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
          rw [decide_eq_false hprev, decide_eq_false hnall, Bool.and_false]
      · simp [hw]

private theorem xor_add_one_getLsbD {w : ℕ} (y : BitVec w) (i : ℕ) :
    (y ^^^ (y + 1#w)).getLsbD i =
      (decide (i < w) && decide (∀ j < i, y.getLsbD j = true)) := by
  by_cases hi : i < w
  · rw [BitVec.getLsbD_xor, BitVec.getLsbD_add hi, carry_one_eq_decide]
    cases i with
    | zero =>
      simp [hi]
    | succ m =>
      have hw : 0 < w := lt_of_le_of_lt (Nat.zero_le _) hi
      simp [hi, hw]
  · have h1 : y.getLsbD i = false := getLsbD_of_le y (Nat.le_of_not_lt hi)
    have h2 : (y + 1#w).getLsbD i = false :=
      getLsbD_of_le (y + 1#w) (Nat.le_of_not_lt hi)
    simp [BitVec.getLsbD_xor, h1, h2, hi]

private theorem one_shiftLeft_getLsbD {w k i : ℕ} (hk : k < w) :
    (1#w <<< k).getLsbD i = decide (i = k) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hi : i < w
  · by_cases hlt : i < k
    · have hne : i ≠ k := Nat.ne_of_lt hlt
      simp [hi, hlt, hne]
    · have _hle : k ≤ i := Nat.le_of_not_lt hlt
      rw [BitVec.getLsbD_one]
      have hw : 0 < w := lt_of_le_of_lt (Nat.zero_le _) hk
      have hsub : i - k = 0 ↔ i = k := by omega
      simp [hi, hlt, hw, hsub]
  · have hne : i ≠ k := fun h ↦ hi (h ▸ hk)
    simp [hi, hne]

/-- Adjacent Gray-code XOR is always a single-bit unit vector `1#w <<< k.1`, including the
wrap-around step from `BitVec.allOnes w` to `0#w`. -/
theorem bitVecToGray_xor_add_one_eq_one_shiftLeft {w : ℕ} (hw : 0 < w) (x : BitVec w) :
    ∃ k : Fin w, bitVecToGray x ^^^ bitVecToGray (x + 1#w) = 1#w <<< k.1 := by
  let S : Finset ℕ := (Finset.range w).filter fun i ↦ decide (∀ j < i, x.getLsbD j = true)
  have h0 : 0 ∈ S := by simp [S, hw]
  have hne : S.Nonempty := ⟨0, h0⟩
  let k := S.max' hne
  have hk_mem : k ∈ S := Finset.max'_mem S hne
  have hk_lt : k < w := (Finset.mem_filter.mp hk_mem).1 |> Finset.mem_range.mp
  have hk_all : ∀ j < k, x.getLsbD j = true := by
    simpa [S] using (Finset.mem_filter.mp hk_mem).2
  have hk_not_succ : ¬ (k + 1 < w ∧ ∀ j < k + 1, x.getLsbD j = true) := by
    intro ⟨hlt, hall⟩
    have hmem : k + 1 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hlt, decide_eq_true hall⟩
    have hle : k + 1 ≤ k := Finset.le_max' S (k + 1) hmem
    omega
  refine ⟨⟨k, hk_lt⟩, ?_⟩
  rw [← bitVecToGray_xor]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bitVecToGray_getLsbD, xor_add_one_getLsbD, xor_add_one_getLsbD,
    one_shiftLeft_getLsbD hk_lt]
  by_cases hik : i = k
  · subst hik
    rw [decide_eq_true hk_lt, Bool.true_and, decide_eq_true hk_all, decide_eq_true rfl]
    by_cases hlt1 : k + 1 < w
    · have hfalse : ¬ (∀ j < k + 1, x.getLsbD j = true) := fun h ↦ hk_not_succ ⟨hlt1, h⟩
      rw [decide_eq_true hlt1, Bool.true_and, decide_eq_false hfalse]
      rfl
    · rw [decide_eq_false hlt1, Bool.false_and]
      rfl
  · rw [decide_eq_false hik]
    rcases Nat.lt_or_gt_of_ne hik with hlt | hgt
    · have h1 : i < w := lt_trans hlt hk_lt
      have h2 : i + 1 ≤ k := hlt
      have h3 : i + 1 < w := lt_of_le_of_lt h2 hk_lt
      have ha1 : ∀ j < i, x.getLsbD j = true := fun j hj ↦ hk_all j (lt_trans hj hlt)
      have ha2 : ∀ j < i + 1, x.getLsbD j = true := fun j hj ↦ hk_all j (lt_of_lt_of_le hj h2)
      rw [decide_eq_true h1, decide_eq_true h3, decide_eq_true ha1, decide_eq_true ha2]
      rfl
    · have hle1 : k + 1 ≤ i := hgt
      have hle2 : k + 1 ≤ i + 1 := Nat.le_succ_of_le hle1
      have hfalse1 : ¬ (i < w ∧ ∀ j < i, x.getLsbD j = true) := fun ⟨hiw, hall⟩ ↦
        hk_not_succ ⟨lt_of_le_of_lt hle1 hiw, fun j hj ↦ hall j (lt_of_lt_of_le hj hle1)⟩
      have hfalse2 : ¬ (i + 1 < w ∧ ∀ j < i + 1, x.getLsbD j = true) := fun ⟨hiw, hall⟩ ↦
        hk_not_succ ⟨lt_of_le_of_lt hle2 hiw, fun j hj ↦ hall j (lt_of_lt_of_le hj hle2)⟩
      by_cases hiw : i < w <;> by_cases hiw1 : i + 1 < w
      · have g1 : ¬ (∀ j < i, x.getLsbD j = true) := fun h ↦ hfalse1 ⟨hiw, h⟩
        have g2 : ¬ (∀ j < i + 1, x.getLsbD j = true) := fun h ↦ hfalse2 ⟨hiw1, h⟩
        rw [decide_eq_true hiw, decide_eq_true hiw1, decide_eq_false g1, decide_eq_false g2]
        rfl
      · have g1 : ¬ (∀ j < i, x.getLsbD j = true) := fun h ↦ hfalse1 ⟨hiw, h⟩
        rw [decide_eq_true hiw, decide_eq_false hiw1, decide_eq_false g1, Bool.false_and]
        rfl
      · omega
      · rw [decide_eq_false hiw, decide_eq_false hiw1, Bool.false_and, Bool.false_and]
        rfl

/-- Bijectivity and unit-Hamming step property of the binary-reflected Gray code (`0 < w`),
including the modular wrap-around transition `BitVec.allOnes w ↦ 0#w`. -/
theorem bitVec_binaryToGray_bijective_hammingOne {w : ℕ} (hw : 0 < w) :
    Function.Bijective (bitVecToGray (w := w)) ∧
      ∀ x : BitVec w, bitVecPopcount (bitVecToGray x ^^^ bitVecToGray (x + 1#w)) = 1 := by
  refine ⟨bitVecToGray_bijective w, fun x ↦ ?_⟩
  rcases bitVecToGray_xor_add_one_eq_one_shiftLeft hw x with ⟨k, hk⟩
  rw [hk]
  exact bitVecPopcount_one_shiftLeft k.2

/-! ### Kernighan's lowest-set-bit recurrence and power-of-two classification -/

/-- Bitwise clearing of the lowest set bit: `x &&& (x - 1#w)`. -/
def bitVecClearLowest {w : ℕ} (x : BitVec w) : BitVec w := x &&& (x - 1#w)

/-- Definitional expansion of `bitVecClearLowest`. -/
theorem bitVecClearLowest_def {w : ℕ} (x : BitVec w) :
    bitVecClearLowest x = x &&& (x - 1#w) := by rfl

/-- Clearing the lowest set bit of `0#w` yields `0#w`. -/
@[simp]
theorem bitVecClearLowest_zero {w : ℕ} : bitVecClearLowest 0#w = 0#w := by
  simp [bitVecClearLowest_def]

/-- Bitwise isolation of the lowest set bit: `x &&& (-x)`. -/
def bitVecLowestSetBit {w : ℕ} (x : BitVec w) : BitVec w := x &&& (-x)

/-- Definitional expansion of `bitVecLowestSetBit`. -/
theorem bitVecLowestSetBit_def {w : ℕ} (x : BitVec w) :
    bitVecLowestSetBit x = x &&& (-x) := by rfl

/-- Isolating the lowest set bit of `0#w` yields `0#w`. -/
@[simp]
theorem bitVecLowestSetBit_zero {w : ℕ} : bitVecLowestSetBit 0#w = 0#w := by
  simp [bitVecLowestSetBit_def]

private theorem sub_one_getLsbD_lt_of_lowest {w : ℕ} {x : BitVec w} (k : Fin w)
    (hk_min : ∀ j < k.1, x.getLsbD j = false) :
    ∀ i : ℕ, i ≤ k.1 → ∀ j < i, (x - 1#w).getLsbD j = true := by
  intro i hik
  induction i with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
    intro j hj
    have hm_lt_k : m < k.1 := hik
    have hm_lt_w : m < w := lt_trans hm_lt_k k.2
    have hprev : ∀ t < m, (x - 1#w).getLsbD t = true := ih (le_of_lt hm_lt_k)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact hprev j hlt
    · rw [heq]
      have hstep := xor_add_one_getLsbD (x - 1#w) m
      rw [sub_add_cancel, BitVec.getLsbD_xor] at hstep
      have hrhs : (decide (m < w) && decide (∀ t < m, (x - 1#w).getLsbD t = true)) = true := by
        rw [decide_eq_true hm_lt_w, decide_eq_true hprev, Bool.true_and]
      rw [hrhs, hk_min m hm_lt_k] at hstep
      cases hbit : (x - 1#w).getLsbD m
      · rw [hbit] at hstep
        cases hstep
      · rfl

private theorem sub_one_getLsbD_eq_of_lowest {w : ℕ} {x : BitVec w} (k : Fin w)
    (hk_true : x.getLsbD k.1 = true) (hk_min : ∀ j < k.1, x.getLsbD j = false) :
    (x - 1#w).getLsbD k.1 = false := by
  have hstep := xor_add_one_getLsbD (x - 1#w) k.1
  rw [sub_add_cancel, BitVec.getLsbD_xor] at hstep
  have hprev := sub_one_getLsbD_lt_of_lowest k hk_min k.1 le_rfl
  have hrhs : (decide (k.1 < w) && decide (∀ t < k.1, (x - 1#w).getLsbD t = true)) = true := by
    rw [decide_eq_true k.2, decide_eq_true hprev, Bool.true_and]
  rw [hrhs, hk_true] at hstep
  cases hbit : (x - 1#w).getLsbD k.1
  · rfl
  · rw [hbit] at hstep
    cases hstep

private theorem sub_one_getLsbD_gt_of_lowest {w : ℕ} {x : BitVec w} (k : Fin w)
    (hk_true : x.getLsbD k.1 = true) (hk_min : ∀ j < k.1, x.getLsbD j = false)
    {i : ℕ} (hki : k.1 < i) :
    (x - 1#w).getLsbD i = x.getLsbD i := by
  have hstep := xor_add_one_getLsbD (x - 1#w) i
  rw [sub_add_cancel, BitVec.getLsbD_xor] at hstep
  have hfalse : (x - 1#w).getLsbD k.1 = false := sub_one_getLsbD_eq_of_lowest k hk_true hk_min
  have hnot : ¬ (∀ t < i, (x - 1#w).getLsbD t = true) := fun hall ↦ by
    have h1 := hall k.1 hki
    rw [hfalse] at h1
    cases h1
  have hrhs : (decide (i < w) && decide (∀ t < i, (x - 1#w).getLsbD t = true)) = false := by
    rw [decide_eq_false hnot, Bool.and_false]
  rw [hrhs] at hstep
  cases h1 : (x - 1#w).getLsbD i <;> cases h2 : x.getLsbD i <;> simp [h1, h2] at hstep ⊢

private theorem exists_lowest_set_bit {w : ℕ} {x : BitVec w} (hx : x ≠ 0#w) :
    ∃ k : Fin w, x.getLsbD k.1 = true ∧ ∀ j < k.1, x.getLsbD j = false := by
  have hne : ((Finset.univ : Finset (Fin w)).filter fun i ↦ x.getLsbD i.1 = true).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hx
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hnotin : (⟨i, hi⟩ : Fin w) ∉
        (Finset.univ : Finset (Fin w)).filter fun j ↦ x.getLsbD j.1 = true := by
      rw [hemp]
      simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnotin
    rw [BitVec.getLsbD_zero]
    cases hbit : x.getLsbD i
    · rfl
    · exact absurd hbit hnotin
  let T := (Finset.univ : Finset (Fin w)).filter fun i ↦ x.getLsbD i.1 = true
  let k := T.min' hne
  have hk_mem : k ∈ T := Finset.min'_mem T hne
  have hk_true : x.getLsbD k.1 = true := (Finset.mem_filter.mp hk_mem).2
  refine ⟨k, hk_true, fun j hj ↦ ?_⟩
  have hjw : j < w := lt_trans hj k.2
  by_contra hfalse
  have htrue : x.getLsbD j = true := by
    cases hb : x.getLsbD j
    · exact absurd hb hfalse
    · rfl
  have hmem : (⟨j, hjw⟩ : Fin w) ∈ T := by
    simp [T, htrue]
  have hle : k ≤ ⟨j, hjw⟩ := Finset.min'_le T ⟨j, hjw⟩ hmem
  exact Nat.not_le_of_gt hj hle

private theorem lowestSetBit_eq_one_shiftLeft_of_ne_zero {w : ℕ} {x : BitVec w} (hx : x ≠ 0#w) :
    ∃ k : Fin w, bitVecLowestSetBit x = 1#w <<< k.1 := by
  rcases exists_lowest_set_bit hx with ⟨k, hk_true, hk_min⟩
  refine ⟨k, ?_⟩
  rw [bitVecLowestSetBit_def, ← bitVec_not_sub_one_eq_neg]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, one_shiftLeft_getLsbD k.2, decide_eq_true hi,
    Bool.true_and]
  rcases Nat.lt_trichotomy i k.1 with hlt | rfl | hgt
  · have hne : i ≠ k.1 := Nat.ne_of_lt hlt
    rw [hk_min i hlt, decide_eq_false hne]
    rfl
  · have hsub := sub_one_getLsbD_eq_of_lowest k hk_true hk_min
    rw [hk_true, hsub, decide_eq_true rfl]
    rfl
  · have hne : i ≠ k.1 := Nat.ne_of_gt hgt
    have heq := sub_one_getLsbD_gt_of_lowest k hk_true hk_min hgt
    rw [heq, decide_eq_false hne]
    cases x.getLsbD i <;> rfl

/-- Clearing and isolating the lowest set bit have disjoint bitwise supports:
`(x &&& (x - 1#w)) &&& (x &&& (-x)) = 0#w`. -/
@[simp]
theorem bitVecClearLowest_and_lowestSetBit {w : ℕ} (x : BitVec w) :
    (x &&& (x - 1#w)) &&& (x &&& (-x)) = 0#w := by
  rw [← bitVec_not_sub_one_eq_neg]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  have hz : (0#w : BitVec w).getLsbD i = false := by simp [BitVec.getLsbD]
  rw [hz]
  cases x.getLsbD i <;> cases (x - 1#w).getLsbD i <;> rfl

/-- Clearing and isolating the lowest set bit partition `x` under exclusive-or:
`(x &&& (x - 1#w)) ^^^ (x &&& (-x)) = x`. -/
theorem bitVecClearLowest_xor_lowestSetBit {w : ℕ} (x : BitVec w) :
    (x &&& (x - 1#w)) ^^^ (x &&& (-x)) = x := by
  rw [← bitVec_not_sub_one_eq_neg]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases x.getLsbD i <;> cases (x - 1#w).getLsbD i <;> rfl

/-- Clearing and isolating the lowest set bit partition `x` additively:
`(x &&& (x - 1#w)) + (x &&& (-x)) = x`. -/
theorem bitVecClearLowest_add_lowestSetBit {w : ℕ} (x : BitVec w) :
    (x &&& (x - 1#w)) + (x &&& (-x)) = x := by
  rw [bitVec_addEqXorPlusDoubleCarry_identity, bitVecClearLowest_xor_lowestSetBit,
    bitVecClearLowest_and_lowestSetBit]
  simp

/-- For every nonzero bit-vector `x ≠ 0#w`, isolating its lowest set bit yields population count
`1`: `bitVecPopcount (x &&& (-x)) = 1`. -/
theorem bitVecPopcount_lowestSetBit_of_ne_zero {w : ℕ} {x : BitVec w} (hx : x ≠ 0#w) :
    bitVecPopcount (x &&& (-x)) = 1 := by
  rcases lowestSetBit_eq_one_shiftLeft_of_ne_zero hx with ⟨k, hk⟩
  rw [← bitVecLowestSetBit_def, hk]
  exact bitVecPopcount_one_shiftLeft k.2

/-- Isolating the lowest set bit yields `0#w` if and only if the input bit-vector is `0#w`. -/
@[simp]
theorem bitVecLowestSetBit_eq_zero_iff {w : ℕ} {x : BitVec w} :
    bitVecLowestSetBit x = 0#w ↔ x = 0#w := by
  constructor
  · intro h
    by_contra hx
    have hpop : bitVecPopcount (x &&& (-x)) = 1 := bitVecPopcount_lowestSetBit_of_ne_zero hx
    rw [← bitVecLowestSetBit_def, h, bitVecPopcount_zero] at hpop
    omega
  · intro h
    rw [h, bitVecLowestSetBit_zero]

/-- **Kernighan's lowest-set-bit recurrence** (additive form): for every nonzero `x : BitVec w`,
`bitVecPopcount (x &&& (x - 1#w)) + 1 = bitVecPopcount x`. -/
theorem bitVec_popcount_kernighanClearLowest_add_one {w : ℕ} {x : BitVec w} (hx : x ≠ 0#w) :
    bitVecPopcount (x &&& (x - 1#w)) + 1 = bitVecPopcount x := by
  have hsplit := bitVecPopcount_xor_add_two_mul_and (x &&& (x - 1#w)) (x &&& (-x))
  rw [bitVecClearLowest_xor_lowestSetBit, bitVecClearLowest_and_lowestSetBit,
    bitVecPopcount_zero, Nat.mul_zero, Nat.add_zero,
    bitVecPopcount_lowestSetBit_of_ne_zero hx] at hsplit
  exact hsplit.symm

/-- **Kernighan's lowest-set-bit recurrence**: clearing the lowest set bit via `x &&& (x - 1#w)`
decrements the population count by `1` whenever `x ≠ 0#w`. -/
theorem bitVec_popcount_kernighanClearLowest_rec {w : ℕ} {x : BitVec w} (hx : x ≠ 0#w) :
    bitVecPopcount (x &&& (x - 1#w)) = bitVecPopcount x - 1 := by
  have h := bitVec_popcount_kernighanClearLowest_add_one hx
  omega

/-- Power-of-two classification via population count: `x` is a shifted single bit `1#w <<< k.1`
if and only if `bitVecPopcount x = 1`. -/
theorem bitVec_isPowerOfTwo_iff_popcount_eq_one {w : ℕ} (x : BitVec w) :
    (∃ k : Fin w, x = 1#w <<< k.1) ↔ bitVecPopcount x = 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    exact bitVecPopcount_one_shiftLeft k.2
  · intro hpop
    rw [bitVecPopcount_eq_toNat_popcount, Nat.popcount_eq_one_iff] at hpop
    rcases hpop with ⟨j, hj⟩
    have hpow_lt : 2 ^ j < 2 ^ w := hj ▸ x.isLt
    have hj_lt : j < w := (Nat.pow_lt_pow_iff_right (by omega)).mp hpow_lt
    refine ⟨⟨j, hj_lt⟩, ?_⟩
    apply BitVec.toNat_injective
    rw [hj, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    have h1 : 1 < 2 ^ w := by
      calc 1 < 2 ^ 1 := by omega
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.mod_eq_of_lt h1, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt hpow_lt]

/-- Power-of-two classification via Kernighan's clearing trick:
`(∃ k : Fin w, x = 1#w <<< k.1) ↔ x ≠ 0#w ∧ x &&& (x - 1#w) = 0#w`. -/
theorem bitVec_isPowerOfTwo_iff_clearLowest_eq_zero {w : ℕ} (x : BitVec w) :
    (∃ k : Fin w, x = 1#w <<< k.1) ↔ x ≠ 0#w ∧ x &&& (x - 1#w) = 0#w := by
  have h0 : (0#w : BitVec w) = 0 := rfl
  constructor
  · intro hpow
    have hpop : bitVecPopcount x = 1 := (bitVec_isPowerOfTwo_iff_popcount_eq_one x).mp hpow
    have hx : x ≠ 0#w := by
      intro hzero
      rw [hzero, bitVecPopcount_zero] at hpop
      omega
    refine ⟨hx, ?_⟩
    have hrec := bitVec_popcount_kernighanClearLowest_rec hx
    rw [hpop] at hrec
    have hzero : bitVecPopcount (x &&& (x - 1#w)) = 0 := by omega
    rw [bitVecPopcount_eq_zero_iff] at hzero
    exact h0 ▸ hzero
  · rintro ⟨hx, hclr⟩
    have hadd := bitVec_popcount_kernighanClearLowest_add_one hx
    rw [hclr, bitVecPopcount_zero, Nat.zero_add] at hadd
    exact (bitVec_isPowerOfTwo_iff_popcount_eq_one x).mpr hadd.symm

/-- Power-of-two classification via lowest-set-bit isolation:
`(∃ k : Fin w, x = 1#w <<< k.1) ↔ x ≠ 0#w ∧ x &&& (-x) = x`. -/
theorem bitVec_isPowerOfTwo_iff_lowestSetBit_eq_self {w : ℕ} (x : BitVec w) :
    (∃ k : Fin w, x = 1#w <<< k.1) ↔ x ≠ 0#w ∧ x &&& (-x) = x := by
  have h0 : (0#w : BitVec w) = 0 := rfl
  constructor
  · intro hpow
    rcases (bitVec_isPowerOfTwo_iff_clearLowest_eq_zero x).mp hpow with ⟨hx, hclr⟩
    refine ⟨hx, ?_⟩
    have hsum := bitVecClearLowest_add_lowestSetBit x
    rw [hclr, h0, _root_.zero_add] at hsum
    exact hsum
  · rintro ⟨hx, hiso⟩
    have hpop := bitVecPopcount_lowestSetBit_of_ne_zero hx
    rw [hiso] at hpop
    exact (bitVec_isPowerOfTwo_iff_popcount_eq_one x).mpr hpop

/-! ### Non-vacuity concrete witnesses -/

/-- Concrete 8-bit carry-save, average-without-overflow, and overflow witness. -/
private theorem bitVec_eightBit_arithmetic_overflow_witness :
    ((200#8 : BitVec 8) + 100#8 = (200#8 ^^^ 100#8) + ((200#8 &&& 100#8) <<< 1)) ∧
      (bitVecAvgFloor (200#8 : BitVec 8) 100#8).toNat = 150 ∧
      (bitVecAvgCeil (201#8 : BitVec 8) 100#8).toNat = 151 ∧
      BitVec.uaddOverflow (200#8 : BitVec 8) 100#8 = true ∧
      BitVec.saddOverflow (100#8 : BitVec 8) 50#8 = true := by
  decide

/-- Concrete 8-bit Gray code round-trip, wrap-around unit Hamming step, Kernighan clearing, and
power-of-two witnesses. -/
private theorem bitVec_eightBit_gray_kernighan_witness :
    bitVecFromGray (bitVecToGray (0b10110101#8 : BitVec 8)) = 0b10110101#8 ∧
      bitVecPopcount
        (bitVecToGray (BitVec.allOnes 8) ^^^ bitVecToGray (BitVec.allOnes 8 + 1#8)) = 1 ∧
      bitVecPopcount ((0b01011000#8 : BitVec 8) &&& (0b01011000#8 - 1#8)) = 2 ∧
      ((0b00100000#8 : BitVec 8) &&& (0b00100000#8 - 1#8) = 0#8) ∧
      ((0b00100000#8 : BitVec 8) &&& (-(0b00100000#8 : BitVec 8)) = 0b00100000#8) := by
  refine ⟨bitVecFromGray_bitVecToGray _, (bitVec_binaryToGray_bijective_hammingOne (by omega)).2 _,
    ?_, by decide, by decide⟩
  have hval : ((0b01011000#8 : BitVec 8) &&& (0b01011000#8 - 1#8)) = 0b01010000#8 := by decide
  rw [hval, bitVecPopcount_eq_toNat_popcount,
    show (0b01010000#8 : BitVec 8).toNat = 2 * (2 * (2 * (2 * (2 * (2 * 1) + 1)))) by decide,
    Nat.popcount_two_mul, Nat.popcount_two_mul, Nat.popcount_two_mul, Nat.popcount_two_mul,
    Nat.popcount_two_mul_add_one, Nat.popcount_two_mul, Nat.popcount_one]

end PaperLib.Data.BitVec.CarryGrayPopcount
