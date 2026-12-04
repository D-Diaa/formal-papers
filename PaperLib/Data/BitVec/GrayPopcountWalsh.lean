module

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.BitVec

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Binary-Reflected Gray Code, Bit-Vector Popcount, and Boolean Walsh–Hadamard Transform

This module formalizes the binary-reflected Gray code bijection on `BitVec w`, the bit-vector
Hamming weight and Hamming metric with their carry-parity and cyclic hypercube Hamiltonian cycle
properties, and the normalized Boolean Walsh–Hadamard transform, Parseval identity, XOR
convolution, and bent equidistribution law, all under standard Lean axioms.

## Main definitions

* `PaperLib.Data.BitVec.GrayPopcountWalsh.toGrayCode`,
  `PaperLib.Data.BitVec.GrayPopcountWalsh.ofGrayCode`,
  `PaperLib.Data.BitVec.GrayPopcountWalsh.grayCodeEquiv`: binary-reflected Gray code encoder,
  decoder, and equivalence on `BitVec w`.
* `PaperLib.Data.BitVec.GrayPopcountWalsh.hammingWeight`,
  `PaperLib.Data.BitVec.GrayPopcountWalsh.hammingDist`: bit-vector Hamming weight and Hamming
  metric.
* `PaperLib.Data.BitVec.GrayPopcountWalsh.grayCycle`: cyclic Gray-code enumeration of `BitVec w`.
* `PaperLib.Data.BitVec.GrayPopcountWalsh.bitVecInner`,
  `PaperLib.Data.BitVec.GrayPopcountWalsh.walshCharacter`,
  `PaperLib.Data.BitVec.GrayPopcountWalsh.booleanWalshTransform`,
  `PaperLib.Data.BitVec.GrayPopcountWalsh.booleanWalshConvolution`: Walsh–Hadamard transform
  and XOR convolution on `BitVec w → ℝ`.
* `PaperLib.Data.BitVec.GrayPopcountWalsh.IsBooleanBent`: predicate for bent Boolean functions on
  `BitVec w`.

## Main results

* `PaperLib.Data.BitVec.GrayPopcountWalsh.popcount_xor_parity_identity`: XOR–AND parity identity
  for bit-vector Hamming weight.
* `PaperLib.Data.BitVec.GrayPopcountWalsh.hammingDist_toGray_succ_eq_one`,
  `PaperLib.Data.BitVec.GrayPopcountWalsh.grayCycle_bijective`,
  `PaperLib.Data.BitVec.GrayPopcountWalsh.hammingDist_grayCycle_succ`: unit cyclic Hamming
  distance of Gray code increments and Hamiltonian cycle on the $w$-cube.
* `PaperLib.Data.BitVec.GrayPopcountWalsh.booleanWalshTransform_involutive`,
  `PaperLib.Data.BitVec.GrayPopcountWalsh.booleanWalshTransform_plancherel`,
  `PaperLib.Data.BitVec.GrayPopcountWalsh.booleanWalshTransform_parseval`,
  `PaperLib.Data.BitVec.GrayPopcountWalsh.booleanWalshTransform_convolution`: Walsh–Hadamard
  involution, Plancherel, Parseval, and XOR-convolution theorems on `BitVec w → ℝ`.
* `PaperLib.Data.BitVec.GrayPopcountWalsh.bent_equidistribution`,
  `PaperLib.Data.BitVec.GrayPopcountWalsh.exists_isBooleanBent_two`,
  `PaperLib.Data.BitVec.GrayPopcountWalsh.exists_not_isBooleanBent_two`,
  `PaperLib.Data.BitVec.GrayPopcountWalsh.not_isBooleanBent_const`: Rothaus–Dillon Hamming
  weight equidistribution for bent Boolean functions and positive/negative witnesses.

## References

* James R. Bitner, Gideon Ehrlich, and Edward M. Reingold, *Efficient generation of the binary
  reflected gray code and its applications*, Communications of the ACM **19** (1976), 517–521,
  DOI `10.1145/360336.360343`.
* O. S. Rothaus, *On "bent" functions*, Journal of Combinatorial Theory, Series A **20** (1976),
  300–305, DOI `10.1016/0097-3165(76)90024-8`.
* Donald E. Knuth, *The Art of Computer Programming, Volume 4A: Combinatorial Algorithms, Part 1*,
  Addison-Wesley, Upper Saddle River, NJ (2011), ISBN `978-0-201-03804-0`.
* Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014),
  DOI `10.1017/cbo9781139814782`.
-/

public section

namespace PaperLib.Data.BitVec.GrayPopcountWalsh

open Finset

/-! ### Finite Enumeration and Binary-Reflected Gray Code -/

/-- Scoped `Fintype` instance on `BitVec w` induced by `BitVec.equivFin`. -/
scoped instance instFintypeBitVec (w : ℕ) : Fintype (BitVec w) :=
  Fintype.ofEquiv (Fin (2 ^ w)) BitVec.equivFin.toEquiv.symm

private lemma card_bitVec_eq (w : ℕ) : Fintype.card (BitVec w) = 2 ^ w := by
  rw [Fintype.card_congr (BitVec.equivFin (m := w)).toEquiv, Fintype.card_fin]

/-- Binary-reflected Gray code encoder on `BitVec w`, mapping `x` to `x ^^^ (x >>> 1)`. -/
@[expose] def toGrayCode {w : ℕ} (x : BitVec w) : BitVec w :=
  x ^^^ (x >>> 1)

/-- Definitional expansion of `PaperLib.Data.BitVec.GrayPopcountWalsh.toGrayCode`. -/
theorem toGrayCode_def {w : ℕ} (x : BitVec w) :
    toGrayCode x = x ^^^ (x >>> 1) :=
  rfl

/-- Bit `i` of `toGrayCode x` is the XOR of bits `i` and `i + 1` of `x`. -/
@[simp, grind =]
theorem toGrayCode_apply {w : ℕ} (x : BitVec w) (i : ℕ) :
    (toGrayCode x).getLsbD i = (x.getLsbD i ^^ x.getLsbD (i + 1)) := by
  rw [toGrayCode_def, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, Nat.add_comm 1 i]

/-- Binary-reflected Gray code maps `0#w` to `0#w`. -/
@[simp, grind =]
theorem toGrayCode_zero (w : ℕ) : toGrayCode (0#w) = 0#w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp

/-- Suffix-XOR fold of `k` top bits of `y : BitVec w`, used to invert `toGrayCode`. -/
@[expose] def graySuffixXor {w : ℕ} (y : BitVec w) : ℕ → Bool
  | 0 => false
  | k + 1 => graySuffixXor y k ^^ y.getLsbD (w - (k + 1))

private lemma graySuffixXor_succ_width_sub {w : ℕ} (y : BitVec w) {i : ℕ} (hi : i < w) :
    graySuffixXor y (w - i) = (y.getLsbD i ^^ graySuffixXor y (w - (i + 1))) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hi
  have hm1 : w - i = m + 1 := by omega
  have hm2 : w - (i + 1) = m := by omega
  rw [hm1, hm2, graySuffixXor]
  have hsub : w - (m + 1) = i := by omega
  rw [hsub, Bool.xor_comm]

/-- Evaluating `graySuffixXor y 0` returns `false`. -/
@[simp, grind =]
theorem graySuffixXor_zero {w : ℕ} (y : BitVec w) :
    graySuffixXor y 0 = false :=
  rfl

/-- Unfolding `graySuffixXor y (k + 1)` into `graySuffixXor y k ^^ y.getLsbD (w - (k + 1))`. -/
@[simp, grind =]
theorem graySuffixXor_succ {w : ℕ} (y : BitVec w) (k : ℕ) :
    graySuffixXor y (k + 1) = (graySuffixXor y k ^^ y.getLsbD (w - (k + 1))) :=
  rfl

/-- Prefix-XOR decoder for the binary-reflected Gray code on `BitVec w`, recovering bit `i`
as the exclusive-or of bits `j ≥ i` of `y`. -/
@[expose] def ofGrayCode {w : ℕ} (y : BitVec w) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin w ↦ graySuffixXor y (w - i.1))).cast
    List.length_ofFn

/-- Definitional expansion of `PaperLib.Data.BitVec.GrayPopcountWalsh.ofGrayCode`. -/
theorem ofGrayCode_def {w : ℕ} (y : BitVec w) :
    ofGrayCode y =
      (BitVec.ofBoolListLE (List.ofFn fun i : Fin w ↦ graySuffixXor y (w - i.1))).cast
        List.length_ofFn :=
  rfl

/-- Bit `i` of `ofGrayCode y` equals `if i < w then graySuffixXor y (w - i) else false`. -/
@[simp, grind =]
theorem ofGrayCode_apply {w : ℕ} (y : BitVec w) (i : ℕ) :
    (ofGrayCode y).getLsbD i =
      if i < w then graySuffixXor y (w - i) else false := by
  rw [ofGrayCode_def, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs with h
  · rfl
  · rfl

private lemma graySuffixXor_toGrayCode {w : ℕ} (x : BitVec w) {k : ℕ} (hk : k ≤ w) :
    graySuffixXor (toGrayCode x) k = x.getLsbD (w - k) := by
  induction k with
  | zero =>
    rw [graySuffixXor, Nat.sub_zero, BitVec.getLsbD_of_ge x w le_rfl]
  | succ k ih =>
    have hk_lt : k < w := hk
    have hadd : w - (k + 1) + 1 = w - k := by omega
    rw [graySuffixXor, ih hk_lt.le, toGrayCode_apply, hadd,
      Bool.xor_comm (x.getLsbD (w - k)), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Left inverse: decoding `toGrayCode x` recovers `x`. -/
@[simp, grind =]
theorem ofGrayCode_toGrayCode {w : ℕ} (x : BitVec w) :
    ofGrayCode (toGrayCode x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [ofGrayCode_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
    graySuffixXor_toGrayCode x (Nat.sub_le w i), Nat.sub_sub_self hi.le]

/-- Right inverse: encoding `ofGrayCode y` recovers `y`. -/
@[simp, grind =]
theorem toGrayCode_ofGrayCode {w : ℕ} (y : BitVec w) :
    toGrayCode (ofGrayCode y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [toGrayCode_apply, ofGrayCode_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
    graySuffixXor_succ_width_sub y hi]
  by_cases hi1 : i + 1 < w
  · rw [ofGrayCode_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hi1 h),
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · have hsub : w - (i + 1) = 0 := by omega
    rw [ofGrayCode_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hi1),
      hsub, graySuffixXor, Bool.xor_false, Bool.xor_false]

/-- Binary-reflected Gray code packaged as an explicit equivalence `BitVec w ≃ BitVec w`. -/
@[expose] def grayCodeEquiv (w : ℕ) : BitVec w ≃ BitVec w where
  toFun := toGrayCode
  invFun := ofGrayCode
  left_inv := ofGrayCode_toGrayCode
  right_inv := toGrayCode_ofGrayCode

/-- Forward evaluation of `PaperLib.Data.BitVec.GrayPopcountWalsh.grayCodeEquiv`. -/
@[simp, grind =]
theorem grayCodeEquiv_apply (w : ℕ) (x : BitVec w) :
    grayCodeEquiv w x = toGrayCode x :=
  rfl

/-- Inverse evaluation of `PaperLib.Data.BitVec.GrayPopcountWalsh.grayCodeEquiv`. -/
@[simp, grind =]
theorem grayCodeEquiv_symm_apply (w : ℕ) (y : BitVec w) :
    (grayCodeEquiv w).symm y = ofGrayCode y :=
  rfl

/-- Decoding `0#w` under `ofGrayCode` yields `0#w`. -/
@[simp, grind =]
theorem ofGrayCode_zero (w : ℕ) : ofGrayCode (0#w) = 0#w := by
  calc
    ofGrayCode (0#w) = ofGrayCode (toGrayCode (0#w)) := by rw [toGrayCode_zero]
    _ = 0#w := ofGrayCode_toGrayCode (0#w)

/-! ### Bit-Vector Popcount, Hamming Metric, and Carry-Parity Identities -/

/-- Hamming weight (population count) of a bit-vector `x : BitVec w`, defined as the number of
set bit positions `i : Fin w` with `x[i.1] = true`. -/
@[expose] def hammingWeight {w : ℕ} (x : BitVec w) : ℕ :=
  (Finset.univ.filter fun i : Fin w ↦ x[i.1] = true).card

/-- Definitional expansion of `PaperLib.Data.BitVec.GrayPopcountWalsh.hammingWeight`. -/
theorem hammingWeight_def {w : ℕ} (x : BitVec w) :
    hammingWeight x = (Finset.univ.filter fun i : Fin w ↦ x[i.1] = true).card :=
  rfl

/-- Bit-vector Hamming weight coincides with `Nat.popcount x.toNat`. -/
theorem hammingWeight_eq_natPopcount {w : ℕ} (x : BitVec w) :
    hammingWeight x = Nat.popcount x.toNat := by
  rw [hammingWeight_def, Nat.popcount_eq_card_filter_range]
  refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.getElem_eq_testBit_toNat] at hi
    simp only [Finset.mem_filter, Finset.mem_range, hi, and_true]
    exact lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < 2)) (Nat.ge_two_pow_of_testBit hi)
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have hjw : j < w := by
      by_contra hge
      have hle : w ≤ j := Nat.le_of_not_lt hge
      have hlt : x.toNat < 2 ^ j :=
        lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hle)
      rw [Nat.testBit_eq_false_of_lt hlt] at hj
      exact Bool.false_ne_true hj.2
    refine ⟨⟨j, hjw⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.getElem_eq_testBit_toNat]
    exact hj.2

/-- Hamming weight of `0#w` is `0`. -/
@[simp, grind =]
theorem hammingWeight_zero (w : ℕ) : hammingWeight (0#w) = 0 := by
  rw [hammingWeight_eq_natPopcount, BitVec.toNat_zero, Nat.popcount_zero]

/-- Hamming weight of `x : BitVec w` vanishes if and only if `x = 0#w`. -/
@[simp, grind =]
theorem hammingWeight_eq_zero_iff {w : ℕ} {x : BitVec w} :
    hammingWeight x = 0 ↔ x = 0#w := by
  rw [hammingWeight_eq_natPopcount, Nat.popcount_eq_zero_iff, BitVec.toNat_eq, BitVec.toNat_zero]

/-- Hamming weight of `x : BitVec w` is at most the width `w`. -/
theorem hammingWeight_le_width {w : ℕ} (x : BitVec w) :
    hammingWeight x ≤ w := by
  rw [hammingWeight_def]
  exact (Finset.card_le_univ _).trans_eq (Finset.card_fin w)

/-- Hamming distance between `x, y : BitVec w`, defined as `hammingWeight (x ^^^ y)`. -/
@[expose] def hammingDist {w : ℕ} (x y : BitVec w) : ℕ :=
  hammingWeight (x ^^^ y)

/-- Definitional expansion of `PaperLib.Data.BitVec.GrayPopcountWalsh.hammingDist`. -/
theorem hammingDist_def {w : ℕ} (x y : BitVec w) :
    hammingDist x y = hammingWeight (x ^^^ y) :=
  rfl

/-- Bit-vector Hamming distance coincides with `Nat.bitHammingDist x.toNat y.toNat`. -/
theorem hammingDist_eq_natBitHammingDist {w : ℕ} (x y : BitVec w) :
    hammingDist x y = Nat.bitHammingDist x.toNat y.toNat := by
  rw [hammingDist_def, hammingWeight_eq_natPopcount, BitVec.toNat_xor, Nat.bitHammingDist_def]

/-- Hamming distance from `x` to itself is `0`. -/
@[simp, grind =]
theorem hammingDist_self {w : ℕ} (x : BitVec w) :
    hammingDist x x = 0 := by
  rw [hammingDist_eq_natBitHammingDist, Nat.bitHammingDist_self]

/-- Symmetry of bit-vector Hamming distance. -/
theorem hammingDist_comm {w : ℕ} (x y : BitVec w) :
    hammingDist x y = hammingDist y x := by
  rw [hammingDist_eq_natBitHammingDist, hammingDist_eq_natBitHammingDist, Nat.bitHammingDist_comm]

/-- Triangle inequality for bit-vector Hamming distance. -/
theorem hammingDist_triangle {w : ℕ} (x y z : BitVec w) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  simp only [hammingDist_eq_natBitHammingDist]
  exact Nat.bitHammingDist_triangle x.toNat y.toNat z.toNat

/-- Bit-vector Hamming distance vanishes if and only if the two bit-vectors are equal. -/
@[simp, grind =]
theorem hammingDist_eq_zero_iff {w : ℕ} {x y : BitVec w} :
    hammingDist x y = 0 ↔ x = y := by
  rw [hammingDist_eq_natBitHammingDist, Nat.bitHammingDist_eq_zero_iff, BitVec.toNat_eq]

/-- Left XOR-translation invariance of bit-vector Hamming distance. -/
@[simp, grind =]
theorem hammingDist_xor_left {w : ℕ} (k x y : BitVec w) :
    hammingDist (k ^^^ x) (k ^^^ y) = hammingDist x y := by
  rw [hammingDist_eq_natBitHammingDist, hammingDist_eq_natBitHammingDist,
    BitVec.toNat_xor, BitVec.toNat_xor, Nat.bitHammingDist_xor_left]

/-- Right XOR-translation invariance of bit-vector Hamming distance. -/
@[simp, grind =]
theorem hammingDist_xor_right {w : ℕ} (x y k : BitVec w) :
    hammingDist (x ^^^ k) (y ^^^ k) = hammingDist x y := by
  rw [hammingDist_eq_natBitHammingDist, hammingDist_eq_natBitHammingDist,
    BitVec.toNat_xor, BitVec.toNat_xor, Nat.bitHammingDist_xor_right]

/-- Modular valuation identity for bit-vector Hamming weight:
`hammingWeight x + hammingWeight y = hammingWeight (x &&& y) + hammingWeight (x ||| y)`. -/
theorem hammingWeight_add_hammingWeight_eq_and_add_or {w : ℕ} (x y : BitVec w) :
    hammingWeight x + hammingWeight y = hammingWeight (x &&& y) + hammingWeight (x ||| y) := by
  rw [hammingWeight_eq_natPopcount, hammingWeight_eq_natPopcount,
    hammingWeight_eq_natPopcount, hammingWeight_eq_natPopcount,
    BitVec.toNat_and, BitVec.toNat_or]
  have h := Nat.popcount_lor_add_popcount_land x.toNat y.toNat
  omega

/-- Popcount XOR–AND parity identity on `BitVec w`:
`hammingWeight (x ^^^ y) + 2 * hammingWeight (x &&& y) = hammingWeight x + hammingWeight y`. -/
theorem popcount_xor_parity_identity {w : ℕ} (x y : BitVec w) :
    hammingWeight (x ^^^ y) + 2 * hammingWeight (x &&& y) = hammingWeight x + hammingWeight y := by
  rw [hammingWeight_eq_natPopcount, hammingWeight_eq_natPopcount,
    hammingWeight_eq_natPopcount, hammingWeight_eq_natPopcount,
    BitVec.toNat_xor, BitVec.toNat_and]
  exact Nat.popcount_xor_add_two_mul_popcount_land x.toNat y.toNat

/-- Modulo-`2` additivity of bit-vector Hamming weight under XOR:
`(hammingWeight (x ^^^ y) : ZMod 2) = hammingWeight x + hammingWeight y`. -/
theorem hammingWeight_xor_zmod2 {w : ℕ} (x y : BitVec w) :
    (hammingWeight (x ^^^ y) : ZMod 2) = hammingWeight x + hammingWeight y := by
  have h := popcount_xor_parity_identity x y
  have hmod : hammingWeight (x ^^^ y) % 2 = (hammingWeight x + hammingWeight y) % 2 := by
    omega
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
  exact hmod

/-! ### Unit Cyclic Gray Distance and Hypercube Hamiltonian Cycle -/

private lemma nat_exists_trailingOnes_decomp (n : ℕ) :
    ∃ k q : ℕ, n = 2 ^ (k + 1) * q + (2 ^ k - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hmod : n % 2 = 0
    · refine ⟨0, n / 2, ?_⟩
      simp only [pow_zero, Nat.sub_self, add_zero]
      omega
    · have hm1 : n % 2 = 1 := by omega
      have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
      obtain ⟨k, q, hq⟩ := ih (n / 2) hlt
      refine ⟨k + 1, q, ?_⟩
      have hdiv : n = 2 * (n / 2) + 1 := by omega
      rw [hdiv, hq]
      have hpow1 : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
      have hpow2 : (1 : ℕ) ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      rw [pow_succ' 2 (k + 1)]
      zify [hpow1, hpow2]
      ring

private lemma testBit_two_pow_mul_add_two_pow_sub_one (k q i : ℕ) :
    (2 ^ (k + 1) * q + (2 ^ k - 1)).testBit i =
      if i < k then true else if i = k then false else q.testBit (i - (k + 1)) := by
  have hlt : 2 ^ k - 1 < 2 ^ (k + 1) := by
    rw [pow_succ']
    have hpos := Nat.two_pow_pos k
    omega
  rw [add_comm]
  have hdiv : (2 ^ k - 1 + 2 ^ (k + 1) * q) / 2 ^ (k + 1) = q := by
    rw [add_comm, Nat.mul_add_div (Nat.two_pow_pos (k + 1)), Nat.div_eq_of_lt hlt, add_zero]
  by_cases hik : i < k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hik h)]
    have hi1 : i < k + 1 := Nat.lt_succ_of_lt hik
    have hmod_eq : (2 ^ k - 1 + 2 ^ (k + 1) * q) % 2 ^ (k + 1) = 2 ^ k - 1 := by
      rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have htb : ((2 ^ k - 1 + 2 ^ (k + 1) * q) % 2 ^ (k + 1)).testBit i =
        (2 ^ k - 1 + 2 ^ (k + 1) * q).testBit i := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hi1, Bool.true_and]
    rw [← htb, hmod_eq, Nat.testBit_two_pow_sub_one, decide_eq_true hik]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik)]
    by_cases heq : i = k
    · subst heq
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hi1 : i < i + 1 := Nat.lt_succ_self i
      have hmod_eq : (2 ^ i - 1 + 2 ^ (i + 1) * q) % 2 ^ (i + 1) = 2 ^ i - 1 := by
        rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have htb : ((2 ^ i - 1 + 2 ^ (i + 1) * q) % 2 ^ (i + 1)).testBit i =
          (2 ^ i - 1 + 2 ^ (i + 1) * q).testBit i := by
        rw [Nat.testBit_mod_two_pow, decide_eq_true hi1, Bool.true_and]
      rw [← htb, hmod_eq, Nat.testBit_two_pow_sub_one, decide_eq_false (Nat.lt_irrefl i)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
      have hge : k + 1 ≤ i := by omega
      have hi_eq : i = (i - (k + 1)) + (k + 1) := (Nat.sub_add_cancel hge).symm
      conv_lhs => rw [hi_eq, Nat.testBit_add, hdiv]

private lemma testBit_two_pow_mul_add_two_pow (k q i : ℕ) :
    (2 ^ (k + 1) * q + 2 ^ k).testBit i =
      if i < k then false else if i = k then true else q.testBit (i - (k + 1)) := by
  have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
  have hdiv : (2 ^ k + 2 ^ (k + 1) * q) / 2 ^ (k + 1) = q := by
    rw [add_comm, Nat.mul_add_div (Nat.two_pow_pos (k + 1)), Nat.div_eq_of_lt hlt, add_zero]
  by_cases hik : i < k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hik h)]
    have hi1 : i < k + 1 := Nat.lt_succ_of_lt hik
    have hmod_eq : (2 ^ k + 2 ^ (k + 1) * q) % 2 ^ (k + 1) = 2 ^ k := by
      rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have htb : ((2 ^ k + 2 ^ (k + 1) * q) % 2 ^ (k + 1)).testBit i =
        (2 ^ k + 2 ^ (k + 1) * q).testBit i := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hi1, Bool.true_and]
    rw [add_comm, ← htb, hmod_eq, Nat.testBit_two_pow, decide_eq_false (Nat.ne_of_gt hik)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik)]
    by_cases heq : i = k
    · subst heq
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hi1 : i < i + 1 := Nat.lt_succ_self i
      have hmod_eq : (2 ^ i + 2 ^ (i + 1) * q) % 2 ^ (i + 1) = 2 ^ i := by
        rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have htb : ((2 ^ i + 2 ^ (i + 1) * q) % 2 ^ (i + 1)).testBit i =
          (2 ^ i + 2 ^ (i + 1) * q).testBit i := by
        rw [Nat.testBit_mod_two_pow, decide_eq_true hi1, Bool.true_and]
      rw [add_comm, ← htb, hmod_eq, Nat.testBit_two_pow, decide_eq_true rfl]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
      have hge : k + 1 ≤ i := by omega
      have hi_eq : i = (i - (k + 1)) + (k + 1) := (Nat.sub_add_cancel hge).symm
      rw [add_comm]
      conv_lhs => rw [hi_eq, Nat.testBit_add, hdiv]

private lemma toGrayCode_xor_add_one_eq_twoPow {w : ℕ} (hw : 0 < w) (x : BitVec w) :
    ∃ idx < w, toGrayCode x ^^^ toGrayCode (x + 1#w) = BitVec.twoPow w idx := by
  obtain ⟨k, q, hq⟩ := nat_exists_trailingOnes_decomp x.toNat
  have h1_le : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hsucc_eq : x.toNat + 1 = 2 ^ (k + 1) * q + 2 ^ k := by omega
  have hidx_lt : min k (w - 1) < w :=
    lt_of_le_of_lt (Nat.min_le_right k (w - 1)) (Nat.sub_lt hw Nat.zero_lt_one)
  refine ⟨min k (w - 1), hidx_lt, ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, toGrayCode_apply, toGrayCode_apply, BitVec.getLsbD_twoPow,
    decide_eq_true hidx_lt, Bool.true_and]
  have bit_x : ∀ j : ℕ, x.getLsbD j = (decide (j < w) && x.toNat.testBit j) := by
    intro j
    by_cases hj : j < w
    · rw [decide_eq_true hj, Bool.true_and, BitVec.getLsbD_eq_getElem hj,
        BitVec.getElem_eq_testBit_toNat x j hj]
    · rw [decide_eq_false hj, Bool.false_and, BitVec.getLsbD_of_ge x j (Nat.le_of_not_lt hj)]
  have bit_succ : ∀ j : ℕ, (x + 1#w).getLsbD j =
      (decide (j < w) && (x.toNat + 1).testBit j) := by
    intro j
    by_cases hj : j < w
    · rw [decide_eq_true hj, Bool.true_and, BitVec.getLsbD_eq_getElem hj,
        BitVec.getElem_eq_testBit_toNat (x + 1#w) j hj, BitVec.toNat_add, BitVec.toNat_one hw,
        Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
    · rw [decide_eq_false hj, Bool.false_and,
        BitVec.getLsbD_of_ge (x + 1#w) j (Nat.le_of_not_lt hj)]
  rw [bit_x i, bit_x (i + 1), bit_succ i, bit_succ (i + 1), hsucc_eq, hq,
    testBit_two_pow_mul_add_two_pow_sub_one, testBit_two_pow_mul_add_two_pow_sub_one,
    testBit_two_pow_mul_add_two_pow, testBit_two_pow_mul_add_two_pow,
    decide_eq_true hi, Bool.true_and, Bool.true_and]
  by_cases hi1 : i + 1 < w
  · rw [decide_eq_true hi1, Bool.true_and, Bool.true_and]
    have hlt_w : k < w ∨ w ≤ k := lt_or_ge k w
    rcases hlt_w with hkw | hwk
    · have hmin : min k (w - 1) = k := Nat.min_eq_left (Nat.le_pred_of_lt hkw)
      rw [hmin]
      by_cases hik : i < k
      · have hik1 : i + 1 ≤ k := hik
        rcases eq_or_lt_of_le hik1 with heq1 | hlt1
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hik h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hik h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_left_iff.mpr (fun h ↦ absurd heq1 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_left_iff.mpr (fun h ↦ absurd heq1 h),
            decide_eq_false (Nat.ne_of_gt hik)]
          decide
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hik h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hik h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hlt1 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hlt1 h),
            decide_eq_false (Nat.ne_of_gt hik)]
          decide
      · by_cases heq : i = k
        · subst heq
          have hgt : ¬ (i + 1 < i) := Nat.not_lt_of_ge (Nat.le_succ i)
          have hne : i + 1 ≠ i := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hik),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hgt),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hgt),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
            Nat.sub_self, decide_eq_true rfl]
          cases q.testBit 0 <;> decide
        · have hgt : k < i := by omega
          have hgt1 : k < i + 1 := Nat.lt_succ_of_lt hgt
          have hne1 : i + 1 ≠ k := Nat.ne_of_gt hgt1
          have hsub : i + 1 - (k + 1) = i - (k + 1) + 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik),
            ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hik),
            ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_lt.mpr hgt1.le)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_lt.mpr hgt1.le)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
            hsub, decide_eq_false (Nat.ne_of_lt hgt)]
          cases q.testBit (i - (k + 1)) <;> cases q.testBit (i - (k + 1) + 1) <;> decide
    · have hmin : min k (w - 1) = w - 1 := Nat.min_eq_right (le_trans (Nat.sub_le w 1) hwk)
      rw [hmin]
      have hik : i < k := lt_of_lt_of_le hi hwk
      have hik1 : i + 1 < k := lt_of_lt_of_le hi1 hwk
      have hne : w - 1 ≠ i := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hik h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hik h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hik1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hik1 h),
        decide_eq_false hne]
      decide
  · have hi_eq : i = w - 1 := by omega
    rw [decide_eq_false hi1, Bool.false_and, Bool.false_and, Bool.xor_false, Bool.xor_false]
    rcases lt_or_ge k w with hkw | hwk
    · have hmin : min k (w - 1) = k := Nat.min_eq_left (Nat.le_pred_of_lt hkw)
      rw [hmin]
      by_cases hik : i < k
      · exfalso
        omega
      · by_cases heq : i = k
        · subst heq
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hik),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            decide_eq_true rfl]
          decide
        · have hgt : k < i := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik),
            ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hik),
            ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
            decide_eq_false (Nat.ne_of_lt hgt)]
          cases q.testBit (i - (k + 1)) <;> decide
    · have hmin : min k (w - 1) = w - 1 := Nat.min_eq_right (le_trans (Nat.sub_le w 1) hwk)
      rw [hmin]
      have hik : i < k := lt_of_lt_of_le hi hwk
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hik h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hik h),
        hi_eq, decide_eq_true rfl]
      decide

/-- Unit cyclic Hamming distance of binary-reflected Gray code increments: for every positive
bit-width `w > 0` and every `x : BitVec w` (including wraparound `x = 2 ^ w - 1` where
`x + 1 = 0`), `hammingDist (toGrayCode x) (toGrayCode (x + 1)) = 1`. -/
theorem hammingDist_toGray_succ_eq_one {w : ℕ} (hw : 0 < w) (x : BitVec w) :
    hammingDist (toGrayCode x) (toGrayCode (x + 1)) = 1 := by
  obtain ⟨idx, hidx, heq⟩ := toGrayCode_xor_add_one_eq_twoPow hw x
  have h1 : (1 : BitVec w) = 1#w := rfl
  have hpow : 2 ^ idx < 2 ^ w := Nat.pow_lt_pow_right (by omega) hidx
  rw [h1, hammingDist_def, heq, hammingWeight_eq_natPopcount, BitVec.toNat_twoPow,
    Nat.mod_eq_of_lt hpow, Nat.popcount_two_pow]

/-- Explicit cyclic Gray traversal of the `w`-dimensional Boolean hypercube, mapping
`k : Fin (2 ^ w)` to `toGrayCode (BitVec.ofNat w k.1)`. -/
@[expose] def grayCycle (w : ℕ) (k : Fin (2 ^ w)) : BitVec w :=
  toGrayCode (BitVec.ofNat w k.1)

/-- Definitional expansion of `PaperLib.Data.BitVec.GrayPopcountWalsh.grayCycle`. -/
theorem grayCycle_def (w : ℕ) (k : Fin (2 ^ w)) :
    grayCycle w k = toGrayCode (BitVec.ofNat w k.1) :=
  rfl

/-- Applying `ofGrayCode` to `grayCycle w k` recovers `BitVec.ofNat w k.1`. -/
@[simp, grind =]
theorem ofGrayCode_grayCycle (w : ℕ) (k : Fin (2 ^ w)) :
    ofGrayCode (grayCycle w k) = BitVec.ofNat w k.1 := by
  rw [grayCycle_def, ofGrayCode_toGrayCode]

/-- `grayCycle w` starts at `0#w` when `k = 0`. -/
@[simp, grind =]
theorem grayCycle_zero (w : ℕ) :
    grayCycle w 0 = 0#w := by
  rw [grayCycle_def]
  have h0 : BitVec.ofNat w (0 : Fin (2 ^ w)).1 = 0#w := by
    change BitVec.ofNat w 0 = 0#w
    rfl
  rw [h0, toGrayCode_zero]

/-- Hypercube Hamiltonian vertex-bijection theorem: `grayCycle w : Fin (2 ^ w) → BitVec w` is a
bijection onto all `2 ^ w` vertices of `BitVec w`. -/
theorem grayCycle_bijective (w : ℕ) : Function.Bijective (grayCycle w) := by
  have hofNat : Function.Bijective (fun k : Fin (2 ^ w) ↦ BitVec.ofNat w k.1) := by
    refine ⟨?_, ?_⟩
    · intro k₁ k₂ h
      apply Fin.ext
      have hnat := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt k₁.isLt,
        Nat.mod_eq_of_lt k₂.isLt] at hnat
      exact hnat
    · intro x
      refine ⟨⟨x.toNat, x.isLt⟩, ?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]
  exact (grayCodeEquiv w).bijective.comp hofNat

/-- Hypercube Hamiltonian cycle adjacency theorem: for `w > 0`, every cyclic step
`k ↦ (k + 1) mod 2 ^ w` along `grayCycle w` has Hamming distance `1`. -/
theorem hammingDist_grayCycle_succ {w : ℕ} (hw : 0 < w) (k : Fin (2 ^ w)) :
    hammingDist (grayCycle w k)
      (grayCycle w ⟨(k.1 + 1) % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩) = 1 := by
  rw [grayCycle_def, grayCycle_def]
  have hsucc : BitVec.ofNat w ((k.1 + 1) % 2 ^ w) = BitVec.ofNat w k.1 + 1 := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (1 : BitVec w) = 1#w := rfl
    rw [h1, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_one hw,
      Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos w))]
  rw [hsucc]
  exact hammingDist_toGray_succ_eq_one hw (BitVec.ofNat w k.1)

/-! ### Boolean Walsh–Hadamard Transform, XOR Convolution, and Bent Equidistribution -/

/-- Bitwise inner product `⟨x, y⟩₂ = hammingWeight (x &&& y)` counting common set bits of
`x, y : BitVec w`. -/
@[expose] def bitVecInner {w : ℕ} (x y : BitVec w) : ℕ :=
  hammingWeight (x &&& y)

/-- Definitional expansion of `PaperLib.Data.BitVec.GrayPopcountWalsh.bitVecInner`. -/
theorem bitVecInner_def {w : ℕ} (x y : BitVec w) :
    bitVecInner x y = hammingWeight (x &&& y) :=
  rfl

/-- Coordinate sum representation of `bitVecInner x y`. -/
theorem bitVecInner_eq_sum {w : ℕ} (x y : BitVec w) :
    bitVecInner x y = ∑ i : Fin w, if (x[i.1] && y[i.1]) = true then 1 else 0 := by
  rw [bitVecInner_def, hammingWeight_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [BitVec.getElem_and i.isLt]

/-- Symmetry of `bitVecInner`. -/
theorem bitVecInner_comm {w : ℕ} (x y : BitVec w) :
    bitVecInner x y = bitVecInner y x := by
  rw [bitVecInner_def, bitVecInner_def, BitVec.and_comm]

/-- `bitVecInner` with `0#w` on the left vanishes. -/
@[simp, grind =]
theorem bitVecInner_zero_left {w : ℕ} (x : BitVec w) :
    bitVecInner (0#w) x = 0 := by
  rw [bitVecInner_def, BitVec.zero_and, hammingWeight_zero]

/-- `bitVecInner` with `0#w` on the right vanishes. -/
@[simp, grind =]
theorem bitVecInner_zero_right {w : ℕ} (x : BitVec w) :
    bitVecInner x (0#w) = 0 := by
  rw [bitVecInner_def, BitVec.and_zero, hammingWeight_zero]

/-- Modulo-`2` bilinearity of `bitVecInner` under XOR in the right argument:
`(bitVecInner u (x ^^^ y) : ZMod 2) = bitVecInner u x + bitVecInner u y`. -/
theorem bitVecInner_xor_right_zmod2 {w : ℕ} (u x y : BitVec w) :
    (bitVecInner u (x ^^^ y) : ZMod 2) = bitVecInner u x + bitVecInner u y := by
  have hand : u &&& (x ^^^ y) = (u &&& x) ^^^ (u &&& y) := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_xor]
    cases u[i] <;> cases x[i] <;> cases y[i] <;> rfl
  rw [bitVecInner_def, hand, bitVecInner_def, bitVecInner_def]
  exact hammingWeight_xor_zmod2 (u &&& x) (u &&& y)

/-- Modulo-`2` bilinearity of `bitVecInner` under XOR in the left argument:
`(bitVecInner (u ^^^ v) x : ZMod 2) = bitVecInner u x + bitVecInner v x`. -/
theorem bitVecInner_xor_left_zmod2 {w : ℕ} (u v x : BitVec w) :
    (bitVecInner (u ^^^ v) x : ZMod 2) = bitVecInner u x + bitVecInner v x := by
  rw [bitVecInner_comm (u ^^^ v) x, bitVecInner_comm u x, bitVecInner_comm v x]
  exact bitVecInner_xor_right_zmod2 x u v

/-- Walsh–Hadamard character `χ_u(x) = (-1 : ℝ) ^ bitVecInner u x` on `BitVec w`. -/
@[expose] def walshCharacter {w : ℕ} (u x : BitVec w) : ℝ :=
  (-1 : ℝ) ^ bitVecInner u x

/-- Definitional expansion of `PaperLib.Data.BitVec.GrayPopcountWalsh.walshCharacter`. -/
theorem walshCharacter_def {w : ℕ} (u x : BitVec w) :
    walshCharacter u x = (-1 : ℝ) ^ bitVecInner u x :=
  rfl

/-- Symmetry of `walshCharacter`. -/
theorem walshCharacter_comm {w : ℕ} (u x : BitVec w) :
    walshCharacter u x = walshCharacter x u := by
  rw [walshCharacter_def, walshCharacter_def, bitVecInner_comm]

/-- Evaluating `walshCharacter` at `0#w` yields `1`. -/
@[simp, grind =]
theorem walshCharacter_zero_left {w : ℕ} (x : BitVec w) :
    walshCharacter (0#w) x = 1 := by
  rw [walshCharacter_def, bitVecInner_zero_left, pow_zero]

/-- Evaluating `walshCharacter u (0#w)` yields `1`. -/
@[simp, grind =]
theorem walshCharacter_zero_right {w : ℕ} (u : BitVec w) :
    walshCharacter u (0#w) = 1 := by
  rw [walshCharacter_def, bitVecInner_zero_right, pow_zero]

private lemma neg_one_pow_eq_of_zmod2 {a b : ℕ} (h : (a : ZMod 2) = (b : ZMod 2)) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq] at h
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hb : Even b := Nat.even_iff.mpr (by omega)
    rcases hb with ⟨m, rfl⟩
    rw [← two_mul, ← two_mul, pow_mul, pow_mul]
    norm_num
  · have hb : Odd b := Nat.odd_iff.mpr (by omega)
    rcases hb with ⟨m, rfl⟩
    rw [pow_add, pow_add, pow_mul, pow_mul]
    norm_num

/-- Multiplicative character law for `walshCharacter` under XOR:
`walshCharacter u (x ^^^ y) = walshCharacter u x * walshCharacter u y`. -/
theorem walshCharacter_xor_right {w : ℕ} (u x y : BitVec w) :
    walshCharacter u (x ^^^ y) = walshCharacter u x * walshCharacter u y := by
  rw [walshCharacter_def, walshCharacter_def, walshCharacter_def, ← pow_add]
  have hz : (bitVecInner u (x ^^^ y) : ZMod 2) =
      ((bitVecInner u x + bitVecInner u y : ℕ) : ZMod 2) := by
    rw [Nat.cast_add]
    exact bitVecInner_xor_right_zmod2 u x y
  exact neg_one_pow_eq_of_zmod2 hz

/-- Multiplicative character law in the frequency argument:
`walshCharacter (u ^^^ v) x = walshCharacter u x * walshCharacter v x`. -/
theorem walshCharacter_xor_left {w : ℕ} (u v x : BitVec w) :
    walshCharacter (u ^^^ v) x = walshCharacter u x * walshCharacter v x := by
  rw [walshCharacter_comm (u ^^^ v) x, walshCharacter_comm u x, walshCharacter_comm v x]
  exact walshCharacter_xor_right x u v

/-- Self-product of `walshCharacter` is `1`. -/
@[simp, grind =]
theorem walshCharacter_mul_self {w : ℕ} (u x : BitVec w) :
    walshCharacter u x * walshCharacter u x = 1 := by
  rw [← walshCharacter_xor_right, BitVec.xor_self, walshCharacter_zero_right]

/-- Square of `walshCharacter` is `1`. -/
@[simp, grind =]
theorem walshCharacter_sq {w : ℕ} (u x : BitVec w) :
    (walshCharacter u x) ^ 2 = 1 := by
  rw [sq, walshCharacter_mul_self]

/-- Unit absolute value of `walshCharacter`. -/
@[simp, grind =]
theorem abs_walshCharacter {w : ℕ} (u x : BitVec w) :
    |walshCharacter u x| = 1 := by
  rw [walshCharacter_def, abs_pow, abs_neg, abs_one, one_pow]

private def xorPerm {w : ℕ} (y : BitVec w) : BitVec w ≃ BitVec w where
  toFun z := y ^^^ z
  invFun z := y ^^^ z
  left_inv z := by
    dsimp only
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  right_inv z := by
    dsimp only
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private lemma sum_walshCharacter_eq_ite {w : ℕ} (d : BitVec w) :
    (∑ x : BitVec w, walshCharacter d x) = if d = 0#w then (2 : ℝ) ^ w else 0 := by
  split_ifs with hd
  · subst hd
    simp only [walshCharacter_zero_left, Finset.sum_const, Finset.card_univ, card_bitVec_eq,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · have hne : ∃ i : Fin w, d[i.1] = true := by
      by_contra hall
      push Not at hall
      apply hd
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hfi : d[i] ≠ true := hall ⟨i, hi⟩
      simp only [BitVec.getElem_zero]
      cases h : d[i]
      · rfl
      · exact (hfi h).elim
    obtain ⟨i, hi⟩ := hne
    let e : BitVec w := BitVec.twoPow w i.1
    have hinner : bitVecInner d e = 1 := by
      rw [bitVecInner_def, hammingWeight_def]
      have hfilt : (Finset.univ.filter fun j : Fin w ↦ (d &&& e)[j.1] = true) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          BitVec.getElem_and, e, BitVec.getElem_twoPow]
        by_cases hji : j = i
        · subst hji
          simp [hi]
        · have hne_nat : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
          simp [hji, hne_nat]
      rw [hfilt, Finset.card_singleton]
    have hchi : walshCharacter d e = -1 := by
      rw [walshCharacter_def, hinner, pow_one]
    have hneg : (∑ x : BitVec w, walshCharacter d x) =
        -(∑ x : BitVec w, walshCharacter d x) := by
      conv_lhs => rw [← Equiv.sum_comp (xorPerm e)]
      change (∑ x : BitVec w, walshCharacter d (e ^^^ x)) = _
      simp_rw [walshCharacter_xor_right, hchi, neg_one_mul, Finset.sum_neg_distrib]
    linarith

/-- Orthogonality of `walshCharacter` over `BitVec w`:
`∑ x : BitVec w, walshCharacter u x * walshCharacter v x = if u = v then (2 : ℝ) ^ w else 0`. -/
theorem sum_walshCharacter_mul {w : ℕ} (u v : BitVec w) :
    (∑ x : BitVec w, walshCharacter u x * walshCharacter v x) =
      if u = v then (2 : ℝ) ^ w else 0 := by
  simp_rw [← walshCharacter_xor_left]
  rw [sum_walshCharacter_eq_ite (u ^^^ v)]
  have hiff : u ^^^ v = 0#w ↔ u = v := by
    constructor
    · intro h
      calc u = u ^^^ (v ^^^ v) := by rw [BitVec.xor_self, BitVec.xor_zero]
        _ = (u ^^^ v) ^^^ v := (BitVec.xor_assoc u v v).symm
        _ = v := by rw [h, BitVec.zero_xor]
    · rintro rfl
      exact BitVec.xor_self
  simp only [hiff]

/-- Normalized real-valued Walsh–Hadamard transform on `BitVec w`:
`booleanWalshTransform f u = 2 ^ (-(w : ℝ) / 2) * ∑ x : BitVec w, f x * walshCharacter u x`. -/
@[expose] noncomputable def booleanWalshTransform {w : ℕ} (f : BitVec w → ℝ) (u : BitVec w) : ℝ :=
  (2 : ℝ) ^ (-(w : ℝ) / 2) * ∑ x : BitVec w, f x * walshCharacter u x

/-- Definitional expansion of `PaperLib.Data.BitVec.GrayPopcountWalsh.booleanWalshTransform`. -/
theorem booleanWalshTransform_def {w : ℕ} (f : BitVec w → ℝ) (u : BitVec w) :
    booleanWalshTransform f u =
      (2 : ℝ) ^ (-(w : ℝ) / 2) * ∑ x : BitVec w, f x * walshCharacter u x :=
  rfl

private lemma walsh_scale_sq_mul_two_pow (w : ℕ) :
    (2 : ℝ) ^ (-(w : ℝ) / 2) * (2 : ℝ) ^ (-(w : ℝ) / 2) * (2 : ℝ) ^ w = 1 := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast (2 : ℝ) w,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hexp : -(w : ℝ) / 2 + -(w : ℝ) / 2 + (w : ℝ) = 0 := by ring
  rw [hexp, Real.rpow_zero]

/-- Pointwise involutivity of `booleanWalshTransform`:
`booleanWalshTransform (booleanWalshTransform f) x = f x`. -/
@[simp, grind =]
theorem booleanWalshTransform_involutive {w : ℕ} (f : BitVec w → ℝ) (x : BitVec w) :
    booleanWalshTransform (booleanWalshTransform f) x = f x := by
  rw [booleanWalshTransform_def]
  calc (2 : ℝ) ^ (-(w : ℝ) / 2) *
        ∑ u : BitVec w, booleanWalshTransform f u * walshCharacter x u
      = ∑ u : BitVec w, ∑ y : BitVec w,
          f y * ((2 : ℝ) ^ (-(w : ℝ) / 2) * (2 : ℝ) ^ (-(w : ℝ) / 2) *
            (walshCharacter y u * walshCharacter x u)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [booleanWalshTransform_def, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [walshCharacter_comm u y, walshCharacter_comm x u]
        ring
    _ = ∑ y : BitVec w, f y *
          ((2 : ℝ) ^ (-(w : ℝ) / 2) * (2 : ℝ) ^ (-(w : ℝ) / 2) *
            ∑ u : BitVec w, walshCharacter y u * walshCharacter x u) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ = ∑ y : BitVec w, f y * (if y = x then 1 else 0) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [sum_walshCharacter_mul y x]
        split_ifs <;> simp [walsh_scale_sq_mul_two_pow w]
    _ = f x := by simp

/-- Plancherel identity for `booleanWalshTransform` on `BitVec w → ℝ`:
`∑ u : BitVec w, booleanWalshTransform f u * booleanWalshTransform g u =
  ∑ x : BitVec w, f x * g x`. -/
theorem booleanWalshTransform_plancherel {w : ℕ} (f g : BitVec w → ℝ) :
    (∑ u : BitVec w, booleanWalshTransform f u * booleanWalshTransform g u) =
      ∑ x : BitVec w, f x * g x := by
  simp_rw [booleanWalshTransform_def]
  calc (∑ u : BitVec w,
          ((2 : ℝ) ^ (-(w : ℝ) / 2) * ∑ x : BitVec w, f x * walshCharacter u x) *
            ((2 : ℝ) ^ (-(w : ℝ) / 2) * ∑ y : BitVec w, g y * walshCharacter u y))
      = ∑ u : BitVec w, ∑ x : BitVec w, ∑ y : BitVec w,
          (2 : ℝ) ^ (-(w : ℝ) / 2) * (2 : ℝ) ^ (-(w : ℝ) / 2) *
            (f x * g y * (walshCharacter x u * walshCharacter y u)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hstep :
            ((2 : ℝ) ^ (-(w : ℝ) / 2) * ∑ x : BitVec w, f x * walshCharacter u x) *
              ((2 : ℝ) ^ (-(w : ℝ) / 2) * ∑ y : BitVec w, g y * walshCharacter u y) =
            (2 : ℝ) ^ (-(w : ℝ) / 2) * (2 : ℝ) ^ (-(w : ℝ) / 2) *
              ((∑ x : BitVec w, f x * walshCharacter u x) *
                (∑ y : BitVec w, g y * walshCharacter u y)) := by ring
        rw [hstep, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [walshCharacter_comm u x, walshCharacter_comm u y]
        ring
    _ = ∑ x : BitVec w, ∑ y : BitVec w,
          f x * g y * ((2 : ℝ) ^ (-(w : ℝ) / 2) * (2 : ℝ) ^ (-(w : ℝ) / 2) *
            ∑ u : BitVec w, walshCharacter x u * walshCharacter y u) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
    _ = ∑ x : BitVec w, ∑ y : BitVec w, f x * g y * (if x = y then 1 else 0) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [sum_walshCharacter_mul x y]
        split_ifs <;> simp [walsh_scale_sq_mul_two_pow w]
    _ = ∑ x : BitVec w, f x * g x := by
        refine Finset.sum_congr rfl fun x _ ↦ by simp

/-- Parseval identity for `booleanWalshTransform` on `BitVec w → ℝ`:
`∑ u : BitVec w, (booleanWalshTransform f u) ^ 2 = ∑ x : BitVec w, (f x) ^ 2`. -/
theorem booleanWalshTransform_parseval {w : ℕ} (f : BitVec w → ℝ) :
    (∑ u : BitVec w, (booleanWalshTransform f u) ^ 2) = ∑ x : BitVec w, (f x) ^ 2 := by
  simp_rw [sq]
  exact booleanWalshTransform_plancherel f f

/-- XOR convolution on `BitVec w → ℝ`:
`(f * g)(x) = ∑ y : BitVec w, f y * g (x ^^^ y)`. -/
@[expose] def booleanWalshConvolution {w : ℕ} (f g : BitVec w → ℝ) (x : BitVec w) : ℝ :=
  ∑ y : BitVec w, f y * g (x ^^^ y)

/-- Definitional expansion of `PaperLib.Data.BitVec.GrayPopcountWalsh.booleanWalshConvolution`. -/
theorem booleanWalshConvolution_def {w : ℕ} (f g : BitVec w → ℝ) (x : BitVec w) :
    booleanWalshConvolution f g x = ∑ y : BitVec w, f y * g (x ^^^ y) :=
  rfl

/-- XOR convolution theorem for the normalized Boolean Walsh–Hadamard transform:
`booleanWalshTransform (booleanWalshConvolution f g) u =`
`  (2 : ℝ) ^ ((w : ℝ) / 2) * (booleanWalshTransform f u * booleanWalshTransform g u)`. -/
theorem booleanWalshTransform_convolution {w : ℕ} (f g : BitVec w → ℝ) (u : BitVec w) :
    booleanWalshTransform (booleanWalshConvolution f g) u =
      (2 : ℝ) ^ ((w : ℝ) / 2) * (booleanWalshTransform f u * booleanWalshTransform g u) := by
  rw [booleanWalshTransform_def, booleanWalshTransform_def, booleanWalshTransform_def]
  simp_rw [booleanWalshConvolution_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : BitVec w,
      (∑ x : BitVec w, f y * g (x ^^^ y) * walshCharacter u x) =
        f y * walshCharacter u y * ∑ z : BitVec w, g z * walshCharacter u z := by
    intro y
    rw [← Equiv.sum_comp (xorPerm y), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    change f y * g ((y ^^^ z) ^^^ y) * walshCharacter u (y ^^^ z) =
      f y * walshCharacter u y * (g z * walshCharacter u z)
    have hxor_z : (y ^^^ z) ^^^ y = z := by
      rw [BitVec.xor_comm y z, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [hxor_z, walshCharacter_xor_right u y z]
    ring
  simp_rw [hinner, ← Finset.sum_mul]
  have hrpow : (2 : ℝ) ^ ((w : ℝ) / 2) * ((2 : ℝ) ^ (-(w : ℝ) / 2) * (2 : ℝ) ^ (-(w : ℝ) / 2)) =
      (2 : ℝ) ^ (-(w : ℝ) / 2) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  calc
    (2 : ℝ) ^ (-(w : ℝ) / 2) *
        ((∑ y : BitVec w, f y * walshCharacter u y) *
          ∑ z : BitVec w, g z * walshCharacter u z)
      = ((2 : ℝ) ^ ((w : ℝ) / 2) * ((2 : ℝ) ^ (-(w : ℝ) / 2) * (2 : ℝ) ^ (-(w : ℝ) / 2))) *
          ((∑ y : BitVec w, f y * walshCharacter u y) *
            ∑ z : BitVec w, g z * walshCharacter u z) := by
        rw [hrpow]
    _ = (2 : ℝ) ^ ((w : ℝ) / 2) *
          (((2 : ℝ) ^ (-(w : ℝ) / 2) * ∑ x : BitVec w, f x * walshCharacter u x) *
            ((2 : ℝ) ^ (-(w : ℝ) / 2) * ∑ x : BitVec w, g x * walshCharacter u x)) := by
        ring

/-- A Boolean function `f : BitVec w → Bool` is *bent* if its normalized Walsh–Hadamard transform
of the `±1` sign encoding `x ↦ if f x then -1 else 1` has unit magnitude `1` at every frequency
`u : BitVec w`. -/
@[expose] def IsBooleanBent {w : ℕ} (f : BitVec w → Bool) : Prop :=
  ∀ u : BitVec w, |booleanWalshTransform (fun x ↦ if f x then (-1 : ℝ) else 1) u| = 1

/-- Definitional expansion of `PaperLib.Data.BitVec.GrayPopcountWalsh.IsBooleanBent`. -/
theorem isBooleanBent_def {w : ℕ} (f : BitVec w → Bool) :
    IsBooleanBent f =
      ∀ u : BitVec w, |booleanWalshTransform (fun x ↦ if f x then (-1 : ℝ) else 1) u| = 1 :=
  rfl

/-- Logical equivalence unfolding `IsBooleanBent f` into the pointwise Walsh–Hadamard spectral
flatness condition `∀ u : BitVec w,
  |booleanWalshTransform (fun x ↦ if f x then (-1 : ℝ) else 1) u| = 1`. -/
@[grind =]
theorem isBooleanBent_iff {w : ℕ} (f : BitVec w → Bool) :
    IsBooleanBent f ↔
      ∀ u : BitVec w, |booleanWalshTransform (fun x ↦ if f x then (-1 : ℝ) else 1) u| = 1 :=
  Iff.rfl

/-- **Rothaus–Dillon Bent Weight Equidistribution Law**: for every `m ≥ 1` and every bent Boolean
function `f : BitVec (2 * m) → Bool`, the Hamming weight (number of `true` inputs) of `f` equals
either `2 ^ (2 * m - 1) - 2 ^ (m - 1)` or `2 ^ (2 * m - 1) + 2 ^ (m - 1)`. -/
theorem bent_equidistribution {m : ℕ} (hm : 1 ≤ m) {f : BitVec (2 * m) → Bool}
    (hf : IsBooleanBent f) :
    (Finset.univ.filter fun x : BitVec (2 * m) ↦ f x = true).card =
        2 ^ (2 * m - 1) - 2 ^ (m - 1) ∨
      (Finset.univ.filter fun x : BitVec (2 * m) ↦ f x = true).card =
        2 ^ (2 * m - 1) + 2 ^ (m - 1) := by
  have h0 := hf (0#(2 * m))
  rw [booleanWalshTransform_def] at h0
  simp_rw [walshCharacter_zero_left, mul_one] at h0
  set T : ℕ := (Finset.univ.filter fun x : BitVec (2 * m) ↦ f x = true).card
  set F : ℕ := (Finset.univ.filter fun x : BitVec (2 * m) ↦ f x ≠ true).card
  have hpart : T + F = 2 ^ (2 * m) := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitVec (2 * m)))) (fun x ↦ f x = true)
    simpa [T, F, Finset.card_univ, card_bitVec_eq] using hsum
  have hsum_sign : (∑ x : BitVec (2 * m), if f x = true then (-1 : ℝ) else 1) =
      (F : ℝ) - (T : ℝ) := by
    have hsplit : ∀ x : BitVec (2 * m),
        (if f x = true then (-1 : ℝ) else 1) =
          (if ¬ (f x = true) then (1 : ℝ) else 0) - (if f x = true then (1 : ℝ) else 0) := by
      intro x
      cases f x <;> simp
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_boole]
    rfl
  have hF_real : (F : ℝ) = (2 : ℝ) ^ (2 * m) - (T : ℝ) := by
    have hpart_real : (T : ℝ) + (F : ℝ) = (2 : ℝ) ^ (2 * m) := by exact_mod_cast hpart
    linarith
  have hsum_eq : (∑ x : BitVec (2 * m), if f x then (-1 : ℝ) else 1) =
      (2 : ℝ) ^ (2 * m) - 2 * (T : ℝ) := by
    have _hsum' : (∑ x : BitVec (2 * m), if f x then (-1 : ℝ) else 1) = (F : ℝ) - (T : ℝ) := by
      simpa using hsum_sign
    linarith
  rw [hsum_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)] at h0
  have hrpow_m : (2 : ℝ) ^ (-((2 * m : ℕ) : ℝ) / 2) = ((2 : ℝ) ^ m)⁻¹ := by
    have hexp : -((2 * m : ℕ) : ℝ) / 2 = -(m : ℝ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [hrpow_m] at h0
  have habs_val : |(2 : ℝ) ^ (2 * m) - 2 * (T : ℝ)| = (2 : ℝ) ^ m := by
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    calc
      |(2 : ℝ) ^ (2 * m) - 2 * (T : ℝ)|
        = (2 : ℝ) ^ m * (((2 : ℝ) ^ m)⁻¹ * |(2 : ℝ) ^ (2 * m) - 2 * (T : ℝ)|) := by
          rw [mul_inv_cancel_left₀ h2m_pos.ne']
      _ = (2 : ℝ) ^ m * 1 := by rw [h0]
      _ = (2 : ℝ) ^ m := mul_one _
  have hpow_split1 : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [show 2 * (k + 1) - 1 = (2 * k + 1) by omega, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      pow_succ']
  have hpow_split2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [show k + 1 - 1 = k by omega, pow_succ']
  rcases (abs_eq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)).mp habs_val with hplus | hminus
  · left
    have hle : 2 ^ (m - 1) ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hnat : (2 : ℝ) * (T : ℝ) = (2 : ℝ) * ((2 ^ (2 * m - 1) - 2 ^ (m - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hle]
      have hp1 : ((2 ^ (2 * m) : ℕ) : ℝ) = 2 * ((2 ^ (2 * m - 1) : ℕ) : ℝ) := by
        exact_mod_cast hpow_split1
      have hp2 : ((2 ^ m : ℕ) : ℝ) = 2 * ((2 ^ (m - 1) : ℕ) : ℝ) := by
        exact_mod_cast hpow_split2
      push_cast at hplus hp1 hp2 ⊢
      linarith
    have hT_real : (T : ℝ) = ((2 ^ (2 * m - 1) - 2 ^ (m - 1) : ℕ) : ℝ) := by linarith
    exact Nat.cast_injective hT_real
  · right
    have hnat : (2 : ℝ) * (T : ℝ) = (2 : ℝ) * ((2 ^ (2 * m - 1) + 2 ^ (m - 1) : ℕ) : ℝ) := by
      have hp1 : ((2 ^ (2 * m) : ℕ) : ℝ) = 2 * ((2 ^ (2 * m - 1) : ℕ) : ℝ) := by
        exact_mod_cast hpow_split1
      have hp2 : ((2 ^ m : ℕ) : ℝ) = 2 * ((2 ^ (m - 1) : ℕ) : ℝ) := by
        exact_mod_cast hpow_split2
      push_cast at hminus hp1 hp2 ⊢
      linarith
    have hT_real : (T : ℝ) = ((2 ^ (2 * m - 1) + 2 ^ (m - 1) : ℕ) : ℝ) := by linarith
    exact Nat.cast_injective hT_real

private lemma isBooleanBent_andTwo : IsBooleanBent (fun x : BitVec 2 ↦ x[0] && x[1]) := by
  rw [isBooleanBent_iff]
  intro u
  rw [booleanWalshTransform_def]
  have hpow : (2 : ℝ) ^ (-((2 : ℕ) : ℝ) / 2) = (2 : ℝ)⁻¹ := by
    have hexp : -((2 : ℕ) : ℝ) / 2 = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
  rw [hpow]
  have hsum_eq :
      (∑ x : BitVec 2, (if (x[0] && x[1]) = true then (-1 : ℝ) else 1) * walshCharacter u x) =
        walshCharacter u (0#2) + walshCharacter u (1#2) +
          walshCharacter u (2#2) - walshCharacter u (3#2) := by
    let e : BitVec 2 ≃ Fin 4 := (BitVec.equivFin (m := 2)).toEquiv.trans (finCongr (by decide))
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_four]
    have h0 : e.symm 0 = 0#2 := rfl
    have h1 : e.symm 1 = 1#2 := rfl
    have h2 : e.symm 2 = 2#2 := rfl
    have h3 : e.symm 3 = 3#2 := rfl
    rw [h0, h1, h2, h3]
    have hb0 : ((0#2)[0] && (0#2)[1]) = false := by decide
    have hb1 : ((1#2)[0] && (1#2)[1]) = false := by decide
    have hb2 : ((2#2)[0] && (2#2)[1]) = false := by decide
    have hb3 : ((3#2)[0] && (3#2)[1]) = true := by decide
    simp only [hb0, hb1, hb2, hb3, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
    ring
  rw [hsum_eq]
  have hu : u = 0#2 ∨ u = 1#2 ∨ u = 2#2 ∨ u = 3#2 := by
    have hlt : u.toNat < 4 := u.isLt
    have hcases : u.toNat = 0 ∨ u.toNat = 1 ∨ u.toNat = 2 ∨ u.toNat = 3 := by omega
    rcases hcases with h | h | h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; exact BitVec.eq_of_toNat_eq h
  have hchi : ∀ a b : BitVec 2, walshCharacter a b = (-1 : ℝ) ^ bitVecInner a b := fun _ _ ↦ rfl
  rcases hu with rfl | rfl | rfl | rfl
  · rw [hchi, hchi, hchi, hchi,
      show bitVecInner 0#2 0#2 = 0 by decide, show bitVecInner 0#2 1#2 = 0 by decide,
      show bitVecInner 0#2 2#2 = 0 by decide, show bitVecInner 0#2 3#2 = 0 by decide]
    norm_num
  · rw [hchi, hchi, hchi, hchi,
      show bitVecInner 1#2 0#2 = 0 by decide, show bitVecInner 1#2 1#2 = 1 by decide,
      show bitVecInner 1#2 2#2 = 0 by decide, show bitVecInner 1#2 3#2 = 1 by decide]
    norm_num
  · rw [hchi, hchi, hchi, hchi,
      show bitVecInner 2#2 0#2 = 0 by decide, show bitVecInner 2#2 1#2 = 0 by decide,
      show bitVecInner 2#2 2#2 = 1 by decide, show bitVecInner 2#2 3#2 = 1 by decide]
    norm_num
  · rw [hchi, hchi, hchi, hchi,
      show bitVecInner 3#2 0#2 = 0 by decide, show bitVecInner 3#2 1#2 = 1 by decide,
      show bitVecInner 3#2 2#2 = 1 by decide, show bitVecInner 3#2 3#2 = 2 by decide]
    norm_num

/-- Non-degenerate positive witness: there exists a bent Boolean function on `BitVec 2`. -/
theorem exists_isBooleanBent_two : ∃ f : BitVec 2 → Bool, IsBooleanBent f :=
  ⟨fun x ↦ x[0] && x[1], isBooleanBent_andTwo⟩

private def bitVecSplitEquiv (a b : ℕ) : BitVec (a + b) ≃ BitVec a × BitVec b where
  toFun z := (z.extractLsb' b a, z.truncate b)
  invFun p := p.1 ++ p.2
  left_inv z := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    rw [BitVec.getElem_append]
    split_ifs with hlt
    · simp [BitVec.truncate, BitVec.getLsbD_eq_getElem hi]
    · rw [BitVec.getElem_extractLsb', Nat.add_sub_cancel' (Nat.le_of_not_lt hlt),
        BitVec.getLsbD_eq_getElem hi]
  right_inv p := by
    ext i hi
    · rw [BitVec.getElem_extractLsb', BitVec.getLsbD_eq_getElem (by omega),
        BitVec.getElem_append]
      simp only [show ¬ (b + i < b) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    · dsimp only
      rw [show (p.1 ++ p.2).truncate b = (p.1 ++ p.2).setWidth b from rfl,
        BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_append]
      simp only [hi, ↓reduceDIte]

private lemma bitVecInner_append {a b : ℕ} (u₁ x₁ : BitVec a) (u₂ x₂ : BitVec b) :
    bitVecInner (u₁ ++ u₂) (x₁ ++ x₂) = bitVecInner u₁ x₁ + bitVecInner u₂ x₂ := by
  rw [bitVecInner_eq_sum, bitVecInner_eq_sum, bitVecInner_eq_sum]
  rw [← Equiv.sum_comp (finCongr (Nat.add_comm b a)), Fin.sum_univ_add, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (finCongr (Nat.add_comm b a) (Fin.natAdd b k)).1 = b + k.1 := rfl
    simp only [hk, BitVec.getElem_append, show ¬ (b + k.1 < b) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (finCongr (Nat.add_comm b a) (Fin.castAdd a j)).1 = j.1 := rfl
    simp only [hj, BitVec.getElem_append, j.2, ↓reduceDIte]

private lemma walshCharacter_append {a b : ℕ} (u₁ x₁ : BitVec a) (u₂ x₂ : BitVec b) :
    walshCharacter (u₁ ++ u₂) (x₁ ++ x₂) = walshCharacter u₁ x₁ * walshCharacter u₂ x₂ := by
  rw [walshCharacter_def, walshCharacter_def, walshCharacter_def, bitVecInner_append, pow_add]

private lemma isBooleanBent_directSum {a b : ℕ} {f : BitVec a → Bool} {g : BitVec b → Bool}
    (hf : IsBooleanBent f) (hg : IsBooleanBent g) :
    IsBooleanBent (fun z : BitVec (a + b) ↦ xor (f (z.extractLsb' b a)) (g (z.truncate b))) := by
  rw [isBooleanBent_iff] at hf hg ⊢
  intro u
  set u₁ : BitVec a := u.extractLsb' b a
  set u₂ : BitVec b := u.truncate b
  have hu : u = u₁ ++ u₂ := ((bitVecSplitEquiv a b).left_inv u).symm
  have htrans :
      booleanWalshTransform
          (fun z : BitVec (a + b) ↦
            if xor (f (z.extractLsb' b a)) (g (z.truncate b)) then (-1 : ℝ) else 1) u =
        booleanWalshTransform (fun x : BitVec a ↦ if f x then (-1 : ℝ) else 1) u₁ *
          booleanWalshTransform (fun y : BitVec b ↦ if g y then (-1 : ℝ) else 1) u₂ := by
    rw [booleanWalshTransform_def, booleanWalshTransform_def, booleanWalshTransform_def]
    rw [← Equiv.sum_comp (bitVecSplitEquiv a b).symm]
    have hprod :
        (∑ p : BitVec a × BitVec b,
            (if xor (f ((p.1 ++ p.2).extractLsb' b a)) (g ((p.1 ++ p.2).truncate b)) then (-1 : ℝ)
              else 1) * walshCharacter u (p.1 ++ p.2)) =
          (∑ x : BitVec a, (if f x then (-1 : ℝ) else 1) * walshCharacter u₁ x) *
            (∑ y : BitVec b, (if g y then (-1 : ℝ) else 1) * walshCharacter u₂ y) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hx : (x ++ y).extractLsb' b a = x :=
        congrArg Prod.fst ((bitVecSplitEquiv a b).right_inv (x, y))
      have hy : (x ++ y).truncate b = y :=
        congrArg Prod.snd ((bitVecSplitEquiv a b).right_inv (x, y))
      have hsign : ∀ b₁ b₂ : Bool,
          (if xor b₁ b₂ then (-1 : ℝ) else 1) =
            (if b₁ then (-1 : ℝ) else 1) * (if b₂ then (-1 : ℝ) else 1) := by
        intro b₁ b₂
        cases b₁ <;> cases b₂ <;> norm_num
      rw [hx, hy, hsign, hu, walshCharacter_append]
      ring
    change (2 : ℝ) ^ (-((a + b : ℕ) : ℝ) / 2) *
        (∑ p : BitVec a × BitVec b,
          (if xor (f ((p.1 ++ p.2).extractLsb' b a)) (g ((p.1 ++ p.2).truncate b)) then (-1 : ℝ)
            else 1) * walshCharacter u (p.1 ++ p.2)) = _
    rw [hprod]
    have hrpow : (2 : ℝ) ^ (-((a + b : ℕ) : ℝ) / 2) =
        (2 : ℝ) ^ (-(a : ℝ) / 2) * (2 : ℝ) ^ (-(b : ℝ) / 2) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      push_cast
      ring
    rw [hrpow]
    ring
  rw [htrans, abs_mul, hf u₁, hg u₂, mul_one]

/-- Non-degenerate positive witness in every even dimension `2 * m` (`m : ℕ`): there exists a bent
Boolean function on `BitVec (2 * m)`. -/
theorem exists_isBooleanBent_even (m : ℕ) : ∃ f : BitVec (2 * m) → Bool, IsBooleanBent f := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ false, ?_⟩
    rw [isBooleanBent_iff]
    intro u
    rw [booleanWalshTransform_def]
    have huniv : (Finset.univ : Finset (BitVec 0)) = {0#0} := by
      ext x
      simp [Subsingleton.elim x (0#0)]
    rw [huniv, Finset.sum_singleton, walshCharacter_zero_right]
    norm_num
  | succ k ih =>
    rcases ih with ⟨f, hf⟩
    rw [Nat.mul_succ]
    exact ⟨_, isBooleanBent_directSum hf isBooleanBent_andTwo⟩

/-- Negative witness for every positive dimension `m + 1`: no constant Boolean function on
`BitVec (m + 1)` is bent. -/
theorem not_isBooleanBent_const (m : ℕ) (b : Bool) :
    ¬ IsBooleanBent (fun _ : BitVec (m + 1) ↦ b) := by
  intro hb
  have h0 := (isBooleanBent_iff _).mp hb (0#(m + 1))
  rw [booleanWalshTransform_def] at h0
  simp_rw [walshCharacter_zero_left, mul_one, Finset.sum_const, Finset.card_univ, card_bitVec_eq,
    nsmul_eq_mul] at h0
  have hsign : |(if b = true then (-1 : ℝ) else 1)| = 1 := by cases b <;> norm_num
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have h2pow_pos : (0 : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := by positivity
  rw [abs_mul, abs_mul, abs_of_pos hpow_pos, abs_of_pos h2pow_pos, hsign, mul_one] at h0
  have hlhs : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) * ((2 ^ (m + 1) : ℕ) : ℝ) =
      (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (m + 1),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [hlhs] at h0
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  linarith

/-- Non-degenerate negative witness on `BitVec 2`: there exists a Boolean function on `BitVec 2`
that is not bent. -/
theorem exists_not_isBooleanBent_two : ∃ f : BitVec 2 → Bool, ¬ IsBooleanBent f :=
  ⟨fun _ ↦ false, not_isBooleanBent_const 1 false⟩

/-- Non-degenerate positive witness on `BitVec 3`: `toGrayCode (3#3)` and `toGrayCode (4#3)` have
Hamming distance `1` across the central reflection boundary. -/
theorem exists_hammingDist_toGray_succ_three :
    ∃ x : BitVec 3, x ≠ 0#3 ∧ hammingDist (toGrayCode x) (toGrayCode (x + 1)) = 1 :=
  ⟨3#3, by decide, hammingDist_toGray_succ_eq_one (by decide) (3#3)⟩

end PaperLib.Data.BitVec.GrayPopcountWalsh
