module

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute
public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ABY 2PC: Full 2-Party A↔B↔Y Share Conversions

Formalizes Demmler, Schneider, and Zohner (NDSS 2015, *ABY — A Framework for Efficient
Mixed-Protocol Secure Two-Party Computation*) purely over `Mathlib`, `Cslib`, and `CslibFrontier`:

1. **2-Party Sharing Types (`AShare`, `BShare`, `YShare`)** and `k`-bit binary/ring encoding
   (`aby2BitsToZMod`, `aby2ZModToBits`) with Kolesnikov–Schneider / ABY 1-AND-gate ripple-carry
   adder (`aby2RippleAdd`).
2. **Boolean-to-Arithmetic (`aby2B2ABit`, `aby2B2A`, `aby2B2AProtocol`)** in `batchOTWorld`:
   `P₀` masks each weighted bit with uniform `r j : ZMod (2^k)` and offers both masked values
   via `k` parallel 1-out-of-2 OTs; `P₁` chooses with `b₁ j` (`aby2B2A_correct`,
   `perfectSemiHonestPrivate_aby2B2A`).
3. **Yao-to-Boolean (`aby2Y2B`, `aby2Y2BProtocol`)**: zero-communication point-and-permute
   colour-bit extraction compatible with `Cslib.Crypto.Garbling.PointPermute.decodeWord`
   (`aby2Y2B_correct`, `aby2Y2B_decodeWord_eq`, `perfectSemiHonestPrivate_aby2Y2B`).
4. **Boolean-to-Yao (`aby2B2Y`, `aby2B2YProtocol`)** in `batchOTWorld`: `P₀` samples fresh wire
   labels and offers `(lbl j (b₀ j), lbl j (! b₀ j))`; `P₁` chooses with `b₁ j`
   (`aby2B2Y_correct`, `perfectSemiHonestPrivate_aby2B2Y`).
5. **Yao-to-Arithmetic (`aby2Y2A`) and Arithmetic-to-Yao (`aby2A2Y`)** in the garbled `k`-bit
   ripple-carry adder hybrid (`garbledAdderWorld`): additive masking `y = (x + r) mod 2^k` for
   `Y2A` and garbled addition of arithmetic shares for `A2Y` (`aby2Y2A_correct`,
   `perfectSemiHonestPrivate_aby2Y2A`, `aby2A2Y_correct`, `perfectSemiHonestPrivate_aby2A2Y`).
6. **Round-Trip Compositions & Concrete Witness**: `A → Y → B → A` (`aby2_roundtrip_A_Y_B_A`),
   `B → A → Y → B` (`aby2_roundtrip_B_A_Y_B`), and a concrete `k = 4` (`ZMod 16`), `x = 11`
   (`1011₂`) non-vacuity witness (`witness_aby2_k4_x11`) with explicit `aby2B2A` OT trace.

## References
* D. Demmler, T. Schneider, and M. Zohner, *ABY - A Framework for Efficient Mixed-Protocol
  Secure Two-Party Computation*, NDSS 2015, doi:10.14722/ndss.2015.23113.
* D. Beaver, S. Micali, and P. Rogaway, *The Round Complexity of Secure Protocols*, STOC 1990.
* O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*, Cambridge
  University Press, 2004, Section 7.2.2.1 (Definition 7.2.1).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.MultipartyComputation

open Cslib Cslib.Crypto.Protocols.MPC Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ## Section 1: Bit/ZMod Encoding, Ripple-Carry Adder, and ABY Sharing Types -/

/-- Cast a Boolean bit to `0` or `1` in `ZMod (2 ^ k)`. -/
@[expose] def aby2BoolToZMod {k : ℕ} (b : Bool) : ZMod (2 ^ k) :=
  if b then 1 else 0

/-- Interpret a `k`-bit vector (LSB first) as a natural number `< 2 ^ k`. -/
@[expose] def aby2BitsToNat {k : ℕ} (bits : Fin k → Bool) : ℕ :=
  ∑ j : Fin k, if bits j then 2 ^ j.1 else 0

/-- Interpret a `k`-bit vector (LSB first) as an element of `ZMod (2 ^ k)`. -/
@[expose] def aby2BitsToZMod {k : ℕ} (bits : Fin k → Bool) : ZMod (2 ^ k) :=
  (aby2BitsToNat bits : ZMod (2 ^ k))

/-- Extract the `k` low bits (LSB first) of `x : ZMod (2 ^ k)`. -/
@[expose] def aby2ZModToBits {k : ℕ} (x : ZMod (2 ^ k)) : Fin k → Bool :=
  fun j => x.val.testBit j.1

/-- Bitwise XOR of two `k`-bit vectors. -/
@[expose] def aby2BitXor {k : ℕ} (a b : Fin k → Bool) : Fin k → Bool :=
  fun j => xor (a j) (b j)

@[simp] theorem aby2BitXor_apply {k : ℕ} (a b : Fin k → Bool) (j : Fin k) :
    aby2BitXor a b j = xor (a j) (b j) := rfl

theorem aby2BitXor_comm {k : ℕ} (a b : Fin k → Bool) :
    aby2BitXor a b = aby2BitXor b a :=
  funext fun j => Bool.xor_comm (a j) (b j)

theorem aby2BitXor_assoc {k : ℕ} (a b c : Fin k → Bool) :
    aby2BitXor (aby2BitXor a b) c = aby2BitXor a (aby2BitXor b c) :=
  funext fun j => Bool.xor_assoc (a j) (b j) (c j)

@[simp] theorem aby2BitXor_self {k : ℕ} (a : Fin k → Bool) :
    aby2BitXor a a = fun _ => false :=
  funext fun j => Bool.xor_self (a j)

@[simp] theorem aby2BitXor_false_left {k : ℕ} (a : Fin k → Bool) :
    aby2BitXor (fun _ => false) a = a :=
  funext fun j => Bool.false_xor (a j)

@[simp] theorem aby2BitXor_cancel_left {k : ℕ} (a b : Fin k → Bool) :
    aby2BitXor a (aby2BitXor a b) = b := by
  rw [← aby2BitXor_assoc, aby2BitXor_self, aby2BitXor_false_left]

theorem aby2BitsToZMod_eq_sum {k : ℕ} (bits : Fin k → Bool) :
    aby2BitsToZMod bits =
      ∑ j : Fin k, if bits j then (2 ^ j.1 : ZMod (2 ^ k)) else 0 := by
  simp only [aby2BitsToZMod, aby2BitsToNat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases bits j <;> simp

private theorem sum_range_pow_two_lt (k : ℕ) :
    (∑ i ∈ Finset.range k, 2 ^ i) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ']
    omega

theorem aby2BitsToNat_lt {k : ℕ} (bits : Fin k → Bool) :
    aby2BitsToNat bits < 2 ^ k := by
  have hrew : aby2BitsToNat bits =
      ∑ j : Fin k, (fun i => if h : i < k then if bits ⟨i, h⟩ then 2 ^ i else 0 else 0) j := by
    rw [aby2BitsToNat]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [dite_eq_left j.2, Fin.eta]
  have hrange := Fin.sum_univ_eq_sum_range
    (fun i => if h : i < k then if bits ⟨i, h⟩ then 2 ^ i else 0 else 0) k
  rw [hrew, hrange]
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i hi => ?_) (sum_range_pow_two_lt k)
  have hik : i < k := Finset.mem_range.mp hi
  simp only [dite_eq_left hik]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

private theorem aby2BitsToNat_testBit_eq (k n : ℕ) (hn : n < 2 ^ k) :
    (∑ j : Fin k, if n.testBit j.1 then 2 ^ j.1 else 0) = n := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by simp at hn; omega
    simp [hn0]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have hhalf : n / 2 < 2 ^ k := by rw [pow_succ'] at hn; omega
    have hrec := ih (n / 2) hhalf
    have hstep :
        (∑ j : Fin k, if n.testBit (j.1 + 1) then 2 ^ (j.1 + 1) else 0) =
          2 * (∑ j : Fin k, if (n / 2).testBit j.1 then 2 ^ j.1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.testBit_add_one, pow_succ']
      cases (n / 2).testBit j.1 <;> simp
    rw [Fin.val_zero, pow_zero]
    simp only [Fin.val_succ]
    rw [hstep, hrec]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have ht : n.testBit 0 = false := by rw [Nat.testBit_zero]; simp [h0]
      simp only [ht, Bool.false_eq_true, ↓reduceIte, zero_add]
      omega
    · have ht : n.testBit 0 = true := by rw [Nat.testBit_zero]; simp [h1]
      simp only [ht, ↓reduceIte]
      omega

/-- Converting `x : ZMod (2 ^ k)` to `k` bits and back recovers `x`. -/
theorem aby2BitsToZMod_zmodToBits {k : ℕ} (x : ZMod (2 ^ k)) :
    aby2BitsToZMod (aby2ZModToBits x) = x := by
  have hnat : aby2BitsToNat (aby2ZModToBits x) = x.val :=
    aby2BitsToNat_testBit_eq k x.val x.val_lt
  rw [aby2BitsToZMod, hnat, ZMod.natCast_zmod_val]

private theorem testBit_aby2BitsToNat {k : ℕ} (bits : Fin k → Bool) (j : Fin k) :
    (aby2BitsToNat bits).testBit j.1 = bits j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    have hsplit : aby2BitsToNat bits =
        (if bits 0 then 1 else 0) + 2 * aby2BitsToNat (fun i : Fin k => bits i.succ) := by
      rw [aby2BitsToNat, Fin.sum_univ_succ, Fin.val_zero, pow_zero, aby2BitsToNat, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, pow_succ']
      cases bits i.succ <;> simp
    rw [hsplit]
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Fin.val_zero, Nat.testBit_zero]
      cases bits 0 <;> simp
    · rw [Fin.val_succ, Nat.testBit_add_one]
      have hdiv : ((if bits 0 then 1 else 0) +
          2 * aby2BitsToNat (fun m : Fin k => bits m.succ)) / 2 =
          aby2BitsToNat (fun m : Fin k => bits m.succ) := by
        cases bits 0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      rw [hdiv]
      exact ih (fun m => bits m.succ) i

/-- Converting a `k`-bit vector to `ZMod (2 ^ k)` and back recovers the exact bit vector. -/
theorem aby2ZModToBits_bitsToZMod {k : ℕ} (bits : Fin k → Bool) :
    aby2ZModToBits (aby2BitsToZMod bits) = bits := by
  ext j
  rw [aby2ZModToBits, aby2BitsToZMod, ZMod.val_natCast_of_lt (aby2BitsToNat_lt bits),
    testBit_aby2BitsToNat]

/-! ### Kolesnikov–Schneider / ABY 1-AND-Gate Ripple-Carry Adder Circuit -/

/-- Full-adder sum bit `a ⊕ b ⊕ c`. -/
@[expose] def aby2FullAdderSum (a b c : Bool) : Bool :=
  xor (xor a b) c

/-- Kolesnikov–Schneider / ABY 1-AND-gate full-adder carry bit `c ⊕ ((a ⊕ c) ∧ (b ⊕ c))`. -/
@[expose] def aby2FullAdderCarry (a b c : Bool) : Bool :=
  xor c ((xor a c) && (xor b c))

/-- Carry into bit position `n` of the `k`-bit ripple-carry adder on bit streams `a, b`. -/
@[expose] def aby2RippleCarryAux (a b : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => aby2FullAdderCarry (a n) (b n) (aby2RippleCarryAux a b n)

/-- Carry into bit position `n` of the `k`-bit ripple-carry adder on `Fin k → Bool`. -/
@[expose] def aby2RippleCarry {k : ℕ} (a b : Fin k → Bool) (n : ℕ) : Bool :=
  aby2RippleCarryAux
    (fun i => if h : i < k then a ⟨i, h⟩ else false)
    (fun i => if h : i < k then b ⟨i, h⟩ else false) n

/-- `k`-bit ripple-carry adder circuit: bit `j` is `a j ⊕ b j ⊕ carry j`. -/
@[expose] def aby2RippleAdd {k : ℕ} (a b : Fin k → Bool) : Fin k → Bool :=
  fun j => aby2FullAdderSum (a j) (b j) (aby2RippleCarry a b j.1)

private theorem aby2RippleAdd_nat_aux (a b : ℕ → Bool) (n : ℕ) :
    (∑ i ∈ Finset.range n,
        if aby2FullAdderSum (a i) (b i) (aby2RippleCarryAux a b i) then 2 ^ i else 0) +
      (if aby2RippleCarryAux a b n then 2 ^ n else 0) =
    (∑ i ∈ Finset.range n, if a i then 2 ^ i else 0) +
      (∑ i ∈ Finset.range n, if b i then 2 ^ i else 0) := by
  induction n with
  | zero => simp [aby2RippleCarryAux]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep :
        (if aby2FullAdderSum (a n) (b n) (aby2RippleCarryAux a b n) then 2 ^ n else 0) +
          (if aby2RippleCarryAux a b (n + 1) then 2 ^ (n + 1) else 0) =
        (if a n then 2 ^ n else 0) + (if b n then 2 ^ n else 0) +
          (if aby2RippleCarryAux a b n then 2 ^ n else 0) := by
      simp only [aby2RippleCarryAux, pow_succ']
      cases a n <;> cases b n <;> cases aby2RippleCarryAux a b n <;>
        simp [aby2FullAdderSum, aby2FullAdderCarry] <;> ring
    linarith

/-- Correctness of the `k`-bit ripple-carry adder modulo `2 ^ k`. -/
theorem aby2BitsToZMod_rippleAdd {k : ℕ} (a b : Fin k → Bool) :
    aby2BitsToZMod (aby2RippleAdd a b) = aby2BitsToZMod a + aby2BitsToZMod b := by
  let af : ℕ → Bool := fun i => if h : i < k then a ⟨i, h⟩ else false
  let bf : ℕ → Bool := fun i => if h : i < k then b ⟨i, h⟩ else false
  have haux := congrArg (Nat.cast (R := ZMod (2 ^ k))) (aby2RippleAdd_nat_aux af bf k)
  have hsum_eq : ∀ (f : Fin k → Bool) (g : ℕ → Bool),
      (∀ (i : ℕ) (h : i < k), g i = f ⟨i, h⟩) →
      (∑ i ∈ Finset.range k, if g i then 2 ^ i else 0) = aby2BitsToNat f := fun f g hfg => by
    have hrew : aby2BitsToNat f =
        ∑ j : Fin k, (fun i => if h : i < k then if f ⟨i, h⟩ then 2 ^ i else 0 else 0) j := by
      rw [aby2BitsToNat]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [dite_eq_left j.2, Fin.eta]
    have hrange := Fin.sum_univ_eq_sum_range
      (fun i => if h : i < k then if f ⟨i, h⟩ then 2 ^ i else 0 else 0) k
    rw [hrew, hrange]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    simp only [dite_eq_left hik, hfg i hik]
  have hs1 := hsum_eq (aby2RippleAdd a b)
    (fun i => aby2FullAdderSum (af i) (bf i) (aby2RippleCarryAux af bf i)) fun i hik => by
      simp only [aby2RippleAdd, aby2RippleCarry, af, bf, dite_eq_left hik]
  have hs2 := hsum_eq a af fun i hik => by simp only [af, dite_eq_left hik]
  have hs3 := hsum_eq b bf fun i hik => by simp only [bf, dite_eq_left hik]
  rw [hs1, hs2, hs3] at haux
  simp only [Nat.cast_add] at haux
  have hcarry : ((if aby2RippleCarryAux af bf k then 2 ^ k else 0 : ℕ) : ZMod (2 ^ k)) = 0 := by
    cases aby2RippleCarryAux af bf k
    · simp
    · simp only [↓reduceIte, ZMod.natCast_self]
  rw [hcarry, add_zero] at haux
  exact haux

/-- The `k`-bit ripple-carry adder on bit decompositions computes addition in `ZMod (2 ^ k)`. -/
theorem aby2RippleAdd_zmodToBits {k : ℕ} (a b : ZMod (2 ^ k)) :
    aby2RippleAdd (aby2ZModToBits a) (aby2ZModToBits b) = aby2ZModToBits (a + b) := by
  rw [← aby2ZModToBits_bitsToZMod (aby2RippleAdd _ _), aby2BitsToZMod_rippleAdd,
    aby2BitsToZMod_zmodToBits, aby2BitsToZMod_zmodToBits]

/-! ### ABY 2-Party Sharing Types (`AShare`, `BShare`, `YShare`) -/

/-- 2-party ABY Arithmetic sharing over `ZMod (2 ^ k)`: `P₀` holds `a.1`, `P₁` holds `a.2`,
and the secret is `a.1 + a.2`. -/
abbrev AShare (k : ℕ) := ZMod (2 ^ k) × ZMod (2 ^ k)

/-- Reconstructed secret `a.1 + a.2` of a 2-party arithmetic share `AShare k`. -/
@[expose] def aShareSecret {k : ℕ} (a : AShare k) : ZMod (2 ^ k) := a.1 + a.2

/-- 2-party ABY Boolean sharing of `k` bits: `P₀` holds `b.1`, `P₁` holds `b.2`,
and the secret is `b.1 ⊕ b.2`. -/
abbrev BShare (k : ℕ) := (Fin k → Bool) × (Fin k → Bool)

/-- Reconstructed secret `b.1 ⊕ b.2` of a 2-party Boolean share `BShare k`. -/
@[expose] def bShareSecret {k : ℕ} (b : BShare k) : Fin k → Bool := aby2BitXor b.1 b.2

/-- Garbler (`P₀`) component of a 2-party ABY Yao sharing on `k` wires with key space `L`:
for each wire `j : Fin k`, wire keys `key j b` and point-and-permute bit `perm j`. -/
@[ext] structure YGarblerShare (k : ℕ) (L : Type*) where
  /-- Wire key for wire `j` and semantic bit `b`. -/
  key : Fin k → Bool → L
  /-- Point-and-permute colour permutation bit for wire `j`. -/
  perm : Fin k → Bool

/-- Point-and-permute wire label `(g.key j b, xor (g.perm j) b)` for wire `j` and bit `b`. -/
@[expose] def YGarblerShare.label {k : ℕ} {L : Type*}
    (g : YGarblerShare k L) (j : Fin k) (b : Bool) : L × Bool :=
  (g.key j b, xor (g.perm j) b)

/-- Equivalence identifying `YGarblerShare k L` with `(Fin k → Bool → L) × (Fin k → Bool)`. -/
@[expose] def yGarblerShareEquiv (k : ℕ) (L : Type*) :
    YGarblerShare k L ≃ ((Fin k → Bool → L) × (Fin k → Bool)) where
  toFun g := (g.key, g.perm)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeYGarblerShare (k : ℕ) (L : Type*) [Fintype L] :
    Fintype (YGarblerShare k L) :=
  Fintype.ofEquiv _ (yGarblerShareEquiv k L).symm

instance instNonemptyYGarblerShare (k : ℕ) (L : Type*) [Nonempty L] :
    Nonempty (YGarblerShare k L) :=
  ⟨⟨fun _ _ => Classical.arbitrary L, fun _ => false⟩⟩

/-- 2-party ABY Yao sharing on `k` wires: `P₀` holds garbler keys/permutation bits `garbler`,
and `P₁` holds the `k` active point-and-permute wire labels `active`. -/
@[ext] structure YShare (k : ℕ) (L : Type*) where
  /-- Garbler (`P₀`) wire keys and permutation bits. -/
  garbler : YGarblerShare k L
  /-- Evaluator (`P₁`) active wire labels `(key, colour)`. -/
  active : Fin k → L × Bool

/-- Validity invariant of a `YShare k L` encoding `x : Fin k → Bool`: each active wire label
equals the garbler's wire label `(g.key j (x j), xor (g.perm j) (x j))`. -/
@[expose] def YShare.Valid {k : ℕ} {L : Type*} (y : YShare k L) (x : Fin k → Bool) : Prop :=
  ∀ j : Fin k, y.active j = y.garbler.label j (x j)

/-- Semantic bit vector extracted from `P₀`'s permutation bits and `P₁`'s active colour bits. -/
@[expose] def yShareColorSecret {k : ℕ} {L : Type*}
    (g : YGarblerShare k L) (active : Fin k → L × Bool) : Fin k → Bool :=
  fun j => xor (g.perm j) (active j).2

/-- On any valid `YShare k L` encoding `x`, colour-bit decoding recovers `x` exactly. -/
theorem yShareColorSecret_of_valid {k : ℕ} {L : Type*} {y : YShare k L} {x : Fin k → Bool}
    (hv : y.Valid x) : yShareColorSecret y.garbler y.active = x := by
  ext j
  simp only [yShareColorSecret, hv j, YGarblerShare.label]
  cases y.garbler.perm j <;> cases x j <;> rfl

/-- Over uniform garbler keys and permutation bits, the evaluator's active labels are uniformly
distributed on `Fin k → L × Bool` and statistically independent of `x`. -/
theorem aby2YShare_active_uniform {k : ℕ} {L : Type*} [Fintype L] [Nonempty L]
    (x : Fin k → Bool) :
    (PMF.uniformOfFintype (YGarblerShare k L)).map (fun g j => g.label j (x j)) =
      PMF.uniformOfFintype (Fin k → L × Bool) := by
  classical
  let e : YGarblerShare k L ≃ ((Fin k → L × Bool) × (Fin k → L)) :=
    { toFun g := (fun j => g.label j (x j), fun j => g.key j (!(x j)))
      invFun p :=
        { key j b := if b = x j then (p.1 j).1 else p.2 j
          perm j := xor (p.1 j).2 (x j) }
      left_inv g := by
        ext j b
        · simp only [YGarblerShare.label]
          cases hxj : x j <;> cases b <;> rfl
        · simp only [YGarblerShare.label]
          cases g.perm j <;> cases x j <;> rfl
      right_inv p := by
        refine Prod.ext (funext fun j => Prod.ext ?_ ?_) (funext fun j => ?_)
        · simp only [YGarblerShare.label, ↓reduceIte]
        · simp only [YGarblerShare.label]
          cases (p.1 j).2 <;> cases x j <;> rfl
        · cases hxj : x j <;> simp [hxj] }
  have hcomp : (fun g : YGarblerShare k L => fun j => g.label j (x j)) = Prod.fst ∘ e := rfl
  rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv e]
  ext a
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.sum_prod_type]
  trans ∑ x_1 : Fin k → L × Bool,
      if a = x_1 then (Fintype.card (Fin k → L) : ℝ≥0∞) *
        (Fintype.card ((Fin k → L × Bool) × (Fin k → L)) : ℝ≥0∞)⁻¹ else 0
  · refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · simp only [hab, ↓reduceIte, Finset.sum_const_zero]
  · rw [Finset.sum_ite_eq Finset.univ a, ite_eq_left (Finset.mem_univ a), Fintype.card_prod,
      Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _)),
      mul_left_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), mul_one]

/-! ## Section 2: Generic 2-Party Coin & Uniform-Product Helpers -/

/-- Package party `0`'s coin `c₀ : C` and party `1`'s trivial coin `()` into a 2-party tuple. -/
@[expose] def aby2CoinsOf {C : Type} (c₀ : C) (i : Fin 2) : Fin.cases C (fun _ => Unit) i :=
  Fin.cases c₀ (fun _ => ()) i

/-- Standard 2-party coin sampler: `P₀` samples uniformly from `C`, `P₁` uses `()`. -/
@[expose] noncomputable def aby2SampleCoins (C : Type) [Fintype C] [Nonempty C] (i : Fin 2) :
    ProbComp (Fin.cases C (fun _ => Unit) i) :=
  Fin.cases (ProbComp.uniform C) (fun _ => pure ()) i

private instance instFintypeFinCasesUnit (C : Type) [Fintype C] (i : Fin 2) :
    Fintype (Fin.cases C (fun _ => Unit) i) :=
  Fin.cases (inferInstanceAs (Fintype C)) (fun _ => inferInstanceAs (Fintype Unit)) i

private theorem eval_pi_aby2Coins {C : Type} [Fintype C] [Nonempty C] :
    ProbComp.eval (OracleComp.pi (aby2SampleCoins C)) =
      (PMF.uniformOfFintype C).map aby2CoinsOf := by
  ext r
  rw [ProbComp.eval_pi, PMF.pi_apply, Fin.prod_univ_two, PMF.map_apply]
  have hr : r = aby2CoinsOf (r 0) := by
    ext i
    match i with
    | 0 => rfl
    | 1 => rfl
  have h0 : ProbComp.eval (aby2SampleCoins C 0) (r 0) = PMF.uniformOfFintype C (r 0) :=
    congrFun (congrArg DFunLike.coe (ProbComp.eval_uniform (α := C))) (r 0)
  have h1 : ProbComp.eval (aby2SampleCoins C 1) (r 1) = 1 :=
    PMF.pure_apply_self ()
  rw [h0, h1, mul_one, tsum_fintype]
  refine ((Finset.sum_eq_single (r 0) (fun c _ hc => ?_)
    (fun h => (h (Finset.mem_univ _)).elim)).trans ?_).symm
  · exact ite_eq_right fun h => hc (congrFun h 0).symm
  · exact ite_eq_left hr

private theorem uniformOfFintype_fin1 (G : Type) [Fintype G] [Nonempty G] :
    PMF.uniformOfFintype (Fin 1 → G) =
      (PMF.uniformOfFintype G).map (fun (a : G) (_ : Fin 1) => a) :=
  (PMF.uniformOfFintype_map_equiv (Equiv.funUnique (Fin 1) G).symm).symm

private theorem uniformOfFintype_bind_bind_pure {α β γ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (f : α → β → γ) :
    (PMF.uniformOfFintype α).bind (fun a => (PMF.uniformOfFintype β).bind
        fun b => PMF.pure (f a b)) =
      (PMF.uniformOfFintype (α × β)).map (fun p => f p.1 p.2) := by
  classical
  ext c
  simp only [PMF.bind_apply, PMF.map_apply, PMF.pure_apply, PMF.uniformOfFintype_apply,
    tsum_fintype, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
  trans ∑ x : α, ∑ y : β, if c = f x y then
      (Fintype.card α : ℝ≥0∞)⁻¹ * (Fintype.card β : ℝ≥0∞)⁻¹ else 0
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  · rw [← Fintype.sum_prod_type']

private theorem uniformOfFintype_prod_map_fst {α β γ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (f : α → γ) :
    (PMF.uniformOfFintype (α × β)).map (fun p => f p.1) =
      (PMF.uniformOfFintype α).map f := by
  classical
  ext c
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.sum_prod_type,
    Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hca : c = f a
  · simp only [hca, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_left_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), mul_one]
  · simp only [hca, ↓reduceIte, Finset.sum_const_zero]

private def sumInitEquiv (k : ℕ) [NeZero k] (G : Type) [AddCommGroup G] :
    (G × (Fin (k - 1) → G)) ≃ (Fin k → G) where
  toFun p := ProbComp.completeShares k p.1 p.2
  invFun r := (∑ j : Fin k, r j, ProbComp.initOfShares k r)
  left_inv p := Prod.ext (ProbComp.sum_completeShares k p.1 p.2)
    (ProbComp.initOfShares_completeShares k p.1 p.2)
  right_inv r := ProbComp.completeShares_initOfShares k (s := r) rfl

/-! ## Section 3: Boolean-to-Arithmetic (`aby2B2ABit`, `aby2B2A`) in `batchOTWorld` -/

/-- `P₀`'s 1-out-of-2 OT offer pair for bit `j` in ABY `B2A`:
for choice `false`, `(if b₀ then 2^j else 0) - r`;
for choice `true`, `(if b₀ then 0 else 2^j) - r`. -/
@[expose] def aby2B2ABitOffer (k : ℕ) (j : Fin k) (b₀ : Bool) (r : ZMod (2 ^ k)) :
    Bool → ZMod (2 ^ k)
  | false => (if b₀ then (2 ^ j.1 : ZMod (2 ^ k)) else 0) - r
  | true => (if b₀ then 0 else (2 ^ j.1 : ZMod (2 ^ k))) - r

@[simp] theorem aby2B2ABitOffer_apply (k : ℕ) (j : Fin k) (b₀ c : Bool) (r : ZMod (2 ^ k)) :
    aby2B2ABitOffer k j b₀ r c =
      (if xor b₀ c then (2 ^ j.1 : ZMod (2 ^ k)) else 0) - r := by
  cases b₀ <;> cases c <;> rfl

/-- Single-bit `B2A` conversion at bit position `j` with mask `r : ZMod (2 ^ k)`. -/
@[expose] def aby2B2ABit (k : ℕ) (j : Fin k) (b₀ b₁ : Bool) (r : ZMod (2 ^ k)) : AShare k :=
  (r, aby2B2ABitOffer k j b₀ r b₁)

/-- Single-bit `B2A` correctness: `r + ((if b₀ ⊕ b₁ then 2^j else 0) - r) = (b₀ ⊕ b₁) · 2^j`. -/
theorem aby2B2ABit_correct (k : ℕ) (j : Fin k) (b₀ b₁ : Bool) (r : ZMod (2 ^ k)) :
    aShareSecret (aby2B2ABit k j b₀ b₁ r) =
      if xor b₀ b₁ then (2 ^ j.1 : ZMod (2 ^ k)) else 0 := by
  simp only [aShareSecret, aby2B2ABit, aby2B2ABitOffer_apply]
  ring

/-- Full `k`-bit ABY `B2A` conversion (Demmler–Schneider–Zohner, NDSS '15, §V-B):
`P₀` outputs `∑ j, r j` and `P₁` outputs `∑ j, offer j (b₁ j)`. -/
@[expose] def aby2B2A (k : ℕ) (b : BShare k) (r : Fin k → ZMod (2 ^ k)) : AShare k :=
  (∑ j : Fin k, r j, ∑ j : Fin k, aby2B2ABitOffer k j (b.1 j) (r j) (b.2 j))

/-- **ABY `B2A` Correctness**: `out₀ + out₁ = aby2BitsToZMod (fun j => xor (b₀ j) (b₁ j))`. -/
theorem aby2B2A_correct (k : ℕ) (b : BShare k) (r : Fin k → ZMod (2 ^ k)) :
    aShareSecret (aby2B2A k b r) = aby2BitsToZMod (bShareSecret b) := by
  rw [aShareSecret, aby2B2A, ← Finset.sum_add_distrib, aby2BitsToZMod_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [aby2B2ABitOffer_apply, add_sub_cancel]
  by_cases h : xor (b.1 j) (b.2 j) = true
  · simp [bShareSecret, h]
  · simp [bShareSecret, h]

/-- Schedule of `aby2B2AProtocol`: one batched `k`-OT call over `ZMod (2 ^ k)`. -/
@[expose, reducible] def aby2B2ASchedule (k : ℕ) :
    Schedule 2 (batchOTSpec k (ZMod (2 ^ k))) :=
  [.oracle () (Function.Embedding.refl (Fin 2))]

/-- Batched OT query of `aby2B2AProtocol`. -/
@[expose] def aby2B2AQuery (k : ℕ) (s : Fin ((batchOTSpec k (ZMod (2 ^ k))).arity ()))
    (st : (Fin k → Bool) ×
      Fin.cases (Fin k → ZMod (2 ^ k)) (fun _ => Unit) (Function.Embedding.refl (Fin 2) s)) :
    (batchOTSpec k (ZMod (2 ^ k))).Query () s :=
  Fin.cases
    (fun (st : (Fin k → Bool) × (Fin k → ZMod (2 ^ k))) j c =>
      aby2B2ABitOffer k j (st.1 j) (st.2 j) c)
    (fun _ st => st.1) s st

/-- Output extraction of `aby2B2AProtocol`: `P₀` sums `r`; `P₁` sums the OT outputs. -/
@[expose] def aby2B2AOutput (k : ℕ) (i : Fin 2)
    (st : ((Fin k → Bool) × Fin.cases (Fin k → ZMod (2 ^ k)) (fun _ => Unit) i) ×
      (Round.oracle (spec := batchOTSpec k (ZMod (2 ^ k))) ()
        (Function.Embedding.refl (Fin 2))).Received i) : ZMod (2 ^ k) :=
  Fin.cases
    (fun (((_, r), _) : ((Fin k → Bool) × (Fin k → ZMod (2 ^ k))) × _) => ∑ j : Fin k, r j)
    (fun j st => ∑ m : Fin k, st.2 j.succ rfl m) i st

/-- Interactive 2-party ABY `B2A` protocol in the `batchOTSpec k (ZMod (2 ^ k))`-hybrid model. -/
@[expose] noncomputable def aby2B2AProtocol (k : ℕ) :
    Protocol 2 (batchOTSpec k (ZMod (2 ^ k))) (aby2B2ASchedule k)
      (fun _ => Fin k → Bool) (Fin.cases (Fin k → ZMod (2 ^ k)) (fun _ => Unit))
      (fun _ => ZMod (2 ^ k)) where
  sampleCoins := aby2SampleCoins (Fin k → ZMod (2 ^ k))
  steps := .oracle (aby2B2AQuery k) (.done (aby2B2AOutput k))

/-- Ideal randomized 2-party `B2A` functionality: outputs uniform additive shares in `ZMod (2^k)`
summing to `aby2BitsToZMod (x 0 ⊕ x 1)`. -/
@[expose] noncomputable def aby2B2AFunctionality (k : ℕ) :
    Functionality 2 (fun _ => Fin k → Bool) (fun _ => ZMod (2 ^ k)) :=
  fun x => ProbComp.sampleAdditiveShares 2 (aby2BitsToZMod (aby2BitXor (x 0) (x 1)))

/-- Oracle answer record for `aby2B2AProtocol` at party `i`. -/
@[expose] def aby2B2ARecv (k : ℕ) (i : Fin 2) (t : Fin k → ZMod (2 ^ k)) :
    (Round.oracle (spec := batchOTSpec k (ZMod (2 ^ k))) ()
      (Function.Embedding.refl (Fin 2))).Received i :=
  fun s _ => Fin.cases () (fun _ => t) s

/-- Party `0`'s view in `aby2B2AProtocol` with input `b₀` and OT masking coins `r`. -/
@[expose] def aby2B2AView0 (k : ℕ) (b₀ : Fin k → Bool) (r : Fin k → ZMod (2 ^ k)) :
    PartyView (fun _ => Fin k → Bool)
      (Fin.cases (Fin k → ZMod (2 ^ k)) (fun _ => Unit)) (aby2B2ASchedule k) 0 where
  input := b₀
  coins := r
  received := (aby2B2ARecv k 0 (fun _ => 0), ())

/-- Party `1`'s view in `aby2B2AProtocol` with input `b₁` and received OT vector `t`. -/
@[expose] def aby2B2AView1 (k : ℕ) (b₁ : Fin k → Bool) (t : Fin k → ZMod (2 ^ k)) :
    PartyView (fun _ => Fin k → Bool)
      (Fin.cases (Fin k → ZMod (2 ^ k)) (fun _ => Unit)) (aby2B2ASchedule k) 1 where
  input := b₁
  coins := ()
  received := (aby2B2ARecv k 1 t, ())

private def aby2B2ARealView (k : ℕ) (x : Fin 2 → Fin k → Bool) (r : Fin k → ZMod (2 ^ k)) :
    (i : Fin 2) → PartyView (fun _ => Fin k → Bool)
      (Fin.cases (Fin k → ZMod (2 ^ k)) (fun _ => Unit)) (aby2B2ASchedule k) i
  | 0 => aby2B2AView0 k (x 0) r
  | 1 => aby2B2AView1 k (x 1) (fun j => aby2B2ABitOffer k j (x 0 j) (r j) (x 1 j))

private def aby2B2ARealOut (k : ℕ) (x : Fin 2 → Fin k → Bool) (r : Fin k → ZMod (2 ^ k)) :
    Fin 2 → ZMod (2 ^ k) :=
  Fin.cases (aby2B2A k (x 0, x 1) r).1 (fun _ => (aby2B2A k (x 0, x 1) r).2)

private theorem evalWith_aby2B2AProtocol (k : ℕ) (x : Fin 2 → Fin k → Bool) :
    (aby2B2AProtocol k).evalWith (batchOTWorld k (ZMod (2 ^ k))) x =
      (PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).map fun r =>
        (aby2B2ARealView k x r, aby2B2ARealOut k x r) := by
  rw [Protocol.evalWith_eq, aby2B2AProtocol, eval_pi_aby2Coins]
  simp only [pmf_norm, Protocol.outputOfView, batchOTWorld, Steps.evalWith_oracle,
    Steps.evalWith_done, Steps.outputAt]
  change (PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).map _ = _
  refine congrArg (PMF.map · (PMF.uniformOfFintype (Fin k → ZMod (2 ^ k)))) (funext fun r => ?_)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · match i with
    | 0 =>
      refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
      refine Round.received_oracle_ext fun s hs => ?_
      match s with
      | 0 => rfl
      | 1 => simp at hs
    | 1 =>
      refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
      refine Round.received_oracle_ext fun s hs => ?_
      match s with
      | 0 => simp at hs
      | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl

/-- Every execution of `aby2B2AProtocol` in `batchOTWorld` outputs valid arithmetic shares
summing to `aby2BitsToZMod (x 0 ⊕ x 1)`. -/
theorem aby2B2AProtocol_correct (k : ℕ) (x : Fin 2 → Fin k → Bool)
    {res : ((i : Fin 2) → PartyView (fun _ => Fin k → Bool)
      (Fin.cases (Fin k → ZMod (2 ^ k)) (fun _ => Unit)) (aby2B2ASchedule k) i) ×
      (Fin 2 → ZMod (2 ^ k))}
    (hres : res ∈ ((aby2B2AProtocol k).evalWith (batchOTWorld k (ZMod (2 ^ k))) x).support) :
    res.2 0 + res.2 1 = aby2BitsToZMod (aby2BitXor (x 0) (x 1)) := by
  rw [evalWith_aby2B2AProtocol, PMF.mem_support_map_iff] at hres
  obtain ⟨r, -, rfl⟩ := hres
  exact aby2B2A_correct k (x 0, x 1) r

/-- Static coalition simulator for `aby2B2AProtocol` (all coalitions `I : Finset (Fin 2)`):
samples additive shares of the corrupted party's output via `ProbComp.sampleAdditiveShares k`. -/
@[expose] noncomputable def aby2B2ASim (k : ℕ) (_hk : 1 ≤ k) (I : Finset (Fin 2)) :
    CoalitionSimulator (aby2B2ASchedule k)
      (fun _ => Fin k → Bool) (Fin.cases (Fin k → ZMod (2 ^ k)) (fun _ => Unit))
      (fun _ => ZMod (2 ^ k)) I := fun xI yI =>
  if h0 : (0 : Fin 2) ∈ I then do
    let r ← ProbComp.sampleAdditiveShares k (yI ⟨0, h0⟩)
    return fun i =>
      match hi : i.1 with
      | 0 => aby2B2AView0 k (xI ⟨0, h0⟩) r
      | 1 =>
        have h1 : (1 : Fin 2) ∈ I := hi ▸ i.2
        aby2B2AView1 k (xI ⟨1, h1⟩)
          (fun j => aby2B2ABitOffer k j (xI ⟨0, h0⟩ j) (r j) (xI ⟨1, h1⟩ j))
  else if h1 : (1 : Fin 2) ∈ I then do
    let t ← ProbComp.sampleAdditiveShares k (yI ⟨1, h1⟩)
    return fun i =>
      match hi : i.1 with
      | 0 => (h0 (hi ▸ i.2)).elim
      | 1 => aby2B2AView1 k (xI ⟨1, h1⟩) t
  else
    pure fun i =>
      match hi : i.1 with
      | 0 => (h0 (hi ▸ i.2)).elim
      | 1 => (h1 (hi ▸ i.2)).elim

private theorem aby2B2ARealOut_eq_completeShares (k : ℕ) (x : Fin 2 → Fin k → Bool)
    (r : Fin k → ZMod (2 ^ k)) :
    aby2B2ARealOut k x r =
      ProbComp.completeShares 2 (aby2BitsToZMod (aby2BitXor (x 0) (x 1)))
        (fun _ => ∑ j : Fin k, r j) := by
  have hsum : aby2B2ARealOut k x r 0 + aby2B2ARealOut k x r 1 =
      aby2BitsToZMod (aby2BitXor (x 0) (x 1)) := aby2B2A_correct k (x 0, x 1) r
  ext i
  fin_cases i
  · rfl
  · change aby2B2ARealOut k x r 1 =
      ProbComp.completeShares 2 (aby2BitsToZMod (aby2BitXor (x 0) (x 1)))
        (fun _ => ∑ j : Fin k, r j) (⊤ : Fin 2)
    rw [ProbComp.completeShares_top, Fin.sum_univ_one]
    have h0 : aby2B2ARealOut k x r 0 = ∑ j : Fin k, r j := rfl
    rw [← h0, ← hsum, add_sub_cancel_left]

/-- **Perfect Semi-Honest Privacy of ABY `B2A`** in `batchOTWorld k (ZMod (2 ^ k))`:
for `1 ≤ k`, `aby2B2AProtocol k` realizes `aby2B2AFunctionality k` with exact distribution
equality against every static coalition `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_aby2B2A {k : ℕ} (hk : 1 ≤ k) :
    PerfectSemiHonestPrivate (aby2B2AProtocol k) (batchOTWorld k (ZMod (2 ^ k)))
      (aby2B2AFunctionality k) (aby2B2ASim k hk) := by
  have : NeZero k := ⟨by omega⟩
  intro I x
  set target : ZMod (2 ^ k) := aby2BitsToZMod (aby2BitXor (x 0) (x 1))
  set d : Fin k → ZMod (2 ^ k) := fun j =>
    if xor (x 0 j) (x 1 j) then (2 ^ j.1 : ZMod (2 ^ k)) else 0
  have hd_sum : ∑ j : Fin k, d j = target := by
    change ∑ j : Fin k, d j = aby2BitsToZMod (aby2BitXor (x 0) (x 1))
    rw [aby2BitsToZMod_eq_sum]
    rfl
  rw [Protocol.realJoint, evalWith_aby2B2AProtocol, PMF.map_comp, eval_idealJoint,
    aby2B2AFunctionality, ProbComp.sampleAdditiveShares, ProbComp.eval_map, ProbComp.eval_uniform,
    uniformOfFintype_fin1, PMF.map_comp, PMF.bind_map]
  by_cases h0 : (0 : Fin 2) ∈ I
  · simp only [aby2B2ASim, dite_eq_left h0, ProbComp.sampleAdditiveShares, pmf_norm,
      ProbComp.eval_uniform]
    rw [uniformOfFintype_bind_bind_pure]
    rw [← PMF.uniformOfFintype_map_equiv (sumInitEquiv k (ZMod (2 ^ k))), PMF.map_comp]
    refine congrArg (PMF.map · (PMF.uniformOfFintype (ZMod (2 ^ k) × (Fin (k - 1) → ZMod (2 ^ k)))))
      (funext fun p => ?_)
    have hy0 : (I.restrict (ProbComp.completeShares 2 target fun _ => p.1)) ⟨0, h0⟩ = p.1 := rfl
    have hsum_r : ∑ j : Fin k, sumInitEquiv k (ZMod (2 ^ k)) p j = p.1 :=
      ProbComp.sum_completeShares k p.1 p.2
    refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) ?_
    · match i with
      | 0 => exact PartyView.ext rfl rfl rfl
      | 1 => exact PartyView.ext rfl rfl rfl
    · simp only [Function.comp_def, Prod.map, id_eq, aby2B2ARealOut_eq_completeShares, hsum_r]
  · by_cases h1 : (1 : Fin 2) ∈ I
    · simp only [aby2B2ASim, dite_eq_right h0, dite_eq_left h1, ProbComp.sampleAdditiveShares,
        pmf_norm, ProbComp.eval_uniform]
      rw [uniformOfFintype_bind_bind_pure]
      let eRecv : (ZMod (2 ^ k) × (Fin (k - 1) → ZMod (2 ^ k))) ≃ (Fin k → ZMod (2 ^ k)) :=
        ((Equiv.subLeft target).prodCongr (Equiv.refl _)).trans
          ((sumInitEquiv k (ZMod (2 ^ k))).trans (Equiv.subLeft d))
      rw [← PMF.uniformOfFintype_map_equiv eRecv, PMF.map_comp]
      refine congrArg (PMF.map ·
          (PMF.uniformOfFintype (ZMod (2 ^ k) × (Fin (k - 1) → ZMod (2 ^ k)))))
        (funext fun p => ?_)
      have hy1 : (I.restrict (ProbComp.completeShares 2 target fun _ => p.1)) ⟨1, h1⟩ =
          target - p.1 := by
        change ProbComp.completeShares 2 target (fun _ => p.1) (⊤ : Fin 2) = target - p.1
        rw [ProbComp.completeShares_top, Fin.sum_univ_one]
      have heRecv_apply : ∀ j : Fin k,
          eRecv p j = d j - ProbComp.completeShares k (target - p.1) p.2 j := fun j => rfl
      have hsum_r : ∑ j : Fin k, eRecv p j = p.1 := by
        simp only [heRecv_apply, Finset.sum_sub_distrib, hd_sum,
          ProbComp.sum_completeShares, sub_sub_cancel]
      refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) ?_
      · match i with
        | 0 => exact (h0 hi).elim
        | 1 =>
          refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
          refine Round.received_oracle_ext fun s hs => ?_
          match s with
          | 0 => simp at hs
          | 1 =>
            funext j
            change ProbComp.completeShares k
                (I.restrict (ProbComp.completeShares 2 target fun _ => p.1) ⟨1, h1⟩) p.2 j =
              aby2B2ABitOffer k j (x 0 j) (eRecv p j) (x 1 j)
            rw [hy1, aby2B2ABitOffer_apply, heRecv_apply]
            change ProbComp.completeShares k (target - p.1) p.2 j =
              d j - (d j - ProbComp.completeShares k (target - p.1) p.2 j)
            ring
      · simp only [Function.comp_def, Prod.map, id_eq, aby2B2ARealOut_eq_completeShares, hsum_r]
    · simp only [aby2B2ASim, dite_eq_right h0, dite_eq_right h1, pmf_norm]
      rw [← PMF.uniformOfFintype_map_equiv (sumInitEquiv k (ZMod (2 ^ k))), PMF.map_comp]
      let gOut : ZMod (2 ^ k) →
          ((i : I) → PartyView (fun _ => Fin k → Bool)
            (Fin.cases (Fin k → ZMod (2 ^ k)) (fun _ => Unit)) (aby2B2ASchedule k) i) ×
            (Fin 2 → ZMod (2 ^ k)) :=
        fun a => ((fun i : I => match hi : i.1 with
          | 0 => (h0 (hi ▸ i.2)).elim
          | 1 => (h1 (hi ▸ i.2)).elim),
          ProbComp.completeShares 2 target (fun _ => a))
      have hfun : (fun p : ZMod (2 ^ k) × (Fin (k - 1) → ZMod (2 ^ k)) =>
          (Prod.map I.restrict id) (aby2B2ARealView k x (sumInitEquiv k (ZMod (2 ^ k)) p),
            aby2B2ARealOut k x (sumInitEquiv k (ZMod (2 ^ k)) p))) =
          fun p => gOut p.1 := by
        ext1 p
        refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) ?_
        · match i with
          | 0 => exact (h0 hi).elim
          | 1 => exact (h1 hi).elim
        · simp only [gOut, Prod.map, id_eq, aby2B2ARealOut_eq_completeShares, sumInitEquiv,
            Equiv.coe_fn_mk, ProbComp.sum_completeShares]
          rfl
      change (PMF.uniformOfFintype (ZMod (2 ^ k))).map gOut =
        (PMF.uniformOfFintype (ZMod (2 ^ k) × (Fin (k - 1) → ZMod (2 ^ k)))).map
          (fun p => (Prod.map I.restrict id) (aby2B2ARealView k x (sumInitEquiv k (ZMod (2 ^ k)) p),
            aby2B2ARealOut k x (sumInitEquiv k (ZMod (2 ^ k)) p)))
      rw [hfun, uniformOfFintype_prod_map_fst gOut]

/-! ## Section 4: Yao-to-Boolean (`aby2Y2B`) — Zero-Communication Color-Bit Extraction -/

/-- Zero-communication ABY `Y2B` conversion (Demmler–Schneider–Zohner, NDSS '15, §V-D):
`P₀` outputs its permutation bits `y.garbler.perm` and `P₁` outputs its active colour bits
`fun j => (y.active j).2`. -/
@[expose] def aby2Y2B {k : ℕ} {L : Type*} (y : YShare k L) : BShare k :=
  (y.garbler.perm, fun j => (y.active j).2)

/-- **ABY `Y2B` Correctness**: on any valid `YShare k L` encoding `x`, the extracted Boolean
shares XOR to `x`. -/
theorem aby2Y2B_correct {k : ℕ} {L : Type*} {y : YShare k L} {x : Fin k → Bool}
    (hv : y.Valid x) : bShareSecret (aby2Y2B y) = x :=
  yShareColorSecret_of_valid hv

/-- Point-and-permute garbling compatibility: on word-encoded `(κ + 2)`-bit labels
(`BitString (κ + 1) × Bool`), `PointPermute.decodeWord` decodes `aby2Y2B`'s active labels under
`P₀`'s permutation bits to the exact Boolean secret `bShareSecret (aby2Y2B y)`. -/
theorem aby2Y2B_decodeWord_eq {k κ : ℕ} (y : YShare k (Cslib.BitString (κ + 1))) :
    Cslib.Crypto.Garbling.PointPermute.decodeWord (List.ofFn y.garbler.perm)
        (List.ofFn fun j => Cslib.Crypto.Garbling.labelBits (y.active j)).flatten =
      some (List.ofFn (bShareSecret (aby2Y2B y))) := by
  rw [Cslib.Crypto.Garbling.PointPermute.decodeWord_ofFn]
  congr 1
  refine congrArg List.ofFn (funext fun j => ?_)
  simp [Cslib.Crypto.Garbling.decode, bShareSecret, aby2Y2B, aby2BitXor, Bool.add_eq_xor,
    Bool.xor_comm]

/-- Input types for `aby2Y2BProtocol`: `P₀` inputs `YGarblerShare k L`, `P₁` inputs active
wire labels `Fin k → L × Bool`. -/
@[expose, reducible] def Aby2Y2BIn (k : ℕ) (L : Type) : Fin 2 → Type :=
  Fin.cases (YGarblerShare k L) (fun _ => Fin k → L × Bool)

/-- Deterministic output function of `aby2Y2BProtocol`. -/
@[expose] def aby2Y2BDetOut (k : ℕ) (L : Type) (x : (i : Fin 2) → Aby2Y2BIn k L i)
    (i : Fin 2) : Fin k → Bool :=
  Fin.cases (fun (g : YGarblerShare k L) => g.perm)
    (fun _ (act : Fin k → L × Bool) j => (act j).2) i (x i)

/-- Zero-communication ABY `Y2B` protocol (`noOracleSpec`, empty schedule `[]`). -/
@[expose] def aby2Y2BProtocol (k : ℕ) (L : Type) :
    Protocol 2 noOracleSpec [] (Aby2Y2BIn k L) (fun _ => Unit) (fun _ => Fin k → Bool) where
  sampleCoins _ := pure ()
  steps := .done fun i st =>
    Fin.cases (fun (g : YGarblerShare k L) => g.perm)
      (fun _ (act : Fin k → L × Bool) j => (act j).2) i st.1

/-- Deterministic ideal functionality of `aby2Y2BProtocol`. -/
@[expose] def aby2Y2BFunctionality (k : ℕ) (L : Type) :
    Functionality 2 (Aby2Y2BIn k L) (fun _ => Fin k → Bool) :=
  .ofDeterministic (aby2Y2BDetOut k L)

/-- Coalition simulator for `aby2Y2BProtocol` (zero coins, empty transcript). -/
@[expose] def aby2Y2BSim (k : ℕ) (L : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (spec := noOracleSpec) ([] : Schedule 2 noOracleSpec)
      (Aby2Y2BIn k L) (fun _ => Unit) (fun _ => Fin k → Bool) I :=
  fun xI _ => pure fun i => ⟨xI i, (), ()⟩

/-- Every execution of `aby2Y2BProtocol` on a valid `YShare k L` outputs Boolean shares XORing
to the encoded bit vector `x`. -/
theorem aby2Y2BProtocol_correct (k : ℕ) (L : Type) (y : YShare k L) (x : Fin k → Bool)
    (hv : y.Valid x)
    {res : ((i : Fin 2) → PartyView (Aby2Y2BIn k L) (fun _ => Unit)
      ([] : Schedule 2 noOracleSpec) i) × (Fin 2 → Fin k → Bool)}
    (hres : res ∈ ((aby2Y2BProtocol k L).evalWith noOracleWorld
      (Fin.cases y.garbler (fun _ => y.active))).support) :
    aby2BitXor (res.2 0) (res.2 1) = x := by
  rw [Protocol.evalWith_eq] at hres
  simp only [aby2Y2BProtocol, Steps.evalWith_done, Protocol.outputOfView, Steps.outputAt,
    pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
  obtain ⟨r, -, rfl⟩ := hres
  exact aby2Y2B_correct hv

/-- **Perfect Semi-Honest Privacy of ABY `Y2B`** (zero communication, `noOracleWorld`):
`aby2Y2BProtocol k L` realizes `aby2Y2BFunctionality k L` with exact distribution equality
against every static coalition `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_aby2Y2B (k : ℕ) (L : Type) :
    PerfectSemiHonestPrivate (aby2Y2BProtocol k L) noOracleWorld
      (aby2Y2BFunctionality k L) (aby2Y2BSim k L) := by
  refine perfectSemiHonestPrivate_of_deterministic _ _ _ _ ?_ ?_
  · intro I x
    have hpi : ProbComp.eval (OracleComp.pi fun _ : Fin 2 => (pure () : ProbComp Unit)) =
        PMF.pure (fun _ => ()) := by
      ext r
      rw [ProbComp.eval_pi, PMF.pi_apply, PMF.pure_apply, Fin.prod_univ_two]
      have hr : r = fun _ => () := funext fun _ => rfl
      simp [hr]
    rw [Protocol.evalWith_eq]
    simp only [aby2Y2BSim, aby2Y2BProtocol, Steps.evalWith_done, hpi, pmf_norm]
    rfl
  · intro x res hres
    rw [Protocol.evalWith_eq] at hres
    simp only [aby2Y2BProtocol, Steps.evalWith_done, Protocol.outputOfView, Steps.outputAt,
      pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
    obtain ⟨r, -, rfl⟩ := hres
    ext i j
    fin_cases i <;> rfl

/-- Over uniform point-and-permute bits `perm`, `aby2Y2B` yields uniformly distributed Boolean
shares `(perm, perm ⊕ x)` of `x`. -/
theorem aby2Y2B_share_uniform {k : ℕ} (x : Fin k → Bool) :
    (PMF.uniformOfFintype (Fin k → Bool)).map (fun p => (p, aby2BitXor p x)) =
      (PMF.uniformOfFintype (Fin k → Bool)).map (fun c => (aby2BitXor c x, c)) := by
  let e : Equiv.Perm (Fin k → Bool) :=
    { toFun p := aby2BitXor p x
      invFun p := aby2BitXor p x
      left_inv p := by ext j; simp only [aby2BitXor_apply]; cases p j <;> cases x j <;> rfl
      right_inv p := by ext j; simp only [aby2BitXor_apply]; cases p j <;> cases x j <;> rfl }
  conv_lhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  refine congrArg (PMF.map · (PMF.uniformOfFintype (Fin k → Bool))) (funext fun c => ?_)
  refine Prod.ext rfl (funext fun j => ?_)
  simp only [Function.comp_def, e, Equiv.coe_fn_mk, aby2BitXor_apply]
  cases c j <;> cases x j <;> rfl

/-! ## Section 5: Boolean-to-Yao (`aby2B2Y`) in `batchOTWorld` -/

/-- `P₀`'s 1-out-of-2 OT offer pair for wire `j` in ABY `B2Y`:
for choice `false`, `g.label j b₀`; for choice `true`, `g.label j (! b₀)`. -/
@[expose] def aby2B2YBitOffer {k : ℕ} {L : Type*}
    (g : YGarblerShare k L) (j : Fin k) (b₀ : Bool) : Bool → L × Bool
  | false => g.label j b₀
  | true => g.label j (!b₀)

@[simp] theorem aby2B2YBitOffer_apply {k : ℕ} {L : Type*}
    (g : YGarblerShare k L) (j : Fin k) (b₀ c : Bool) :
    aby2B2YBitOffer g j b₀ c = g.label j (xor b₀ c) := by
  cases b₀ <;> cases c <;> rfl

/-- ABY `B2Y` conversion (Demmler–Schneider–Zohner, NDSS '15, §V-E):
given Boolean shares `b = (b₀, b₁)` and fresh garbler wire material `g`, `P₀` keeps `g` and
`P₁` receives active wire labels `fun j => aby2B2YBitOffer g j (b.1 j) (b.2 j)` via `k` OTs. -/
@[expose] def aby2B2Y {k : ℕ} {L : Type*} (b : BShare k) (g : YGarblerShare k L) : YShare k L where
  garbler := g
  active j := aby2B2YBitOffer g j (b.1 j) (b.2 j)

/-- **ABY `B2Y` Correctness**: `aby2B2Y b g` is a valid `YShare k L` encoding `b.1 ⊕ b.2`. -/
theorem aby2B2Y_correct {k : ℕ} {L : Type*} (b : BShare k) (g : YGarblerShare k L) :
    (aby2B2Y b g).Valid (bShareSecret b) := fun j => by
  simp only [aby2B2Y, aby2B2YBitOffer_apply, bShareSecret, aby2BitXor_apply]

/-- Schedule of `aby2B2YProtocol`: one batched `k`-OT call over wire labels `L × Bool`. -/
@[expose, reducible] def aby2B2YSchedule (k : ℕ) (L : Type) :
    Schedule 2 (batchOTSpec k (L × Bool)) :=
  [.oracle () (Function.Embedding.refl (Fin 2))]

/-- Output types of `aby2B2YProtocol`: `P₀` outputs `YGarblerShare k L`, `P₁` outputs active
wire labels `Fin k → L × Bool`. -/
@[expose, reducible] def Aby2YOut (k : ℕ) (L : Type) : Fin 2 → Type :=
  Fin.cases (YGarblerShare k L) (fun _ => Fin k → L × Bool)

/-- Batched OT query of `aby2B2YProtocol`. -/
@[expose] def aby2B2YQuery (k : ℕ) (L : Type) (s : Fin ((batchOTSpec k (L × Bool)).arity ()))
    (st : (Fin k → Bool) ×
      Fin.cases (YGarblerShare k L) (fun _ => Unit) (Function.Embedding.refl (Fin 2) s)) :
    (batchOTSpec k (L × Bool)).Query () s :=
  Fin.cases
    (fun (st : (Fin k → Bool) × YGarblerShare k L) j c => aby2B2YBitOffer st.2 j (st.1 j) c)
    (fun _ st => st.1) s st

/-- Output extraction of `aby2B2YProtocol`. -/
@[expose] def aby2B2YOutput (k : ℕ) (L : Type) (i : Fin 2)
    (st : ((Fin k → Bool) × Fin.cases (YGarblerShare k L) (fun _ => Unit) i) ×
      (Round.oracle (spec := batchOTSpec k (L × Bool)) ()
        (Function.Embedding.refl (Fin 2))).Received i) : Aby2YOut k L i :=
  Fin.cases
    (fun (((_, g), _) : ((Fin k → Bool) × YGarblerShare k L) × _) => g)
    (fun j st => st.2 j.succ rfl) i st

/-- Interactive 2-party ABY `B2Y` protocol in the `batchOTSpec k (L × Bool)`-hybrid model. -/
@[expose] noncomputable def aby2B2YProtocol (k : ℕ) (L : Type) [Fintype L] [Nonempty L] :
    Protocol 2 (batchOTSpec k (L × Bool)) (aby2B2YSchedule k L)
      (fun _ => Fin k → Bool) (Fin.cases (YGarblerShare k L) (fun _ => Unit))
      (Aby2YOut k L) where
  sampleCoins := aby2SampleCoins (YGarblerShare k L)
  steps := .oracle (aby2B2YQuery k L) (.done (aby2B2YOutput k L))

/-- Ideal randomized 2-party `B2Y` functionality: samples a fresh uniform `YGarblerShare k L`
and delivers `(g, fun j => g.label j (x 0 j ⊕ x 1 j))`. -/
@[expose] noncomputable def aby2B2YFunctionality (k : ℕ) (L : Type) [Fintype L] [Nonempty L] :
    Functionality 2 (fun _ => Fin k → Bool) (Aby2YOut k L) := fun x => do
  let g ← ProbComp.uniform (YGarblerShare k L)
  return Fin.cases g (fun _ j => g.label j (xor (x 0 j) (x 1 j)))

/-- Deterministic view reconstruction for `aby2B2YProtocol` from party `i`'s input and output. -/
@[expose] def aby2B2YViewOfInOut (k : ℕ) (L : Type) (i : Fin 2)
    (xi : Fin k → Bool) (yi : Aby2YOut k L i) :
    PartyView (fun _ => Fin k → Bool) (Fin.cases (YGarblerShare k L) (fun _ => Unit))
      (aby2B2YSchedule k L) i :=
  Fin.cases
    (fun (g : YGarblerShare k L) =>
      { input := xi
        coins := g
        received := (fun s _ => Fin.cases () (fun _ => fun j => g.label j false) s, ()) })
    (fun _ (act : Fin k → L × Bool) =>
      { input := xi
        coins := ()
        received := (fun s _ => Fin.cases () (fun _ => act) s, ()) }) i yi

/-- Static coalition simulator for `aby2B2YProtocol`: each corrupted party deterministically
reconstructs its view from its own input and output. -/
@[expose] def aby2B2YSim (k : ℕ) (L : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (aby2B2YSchedule k L)
      (fun _ => Fin k → Bool) (Fin.cases (YGarblerShare k L) (fun _ => Unit))
      (Aby2YOut k L) I :=
  fun xI yI => pure fun i => aby2B2YViewOfInOut k L i.1 (xI i) (yI i)

private theorem evalWith_aby2B2YProtocol (k : ℕ) (L : Type) [Fintype L] [Nonempty L]
    (x : Fin 2 → Fin k → Bool) :
    (aby2B2YProtocol k L).evalWith (batchOTWorld k (L × Bool)) x =
      (ProbComp.eval (aby2B2YFunctionality k L x)).map fun y =>
        (fun i => aby2B2YViewOfInOut k L i (x i) (y i), y) := by
  rw [Protocol.evalWith_eq, aby2B2YProtocol, eval_pi_aby2Coins]
  simp only [pmf_norm, Protocol.outputOfView, batchOTWorld, Steps.evalWith_oracle,
    Steps.evalWith_done, Steps.outputAt, aby2B2YFunctionality, ProbComp.eval_uniform]
  change (PMF.uniformOfFintype (YGarblerShare k L)).map _ =
    (PMF.uniformOfFintype (YGarblerShare k L)).map _
  refine congrArg (PMF.map · (PMF.uniformOfFintype (YGarblerShare k L))) (funext fun g => ?_)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · match i with
    | 0 =>
      refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
      refine Round.received_oracle_ext fun s hs => ?_
      match s with
      | 0 => rfl
      | 1 => simp at hs
    | 1 =>
      refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
      refine Round.received_oracle_ext fun s hs => ?_
      match s with
      | 0 => simp at hs
      | 1 =>
        funext j
        exact aby2B2YBitOffer_apply g j (x 0 j) (x 1 j)
  · match i with
    | 0 => rfl
    | 1 =>
      funext j
      exact aby2B2YBitOffer_apply g j (x 0 j) (x 1 j)

/-- Every execution of `aby2B2YProtocol` in `batchOTWorld` outputs a valid `YShare k L`
encoding `x 0 ⊕ x 1`. -/
theorem aby2B2YProtocol_correct (k : ℕ) (L : Type) [Fintype L] [Nonempty L]
    (x : Fin 2 → Fin k → Bool)
    {res : ((i : Fin 2) → PartyView (fun _ => Fin k → Bool)
      (Fin.cases (YGarblerShare k L) (fun _ => Unit)) (aby2B2YSchedule k L) i) ×
      ((i : Fin 2) → Aby2YOut k L i)}
    (hres : res ∈ ((aby2B2YProtocol k L).evalWith (batchOTWorld k (L × Bool)) x).support) :
    YShare.Valid ⟨res.2 0, res.2 1⟩ (aby2BitXor (x 0) (x 1)) := by
  rw [evalWith_aby2B2YProtocol, aby2B2YFunctionality] at hres
  simp only [pmf_norm, ProbComp.eval_uniform, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hres
  obtain ⟨g, -, rfl⟩ := hres
  exact fun _ => rfl

/-- **Perfect Semi-Honest Privacy of ABY `B2Y`** in `batchOTWorld k (L × Bool)`:
`aby2B2YProtocol k L` realizes `aby2B2YFunctionality k L` with exact distribution equality
against every static coalition `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_aby2B2Y (k : ℕ) (L : Type) [Fintype L] [Nonempty L] :
    PerfectSemiHonestPrivate (aby2B2YProtocol k L) (batchOTWorld k (L × Bool))
      (aby2B2YFunctionality k L) (aby2B2YSim k L) := fun I x => by
  simp only [idealJoint, aby2B2YSim, map_pure, bind_pure_comp, ProbComp.eval_map,
    Protocol.realJoint, evalWith_aby2B2YProtocol, PMF.map_comp]
  rfl

/-! ## Section 6: Garbled `k`-Bit Ripple-Carry Adder Hybrid (`aby2Y2A` and `aby2A2Y`) -/

/-- Operations of the garbled `k`-bit ripple-carry adder hybrid oracle:
- `openSum` (for `Y2A`): adds Yao-shared `x` and `P₀`'s mask bits `rBits`, opening `x + r` to `P₁`.
- `labelSum` (for `A2Y`): adds `P₀`'s `a₀Bits` and `P₁`'s `a₁Bits`, returning garbled output
  labels under `gOut` to `P₁`. -/
inductive GarbledAdderOp : Type where
  /-- Garbled ripple-carry addition with opened bit-vector output to `P₁` (used in `Y2A`). -/
  | openSum
  /-- Garbled ripple-carry addition with garbled output wire labels to `P₁` (used in `A2Y`). -/
  | labelSum
  deriving DecidableEq

/-- Ideal 2-party oracle specification for the garbled `k`-bit ripple-carry adder hybrid. -/
@[expose, reducible] def garbledAdderSpec (k : ℕ) (L : Type) : MultiOracleSpec where
  Op := GarbledAdderOp
  arity _ := 2
  Query
    | .openSum => Fin.cases (YGarblerShare k L × (Fin k → Bool)) (fun _ => Fin k → L × Bool)
    | .labelSum => Fin.cases ((Fin k → Bool) × YGarblerShare k L) (fun _ => Fin k → Bool)
  Answer
    | .openSum => Fin.cases Unit (fun _ => Fin k → Bool)
    | .labelSum => Fin.cases Unit (fun _ => Fin k → L × Bool)

/-- Answer tuple of `garbledAdderSpec k L`, evaluating the explicit `k`-bit ripple-carry adder
`aby2RippleAdd`. -/
@[expose] def garbledAdderAnswer {k : ℕ} {L : Type} (op : GarbledAdderOp)
    (q : (s : Fin 2) → (garbledAdderSpec k L).Query op s) (s : Fin 2) :
    (garbledAdderSpec k L).Answer op s :=
  match op with
  | .openSum =>
    Fin.cases () (fun _ => aby2RippleAdd (yShareColorSecret (q 0).1 (q 1)) (q 0).2) s
  | .labelSum =>
    Fin.cases () (fun _ j => (q 0).2.label j (aby2RippleAdd (q 0).1 (q 1) j)) s

/-- Ideal memoryless world for the garbled `k`-bit ripple-carry adder hybrid. -/
@[expose] def garbledAdderWorld (k : ℕ) (L : Type) : MultiOracleWorld (garbledAdderSpec k L) :=
  fun op q => pure (garbledAdderAnswer op q)

/-! ### Section 6a: Yao-to-Arithmetic (`aby2Y2A`) via Additive Masking `y = (x + r) mod 2^k` -/

/-- ABY `Y2A` conversion (Demmler–Schneider–Zohner, NDSS '15, §V-C):
`P₀` masks `x` with `r : ZMod (2 ^ k)` via the `k`-bit ripple-carry adder `y = x + r mod 2^k`,
outputs `-r`, and `P₁` outputs `aby2BitsToZMod (aby2RippleAdd x (aby2ZModToBits r))`. -/
@[expose] def aby2Y2A {k : ℕ} {L : Type*} (y : YShare k L) (r : ZMod (2 ^ k)) : AShare k :=
  (-r, aby2BitsToZMod (aby2RippleAdd (yShareColorSecret y.garbler y.active) (aby2ZModToBits r)))

/-- **ABY `Y2A` Correctness**: on any valid `YShare k L` encoding `x` and any mask
`r : ZMod (2 ^ k)`, `out₀ + out₁ = aby2BitsToZMod x`. -/
theorem aby2Y2A_correct {k : ℕ} {L : Type*} {y : YShare k L} {x : Fin k → Bool}
    (hv : y.Valid x) (r : ZMod (2 ^ k)) :
    aShareSecret (aby2Y2A y r) = aby2BitsToZMod x := by
  rw [aShareSecret, aby2Y2A, yShareColorSecret_of_valid hv, aby2BitsToZMod_rippleAdd,
    aby2BitsToZMod_zmodToBits]
  ring

/-- Schedule of `aby2Y2AProtocol`: one call to `GarbledAdderOp.openSum`. -/
@[expose, reducible] def aby2Y2ASchedule (k : ℕ) (L : Type) :
    Schedule 2 (garbledAdderSpec k L) :=
  [.oracle .openSum (Function.Embedding.refl (Fin 2))]

/-- Oracle query of `aby2Y2AProtocol`. -/
@[expose] def aby2Y2AQuery (k : ℕ) (L : Type)
    (s : Fin ((garbledAdderSpec k L).arity .openSum))
    (st : Aby2Y2BIn k L (Function.Embedding.refl (Fin 2) s) ×
      Fin.cases (ZMod (2 ^ k)) (fun _ => Unit) (Function.Embedding.refl (Fin 2) s)) :
    (garbledAdderSpec k L).Query .openSum s :=
  Fin.cases
    (fun (st : YGarblerShare k L × ZMod (2 ^ k)) => (st.1, aby2ZModToBits st.2))
    (fun _ (st : (Fin k → L × Bool) × Unit) => st.1) s st

/-- Output extraction of `aby2Y2AProtocol`: `P₀` outputs `-r`; `P₁` converts opened bits to
`ZMod (2 ^ k)`. -/
@[expose] def aby2Y2AOutput (k : ℕ) (L : Type) (i : Fin 2)
    (st : (Aby2Y2BIn k L i × Fin.cases (ZMod (2 ^ k)) (fun _ => Unit) i) ×
      (Round.oracle (spec := garbledAdderSpec k L) .openSum
        (Function.Embedding.refl (Fin 2))).Received i) : ZMod (2 ^ k) :=
  Fin.cases
    (fun (((_, r), _) : (YGarblerShare k L × ZMod (2 ^ k)) × _) => -r)
    (fun j st => aby2BitsToZMod (st.2 j.succ rfl)) i st

/-- Interactive 2-party ABY `Y2A` protocol in the `garbledAdderSpec k L`-hybrid model. -/
@[expose] noncomputable def aby2Y2AProtocol (k : ℕ) (L : Type) :
    Protocol 2 (garbledAdderSpec k L) (aby2Y2ASchedule k L)
      (Aby2Y2BIn k L) (Fin.cases (ZMod (2 ^ k)) (fun _ => Unit))
      (fun _ => ZMod (2 ^ k)) where
  sampleCoins := aby2SampleCoins (ZMod (2 ^ k))
  steps := .oracle (aby2Y2AQuery k L) (.done (aby2Y2AOutput k L))

/-- Ideal randomized 2-party `Y2A` functionality: outputs uniform additive shares summing to
`aby2BitsToZMod (yShareColorSecret g active)`. -/
@[expose] noncomputable def aby2Y2AFunctionality (k : ℕ) (L : Type) :
    Functionality 2 (Aby2Y2BIn k L) (fun _ => ZMod (2 ^ k)) :=
  fun x => ProbComp.sampleAdditiveShares 2 (aby2BitsToZMod (yShareColorSecret (x 0) (x 1)))

/-- Deterministic view reconstruction for `aby2Y2AProtocol` from party `i`'s input and output. -/
@[expose] def aby2Y2AViewOfInOut (k : ℕ) (L : Type) (i : Fin 2)
    (xi : Aby2Y2BIn k L i) (yi : ZMod (2 ^ k)) :
    PartyView (Aby2Y2BIn k L) (Fin.cases (ZMod (2 ^ k)) (fun _ => Unit))
      (aby2Y2ASchedule k L) i :=
  Fin.cases
    (fun (g : YGarblerShare k L) =>
      { input := g
        coins := -yi
        received := (fun s _ => Fin.cases () (fun _ => fun _ => false) s, ()) })
    (fun _ (act : Fin k → L × Bool) =>
      { input := act
        coins := ()
        received := (fun s _ => Fin.cases () (fun _ => aby2ZModToBits yi) s, ()) }) i xi

/-- Static coalition simulator for `aby2Y2AProtocol`: `P₀`'s coin is `-y₀` and `P₁`'s opened
adder output is `aby2ZModToBits y₁`. -/
@[expose] def aby2Y2ASim (k : ℕ) (L : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (aby2Y2ASchedule k L)
      (Aby2Y2BIn k L) (Fin.cases (ZMod (2 ^ k)) (fun _ => Unit))
      (fun _ => ZMod (2 ^ k)) I :=
  fun xI yI => pure fun i => aby2Y2AViewOfInOut k L i.1 (xI i) (yI i)

private theorem evalWith_aby2Y2AProtocol (k : ℕ) (L : Type) (x : (i : Fin 2) → Aby2Y2BIn k L i) :
    (aby2Y2AProtocol k L).evalWith (garbledAdderWorld k L) x =
      (ProbComp.eval (aby2Y2AFunctionality k L x)).map fun y =>
        (fun i => aby2Y2AViewOfInOut k L i (x i) (y i), y) := by
  set target : ZMod (2 ^ k) := aby2BitsToZMod (yShareColorSecret (x 0) (x 1))
  rw [Protocol.evalWith_eq, aby2Y2AProtocol, eval_pi_aby2Coins]
  simp only [pmf_norm, Protocol.outputOfView, garbledAdderWorld, Steps.evalWith_oracle,
    Steps.evalWith_done, Steps.outputAt]
  rw [aby2Y2AFunctionality, ProbComp.sampleAdditiveShares, ProbComp.eval_map,
    ProbComp.eval_uniform, uniformOfFintype_fin1, PMF.map_comp, PMF.map_comp]
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.neg (ZMod (2 ^ k))), PMF.map_comp]
  change (PMF.uniformOfFintype (ZMod (2 ^ k))).map _ = (PMF.uniformOfFintype (ZMod (2 ^ k))).map _
  refine congrArg (PMF.map · (PMF.uniformOfFintype (ZMod (2 ^ k)))) (funext fun r => ?_)
  have hy0 : ProbComp.completeShares 2 target (fun _ => -r) 0 = -r := rfl
  have hy1 : ProbComp.completeShares 2 target (fun _ => -r) 1 = target + r := by
    change ProbComp.completeShares 2 target (fun _ => -r) (⊤ : Fin 2) = target + r
    rw [ProbComp.completeShares_top, Fin.sum_univ_one, sub_neg_eq_add]
  have hadd : aby2BitsToZMod (aby2RippleAdd (yShareColorSecret (x 0) (x 1)) (aby2ZModToBits r)) =
      target + r := by
    rw [aby2BitsToZMod_rippleAdd, aby2BitsToZMod_zmodToBits]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · match i with
    | 0 =>
      refine PartyView.ext rfl ?_ (Prod.ext ?_ rfl)
      · change r = -(ProbComp.completeShares 2 target (fun _ => -r) 0)
        rw [hy0, neg_neg]
      · refine Round.received_oracle_ext fun s hs => ?_
        match s with
        | 0 => rfl
        | 1 => simp at hs
    | 1 =>
      refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
      refine Round.received_oracle_ext fun s hs => ?_
      match s with
      | 0 => simp at hs
      | 1 =>
        change aby2RippleAdd (yShareColorSecret (x 0) (x 1)) (aby2ZModToBits r) =
          aby2ZModToBits (ProbComp.completeShares 2 target (fun _ => -r) 1)
        rw [hy1, ← hadd, aby2ZModToBits_bitsToZMod]
  · match i with
    | 0 =>
      change -r = ProbComp.completeShares 2 target (fun _ => -r) 0
      rw [hy0]
    | 1 =>
      change aby2BitsToZMod (aby2RippleAdd (yShareColorSecret (x 0) (x 1)) (aby2ZModToBits r)) =
        ProbComp.completeShares 2 target (fun _ => -r) 1
      rw [hy1, hadd]

/-- Every execution of `aby2Y2AProtocol` on a valid `YShare k L` encoding `x` outputs arithmetic
shares summing to `aby2BitsToZMod x`. -/
theorem aby2Y2AProtocol_correct (k : ℕ) (L : Type) (y : YShare k L) (x : Fin k → Bool)
    (hv : y.Valid x)
    {res : ((i : Fin 2) → PartyView (Aby2Y2BIn k L)
      (Fin.cases (ZMod (2 ^ k)) (fun _ => Unit)) (aby2Y2ASchedule k L) i) ×
      (Fin 2 → ZMod (2 ^ k))}
    (hres : res ∈ ((aby2Y2AProtocol k L).evalWith (garbledAdderWorld k L)
      (Fin.cases y.garbler (fun _ => y.active))).support) :
    res.2 0 + res.2 1 = aby2BitsToZMod x := by
  rw [evalWith_aby2Y2AProtocol, PMF.mem_support_map_iff] at hres
  obtain ⟨out, hout, rfl⟩ := hres
  have hsum := ProbComp.sum_sampleAdditiveShares _ hout
  rw [Fin.sum_univ_two] at hsum
  change out 0 + out 1 = aby2BitsToZMod (yShareColorSecret y.garbler y.active) at hsum
  rw [yShareColorSecret_of_valid hv] at hsum
  exact hsum

/-- **Perfect Semi-Honest Privacy of ABY `Y2A`** in `garbledAdderWorld k L`:
`aby2Y2AProtocol k L` realizes `aby2Y2AFunctionality k L` with exact distribution equality
against every static coalition `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_aby2Y2A (k : ℕ) (L : Type) :
    PerfectSemiHonestPrivate (aby2Y2AProtocol k L) (garbledAdderWorld k L)
      (aby2Y2AFunctionality k L) (aby2Y2ASim k L) := fun I x => by
  simp only [idealJoint, aby2Y2ASim, map_pure, bind_pure_comp, ProbComp.eval_map,
    Protocol.realJoint, evalWith_aby2Y2AProtocol, PMF.map_comp]
  rfl

/-! ### Section 6b: Arithmetic-to-Yao (`aby2A2Y`) via Garbled `k`-Bit Ripple-Carry Adder -/

/-- ABY `A2Y` conversion (Demmler–Schneider–Zohner, NDSS '15, §V-A):
given arithmetic shares `a = (a₀, a₁)` and fresh garbler wire material `g`, evaluates the `k`-bit
ripple-carry adder `aby2RippleAdd (aby2ZModToBits a₀) (aby2ZModToBits a₁)` to produce a valid
`YShare k L` of `a₀ + a₁`. -/
@[expose] def aby2A2Y {k : ℕ} {L : Type*} (a : AShare k) (g : YGarblerShare k L) : YShare k L where
  garbler := g
  active j := g.label j (aby2RippleAdd (aby2ZModToBits a.1) (aby2ZModToBits a.2) j)

/-- **ABY `A2Y` Correctness**: `aby2A2Y a g` is a valid `YShare k L` encoding the `k`-bit
decomposition `aby2ZModToBits (aShareSecret a)`. -/
theorem aby2A2Y_correct {k : ℕ} {L : Type*} (a : AShare k) (g : YGarblerShare k L) :
    (aby2A2Y a g).Valid (aby2ZModToBits (aShareSecret a)) := fun j => by
  simp only [aby2A2Y, aShareSecret, aby2RippleAdd_zmodToBits]

/-- Schedule of `aby2A2YProtocol`: one call to `GarbledAdderOp.labelSum`. -/
@[expose, reducible] def aby2A2YSchedule (k : ℕ) (L : Type) :
    Schedule 2 (garbledAdderSpec k L) :=
  [.oracle .labelSum (Function.Embedding.refl (Fin 2))]

/-- Oracle query of `aby2A2YProtocol`. -/
@[expose] def aby2A2YQuery (k : ℕ) (L : Type)
    (s : Fin ((garbledAdderSpec k L).arity .labelSum))
    (st : ZMod (2 ^ k) ×
      Fin.cases (YGarblerShare k L) (fun _ => Unit) (Function.Embedding.refl (Fin 2) s)) :
    (garbledAdderSpec k L).Query .labelSum s :=
  Fin.cases
    (fun (st : ZMod (2 ^ k) × YGarblerShare k L) => (aby2ZModToBits st.1, st.2))
    (fun _ (st : ZMod (2 ^ k) × Unit) => aby2ZModToBits st.1) s st

/-- Output extraction of `aby2A2YProtocol`. -/
@[expose] def aby2A2YOutput (k : ℕ) (L : Type) (i : Fin 2)
    (st : (ZMod (2 ^ k) × Fin.cases (YGarblerShare k L) (fun _ => Unit) i) ×
      (Round.oracle (spec := garbledAdderSpec k L) .labelSum
        (Function.Embedding.refl (Fin 2))).Received i) : Aby2YOut k L i :=
  Fin.cases
    (fun (((_, g), _) : (ZMod (2 ^ k) × YGarblerShare k L) × _) => g)
    (fun j st => st.2 j.succ rfl) i st

/-- Interactive 2-party ABY `A2Y` protocol in the `garbledAdderSpec k L`-hybrid model. -/
@[expose] noncomputable def aby2A2YProtocol (k : ℕ) (L : Type) [Fintype L] [Nonempty L] :
    Protocol 2 (garbledAdderSpec k L) (aby2A2YSchedule k L)
      (fun _ => ZMod (2 ^ k)) (Fin.cases (YGarblerShare k L) (fun _ => Unit))
      (Aby2YOut k L) where
  sampleCoins := aby2SampleCoins (YGarblerShare k L)
  steps := .oracle (aby2A2YQuery k L) (.done (aby2A2YOutput k L))

/-- Ideal randomized 2-party `A2Y` functionality: samples a fresh uniform `YGarblerShare k L`
and delivers `(g, fun j => g.label j (aby2ZModToBits (x 0 + x 1) j))`. -/
@[expose] noncomputable def aby2A2YFunctionality (k : ℕ) (L : Type) [Fintype L] [Nonempty L] :
    Functionality 2 (fun _ => ZMod (2 ^ k)) (Aby2YOut k L) := fun x => do
  let g ← ProbComp.uniform (YGarblerShare k L)
  return Fin.cases g (fun _ j => g.label j (aby2ZModToBits (x 0 + x 1) j))

/-- Deterministic view reconstruction for `aby2A2YProtocol` from party `i`'s input and output. -/
@[expose] def aby2A2YViewOfInOut (k : ℕ) (L : Type) (i : Fin 2)
    (xi : ZMod (2 ^ k)) (yi : Aby2YOut k L i) :
    PartyView (fun _ => ZMod (2 ^ k)) (Fin.cases (YGarblerShare k L) (fun _ => Unit))
      (aby2A2YSchedule k L) i :=
  Fin.cases
    (fun (g : YGarblerShare k L) =>
      { input := xi
        coins := g
        received := (fun s _ => Fin.cases () (fun _ => fun j => g.label j false) s, ()) })
    (fun _ (act : Fin k → L × Bool) =>
      { input := xi
        coins := ()
        received := (fun s _ => Fin.cases () (fun _ => act) s, ()) }) i yi

/-- Static coalition simulator for `aby2A2YProtocol`: each corrupted party deterministically
reconstructs its view from its own input and output. -/
@[expose] def aby2A2YSim (k : ℕ) (L : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (aby2A2YSchedule k L)
      (fun _ => ZMod (2 ^ k)) (Fin.cases (YGarblerShare k L) (fun _ => Unit))
      (Aby2YOut k L) I :=
  fun xI yI => pure fun i => aby2A2YViewOfInOut k L i.1 (xI i) (yI i)

private theorem evalWith_aby2A2YProtocol (k : ℕ) (L : Type) [Fintype L] [Nonempty L]
    (x : Fin 2 → ZMod (2 ^ k)) :
    (aby2A2YProtocol k L).evalWith (garbledAdderWorld k L) x =
      (ProbComp.eval (aby2A2YFunctionality k L x)).map fun y =>
        (fun i => aby2A2YViewOfInOut k L i (x i) (y i), y) := by
  rw [Protocol.evalWith_eq, aby2A2YProtocol, eval_pi_aby2Coins]
  simp only [pmf_norm, Protocol.outputOfView, garbledAdderWorld, Steps.evalWith_oracle,
    Steps.evalWith_done, Steps.outputAt, aby2A2YFunctionality, ProbComp.eval_uniform]
  change (PMF.uniformOfFintype (YGarblerShare k L)).map _ =
    (PMF.uniformOfFintype (YGarblerShare k L)).map _
  refine congrArg (PMF.map · (PMF.uniformOfFintype (YGarblerShare k L))) (funext fun g => ?_)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · match i with
    | 0 =>
      refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
      refine Round.received_oracle_ext fun s hs => ?_
      match s with
      | 0 => rfl
      | 1 => simp at hs
    | 1 =>
      refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
      refine Round.received_oracle_ext fun s hs => ?_
      match s with
      | 0 => simp at hs
      | 1 =>
        funext j
        exact congrArg (g.label j) (congrFun (aby2RippleAdd_zmodToBits (x 0) (x 1)) j)
  · match i with
    | 0 => rfl
    | 1 =>
      funext j
      exact congrArg (g.label j) (congrFun (aby2RippleAdd_zmodToBits (x 0) (x 1)) j)

/-- Every execution of `aby2A2YProtocol` in `garbledAdderWorld` outputs a valid `YShare k L`
encoding `aby2ZModToBits (x 0 + x 1)`. -/
theorem aby2A2YProtocol_correct (k : ℕ) (L : Type) [Fintype L] [Nonempty L]
    (x : Fin 2 → ZMod (2 ^ k))
    {res : ((i : Fin 2) → PartyView (fun _ => ZMod (2 ^ k))
      (Fin.cases (YGarblerShare k L) (fun _ => Unit)) (aby2A2YSchedule k L) i) ×
      ((i : Fin 2) → Aby2YOut k L i)}
    (hres : res ∈ ((aby2A2YProtocol k L).evalWith (garbledAdderWorld k L) x).support) :
    YShare.Valid ⟨res.2 0, res.2 1⟩ (aby2ZModToBits (x 0 + x 1)) := by
  rw [evalWith_aby2A2YProtocol, aby2A2YFunctionality] at hres
  simp only [pmf_norm, ProbComp.eval_uniform, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hres
  obtain ⟨g, -, rfl⟩ := hres
  exact fun _ => rfl

/-- **Perfect Semi-Honest Privacy of ABY `A2Y`** in `garbledAdderWorld k L`:
`aby2A2YProtocol k L` realizes `aby2A2YFunctionality k L` with exact distribution equality
against every static coalition `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_aby2A2Y (k : ℕ) (L : Type) [Fintype L] [Nonempty L] :
    PerfectSemiHonestPrivate (aby2A2YProtocol k L) (garbledAdderWorld k L)
      (aby2A2YFunctionality k L) (aby2A2YSim k L) := fun I x => by
  simp only [idealJoint, aby2A2YSim, map_pure, bind_pure_comp, ProbComp.eval_map,
    Protocol.realJoint, evalWith_aby2A2YProtocol, PMF.map_comp]
  rfl

/-! ## Section 7: Round-Trip Conversions (`A → Y → B → A`, `B → A → Y → B`, `A ↔ Y`, `B ↔ Y`) -/

/-- **Round-Trip `A → Y → B → A`**: converting an arithmetic share `a : AShare k` via `A2Y`,
zero-communication `Y2B`, and OT-based `B2A` recovers the exact secret `aShareSecret a`. -/
theorem aby2_roundtrip_A_Y_B_A {k : ℕ} {L : Type*} (a : AShare k)
    (g : YGarblerShare k L) (r : Fin k → ZMod (2 ^ k)) :
    aShareSecret (aby2B2A k (aby2Y2B (aby2A2Y a g)) r) = aShareSecret a := by
  rw [aby2B2A_correct, aby2Y2B_correct (aby2A2Y_correct a g), aby2BitsToZMod_zmodToBits]

/-- **Round-Trip `B → A → Y → B`**: converting a Boolean share `b : BShare k` via OT-based `B2A`,
garbled-adder `A2Y`, and zero-communication `Y2B` recovers the exact bit vector `bShareSecret b`. -/
theorem aby2_roundtrip_B_A_Y_B {k : ℕ} {L : Type*} (b : BShare k)
    (r : Fin k → ZMod (2 ^ k)) (g : YGarblerShare k L) :
    bShareSecret (aby2Y2B (aby2A2Y (aby2B2A k b r) g)) = bShareSecret b := by
  rw [aby2Y2B_correct (aby2A2Y_correct _ g), aby2B2A_correct, aby2ZModToBits_bitsToZMod]

/-- **Round-Trip `A → Y → A`**: composing `aby2A2Y` and `aby2Y2A` recovers `aShareSecret a`. -/
theorem aby2_roundtrip_A_Y_A {k : ℕ} {L : Type*} (a : AShare k)
    (g : YGarblerShare k L) (r : ZMod (2 ^ k)) :
    aShareSecret (aby2Y2A (aby2A2Y a g) r) = aShareSecret a := by
  rw [aby2Y2A_correct (aby2A2Y_correct a g), aby2BitsToZMod_zmodToBits]

/-- **Round-Trip `B → Y → B`**: composing `aby2B2Y` and `aby2Y2B` recovers `bShareSecret b`. -/
theorem aby2_roundtrip_B_Y_B {k : ℕ} {L : Type*} (b : BShare k) (g : YGarblerShare k L) :
    bShareSecret (aby2Y2B (aby2B2Y b g)) = bShareSecret b :=
  aby2Y2B_correct (aby2B2Y_correct b g)

/-- Protocol-level `A → Y → B → A` round-trip: chaining supported executions of `aby2A2YProtocol`,
`aby2Y2BProtocol`, and `aby2B2AProtocol` recovers the exact arithmetic secret `a 0 + a 1`. -/
theorem aby2_protocol_roundtrip_A_Y_B_A {k : ℕ} {L : Type} [Fintype L] [Nonempty L]
    (a : Fin 2 → ZMod (2 ^ k))
    {r₁ : ((i : Fin 2) → PartyView (fun _ => ZMod (2 ^ k))
      (Fin.cases (YGarblerShare k L) (fun _ => Unit)) (aby2A2YSchedule k L) i) ×
      ((i : Fin 2) → Aby2YOut k L i)}
    (hr₁ : r₁ ∈ ((aby2A2YProtocol k L).evalWith (garbledAdderWorld k L) a).support)
    {r₂ : ((i : Fin 2) → PartyView (Aby2Y2BIn k L) (fun _ => Unit)
      ([] : Schedule 2 noOracleSpec) i) × (Fin 2 → Fin k → Bool)}
    (hr₂ : r₂ ∈ ((aby2Y2BProtocol k L).evalWith noOracleWorld
      (Fin.cases (r₁.2 0) (fun _ => r₁.2 1))).support)
    {r₃ : ((i : Fin 2) → PartyView (fun _ => Fin k → Bool)
      (Fin.cases (Fin k → ZMod (2 ^ k)) (fun _ => Unit)) (aby2B2ASchedule k) i) ×
      (Fin 2 → ZMod (2 ^ k))}
    (hr₃ : r₃ ∈ ((aby2B2AProtocol k).evalWith (batchOTWorld k (ZMod (2 ^ k))) r₂.2).support) :
    r₃.2 0 + r₃.2 1 = a 0 + a 1 := by
  have hy : YShare.Valid ⟨r₁.2 0, r₁.2 1⟩ (aby2ZModToBits (a 0 + a 1)) :=
    aby2A2YProtocol_correct k L a hr₁
  have hb : aby2BitXor (r₂.2 0) (r₂.2 1) = aby2ZModToBits (a 0 + a 1) :=
    aby2Y2BProtocol_correct k L ⟨r₁.2 0, r₁.2 1⟩ (aby2ZModToBits (a 0 + a 1)) hy hr₂
  rw [aby2B2AProtocol_correct k r₂.2 hr₃, hb, aby2BitsToZMod_zmodToBits]

/-! ## Section 8: Concrete Non-Vacuity Witness (`k = 4`, `ZMod 16`, `x = 11 = 1011₂`) -/

/-- Concrete arithmetic share `(7, 4)` of `x = 11` in `ZMod 16` (`k = 4`). -/
@[expose] def aby2WitnessAShare : AShare 4 := ((7 : ZMod 16), (4 : ZMod 16))

/-- Concrete garbler wire keys and permutation bits for `k = 4` (`L = ZMod 16`). -/
@[expose] def aby2WitnessGarbler : YGarblerShare 4 (ZMod 16) where
  key j b := if b then (j.1 + 5 : ZMod 16) else (j.1 + 1 : ZMod 16)
  perm := ![true, false, true, false]

/-- Concrete `P₀` OT masking coins `r = ![3, 6, 1, 5]` in `ZMod 16` for `aby2B2A`. -/
@[expose] def aby2WitnessOTCoins : Fin 4 → ZMod 16 := ![3, 6, 1, 5]

/-- Concrete `Y2A` additive mask `r = 9` in `ZMod 16`. -/
@[expose] def aby2WitnessY2AMask : ZMod 16 := 9

/-- Concrete non-vacuity witness for `k = 4` (`ZMod 16`) and `x = 11` (`1011₂`, LSB-first
`![true, true, false, true]`): verifies binary encoding, `A → Y → B → A` round-trip recovery,
exact `aby2B2A` `batchOTAnswer` trace, `B → A → Y → B` recovery, and `Y → A` recovery. -/
theorem witness_aby2_k4_x11 :
    let xBits : Fin 4 → Bool := ![true, true, false, true]
    let y := aby2A2Y aby2WitnessAShare aby2WitnessGarbler
    let b := aby2Y2B y
    let otQuery : (s : Fin 2) → (batchOTSpec 4 (ZMod 16)).Query () s :=
      Fin.cases (fun j c => aby2B2ABitOffer 4 j (b.1 j) (aby2WitnessOTCoins j) c) (fun _ => b.2)
    let otAns : Fin 4 → ZMod 16 := batchOTAnswer otQuery 1
    let aOut := aby2B2A 4 b aby2WitnessOTCoins
    aShareSecret aby2WitnessAShare = (11 : ZMod 16) ∧
      aby2ZModToBits (11 : ZMod 16) = xBits ∧
      y.Valid xBits ∧
      bShareSecret b = xBits ∧
      otAns = ![14, 12, 15, 3] ∧
      aOut = ((15 : ZMod 16), (12 : ZMod 16)) ∧
      aShareSecret aOut = (11 : ZMod 16) ∧
      bShareSecret (aby2Y2B (aby2A2Y aOut aby2WitnessGarbler)) = xBits ∧
      aShareSecret (aby2Y2A y aby2WitnessY2AMask) = (11 : ZMod 16) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j; fin_cases j <;> decide
  · have h := aby2A2Y_correct aby2WitnessAShare aby2WitnessGarbler
    have hx : aby2ZModToBits (aShareSecret aby2WitnessAShare) = ![true, true, false, true] := by
      ext j; fin_cases j <;> decide
    simpa only [hx] using h
  · have h := aby2Y2B_correct (aby2A2Y_correct aby2WitnessAShare aby2WitnessGarbler)
    have hx : aby2ZModToBits (aShareSecret aby2WitnessAShare) = ![true, true, false, true] := by
      ext j; fin_cases j <;> decide
    simpa only [hx] using h
  · ext j; fin_cases j <;> decide
  · refine Prod.ext (by decide) (by decide)
  · rw [aby2_roundtrip_A_Y_B_A]; decide
  · have h := aby2_roundtrip_B_A_Y_B (aby2Y2B (aby2A2Y aby2WitnessAShare aby2WitnessGarbler))
      aby2WitnessOTCoins aby2WitnessGarbler
    have hb : bShareSecret (aby2Y2B (aby2A2Y aby2WitnessAShare aby2WitnessGarbler)) =
        ![true, true, false, true] := by
      rw [aby2Y2B_correct (aby2A2Y_correct aby2WitnessAShare aby2WitnessGarbler)]
      ext j; fin_cases j <;> decide
    simpa only [hb] using h
  · rw [aby2_roundtrip_A_Y_A]; decide

end PaperLib.InformationTheory.Cryptography.MultipartyComputation
