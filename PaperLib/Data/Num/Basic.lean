module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Num.Lemmas

import Mathlib.Data.Num.ZNum

/-!
# PosNum Subtraction, Conversions, Binary Logarithm & Monotone Maximum

This module supplies foundational bridges and binary search primitives for `PosNum` complementing
`Mathlib.Data.Num.Lemmas` and `Mathlib.Data.Num.ZNum`:

1. **Subtraction bridges**: totalized `1`-clamping on `a ≤ b` (`PaperLib.PosNum.sub_of_le`,
   `PaperLib.PosNum.sub_self`), exact natural-number and `AddGroupWithOne` cast laws guarded by
   `b < a` (`PaperLib.PosNum.sub_to_nat_of_lt`, `PaperLib.PosNum.cast_sub_of_lt`), and order and
   cancellation laws (`PaperLib.PosNum.sub_lt_self_of_lt`, `PaperLib.PosNum.add_sub_cancel_of_lt`,
   `PaperLib.PosNum.sub_add_cancel_of_lt`, `PaperLib.PosNum.sub_one_eq_pred`).
2. **`ofNat` / `cast` bridges**: round-trip and monotonicity lemmas for `PosNum.ofNatSucc` and
   `PosNum.ofNat` (`PaperLib.PosNum.ofNatSucc_to_nat`, `PaperLib.PosNum.ofNat_to_nat`,
   `PaperLib.PosNum.ofNat_cast`, `PaperLib.PosNum.ofNat_eq_iff`,
   `PaperLib.PosNum.ofNat_lt_ofNat`, `PaperLib.PosNum.ofNat_le_ofNat`,
   `PaperLib.PosNum.ofNat_add`, `PaperLib.PosNum.ofNat_mul`).
3. **Binary logarithm and power-of-2 left-shifts**: structural binary logarithm
   `PaperLib.PosNum.log`, its identification with `Nat.log 2` (`PaperLib.PosNum.log_eq_natLog`) and
   `PosNum.natSize - 1` (`PaperLib.PosNum.log_add_one_eq_natSize`), sharp power-of-2 bounds
   (`PaperLib.PosNum.two_pow_log_le`, `PaperLib.PosNum.lt_two_pow_log_succ`), and power-of-2 shift
   bridges (`PaperLib.PosNum.shiftl_one_to_nat`, `PaperLib.PosNum.one_shiftl_log_le`,
   `PaperLib.PosNum.lt_one_shiftl_log_succ`).
4. **Monotone binary interval search**: bisection search `PaperLib.PosNum.monMaxAux` and
   `PaperLib.PosNum.monMax` on `PosNum` for downward-closed Boolean predicates `wf : PosNum → Bool`
   satisfying `wf 1 = true` and `wf ((1 : PosNum) <<< n) = false`, together with its correctness,
   maximality, and uniqueness characterization.

## Main definitions

* `PaperLib.PosNum.log`: structural binary floor logarithm on `PosNum`.
* `PaperLib.PosNum.monMaxAux`, `PaperLib.PosNum.monMax`: monotone binary interval search on
  `PosNum`.

## Main results

* `PaperLib.PosNum.sub_of_le`, `PaperLib.PosNum.sub_self`, `PaperLib.PosNum.sub_to_nat_of_lt`,
  `PaperLib.PosNum.cast_sub_of_lt`, `PaperLib.PosNum.sub_lt_self_of_lt`,
  `PaperLib.PosNum.add_sub_cancel_of_lt`, `PaperLib.PosNum.sub_add_cancel_of_lt`,
  `PaperLib.PosNum.sub_one_eq_pred`: subtraction API for `PosNum`.
* `PaperLib.PosNum.ofNatSucc_to_nat`, `PaperLib.PosNum.ofNat_zero`, `PaperLib.PosNum.ofNat_one`,
  `PaperLib.PosNum.ofNat_to_nat`, `PaperLib.PosNum.ofNat_cast`, `PaperLib.PosNum.ofNat_eq_iff`,
  `PaperLib.PosNum.ofNat_lt_ofNat`, `PaperLib.PosNum.ofNat_le_ofNat`, `PaperLib.PosNum.ofNat_add`,
  `PaperLib.PosNum.ofNat_mul`: conversion bridges between `ℕ` and `PosNum`.
* `PaperLib.PosNum.log_def`, `PaperLib.PosNum.log_eq_natLog`,
  `PaperLib.PosNum.log_add_one_eq_natSize`, `PaperLib.PosNum.two_pow_log_le`,
  `PaperLib.PosNum.lt_two_pow_log_succ`, `PaperLib.PosNum.shiftl_one_to_nat`,
  `PaperLib.PosNum.one_shiftl_log_le`, `PaperLib.PosNum.lt_one_shiftl_log_succ`: binary logarithm
  and left-shift API.
* `PaperLib.PosNum.monMax_def`, `PaperLib.PosNum.monMax_spec`, `PaperLib.PosNum.lt_monMax_false`,
  `PaperLib.PosNum.eq_monMax_of_spec`: monotone binary interval search correctness and uniqueness.

## References

* D. E. Knuth, *The Art of Computer Programming, Vol. 2: Seminumerical Algorithms* (1981),
  Addison-Wesley.
* D. E. Knuth, *The Art of Computer Programming, Vol. 1: Fundamental Algorithms* (1997), 3rd ed.,
  Addison-Wesley, ISBN 0-201-89683-4.
-/

public section

namespace PaperLib.PosNum

open _root_.PosNum

/-! ### Subtraction bridges -/

/-- When `a ≤ b`, totalized subtraction `a - b` on `PosNum` clamps to `1`. -/
theorem sub_of_le {a b : PosNum} (h : a ≤ b) : a - b = 1 := by
  have hle : (a : ℤ) ≤ b := cast_le.mpr h
  have hcast : ((sub' a b : ZNum) : ℤ) = (a : ℤ) - b := cast_sub' a b
  change (match sub' a b with | ZNum.pos p => p | _ => 1) = 1
  cases hs : sub' a b with
  | zero => rfl
  | neg _ => rfl
  | pos p =>
    rw [hs, ZNum.cast_pos] at hcast
    have hp : (0 : ℤ) < p := _root_.PosNum.cast_pos p
    exact absurd (hcast ▸ hp) (not_lt_of_ge (sub_nonpos.mpr hle))

/-- Totalized subtraction `a - a` on `PosNum` equals `1`. -/
@[simp]
theorem sub_self (a : PosNum) : a - a = 1 :=
  sub_of_le le_rfl

private lemma znumPos_sub_eq_sub'_of_lt {a b : PosNum} (h : b < a) :
    ZNum.pos (a - b) = sub' a b := by
  have hlt : (b : ℤ) < a := cast_lt.mpr h
  have hcast : ((sub' a b : ZNum) : ℤ) = (a : ℤ) - b := cast_sub' a b
  change ZNum.pos (match sub' a b with | ZNum.pos p => p | _ => 1) = sub' a b
  cases hs : sub' a b with
  | pos p => rfl
  | zero =>
    rw [hs, ZNum.cast_zero'] at hcast
    exact absurd hcast.symm (ne_of_gt (sub_pos.mpr hlt))
  | neg p =>
    rw [hs, ZNum.cast_neg] at hcast
    have hp : -(p : ℤ) < 0 := neg_lt_zero.mpr (_root_.PosNum.cast_pos p)
    exact absurd (hcast ▸ hp) (not_lt_of_ge (sub_nonneg.mpr hlt.le))

/-- For `b < a`, casting `a - b : PosNum` into any `AddGroupWithOne α` agrees with `(a : α) - b`. -/
theorem cast_sub_of_lt {α : Type*} [AddGroupWithOne α] {a b : PosNum} (h : b < a) :
    ((a - b : PosNum) : α) = (a : α) - b := by
  rw [← ZNum.cast_pos (α := α), znumPos_sub_eq_sub'_of_lt h, cast_sub']

/-- For `b < a`, `(a - b : PosNum)` coerces to `(a : ℕ) - (b : ℕ)`. -/
theorem sub_to_nat_of_lt {a b : PosNum} (h : b < a) :
    ((a - b : PosNum) : ℕ) = (a : ℕ) - (b : ℕ) := by
  have hle : (b : ℕ) ≤ a := (lt_to_nat.mpr h).le
  rw [← Int.natCast_inj, to_nat_to_int, Int.natCast_sub hle, to_nat_to_int, to_nat_to_int]
  exact cast_sub_of_lt h

/-- For `b < a`, `a - b` is strictly smaller than `a`. -/
theorem sub_lt_self_of_lt {a b : PosNum} (h : b < a) : a - b < a := by
  rw [← lt_to_nat, sub_to_nat_of_lt h]
  exact Nat.sub_lt (to_nat_pos a) (to_nat_pos b)

/-- For `b < a`, `(a - b) + b = a`. -/
theorem add_sub_cancel_of_lt {a b : PosNum} (h : b < a) : (a - b) + b = a := by
  rw [← to_nat_inj, add_to_nat, sub_to_nat_of_lt h]
  exact Nat.sub_add_cancel (lt_to_nat.mpr h).le

/-- For `b < a`, `b + (a - b) = a`. -/
theorem sub_add_cancel_of_lt {a b : PosNum} (h : b < a) : b + (a - b) = a := by
  rw [add_comm, add_sub_cancel_of_lt h]

/-- For `1 < a`, `a - 1` equals `a.pred`. -/
theorem sub_one_eq_pred {a : PosNum} (h : 1 < a) : a - 1 = a.pred := by
  rw [← to_nat_inj, sub_to_nat_of_lt h, pred_to_nat h, cast_one, Nat.pred_eq_sub_one]

/-- Sharpness witness showing that totalized `PosNum` subtraction clamps to `1` when `a ≤ b`:
`(2 - 5 : PosNum) = 1`. -/
private theorem sub_le_sharpness_witness : ((2 : PosNum) - 5 : PosNum) = 1 :=
  rfl

/-! ### `ofNat` / `cast` bridges -/

/-- Casting `PosNum.ofNatSucc n` to `ℕ` yields `n + 1`. -/
@[simp]
theorem ofNatSucc_to_nat (n : ℕ) : (_root_.PosNum.ofNatSucc n : ℕ) = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ofNatSucc, succ_to_nat, ih]

/-- `PosNum.ofNat 0` clamps to `1`. -/
@[simp]
theorem ofNat_zero : _root_.PosNum.ofNat 0 = 1 :=
  rfl

/-- `PosNum.ofNat 1` equals `1`. -/
@[simp]
theorem ofNat_one : _root_.PosNum.ofNat 1 = 1 :=
  rfl

/-- For `0 < n`, `PosNum.ofNat n` coerces back to `n : ℕ`. -/
@[simp]
theorem ofNat_to_nat {n : ℕ} (hn : 0 < n) : (_root_.PosNum.ofNat n : ℕ) = n := by
  rw [ofNat, ofNatSucc_to_nat, Nat.pred_eq_sub_one, Nat.sub_add_cancel hn]

/-- `PosNum.ofNat` is a left inverse to casting `PosNum → ℕ`. -/
@[simp]
theorem ofNat_cast (p : PosNum) : _root_.PosNum.ofNat (p : ℕ) = p :=
  to_nat_inj.mp (ofNat_to_nat (to_nat_pos p))

/-- For positive naturals `m` and `n`, `PosNum.ofNat m = PosNum.ofNat n ↔ m = n`. -/
theorem ofNat_eq_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    _root_.PosNum.ofNat m = _root_.PosNum.ofNat n ↔ m = n := by
  constructor
  · intro h
    have hnat := congrArg (fun p : PosNum ↦ (p : ℕ)) h
    rwa [ofNat_to_nat hm, ofNat_to_nat hn] at hnat
  · exact congrArg _root_.PosNum.ofNat

/-- When `0 < m`, `PosNum.ofNat m < PosNum.ofNat n ↔ m < n` holds for all `n : ℕ`. -/
theorem ofNat_lt_ofNat {m n : ℕ} (hm : 0 < m) :
    _root_.PosNum.ofNat m < _root_.PosNum.ofNat n ↔ m < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnot : ¬ _root_.PosNum.ofNat m < _root_.PosNum.ofNat 0 := by
      rw [ofNat_zero, ← lt_to_nat, cast_one]
      exact not_lt_of_ge (to_nat_pos _)
    exact iff_of_false hnot (Nat.not_lt_zero m)
  · rw [← lt_to_nat, ofNat_to_nat hm, ofNat_to_nat hn]

/-- When `0 < n`, `PosNum.ofNat m ≤ PosNum.ofNat n ↔ m ≤ n` holds for all `m : ℕ`. -/
theorem ofNat_le_ofNat {m n : ℕ} (hn : 0 < n) :
    _root_.PosNum.ofNat m ≤ _root_.PosNum.ofNat n ↔ m ≤ n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hle : _root_.PosNum.ofNat 0 ≤ _root_.PosNum.ofNat n := by
      rw [ofNat_zero, ← le_to_nat, cast_one]
      exact to_nat_pos _
    exact iff_of_true hle (Nat.zero_le n)
  · rw [← le_to_nat, ofNat_to_nat hm, ofNat_to_nat hn]

/-- For positive naturals `m` and `n`, `PosNum.ofNat` preserves addition. -/
theorem ofNat_add {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    _root_.PosNum.ofNat (m + n) = _root_.PosNum.ofNat m + _root_.PosNum.ofNat n := by
  rw [← to_nat_inj, add_to_nat, ofNat_to_nat (Nat.add_pos_left hm n), ofNat_to_nat hm,
    ofNat_to_nat hn]

/-- For positive naturals `m` and `n`, `PosNum.ofNat` preserves multiplication. -/
theorem ofNat_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    _root_.PosNum.ofNat (m * n) = _root_.PosNum.ofNat m * _root_.PosNum.ofNat n := by
  rw [← to_nat_inj, mul_to_nat, ofNat_to_nat (Nat.mul_pos hm hn), ofNat_to_nat hm,
    ofNat_to_nat hn]

/-- Sharpness witness showing that `0 < n` cannot be dropped in `PaperLib.PosNum.ofNat_le_ofNat`:
`PosNum.ofNat 1 ≤ PosNum.ofNat 0` holds, while `¬ (1 ≤ 0)`. -/
private theorem ofNat_le_zero_sharpness_witness :
    _root_.PosNum.ofNat 1 ≤ _root_.PosNum.ofNat 0 ∧ ¬ ((1 : ℕ) ≤ 0) :=
  ⟨le_rfl, Nat.not_succ_le_zero 0⟩

/-! ### Binary logarithm and power-of-2 left-shifts -/

/-- Structural binary floor logarithm on `PosNum` (bit length minus one). -/
@[expose] def log : PosNum → ℕ
  | 1 => 0
  | bit0 p => log p + 1
  | bit1 p => log p + 1

/-- At `1`, `PaperLib.PosNum.log` equals `0`. -/
@[simp]
theorem log_one : log (1 : PosNum) = 0 :=
  rfl

/-- Appending a `0`-bit increments `PaperLib.PosNum.log` by `1`. -/
@[simp]
theorem log_bit0 (p : PosNum) : log (bit0 p) = log p + 1 :=
  rfl

/-- Appending a `1`-bit increments `PaperLib.PosNum.log` by `1`. -/
@[simp]
theorem log_bit1 (p : PosNum) : log (bit1 p) = log p + 1 :=
  rfl

/-- Definitional pattern-matching expansion of `PaperLib.PosNum.log`. -/
theorem log_def (p : PosNum) :
    log p = match p with
      | 1 => 0
      | bit0 q => log q + 1
      | bit1 q => log q + 1 := by
  cases p <;> rfl

/-- `log p + 1` equals the binary bit-length `p.natSize`. -/
theorem log_add_one_eq_natSize (p : PosNum) : log p + 1 = p.natSize := by
  induction p with
  | one => rfl
  | bit0 q ih => simp [natSize, ih]
  | bit1 q ih => simp [natSize, ih]

/-- Lower power-of-two bound `2 ^ log p ≤ (p : ℕ)`. -/
theorem two_pow_log_le (p : PosNum) : 2 ^ log p ≤ (p : ℕ) := by
  rw [← Nat.lt_size, ← natSize_to_nat, ← log_add_one_eq_natSize]
  exact Nat.lt_succ_self _

/-- Strict upper power-of-two bound `(p : ℕ) < 2 ^ (log p + 1)`. -/
theorem lt_two_pow_log_succ (p : PosNum) : (p : ℕ) < 2 ^ (log p + 1) := by
  rw [log_add_one_eq_natSize, natSize_to_nat]
  exact Nat.lt_size_self _

/-- `PaperLib.PosNum.log p` equals `Nat.log 2 (p : ℕ)`. -/
theorem log_eq_natLog (p : PosNum) : log p = Nat.log 2 (p : ℕ) :=
  (Nat.log_eq_of_pow_le_of_lt_pow (two_pow_log_le p) (lt_two_pow_log_succ p)).symm

/-- Shifting `1 : PosNum` left by `0` leaves `1` unchanged. -/
@[simp]
theorem shiftl_one_zero : (1 : PosNum) <<< 0 = 1 :=
  rfl

/-- Shifting `1 : PosNum` left by `n + 1` appends a `0`-bit to `(1 : PosNum) <<< n`. -/
@[simp]
theorem shiftl_one_succ (n : ℕ) : (1 : PosNum) <<< (n + 1) = bit0 ((1 : PosNum) <<< n) :=
  shiftl_succ_eq_bit0_shiftl 1 n

/-- Shifting `1 : PosNum` left by `n` coerces to `2 ^ n : ℕ`. -/
@[simp]
theorem shiftl_one_to_nat (n : ℕ) : (((1 : PosNum) <<< n : PosNum) : ℕ) = 2 ^ n := by
  have h := Num.castNum_shiftLeft (Num.pos 1) n
  rw [Num.cast_pos, Nat.shiftLeft_eq, cast_one, Nat.one_mul] at h
  exact h

/-- In `PosNum`, `(1 : PosNum) <<< log p ≤ p`. -/
theorem one_shiftl_log_le (p : PosNum) : (1 : PosNum) <<< log p ≤ p := by
  rw [← le_to_nat, shiftl_one_to_nat]
  exact two_pow_log_le p

/-- In `PosNum`, `p < (1 : PosNum) <<< (log p + 1)`. -/
theorem lt_one_shiftl_log_succ (p : PosNum) : p < (1 : PosNum) <<< (log p + 1) := by
  rw [← lt_to_nat, shiftl_one_to_nat]
  exact lt_two_pow_log_succ p

/-! ### Monotone binary interval search -/

/-- Auxiliary binary interval-nesting recursion for `PaperLib.PosNum.monMax`. Starting from
accumulator `q` and step exponent `n`, it advances by `(1 : PosNum) <<< k` whenever `wf` remains
`true`. -/
@[expose] def monMaxAux (wf : PosNum → Bool) : ℕ → PosNum → PosNum
  | 0, q => q
  | n + 1, 1 =>
    let step := (1 : PosNum) <<< n
    if wf step then monMaxAux wf n step else monMaxAux wf n 1
  | n + 1, bit0 q =>
    let step := bit0 q + (1 : PosNum) <<< n
    if wf step then monMaxAux wf n step else monMaxAux wf n (bit0 q)
  | n + 1, bit1 q =>
    let step := bit1 q + (1 : PosNum) <<< n
    if wf step then monMaxAux wf n step else monMaxAux wf n (bit1 q)

/-- Monotone binary interval search on `PosNum` returning the largest `p < (1 : PosNum) <<< n`
satisfying `wf p = true`, provided `wf 1 = true`, `wf ((1 : PosNum) <<< n) = false`, and `wf` is
downward closed (`p < q → wf q = true → wf p = true`). -/
@[expose] def monMax (wf : PosNum → Bool) (n : ℕ) : PosNum :=
  monMaxAux wf n 1

/-- Base-case reduction of `PaperLib.PosNum.monMaxAux` at `n = 0`. -/
@[simp]
theorem monMaxAux_zero (wf : PosNum → Bool) (q : PosNum) : monMaxAux wf 0 q = q :=
  rfl

/-- Step reduction of `PaperLib.PosNum.monMaxAux` at `n + 1` and accumulator `1`. -/
@[simp]
theorem monMaxAux_succ_one (wf : PosNum → Bool) (n : ℕ) :
    monMaxAux wf (n + 1) 1 =
      if wf ((1 : PosNum) <<< n) then monMaxAux wf n ((1 : PosNum) <<< n)
      else monMaxAux wf n 1 :=
  rfl

/-- Step reduction of `PaperLib.PosNum.monMaxAux` at `n + 1` and accumulator `bit0 q`. -/
@[simp]
theorem monMaxAux_succ_bit0 (wf : PosNum → Bool) (n : ℕ) (q : PosNum) :
    monMaxAux wf (n + 1) (bit0 q) =
      if wf (bit0 q + (1 : PosNum) <<< n) then monMaxAux wf n (bit0 q + (1 : PosNum) <<< n)
      else monMaxAux wf n (bit0 q) :=
  rfl

/-- Step reduction of `PaperLib.PosNum.monMaxAux` at `n + 1` and accumulator `bit1 q`. -/
@[simp]
theorem monMaxAux_succ_bit1 (wf : PosNum → Bool) (n : ℕ) (q : PosNum) :
    monMaxAux wf (n + 1) (bit1 q) =
      if wf (bit1 q + (1 : PosNum) <<< n) then monMaxAux wf n (bit1 q + (1 : PosNum) <<< n)
      else monMaxAux wf n (bit1 q) :=
  rfl

/-- Definitional expansion of `PaperLib.PosNum.monMax`. -/
theorem monMax_def (wf : PosNum → Bool) (n : ℕ) :
    monMax wf n = monMaxAux wf n 1 :=
  rfl

private lemma shiftl_one_add_self (n : ℕ) :
    (1 : PosNum) <<< n + (1 : PosNum) <<< n = (1 : PosNum) <<< (n + 1) :=
  (bit0_of_bit0 ((1 : PosNum) <<< n)).trans (shiftl_one_succ n).symm

private lemma add_pos_ne_one (a b : PosNum) : a + b ≠ 1 := by
  intro h
  have hnat := congrArg (fun p : PosNum ↦ (p : ℕ)) h
  rw [add_to_nat, cast_one] at hnat
  have ha := to_nat_pos a
  have hb := to_nat_pos b
  omega

private lemma false_of_add_one_false {wf : PosNum → Bool}
    (hmono : ∀ ⦃p q : PosNum⦄, p < q → wf q = true → wf p = true)
    {p : PosNum} (hp1 : wf (p + 1) = false) {r : PosNum} (hpr : p < r) :
    wf r = false := by
  have hle : p + 1 ≤ r := by
    rw [← le_to_nat, add_to_nat, cast_one]
    exact lt_to_nat.mpr hpr
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact hp1
  · cases hr : wf r
    · rfl
    · exfalso
      have hbad := hmono hlt hr
      rw [hp1] at hbad
      cases hbad

private lemma monMaxAux_succ_of_ne_one (wf : PosNum → Bool) (n : ℕ) {q : PosNum} (hq : q ≠ 1) :
    monMaxAux wf (n + 1) q =
      if wf (q + (1 : PosNum) <<< n) then monMaxAux wf n (q + (1 : PosNum) <<< n)
      else monMaxAux wf n q := by
  cases q with
  | one => exact absurd rfl hq
  | bit0 q' => exact monMaxAux_succ_bit0 wf n q'
  | bit1 q' => exact monMaxAux_succ_bit1 wf n q'

private lemma monMaxAux_spec_of_ne_one {wf : PosNum → Bool}
    (hmono : ∀ ⦃p q : PosNum⦄, p < q → wf q = true → wf p = true) :
    ∀ (n : ℕ) (q : PosNum), q ≠ 1 → wf q = true →
      wf (q + (1 : PosNum) <<< n) = false →
      wf (monMaxAux wf n q) = true ∧ ∀ r : PosNum, monMaxAux wf n q < r → wf r = false
  | 0, q, _, hq, hhi => by
    rw [monMaxAux_zero]
    rw [shiftl_one_zero] at hhi
    exact ⟨hq, fun r hr ↦ false_of_add_one_false hmono hhi hr⟩
  | n + 1, q, hqne, hq, hhi => by
    rw [monMaxAux_succ_of_ne_one wf n hqne]
    cases hstep : wf (q + (1 : PosNum) <<< n)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact monMaxAux_spec_of_ne_one hmono n q hqne hq hstep
    · simp only [↓reduceIte]
      refine monMaxAux_spec_of_ne_one hmono n (q + (1 : PosNum) <<< n)
        (add_pos_ne_one q _) hstep ?_
      rw [add_assoc, shiftl_one_add_self]
      exact hhi

private lemma monMaxAux_spec_one {wf : PosNum → Bool}
    (hmono : ∀ ⦃p q : PosNum⦄, p < q → wf q = true → wf p = true) :
    ∀ n : ℕ, wf 1 = true → wf ((1 : PosNum) <<< n) = false →
      wf (monMaxAux wf n 1) = true ∧ ∀ r : PosNum, monMaxAux wf n 1 < r → wf r = false
  | 0, h1, hhi => by
    rw [shiftl_one_zero, h1] at hhi
    cases hhi
  | n + 1, h1, hhi => by
    rw [monMaxAux_succ_one]
    cases hstep : wf ((1 : PosNum) <<< n)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact monMaxAux_spec_one hmono n h1 hstep
    · simp only [↓reduceIte]
      cases n with
      | zero =>
        rw [monMaxAux_zero, shiftl_one_zero]
        rw [shiftl_one_succ, shiftl_one_zero, ← bit0_of_bit0] at hhi
        exact ⟨h1, fun r hr ↦ false_of_add_one_false hmono hhi hr⟩
      | succ k =>
        refine monMaxAux_spec_of_ne_one hmono (k + 1) ((1 : PosNum) <<< (k + 1)) ?_ hstep ?_
        · rw [shiftl_one_succ]
          exact fun h ↦ by cases h
        · rw [shiftl_one_add_self]
          exact hhi

/-- Under `wf 1 = true`, `wf ((1 : PosNum) <<< n) = false`, and downward monotonicity of `wf`,
`PaperLib.PosNum.monMax wf n` satisfies `wf (monMax wf n) = true`. -/
theorem monMax_spec {wf : PosNum → Bool} {n : ℕ}
    (h1 : wf 1 = true) (hhi : wf ((1 : PosNum) <<< n) = false)
    (hmono : ∀ ⦃p q : PosNum⦄, p < q → wf q = true → wf p = true) :
    wf (monMax wf n) = true :=
  (monMaxAux_spec_one hmono n h1 hhi).1

/-- Under `wf 1 = true`, `wf ((1 : PosNum) <<< n) = false`, and downward monotonicity of `wf`,
every `q > monMax wf n` satisfies `wf q = false`. -/
theorem lt_monMax_false {wf : PosNum → Bool} {n : ℕ}
    (h1 : wf 1 = true) (hhi : wf ((1 : PosNum) <<< n) = false)
    (hmono : ∀ ⦃p q : PosNum⦄, p < q → wf q = true → wf p = true)
    {q : PosNum} (hq : monMax wf n < q) :
    wf q = false :=
  (monMaxAux_spec_one hmono n h1 hhi).2 q hq

/-- Uniqueness characterization of `PaperLib.PosNum.monMax`: any `p` with `wf p = true` and
`∀ q, p < q → wf q = false` equals `monMax wf n`. -/
theorem eq_monMax_of_spec {wf : PosNum → Bool} {n : ℕ}
    (h1 : wf 1 = true) (hhi : wf ((1 : PosNum) <<< n) = false)
    (hmono : ∀ ⦃p q : PosNum⦄, p < q → wf q = true → wf p = true)
    {p : PosNum} (hp : wf p = true) (hmax : ∀ q : PosNum, p < q → wf q = false) :
    p = monMax wf n := by
  rcases lt_trichotomy p (monMax wf n) with hlt | rfl | hgt
  · have hwf := monMax_spec h1 hhi hmono
    have hfalse := hmax (monMax wf n) hlt
    rw [hwf] at hfalse
    cases hfalse
  · rfl
  · have hfalse := lt_monMax_false h1 hhi hmono hgt
    rw [hp] at hfalse
    cases hfalse

/-- Concrete evaluation witness: `PaperLib.PosNum.monMax (fun q ↦ decide (q ≤ 10)) 4 = 10`. -/
private theorem monMax_le_ten_witness : monMax (fun q ↦ decide (q ≤ 10)) 4 = 10 :=
  rfl

/-- Sharpness witness for `PaperLib.PosNum.lt_monMax_false`: the non-monotone predicate
`wf q := decide (q = 1 ∨ q = 3)` satisfies `wf 1 = true` and `wf ((1 : PosNum) <<< 3) = false`,
yet `monMax wf 3 = 1 < 3` and `wf 3 = true`. -/
private theorem monMax_nonmonotone_sharpness_witness :
    let wf : PosNum → Bool := fun q ↦ decide (q = 1 ∨ q = 3)
    wf 1 = true ∧ wf ((1 : PosNum) <<< 3) = false ∧
      ¬ (∀ ⦃p q : PosNum⦄, p < q → wf q = true → wf p = true) ∧
      monMax wf 3 = 1 ∧ monMax wf 3 < 3 ∧ wf 3 = true := by
  intro wf
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide⟩
  intro hmono
  have h2 : wf 2 = true := hmono (by decide : (2 : PosNum) < 3) (by decide)
  cases h2

end PaperLib.PosNum
