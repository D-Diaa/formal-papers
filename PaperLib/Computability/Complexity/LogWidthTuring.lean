module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import PaperLib.Computability.Complexity.Enumeration

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.WordRAM.OfTuring
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith

/-!
# Logarithmic-Width Turing Simulation and Even-Memory Subroutine Calls

Compiles polynomial-time multi-tape Turing machines computing polynomially bounded natural numbers
or Booleans into randomization-free structured `Cslib.WordRAM.Code .arithmetic` programs running at
logarithmic word width `logWidth K_sub |x|`, and provides the 21-register caller bank `btReg` plus
even-memory subroutine invocation (`callEvenSub`) under standard Lean axioms.

## Main definitions

* `PaperLib.Complexity.btReg` (`btZ` .. `btScr`): 21 caller registers placed above a subroutine
  register prefix `0 .. s - 1`.
* `PaperLib.Complexity.zeroLowRegs`, `PaperLib.Complexity.clearEven`,
  `PaperLib.Complexity.computePow`, `PaperLib.Complexity.computeClearBound`,
  `PaperLib.Complexity.callEvenSub`: register-reset, even-memory-reset, power/bound computation, and
  memory-isolated subroutine call primitives.

## Main results

* `PaperLib.Complexity.bits_eq_cons_of_pos`, `PaperLib.Complexity.bits_length_le_self`,
  `PaperLib.Complexity.length_encList_encNat_le`: binary digit expansion and framed list length
  bounds.
* `PaperLib.Complexity.existsArithCodeLogWidthNat`,
  `PaperLib.Complexity.existsArithCodeLogWidthBool`: logarithmic-width `Code .arithmetic` compilers
  for polynomial-time Turing machines.
* `PaperLib.Complexity.execWithin_callEvenSub`: executes any `Code .arithmetic` subroutine on even
  memory cells, copies its output into a caller register, preserves all odd memory cells and caller
  registers, and restores every even memory cell to `0`.

## References

* S. A. Cook and R. A. Reckhow, *Time bounded random access machines*, Journal of Computer and
  System Sciences **7**(4) (1973), 354–375, `doi:10.1016/S0022-0000(73)80029-7`.
* J. E. Hopcroft, R. Motwani, and J. D. Ullman, *Introduction to Automata Theory, Languages, and
  Computation*, 3rd ed., Addison-Wesley (2006), ISBN `978-0-321-45536-9`.

## Tags

word RAM, Turing simulation, logarithmic word width, subroutine isolation, polynomial time
-/

public section

namespace PaperLib.Complexity

open Cslib
open Cslib.WordRAM
open Turing.MultiTapeTM

/-! ### 1. Binary Digit Expansion and Framed List Length Bounds -/

/-- Binary expansion of a positive natural number `x`: least-significant bit `decide (x % 2 = 1)`
followed by `(x / 2).bits`. -/
theorem bits_eq_cons_of_pos {x : ℕ} (hx : 0 < x) :
    x.bits = decide (x % 2 = 1) :: (x / 2).bits := by
  let b : Bool := decide (x % 2 = 1)
  have hbit : Nat.bit b (x / 2) = x := by
    rw [Nat.bit_val]
    cases hmod : x % 2 with
    | zero => simp [b, hmod]; omega
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; simp [b, hmod]; omega
  have hb_imp : x / 2 = 0 → b = true := by
    intro h0
    have hx1 : x = 1 := by omega
    subst hx1; decide
  conv_lhs => rw [← hbit]
  exact Nat.bits_append_bit (x / 2) b hb_imp

/-- The binary digit list `x.bits` has length at most `x`. -/
theorem bits_length_le_self (x : ℕ) : x.bits.length ≤ x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · rw [bits_eq_cons_of_pos hx, List.length_cons]
      have hdiv := ih (x / 2) (Nat.div_lt_self hx (by decide))
      omega

/-- Framed binary encoding length of a list `u` with entries `≤ d` is at most
`u.length * (2 * d + 1)`. -/
theorem length_encList_encNat_le {u : List ℕ} {d : ℕ} (hu : ∀ x ∈ u, x ≤ d) :
    (encList encNat u).length ≤ u.length * (2 * d + 1) := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    have hx : x ≤ d := hu x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ≤ d := fun y hy ↦ hu y (List.mem_cons_of_mem x hy)
    have hbx : x.bits.length ≤ d := (bits_length_le_self x).trans hx
    have hfx : (frame (encNat x)).length ≤ 2 * d + 1 := by
      rw [length_frame, encNat_apply]
      omega
    calc (encList encNat (x :: xs)).length
        = (frame (encNat x)).length + (encList encNat xs).length := by simp [encList_cons]
      _ ≤ (2 * d + 1) + xs.length * (2 * d + 1) := Nat.add_le_add hfx (ih hxs)
      _ = (x :: xs).length * (2 * d + 1) := by simp [Nat.succ_mul, Nat.add_comm]

/-! ### 2. Logarithmic-Width Structured Arithmetic Turing Compilers -/

private theorem isRandFree_dispatch {k : ℕ} (reg : Fin (OfTuring.regs k))
    {body : ℕ → Code .additive (OfTuring.regs k)} (hb : ∀ j, (body j).IsRandFree) :
    ∀ N, (OfTuring.dispatch reg body N).IsRandFree
  | 0 => trivial
  | j + 1 => ⟨trivial, hb j, isRandFree_dispatch reg hb j⟩

private theorem isRandFree_tapesCode {n : ℕ} {Q : Type} (act : Turing.Action n Bool Q) :
    ∀ L : List (Fin n), (OfTuring.tapesCode act L).IsRandFree
  | [] => trivial
  | i :: L => by
    refine ⟨⟨?_, ?_⟩, isRandFree_tapesCode act L⟩
    · cases (act.workTapes i).1 <;> simp [OfTuring.writeCode, Code.IsRandFree]
    · cases (act.workTapes i).2 <;>
        simp [OfTuring.moveCode, OfTuring.moveLeft, OfTuring.moveRight, Code.IsRandFree]

private theorem isRandFree_actionCode {n m : ℕ} {Q : Type} (e : Q ≃ Fin m)
    (act : Turing.Action n Bool Q) : (OfTuring.actionCode e act).IsRandFree := by
  refine ⟨isRandFree_tapesCode act _, ?_, ?_, trivial⟩
  · cases act.inputTape <;> simp [OfTuring.headCode, Code.IsRandFree]
  · rcases act.output with _ | _ | _ <;> simp [OfTuring.outCode, Code.IsRandFree]

private theorem isRandFree_tapesTree {n : ℕ}
    {next : (Fin n → Option Bool) → Code .additive (OfTuring.regs n)}
    (hn : ∀ s, (next s).IsRandFree) :
    ∀ rem acc, (OfTuring.tapesTree next rem acc).IsRandFree
  | 0, acc => hn acc
  | rem + 1, acc => by
    unfold OfTuring.tapesTree
    split_ifs with h
    · exact ⟨trivial, isRandFree_tapesTree hn rem _,
        isRandFree_tapesTree hn rem _, isRandFree_tapesTree hn rem _⟩
    · trivial

private theorem isRandFree_setupTapes {n : ℕ} :
    ∀ L : List (Fin n), (OfTuring.setupTapes L).IsRandFree
  | [] => trivial
  | _ :: L => ⟨trivial, trivial, isRandFree_setupTapes L⟩

private theorem isRandFree_simCode {n m : ℕ} {Q : Type}
    (δ : Q → Option Bool → (Fin n → Option Bool) → Turing.Action n Bool Q)
    (q₀ : Q) (e : Q ≃ Fin m) : (OfTuring.simCode δ q₀ e).IsRandFree := by
  refine ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    isRandFree_setupTapes _⟩, ?_⟩
  change (OfTuring.stepCode δ e).IsRandFree
  refine isRandFree_dispatch _ (fun j ↦ ?_) m
  split_ifs with hj
  · refine ⟨?_, ?_, trivial, ?_, ?_⟩ <;>
      exact isRandFree_tapesTree (fun _ ↦ isRandFree_actionCode e _) n _
  · trivial

/-- Any polynomial-time computable function `f : γ → ℕ` whose numeric value is polynomially bounded
in `|encΓ x|` is computed by a `rand`-free structured `Code .arithmetic` program at logarithmic word
width `logWidth K_sub |encΓ x|`. -/
theorem existsArithCodeLogWidthNat {γ : Type} {encΓ : γ ↪ List Bool} {f : γ → ℕ}
    (hf_comp : ComputableInPolyTime f encΓ encNat)
    (hf_poly : PolyBounded (fun x ↦ (encΓ x).length) f) :
    ∃ (r : ℕ) (c : Code .arithmetic r) (out : Fin r) (K_sub : ℕ) (T_sub : ℕ → ℕ),
      0 < K_sub ∧ c.IsRandFree ∧ PolynomiallyBounded T_sub ∧
      ∀ x : γ,
        let w_sub := logWidth K_sub (encΓ x).length
        InputFits w_sub ((encΓ x).map Bool.toNat) ∧
        ∃ y, ExecWithin w_sub c (Data.init ((encΓ x).map Bool.toNat)) y
          (T_sub (encΓ x).length) ∧ y.regs out = f x := by
  obtain ⟨t, _, ht, -, K, Q, hfin, tm, htm⟩ := hf_comp
  let _ := Fintype.ofFinite Q
  let M := Fintype.card Q
  let e := Fintype.equivFin Q
  obtain ⟨c_t, d_t, hc_t⟩ := polynomiallyBounded_iff_le.mp ht
  obtain ⟨c_f, d_f, hc_f⟩ := hf_poly.exists_le
  let D : ℕ := 2 * K * c_t + 2 * K + M + 2 * c_f + 6
  let d : ℕ := d_t + d_f + 1
  let K_sub : ℕ := D + d
  let c : Code .arithmetic (OfTuring.regs K) :=
    (OfTuring.simCode tm.tr tm.q₀ e).mapOp Basis.additiveHomArithmetic
  have hc_rf : c.IsRandFree :=
    (Code.isRandFree_mapOp Basis.additiveHomArithmetic _).mpr (isRandFree_simCode _ _ _)
  let T_sub : ℕ → ℕ := fun L ↦ OfTuring.simTime K M (t L)
  have hT_poly : PolynomiallyBounded T_sub := by
    unfold T_sub OfTuring.simTime
    exact (PolynomiallyBounded.const _).add (ht.mul (.const _))
  refine ⟨OfTuring.regs K, c, OfTuring.rVal, K_sub, T_sub, by dsimp [K_sub, D]; omega,
    hc_rf, hT_poly, fun x ↦ ?_⟩
  set L := (encΓ x).length
  set w_sub := logWidth K_sub L
  have hw_ge4 : 4 ≤ w_sub := by
    have h1 : 1 ≤ Nat.log 2 L + 1 := by omega
    have hK : 6 ≤ K_sub := by dsimp [K_sub, D]; omega
    calc 4 ≤ K_sub * 1 := by omega
      _ ≤ K_sub * (Nat.log 2 L + 1) := Nat.mul_le_mul_left _ h1
  have hpow_lt : D * (L + 1) ^ d < 2 ^ w_sub := OfTuring.lt_two_pow_logWidth D d L
  have hP1 : 1 ≤ (L + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have hPL : L + 1 ≤ (L + 1) ^ d :=
    (pow_one (L + 1)).symm.le.trans (Nat.pow_le_pow_right (by omega) (by dsimp [d]; omega))
  have ht_le : t L ≤ c_t * (L + 1) ^ d :=
    (hc_t L).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp [d]; omega)))
  have hf_le : f x ≤ c_f * (L + 1) ^ d :=
    (hc_f x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp [d]; omega)))
  have hsim_lt : OfTuring.simBound K M L (t L) < 2 ^ w_sub := by
    have hsb : OfTuring.simBound K M L (t L) ≤ D * (L + 1) ^ d := by
      unfold OfTuring.simBound; dsimp [D]; nlinarith
    exact lt_of_le_of_lt hsb hpow_lt
  have hfit_in : InputFits w_sub ((encΓ x).map Bool.toNat) := by
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [fits_iff, List.length_map]
      have : L < D * (L + 1) ^ d := by dsimp [D]; nlinarith
      exact lt_trans this hpow_lt
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
      rw [fits_iff]
      have hb := Bool.toNat_le b
      have h2w : 2 ≤ 2 ^ w_sub := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ w_sub := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  refine ⟨hfit_in, ?_⟩
  obtain ⟨hhalt, hout⟩ := (htm x).runFrom_of_le le_rfl
  beta_reduce at hhalt hout
  obtain ⟨t₀, ht₀, hhalts⟩ := Turing.MultiTapeTM.exists_haltsAt hhalt
  have hk_mul : 2 * K ≤ 2 * K * (t L + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hbound : L + 2 * K + M + 2 < 2 ^ w_sub := by unfold OfTuring.simBound at hsim_lt; omega
  have hfit_tapes : ∀ j ≤ t₀, ∀ i,
      Fits w_sub (OfTuring.tapeAddr K L i ((tm.runFrom (tm.initCfg (encΓ x)) j).workTapePos i))
        := by
    intro j hj i
    change t₀ ≤ t L at ht₀
    have habs := abs_le.mp (Turing.MultiTapeTM.abs_workTapePos_runFrom_le (tm := tm) (encΓ x) j i)
    have h1 := OfTuring.tapeAddr_lt (n := L) i
      (z := (tm.runFrom (tm.initCfg (encΓ x)) j).workTapePos i) (d := t L) (by omega)
    rw [fits_iff]
    unfold OfTuring.simBound at hsim_lt
    omega
  have hout_len : (tm.runFrom (tm.initCfg (encΓ x)) (t L)).output.length < w_sub := by
    rw [hout, encNat_apply, Nat.size_eq_bits_len]
    have hfx_pow : 2 * f x < 2 ^ w_sub := by
      have : 2 * f x < D * (L + 1) ^ d := by dsimp [D]; nlinarith
      exact lt_trans this hpow_lt
    have hfx_lt : f x < 2 ^ (w_sub - 1) := by
      have hw1 : 2 ^ w_sub = 2 * 2 ^ (w_sub - 1) := by
        conv_lhs => rw [show w_sub = (w_sub - 1) + 1 by omega, Nat.pow_succ']
      omega
    have hsize : (f x).size ≤ w_sub - 1 := Nat.size_le.mpr hfx_lt
    omega
  have hout_all : ∀ j ≤ t₀, (tm.runFrom (tm.initCfg (encΓ x)) j).output.length < w_sub := by
    intro j hj
    exact lt_of_le_of_lt (OfTuring.length_output_runFrom_mono _ (hj.trans ht₀)) hout_len
  obtain ⟨x₁, hx₁, hsx⟩ := OfTuring.setupCode_spec (e := e) (w := w_sub) tm.q₀ (encΓ x) hbound
  obtain ⟨y, hy₁, hsy⟩ := OfTuring.loop_spec (tm := tm) (δ := tm.tr) (fun _ _ _ ↦ rfl) e
    (fun _ ↦ hhalts.not_halted) hhalts.halted hfit_tapes hbound hout_all t₀ 0 x₁ (by omega) hsx
  have hexec_add : ExecWithin w_sub (OfTuring.simCode tm.tr tm.q₀ e)
      (Data.init ((encΓ x).map Bool.toNat)) y (T_sub L) := by
    refine (hx₁.seq hy₁).mono ?_
    unfold T_sub OfTuring.simTime
    dsimp only [M, L] at *
    have := Nat.mul_le_mul_right (OfTuring.stepCost K (Fintype.card Q) + 2) ht₀
    omega
  refine ⟨y, hexec_add.mapOp Basis.additiveHomArithmetic, ?_⟩
  rw [hsy.val, ← hhalts.runFrom_eq ht₀, hout, encNat_apply, Cslib.BitString.lsbValue_bits]

/-- Any polynomial-time Boolean decider `g : γ → Bool` is simulated by a `rand`-free structured
`Code .arithmetic` program at logarithmic word width `logWidth K_sub |encΓ x|`, returning
`(g x).toNat`. -/
theorem existsArithCodeLogWidthBool {γ : Type} {encΓ : γ ↪ List Bool} {g : γ → Bool}
    (hg_comp : ComputableInPolyTime g encΓ encBool) :
    ∃ (r : ℕ) (c : Code .arithmetic r) (out : Fin r) (K_sub : ℕ) (T_sub : ℕ → ℕ),
      0 < K_sub ∧ c.IsRandFree ∧ PolynomiallyBounded T_sub ∧
      ∀ x : γ,
        let w_sub := logWidth K_sub (encΓ x).length
        InputFits w_sub ((encΓ x).map Bool.toNat) ∧
        ∃ y, ExecWithin w_sub c (Data.init ((encΓ x).map Bool.toNat)) y
          (T_sub (encΓ x).length) ∧ y.regs out = (g x).toNat := by
  have hg_nat : ComputableInPolyTime (fun x ↦ (g x).toNat) encΓ encNat := by
    have htoNat : ComputableInPolyTime Bool.toNat encBool encNat := by
      have h1 : ComputableInPolyTime (fun b : Bool ↦ if b then (1 : ℕ) else 0) encBool encNat :=
        ComputableInPolyTime.ite .id' (.const 1) (.const 0)
      convert h1 using 1
      ext b; cases b <;> rfl
    exact htoNat.comp hg_comp
  have hg_poly : PolyBounded (fun x ↦ (encΓ x).length) (fun x ↦ (g x).toNat) :=
    (PolyBounded.const 1).mono fun x ↦ Bool.toNat_le (g x)
  exact existsArithCodeLogWidthNat hg_nat hg_poly

/-! ### 3. Caller Register Bank and Even-Memory Subroutine Calls -/

/-- Caller register `k : Fin 21` placed above subroutine registers `0 .. s - 1`. -/
@[expose]
def btReg (s : ℕ) (k : Fin 21) : Fin (s + 21) := ⟨s + k.1, by omega⟩

theorem btReg_ne (s : ℕ) {i j : Fin 21} (h : i ≠ j) : btReg s i ≠ btReg s j := by
  intro heq
  exact h (Fin.ext (by have := congrArg Fin.val heq; dsimp [btReg] at this; omega))

/-- Unconditional `Function.update` evaluation across two `btReg` caller registers. -/
@[simp]
theorem update_btReg {α : Type*} (s : ℕ) (f : Fin (s + 21) → α) (i j : Fin 21) (v : α) :
    Function.update f (btReg s i) v (btReg s j) =
      cond (Nat.beq j.1 i.1) v (f (btReg s j)) := by
  by_cases h : j = i
  · subst h; simp [Nat.beq_refl]
  · rw [Function.update_of_ne (btReg_ne s h)]
    cases hb : Nat.beq j.1 i.1
    · rfl
    · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true hb)) h

theorem btReg_ge (s : ℕ) (k : Fin 21) : s ≤ (btReg s k).1 :=
  Nat.le_add_right s k.1

/-- Constant register `0` (`btReg s 0`). -/
abbrev btZ (s : ℕ) := btReg s 0

/-- Constant register `1` (`btReg s 1`). -/
abbrev btOne (s : ℕ) := btReg s 1

/-- Constant register `2` (`btReg s 2`). -/
abbrev btTwo (s : ℕ) := btReg s 2

/-- Saved original input length `L₀` (`btReg s 3`). -/
abbrev btL0 (s : ℕ) := btReg s 3

/-- Vector length `n` (`btReg s 4`). -/
abbrev btN (s : ℕ) := btReg s 4

/-- Domain bound `d` (`btReg s 5`). -/
abbrev btD (s : ℕ) := btReg s 5

/-- Clear bound / inner loop flag (`btReg s 6`). -/
abbrev btFlag1 (s : ℕ) := btReg s 6

/-- Clear bound / outer loop flag (`btReg s 7`). -/
abbrev btFlag2 (s : ℕ) := btReg s 7

/-- Prefix query length (`btReg s 8`). -/
abbrev btQueryLen (s : ℕ) := btReg s 8

/-- Extension subroutine clear bound (`btReg s 9`). -/
abbrev btClearExt (s : ℕ) := btReg s 9

/-- Extension subroutine Boolean answer (`btReg s 10`). -/
abbrev btAns (s : ℕ) := btReg s 10

/-- Current prefix depth `ℓ` (`btReg s 11`). -/
abbrev btLvl (s : ℕ) := btReg s 11

/-- Current candidate value `c` (`btReg s 12`). -/
abbrev btCand (s : ℕ) := btReg s 12

/-- Stepper continuation flag (`btReg s 13`). -/
abbrev btCont (s : ℕ) := btReg s 13

/-- Contiguous output slice base address (`btReg s 14`). -/
abbrev btOutPtr (s : ℕ) := btReg s 14

/-- Contiguous output slice word length (`btReg s 15`). -/
abbrev btOutLen (s : ℕ) := btReg s 15

/-- Loop counter scratch (`btReg s 16`). -/
abbrev btIdx (s : ℕ) := btReg s 16

/-- Write-pointer scratch (`btReg s 17`). -/
abbrev btPtr (s : ℕ) := btReg s 17

/-- Value scratch (`btReg s 18`). -/
abbrev btVal (s : ℕ) := btReg s 18

/-- Remainder/address scratch (`btReg s 19`). -/
abbrev btRem (s : ℕ) := btReg s 19

/-- Address scratch (`btReg s 20`). -/
abbrev btScr (s : ℕ) := btReg s 20

/-- Zero subroutine registers `0 .. k - 1` inside `Fin (s + 21)`. -/
def zeroLowRegs (s : ℕ) : (k : ℕ) → k ≤ s → Code .arithmetic (s + 21)
  | 0, _ => arithSkip (btZ s)
  | k + 1, hk =>
    .seq (zeroLowRegs s k (Nat.le_of_lt hk)) (arithConst ⟨k, by omega⟩ 0)

theorem isRandFree_zeroLowRegs (s : ℕ) :
    ∀ k (hk : k ≤ s), (zeroLowRegs s k hk).IsRandFree
  | 0, _ => trivial
  | k + 1, _ => ⟨isRandFree_zeroLowRegs s k _, trivial⟩

theorem execWithin_zeroLowRegs {s w : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ s) (x : Data (s + 21)),
      ∃ y, ExecWithin w (zeroLowRegs s k hk) x y (k + 1) ∧
        (∀ i : Fin (s + 21), i.1 < k → y.regs i = 0) ∧
        (∀ i : Fin (s + 21), k ≤ i.1 → y.regs i = x.regs i) ∧
        y.mem = x.mem := by
  intro k
  induction k with
  | zero =>
    intro _ x
    exact ⟨x, execWithin_arithSkip (btZ s) x, fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
      fun _ _ ↦ rfl, rfl⟩
  | succ k ih =>
    intro hk x
    obtain ⟨y₁, hy₁, hzero₁, hkeep₁, hmem₁⟩ := ih (Nat.le_of_lt hk) x
    let rk : Fin (s + 21) := ⟨k, by omega⟩
    refine ⟨y₁.set rk 0, hy₁.seq (ExecWithin.const (fits_zero w)), ?_, ?_, hmem₁⟩
    · intro i hi
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h_eq | h_lt
      · have hir : i = rk := Fin.ext h_eq; subst hir; simp
      · have hir : i ≠ rk := fun h ↦ by have := congrArg Fin.val h; dsimp [rk] at this; omega
        simp [Function.update_of_ne hir, hzero₁ i h_lt]
    · intro i hi
      have hir : i ≠ rk := fun h ↦ by have := congrArg Fin.val h; dsimp [rk] at this; omega
      simp [Function.update_of_ne hir, hkeep₁ i (by omega)]

/-- Zero `mem (2 * k)` for `0 ≤ k < regs stopReg` using `btIdx` and `btScr`. -/
def clearEven (s : ℕ) (stopReg : Fin (s + 21)) : Code .arithmetic (s + 21) :=
  .seq (arithConst (btIdx s) 0) <|
  .loop (.lt (btIdx s) stopReg) <|
    .seq (arithAdd (btScr s) (btIdx s) (btIdx s)) <|
    .seq (arithStore (btScr s) (btZ s)) <|
    arithAdd (btIdx s) (btIdx s) (btOne s)

theorem isRandFree_clearEven (s : ℕ) (stopReg : Fin (s + 21)) :
    (clearEven s stopReg).IsRandFree :=
  ⟨trivial, trivial, trivial, trivial⟩

theorem execWithin_clearEven {s w : ℕ} (stopReg : Fin (s + 21))
    (hstop_idx : stopReg ≠ btIdx s) (hstop_scr : stopReg ≠ btScr s)
    {x : Data (s + 21)} (hz : x.regs (btZ s) = 0) (ho : x.regs (btOne s) = 1)
    (hfit : Fits w (2 * x.regs stopReg)) :
    ∃ y, ExecWithin w (clearEven s stopReg) x y (5 * x.regs stopReg + 3) ∧
      (∀ r, r ≠ btIdx s → r ≠ btScr s → y.regs r = x.regs r) ∧
      (∀ k < x.regs stopReg, y.mem (2 * k) = 0) ∧
      (∀ k, x.regs stopReg ≤ k → y.mem (2 * k) = x.mem (2 * k)) ∧
      (∀ k, y.mem (2 * k + 1) = x.mem (2 * k + 1)) := by
  set B := x.regs stopReg
  have hfitB : Fits w B := hfit.of_le (by omega)
  let Inv : Data (s + 21) → Prop := fun y ↦
    y.regs (btIdx s) ≤ B ∧
    (∀ r, r ≠ btIdx s → r ≠ btScr s → y.regs r = x.regs r) ∧
    (∀ k < y.regs (btIdx s), y.mem (2 * k) = 0) ∧
    (∀ k, y.regs (btIdx s) ≤ k → y.mem (2 * k) = x.mem (2 * k)) ∧
    (∀ k, y.mem (2 * k + 1) = x.mem (2 * k + 1))
  let x₀ := x.set (btIdx s) 0
  have hInv0 : Inv x₀ := ⟨by simp [x₀],
    fun r hri _ ↦ by simp [x₀, Function.update_of_ne hri],
    fun _ hk ↦ by simp [x₀] at hk,
    fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  obtain ⟨y, hloop, ⟨_, hy_pres, hy_lo, hy_hi, hy_odd⟩, hncond⟩ :=
    ExecWithin.loop_invariant (cond := .lt (btIdx s) stopReg) Inv
      (fun y ↦ B - y.regs (btIdx s)) (T := 3)
      (fun y ⟨hy_le, hy_pres, hy_lo, hy_hi, hy_odd⟩ hcond ↦ by
        have hy_stop : y.regs stopReg = B := hy_pres stopReg hstop_idx hstop_scr
        have hi_lt : y.regs (btIdx s) < B := by simpa [hy_stop] using hcond
        set i := y.regs (btIdx s)
        have hy_z : y.regs (btZ s) = 0 :=
          (hy_pres (btZ s) (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans hz
        have hy_o : y.regs (btOne s) = 1 :=
          (hy_pres (btOne s) (btReg_ne s (by decide)) (btReg_ne s (by decide))).trans ho
        have hf1 : Fits w (i + i) := hfit.of_le (by omega)
        let u₁ := y.set (btScr s) (i + i)
        let u₂ := u₁.write (u₁.regs (btScr s)) (u₁.regs (btZ s))
        have hu₂_idx : u₂.regs (btIdx s) = i := by
          simp [u₂, u₁, i]
        have hu₂_o : u₂.regs (btOne s) = 1 := by
          simp [u₂, u₁, hy_o]
        have hf2 : Fits w (u₂.regs (btIdx s) + u₂.regs (btOne s)) := by
          rw [hu₂_idx, hu₂_o]; exact hfitB.of_le (by omega)
        let u₃ := u₂.set (btIdx s) (u₂.regs (btIdx s) + u₂.regs (btOne s))
        refine ⟨u₃, (execWithin_arithAdd hf1).seq (ExecWithin.store.seq (execWithin_arithAdd hf2)),
          ⟨by simp [u₃, hu₂_idx, hu₂_o]; omega, ?_, ?_, ?_, ?_⟩,
          by simp [u₃, hu₂_idx, hu₂_o]; omega⟩
        · intro r hri hrs
          simp [u₃, u₂, u₁, Function.update_of_ne hri, Function.update_of_ne hrs, hy_pres r hri hrs]
        · intro k hk
          simp only [u₃, hu₂_idx, hu₂_o, Data.set_regs, Function.update_self] at hk
          have hmem_u₃ : u₃.mem = Function.update y.mem (2 * i) 0 := by
            simp [u₃, u₂, u₁, hy_z, ← two_mul]
          rw [hmem_u₃]
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
          · simp
          · rw [Function.update_of_ne (by omega)]
            exact hy_lo k hlt
        · intro k hk
          simp only [u₃, hu₂_idx, hu₂_o, Data.set_regs, Function.update_self] at hk
          have hmem_u₃ : u₃.mem = Function.update y.mem (2 * i) 0 := by
            simp [u₃, u₂, u₁, hy_z, ← two_mul]
          rw [hmem_u₃, Function.update_of_ne (by omega)]
          exact hy_hi k (by omega)
        · intro k
          have hmem_u₃ : u₃.mem = Function.update y.mem (2 * i) 0 := by
            simp [u₃, u₂, u₁, hy_z, ← two_mul]
          rw [hmem_u₃, Function.update_of_ne (by omega)]
          exact hy_odd k)
      hInv0
  have hy_stop : y.regs stopReg = B := hy_pres stopReg hstop_idx hstop_scr
  have hy_eq : y.regs (btIdx s) = B := by simp [hy_stop] at hncond; omega
  have hx0_idx : x₀.regs (btIdx s) = 0 := by simp [x₀]
  refine ⟨y, ((ExecWithin.const (fits_zero w)).seq hloop).mono (by rw [hx0_idx]; omega),
    hy_pres, fun k hk ↦ hy_lo k (hy_eq ▸ hk), fun k hk ↦ hy_hi k (hy_eq ▸ hk), hy_odd⟩

/-- Compute `acc ← (regs base) ^ k` in `k + 1` instructions. -/
def computePow (s : ℕ) (acc base : Fin (s + 21)) : ℕ → Code .arithmetic (s + 21)
  | 0 => arithConst acc 1
  | k + 1 => .seq (computePow s acc base k) (arithMul acc acc base)

theorem isRandFree_computePow (s : ℕ) (acc base : Fin (s + 21)) :
    ∀ k, (computePow s acc base k).IsRandFree
  | 0 => trivial
  | k + 1 => ⟨isRandFree_computePow s acc base k, trivial⟩

theorem execWithin_computePow {s w : ℕ} (acc base : Fin (s + 21)) (hne : acc ≠ base) :
    ∀ (k : ℕ) {x : Data (s + 21)},
      Fits w ((x.regs base) ^ k) → Fits w 1 →
      ∃ y, ExecWithin w (computePow s acc base k) x y (k + 1) ∧
        y.regs acc = (x.regs base) ^ k ∧
        (∀ r, r ≠ acc → y.regs r = x.regs r) ∧
        y.mem = x.mem
  | 0, x, _, h1 =>
    ⟨x.set acc 1, ExecWithin.const h1, by simp,
      fun r hr ↦ by simp [Function.update_of_ne hr], rfl⟩
  | k + 1, x, hfit, h1 => by
    have hfit_k : Fits w ((x.regs base) ^ k) := by
      rcases Nat.eq_zero_or_pos (x.regs base) with hb0 | hb_pos
      · cases k with
        | zero => exact h1
        | succ k => rw [hb0, zero_pow (by omega)]; exact fits_zero w
      · exact hfit.of_le (Nat.pow_le_pow_right hb_pos (Nat.le_succ k))
    obtain ⟨y₁, hy₁, hacc₁, hpres₁, hmem₁⟩ := execWithin_computePow acc base hne k hfit_k h1
    have hbase₁ : y₁.regs base = x.regs base := hpres₁ base hne.symm
    have hmul_eq : y₁.regs acc * y₁.regs base = (x.regs base) ^ (k + 1) := by
      rw [hacc₁, hbase₁, Nat.pow_succ]
    refine ⟨y₁.set acc (y₁.regs acc * y₁.regs base),
      hy₁.seq (execWithin_arithMul (hmul_eq ▸ hfit)),
      by simp [hmul_eq], fun r hr ↦ by simp [Function.update_of_ne hr, hpres₁ r hr], hmem₁⟩

/-- Compute `dst ← 2 ^ K * (regs lenReg + 1) ^ K` (an upper bound on `2 ^ logWidth K (regs lenReg)`)
using `btVal` as scratch. -/
def computeClearBound (s : ℕ) (dst lenReg : Fin (s + 21)) (K : ℕ) :
    Code .arithmetic (s + 21) :=
  .seq (arithAdd (btVal s) lenReg (btOne s)) <|
  .seq (computePow s dst (btVal s) K) <|
  .seq (arithConst (btVal s) (2 ^ K)) <|
  arithMul dst (btVal s) dst

theorem isRandFree_computeClearBound (s : ℕ) (dst lenReg : Fin (s + 21)) (K : ℕ) :
    (computeClearBound s dst lenReg K).IsRandFree :=
  ⟨trivial, isRandFree_computePow s dst (btVal s) K, trivial, trivial⟩

theorem execWithin_computeClearBound {s w K : ℕ} (hK : 0 < K)
    (dst lenReg : Fin (s + 21)) (hdst_val : dst ≠ btVal s)
    {x : Data (s + 21)} (ho : x.regs (btOne s) = 1)
    (hfit : Fits w (2 ^ K * (x.regs lenReg + 1) ^ K)) :
    ∃ y, ExecWithin w (computeClearBound s dst lenReg K) x y (K + 4) ∧
      y.regs dst = 2 ^ K * (x.regs lenReg + 1) ^ K ∧
      2 ^ logWidth K (x.regs lenReg) ≤ y.regs dst ∧
      (∀ r, r ≠ dst → r ≠ btVal s → y.regs r = x.regs r) ∧
      y.mem = x.mem := by
  set L := x.regs lenReg
  have h1_le_pow : 1 ≤ (L + 1) ^ K := Nat.one_le_pow K (L + 1) (by omega)
  have h2_pos : 0 < 2 ^ K := Nat.two_pow_pos K
  have hL1_le_pow : L + 1 ≤ (L + 1) ^ K :=
    (pow_one (L + 1)).symm.le.trans (Nat.pow_le_pow_right (by omega) hK)
  have hpow_le_prod : (L + 1) ^ K ≤ 2 ^ K * (L + 1) ^ K :=
    Nat.le_mul_of_pos_left _ h2_pos
  have h2K_le_prod : 2 ^ K ≤ 2 ^ K * (L + 1) ^ K :=
    Nat.le_mul_of_pos_right _ h1_le_pow
  have hf_add : Fits w (L + x.regs (btOne s)) := by
    rw [ho]; exact hfit.of_le (hL1_le_pow.trans hpow_le_prod)
  let x₁ := x.set (btVal s) (L + x.regs (btOne s))
  have hx₁_val : x₁.regs (btVal s) = L + 1 := by simp [x₁, ho]
  obtain ⟨x₂, he_pow, hx₂_dst, hx₂_pres, hx₂_mem⟩ :=
    execWithin_computePow dst (btVal s) hdst_val K
      (by rw [hx₁_val]; exact hfit.of_le hpow_le_prod)
      (hfit.of_le (by omega))
  let x₃ := x₂.set (btVal s) (2 ^ K)
  have hx₃_dst : x₃.regs dst = (L + 1) ^ K := by
    simp [x₃, Function.update_of_ne hdst_val, hx₂_dst, hx₁_val]
  have hf_mul : Fits w (x₃.regs (btVal s) * x₃.regs dst) := by
    simp only [x₃, Data.set_regs, Function.update_self, hx₃_dst]; exact hfit
  let x₄ := x₃.set dst (x₃.regs (btVal s) * x₃.regs dst)
  have hx₄_dst : x₄.regs dst = 2 ^ K * (L + 1) ^ K := by simp [x₄, x₃, hx₃_dst]
  refine ⟨x₄, ((execWithin_arithAdd hf_add).seq <| he_pow.seq <|
    (ExecWithin.const (hfit.of_le h2K_le_prod)).seq (execWithin_arithMul hf_mul)).mono (by omega),
    hx₄_dst, hx₄_dst ▸ two_pow_logWidth_le K L, ?_, hx₂_mem⟩
  intro r hrd hrv
  simp [x₄, x₃, x₁, Function.update_of_ne hrd, Function.update_of_ne hrv, hx₂_pres r hrd]

private theorem isRandFree_rename {B : Basis} {r r' : ℕ} (f : Fin r → Fin r') {c : Code B r}
    (hc : c.IsRandFree) : (c.rename f).IsRandFree := by
  induction c with
  | op _ => trivial
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | branch _ _ _ ihp ihn => exact ⟨ihp hc.1, ihn hc.2⟩
  | loop _ _ ih => exact ih hc
  | rand _ _ => exact False.elim hc

/-- Execute a `Code .arithmetic r_sub` subroutine `c_sub` (`r_sub + 1 ≤ s`) on even memory cells,
copy register `out` into `dst`, and clear even memory cells `0 .. 2 * (regs clearReg - 1)`. -/
def callEvenSub (s : ℕ) {r_sub : ℕ} (hs : r_sub + 1 ≤ s)
    (c_sub : Code .arithmetic r_sub) (out : Fin r_sub)
    (dst clearReg : Fin (s + 21)) : Code .arithmetic (s + 21) :=
  have hs' : r_sub + 1 ≤ s + 21 := by omega
  .seq (zeroLowRegs s (r_sub + 1) hs) <|
  .seq ((Code.onEvenMem c_sub).rename (Fin.castLE hs')) <|
  .seq (arithCopy dst ⟨out.1, by omega⟩) <|
  clearEven s clearReg

theorem isRandFree_callEvenSub (s : ℕ) {r_sub : ℕ} (hs : r_sub + 1 ≤ s)
    {c_sub : Code .arithmetic r_sub} (hc : c_sub.IsRandFree)
    (out : Fin r_sub) (dst clearReg : Fin (s + 21)) :
    (callEvenSub s hs c_sub out dst clearReg).IsRandFree :=
  ⟨isRandFree_zeroLowRegs s (r_sub + 1) hs,
    isRandFree_rename _ (Code.isRandFree_onEvenMem hc),
    trivial, isRandFree_clearEven s clearReg⟩

/-- Specification of `callEvenSub`: runs `c_sub` isolated on even memory, stores `y_sub.regs out` in
`dst`, preserves all caller registers and odd memory cells, and restores every even memory cell to
`0`. -/
theorem execWithin_callEvenSub {s r_sub w_sub w T_sub : ℕ} (hs : r_sub + 1 ≤ s)
    {c_sub : Code .arithmetic r_sub} (out : Fin r_sub) (dst clearReg : Fin (s + 21))
    (hdst_hi : s ≤ dst.1) (hclr_hi : s ≤ clearReg.1)
    (hclr_dst : clearReg ≠ dst) (hclr_idx : clearReg ≠ btIdx s) (hclr_scr : clearReg ≠ btScr s)
    (hdst_z : dst ≠ btZ s) (hdst_one : dst ≠ btOne s)
    (hdst_idx : dst ≠ btIdx s) (hdst_scr : dst ≠ btScr s)
    {subIn : List ℕ} {x : Data (s + 21)} {y_sub : Data r_sub}
    (hz : x.regs (btZ s) = 0) (ho : x.regs (btOne s) = 1)
    (heven_in : ∀ k, x.mem (2 * k) = (Data.init subIn : Data r_sub).mem k)
    (hfit_in : InputFits w_sub subIn)
    (hsub : ExecWithin w_sub c_sub (Data.init subIn) y_sub T_sub)
    (hw : w_sub + 1 ≤ w)
    (hclr_ge : 2 ^ w_sub ≤ x.regs clearReg)
    (hfit_clr : Fits w (2 * x.regs clearReg)) :
    ∃ y, ExecWithin w (callEvenSub s hs c_sub out dst clearReg) x y
      (2 * T_sub + 5 * x.regs clearReg + r_sub + 6) ∧
      y.regs dst = y_sub.regs out ∧
      (∀ r : Fin (s + 21), s ≤ r.1 → r ≠ dst → r ≠ btIdx s → r ≠ btScr s →
        y.regs r = x.regs r) ∧
      (∀ k, y.mem (2 * k) = 0) ∧
      (∀ k, y.mem (2 * k + 1) = x.mem (2 * k + 1)) := by
  let _ := hdst_hi
  have hs' : r_sub + 1 ≤ s + 21 := by omega
  let f : Fin (r_sub + 1) → Fin (s + 21) := Fin.castLE hs'
  have hf : Function.Injective f := Fin.castLE_injective hs'
  obtain ⟨x₁, he₁, hzero₁, hkeep₁, hmem₁⟩ := execWithin_zeroLowRegs (w := w) (r_sub + 1) hs x
  have hview : evenView (x₁.comap f) = Data.init subIn := by
    ext i
    · simp only [evenView_regs, Data.comap_regs, Data.init_regs]
      exact hzero₁ (f i.castSucc) (by simp [f])
    · simp only [evenView_mem, Data.comap_mem, hmem₁, heven_in]
  obtain ⟨u', he_even, hv_u', hodd_u', hhi_u'⟩ :=
    ExecWithin.onEvenMem hw (hview ▸ hsub) (hview ▸ Data.Bounded.init hfit_in)
  let x₂ := u'.extend f x₁
  have he₂ : ExecWithin w ((Code.onEvenMem c_sub).rename f) x₁ x₂ (2 * T_sub) :=
    he_even.rename hf
  have hout_idx : (⟨out.1, by omega⟩ : Fin (s + 21)) = f out.castSucc := Fin.ext rfl
  have hx₂_out : x₂.regs ⟨out.1, by omega⟩ = y_sub.regs out := by
    rw [hout_idx]
    have h1 : (x₂.comap f).regs out.castSucc = u'.regs out.castSucc :=
      congrFun (congrArg Data.regs (Data.comap_extend hf u' x₁)) out.castSucc
    have h2 : u'.regs out.castSucc = y_sub.regs out := by
      simpa only [evenView_regs] using congrFun (congrArg Data.regs hv_u') out
    exact h1.trans h2
  have hx₂_caller : ∀ r : Fin (s + 21), s ≤ r.1 → x₂.regs r = x.regs r := by
    intro r hr
    have hnot : ¬∃ j : Fin (r_sub + 1), f j = r := by
      rintro ⟨j, rfl⟩; simp [f] at hr; omega
    simp only [x₂, Data.extend, Function.extend_apply' _ _ _ hnot]
    exact hkeep₁ r (by omega)
  let x₃ := x₂.set dst (x₂.regs ⟨out.1, by omega⟩)
  have hx₃_z : x₃.regs (btZ s) = 0 := by
    simp [x₃, Function.update_of_ne hdst_z.symm, hx₂_caller (btZ s) (btReg_ge s 0), hz]
  have hx₃_o : x₃.regs (btOne s) = 1 := by
    simp [x₃, Function.update_of_ne hdst_one.symm, hx₂_caller (btOne s) (btReg_ge s 1), ho]
  have hx₃_clr : x₃.regs clearReg = x.regs clearReg := by
    simp [x₃, Function.update_of_ne hclr_dst, hx₂_caller clearReg hclr_hi]
  obtain ⟨y, he₄, hy_pres, hy_lo, hy_hi, hy_odd⟩ :=
    execWithin_clearEven clearReg hclr_idx hclr_scr hx₃_z hx₃_o (by rw [hx₃_clr]; exact hfit_clr)
  refine ⟨y, (he₁.seq <| he₂.seq <| ExecWithin.copy.seq he₄).mono (by rw [hx₃_clr]; omega),
    ?_, ?_, ?_, ?_⟩
  · rw [hy_pres dst hdst_idx hdst_scr]
    simp [x₃, hx₂_out]
  · intro r hr hne_d hne_i hne_s
    rw [hy_pres r hne_i hne_s]
    simp [x₃, Function.update_of_ne hne_d, hx₂_caller r hr]
  · intro k
    by_cases hk : k < x.regs clearReg
    · exact hy_lo k (by rwa [hx₃_clr])
    · rw [hy_hi k (by rw [hx₃_clr]; omega)]
      simp only [x₃, Data.set_mem, x₂, Data.extend]
      rw [hhi_u' k (by omega)]
      simp only [Data.comap_mem, hmem₁, heven_in]
      have hlen_lt : subIn.length < 2 ^ w_sub := by simpa [fits_iff] using hfit_in.1
      have hk_pos : 0 < k := lt_of_lt_of_le (Nat.two_pow_pos w_sub) (by omega)
      rw [show k = (k - 1) + 1 by omega, Data.init_mem_succ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega)]
      rfl
  · intro k
    rw [hy_odd k]
    simp only [x₃, Data.set_mem, x₂, Data.extend]
    rw [hodd_u' k, Data.comap_mem, hmem₁]

-- Private non-vacuity check: `bits_length_le_self` holds strictly on `6` (`[false, true, true]`).
private example : (6 : ℕ).bits.length < 6 := by decide

end PaperLib.Complexity
