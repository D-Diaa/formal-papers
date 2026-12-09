module

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Primitives.Garbling.FreeXOR
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Tactic.NormNum

/-!
# WRK '17 Authenticated Garbling (Wang–Ranellucci–Katz, CCS '17)

Formalizes Wang–Ranellucci–Katz (CCS 2017) constant-round maliciously secure two-party
computation based on 2-party IT-MAC authenticated bits, authenticated AND triples, and
Free-XOR authenticated garbled circuits, purely over `Mathlib`, `Cslib`, and `CslibFrontier`:

1. **Characteristic-2 Field & Free-XOR Labels**: over any characteristic-2 ring/field
   `[CharP F 2]` (e.g. `GaloisField 2 κ`), `x + x = 0`, and `wrkLabel L0 ΔA b = L0 + if b then
   ΔA else 0` agrees with `Cslib.Crypto.Garbling.FreeXOR.label` (`wrkLabel_eq_freeXOR_label`).
2. **2-Party IT-MAC Authenticated Bits (`AuthBit F`)** (TinyOT / WRK '17):
   Garbler `A` holds `(rA, macA, keyA)` and Evaluator `B` holds `(rB, macB, keyB)` with
   `AuthBit.Valid ΔA ΔB := macA = keyB + (if rA then ΔB else 0) ∧ macB = keyA + (if rB then ΔA
   else 0)`: XOR homomorphism (`AuthBit.xor_valid`), scaling (`AuthBit.scale_valid`),
   public-constant XOR (`AuthBit.xorConst_valid`), and exact opening unforgeability
   `1 / Fintype.card F` (`authBit_open_forge_prob_eq`, `authBit_openB_forge_prob_eq`).
3. **WRK '17 Circuits, Authenticated AND Triples & Free-XOR Garbled Table (WRK '17 Fig. 5–6)**:
   ordered XOR/AND circuits `WRKCircuit nIn nGates`, preprocessing `WRKPreproc`, honest
   builder `WRKPreproc.mkHonest`, per-row bit `s_{α,β}` and garbled row
   `(sA, macA, L_{w,0} + (if sA then ΔA else 0) + keyA)`, single-gate (`wrkGate_honest_eval`)
   and full-circuit (`wrkEval_correct`) correctness.
4. **Active Malicious-Garbler Soundness Independent of Circuit Size
   (`wrkEval_maliciousGarbler_sound_le`)**: for ANY malicious garbled circuit `G` and input
   labels committed independently of uniform `ΔB : F`, at the first discrepancy (input opening,
   first flipped AND gate `sA' ≠ sA`, or output opening), IT-MAC verification uniquely pins
   `ΔB = macA' + macA`, yielding `Pr_{ΔB}[∃ y, wrkEval ... = some y ∧ y ≠ C.eval x] ≤ 1 / |F|`.
5. **Non-Vacuity & Tightness Witness (`witness_wrk17_gf16`)**: concrete `F = GaloisField 2 4`
   (`|F| = 16`, `CharP F 2`) and 1-AND + 1-XOR circuit `(x₀ ∧ x₁) ⊕ x₂`, verifying
   `wrkEval_correct` on all inputs, `≤ 1 / 16` soundness, exact `1 / 16` IT-MAC opening forgery,
   and an explicit forged circuit achieving exact probability `= 1 / 16`.

## References
* X. Wang, S. Ranellucci, and J. Katz, *Authenticated Garbling and Efficient Maliciously Secure
  Two-Party Computation*, ACM CCS 2017, pp. 21–37, doi:10.1145/3133956.3134053.
* J. B. Nielsen, P. S. Nordholt, C. Orlandi, and S. S. Burra, *A New Approach to Practical
  Active-Secure Two-Party Computation*, CRYPTO 2012, LNCS 7417, pp. 681–700,
  doi:10.1007/978-3-642-32009-5_40.
* V. Kolesnikov and T. Schneider, *Improved Garbled Circuit: Free XOR Gates and Applications*,
  ICALP 2008, LNCS 5126, pp. 486–498, doi:10.1007/978-3-540-70583-3_40.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.MultipartyComputation

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ## Section 1: Characteristic-2 Arithmetic and Free-XOR Wire Labels -/

private theorem wrk_if_pos {p : Prop} [Decidable p] {α : Type*} (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

private theorem wrk_if_neg {p : Prop} [Decidable p] {α : Type*} (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by simp [h]

private theorem wrk_bool_xor_cancel_right (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by
  cases a <;> cases b <;> rfl

private theorem wrk_bool_xor_cancel_left (a b : Bool) : Bool.xor a (Bool.xor a b) = b := by
  cases a <;> cases b <;> rfl

private theorem wrk_bool_xor_four (a b c d : Bool) :
    Bool.xor (Bool.xor a c) (Bool.xor b d) = Bool.xor (Bool.xor a b) (Bool.xor c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem wrk_bool_not_xor_left (a b : Bool) : Bool.xor (!a) b = !(Bool.xor a b) := by
  cases a <;> cases b <;> rfl

/-- In a ring of characteristic `2`, every element is self-canceling under addition. -/
theorem wrk_add_self {F : Type*} [Ring F] [CharP F 2] (a : F) : a + a = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  rw [← two_mul, h2, zero_mul]

/-- Right self-cancellation in characteristic `2`: `(a + b) + b = a`. -/
theorem wrk_add_add_cancel_right {F : Type*} [Ring F] [CharP F 2] (a b : F) : a + b + b = a := by
  rw [add_assoc, wrk_add_self, add_zero]

/-- Left self-cancellation in characteristic `2`: `a + (a + b) = b`. -/
theorem wrk_add_add_cancel_left {F : Type*} [Ring F] [CharP F 2] (a b : F) : a + (a + b) = b := by
  rw [← add_assoc, wrk_add_self, zero_add]

/-- Rearrangement equivalence in characteristic `2`: `a = b + c ↔ a + b = c`. -/
theorem wrk_eq_add_iff {F : Type*} [Ring F] [CharP F 2] (a b c : F) : a = b + c ↔ a + b = c :=
  ⟨fun h => by rw [h, add_comm b c, wrk_add_add_cancel_right],
   fun h => by rw [← h, add_comm a b, wrk_add_add_cancel_left]⟩

/-- Boolean XOR acts linearly on `if b then Δ else 0` in characteristic `2`. -/
theorem wrk_ite_xor {F : Type*} [Ring F] [CharP F 2] (a b : Bool) (Δ : F) :
    (if Bool.xor a b then Δ else 0) = (if a then Δ else 0) + (if b then Δ else 0) := by
  cases a <;> cases b <;> simp [wrk_add_self]

/-- Adding `if a then Δ else 0` and `if b then Δ else 0` for distinct bits yields `Δ`. -/
theorem wrk_ite_add_ite_of_ne {F : Type*} [AddMonoid F] {a b : Bool} (h : a ≠ b) (Δ : F) :
    (if a then Δ else 0) + (if b then Δ else 0) = Δ := by
  cases a <;> cases b <;> simp_all

/-- Free-XOR wire label in WRK '17: zero-label `L0` shifted by `ΔA` when `b = true`. -/
@[expose] def wrkLabel {F : Type*} [Add F] [Zero F] (L0 ΔA : F) (b : Bool) : F :=
  L0 + if b then ΔA else 0

/-- `wrkLabel` agrees with `Cslib.Crypto.Garbling.FreeXOR.label`. -/
theorem wrkLabel_eq_freeXOR_label {F : Type} [AddCommGroup F] (L0 ΔA : F) (z0 b : Bool) :
    Cslib.Crypto.Garbling.FreeXOR.label ΔA (L0, z0) b = (wrkLabel L0 ΔA b, Bool.xor z0 b) := by
  cases b <;> cases z0 <;>
    simp [Cslib.Crypto.Garbling.FreeXOR.label, wrkLabel, Cslib.Crypto.Garbling.bitOffset] <;>
    rfl

/-- Free-XOR label additivity. -/
theorem wrkLabel_add {F : Type*} [Ring F] [CharP F 2] (L0u L0v ΔA : F) (bu bv : Bool) :
    wrkLabel L0u ΔA bu + wrkLabel L0v ΔA bv = wrkLabel (L0u + L0v) ΔA (Bool.xor bu bv) := by
  simp only [wrkLabel, wrk_ite_xor]; rw [add_add_add_comm]

/-! ## Section 2: 2-Party IT-MAC Authenticated Bits (`AuthBit F`) -/

/-- A 2-party information-theoretic MAC (IT-MAC) authenticated bit over `F`
(TinyOT, CRYPTO '12; WRK '17, CCS '17). Garbler `A` holds `(rA, macA, keyA)` and Evaluator `B`
holds `(rB, macB, keyB)`, sharing `Bool.xor rA rB`. -/
@[ext] structure AuthBit (F : Type*) where
  /-- Garbler `A`'s Boolean share. -/
  rA : Bool
  /-- Garbler `A`'s IT-MAC authenticating `rA` under `B`'s key `keyB` and global key `ΔB`. -/
  macA : F
  /-- Garbler `A`'s local key verifying `B`'s share `rB`. -/
  keyA : F
  /-- Evaluator `B`'s Boolean share. -/
  rB : Bool
  /-- Evaluator `B`'s IT-MAC authenticating `rB` under `A`'s key `keyA` and global key `ΔA`. -/
  macB : F
  /-- Evaluator `B`'s local key verifying `A`'s share `rA`. -/
  keyB : F

namespace AuthBit

/-- The secret bit `rA ⊕ rB` shared by an authenticated bit. -/
@[expose] def secret {F : Type*} (a : AuthBit F) : Bool := Bool.xor a.rA a.rB

/-- IT-MAC validity invariant for global MAC keys `(ΔA, ΔB)`:
`macA = keyB + (if rA then ΔB else 0)` and `macB = keyA + (if rB then ΔA else 0)`. -/
@[expose] def Valid {F : Type*} [Add F] [Zero F] (ΔA ΔB : F) (a : AuthBit F) : Prop :=
  a.macA = a.keyB + (if a.rA then ΔB else 0) ∧ a.macB = a.keyA + (if a.rB then ΔA else 0)

/-- The zero authenticated bit sharing `false`. -/
@[expose] def zero {F : Type*} [Zero F] : AuthBit F := ⟨false, 0, 0, false, 0, 0⟩

/-- Local XOR of two authenticated bits (zero communication). -/
@[expose] def xor {F : Type*} [Add F] (a b : AuthBit F) : AuthBit F :=
  ⟨Bool.xor a.rA b.rA, a.macA + b.macA, a.keyA + b.keyA,
   Bool.xor a.rB b.rB, a.macB + b.macB, a.keyB + b.keyB⟩

/-- Local scaling of an authenticated bit by a public Boolean scalar `c`. -/
@[expose] def scale {F : Type*} [Zero F] (c : Bool) (a : AuthBit F) : AuthBit F :=
  if c then a else AuthBit.zero

/-- Locally XOR a public constant `c : Bool` into an authenticated bit. -/
@[expose] def xorConst {F : Type*} [Add F] [Zero F] (ΔB : F) (c : Bool) (a : AuthBit F) :
    AuthBit F :=
  ⟨Bool.xor a.rA c, a.macA, a.keyA, a.rB, a.macB, a.keyB + if c then ΔB else 0⟩

/-- Construct a valid authenticated bit from `(rA, rB, macA, keyA)` and `(ΔA, ΔB)`. -/
@[expose] def mkValid {F : Type*} [Add F] [Zero F]
    (ΔA ΔB : F) (rA rB : Bool) (macA keyA : F) : AuthBit F :=
  ⟨rA, macA, keyA, rB, keyA + if rB then ΔA else 0, macA + if rA then ΔB else 0⟩

/-- Re-parameterize Evaluator `B`'s local key `keyB` for global key `ΔB`, keeping Garbler `A`'s
view `(rA, macA, keyA)` and `B`'s `(rB, macB)` fixed. -/
@[expose] def rekeyB {F : Type*} [Add F] [Zero F] (a : AuthBit F) (ΔB : F) : AuthBit F :=
  ⟨a.rA, a.macA, a.keyA, a.rB, a.macB, a.macA + if a.rA then ΔB else 0⟩

@[simp] theorem secret_zero {F : Type*} [Zero F] : (AuthBit.zero (F := F)).secret = false := rfl

theorem secret_xor {F : Type*} [Add F] (a b : AuthBit F) :
    (a.xor b).secret = Bool.xor a.secret b.secret :=
  (wrk_bool_xor_four a.rA b.rA a.rB b.rB).symm

theorem secret_scale {F : Type*} [Zero F] (c : Bool) (a : AuthBit F) :
    (a.scale c).secret = (c && a.secret) := by cases c <;> simp [scale]

theorem secret_xorConst {F : Type*} [Add F] [Zero F] (ΔB : F) (c : Bool) (a : AuthBit F) :
    (a.xorConst ΔB c).secret = Bool.xor a.secret c := by
  simp only [secret, xorConst]; cases a.rA <;> cases a.rB <;> cases c <;> rfl

@[simp] theorem secret_rekeyB {F : Type*} [Add F] [Zero F] (a : AuthBit F) (ΔB : F) :
    (a.rekeyB ΔB).secret = a.secret := rfl

theorem zero_valid {F : Type*} [AddMonoid F] (ΔA ΔB : F) :
    (AuthBit.zero (F := F)).Valid ΔA ΔB := by simp [Valid, zero]

/-- **IT-MAC XOR homomorphism**: XOR of two valid authenticated bits preserves `Valid ΔA ΔB`. -/
theorem xor_valid {F : Type*} [Ring F] [CharP F 2] {ΔA ΔB : F} {a b : AuthBit F}
    (ha : a.Valid ΔA ΔB) (hb : b.Valid ΔA ΔB) :
    (a.xor b).Valid ΔA ΔB := by
  refine ⟨?_, ?_⟩
  · change a.macA + b.macA = (a.keyB + b.keyB) + if Bool.xor a.rA b.rA then ΔB else 0
    rw [wrk_ite_xor, ha.1, hb.1, add_add_add_comm]
  · change a.macB + b.macB = (a.keyA + b.keyA) + if Bool.xor a.rB b.rB then ΔA else 0
    rw [wrk_ite_xor, ha.2, hb.2, add_add_add_comm]

/-- Scaling by a public Boolean preserves `Valid ΔA ΔB`. -/
theorem scale_valid {F : Type*} [AddMonoid F] {ΔA ΔB : F} {a : AuthBit F}
    (c : Bool) (ha : a.Valid ΔA ΔB) : (a.scale c).Valid ΔA ΔB := by
  cases c
  · simpa [scale] using zero_valid ΔA ΔB
  · simpa [scale] using ha

/-- XORing a public constant `c` preserves `Valid ΔA ΔB` in characteristic `2`. -/
theorem xorConst_valid {F : Type*} [Ring F] [CharP F 2] {ΔA ΔB : F} {a : AuthBit F}
    (c : Bool) (ha : a.Valid ΔA ΔB) : (a.xorConst ΔB c).Valid ΔA ΔB := by
  refine ⟨?_, ha.2⟩
  change a.macA = (a.keyB + if c then ΔB else 0) + if Bool.xor a.rA c then ΔB else 0
  rw [wrk_ite_xor, ← add_assoc, add_right_comm a.keyB (if c then ΔB else 0),
    wrk_add_add_cancel_right]
  exact ha.1

/-- `mkValid` always produces a valid authenticated bit. -/
theorem mkValid_valid {F : Type*} [Ring F] [CharP F 2]
    (ΔA ΔB : F) (rA rB : Bool) (macA keyA : F) :
    (mkValid ΔA ΔB rA rB macA keyA).Valid ΔA ΔB :=
  ⟨(wrk_add_add_cancel_right macA _).symm, rfl⟩

/-- Any valid authenticated bit equals its own `rekeyB` at the same `ΔB`. -/
theorem rekeyB_self {F : Type*} [Ring F] [CharP F 2] {ΔA ΔB : F} {a : AuthBit F}
    (ha : a.Valid ΔA ΔB) : a.rekeyB ΔB = a := by
  ext <;> simp only [rekeyB]; rw [ha.1, wrk_add_add_cancel_right]

/-- Re-keying a valid authenticated bit to `ΔB'` preserves validity for `(ΔA, ΔB')`. -/
theorem rekeyB_valid {F : Type*} [Ring F] [CharP F 2] {ΔA ΔB : F} {a : AuthBit F}
    (ha : a.Valid ΔA ΔB) (ΔB' : F) : (a.rekeyB ΔB').Valid ΔA ΔB' :=
  ⟨(wrk_add_add_cancel_right a.macA _).symm, ha.2⟩

theorem rekeyB_xor {F : Type*} [Ring F] [CharP F 2] (a b : AuthBit F) (ΔB : F) :
    (a.xor b).rekeyB ΔB = (a.rekeyB ΔB).xor (b.rekeyB ΔB) := by
  refine AuthBit.ext rfl rfl rfl rfl rfl ?_
  change (a.macA + b.macA) + (if Bool.xor a.rA b.rA then ΔB else 0) =
    (a.macA + if a.rA then ΔB else 0) + (b.macA + if b.rA then ΔB else 0)
  rw [wrk_ite_xor, add_add_add_comm]

theorem rekeyB_scale {F : Type*} [AddMonoid F] (c : Bool) (a : AuthBit F) (ΔB : F) :
    (a.scale c).rekeyB ΔB = (a.rekeyB ΔB).scale c := by
  cases c
  · ext <;> simp [scale, rekeyB, zero]
  · rfl

theorem rekeyB_xorConst {F : Type*} [Ring F] [CharP F 2]
    (ΔB₀ ΔB : F) (c : Bool) (a : AuthBit F) :
    (a.xorConst ΔB₀ c).rekeyB ΔB = (a.rekeyB ΔB).xorConst ΔB c := by
  refine AuthBit.ext rfl rfl rfl rfl rfl ?_
  change a.macA + (if Bool.xor a.rA c then ΔB else 0) =
    (a.macA + if a.rA then ΔB else 0) + if c then ΔB else 0
  rw [wrk_ite_xor, add_assoc]

end AuthBit

/-- Algebraic pinning lemma: whenever `macA = keyB + (if rA then ΔB else 0)` in `CharP F 2`
and `rA' ≠ rA`, the forged check `macA' = keyB + (if rA' then ΔB else 0)` holds iff
`ΔB = macA' + macA`. -/
theorem authBit_open_forge_iff {F : Type*} [Ring F] [CharP F 2]
    {rA : Bool} {macA keyB ΔB : F} (hvalid : macA = keyB + (if rA then ΔB else 0))
    {rA' : Bool} {macA' : F} (hflip : rA' ≠ rA) :
    macA' = keyB + (if rA' then ΔB else 0) ↔ ΔB = macA' + macA := by
  have hkeyB : keyB = macA + (if rA then ΔB else 0) := by rw [hvalid, wrk_add_add_cancel_right]
  rw [hkeyB, add_assoc, wrk_ite_add_ite_of_ne hflip.symm ΔB, wrk_eq_add_iff, eq_comm]

/-- **IT-MAC opening unforgeability (Garbler `A` to Evaluator `B`)**: for any forged opening
`(rA', macA')` with `rA' ≠ rA` chosen independently of uniform `ΔB : F`, verification passes
with exact probability `1 / Fintype.card F` (`= 2^{-κ}` for `GaloisField 2 κ`). -/
theorem authBit_open_forge_prob_eq {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (rA : Bool) (macA : F) (keyB : F → F)
    (hvalid : ∀ ΔB : F, macA = keyB ΔB + (if rA then ΔB else 0))
    (rA' : Bool) (macA' : F) (hflip : rA' ≠ rA) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {ΔB : F | macA' = keyB ΔB + (if rA' then ΔB else 0)} =
      1 / (Fintype.card F : ℝ≥0∞) := by
  have hset : {ΔB : F | macA' = keyB ΔB + (if rA' then ΔB else 0)} = {macA' + macA} := by
    ext ΔB; exact authBit_open_forge_iff (hvalid ΔB) hflip
  rw [hset, _root_.PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, one_div]

/-- Symmetric IT-MAC opening unforgeability (Evaluator `B` to Garbler `A`). -/
theorem authBit_openB_forge_prob_eq {F : Type*} [Field F] [Fintype F] [CharP F 2]
    (rB : Bool) (macB : F) (keyA : F → F)
    (hvalid : ∀ ΔA : F, macB = keyA ΔA + (if rB then ΔA else 0))
    (rB' : Bool) (macB' : F) (hflip : rB' ≠ rB) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {ΔA : F | macB' = keyA ΔA + (if rB' then ΔA else 0)} =
      1 / (Fintype.card F : ℝ≥0∞) :=
  authBit_open_forge_prob_eq rB macB keyA hvalid rB' macB' hflip

/-! ## Section 3: Ordered XOR/AND Circuits (`WRKCircuit nIn nGates`) -/

/-- Binary gate operations supported by WRK '17 authenticated garbling. -/
inductive WRKGateOp where
  /-- Free-XOR gate. -/
  | xor
  /-- Authenticated AND gate. -/
  | and
deriving DecidableEq, Repr

/-- Boolean semantics of a `WRKGateOp`. -/
@[expose] def WRKGateOp.eval : WRKGateOp → Bool → Bool → Bool
  | .xor, a, b => Bool.xor a b
  | .and, a, b => a && b

/-- A topologically ordered binary gate at index `g` with input wires strictly `< nIn + g`. -/
structure WRKGate (nIn g : ℕ) where
  /-- Gate operation (`xor` or `and`). -/
  op : WRKGateOp
  /-- Left input wire index (`< nIn + g`). -/
  lhs : Fin (nIn + g)
  /-- Right input wire index (`< nIn + g`). -/
  rhs : Fin (nIn + g)
deriving DecidableEq

/-- A topologically ordered Boolean circuit with `nIn` inputs and `nGates` XOR/AND gates. -/
structure WRKCircuit (nIn nGates : ℕ) where
  /-- Ordered sequence of binary XOR and AND gates. -/
  gates : (g : Fin nGates) → WRKGate nIn g.1
  /-- Output wire of the circuit. -/
  output : Fin (nIn + nGates)

/-- Embed input index `i : Fin nIn` into `Fin (nIn + nGates)`. -/
@[expose] def wrkInWire {nIn nGates : ℕ} (i : Fin nIn) : Fin (nIn + nGates) :=
  Fin.castAdd nGates i

/-- Embed gate index `g : Fin nGates` as its output wire `nIn + g`. -/
@[expose] def wrkGateWire {nIn nGates : ℕ} (g : Fin nGates) : Fin (nIn + nGates) :=
  Fin.natAdd nIn g

/-- Embed a gate input wire `w : Fin (nIn + g.1)` into `Fin (nIn + nGates)`. -/
@[expose] def wrkGateInputWire {nIn nGates : ℕ} {g : Fin nGates} (w : Fin (nIn + g.1)) :
    Fin (nIn + nGates) :=
  Fin.castLE (Nat.add_le_add_left (Nat.le_of_lt g.2) nIn) w

/-- Extend a wire assignment on the first `n` wires with value `v` on wire `n`. -/
@[expose] def wrkExtend {α : Type*} {n : ℕ} (f : Fin n → α) (v : α) : Fin (n + 1) → α :=
  fun w => if h : w.1 < n then f ⟨w.1, h⟩ else v

@[simp] theorem wrkExtend_lt {α : Type*} {n : ℕ} (f : Fin n → α) (v : α)
    (w : Fin (n + 1)) (hw : w.1 < n) : wrkExtend f v w = f ⟨w.1, hw⟩ := dite_eq_left hw

theorem wrkExtend_of_not_lt {α : Type*} {n : ℕ} (f : Fin n → α) (v : α)
    (w : Fin (n + 1)) (hw : ¬ w.1 < n) : wrkExtend f v w = v := dite_eq_right hw

@[simp] theorem wrkExtend_last {α : Type*} {n : ℕ} (f : Fin n → α) (v : α) :
    wrkExtend f v ⟨n, Nat.lt_succ_self n⟩ = v := dite_eq_right (lt_irrefl n)

/-- Build a wire assignment on the first `nIn + m` wires (`m ≤ nGates`). -/
@[expose] def wrkFoldWires {α : Type*} {nIn nGates : ℕ}
    (init : Fin nIn → α) (step : (g : Fin nGates) → (Fin (nIn + g.1) → α) → α) :
    (m : ℕ) → m ≤ nGates → Fin (nIn + m) → α
  | 0, _ => init
  | m + 1, hm =>
    let prev := wrkFoldWires init step m (Nat.le_of_succ_le hm)
    wrkExtend prev (step ⟨m, hm⟩ prev)

/-- Prefix stability of `wrkFoldWires`: later gates never overwrite earlier wires. -/
theorem wrkFoldWires_le {α : Type*} {nIn nGates : ℕ}
    (init : Fin nIn → α) (step : (g : Fin nGates) → (Fin (nIn + g.1) → α) → α)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (hm₂ : m₂ ≤ nGates) (w : Fin (nIn + m₁)) :
    wrkFoldWires init step m₂ hm₂ (Fin.castLE (Nat.add_le_add_left h nIn) w) =
      wrkFoldWires init step m₁ (Nat.le_trans h hm₂) w := by
  induction m₂ with
  | zero => obtain rfl : m₁ = 0 := Nat.eq_zero_of_le_zero h; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rfl
    · have hk : m₁ ≤ k := Nat.le_of_lt_succ hlt
      have hw : (Fin.castLE (Nat.add_le_add_left h nIn) w).1 < nIn + k :=
        Nat.lt_of_lt_of_le w.2 (Nat.add_le_add_left hk nIn)
      simp only [wrkFoldWires, wrkExtend_lt _ _ _ hw]
      exact ih hk (Nat.le_of_succ_le hm₂)

theorem wrkFoldWires_inWire {α : Type*} {nIn nGates : ℕ}
    (init : Fin nIn → α) (step : (g : Fin nGates) → (Fin (nIn + g.1) → α) → α) (i : Fin nIn) :
    wrkFoldWires init step nGates le_rfl (wrkInWire i) = init i :=
  wrkFoldWires_le init step (Nat.zero_le nGates) le_rfl i

theorem wrkFoldWires_gateWire {α : Type*} {nIn nGates : ℕ}
    (init : Fin nIn → α) (step : (g : Fin nGates) → (Fin (nIn + g.1) → α) → α) (g : Fin nGates) :
    wrkFoldWires init step nGates le_rfl (wrkGateWire g) =
      step g (wrkFoldWires init step g.1 (Nat.le_of_lt g.2)) :=
  (wrkFoldWires_le init step (m₁ := g.1 + 1) (m₂ := nGates) g.2 le_rfl
    ⟨nIn + g.1, Nat.lt_succ_self (nIn + g.1)⟩).trans
    (wrkExtend_last (wrkFoldWires init step g.1 (Nat.le_of_lt g.2)) _)

/-- Evaluate gates `0, …, m - 1` with abort (`Option`). -/
@[expose] def wrkFoldWiresOpt {α : Type*} {nIn nGates : ℕ}
    (init : Fin nIn → α) (step : (g : Fin nGates) → (Fin (nIn + g.1) → α) → Option α) :
    (m : ℕ) → m ≤ nGates → Option (Fin (nIn + m) → α)
  | 0, _ => some init
  | m + 1, hm =>
    match wrkFoldWiresOpt init step m (Nat.le_of_succ_le hm) with
    | none => none
    | some prev =>
      match step ⟨m, hm⟩ prev with
      | none => none
      | some out => some (wrkExtend prev out)

/-- Exact characterization of guarded `wrkFoldWiresOpt`. -/
theorem wrkFoldWiresOpt_eq_some_iff {α : Type*} {nIn nGates : ℕ}
    (init : Fin nIn → α)
    (stepDet : (g : Fin nGates) → (Fin (nIn + g.1) → α) → α)
    (ok : (g : Fin nGates) → (Fin (nIn + g.1) → α) → Bool)
    (m : ℕ) (hm : m ≤ nGates) (st : Fin (nIn + m) → α) :
    wrkFoldWiresOpt init (fun g prev => if ok g prev then some (stepDet g prev) else none) m hm =
        some st ↔
      (∀ (g : Fin nGates), g.1 < m →
        ok g (wrkFoldWires init stepDet g.1 (Nat.le_of_lt g.2)) = true) ∧
      st = wrkFoldWires init stepDet m hm := by
  induction m with
  | zero =>
    simp only [wrkFoldWiresOpt, wrkFoldWires, Option.some.injEq]
    exact ⟨fun h => ⟨fun _ hg => absurd hg (Nat.not_lt_zero _), h.symm⟩, fun h => h.2.symm⟩
  | succ k ih =>
    have hk : k ≤ nGates := Nat.le_of_succ_le hm
    constructor
    · intro h
      simp only [wrkFoldWiresOpt] at h
      cases hprev : wrkFoldWiresOpt init
          (fun g prev => if ok g prev then some (stepDet g prev) else none) k hk with
      | none => rw [hprev] at h; cases h
      | some prev =>
        rw [hprev] at h
        have ⟨hokPrev, hprevEq⟩ := (ih hk prev).mp hprev
        cases hok : ok ⟨k, hm⟩ prev with
        | false => simp [hok] at h
        | true =>
          simp only [hok, ↓reduceIte, Option.some.injEq] at h
          refine ⟨fun g hg => ?_, ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hlt | heq
            · exact hokPrev g hlt
            · obtain rfl : g = ⟨k, hm⟩ := Fin.ext heq; rwa [← hprevEq]
          · simp only [wrkFoldWires, ← h, hprevEq]
    · rintro ⟨hokAll, rfl⟩
      have hprev := (ih hk _).mpr ⟨fun g hg => hokAll g (Nat.lt_succ_of_lt hg), rfl⟩
      have hokCurr := hokAll ⟨k, hm⟩ (Nat.lt_succ_self k)
      simp [wrkFoldWiresOpt, wrkFoldWires, hprev, hokCurr]

/-- Evaluate every wire of `C : WRKCircuit nIn nGates` on input `x`. -/
@[expose] def WRKCircuit.wireVal {nIn nGates : ℕ} (C : WRKCircuit nIn nGates)
    (x : Fin nIn → Bool) : Fin (nIn + nGates) → Bool :=
  wrkFoldWires x (fun g prev => (C.gates g).op.eval (prev (C.gates g).lhs) (prev (C.gates g).rhs))
    nGates le_rfl

/-- Evaluate a `WRKCircuit` on input `x` by reading its output wire. -/
@[expose] def WRKCircuit.eval {nIn nGates : ℕ} (C : WRKCircuit nIn nGates)
    (x : Fin nIn → Bool) : Bool := C.wireVal x C.output

@[simp] theorem WRKCircuit.wireVal_inWire {nIn nGates : ℕ} (C : WRKCircuit nIn nGates)
    (x : Fin nIn → Bool) (i : Fin nIn) : C.wireVal x (wrkInWire i) = x i :=
  wrkFoldWires_inWire x _ i

theorem WRKCircuit.wireVal_gateWire {nIn nGates : ℕ} (C : WRKCircuit nIn nGates)
    (x : Fin nIn → Bool) (g : Fin nGates) :
    C.wireVal x (wrkGateWire g) =
      (C.gates g).op.eval
        (C.wireVal x (wrkGateInputWire (C.gates g).lhs))
        (C.wireVal x (wrkGateInputWire (C.gates g).rhs)) := by
  unfold WRKCircuit.wireVal; rw [wrkFoldWires_gateWire]
  congr 1 <;> exact (wrkFoldWires_le x _ (Nat.le_of_lt g.2) le_rfl _).symm

/-! ## Section 4: WRK '17 Preprocessing, Authenticated AND Triples & Garbled Table -/

/-- Hash oracle `H g α β Lu Lv : Bool × F × F` encrypting `(sA, macA, rawLbl)`. -/
abbrev WRKHash (nGates : ℕ) (F : Type*) := Fin nGates → Bool → Bool → F → F → Bool × F × F

/-- Componentwise XOR encryption/decryption of a garbled row under `pad`. -/
@[expose] def wrkXorRow {F : Type*} [Add F] (pad row : Bool × F × F) : Bool × F × F :=
  (Bool.xor row.1 pad.1, row.2.1 + pad.2.1, row.2.2 + pad.2.2)

/-- In characteristic `2`, `wrkXorRow pad` is an involution. -/
theorem wrkXorRow_involutive {F : Type*} [Ring F] [CharP F 2] (pad row : Bool × F × F) :
    wrkXorRow pad (wrkXorRow pad row) = row := by
  rcases pad with ⟨pb, pm, pl⟩; rcases row with ⟨rb, rm, rl⟩
  exact Prod.ext (wrk_bool_xor_cancel_right rb pb)
    (Prod.ext (wrk_add_add_cancel_right rm pm) (wrk_add_add_cancel_right rl pl))

/-- WRK '17 preprocessing material (Fig. 5): global keys `(ΔA, ΔB)`, Free-XOR zero-labels `L0`,
authenticated wire masks `[λ_w]`, and authenticated AND-triple products `[λ_u ∧ λ_v]`. -/
structure WRKPreproc (nIn nGates : ℕ) (F : Type*) where
  /-- Garbler `A`'s global MAC key and Free-XOR offset `ΔA`. -/
  ΔA : F
  /-- Evaluator `B`'s global MAC key `ΔB`. -/
  ΔB : F
  /-- Free-XOR zero-label `L_{w, 0}` for each wire `w`. -/
  L0 : Fin (nIn + nGates) → F
  /-- Authenticated wire mask `[λ_w]` for each wire `w`. -/
  wireMask : Fin (nIn + nGates) → AuthBit F
  /-- Authenticated product mask `[λ_u ∧ λ_v]` for each AND gate `g`. -/
  andProd : Fin nGates → AuthBit F

namespace WRKPreproc

/-- Validity invariant of WRK '17 preprocessing for circuit `C`. -/
@[expose] def Valid {nIn nGates : ℕ} {F : Type*} [Add F] [Zero F]
    (C : WRKCircuit nIn nGates) (P : WRKPreproc nIn nGates F) : Prop :=
  (∀ w : Fin (nIn + nGates), (P.wireMask w).Valid P.ΔA P.ΔB) ∧
  (∀ g : Fin nGates, (C.gates g).op = .xor →
    let u := wrkGateInputWire (nGates := nGates) (g := g) (C.gates g).lhs
    let v := wrkGateInputWire (nGates := nGates) (g := g) (C.gates g).rhs
    let w := wrkGateWire (nIn := nIn) g
    P.L0 w = P.L0 u + P.L0 v ∧ P.wireMask w = (P.wireMask u).xor (P.wireMask v)) ∧
  (∀ g : Fin nGates, (C.gates g).op = .and →
    let u := wrkGateInputWire (nGates := nGates) (g := g) (C.gates g).lhs
    let v := wrkGateInputWire (nGates := nGates) (g := g) (C.gates g).rhs
    (P.andProd g).Valid P.ΔA P.ΔB ∧
      (P.andProd g).secret = ((P.wireMask u).secret && (P.wireMask v).secret))

/-- Re-key Evaluator `B`'s global key to `ΔB'`, keeping Garbler `A`'s view and `(rB, macB)`
unchanged. -/
@[expose] def rekeyB {nIn nGates : ℕ} {F : Type*} [Add F] [Zero F]
    (P : WRKPreproc nIn nGates F) (ΔB' : F) : WRKPreproc nIn nGates F :=
  ⟨P.ΔA, ΔB', P.L0, fun w => (P.wireMask w).rekeyB ΔB', fun g => (P.andProd g).rekeyB ΔB'⟩

/-- Re-keying valid preprocessing `P` to any `ΔB'` preserves `Valid C`. -/
theorem rekeyB_valid {nIn nGates : ℕ} {F : Type*} [Ring F] [CharP F 2]
    {C : WRKCircuit nIn nGates} {P : WRKPreproc nIn nGates F}
    (hP : P.Valid C) (ΔB' : F) : (P.rekeyB ΔB').Valid C := by
  refine ⟨fun w => AuthBit.rekeyB_valid (hP.1 w) ΔB', fun g hxor => ?_, fun g hand => ?_⟩
  · obtain ⟨hL, hM⟩ := hP.2.1 g hxor
    exact ⟨hL, by simp only [rekeyB, hM, AuthBit.rekeyB_xor]⟩
  · obtain ⟨hV, hS⟩ := hP.2.2 g hand
    exact ⟨AuthBit.rekeyB_valid hV ΔB', hS⟩

/-- Authenticated bit for `s_{α,β} = (α ∧ β) ⊕ (α ∧ λ_v) ⊕ (β ∧ λ_u) ⊕ λ_uv ⊕ λ_w`
(WRK '17, Fig. 5). -/
@[expose] def andRowAuthBit {nIn nGates : ℕ} {F : Type*} [Add F] [Zero F]
    (P : WRKPreproc nIn nGates F) (C : WRKCircuit nIn nGates) (g : Fin nGates)
    (α β : Bool) : AuthBit F :=
  let u := wrkGateInputWire (nGates := nGates) (g := g) (C.gates g).lhs
  let v := wrkGateInputWire (nGates := nGates) (g := g) (C.gates g).rhs
  let w := wrkGateWire (nIn := nIn) g
  ((((P.wireMask v).scale α).xor ((P.wireMask u).scale β)).xor
    ((P.andProd g).xor (P.wireMask w))).xorConst P.ΔB (α && β)

theorem andRowAuthBit_valid {nIn nGates : ℕ} {F : Type*} [Ring F] [CharP F 2]
    {C : WRKCircuit nIn nGates} {P : WRKPreproc nIn nGates F}
    (hP : P.Valid C) {g : Fin nGates} (hand : (C.gates g).op = .and) (α β : Bool) :
    (P.andRowAuthBit C g α β).Valid P.ΔA P.ΔB :=
  AuthBit.xorConst_valid (α && β)
    (AuthBit.xor_valid
      (AuthBit.xor_valid (AuthBit.scale_valid α (hP.1 _)) (AuthBit.scale_valid β (hP.1 _)))
      (AuthBit.xor_valid (hP.2.2 g hand).1 (hP.1 _)))

theorem andRowAuthBit_secret {nIn nGates : ℕ} {F : Type*} [Add F] [Zero F]
    {C : WRKCircuit nIn nGates} {P : WRKPreproc nIn nGates F}
    (hP : P.Valid C) {g : Fin nGates} (hand : (C.gates g).op = .and) (α β : Bool) :
    let u := wrkGateInputWire (nGates := nGates) (g := g) (C.gates g).lhs
    let v := wrkGateInputWire (nGates := nGates) (g := g) (C.gates g).rhs
    let w := wrkGateWire (nIn := nIn) g
    (P.andRowAuthBit C g α β).secret =
      Bool.xor (Bool.xor α (P.wireMask u).secret && Bool.xor β (P.wireMask v).secret)
        (P.wireMask w).secret := by
  simp only [andRowAuthBit, AuthBit.secret_xorConst, AuthBit.secret_xor, AuthBit.secret_scale,
    (hP.2.2 g hand).2]
  generalize (P.wireMask (wrkGateInputWire (C.gates g).lhs)).secret = lu
  generalize (P.wireMask (wrkGateInputWire (C.gates g).rhs)).secret = lv
  generalize (P.wireMask (wrkGateWire g)).secret = lw
  cases α <;> cases β <;> cases lu <;> cases lv <;> cases lw <;> rfl

theorem andRowAuthBit_rekeyB {nIn nGates : ℕ} {F : Type*} [Ring F] [CharP F 2]
    (P : WRKPreproc nIn nGates F) (C : WRKCircuit nIn nGates) (g : Fin nGates)
    (α β : Bool) (ΔB' : F) :
    (P.rekeyB ΔB').andRowAuthBit C g α β = (P.andRowAuthBit C g α β).rekeyB ΔB' := by
  simp only [andRowAuthBit, rekeyB, AuthBit.rekeyB_xorConst, AuthBit.rekeyB_xor,
    AuthBit.rekeyB_scale]

/-- Honest preprocessing constructor for any circuit `C`. -/
@[expose] def mkHonest {nIn nGates : ℕ} {F : Type*} [Add F] [Zero F]
    (C : WRKCircuit nIn nGates) (ΔA ΔB : F)
    (baseL0 : Fin (nIn + nGates) → F)
    (baseMask : Fin (nIn + nGates) → Bool × Bool × F × F)
    (baseAnd : Fin nGates → Bool × F × F) : WRKPreproc nIn nGates F :=
  let mkBit (w : Fin (nIn + nGates)) : AuthBit F :=
    let m := baseMask w; AuthBit.mkValid ΔA ΔB m.1 m.2.1 m.2.2.1 m.2.2.2
  let L0 := wrkFoldWires (fun i => baseL0 (wrkInWire i))
    (fun g prev => match (C.gates g).op with
      | .xor => prev (C.gates g).lhs + prev (C.gates g).rhs
      | .and => baseL0 (wrkGateWire g)) nGates le_rfl
  let wireMask := wrkFoldWires (fun i => mkBit (wrkInWire i))
    (fun g prev => match (C.gates g).op with
      | .xor => (prev (C.gates g).lhs).xor (prev (C.gates g).rhs)
      | .and => mkBit (wrkGateWire g)) nGates le_rfl
  let andProd (g : Fin nGates) : AuthBit F :=
    let u := wrkGateInputWire (nGates := nGates) (g := g) (C.gates g).lhs
    let v := wrkGateInputWire (nGates := nGates) (g := g) (C.gates g).rhs
    let a := baseAnd g
    AuthBit.mkValid ΔA ΔB a.1 (Bool.xor a.1 ((wireMask u).secret && (wireMask v).secret))
      a.2.1 a.2.2
  { ΔA, ΔB, L0, wireMask, andProd }

/-- `mkHonest` always yields valid WRK '17 preprocessing for any circuit `C`. -/
theorem mkHonest_valid {nIn nGates : ℕ} {F : Type*} [Ring F] [CharP F 2]
    (C : WRKCircuit nIn nGates) (ΔA ΔB : F)
    (baseL0 : Fin (nIn + nGates) → F)
    (baseMask : Fin (nIn + nGates) → Bool × Bool × F × F)
    (baseAnd : Fin nGates → Bool × F × F) :
    (mkHonest C ΔA ΔB baseL0 baseMask baseAnd).Valid C := by
  let mkBit (w : Fin (nIn + nGates)) : AuthBit F :=
    let m := baseMask w; AuthBit.mkValid ΔA ΔB m.1 m.2.1 m.2.2.1 m.2.2.2
  let stepMask : (g : Fin nGates) → (Fin (nIn + g.1) → AuthBit F) → AuthBit F :=
    fun g prev => match (C.gates g).op with
      | .xor => (prev (C.gates g).lhs).xor (prev (C.gates g).rhs)
      | .and => mkBit (wrkGateWire g)
  have hfoldValid : ∀ (m : ℕ) (hm : m ≤ nGates) (w : Fin (nIn + m)),
      (wrkFoldWires (fun i => mkBit (wrkInWire i)) stepMask m hm w).Valid ΔA ΔB := by
    intro m
    induction m with
    | zero => intro _ _; exact AuthBit.mkValid_valid ΔA ΔB _ _ _ _
    | succ k ih =>
      intro hm w
      simp only [wrkFoldWires]
      by_cases hw : w.1 < nIn + k
      · rw [wrkExtend_lt _ _ _ hw]; exact ih (Nat.le_of_succ_le hm) ⟨w.1, hw⟩
      · rw [wrkExtend_of_not_lt _ _ _ hw]
        dsimp only [stepMask]
        cases (C.gates ⟨k, hm⟩).op
        · exact AuthBit.xor_valid
            (ih (Nat.le_of_succ_le hm) (C.gates ⟨k, hm⟩).lhs)
            (ih (Nat.le_of_succ_le hm) (C.gates ⟨k, hm⟩).rhs)
        · exact AuthBit.mkValid_valid ΔA ΔB _ _ _ _
  refine ⟨hfoldValid nGates le_rfl, fun g hxor => ?_, fun g _ => ?_⟩
  · constructor
    · change wrkFoldWires _ _ nGates le_rfl (wrkGateWire g) = _
      rw [wrkFoldWires_gateWire]; simp only [hxor]
      congr 1 <;> exact (wrkFoldWires_le _ _ (Nat.le_of_lt g.2) le_rfl _).symm
    · change wrkFoldWires _ _ nGates le_rfl (wrkGateWire g) = _
      rw [wrkFoldWires_gateWire]; simp only [hxor]
      congr 1 <;> exact (wrkFoldWires_le _ _ (Nat.le_of_lt g.2) le_rfl _).symm
  · exact ⟨AuthBit.mkValid_valid ΔA ΔB _ _ _ _, wrk_bool_xor_cancel_left (baseAnd g).1 _⟩

end WRKPreproc

/-! ## Section 5: Garbling, Single-Gate Evaluation, and Full Correctness -/

/-- Honest plaintext garbled row for an AND gate (WRK '17, Fig. 5):
`(sA, macA, L_{w,0} + (if sA then ΔA else 0) + keyA)`. -/
@[expose] def wrkHonestAndPlain {F : Type*} [Add F] [Zero F]
    (L0w ΔA : F) (rowBit : AuthBit F) : Bool × F × F :=
  (rowBit.rA, rowBit.macA, wrkLabel L0w ΔA rowBit.rA + rowBit.keyA)

/-- Honest WRK '17 encrypted garbled table. -/
@[expose] def wrkGarbleTable {nIn nGates : ℕ} {F : Type*} [Add F] [Zero F]
    (C : WRKCircuit nIn nGates) (H : WRKHash nGates F) (P : WRKPreproc nIn nGates F) :
    Fin nGates → Bool → Bool → Bool × F × F :=
  fun g α β =>
    let u := wrkGateInputWire (nGates := nGates) (g := g) (C.gates g).lhs
    let v := wrkGateInputWire (nGates := nGates) (g := g) (C.gates g).rhs
    let w := wrkGateWire (nIn := nIn) g
    let pad := H g α β (wrkLabel (P.L0 u) P.ΔA α) (wrkLabel (P.L0 v) P.ΔA β)
    wrkXorRow pad (wrkHonestAndPlain (P.L0 w) P.ΔA (P.andRowAuthBit C g α β))

/-- A WRK '17 authenticated garbled circuit message sent from Garbler `A` to Evaluator `B`. -/
structure WRKGarbled (nIn nGates : ℕ) (F : Type*) where
  /-- Claimed openings `(λA_i, macA_i)` of Garbler `A`'s input wire mask shares. -/
  inOpen : Fin nIn → Bool × F
  /-- Encrypted garbled rows indexed by `(g, α, β)`. -/
  table : Fin nGates → Bool → Bool → Bool × F × F
  /-- Claimed opening `(λA_out, macA_out)` of Garbler `A`'s output wire mask share. -/
  outOpen : Bool × F

/-- Honest WRK '17 garbling of circuit `C` (independent of input `x`). -/
@[expose] def wrkGarble {nIn nGates : ℕ} {F : Type*} [Add F] [Zero F]
    (C : WRKCircuit nIn nGates) (H : WRKHash nGates F) (P : WRKPreproc nIn nGates F) :
    WRKGarbled nIn nGates F where
  inOpen i := ((P.wireMask (wrkInWire i)).rA, (P.wireMask (wrkInWire i)).macA)
  table := wrkGarbleTable C H P
  outOpen := ((P.wireMask C.output).rA, (P.wireMask C.output).macA)

/-- Honest active input wire labels `L_{i, x_i ⊕ λ_i}` for input `x`. -/
@[expose] def wrkInputLabels {nIn nGates : ℕ} {F : Type*} [Add F] [Zero F]
    (P : WRKPreproc nIn nGates F) (x : Fin nIn → Bool) : Fin nIn → F :=
  fun i => wrkLabel (P.L0 (wrkInWire i)) P.ΔA (Bool.xor (x i) (P.wireMask (wrkInWire i)).secret)

/-- Evaluator `B`'s single-AND-gate decryption and IT-MAC verification (WRK '17, Fig. 6). -/
@[expose] def wrkEvalAndGate {F : Type*} [Add F] [Zero F] [DecidableEq F]
    (ΔB : F) (sB : Bool) (macB keyB : F) (pad ct : Bool × F × F) : Option (Bool × F) :=
  let dec := wrkXorRow pad ct
  if dec.2.1 = keyB + (if dec.1 then ΔB else 0) then
    some (Bool.xor dec.1 sB, dec.2.2 + macB)
  else
    none

/-- Evaluate a single gate `g` of `C` given masked inputs and active labels. -/
@[expose] def wrkGateEval {nIn nGates : ℕ} {F : Type*} [Add F] [Zero F] [DecidableEq F]
    (C : WRKCircuit nIn nGates) (H : WRKHash nGates F) (P : WRKPreproc nIn nGates F)
    (table : Fin nGates → Bool → Bool → Bool × F × F)
    (g : Fin nGates) (zu : Bool) (Lu : F) (zv : Bool) (Lv : F) : Option (Bool × F) :=
  match (C.gates g).op with
  | .xor => some (Bool.xor zu zv, Lu + Lv)
  | .and =>
    let rowBit := P.andRowAuthBit C g zu zv
    wrkEvalAndGate P.ΔB rowBit.rB rowBit.macB rowBit.keyB (H g zu zv Lu Lv) (table g zu zv)

/-- **Single-gate honest evaluation (WRK '17, Fig. 5–6)**: on honest active masked inputs and
Free-XOR labels, `wrkGateEval` on `wrkGarbleTable` never aborts and returns `(zw, L_{w, zw})`
for both XOR and AND gates. -/
theorem wrkGate_honest_eval
    {nIn nGates : ℕ} {F : Type*} [Ring F] [DecidableEq F] [CharP F 2]
    (C : WRKCircuit nIn nGates) (H : WRKHash nGates F)
    (P : WRKPreproc nIn nGates F) (hP : P.Valid C)
    (g : Fin nGates) (vu vv : Bool) :
    let u := wrkGateInputWire (nGates := nGates) (g := g) (C.gates g).lhs
    let v := wrkGateInputWire (nGates := nGates) (g := g) (C.gates g).rhs
    let w := wrkGateWire (nIn := nIn) g
    let zu := Bool.xor vu (P.wireMask u).secret
    let zv := Bool.xor vv (P.wireMask v).secret
    let vw := (C.gates g).op.eval vu vv
    let zw := Bool.xor vw (P.wireMask w).secret
    wrkGateEval C H P (wrkGarbleTable C H P) g
        zu (wrkLabel (P.L0 u) P.ΔA zu) zv (wrkLabel (P.L0 v) P.ΔA zv) =
      some (zw, wrkLabel (P.L0 w) P.ΔA zw) := by
  dsimp only
  unfold wrkGateEval
  cases hop : (C.gates g).op with
  | xor =>
    obtain ⟨hL, hM⟩ := hP.2.1 g hop
    have hbit := wrk_bool_xor_four vu vv
      (P.wireMask (wrkGateInputWire (C.gates g).lhs)).secret
      (P.wireMask (wrkGateInputWire (C.gates g).rhs)).secret
    simp only [WRKGateOp.eval, hM, AuthBit.secret_xor, wrkLabel_add, ← hL, hbit]
  | and =>
    set u := wrkGateInputWire (nGates := nGates) (g := g) (C.gates g).lhs
    set v := wrkGateInputWire (nGates := nGates) (g := g) (C.gates g).rhs
    set w := wrkGateWire (nIn := nIn) g
    set zu := Bool.xor vu (P.wireMask u).secret
    set zv := Bool.xor vv (P.wireMask v).secret
    set rowBit := P.andRowAuthBit C g zu zv
    have hvalid : rowBit.Valid P.ΔA P.ΔB := P.andRowAuthBit_valid hP hop zu zv
    have hsec : rowBit.secret = Bool.xor (vu && vv) (P.wireMask w).secret := by
      rw [P.andRowAuthBit_secret hP hop zu zv,
        wrk_bool_xor_cancel_right vu _, wrk_bool_xor_cancel_right vv _]
    have hdec :
        wrkXorRow (H g zu zv (wrkLabel (P.L0 u) P.ΔA zu) (wrkLabel (P.L0 v) P.ΔA zv))
          (wrkGarbleTable C H P g zu zv) = wrkHonestAndPlain (P.L0 w) P.ΔA rowBit :=
      wrkXorRow_involutive _ _
    dsimp only [wrkEvalAndGate]
    rw [hdec]
    simp only [wrkHonestAndPlain, hvalid.1, ↓reduceIte, WRKGateOp.eval, Option.some.injEq,
      Prod.mk.injEq]
    refine ⟨hsec, ?_⟩
    rw [hvalid.2, wrkLabel, wrkLabel, add_assoc, add_assoc, ← add_assoc rowBit.keyA,
      wrk_add_self, zero_add, ← add_assoc, add_assoc (P.L0 w), ← wrk_ite_xor]
    exact congrArg (fun b => P.L0 w + if b then P.ΔA else 0) hsec

/-- Unverified single-gate step computing `(z_w, L_w)` without the `ΔB`-dependent MAC check. -/
@[expose] def wrkGateDet {nIn nGates : ℕ} {F : Type*} [Add F] [Zero F]
    (C : WRKCircuit nIn nGates) (H : WRKHash nGates F) (P : WRKPreproc nIn nGates F)
    (table : Fin nGates → Bool → Bool → Bool × F × F)
    (g : Fin nGates) (prev : Fin (nIn + g.1) → Bool × F) : Bool × F :=
  let zu := (prev (C.gates g).lhs).1; let Lu := (prev (C.gates g).lhs).2
  let zv := (prev (C.gates g).rhs).1; let Lv := (prev (C.gates g).rhs).2
  match (C.gates g).op with
  | .xor => (Bool.xor zu zv, Lu + Lv)
  | .and =>
    let rowBit := P.andRowAuthBit C g zu zv
    let dec := wrkXorRow (H g zu zv Lu Lv) (table g zu zv)
    (Bool.xor dec.1 rowBit.rB, dec.2.2 + rowBit.macB)

/-- Gate-level IT-MAC verification check (`true` for XOR gates; MAC check for AND gates). -/
@[expose] def wrkGateMacOk {nIn nGates : ℕ} {F : Type*} [Add F] [Zero F] [DecidableEq F]
    (C : WRKCircuit nIn nGates) (H : WRKHash nGates F) (P : WRKPreproc nIn nGates F)
    (table : Fin nGates → Bool → Bool → Bool × F × F)
    (g : Fin nGates) (prev : Fin (nIn + g.1) → Bool × F) : Bool :=
  match (C.gates g).op with
  | .xor => true
  | .and =>
    let zu := (prev (C.gates g).lhs).1; let Lu := (prev (C.gates g).lhs).2
    let zv := (prev (C.gates g).rhs).1; let Lv := (prev (C.gates g).rhs).2
    let rowBit := P.andRowAuthBit C g zu zv
    let dec := wrkXorRow (H g zu zv Lu Lv) (table g zu zv)
    decide (dec.2.1 = rowBit.keyB + (if dec.1 then P.ΔB else 0))

private theorem wrkGateEval_eq_ite {nIn nGates : ℕ} {F : Type*} [Add F] [Zero F] [DecidableEq F]
    (C : WRKCircuit nIn nGates) (H : WRKHash nGates F) (P : WRKPreproc nIn nGates F)
    (table : Fin nGates → Bool → Bool → Bool × F × F)
    (g : Fin nGates) (prev : Fin (nIn + g.1) → Bool × F) :
    wrkGateEval C H P table g
        (prev (C.gates g).lhs).1 (prev (C.gates g).lhs).2
        (prev (C.gates g).rhs).1 (prev (C.gates g).rhs).2 =
      if wrkGateMacOk C H P table g prev then
        some (wrkGateDet C H P table g prev)
      else none := by
  unfold wrkGateEval wrkGateMacOk wrkGateDet
  cases (C.gates g).op with
  | xor => rfl
  | and => simp only [wrkEvalAndGate, decide_eq_true_eq]

/-- Initial masked input wire state `(z_i, L_i)` computed by Evaluator `B`. -/
@[expose] def wrkInitWires {nIn nGates : ℕ} {F : Type*}
    (P : WRKPreproc nIn nGates F) (G : WRKGarbled nIn nGates F)
    (inLabels : Fin nIn → F) (x : Fin nIn → Bool) : Fin nIn → Bool × F :=
  fun i => (Bool.xor (x i) (Bool.xor (G.inOpen i).1 (P.wireMask (wrkInWire i)).rB), inLabels i)

/-- Full WRK '17 evaluator (WRK '17, Fig. 6). -/
@[expose] def wrkEval {nIn nGates : ℕ} {F : Type*} [Add F] [Zero F] [DecidableEq F]
    (C : WRKCircuit nIn nGates) (H : WRKHash nGates F)
    (P : WRKPreproc nIn nGates F) (G : WRKGarbled nIn nGates F)
    (inLabels : Fin nIn → F) (x : Fin nIn → Bool) : Option Bool :=
  if ∀ i : Fin nIn,
      (G.inOpen i).2 =
        (P.wireMask (wrkInWire i)).keyB + (if (G.inOpen i).1 then P.ΔB else 0) then
    match wrkFoldWiresOpt (wrkInitWires P G inLabels x)
      (fun g prev => wrkGateEval C H P G.table g
        (prev (C.gates g).lhs).1 (prev (C.gates g).lhs).2
        (prev (C.gates g).rhs).1 (prev (C.gates g).rhs).2)
      nGates le_rfl with
    | none => none
    | some wires =>
      if G.outOpen.2 =
          (P.wireMask C.output).keyB + (if G.outOpen.1 then P.ΔB else 0) then
        some (Bool.xor (wires C.output).1 (Bool.xor G.outOpen.1 (P.wireMask C.output).rB))
      else none
  else none

/-- Honest active wire state `(v_w ⊕ λ_w, L_{w, v_w ⊕ λ_w})` for every wire `w`. -/
@[expose] def wrkHonestWireState {nIn nGates : ℕ} {F : Type*} [Add F] [Zero F]
    (C : WRKCircuit nIn nGates) (P : WRKPreproc nIn nGates F) (x : Fin nIn → Bool)
    (w : Fin (nIn + nGates)) : Bool × F :=
  let zw := Bool.xor (C.wireVal x w) (P.wireMask w).secret
  (zw, wrkLabel (P.L0 w) P.ΔA zw)

private theorem wrkFoldWiresOpt_honest
    {nIn nGates : ℕ} {F : Type*} [Ring F] [DecidableEq F] [CharP F 2]
    (C : WRKCircuit nIn nGates) (H : WRKHash nGates F)
    (P : WRKPreproc nIn nGates F) (hP : P.Valid C) (x : Fin nIn → Bool) :
    ∀ (m : ℕ) (hm : m ≤ nGates),
      wrkFoldWiresOpt
        (wrkInitWires P (wrkGarble C H P) (wrkInputLabels P x) x)
        (fun g prev => wrkGateEval C H P (wrkGarble C H P).table g
          (prev (C.gates g).lhs).1 (prev (C.gates g).lhs).2
          (prev (C.gates g).rhs).1 (prev (C.gates g).rhs).2) m hm =
      some (fun w => wrkHonestWireState C P x (Fin.castLE (Nat.add_le_add_left hm nIn) w)) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [wrkFoldWiresOpt, Option.some.injEq]
    funext i
    simp only [wrkInitWires, wrkGarble, wrkInputLabels, wrkHonestWireState, AuthBit.secret]
    exact congrArg (fun b => (Bool.xor b _, wrkLabel _ _ (Bool.xor b _)))
      (C.wireVal_inWire x i).symm
  | succ k ih =>
    intro hm
    have hk : k ≤ nGates := Nat.le_of_succ_le hm
    simp only [wrkFoldWiresOpt, ih hk]
    set g : Fin nGates := ⟨k, hm⟩
    have hgate := wrkGate_honest_eval C H P hP g
      (C.wireVal x (wrkGateInputWire (g := g) (C.gates g).lhs))
      (C.wireVal x (wrkGateInputWire (g := g) (C.gates g).rhs))
    dsimp only at hgate
    have hstep :
        wrkGateEval C H P (wrkGarble C H P).table g
          (wrkHonestWireState C P x (wrkGateInputWire (g := g) (C.gates g).lhs)).1
          (wrkHonestWireState C P x (wrkGateInputWire (g := g) (C.gates g).lhs)).2
          (wrkHonestWireState C P x (wrkGateInputWire (g := g) (C.gates g).rhs)).1
          (wrkHonestWireState C P x (wrkGateInputWire (g := g) (C.gates g).rhs)).2 =
        some (wrkHonestWireState C P x (wrkGateWire g)) := by
      simpa only [wrkGarble, wrkHonestWireState, WRKCircuit.wireVal_gateWire] using hgate
    rw [show wrkGateEval C H P (wrkGarble C H P).table g
        (wrkHonestWireState C P x (Fin.castLE (Nat.add_le_add_left hk nIn) (C.gates g).lhs)).1
        (wrkHonestWireState C P x (Fin.castLE (Nat.add_le_add_left hk nIn) (C.gates g).lhs)).2
        (wrkHonestWireState C P x (Fin.castLE (Nat.add_le_add_left hk nIn) (C.gates g).rhs)).1
        (wrkHonestWireState C P x (Fin.castLE (Nat.add_le_add_left hk nIn) (C.gates g).rhs)).2 =
      some (wrkHonestWireState C P x (wrkGateWire g)) from hstep]
    simp only [Option.some.injEq]
    funext w
    by_cases hw : w.1 < nIn + k
    · rw [wrkExtend_lt _ _ _ hw]; rfl
    · rw [wrkExtend_of_not_lt _ _ _ hw]
      have hweq : Fin.castLE (Nat.add_le_add_left hm nIn) w = wrkGateWire g :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ w.2) (Nat.le_of_not_lt hw))
      rw [hweq]

/-- **Full-circuit correctness of WRK '17 authenticated garbling**: evaluating the honest garbled
circuit `wrkGarble C H P` on `wrkInputLabels P x` never aborts and returns `some (C.eval x)`. -/
theorem wrkEval_correct
    {nIn nGates : ℕ} {F : Type*} [Ring F] [DecidableEq F] [CharP F 2]
    (C : WRKCircuit nIn nGates) (H : WRKHash nGates F)
    (P : WRKPreproc nIn nGates F) (hP : P.Valid C) (x : Fin nIn → Bool) :
    wrkEval C H P (wrkGarble C H P) (wrkInputLabels P x) x = some (C.eval x) := by
  unfold wrkEval
  have hin : ∀ i : Fin nIn,
      ((wrkGarble C H P).inOpen i).2 =
        (P.wireMask (wrkInWire i)).keyB + (if ((wrkGarble C H P).inOpen i).1 then P.ΔB else 0) :=
    fun i => (hP.1 (wrkInWire i)).1
  have hout :
      (wrkGarble C H P).outOpen.2 =
        (P.wireMask C.output).keyB + (if (wrkGarble C H P).outOpen.1 then P.ΔB else 0) :=
    (hP.1 C.output).1
  rw [wrk_if_pos hin, wrkFoldWiresOpt_honest C H P hP x nGates le_rfl]
  dsimp only
  rw [wrk_if_pos hout]
  exact congrArg some (wrk_bool_xor_cancel_right (C.wireVal x C.output) _)

/-! ## Section 6: Active Malicious-Garbler Soundness Independent of Circuit Size -/

/-- Deterministic unverified wire trace `(z_w, L_w)` on the first `nIn + m` wires. -/
@[expose] def wrkTracePrefix {nIn nGates : ℕ} {F : Type*} [Add F] [Zero F]
    (C : WRKCircuit nIn nGates) (H : WRKHash nGates F)
    (P : WRKPreproc nIn nGates F) (G : WRKGarbled nIn nGates F)
    (inLabels : Fin nIn → F) (x : Fin nIn → Bool)
    (m : ℕ) (hm : m ≤ nGates) : Fin (nIn + m) → Bool × F :=
  wrkFoldWires (wrkInitWires P G inLabels x) (wrkGateDet C H P G.table) m hm

/-- Full unverified wire trace on all `nIn + nGates` wires. -/
@[expose] def wrkTrace {nIn nGates : ℕ} {F : Type*} [Add F] [Zero F]
    (C : WRKCircuit nIn nGates) (H : WRKHash nGates F)
    (P : WRKPreproc nIn nGates F) (G : WRKGarbled nIn nGates F)
    (inLabels : Fin nIn → F) (x : Fin nIn → Bool) : Fin (nIn + nGates) → Bool × F :=
  wrkTracePrefix C H P G inLabels x nGates le_rfl

/-- Decrypted row `(sA', macA', rawLbl')` encountered at gate `g` along the unverified trace. -/
@[expose] def wrkTraceGateDec {nIn nGates : ℕ} {F : Type*} [Add F] [Zero F]
    (C : WRKCircuit nIn nGates) (H : WRKHash nGates F)
    (P : WRKPreproc nIn nGates F) (G : WRKGarbled nIn nGates F)
    (inLabels : Fin nIn → F) (x : Fin nIn → Bool) (g : Fin nGates) : Bool × F × F :=
  let prev := wrkTracePrefix C H P G inLabels x g.1 (Nat.le_of_lt g.2)
  let zu := (prev (C.gates g).lhs).1; let Lu := (prev (C.gates g).lhs).2
  let zv := (prev (C.gates g).rhs).1; let Lv := (prev (C.gates g).rhs).2
  wrkXorRow (H g zu zv Lu Lv) (G.table g zu zv)

theorem wrkGateDet_rekeyB {nIn nGates : ℕ} {F : Type*} [Ring F] [CharP F 2]
    (C : WRKCircuit nIn nGates) (H : WRKHash nGates F) (P : WRKPreproc nIn nGates F)
    (table : Fin nGates → Bool → Bool → Bool × F × F)
    (g : Fin nGates) (prev : Fin (nIn + g.1) → Bool × F) (ΔB' : F) :
    wrkGateDet C H (P.rekeyB ΔB') table g prev = wrkGateDet C H P table g prev := by
  unfold wrkGateDet
  cases (C.gates g).op with
  | xor => rfl
  | and => simp only [WRKPreproc.andRowAuthBit_rekeyB, AuthBit.rekeyB]

/-- The unverified trace `wrkTracePrefix` is independent of Evaluator `B`'s secret key `ΔB`. -/
theorem wrkTracePrefix_rekeyB {nIn nGates : ℕ} {F : Type*} [Ring F] [CharP F 2]
    (C : WRKCircuit nIn nGates) (H : WRKHash nGates F)
    (P : WRKPreproc nIn nGates F) (G : WRKGarbled nIn nGates F)
    (inLabels : Fin nIn → F) (x : Fin nIn → Bool)
    (m : ℕ) (hm : m ≤ nGates) (ΔB' : F) :
    wrkTracePrefix C H (P.rekeyB ΔB') G inLabels x m hm =
      wrkTracePrefix C H P G inLabels x m hm := by
  unfold wrkTracePrefix
  have hstep : wrkGateDet C H (P.rekeyB ΔB') G.table = wrkGateDet C H P G.table := by
    funext g prev; exact wrkGateDet_rekeyB C H P G.table g prev ΔB'
  rw [show wrkInitWires (P.rekeyB ΔB') G inLabels x = wrkInitWires P G inLabels x from rfl, hstep]

/-- Exact characterization of `wrkEval` returning `some y`. -/
theorem wrkEval_rekeyB_eq_some_iff
    {nIn nGates : ℕ} {F : Type*} [Ring F] [DecidableEq F] [CharP F 2]
    (C : WRKCircuit nIn nGates) (H : WRKHash nGates F)
    (P : WRKPreproc nIn nGates F) (G : WRKGarbled nIn nGates F)
    (inLabels : Fin nIn → F) (x : Fin nIn → Bool) (ΔB : F) (y : Bool) :
    wrkEval C H (P.rekeyB ΔB) G inLabels x = some y ↔
      (∀ i : Fin nIn,
        (G.inOpen i).2 =
          ((P.wireMask (wrkInWire i)).rekeyB ΔB).keyB +
            (if (G.inOpen i).1 then ΔB else 0)) ∧
      (∀ g : Fin nGates, (C.gates g).op = .and →
        let prev := wrkTracePrefix C H P G inLabels x g.1 (Nat.le_of_lt g.2)
        let rowBit := P.andRowAuthBit C g (prev (C.gates g).lhs).1 (prev (C.gates g).rhs).1
        let dec := wrkTraceGateDec C H P G inLabels x g
        dec.2.1 = (rowBit.rekeyB ΔB).keyB + (if dec.1 then ΔB else 0)) ∧
      (G.outOpen.2 =
        ((P.wireMask C.output).rekeyB ΔB).keyB + (if G.outOpen.1 then ΔB else 0)) ∧
      y = Bool.xor (wrkTrace C H P G inLabels x C.output).1
            (Bool.xor G.outOpen.1 (P.wireMask C.output).rB) := by
  unfold wrkEval
  have hstepFn :
      (fun g prev => wrkGateEval C H (P.rekeyB ΔB) G.table g
        (prev (C.gates g).lhs).1 (prev (C.gates g).lhs).2
        (prev (C.gates g).rhs).1 (prev (C.gates g).rhs).2) =
      (fun g prev => if wrkGateMacOk C H (P.rekeyB ΔB) G.table g prev then
        some (wrkGateDet C H (P.rekeyB ΔB) G.table g prev) else none) := by
    funext g prev; exact wrkGateEval_eq_ite C H (P.rekeyB ΔB) G.table g prev
  rw [hstepFn]
  constructor
  · intro h
    by_cases hin : ∀ i : Fin nIn,
        (G.inOpen i).2 =
          ((P.rekeyB ΔB).wireMask (wrkInWire i)).keyB +
            (if (G.inOpen i).1 then (P.rekeyB ΔB).ΔB else 0)
    · rw [wrk_if_pos hin] at h
      cases hfold : wrkFoldWiresOpt (wrkInitWires (P.rekeyB ΔB) G inLabels x)
          (fun g prev => if wrkGateMacOk C H (P.rekeyB ΔB) G.table g prev then
            some (wrkGateDet C H (P.rekeyB ΔB) G.table g prev) else none)
          nGates le_rfl with
      | none => rw [hfold] at h; cases h
      | some wires =>
        rw [hfold] at h
        dsimp only at h
        have ⟨hokAll, hwires⟩ := (wrkFoldWiresOpt_eq_some_iff _ _ _ nGates le_rfl wires).mp hfold
        by_cases hout : G.outOpen.2 =
            ((P.rekeyB ΔB).wireMask C.output).keyB +
              (if G.outOpen.1 then (P.rekeyB ΔB).ΔB else 0)
        · rw [wrk_if_pos hout] at h
          have hy := Option.some.inj h
          refine ⟨hin, fun g hand => ?_, hout, ?_⟩
          · have hok := hokAll g g.2
            have htr : wrkFoldWires (wrkInitWires (P.rekeyB ΔB) G inLabels x)
                (wrkGateDet C H (P.rekeyB ΔB) G.table) g.1 (Nat.le_of_lt g.2) =
                wrkTracePrefix C H P G inLabels x g.1 (Nat.le_of_lt g.2) :=
              wrkTracePrefix_rekeyB C H P G inLabels x g.1 (Nat.le_of_lt g.2) ΔB
            rw [htr] at hok
            unfold wrkGateMacOk at hok
            rw [hand] at hok
            dsimp only at hok
            rw [WRKPreproc.andRowAuthBit_rekeyB] at hok
            exact of_decide_eq_true hok
          · rw [← hy, hwires.trans (wrkTracePrefix_rekeyB C H P G inLabels x nGates le_rfl ΔB)]
            rfl
        · rw [wrk_if_neg hout] at h; cases h
    · rw [wrk_if_neg hin] at h; cases h
  · rintro ⟨hin, hgates, hout, rfl⟩
    have hfold : wrkFoldWiresOpt (wrkInitWires (P.rekeyB ΔB) G inLabels x)
        (fun g prev => if wrkGateMacOk C H (P.rekeyB ΔB) G.table g prev then
          some (wrkGateDet C H (P.rekeyB ΔB) G.table g prev) else none)
        nGates le_rfl = some (wrkTrace C H P G inLabels x) := by
      rw [wrkFoldWiresOpt_eq_some_iff]
      refine ⟨fun g _ => ?_, (wrkTracePrefix_rekeyB C H P G inLabels x nGates le_rfl ΔB).symm⟩
      have htr : wrkFoldWires (wrkInitWires (P.rekeyB ΔB) G inLabels x)
          (wrkGateDet C H (P.rekeyB ΔB) G.table) g.1 (Nat.le_of_lt g.2) =
          wrkTracePrefix C H P G inLabels x g.1 (Nat.le_of_lt g.2) :=
        wrkTracePrefix_rekeyB C H P G inLabels x g.1 (Nat.le_of_lt g.2) ΔB
      rw [htr]
      unfold wrkGateMacOk
      cases hop : (C.gates g).op with
      | xor => rfl
      | and =>
        dsimp only
        rw [WRKPreproc.andRowAuthBit_rekeyB]
        exact decide_eq_true (hgates g hop)
    have hin' : ∀ i : Fin nIn,
        (G.inOpen i).2 =
          ((P.rekeyB ΔB).wireMask (wrkInWire i)).keyB +
            (if (G.inOpen i).1 then (P.rekeyB ΔB).ΔB else 0) := hin
    have hout' : G.outOpen.2 =
        ((P.rekeyB ΔB).wireMask C.output).keyB +
          (if G.outOpen.1 then (P.rekeyB ΔB).ΔB else 0) := hout
    rw [wrk_if_pos hin', hfold]
    dsimp only
    rw [wrk_if_pos hout']
    rfl

/-- **First-flipped-gate dichotomy (WRK '17)**: assuming no input mask opening flipped, along
`wrkTrace` either EVERY wire carries its honest masked bit `v_w ⊕ λ_w`, OR there exists a first
AND gate `g` (whose earlier wires are all honest) where `sA' ≠ sA`. -/
theorem wrkTrace_honest_or_first_flipped_gate
    {nIn nGates : ℕ} {F : Type*} [Add F] [Zero F]
    (C : WRKCircuit nIn nGates) (H : WRKHash nGates F)
    (P : WRKPreproc nIn nGates F) (hP : P.Valid C)
    (G : WRKGarbled nIn nGates F) (inLabels : Fin nIn → F) (x : Fin nIn → Bool)
    (hIn : ∀ i : Fin nIn, (G.inOpen i).1 = (P.wireMask (wrkInWire i)).rA) :
    ∀ (m : ℕ) (hm : m ≤ nGates),
      (∀ w : Fin (nIn + m),
        (wrkTracePrefix C H P G inLabels x m hm w).1 =
          Bool.xor (C.wireVal x (Fin.castLE (Nat.add_le_add_left hm nIn) w))
            (P.wireMask (Fin.castLE (Nat.add_le_add_left hm nIn) w)).secret) ∨
      (∃ g : Fin nGates, g.1 < m ∧ (C.gates g).op = .and ∧
        (∀ w' : Fin (nIn + g.1),
          (wrkTracePrefix C H P G inLabels x g.1 (Nat.le_of_lt g.2) w').1 =
            Bool.xor (C.wireVal x (wrkGateInputWire w'))
              (P.wireMask (wrkGateInputWire w')).secret) ∧
        let prev := wrkTracePrefix C H P G inLabels x g.1 (Nat.le_of_lt g.2)
        let rowBit := P.andRowAuthBit C g (prev (C.gates g).lhs).1 (prev (C.gates g).rhs).1
        (wrkTraceGateDec C H P G inLabels x g).1 ≠ rowBit.rA) := by
  intro m
  induction m with
  | zero =>
    intro _; left; intro i
    have hi : Fin.castLE (Nat.add_le_add_left (Nat.zero_le nGates) nIn) i = wrkInWire i := rfl
    rw [hi, WRKCircuit.wireVal_inWire]
    simp only [wrkTracePrefix, wrkFoldWires, wrkInitWires, hIn i, AuthBit.secret]
  | succ k ih =>
    intro hm
    have hk : k ≤ nGates := Nat.le_of_succ_le hm
    rcases ih hk with hhon | ⟨g, hgk, hand, hprev, hflip⟩
    · set g : Fin nGates := ⟨k, hm⟩
      cases hop : (C.gates g).op with
      | xor =>
        left; intro w
        by_cases hw : w.1 < nIn + k
        · change (wrkExtend (wrkTracePrefix C H P G inLabels x k hk) _ w).1 = _
          rw [wrkExtend_lt _ _ _ hw]
          exact hhon ⟨w.1, hw⟩
        · have hcast : Fin.castLE (Nat.add_le_add_left hm nIn) w = wrkGateWire g :=
            Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ w.2) (Nat.le_of_not_lt hw))
          rw [hcast, WRKCircuit.wireVal_gateWire]
          change (wrkExtend (wrkTracePrefix C H P G inLabels x k hk)
            (wrkGateDet C H P G.table g (wrkTracePrefix C H P G inLabels x k hk)) w).1 = _
          rw [wrkExtend_of_not_lt _ _ _ hw]
          simp only [wrkGateDet, hop, WRKGateOp.eval]
          rw [hhon (C.gates g).lhs, hhon (C.gates g).rhs, (hP.2.1 g hop).2, AuthBit.secret_xor]
          exact wrk_bool_xor_four _ _ _ _
      | and =>
        set prev := wrkTracePrefix C H P G inLabels x k hk
        set zu := (prev (C.gates g).lhs).1; set zv := (prev (C.gates g).rhs).1
        set rowBit := P.andRowAuthBit C g zu zv
        set dec := wrkTraceGateDec C H P G inLabels x g
        by_cases hdec : dec.1 = rowBit.rA
        · left; intro w
          by_cases hw : w.1 < nIn + k
          · change (wrkExtend prev _ w).1 = _
            rw [wrkExtend_lt _ _ _ hw]
            exact hhon ⟨w.1, hw⟩
          · have hcast : Fin.castLE (Nat.add_le_add_left hm nIn) w = wrkGateWire g :=
              Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ w.2) (Nat.le_of_not_lt hw))
            rw [hcast, WRKCircuit.wireVal_gateWire]
            change (wrkExtend prev (wrkGateDet C H P G.table g prev) w).1 = _
            rw [wrkExtend_of_not_lt _ _ _ hw]
            have hstep : (wrkGateDet C H P G.table g prev).1 = Bool.xor dec.1 rowBit.rB := by
              unfold wrkGateDet; rw [hop]; rfl
            rw [hstep, hdec]
            change rowBit.secret = _
            have hl : zu = Bool.xor (C.wireVal x (wrkGateInputWire (g := g) (C.gates g).lhs))
                (P.wireMask (wrkGateInputWire (g := g) (C.gates g).lhs)).secret :=
              hhon (C.gates g).lhs
            have hr : zv = Bool.xor (C.wireVal x (wrkGateInputWire (g := g) (C.gates g).rhs))
                (P.wireMask (wrkGateInputWire (g := g) (C.gates g).rhs)).secret :=
              hhon (C.gates g).rhs
            rw [P.andRowAuthBit_secret hP hop zu zv, hl, hr,
              wrk_bool_xor_cancel_right, wrk_bool_xor_cancel_right, hop]
            rfl
        · right; exact ⟨g, Nat.lt_succ_self k, hop, hhon, hdec⟩
    · right; exact ⟨g, Nat.lt_succ_of_lt hgk, hand, hprev, hflip⟩

/-- **Unique-key pinning lemma (WRK '17)**: for ANY malicious garbled circuit `G` and input
labels `inLabels` committed independently of `ΔB`, a single `Δ₀ : F` bounds every `ΔB`
yielding an incorrect output `y ≠ C.eval x`. -/
theorem wrkEval_maliciousGarbler_unique_deltaB
    {nIn nGates : ℕ} {F : Type*} [Ring F] [DecidableEq F] [CharP F 2]
    (C : WRKCircuit nIn nGates) (H : WRKHash nGates F)
    (P : WRKPreproc nIn nGates F) (hP : P.Valid C)
    (G : WRKGarbled nIn nGates F) (inLabels : Fin nIn → F) (x : Fin nIn → Bool) :
    ∃ Δ₀ : F, ∀ ΔB : F,
      (∃ y, wrkEval C H (P.rekeyB ΔB) G inLabels x = some y ∧ y ≠ C.eval x) →
      ΔB = Δ₀ := by
  by_cases hIn : ∀ i : Fin nIn, (G.inOpen i).1 = (P.wireMask (wrkInWire i)).rA
  · rcases wrkTrace_honest_or_first_flipped_gate C H P hP G inLabels x hIn nGates le_rfl with
        hhon | ⟨g, _, hand, _, hflip⟩
    · by_cases hOut : G.outOpen.1 = (P.wireMask C.output).rA
      · refine ⟨0, fun ΔB ⟨y, heval, hne⟩ => False.elim (hne ?_)⟩
        have hy := ((wrkEval_rekeyB_eq_some_iff C H P G inLabels x ΔB y).mp heval).2.2.2
        have htr : (wrkTrace C H P G inLabels x C.output).1 =
            Bool.xor (C.eval x) (P.wireMask C.output).secret := hhon C.output
        rw [hy, htr, hOut]
        exact wrk_bool_xor_cancel_right (C.eval x) (P.wireMask C.output).secret
      · refine ⟨G.outOpen.2 + (P.wireMask C.output).macA, fun ΔB ⟨y, heval, _⟩ => ?_⟩
        have hchk := ((wrkEval_rekeyB_eq_some_iff C H P G inLabels x ΔB y).mp heval).2.2.1
        exact (authBit_open_forge_iff (AuthBit.rekeyB_valid (hP.1 C.output) ΔB).1 hOut).mp hchk
    · set prev := wrkTracePrefix C H P G inLabels x g.1 (Nat.le_of_lt g.2)
      set rowBit := P.andRowAuthBit C g (prev (C.gates g).lhs).1 (prev (C.gates g).rhs).1
      set dec := wrkTraceGateDec C H P G inLabels x g
      refine ⟨dec.2.1 + rowBit.macA, fun ΔB ⟨y, heval, _⟩ => ?_⟩
      have hchk := ((wrkEval_rekeyB_eq_some_iff C H P G inLabels x ΔB y).mp heval).2.1 g hand
      have hvalid := (AuthBit.rekeyB_valid (P.andRowAuthBit_valid hP hand
        (prev (C.gates g).lhs).1 (prev (C.gates g).rhs).1) ΔB).1
      exact (authBit_open_forge_iff hvalid hflip).mp hchk
  · push Not at hIn
    obtain ⟨i₀, hi₀⟩ := hIn
    refine ⟨(G.inOpen i₀).2 + (P.wireMask (wrkInWire i₀)).macA, fun ΔB ⟨y, heval, _⟩ => ?_⟩
    have hchk := ((wrkEval_rekeyB_eq_some_iff C H P G inLabels x ΔB y).mp heval).1 i₀
    exact (authBit_open_forge_iff (AuthBit.rekeyB_valid (hP.1 (wrkInWire i₀)) ΔB).1 hi₀).mp hchk

/-- **WRK '17 Active Malicious-Garbler Soundness (independent of circuit size!)**:
for ANY ordered XOR/AND circuit `C`, hash `H`, valid preprocessing `P`, malicious garbled
circuit `G`, input labels `inLabels` committed independently of uniform `ΔB : F`, and input `x`:
`Pr_{ΔB}[∃ y, wrkEval C H (P.rekeyB ΔB) G inLabels x = some y ∧ y ≠ C.eval x] ≤ 1 / |F|`. -/
theorem wrkEval_maliciousGarbler_sound_le
    {nIn nGates : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (C : WRKCircuit nIn nGates) (H : WRKHash nGates F)
    (P : WRKPreproc nIn nGates F) (hP : P.Valid C)
    (G : WRKGarbled nIn nGates F) (inLabels : Fin nIn → F) (x : Fin nIn → Bool) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {ΔB : F | ∃ y, wrkEval C H (P.rekeyB ΔB) G inLabels x = some y ∧ y ≠ C.eval x} ≤
      1 / (Fintype.card F : ℝ≥0∞) := by
  obtain ⟨Δ₀, hΔ₀⟩ := wrkEval_maliciousGarbler_unique_deltaB C H P hP G inLabels x
  calc
    (PMF.uniformOfFintype F).toOuterMeasure
        {ΔB : F | ∃ y, wrkEval C H (P.rekeyB ΔB) G inLabels x = some y ∧ y ≠ C.eval x}
      ≤ (PMF.uniformOfFintype F).toOuterMeasure {Δ₀} :=
        (PMF.uniformOfFintype F).toOuterMeasure.mono fun ΔB hΔB => hΔ₀ ΔB hΔB
    _ = 1 / (Fintype.card F : ℝ≥0∞) := by
        rw [_root_.PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, one_div]

/-! ## Section 7: Non-Vacuity and Tightness Witness over `GaloisField 2 4` (`|F| = 16`) -/

/-- Gates of the concrete 1-AND + 1-XOR witness circuit `(x₀ ∧ x₁) ⊕ x₂`. -/
@[expose] def wrkWitnessGate : (g : Fin 2) → WRKGate 3 g.1
  | ⟨0, _⟩ => {
      op := .and
      lhs := ⟨0, Nat.zero_lt_succ 2⟩
      rhs := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ }
  | ⟨1, _⟩ => {
      op := .xor
      lhs := ⟨3, Nat.lt_succ_self 3⟩
      rhs := ⟨2, Nat.lt_succ_of_lt (Nat.lt_succ_self 2)⟩ }

/-- Concrete 1-AND + 1-XOR circuit computing `(x₀ ∧ x₁) ⊕ x₂` on `3` inputs. -/
@[expose] def wrkWitnessCircuit : WRKCircuit 3 2 where
  gates := wrkWitnessGate
  output := ⟨4, Nat.lt_succ_self 4⟩

/-- `wrkWitnessCircuit` evaluates to `(x₀ ∧ x₁) ⊕ x₂` on every input `x : Fin 3 → Bool`. -/
theorem wrkWitnessCircuit_eval (x : Fin 3 → Bool) :
    wrkWitnessCircuit.eval x = Bool.xor (x 0 && x 1) (x 2) := by
  have h4 : wrkWitnessCircuit.output = wrkGateWire (nIn := 3) (nGates := 2) ⟨1, by decide⟩ := rfl
  rw [WRKCircuit.eval, h4, WRKCircuit.wireVal_gateWire]
  change Bool.xor
    (wrkWitnessCircuit.wireVal x (wrkGateWire (nIn := 3) (nGates := 2) ⟨0, by decide⟩))
    (wrkWitnessCircuit.wireVal x (wrkInWire (nIn := 3) (nGates := 2) 2)) = _
  rw [WRKCircuit.wireVal_gateWire, WRKCircuit.wireVal_inWire]
  change Bool.xor
    (wrkWitnessCircuit.wireVal x (wrkInWire (nIn := 3) (nGates := 2) 0) &&
      wrkWitnessCircuit.wireVal x (wrkInWire (nIn := 3) (nGates := 2) 1)) (x 2) = _
  rw [WRKCircuit.wireVal_inWire, WRKCircuit.wireVal_inWire]

/-- Concrete non-degenerate hash oracle over any ring `F` for the 2-gate witness circuit. -/
@[expose] def wrkWitnessHash {F : Type*} [Ring F] : WRKHash 2 F :=
  fun _ α β lu lv => (α, lu + lv + (if β then 1 else 0), lu * lv + 1)

/-- Concrete honest preprocessing over any ring `F` for `wrkWitnessCircuit`. -/
@[expose] def wrkWitnessPreproc {F : Type*} [Ring F] (ΔB : F) : WRKPreproc 3 2 F :=
  WRKPreproc.mkHonest wrkWitnessCircuit 1 ΔB
    (fun w => if w.1 % 2 = 0 then 1 else 0)
    (fun w => (decide (w.1 % 2 = 1), decide (w.1 < 2), if w.1 = 0 then 1 else 0, 1))
    (fun _ => (true, 1, 0))

/-- Explicit malicious garbled circuit flipping the encrypted bit `sA` in AND gate `0`. -/
@[expose] def wrkWitnessForgedGarbled {F : Type*} [Ring F] (P : WRKPreproc 3 2 F) :
    WRKGarbled 3 2 F :=
  let G := wrkGarble wrkWitnessCircuit wrkWitnessHash P
  { G with
    table := fun g α β =>
      let row := G.table g α β
      if g.1 = 0 then (!row.1, row.2.1, row.2.2) else row }

/-- Exact forging set for `wrkWitnessForgedGarbled`: on every input `x`, it succeeds with
wrong output `y ≠ (x₀ ∧ x₁) ⊕ x₂` iff `ΔB = 0`. -/
theorem wrkWitnessForgedGarbled_event_eq
    {F : Type*} [Ring F] [DecidableEq F] [CharP F 2]
    (P : WRKPreproc 3 2 F) (hP : P.Valid wrkWitnessCircuit) (x : Fin 3 → Bool) :
    {ΔB : F | ∃ y,
        wrkEval wrkWitnessCircuit wrkWitnessHash (P.rekeyB ΔB)
          (wrkWitnessForgedGarbled P) (wrkInputLabels P x) x = some y ∧
        y ≠ wrkWitnessCircuit.eval x} = {0} := by
  set C := wrkWitnessCircuit; set H := wrkWitnessHash (F := F)
  set G := wrkWitnessForgedGarbled P; set inL := wrkInputLabels P x
  set g0 : Fin 2 := ⟨0, by decide⟩; set g1 : Fin 2 := ⟨1, by decide⟩
  have htr0 : ∀ i : Fin 3,
      wrkTracePrefix C H P G inL x 0 (Nat.zero_le 2) i =
        wrkHonestWireState C P x (wrkInWire i) := fun i => by
    simp only [wrkTracePrefix, wrkFoldWires, wrkInitWires, G, wrkWitnessForgedGarbled,
      wrkGarble, inL, wrkInputLabels, wrkHonestWireState, WRKCircuit.wireVal_inWire,
      AuthBit.secret]
  set z0 := Bool.xor (x 0) (P.wireMask (wrkInWire (nGates := 2) 0)).secret
  set z1 := Bool.xor (x 1) (P.wireMask (wrkInWire (nGates := 2) 1)).secret
  set rowBit0 := P.andRowAuthBit C g0 z0 z1
  have h0f : (wrkTracePrefix C H P G inL x 0 (Nat.zero_le 2) (C.gates g0).lhs).1 = z0 :=
    congrArg Prod.fst (htr0 0)
  have h1f : (wrkTracePrefix C H P G inL x 0 (Nat.zero_le 2) (C.gates g0).rhs).1 = z1 :=
    congrArg Prod.fst (htr0 1)
  have hdec0 : wrkTraceGateDec C H P G inL x g0 =
      (!rowBit0.rA, rowBit0.macA,
        wrkLabel (P.L0 (wrkGateWire g0)) P.ΔA rowBit0.rA + rowBit0.keyA) := by
    have h0 : wrkTracePrefix C H P G inL x 0 (Nat.zero_le 2) (C.gates g0).lhs =
        (z0, wrkLabel (P.L0 (wrkInWire 0)) P.ΔA z0) := htr0 0
    have h1 : wrkTracePrefix C H P G inL x 0 (Nat.zero_le 2) (C.gates g0).rhs =
        (z1, wrkLabel (P.L0 (wrkInWire 1)) P.ΔA z1) := htr0 1
    change wrkXorRow
      (H g0 (wrkTracePrefix C H P G inL x 0 (Nat.zero_le 2) (C.gates g0).lhs).1
        (wrkTracePrefix C H P G inL x 0 (Nat.zero_le 2) (C.gates g0).rhs).1
        (wrkTracePrefix C H P G inL x 0 (Nat.zero_le 2) (C.gates g0).lhs).2
        (wrkTracePrefix C H P G inL x 0 (Nat.zero_le 2) (C.gates g0).rhs).2)
      (G.table g0 (wrkTracePrefix C H P G inL x 0 (Nat.zero_le 2) (C.gates g0).lhs).1
        (wrkTracePrefix C H P G inL x 0 (Nat.zero_le 2) (C.gates g0).rhs).1) = _
    rw [h0, h1]
    set pad0 := H g0 z0 z1
      (wrkLabel (P.L0 (wrkInWire (nGates := 2) 0)) P.ΔA z0)
      (wrkLabel (P.L0 (wrkInWire (nGates := 2) 1)) P.ΔA z1)
    change wrkXorRow pad0
      (!(Bool.xor rowBit0.rA pad0.1), rowBit0.macA + pad0.2.1,
        (wrkLabel (P.L0 (wrkGateWire g0)) P.ΔA rowBit0.rA + rowBit0.keyA) + pad0.2.2) = _
    refine Prod.ext ?_ (Prod.ext (wrk_add_add_cancel_right _ _) (wrk_add_add_cancel_right _ _))
    change Bool.xor (!(Bool.xor rowBit0.rA pad0.1)) pad0.1 = !rowBit0.rA
    rw [wrk_bool_not_xor_left, wrk_bool_xor_cancel_right]
  have hflip0 : (!rowBit0.rA) ≠ rowBit0.rA := by cases rowBit0.rA <;> decide
  have htrOut : (wrkTrace C H P G inL x C.output).1 =
      !(Bool.xor (C.eval x) (P.wireMask C.output).secret) := by
    have hsec0 : rowBit0.secret = Bool.xor (x 0 && x 1) (P.wireMask (wrkGateWire g0)).secret := by
      have hs := P.andRowAuthBit_secret hP (g := g0) rfl z0 z1
      change rowBit0.secret = Bool.xor
        (Bool.xor z0 (P.wireMask (wrkInWire (nGates := 2) 0)).secret &&
          Bool.xor z1 (P.wireMask (wrkInWire (nGates := 2) 1)).secret)
        (P.wireMask (wrkGateWire g0)).secret at hs
      rw [hs, wrk_bool_xor_cancel_right (x 0) _, wrk_bool_xor_cancel_right (x 1) _]
    have h3 : (wrkTracePrefix C H P G inL x 1 (by decide) ⟨3, by decide⟩).1 =
        !(Bool.xor (x 0 && x 1) (P.wireMask (wrkGateWire g0)).secret) := by
      have hgate3 : (wrkTracePrefix C H P G inL x 1 (by decide) ⟨3, by decide⟩).1 =
          Bool.xor (wrkTraceGateDec C H P G inL x g0).1 rowBit0.rB := by
        change Bool.xor (wrkTraceGateDec C H P G inL x g0).1
          (P.andRowAuthBit C g0
            (wrkTracePrefix C H P G inL x 0 (Nat.zero_le 2) (C.gates g0).lhs).1
            (wrkTracePrefix C H P G inL x 0 (Nat.zero_le 2) (C.gates g0).rhs).1).rB = _
        rw [h0f, h1f]
      rw [hgate3, hdec0, wrk_bool_not_xor_left]
      exact congrArg (! ·) hsec0
    have h2 : (wrkTracePrefix C H P G inL x 1 (by decide) ⟨2, by decide⟩).1 =
        Bool.xor (x 2) (P.wireMask (wrkInWire (nGates := 2) 2)).secret := by
      have hle : wrkTracePrefix C H P G inL x 1 (by decide) ⟨2, by decide⟩ =
          wrkTracePrefix C H P G inL x 0 (Nat.zero_le 2) 2 :=
        wrkFoldWires_le (wrkInitWires P G inL x) (wrkGateDet C H P G.table)
          (Nat.zero_le 1) (by decide : 1 ≤ 2) (2 : Fin 3)
      rw [hle, htr0 2]
      exact congrArg (Bool.xor · _) (C.wireVal_inWire x 2)
    have hM1 : (P.wireMask C.output).secret =
        Bool.xor (P.wireMask (wrkGateWire g0)).secret
          (P.wireMask (wrkInWire (nGates := 2) 2)).secret := by
      have h1 := congrArg AuthBit.secret (hP.2.1 g1 rfl).2
      rw [AuthBit.secret_xor] at h1
      exact h1
    have hgate4 : (wrkTrace C H P G inL x C.output).1 =
        Bool.xor (wrkTracePrefix C H P G inL x 1 (by decide) ⟨3, by decide⟩).1
          (wrkTracePrefix C H P G inL x 1 (by decide) ⟨2, by decide⟩).1 := rfl
    rw [hgate4, h3, h2, hM1, wrkWitnessCircuit_eval, wrk_bool_not_xor_left, wrk_bool_xor_four]
  ext ΔB
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, heval, _⟩
    have hchk := ((wrkEval_rekeyB_eq_some_iff C H P G inL x ΔB y).mp heval).2.1 g0 rfl
    dsimp only at hchk
    rw [h0f, h1f, hdec0] at hchk
    have hvalid := (AuthBit.rekeyB_valid (P.andRowAuthBit_valid hP (g := g0) rfl z0 z1) ΔB).1
    exact ((authBit_open_forge_iff hvalid hflip0).mp hchk).trans (wrk_add_self rowBit0.macA)
  · rintro rfl
    refine ⟨!(C.eval x), ?_, by cases C.eval x <;> decide⟩
    rw [wrkEval_rekeyB_eq_some_iff]
    refine ⟨fun i => (AuthBit.rekeyB_valid (hP.1 (wrkInWire i)) 0).1, fun g hand => ?_,
      (AuthBit.rekeyB_valid (hP.1 C.output) 0).1, ?_⟩
    · have hg : g = g0 := by fin_cases g <;> [rfl; cases hand]
      subst hg
      dsimp only
      rw [h0f, h1f, hdec0]
      simp [AuthBit.rekeyB]; rfl
    · rw [htrOut]
      change (!C.eval x) =
        Bool.xor (!(Bool.xor (C.eval x) (P.wireMask C.output).secret))
          (P.wireMask C.output).secret
      rw [wrk_bool_not_xor_left, wrk_bool_xor_cancel_right]

/-- **Non-vacuity & tightness witness for WRK '17 over `GaloisField 2 4`** (`|F| = 16`,
`CharP F 2`): verifies `|F| = 16`, `CharP F 2`, `wrkEval_correct` on all inputs of
`(x₀ ∧ x₁) ⊕ x₂`, universal malicious-garbler soundness `≤ 1 / 16`, exact IT-MAC forgery
probability `= 1 / 16`, and tightness `= 1 / 16` via `wrkWitnessForgedGarbled`. -/
theorem witness_wrk17_gf16 :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
    let _ : DecidableEq (GaloisField 2 4) := Classical.decEq (GaloisField 2 4)
    Fintype.card (GaloisField 2 4) = 16 ∧
    CharP (GaloisField 2 4) 2 ∧
    (∀ x : Fin 3 → Bool,
      wrkEval wrkWitnessCircuit wrkWitnessHash (wrkWitnessPreproc (F := GaloisField 2 4) 1)
        (wrkGarble wrkWitnessCircuit wrkWitnessHash (wrkWitnessPreproc (F := GaloisField 2 4) 1))
        (wrkInputLabels (wrkWitnessPreproc (F := GaloisField 2 4) 1) x) x =
        some (Bool.xor (x 0 && x 1) (x 2))) ∧
    (∀ (G : WRKGarbled 3 2 (GaloisField 2 4)) (inL : Fin 3 → GaloisField 2 4) (x : Fin 3 → Bool),
      (PMF.uniformOfFintype (GaloisField 2 4)).toOuterMeasure
          {ΔB : GaloisField 2 4 |
            ∃ y, wrkEval wrkWitnessCircuit wrkWitnessHash
                ((wrkWitnessPreproc (F := GaloisField 2 4) 1).rekeyB ΔB) G inL x = some y ∧
              y ≠ wrkWitnessCircuit.eval x} ≤
        1 / (16 : ℝ≥0∞)) ∧
    ((PMF.uniformOfFintype (GaloisField 2 4)).toOuterMeasure
        {ΔB : GaloisField 2 4 |
          (0 : GaloisField 2 4) =
            (1 + (if true then ΔB else 0)) + (if false then ΔB else 0)} =
      1 / (16 : ℝ≥0∞)) ∧
    (∀ x : Fin 3 → Bool,
      (PMF.uniformOfFintype (GaloisField 2 4)).toOuterMeasure
          {ΔB : GaloisField 2 4 |
            ∃ y, wrkEval wrkWitnessCircuit wrkWitnessHash
                ((wrkWitnessPreproc (F := GaloisField 2 4) 1).rekeyB ΔB)
                (wrkWitnessForgedGarbled (wrkWitnessPreproc (F := GaloisField 2 4) 1))
                (wrkInputLabels (wrkWitnessPreproc (F := GaloisField 2 4) 1) x) x = some y ∧
              y ≠ wrkWitnessCircuit.eval x} =
        1 / (16 : ℝ≥0∞)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  let _ : DecidableEq (GaloisField 2 4) := Classical.decEq (GaloisField 2 4)
  have hcard : Fintype.card (GaloisField 2 4) = 16 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by norm_num)]; norm_num
  set P := wrkWitnessPreproc (F := GaloisField 2 4) 1
  have hP : P.Valid wrkWitnessCircuit := WRKPreproc.mkHonest_valid wrkWitnessCircuit 1 1 _ _ _
  refine ⟨hcard, inferInstance, fun x => ?_, fun G inL x => ?_, ?_, fun x => ?_⟩
  · rw [wrkEval_correct wrkWitnessCircuit wrkWitnessHash P hP x, wrkWitnessCircuit_eval]
  · simpa only [hcard, Nat.cast_ofNat] using
      wrkEval_maliciousGarbler_sound_le wrkWitnessCircuit wrkWitnessHash P hP G inL x
  · have hval : ∀ ΔB : GaloisField 2 4, (1 : GaloisField 2 4) =
        (1 + (if true then ΔB else 0)) + (if true then ΔB else 0) :=
      fun ΔB => (wrk_add_add_cancel_right (1 : GaloisField 2 4) _).symm
    simpa only [hcard, Nat.cast_ofNat] using
      authBit_open_forge_prob_eq (F := GaloisField 2 4) true 1
        (fun ΔB => 1 + (if true then ΔB else 0)) hval false 0 (by decide)
  · rw [wrkWitnessForgedGarbled_event_eq P hP x, _root_.PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply, hcard, Nat.cast_ofNat, one_div]

end PaperLib.InformationTheory.Cryptography.MultipartyComputation
