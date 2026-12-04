/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Cslib.Computability.Circuit.Boolean.Basic

import Mathlib.Tactic.FinCases

/-!
# Boolean Circuit Satisfiability and Field Witness Embeddings

This module defines the De Morgan Boolean circuit-satisfiability relation over
`Cslib.Circuits.Boolean.signature` together with field embeddings of Boolean bits and circuit
witnesses:

1. **Boolean-to-field bit embedding (`boolToField`)**: maps `false ↦ 0`, `true ↦ 1` in any type
   with `0` and `1`, injectively whenever `1 ≠ 0` (`boolToField_injective`).
2. **Circuit satisfiability carrier (`BooleanCircuitSatInst`, `BooleanCircuitSatWit`,
   `BooleanCircuitSatRel`)**: pairs a De Morgan circuit `C` of size `S` on `n` public and `m`
   private inputs with public input `x ∈ {0, 1}^n` and claimed output `z ∈ {0, 1}^{kOut}`, satisfied
   by a private input and internal gate transcript `(w, tr) ∈ {0, 1}^m × {0, 1}^S` matching the
   topological evaluation of `C`.
3. **Zero-padded field witness embedding (`encodeBoolSatWitness`)**: embeds `(w, tr)` into
   `Fin len → F` by placing `w` in `[0, m)`, `tr` in `[m, m + S)`, and `0` on trailing coordinates
   `m + S ≤ idx < len`, injectively whenever `m + S ≤ len` and `1 ≠ 0`
   (`encodeBoolSatWitness_injective`).

## Main definitions

* `PaperLib.Complexity.boolToField`: embedding of `Bool` into `{0, 1} ⊆ F`.
* `PaperLib.Complexity.BooleanCircuitSatInst`: De Morgan circuit satisfiability instance.
* `PaperLib.Complexity.BooleanCircuitSatWit`: private input and gate transcript witness.
* `PaperLib.Complexity.BooleanCircuitSatRel`: canonical Boolean circuit satisfiability relation.
* `PaperLib.Complexity.encodeBoolSatWitness`: length-`len` zero-padded field encoding of a witness.

## Main results

* `PaperLib.Complexity.boolToField_injective`: injectivity of `boolToField` when `(1 : F) ≠ 0`.
* `PaperLib.Complexity.encodeBoolSatWitness_of_lt`,
  `PaperLib.Complexity.encodeBoolSatWitness_of_ge_of_sub_lt`,
  `PaperLib.Complexity.encodeBoolSatWitness_of_ge_add`: coordinatewise evaluation formulas.
* `PaperLib.Complexity.encodeBoolSatWitness_injective`: injectivity of `encodeBoolSatWitness`
  whenever `m + S ≤ len` and `(1 : F) ≠ 0`.

## References

* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, Chapter 6 (`ISBN 978-0-521-42426-4`).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  `doi:10.1017/cbo9781139814782`.

## Tags

Boolean circuits, circuit satisfiability, De Morgan basis, witness encoding
-/

public section

open Cslib.Circuits

namespace PaperLib.Complexity

universe u

/-- Embed a Boolean bit as `0` or `1` in `F`. -/
@[expose]
def boolToField (F : Type u) [Zero F] [One F] (b : Bool) : F :=
  if b then 1 else 0

@[simp]
theorem boolToField_false (F : Type u) [Zero F] [One F] : boolToField F false = 0 := rfl

@[simp]
theorem boolToField_true (F : Type u) [Zero F] [One F] : boolToField F true = 1 := rfl

/-- `boolToField` is injective whenever `(1 : F) ≠ 0`. -/
theorem boolToField_injective (F : Type u) [Zero F] [One F] [NeZero (1 : F)] :
    Function.Injective (boolToField F) := by
  intro a b h
  cases a <;> cases b <;> simp [boolToField, one_ne_zero] at h ⊢

/-- Instance `(C, x, z)` of Boolean circuit satisfiability with `n` public inputs, `m` private
inputs, `S` internal De Morgan gates, and `kOut` designated output wires. -/
@[ext]
structure BooleanCircuitSatInst (n m S kOut : ℕ) where
  /-- Underlying De Morgan Boolean circuit on `n + m` inputs and `kOut` outputs. -/
  circuit : Circuit Boolean.signature (n + m) kOut
  /-- Exact gate-count coupling `circuit.size = S`. -/
  size_eq : circuit.size = S
  /-- Public input bit-vector `x ∈ {0, 1}^n`. -/
  pubInput : Fin n → Bool
  /-- Claimed output bit-vector `z ∈ {0, 1}^{kOut}`. -/
  claimedOutput : Fin kOut → Bool

/-- Witness `(w, tr)` for `BooleanCircuitSatInst n m S kOut`: private input `w ∈ {0, 1}^m` paired
with internal gate transcript `tr ∈ {0, 1}^S`. -/
@[ext]
structure BooleanCircuitSatWit (m S : ℕ) where
  /-- Private input bits. -/
  privInput : Fin m → Bool
  /-- Values of all `S` internal gates in topological program order. -/
  transcript : Fin S → Bool

/-- Canonical Boolean circuit-satisfiability relation: `tr` equals the gate evaluation of
`inst.circuit` on `(pubInput, privInput)` and `inst.circuit` outputs `claimedOutput`. -/
@[expose]
def BooleanCircuitSatRel {n m S kOut : ℕ} (inst : BooleanCircuitSatInst n m S kOut)
    (wit : BooleanCircuitSatWit m S) : Prop :=
  (∀ g : Fin inst.circuit.size,
    inst.circuit.program.eval Boolean.interpretation
      (Fin.append inst.pubInput wit.privInput) g =
      wit.transcript (Fin.cast inst.size_eq g)) ∧
  inst.circuit.eval Boolean.interpretation (Fin.append inst.pubInput wit.privInput) =
    inst.claimedOutput

/-- Field embedding of `(w, tr)` into `Fin len → F`: places `w` in the first `m` coordinates,
`tr` in the next `S` coordinates, and `0` in any trailing coordinates `m + S ≤ idx < len`. -/
@[expose]
def encodeBoolSatWitness (F : Type u) [Zero F] [One F] {m S : ℕ} (len : ℕ)
    (wit : BooleanCircuitSatWit m S) : Fin len → F :=
  fun idx ↦
    if hm : idx.val < m then
      boolToField F (wit.privInput ⟨idx.val, hm⟩)
    else if hS : idx.val - m < S then
      boolToField F (wit.transcript ⟨idx.val - m, hS⟩)
    else
      0

/-- On the first `m` coordinates (`idx < m`), `encodeBoolSatWitness` embeds `wit.privInput`. -/
theorem encodeBoolSatWitness_of_lt (F : Type u) [Zero F] [One F] {m S : ℕ} (len : ℕ)
    (wit : BooleanCircuitSatWit m S) (idx : Fin len) (hm : idx.val < m) :
    encodeBoolSatWitness F len wit idx = boolToField F (wit.privInput ⟨idx.val, hm⟩) := by
  rcases wit with ⟨priv, tr⟩
  simp [encodeBoolSatWitness, hm]

/-- On coordinates `m ≤ idx < m + S`, `encodeBoolSatWitness` embeds `wit.transcript`. -/
theorem encodeBoolSatWitness_of_ge_of_sub_lt (F : Type u) [Zero F] [One F] {m S : ℕ} (len : ℕ)
    (wit : BooleanCircuitSatWit m S) (idx : Fin len)
    (hm : ¬ idx.val < m) (hS : idx.val - m < S) :
    encodeBoolSatWitness F len wit idx =
      boolToField F (wit.transcript ⟨idx.val - m, hS⟩) := by
  rcases wit with ⟨priv, tr⟩
  simp [encodeBoolSatWitness, hm, hS]

/-- On trailing coordinates `m + S ≤ idx`, `encodeBoolSatWitness` equals `0`. -/
theorem encodeBoolSatWitness_of_ge_add (F : Type u) [Zero F] [One F] {m S : ℕ} (len : ℕ)
    (wit : BooleanCircuitSatWit m S) (idx : Fin len)
    (hm : ¬ idx.val < m) (hS : ¬ idx.val - m < S) :
    encodeBoolSatWitness F len wit idx = 0 := by
  rcases wit with ⟨priv, tr⟩
  simp [encodeBoolSatWitness, hm, hS]

/-- `encodeBoolSatWitness F len` is injective whenever `m + S ≤ len` and `(1 : F) ≠ 0`. -/
theorem encodeBoolSatWitness_injective (F : Type u) [Zero F] [One F] [NeZero (1 : F)]
    {m S len : ℕ} (hlen : m + S ≤ len) :
    Function.Injective (encodeBoolSatWitness F (m := m) (S := S) len) := by
  intro w₁ w₂ hEq
  ext i
  · have h := congrFun hEq ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_add_right m S) hlen)⟩
    rw [encodeBoolSatWitness_of_lt F len w₁ _ i.isLt,
      encodeBoolSatWitness_of_lt F len w₂ _ i.isLt] at h
    exact boolToField_injective F h
  · have hlt : m + i.val < len := lt_of_lt_of_le (Nat.add_lt_add_left i.isLt m) hlen
    have hnotm : ¬ m + i.val < m := Nat.not_lt.mpr (Nat.le_add_right m i.val)
    have hsub : m + i.val - m < S := by omega
    have h := congrFun hEq ⟨m + i.val, hlt⟩
    rw [encodeBoolSatWitness_of_ge_of_sub_lt F len w₁ _ hnotm hsub,
      encodeBoolSatWitness_of_ge_of_sub_lt F len w₂ _ hnotm hsub] at h
    have hidx : (⟨m + i.val - m, hsub⟩ : Fin S) = i := Fin.ext (by dsimp; omega)
    rw [hidx] at h
    exact boolToField_injective F h

-- Non-vacuity witness: a 1-gate De Morgan AND circuit satisfied by `pubInput = [true]` and
-- `privInput = [true]` with transcript `[true]` and claimed output `[true]`.
private example :
    ∃ (inst : BooleanCircuitSatInst 1 1 1 1) (wit : BooleanCircuitSatWit 1 1),
      BooleanCircuitSatRel inst wit := by
  let andLine : Line Boolean.signature 2 0 :=
    ⟨.and, fun i ↦ Wire.input ⟨i.val, i.isLt⟩⟩
  let prog : Program Boolean.signature 2 1 := Program.gate Program.empty andLine
  let circ : Circuit Boolean.signature 2 1 := ⟨prog, fun _ ↦ Wire.gate ⟨0, by decide⟩⟩
  let inst : BooleanCircuitSatInst 1 1 1 1 :=
    ⟨circ, rfl, fun _ ↦ true, fun _ ↦ true⟩
  let wit : BooleanCircuitSatWit 1 1 := ⟨fun _ ↦ true, fun _ ↦ true⟩
  refine ⟨inst, wit, ?_, ?_⟩
  · intro g
    fin_cases g
    decide
  · funext o
    fin_cases o
    decide

end PaperLib.Complexity
