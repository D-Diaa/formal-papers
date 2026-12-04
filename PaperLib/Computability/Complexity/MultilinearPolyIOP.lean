/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.MultilinearSumcheck
public import PaperLib.Computability.Complexity.BooleanCircuitSAT

import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Probability.PMF.UniformBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HyperPlonk Multilinear Polynomial IOP for Boolean Circuits

Under standard Lean axioms, this module builds on
`PaperLib.Computability.Complexity.BooleanCircuitSAT` and
`PaperLib.Computability.Complexity.MultilinearSumcheck` to formalize the HyperPlonk multilinear
polynomial IOP for De Morgan Boolean circuit satisfiability:

1. **PLONK arithmetization (`PlonkTable`, `compileBoolCircuitPlonk`, `honestPlonkCols`)**: compiles
   any `BooleanCircuitSatInst n m S kOut` (`N' = S + n + m + kOut ≤ 2 ^ ν`) into a `2 ^ ν`-row
   4-column PLONK constraint table `(W, A, B, C)` with exact completeness
   (`compileBoolCircuitPlonk_complete`) and soundness (`compileBoolCircuitPlonk_sound`).
2. **Binary-tree multilinear views (`treeTop`, `treeBot`, `treeEven`, `treeOdd`)**: links all four
   half/stride projections of a length-`2 ^ (ν + 1)` binary tree directly to multilinear evaluations
   at `(0, r)`, `(1, r)`, `(r, 0)`, and `(r, 1)`.
3. **HyperPlonk ZeroCheck + Grand-Product Polynomial IOP (`plonkPolyIOPAccepts`,
   `plonk_polyIOP_complete`, `plonk_polyIOP_soundness`)**: combines all gate, link, Booleanity,
   zero-padding, leaf, and internal-node constraints into a single degree-`5` ZeroCheck sumcheck
   with perfect completeness and soundness error at most `(8 * 2 ^ ν + 6 * ν + 7) / |F|`.

## Main definitions

* `PaperLib.Complexity.PlonkTable`, `PaperLib.Complexity.compileBoolCircuitPlonk`,
  `PaperLib.Complexity.honestPlonkCols`: 4-column PLONK arithmetization of Boolean circuits.
* `PaperLib.Complexity.treeTop`, `PaperLib.Complexity.treeBot`, `PaperLib.Complexity.treeEven`,
  `PaperLib.Complexity.treeOdd`: multilinear projections of binary grand-product trees.
* `PaperLib.Complexity.hyperPlonkGate`, `PaperLib.Complexity.hyperPlonkTables`,
  `PaperLib.Complexity.plonkPolyIOPAccepts`: unified degree-`5` HyperPlonk polynomial IOP.

## Main results

* `PaperLib.Complexity.compileBoolCircuitPlonk_complete`,
  `PaperLib.Complexity.compileBoolCircuitPlonk_sound`: completeness and soundness of PLONK
  compilation for `BooleanCircuitSatRel`.
* `PaperLib.Complexity.mleEval_treeTop`, `PaperLib.Complexity.mleEval_treeBot`,
  `PaperLib.Complexity.mleEval_treeEven`, `PaperLib.Complexity.mleEval_treeOdd`: multilinear
  evaluation identities for binary-tree projections.
* `PaperLib.Complexity.plonk_polyIOP_complete`, `PaperLib.Complexity.plonk_polyIOP_soundness`:
  perfect completeness and `(8 * 2 ^ ν + 6 * ν + 7) / |F|` soundness of the HyperPlonk polynomial
  IOP.

## References

* B. Chen, B. Bünz, D. Boneh, and Z. Zhang, *HyperPlonk: Plonk with linear-time prover and
  high-degree custom gates*, Advances in Cryptology – EUROCRYPT 2023, Part II, LNCS **14005**,
  Springer, 499–530, `doi:10.1007/978-3-031-30617-4_17`.
* A. Gabizon, Z. J. Williamson, and O. Ciobotaru, *PLONK: Permutations over Lagrange-bases for
  Oecumenical Noninteractive arguments of Knowledge*, IACR ePrint 2019/953.

## Tags

HyperPlonk, PLONK, ZeroCheck, polynomial IOP, Boolean circuits
-/

public section

open scoped BigOperators ENNReal
open Cslib.Circuits Cslib.Probability PaperLib.Coding

namespace PaperLib.Complexity

universe u

/-! ### 4. Compilation of `BooleanCircuitSatInst` into a PLONK Table and Polynomial IOP -/

/-- A `2 ^ ν`-row PLONK constraint table over `F` for 4 columns `(W, A, B, C)`. -/
@[ext]
structure PlonkTable (F : Type u) [CommRing F] (ν : ℕ) where
  /-- Gate multiplicative selector `qMul`. -/
  qMul : Fin (2 ^ ν) → F
  /-- Gate left-input selector `qA`. -/
  qA : Fin (2 ^ ν) → F
  /-- Gate right-input selector `qB`. -/
  qB : Fin (2 ^ ν) → F
  /-- Gate constant selector `qC`. -/
  qC : Fin (2 ^ ν) → F
  /-- Gate output-enable selector `qEn`. -/
  qEn : Fin (2 ^ ν) → F
  /-- Link selector enforcing `C = W` on gate rows. -/
  qLink : Fin (2 ^ ν) → F
  /-- Booleanity selector enforcing `W * (W - 1) = 0` on private input rows. -/
  qBool : Fin (2 ^ ν) → F
  /-- Zero-padding selector enforcing `W = 0` on trailing rows. -/
  qZero : Fin (2 ^ ν) → F
  /-- Wiring permutation on `Fin 4 × Fin (2 ^ ν)`. -/
  perm : Equiv.Perm (Fin 4 × Fin (2 ^ ν))

/-- Satisfiability of a `PlonkTable` by 4 columns `cols : Fin 4 → Fin (2 ^ ν) → F`
(`cols 0 = W`, `cols 1 = A`, `cols 2 = B`, `cols 3 = C`). -/
@[expose]
def PlonkTable.Satisfied {F : Type u} [CommRing F] {ν : ℕ} (T : PlonkTable F ν)
    (cols : Fin 4 → Fin (2 ^ ν) → F) : Prop :=
  (∀ x : Fin (2 ^ ν),
    T.qMul x * cols 1 x * cols 2 x + T.qA x * cols 1 x + T.qB x * cols 2 x + T.qC x -
      T.qEn x * cols 3 x = 0) ∧
  (∀ x : Fin (2 ^ ν), T.qLink x * (cols 3 x - cols 0 x) = 0) ∧
  (∀ x : Fin (2 ^ ν), T.qBool x * cols 0 x * (cols 0 x - 1) = 0) ∧
  (∀ x : Fin (2 ^ ν), T.qZero x * cols 0 x = 0) ∧
  (∀ p : Fin 4 × Fin (2 ^ ν), cols (T.perm p).1 (T.perm p).2 = cols p.1 p.2)

theorem PlonkTable.satisfied_iff {F : Type u} [CommRing F] {ν : ℕ} (T : PlonkTable F ν)
    (cols : Fin 4 → Fin (2 ^ ν) → F) :
    T.Satisfied cols ↔
      (∀ x, T.qMul x * cols 1 x * cols 2 x + T.qA x * cols 1 x + T.qB x * cols 2 x +
          T.qC x - T.qEn x * cols 3 x = 0) ∧
      (∀ x, T.qLink x * (cols 3 x - cols 0 x) = 0) ∧
      (∀ x, T.qBool x * cols 0 x * (cols 0 x - 1) = 0) ∧
      (∀ x, T.qZero x * cols 0 x = 0) ∧
      (∀ p : Fin 4 × Fin (2 ^ ν), cols (T.perm p).1 (T.perm p).2 = cols p.1 p.2) := Iff.rfl

private lemma boolInterp_const (b : Bool) (v : Fin 0 → Bool) :
    Boolean.interpretation (.const b) v = b := rfl
private lemma boolInterp_not (v : Fin 1 → Bool) : Boolean.interpretation .not v = !(v 0) := rfl
private lemma boolInterp_and (v : Fin 2 → Bool) :
    Boolean.interpretation .and v = (v 0 && v 1) := rfl
private lemma boolInterp_or (v : Fin 2 → Bool) :
    Boolean.interpretation .or v = (v 0 || v 1) := rfl

/-- Producer cell of a wire in `BooleanCircuitSatInst n m S kOut` inside `Fin 4 × Fin (2 ^ ν)`. -/
private def circuitWireProducer {n m S kOut ν : ℕ} (hN : S + n + m + kOut ≤ 2 ^ ν)
    (inst : BooleanCircuitSatInst n m S kOut)
    (w : Wire (n + m) inst.circuit.size) : Fin 4 × Fin (2 ^ ν) :=
  match w with
  | .input i =>
    if hi : i.val < n then
      (3, ⟨m + S + i.val, by omega⟩)
    else
      (0, ⟨i.val - n, by omega⟩)
  | .gate g => (0, ⟨m + g.val, by have := inst.size_eq; omega⟩)

/-- Left input wire of a De Morgan gate line (`none` for constants). -/
private def lineWireA {N S : ℕ} (line : Line Boolean.signature N S) : Option (Wire N S) :=
  match line with
  | ⟨.const _, _⟩ => none
  | ⟨.not, w⟩ => some (w 0)
  | ⟨.and, w⟩ => some (w 0)
  | ⟨.or, w⟩ => some (w 0)

/-- Right input wire of a De Morgan gate line (`some (w 1)` for `and`/`or`, else `none`). -/
private def lineWireB {N S : ℕ} (line : Line Boolean.signature N S) : Option (Wire N S) :=
  match line with
  | ⟨.const _, _⟩ => none
  | ⟨.not, _⟩ => none
  | ⟨.and, w⟩ => some (w 1)
  | ⟨.or, w⟩ => some (w 1)

/-- Source-pointer map for `BooleanCircuitSatInst n m S kOut`: maps consumer cells in columns
`1, 2` to producer cells in columns `0, 3`. -/
private def circuitWireSrc {n m S kOut ν : ℕ} (hN : S + n + m + kOut ≤ 2 ^ ν)
    (inst : BooleanCircuitSatInst n m S kOut) (p : Fin 4 × Fin (2 ^ ν)) :
    Option (Fin 4 × Fin (2 ^ ν)) :=
  match p.1.val with
  | 1 =>
    if hg : m ≤ p.2.val ∧ p.2.val < m + S then
      let g : Fin inst.circuit.size := ⟨p.2.val - m, by have := inst.size_eq; omega⟩
      (lineWireA (inst.circuit.program.lines g)).map (circuitWireProducer hN inst)
    else if ho : m + S + n ≤ p.2.val ∧ p.2.val < m + S + n + kOut then
      let o : Fin kOut := ⟨p.2.val - (m + S + n), by omega⟩
      some (circuitWireProducer hN inst (inst.circuit.outputs o))
    else none
  | 2 =>
    if hg : m ≤ p.2.val ∧ p.2.val < m + S then
      let g : Fin inst.circuit.size := ⟨p.2.val - m, by have := inst.size_eq; omega⟩
      (lineWireB (inst.circuit.program.lines g)).map (circuitWireProducer hN inst)
    else none
  | _ => none

private lemma circuitWireSrc_disj {n m S kOut ν : ℕ} (hN : S + n + m + kOut ≤ 2 ^ ν)
    (inst : BooleanCircuitSatInst n m S kOut) :
    ∀ x y, circuitWireSrc hN inst x = some y → circuitWireSrc hN inst y = none := by
  intro x y hxy
  have hy_col : y.1 = 0 ∨ y.1 = 3 := by
    have hprod : ∀ w : Wire (n + m) inst.circuit.size,
        (circuitWireProducer hN inst w).1 = 0 ∨ (circuitWireProducer hN inst w).1 = 3 := by
      intro w; cases w with
      | input i => dsimp [circuitWireProducer]; split_ifs <;> simp
      | gate g => simp [circuitWireProducer]
    unfold circuitWireSrc at hxy
    split at hxy
    · split_ifs at hxy with hg ho
      · simp only [Option.map_eq_some_iff] at hxy
        rcases hxy with ⟨w, _, rfl⟩
        exact hprod w
      · simp only [Option.some.injEq] at hxy; subst hxy; exact hprod _
    · split_ifs at hxy with hg
      · simp only [Option.map_eq_some_iff] at hxy
        rcases hxy with ⟨w, _, rfl⟩
        exact hprod w
    · simp only [reduceCtorEq] at hxy
  rcases hy_col with h | h <;> simp [circuitWireSrc, h]

/-- Compile `BooleanCircuitSatInst n m S kOut` into `PlonkTable F ν`
(`S + n + m + kOut ≤ 2 ^ ν`). -/
noncomputable def compileBoolCircuitPlonk (F : Type u) [CommRing F] {n m S kOut ν : ℕ}
    (hN : S + n + m + kOut ≤ 2 ^ ν) (inst : BooleanCircuitSatInst n m S kOut) :
    PlonkTable F ν where
  qMul r :=
    if hg : m ≤ r.val ∧ r.val < m + S then
      match (inst.circuit.program.lines ⟨r.val - m, by have := inst.size_eq; omega⟩).op with
      | .and => 1
      | .or => -1
      | _ => 0
    else 0
  qA r :=
    if hg : m ≤ r.val ∧ r.val < m + S then
      match (inst.circuit.program.lines ⟨r.val - m, by have := inst.size_eq; omega⟩).op with
      | .not => -1
      | .or => 1
      | _ => 0
    else if m + S + n ≤ r.val ∧ r.val < m + S + n + kOut then 1
    else 0
  qB r :=
    if hg : m ≤ r.val ∧ r.val < m + S then
      match (inst.circuit.program.lines ⟨r.val - m, by have := inst.size_eq; omega⟩).op with
      | .or => 1
      | _ => 0
    else 0
  qC r :=
    if hg : m ≤ r.val ∧ r.val < m + S then
      match (inst.circuit.program.lines ⟨r.val - m, by have := inst.size_eq; omega⟩).op with
      | .const true => 1
      | .not => 1
      | _ => 0
    else if hp : m + S ≤ r.val ∧ r.val < m + S + n then
      boolToField F (inst.pubInput ⟨r.val - (m + S), by omega⟩)
    else if ho : m + S + n ≤ r.val ∧ r.val < m + S + n + kOut then
      -boolToField F (inst.claimedOutput ⟨r.val - (m + S + n), by omega⟩)
    else 0
  qEn r :=
    if (m ≤ r.val ∧ r.val < m + S) ∨ (m + S ≤ r.val ∧ r.val < m + S + n) then 1 else 0
  qLink r := if m ≤ r.val ∧ r.val < m + S then 1 else 0
  qBool r := if r.val < m then 1 else 0
  qZero r := if m + S ≤ r.val then 1 else 0
  perm := starCyclePerm (circuitWireSrc hN inst) (circuitWireSrc_disj hN inst)

/-- Honest 4-column witness assignment `(W, A, B, C)` for `compileBoolCircuitPlonk` given a
satisfying `BooleanCircuitSatWit`. -/
def honestPlonkCols (F : Type u) [CommRing F] {n m S kOut ν : ℕ}
    (_hN : S + n + m + kOut ≤ 2 ^ ν) (inst : BooleanCircuitSatInst n m S kOut)
    (wit : BooleanCircuitSatWit m S) : Fin 4 → Fin (2 ^ ν) → F :=
  let wireVal (w : Wire (n + m) inst.circuit.size) : F :=
    match w with
    | .input i =>
      if hi : i.val < n then boolToField F (inst.pubInput ⟨i.val, hi⟩)
      else boolToField F (wit.privInput ⟨i.val - n, by omega⟩)
    | .gate g => boolToField F (wit.transcript ⟨g.val, by have := inst.size_eq; omega⟩)
  fun c r ↦
    match c.val with
    | 0 =>
      if hlt : r.val < S + n + m + kOut then
        encodeBoolSatWitness F (S + n + m + kOut) wit ⟨r.val, hlt⟩
      else 0
    | 1 =>
      if hg : m ≤ r.val ∧ r.val < m + S then
        let g : Fin inst.circuit.size := ⟨r.val - m, by have := inst.size_eq; omega⟩
        match lineWireA (inst.circuit.program.lines g) with
        | none => 0
        | some w => wireVal w
      else if ho : m + S + n ≤ r.val ∧ r.val < m + S + n + kOut then
        wireVal (inst.circuit.outputs ⟨r.val - (m + S + n), by omega⟩)
      else 0
    | 2 =>
      if hg : m ≤ r.val ∧ r.val < m + S then
        let g : Fin inst.circuit.size := ⟨r.val - m, by have := inst.size_eq; omega⟩
        match lineWireB (inst.circuit.program.lines g) with
        | none => 0
        | some w => wireVal w
      else 0
    | _ =>
      if hg : m ≤ r.val ∧ r.val < m + S then
        boolToField F (wit.transcript ⟨r.val - m, by omega⟩)
      else if hp : m + S ≤ r.val ∧ r.val < m + S + n then
        boolToField F (inst.pubInput ⟨r.val - (m + S), by omega⟩)
      else 0

/-- Column `0` of `honestPlonkCols` is the zero-padded `encodeBoolSatWitness` vector. -/
theorem honestPlonkCols_zero (F : Type u) [CommRing F] {n m S kOut ν : ℕ}
    (hN : S + n + m + kOut ≤ 2 ^ ν) (inst : BooleanCircuitSatInst n m S kOut)
    (wit : BooleanCircuitSatWit m S) (r : Fin (2 ^ ν)) :
    honestPlonkCols F hN inst wit 0 r =
      if hlt : r.val < S + n + m + kOut then
        encodeBoolSatWitness F (S + n + m + kOut) wit ⟨r.val, hlt⟩
      else 0 := by simp [honestPlonkCols]

private lemma wireVal_eq_trace {F : Type u} [CommRing F] {n m S kOut : ℕ}
    (inst : BooleanCircuitSatInst n m S kOut) (wit : BooleanCircuitSatWit m S)
    (hrel : BooleanCircuitSatRel inst wit) (w : Wire (n + m) inst.circuit.size) :
    (match w with
      | .input i =>
        if hi : i.val < n then boolToField F (inst.pubInput ⟨i.val, hi⟩)
        else boolToField F (wit.privInput ⟨i.val - n, by omega⟩)
      | .gate g => boolToField F (wit.transcript ⟨g.val, by have := inst.size_eq; omega⟩)) =
      boolToField F (inst.circuit.program.trace Boolean.interpretation
        (Fin.append inst.pubInput wit.privInput) w) := by
  cases w with
  | input i =>
    dsimp [Program.trace]
    by_cases hi : i.val < n
    · simp only [hi, ↓reduceDIte]
      have hcast : i = Fin.castAdd m ⟨i.val, hi⟩ := by ext; rfl
      have h1 : Fin.append inst.pubInput wit.privInput i = inst.pubInput ⟨i.val, hi⟩ := by
        conv_lhs => rw [hcast]
        rw [Fin.append_left]
      rw [h1]
    · simp only [hi, ↓reduceDIte]
      have hcast : i = Fin.natAdd n ⟨i.val - n, by omega⟩ := by ext; dsimp; omega
      have h1 : Fin.append inst.pubInput wit.privInput i =
          wit.privInput ⟨i.val - n, by omega⟩ := by
        conv_lhs => rw [hcast]
        rw [Fin.append_right]
      rw [h1]
  | gate g =>
    have hcast : (⟨g.val, by have := inst.size_eq; omega⟩ : Fin S) = Fin.cast inst.size_eq g := rfl
    simpa [Program.trace, hcast] using (congrArg (boolToField F) (hrel.1 g)).symm

/-- **Completeness of PLONK compilation**: any satisfying `(inst, wit)` makes
`honestPlonkCols F hN inst wit` satisfy `compileBoolCircuitPlonk F hN inst`. -/
theorem compileBoolCircuitPlonk_complete {F : Type u} [CommRing F] {n m S kOut ν : ℕ}
    (hN : S + n + m + kOut ≤ 2 ^ ν) (inst : BooleanCircuitSatInst n m S kOut)
    (wit : BooleanCircuitSatWit m S) (hrel : BooleanCircuitSatRel inst wit) :
    (compileBoolCircuitPlonk F hN inst).Satisfied (honestPlonkCols F hN inst wit) := by
  let cols := honestPlonkCols F hN inst wit
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r
    by_cases hg : m ≤ r.val ∧ r.val < m + S
    · let g : Fin inst.circuit.size := ⟨r.val - m, by have := inst.size_eq; omega⟩
      have hline_eval := Program.lines_eval inst.circuit.program Boolean.interpretation
        (Fin.append inst.pubInput wit.privInput) g
      have htr_g : inst.circuit.program.eval Boolean.interpretation
          (Fin.append inst.pubInput wit.privInput) g =
          wit.transcript ⟨r.val - m, by omega⟩ := hrel.1 g
      have hline_eq : (inst.circuit.program.lines g).eval Boolean.interpretation
          (Fin.append inst.pubInput wit.privInput)
          (inst.circuit.program.eval Boolean.interpretation
            (Fin.append inst.pubInput wit.privInput)) =
          wit.transcript ⟨r.val - m, by omega⟩ := hline_eval.trans htr_g
      have hC : cols 3 r = boolToField F (wit.transcript ⟨r.val - m, by omega⟩) := by
        simp [cols, honestPlonkCols, hg]
      have hline_def : (inst.circuit.program.lines g).eval Boolean.interpretation
          (Fin.append inst.pubInput wit.privInput)
          (inst.circuit.program.eval Boolean.interpretation
            (Fin.append inst.pubInput wit.privInput)) =
          Boolean.interpretation (inst.circuit.program.lines g).op
            (fun a ↦ inst.circuit.program.trace Boolean.interpretation
              (Fin.append inst.pubInput wit.privInput)
              ((inst.circuit.program.lines g).wires a)) := rfl
      rw [hline_def] at hline_eq
      rcases hline : inst.circuit.program.lines g with ⟨op, wires⟩
      rw [hline] at hline_eq
      have hline_r : inst.circuit.program.lines ⟨r.val - m, by have := inst.size_eq; omega⟩ =
          ⟨op, wires⟩ := hline
      cases op with
      | const b =>
        dsimp only [cols] at hC
        cases b <;>
          simp [compileBoolCircuitPlonk, hg.1, hg.2, hline_r, hC, ← hline_eq, boolInterp_const]
      | not =>
        have hA : honestPlonkCols F hN inst wit 1 r = boolToField F
            (inst.circuit.program.trace Boolean.interpretation
              (Fin.append inst.pubInput wit.privInput) (wires 0)) := by
          dsimp only [honestPlonkCols]
          simp only [hg.1, hg.2, and_self, ↓reduceDIte]
          rw [hline_r]
          exact wireVal_eq_trace (F := F) inst wit hrel (wires 0)
        dsimp only [cols] at hC
        simp only [compileBoolCircuitPlonk, hg.1, hg.2, and_self, hline_r, true_or, ↓reduceDIte,
          ↓reduceIte, zero_mul, neg_mul, one_mul, zero_add, add_zero, hA, hC, ← hline_eq,
          boolInterp_not]
        cases inst.circuit.program.trace Boolean.interpretation
          (Fin.append inst.pubInput wit.privInput) (wires 0) <;> simp
      | and =>
        have hA : honestPlonkCols F hN inst wit 1 r = boolToField F
            (inst.circuit.program.trace Boolean.interpretation
              (Fin.append inst.pubInput wit.privInput) (wires 0)) := by
          dsimp only [honestPlonkCols]
          simp only [hg.1, hg.2, and_self, ↓reduceDIte]
          rw [hline_r]
          exact wireVal_eq_trace (F := F) inst wit hrel (wires 0)
        have hB : honestPlonkCols F hN inst wit 2 r = boolToField F
            (inst.circuit.program.trace Boolean.interpretation
              (Fin.append inst.pubInput wit.privInput) (wires 1)) := by
          dsimp only [honestPlonkCols]
          simp only [hg.1, hg.2, and_self, ↓reduceDIte]
          rw [hline_r]
          exact wireVal_eq_trace (F := F) inst wit hrel (wires 1)
        dsimp only [cols] at hC
        simp only [compileBoolCircuitPlonk, hg.1, hg.2, and_self, hline_r, true_or, ↓reduceDIte,
          ↓reduceIte, one_mul, zero_mul, add_zero, hA, hB, hC, ← hline_eq, boolInterp_and]
        cases inst.circuit.program.trace Boolean.interpretation
          (Fin.append inst.pubInput wit.privInput) (wires 0) <;>
        cases inst.circuit.program.trace Boolean.interpretation
          (Fin.append inst.pubInput wit.privInput) (wires 1) <;> simp
      | or =>
        have hA : honestPlonkCols F hN inst wit 1 r = boolToField F
            (inst.circuit.program.trace Boolean.interpretation
              (Fin.append inst.pubInput wit.privInput) (wires 0)) := by
          dsimp only [honestPlonkCols]
          simp only [hg.1, hg.2, and_self, ↓reduceDIte]
          rw [hline_r]
          exact wireVal_eq_trace (F := F) inst wit hrel (wires 0)
        have hB : honestPlonkCols F hN inst wit 2 r = boolToField F
            (inst.circuit.program.trace Boolean.interpretation
              (Fin.append inst.pubInput wit.privInput) (wires 1)) := by
          dsimp only [honestPlonkCols]
          simp only [hg.1, hg.2, and_self, ↓reduceDIte]
          rw [hline_r]
          exact wireVal_eq_trace (F := F) inst wit hrel (wires 1)
        dsimp only [cols] at hC
        simp only [compileBoolCircuitPlonk, hg.1, hg.2, and_self, hline_r, true_or, ↓reduceDIte,
          ↓reduceIte, neg_mul, one_mul, add_zero, hA, hB, hC, ← hline_eq, boolInterp_or]
        cases inst.circuit.program.trace Boolean.interpretation
          (Fin.append inst.pubInput wit.privInput) (wires 0) <;>
        cases inst.circuit.program.trace Boolean.interpretation
          (Fin.append inst.pubInput wit.privInput) (wires 1) <;> simp
    · by_cases hp : m + S ≤ r.val ∧ r.val < m + S + n
      · have hnoto : ¬ (m + S + n ≤ r.val ∧ r.val < m + S + n + kOut) := by omega
        simp [compileBoolCircuitPlonk, honestPlonkCols, hg, hp, hnoto]
      · by_cases ho : m + S + n ≤ r.val ∧ r.val < m + S + n + kOut
        · let o : Fin kOut := ⟨r.val - (m + S + n), by omega⟩
          have hout := congrFun hrel.2 o
          have hA : honestPlonkCols F hN inst wit 1 r = boolToField F (inst.claimedOutput o) := by
            have h1 := wireVal_eq_trace (F := F) inst wit hrel (inst.circuit.outputs o)
            have h2 : inst.circuit.program.trace Boolean.interpretation
                (Fin.append inst.pubInput wit.privInput) (inst.circuit.outputs o) =
                inst.claimedOutput o := hout
            rw [h2] at h1
            simpa [honestPlonkCols, hg, ho] using h1
          simp [compileBoolCircuitPlonk, hg, hp, ho, hA, o]
        · simp [compileBoolCircuitPlonk, hg, hp, ho]
  · intro r
    by_cases hg : m ≤ r.val ∧ r.val < m + S
    · have hlt : r.val < S + n + m + kOut := by omega
      have hnotm : ¬ r.val < m := by omega
      have hS : r.val - m < S := by omega
      simp [compileBoolCircuitPlonk, honestPlonkCols, hg, hlt,
        encodeBoolSatWitness_of_ge_of_sub_lt F (S + n + m + kOut) wit ⟨r.val, hlt⟩ hnotm hS]
    · simp [compileBoolCircuitPlonk, hg]
  · intro r
    by_cases hm : r.val < m
    · have hlt : r.val < S + n + m + kOut := by omega
      simp only [compileBoolCircuitPlonk, honestPlonkCols, hm, hlt, ↓reduceDIte, ↓reduceIte,
        encodeBoolSatWitness_of_lt F (S + n + m + kOut) wit ⟨r.val, hlt⟩ hm, Fin.val_zero,
        one_mul]
      cases wit.privInput ⟨r.val, hm⟩ <;> simp
    · simp [compileBoolCircuitPlonk, hm]
  · intro r
    by_cases hz : m + S ≤ r.val
    · by_cases hlt : r.val < S + n + m + kOut
      · have hnotm : ¬ r.val < m := by omega
        have hnotS : ¬ r.val - m < S := by omega
        simp [compileBoolCircuitPlonk, honestPlonkCols, hz, hlt,
          encodeBoolSatWitness_of_ge_add F (S + n + m + kOut) wit ⟨r.val, hlt⟩ hnotm hnotS]
      · simp [compileBoolCircuitPlonk, honestPlonkCols, hz, hlt]
    · simp [compileBoolCircuitPlonk, hz]
  · change ∀ p : Fin 4 × Fin (2 ^ ν),
      cols ((compileBoolCircuitPlonk F hN inst).perm p).1
        ((compileBoolCircuitPlonk F hN inst).perm p).2 = cols p.1 p.2
    dsimp only [compileBoolCircuitPlonk]
    rw [forall_val_starCyclePerm_iff (val := fun p : Fin 4 × Fin (2 ^ ν) ↦ cols p.1 p.2)]
    intro x y hxy
    have hwire_eq : ∀ w : Wire (n + m) inst.circuit.size,
        (match w with
          | .input i =>
            if hi : i.val < n then boolToField F (inst.pubInput ⟨i.val, hi⟩)
            else boolToField F (wit.privInput ⟨i.val - n, by omega⟩)
          | .gate g => boolToField F (wit.transcript ⟨g.val, by have := inst.size_eq; omega⟩)) =
        cols (circuitWireProducer hN inst w).1 (circuitWireProducer hN inst w).2 := fun w ↦ by
      cases w with
      | input i =>
        by_cases hi : i.val < n
        · simp only [circuitWireProducer, hi, ↓reduceDIte, cols, honestPlonkCols]
          have hp : m + S ≤ m + S + i.val ∧ m + S + i.val < m + S + n := by omega
          simp [hp]
        · simp only [circuitWireProducer, hi, ↓reduceDIte, cols, honestPlonkCols, Fin.val_zero]
          have hlt1 : i.val - n < S + n + m + kOut := by omega
          have hlt2 : i.val - n < m := by omega
          simp [hlt1,
            encodeBoolSatWitness_of_lt F (S + n + m + kOut) wit ⟨i.val - n, hlt1⟩ hlt2]
      | gate g =>
        simp only [circuitWireProducer, cols, honestPlonkCols, Fin.val_zero]
        have hlt1 : m + g.val < S + n + m + kOut := by have := inst.size_eq; omega
        have hnotm : ¬ (m + g.val < m) := by omega
        have hS : m + g.val - m < S := by have := inst.size_eq; omega
        simp [hlt1,
          encodeBoolSatWitness_of_ge_of_sub_lt F (S + n + m + kOut) wit ⟨m + g.val, hlt1⟩
            hnotm hS]
    unfold circuitWireSrc at hxy
    split at hxy
    · rename_i hcol1
      by_cases hg : m ≤ x.2.val ∧ x.2.val < m + S
      · simp only [hg.1, hg.2, and_self, ↓reduceDIte] at hxy
        rcases hline : inst.circuit.program.lines ⟨x.2.val - m, by have := inst.size_eq; omega⟩
          with ⟨op, wires⟩
        dsimp only [cols, honestPlonkCols]
        rw [hcol1]
        simp only [hg.1, hg.2, and_self, ↓reduceDIte]
        rw [hline] at hxy ⊢
        cases op with
        | const _ => simp only [lineWireA, Option.map_none, reduceCtorEq] at hxy
        | not | and | or =>
          simp only [lineWireA, Option.map_some, Option.some.injEq] at hxy
          subst hxy; exact hwire_eq _
      · simp only [hg, ↓reduceDIte] at hxy
        by_cases ho : m + S + n ≤ x.2.val ∧ x.2.val < m + S + n + kOut
        · simp only [ho.1, ho.2, and_self, ↓reduceDIte, Option.some.injEq] at hxy
          subst hxy
          dsimp only [cols, honestPlonkCols]
          rw [hcol1]
          simp only [hg, ho.1, ho.2, and_self, ↓reduceDIte]
          exact hwire_eq _
        · simp [ho] at hxy
    · rename_i hcol2
      by_cases hg : m ≤ x.2.val ∧ x.2.val < m + S
      · simp only [hg.1, hg.2, and_self, ↓reduceDIte] at hxy
        rcases hline : inst.circuit.program.lines ⟨x.2.val - m, by have := inst.size_eq; omega⟩
          with ⟨op, wires⟩
        dsimp only [cols, honestPlonkCols]
        rw [hcol2]
        simp only [hg.1, hg.2, and_self, ↓reduceDIte]
        rw [hline] at hxy ⊢
        cases op with
        | const _ | not => simp only [lineWireB, Option.map_none, reduceCtorEq] at hxy
        | and | or =>
          simp only [lineWireB, Option.map_some, Option.some.injEq] at hxy
          subst hxy; exact hwire_eq _
      · simp [hg] at hxy
    · simp at hxy

/-- **Soundness of PLONK compilation**: if 4 columns `cols` satisfy
`compileBoolCircuitPlonk F hN inst` over a field `F`, then `cols 0` (the witness column `W`)
restricted to `Fin (S + n + m + kOut)` equals `encodeBoolSatWitness F (S + n + m + kOut) wit`
for a genuine witness `wit` of `BooleanCircuitSatRel inst wit` (vanishing beyond
`S + n + m + kOut`). -/
theorem compileBoolCircuitPlonk_sound {F : Type u} [Field F]
    {n m S kOut ν : ℕ} (hN : S + n + m + kOut ≤ 2 ^ ν)
    (inst : BooleanCircuitSatInst n m S kOut)
    (cols : Fin 4 → Fin (2 ^ ν) → F)
    (hsat : (compileBoolCircuitPlonk F hN inst).Satisfied cols) :
    ∃ wit : BooleanCircuitSatWit m S,
      BooleanCircuitSatRel inst wit ∧
      ∀ r : Fin (2 ^ ν),
        cols 0 r =
          if hlt : r.val < S + n + m + kOut then
            encodeBoolSatWitness F (S + n + m + kOut) wit ⟨r.val, hlt⟩
          else 0 := by
  classical
  obtain ⟨hgate, hlink, hbool, hzero, hperm⟩ := hsat
  have hsrc : ∀ x y, circuitWireSrc hN inst x = some y → cols x.1 x.2 = cols y.1 y.2 :=
    (forall_val_starCyclePerm_iff (circuitWireSrc hN inst) (circuitWireSrc_disj hN inst)
      (fun p ↦ cols p.1 p.2)).mp hperm
  let priv : Fin m → Bool := fun j ↦ decide (cols 0 ⟨j.val, by omega⟩ = 1)
  have hpriv_eq : ∀ j : Fin m, cols 0 ⟨j.val, by omega⟩ = boolToField F (priv j) := by
    intro j
    have hb := hbool ⟨j.val, by omega⟩
    simp only [compileBoolCircuitPlonk, j.isLt, ↓reduceIte, one_mul] at hb
    rcases mul_eq_zero.mp hb with h0 | h1
    · simp [priv, h0]
    · have h1' : cols 0 ⟨j.val, by omega⟩ = 1 := sub_eq_zero.mp h1
      simp [priv, h1']
  have hpub_eq : ∀ i : Fin n,
      cols 3 ⟨m + S + i.val, by omega⟩ = boolToField F (inst.pubInput i) := by
    intro i
    have hg := hgate ⟨m + S + i.val, by omega⟩
    have hnotg : ¬ (m ≤ m + S + i.val ∧ m + S + i.val < m + S) := by omega
    have hp : m + S ≤ m + S + i.val ∧ m + S + i.val < m + S + n := by omega
    have hnoto : ¬ (m + S + n ≤ m + S + i.val ∧ m + S + i.val < m + S + n + kOut) := by omega
    simp only [compileBoolCircuitPlonk, hnotg, hp, hnoto, ↓reduceDIte, ↓reduceIte,
      zero_mul, zero_add] at hg
    have hsub : m + S + i.val - (m + S) = i.val := by omega
    simpa [hsub] using (sub_eq_zero.mp hg).symm
  have htr_bool : ∀ (g : Fin inst.circuit.size),
      cols 0 ⟨m + g.val, by have := inst.size_eq; omega⟩ =
        boolToField F (inst.circuit.program.eval Boolean.interpretation
          (Fin.append inst.pubInput priv) g) := by
    have hall : ∀ (k : ℕ) (hk : k < inst.circuit.size),
        cols 0 ⟨m + k, by have := inst.size_eq; omega⟩ =
          boolToField F (inst.circuit.program.eval Boolean.interpretation
            (Fin.append inst.pubInput priv) ⟨k, hk⟩) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        let g : Fin inst.circuit.size := ⟨k, hk⟩
        have hwire_ok : ∀ (w : Wire (n + m) inst.circuit.size),
            (∀ g' : Fin inst.circuit.size, w = .gate g' → g'.val < k) →
            cols (circuitWireProducer hN inst w).1 (circuitWireProducer hN inst w).2 =
            boolToField F (inst.circuit.program.trace Boolean.interpretation
              (Fin.append inst.pubInput priv) w) := by
          intro w hwlt
          cases w with
          | input i =>
            dsimp [circuitWireProducer, Program.trace]
            by_cases hi : i.val < n
            · simp only [hi, ↓reduceDIte]
              have hcast : i = Fin.castAdd m ⟨i.val, hi⟩ := by ext; rfl
              have h1 : Fin.append inst.pubInput priv i = inst.pubInput ⟨i.val, hi⟩ := by
                conv_lhs => rw [hcast]
                rw [Fin.append_left]
              rw [h1]
              exact hpub_eq ⟨i.val, hi⟩
            · simp only [hi, ↓reduceDIte]
              have hcast : i = Fin.natAdd n ⟨i.val - n, by omega⟩ := by ext; dsimp; omega
              have h1 : Fin.append inst.pubInput priv i = priv ⟨i.val - n, by omega⟩ := by
                conv_lhs => rw [hcast]
                rw [Fin.append_right]
              rw [h1]
              exact hpriv_eq ⟨i.val - n, by omega⟩
          | gate g' =>
            simpa [circuitWireProducer, Program.trace] using ih g'.val (hwlt g' rfl) g'.isLt
        have hlt_wires : ∀ (a : Fin (Boolean.signature.Arity (inst.circuit.program.lines g).op))
            (g' : Fin inst.circuit.size),
            (inst.circuit.program.lines g).wires a = .gate g' → g'.val < k :=
          fun a g' hEq ↦ Program.lt_of_lines_wires_eq_gate inst.circuit.program g a g' hEq
        have hlk := hlink ⟨m + k, by have := inst.size_eq; omega⟩
        have hgr : m ≤ m + k ∧ m + k < m + S := by have := inst.size_eq; omega
        simp only [compileBoolCircuitPlonk, hgr.1, hgr.2, and_self, ↓reduceIte, one_mul] at hlk
        have hC_eq_W : cols 3 ⟨m + k, by have := inst.size_eq; omega⟩ =
            cols 0 ⟨m + k, by have := inst.size_eq; omega⟩ := sub_eq_zero.mp hlk
        have hge := hgate ⟨m + k, by have := inst.size_eq; omega⟩
        have hline_eval := Program.lines_eval inst.circuit.program Boolean.interpretation
          (Fin.append inst.pubInput priv) g
        rw [← hC_eq_W, ← hline_eval]
        have hsubk : m + k - m = k := by omega
        have hg_eq : (⟨m + k - m, by have := inst.size_eq; omega⟩ : Fin inst.circuit.size) = g :=
          Fin.ext hsubk
        have hline_def : (inst.circuit.program.lines g).eval Boolean.interpretation
            (Fin.append inst.pubInput priv)
            (inst.circuit.program.eval Boolean.interpretation (Fin.append inst.pubInput priv)) =
            Boolean.interpretation (inst.circuit.program.lines g).op
              (fun a ↦ inst.circuit.program.trace Boolean.interpretation
                (Fin.append inst.pubInput priv) ((inst.circuit.program.lines g).wires a)) := rfl
        rw [hline_def]
        rcases hline : inst.circuit.program.lines g with ⟨op, wires⟩
        have hlt_w : ∀ (a : Fin (Boolean.signature.Arity op)) (g' : Fin inst.circuit.size),
            wires a = .gate g' → g'.val < k := by
          intro a g' hEq
          rw [hline] at hlt_wires
          exact hlt_wires a g' hEq
        have hline_mk : inst.circuit.program.lines ⟨m + k - m, by have := inst.size_eq; omega⟩ =
            ⟨op, wires⟩ := by rw [hg_eq, hline]
        cases op with
        | const b =>
          simp only [compileBoolCircuitPlonk, hgr.1, hgr.2, and_self, hline_mk, true_or,
            ↓reduceDIte, ↓reduceIte, zero_mul, zero_add, one_mul] at hge
          cases b
          · simpa [boolInterp_const] using (neg_eq_zero.mp (by simpa using hge))
          · simpa [boolInterp_const] using (sub_eq_zero.mp hge).symm
        | not =>
          have hsrcA := hsrc (1, ⟨m + k, by have := inst.size_eq; omega⟩)
            (circuitWireProducer hN inst (wires 0))
            (by dsimp only [circuitWireSrc]; simp only [hgr.1, hgr.2, and_self, ↓reduceDIte]
                rw [hline_mk]; rfl)
          have hA : cols 1 ⟨m + k, by have := inst.size_eq; omega⟩ =
              boolToField F (inst.circuit.program.trace Boolean.interpretation
                (Fin.append inst.pubInput priv) (wires 0)) :=
            hsrcA.trans (hwire_ok _ (hlt_w 0))
          simp only [compileBoolCircuitPlonk, hgr.1, hgr.2, and_self, hline_mk, true_or,
            ↓reduceDIte, ↓reduceIte, zero_mul, neg_mul, one_mul, zero_add, add_zero] at hge
          rw [hA] at hge
          have hC : cols 3 ⟨m + k, by have := inst.size_eq; omega⟩ =
              1 - boolToField F (inst.circuit.program.trace Boolean.interpretation
                (Fin.append inst.pubInput priv) (wires 0)) := by
            linear_combination -hge
          rw [hC, boolInterp_not]
          cases inst.circuit.program.trace Boolean.interpretation (Fin.append inst.pubInput priv)
            (wires 0) <;> simp
        | and =>
          have hsrcA := hsrc (1, ⟨m + k, by have := inst.size_eq; omega⟩)
            (circuitWireProducer hN inst (wires 0))
            (by dsimp only [circuitWireSrc]; simp only [hgr.1, hgr.2, and_self, ↓reduceDIte]
                rw [hline_mk]; rfl)
          have hsrcB := hsrc (2, ⟨m + k, by have := inst.size_eq; omega⟩)
            (circuitWireProducer hN inst (wires 1))
            (by dsimp only [circuitWireSrc]; simp only [hgr.1, hgr.2, and_self, ↓reduceDIte]
                rw [hline_mk]; rfl)
          have hA : cols 1 ⟨m + k, by have := inst.size_eq; omega⟩ =
              boolToField F (inst.circuit.program.trace Boolean.interpretation
                (Fin.append inst.pubInput priv) (wires 0)) :=
            hsrcA.trans (hwire_ok _ (hlt_w 0))
          have hB : cols 2 ⟨m + k, by have := inst.size_eq; omega⟩ =
              boolToField F (inst.circuit.program.trace Boolean.interpretation
                (Fin.append inst.pubInput priv) (wires 1)) :=
            hsrcB.trans (hwire_ok _ (hlt_w 1))
          simp only [compileBoolCircuitPlonk, hgr.1, hgr.2, and_self, hline_mk, true_or,
            ↓reduceDIte, ↓reduceIte, one_mul, zero_mul, add_zero] at hge
          rw [hA, hB] at hge
          have hC : cols 3 ⟨m + k, by have := inst.size_eq; omega⟩ =
              boolToField F (inst.circuit.program.trace Boolean.interpretation
                (Fin.append inst.pubInput priv) (wires 0)) *
              boolToField F (inst.circuit.program.trace Boolean.interpretation
                (Fin.append inst.pubInput priv) (wires 1)) := by
            linear_combination -hge
          rw [hC, boolInterp_and]
          cases inst.circuit.program.trace Boolean.interpretation (Fin.append inst.pubInput priv)
            (wires 0) <;>
          cases inst.circuit.program.trace Boolean.interpretation (Fin.append inst.pubInput priv)
            (wires 1) <;> simp
        | or =>
          have hsrcA := hsrc (1, ⟨m + k, by have := inst.size_eq; omega⟩)
            (circuitWireProducer hN inst (wires 0))
            (by dsimp only [circuitWireSrc]; simp only [hgr.1, hgr.2, and_self, ↓reduceDIte]
                rw [hline_mk]; rfl)
          have hsrcB := hsrc (2, ⟨m + k, by have := inst.size_eq; omega⟩)
            (circuitWireProducer hN inst (wires 1))
            (by dsimp only [circuitWireSrc]; simp only [hgr.1, hgr.2, and_self, ↓reduceDIte]
                rw [hline_mk]; rfl)
          have hA : cols 1 ⟨m + k, by have := inst.size_eq; omega⟩ =
              boolToField F (inst.circuit.program.trace Boolean.interpretation
                (Fin.append inst.pubInput priv) (wires 0)) :=
            hsrcA.trans (hwire_ok _ (hlt_w 0))
          have hB : cols 2 ⟨m + k, by have := inst.size_eq; omega⟩ =
              boolToField F (inst.circuit.program.trace Boolean.interpretation
                (Fin.append inst.pubInput priv) (wires 1)) :=
            hsrcB.trans (hwire_ok _ (hlt_w 1))
          simp only [compileBoolCircuitPlonk, hgr.1, hgr.2, and_self, hline_mk, true_or,
            ↓reduceDIte, ↓reduceIte, neg_mul, one_mul, add_zero] at hge
          rw [hA, hB] at hge
          have hC : cols 3 ⟨m + k, by have := inst.size_eq; omega⟩ =
              boolToField F (inst.circuit.program.trace Boolean.interpretation
                (Fin.append inst.pubInput priv) (wires 0)) +
              boolToField F (inst.circuit.program.trace Boolean.interpretation
                (Fin.append inst.pubInput priv) (wires 1)) -
              boolToField F (inst.circuit.program.trace Boolean.interpretation
                (Fin.append inst.pubInput priv) (wires 0)) *
              boolToField F (inst.circuit.program.trace Boolean.interpretation
                (Fin.append inst.pubInput priv) (wires 1)) := by
            linear_combination -hge
          rw [hC, boolInterp_or]
          cases inst.circuit.program.trace Boolean.interpretation (Fin.append inst.pubInput priv)
            (wires 0) <;>
          cases inst.circuit.program.trace Boolean.interpretation (Fin.append inst.pubInput priv)
            (wires 1) <;> simp
    exact fun g ↦ hall g.val g.isLt
  let tr : Fin S → Bool := fun g ↦
    inst.circuit.program.eval Boolean.interpretation (Fin.append inst.pubInput priv)
      (Fin.cast inst.size_eq.symm g)
  refine ⟨⟨priv, tr⟩, ⟨?_, ?_⟩, ?_⟩
  · intro g; simp [tr]
  · funext o
    have hwire_all : ∀ w : Wire (n + m) inst.circuit.size,
        cols (circuitWireProducer hN inst w).1 (circuitWireProducer hN inst w).2 =
        boolToField F (inst.circuit.program.trace Boolean.interpretation
          (Fin.append inst.pubInput priv) w) := by
      intro w; cases w with
      | input i =>
        dsimp [circuitWireProducer, Program.trace]
        by_cases hi : i.val < n
        · simp only [hi, ↓reduceDIte]
          have h1 := Fin.append_left inst.pubInput priv ⟨i.val, hi⟩
          rw [show Fin.castAdd m ⟨i.val, hi⟩ = i from Fin.ext rfl] at h1
          rw [h1]; exact hpub_eq ⟨i.val, hi⟩
        · simp only [hi, ↓reduceDIte]
          have h1 := Fin.append_right inst.pubInput priv ⟨i.val - n, by omega⟩
          rw [show Fin.natAdd n ⟨i.val - n, by omega⟩ = i from Fin.ext (by dsimp; omega)] at h1
          rw [h1]; exact hpriv_eq ⟨i.val - n, by omega⟩
      | gate g => simpa [circuitWireProducer, Program.trace] using htr_bool g
    have hsrcO := hsrc (1, ⟨m + S + n + o.val, by omega⟩)
      (circuitWireProducer hN inst (inst.circuit.outputs o)) (by
        have hnotg : ¬ (m ≤ m + S + n + o.val ∧ m + S + n + o.val < m + S) := by omega
        have ho : m + S + n ≤ m + S + n + o.val ∧ m + S + n + o.val < m + S + n + kOut := by omega
        simp [circuitWireSrc, hnotg, ho])
    have hgo := hgate ⟨m + S + n + o.val, by omega⟩
    have hnotg : ¬ (m ≤ m + S + n + o.val ∧ m + S + n + o.val < m + S) := by omega
    have hnotp : ¬ (m + S ≤ m + S + n + o.val ∧ m + S + n + o.val < m + S + n) := by omega
    have ho : m + S + n ≤ m + S + n + o.val ∧ m + S + n + o.val < m + S + n + kOut := by omega
    simp only [compileBoolCircuitPlonk, hnotg, hnotp, ho, or_self, ↓reduceDIte, ↓reduceIte,
      zero_mul, zero_add, add_zero, sub_zero] at hgo
    have hEqF : boolToField F (inst.circuit.eval Boolean.interpretation
        (Fin.append inst.pubInput priv) o) = boolToField F (inst.claimedOutput o) := by
      have hsubo : m + S + n + o.val - (m + S + n) = o.val := by omega
      have h1 : cols 1 ⟨m + S + n + o.val, by omega⟩ = boolToField F (inst.claimedOutput o) := by
        simpa [hsubo, ← sub_eq_add_neg, sub_eq_zero] using hgo
      exact ((hsrcO.trans (hwire_all (inst.circuit.outputs o))).symm.trans h1)
    exact boolToField_injective F hEqF
  · intro r
    by_cases hm : r.val < m
    · have hlt : r.val < S + n + m + kOut := by omega
      simpa [hlt, encodeBoolSatWitness_of_lt F (S + n + m + kOut) _ ⟨r.val, hlt⟩ hm] using
        hpriv_eq ⟨r.val, hm⟩
    · by_cases hS : r.val - m < S
      · have hlt : r.val < S + n + m + kOut := by omega
        have h1 := htr_bool ⟨r.val - m, by have := inst.size_eq; omega⟩
        have hr_eq : (⟨m + (r.val - m), by have := inst.size_eq; omega⟩ : Fin (2 ^ ν)) = r :=
          Fin.ext (by dsimp only; omega)
        rw [hr_eq] at h1
        simpa [hlt, encodeBoolSatWitness_of_ge_of_sub_lt F (S + n + m + kOut) _
          ⟨r.val, hlt⟩ hm hS, tr] using h1
      · have hz := hzero r
        have hge : m + S ≤ r.val := by omega
        simp only [compileBoolCircuitPlonk, hge, ↓reduceIte, one_mul] at hz
        by_cases hlt : r.val < S + n + m + kOut
        · simp [hlt, encodeBoolSatWitness_of_ge_add F (S + n + m + kOut) _ ⟨r.val, hlt⟩ hm hS,
            hz]
        · simp [hlt, hz]

/-! ### 5. Unified HyperPlonk Multilinear Polynomial IOP (ZeroCheck + Grand Product) -/

/-- Top half `T(0, ·)` of a binary-tree vector `T : Fin (2 ^ (ν + 1)) → F`. -/
@[expose]
def treeTop {F : Type u} {ν : ℕ} (T : Fin (2 ^ (ν + 1)) → F) : Fin (2 ^ ν) → F :=
  splitLeft T

theorem treeTop_eq_splitLeft {F : Type u} {ν : ℕ} (T : Fin (2 ^ (ν + 1)) → F) :
    treeTop T = splitLeft T := rfl

/-- Bottom half `T(1, ·)` of a binary-tree vector `T : Fin (2 ^ (ν + 1)) → F`. -/
@[expose]
def treeBot {F : Type u} {ν : ℕ} (T : Fin (2 ^ (ν + 1)) → F) : Fin (2 ^ ν) → F :=
  splitRight T

theorem treeBot_eq_splitRight {F : Type u} {ν : ℕ} (T : Fin (2 ^ (ν + 1)) → F) :
    treeBot T = splitRight T := rfl

/-- Even-indexed entries `i ↦ T(2i)` of a binary-tree vector `T : Fin (2 ^ (ν + 1)) → F`. -/
@[expose]
def treeEven {F : Type u} {ν : ℕ} (T : Fin (2 ^ (ν + 1)) → F) : Fin (2 ^ ν) → F :=
  fun i ↦ T ⟨2 * i.val, by have := pow_succ 2 ν; omega⟩

/-- Odd-indexed entries `i ↦ T(2i + 1)` of a binary-tree vector `T : Fin (2 ^ (ν + 1)) → F`. -/
@[expose]
def treeOdd {F : Type u} {ν : ℕ} (T : Fin (2 ^ (ν + 1)) → F) : Fin (2 ^ ν) → F :=
  fun i ↦ T ⟨2 * i.val + 1, by have := pow_succ 2 ν; omega⟩

theorem mleEval_treeTop {F : Type u} [CommRing F] {ν : ℕ} (T : Fin (2 ^ (ν + 1)) → F)
    (r : Fin ν → F) : mleEval (treeTop T) r = mleEval T (Fin.cons 0 r) := by
  rw [mleEval_succ, Fin.cons_zero, foldMsg_zero]
  have hcons : Fin.cons (0 : F) r ∘ Fin.succ = r := by funext j; simp
  rw [hcons]; rfl

theorem mleEval_treeBot {F : Type u} [CommRing F] {ν : ℕ} (T : Fin (2 ^ (ν + 1)) → F)
    (r : Fin ν → F) : mleEval (treeBot T) r = mleEval T (Fin.cons 1 r) := by
  rw [mleEval_succ, Fin.cons_zero, foldMsg_one]
  have hcons : Fin.cons (1 : F) r ∘ Fin.succ = r := by funext j; simp
  rw [hcons]; rfl

private lemma eqVec_snoc_even {F : Type u} [CommRing F] :
    ∀ {ν : ℕ} (r : Fin ν → F) (idx : Fin (2 ^ (ν + 1))),
      eqVec (Fin.snoc r (0 : F)) idx =
        if idx.val % 2 = 0 then
          eqVec r ⟨idx.val / 2, by have := pow_succ 2 ν; have := idx.isLt; omega⟩
        else 0
  | 0, r, idx => by
    have hlt : idx.val < 2 := by simpa using idx.isLt
    rcases (show idx.val = 0 ∨ idx.val = 1 by omega) with h0 | h1
    · have : idx = ⟨0, by decide⟩ := Fin.ext h0; subst this; simp [Fin.snoc]
    · have : idx = ⟨1, by decide⟩ := Fin.ext h1; subst this; simp [Fin.snoc]
  | ν + 1, r, idx => by
    have hsnoc0 : Fin.snoc (α := fun _ ↦ F) r (0 : F) 0 = r 0 := by
      have h0 : (0 : Fin (ν + 2)) = (0 : Fin (ν + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc]
    have hsnocS : Fin.snoc r (0 : F) ∘ Fin.succ = Fin.snoc (r ∘ Fin.succ) (0 : F) := funext fun j ↦
      Fin.lastCases (by simp [Fin.snoc_last]) (fun k ↦ by
        simp only [Function.comp_apply]
        rw [show k.castSucc.succ = k.succ.castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_castSucc]
        rfl) j
    by_cases hlt : idx.val < 2 ^ (ν + 1)
    · have hdiv_lt : idx.val / 2 < 2 ^ ν := by have := pow_succ 2 ν; omega
      rw [eqVec_succ_of_lt _ _ hlt, hsnoc0, hsnocS, eqVec_snoc_even (r ∘ Fin.succ)]
      split_ifs with hm
      · rw [eqVec_succ_of_lt _ _ hdiv_lt]
      · ring
    · have hdiv_ge : ¬ (idx.val / 2 < 2 ^ ν) := by have := pow_succ 2 ν; omega
      have h2 : 2 ^ (ν + 1) = 2 ^ ν * 2 := pow_succ 2 ν
      rw [eqVec_succ_of_ge _ _ hlt, hsnoc0, hsnocS, eqVec_snoc_even (r ∘ Fin.succ),
        show (idx.val - 2 ^ (ν + 1)) % 2 = idx.val % 2 by omega]
      split_ifs with hm
      · rw [eqVec_succ_of_ge _ _ hdiv_ge]
        congr 1; congr 1; ext; dsimp; omega
      · ring

private lemma eqVec_snoc_odd {F : Type u} [CommRing F] :
    ∀ {ν : ℕ} (r : Fin ν → F) (idx : Fin (2 ^ (ν + 1))),
      eqVec (Fin.snoc r (1 : F)) idx =
        if idx.val % 2 = 1 then
          eqVec r ⟨idx.val / 2, by have := pow_succ 2 ν; have := idx.isLt; omega⟩
        else 0
  | 0, r, idx => by
    have hlt : idx.val < 2 := by simpa using idx.isLt
    rcases (show idx.val = 0 ∨ idx.val = 1 by omega) with h0 | h1
    · have : idx = ⟨0, by decide⟩ := Fin.ext h0; subst this; simp [Fin.snoc]
    · have : idx = ⟨1, by decide⟩ := Fin.ext h1; subst this; simp [Fin.snoc]
  | ν + 1, r, idx => by
    have hsnoc0 : Fin.snoc (α := fun _ ↦ F) r (1 : F) 0 = r 0 := by
      have h0 : (0 : Fin (ν + 2)) = (0 : Fin (ν + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc]
    have hsnocS : Fin.snoc r (1 : F) ∘ Fin.succ = Fin.snoc (r ∘ Fin.succ) (1 : F) := funext fun j ↦
      Fin.lastCases (by simp [Fin.snoc_last]) (fun k ↦ by
        simp only [Function.comp_apply]
        rw [show k.castSucc.succ = k.succ.castSucc from rfl, Fin.snoc_castSucc, Fin.snoc_castSucc]
        rfl) j
    by_cases hlt : idx.val < 2 ^ (ν + 1)
    · have hdiv_lt : idx.val / 2 < 2 ^ ν := by have := pow_succ 2 ν; omega
      rw [eqVec_succ_of_lt _ _ hlt, hsnoc0, hsnocS, eqVec_snoc_odd (r ∘ Fin.succ)]
      split_ifs with hm
      · rw [eqVec_succ_of_lt _ _ hdiv_lt]
      · ring
    · have hdiv_ge : ¬ (idx.val / 2 < 2 ^ ν) := by have := pow_succ 2 ν; omega
      have h2 : 2 ^ (ν + 1) = 2 ^ ν * 2 := pow_succ 2 ν
      rw [eqVec_succ_of_ge _ _ hlt, hsnoc0, hsnocS, eqVec_snoc_odd (r ∘ Fin.succ),
        show (idx.val - 2 ^ (ν + 1)) % 2 = idx.val % 2 by omega]
      split_ifs with hm
      · rw [eqVec_succ_of_ge _ _ hdiv_ge]
        congr 1; congr 1; ext; dsimp; omega
      · ring

theorem mleEval_treeEven {F : Type u} [CommRing F] {ν : ℕ} (T : Fin (2 ^ (ν + 1)) → F)
    (r : Fin ν → F) : mleEval (treeEven T) r = mleEval T (Fin.snoc r 0) := by
  rw [mleEval_eq_sum, mleEval_eq_sum]; unfold treeEven
  simp_rw [eqVec_snoc_even, mul_ite, mul_zero]
  rw [← Finset.sum_filter (p := fun idx : Fin (2 ^ (ν + 1)) ↦ idx.val % 2 = 0)]
  refine Finset.sum_bij (fun i _ ↦ ⟨2 * i.val, by have := pow_succ 2 ν; omega⟩) ?_ ?_ ?_ ?_
  · intro i _; simp
  · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro idx hidx
    have hm : idx.val % 2 = 0 := (Finset.mem_filter.mp hidx).2
    refine ⟨⟨idx.val / 2, by have := pow_succ 2 ν; have := idx.isLt; omega⟩, Finset.mem_univ _, ?_⟩
    ext; dsimp; omega
  · intro i _
    congr 2; ext; dsimp; omega

theorem mleEval_treeOdd {F : Type u} [CommRing F] {ν : ℕ} (T : Fin (2 ^ (ν + 1)) → F)
    (r : Fin ν → F) : mleEval (treeOdd T) r = mleEval T (Fin.snoc r 1) := by
  rw [mleEval_eq_sum, mleEval_eq_sum]; unfold treeOdd
  simp_rw [eqVec_snoc_odd, mul_ite, mul_zero]
  rw [← Finset.sum_filter (p := fun idx : Fin (2 ^ (ν + 1)) ↦ idx.val % 2 = 1)]
  refine Finset.sum_bij (fun i _ ↦ ⟨2 * i.val + 1, by have := pow_succ 2 ν; omega⟩) ?_ ?_ ?_ ?_
  · intro i _; simp
  · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro idx hidx
    have hm : idx.val % 2 = 1 := (Finset.mem_filter.mp hidx).2
    refine ⟨⟨idx.val / 2, by have := pow_succ 2 ν; have := idx.isLt; omega⟩, Finset.mem_univ _, ?_⟩
    ext; dsimp; omega
  · intro i _
    congr 2; ext; dsimp; omega

/-- Combined degree-`5` HyperPlonk ZeroCheck gate on `30` multilinear inputs:
`0`: `eq_z`, `1..8`: `qMul, qA, qB, qC, qEn, qLink, qBool, qZero`,
`9..12`: `id_0..3`, `13..16`: `sid_0..3`, `17`: `eq_0`,
`18..21`: `W, A, B, C`,
`22..25`: `TL_top, TL_bot, TL_even, TL_odd`,
`26..29`: `TR_top, TR_bot, TR_even, TR_odd`. -/
@[expose]
def hyperPlonkGate {F : Type u} [CommRing F] (β γ lam : F) (x : Fin 30 → F) : F :=
  let eGate := x 1 * x 19 * x 20 + x 2 * x 19 + x 3 * x 20 + x 4 - x 5 * x 21
  let eLink := x 6 * (x 21 - x 18)
  let eBool := x 7 * x 18 * (x 18 - 1)
  let eZero := x 8 * x 18
  let fL := (x 18 + β * x 9 + γ) * (x 19 + β * x 10 + γ) *
    (x 20 + β * x 11 + γ) * (x 21 + β * x 12 + γ)
  let fR := (x 18 + β * x 13 + γ) * (x 19 + β * x 14 + γ) *
    (x 20 + β * x 15 + γ) * (x 21 + β * x 16 + γ)
  let eLeafL := x 23 - fL
  let eLeafR := x 27 - fR
  let eIntL := (1 - x 17) * (x 22 - x 24 * x 25)
  let eIntR := (1 - x 17) * (x 26 - x 28 * x 29)
  x 0 * (eGate + lam * eLink + lam ^ 2 * eBool + lam ^ 3 * eZero +
    lam ^ 4 * eLeafL + lam ^ 5 * eLeafR + lam ^ 6 * eIntL + lam ^ 7 * eIntR)

/-- Polynomial-ring counterpart of `hyperPlonkGate` (degree `≤ 5` on degree-`≤ 1` inputs). -/
noncomputable def hyperPlonkGatePoly {F : Type u} [CommRing F] (β γ lam : F)
    (q : Fin 30 → Polynomial F) : Polynomial F :=
  let eGate := q 1 * q 19 * q 20 + q 2 * q 19 + q 3 * q 20 + q 4 - q 5 * q 21
  let eLink := q 6 * (q 21 - q 18)
  let eBool := q 7 * q 18 * (q 18 - 1)
  let eZero := q 8 * q 18
  let fL := (q 18 + Polynomial.C β * q 9 + Polynomial.C γ) *
    (q 19 + Polynomial.C β * q 10 + Polynomial.C γ) *
    (q 20 + Polynomial.C β * q 11 + Polynomial.C γ) *
    (q 21 + Polynomial.C β * q 12 + Polynomial.C γ)
  let fR := (q 18 + Polynomial.C β * q 13 + Polynomial.C γ) *
    (q 19 + Polynomial.C β * q 14 + Polynomial.C γ) *
    (q 20 + Polynomial.C β * q 15 + Polynomial.C γ) *
    (q 21 + Polynomial.C β * q 16 + Polynomial.C γ)
  let eLeafL := q 23 - fL
  let eLeafR := q 27 - fR
  let eIntL := (1 - q 17) * (q 22 - q 24 * q 25)
  let eIntR := (1 - q 17) * (q 26 - q 28 * q 29)
  q 0 * (eGate + Polynomial.C lam * eLink + Polynomial.C (lam ^ 2) * eBool +
    Polynomial.C (lam ^ 3) * eZero + Polynomial.C (lam ^ 4) * eLeafL +
    Polynomial.C (lam ^ 5) * eLeafR + Polynomial.C (lam ^ 6) * eIntL +
    Polynomial.C (lam ^ 7) * eIntR)

theorem hyperPlonkGatePoly_eval {F : Type u} [CommRing F] (β γ lam : F)
    (q : Fin 30 → Polynomial F) (x : F) :
    (hyperPlonkGatePoly β γ lam q).eval x = hyperPlonkGate β γ lam fun a ↦ (q a).eval x := by
  simp [hyperPlonkGatePoly, hyperPlonkGate]

theorem hyperPlonkGatePoly_natDegree_le {F : Type u} [CommRing F] (β γ lam : F)
    (q : Fin 30 → Polynomial F) (hq : ∀ a, (q a).natDegree ≤ 1) :
    (hyperPlonkGatePoly β γ lam q).natDegree ≤ 5 := by
  have hadd : ∀ {p1 p2 : Polynomial F} {d : ℕ},
      p1.natDegree ≤ d → p2.natDegree ≤ d → (p1 + p2).natDegree ≤ d := fun h1 h2 ↦
    (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
  have hsub : ∀ {p1 p2 : Polynomial F} {d : ℕ},
      p1.natDegree ≤ d → p2.natDegree ≤ d → (p1 - p2).natDegree ≤ d := fun h1 h2 ↦
    (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
  have hmul : ∀ {p1 p2 : Polynomial F} {d1 d2 : ℕ},
      p1.natDegree ≤ d1 → p2.natDegree ≤ d2 → (p1 * p2).natDegree ≤ d1 + d2 := fun h1 h2 ↦
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add h1 h2)
  have hCmul : ∀ {c : F} {p : Polynomial F} {d : ℕ},
      p.natDegree ≤ d → (Polynomial.C c * p).natDegree ≤ d := fun h ↦
    (Polynomial.natDegree_C_mul_le _ _).trans h
  have hlin : ∀ (a b : Fin 30),
      (q a + Polynomial.C β * q b + Polynomial.C γ).natDegree ≤ 1 := fun a b ↦
    hadd (hadd (hq a) (hCmul (hq b))) (by simp)
  have h1deg : (1 : Polynomial F).natDegree ≤ 1 := by simp
  have heGate : (q 1 * q 19 * q 20 + q 2 * q 19 + q 3 * q 20 + q 4 - q 5 * q 21).natDegree ≤ 4 :=
    hsub (hadd (hadd (hadd ((hmul (hmul (hq 1) (hq 19)) (hq 20)).trans (by omega))
      ((hmul (hq 2) (hq 19)).trans (by omega)))
      ((hmul (hq 3) (hq 20)).trans (by omega))) ((hq 4).trans (by omega)))
      ((hmul (hq 5) (hq 21)).trans (by omega))
  have heLink : (q 6 * (q 21 - q 18)).natDegree ≤ 4 :=
    (hmul (hq 6) (hsub (hq 21) (hq 18))).trans (by omega)
  have heBool : (q 7 * q 18 * (q 18 - 1)).natDegree ≤ 4 :=
    (hmul (hmul (hq 7) (hq 18)) (hsub (hq 18) h1deg)).trans (by omega)
  have heZero : (q 8 * q 18).natDegree ≤ 4 := (hmul (hq 8) (hq 18)).trans (by omega)
  have hfL : ((q 18 + Polynomial.C β * q 9 + Polynomial.C γ) *
      (q 19 + Polynomial.C β * q 10 + Polynomial.C γ) *
      (q 20 + Polynomial.C β * q 11 + Polynomial.C γ) *
      (q 21 + Polynomial.C β * q 12 + Polynomial.C γ)).natDegree ≤ 4 :=
    hmul (hmul (hmul (hlin 18 9) (hlin 19 10)) (hlin 20 11)) (hlin 21 12)
  have hfR : ((q 18 + Polynomial.C β * q 13 + Polynomial.C γ) *
      (q 19 + Polynomial.C β * q 14 + Polynomial.C γ) *
      (q 20 + Polynomial.C β * q 15 + Polynomial.C γ) *
      (q 21 + Polynomial.C β * q 16 + Polynomial.C γ)).natDegree ≤ 4 :=
    hmul (hmul (hmul (hlin 18 13) (hlin 19 14)) (hlin 20 15)) (hlin 21 16)
  have heLeafL : (q 23 - _).natDegree ≤ 4 := hsub ((hq 23).trans (by omega)) hfL
  have heLeafR : (q 27 - _).natDegree ≤ 4 := hsub ((hq 27).trans (by omega)) hfR
  have heIntL : ((1 - q 17) * (q 22 - q 24 * q 25)).natDegree ≤ 4 :=
    (hmul (hsub h1deg (hq 17)) (hsub ((hq 22).trans (by omega)) (hmul (hq 24) (hq 25)))).trans
      (by omega)
  have heIntR : ((1 - q 17) * (q 26 - q 28 * q 29)).natDegree ≤ 4 :=
    (hmul (hsub h1deg (hq 17)) (hsub ((hq 26).trans (by omega)) (hmul (hq 28) (hq 29)))).trans
      (by omega)
  unfold hyperPlonkGatePoly
  refine hmul (d1 := 1) (d2 := 4) (hq 0) ?_
  exact hadd (hadd (hadd (hadd (hadd (hadd (hadd heGate (hCmul heLink)) (hCmul heBool))
    (hCmul heZero)) (hCmul heLeafL)) (hCmul heLeafR)) (hCmul heIntL)) (hCmul heIntR)

/-- Assemble the `30` length-`2 ^ ν` multilinear tables entering `hyperPlonkGate`. -/
@[expose]
def hyperPlonkTables {F : Type u} [CommRing F] {ν : ℕ} (T : PlonkTable F ν)
    (cellId : Fin 4 × Fin (2 ^ ν) → F) (z : Fin ν → F)
    (cols : Fin 4 → Fin (2 ^ ν) → F) (TL TR : Fin (2 ^ (ν + 1)) → F) :
    Fin 30 → Fin (2 ^ ν) → F :=
  fun a ↦
    match a.val with
    | 0 => eqVec z
    | 1 => T.qMul
    | 2 => T.qA
    | 3 => T.qB
    | 4 => T.qC
    | 5 => T.qEn
    | 6 => T.qLink
    | 7 => T.qBool
    | 8 => T.qZero
    | 9 => fun i ↦ cellId (0, i)
    | 10 => fun i ↦ cellId (1, i)
    | 11 => fun i ↦ cellId (2, i)
    | 12 => fun i ↦ cellId (3, i)
    | 13 => fun i ↦ cellId (T.perm (0, i))
    | 14 => fun i ↦ cellId (T.perm (1, i))
    | 15 => fun i ↦ cellId (T.perm (2, i))
    | 16 => fun i ↦ cellId (T.perm (3, i))
    | 17 => eqVec (bitVec (0 : Fin (2 ^ ν)))
    | 18 => cols 0
    | 19 => cols 1
    | 20 => cols 2
    | 21 => cols 3
    | 22 => treeTop TL
    | 23 => treeBot TL
    | 24 => treeEven TL
    | 25 => treeOdd TL
    | 26 => treeTop TR
    | 27 => treeBot TR
    | 28 => treeEven TR
    | 29 => treeOdd TR
    | _ => fun _ ↦ 0

theorem hyperPlonkTables_of_lt18 {F : Type u} [CommRing F] {ν : ℕ} (T : PlonkTable F ν)
    (cellId : Fin 4 × Fin (2 ^ ν) → F) (z : Fin ν → F)
    (cols₁ cols₂ : Fin 4 → Fin (2 ^ ν) → F) (TL₁ TR₁ TL₂ TR₂ : Fin (2 ^ (ν + 1)) → F)
    (a : Fin 30) (ha : a.val < 18) :
    hyperPlonkTables T cellId z cols₁ TL₁ TR₁ a =
      hyperPlonkTables T cellId z cols₂ TL₂ TR₂ a := by
  fin_cases a <;> first | rfl | (dsimp at ha; omega)

theorem hyperPlonkTables_col {F : Type u} [CommRing F] {ν : ℕ} (T : PlonkTable F ν)
    (cellId : Fin 4 × Fin (2 ^ ν) → F) (z : Fin ν → F)
    (cols : Fin 4 → Fin (2 ^ ν) → F) (TL TR : Fin (2 ^ (ν + 1)) → F) (c : Fin 4) :
    hyperPlonkTables T cellId z cols TL TR ⟨18 + c.val, by omega⟩ = cols c := by
  fin_cases c <;> rfl

theorem hyperPlonkTables_tree {F : Type u} [CommRing F] {ν : ℕ} (T : PlonkTable F ν)
    (cellId : Fin 4 × Fin (2 ^ ν) → F) (z : Fin ν → F)
    (cols : Fin 4 → Fin (2 ^ ν) → F) (TL TR : Fin (2 ^ (ν + 1)) → F) (b : Fin 8) :
    hyperPlonkTables T cellId z cols TL TR ⟨22 + b.val, by omega⟩ =
      ![treeTop TL, treeBot TL, treeEven TL, treeOdd TL,
        treeTop TR, treeBot TR, treeEven TR, treeOdd TR] b := by
  fin_cases b <;> rfl

/-- Honest grand-product binary trees `(TL, TR)` for `(T, cellId, cols, β, γ)`. -/
def honestGrandProdL {F : Type u} [CommRing F] {ν : ℕ}
    (cellId : Fin 4 × Fin (2 ^ ν) → F) (cols : Fin 4 → Fin (2 ^ ν) → F) (β γ : F) :
    Fin (2 ^ (ν + 1)) → F :=
  grandProdTree fun i ↦
    (cols 0 i + β * cellId (0, i) + γ) * (cols 1 i + β * cellId (1, i) + γ) *
    (cols 2 i + β * cellId (2, i) + γ) * (cols 3 i + β * cellId (3, i) + γ)

/-- Honest right-hand (permuted-coordinate) grand-product binary tree for `PlonkTable`. -/
def honestGrandProdR {F : Type u} [CommRing F] {ν : ℕ} (T : PlonkTable F ν)
    (cellId : Fin 4 × Fin (2 ^ ν) → F) (cols : Fin 4 → Fin (2 ^ ν) → F) (β γ : F) :
    Fin (2 ^ (ν + 1)) → F :=
  grandProdTree fun i ↦
    (cols 0 i + β * cellId (T.perm (0, i)) + γ) * (cols 1 i + β * cellId (T.perm (1, i)) + γ) *
    (cols 2 i + β * cellId (T.perm (2, i)) + γ) * (cols 3 i + β * cellId (T.perm (3, i)) + γ)

/-- Polynomial-IOP verifier acceptance predicate for `PlonkTable F ν`: checks `TL 1 = TR 1` and
runs the `ν`-round degree-`5` ZeroCheck sumcheck on `hyperPlonkTables`. -/
@[expose] def plonkPolyIOPAccepts {F : Type u} [CommRing F] [DecidableEq F] {ν : ℕ}
    (T : PlonkTable F ν) (cellId : Fin 4 × Fin (2 ^ ν) → F)
    (cols : Fin 4 → Fin (2 ^ ν) → F)
    (TL TR : Fin (2 ^ (ν + 1)) → F)
    (β γ lam : F) (z r : Fin ν → F)
    (H : (k : Fin ν) → (Fin k.val → F) → Fin 6 → F) : Bool :=
  let rootIdx : Fin (2 ^ (ν + 1)) :=
    ⟨1, by have := pow_succ 2 ν; have := Nat.one_le_pow ν 2 (by omega); omega⟩
  decide (TL rootIdx = TR rootIdx) &&
    sumcheckVerify 5 ν 0 H r
      (hyperPlonkGate β γ lam fun a ↦ mleEval (hyperPlonkTables T cellId z cols TL TR a) r)

theorem plonkPolyIOPAccepts_eq {F : Type u} [CommRing F] [DecidableEq F] {ν : ℕ}
    (T : PlonkTable F ν) (cellId : Fin 4 × Fin (2 ^ ν) → F) (cols : Fin 4 → Fin (2 ^ ν) → F)
    (TL TR : Fin (2 ^ (ν + 1)) → F) (β γ lam : F) (z r : Fin ν → F)
    (H : (k : Fin ν) → (Fin k.val → F) → Fin 6 → F) :
    plonkPolyIOPAccepts T cellId cols TL TR β γ lam z r H =
      (decide (TL ⟨1, by have := pow_succ 2 ν; have := Nat.one_le_pow ν 2 (by omega); omega⟩ =
        TR ⟨1, by have := pow_succ 2 ν; have := Nat.one_le_pow ν 2 (by omega); omega⟩) &&
      sumcheckVerify 5 ν 0 H r
        (hyperPlonkGate β γ lam fun a ↦ mleEval (hyperPlonkTables T cellId z cols TL TR a) r)) :=
  rfl

/-- **Perfect completeness of the HyperPlonk polynomial IOP**. -/
theorem plonk_polyIOP_complete {F : Type u} [CommRing F] [DecidableEq F] {ν : ℕ}
    (T : PlonkTable F ν) (cellId : Fin 4 × Fin (2 ^ ν) → F)
    (cols : Fin 4 → Fin (2 ^ ν) → F) (hsat : T.Satisfied cols)
    (β γ lam : F) (z r : Fin ν → F) :
    let TL := honestGrandProdL cellId cols β γ
    let TR := honestGrandProdR T cellId cols β γ
    plonkPolyIOPAccepts T cellId cols TL TR β γ lam z r
      (polySumcheckHonestH (d := 5) (hyperPlonkGatePoly β γ lam)
        (hyperPlonkTables T cellId z cols TL TR)) = true := by
  intro TL TR
  obtain ⟨hgate, hlink, hbool, hzero, hperm⟩ := hsat
  have hroot : TL ⟨1, by have := pow_succ 2 ν; have := Nat.one_le_pow ν 2 (by omega); omega⟩ =
      TR ⟨1, by have := pow_succ 2 ν; have := Nat.one_le_pow ν 2 (by omega); omega⟩ := by
    rw [grandProdTree_root_eq_prod _ TL (grandProdTree_leaf _) (grandProdTree_internal _),
      grandProdTree_root_eq_prod _ TR (grandProdTree_leaf _) (grandProdTree_internal _)]
    have h4 : ∀ f : Fin 4 → F, f 0 * f 1 * f 2 * f 3 = ∏ c : Fin 4, f c :=
      fun f ↦ by simp [Fin.prod_univ_four]
    have hL' : (∏ i : Fin (2 ^ ν),
        (cols 0 i + β * cellId (0, i) + γ) * (cols 1 i + β * cellId (1, i) + γ) *
        (cols 2 i + β * cellId (2, i) + γ) * (cols 3 i + β * cellId (3, i) + γ)) =
        ∏ p : Fin 4 × Fin (2 ^ ν), (cols p.1 p.2 + β * cellId p + γ) :=
      (Finset.prod_congr rfl fun i _ ↦ h4 fun c ↦ cols c i + β * cellId (c, i) + γ).trans
        (Fintype.prod_prod_type_right
          (fun p : Fin 4 × Fin (2 ^ ν) ↦ cols p.1 p.2 + β * cellId p + γ)).symm
    have hR' : (∏ i : Fin (2 ^ ν),
        (cols 0 i + β * cellId (T.perm (0, i)) + γ) *
        (cols 1 i + β * cellId (T.perm (1, i)) + γ) *
        (cols 2 i + β * cellId (T.perm (2, i)) + γ) *
        (cols 3 i + β * cellId (T.perm (3, i)) + γ)) =
        ∏ p : Fin 4 × Fin (2 ^ ν), (cols p.1 p.2 + β * cellId (T.perm p) + γ) :=
      (Finset.prod_congr rfl fun i _ ↦ h4 fun c ↦ cols c i + β * cellId (T.perm (c, i)) + γ).trans
        (Fintype.prod_prod_type_right
          (fun p : Fin 4 × Fin (2 ^ ν) ↦ cols p.1 p.2 + β * cellId (T.perm p) + γ)).symm
    rw [hL', hR']
    exact (Fintype.prod_equiv T.perm _ _ fun p ↦ by simp [hperm p]).symm
  have hzero_all : ∀ x : Fin (2 ^ ν),
      hyperPlonkGate β γ lam (fun a ↦ hyperPlonkTables T cellId z cols TL TR a x) = 0 := by
    intro x
    have hLleaf : treeBot TL x =
        (cols 0 x + β * cellId (0, x) + γ) * (cols 1 x + β * cellId (1, x) + γ) *
        (cols 2 x + β * cellId (2, x) + γ) * (cols 3 x + β * cellId (3, x) + γ) :=
      grandProdTree_leaf _ x
    have hRleaf : treeBot TR x =
        (cols 0 x + β * cellId (T.perm (0, x)) + γ) *
        (cols 1 x + β * cellId (T.perm (1, x)) + γ) *
        (cols 2 x + β * cellId (T.perm (2, x)) + γ) *
        (cols 3 x + β * cellId (T.perm (3, x)) + γ) :=
      grandProdTree_leaf _ x
    have hLint : (1 - eqVec (bitVec (0 : Fin (2 ^ ν))) x) *
        (treeTop TL x - treeEven TL x * treeOdd TL x) = 0 := by
      rw [eqVec_bitVec]
      by_cases hx0 : (0 : Fin (2 ^ ν)) = x
      · simp [hx0]
      · have hx1 : 1 ≤ x.val := by
          have : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h.symm)
          omega
        simp only [hx0, ↓reduceIte, sub_zero, one_mul, treeTop, splitLeft_apply, treeEven, treeOdd]
        dsimp only [TL, honestGrandProdL]
        rw [grandProdTree_internal _ x hx1]; ring
    have hRint : (1 - eqVec (bitVec (0 : Fin (2 ^ ν))) x) *
        (treeTop TR x - treeEven TR x * treeOdd TR x) = 0 := by
      rw [eqVec_bitVec]
      by_cases hx0 : (0 : Fin (2 ^ ν)) = x
      · simp [hx0]
      · have hx1 : 1 ≤ x.val := by
          have : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h.symm)
          omega
        simp only [hx0, ↓reduceIte, sub_zero, one_mul, treeTop, splitLeft_apply, treeEven, treeOdd]
        dsimp only [TR, honestGrandProdR]
        rw [grandProdTree_internal _ x hx1]; ring
    change eqVec z x *
        ((T.qMul x * cols 1 x * cols 2 x + T.qA x * cols 1 x + T.qB x * cols 2 x + T.qC x -
            T.qEn x * cols 3 x) +
          lam * (T.qLink x * (cols 3 x - cols 0 x)) +
          lam ^ 2 * (T.qBool x * cols 0 x * (cols 0 x - 1)) +
          lam ^ 3 * (T.qZero x * cols 0 x) +
          lam ^ 4 * (treeBot TL x - (cols 0 x + β * cellId (0, x) + γ) *
            (cols 1 x + β * cellId (1, x) + γ) * (cols 2 x + β * cellId (2, x) + γ) *
            (cols 3 x + β * cellId (3, x) + γ)) +
          lam ^ 5 * (treeBot TR x - (cols 0 x + β * cellId (T.perm (0, x)) + γ) *
            (cols 1 x + β * cellId (T.perm (1, x)) + γ) *
            (cols 2 x + β * cellId (T.perm (2, x)) + γ) *
            (cols 3 x + β * cellId (T.perm (3, x)) + γ)) +
          lam ^ 6 * ((1 - eqVec (bitVec (0 : Fin (2 ^ ν))) x) *
            (treeTop TL x - treeEven TL x * treeOdd TL x)) +
          lam ^ 7 * ((1 - eqVec (bitVec (0 : Fin (2 ^ ν))) x) *
            (treeTop TR x - treeEven TR x * treeOdd TR x))) = 0
    rw [hgate x, hlink x, hbool x, hzero x, hLleaf, hRleaf, hLint, hRint]
    ring
  have hsum0 : (∑ x : Fin (2 ^ ν),
      hyperPlonkGate β γ lam fun a ↦ hyperPlonkTables T cellId z cols TL TR a x) = 0 := by
    simp [hzero_all]
  simp only [plonkPolyIOPAccepts, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hroot, ?_⟩
  rw [← hsum0]
  exact sumcheck_honest_complete (hyperPlonkGate β γ lam) (hyperPlonkGatePoly β γ lam)
    (hyperPlonkGatePoly_natDegree_le β γ lam) (hyperPlonkGatePoly_eval β γ lam)
    (hyperPlonkTables T cellId z cols TL TR) r

/-- **Soundness of the HyperPlonk polynomial IOP**: if `cols` does NOT satisfy `T`, then against
any adaptive grand-product trees `(TL, TR)` (depending on `(β, γ)`) and causal sumcheck prover `H`
(depending on `(β, γ, lam, z)`), `plonkPolyIOPAccepts` accepts over uniform `(β, γ, lam, z, r)`
with probability at most `(8 * 2 ^ ν + 6 * ν + 7) / |F|`. -/
theorem plonk_polyIOP_soundness {F : Type u} [Field F] [Fintype F] [DecidableEq F] {ν : ℕ}
    (T : PlonkTable F ν) (cellId : Fin 4 × Fin (2 ^ ν) → F) (hinj : Function.Injective cellId)
    (cols : Fin 4 → Fin (2 ^ ν) → F) (hunsat : ¬ T.Satisfied cols)
    (TL TR : F × F → Fin (2 ^ (ν + 1)) → F)
    (H : F × F → F → (Fin ν → F) → (k : Fin ν) → (Fin k.val → F) → Fin 6 → F) :
    (PMF.uniformOfFintype ((F × F) × F × (Fin ν → F) × (Fin ν → F))).toOuterMeasure
      {p | plonkPolyIOPAccepts T cellId cols (TL p.1) (TR p.1) p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2
        (H p.1 p.2.1 p.2.2.1) = true} ≤
      ((8 * 2 ^ ν + 6 * ν + 7 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  classical
  let rootIdx : Fin (2 ^ (ν + 1)) :=
    ⟨1, by have := pow_succ 2 ν; have := Nat.one_le_pow ν 2 (by omega); omega⟩
  have hinner : ∀ (bg : F × F),
      (TL bg rootIdx = TR bg rootIdx →
        ∃ x₀ : Fin (2 ^ ν),
          let tbl := hyperPlonkTables T cellId (fun _ ↦ 0) cols (TL bg) (TR bg)
          let x := fun a ↦ tbl a x₀
          let eGate := x 1 * x 19 * x 20 + x 2 * x 19 + x 3 * x 20 + x 4 - x 5 * x 21
          let eLink := x 6 * (x 21 - x 18)
          let eBool := x 7 * x 18 * (x 18 - 1)
          let eZero := x 8 * x 18
          let fL := (x 18 + bg.1 * x 9 + bg.2) * (x 19 + bg.1 * x 10 + bg.2) *
            (x 20 + bg.1 * x 11 + bg.2) * (x 21 + bg.1 * x 12 + bg.2)
          let fR := (x 18 + bg.1 * x 13 + bg.2) * (x 19 + bg.1 * x 14 + bg.2) *
            (x 20 + bg.1 * x 15 + bg.2) * (x 21 + bg.1 * x 16 + bg.2)
          let eLeafL := x 23 - fL
          let eLeafR := x 27 - fR
          let eIntL := (1 - x 17) * (x 22 - x 24 * x 25)
          let eIntR := (1 - x 17) * (x 26 - x 28 * x 29)
          eGate ≠ 0 ∨ eLink ≠ 0 ∨ eBool ≠ 0 ∨ eZero ≠ 0 ∨
            eLeafL ≠ 0 ∨ eLeafR ≠ 0 ∨ eIntL ≠ 0 ∨ eIntR ≠ 0) →
      (PMF.uniformOfFintype (F × (Fin ν → F) × (Fin ν → F))).toOuterMeasure
        {q | plonkPolyIOPAccepts T cellId cols (TL bg) (TR bg) bg.1 bg.2 q.1 q.2.1 q.2.2
          (H bg q.1 q.2.1) = true} ≤
        ((6 * ν + 7 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
    intro bg hbadRow
    by_cases hrt : TL bg rootIdx = TR bg rootIdx
    · obtain ⟨x₀, hx₀⟩ := hbadRow hrt
      let rowTerm (i : Fin (2 ^ ν)) (j : Fin 8) : F :=
        let tbl := hyperPlonkTables T cellId (fun _ ↦ 0) cols (TL bg) (TR bg)
        let x := fun a ↦ tbl a i
        match j.val with
        | 0 => x 1 * x 19 * x 20 + x 2 * x 19 + x 3 * x 20 + x 4 - x 5 * x 21
        | 1 => x 6 * (x 21 - x 18)
        | 2 => x 7 * x 18 * (x 18 - 1)
        | 3 => x 8 * x 18
        | 4 => x 23 - (x 18 + bg.1 * x 9 + bg.2) * (x 19 + bg.1 * x 10 + bg.2) *
            (x 20 + bg.1 * x 11 + bg.2) * (x 21 + bg.1 * x 12 + bg.2)
        | 5 => x 27 - (x 18 + bg.1 * x 13 + bg.2) * (x 19 + bg.1 * x 14 + bg.2) *
            (x 20 + bg.1 * x 15 + bg.2) * (x 21 + bg.1 * x 16 + bg.2)
        | 6 => (1 - x 17) * (x 22 - x 24 * x 25)
        | _ => (1 - x 17) * (x 26 - x 28 * x 29)
      let rowQ (lam : F) (i : Fin (2 ^ ν)) : F := ∑ j : Fin 8, rowTerm i j * lam ^ j.val
      have hlam_prob : (PMF.uniformOfFintype F).toOuterMeasure {lam | rowQ lam x₀ = 0} ≤
          ((7 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
        let p : Polynomial F := ∑ j : Fin 8, Polynomial.C (rowTerm x₀ j) * Polynomial.X ^ j.val
        have hpoly_ne : p ≠ 0 := fun h0 ↦ by
          have hc0 : ∀ j : Fin 8, rowTerm x₀ j = 0 := fun j ↦ by
            have := congrArg (fun q : Polynomial F ↦ (Polynomial.lcoeff F j.val) q) h0
            simp only [p, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at this
            rw [Finset.sum_eq_single j] at this
            · simpa using this
            · intro b _ hbj; simp [show j.val ≠ b.val from fun h ↦ hbj (Fin.ext h.symm)]
            · intro h; exact absurd (Finset.mem_univ j) h
          rcases hx₀ with h | h | h | h | h | h | h | h <;> (
            first | exact h (hc0 0) | exact h (hc0 1) | exact h (hc0 2) | exact h (hc0 3) |
              exact h (hc0 4) | exact h (hc0 5) | exact h (hc0 6) | exact h (hc0 7))
        have hpoly_deg : p.natDegree ≤ 7 := by
          refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun j _ ↦ ?_
          exact (Polynomial.natDegree_C_mul_le _ _).trans
            ((Polynomial.natDegree_X_pow_le j.val).trans (by omega))
        refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_div
          (Fintype.card_pos (α := F)) ?_
        have hsub : (Finset.univ.filter fun lam : F ↦ rowQ lam x₀ = 0).val ⊆ p.roots := by
          intro lam hlam
          rw [Finset.mem_val, Finset.mem_filter] at hlam
          rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot]
          have hev : p.eval lam = rowQ lam x₀ := by
            change (Polynomial.evalRingHom lam) p = rowQ lam x₀
            simp only [p, rowQ, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
              Polynomial.eval_C, Polynomial.eval_X]
          rw [hev]; exact hlam.2
        have hcard : (Finset.univ.filter fun lam : F ↦ rowQ lam x₀ = 0).card ≤ 7 := by
          calc _ ≤ p.roots.card :=
            Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
            _ ≤ p.natDegree := Polynomial.card_roots' _
            _ ≤ 7 := hpoly_deg
        simpa [mul_comm] using Nat.mul_le_mul_left (Fintype.card F) hcard
      refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
        (fun lam ↦ rowQ lam x₀ ≠ 0) _
        (p_top := ((7 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
        (p_bot := ((6 * ν : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ?_ ?_).trans ?_
      · simpa only [not_not] using hlam_prob
      · intro lam hlam_ne
        have hvec_ne : rowQ lam ≠ 0 := fun h0 ↦ hlam_ne (congrFun h0 x₀)
        refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
          (fun z ↦ mleEval (rowQ lam) z ≠ 0) _
          (p_top := (ν : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
          (p_bot := ((5 * ν : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ?_ ?_).trans ?_
        · simpa only [not_not] using mleEval_eq_zero_prob_le (rowQ lam) hvec_ne
        · intro z hz_ne
          have hsum_ne : (0 : F) ≠ ∑ i : Fin (2 ^ ν),
              hyperPlonkGate bg.1 bg.2 lam
                fun a ↦ hyperPlonkTables T cellId z cols (TL bg) (TR bg) a i := by
            have hEq : (∑ i : Fin (2 ^ ν),
                hyperPlonkGate bg.1 bg.2 lam
                  fun a ↦ hyperPlonkTables T cellId z cols (TL bg) (TR bg) a i) =
                mleEval (rowQ lam) z := by
              rw [mleEval_eq_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hrow_eq : rowQ lam i =
                  rowTerm i 0 + lam * rowTerm i 1 + lam ^ 2 * rowTerm i 2 +
                  lam ^ 3 * rowTerm i 3 + lam ^ 4 * rowTerm i 4 + lam ^ 5 * rowTerm i 5 +
                  lam ^ 6 * rowTerm i 6 + lam ^ 7 * rowTerm i 7 := by
                dsimp only [rowQ]
                rw [Fin.sum_univ_eight]
                change rowTerm i 0 * lam ^ 0 + rowTerm i 1 * lam ^ 1 + rowTerm i 2 * lam ^ 2 +
                  rowTerm i 3 * lam ^ 3 + rowTerm i 4 * lam ^ 4 + rowTerm i 5 * lam ^ 5 +
                  rowTerm i 6 * lam ^ 6 + rowTerm i 7 * lam ^ 7 = _
                ring
              rw [hrow_eq]
              dsimp only [rowTerm, hyperPlonkGate, hyperPlonkTables]
              exact mul_comm _ _
            rw [hEq]; exact hz_ne.symm
          have hsc := sumcheck_soundness (hyperPlonkGate bg.1 bg.2 lam)
            (hyperPlonkGatePoly bg.1 bg.2 lam) (hyperPlonkGatePoly_natDegree_le bg.1 bg.2 lam)
            (hyperPlonkGatePoly_eval bg.1 bg.2 lam)
            (hyperPlonkTables T cellId z cols (TL bg) (TR bg)) 0 hsum_ne (H bg lam z)
          refine (MeasureTheory.measure_mono ?_).trans hsc
          intro r hr
          simp only [Set.mem_ofPred_eq, Equiv.refl_symm, Equiv.refl_apply, plonkPolyIOPAccepts,
            Bool.and_eq_true] at hr ⊢
          exact hr.2
        · rw [← ENNReal.add_div, ← Nat.cast_add]
          exact le_of_eq (by congr 1; exact_mod_cast (by ring : ν + 5 * ν = 6 * ν))
      · rw [← ENNReal.add_div, ← Nat.cast_add]
        exact le_of_eq (by congr 1; exact_mod_cast (by ring : 7 + 6 * ν = 6 * ν + 7))
    · have hemp : {q : F × (Fin ν → F) × (Fin ν → F) |
          plonkPolyIOPAccepts T cellId cols (TL bg) (TR bg) bg.1 bg.2 q.1 q.2.1 q.2.2
            (H bg q.1 q.2.1) = true} = ∅ := by
        ext q
        simp [plonkPolyIOPAccepts, rootIdx, hrt]
      simp [hemp]
  by_cases hrows :
      (∀ x : Fin (2 ^ ν),
        T.qMul x * cols 1 x * cols 2 x + T.qA x * cols 1 x + T.qB x * cols 2 x + T.qC x -
          T.qEn x * cols 3 x = 0) ∧
      (∀ x : Fin (2 ^ ν), T.qLink x * (cols 3 x - cols 0 x) = 0) ∧
      (∀ x : Fin (2 ^ ν), T.qBool x * cols 0 x * (cols 0 x - 1) = 0) ∧
      (∀ x : Fin (2 ^ ν), T.qZero x * cols 0 x = 0)
  · have hviol : ∃ p : Fin 4 × Fin (2 ^ ν), cols (T.perm p).1 (T.perm p).2 ≠ cols p.1 p.2 := by
      by_contra hall
      push Not at hall
      exact hunsat ⟨hrows.1, hrows.2.1, hrows.2.2.1, hrows.2.2.2, hall⟩
    have hperm_prob : (PMF.uniformOfFintype (F × F)).toOuterMeasure {bg : F × F |
        (∏ i : Fin (2 ^ ν), ∏ c : Fin 4, (cols c i + bg.1 * cellId (c, i) + bg.2)) =
        (∏ i : Fin (2 ^ ν), ∏ c : Fin 4, (cols c i + bg.1 * cellId (T.perm (c, i)) + bg.2))} ≤
        ((8 * 2 ^ ν : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
      have h0 := perm_grandProd_soundness cellId hinj T.perm (fun p ↦ cols p.1 p.2) hviol
      simp only [Fintype.prod_prod_type_right, Fintype.card_prod, Fintype.card_fin] at h0
      simpa only [show 2 * (4 * 2 ^ ν) = 8 * 2 ^ ν by ring] using h0
    refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
      (fun bg : F × F ↦
        (∏ i : Fin (2 ^ ν), ∏ c : Fin 4, (cols c i + bg.1 * cellId (c, i) + bg.2)) ≠
        (∏ i : Fin (2 ^ ν), ∏ c : Fin 4, (cols c i + bg.1 * cellId (T.perm (c, i)) + bg.2)))
      _ (p_top := ((8 * 2 ^ ν : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
      (p_bot := ((6 * ν + 7 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ?_ ?_).trans ?_
    · simpa only [not_not] using hperm_prob
    · intro bg hprod_ne
      refine hinner bg fun hrt ↦ ?_
      by_contra hall
      have h4 : ∀ f : Fin 4 → F, f 0 * f 1 * f 2 * f 3 = ∏ c : Fin 4, f c := fun f ↦ by
        simp [Fin.prod_univ_four]
      have hL := grandProdTree_root_eq_prod
        (fun i ↦ ∏ c : Fin 4, (cols c i + bg.1 * cellId (c, i) + bg.2)) (TL bg)
        (fun i ↦ by
          have h : treeBot (TL bg) i - (cols 0 i + bg.1 * cellId (0, i) + bg.2) *
              (cols 1 i + bg.1 * cellId (1, i) + bg.2) * (cols 2 i + bg.1 * cellId (2, i) + bg.2) *
              (cols 3 i + bg.1 * cellId (3, i) + bg.2) = 0 :=
            by_contra fun hne ↦ hall ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hne))))⟩
          rw [← h4]; exact sub_eq_zero.mp h)
        (fun i hi ↦ by
          have h : (1 - eqVec (bitVec (0 : Fin (2 ^ ν))) i) *
              (treeTop (TL bg) i - treeEven (TL bg) i * treeOdd (TL bg) i) = 0 :=
            by_contra fun hne ↦
              hall ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hne))))))⟩
          rw [eqVec_bitVec] at h
          have hne0 : (0 : Fin (2 ^ ν)) ≠ i := fun h0 ↦ by
            have := congrArg Fin.val h0; dsimp at this; omega
          simp only [hne0, ↓reduceIte, sub_zero, one_mul, treeTop, splitLeft_apply, treeEven,
            treeOdd] at h
          exact sub_eq_zero.mp h)
      have hR := grandProdTree_root_eq_prod
        (fun i ↦ ∏ c : Fin 4, (cols c i + bg.1 * cellId (T.perm (c, i)) + bg.2)) (TR bg)
        (fun i ↦ by
          have h : treeBot (TR bg) i - (cols 0 i + bg.1 * cellId (T.perm (0, i)) + bg.2) *
              (cols 1 i + bg.1 * cellId (T.perm (1, i)) + bg.2) *
              (cols 2 i + bg.1 * cellId (T.perm (2, i)) + bg.2) *
              (cols 3 i + bg.1 * cellId (T.perm (3, i)) + bg.2) = 0 :=
            by_contra fun hne ↦ hall ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hne)))))⟩
          rw [← h4]; exact sub_eq_zero.mp h)
        (fun i hi ↦ by
          have h : (1 - eqVec (bitVec (0 : Fin (2 ^ ν))) i) *
              (treeTop (TR bg) i - treeEven (TR bg) i * treeOdd (TR bg) i) = 0 :=
            by_contra fun hne ↦
              hall ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hne))))))⟩
          rw [eqVec_bitVec] at h
          have hne0 : (0 : Fin (2 ^ ν)) ≠ i := fun h0 ↦ by
            have := congrArg Fin.val h0; dsimp at this; omega
          simp only [hne0, ↓reduceIte, sub_zero, one_mul, treeTop, splitLeft_apply, treeEven,
            treeOdd] at h
          exact sub_eq_zero.mp h)
      exact hprod_ne (hL.symm.trans (hrt.trans hR))
    · rw [← ENNReal.add_div, ← Nat.cast_add, add_assoc]
  · have hrow_ex : ∃ x₀ : Fin (2 ^ ν),
        (T.qMul x₀ * cols 1 x₀ * cols 2 x₀ + T.qA x₀ * cols 1 x₀ + T.qB x₀ * cols 2 x₀ +
          T.qC x₀ - T.qEn x₀ * cols 3 x₀ ≠ 0) ∨
        T.qLink x₀ * (cols 3 x₀ - cols 0 x₀) ≠ 0 ∨
        T.qBool x₀ * cols 0 x₀ * (cols 0 x₀ - 1) ≠ 0 ∨
        T.qZero x₀ * cols 0 x₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hrows ⟨fun x ↦ (hall x).1, fun x ↦ (hall x).2.1, fun x ↦ (hall x).2.2.1,
        fun x ↦ (hall x).2.2.2⟩
    refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
      (fun _ : F × F ↦ True) _ (p_top := 0)
      (p_bot := ((6 * ν + 7 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
      (by simp) fun bg _ ↦ hinner bg fun _ ↦ by
        obtain ⟨x₀, h | h | h | h⟩ := hrow_ex
        · exact ⟨x₀, Or.inl h⟩
        · exact ⟨x₀, Or.inr (Or.inl h)⟩
        · exact ⟨x₀, Or.inr (Or.inr (Or.inl h))⟩
        · exact ⟨x₀, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩).trans (by rw [zero_add]; gcongr; omega)

end PaperLib.Complexity
