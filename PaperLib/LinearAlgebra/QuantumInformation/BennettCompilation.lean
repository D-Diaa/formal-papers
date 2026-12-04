/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Circuit.MultiOutput
public import PaperLib.LinearAlgebra.QuantumInformation.CircuitComplexity

import PaperLib.Computability.Circuit.Defs.Basic
import PaperLib.LinearAlgebra.QuantumInformation.Defs
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Basic

/-!
# Bennett Ancilla-Clean Reversible Compilation into the Toffoli Gate Basis

This module constructs Bennett's ancilla-clean reversible compiler from arbitrary single- and
multi-output De Morgan Boolean circuits into classical `{X, CX, CCX}` elementary quantum circuits,
establishing classicality, linear Toffoli and total gate bounds (`≤ 2 * C.size` Toffoli gates and
`≤ 12 * C.size + m` elementary gates), exact computational-basis unitary action with full ancilla
uncomputation, sequential composition compatibility, and modular register embeddings under
standard Lean axioms.

## Main declarations

* **Register layout**: `regInIdx`, `regAncIdx`, `regOutIdx`, `bennettState`, `bennettState_ext`.
* **Reversible gadgets**: `wireXorGadget`, `gateComputeGadget`, `bennettForwardGates`,
  `bennettOutputXor`, `bennettCompileMulti`, `bennettCompileSingle`.
* **Gate bounds and unitary semantics**: `elemCircuitIsClassical_bennettCompileMulti`,
  `elemCountToffoli_bennettCompileMulti_le`, `length_bennettCompileMulti_le`,
  `elemCircuitEquiv_bennettForwardGates`, `elemCircuitEquiv_bennettOutputXor`,
  `elemCircuitEquiv_bennettCompileMulti`, `bennettCompileMulti_ket`, `bennettCompileSingle_ket`,
  `bennettCompileMulti_comp_reversible`, and `embedElemCircuit_bennettCompileMulti_comp`.
-/

public section

namespace PaperLib.LinearAlgebra.QuantumInformation

open BooleanCircuit _root_.QuantumInformation

/-! ### 1. Register Layout and Computational-Basis State Assembly -/

/-- Input register qubit index embedding into `Fin (n + s + m)`. -/
def regInIdx (n s m : ℕ) (i : Fin n) : Fin (n + s + m) := ⟨i.val, by omega⟩

/-- Definitional unfolding of `regInIdx`. -/
theorem regInIdx_def (n s m : ℕ) (i : Fin n) : regInIdx n s m i = ⟨i.val, by omega⟩ := by rfl

/-- Underlying natural-number value of `regInIdx`. -/
@[simp]
theorem regInIdx_val (n s m : ℕ) (i : Fin n) : (regInIdx n s m i).val = i.val := by rfl

/-- Ancilla register qubit index embedding into `Fin (n + s + m)`. -/
def regAncIdx (n s m : ℕ) (j : Fin s) : Fin (n + s + m) := ⟨n + j.val, by omega⟩

/-- Definitional unfolding of `regAncIdx`. -/
theorem regAncIdx_def (n s m : ℕ) (j : Fin s) : regAncIdx n s m j = ⟨n + j.val, by omega⟩ := by
  rfl

/-- Underlying natural-number value of `regAncIdx`. -/
@[simp]
theorem regAncIdx_val (n s m : ℕ) (j : Fin s) : (regAncIdx n s m j).val = n + j.val := by rfl

/-- Output register qubit index embedding into `Fin (n + s + m)`. -/
def regOutIdx (n s m : ℕ) (y : Fin m) : Fin (n + s + m) := ⟨n + s + y.val, by omega⟩

/-- Definitional unfolding of `regOutIdx`. -/
theorem regOutIdx_def (n s m : ℕ) (y : Fin m) :
    regOutIdx n s m y = ⟨n + s + y.val, by omega⟩ := by rfl

/-- Underlying natural-number value of `regOutIdx`. -/
@[simp]
theorem regOutIdx_val (n s m : ℕ) (y : Fin m) : (regOutIdx n s m y).val = n + s + y.val := by rfl

/-- `regInIdx n s m` is injective. -/
theorem regInIdx_injective (n s m : ℕ) : Function.Injective (regInIdx n s m) := fun _ _ h ↦ by
  have hv := congrArg Fin.val h
  simp only [regInIdx_val] at hv
  exact Fin.ext hv

/-- `regAncIdx n s m` is injective. -/
theorem regAncIdx_injective (n s m : ℕ) : Function.Injective (regAncIdx n s m) := fun _ _ h ↦ by
  have hv := congrArg Fin.val h; exact Fin.ext (by simp only [regAncIdx_val] at hv; omega)

/-- `regOutIdx n s m` is injective. -/
theorem regOutIdx_injective (n s m : ℕ) : Function.Injective (regOutIdx n s m) := fun _ _ h ↦ by
  have hv := congrArg Fin.val h; exact Fin.ext (by simp only [regOutIdx_val] at hv; omega)

/-- Input and ancilla register indices are disjoint. -/
@[simp]
theorem regInIdx_ne_regAncIdx (n s m : ℕ) (i : Fin n) (j : Fin s) :
    regInIdx n s m i ≠ regAncIdx n s m j := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [regInIdx_val, regAncIdx_val] at hv; omega

/-- Input and output register indices are disjoint. -/
@[simp]
theorem regInIdx_ne_regOutIdx (n s m : ℕ) (i : Fin n) (y : Fin m) :
    regInIdx n s m i ≠ regOutIdx n s m y := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [regInIdx_val, regOutIdx_val] at hv; omega

/-- Ancilla and output register indices are disjoint. -/
@[simp]
theorem regAncIdx_ne_regOutIdx (n s m : ℕ) (j : Fin s) (y : Fin m) :
    regAncIdx n s m j ≠ regOutIdx n s m y := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [regAncIdx_val, regOutIdx_val] at hv; omega

/-- Computational-basis bitstring on `n + s + m` qubits assembling an input register `v`,
an ancilla register `anc`, and an output register `out`. -/
def bennettState {n s m : ℕ} (v : Fin n → Bool) (anc : Fin s → Bool) (out : Fin m → Bool) :
    Fin (n + s + m) → Bool :=
  fun q ↦
    if h1 : q.val < n then v ⟨q.val, h1⟩
    else if h2 : q.val < n + s then anc ⟨q.val - n, by omega⟩
    else out ⟨q.val - (n + s), by omega⟩

/-- Definitional unfolding of `bennettState`. -/
theorem bennettState_def {n s m : ℕ} (v : Fin n → Bool) (anc : Fin s → Bool)
    (out : Fin m → Bool) (q : Fin (n + s + m)) :
    bennettState v anc out q =
      if h1 : q.val < n then v ⟨q.val, h1⟩
      else if h2 : q.val < n + s then anc ⟨q.val - n, by omega⟩
      else out ⟨q.val - (n + s), by omega⟩ := by rfl

/-- Evaluation of `bennettState` on the input register. -/
@[simp]
theorem bennettState_regInIdx {n s m : ℕ} (v : Fin n → Bool) (anc : Fin s → Bool)
    (out : Fin m → Bool) (i : Fin n) :
    bennettState v anc out (regInIdx n s m i) = v i := by
  simp [bennettState, regInIdx, i.isLt]

/-- Evaluation of `bennettState` on the ancilla register. -/
@[simp]
theorem bennettState_regAncIdx {n s m : ℕ} (v : Fin n → Bool) (anc : Fin s → Bool)
    (out : Fin m → Bool) (j : Fin s) :
    bennettState v anc out (regAncIdx n s m j) = anc j := by
  have h1 : ¬ n + j.val < n := by omega
  have h2 : n + j.val < n + s := by omega
  simp [bennettState, regAncIdx, h1, h2]

/-- Evaluation of `bennettState` on the output register. -/
@[simp]
theorem bennettState_regOutIdx {n s m : ℕ} (v : Fin n → Bool) (anc : Fin s → Bool)
    (out : Fin m → Bool) (y : Fin m) :
    bennettState v anc out (regOutIdx n s m y) = out y := by
  have h1 : ¬ n + s + y.val < n := by omega
  have h2 : ¬ n + s + y.val < n + s := by omega
  simp [bennettState, regOutIdx, h1, h2]

/-- Extensionality on `Fin (n + s + m) → Bool` via input, ancilla, and output registers. -/
theorem bennettState_ext {n s m : ℕ} {x₁ x₂ : Fin (n + s + m) → Bool}
    (hin : ∀ i : Fin n, x₁ (regInIdx n s m i) = x₂ (regInIdx n s m i))
    (hanc : ∀ j : Fin s, x₁ (regAncIdx n s m j) = x₂ (regAncIdx n s m j))
    (hout : ∀ y : Fin m, x₁ (regOutIdx n s m y) = x₂ (regOutIdx n s m y)) :
    x₁ = x₂ := by
  funext q
  by_cases h1 : q.val < n
  · exact (show q = regInIdx n s m ⟨q.val, h1⟩ from Fin.ext rfl) ▸ hin ⟨q.val, h1⟩
  · by_cases h2 : q.val < n + s
    · have hq : q = regAncIdx n s m ⟨q.val - n, by omega⟩ :=
        Fin.ext (by simp only [regAncIdx_val]; omega)
      exact hq ▸ hanc ⟨q.val - n, by omega⟩
    · have hq : q = regOutIdx n s m ⟨q.val - (n + s), by omega⟩ :=
        Fin.ext (by simp only [regOutIdx_val]; omega)
      exact hq ▸ hout ⟨q.val - (n + s), by omega⟩

/-! ### 2. Wire and De Morgan Gate Reversible Gadgets -/

private lemma update_bitFlip_xor {N : ℕ} (t : Fin N) (b : Bool) (x : Fin N → Bool) :
    (if b then bitFlip t x else x) = Function.update x t (xor (x t) b) := by
  funext q
  cases b
  · by_cases h : q = t
    · subst h; simp
    · simp [Function.update_of_ne h]
  · simp only [↓reduceIte, Bool.xor_true, bitFlip_apply]

private lemma elemGateEquiv_x_update {N : ℕ} (t : Fin N) (x : Fin N → Bool) :
    elemGateEquiv (ElementaryGate.x t) x = Function.update x t (!(x t)) := by
  rw [elemGateEquiv_x, bitFlip_apply]

private lemma elemGateEquiv_cx_update {N : ℕ} (c t : Fin N) (hc : c ≠ t) (x : Fin N → Bool) :
    elemGateEquiv (ElementaryGate.cx c t hc) x = Function.update x t (xor (x t) (x c)) := by
  rw [elemGateEquiv_cx, update_bitFlip_xor]

private lemma elemGateEquiv_toffoli_update {N : ℕ} (c₁ c₂ t : Fin N)
    (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (x : Fin N → Bool) :
    elemGateEquiv (ElementaryGate.toffoli c₁ c₂ t h₁ h₂) x =
      Function.update x t (xor (x t) (x c₁ && x c₂)) := by
  rw [elemGateEquiv_toffoli, update_bitFlip_xor]

private inductive WireRef (n s m k : ℕ)
  | const (b : Bool)
  | qubit (q : Fin (n + s + m)) (hlt : q.val < n + k)

private def classifyWire {n s m k : ℕ} (hk : k ≤ s) : Wire (Fin n) k → WireRef n s m k
  | .const b => .const b
  | .input i => .qubit (regInIdx n s m i) (by simp only [regInIdx_val]; omega)
  | .gate j =>
    .qubit (regAncIdx n s m ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)
      (by simp only [regAncIdx_val]; omega)

private lemma classifyWire_eval {n s m k : ℕ} (hk : k ≤ s)
    (v : Fin n → Bool) (prev : Fin k → Bool) (x : Fin (n + s + m) → Bool)
    (hvin : ∀ i : Fin n, x (regInIdx n s m i) = v i)
    (hprev : ∀ j : Fin k, x (regAncIdx n s m ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) = prev j)
    (w : Wire (Fin n) k) :
    match classifyWire hk w with
    | .const b => w.evalVal v prev = b
    | .qubit q _ => x q = w.evalVal v prev := by
  cases w with
  | const b => simp [classifyWire]
  | input i => simp [classifyWire, hvin]
  | gate j => simp [classifyWire, hprev]

/-- Toffoli-basis (`{X, CX}`) gadget XORing the Boolean value of wire `w` into target qubit `t`. -/
def wireXorGadget {n s m k : ℕ} (hk : k ≤ s) (t : Fin (n + s + m)) (ht : n + k ≤ t.val) :
    Wire (Fin n) k → List (ElementaryGate (n + s + m))
  | .const false => []
  | .const true => [.x t]
  | .input i =>
    [.cx (regInIdx n s m i) t
      (fun h ↦ by have := congrArg Fin.val h; simp only [regInIdx_val] at this; omega)]
  | .gate j =>
    [.cx (regAncIdx n s m ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) t
      (fun h ↦ by have := congrArg Fin.val h; simp only [regAncIdx_val] at this; omega)]

/-- Every `wireXorGadget` uses only classical elementary gates. -/
theorem wireXorGadget_isClassical {n s m k : ℕ} (hk : k ≤ s) (t : Fin (n + s + m))
    (ht : n + k ≤ t.val) (w : Wire (Fin n) k) :
    elemCircuitIsClassical (wireXorGadget hk t ht w) := by
  cases w with
  | const b => cases b <;> simp [wireXorGadget]
  | input i => simp [wireXorGadget]
  | gate j => simp [wireXorGadget]

/-- Every `wireXorGadget` uses zero Toffoli gates. -/
@[simp]
theorem elemCountToffoli_wireXorGadget {n s m k : ℕ} (hk : k ≤ s) (t : Fin (n + s + m))
    (ht : n + k ≤ t.val) (w : Wire (Fin n) k) :
    elemCountToffoli (wireXorGadget hk t ht w) = 0 := by
  cases w with
  | const b => cases b <;> simp [wireXorGadget]
  | input i => simp [wireXorGadget]
  | gate j => simp [wireXorGadget]

/-- Every `wireXorGadget` has length at most `1`. -/
theorem length_wireXorGadget_le {n s m k : ℕ} (hk : k ≤ s) (t : Fin (n + s + m))
    (ht : n + k ≤ t.val) (w : Wire (Fin n) k) :
    (wireXorGadget hk t ht w).length ≤ 1 := by
  cases w with
  | const b => cases b <;> simp [wireXorGadget]
  | input i => simp [wireXorGadget]
  | gate j => simp [wireXorGadget]

/-- Classical permutation action of `wireXorGadget`: XORs `w.evalVal v prev` into target `t`. -/
theorem elemCircuitEquiv_wireXorGadget {n s m k : ℕ} (hk : k ≤ s) (t : Fin (n + s + m))
    (ht : n + k ≤ t.val) (v : Fin n → Bool) (prev : Fin k → Bool)
    (x : Fin (n + s + m) → Bool)
    (hvin : ∀ i : Fin n, x (regInIdx n s m i) = v i)
    (hprev : ∀ j : Fin k, x (regAncIdx n s m ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) = prev j)
    (w : Wire (Fin n) k) :
    elemCircuitEquiv (wireXorGadget hk t ht w) x =
      Function.update x t (xor (x t) (w.evalVal v prev)) := by
  cases w with
  | const b =>
    cases b
    · simp only [wireXorGadget, elemCircuitEquiv_nil, Equiv.refl_apply, Wire.evalVal_const_bool,
        Bool.xor_false, Function.update_eq_self]
    · simp only [wireXorGadget, elemCircuitEquiv_cons, elemCircuitEquiv_nil, Equiv.trans_apply,
        Equiv.refl_apply, Wire.evalVal_const_bool, Bool.xor_true, elemGateEquiv_x_update]
  | input i =>
    simp only [wireXorGadget, elemCircuitEquiv_cons, elemCircuitEquiv_nil, Equiv.trans_apply,
      Equiv.refl_apply, elemGateEquiv_cx_update, Wire.evalVal_input, hvin]
  | gate j =>
    simp only [wireXorGadget, elemCircuitEquiv_cons, elemCircuitEquiv_nil, Equiv.trans_apply,
      Equiv.refl_apply, elemGateEquiv_cx_update, Wire.evalVal_gate, hprev]

private lemma deMorgan_or_gadget_equiv {N : ℕ} (q₁ q₂ t : Fin N)
    (h₁₂ : q₁ ≠ q₂) (h₁ : q₁ ≠ t) (h₂ : q₂ ≠ t) (x : Fin N → Bool) :
    elemCircuitEquiv
        ([ElementaryGate.x q₁, ElementaryGate.x q₂, ElementaryGate.toffoli q₁ q₂ t h₁ h₂,
          ElementaryGate.x q₁, ElementaryGate.x q₂, ElementaryGate.x t]) x =
      Function.update x t (xor (x t) (x q₁ || x q₂)) := by
  simp only [elemCircuitEquiv_cons, elemCircuitEquiv_nil, Equiv.trans_apply, Equiv.refl_apply,
    elemGateEquiv_x_update, elemGateEquiv_toffoli_update]
  funext q
  by_cases hqt : q = t
  · subst hqt
    simp only [Function.update_self, Function.update_of_ne h₁.symm, Function.update_of_ne h₂.symm,
      Function.update_of_ne h₁₂, Function.update_of_ne h₁₂.symm]
    cases x q₁ <;> cases x q₂ <;> cases x q <;> rfl
  · by_cases hq2 : q = q₂
    · subst hq2
      simp only [Function.update_of_ne hqt, Function.update_self,
        Function.update_of_ne h₁₂.symm, Bool.not_not]
    · by_cases hq1 : q = q₁
      · subst hq1
        simp only [Function.update_of_ne hqt, Function.update_of_ne hq2, Function.update_self,
          Bool.not_not]
      · simp only [Function.update_of_ne hqt, Function.update_of_ne hq2, Function.update_of_ne hq1]

/-- Toffoli-basis (`{X, CX, CCX}`) gadget XORing the Boolean value of a De Morgan gate `g` into
target qubit `t`, leaving all other qubits invariant. -/
def gateComputeGadget {n s m k : ℕ} (hk : k ≤ s) (t : Fin (n + s + m)) (ht : n + k ≤ t.val) :
    Gate (Fin n) k → List (ElementaryGate (n + s + m))
  | .compl w => wireXorGadget hk t ht w ++ [.x t]
  | .inf w₁ w₂ =>
    match classifyWire hk w₁, classifyWire hk w₂ with
    | .const false, _ => []
    | .const true, _ => wireXorGadget hk t ht w₂
    | .qubit _ _, .const false => []
    | .qubit _ _, .const true => wireXorGadget hk t ht w₁
    | .qubit q₁ h₁, .qubit q₂ h₂ =>
      have hq₁t : q₁ ≠ t := fun h ↦ by have := congrArg Fin.val h; omega
      have hq₂t : q₂ ≠ t := fun h ↦ by have := congrArg Fin.val h; omega
      if q₁ = q₂ then [.cx q₁ t hq₁t] else [.toffoli q₁ q₂ t hq₁t hq₂t]
  | .sup w₁ w₂ =>
    match classifyWire hk w₁, classifyWire hk w₂ with
    | .const true, _ => [.x t]
    | .const false, _ => wireXorGadget hk t ht w₂
    | .qubit _ _, .const true => [.x t]
    | .qubit _ _, .const false => wireXorGadget hk t ht w₁
    | .qubit q₁ h₁, .qubit q₂ h₂ =>
      have hq₁t : q₁ ≠ t := fun h ↦ by have := congrArg Fin.val h; omega
      have hq₂t : q₂ ≠ t := fun h ↦ by have := congrArg Fin.val h; omega
      if q₁ = q₂ then [.cx q₁ t hq₁t]
      else [.x q₁, .x q₂, .toffoli q₁ q₂ t hq₁t hq₂t, .x q₁, .x q₂, .x t]

private lemma gateComputeGadget_rec {n s m k : ℕ} (hk : k ≤ s) (t : Fin (n + s + m))
    (ht : n + k ≤ t.val) (P : List (ElementaryGate (n + s + m)) → Prop)
    (hnil : P []) (hx : ∀ q, P [.x q]) (hcx : ∀ c t hct, P [.cx c t hct])
    (htof : ∀ c₁ c₂ t h₁ h₂, P [.toffoli c₁ c₂ t h₁ h₂])
    (hw : ∀ w, P (wireXorGadget hk t ht w))
    (hwx : ∀ w, P (wireXorGadget hk t ht w ++ [.x t]))
    (hor6 : ∀ q₁ q₂ h₁ h₂, P [.x q₁, .x q₂, .toffoli q₁ q₂ t h₁ h₂, .x q₁, .x q₂, .x t])
    (g : Gate (Fin n) k) : P (gateComputeGadget hk t ht g) := by
  cases g with
  | compl w => exact hwx w
  | inf w₁ w₂ =>
    dsimp only [gateComputeGadget]
    cases classifyWire hk w₁ with
    | const b => cases b <;> [exact hnil; exact hw w₂]
    | qubit q₁ h₁ =>
      cases classifyWire hk w₂ with
      | const b => cases b <;> [exact hnil; exact hw w₁]
      | qubit q₂ h₂ =>
        dsimp only
        split_ifs <;> [exact hcx _ _ _; exact htof _ _ _ _ _]
  | sup w₁ w₂ =>
    dsimp only [gateComputeGadget]
    cases classifyWire hk w₁ with
    | const b => cases b <;> [exact hw w₂; exact hx t]
    | qubit q₁ h₁ =>
      cases classifyWire hk w₂ with
      | const b => cases b <;> [exact hw w₁; exact hx t]
      | qubit q₂ h₂ =>
        dsimp only
        split_ifs <;> [exact hcx _ _ _; exact hor6 _ _ _ _]

/-- Every `gateComputeGadget` uses only classical elementary gates. -/
theorem gateComputeGadget_isClassical {n s m k : ℕ} (hk : k ≤ s) (t : Fin (n + s + m))
    (ht : n + k ≤ t.val) (g : Gate (Fin n) k) :
    elemCircuitIsClassical (gateComputeGadget hk t ht g) :=
  gateComputeGadget_rec hk t ht elemCircuitIsClassical
    (by simp) (fun _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp)
    (wireXorGadget_isClassical hk t ht)
    (fun w ↦ by simp [wireXorGadget_isClassical])
    (fun _ _ _ _ ↦ by simp) g

/-- Every `gateComputeGadget` uses at most `1` Toffoli gate. -/
theorem elemCountToffoli_gateComputeGadget_le {n s m k : ℕ} (hk : k ≤ s) (t : Fin (n + s + m))
    (ht : n + k ≤ t.val) (g : Gate (Fin n) k) :
    elemCountToffoli (gateComputeGadget hk t ht g) ≤ 1 :=
  gateComputeGadget_rec hk t ht (fun l ↦ elemCountToffoli l ≤ 1)
    (by simp) (fun _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp)
    (fun w ↦ by simp) (fun w ↦ by simp) (fun _ _ _ _ ↦ by simp) g

/-- The `gateComputeGadget` of a disjunction of two distinct input wires uses exactly `1`
Toffoli gate. -/
theorem elemCountToffoli_gateComputeGadget_sup_input_ne {n s m k : ℕ} (hk : k ≤ s)
    (t : Fin (n + s + m)) (ht : n + k ≤ t.val) {i j : Fin n} (hij : i ≠ j) :
    elemCountToffoli (gateComputeGadget hk t ht (Gate.sup (.input i) (.input j))) = 1 := by
  have hne : regInIdx n s m i ≠ regInIdx n s m j := fun h ↦ hij <| Fin.ext <| by
    have hv := congrArg Fin.val h
    simpa [regInIdx_val] using hv
  simp [gateComputeGadget, classifyWire, hne]

/-- Every `gateComputeGadget` has length at most `6`. -/
theorem length_gateComputeGadget_le {n s m k : ℕ} (hk : k ≤ s) (t : Fin (n + s + m))
    (ht : n + k ≤ t.val) (g : Gate (Fin n) k) :
    (gateComputeGadget hk t ht g).length ≤ 6 :=
  gateComputeGadget_rec hk t ht (fun l ↦ l.length ≤ 6)
    (by simp) (fun _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp)
    (fun w ↦ le_trans (length_wireXorGadget_le hk t ht w) (by decide))
    (fun w ↦ by
      have hw := length_wireXorGadget_le hk t ht w
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega)
    (fun _ _ _ _ ↦ by simp) g

private lemma bool_inf_eq (a b : Bool) : (a ⊓ b) = (a && b) := by cases a <;> cases b <;> rfl

private lemma bool_sup_eq (a b : Bool) : (a ⊔ b) = (a || b) := by cases a <;> cases b <;> rfl

/-- Classical permutation action of `gateComputeGadget`: XORs `g.evalVal v prev` into target `t`.
-/
theorem elemCircuitEquiv_gateComputeGadget {n s m k : ℕ} (hk : k ≤ s) (t : Fin (n + s + m))
    (ht : n + k ≤ t.val) (v : Fin n → Bool) (prev : Fin k → Bool)
    (x : Fin (n + s + m) → Bool)
    (hvin : ∀ i : Fin n, x (regInIdx n s m i) = v i)
    (hprev : ∀ j : Fin k, x (regAncIdx n s m ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) = prev j)
    (g : Gate (Fin n) k) :
    elemCircuitEquiv (gateComputeGadget hk t ht g) x =
      Function.update x t (xor (x t) (g.evalVal v prev)) := by
  cases g with
  | compl w =>
    simp only [gateComputeGadget, elemCircuitEquiv_append, elemCircuitEquiv_cons,
      elemCircuitEquiv_nil, Equiv.trans_apply, Equiv.refl_apply,
      elemCircuitEquiv_wireXorGadget hk t ht v prev x hvin hprev w,
      elemGateEquiv_x_update, Function.update_idem, Function.update_self, Gate.evalVal_compl]
    congr 1
    cases x t <;> cases w.evalVal v prev <;> rfl
  | inf w₁ w₂ =>
    have he₁ := classifyWire_eval hk v prev x hvin hprev w₁
    have he₂ := classifyWire_eval hk v prev x hvin hprev w₂
    dsimp only [gateComputeGadget]
    rw [Gate.evalVal_inf, bool_inf_eq]
    cases h₁ : classifyWire hk w₁ with
    | const b₁ =>
      rw [h₁] at he₁
      cases b₁
      · simp only [elemCircuitEquiv_nil, Equiv.refl_apply, he₁, Bool.false_and, Bool.xor_false,
          Function.update_eq_self]
      · simpa only [he₁, Bool.true_and] using
          elemCircuitEquiv_wireXorGadget hk t ht v prev x hvin hprev w₂
    | qubit q₁ hlt₁ =>
      rw [h₁] at he₁
      cases h₂ : classifyWire hk w₂ with
      | const b₂ =>
        rw [h₂] at he₂
        cases b₂
        · simp only [elemCircuitEquiv_nil, Equiv.refl_apply, he₂, Bool.and_false, Bool.xor_false,
            Function.update_eq_self]
        · simpa only [he₂, Bool.and_true] using
            elemCircuitEquiv_wireXorGadget hk t ht v prev x hvin hprev w₁
      | qubit q₂ hlt₂ =>
        rw [h₂] at he₂
        dsimp only
        split_ifs with heq
        · subst heq
          simp only [elemCircuitEquiv_cons, elemCircuitEquiv_nil, Equiv.trans_apply,
            Equiv.refl_apply, elemGateEquiv_cx_update, ← he₁, ← he₂, Bool.and_self]
        · simp only [elemCircuitEquiv_cons, elemCircuitEquiv_nil, Equiv.trans_apply,
            Equiv.refl_apply, elemGateEquiv_toffoli_update, ← he₁, ← he₂]
  | sup w₁ w₂ =>
    have he₁ := classifyWire_eval hk v prev x hvin hprev w₁
    have he₂ := classifyWire_eval hk v prev x hvin hprev w₂
    dsimp only [gateComputeGadget]
    rw [Gate.evalVal_sup, bool_sup_eq]
    cases h₁ : classifyWire hk w₁ with
    | const b₁ =>
      rw [h₁] at he₁
      cases b₁
      · simpa only [he₁, Bool.false_or] using
          elemCircuitEquiv_wireXorGadget hk t ht v prev x hvin hprev w₂
      · simp only [elemCircuitEquiv_cons, elemCircuitEquiv_nil, Equiv.trans_apply,
          Equiv.refl_apply, elemGateEquiv_x_update, he₁, Bool.true_or, Bool.xor_true]
    | qubit q₁ hlt₁ =>
      rw [h₁] at he₁
      cases h₂ : classifyWire hk w₂ with
      | const b₂ =>
        rw [h₂] at he₂
        cases b₂
        · simpa only [he₂, Bool.or_false] using
            elemCircuitEquiv_wireXorGadget hk t ht v prev x hvin hprev w₁
        · simp only [elemCircuitEquiv_cons, elemCircuitEquiv_nil, Equiv.trans_apply,
            Equiv.refl_apply, elemGateEquiv_x_update, he₂, Bool.or_true, Bool.xor_true]
      | qubit q₂ hlt₂ =>
        rw [h₂] at he₂
        dsimp only
        split_ifs with heq
        · subst heq
          simp only [elemCircuitEquiv_cons, elemCircuitEquiv_nil, Equiv.trans_apply,
            Equiv.refl_apply, elemGateEquiv_cx_update, ← he₁, ← he₂, Bool.or_self]
        · rw [deMorgan_or_gadget_equiv q₁ q₂ t heq _ _ x, ← he₁, ← he₂]

/-! ### 3. Bennett Compilation, Gate Bounds, and Exact Unitary Action -/

private def forwardGatesAux {n : ℕ} (C : Circuit (Fin n)) (m : ℕ) :
    (k : ℕ) → k ≤ C.size → List (ElementaryGate (n + C.size + m))
  | 0, _ => []
  | k + 1, hk =>
    forwardGatesAux C m k (Nat.le_of_succ_le hk) ++
      gateComputeGadget (Nat.le_of_succ_le hk) (regAncIdx n C.size m ⟨k, hk⟩)
        (by simp only [regAncIdx_val]; exact le_rfl) (C.gates ⟨k, hk⟩)

private def outputXorAux {n m : ℕ} (C : MultiCircuit (Fin n) (Fin m)) :
    (r : ℕ) → r ≤ m → List (ElementaryGate (n + C.base.size + m))
  | 0, _ => []
  | r + 1, hr =>
    outputXorAux C r (Nat.le_of_succ_le hr) ++
      wireXorGadget (le_refl C.base.size)
        (regOutIdx n C.base.size m ⟨r, hr⟩)
        (by simp only [regOutIdx_val]; omega)
        (C.outputs ⟨r, hr⟩)

/-- Forward gate-evaluation pass of the Bennett compiler for `C : Circuit (Fin n)` with `m`
output qubits. -/
def bennettForwardGates {n : ℕ} (C : Circuit (Fin n)) (m : ℕ) :
    List (ElementaryGate (n + C.size + m)) :=
  forwardGatesAux C m C.size le_rfl

/-- Output XOR copy pass of the Bennett compiler for `C : MultiCircuit (Fin n) (Fin m)`. -/
def bennettOutputXor {n m : ℕ} (C : MultiCircuit (Fin n) (Fin m)) :
    List (ElementaryGate (n + C.base.size + m)) :=
  outputXorAux C m le_rfl

/-- Full ancilla-clean Bennett Toffoli-basis compilation of a multi-output Boolean circuit
`C : MultiCircuit (Fin n) (Fin m)` into `ElementaryGate (n + C.size + m)`:
forward pass, output XOR pass, and reverse uncomputation pass. -/
def bennettCompileMulti {n m : ℕ} (C : MultiCircuit (Fin n) (Fin m)) :
    List (ElementaryGate (n + C.size + m)) :=
  embedElemCircuit (finCongr (congrArg (fun s ↦ n + s + m) C.base_size)).toEmbedding
    ((bennettForwardGates C.base m ++ bennettOutputXor C) ++ (bennettForwardGates C.base m).reverse)

/-- Definitional unfolding of `bennettCompileMulti`. -/
theorem bennettCompileMulti_def {n m : ℕ} (C : MultiCircuit (Fin n) (Fin m)) :
    bennettCompileMulti C =
      embedElemCircuit (finCongr (congrArg (fun s ↦ n + s + m) C.base_size)).toEmbedding
        ((bennettForwardGates C.base m ++ bennettOutputXor C) ++
          (bennettForwardGates C.base m).reverse) := by
  rfl

/-- Ancilla-clean Bennett Toffoli-basis compilation of a single-output Boolean circuit
`C : Circuit (Fin n)` into `ElementaryGate (n + C.size + 1)`. -/
def bennettCompileSingle {n : ℕ} (C : Circuit (Fin n)) :
    List (ElementaryGate (n + C.size + 1)) :=
  embedElemCircuit
    (finCongr (congrArg (fun s ↦ n + s + 1)
      (MultiCircuit.size_mk C (fun _ : Fin 1 ↦ C.output)))).toEmbedding
    (bennettCompileMulti (⟨C, fun _ : Fin 1 ↦ C.output⟩ : MultiCircuit (Fin n) (Fin 1)))

/-- Definitional unfolding of `bennettCompileSingle`. -/
theorem bennettCompileSingle_def {n : ℕ} (C : Circuit (Fin n)) :
    bennettCompileSingle C =
      embedElemCircuit
        (finCongr (congrArg (fun s ↦ n + s + 1)
          (MultiCircuit.size_mk C (fun _ : Fin 1 ↦ C.output)))).toEmbedding
        (bennettCompileMulti (⟨C, fun _ : Fin 1 ↦ C.output⟩ : MultiCircuit (Fin n) (Fin 1))) := by
  rfl

private lemma forwardGatesAux_isClassical {n : ℕ} (C : Circuit (Fin n)) (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ C.size), elemCircuitIsClassical (forwardGatesAux C m k hk)
  | 0, _ => elemCircuitIsClassical_nil _
  | k + 1, hk => by
    rw [forwardGatesAux, elemCircuitIsClassical_append]
    exact ⟨forwardGatesAux_isClassical C m k (Nat.le_of_succ_le hk),
      gateComputeGadget_isClassical _ _ _ _⟩

private lemma outputXorAux_isClassical {n m : ℕ} (C : MultiCircuit (Fin n) (Fin m)) :
    ∀ (r : ℕ) (hr : r ≤ m), elemCircuitIsClassical (outputXorAux C r hr)
  | 0, _ => elemCircuitIsClassical_nil _
  | r + 1, hr => by
    rw [outputXorAux, elemCircuitIsClassical_append]
    exact ⟨outputXorAux_isClassical C r (Nat.le_of_succ_le hr),
      wireXorGadget_isClassical _ _ _ _⟩

private lemma elemCountToffoli_forwardGatesAux_le {n : ℕ} (C : Circuit (Fin n)) (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ C.size), elemCountToffoli (forwardGatesAux C m k hk) ≤ k
  | 0, _ => by simp [forwardGatesAux]
  | k + 1, hk => by
    rw [forwardGatesAux, elemCountToffoli_append]
    have h1 := elemCountToffoli_forwardGatesAux_le C m k (Nat.le_of_succ_le hk)
    have h2 := elemCountToffoli_gateComputeGadget_le (Nat.le_of_succ_le hk)
      (regAncIdx n C.size m ⟨k, hk⟩) (by simp only [regAncIdx_val]; exact le_rfl) (C.gates ⟨k, hk⟩)
    omega

private lemma elemCountToffoli_outputXorAux {n m : ℕ} (C : MultiCircuit (Fin n) (Fin m)) :
    ∀ (r : ℕ) (hr : r ≤ m), elemCountToffoli (outputXorAux C r hr) = 0
  | 0, _ => by simp [outputXorAux]
  | r + 1, hr => by
    rw [outputXorAux, elemCountToffoli_append,
      elemCountToffoli_outputXorAux C r (Nat.le_of_succ_le hr),
      elemCountToffoli_wireXorGadget]

private lemma length_forwardGatesAux_le {n : ℕ} (C : Circuit (Fin n)) (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ C.size), (forwardGatesAux C m k hk).length ≤ 6 * k
  | 0, _ => by simp [forwardGatesAux]
  | k + 1, hk => by
    rw [forwardGatesAux, List.length_append]
    have h1 := length_forwardGatesAux_le C m k (Nat.le_of_succ_le hk)
    have h2 := length_gateComputeGadget_le (Nat.le_of_succ_le hk)
      (regAncIdx n C.size m ⟨k, hk⟩) (by simp only [regAncIdx_val]; exact le_rfl) (C.gates ⟨k, hk⟩)
    omega

private lemma length_outputXorAux_le {n m : ℕ} (C : MultiCircuit (Fin n) (Fin m)) :
    ∀ (r : ℕ) (hr : r ≤ m), (outputXorAux C r hr).length ≤ r
  | 0, _ => by simp [outputXorAux]
  | r + 1, hr => by
    rw [outputXorAux, List.length_append]
    have h1 := length_outputXorAux_le C r (Nat.le_of_succ_le hr)
    have h2 := length_wireXorGadget_le (le_refl C.base.size)
      (regOutIdx n C.base.size m ⟨r, hr⟩)
      (by simp only [regOutIdx_val]; omega) (C.outputs ⟨r, hr⟩)
    omega

/-- The forward pass `bennettForwardGates C m` uses only classical `{X, CX, CCX}` gates. -/
theorem elemCircuitIsClassical_bennettForwardGates {n : ℕ} (C : Circuit (Fin n)) (m : ℕ) :
    elemCircuitIsClassical (bennettForwardGates C m) :=
  forwardGatesAux_isClassical C m C.size le_rfl

/-- The output XOR pass `bennettOutputXor C` uses only classical `{X, CX, CCX}` gates. -/
theorem elemCircuitIsClassical_bennettOutputXor {n m : ℕ} (C : MultiCircuit (Fin n) (Fin m)) :
    elemCircuitIsClassical (bennettOutputXor C) :=
  outputXorAux_isClassical C m le_rfl

/-- The forward pass `bennettForwardGates C m` uses at most `C.size` Toffoli gates. -/
theorem elemCountToffoli_bennettForwardGates_le {n : ℕ} (C : Circuit (Fin n)) (m : ℕ) :
    elemCountToffoli (bennettForwardGates C m) ≤ C.size :=
  elemCountToffoli_forwardGatesAux_le C m C.size le_rfl

/-- The output XOR pass `bennettOutputXor C` uses zero Toffoli gates. -/
@[simp]
theorem elemCountToffoli_bennettOutputXor {n m : ℕ} (C : MultiCircuit (Fin n) (Fin m)) :
    elemCountToffoli (bennettOutputXor C) = 0 :=
  elemCountToffoli_outputXorAux C m le_rfl

/-- Lower bound on the Toffoli count of `bennettForwardGates` from its first `k` gates. -/
theorem elemCountToffoli_bennettForwardGates_ge_first {n : ℕ} (C : Circuit (Fin n)) (m : ℕ)
    (hpos : 0 < C.size) :
    elemCountToffoli
        (gateComputeGadget (Nat.zero_le C.size) (regAncIdx n C.size m ⟨0, hpos⟩)
          (by simp only [regAncIdx_val]; exact le_rfl) (C.gates ⟨0, hpos⟩)) ≤
      elemCountToffoli (bennettForwardGates C m) := by
  have hmono : ∀ {k₁ k₂ : ℕ} (h₁ : k₁ ≤ C.size) (h₂ : k₂ ≤ C.size), k₁ ≤ k₂ →
      elemCountToffoli (forwardGatesAux C m k₁ h₁) ≤
        elemCountToffoli (forwardGatesAux C m k₂ h₂) := by
    intro k₁ k₂ h₁ h₂ hle
    induction k₂ with
    | zero =>
      have hk : k₁ = 0 := Nat.le_zero.mp hle
      subst hk; exact le_rfl
    | succ k₂ ih =>
      by_cases heq : k₁ = k₂ + 1
      · subst heq; exact le_rfl
      · have hk : k₁ ≤ k₂ := Nat.lt_succ_iff.mp (lt_of_le_of_ne hle heq)
        rw [forwardGatesAux, elemCountToffoli_append]
        exact le_trans (ih (Nat.le_of_succ_le h₂) hk) (Nat.le_add_right _ _)
  have h1 : 1 ≤ C.size := hpos
  have hstep := hmono h1 le_rfl h1
  simpa only [bennettForwardGates, forwardGatesAux, elemCountToffoli_append,
    elemCountToffoli_nil, zero_add] using hstep

/-- The Bennett compilation of any multi-output Boolean circuit uses only classical gates
(`X`, `CX`, `CCX`), with zero `H` and zero `Z` gates. -/
theorem elemCircuitIsClassical_bennettCompileMulti {n m : ℕ}
    (C : MultiCircuit (Fin n) (Fin m)) :
    elemCircuitIsClassical (bennettCompileMulti C) ∧
      elemCountH (bennettCompileMulti C) = 0 ∧
      elemCountZ (bennettCompileMulti C) = 0 := by
  have hcl : elemCircuitIsClassical (bennettCompileMulti C) := by
    rw [bennettCompileMulti_def, elemCircuitIsClassical_embedElemCircuit,
      elemCircuitIsClassical_append, elemCircuitIsClassical_append,
      elemCircuitIsClassical_reverse]
    exact ⟨⟨elemCircuitIsClassical_bennettForwardGates C.base m,
      elemCircuitIsClassical_bennettOutputXor C⟩,
      elemCircuitIsClassical_bennettForwardGates C.base m⟩
  have hhz := (elemCircuitIsClassical_iff_countH_countZ (bennettCompileMulti C)).mp hcl
  exact ⟨hcl, hhz.1, hhz.2⟩

/-- The Bennett compilation uses at most `2 * C.size` Toffoli gates (at most one per forward
gate and one per uncomputation gate). -/
theorem elemCountToffoli_bennettCompileMulti_le {n m : ℕ}
    (C : MultiCircuit (Fin n) (Fin m)) :
    elemCountToffoli (bennettCompileMulti C) ≤ 2 * C.size := by
  rw [bennettCompileMulti_def, elemCountToffoli_embedElemCircuit, elemCountToffoli_append,
    elemCountToffoli_append, elemCountToffoli_reverse]
  have hf := elemCountToffoli_bennettForwardGates_le C.base m
  have ho := elemCountToffoli_bennettOutputXor C
  have hsz := C.base_size
  omega

/-- The total elementary gate length of the Bennett compilation is at most `12 * C.size + m`. -/
theorem length_bennettCompileMulti_le {n m : ℕ} (C : MultiCircuit (Fin n) (Fin m)) :
    (bennettCompileMulti C).length ≤ 12 * C.size + m := by
  rw [bennettCompileMulti_def, embedElemCircuit_def, List.length_map, List.length_append,
    List.length_append, List.length_reverse]
  have hf := length_forwardGatesAux_le C.base m C.base.size le_rfl
  have ho := length_outputXorAux_le C m le_rfl
  have hsz := C.base_size
  simp only [bennettForwardGates, bennettOutputXor] at hf ho ⊢
  omega

private def prefixAnc {n : ℕ} (C : Circuit (Fin n)) (v : Fin n → Bool) (k : ℕ) :
    Fin C.size → Bool :=
  fun j ↦ if j.val < k then C.gateVal v j else false

private lemma elemCircuitEquiv_forwardGatesAux {n : ℕ} (C : Circuit (Fin n)) (m : ℕ)
    (v : Fin n → Bool) (b : Fin m → Bool) :
    ∀ (k : ℕ) (hk : k ≤ C.size),
      elemCircuitEquiv (forwardGatesAux C m k hk) (bennettState v (fun _ ↦ false) b) =
        bennettState v (prefixAnc C v k) b
  | 0, _ => by
    simp only [forwardGatesAux, elemCircuitEquiv_nil, Equiv.refl_apply]
    apply bennettState_ext <;> simp [prefixAnc]
  | k + 1, hk => by
    rw [forwardGatesAux, elemCircuitEquiv_append, Equiv.trans_apply,
      elemCircuitEquiv_forwardGatesAux C m v b k (Nat.le_of_succ_le hk)]
    rw [elemCircuitEquiv_gateComputeGadget (Nat.le_of_succ_le hk)
      (regAncIdx n C.size m ⟨k, hk⟩) (by simp only [regAncIdx_val]; exact le_rfl)
      v (fun j : Fin k ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt hk⟩)
      (bennettState v (prefixAnc C v k) b)
      (fun i ↦ bennettState_regInIdx v (prefixAnc C v k) b i)
      (fun j ↦ by rw [bennettState_regAncIdx]; simp only [prefixAnc, j.isLt, ↓reduceIte])
      (C.gates ⟨k, hk⟩)]
    apply bennettState_ext
    · intro i
      rw [Function.update_of_ne (regInIdx_ne_regAncIdx n C.size m i ⟨k, hk⟩),
        bennettState_regInIdx, bennettState_regInIdx]
    · intro j
      by_cases hjk : j = ⟨k, hk⟩
      · subst hjk
        rw [Function.update_self, bennettState_regAncIdx, bennettState_regAncIdx]
        simp only [prefixAnc, lt_self_iff_false, ↓reduceIte, Bool.false_xor, Nat.lt_succ_self]
        exact (C.gateVal_eq v ⟨k, hk⟩).symm
      · have hne : regAncIdx n C.size m j ≠ regAncIdx n C.size m ⟨k, hk⟩ :=
          fun h ↦ hjk (regAncIdx_injective n C.size m h)
        rw [Function.update_of_ne hne, bennettState_regAncIdx, bennettState_regAncIdx]
        have hval : j.val ≠ k := fun h ↦ hjk (Fin.ext h)
        simp only [prefixAnc]
        by_cases hlt : j.val < k
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have hlt' : ¬ j.val < k + 1 := by omega
          simp [hlt, hlt']
    · intro y
      rw [Function.update_of_ne (regAncIdx_ne_regOutIdx n C.size m ⟨k, hk⟩ y).symm,
        bennettState_regOutIdx, bennettState_regOutIdx]

/-- Forward pass `bennettForwardGates C m` computes all internal gate values `C.gateVal v` into
the ancilla register while preserving inputs and outputs. -/
theorem elemCircuitEquiv_bennettForwardGates {n : ℕ} (C : Circuit (Fin n)) (m : ℕ)
    (v : Fin n → Bool) (b : Fin m → Bool) :
    elemCircuitEquiv (bennettForwardGates C m) (bennettState v (fun _ ↦ false) b) =
      bennettState v (C.gateVal v) b := by
  rw [bennettForwardGates, elemCircuitEquiv_forwardGatesAux C m v b C.size le_rfl]
  apply bennettState_ext
  · intro i; simp
  · intro j; simp [prefixAnc, j.isLt]
  · intro y; simp

private def prefixOut {n m : ℕ} (C : MultiCircuit (Fin n) (Fin m))
    (v : Fin n → Bool) (b : Fin m → Bool) (r : ℕ) : Fin m → Bool :=
  fun y ↦ if y.val < r then xor (b y) (C.eval v y) else b y

private lemma elemCircuitEquiv_outputXorAux {n m : ℕ} (C : MultiCircuit (Fin n) (Fin m))
    (v : Fin n → Bool) (b : Fin m → Bool) :
    ∀ (r : ℕ) (hr : r ≤ m),
      elemCircuitEquiv (outputXorAux C r hr) (bennettState v (C.base.gateVal v) b) =
        bennettState v (C.base.gateVal v) (prefixOut C v b r)
  | 0, _ => by
    simp only [outputXorAux, elemCircuitEquiv_nil, Equiv.refl_apply]
    apply bennettState_ext <;> simp [prefixOut]
  | r + 1, hr => by
    rw [outputXorAux, elemCircuitEquiv_append, Equiv.trans_apply,
      elemCircuitEquiv_outputXorAux C v b r (Nat.le_of_succ_le hr)]
    rw [elemCircuitEquiv_wireXorGadget (le_refl C.base.size)
      (regOutIdx n C.base.size m ⟨r, hr⟩)
      (by simp only [regOutIdx_val]; omega)
      v (C.base.gateVal v)
      (bennettState v (C.base.gateVal v) (prefixOut C v b r))
      (fun i ↦ bennettState_regInIdx v (C.base.gateVal v) (prefixOut C v b r) i)
      (fun j ↦ bennettState_regAncIdx v (C.base.gateVal v) (prefixOut C v b r) j)
      (C.outputs ⟨r, hr⟩)]
    apply bennettState_ext
    · intro i
      rw [Function.update_of_ne (regInIdx_ne_regOutIdx n C.base.size m i ⟨r, hr⟩),
        bennettState_regInIdx, bennettState_regInIdx]
    · intro j
      rw [Function.update_of_ne (regAncIdx_ne_regOutIdx n C.base.size m j ⟨r, hr⟩),
        bennettState_regAncIdx, bennettState_regAncIdx]
    · intro y
      by_cases hyr : y = ⟨r, hr⟩
      · subst hyr
        rw [Function.update_self, bennettState_regOutIdx, bennettState_regOutIdx]
        simp only [prefixOut, lt_self_iff_false, ↓reduceIte, Nat.lt_succ_self,
          MultiCircuit.eval_def, Circuit.wireVal_def]
      · have hne : regOutIdx n C.base.size m y ≠ regOutIdx n C.base.size m ⟨r, hr⟩ :=
          fun h ↦ hyr (regOutIdx_injective n C.base.size m h)
        rw [Function.update_of_ne hne, bennettState_regOutIdx, bennettState_regOutIdx]
        have hval : y.val ≠ r := fun h ↦ hyr (Fin.ext h)
        simp only [prefixOut]
        by_cases hlt : y.val < r
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have hlt' : ¬ y.val < r + 1 := by omega
          simp [hlt, hlt']

private lemma bennettState_comp_finCongr {n s₁ s₂ m : ℕ} (hs : s₁ = s₂)
    (v : Fin n → Bool) (out : Fin m → Bool) :
    (bennettState v (fun _ : Fin s₂ ↦ false) out) ∘
        (finCongr (congrArg (fun s ↦ n + s + m) hs)).toEmbedding =
      bennettState v (fun _ : Fin s₁ ↦ false) out := by
  apply bennettState_ext
  · intro i
    have h : (finCongr (congrArg (fun s ↦ n + s + m) hs)).toEmbedding (regInIdx n s₁ m i) =
        regInIdx n s₂ m i := Fin.ext rfl
    simp only [Function.comp_apply, h, bennettState_regInIdx]
  · intro j
    have h : (finCongr (congrArg (fun s ↦ n + s + m) hs)).toEmbedding (regAncIdx n s₁ m j) =
        regAncIdx n s₂ m ⟨j.val, hs ▸ j.isLt⟩ := Fin.ext rfl
    simp only [Function.comp_apply, h, bennettState_regAncIdx]
  · intro y
    have h : (finCongr (congrArg (fun s ↦ n + s + m) hs)).toEmbedding (regOutIdx n s₁ m y) =
        regOutIdx n s₂ m y := Fin.ext (by simp [hs])
    simp only [Function.comp_apply, h, bennettState_regOutIdx]

private lemma finCongr_val {a b : ℕ} (h : a = b) (q : Fin a) : (finCongr h q).val = q.val := rfl

private lemma extend_finCongr_bennettState {n s₁ s₂ m : ℕ} (hs : s₁ = s₂)
    (v : Fin n → Bool) (out₁ out₂ : Fin m → Bool) :
    Function.extend (finCongr (congrArg (fun s ↦ n + s + m) hs)).toEmbedding
        (bennettState v (fun _ : Fin s₁ ↦ false) out₁)
        (bennettState v (fun _ : Fin s₂ ↦ false) out₂) =
      bennettState v (fun _ : Fin s₂ ↦ false) out₁ := by
  let e := (finCongr (congrArg (fun s ↦ n + s + m) hs)).toEmbedding
  apply bennettState_ext
  · intro i
    have h : regInIdx n s₂ m i = e (regInIdx n s₁ m i) := Fin.ext rfl
    conv_lhs => rw [h, e.injective.extend_apply]
    rw [bennettState_regInIdx, bennettState_regInIdx]
  · intro j
    have h : regAncIdx n s₂ m j = e (regAncIdx n s₁ m ⟨j.val, hs.symm ▸ j.isLt⟩) := Fin.ext rfl
    conv_lhs => rw [h, e.injective.extend_apply]
    rw [bennettState_regAncIdx, bennettState_regAncIdx]
  · intro y
    have h : regOutIdx n s₂ m y = e (regOutIdx n s₁ m y) :=
      Fin.ext (by simp only [e, Equiv.toEmbedding_apply, finCongr_val, regOutIdx_val, hs])
    conv_lhs => rw [h, e.injective.extend_apply]
    rw [bennettState_regOutIdx, bennettState_regOutIdx]

/-- Output XOR pass `bennettOutputXor C` XORs `C.eval v` into the output register while preserving
both the input register and the internal gate-value ancillas. -/
theorem elemCircuitEquiv_bennettOutputXor {n m : ℕ} (C : MultiCircuit (Fin n) (Fin m))
    (v : Fin n → Bool) (b : Fin m → Bool) :
    elemCircuitEquiv (bennettOutputXor C) (bennettState v (C.base.gateVal v) b) =
      bennettState v (C.base.gateVal v) (fun y ↦ xor (b y) (C.eval v y)) := by
  have ho := elemCircuitEquiv_outputXorAux C v b m le_rfl
  have ho' : prefixOut C v b m = fun y ↦ xor (b y) (C.eval v y) := by
    funext y; simp [prefixOut, y.isLt]
  rw [ho'] at ho
  exact ho

/-- Exact classical permutation semantics of `bennettCompileMulti` on zero-initialized ancillas. -/
theorem elemCircuitEquiv_bennettCompileMulti {n m : ℕ} (C : MultiCircuit (Fin n) (Fin m))
    (v : Fin n → Bool) (b : Fin m → Bool) :
    elemCircuitEquiv (bennettCompileMulti C) (bennettState v (fun _ ↦ false) b) =
      bennettState v (fun _ ↦ false) (fun y ↦ xor (b y) (C.eval v y)) := by
  rw [bennettCompileMulti_def, elemCircuitEquiv_embedElemCircuit,
    bennettState_comp_finCongr C.base_size v b, elemCircuitEquiv_append, elemCircuitEquiv_append,
    elemCircuitEquiv_reverse, Equiv.trans_apply, Equiv.trans_apply]
  have hf := elemCircuitEquiv_bennettForwardGates C.base m v b
  have ho := elemCircuitEquiv_bennettOutputXor C v b
  rw [hf, ho]
  have hun := elemCircuitEquiv_bennettForwardGates C.base m v (fun y ↦ xor (b y) (C.eval v y))
  rw [← hun, Equiv.symm_apply_apply]
  exact extend_finCongr_bennettState C.base_size v (fun y ↦ xor (b y) (C.eval v y)) b

/-- Computational-basis unitary action of `bennettCompileMulti` on `ket`. -/
theorem bennettCompileMulti_ket {n m : ℕ} (C : MultiCircuit (Fin n) (Fin m))
    (v : Fin n → Bool) (b : Fin m → Bool) :
    elemCircuitUnitary (bennettCompileMulti C) (ket (bennettState v (fun _ ↦ false) b)) =
      ket (bennettState v (fun _ ↦ false) (fun y ↦ xor (b y) (C.eval v y))) := by
  rw [elemCircuitUnitary_ket_of_isClassical (elemCircuitIsClassical_bennettCompileMulti C).1,
    elemCircuitEquiv_bennettCompileMulti]

/-- Computational-basis unitary action of `bennettCompileSingle` on `ket`. -/
theorem bennettCompileSingle_ket {n : ℕ} (C : Circuit (Fin n))
    (v : Fin n → Bool) (b : Bool) :
    elemCircuitUnitary (bennettCompileSingle C)
        (ket (bennettState v (fun _ ↦ false) (fun _ : Fin 1 ↦ b))) =
      ket (bennettState v (fun _ ↦ false) (fun _ : Fin 1 ↦ xor b (C.eval v))) := by
  let C' : MultiCircuit (Fin n) (Fin 1) := ⟨C, fun _ : Fin 1 ↦ C.output⟩
  have hsz : C'.size = C.size := MultiCircuit.size_mk C _
  have hcl : elemCircuitIsClassical (bennettCompileMulti C') :=
    (elemCircuitIsClassical_bennettCompileMulti C').1
  rw [bennettCompileSingle_def, embedElemCircuit_ket_of_isClassical _ hcl,
    bennettState_comp_finCongr hsz v (fun _ : Fin 1 ↦ b), elemCircuitEquiv_bennettCompileMulti,
    extend_finCongr_bennettState hsz v _ (fun _ : Fin 1 ↦ b)]
  congr 1
  apply bennettState_ext
  · intro i; simp
  · intro j; simp
  · intro y; simp only [C', bennettState_regOutIdx, MultiCircuit.eval_mk, Circuit.eval_def]

/-- Reversible compilation of sequential multi-output circuit composition `C₁.comp C₂`: its
Bennett compilation is classical (zero `H`/`Z`), uses at most `2 * (C₁.size + C₂.size)` Toffoli
gates, computes `C₂.eval (C₁.eval v)` cleanly into the output register while restoring all
ancillas to `false`, and cancels identically with its reverse. -/
theorem bennettCompileMulti_comp_reversible {n k m : ℕ}
    (C₁ : MultiCircuit (Fin n) (Fin k)) (C₂ : MultiCircuit (Fin k) (Fin m)) :
    let gs := bennettCompileMulti (C₁.comp C₂)
    elemCircuitIsClassical gs ∧
      elemCountH gs = 0 ∧
      elemCountZ gs = 0 ∧
      elemCountToffoli gs ≤ 2 * (C₁.size + C₂.size) ∧
      (∀ (v : Fin n → Bool) (b : Fin m → Bool),
        elemCircuitUnitary gs (ket (bennettState v (fun _ ↦ false) b)) =
          ket (bennettState v (fun _ ↦ false) (fun y ↦ xor (b y) (C₂.eval (C₁.eval v) y)))) ∧
      elemCircuitUnitary (gs ++ gs.reverse) =
        LinearIsometryEquiv.refl ℂ (QubitSpace (n + (C₁.comp C₂).size + m)) := by
  dsimp only
  have hcl := elemCircuitIsClassical_bennettCompileMulti (C₁.comp C₂)
  have htof : elemCountToffoli (bennettCompileMulti (C₁.comp C₂)) ≤ 2 * (C₁.size + C₂.size) :=
    (elemCountToffoli_bennettCompileMulti_le (C₁.comp C₂)).trans_eq (by rw [MultiCircuit.size_comp])
  refine ⟨hcl.1, hcl.2.1, hcl.2.2, htof, ?_, ?_⟩
  · intro v b
    rw [bennettCompileMulti_ket, MultiCircuit.eval_comp]
  · rw [elemCircuitUnitary_append, elemCircuitUnitary_append_reverse]

/-- Modular register embedding of `bennettCompileMulti (C₁.comp C₂)` along any injective wire
map `f`: preserves classicality, the Toffoli bound, unitary cancellation with its reverse, and
acts on embedded computational-basis kets via `Function.extend`. -/
theorem embedElemCircuit_bennettCompileMulti_comp {n k m N : ℕ}
    (C₁ : MultiCircuit (Fin n) (Fin k)) (C₂ : MultiCircuit (Fin k) (Fin m))
    (f : Fin (n + (C₁.comp C₂).size + m) ↪ Fin N) :
    let gs := bennettCompileMulti (C₁.comp C₂)
    elemCircuitIsClassical (embedElemCircuit f gs) ∧
      elemCountToffoli (embedElemCircuit f gs) ≤ 2 * (C₁.size + C₂.size) ∧
      (∀ (x : Fin N → Bool) (v : Fin n → Bool) (b : Fin m → Bool),
        x ∘ f = bennettState v (fun _ ↦ false) b →
        elemCircuitUnitary (embedElemCircuit f gs) (ket x) =
          ket (Function.extend f
            (bennettState v (fun _ ↦ false) (fun y ↦ xor (b y) (C₂.eval (C₁.eval v) y))) x)) ∧
      elemCircuitUnitary (embedElemCircuit f (gs ++ gs.reverse)) =
        LinearIsometryEquiv.refl ℂ (QubitSpace N) := by
  dsimp only
  have hmain := bennettCompileMulti_comp_reversible C₁ C₂
  refine ⟨(elemCircuitIsClassical_embedElemCircuit f _).mpr hmain.1, ?_, ?_, ?_⟩
  · rw [elemCountToffoli_embedElemCircuit]
    exact hmain.2.2.2.1
  · intro x v b hxf
    rw [embedElemCircuit_ket_of_isClassical f hmain.1 x, hxf,
      elemCircuitEquiv_bennettCompileMulti, MultiCircuit.eval_comp]
  · have hnil : elemCircuitUnitary (embedElemCircuit f ([] : List (ElementaryGate _))) =
        LinearIsometryEquiv.refl ℂ (QubitSpace N) := by
      rw [embedElemCircuit_nil, elemCircuitUnitary_nil]
    rw [← hnil]
    apply elemCircuitUnitary_embedElemCircuit_congr f
    rw [hmain.2.2.2.2.2, elemCircuitUnitary_nil]

end PaperLib.LinearAlgebra.QuantumInformation

end
