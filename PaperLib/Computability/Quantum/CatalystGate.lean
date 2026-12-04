/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Circuit.Quantum.Controlled
public import CslibFrontier.Computability.Circuit.Quantum.Input
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.Uniform

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hadamard-Eigenstate Catalyst and Controlled Gate Enumeration

This module constructs the normalized single-qubit `+1`-eigenstate `catalystQubit` of the Hadamard
gate, implements exact classically-controlled Hadamard, NOT, CNOT, and Toffoli gates over
`{Hadamard, NOT, CNOT, Toffoli}` via Fredkin (`CNOT`–`Toffoli`–`CNOT`) controlled-swap conjugation
(`controlledGateCodes`), and proves polynomial-time enumeration of all well-formed gates on `W`
qubits (`allValidGates`). All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Computability.Quantum.catalystQubit`: unit 1-qubit state fixed by the Hadamard gate.
* `PaperLib.Computability.Quantum.fredkinCodes`,
  `PaperLib.Computability.Quantum.controlledGateCodes`: Fredkin controlled-swap and controlled gate
  simulation over `{Hadamard, NOT, CNOT, Toffoli}`.
* `PaperLib.Computability.Quantum.allValidGates`: complete polynomial-size list of well-formed gates
  on `W` qubits.

## Main results

* `PaperLib.Computability.Quantum.norm_catalystQubit`,
  `PaperLib.Computability.Quantum.eval_hadamard_catalystQubit`: `catalystQubit` has unit norm and
  satisfies `H |cat⟩ = |cat⟩`.
* `PaperLib.Computability.Quantum.eval_controlledGateCodes`: exact conditional gate evaluation
  leaving `catalystQubit` unentangled.
* `PaperLib.Computability.Quantum.wellFormed_mem_allValidGates`,
  `PaperLib.Computability.Quantum.computableInPolyTime_allValidGates`: completeness and
  polynomial-time computability of `allValidGates`.

## References

* A. Yu. Kitaev, A. H. Shen, and M. N. Vyalyi, *Classical and Quantum Computation* (2002), Graduate
  Studies in Mathematics 47, American Mathematical Society, Section 8.3, ISBN 978-0-8218-3229-5.

## Tags

quantum circuits, catalyst state, controlled Hadamard, Fredkin gate, universal quantum simulation
-/

public section

namespace PaperLib.Computability.Quantum

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Finset
open _root_.Turing.MultiTapeTM (ComputableInPolyTime encList encPair encUnary)

/-! ### 1. Hadamard-eigenstate catalyst, Fredkin controlled gates, and gate enumeration -/

/-- Unnormalized `+1`-eigenvector `|0⟩ + H |0⟩` of the single-qubit Hadamard gate. -/
private noncomputable def rawCatalyst : Qubits 1 :=
  ket (fun _ ↦ false) +
    Circuit.eval (Circuit.ofCodes 1 [(true, 0, [])]) (ket (fun _ ↦ false))

private lemma rawCatalyst_ne_zero : rawCatalyst ≠ 0 := by
  intro h
  have h0 : rawCatalyst.ofLp (fun _ ↦ false) = 0 := by rw [h]; rfl
  obtain ⟨pg, hpg⟩ : ∃ pg, toPlacedGate? 1 (true, 0, []) = some pg :=
    Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr ⟨by omega, rfl⟩)
  have heval : Circuit.eval (Circuit.ofCodes 1 [(true, 0, [])]) (ket (fun _ ↦ false)) =
      pg.eval (ket (fun _ ↦ false)) := by
    simp [Circuit.ofCodes, hpg]
  have h10 : (1 : ℂ) + ((Real.sqrt 2 : ℂ))⁻¹ = 0 := by
    simpa [rawCatalyst, heval, eval_toPlacedGate_hadamard_ket hpg (by omega),
      Fintype.sum_bool] using h0
  have h0' : ((1 + (Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 0 := by push_cast; exact h10
  have hreal : (1 : ℝ) + (Real.sqrt 2)⁻¹ = 0 := Complex.ofReal_eq_zero.mp h0'
  have : 0 < (Real.sqrt 2)⁻¹ := by positivity
  linarith

/-- Normalized single-qubit **catalyst state** `(|0⟩ + H |0⟩) / ‖|0⟩ + H |0⟩‖` on `Qubits 1`. -/
noncomputable def catalystQubit : Qubits 1 :=
  ((‖rawCatalyst‖⁻¹ : ℝ) : ℂ) • rawCatalyst

/-- `catalystQubit` has unit norm. -/
@[simp]
theorem norm_catalystQubit : ‖catalystQubit‖ = 1 := by
  have hne : ‖rawCatalyst‖ ≠ 0 := norm_ne_zero_iff.mpr rawCatalyst_ne_zero
  rw [catalystQubit, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_norm, inv_mul_cancel₀ hne]

/-- `catalystQubit` is fixed by the single-qubit Hadamard gate (`H |cat⟩ = |cat⟩`). -/
@[simp]
theorem eval_hadamard_catalystQubit :
    Circuit.eval (Circuit.ofCodes 1 [(true, 0, [])]) catalystQubit = catalystQubit := by
  have hwf : ∀ g ∈ ([(true, 0, [])] : List GateCode), WellFormed 1 g := by
    simp [WellFormed]
  have hinv := Circuit.eval_ofCodes_reverse hwf (ket (fun _ ↦ false))
  simp only [List.reverse_singleton] at hinv
  rw [catalystQubit, map_smul, rawCatalyst, map_add, hinv, add_comm]

/-- 3-gate Fredkin (`CNOT`–`Toffoli`–`CNOT`) controlled-swap of `t` and `cat` controlled by `ctrl`.
-/
def fredkinCodes (ctrl t cat : ℕ) : List GateCode :=
  [(false, t, [cat]), (false, cat, [ctrl, t]), (false, t, [cat])]

/-- Controlled simulation of any gate `g` using classical control wire `ctrl`, clean `0`-scratch
wire `andWire`, and `catalystQubit` wire `catWire`. -/
def controlledGateCodes (ctrl andWire catWire : ℕ) : GateCode → List GateCode
  | (true, t, _) =>
    fredkinCodes ctrl t catWire ++ [(true, catWire, [])] ++ fredkinCodes ctrl t catWire
  | (false, t, []) => [(false, t, [ctrl])]
  | (false, t, [c]) => [(false, t, [ctrl, c])]
  | (false, t, [c₁, c₂]) =>
    [(false, andWire, [c₁, c₂]), (false, t, [ctrl, andWire]), (false, andWire, [c₁, c₂])]
  | (false, _, _) => []

/-- Controlled-simulation property `wellFormed_controlledGateCodes`. -/
theorem wellFormed_controlledGateCodes {W Wtot ctrl andWire catWire : ℕ}
    (hW : W ≤ ctrl) (hctrl : ctrl < andWire) (hand : andWire < catWire) (hcat : catWire < Wtot)
    {g : GateCode} (hg : WellFormed W g) :
    ∀ c ∈ controlledGateCodes ctrl andWire catWire g, WellFormed Wtot c := by
  match g, hg with
  | (true, t, []), hg =>
    have ht : t < W := hg.1
    intro c hc
    simp only [controlledGateCodes, fredkinCodes, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with ((rfl | rfl | rfl) | rfl) | (rfl | rfl | rfl) <;>
      simp [WellFormed] <;> omega
  | (true, t, _ :: _), hg => exact absurd hg.2 (List.cons_ne_nil _ _)
  | (false, t, []), hg =>
    have ht : t < W := hg.2.2 t (by simp)
    intro c hc; rw [controlledGateCodes, List.mem_singleton] at hc; subst hc
    exact ⟨by simp, by simp; omega, by simp; omega⟩
  | (false, t, [c₀]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < W := hlt t (by simp)
    have hc₀ : c₀ < W := hlt c₀ (by simp)
    have hct : c₀ ≠ t := by simp at hnd; omega
    intro c hc; rw [controlledGateCodes, List.mem_singleton] at hc; subst hc
    exact ⟨by simp, by simp; omega, by simp; omega⟩
  | (false, t, [c₁, c₂]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < W := hlt t (by simp)
    have hc₁ : c₁ < W := hlt c₁ (by simp)
    have hc₂ : c₂ < W := hlt c₂ (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true] at hnd
    intro c hc
    simp only [controlledGateCodes, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact ⟨by simp, by simp; omega, by simp; omega⟩
  | (false, t, _ :: _ :: _ :: _), hg => exact absurd hg.1 (by simp)

/-- Controlled-simulation property `eval_controlledGateCodes`. -/
theorem eval_controlledGateCodes {W Wtot ctrl andWire catWire : ℕ}
    (hW : W ≤ ctrl) (hctrl : ctrl < andWire) (hand : andWire < catWire) (hcat : catWire < Wtot)
    {g : GateCode} (hg : WellFormed W g)
    (aux : Fin Wtot → Bool)
    (hand_zero : aux ⟨andWire, by omega⟩ = false)
    (ψ : Qubits W) :
    let eSim : Fin W ↪ Fin Wtot := blockEmb 0 (by omega)
    let eCat : Fin 1 ↪ Fin Wtot := ⟨![⟨catWire, hcat⟩], fun i j _ ↦ Subsingleton.elim i j⟩
    let lift (φ : Qubits W) : Qubits Wtot :=
      ∑ b : Fin 1 → Bool, catalystQubit.ofLp b • embedState eSim (glue eCat b aux) φ
    Circuit.eval (Circuit.ofCodes Wtot (controlledGateCodes ctrl andWire catWire g)) (lift ψ) =
      if aux ⟨ctrl, by omega⟩ then
        lift (Circuit.eval (Circuit.ofCodes W [g]) ψ)
      else
        lift ψ := by
  intro eSim eCat lift
  have heSim_not {k : ℕ} (hk : W ≤ k) (hktot : k < Wtot) :
      ∀ j : Fin W, eSim j ≠ ⟨k, hktot⟩ := by
    intro j hj
    have := congrArg Fin.val hj
    simp [eSim] at this
    omega
  have heCat_not {k : ℕ} (hk : k ≠ catWire) (hktot : k < Wtot) :
      ∀ j : Fin 1, eCat j ≠ ⟨k, hktot⟩ := by
    intro j hj
    rw [Subsingleton.elim j 0] at hj
    have hval : catWire = k := congrArg Fin.val hj
    exact hk hval.symm
  have hcat_map (aux' : Fin Wtot → Bool) (φ : Qubits 1) :
      Circuit.eval (Circuit.ofCodes Wtot [(true, catWire, [])])
        (embedState eCat aux' φ) =
      embedState eCat aux' (Circuit.eval (Circuit.ofCodes 1 [(true, 0, [])]) φ) := by
    have hmap : Circuit.ofCodes Wtot [(true, catWire, [])] =
        (Circuit.ofCodes 1 [(true, 0, [])]).mapWires eCat := by
      simp only [Circuit.ofCodes, Circuit.mapWires, toPlacedGate?, hcat, show (0 : ℕ) < 1 by omega,
        ↓reduceDIte, List.filterMap_cons, List.filterMap_nil, List.map_cons, List.map_nil,
        PlacedGate.mapWires]
      congr 2; ext i; fin_cases i; rfl
    rw [hmap, Circuit.eval_mapWires_embedState]
  match g, hg with
  | (true, t, []), hg =>
    have ht : t < W := hg.1
    have hfred_cl : IsClassical Wtot (fredkinCodes ctrl t catWire) := by
      simp only [fredkinCodes, IsClassical, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, true_and]
      exact ⟨⟨by simp, by simp; omega, by simp; omega⟩,
        ⟨by simp, by simp; omega, by simp; omega⟩,
        ⟨by simp, by simp; omega, by simp; omega⟩⟩
    -- Compute `classicalRun (fredkinCodes ctrl t catWire)` on basis states.
    have hfred_run (Y : Fin Wtot → Bool) :
        classicalRun (fredkinCodes ctrl t catWire) Y =
          if Y ⟨ctrl, by omega⟩ then
            Function.update (Function.update Y ⟨t, by omega⟩ (Y ⟨catWire, hcat⟩))
              ⟨catWire, hcat⟩ (Y ⟨t, by omega⟩)
          else Y := by
      have hne_tc : t ≠ catWire := by omega
      have hne_ct : ctrl ≠ t := by omega
      have hne_cc : ctrl ≠ catWire := by omega
      set Y₁ := classicalStep (false, t, [catWire]) Y
      set Y₂ := classicalStep (false, catWire, [ctrl, t]) Y₁
      have hY₁_t : readBit Y₁ t = (Y ⟨t, by omega⟩ ^^ Y ⟨catWire, hcat⟩) := by
        rw [readBit_classicalStep]
        simp [show t < Wtot by omega, readBit_of_lt _ (show t < Wtot by omega),
          readBit_of_lt _ hcat]
      have hY₁_ctrl : readBit Y₁ ctrl = Y ⟨ctrl, by omega⟩ := by
        rw [readBit_classicalStep]
        simp [hne_ct, readBit_of_lt _ (show ctrl < Wtot by omega)]
      have hY₁_cat : readBit Y₁ catWire = Y ⟨catWire, hcat⟩ := by
        rw [readBit_classicalStep]
        simp [hne_tc.symm, readBit_of_lt _ hcat]
      have hY₂_cat : readBit Y₂ catWire =
          (Y ⟨catWire, hcat⟩ ^^ (Y ⟨ctrl, by omega⟩ && (Y ⟨t, by omega⟩ ^^ Y ⟨catWire,
            hcat⟩))) := by
        rw [readBit_classicalStep]
        simp [hcat, hY₁_cat, hY₁_ctrl, hY₁_t]
      have hY₂_t : readBit Y₂ t = (Y ⟨t, by omega⟩ ^^ Y ⟨catWire, hcat⟩) := by
        rw [readBit_classicalStep]
        simp [hne_tc, hY₁_t]
      refine funext_readBit fun c ↦ ?_
      rw [fredkinCodes, classicalRun_cons, classicalRun_cons, classicalRun_cons, classicalRun_nil]
      change readBit (classicalStep (false, t, [catWire]) Y₂) c = _
      rw [readBit_classicalStep]
      simp only [target_mk, show t < Wtot by omega, and_true, controls_mk, List.all_cons,
        List.all_nil, Bool.and_true, hY₂_cat]
      by_cases h1 : c = t
      · simp only [h1, decide_true, Bool.true_and, hY₂_t]
        have hfin_tc : (⟨t, by omega⟩ : Fin Wtot) ≠ ⟨catWire, hcat⟩ :=
          fun h ↦ hne_tc (congrArg Fin.val h)
        split_ifs with hctrl_y
        · rw [readBit_of_lt _ (show t < Wtot by omega), Function.update_of_ne hfin_tc,
            Function.update_self]
          cases Y ⟨t, by omega⟩ <;> cases Y ⟨catWire, hcat⟩ <;> simp [hctrl_y]
        · rw [readBit_of_lt _ (show t < Wtot by omega)]
          have hcf : Y ⟨ctrl, by omega⟩ = false := Bool.eq_false_iff.mpr hctrl_y
          cases Y ⟨t, by omega⟩ <;> cases Y ⟨catWire, hcat⟩ <;> simp [hcf]
      · simp only [h1, decide_false, Bool.false_and, Bool.xor_false]
        by_cases h2 : c = catWire
        · rw [h2, hY₂_cat]
          split_ifs with hctrl_y
          · rw [readBit_of_lt _ hcat, Function.update_self]
            cases Y ⟨t, by omega⟩ <;> cases Y ⟨catWire, hcat⟩ <;> simp [hctrl_y]
          · rw [readBit_of_lt _ hcat]
            have hcf : Y ⟨ctrl, by omega⟩ = false := Bool.eq_false_iff.mpr hctrl_y
            cases Y ⟨t, by omega⟩ <;> cases Y ⟨catWire, hcat⟩ <;> simp [hcf]
        · have hY₂_c : readBit Y₂ c = readBit Y c := by
            rw [readBit_classicalStep]
            simp only [target_mk, h2, false_and, decide_false, Bool.false_and, Bool.xor_false]
            rw [readBit_classicalStep]
            simp [h1]
          rw [hY₂_c]
          cases Y ⟨ctrl, by omega⟩
          · rfl
          · simp only [↓reduceIte]
            by_cases hcW : c < Wtot
            · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW,
                Function.update_of_ne (fun h ↦ h2 (congrArg Fin.val h)),
                Function.update_of_ne (fun h ↦ h1 (congrArg Fin.val h))]
            · rw [readBit_of_le _ (not_lt.mp hcW), readBit_of_le _ (not_lt.mp hcW)]
    rw [controlledGateCodes, Circuit.ofCodes_append, Circuit.ofCodes_append,
      Circuit.eval_append, Circuit.eval_append]
    by_cases hctrl_val : aux ⟨ctrl, by omega⟩ = true
    · simp only [hctrl_val, ↓reduceIte]
      -- When `ctrl = true`, Fredkin swaps qubit `t` of `ψ` with `catWire`, applies `H` on
      -- `catWire`, and swaps back: check on each basis state `ket z` of `ψ`.
      suffices hket : ∀ z : Fin W → Bool,
          Circuit.eval (Circuit.ofCodes Wtot (fredkinCodes ctrl t catWire))
            (Circuit.eval (Circuit.ofCodes Wtot [(true, catWire, [])])
              (Circuit.eval (Circuit.ofCodes Wtot (fredkinCodes ctrl t catWire))
                (lift (ket z)))) =
            lift (Circuit.eval (Circuit.ofCodes W [(true, t, [])]) (ket z)) by
        have hlift_sum (f : (Fin W → Bool) → Qubits W) :
            lift (∑ z : Fin W → Bool, f z) = ∑ z : Fin W → Bool, lift (f z) := by
          dsimp [lift]
          simp_rw [map_sum, smul_sum]
          exact sum_comm
        have hlift_smul (c : ℂ) (φ : Qubits W) : lift (c • φ) = c • lift φ := by
          dsimp [lift]
          simp_rw [map_smul, smul_sum, smul_comm _ c]
        calc
          Circuit.eval (Circuit.ofCodes Wtot (fredkinCodes ctrl t catWire))
              (Circuit.eval (Circuit.ofCodes Wtot [(true, catWire, [])])
                (Circuit.eval (Circuit.ofCodes Wtot (fredkinCodes ctrl t catWire)) (lift ψ)))
            = Circuit.eval (Circuit.ofCodes Wtot (fredkinCodes ctrl t catWire))
                (Circuit.eval (Circuit.ofCodes Wtot [(true, catWire, [])])
                  (Circuit.eval (Circuit.ofCodes Wtot (fredkinCodes ctrl t catWire))
                    (∑ z : Fin W → Bool, ψ.ofLp z • lift (ket z)))) := by
              congr 3
              conv_lhs => rw [← sum_smul_ket ψ]
              exact (hlift_sum _).trans (sum_congr rfl fun z _ ↦ hlift_smul _ _)
          _ = ∑ z : Fin W → Bool,
                ψ.ofLp z • lift (Circuit.eval (Circuit.ofCodes W [(true, t, [])]) (ket z)) := by
              simp only [map_sum, map_smul, hket]
          _ = lift (∑ z : Fin W → Bool,
                ψ.ofLp z • Circuit.eval (Circuit.ofCodes W [(true, t, [])]) (ket z)) :=
              ((hlift_sum _).trans (sum_congr rfl fun z _ ↦ hlift_smul _ _)).symm
          _ = lift (Circuit.eval (Circuit.ofCodes W [(true, t, [])]) ψ) := by
              congr 1
              conv_rhs => rw [← sum_smul_ket ψ]
              rw [map_sum]
              exact sum_congr rfl fun z _ ↦ (map_smul _ _ _).symm
      intro z
      let e_t : Fin 1 ↪ Fin W := ⟨![⟨t, ht⟩], fun i j _ ↦ Subsingleton.elim i j⟩
      have hswap1 :
          Circuit.eval (Circuit.ofCodes Wtot (fredkinCodes ctrl t catWire)) (lift (ket z)) =
            ∑ c : Fin 1 → Bool,
              embedState eCat (glue eSim (Function.update z ⟨t, ht⟩ (c 0)) aux)
                (catalystQubit.ofLp c • ket (fun _ ↦ z ⟨t, ht⟩)) := by
        dsimp [lift]
        simp only [embedState_ket, map_sum, map_smul, Circuit.eval_ofCodes_ket hfred_cl]
        refine sum_congr rfl fun c _ ↦ ?_
        congr 2
        rw [hfred_run]
        have hctrl_g : glue eSim z (glue eCat c aux) ⟨ctrl, by omega⟩ = true := by
          rw [glue_of_not eSim _ _ (heSim_not hW (by omega)),
            glue_of_not eCat _ _ (heCat_not (by omega) (by omega)), hctrl_val]
        have ht_g : glue eSim z (glue eCat c aux) ⟨t, by omega⟩ = z ⟨t, ht⟩ := by
          have : (⟨t, by omega⟩ : Fin Wtot) = eSim ⟨t, ht⟩ := Fin.ext (by simp [eSim])
          rw [this, glue_apply_emb]
        have hcat_g : glue eSim z (glue eCat c aux) ⟨catWire, hcat⟩ = c 0 := by
          rw [glue_of_not eSim _ _ (heSim_not (by omega) hcat)]
          have : (⟨catWire, hcat⟩ : Fin Wtot) = eCat 0 := rfl
          rw [this, glue_apply_emb]
        simp only [hctrl_g, ↓reduceIte, ht_g, hcat_g]
        funext q
        by_cases hq_cat : q = ⟨catWire, hcat⟩
        · subst hq_cat
          have : (⟨catWire, hcat⟩ : Fin Wtot) = eCat 0 := rfl
          rw [Function.update_self, this, glue_apply_emb]
        · rw [Function.update_of_ne hq_cat,
            glue_of_not eCat _ _ (fun j hj ↦ by
              rw [Subsingleton.elim j 0] at hj; exact hq_cat hj.symm)]
          by_cases hq_t : q = ⟨t, by omega⟩
          · subst hq_t
            have : (⟨t, by omega⟩ : Fin Wtot) = eSim ⟨t, ht⟩ := Fin.ext (by simp [eSim])
            rw [Function.update_self, this, glue_apply_emb, Function.update_self]
          · rw [Function.update_of_ne hq_t]
            by_cases hqW : q.val < W
            · have hsub : q = eSim ⟨q.val, hqW⟩ := Fin.ext (by simp [eSim])
              have hqt_fin : (⟨q.val, hqW⟩ : Fin W) ≠ ⟨t, ht⟩ :=
                fun h ↦ hq_t (Fin.ext (congrArg (Fin.val : Fin W → ℕ) h))
              rw [hsub, glue_apply_emb, glue_apply_emb, Function.update_of_ne hqt_fin]
            · rw [glue_of_not eSim _ _ (heSim_not (not_lt.mp hqW) q.2),
                glue_of_not eSim _ _ (heSim_not (not_lt.mp hqW) q.2),
                glue_of_not eCat _ _ (fun j hj ↦ by
                  rw [Subsingleton.elim j 0] at hj; exact hq_cat hj.symm)]
      rw [hswap1, map_sum]
      simp_rw [map_smul, hcat_map]
      -- Expand `Circuit.eval (ofCodes 1 [(true, 0, [])]) (ket (fun _ ↦ z t))` in basis
      -- `d : Fin 1 → Bool`.
      let hVec := Circuit.eval (Circuit.ofCodes 1 [(true, 0, [])]) (ket (fun _ ↦ z ⟨t, ht⟩))
      have hhVec :
          Circuit.eval (Circuit.ofCodes 1 [(true, 0, [])]) (ket (fun _ ↦ z ⟨t, ht⟩)) =
            ∑ d : Fin 1 → Bool, hVec.ofLp d • ket d :=
        (sum_smul_ket hVec).symm
      have hstep (c : Fin 1 → Bool) :
          embedState eCat (glue eSim (Function.update z ⟨t, ht⟩ (c 0)) aux)
              (Circuit.eval (Circuit.ofCodes 1 [(true, 0, [])]) (ket (fun _ ↦ z ⟨t, ht⟩))) =
            ∑ d : Fin 1 → Bool,
              hVec.ofLp d •
                ket (glue eCat d (glue eSim (Function.update z ⟨t, ht⟩ (c 0)) aux)) := by
        rw [hhVec, map_sum]
        refine sum_congr rfl fun d _ ↦ ?_
        rw [map_smul, embedState_ket]
      simp_rw [hstep, smul_sum, map_sum, map_smul, Circuit.eval_ofCodes_ket hfred_cl, smul_smul]
      -- Swap sums and verify equality with `lift (Circuit.eval (ofCodes W [(true, t, [])]) (ket
      -- z))`.
      have ht_map :
          Circuit.eval (Circuit.ofCodes W [(true, t, [])]) (ket z) =
            ∑ d : Fin 1 → Bool, hVec.ofLp d • ket (Function.update z ⟨t, ht⟩ (d 0)) := by
        have hcode_eq : Circuit.ofCodes W [(true, t, [])] =
            (Circuit.ofCodes 1 [(true, 0, [])]).mapWires e_t := by
          simp only [Circuit.ofCodes, Circuit.mapWires, toPlacedGate?, ht,
            show (0 : ℕ) < 1 by omega,
            ↓reduceDIte, List.filterMap_cons, List.filterMap_nil, List.map_cons, List.map_nil,
            PlacedGate.mapWires]
          congr 2; ext i; fin_cases i; rfl
        have hz_emb : ket z = embedState e_t z (ket (fun _ ↦ z ⟨t, ht⟩)) := by
          rw [embedState_ket]
          congr 1; funext q
          by_cases hqt : q = ⟨t, ht⟩
          · subst hqt; exact (glue_apply_emb e_t (fun _ ↦ z ⟨t, ht⟩) z 0).symm
          · exact (glue_of_not e_t _ _ fun i hi ↦ by
              rw [Subsingleton.elim i 0] at hi; exact hqt hi.symm).symm
        conv_lhs => rw [hz_emb, hcode_eq, Circuit.eval_mapWires_embedState]
        rw [hhVec, map_sum]
        refine sum_congr rfl fun d _ ↦ ?_
        rw [map_smul, embedState_ket]
        congr 2; funext q
        by_cases hqt : q = ⟨t, ht⟩
        · subst hqt
          rw [Function.update_self]
          exact glue_apply_emb e_t d z 0
        · exact (glue_of_not e_t d z fun i hi ↦ by
            rw [Subsingleton.elim i 0] at hi; exact hqt hi.symm).trans
            (Function.update_of_ne hqt ..).symm
      rw [ht_map]
      dsimp [lift]
      simp_rw [map_sum, map_smul, embedState_ket, smul_sum, smul_smul]
      refine sum_congr rfl fun c _ ↦ sum_congr rfl fun d _ ↦ ?_
      congr 1
      rw [hfred_run]
      have hctrl_g2 :
          glue eCat d (glue eSim (Function.update z ⟨t, ht⟩ (c 0)) aux) ⟨ctrl, by omega⟩ =
            true := by
        rw [glue_of_not eCat _ _ (heCat_not (by omega) (by omega)),
          glue_of_not eSim _ _ (heSim_not hW (by omega)), hctrl_val]
      have ht_g2 :
          glue eCat d (glue eSim (Function.update z ⟨t, ht⟩ (c 0)) aux) ⟨t, by omega⟩ = c 0 := by
        rw [glue_of_not eCat _ _ (heCat_not (by omega) (by omega))]
        have : (⟨t, by omega⟩ : Fin Wtot) = eSim ⟨t, ht⟩ := Fin.ext (by simp [eSim])
        rw [this, glue_apply_emb, Function.update_self]
      have hcat_g2 :
          glue eCat d (glue eSim (Function.update z ⟨t, ht⟩ (c 0)) aux) ⟨catWire, hcat⟩ = d 0 := by
        have : (⟨catWire, hcat⟩ : Fin Wtot) = eCat 0 := rfl
        rw [this, glue_apply_emb]
      simp only [hctrl_g2, ↓reduceIte, ht_g2, hcat_g2]
      congr 1
      funext q
      by_cases hq_cat : q = ⟨catWire, hcat⟩
      · subst hq_cat
        rw [Function.update_self, glue_of_not eSim _ _ (heSim_not (by omega) hcat)]
        exact (glue_apply_emb eCat c aux 0).symm
      · rw [Function.update_of_ne hq_cat]
        by_cases hq_t : q = ⟨t, by omega⟩
        · subst hq_t
          have : (⟨t, by omega⟩ : Fin Wtot) = eSim ⟨t, ht⟩ := Fin.ext (by simp [eSim])
          rw [Function.update_self, this, glue_apply_emb, Function.update_self]
        · rw [Function.update_of_ne hq_t,
            glue_of_not eCat _ _ (fun j hj ↦ by
              rw [Subsingleton.elim j 0] at hj; exact hq_cat hj.symm)]
          by_cases hqW : q.val < W
          · have hsub : q = eSim ⟨q.val, hqW⟩ := Fin.ext (by simp [eSim])
            have hqt_fin : (⟨q.val, hqW⟩ : Fin W) ≠ ⟨t, ht⟩ :=
              fun h ↦ hq_t (Fin.ext (congrArg (Fin.val : Fin W → ℕ) h))
            rw [hsub, glue_apply_emb, glue_apply_emb,
              Function.update_of_ne hqt_fin, Function.update_of_ne hqt_fin]
          · rw [glue_of_not eSim _ _ (heSim_not (not_lt.mp hqW) q.2),
              glue_of_not eSim _ _ (heSim_not (not_lt.mp hqW) q.2),
              glue_of_not eCat _ _ (fun j hj ↦ by
                rw [Subsingleton.elim j 0] at hj; exact hq_cat hj.symm)]
    · simp only [Bool.eq_false_iff.mpr hctrl_val, Bool.false_eq_true, ↓reduceIte]
      -- When `ctrl = false`, both Fredkins act as `id`, and `(true, catWire, [])` fixes
      -- `catalystQubit`.
      have hfred_id (φ : Qubits Wtot)
          (hsup : ∀ Y : Fin Wtot → Bool, φ.ofLp Y ≠ 0 → Y ⟨ctrl, by omega⟩ = false) :
          Circuit.eval (Circuit.ofCodes Wtot (fredkinCodes ctrl t catWire)) φ = φ := by
        rw [← sum_smul_ket φ, map_sum]
        refine sum_congr rfl fun Y _ ↦ ?_
        by_cases hY : φ.ofLp Y = 0
        · simp [hY]
        · rw [map_smul, Circuit.eval_ofCodes_ket hfred_cl, hfred_run]
          simp [hsup Y hY]
      have hlift_eq :
          lift ψ = ∑ z : Fin W →
            Bool, ψ.ofLp z • embedState eCat (glue eSim z aux) catalystQubit := by
        dsimp [lift]
        conv_lhs => rw [← sum_smul_ket ψ]
        conv_rhs => rw [← sum_smul_ket catalystQubit]
        simp only [map_sum, map_smul, embedState_ket, smul_sum, smul_smul]
        rw [sum_comm]
        refine sum_congr rfl fun z _ ↦ sum_congr rfl fun c _ ↦ ?_
        rw [mul_comm]
        congr 2; funext q
        by_cases hq_cat : q = ⟨catWire, hcat⟩
        · subst hq_cat
          rw [glue_of_not eSim _ _ (heSim_not (by omega) hcat)]
          exact (glue_apply_emb eCat c aux 0).trans (glue_apply_emb eCat c (glue eSim z aux) 0).symm
        · rw [glue_of_not eCat c (glue eSim z aux) (fun j hj ↦ by
            rw [Subsingleton.elim j 0] at hj; exact hq_cat hj.symm)]
          by_cases hqW : q.val < W
          · have hsub : q = eSim ⟨q.val, hqW⟩ := Fin.ext (by simp [eSim])
            rw [hsub, glue_apply_emb, glue_apply_emb]
          · rw [glue_of_not eSim _ _ (heSim_not (not_lt.mp hqW) q.2),
              glue_of_not eSim _ _ (heSim_not (not_lt.mp hqW) q.2),
              glue_of_not eCat _ _ (fun j hj ↦ by
                rw [Subsingleton.elim j 0] at hj; exact hq_cat hj.symm)]
      have hsup_lift : ∀ Y : Fin Wtot → Bool, (lift ψ).ofLp Y ≠ 0 → Y ⟨ctrl, by omega⟩ = false := by
        intro Y hY
        by_contra hc
        apply hY
        dsimp [lift]
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          embedState_apply, smul_eq_mul]
        refine sum_eq_zero fun c _ ↦ mul_eq_zero_of_right _ ?_
        split_ifs with ha
        · exfalso
          apply hc
          rw [ha ⟨ctrl, by omega⟩ (heSim_not hW (by omega)),
            glue_of_not eCat _ _ (heCat_not (by omega) (by omega))]
          exact Bool.eq_false_iff.mpr hctrl_val
        · rfl
      have hmid_had :
          Circuit.eval (Circuit.ofCodes Wtot [(true, catWire, [])]) (lift ψ) = lift ψ := by
        rw [hlift_eq, map_sum]
        refine sum_congr rfl fun z _ ↦ ?_
        rw [map_smul, hcat_map, eval_hadamard_catalystQubit]
      rw [hfred_id (lift ψ) hsup_lift, hmid_had, hfred_id (lift ψ) hsup_lift]
  | (true, t, _ :: _), hg => exact absurd hg.2 (List.cons_ne_nil _ _)
  | (false, t, []), hg =>
    have ht : t < W := hg.2.2 t (by simp)
    have hcl_g : IsClassical W [(false, t, [])] := by
      simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
      exact ⟨by simp, by simp, by simpa using ht⟩
    have hcl_c : IsClassical Wtot [(false, t, [ctrl])] := by
      simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
      exact ⟨by simp, by simp; omega, by simp; omega⟩
    dsimp [controlledGateCodes, lift]
    rw [map_sum]
    by_cases hc : aux ⟨ctrl, by omega⟩ = true
    · simp only [hc, ↓reduceIte]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [map_smul]
      congr 1
      conv_lhs => rw [← sum_smul_ket ψ]
      conv_rhs => rw [← sum_smul_ket ψ]
      simp only [map_sum, map_smul, embedState_ket]
      refine sum_congr rfl fun z _ ↦ ?_
      congr 1
      rw [Circuit.eval_ofCodes_ket hcl_c, Circuit.eval_ofCodes_ket hcl_g, embedState_ket]
      congr 1
      refine funext_readBit fun q ↦ ?_
      rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
      have hctrl_b : readBit (glue eSim z (glue eCat b aux)) ctrl = true := by
        rw [readBit_of_lt _ (by omega), glue_of_not eSim _ _ (heSim_not hW (by omega)),
          glue_of_not eCat _ _ (heCat_not (by omega) (by omega)), hc]
      simp only [target_mk, show t < Wtot by omega, and_true, controls_mk, List.all_cons,
        List.all_nil, Bool.and_true, hctrl_b]
      by_cases hqt : q = t
      · subst hqt
        have h1 : (⟨q, by omega⟩ : Fin Wtot) = eSim ⟨q, ht⟩ := Fin.ext (by simp [eSim])
        simp only [decide_true]
        rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega), h1,
          glue_apply_emb, glue_apply_emb, classicalRun_cons, classicalRun_nil]
        have hr := readBit_classicalStep (m := W) (false, q, []) z q
        rw [readBit_of_lt _ ht, readBit_of_lt _ ht] at hr
        simpa [ht] using hr.symm
      · simp only [hqt, decide_false, Bool.xor_false]
        by_cases hqW : q < W
        · have h1 : (⟨q, by omega⟩ : Fin Wtot) = eSim ⟨q, hqW⟩ := Fin.ext (by simp [eSim])
          rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega), h1, glue_apply_emb,
            glue_apply_emb, classicalRun_cons, classicalRun_nil]
          have hr := readBit_classicalStep (m := W) (false, t, []) z q
          rw [readBit_of_lt _ hqW, readBit_of_lt _ hqW] at hr
          simpa [hqt] using hr.symm
        · rw [readBit_glue_of_forall_ne eSim _ _
              (fun j hj ↦ by have := j.2; simp [eSim] at hj; omega),
            readBit_glue_of_forall_ne eSim _ _
              (fun j hj ↦ by have := j.2; simp [eSim] at hj; omega)]
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [map_smul]
      congr 1
      rw [embedState_eq_sum, map_sum]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [map_smul, Circuit.eval_ofCodes_ket hcl_c]
      congr 2
      refine funext_readBit fun q ↦ ?_
      rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
      have hctrl_b : readBit (glue eSim z (glue eCat b aux)) ctrl = false := by
        rw [readBit_of_lt _ (by omega), glue_of_not eSim _ _ (heSim_not hW (by omega)),
          glue_of_not eCat _ _ (heCat_not (by omega) (by omega))]
        exact Bool.eq_false_iff.mpr hc
      simp [hctrl_b]
  | (false, t, [c₀]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < W := hlt t (by simp)
    have hc₀ : c₀ < W := hlt c₀ (by simp)
    have hct : c₀ ≠ t := by simp at hnd; omega
    have hcl_g : IsClassical W [(false, t, [c₀])] := by
      simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
      exact ⟨by simp, by simp [Ne.symm hct], by simp [ht, hc₀]⟩
    have hcl_c : IsClassical Wtot [(false, t, [ctrl, c₀])] := by
      simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
      exact ⟨by simp, by simp; omega, by simp; omega⟩
    dsimp [controlledGateCodes, lift]
    rw [map_sum]
    by_cases hc : aux ⟨ctrl, by omega⟩ = true
    · simp only [hc, ↓reduceIte]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [map_smul]; congr 1
      conv_lhs => rw [← sum_smul_ket ψ]
      conv_rhs => rw [← sum_smul_ket ψ]
      simp only [map_sum, map_smul, embedState_ket]
      refine sum_congr rfl fun z _ ↦ ?_
      congr 1
      rw [Circuit.eval_ofCodes_ket hcl_c, Circuit.eval_ofCodes_ket hcl_g, embedState_ket]
      congr 1; refine funext_readBit fun q ↦ ?_
      rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
      have hctrl_b : readBit (glue eSim z (glue eCat b aux)) ctrl = true := by
        rw [readBit_of_lt _ (by omega), glue_of_not eSim _ _ (heSim_not hW (by omega)),
          glue_of_not eCat _ _ (heCat_not (by omega) (by omega)), hc]
      have hc₀_b : readBit (glue eSim z (glue eCat b aux)) c₀ = z ⟨c₀, hc₀⟩ := by
        rw [readBit_of_lt _ (by omega)]
        have : (⟨c₀, by omega⟩ : Fin Wtot) = eSim ⟨c₀, hc₀⟩ := Fin.ext (by simp [eSim])
        rw [this, glue_apply_emb]
      simp only [target_mk, show t < Wtot by omega, and_true, controls_mk, List.all_cons,
        List.all_nil, Bool.and_true, hctrl_b, Bool.true_and, hc₀_b]
      by_cases hqt : q = t
      · subst hqt
        have h1 : (⟨q, by omega⟩ : Fin Wtot) = eSim ⟨q, ht⟩ := Fin.ext (by simp [eSim])
        simp only [decide_true, Bool.true_and]
        rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega),
          h1, glue_apply_emb, glue_apply_emb, classicalRun_cons, classicalRun_nil]
        have hr := readBit_classicalStep (m := W) (false, q, [c₀]) z q
        simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true] at hr
        rw [readBit_of_lt _ ht, readBit_of_lt _ ht, readBit_of_lt _ hc₀] at hr
        simpa [ht] using hr.symm
      · simp only [hqt, decide_false, Bool.false_and, Bool.xor_false]
        by_cases hqW : q < W
        · have h1 : (⟨q, by omega⟩ : Fin Wtot) = eSim ⟨q, hqW⟩ := Fin.ext (by simp [eSim])
          rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega), h1, glue_apply_emb,
            glue_apply_emb, classicalRun_cons, classicalRun_nil]
          have hr := readBit_classicalStep (m := W) (false, t, [c₀]) z q
          rw [readBit_of_lt _ hqW, readBit_of_lt _ hqW] at hr
          simpa [hqt] using hr.symm
        · rw [readBit_glue_of_forall_ne eSim _ _
              (fun j hj ↦ by have := j.2; simp [eSim] at hj; omega),
            readBit_glue_of_forall_ne eSim _ _
              (fun j hj ↦ by have := j.2; simp [eSim] at hj; omega)]
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [map_smul]; congr 1
      rw [embedState_eq_sum, map_sum]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [map_smul, Circuit.eval_ofCodes_ket hcl_c]
      congr 2; refine funext_readBit fun q ↦ ?_
      rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
      have hctrl_b : readBit (glue eSim z (glue eCat b aux)) ctrl = false := by
        rw [readBit_of_lt _ (by omega), glue_of_not eSim _ _ (heSim_not hW (by omega)),
          glue_of_not eCat _ _ (heCat_not (by omega) (by omega))]
        exact Bool.eq_false_iff.mpr hc
      simp [hctrl_b]
  | (false, t, [c₁, c₂]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < W := hlt t (by simp)
    have hc₁ : c₁ < W := hlt c₁ (by simp)
    have hc₂ : c₂ < W := hlt c₂ (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true] at hnd
    have hne_c1t : c₁ ≠ t := fun h ↦ hnd.1 (Or.inl h.symm)
    have hne_c2t : c₂ ≠ t := fun h ↦ hnd.1 (Or.inr h.symm)
    have hcl_g : IsClassical W [(false, t, [c₁, c₂])] := by
      simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
      exact ⟨by simp, by simp [hnd.1, hnd.2], by simp [ht, hc₁, hc₂]⟩
    have hcl_c : IsClassical Wtot
        [(false, andWire, [c₁, c₂]), (false, t, [ctrl, andWire]), (false, andWire, [c₁, c₂])] := by
      simp only [IsClassical, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, true_and]
      exact ⟨⟨by simp, by simp; omega, by simp; omega⟩,
        ⟨by simp, by simp; omega, by simp; omega⟩,
        ⟨by simp, by simp; omega, by simp; omega⟩⟩
    dsimp [controlledGateCodes, lift]
    rw [map_sum]
    have hrun3 (b : Fin 1 → Bool) (z : Fin W → Bool) :
        classicalRun
          [(false, andWire, [c₁, c₂]), (false, t, [ctrl, andWire]), (false, andWire, [c₁, c₂])]
          (glue eSim z (glue eCat b aux)) =
        if aux ⟨ctrl, by omega⟩ then
          glue eSim (classicalRun [(false, t, [c₁, c₂])] z) (glue eCat b aux)
        else
          glue eSim z (glue eCat b aux) := by
      set Y := glue eSim z (glue eCat b aux)
      have hY_and : readBit Y andWire = false := by
        dsimp only [Y]
        rw [readBit_of_lt _ (by omega), glue_of_not eSim _ _ (heSim_not (by omega) (by omega)),
          glue_of_not eCat _ _ (heCat_not (by omega) (by omega)), hand_zero]
      have hY_ctrl : readBit Y ctrl = aux ⟨ctrl, by omega⟩ := by
        dsimp only [Y]
        rw [readBit_of_lt _ (by omega), glue_of_not eSim _ _ (heSim_not hW (by omega)),
          glue_of_not eCat _ _ (heCat_not (by omega) (by omega))]
      have hY_c1 : readBit Y c₁ = z ⟨c₁, hc₁⟩ := by
        dsimp only [Y]
        rw [readBit_of_lt _ (by omega)]
        have : (⟨c₁, by omega⟩ : Fin Wtot) = eSim ⟨c₁, hc₁⟩ := Fin.ext (by simp [eSim])
        rw [this, glue_apply_emb]
      have hY_c2 : readBit Y c₂ = z ⟨c₂, hc₂⟩ := by
        dsimp only [Y]
        rw [readBit_of_lt _ (by omega)]
        have : (⟨c₂, by omega⟩ : Fin Wtot) = eSim ⟨c₂, hc₂⟩ := Fin.ext (by simp [eSim])
        rw [this, glue_apply_emb]
      refine funext_readBit fun q ↦ ?_
      rw [classicalRun_cons, classicalRun_cons, classicalRun_cons, classicalRun_nil,
        readBit_classicalStep, readBit_classicalStep, readBit_classicalStep]
      simp only [target_mk, show andWire < Wtot by omega, show t < Wtot by omega, and_true,
        controls_mk, List.all_cons, List.all_nil, Bool.and_true]
      have hne_c1a : c₁ ≠ andWire := by omega
      have hne_c2a : c₂ ≠ andWire := by omega
      have hne_ta : t ≠ andWire := by omega
      have hne_ctrla : ctrl ≠ andWire := by omega
      have hs1_c1 : readBit (classicalStep (false, andWire, [c₁, c₂]) Y) c₁ = z ⟨c₁, hc₁⟩ := by
        rw [readBit_classicalStep]; simp [hne_c1a, hY_c1]
      have hs1_c2 : readBit (classicalStep (false, andWire, [c₁, c₂]) Y) c₂ = z ⟨c₂, hc₂⟩ := by
        rw [readBit_classicalStep]; simp [hne_c2a, hY_c2]
      have hs1_ctrl : readBit (classicalStep (false, andWire, [c₁, c₂]) Y) ctrl =
          aux ⟨ctrl, by omega⟩ := by
        rw [readBit_classicalStep]; simp [hne_ctrla, hY_ctrl]
      have hs1_and : readBit (classicalStep (false, andWire, [c₁, c₂]) Y) andWire =
          (z ⟨c₁, hc₁⟩ && z ⟨c₂, hc₂⟩) := by
        rw [readBit_classicalStep]
        simp [show andWire < Wtot by omega, hY_and, hY_c1, hY_c2]
      have hs2_c1 : readBit (classicalStep (false, t, [ctrl, andWire])
          (classicalStep (false, andWire, [c₁, c₂]) Y)) c₁ = z ⟨c₁, hc₁⟩ := by
        rw [readBit_classicalStep]; simp [hne_c1t, hs1_c1]
      have hs2_c2 : readBit (classicalStep (false, t, [ctrl, andWire])
          (classicalStep (false, andWire, [c₁, c₂]) Y)) c₂ = z ⟨c₂, hc₂⟩ := by
        rw [readBit_classicalStep]; simp [hne_c2t, hs1_c2]
      simp only [hs2_c1, hs2_c2, hs1_ctrl, hs1_and, hY_c1, hY_c2]
      by_cases hqa : q = andWire
      · subst hqa
        simp only [decide_true, Bool.true_and, hne_ta.symm, decide_false, Bool.false_and,
          Bool.xor_false, hY_and, Bool.false_xor, Bool.xor_self]
        cases aux ⟨ctrl, by omega⟩
        · exact hY_and.symm
        · simp only [↓reduceIte]
          rw [readBit_glue_of_forall_ne eSim _ _
            (fun j hj ↦ by have := j.2; simp [eSim] at hj; omega)]
          dsimp only [Y] at hY_and
          rw [readBit_glue_of_forall_ne eSim _ _
            (fun j hj ↦ by have := j.2; simp [eSim] at hj; omega)] at hY_and
          exact hY_and.symm
      · simp only [hqa, decide_false, Bool.false_and, Bool.xor_false]
        by_cases hqt : q = t
        · subst hqt
          have h1 : (⟨q, by omega⟩ : Fin Wtot) = eSim ⟨q, ht⟩ := Fin.ext (by simp [eSim])
          simp only [decide_true, Bool.true_and]
          cases hctrl_b : aux ⟨ctrl, by omega⟩
          · simp
          · simp only [↓reduceIte, Bool.true_and]
            dsimp only [Y]
            rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega), h1, glue_apply_emb,
              glue_apply_emb, classicalRun_cons, classicalRun_nil]
            have hr := readBit_classicalStep (m := W) (false, q, [c₁, c₂]) z q
            simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true] at hr
            rw [readBit_of_lt _ ht, readBit_of_lt _ ht, readBit_of_lt _ hc₁,
              readBit_of_lt _ hc₂] at hr
            simpa [ht] using hr.symm
        · simp only [hqt, decide_false, Bool.false_and, Bool.xor_false]
          cases hctrl_b : aux ⟨ctrl, by omega⟩
          · rfl
          · simp only [↓reduceIte]
            dsimp only [Y]
            by_cases hqW : q < W
            · have h1 : (⟨q, by omega⟩ : Fin Wtot) = eSim ⟨q, hqW⟩ := Fin.ext (by simp [eSim])
              rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega), h1, glue_apply_emb,
                glue_apply_emb, classicalRun_cons, classicalRun_nil]
              have hr := readBit_classicalStep (m := W) (false, t, [c₁, c₂]) z q
              rw [readBit_of_lt _ hqW, readBit_of_lt _ hqW] at hr
              simpa [hqt] using hr.symm
            · rw [readBit_glue_of_forall_ne eSim _ _
                  (fun j hj ↦ by have := j.2; simp [eSim] at hj; omega),
                readBit_glue_of_forall_ne eSim _ _
                  (fun j hj ↦ by have := j.2; simp [eSim] at hj; omega)]
    by_cases hc : aux ⟨ctrl, by omega⟩ = true
    · simp only [hc, ↓reduceIte]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [map_smul]; congr 1
      conv_lhs => rw [← sum_smul_ket ψ]
      conv_rhs => rw [← sum_smul_ket ψ]
      simp only [map_sum, map_smul, embedState_ket]
      refine sum_congr rfl fun z _ ↦ ?_
      congr 1
      rw [Circuit.eval_ofCodes_ket hcl_c, Circuit.eval_ofCodes_ket hcl_g, embedState_ket, hrun3]
      simp only [hc, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [map_smul]; congr 1
      rw [embedState_eq_sum, map_sum]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [map_smul, Circuit.eval_ofCodes_ket hcl_c, hrun3]
      simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
  | (false, t, _ :: _ :: _ :: _), hg => exact absurd hg.1 (by simp)

/-- Complete polynomial-size list of all well-formed `{Hadamard, NOT, CNOT, Toffoli}` gates on `W`
qubits. -/
def allValidGates (W : ℕ) : List GateCode :=
  ((List.range W).map fun t ↦ (true, t, [])) ++
    ((List.range W).map fun t ↦ (false, t, [])) ++
    ((List.range W).flatMap fun t ↦
      (List.range W).flatMap fun c ↦
        if c = t then [] else [(false, t, [c])]) ++
    ((List.range W).flatMap fun t ↦
      (List.range W).flatMap fun c₁ ↦
        (List.range W).flatMap fun c₂ ↦
          if c₁ = c₂ ∨ c₁ = t ∨ c₂ = t then [] else [(false, t, [c₁, c₂])])

/-- Controlled-simulation property `wellFormed_mem_allValidGates`. -/
theorem wellFormed_mem_allValidGates {W : ℕ} {g : GateCode} :
    g ∈ allValidGates W ↔ WellFormed W g := by
  constructor
  · intro hg
    simp only [allValidGates, List.mem_append, List.mem_map, List.mem_range,
      List.mem_flatMap] at hg
    rcases hg with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, c, hc, hif⟩) |
        ⟨t, ht, c₁, hc₁, c₂, hc₂, hif⟩
    · exact ⟨ht, rfl⟩
    · exact ⟨by simp, by simp, by simpa using ht⟩
    · split_ifs at hif with hct
      · simp at hif
      · rw [List.mem_singleton] at hif; subst hif
        exact ⟨by simp, by simp [Ne.symm hct], by simp [ht, hc]⟩
    · split_ifs at hif with hcond
      · simp at hif
      · rw [List.mem_singleton] at hif; subst hif
        push Not at hcond
        exact ⟨by simp, by simp [Ne.symm hcond.2.1, Ne.symm hcond.2.2, hcond.1],
          by simp [ht, hc₁, hc₂]⟩
  · intro hg
    simp only [allValidGates, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
    match g, hg with
    | (true, t, []), hg => exact Or.inl (Or.inl (Or.inl ⟨t, hg.1, rfl⟩))
    | (true, t, _ :: _), hg => exact absurd hg.2 (List.cons_ne_nil _ _)
    | (false, t, []), hg =>
      exact Or.inl (Or.inl (Or.inr ⟨t, hg.2.2 t (by simp), rfl⟩))
    | (false, t, [c]), hg =>
      obtain ⟨-, hnd, hlt⟩ := hg
      have hct : c ≠ t := by simp at hnd; omega
      exact Or.inl (Or.inr ⟨t, hlt t (by simp), c, hlt c (by simp), by simp [hct]⟩)
    | (false, t, [c₁, c₂]), hg =>
      obtain ⟨-, hnd, hlt⟩ := hg
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true, not_false_eq_true] at hnd
      have hcond : ¬ (c₁ = c₂ ∨ c₁ = t ∨ c₂ = t) := by omega
      exact Or.inr ⟨t, hlt t (by simp), c₁, hlt c₁ (by simp), c₂, hlt c₂ (by simp),
        by simp [hcond]⟩
    | (false, t, _ :: _ :: _ :: _), hg => exact absurd hg.1 (by simp)

/-- `allValidGates W` is nonempty whenever `0 < W`. -/
theorem length_allValidGates_pos {W : ℕ} (hW : 0 < W) : 0 < (allValidGates W).length := by
  rw [List.length_pos_iff_exists_mem]
  exact ⟨(true, 0, []), wellFormed_mem_allValidGates.mpr ⟨hW, rfl⟩⟩

/-- `controlledGateCodes` is computable in polynomial time from unary wire indices and a gate. -/
@[fun_prop]
theorem computableInPolyTime_controlledGateCodes {γ : Type} {enc : γ ↪ List Bool}
    {ctrl andWire catWire : γ → ℕ} {g : γ → GateCode}
    (hctrl : ComputableInPolyTime ctrl enc encUnary)
    (hand : ComputableInPolyTime andWire enc encUnary)
    (hcat : ComputableInPolyTime catWire enc encUnary)
    (hg : ComputableInPolyTime g enc encGateCode) :
    ComputableInPolyTime
      (fun c ↦ controlledGateCodes (ctrl c) (andWire c) (catWire c) (g c))
      enc (encList encGateCode) := by
  have heq : (fun c ↦ controlledGateCodes (ctrl c) (andWire c) (catWire c) (g c)) =
      fun c ↦
        let cw := ctrl c
        let aw := andWire c
        let qw := catWire c
        let gc := g c
        if gc.1 then
          fredkinCodes cw gc.2.1 qw ++ [(true, qw, [])] ++ fredkinCodes cw gc.2.1 qw
        else if gc.2.2.length = 0 then
          [(false, gc.2.1, [cw])]
        else if gc.2.2.length = 1 then
          [(false, gc.2.1, [cw, gc.2.2.headD 0])]
        else if gc.2.2.length = 2 then
          [(false, aw, [gc.2.2.headD 0, gc.2.2.getD 1 0]),
            (false, gc.2.1, [cw, aw]),
            (false, aw, [gc.2.2.headD 0, gc.2.2.getD 1 0])]
        else [] := by
    funext c
    rcases hc : g c with ⟨b, t, cs⟩
    cases b
    · rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩ <;> simp [controlledGateCodes]
    · simp [controlledGateCodes]
  rw [heq]
  dsimp [fredkinCodes]
  fun_prop

/-- Controlled-simulation property `computableInPolyTime_allValidGates`. -/
@[fun_prop]
theorem computableInPolyTime_allValidGates {γ : Type} {enc : γ ↪ List Bool}
    {W : γ → ℕ} (hW : ComputableInPolyTime W enc encUnary) :
    ComputableInPolyTime (fun c ↦ allValidGates (W c)) enc (encList encGateCode) := by
  have hcnot : ComputableInPolyTime
      (fun p : (γ × ℕ) × ℕ ↦
        if p.2 = p.1.2 then ([] : List GateCode) else [(false, p.1.2, [p.2])])
      (encPair (encPair enc encUnary) encUnary) (encList encGateCode) := by fun_prop
  have htof : ComputableInPolyTime
      (fun p : ((γ × ℕ) × ℕ) × ℕ ↦
        if decide (p.1.2 = p.2 ∨ p.1.2 = p.1.1.2 ∨ p.2 = p.1.1.2) then ([] : List GateCode)
        else [(false, p.1.1.2, [p.1.2, p.2])])
      (encPair (encPair (encPair enc encUnary) encUnary) encUnary) (encList encGateCode) := by
    fun_prop
  have heq : (fun c ↦ allValidGates (W c)) = fun c ↦
      ((List.range (W c)).map fun t ↦ (true, t, [])) ++
      ((List.range (W c)).map fun t ↦ (false, t, [])) ++
      ((List.range (W c)).flatMap fun t ↦
        (List.range (W c)).flatMap fun c₀ ↦
          if c₀ = t then [] else [(false, t, [c₀])]) ++
      ((List.range (W c)).flatMap fun t ↦
        (List.range (W c)).flatMap fun c₁ ↦
          (List.range (W c)).flatMap fun c₂ ↦
            if decide (c₁ = c₂ ∨ c₁ = t ∨ c₂ = t) then [] else [(false, t, [c₁, c₂])]) := by
    funext c; simp [allValidGates]
  rw [heq]
  fun_prop

-- Non-vacuity check: `catalystQubit` has unit norm and `(true, 0, []) ∈ allValidGates 1`.
example : ‖catalystQubit‖ = 1 ∧ (true, 0, []) ∈ allValidGates 1 :=
  ⟨norm_catalystQubit, wellFormed_mem_allValidGates.mpr ⟨Nat.zero_lt_one, rfl⟩⟩

end PaperLib.Computability.Quantum
