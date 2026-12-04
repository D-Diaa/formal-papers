/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Circuit.Quantum.Controlled
public import PaperLib.Computability.Quantum.DensityQuadForm

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonuniform Quantum Circuit Size Classes and Advice Wire Compression

This module defines nonuniform Hadamard–Toffoli circuit size classes with and without quantum advice
(`QuantumSIZE`, `QuantumSIZEEventually`, `QuantumAdviceSIZE`, `QuantumAdviceSIZEEventually`) and
proves active-wire and Schmidt purification compression (`exists_compressed_advice_circuit`),
replacing any `S`-gate circuit on an arbitrarily wide register `W ≥ n + m` by an `S`-gate circuit on
`n + 9 * S` qubits and a `6 * S`-qubit unit advice state with identical acceptance probability
across
all `n`-bit inputs. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Computability.Quantum.QuantumSIZE`,
  `PaperLib.Computability.Quantum.QuantumSIZEEventually`: nonuniform Hadamard–Toffoli circuit size
  classes.
* `PaperLib.Computability.Quantum.QuantumAdviceSIZE`,
  `PaperLib.Computability.Quantum.QuantumAdviceSIZEEventually`: nonuniform Hadamard–Toffoli circuit
  size classes with length-dependent quantum advice.

## Main results

* `PaperLib.Computability.Quantum.QuantumSIZE_subset_QuantumAdviceSIZE`,
  `PaperLib.Computability.Quantum.QuantumSIZEEventually_subset_QuantumAdviceSIZEEventually`:
  inclusion of unassisted circuit classes into quantum-advice circuit classes.
* `PaperLib.Computability.Quantum.exists_compressed_advice_circuit`: active-wire and reduced
  density-matrix purification compression onto `n + 6 * S + 3 * S` qubits.

## References

* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information* (2010), Cambridge
  University Press, 10th Anniversary Edition, ISBN 978-1-107-00217-3.

## Tags

nonuniform quantum circuits, circuit size, quantum advice, wire compression, purification
-/

public section

namespace PaperLib.Computability.Quantum

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Finset Matrix
open scoped ComplexOrder

/-! ### 1. Nonuniform quantum circuit size classes -/

/-- **`QuantumSIZE s`**: bitstring languages decided with bounded error `(1/3, 2/3)` by a
nonuniform family of Hadamard–Toffoli circuits using at most `s n` gates at input length `n`. -/
@[expose]
def QuantumSIZE (s : ℕ → ℕ) : Set (Set (List Bool)) :=
  {L | ∃ (W : ℕ → ℕ) (gs : ℕ → List GateCode),
    (∀ n, n ≤ W n ∧ 0 < W n ∧ (∀ g ∈ gs n, WellFormed (W n) g) ∧ (gs n).length ≤ s n) ∧
    ∀ x : List Bool,
      (x ∈ L → 2 / 3 ≤ Cslib.Quantum.acceptProb (W x.length) (gs x.length) x) ∧
      (x ∉ L → Cslib.Quantum.acceptProb (W x.length) (gs x.length) x ≤ 1 / 3)}

/-- **`QuantumSIZEEventually s`**: asymptotic variant of `QuantumSIZE s` holding for all inputs of
length `≥ N₀`. -/
@[expose]
def QuantumSIZEEventually (s : ℕ → ℕ) : Set (Set (List Bool)) :=
  {L | ∃ (N₀ : ℕ) (W : ℕ → ℕ) (gs : ℕ → List GateCode),
    (∀ n, N₀ ≤ n → n ≤ W n ∧ 0 < W n ∧ (∀ g ∈ gs n, WellFormed (W n) g) ∧ (gs n).length ≤ s n) ∧
    ∀ x : List Bool, N₀ ≤ x.length →
      (x ∈ L → 2 / 3 ≤ Cslib.Quantum.acceptProb (W x.length) (gs x.length) x) ∧
      (x ∉ L → Cslib.Quantum.acceptProb (W x.length) (gs x.length) x ≤ 1 / 3)}

/-- Acceptance probability of a raw `(W, m, gs)` circuit on input `x` (`|x| = n`) and pure witness
state `ψ : Qubits m` (`n + m ≤ W`). -/
noncomputable def rawVerifierAcceptProb (W m : ℕ) {n : ℕ} (hm : n + m ≤ W)
    (gs : List GateCode) (x : List Bool) (ψ : Qubits m) : ℝ :=
  measureProb
    (Circuit.eval (Circuit.ofCodes W gs)
      (embedState (blockEmb n hm) (inputState W x) ψ))
    (accepting W)

/-- With zero witness qubits, `rawVerifierAcceptProb` coincides with `Cslib.Quantum.acceptProb`. -/
@[simp]
theorem rawVerifierAcceptProb_zero_qubits (W : ℕ) (x : List Bool) (hm : x.length + 0 ≤ W)
    (gs : List GateCode) :
    rawVerifierAcceptProb W 0 hm gs x (ket fun _ ↦ false) =
      Cslib.Quantum.acceptProb W gs x := by
  simp only [rawVerifierAcceptProb, embedState_ket,
    glue_blockEmb_inputState _ _ rfl, List.ofFn_zero, List.append_nil]
  rfl

/-- On a basis witness `ket z`, `rawVerifierAcceptProb` evaluates on the glued basis state. -/
theorem rawVerifierAcceptProb_ket (W m : ℕ) (x : List Bool) (hm : x.length + m ≤ W)
    (gs : List GateCode) (z : Fin m → Bool) :
    rawVerifierAcceptProb W m hm gs x (ket z) =
      measureProb
        (Circuit.eval (Circuit.ofCodes W gs)
          (ket (glue (blockEmb x.length hm) z (inputState W x))))
        (accepting W) := by
  simp [rawVerifierAcceptProb, embedState_ket]

/-- On the empty circuit `[]`, `rawVerifierAcceptProb` measures the embedded initial state. -/
@[simp]
theorem rawVerifierAcceptProb_nil (W m : ℕ) (x : List Bool) (hm : x.length + m ≤ W)
    (ψ : Qubits m) :
    rawVerifierAcceptProb W m hm [] x ψ =
      measureProb (embedState (blockEmb x.length hm) (inputState W x) ψ) (accepting W) := by
  simp [rawVerifierAcceptProb]

/-- Squared norm of `restrictOutcomes (accepting W)` equals `rawVerifierAcceptProb`. -/
theorem norm_restrictOutcomes_sq_eq_rawVerifierAcceptProb (W m : ℕ) (x : List Bool)
    (hm : x.length + m ≤ W) (gs : List GateCode) (ψ : Qubits m) :
    ‖restrictOutcomes (accepting W)
        (Circuit.eval (Circuit.ofCodes W gs)
          (embedState (blockEmb x.length hm) (inputState W x) ψ))‖ ^ 2 =
      rawVerifierAcceptProb W m hm gs x ψ := by
  rw [norm_restrictOutcomes_sq]
  rfl

/-- **`QuantumAdviceSIZE s`**: bitstring languages decided with bounded error `(1/3, 2/3)` by a
nonuniform family of Hadamard–Toffoli circuits of size at most `s n` equipped with one unit quantum
advice state per input length `n`. -/
@[expose]
def QuantumAdviceSIZE (s : ℕ → ℕ) : Set (Set (List Bool)) :=
  {L | ∃ (W m : ℕ → ℕ) (hW : ∀ n, n + m n ≤ W n) (gs : ℕ → List GateCode)
      (advice : (n : ℕ) → Qubits (m n)),
    (∀ n, 0 < W n ∧ ‖advice n‖ = 1 ∧
      (∀ g ∈ gs n, WellFormed (W n) g) ∧ (gs n).length ≤ s n) ∧
    ∀ x : List Bool,
      let p := rawVerifierAcceptProb (W x.length) (m x.length) (hW x.length)
        (gs x.length) x (advice x.length)
      (x ∈ L → 2 / 3 ≤ p) ∧ (x ∉ L → p ≤ 1 / 3)}

/-- **`QuantumAdviceSIZEEventually s`**: asymptotic variant of `QuantumAdviceSIZE s` holding for
all inputs of length `≥ N₀`. -/
@[expose]
def QuantumAdviceSIZEEventually (s : ℕ → ℕ) : Set (Set (List Bool)) :=
  {L | ∃ (N₀ : ℕ) (W m : ℕ → ℕ) (hW : ∀ n, n + m n ≤ W n) (gs : ℕ → List GateCode)
      (advice : (n : ℕ) → Qubits (m n)),
    (∀ n, N₀ ≤ n → 0 < W n ∧ ‖advice n‖ = 1 ∧
      (∀ g ∈ gs n, WellFormed (W n) g) ∧ (gs n).length ≤ s n) ∧
    ∀ x : List Bool, N₀ ≤ x.length →
      let p := rawVerifierAcceptProb (W x.length) (m x.length) (hW x.length)
        (gs x.length) x (advice x.length)
      (x ∈ L → 2 / 3 ≤ p) ∧ (x ∉ L → p ≤ 1 / 3)}

theorem QuantumSIZE_subset_QuantumSIZEEventually (s : ℕ → ℕ) :
    QuantumSIZE s ⊆ QuantumSIZEEventually s := by
  rintro L ⟨W, gs, hwf, hL⟩
  exact ⟨0, W, gs, fun n _ ↦ hwf n, fun x _ ↦ hL x⟩

theorem QuantumAdviceSIZE_subset_QuantumAdviceSIZEEventually (s : ℕ → ℕ) :
    QuantumAdviceSIZE s ⊆ QuantumAdviceSIZEEventually s := by
  rintro L ⟨W, m, hW, gs, adv, hwf, hL⟩
  exact ⟨0, W, m, hW, gs, adv, fun n _ ↦ hwf n, fun x _ ↦ hL x⟩

theorem QuantumSIZE_subset_QuantumAdviceSIZE (s : ℕ → ℕ) :
    QuantumSIZE s ⊆ QuantumAdviceSIZE s := by
  rintro L ⟨W, gs, hwf, hL⟩
  refine ⟨W, fun _ ↦ 0, fun n ↦ by simpa using (hwf n).1, gs, fun _ ↦ ket default,
    fun n ↦ ⟨(hwf n).2.1, norm_ket _, (hwf n).2.2.1, (hwf n).2.2.2⟩, fun x ↦ ?_⟩
  have hprob : rawVerifierAcceptProb (W x.length) 0 (by simpa using (hwf x.length).1)
      (gs x.length) x (ket default) =
      Cslib.Quantum.acceptProb (W x.length) (gs x.length) x := by
    simp only [rawVerifierAcceptProb, embedState_ket,
      glue_blockEmb_inputState _ _ rfl, List.ofFn_zero, List.append_nil]
    rfl
  rw [hprob]
  exact hL x

theorem QuantumSIZEEventually_subset_QuantumAdviceSIZEEventually (s : ℕ → ℕ) :
    QuantumSIZEEventually s ⊆ QuantumAdviceSIZEEventually s := by
  rintro L ⟨N₀, W, gs, hwf, hL⟩
  refine ⟨N₀, fun n ↦ max n (W n), fun _ ↦ 0, fun n ↦ by simp, gs, fun _ ↦ ket default,
    fun n hn ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hwf n hn
    dsimp only
    rw [max_eq_right h1]
    exact ⟨h2, norm_ket _, h3, h4⟩
  · have hmax : max x.length (W x.length) = W x.length := max_eq_right (hwf x.length hx).1
    have hm' : x.length + 0 ≤ max x.length (W x.length) := Nat.le_max_left x.length (W x.length)
    have hprob : rawVerifierAcceptProb (max x.length (W x.length)) 0 hm'
        (gs x.length) x (ket default) =
        Cslib.Quantum.acceptProb (W x.length) (gs x.length) x := by
      revert hm'
      rw [hmax]
      intro hm'
      simp only [rawVerifierAcceptProb, embedState_ket,
        glue_blockEmb_inputState _ _ rfl, List.ofFn_zero, List.append_nil]
      rfl
    rw [hprob]
    exact hL x hx

/-! ### 2. Wire compression and Schmidt purification for nonuniform advice circuits -/

private lemma length_flatMap_gateWires_le {W : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) :
    (gs.flatMap fun g ↦ g.2.1 :: g.2.2).length ≤ 3 * gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have hg := hgs g (List.mem_cons_self ..)
    have hcs : g.2.2.length ≤ 2 := by
      obtain ⟨_ | _, t, cs⟩ := g
      · exact hg.1
      · simp [hg.2]
    have hih := ih fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

private noncomputable def pullWire {W₀ W : ℕ} (e : Fin W₀ ↪ Fin W) (w : ℕ) : ℕ :=
  if h : ∃ i : Fin W₀, (e i : ℕ) = w then (Classical.choose h).val else 0

/-- Pull back a gate code `g` whose wires lie in the range of an injection `e : Fin W₀ ↪ Fin W`
onto `Fin W₀`. -/
private noncomputable def pullGate {W₀ W : ℕ} (e : Fin W₀ ↪ Fin W) (g : GateCode) : GateCode :=
  (g.1, pullWire e g.2.1, g.2.2.map (pullWire e))

private lemma toPlacedGate?_mapWires_pullGate {W₀ W : ℕ} (e : Fin W₀ ↪ Fin W) {g : GateCode}
    (hg : WellFormed W g)
    (hrange : ∀ w ∈ g.2.1 :: g.2.2, ∃ i : Fin W₀, (e i : ℕ) = w) :
    WellFormed W₀ (pullGate e g) ∧
      toPlacedGate? W g = (toPlacedGate? W₀ (pullGate e g)).map (PlacedGate.mapWires e) := by
  have hinv_lt (w : ℕ) (hw : w ∈ g.2.1 :: g.2.2) : pullWire e w < W₀ := by
    dsimp [pullWire]; rw [dite_eq_left (hrange w hw)]; exact (Classical.choose (hrange w hw)).2
  have hinv_eq (w : ℕ) (hw : w ∈ g.2.1 :: g.2.2) :
      (e ⟨pullWire e w, hinv_lt w hw⟩ : ℕ) = w := by
    have h := hrange w hw
    have hc := Classical.choose_spec h
    have : (⟨pullWire e w, hinv_lt w hw⟩ : Fin W₀) = Classical.choose h := by
      ext; dsimp [pullWire]; rw [dite_eq_left h]
    rw [this, hc]
  have hinv_inj {w₁ w₂ : ℕ} (hw₁ : w₁ ∈ g.2.1 :: g.2.2) (hw₂ : w₂ ∈ g.2.1 :: g.2.2)
      (heq : pullWire e w₁ = pullWire e w₂) : w₁ = w₂ := by
    rw [← hinv_eq w₁ hw₁, ← hinv_eq w₂ hw₂]
    congr 2; exact Fin.ext heq
  have key {ar : ℕ} (U : Gate ar) (A' : Fin ar ↪ Fin W) (A : Fin ar ↪ Fin W₀)
      (hA : ∀ i, e (A i) = A' i) :
      (⟨ar, U, A'⟩ : PlacedGate W) = PlacedGate.mapWires e ⟨ar, U, A⟩ := by
    simp only [PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
    exact Function.Embedding.ext fun i ↦ (hA i).symm
  match g, hg with
  | (true, t, []), hg =>
    have ht₀ : pullWire e t < W₀ := hinv_lt t (by simp)
    simp only [pullGate, List.map]
    refine ⟨⟨ht₀, rfl⟩, ?_⟩
    dsimp only [toPlacedGate?]
    rw [dite_eq_left hg.1, dite_eq_left ht₀, Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i ↦ Fin.ext (by fin_cases i; exact hinv_eq t (by simp))
  | (true, t, _ :: _), hg => exact absurd hg.2 (List.cons_ne_nil _ _)
  | (false, t, []), hg =>
    have ht : t < W := hg.2.2 t (by simp)
    have ht₀ : pullWire e t < W₀ := hinv_lt t (by simp)
    simp only [pullGate, List.map]
    refine ⟨⟨by simp, List.nodup_singleton _, by simp [ht₀]⟩, ?_⟩
    dsimp only [toPlacedGate?]
    rw [dite_eq_left ht, dite_eq_left ht₀, Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i ↦ Fin.ext (by fin_cases i; exact hinv_eq t (by simp))
  | (false, t, [c]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < W := hlt t (by simp)
    have hc : c < W := hlt c (by simp)
    have hct : c ≠ t := Ne.symm (by simpa using hnd)
    have ht₀ : pullWire e t < W₀ := hinv_lt t (by simp)
    have hc₀ : pullWire e c < W₀ := hinv_lt c (by simp)
    have hct₀ : pullWire e c ≠ pullWire e t := fun h ↦ hct (hinv_inj (by simp) (by simp) h)
    simp only [pullGate, List.map]
    refine ⟨⟨by simp, List.nodup_cons.mpr ⟨by simp [Ne.symm hct₀], List.nodup_singleton _⟩,
      by simp [ht₀, hc₀]⟩, ?_⟩
    dsimp only [toPlacedGate?]
    rw [dite_eq_left ⟨hc, ht, hct⟩, dite_eq_left ⟨hc₀, ht₀, hct₀⟩, Option.map_some,
      Option.some.injEq]
    exact key _ _ _ fun i ↦ Fin.ext (by
      fin_cases i
      · exact hinv_eq c (by simp)
      · exact hinv_eq t (by simp))
  | (false, t, [c₁, c₂]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < W := hlt t (by simp)
    have hc₁ : c₁ < W := hlt c₁ (by simp)
    have hc₂ : c₂ < W := hlt c₂ (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true] at hnd
    have hc12 : c₁ ≠ c₂ := hnd.2
    have hc1t : c₁ ≠ t := fun h ↦ hnd.1 (Or.inl h.symm)
    have hc2t : c₂ ≠ t := fun h ↦ hnd.1 (Or.inr h.symm)
    have ht₀ : pullWire e t < W₀ := hinv_lt t (by simp)
    have hc₁₀ : pullWire e c₁ < W₀ := hinv_lt c₁ (by simp)
    have hc₂₀ : pullWire e c₂ < W₀ := hinv_lt c₂ (by simp)
    have h12 : pullWire e c₁ ≠ pullWire e c₂ := fun h ↦ hc12 (hinv_inj (by simp) (by simp) h)
    have h1t : pullWire e c₁ ≠ pullWire e t := fun h ↦ hc1t (hinv_inj (by simp) (by simp) h)
    have h2t : pullWire e c₂ ≠ pullWire e t := fun h ↦ hc2t (hinv_inj (by simp) (by simp) h)
    simp only [pullGate, List.map]
    refine ⟨⟨by simp, by simp [Ne.symm h1t, Ne.symm h2t, h12], by simp [ht₀, hc₁₀, hc₂₀]⟩, ?_⟩
    dsimp only [toPlacedGate?]
    rw [dite_eq_left ⟨hc₁, hc₂, ht, hc12, hc1t, hc2t⟩,
      dite_eq_left ⟨hc₁₀, hc₂₀, ht₀, h12, h1t, h2t⟩, Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i ↦ Fin.ext (by
      fin_cases i
      · exact hinv_eq c₁ (by simp)
      · exact hinv_eq c₂ (by simp)
      · exact hinv_eq t (by simp))
  | (false, t, _ :: _ :: _ :: _), hg => exact absurd hg.1 (by simp)

private def pushWire {W₀ W' : ℕ} (e : Fin W₀ ↪ Fin W') (w : ℕ) : ℕ :=
  if h : w < W₀ then (e ⟨w, h⟩ : ℕ) else 0

private lemma pushWire_of_lt {W₀ W' : ℕ} (e : Fin W₀ ↪ Fin W') {w : ℕ} (hw : w < W₀) :
    pushWire e w = (e ⟨w, hw⟩ : ℕ) := by
  dsimp [pushWire]; rw [dite_eq_left hw]

private def pushGate {W₀ W' : ℕ} (e : Fin W₀ ↪ Fin W') (g : GateCode) : GateCode :=
  (g.1, pushWire e g.2.1, g.2.2.map (pushWire e))

private lemma toPlacedGate?_pushGate {W₀ W' : ℕ} (e : Fin W₀ ↪ Fin W') {g : GateCode}
    (hg : WellFormed W₀ g) :
    WellFormed W' (pushGate e g) ∧
      toPlacedGate? W' (pushGate e g) = (toPlacedGate? W₀ g).map (PlacedGate.mapWires e) := by
  have hfwd_lt (w : ℕ) (hw : w < W₀) : pushWire e w < W' := by
    rw [pushWire_of_lt e hw]; exact (e ⟨w, hw⟩).2
  have hfwd_inj {w₁ w₂ : ℕ} (hw₁ : w₁ < W₀) (hw₂ : w₂ < W₀) (heq : pushWire e w₁ = pushWire e w₂) :
      w₁ = w₂ := by
    rw [pushWire_of_lt e hw₁, pushWire_of_lt e hw₂] at heq
    exact congrArg Fin.val (e.injective (Fin.ext heq))
  have key {ar : ℕ} (U : Gate ar) (A : Fin ar ↪ Fin W₀) (A' : Fin ar ↪ Fin W')
      (hA : ∀ i, A' i = e (A i)) :
      (⟨ar, U, A'⟩ : PlacedGate W') = PlacedGate.mapWires e ⟨ar, U, A⟩ := by
    simp only [PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
    exact Function.Embedding.ext hA
  match g, hg with
  | (true, t, []), hg =>
    have ht' := hfwd_lt t hg.1
    simp only [pushGate, List.map]
    refine ⟨⟨ht', rfl⟩, ?_⟩
    dsimp only [toPlacedGate?]
    rw [dite_eq_left ht', dite_eq_left hg.1, Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i ↦ Fin.ext (by fin_cases i; exact pushWire_of_lt e hg.1)
  | (true, t, _ :: _), hg => exact absurd hg.2 (List.cons_ne_nil _ _)
  | (false, t, []), hg =>
    have ht : t < W₀ := hg.2.2 t (by simp)
    have ht' := hfwd_lt t ht
    simp only [pushGate, List.map]
    refine ⟨⟨by simp, List.nodup_singleton _, by simp [ht']⟩, ?_⟩
    dsimp only [toPlacedGate?]
    rw [dite_eq_left ht', dite_eq_left ht, Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i ↦ Fin.ext (by fin_cases i; exact pushWire_of_lt e ht)
  | (false, t, [c]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < W₀ := hlt t (by simp)
    have hc : c < W₀ := hlt c (by simp)
    have hct : c ≠ t := Ne.symm (by simpa using hnd)
    have ht' := hfwd_lt t ht
    have hc' := hfwd_lt c hc
    have hct' : pushWire e c ≠ pushWire e t := fun h ↦ hct (hfwd_inj hc ht h)
    simp only [pushGate, List.map]
    refine ⟨⟨by simp, List.nodup_cons.mpr ⟨by simp [Ne.symm hct'], List.nodup_singleton _⟩,
      by simp [ht', hc']⟩, ?_⟩
    dsimp only [toPlacedGate?]
    rw [dite_eq_left ⟨hc', ht', hct'⟩, dite_eq_left ⟨hc, ht, hct⟩, Option.map_some,
      Option.some.injEq]
    exact key _ _ _ fun i ↦ Fin.ext (by
      fin_cases i
      · exact pushWire_of_lt e hc
      · exact pushWire_of_lt e ht)
  | (false, t, [c₁, c₂]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < W₀ := hlt t (by simp)
    have hc₁ : c₁ < W₀ := hlt c₁ (by simp)
    have hc₂ : c₂ < W₀ := hlt c₂ (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true] at hnd
    have hc12 : c₁ ≠ c₂ := hnd.2
    have hc1t : c₁ ≠ t := fun h ↦ hnd.1 (Or.inl h.symm)
    have hc2t : c₂ ≠ t := fun h ↦ hnd.1 (Or.inr h.symm)
    have ht' := hfwd_lt t ht
    have hc₁' := hfwd_lt c₁ hc₁
    have hc₂' := hfwd_lt c₂ hc₂
    have h12 : pushWire e c₁ ≠ pushWire e c₂ := fun h ↦ hc12 (hfwd_inj hc₁ hc₂ h)
    have h1t : pushWire e c₁ ≠ pushWire e t := fun h ↦ hc1t (hfwd_inj hc₁ ht h)
    have h2t : pushWire e c₂ ≠ pushWire e t := fun h ↦ hc2t (hfwd_inj hc₂ ht h)
    simp only [pushGate, List.map]
    refine ⟨⟨by simp, by simp [Ne.symm h1t, Ne.symm h2t, h12], by simp [ht', hc₁', hc₂']⟩, ?_⟩
    dsimp only [toPlacedGate?]
    rw [dite_eq_left ⟨hc₁', hc₂', ht', h12, h1t, h2t⟩,
      dite_eq_left ⟨hc₁, hc₂, ht, hc12, hc1t, hc2t⟩, Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i ↦ Fin.ext (by
      fin_cases i
      · exact pushWire_of_lt e hc₁
      · exact pushWire_of_lt e hc₂
      · exact pushWire_of_lt e ht)
  | (false, t, _ :: _ :: _ :: _), hg => exact absurd hg.1 (by simp)

private lemma measureProb_mapWires_sum_embedState {W₀ m₀ Ntot : ℕ}
    (hW₀_pos : 0 < W₀) (hN_pos : 0 < Ntot)
    (C₀ : Circuit W₀) (e₀ : Fin m₀ ↪ Fin W₀) (x : List Bool)
    (E : Fin W₀ ↪ Fin Ntot) (hE0 : E ⟨0, hW₀_pos⟩ = ⟨0, hN_pos⟩)
    {σ : Type} [Fintype σ] (aux : σ → Fin Ntot → Bool)
    (hdisj : ∀ {s₁ s₂ : σ} {Y : Fin Ntot → Bool},
      AgreeOff E Y (aux s₁) → AgreeOff E Y (aux s₂) → s₁ = s₂)
    (v : σ → Qubits m₀) :
    let L₀ : Qubits m₀ →ₗ[ℂ] EuclideanSpace ℂ (accepting W₀) :=
      restrictOutcomes (accepting W₀) ∘ₗ
        (Circuit.eval C₀).toLinearMap ∘ₗ
        (embedState e₀ (inputState W₀ x)).toLinearMap
    measureProb
      (Circuit.eval (C₀.mapWires E)
        (∑ s : σ, embedState E (aux s) (embedState e₀ (inputState W₀ x) (v s))))
      (accepting Ntot) =
      ∑ s : σ, ‖L₀ (v s)‖ ^ 2 := by
  intro L₀
  simp only [map_sum, Circuit.eval_mapWires_embedState]
  rw [measureProb]
  have hpoint (Y : Fin Ntot → Bool) :
      ‖(∑ s : σ, embedState E (aux s)
        (Circuit.eval C₀ (embedState e₀ (inputState W₀ x) (v s)))).ofLp Y‖ ^ 2 =
        ∑ s : σ, ‖(embedState E (aux s)
          (Circuit.eval C₀ (embedState e₀ (inputState W₀ x) (v s)))).ofLp Y‖ ^ 2 := by
    by_cases hex : ∃ s₀, AgreeOff E Y (aux s₀)
    · obtain ⟨s₀, hs₀⟩ := hex
      rw [WithLp.ofLp_sum, Finset.sum_apply,
        sum_eq_single s₀ (fun s _ hne ↦ by
          rw [embedState_apply]
          have hna : ¬ AgreeOff E Y (aux s) := fun ha ↦ hne (hdisj ha hs₀)
          simp [hna]) (by simp),
        sum_eq_single s₀ (fun s _ hne ↦ by
          rw [embedState_apply]
          have hna : ¬ AgreeOff E Y (aux s) := fun ha ↦ hne (hdisj ha hs₀)
          simp [hna]) (by simp)]
    · push Not at hex
      rw [WithLp.ofLp_sum, Finset.sum_apply,
        sum_eq_zero (fun s _ ↦ by rw [embedState_apply]; simp [hex s]),
        sum_eq_zero (fun s _ ↦ by rw [embedState_apply]; simp [hex s]),
        norm_zero, sq, mul_zero]
  simp_rw [hpoint]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  set Φ := Circuit.eval C₀ (embedState e₀ (inputState W₀ x) (v s))
  have hsum_acc :
      (∑ Y ∈ accepting Ntot, ‖(embedState E (aux s) Φ).ofLp Y‖ ^ 2) =
        ∑ Y : Fin Ntot → Bool,
          if Y ∈ accepting Ntot then ‖(embedState E (aux s) Φ).ofLp Y‖ ^ 2 else 0 := by
    simp
  rw [hsum_acc]
  have hterm (Y : Fin Ntot → Bool) :
      (if Y ∈ accepting Ntot then ‖(embedState E (aux s) Φ).ofLp Y‖ ^ 2 else 0) =
        if AgreeOff E Y (aux s) then
          (if (Y ∘ E) ∈ accepting W₀ then ‖Φ.ofLp (Y ∘ E)‖ ^ 2 else 0)
        else 0 := by
    rw [embedState_apply]
    by_cases ha : AgreeOff E Y (aux s)
    · have hacc_iff : Y ∈ accepting Ntot ↔ (Y ∘ E) ∈ accepting W₀ := by
        rw [mem_accepting hN_pos, mem_accepting hW₀_pos, ← hE0]; rfl
      simp [ha, hacc_iff]
    · by_cases hY : Y ∈ accepting Ntot <;> simp [hY, ha]
  rw [sum_congr rfl fun Y _ ↦ hterm Y, sum_agreeOff E (aux s)]
  simp only [glue_comp]
  have hfilt : (univ.filter fun u ↦ u ∈ accepting W₀) = accepting W₀ := by ext; simp
  rw [← sum_filter, hfilt, ← measureProb, ← norm_restrictOutcomes_sq]
  rfl

/-- **Wire compression and advice-register compression**: for `n ≥ 1`, any `S`-gate circuit `gs`
well-formed on an arbitrarily wide register `W ≥ n + m` with unit advice state `ψ : Qubits m` can
be replaced by a circuit `gs'` of length `≤ S` on `n + 6 * S + 3 * S` qubits and a unit advice
state `ψ' : Qubits (6 * S)` achieving the exact same acceptance probability on every `n`-bit input
`x`. -/
theorem exists_compressed_advice_circuit {n S W m : ℕ} (hn : 0 < n) (hW : n + m ≤ W)
    {gs : List GateCode} (hgs : ∀ g ∈ gs, WellFormed W g) (hlen : gs.length ≤ S)
    {ψ : Qubits m} (hψ : ‖ψ‖ = 1) :
    ∃ (gs' : List GateCode) (ψ' : Qubits (6 * S)),
      gs'.length ≤ S ∧
      (∀ g ∈ gs', WellFormed (n + 6 * S + 3 * S) g) ∧
      ‖ψ'‖ = 1 ∧
      ∀ (x : List Bool) (hx : x.length = n),
        rawVerifierAcceptProb (n + 6 * S + 3 * S) (6 * S)
          (by omega : x.length + 6 * S ≤ n + 6 * S + 3 * S) gs' x ψ' =
          rawVerifierAcceptProb W m (hx ▸ hW) gs x ψ := by
  classical
  -- Step 1: Identify active witness wires (`≤ 3 * S`) and active ancilla wires (`≤ 3 * S`).
  let usedList : List ℕ := gs.flatMap fun g ↦ g.2.1 :: g.2.2
  have hused_len : usedList.length ≤ 3 * S :=
    (length_flatMap_gateWires_le hgs).trans (Nat.mul_le_mul_left 3 hlen)
  let actWit : Finset (Fin m) := univ.filter fun i : Fin m ↦ n + i.val ∈ usedList
  let actAnc : Finset (Fin (W - (n + m))) :=
    univ.filter fun j : Fin (W - (n + m)) ↦ n + m + j.val ∈ usedList
  have hm₀_le : actWit.card ≤ 3 * S := by
    calc
      actWit.card = (actWit.image fun i : Fin m ↦ n + i.val).card :=
        (card_image_of_injective _ fun i₁ i₂ h ↦ Fin.ext (Nat.add_left_cancel h)).symm
      _ ≤ usedList.toFinset.card := card_le_card fun w hw ↦ by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
        exact List.mem_toFinset.mpr (mem_filter.mp hi).2
      _ ≤ usedList.length := List.toFinset_card_le _
      _ ≤ 3 * S := hused_len
  have hk₀_le : actAnc.card ≤ 3 * S := by
    calc
      actAnc.card = (actAnc.image fun j : Fin (W - (n + m)) ↦ n + m + j.val).card :=
        (card_image_of_injective _ fun j₁ j₂ h ↦ Fin.ext (Nat.add_left_cancel h)).symm
      _ ≤ usedList.toFinset.card := card_le_card fun w hw ↦ by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
        exact List.mem_toFinset.mpr (mem_filter.mp hj).2
      _ ≤ usedList.length := List.toFinset_card_le _
      _ ≤ 3 * S := hused_len
  set m₀ := actWit.card
  set k₀ := actAnc.card
  let eqWit : Fin m₀ ≃ actWit := actWit.equivFin.symm
  let eqAnc : Fin k₀ ≃ actAnc := actAnc.equivFin.symm
  let W₀ := n + m₀ + k₀
  have hW₀_pos : 0 < W₀ := by omega
  let eWVal (q : Fin W₀) : ℕ :=
    if _ : q.val < n then q.val
    else if h2 : q.val < n + m₀ then n + (eqWit ⟨q.val - n, by omega⟩).1.val
    else n + m + (eqAnc ⟨q.val - (n + m₀), by have := q.2; dsimp [W₀] at this; omega⟩).1.val
  have heWVal_lt (q : Fin W₀) : eWVal q < W := by
    have hq := q.2; dsimp [W₀] at hq; dsimp only [eWVal]
    split_ifs with h1 h2
    · omega
    · have := (eqWit ⟨q.val - n, by omega⟩).1.2; omega
    · have := (eqAnc ⟨q.val - (n + m₀), by omega⟩).1.2; omega
  let eW : Fin W₀ ↪ Fin W :=
    ⟨fun q ↦ ⟨eWVal q, heWVal_lt q⟩, fun q₁ q₂ heq ↦ by
      have hv : eWVal q₁ = eWVal q₂ := congrArg Fin.val heq
      have hq1 := q₁.2; have hq2 := q₂.2; dsimp [W₀] at hq1 hq2
      have hge_n {q : Fin W₀} (h : ¬ q.val < n) : n ≤ eWVal q := by
        dsimp only [eWVal]; split_ifs <;> omega
      have hlt_nm {q : Fin W₀} (h1 : ¬ q.val < n) (h2 : q.val < n + m₀) : eWVal q < n + m := by
        dsimp only [eWVal]; rw [dite_eq_right h1, dite_eq_left h2]
        have := (eqWit ⟨q.val - n, by omega⟩).1.2; omega
      have hge_nm {q : Fin W₀} (h1 : ¬ q.val < n) (h2 : ¬ q.val < n + m₀) : n + m ≤ eWVal q := by
        dsimp only [eWVal]; rw [dite_eq_right h1, dite_eq_right h2]; omega
      by_cases h1a : q₁.val < n
      · by_cases h1b : q₂.val < n
        · dsimp only [eWVal] at hv; rw [dite_eq_left h1a, dite_eq_left h1b] at hv; exact Fin.ext hv
        · exfalso
          have hge := hge_n h1b
          have hlt : eWVal q₁ < n := by dsimp only [eWVal]; rw [dite_eq_left h1a]; exact h1a
          omega
      · by_cases h1b : q₂.val < n
        · exfalso
          have hge := hge_n h1a
          have hlt : eWVal q₂ < n := by dsimp only [eWVal]; rw [dite_eq_left h1b]; exact h1b
          omega
        · by_cases h2a : q₁.val < n + m₀
          · by_cases h2b : q₂.val < n + m₀
            · dsimp only [eWVal] at hv
              rw [dite_eq_right h1a, dite_eq_left h2a, dite_eq_right h1b, dite_eq_left h2b] at hv
              have hsub : (eqWit ⟨q₁.val - n, by omega⟩).1 = (eqWit ⟨q₂.val - n, by omega⟩).1 :=
                Fin.ext (by omega)
              have := congrArg Fin.val (eqWit.injective (Subtype.ext hsub))
              dsimp at this; exact Fin.ext (by omega)
            · exfalso; have := hlt_nm h1a h2a; have := hge_nm h1b h2b; omega
          · by_cases h2b : q₂.val < n + m₀
            · exfalso; have := hge_nm h1a h2a; have := hlt_nm h1b h2b; omega
            · dsimp only [eWVal] at hv
              rw [dite_eq_right h1a, dite_eq_right h2a, dite_eq_right h1b, dite_eq_right h2b] at hv
              have hsub : (eqAnc ⟨q₁.val - (n + m₀), by omega⟩).1 =
                  (eqAnc ⟨q₂.val - (n + m₀), by omega⟩).1 := Fin.ext (by omega)
              have := congrArg Fin.val (eqAnc.injective (Subtype.ext hsub))
              dsimp at this; exact Fin.ext (by omega)⟩
  have heW_range {g : GateCode} (hg_mem : g ∈ gs) :
      ∀ w ∈ g.2.1 :: g.2.2, ∃ q : Fin W₀, (eW q : ℕ) = w := by
    intro w hw
    have hw_lt : w < W := by
      have hg := hgs g hg_mem
      obtain ⟨_ | _, t, cs⟩ := g
      · exact hg.2.2 w hw
      · rw [hg.2] at hw; rcases List.mem_singleton.mp hw with rfl; exact hg.1
    have hw_used : w ∈ usedList := List.mem_flatMap.mpr ⟨g, hg_mem, hw⟩
    by_cases h1 : w < n
    · refine ⟨⟨w, by dsimp [W₀]; omega⟩, ?_⟩
      change eWVal ⟨w, _⟩ = w
      dsimp only [eWVal]
      rw [dite_eq_left h1]
    · by_cases h2 : w < n + m
      · let i : Fin m := ⟨w - n, by omega⟩
        have hi : i ∈ actWit :=
          mem_filter.mpr ⟨mem_univ i, by simpa [i, show n + (w - n) = w by omega] using hw_used⟩
        let idx := eqWit.symm ⟨i, hi⟩
        refine ⟨⟨n + idx.val, by dsimp [W₀]; omega⟩, ?_⟩
        change eWVal ⟨n + idx.val, _⟩ = w
        dsimp only [eWVal]
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        simp only [idx, Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
        dsimp [i]; omega
      · let j : Fin (W - (n + m)) := ⟨w - (n + m), by omega⟩
        have hw_sub : n + m + (w - (n + m)) = w := by omega
        have hj : j ∈ actAnc :=
          mem_filter.mpr ⟨mem_univ j, by simpa [j, hw_sub] using hw_used⟩
        let idx := eqAnc.symm ⟨j, hj⟩
        refine ⟨⟨n + m₀ + idx.val, by dsimp [W₀]; omega⟩, ?_⟩
        change eWVal ⟨n + m₀ + idx.val, _⟩ = w
        dsimp only [eWVal]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        simp only [idx, Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
        dsimp [j]; omega
  let gs₀ : List GateCode := gs.map (pullGate eW)
  have hgs₀_wf : ∀ g₀ ∈ gs₀, WellFormed W₀ g₀ := by
    intro g₀ hg₀
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg₀
    exact (toPlacedGate?_mapWires_pullGate eW (hgs g hg) (heW_range hg)).1
  have hcodes_W :
      Circuit.ofCodes W gs = (Circuit.ofCodes W₀ gs₀).mapWires eW := by
    simp only [gs₀, Circuit.ofCodes, Circuit.mapWires, List.filterMap_map, List.map_filterMap]
    exact List.filterMap_congr fun g hg ↦
      (toPlacedGate?_mapWires_pullGate eW (hgs g hg) (heW_range hg)).2
  -- Step 2: Push `gs₀` onto `W' = n + 6 * S + 3 * S`, placing `m₀` active witness wires in
  -- `n .. n + m₀ - 1`, leaving `n + m₀ .. n + 6 * S - 1` for purification/unused witness wires,
  -- and placing `k₀` active ancillas in `n + 6 * S .. n + 6 * S + k₀ - 1`.
  let W' := n + 6 * S + 3 * S
  let eSimVal (q : Fin W₀) : ℕ :=
    if _ : q.val < n + m₀ then q.val else n + 6 * S + (q.val - (n + m₀))
  have heSimVal_lt (q : Fin W₀) : eSimVal q < W' := by
    have hq := q.2; dsimp [W₀, W', eSimVal] at hq ⊢; split_ifs <;> omega
  let eSim : Fin W₀ ↪ Fin W' :=
    ⟨fun q ↦ ⟨eSimVal q, heSimVal_lt q⟩,
     fun q₁ q₂ heq ↦ by
      have hv : eSimVal q₁ = eSimVal q₂ := congrArg Fin.val heq
      have hq1 := q₁.2; have hq2 := q₂.2; dsimp [W₀, eSimVal] at hq1 hq2 hv
      split_ifs at hv <;> exact Fin.ext (by omega)⟩
  let gs' : List GateCode := gs₀.map (pushGate eSim)
  have hgs'_len : gs'.length ≤ S := by simp [gs', gs₀, hlen]
  have hgs'_wf : ∀ g' ∈ gs', WellFormed W' g' := by
    intro g' hg'
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg'
    exact (toPlacedGate?_pushGate eSim (hgs₀_wf g₀ hg₀)).1
  have hcodes_W' :
      Circuit.ofCodes W' gs' = (Circuit.ofCodes W₀ gs₀).mapWires eSim := by
    simp only [gs', Circuit.ofCodes, Circuit.mapWires, List.filterMap_map, List.map_filterMap]
    exact List.filterMap_congr fun g₀ hg₀ ↦
      (toPlacedGate?_pushGate eSim (hgs₀_wf g₀ hg₀)).2
  -- Step 3: Trace out inactive witness wires `actWitᶜ` of `ψ` to obtain a density matrix `ρ₀` on
  -- `Qubits m₀`, then purify `ρ₀` onto `Qubits (6 * S)`.
  let unactWit := actWitᶜ
  let sliceVec (u : unactWit → Bool) : Qubits m₀ :=
    WithLp.toLp 2 fun z : Fin m₀ → Bool ↦
      ψ.ofLp (fun i : Fin m ↦
        if hi : i ∈ actWit then z (eqWit.symm ⟨i, hi⟩) else u ⟨i, mem_compl.mpr hi⟩)
  let ρ₀ : Matrix (Fin m₀ → Bool) (Fin m₀ → Bool) ℂ :=
    ∑ u : unactWit → Bool, pureState (sliceVec u)
  let recombEquiv : (Fin m₀ → Bool) × (unactWit → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun p i ↦
        if hi : i ∈ actWit then p.1 (eqWit.symm ⟨i, hi⟩) else p.2 ⟨i, mem_compl.mpr hi⟩
      invFun := fun y ↦ (fun r ↦ y (eqWit r).1, fun s ↦ y s.1)
      left_inv := fun ⟨z, u⟩ ↦ by
        ext r
        · simp
        · obtain ⟨i, hi⟩ := r
          have hnot : i ∉ actWit := mem_compl.mp hi
          simp [hnot]
      right_inv := fun y ↦ by
        funext i
        by_cases hi : i ∈ actWit <;> simp [hi] }
  have hρ₀_dm : IsDensityMatrix ρ₀ := by
    refine ⟨posSemidef_sum _ fun u _ ↦ posSemidef_pureState (sliceVec u), ?_⟩
    dsimp only [ρ₀]
    rw [trace_sum]
    simp_rw [trace_pureState, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    rw [← Fintype.sum_prod_type_right (fun p : (Fin m₀ → Bool) × (unactWit → Bool) ↦
      ((‖(sliceVec p.2).ofLp p.1‖ ^ 2 : ℝ) : ℂ))]
    have hbij := Fintype.sum_equiv recombEquiv
      (fun p : (Fin m₀ → Bool) × (unactWit → Bool) ↦
        ((‖(sliceVec p.2).ofLp p.1‖ ^ 2 : ℝ) : ℂ))
      (fun y : Fin m → Bool ↦ ((‖ψ.ofLp y‖ ^ 2 : ℝ) : ℂ))
      (fun p ↦ by rfl)
    rw [hbij]
    rw [← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq, hψ]
    norm_num
  obtain ⟨w, b, hw, hsum, hρ₀_eq⟩ := exists_convex_pureState_of_isDensityMatrix hρ₀_dm
  -- Embed `b idx : Qubits m₀` on `0 .. m₀ - 1` and `ket idx` on `3 * S .. 3 * S + m₀ - 1` inside
  -- `Qubits (6 * S)`.
  let pair6S (z idx : Fin m₀ → Bool) : Fin (6 * S) → Bool :=
    fun q ↦
      if h1 : q.val < m₀ then z ⟨q.val, h1⟩
      else if h2 : 3 * S ≤ q.val ∧ q.val < 3 * S + m₀ then idx ⟨q.val - 3 * S, by omega⟩
      else false
  have hpair6S_eq {z₁ z₂ idx₁ idx₂ : Fin m₀ → Bool}
      (heq : pair6S z₁ idx₁ = pair6S z₂ idx₂) : z₁ = z₂ ∧ idx₁ = idx₂ := by
    refine ⟨funext fun r ↦ ?_, funext fun r ↦ ?_⟩
    · have := congrFun heq ⟨r.val, by omega⟩; simpa [pair6S, r.2] using this
    · have := congrFun heq ⟨3 * S + r.val, by omega⟩
      simpa [pair6S, show ¬ (3 * S + r.val < m₀) by omega,
        show 3 * S ≤ 3 * S + r.val ∧ 3 * S + r.val < 3 * S + m₀ by omega] using this
  let ψ' : Qubits (6 * S) :=
    ∑ idx : Fin m₀ → Bool,
      ((Real.sqrt (w idx) : ℝ) : ℂ) •
        ∑ z : Fin m₀ → Bool, (b idx).ofLp z • ket (pair6S z idx)
  have hψ'_norm : ‖ψ'‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    -- Restrict support of `ψ'` to strings vanishing outside `[0, m₀) ∪ [3S, 3S + m₀)`.
    let suppPred (y : Fin (6 * S) → Bool) : Prop :=
      ∀ q : Fin (6 * S), ¬ q.val < m₀ → ¬ (3 * S ≤ q.val ∧ q.val < 3 * S + m₀) → y q = false
    have hzero_off (y : Fin (6 * S) → Bool) (hy : ¬ suppPred y) : ψ'.ofLp y = 0 := by
      simp only [ψ', WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, ket_apply]
      refine sum_eq_zero fun idx _ ↦ mul_eq_zero_of_right _ (sum_eq_zero fun z _ ↦ ?_)
      have hne_y : y ≠ pair6S z idx := fun heq ↦ hy fun q h1 h2 ↦ by rw [heq]; simp [pair6S, h1, h2]
      simp [hne_y]
    have hval_on (z idx : Fin m₀ → Bool) :
        ψ'.ofLp (pair6S z idx) = ((Real.sqrt (w idx) : ℝ) : ℂ) * (b idx).ofLp z := by
      simp only [ψ', WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, ket_apply]
      rw [sum_eq_single idx (fun idx' _ hne ↦ ?_) (by simp)]
      · congr 1
        rw [sum_eq_single z (fun z' _ hzne ↦ ?_) (by simp)]
        · simp
        · have hne_p : pair6S z idx ≠ pair6S z' idx := fun h ↦ hzne (hpair6S_eq h).1.symm
          simp [hne_p]
      · refine mul_eq_zero_of_right _ (sum_eq_zero fun z' _ ↦ ?_)
        have hne_p : pair6S z idx ≠ pair6S z' idx' := fun h ↦ hne (hpair6S_eq h).2.symm
        simp [hne_p]
    rw [← sum_filter_add_sum_filter_not univ suppPred, add_comm,
      sum_eq_zero (fun y hy ↦ by rw [hzero_off y (mem_filter.mp hy).2, norm_zero, sq, mul_zero]),
      zero_add]
    have hbij_sum :
        (∑ y ∈ univ.filter suppPred, ‖ψ'.ofLp y‖ ^ 2) =
          ∑ p : (Fin m₀ → Bool) × (Fin m₀ → Bool), w p.2 * ‖(b p.2).ofLp p.1‖ ^ 2 := by
      refine sum_bij
        (fun y _ ↦
          ((fun r : Fin m₀ ↦ y ⟨r.val, by omega⟩, fun r : Fin m₀ ↦ y ⟨3 * S + r.val, by omega⟩) :
            (Fin m₀ → Bool) × (Fin m₀ → Bool)))
        (fun _ _ ↦ mem_univ _)
        (fun y₁ hy₁ y₂ hy₂ heq ↦ by
          have hz := congrArg Prod.fst heq
          have hi := congrArg Prod.snd heq
          funext q
          by_cases h1 : q.val < m₀
          · exact congrFun hz ⟨q.val, h1⟩
          · by_cases h2 : 3 * S ≤ q.val ∧ q.val < 3 * S + m₀
            · have hr := congrFun hi ⟨q.val - 3 * S, by omega⟩
              dsimp only at hr
              have hq_eq : (⟨3 * S + (q.val - 3 * S), by omega⟩ : Fin (6 * S)) = q :=
                Fin.ext (by dsimp; omega)
              rwa [hq_eq] at hr
            · exact ((mem_filter.mp hy₁).2 q h1 h2).trans ((mem_filter.mp hy₂).2 q h1 h2).symm)
        (fun ⟨z, idx⟩ _ ↦ ⟨pair6S z idx, mem_filter.mpr ⟨mem_univ _, fun q h1 h2 ↦ by
          simp [pair6S, h1, h2]⟩, by
          ext r
          · dsimp only [pair6S]; rw [dite_eq_left r.2]
          · dsimp only [pair6S]
            rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            simp⟩)
        (fun y hy ↦ by
          have hy_eq : y = pair6S (fun r ↦ y ⟨r.val, by omega⟩)
              (fun r ↦ y ⟨3 * S + r.val, by omega⟩) := by
            funext q
            by_cases h1 : q.val < m₀
            · dsimp only [pair6S]; rw [dite_eq_left h1]
            · by_cases h2 : 3 * S ≤ q.val ∧ q.val < 3 * S + m₀
              · dsimp only [pair6S]
                rw [dite_eq_right h1, dite_eq_left h2]
                congr 1; ext; dsimp; omega
              · rw [(mem_filter.mp hy).2 q h1 h2]
                dsimp only [pair6S]; rw [dite_eq_right h1, dite_eq_right h2]
          have hψ'_y :
              ψ'.ofLp y =
                ((Real.sqrt (w (fun r ↦ y ⟨3 * S + r.val, by omega⟩)) : ℝ) : ℂ) *
                  (b (fun r ↦ y ⟨3 * S + r.val, by omega⟩)).ofLp (fun r ↦ y ⟨r.val, by omega⟩) :=
            (congrArg ψ'.ofLp hy_eq).trans
              (hval_on (fun r ↦ y ⟨r.val, by omega⟩) (fun r ↦ y ⟨3 * S + r.val, by omega⟩))
          rw [hψ'_y, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt (hw _)])
    rw [hbij_sum, Fintype.sum_prod_type_right]
    calc
      ∑ idx : Fin m₀ → Bool, ∑ z : Fin m₀ → Bool, w idx * ‖(b idx).ofLp z‖ ^ 2
        = ∑ idx : Fin m₀ → Bool, w idx * ‖b idx‖ ^ 2 := by
          refine sum_congr rfl fun idx _ ↦ ?_
          rw [← mul_sum, ← EuclideanSpace.norm_sq_eq]
      _ = ∑ idx : Fin m₀ → Bool, w idx := by
          refine sum_congr rfl fun idx _ ↦ ?_
          rw [b.orthonormal.1 idx, one_pow, mul_one]
      _ = 1 := hsum
  -- Step 4: Verify that for every `x` with `x.length = n`, both sides equal
  -- `densityQuadForm (L₀ x) ρ₀`, where `L₀ x` is the acceptance map on `W₀`.
  refine ⟨gs', ψ', hgs'_len, hgs'_wf, hψ'_norm, fun x hx ↦ ?_⟩
  let e₀ : Fin m₀ ↪ Fin W₀ := blockEmb n (by dsimp [W₀]; omega)
  let L₀ : Qubits m₀ →ₗ[ℂ] EuclideanSpace ℂ (accepting W₀) :=
    restrictOutcomes (accepting W₀) ∘ₗ
      (Circuit.eval (Circuit.ofCodes W₀ gs₀)).toLinearMap ∘ₗ
      (embedState e₀ (inputState W₀ x)).toLinearMap
  have hW_pos : 0 < W := by omega
  have hW'_pos : 0 < W' := by dsimp [W']; omega
  -- Evaluate RHS (`W`, `gs`, `ψ`):
  have hrhs : rawVerifierAcceptProb W m (hx ▸ hW) gs x ψ = densityQuadForm L₀ ρ₀ := by
    rw [rawVerifierAcceptProb, hcodes_W]
    let auxW (u : unactWit → Bool) : Fin W → Bool :=
      fun q ↦ if h : n ≤ q.val ∧ q.val < n + m then
        (if hi : (⟨q.val - n, by omega⟩ : Fin m) ∈ actWit then false
         else u ⟨⟨q.val - n, by omega⟩, mem_compl.mpr hi⟩)
      else false
    have hdecomp_ψ :
        embedState (blockEmb x.length (hx ▸ hW)) (inputState W x) ψ =
          ∑ u : unactWit → Bool,
            embedState eW (auxW u) (embedState e₀ (inputState W₀ x) (sliceVec u)) := by
      rw [← sum_smul_ket ψ, map_sum, ← recombEquiv.sum_comp, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun u _ ↦ ?_
      conv_rhs => rw [← sum_smul_ket (sliceVec u)]
      simp only [map_sum, map_smul, embedState_ket]
      refine sum_congr rfl fun z _ ↦ ?_
      have hsc : ψ.ofLp (recombEquiv (z, u)) = (sliceVec u).ofLp z := rfl
      rw [hsc]
      refine congrArg ((sliceVec u).ofLp z • ket ·) (funext fun q ↦ ?_)
      by_cases hq1 : q.val < n
      · have hsub : q = eW ⟨q.val, by dsimp [W₀]; omega⟩ := by
          ext
          change q.val = eWVal ⟨q.val, _⟩
          dsimp only [eWVal]
          rw [dite_eq_left hq1]
        conv_rhs => rw [hsub, glue_apply_emb]
        rw [glue_of_not _ _ _ (fun i hi ↦ by have := congrArg Fin.val hi; simp at this; omega),
          glue_of_not _ _ _ (fun i hi ↦ by have := congrArg Fin.val hi; simp [e₀] at this; omega)]
        rfl
      · by_cases hq2 : q.val < n + m
        · let i : Fin m := ⟨q.val - n, by omega⟩
          have hsub_lhs : q = blockEmb x.length (hx ▸ hW) i :=
            Fin.ext (by simp [i, hx]; omega)
          conv_lhs => rw [hsub_lhs, glue_apply_emb]
          by_cases hi : i ∈ actWit
          · let idx := eqWit.symm ⟨i, hi⟩
            have hsub_rhs : q = eW ⟨n + idx.val, by dsimp [W₀]; omega⟩ := by
              ext
              change q.val = eWVal ⟨n + idx.val, _⟩
              dsimp only [eWVal]
              rw [dite_eq_right (by omega), dite_eq_left (by omega)]
              simp only [idx, Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
              dsimp [i]; omega
            conv_rhs => rw [hsub_rhs, glue_apply_emb]
            have he0 : (⟨n + idx.val, by dsimp [W₀]; omega⟩ : Fin W₀) = e₀ idx :=
              Fin.ext (by simp [e₀]; omega)
            rw [he0, glue_apply_emb]
            simp [recombEquiv, hi, idx]
          · rw [glue_of_not eW _ _ (fun r hr ↦ by
              have hv : eWVal r = q.val := congrArg Fin.val hr
              dsimp only [eWVal] at hv
              split_ifs at hv with ha hb
              · omega
              · have h_eq : (eqWit ⟨r.val - n, by omega⟩).1 = i :=
                  Fin.ext (by dsimp [i]; omega)
                exact hi (h_eq ▸ (eqWit _).2)
              · omega)]
            change (if hi' : i ∈ actWit then z (eqWit.symm ⟨i, hi'⟩)
              else u ⟨i, mem_compl.mpr hi'⟩) = auxW u q
            dsimp only [auxW]
            rw [dite_eq_right hi, dite_eq_left ⟨by omega, hq2⟩, dite_eq_right hi]
        · rw [glue_of_not _ _ _ (fun i hi ↦ by
            have := congrArg Fin.val hi; simp [hx] at this; have := i.2; omega)]
          by_cases hanc : ∃ r : Fin k₀, n + m + (eqAnc r).1.val = q.val
          · obtain ⟨r, hr⟩ := hanc
            have hsub_rhs : q = eW ⟨n + m₀ + r.val, by dsimp [W₀]; omega⟩ := by
              ext
              change q.val = eWVal ⟨n + m₀ + r.val, _⟩
              dsimp only [eWVal]
              rw [dite_eq_right (by omega), dite_eq_right (by omega)]
              simp [hr]
            conv_rhs => rw [hsub_rhs, glue_apply_emb]
            rw [glue_of_not e₀ _ _ (fun s hs ↦ by
              have := congrArg Fin.val hs; simp [e₀] at this; have := s.2; omega)]
            simp [inputState, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (show x.length ≤ q.val by omega),
              List.getElem?_eq_none (show x.length ≤ n + m₀ + r.val by omega)]
          · rw [glue_of_not eW _ _ (fun s hs ↦ by
              have hv : eWVal s = q.val := congrArg Fin.val hs
              dsimp only [eWVal] at hv
              split_ifs at hv with ha hb
              · omega
              · have := (eqWit ⟨s.val - n, by omega⟩).1.2; omega
              · exact hanc ⟨⟨s.val - (n + m₀), by have := s.2; dsimp [W₀] at this; omega⟩, hv⟩)]
            simp [auxW, show ¬ (n ≤ q.val ∧ q.val < n + m) by omega, inputState,
              List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (show x.length ≤ q.val by omega)]
    have heW0 : eW ⟨0, hW₀_pos⟩ = ⟨0, hW_pos⟩ := by
      ext
      change eWVal ⟨0, hW₀_pos⟩ = 0
      dsimp only [eWVal]
      rw [dite_eq_left hn]
    rw [hdecomp_ψ, measureProb_mapWires_sum_embedState hW₀_pos hW_pos
      (Circuit.ofCodes W₀ gs₀) e₀ x eW heW0 auxW
      (fun {u₁ u₂ Y} ha1 ha2 ↦ by
        funext ⟨i, hi⟩
        have hnot : i ∉ actWit := mem_compl.mp hi
        let q : Fin W := ⟨n + i.val, by omega⟩
        have hq_off : ∀ s : Fin W₀, eW s ≠ q := by
          intro s hs; have hv : eWVal s = n + i.val := congrArg Fin.val hs
          dsimp only [eWVal] at hv
          split_ifs at hv with h1 h2
          · omega
          · have h_eq : (eqWit ⟨s.val - n, by omega⟩).1 = i := Fin.ext (by omega)
            exact hnot (h_eq ▸ (eqWit _).2)
          · omega
        have heq := (ha1 q hq_off).symm.trans (ha2 q hq_off)
        have hrange : n ≤ q.val ∧ q.val < n + m := by dsimp [q]; omega
        have hi_eq : (⟨q.val - n, by omega⟩ : Fin m) = i := Fin.ext (by dsimp [q]; omega)
        simpa [auxW, hrange, hi_eq, hnot] using heq) sliceVec]
    dsimp only [ρ₀]
    have hsum1 : (∑ u : unactWit → Bool, pureState (sliceVec u)) =
        ∑ u : unactWit → Bool, ((1 : ℝ) : ℂ) • pureState (sliceVec u) := by simp
    rw [hsum1, densityQuadForm_sum_real]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [densityQuadForm_pureState, one_mul]
  -- Evaluate LHS (`W'`, `gs'`, `ψ'`):
  have hW'_x : x.length + 6 * S ≤ W' := by dsimp [W']; omega
  have hlhs : rawVerifierAcceptProb W' (6 * S) hW'_x gs' x ψ' = densityQuadForm L₀ ρ₀ := by
    rw [rawVerifierAcceptProb, hcodes_W']
    let auxSim (idx : Fin m₀ → Bool) : Fin W' → Bool :=
      fun q ↦ if h : n + 3 * S ≤ q.val ∧ q.val < n + 3 * S + m₀ then
        idx ⟨q.val - (n + 3 * S), by omega⟩ else false
    have hdecomp_ψ' :
        embedState (blockEmb x.length hW'_x) (inputState W' x) ψ' =
          ∑ idx : Fin m₀ → Bool,
            embedState eSim (auxSim idx)
              (embedState e₀ (inputState W₀ x)
                (((Real.sqrt (w idx) : ℝ) : ℂ) • b idx)) := by
      dsimp only [ψ']
      rw [map_sum]
      refine sum_congr rfl fun idx _ ↦ ?_
      rw [map_smul, map_sum]
      conv_rhs => rw [← sum_smul_ket (b idx)]
      simp only [smul_sum, map_sum, map_smul, smul_smul, embedState_ket]
      refine sum_congr rfl fun z _ ↦
        congrArg ((((Real.sqrt (w idx) : ℝ) : ℂ) * (b idx).ofLp z) • ket ·) (funext fun q ↦ ?_)
      by_cases hq1 : q.val < n
      · have hlt_nm0 : q.val < n + m₀ := by omega
        have hsub : q = eSim ⟨q.val, by dsimp [W₀]; omega⟩ := by
          ext
          change q.val = eSimVal ⟨q.val, _⟩
          dsimp only [eSimVal]
          rw [dite_eq_left hlt_nm0]
        have hgl_r :=
          (congrArg (glue eSim (glue e₀ z (inputState W₀ x)) (auxSim idx)) hsub).trans
            (glue_apply_emb eSim _ _ ⟨q.val, by dsimp [W₀]; omega⟩)
        rw [hgl_r]
        rw [glue_of_not _ _ _ (fun r hr ↦ by
            have := congrArg Fin.val hr; simp [hx] at this; omega),
          glue_of_not _ _ _ (fun r hr ↦ by
            have := congrArg Fin.val hr; simp [e₀] at this; omega)]
        rfl
      · by_cases hq2 : q.val < n + m₀
        · have hsub1 : q = blockEmb x.length hW'_x ⟨q.val - n, by omega⟩ :=
            Fin.ext (by simp [hx]; omega)
          have hsub2 : q = eSim ⟨q.val, by dsimp [W₀]; omega⟩ := by
            ext
            change q.val = eSimVal ⟨q.val, _⟩
            dsimp only [eSimVal]
            rw [dite_eq_left hq2]
          have hsub3 : (⟨q.val, by dsimp [W₀]; omega⟩ : Fin W₀) = e₀ ⟨q.val - n, by omega⟩ :=
            Fin.ext (by simp [e₀]; omega)
          have hgl_l :=
            (congrArg (glue (blockEmb x.length hW'_x) (pair6S z idx) (inputState W' x)) hsub1).trans
              (glue_apply_emb (blockEmb x.length hW'_x) _ _ ⟨q.val - n, by omega⟩)
          have hgl_r1 :=
            (congrArg (glue eSim (glue e₀ z (inputState W₀ x)) (auxSim idx)) hsub2).trans
              (glue_apply_emb eSim _ _ ⟨q.val, by dsimp [W₀]; omega⟩)
          have hgl_r2 :=
            (congrArg (glue e₀ z (inputState W₀ x)) hsub3).trans
              (glue_apply_emb e₀ z _ ⟨q.val - n, by omega⟩)
          rw [hgl_l, hgl_r1, hgl_r2]
          dsimp [pair6S]
          rw [dite_eq_left (show q.val - n < m₀ by omega)]
        · by_cases hq3 : q.val < n + 6 * S
          · have hsub1 : q = blockEmb x.length hW'_x ⟨q.val - n, by omega⟩ :=
              Fin.ext (by simp [hx]; omega)
            have hgl_l :=
              (congrArg (glue (blockEmb x.length hW'_x) (pair6S z idx) (inputState W' x))
                hsub1).trans
                (glue_apply_emb (blockEmb x.length hW'_x) _ _ ⟨q.val - n, by omega⟩)
            rw [hgl_l,
              glue_of_not eSim _ _ (fun s hs ↦ by
                have hv : eSimVal s = q.val := congrArg Fin.val hs
                dsimp only [eSimVal] at hv
                split_ifs at hv <;> omega)]
            dsimp [pair6S, auxSim]
            rw [dite_eq_right (show ¬ (q.val - n < m₀) by omega)]
            by_cases hpur : 3 * S ≤ q.val - n ∧ q.val - n < 3 * S + m₀
            · rw [dite_eq_left hpur, dite_eq_left (by omega)]
              congr 1; ext; dsimp; omega
            · rw [dite_eq_right hpur, dite_eq_right (by omega)]
          · by_cases hq4 : q.val < n + 6 * S + k₀
            · have hsub2 : q = eSim ⟨n + m₀ + (q.val - (n + 6 * S)), by dsimp [W₀]; omega⟩ :=
                Fin.ext (by
                  change q.val = eSimVal ⟨n + m₀ + (q.val - (n + 6 * S)), _⟩
                  dsimp only [eSimVal]
                  rw [dite_eq_right (by omega)]
                  omega)
              have hgl_r :=
                (congrArg (glue eSim (glue e₀ z (inputState W₀ x)) (auxSim idx)) hsub2).trans
                  (glue_apply_emb eSim _ _ ⟨n + m₀ + (q.val - (n + 6 * S)), by dsimp [W₀]; omega⟩)
              rw [hgl_r]
              rw [glue_of_not _ _ _ (fun r hr ↦ by
                  have := congrArg Fin.val hr; simp [hx] at this; have := r.2; omega),
                glue_of_not e₀ _ _ (fun r hr ↦ by
                  have := congrArg Fin.val hr; simp [e₀] at this; have := r.2; omega)]
              simp [inputState, List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (show x.length ≤ q.val by omega),
                List.getElem?_eq_none (show x.length ≤ n + m₀ + (q.val - (n + 6 * S)) by omega)]
            · rw [glue_of_not _ _ _ (fun r hr ↦ by
                  have := congrArg Fin.val hr; simp [hx] at this; have := r.2; omega),
                glue_of_not eSim _ _ (fun s hs ↦ by
                  have hlt_s := s.2; dsimp [W₀] at hlt_s
                  have hv : eSimVal s = q.val := congrArg Fin.val hs
                  dsimp only [eSimVal] at hv
                  split_ifs at hv <;> omega)]
              simp [auxSim, show ¬ (n + 3 * S ≤ q.val ∧ q.val < n + 3 * S + m₀) by omega,
                inputState, List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (show x.length ≤ q.val by omega)]
    have heSim0 : eSim ⟨0, hW₀_pos⟩ = ⟨0, hW'_pos⟩ := by
      ext
      change eSimVal ⟨0, hW₀_pos⟩ = 0
      dsimp only [eSimVal]
      rw [dite_eq_left (by omega)]
    rw [hdecomp_ψ', measureProb_mapWires_sum_embedState hW₀_pos hW'_pos
      (Circuit.ofCodes W₀ gs₀) e₀ x eSim heSim0
      auxSim
      (fun {idx₁ idx₂ Y} ha1 ha2 ↦ by
        funext r
        let q : Fin W' := ⟨n + 3 * S + r.val, by dsimp [W']; omega⟩
        have hq_off : ∀ s : Fin W₀, eSim s ≠ q := by
          intro s hs; have hv : eSimVal s = n + 3 * S + r.val := congrArg Fin.val hs
          dsimp only [eSimVal] at hv
          split_ifs at hv <;> omega
        have heq := (ha1 q hq_off).symm.trans (ha2 q hq_off)
        simpa [auxSim, q, show n + 3 * S ≤ n + 3 * S + r.val ∧
          n + 3 * S + r.val < n + 3 * S + m₀ by omega] using heq)
      (fun idx ↦ ((Real.sqrt (w idx) : ℝ) : ℂ) • b idx)]
    rw [hρ₀_eq, densityQuadForm_sum_real]
    refine sum_congr rfl fun idx _ ↦ ?_
    rw [map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hw idx), densityQuadForm_pureState]
  rw [hlhs, hrhs]

-- Non-vacuity check: `{x | x.headD false = true}` belongs to `QuantumSIZE (fun _ ↦ 0)` and
-- `QuantumAdviceSIZE (fun _ ↦ 0)`.
example :
    ∃ L : Set (List Bool),
      L.Nonempty ∧ Lᶜ.Nonempty ∧
      L ∈ QuantumSIZE (fun _ ↦ 0) ∧
      L ∈ QuantumAdviceSIZE (fun _ ↦ 0) := by
  let L : Set (List Bool) := {x | x.headD false = true}
  have hQS : L ∈ QuantumSIZE (fun _ ↦ 0) := by
    refine ⟨fun n ↦ n + 1, fun _ ↦ [], fun n ↦ ⟨Nat.le_succ n, Nat.succ_pos n, by simp, by simp⟩,
      fun x ↦ ?_⟩
    have hp : Cslib.Quantum.acceptProb (x.length + 1) [] x =
        if x.headD false = true then 1 else 0 := by
      rw [Cslib.Quantum.acceptProb, Circuit.run, Circuit.ofCodes_nil, Circuit.eval_nil,
        measureProb_ket]
      refine if_congr ?_ rfl rfl
      rw [mem_accepting (Nat.succ_pos _)]
      rcases x with _ | ⟨b, xs⟩ <;> rfl
    rw [hp]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hx' : x.headD false = true := by simpa [L] using hx
      simp only [hx', ↓reduceIte]; norm_num
    · have hx' : ¬x.headD false = true := by simpa [L] using hx
      simp only [hx']; norm_num
  exact ⟨L, ⟨[true], rfl⟩, ⟨[false], by simp [L]⟩, hQS,
    QuantumSIZE_subset_QuantumAdviceSIZE _ hQS⟩

end PaperLib.Computability.Quantum
