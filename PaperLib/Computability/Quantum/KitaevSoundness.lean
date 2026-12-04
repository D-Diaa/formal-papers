module

public import PaperLib.Computability.Quantum.KitaevClock

import Mathlib.Algebra.Order.Chebyshev
import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Completeness and Cauchy–Schwarz Soundness for Kitaev's Unary-Clock Hamiltonian

This module proves exact completeness on the history state (`PaperLib.Quantum.historyState`) and
Cauchy–Schwarz soundness with `|0⟩` input-check projections for Kitaev's `(5, 4)`-local unary-clock
Hamiltonian (`PaperLib.Quantum.kitaevHamiltonian`) under standard Lean axioms.

## Main definitions

* `PaperLib.Quantum.validInputProj`: orthogonal projection onto the computational subspace where
  all qubits in `S_in` are `|0⟩`.

## Main results

* `PaperLib.Quantum.expectationValue_kitaevHamiltonian_historyState`: exact energy
  `(1 - C.acceptProbState hn ψ) / (C.gates.length + 1)` of `historyState C ψ`.
* `PaperLib.Quantum.kitaevHamiltonian_completeness`: if `1 - ε ≤ C.acceptProbState hn ψ`, then
  `historyState C ψ` has energy at most `ε / (C.gates.length + 1)`.
* `PaperLib.Quantum.kitaevHamiltonian_soundness_with_inputCheck`: if every unit state initialized
  to `|0⟩` on `S_in` is accepted with probability at most `ε` and each wire in `S_in` is
  checked before first use, every unit state `ξ` has energy at least
  `(1 - ε) / (32 * (C.numQubits + 1) * (C.gates.length + 1) ^ 2)`.

## References

* A. Yu. Kitaev, A. H. Shen, and M. N. Vyalyi, *Classical and Quantum Computation*, Graduate
  Studies in Mathematics 47, American Mathematical Society, 2002, ISBN 978-0-8218-3229-5.
* J. Kempe, A. Kitaev, and O. Regev, *The complexity of the local Hamiltonian problem*, SIAM
  Journal on Computing 35(5) (2006), 1070–1097, doi:10.1137/S0097539704445226.
-/

public section

open Cslib.Quantum
open PaperLib.QuantumInformation
open QuantumInformation (expectationValue expectationValue_apply expectationValue_add
  expectationValue_real_smul diagBasisOp diagBasisOp_apply bitFlip bitFlip_bitFlip)
open scoped InnerProductSpace

namespace PaperLib.Quantum

private lemma ket_sum_repr {k : ℕ} (v : Qubits k) :
    ∑ x : Fin k → Bool, v.ofLp x • ket x = v := sum_smul_ket v

private lemma inner_ket_ket {n : ℕ} (x y : Fin n → Bool) :
    ⟪ket x, ket y⟫_ℂ = if x = y then 1 else 0 := QuantumInformation.inner_ket_ket x y

private lemma diagBasisOp_ket {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    diagBasisOp f (ket x) = (f x : ℂ) • ket x := QuantumInformation.diagBasisOp_ket f x

private lemma linearMap_ext_ket {k : ℕ} {A B : Qubits k →ₗ[ℂ] Qubits k}
    (h : ∀ x : Fin k → Bool, A (ket x) = B (ket x)) : A = B := by
  ext ψ z
  conv_lhs => rw [← ket_sum_repr ψ]
  conv_rhs => rw [← ket_sum_repr ψ]
  simp only [map_sum, map_smul, h]

private lemma sum_ite_two_eq {α V : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid V]
    {a b : α} (hab : a ≠ b) (A B : V) :
    (∑ x : α, if x = a then A else if x = b then B else 0) = A + B := by
  have hs : ∀ x : α, (if x = a then A else if x = b then B else 0) =
      (if x = a then A else 0) + (if x = b then B else 0) := fun x ↦ by
    by_cases h1 : x = a <;> by_cases h2 : x = b <;> simp_all
  simp_rw [hs, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma adjoint_eq_self_of_isSymmetric {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {A : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) : A.adjoint = A :=
  LinearMap.isSelfAdjoint_iff'.mp ((LinearMap.isSymmetric_iff_isSelfAdjoint A).mp hA)

private def isUnaryClockBool {m : ℕ} (b : Fin m → Bool) : Bool :=
  (List.finRange m).all fun c ↦ if hc : c.val + 1 < m then b c || !b ⟨c.val + 1, hc⟩ else true

private lemma isUnaryClockBool_eq_true_iff {m : ℕ} (b : Fin m → Bool) :
    isUnaryClockBool b = true ↔ IsUnaryClock b := by
  simp only [isUnaryClockBool, List.all_eq_true, List.mem_finRange, true_implies, isUnaryClock_iff]
  refine ⟨fun h c hc h0 ↦ ?_, fun h c ↦ ?_⟩
  · have hc' := h ⟨c, Nat.lt_of_succ_lt hc⟩
    simp only [hc, ↓reduceDIte, h0, Bool.false_or, Bool.not_eq_true'] at hc'
    exact hc'
  · split_ifs with hc
    · cases hbc : b c
      · simp [h c.val hc hbc]
      · rfl
    · rfl

private noncomputable def H_propOp (C : TwoLocalCircuit) :
    Qubits (C.numQubits + C.gates.length) →ₗ[ℂ]
      Qubits (C.numQubits + C.gates.length) :=
  ∑ t : Fin C.gates.length, propTermOp C t

private noncomputable def H_clockOp (n m : ℕ) : Qubits (n + m) →ₗ[ℂ] Qubits (n + m) :=
  ∑ t : Fin m, if ht : t.val + 1 < m then tensorOp LinearMap.id (badClockProj m t.val ht) else 0

private noncomputable def H_inOp (C : TwoLocalCircuit) :
    Qubits (C.numQubits + C.gates.length) →ₗ[ℂ]
      Qubits (C.numQubits + C.gates.length) :=
  ∑ t : Fin C.gates.length, inputCheckOp C t

private lemma kitaevHamiltonian_op_eq (C : TwoLocalCircuit) (hn : 0 < C.numQubits) :
    (kitaevHamiltonian C hn).op =
      ((1 / 2 : ℝ) : ℂ) • (H_propOp C + H_clockOp C.numQubits C.gates.length + H_inOp C) +
        outTermOp C.numQubits hn C.gates.length :=
  kitaevHamiltonian_op_eq_sum C hn

private noncomputable def clockSlice {n m : ℕ} (ξ : Qubits (n + m)) (t : Fin (m + 1)) :
    Qubits n :=
  WithLp.toLp 2 fun x ↦ ξ.ofLp (appendBits x (unaryClock m t))

private noncomputable def validClockPart {n m : ℕ} (ξ : Qubits (n + m)) : Qubits (n + m) :=
  ∑ t : Fin (m + 1), tensorState (clockSlice ξ t) (ket (unaryClock m t))

private lemma validClockPart_apply {n m : ℕ} (ξ : Qubits (n + m)) (z : Fin (n + m) → Bool) :
    (validClockPart ξ).ofLp z = if isUnaryClockBool (splitRight z) then ξ.ofLp z else 0 := by
  rw [validClockPart, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [tensorState_apply, ket_apply, mul_ite, mul_one, mul_zero]
  by_cases hvalid : IsUnaryClock (splitRight z)
  · obtain ⟨t₀, ht₀⟩ := (isUnaryClock_iff_exists_unaryClock (splitRight z)).mp hvalid
    have hb : isUnaryClockBool (splitRight z) = true := (isUnaryClockBool_eq_true_iff _).mpr hvalid
    have huniq : ∀ t : Fin (m + 1), splitRight z = unaryClock m t ↔ t = t₀ := fun t ↦ by
      rw [ht₀, unaryClock_inj, eq_comm]
    simp_rw [huniq]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hb]
    change ξ.ofLp (appendBits (splitLeft z) (unaryClock m t₀)) = ξ.ofLp z
    rw [← ht₀, appendBits_splitLeft_splitRight]
  · have hb : isUnaryClockBool (splitRight z) = false :=
      Bool.eq_false_iff.mpr fun h ↦ hvalid ((isUnaryClockBool_eq_true_iff _).mp h)
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact Finset.sum_eq_zero fun t _ ↦ by
      simp [show splitRight z ≠ unaryClock m t from
        fun h ↦ hvalid ((isUnaryClock_iff_exists_unaryClock _).mpr ⟨t, h⟩)]

private lemma norm_sq_eq_valid_add_bad {n m : ℕ} (ξ : Qubits (n + m)) :
    ‖ξ‖ ^ 2 = ‖validClockPart ξ‖ ^ 2 + ‖ξ - validClockPart ξ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, validClockPart_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs <;> simp

private lemma inner_validClockPart_badClockPart_diag {n m : ℕ}
    (f : (Fin (n + m) → Bool) → ℝ) (ξ : Qubits (n + m)) :
    ⟪validClockPart ξ, diagBasisOp f (ξ - validClockPart ξ)⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  simp only [RCLike.inner_apply, diagBasisOp_apply, PiLp.sub_apply, validClockPart_apply]
  split_ifs <;> simp

private lemma badClockTensor_eq_diag (n m c : ℕ) (hc : c + 1 < m) :
    tensorOp (LinearMap.id : Qubits n →ₗ[ℂ] Qubits n) (badClockProj m c hc) =
      diagBasisOp fun z : Fin (n + m) → Bool ↦
        if splitRight z ⟨c, Nat.lt_of_succ_lt hc⟩ = false ∧
           splitRight z ⟨c + 1, hc⟩ = true then 1 else 0 := by
  refine linearMap_ext_ket fun z ↦ ?_
  conv_lhs => rw [← appendBits_splitLeft_splitRight z, ← tensorState_ket, tensorOp_tensorState,
    LinearMap.id_apply, badClockProj_ket]
  rw [diagBasisOp_ket]
  split_ifs with h
  · simp [tensorState_ket]
  · simp [tensorState_zero_right]

private lemma inputCheckOp_eq_diag (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    ∃ f : (Fin (C.numQubits + C.gates.length) → Bool) → ℝ,
      inputCheckOp C t = diagBasisOp f := by
  cases hcz : (C.gates.get t).checkZero with
  | none =>
    rw [inputCheckOp_of_none hcz]
    exact ⟨fun _ ↦ 0, linearMap_ext_ket fun z ↦ by rw [diagBasisOp_ket]; simp⟩
  | some q =>
    rw [inputCheckOp_of_some hcz]
    refine ⟨fun z ↦ (if splitLeft z q then 1 else 0) *
        (if clockMaskBool C.gates.length t (splitRight z) && (splitRight z t == false) then 1
         else 0), linearMap_ext_ket fun z ↦ ?_⟩
    conv_lhs => rw [← appendBits_splitLeft_splitRight z, ← tensorState_ket, tensorOp_tensorState,
      oneBitProj_ket, clockDiagMask_ket]
    rw [diagBasisOp_ket]
    by_cases h1 : splitLeft z q = true <;>
      by_cases h2 : (clockMaskBool C.gates.length t (splitRight z) &&
        (splitRight z t == false)) = true
    · simp only [h1, h2, ↓reduceIte, mul_one, Complex.ofReal_one, one_smul, tensorState_ket,
        appendBits_splitLeft_splitRight]
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, mul_zero, Complex.ofReal_zero, zero_smul,
        tensorState_zero_right]
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, zero_mul, Complex.ofReal_zero, zero_smul,
        tensorState_zero_left]
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, zero_mul, Complex.ofReal_zero, zero_smul,
        tensorState_zero_left]

private lemma expectationValue_H_clockOp_valid {n m : ℕ} (ξ : Qubits (n + m)) :
    H_clockOp n m (validClockPart ξ) = 0 := by
  rw [H_clockOp, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  split_ifs with hc
  · rw [validClockPart, map_sum]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [tensorOp_tensorState, LinearMap.id_apply, badClockProj_unaryClock, tensorState_zero_right]
  · rfl

private lemma expectationValue_H_clockOp_bad {n m : ℕ} (ξ : Qubits (n + m)) :
    ‖ξ - validClockPart ξ‖ ^ 2 ≤ expectationValue (H_clockOp n m) (ξ - validClockPart ξ) := by
  classical
  let w := ξ - validClockPart ξ
  have hw : ∀ z, w.ofLp z ≠ 0 → ¬ IsUnaryClock (splitRight z) := fun z hz hval ↦ by
    apply hz
    change ξ.ofLp z - (validClockPart ξ).ofLp z = 0
    rw [validClockPart_apply, (isUnaryClockBool_eq_true_iff _).mpr hval]
    simp
  let badSet : (Fin (n + m) → Bool) → Finset (Fin m) := fun z ↦
    Finset.univ.filter fun c : Fin m ↦ ∃ hc : c.val + 1 < m,
      splitRight z ⟨c.val, Nat.lt_of_succ_lt hc⟩ = false ∧ splitRight z ⟨c.val + 1, hc⟩ = true
  have hsum : expectationValue (H_clockOp n m) w =
      ∑ z : Fin (n + m) → Bool, ((badSet z).card : ℝ) * ‖w.ofLp z‖ ^ 2 := by
    rw [H_clockOp, expectationValue_apply, LinearMap.sum_apply, inner_sum, Complex.re_sum]
    have hterm : ∀ c : Fin m, (⟪w, (if hc : c.val + 1 < m then
        tensorOp LinearMap.id (badClockProj m c.val hc) else 0) w⟫_ℂ).re =
        ∑ z : Fin (n + m) → Bool, (if hc : c.val + 1 < m then
          if splitRight z ⟨c.val, Nat.lt_of_succ_lt hc⟩ = false ∧
             splitRight z ⟨c.val + 1, hc⟩ = true then 1 else 0 else (0 : ℝ)) * ‖w.ofLp z‖ ^ 2 :=
      fun c ↦ by
        split_ifs with hc
        · rw [badClockTensor_eq_diag, PiLp.inner_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [diagBasisOp_apply, RCLike.inner_apply, mul_assoc, Complex.mul_conj,
            ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq, mul_comm]
        · simp
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp_all
  rw [hsum, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hz : w.ofLp z = 0
  · change _ ≤ _ * ‖w.ofLp z‖ ^ 2
    rw [hz]
    simp
  · have hbad := hw z hz
    rw [isUnaryClock_iff] at hbad
    push Not at hbad
    obtain ⟨c, hc, h0, h1⟩ := hbad
    have h1' : splitRight z ⟨c + 1, hc⟩ = true := by
      cases hb : splitRight z ⟨c + 1, hc⟩
      · exact absurd hb h1
      · rfl
    have hcard_ge : (1 : ℝ) ≤ ((badSet z).card : ℝ) :=
      Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨(⟨c, Nat.lt_of_succ_lt hc⟩ : Fin m),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hc, h0, h1'⟩⟩⟩)
    calc ‖w.ofLp z‖ ^ 2 = 1 * ‖w.ofLp z‖ ^ 2 := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard_ge (sq_nonneg _)

private lemma inner_validClockPart_propTermOp_bad {C : TwoLocalCircuit} (t : Fin C.gates.length)
    (ξ : Qubits (C.numQubits + C.gates.length)) :
    ⟪validClockPart ξ, propTermOp C t (ξ - validClockPart ξ)⟫_ℂ = 0 := by
  let w := ξ - validClockPart ξ
  have hw_bad : ∀ z, w.ofLp z ≠ 0 → ¬ IsUnaryClock (splitRight z) := fun z hz hval ↦ by
    apply hz
    change ξ.ofLp z - (validClockPart ξ).ofLp z = 0
    rw [validClockPart_apply, (isUnaryClockBool_eq_true_iff _).mpr hval]
    simp
  have horth_b : ∀ (u : Qubits C.numQubits) (b' : Fin C.gates.length → Bool),
      ¬ IsUnaryClock b' → ⟪validClockPart ξ, tensorState u (ket b')⟫_ℂ = 0 := fun u b' hb' ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [validClockPart_apply]
    split_ifs with hy
    · simp only [tensorState_apply, ket_apply]
      have hy' := (isUnaryClockBool_eq_true_iff _).mp hy
      simp [show splitRight y ≠ b' from fun h ↦ hb' (h ▸ hy')]
    · simp
  change ⟪validClockPart ξ, propTermOp C t w⟫_ℂ = 0
  rw [← ket_sum_repr w, map_sum, inner_sum]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [map_smul, inner_smul_right]
  by_cases hzw : w.ofLp z = 0
  · rw [hzw, zero_mul]
  · have hbad := hw_bad z hzw
    have hzero : ⟪validClockPart ξ, propTermOp C t (ket z)⟫_ℂ = 0 := by
      rw [← appendBits_splitLeft_splitRight z, ← tensorState_ket, propTermOp_tensorState_ket]
      by_cases hm : clockMaskBool C.gates.length t (splitRight z) = true
      · have hflip : ¬ IsUnaryClock (bitFlip t (splitRight z)) := fun hval ↦ by
          obtain ⟨s, hs⟩ := (isUnaryClock_iff_exists_unaryClock _).mp hval
          have hbs : splitRight z = bitFlip t (unaryClock C.gates.length s) := by
            rw [← hs, bitFlip_bitFlip]
          have hms : clockMaskBool C.gates.length t (unaryClock C.gates.length s) = true := by
            rw [← hs, clockMaskBool_bitFlip]
            exact hm
          rcases (clockMaskBool_unaryClock_iff C.gates.length t s).mp hms with rfl | rfl
          · exact hbad (hbs ▸ bitFlip_unaryClock_castSucc t ▸ isUnaryClock_unaryClock _ _)
          · exact hbad (hbs ▸ bitFlip_unaryClock_succ t ▸ isUnaryClock_unaryClock _ _)
        simp only [hm, ↓reduceIte, inner_smul_right, inner_sub_right, horth_b _ _ hbad,
          horth_b _ _ hflip, sub_zero, mul_zero]
      · simp [hm]
    rw [hzero, mul_zero]

private lemma propTermOp_on_unaryClock (C : TwoLocalCircuit) (t : Fin C.gates.length)
    (u : Fin (C.gates.length + 1) → Qubits C.numQubits) (s : Fin (C.gates.length + 1)) :
    propTermOp C t (tensorState (u s) (ket (unaryClock C.gates.length s))) =
      if s = t.castSucc then ((1 / 2 : ℝ) : ℂ) •
        (tensorState (u t.castSucc) (ket (unaryClock C.gates.length t.castSucc)) -
          tensorState (C.gateOp t (u t.castSucc)) (ket (unaryClock C.gates.length t.succ)))
      else if s = t.succ then ((1 / 2 : ℝ) : ℂ) •
        (tensorState (u t.succ) (ket (unaryClock C.gates.length t.succ)) -
          tensorState ((C.gateOp t).adjoint (u t.succ))
            (ket (unaryClock C.gates.length t.castSucc)))
      else 0 := by
  have hne : t.castSucc ≠ t.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
  rw [propTermOp_tensorState_ket]
  by_cases hs : clockMaskBool C.gates.length t (unaryClock C.gates.length s) = true
  · rcases (clockMaskBool_unaryClock_iff C.gates.length t s).mp hs with rfl | rfl
    · simp [hs, bitFlip_unaryClock_castSucc]
    · simp [hs, hne.symm, bitFlip_unaryClock_succ]
  · simp [hs,
      show s ≠ t.castSucc from fun h ↦ hs ((clockMaskBool_unaryClock_iff _ t s).mpr (.inl h)),
      show s ≠ t.succ from fun h ↦ hs ((clockMaskBool_unaryClock_iff _ t s).mpr (.inr h))]

private lemma expectationValue_propTermOp_valid (C : TwoLocalCircuit) (t : Fin C.gates.length)
    (ξ : Qubits (C.numQubits + C.gates.length)) :
    let v : Fin (C.gates.length + 1) → Qubits C.numQubits :=
      fun s ↦ (circuitPrefixOp C s).adjoint (clockSlice ξ s)
    expectationValue (propTermOp C t) (validClockPart ξ) =
      (1 / 2 : ℝ) * ‖v t.succ - v t.castSucc‖ ^ 2 := by
  intro v
  have hU : IsUnitaryOp (C.gateOp t) := C.isUnitaryOp_gateOp t
  have hP0 := isUnitaryOp_circuitPrefixOp C t.castSucc
  have hP1 := isUnitaryOp_circuitPrefixOp C t.succ
  have hsl0 : clockSlice ξ t.castSucc = circuitPrefixOp C t.castSucc (v t.castSucc) := by
    change _ = (circuitPrefixOp C t.castSucc ∘ₗ (circuitPrefixOp C t.castSucc).adjoint) _
    rw [hP0.self_comp_adjoint, LinearMap.id_apply]
  have hsl1 : clockSlice ξ t.succ = circuitPrefixOp C t.succ (v t.succ) := by
    change _ = (circuitPrefixOp C t.succ ∘ₗ (circuitPrefixOp C t.succ).adjoint) _
    rw [hP1.self_comp_adjoint, LinearMap.id_apply]
  have hUsl0 : C.gateOp t (clockSlice ξ t.castSucc) = circuitPrefixOp C t.succ (v t.castSucc) := by
    rw [hsl0, circuitPrefixOp_succ, LinearMap.comp_apply]
  have hUasl1 : (C.gateOp t).adjoint (clockSlice ξ t.succ) =
      circuitPrefixOp C t.castSucc (v t.succ) := by
    rw [hsl1, circuitPrefixOp_succ, LinearMap.comp_apply, ← LinearMap.comp_apply,
      hU.adjoint_comp_self, LinearMap.id_apply]
  have happly : propTermOp C t (validClockPart ξ) =
      ((1 / 2 : ℝ) : ℂ) •
        (tensorState (circuitPrefixOp C t.castSucc (v t.castSucc - v t.succ))
          (ket (unaryClock C.gates.length t.castSucc)) +
         tensorState (circuitPrefixOp C t.succ (v t.succ - v t.castSucc))
          (ket (unaryClock C.gates.length t.succ))) := by
    rw [validClockPart, map_sum]
    simp_rw [propTermOp_on_unaryClock C t (clockSlice ξ)]
    rw [sum_ite_two_eq (Fin.ne_of_lt Fin.castSucc_lt_succ), hUsl0, hUasl1, hsl0, hsl1, ← smul_add]
    congr 1
    ext z
    simp only [PiLp.add_apply, PiLp.sub_apply, tensorState_apply, map_sub]
    ring
  have hinner_slice : ∀ (w : Qubits C.numQubits) (s₀ : Fin (C.gates.length + 1)),
      ∑ s : Fin (C.gates.length + 1),
        ⟪tensorState (clockSlice ξ s) (ket (unaryClock C.gates.length s)),
          tensorState w (ket (unaryClock C.gates.length s₀))⟫_ℂ = ⟪clockSlice ξ s₀, w⟫_ℂ :=
    fun w s₀ ↦ by
      have ht : ∀ s : Fin (C.gates.length + 1),
          ⟪tensorState (clockSlice ξ s) (ket (unaryClock C.gates.length s)),
            tensorState w (ket (unaryClock C.gates.length s₀))⟫_ℂ =
          if s = s₀ then ⟪clockSlice ξ s₀, w⟫_ℂ else 0 := fun s ↦ by
        rw [inner_tensorState, inner_ket_ket]
        by_cases h : s = s₀ <;> simp [h]
      simp_rw [ht]
      rw [Finset.sum_ite_eq']
      simp
  rw [expectationValue_apply, happly, inner_smul_right, validClockPart, sum_inner]
  simp_rw [inner_add_right]
  rw [Finset.sum_add_distrib, hinner_slice _ t.castSucc, hinner_slice _ t.succ,
    hsl0, hsl1, hP0, hP1]
  have hnorm_coe : ((‖v t.succ - v t.castSucc‖ ^ 2 : ℝ) : ℂ) =
      ⟪v t.succ - v t.castSucc, v t.succ - v t.castSucc⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hsq : ⟪v t.castSucc, v t.castSucc - v t.succ⟫_ℂ + ⟪v t.succ, v t.succ - v t.castSucc⟫_ℂ =
      ((‖v t.succ - v t.castSucc‖ ^ 2 : ℝ) : ℂ) := by
    rw [hnorm_coe, inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right]
    ring
  rw [hsq, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma expectationValue_inputCheckOp_valid (C : TwoLocalCircuit) (t : Fin C.gates.length)
    (q : Fin C.numQubits) (hq : (C.gates.get t).checkZero = some q)
    (ξ : Qubits (C.numQubits + C.gates.length)) :
    expectationValue (inputCheckOp C t) (validClockPart ξ) =
      ‖oneBitProj q (clockSlice ξ t.castSucc)‖ ^ 2 := by
  have hmask : ∀ s : Fin (C.gates.length + 1),
      (clockMaskBool C.gates.length t (unaryClock C.gates.length s) &&
        (unaryClock C.gates.length s t == false)) = decide (s = t.castSucc) := fun s ↦ by
    by_cases hm : clockMaskBool C.gates.length t (unaryClock C.gates.length s) = true
    · rcases (clockMaskBool_unaryClock_iff C.gates.length t s).mp hm with rfl | rfl
      · simp [hm]
      · have hne : t.succ ≠ t.castSucc := (Fin.ne_of_lt Fin.castSucc_lt_succ).symm
        simp [hm, hne]
    · have hne : s ≠ t.castSucc :=
        fun h ↦ hm ((clockMaskBool_unaryClock_iff _ t s).mpr (.inl h))
      simp [hm, hne]
  have happ : inputCheckOp C t (validClockPart ξ) =
      tensorState (oneBitProj q (clockSlice ξ t.castSucc))
        (ket (unaryClock C.gates.length t.castSucc)) := by
    rw [inputCheckOp_of_some hq, validClockPart, map_sum]
    have hterm : ∀ s : Fin (C.gates.length + 1),
        tensorOp (oneBitProj q) (clockDiagMask C.gates.length t false)
          (tensorState (clockSlice ξ s) (ket (unaryClock C.gates.length s))) =
        if s = t.castSucc then
          tensorState (oneBitProj q (clockSlice ξ t.castSucc))
            (ket (unaryClock C.gates.length t.castSucc))
        else 0 := fun s ↦ by
      rw [tensorOp_tensorState, clockDiagMask_ket, hmask s]
      by_cases hs : s = t.castSucc
      · subst hs
        simp
      · simp [hs]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp
  rw [expectationValue_apply, happ, validClockPart, sum_inner]
  have hterm2 : ∀ s : Fin (C.gates.length + 1),
      ⟪tensorState (clockSlice ξ s) (ket (unaryClock C.gates.length s)),
        tensorState (oneBitProj q (clockSlice ξ t.castSucc))
          (ket (unaryClock C.gates.length t.castSucc))⟫_ℂ =
      if s = t.castSucc then
        ⟪clockSlice ξ t.castSucc, oneBitProj q (clockSlice ξ t.castSucc)⟫_ℂ
      else 0 := fun s ↦ by
    rw [inner_tensorState, inner_ket_ket]
    by_cases hs : s = t.castSucc <;> simp [hs]
  simp_rw [hterm2]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hid : ⟪clockSlice ξ t.castSucc, oneBitProj q (clockSlice ξ t.castSucc)⟫_ℂ =
      ((‖oneBitProj q (clockSlice ξ t.castSucc)‖ ^ 2 : ℝ) : ℂ) := by
    calc ⟪clockSlice ξ t.castSucc, oneBitProj q (clockSlice ξ t.castSucc)⟫_ℂ
        = ⟪clockSlice ξ t.castSucc, (oneBitProj q ∘ₗ oneBitProj q) (clockSlice ξ t.castSucc)⟫_ℂ :=
          by rw [oneBitProj_comp_self]
      _ = ⟪oneBitProj q (clockSlice ξ t.castSucc), oneBitProj q (clockSlice ξ t.castSucc)⟫_ℂ :=
          (isSymmetric_oneBitProj q _ _).symm
      _ = ((‖oneBitProj q (clockSlice ξ t.castSucc)‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hid, Complex.ofReal_re]

private lemma expectationValue_outTermOp_valid (C : TwoLocalCircuit) (hn : 0 < C.numQubits)
    (ξ : Qubits (C.numQubits + C.gates.length)) :
    expectationValue (outTermOp C.numQubits hn C.gates.length) (validClockPart ξ) =
      ‖rejectProj C.numQubits hn (clockSlice ξ (Fin.last C.gates.length))‖ ^ 2 := by
  let m := C.gates.length
  let n := C.numQubits
  have hout : outTermOp n hn m (validClockPart ξ) =
      tensorState (rejectProj n hn (clockSlice ξ (Fin.last m)))
        (ket (unaryClock m (Fin.last m))) := by
    rw [validClockPart, map_sum]
    have hterm : ∀ t : Fin (m + 1), outTermOp n hn m
          (tensorState (clockSlice ξ t) (ket (unaryClock m t))) =
        if t = Fin.last m then tensorState (rejectProj n hn (clockSlice ξ (Fin.last m)))
          (ket (unaryClock m (Fin.last m))) else 0 := fun t ↦ by
      rw [outTermOp_tensorState, outClockProj_unaryClock]
      split_ifs with ht
      · subst ht
        rfl
      · exact tensorState_zero_right _
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp
  have hterm : ∀ s : Fin (m + 1), ⟪tensorState (clockSlice ξ s) (ket (unaryClock m s)),
      tensorState (rejectProj n hn (clockSlice ξ (Fin.last m)))
        (ket (unaryClock m (Fin.last m)))⟫_ℂ =
      if s = Fin.last m then
        ⟪clockSlice ξ (Fin.last m), rejectProj n hn (clockSlice ξ (Fin.last m))⟫_ℂ
      else 0 := fun s ↦ by
    rw [inner_tensorState, inner_ket_ket]
    simp only [unaryClock_inj]
    by_cases h : s = Fin.last m <;> simp [h]
  rw [expectationValue_apply, hout, validClockPart, sum_inner]
  have hsum : (∑ s : Fin (m + 1), ⟪tensorState (clockSlice ξ s) (ket (unaryClock m s)),
      tensorState (rejectProj n hn (clockSlice ξ (Fin.last m)))
        (ket (unaryClock m (Fin.last m)))⟫_ℂ) =
      ⟪clockSlice ξ (Fin.last m), rejectProj n hn (clockSlice ξ (Fin.last m))⟫_ℂ := by
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [show (∑ s : Fin (C.gates.length + 1),
      ⟪tensorState (clockSlice ξ s) (ket (unaryClock C.gates.length s)),
        tensorState (rejectProj n hn (clockSlice ξ (Fin.last m)))
          (ket (unaryClock m (Fin.last m)))⟫_ℂ) =
      ⟪clockSlice ξ (Fin.last m), rejectProj n hn (clockSlice ξ (Fin.last m))⟫_ℂ from hsum]
  have hid : ⟪clockSlice ξ (Fin.last m), rejectProj n hn (clockSlice ξ (Fin.last m))⟫_ℂ =
      ((‖rejectProj n hn (clockSlice ξ (Fin.last m))‖ ^ 2 : ℝ) : ℂ) := by
    calc ⟪clockSlice ξ (Fin.last m), rejectProj n hn (clockSlice ξ (Fin.last m))⟫_ℂ
        = ⟪clockSlice ξ (Fin.last m), (rejectProj n hn ∘ₗ rejectProj n hn)
            (clockSlice ξ (Fin.last m))⟫_ℂ := by rw [rejectProj_comp_self]
      _ = ⟪rejectProj n hn (clockSlice ξ (Fin.last m)),
            rejectProj n hn (clockSlice ξ (Fin.last m))⟫_ℂ :=
          (isSymmetric_rejectProj n hn _ _).symm
      _ = ((‖rejectProj n hn (clockSlice ξ (Fin.last m))‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hid, Complex.ofReal_re]

/-- Exact expectation value of `kitaevHamiltonian C hn` in `historyState C ψ` when `ψ` satisfies
all active `checkZero` constraints. -/
theorem expectationValue_kitaevHamiltonian_historyState (C : TwoLocalCircuit)
    (hn : 0 < C.numQubits) {ψ : Qubits C.numQubits} (hψ : ‖ψ‖ = 1)
    (hin : ∀ t : Fin C.gates.length, ∀ q ∈ (C.gates.get t).checkZero,
      oneBitProj q (circuitPrefixOp C t.castSucc ψ) = 0) :
    expectationValue (kitaevHamiltonian C hn).op (historyState C ψ) =
      (1 - C.acceptProbState hn ψ) / ((C.gates.length : ℝ) + 1) := by
  let c : ℝ := 1 / √((C.gates.length : ℝ) + 1)
  have hvalid : validClockPart (historyState C ψ) = historyState C ψ := by
    ext z
    rw [validClockPart_apply]
    by_cases hz : IsUnaryClock (splitRight z)
    · simp [(isUnaryClockBool_eq_true_iff _).mpr hz]
    · have hbf : isUnaryClockBool (splitRight z) = false :=
        Bool.eq_false_iff.mpr fun h ↦ hz ((isUnaryClockBool_eq_true_iff _).mp h)
      rw [historyState_eq_smul_sum]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, PiLp.smul_apply,
        WithLp.ofLp_sum, Finset.sum_apply]
      rw [Finset.sum_eq_zero, smul_zero]
      intro t _
      rw [tensorState_apply, ket_apply]
      simp [show splitRight z ≠ unaryClock C.gates.length t from
        fun htz ↦ hz ((isUnaryClock_iff_exists_unaryClock _).mpr ⟨t, htz⟩)]
  have hslice : ∀ t : Fin (C.gates.length + 1),
      clockSlice (historyState C ψ) t = (c : ℂ) • circuitPrefixOp C t ψ := fun t ↦ by
    ext x
    rw [clockSlice, historyState_eq_smul_sum, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, tensorState_apply, ket_apply, splitLeft_appendBits,
      splitRight_appendBits, unaryClock_inj, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [c]
  have hclk0 : expectationValue (H_clockOp C.numQubits C.gates.length)
      (validClockPart (historyState C ψ)) = 0 := by
    rw [expectationValue_apply, expectationValue_H_clockOp_valid, inner_zero_right,
      Complex.zero_re]
  have hprop0 : expectationValue (H_propOp C) (validClockPart (historyState C ψ)) = 0 := by
    rw [H_propOp, expectationValue_apply, LinearMap.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [← expectationValue_apply, expectationValue_propTermOp_valid]
    have hv : ∀ s : Fin (C.gates.length + 1),
        (circuitPrefixOp C s).adjoint (clockSlice (historyState C ψ) s) = (c : ℂ) • ψ := fun s ↦ by
      rw [hslice s, map_smul, ← LinearMap.comp_apply,
        (isUnitaryOp_circuitPrefixOp C s).adjoint_comp_self, LinearMap.id_apply]
    dsimp only
    rw [hv t.succ, hv t.castSucc, sub_self, norm_zero, sq, mul_zero, mul_zero]
  have hin0 : expectationValue (H_inOp C) (validClockPart (historyState C ψ)) = 0 := by
    rw [H_inOp, expectationValue_apply, LinearMap.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [← expectationValue_apply]
    cases hcz : (C.gates.get t).checkZero with
    | none =>
      rw [inputCheckOp_of_none hcz]
      simp
    | some q =>
      rw [expectationValue_inputCheckOp_valid C t q hcz, hslice t.castSucc, map_smul,
        hin t q (Option.mem_def.mpr hcz), smul_zero, norm_zero, sq, mul_zero]
  rw [kitaevHamiltonian_op_eq, expectationValue_add, expectationValue_real_smul,
    expectationValue_add, expectationValue_add, ← hvalid, hprop0, hclk0, hin0,
    add_zero, add_zero, mul_zero, zero_add, expectationValue_outTermOp_valid,
    hslice (Fin.last C.gates.length), circuitPrefixOp_last, map_smul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  have hpyth := norm_sq_rejectProj_add_acceptProj hn (C.evalOp ψ)
  rw [C.isUnitaryOp_evalOp.norm_map, hψ, one_pow] at hpyth
  have hrej : ‖rejectProj C.numQubits hn (C.evalOp ψ)‖ ^ 2 = 1 - C.acceptProbState hn ψ := by
    rw [C.acceptProbState_eq_norm_sq]
    linarith
  have hpos : (0 : ℝ) < (C.gates.length : ℝ) + 1 := by positivity
  rw [hrej]
  change (1 / √((C.gates.length : ℝ) + 1)) ^ 2 * _ = _
  rw [one_div, inv_pow, Real.sq_sqrt hpos.le, div_eq_inv_mul]

/-- **Kitaev Completeness**: if `ψ` is a unit vector satisfying all active `checkZero` constraints
and accepted by `C` with probability at least `1 - ε`, then `historyState C ψ` has energy at most
`ε / (C.gates.length + 1)`. -/
theorem kitaevHamiltonian_completeness (C : TwoLocalCircuit) (hn : 0 < C.numQubits)
    {ψ : Qubits C.numQubits} (hψ : ‖ψ‖ = 1)
    (hin : ∀ t : Fin C.gates.length, ∀ q ∈ (C.gates.get t).checkZero,
      oneBitProj q (circuitPrefixOp C t.castSucc ψ) = 0)
    {ε : ℝ} (hacc : 1 - ε ≤ C.acceptProbState hn ψ) :
    expectationValue (kitaevHamiltonian C hn).op (historyState C ψ) ≤
      ε / ((C.gates.length : ℝ) + 1) := by
  rw [expectationValue_kitaevHamiltonian_historyState C hn hψ hin]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma telescoping_norm_diff_le {H : Type*} [NormedAddCommGroup H] {m : ℕ}
    (v : Fin (m + 1) → H) (i₀ j₀ : Fin (m + 1)) :
    ‖v i₀ - v j₀‖ ≤ ∑ t : Fin m, ‖v t.succ - v t.castSucc‖ := by
  have hstep : ∀ i j : Fin (m + 1), i ≤ j → ‖v i - v j‖ ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t.val < j.val), ‖v t.succ - v t.castSucc‖ := by
    intro i j hij
    induction j using Fin.induction with
    | zero =>
      obtain rfl := Fin.le_zero_iff.mp hij
      rw [sub_self, norm_zero]
      exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    | succ j ih =>
      by_cases hlast_eq : i = j.succ
      · subst hlast_eq
        rw [sub_self, norm_zero]
        exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      · have hij' : i ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (by
          have _h1 := Fin.le_iff_val_le_val.mp hij
          have h2 : i.val ≠ j.val + 1 := fun h ↦ hlast_eq (Fin.ext h)
          have h3 : j.succ.val = j.val + 1 := Fin.val_succ j
          have h4 : j.castSucc.val = j.val := Fin.val_castSucc j
          omega)
        have htri : ‖v i - v j.succ‖ ≤ ‖v i - v j.castSucc‖ + ‖v j.succ - v j.castSucc‖ := by
          calc ‖v i - v j.succ‖ = ‖(v i - v j.castSucc) - (v j.succ - v j.castSucc)‖ := by
                congr 1; abel_nf
            _ ≤ ‖v i - v j.castSucc‖ + ‖v j.succ - v j.castSucc‖ := norm_sub_le _ _
        have hfilt : (Finset.univ.filter fun t : Fin m ↦ t.val < j.succ.val) =
            insert j (Finset.univ.filter fun t : Fin m ↦ t.val < j.castSucc.val) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_insert (by simp [Fin.val_castSucc]), add_comm]
        exact htri.trans (add_le_add (ih hij') le_rfl)
  rcases le_total i₀ j₀ with hij | hji
  · exact (hstep i₀ j₀ hij).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _)
  · rw [norm_sub_rev]
    exact (hstep j₀ i₀ hji).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _)

/-- Projection onto the subspace of `Qubits n` where all wires in `S_in` are `false` (`|0⟩`). -/
def validInputProj {n : ℕ} (S_in : Finset (Fin n)) : Qubits n →ₗ[ℂ] Qubits n :=
  diagBasisOp fun x ↦ if ∀ q ∈ S_in, x q = false then 1 else 0

/-- Coordinatewise action of `validInputProj S_in`. -/
theorem validInputProj_apply {n : ℕ} (S_in : Finset (Fin n)) (ψ : Qubits n)
    (x : Fin n → Bool) :
    (validInputProj S_in ψ).ofLp x =
      (if ∀ q ∈ S_in, x q = false then (1 : ℂ) else 0) * ψ.ofLp x := by
  unfold validInputProj
  rw [diagBasisOp_apply]
  split_ifs <;> simp

/-- Action of `validInputProj S_in` on a computational basis ket `|x⟩`. -/
theorem validInputProj_ket {n : ℕ} (S_in : Finset (Fin n)) (x : Fin n → Bool) :
    validInputProj S_in (ket x) =
      if ∀ q ∈ S_in, x q = false then ket x else 0 := by
  rw [validInputProj, diagBasisOp_ket]
  split_ifs <;> simp

/-- Every single-qubit penalty `oneBitProj q` for `q ∈ S_in` annihilates
`validInputProj S_in v`. -/
theorem oneBitProj_validInputProj {n : ℕ} {S_in : Finset (Fin n)} {q : Fin n}
    (hq : q ∈ S_in) (v : Qubits n) :
    oneBitProj q (validInputProj S_in v) = 0 := by
  ext x
  simp only [validInputProj, oneBitProj_apply, diagBasisOp_apply, PiLp.zero_apply]
  by_cases h : ∀ r ∈ S_in, x r = false
  · simp [h q hq]
  · simp [h]

/-- Squared distance to the valid-input subspace is bounded by the sum of
`oneBitProj q` energies. -/
theorem norm_sq_sub_validInputProj_le {n : ℕ} (S_in : Finset (Fin n)) (v : Qubits n) :
    ‖v - validInputProj S_in v‖ ^ 2 ≤ ∑ q ∈ S_in, ‖oneBitProj q v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, validInputProj, oneBitProj_apply,
    diagBasisOp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases h : ∀ q ∈ S_in, x q = false
  · rw [ite_eq_left h]
    simp only [Complex.ofReal_one, one_mul, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · push Not at h
    obtain ⟨q₀, hq₀, hxq₀⟩ := h
    have hxt : x q₀ = true := by
      cases hx : x q₀
      · exact absurd hx hxq₀
      · rfl
    have hnot : ¬ ∀ q ∈ S_in, x q = false := fun hall ↦ by simpa [hxt] using hall q₀ hq₀
    rw [ite_eq_right hnot]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero]
    calc ‖v.ofLp x‖ ^ 2 = ‖(if x q₀ then (1 : ℂ) else 0) * v.ofLp x‖ ^ 2 := by simp [hxt]
      _ ≤ ∑ q ∈ S_in, ‖(if x q then (1 : ℂ) else 0) * v.ofLp x‖ ^ 2 :=
          Finset.single_le_sum (f := fun q ↦ ‖(if x q then (1 : ℂ) else 0) * v.ofLp x‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) hq₀

private lemma commute_circuitPrefixOp_oneBitProj {C : TwoLocalCircuit} {t : Fin C.gates.length}
    {q : Fin C.numQubits}
    (huntouched : ∀ s : Fin C.gates.length, s.val < t.val → q ∉ (C.gates.get s).support) :
    Commute (circuitPrefixOp C t.castSucc) (oneBitProj q) := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ C.gates.length),
      (∀ s : Fin C.gates.length, s.val < k → q ∉ (C.gates.get s).support) →
      Commute (circuitPrefixOp C ⟨k, Nat.lt_succ_of_le hk⟩) (oneBitProj q) from
    h t.val (Nat.le_of_lt t.isLt) huntouched
  intro k
  induction k with
  | zero =>
    intro hk _
    rw [show (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (C.gates.length + 1)) = 0 from rfl,
      circuitPrefixOp_zero]
    exact Commute.one_left _
  | succ k ih =>
    intro hk hu
    have hk_lt : k < C.gates.length := hk
    let sk : Fin C.gates.length := ⟨k, hk_lt⟩
    have hstep : circuitPrefixOp C ⟨k + 1, Nat.lt_succ_of_le hk⟩ =
        C.gateOp sk ∘ₗ circuitPrefixOp C sk.castSucc :=
      circuitPrefixOp_succ C sk
    rw [hstep]
    have hdisj : Disjoint (C.gates.get sk).support {q} :=
      Finset.disjoint_singleton_right.mpr (hu sk (Nat.lt_succ_self k))
    have hc1 : Commute (C.gateOp sk) (oneBitProj q) :=
      actsOn_commute_of_disjoint hdisj (C.actsOn_gateOp sk) (actsOn_oneBitProj q)
    have hc2 : Commute (circuitPrefixOp C sk.castSucc) (oneBitProj q) :=
      ih (Nat.le_of_lt hk_lt) fun s hs ↦ hu s (Nat.lt_succ_of_lt hs)
    exact hc1.mul_left hc2

/-- Pythagorean identity `‖v‖ ^ 2 = ‖validInputProj S_in v‖ ^ 2 + ‖v - validInputProj S_in v‖ ^ 2`.
-/
theorem norm_sq_eq_validInputProj_add_sub {n : ℕ} (S_in : Finset (Fin n)) (v : Qubits n) :
    ‖v‖ ^ 2 = ‖validInputProj S_in v‖ ^ 2 + ‖v - validInputProj S_in v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, validInputProj, diagBasisOp_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : ∀ q ∈ S_in, x q = false
  · rw [ite_eq_left h]
    simp
  · rw [ite_eq_right h]
    simp

private lemma sq_add_weighted_n (nR a s : ℝ) :
    nR * (a + s) ^ 2 ≤ nR * (nR + 1) * a ^ 2 + (nR + 1) * s ^ 2 := by
  nlinarith [sq_nonneg (nR * a - s)]

private lemma sq_add_three_weighted (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 6 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (3 * a - b), sq_nonneg (2 * a - c), sq_nonneg (2 * b - 3 * c)]

private lemma three_mul_sq_add_le (x s : ℝ) :
    3 * (x + s) ^ 2 ≤ 4 * x ^ 2 + 12 * s ^ 2 := by
  nlinarith [sq_nonneg (x - 3 * s)]

private lemma valid_energy_linear_bound {nR mR eOut eIn eProp : ℝ}
    (hn : 1 ≤ nR) (hm : 0 ≤ mR) (hOut : 0 ≤ eOut) (hIn : 0 ≤ eIn) (hProp : 0 ≤ eProp) :
    (mR + 1) * (8 * eOut + 4 * (nR + 1) * eIn + (8 * nR + 24) * mR * eProp) ≤
      32 * (nR + 1) * (mR + 1) ^ 2 * ((1 / 2) * eProp + (1 / 2) * eIn + eOut) := by
  have hc_out : (mR + 1) * 8 ≤ 32 * (nR + 1) * (mR + 1) ^ 2 := by nlinarith
  have hc_in : (mR + 1) * (4 * (nR + 1)) ≤ 16 * (nR + 1) * (mR + 1) ^ 2 := by nlinarith
  have hc_prop : (mR + 1) * ((8 * nR + 24) * mR) ≤ 16 * (nR + 1) * (mR + 1) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hc_out hOut,
    mul_le_mul_of_nonneg_right hc_in hIn,
    mul_le_mul_of_nonneg_right hc_prop hProp]

/-- **Kitaev Soundness with Input-`|0⟩` Checks**: let `S_in` be a set of `|0⟩`-initialized wires
such that each `q ∈ S_in` has an active `checkZero = some q` step `t_q` before any gate touches
`q`. If every unit state `ψ` with `oneBitProj q ψ = 0` on all `q ∈ S_in` is accepted by `C` with
probability at most `ε`, then every unit state `ξ` on `C.numQubits + C.gates.length` qubits
satisfies `(1 - ε) / (32 * (C.numQubits + 1) * (C.gates.length + 1) ^ 2) ≤
expectationValue (kitaevHamiltonian C hn).op ξ`. -/
theorem kitaevHamiltonian_soundness_with_inputCheck (C : TwoLocalCircuit) (hn : 0 < C.numQubits)
    (S_in : Finset (Fin C.numQubits))
    (hcheck : ∀ q ∈ S_in, ∃ t : Fin C.gates.length,
      (C.gates.get t).checkZero = some q ∧
      ∀ s : Fin C.gates.length, s.val < t.val → q ∉ (C.gates.get s).support)
    {ε : ℝ}
    (hacc : ∀ ψ : Qubits C.numQubits, ‖ψ‖ = 1 → (∀ q ∈ S_in, oneBitProj q ψ = 0) →
      C.acceptProbState hn ψ ≤ ε)
    (ξ : Qubits (C.numQubits + C.gates.length)) (hξ : ‖ξ‖ = 1) :
    (1 - ε) / (32 * ((C.numQubits : ℝ) + 1) * ((C.gates.length : ℝ) + 1) ^ 2) ≤
      expectationValue (kitaevHamiltonian C hn).op ξ := by
  by_cases hε1 : 1 ≤ ε
  · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans
      ((kitaevHamiltonian C hn).expectationValue_nonneg ξ)
  push Not at hε1
  have hε0 : 0 ≤ ε := by
    have hnn : 0 ≤ C.acceptProbState hn (ket fun _ ↦ false) := by
      rw [C.acceptProbState_eq_norm_sq]; exact sq_nonneg _
    exact hnn.trans (hacc (ket fun _ ↦ false) (norm_ket _) (fun q _ ↦ by simp))
  let m := C.gates.length
  let n := C.numQubits
  let ξv := validClockPart ξ
  let ξb := ξ - validClockPart ξ
  have hpyth := norm_sq_eq_valid_add_bad ξ
  rw [hξ, one_pow] at hpyth
  -- Step 1: Block-diagonal decomposition between valid and invalid clock subspaces.
  have hblock_clk : ⟪ξv, H_clockOp n m ξb⟫_ℂ = 0 := by
    rw [H_clockOp, LinearMap.sum_apply, inner_sum]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    split_ifs with hc
    · rw [badClockTensor_eq_diag]
      exact inner_validClockPart_badClockPart_diag _ ξ
    · simp
  have hblock_in : ⟪ξv, H_inOp C ξb⟫_ℂ = 0 := by
    rw [H_inOp, LinearMap.sum_apply, inner_sum]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    obtain ⟨f, hf⟩ := inputCheckOp_eq_diag C t
    rw [hf]
    exact inner_validClockPart_badClockPart_diag f ξ
  have hblock_out : ⟪ξv, outTermOp n hn m ξb⟫_ℂ = 0 := by
    rw [outTermOp_eq_diagBasisOp]
    exact inner_validClockPart_badClockPart_diag _ ξ
  have hcross : ⟪ξv, (kitaevHamiltonian C hn).op ξb⟫_ℂ = 0 := by
    rw [kitaevHamiltonian_op_eq, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.add_apply, inner_add_right, inner_smul_right, inner_add_right, inner_add_right,
      H_propOp, LinearMap.sum_apply, inner_sum,
      Finset.sum_eq_zero (fun t _ ↦ inner_validClockPart_propTermOp_bad t ξ), hblock_clk,
      hblock_in, hblock_out]
    simp
  have hexp_split : expectationValue (kitaevHamiltonian C hn).op ξ =
      expectationValue (kitaevHamiltonian C hn).op ξv +
        expectationValue (kitaevHamiltonian C hn).op ξb := by
    conv_lhs => rw [show ξ = ξv + ξb from (add_sub_cancel _ _).symm]
    rw [expectationValue_apply, map_add, inner_add_left, inner_add_right, inner_add_right,
      hcross, show ⟪ξb, (kitaevHamiltonian C hn).op ξv⟫_ℂ = 0 from by
        rw [← (kitaevHamiltonian C hn).isSymmetric ξb ξv, inner_eq_zero_symm.mp hcross],
      add_zero, zero_add, Complex.add_re, expectationValue_apply,
      expectationValue_apply]
  -- Step 2: Lower-bound the valid-clock energy via telescoping + input projection.
  let v : Fin (m + 1) → Qubits n := fun s ↦ (circuitPrefixOp C s).adjoint (clockSlice ξ s)
  have hvalid_norm : ‖ξv‖ ^ 2 = ∑ s : Fin (m + 1), ‖v s‖ ^ 2 := by
    change ‖validClockPart ξ‖ ^ 2 = _
    rw [validClockPart, norm_sq_sum_tensorState_unaryClock]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [(isUnitaryOp_circuitPrefixOp C s).adjoint.norm_map]
  have hprop_valid : expectationValue (H_propOp C) ξv =
      (1 / 2 : ℝ) * ∑ t : Fin m, ‖v t.succ - v t.castSucc‖ ^ 2 := by
    rw [H_propOp, expectationValue_apply, LinearMap.sum_apply, inner_sum, Complex.re_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [← expectationValue_apply]
      exact expectationValue_propTermOp_valid C t ξ
  have hcs : (∑ t : Fin m, ‖v t.succ - v t.castSucc‖) ^ 2 ≤
      (m : ℝ) * ∑ t : Fin m, ‖v t.succ - v t.castSucc‖ ^ 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
        (f := fun t ↦ ‖v t.succ - v t.castSucc‖)
  let w₀ : Qubits n := validInputProj S_in (v 0)
  let S : ℝ := ∑ t : Fin m, ‖v t.succ - v t.castSucc‖
  have _hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS_sq : S ^ 2 ≤ 2 * (m : ℝ) * expectationValue (H_propOp C) ξv := by
    calc S ^ 2 ≤ (m : ℝ) * ∑ t : Fin m, ‖v t.succ - v t.castSucc‖ ^ 2 := hcs
      _ = 2 * (m : ℝ) * expectationValue (H_propOp C) ξv := by rw [hprop_valid]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let f_in : S_in → Fin m := fun q ↦ (hcheck q.1 q.2).choose
  have hf_inj : Function.Injective f_in := fun q₁ q₂ hfq ↦ Subtype.ext <| Option.some_injective _ <|
    by
      have h1 : (C.gates.get (f_in q₁)).checkZero = some q₁.1 := (hcheck q₁.1 q₁.2).choose_spec.1
      have h2 : (C.gates.get (f_in q₂)).checkZero = some q₂.1 := (hcheck q₂.1 q₂.2).choose_spec.1
      rw [← h1, ← h2, hfq]
  have hin_q : ∀ q : S_in,
      (n : ℝ) * ‖oneBitProj q.1 (v 0)‖ ^ 2 ≤
        (n : ℝ) * ((n : ℝ) + 1) * expectationValue (inputCheckOp C (f_in q)) ξv +
          ((n : ℝ) + 1) * S ^ 2 := fun q ↦ by
    let t := f_in q
    have hcz : (C.gates.get t).checkZero = some q.1 := (hcheck q.1 q.2).choose_spec.1
    have hu : ∀ s : Fin m, s.val < t.val → q.1 ∉ (C.gates.get s).support :=
      (hcheck q.1 q.2).choose_spec.2
    have hcomm : oneBitProj q.1 ((circuitPrefixOp C t.castSucc).adjoint (clockSlice ξ t.castSucc)) =
        (circuitPrefixOp C t.castSucc).adjoint (oneBitProj q.1 (clockSlice ξ t.castSucc)) := by
      have hc : circuitPrefixOp C t.castSucc ∘ₗ oneBitProj q.1 =
          oneBitProj q.1 ∘ₗ circuitPrefixOp C t.castSucc :=
        commute_circuitPrefixOp_oneBitProj hu
      have hadj := congrArg LinearMap.adjoint hc
      have h1 : (oneBitProj q.1).adjoint = oneBitProj q.1 :=
        adjoint_eq_self_of_isSymmetric (isSymmetric_oneBitProj q.1)
      rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, h1] at hadj
      exact DFunLike.congr_fun hadj (clockSlice ξ t.castSucc)
    have hnorm_t : ‖oneBitProj q.1 (v t.castSucc)‖ = ‖oneBitProj q.1 (clockSlice ξ t.castSucc)‖ :=
      by
        change ‖oneBitProj q.1 ((circuitPrefixOp C t.castSucc).adjoint (clockSlice ξ t.castSucc))‖ =
          _
        rw [hcomm, (isUnitaryOp_circuitPrefixOp C t.castSucc).adjoint.norm_map]
    have hproj_le : ∀ x : Qubits n, ‖oneBitProj q.1 x‖ ≤ ‖x‖ := fun x ↦ by
      have hp := (oneBitProj_isPositive_and_opNorm_le_one q.1).2
      exact (norm_apply_le_opNorm (oneBitProj q.1) x).trans
        ((mul_le_mul_of_nonneg_right hp (norm_nonneg x)).trans_eq (one_mul _))
    have htri : ‖oneBitProj q.1 (v 0)‖ ≤ ‖oneBitProj q.1 (clockSlice ξ t.castSucc)‖ + S := by
      calc ‖oneBitProj q.1 (v 0)‖
          = ‖oneBitProj q.1 (v t.castSucc) + oneBitProj q.1 (v 0 - v t.castSucc)‖ := by
            rw [← map_add]; congr 1; abel_nf
        _ ≤ ‖oneBitProj q.1 (v t.castSucc)‖ + ‖oneBitProj q.1 (v 0 - v t.castSucc)‖ :=
            norm_add_le _ _
        _ ≤ ‖oneBitProj q.1 (clockSlice ξ t.castSucc)‖ + ‖v 0 - v t.castSucc‖ := by
            rw [hnorm_t]; exact add_le_add le_rfl (hproj_le _)
        _ ≤ _ := add_le_add le_rfl (telescoping_norm_diff_le v 0 t.castSucc)
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htri 2) hn_pos.le
    rw [expectationValue_inputCheckOp_valid C t q.1 hcz ξ]
    exact hsq.trans (sq_add_weighted_n (n : ℝ) _ S)
  have hin_nonneg : ∀ t : Fin m, 0 ≤ expectationValue (inputCheckOp C t) ξv := fun t ↦
    expectationValue_nonneg_of_isPositive (inputCheckOp_isPositive_and_opNorm_le_one C t).1 ξv
  have hHin_sum : expectationValue (H_inOp C) ξv =
      ∑ t : Fin m, expectationValue (inputCheckOp C t) ξv := by
    rw [H_inOp, expectationValue_apply, LinearMap.sum_apply, inner_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun t _ ↦ (expectationValue_apply _ _).symm
  have hHin_nn : 0 ≤ expectationValue (H_inOp C) ξv := by
    rw [hHin_sum]
    exact Finset.sum_nonneg fun t _ ↦ hin_nonneg t
  have hprop_nn : 0 ≤ expectationValue (H_propOp C) ξv := by
    rw [hprop_valid]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hout_nn : 0 ≤ expectationValue (outTermOp n hn m) ξv := by
    rw [expectationValue_outTermOp_valid]
    exact sq_nonneg _
  have hw0_diff : ‖v 0 - w₀‖ ^ 2 ≤
      ((n : ℝ) + 1) * expectationValue (H_inOp C) ξv + ((n : ℝ) + 1) * S ^ 2 := by
    have h1 := norm_sq_sub_validInputProj_le S_in (v 0)
    have hcard : (S_in.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ S_in).trans_eq (Fintype.card_fin n)
    have hsum_f : ∑ q : S_in, expectationValue (inputCheckOp C (f_in q)) ξv ≤
        expectationValue (H_inOp C) ξv := by
      rw [hHin_sum]
      calc ∑ q : S_in, expectationValue (inputCheckOp C (f_in q)) ξv
          = ∑ t ∈ Finset.univ.map ⟨f_in, hf_inj⟩, expectationValue (inputCheckOp C t) ξv := by
            rw [Finset.sum_map]; rfl
        _ ≤ ∑ t : Fin m, expectationValue (inputCheckOp C t) ξv :=
            Finset.sum_le_univ_sum_of_nonneg fun t ↦ hin_nonneg t
    refine le_of_mul_le_mul_left ?_ hn_pos
    calc (n : ℝ) * ‖v 0 - w₀‖ ^ 2
        ≤ (n : ℝ) * ∑ q ∈ S_in, ‖oneBitProj q (v 0)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h1 hn_pos.le
      _ = ∑ q : S_in, (n : ℝ) * ‖oneBitProj q.1 (v 0)‖ ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_coe_sort S_in]
      _ ≤ ∑ q : S_in, ((n : ℝ) * ((n : ℝ) + 1) * expectationValue (inputCheckOp C (f_in q)) ξv +
            ((n : ℝ) + 1) * S ^ 2) := Finset.sum_le_sum fun q _ ↦ hin_q q
      _ = (n : ℝ) * ((n : ℝ) + 1) * (∑ q : S_in, expectationValue (inputCheckOp C (f_in q)) ξv) +
            (S_in.card : ℝ) * (((n : ℝ) + 1) * S ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_coe, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((n : ℝ) + 1) * expectationValue (H_inOp C) ξv +
            (n : ℝ) * (((n : ℝ) + 1) * S ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum_f (by positivity))
            (mul_le_mul_of_nonneg_right hcard (by positivity))
      _ = (n : ℝ) * (((n : ℝ) + 1) * expectationValue (H_inOp C) ξv + ((n : ℝ) + 1) * S ^ 2) :=
          by ring
  have hw0_rej : (1 - ε) * ‖w₀‖ ^ 2 ≤ ‖rejectProj n hn (C.evalOp w₀)‖ ^ 2 := by
    by_cases hw : w₀ = 0
    · rw [hw]
      simp
    · have hnorm_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw
      have hunit : ‖(‖w₀‖⁻¹ : ℝ) • w₀‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hzero_in : ∀ q ∈ S_in, oneBitProj q ((‖w₀‖⁻¹ : ℝ) • w₀) = 0 := fun q hq ↦ by
        rw [← Complex.coe_smul, map_smul, oneBitProj_validInputProj hq, smul_zero]
      have hle := hacc _ hunit hzero_in
      rw [C.acceptProbState_eq_norm_sq] at hle
      have hscale : ‖acceptProj n hn (C.evalOp ((‖w₀‖⁻¹ : ℝ) • w₀))‖ ^ 2 =
          ‖w₀‖⁻¹ ^ 2 * ‖acceptProj n hn (C.evalOp w₀)‖ ^ 2 := by
        rw [← Complex.coe_smul, map_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le), mul_pow]
      rw [hscale] at hle
      have hm_le := mul_le_mul_of_nonneg_right hle (sq_pos_of_pos hnorm_pos).le
      have hcan : ‖w₀‖⁻¹ ^ 2 * ‖acceptProj n hn (C.evalOp w₀)‖ ^ 2 * ‖w₀‖ ^ 2 =
          ‖acceptProj n hn (C.evalOp w₀)‖ ^ 2 := by field_simp [hnorm_pos.ne']
      rw [hcan] at hm_le
      have hpyth_w := norm_sq_rejectProj_add_acceptProj hn (C.evalOp w₀)
      rw [C.isUnitaryOp_evalOp.norm_map] at hpyth_w
      linarith
  have hrej_le : ∀ x : Qubits n, ‖rejectProj n hn x‖ ≤ ‖x‖ := fun x ↦ by
    have hpy := norm_sq_rejectProj_add_acceptProj hn x
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [sq_nonneg ‖acceptProj n hn x‖])
  have hout_w0 : ‖rejectProj n hn (C.evalOp w₀)‖ ≤
      ‖rejectProj n hn (clockSlice ξ (Fin.last m))‖ + ‖v 0 - w₀‖ + S := by
    have hlast : clockSlice ξ (Fin.last m) = C.evalOp (v (Fin.last m)) := by
      rw [← circuitPrefixOp_last C]
      change _ = (circuitPrefixOp C (Fin.last m) ∘ₗ (circuitPrefixOp C (Fin.last m)).adjoint) _
      rw [(isUnitaryOp_circuitPrefixOp C (Fin.last m)).self_comp_adjoint, LinearMap.id_apply]
    rw [hlast]
    calc ‖rejectProj n hn (C.evalOp w₀)‖
        = ‖rejectProj n hn (C.evalOp (v (Fin.last m))) +
            rejectProj n hn (C.evalOp ((w₀ - v 0) + (v 0 - v (Fin.last m))))‖ := by
          rw [← map_add, ← map_add]; congr 2; abel_nf
      _ ≤ ‖rejectProj n hn (C.evalOp (v (Fin.last m)))‖ +
            ‖C.evalOp ((w₀ - v 0) + (v 0 - v (Fin.last m)))‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (hrej_le _))
      _ = ‖rejectProj n hn (C.evalOp (v (Fin.last m)))‖ +
            ‖(w₀ - v 0) + (v 0 - v (Fin.last m))‖ := by rw [C.isUnitaryOp_evalOp.norm_map]
      _ ≤ ‖rejectProj n hn (C.evalOp (v (Fin.last m)))‖ + ‖v 0 - w₀‖ +
            ‖v 0 - v (Fin.last m)‖ := by
          have h1 := norm_add_le (w₀ - v 0) (v 0 - v (Fin.last m))
          rw [norm_sub_rev w₀ (v 0)] at h1
          linarith
      _ ≤ _ := add_le_add le_rfl (telescoping_norm_diff_le v 0 (Fin.last m))
  have hw0_sq : (1 - ε) * ‖w₀‖ ^ 2 ≤
      6 * expectationValue (outTermOp n hn m) ξv + 2 * ‖v 0 - w₀‖ ^ 2 + 3 * S ^ 2 := by
    calc (1 - ε) * ‖w₀‖ ^ 2
        ≤ ‖rejectProj n hn (C.evalOp w₀)‖ ^ 2 := hw0_rej
      _ ≤ (‖rejectProj n hn (clockSlice ξ (Fin.last m))‖ + ‖v 0 - w₀‖ + S) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hout_w0 2
      _ ≤ 6 * ‖rejectProj n hn (clockSlice ξ (Fin.last m))‖ ^ 2 + 2 * ‖v 0 - w₀‖ ^ 2 +
            3 * S ^ 2 := sq_add_three_weighted _ _ _
      _ = 6 * expectationValue (outTermOp n hn m) ξv + 2 * ‖v 0 - w₀‖ ^ 2 + 3 * S ^ 2 := by
          rw [expectationValue_outTermOp_valid]
  have hv0_sq : (1 - ε) * ‖v 0‖ ^ 2 ≤
      6 * expectationValue (outTermOp n hn m) ξv + 3 * ‖v 0 - w₀‖ ^ 2 + 3 * S ^ 2 := by
    have hpy0 : ‖v 0‖ ^ 2 = ‖w₀‖ ^ 2 + ‖v 0 - w₀‖ ^ 2 :=
      norm_sq_eq_validInputProj_add_sub S_in (v 0)
    have h1ε_le1 : 1 - ε ≤ 1 := by linarith
    have hd_le : (1 - ε) * ‖v 0 - w₀‖ ^ 2 ≤ ‖v 0 - w₀‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) h1ε_le1
    rw [hpy0, mul_add]
    linarith
  have hvs_sq : ∀ s : Fin (m + 1), (1 - ε) * ‖v s‖ ^ 2 ≤
      8 * expectationValue (outTermOp n hn m) ξv +
        4 * ((n : ℝ) + 1) * expectationValue (H_inOp C) ξv +
        (8 * (n : ℝ) + 24) * (m : ℝ) * expectationValue (H_propOp C) ξv := by
    intro s
    have htri : ‖v s‖ ≤ ‖v 0‖ + S := by
      calc ‖v s‖ = ‖v 0 + (v s - v 0)‖ := by congr 1; abel_nf
        _ ≤ ‖v 0‖ + ‖v s - v 0‖ := norm_add_le _ _
        _ ≤ ‖v 0‖ + S := add_le_add le_rfl (telescoping_norm_diff_le v s 0)
    have h1ε_nn : 0 ≤ 1 - ε := by linarith
    have h1ε_le1 : 1 - ε ≤ 1 := by linarith
    have h3_vs : 3 * ((1 - ε) * ‖v s‖ ^ 2) ≤
        24 * expectationValue (outTermOp n hn m) ξv + 12 * ‖v 0 - w₀‖ ^ 2 + 24 * S ^ 2 := by
      have h1 : 3 * ‖v s‖ ^ 2 ≤ 4 * ‖v 0‖ ^ 2 + 12 * S ^ 2 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htri 2) (by norm_num)).trans
          (three_mul_sq_add_le ‖v 0‖ S)
      have h2 := mul_le_mul_of_nonneg_left h1 h1ε_nn
      have hS_le : (1 - ε) * (12 * S ^ 2) ≤ 12 * S ^ 2 :=
        mul_le_of_le_one_left (by positivity) h1ε_le1
      linarith
    have _hvs_mid : (1 - ε) * ‖v s‖ ^ 2 ≤
        8 * expectationValue (outTermOp n hn m) ξv + 4 * ‖v 0 - w₀‖ ^ 2 + 8 * S ^ 2 := by
      linarith
    have h4n_nn : 0 ≤ 4 * (n : ℝ) + 12 := by positivity
    calc (1 - ε) * ‖v s‖ ^ 2
        ≤ 8 * expectationValue (outTermOp n hn m) ξv +
            4 * (((n : ℝ) + 1) * expectationValue (H_inOp C) ξv + ((n : ℝ) + 1) * S ^ 2) +
            8 * S ^ 2 := by linarith
      _ = 8 * expectationValue (outTermOp n hn m) ξv +
            4 * ((n : ℝ) + 1) * expectationValue (H_inOp C) ξv +
            (4 * (n : ℝ) + 12) * S ^ 2 := by ring
      _ ≤ 8 * expectationValue (outTermOp n hn m) ξv +
            4 * ((n : ℝ) + 1) * expectationValue (H_inOp C) ξv +
            (4 * (n : ℝ) + 12) * (2 * (m : ℝ) * expectationValue (H_propOp C) ξv) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hS_sq h4n_nn)
      _ = _ := by ring
  have hvalid_H : (1 - ε) * ‖ξv‖ ^ 2 ≤
      32 * ((n : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 * expectationValue (kitaevHamiltonian C hn).op ξv := by
    have hsum_vs : (1 - ε) * ‖ξv‖ ^ 2 ≤ ((m : ℝ) + 1) *
        (8 * expectationValue (outTermOp n hn m) ξv +
          4 * ((n : ℝ) + 1) * expectationValue (H_inOp C) ξv +
          (8 * (n : ℝ) + 24) * (m : ℝ) * expectationValue (H_propOp C) ξv) := by
      rw [hvalid_norm, Finset.mul_sum]
      calc ∑ s : Fin (m + 1), (1 - ε) * ‖v s‖ ^ 2
          ≤ ∑ _s : Fin (m + 1), (8 * expectationValue (outTermOp n hn m) ξv +
              4 * ((n : ℝ) + 1) * expectationValue (H_inOp C) ξv +
              (8 * (n : ℝ) + 24) * (m : ℝ) * expectationValue (H_propOp C) ξv) :=
            Finset.sum_le_sum fun s _ ↦ hvs_sq s
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hH_valid : expectationValue (kitaevHamiltonian C hn).op ξv =
        (1 / 2 : ℝ) * expectationValue (H_propOp C) ξv +
          (1 / 2 : ℝ) * expectationValue (H_inOp C) ξv +
          expectationValue (outTermOp n hn m) ξv := by
      rw [kitaevHamiltonian_op_eq, expectationValue_add, expectationValue_real_smul,
        expectationValue_add, expectationValue_add,
        show expectationValue (H_clockOp n m) ξv = 0 from by
          rw [expectationValue_apply, expectationValue_H_clockOp_valid, inner_zero_right,
            Complex.zero_re]]
      ring
    rw [hH_valid]
    exact hsum_vs.trans (valid_energy_linear_bound hn1 (Nat.cast_nonneg m)
      hout_nn hHin_nn hprop_nn)
  -- Step 3: Lower-bound the invalid-clock energy via `H_clockOp`.
  have hbad_H : (1 - ε) * ‖ξb‖ ^ 2 ≤
      32 * ((n : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 * expectationValue (kitaevHamiltonian C hn).op ξb := by
    have hprop_bad_nn : 0 ≤ expectationValue (H_propOp C) ξb := by
      rw [H_propOp, expectationValue_apply, LinearMap.sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_nonneg fun t _ ↦ ?_
      rw [← expectationValue_apply]
      exact expectationValue_nonneg_of_isPositive
        (isPositive_of_isSymmetric_idem (propTermOp_isSymmetric C t) (propTermOp_comp_self C t)) ξb
    have hin_bad_nn : 0 ≤ expectationValue (H_inOp C) ξb := by
      rw [H_inOp, expectationValue_apply, LinearMap.sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_nonneg fun t _ ↦ ?_
      rw [← expectationValue_apply]
      exact expectationValue_nonneg_of_isPositive (inputCheckOp_isPositive_and_opNorm_le_one C t).1
        ξb
    have hout_bad_nn : 0 ≤ expectationValue (outTermOp n hn m) ξb :=
      expectationValue_nonneg_of_isPositive (outTermOp_isPositive_and_opNorm_le_one n hn m).1 ξb
    have hclk_bad := expectationValue_H_clockOp_bad ξ
    have hexp_bad : (1 / 2 : ℝ) * ‖ξb‖ ^ 2 ≤ expectationValue (kitaevHamiltonian C hn).op ξb := by
      rw [kitaevHamiltonian_op_eq, expectationValue_add, expectationValue_real_smul,
        expectationValue_add, expectationValue_add]
      linarith
    have _hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have _hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1ε_le : 1 - ε ≤ 16 * ((n : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 := by
      have _h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have h2 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
        calc (1 : ℝ) = 1 ^ 2 := by norm_num
          _ ≤ ((m : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      have h3 : (16 : ℝ) ≤ 16 * ((n : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 := by
        calc (16 : ℝ) ≤ 16 * ((n : ℝ) + 1) := by linarith
          _ = 16 * ((n : ℝ) + 1) * 1 := by ring
          _ ≤ 16 * ((n : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    calc (1 - ε) * ‖ξb‖ ^ 2 ≤ (16 * ((n : ℝ) + 1) * ((m : ℝ) + 1) ^ 2) * ‖ξb‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1ε_le (sq_nonneg _)
      _ = 32 * ((n : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 * ((1 / 2 : ℝ) * ‖ξb‖ ^ 2) := by ring
      _ ≤ 32 * ((n : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 *
            expectationValue (kitaevHamiltonian C hn).op ξb :=
          mul_le_mul_of_nonneg_left hexp_bad (by positivity)
  have hcomb : 1 - ε ≤ 32 * ((n : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 *
      expectationValue (kitaevHamiltonian C hn).op ξ := by
    calc 1 - ε = (1 - ε) * (‖ξv‖ ^ 2 + ‖ξb‖ ^ 2) := by rw [← hpyth, mul_one]
      _ = (1 - ε) * ‖ξv‖ ^ 2 + (1 - ε) * ‖ξb‖ ^ 2 := by ring
      _ ≤ 32 * ((n : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 * expectationValue (kitaevHamiltonian C hn).op ξv +
            32 * ((n : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 *
              expectationValue (kitaevHamiltonian C hn).op ξb :=
          add_le_add hvalid_H hbad_H
      _ = _ := by rw [hexp_split]; ring
  exact (div_le_iff₀'
    (by positivity : (0 : ℝ) < 32 * ((n : ℝ) + 1) * ((m : ℝ) + 1) ^ 2)).mpr hcomb

end PaperLib.Quantum
