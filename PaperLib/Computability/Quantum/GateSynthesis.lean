module

public import PaperLib.Computability.Quantum.TwoQubitGates

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Polynomial-Length Two-Qubit and Two-Local Gate Synthesis

This module proves polynomial-length gate synthesis (`O((k + 1) ^ 3)`) on two-qubit Hilbert space
`Cslib.Quantum.Qubits 2` and on `2`-local unitaries `PaperLib.Quantum.IsLocalUnitary 2 U` acting on
`Cslib.Quantum.Qubits n` (`2 ≤ n`) over controlled-phase and Hadamard circuits up to global phase,
under standard Lean axioms.

## Main results

* `PaperLib.Quantum.exists_twoQubitElemGates_approx`: polynomial-length (`≤ C₁ * (k + 1) ^ 3`)
  synthesis of any two-qubit unitary over `TwoQubitElemGate` up to global phase.
* `PaperLib.Quantum.exists_twoQubitElemGates_approx_exact`: fixed-polynomial-length
  (`= C₁ * (k + 1) ^ 3`, padded with `TwoQubitElemGate.id`) synthesis of any two-qubit unitary over
  `TwoQubitElemGate` up to global phase.
* `PaperLib.Quantum.exists_phaseGateCodes_approx_unitary_two`: polynomial-length `PhaseGateCode`
  synthesis of any two-qubit unitary on `Qubits 2` up to global phase.
* `PaperLib.Quantum.exists_phaseGateCodes_approx_localUnitary_two`: polynomial-length
  `PhaseGateCode` synthesis of any `2`-local unitary on `Qubits n` (`2 ≤ n`) up to global phase.

## References

* A. Yu. Kitaev, *Quantum computations: algorithms and error correction*, Russian Mathematical
  Surveys 52(6) (1997), 1191–1249, doi:10.1070/RM1997v052n06ABEH002155.
* C. M. Dawson and M. A. Nielsen, *The Solovay–Kitaev algorithm*, Quantum Information & Computation
  6(1) (2006), 81–95, doi:10.26421/QIC6.1-6.
-/

public section

open Cslib.Quantum
open PaperLib.QuantumInformation
open QuantumInformation (bitFlip bitFlip_same bitFlip_ne)
open scoped InnerProductSpace

namespace PaperLib.Quantum

private lemma inner_ket_left {k : ℕ} (x : Fin k → Bool) (v : Qubits k) :
    ⟪ket x, v⟫_ℂ = v.ofLp x :=
  QuantumInformation.inner_ket_left x v

private lemma inner_ket_ket {k : ℕ} (x y : Fin k → Bool) :
    ⟪ket x, ket y⟫_ℂ = if x = y then 1 else 0 :=
  QuantumInformation.inner_ket_ket x y

private lemma liftLocalOp_ket_cslib {n k : ℕ} (ι : Fin k ↪ Fin n)
    (L : Qubits k →ₗ[ℂ] Qubits k) (z : Fin n → Bool) :
    liftLocalOp ι L (ket z) =
      ∑ y : Fin k → Bool, ⟪ket y, L (ket (z ∘ ι))⟫_ℂ • ket (patchBits ι z y) :=
  PaperLib.QuantumInformation.liftLocalOp_ket ι L z

private lemma inner_ket_liftLocalOp_ket_cslib {n k : ℕ} (ι : Fin k ↪ Fin n)
    (L : Qubits k →ₗ[ℂ] Qubits k) (x z : Fin n → Bool) :
    ⟪ket x, liftLocalOp ι L (ket z)⟫_ℂ =
      if patchBits ι x (z ∘ ι) = z then ⟪ket (x ∘ ι), L (ket (z ∘ ι))⟫_ℂ else 0 :=
  PaperLib.QuantumInformation.inner_ket_liftLocalOp_ket ι L x z

private lemma ket_sum_repr_synth {k : ℕ} (v : Qubits k) :
    ∑ y : Fin k → Bool, ⟪ket y, v⟫_ℂ • ket y = v := by
  ext z
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, ket_apply, inner_ket_left,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-! ### Section 1: `SU(2)` Pair Transitivity and `SU(4)` Factor Decomposition -/

section SU4Decomposition

private noncomputable abbrev eVec : Fin 4 → Qubits 2 := twoQubitBasisE

private lemma exists_unitQuat_map_pair (w₀ w₁ t₀ t₁ : ℂ)
    (hnorm : ‖w₀‖ ^ 2 + ‖w₁‖ ^ 2 = ‖t₀‖ ^ 2 + ‖t₁‖ ^ 2) :
    ∃ u : UnitQuat,
      u.toMat 0 0 * w₀ + u.toMat 0 1 * w₁ = t₀ ∧
      u.toMat 1 0 * w₀ + u.toMat 1 1 * w₁ = t₁ := by
  let r := Real.sqrt (‖w₀‖ ^ 2 + ‖w₁‖ ^ 2)
  by_cases hr : r = 0
  · have hw : ‖w₀‖ ^ 2 + ‖w₁‖ ^ 2 = 0 := by
      have := congrArg (· ^ 2) hr
      rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
    have _ht : ‖t₀‖ ^ 2 + ‖t₁‖ ^ 2 = 0 := by linarith
    have hw0 : w₀ = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖w₀‖, sq_nonneg ‖w₁‖])
    have hw1 : w₁ = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖w₀‖, sq_nonneg ‖w₁‖])
    have ht0 : t₀ = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖t₀‖, sq_nonneg ‖t₁‖])
    have ht1 : t₁ = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖t₀‖, sq_nonneg ‖t₁‖])
    exact ⟨1, by simp [hw0, hw1, ht0, ht1]⟩
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    have hr_sq : r ^ 2 = ‖w₀‖ ^ 2 + ‖w₁‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hcol : ∀ (a b : ℂ), ‖a‖ ^ 2 + ‖b‖ ^ 2 = r ^ 2 →
        ∃ q : UnitQuat, q.toMat 0 0 * (r : ℂ) = a ∧ q.toMat 1 0 * (r : ℂ) = b := by
      intro a b hab
      let z₀ := a / (r : ℂ)
      let z₁ := b / (r : ℂ)
      have hrc0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
      have hz_norm : star z₀ * z₀ + star z₁ * z₁ = 1 := by
        have h1 : ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 = 1 := by
          simp only [z₀, z₁, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_pow,
            ← add_div, hab, div_self (pow_ne_zero 2 hr)]
        have hstar : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hstar, hstar, ← Complex.ofReal_add, h1, Complex.ofReal_one]
      let M : Matrix (Fin 2) (Fin 2) ℂ := !![z₀, -star z₁; z₁, star z₀]
      have hMu : M.conjTranspose * M = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            star_neg, star_star]
        · exact hz_norm
        · ring
        · ring
        · linear_combination hz_norm
      have hMd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
        simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one]
        calc z₀ * star z₀ - -star z₁ * z₁ = star z₀ * z₀ + star z₁ * z₁ := by ring
          _ = 1 := hz_norm
      obtain ⟨q, hq⟩ := UnitQuat.exists_of_unitary_det_one M hMu hMd
      refine ⟨q, ?_, ?_⟩
      · rw [hq]; simp [M, z₀, div_mul_cancel₀ _ hrc0]
      · rw [hq]; simp [M, z₁, div_mul_cancel₀ _ hrc0]
    obtain ⟨q_w, hqw0, hqw1⟩ := hcol w₀ w₁ hr_sq.symm
    obtain ⟨q_t, hqt0, hqt1⟩ := hcol t₀ t₁ (by linarith)
    refine ⟨q_t * q_w⁻¹, ?_, ?_⟩
    · have hinv0 : (q_w⁻¹).toMat 0 0 * w₀ + (q_w⁻¹).toMat 0 1 * w₁ = (r : ℂ) := by
        have h1 := congrFun (congrFun (UnitQuat.toMat_mul q_w⁻¹ q_w).symm 0) 0
        rw [inv_mul_cancel, UnitQuat.toMat_one] at h1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, ↓reduceIte]
          at h1
        calc (q_w⁻¹).toMat 0 0 * w₀ + (q_w⁻¹).toMat 0 1 * w₁
            = ((q_w⁻¹).toMat 0 0 * q_w.toMat 0 0 + (q_w⁻¹).toMat 0 1 * q_w.toMat 1 0) * (r : ℂ) :=
              by rw [← hqw0, ← hqw1]; ring
          _ = (r : ℂ) := by rw [h1, one_mul]
      have hinv1 : (q_w⁻¹).toMat 1 0 * w₀ + (q_w⁻¹).toMat 1 1 * w₁ = 0 := by
        have h1 := congrFun (congrFun (UnitQuat.toMat_mul q_w⁻¹ q_w).symm 1) 0
        rw [inv_mul_cancel, UnitQuat.toMat_one] at h1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue,
          Fin.reduceEq, ↓reduceIte] at h1
        calc (q_w⁻¹).toMat 1 0 * w₀ + (q_w⁻¹).toMat 1 1 * w₁
            = ((q_w⁻¹).toMat 1 0 * q_w.toMat 0 0 + (q_w⁻¹).toMat 1 1 * q_w.toMat 1 0) * (r : ℂ) :=
              by rw [← hqw0, ← hqw1]; ring
          _ = 0 := by rw [h1, zero_mul]
      rw [UnitQuat.toMat_mul]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      calc (q_t.toMat 0 0 * (q_w⁻¹).toMat 0 0 + q_t.toMat 0 1 * (q_w⁻¹).toMat 1 0) * w₀ +
            (q_t.toMat 0 0 * (q_w⁻¹).toMat 0 1 + q_t.toMat 0 1 * (q_w⁻¹).toMat 1 1) * w₁
          = q_t.toMat 0 0 * ((q_w⁻¹).toMat 0 0 * w₀ + (q_w⁻¹).toMat 0 1 * w₁) +
              q_t.toMat 0 1 * ((q_w⁻¹).toMat 1 0 * w₀ + (q_w⁻¹).toMat 1 1 * w₁) := by ring
        _ = t₀ := by rw [hinv0, hinv1, mul_zero, add_zero, hqt0]
    · have hinv0 : (q_w⁻¹).toMat 0 0 * w₀ + (q_w⁻¹).toMat 0 1 * w₁ = (r : ℂ) := by
        have h1 := congrFun (congrFun (UnitQuat.toMat_mul q_w⁻¹ q_w).symm 0) 0
        rw [inv_mul_cancel, UnitQuat.toMat_one] at h1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, ↓reduceIte]
          at h1
        calc (q_w⁻¹).toMat 0 0 * w₀ + (q_w⁻¹).toMat 0 1 * w₁
            = ((q_w⁻¹).toMat 0 0 * q_w.toMat 0 0 + (q_w⁻¹).toMat 0 1 * q_w.toMat 1 0) * (r : ℂ) :=
              by rw [← hqw0, ← hqw1]; ring
          _ = (r : ℂ) := by rw [h1, one_mul]
      have hinv1 : (q_w⁻¹).toMat 1 0 * w₀ + (q_w⁻¹).toMat 1 1 * w₁ = 0 := by
        have h1 := congrFun (congrFun (UnitQuat.toMat_mul q_w⁻¹ q_w).symm 1) 0
        rw [inv_mul_cancel, UnitQuat.toMat_one] at h1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue,
          Fin.reduceEq, ↓reduceIte] at h1
        calc (q_w⁻¹).toMat 1 0 * w₀ + (q_w⁻¹).toMat 1 1 * w₁
            = ((q_w⁻¹).toMat 1 0 * q_w.toMat 0 0 + (q_w⁻¹).toMat 1 1 * q_w.toMat 1 0) * (r : ℂ) :=
              by rw [← hqw0, ← hqw1]; ring
          _ = 0 := by rw [h1, zero_mul]
      rw [UnitQuat.toMat_mul]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      calc (q_t.toMat 1 0 * (q_w⁻¹).toMat 0 0 + q_t.toMat 1 1 * (q_w⁻¹).toMat 1 0) * w₀ +
            (q_t.toMat 1 0 * (q_w⁻¹).toMat 0 1 + q_t.toMat 1 1 * (q_w⁻¹).toMat 1 1) * w₁
          = q_t.toMat 1 0 * ((q_w⁻¹).toMat 0 0 * w₀ + (q_w⁻¹).toMat 0 1 * w₁) +
              q_t.toMat 1 1 * ((q_w⁻¹).toMat 1 0 * w₀ + (q_w⁻¹).toMat 1 1 * w₁) := by ring
        _ = t₁ := by rw [hinv0, hinv1, mul_zero, add_zero, hqt1]

private inductive SU4Factor
  | v2 (u : UnitQuat)
  | z0
  | z1

private noncomputable def evalSU4Factor : SU4Factor → (Qubits 2 →ₗ[ℂ] Qubits 2)
  | .v2 u => embedTwoQubitV2 u
  | .z0 => TwoQubitElemGate.z0.evalOp
  | .z1 => TwoQubitElemGate.z1.evalOp

private noncomputable def evalSU4List : List SU4Factor → (Qubits 2 →ₗ[ℂ] Qubits 2)
  | [] => LinearMap.id
  | f :: fs => evalSU4List fs ∘ₗ evalSU4Factor f

private lemma evalSU4List_append (fs₁ fs₂ : List SU4Factor) :
    evalSU4List (fs₁ ++ fs₂) = evalSU4List fs₂ ∘ₗ evalSU4List fs₁ := by
  induction fs₁ with
  | nil => ext; simp [evalSU4List]
  | cons f fs₁ ih => simp only [List.cons_append, evalSU4List, ih]; rfl

private def invSU4Factor : SU4Factor → SU4Factor
  | .v2 u => .v2 u⁻¹
  | .z0 => .z0
  | .z1 => .z1

private def invSU4List (fs : List SU4Factor) : List SU4Factor :=
  fs.reverse.map invSU4Factor

private lemma length_invSU4List (fs : List SU4Factor) :
    (invSU4List fs).length = fs.length := by simp [invSU4List]

private lemma evalSU4Factor_inv_left (f : SU4Factor) :
    evalSU4Factor (invSU4Factor f) ∘ₗ evalSU4Factor f = LinearMap.id := by
  cases f with
  | v2 u => rw [invSU4Factor, evalSU4Factor, evalSU4Factor, ← embedTwoQubitV2_mul, inv_mul_cancel,
      embedTwoQubitV2_one]
  | z0 => exact z0_comp_self_twoQubit
  | z1 => exact z1_comp_self_twoQubit

private lemma evalSU4List_inv_left (fs : List SU4Factor) :
    evalSU4List (invSU4List fs) ∘ₗ evalSU4List fs = LinearMap.id := by
  induction fs with
  | nil => ext; simp [invSU4List, evalSU4List]
  | cons f fs ih =>
    simp only [invSU4List, List.reverse_cons, List.map_append, List.map_singleton,
      evalSU4List_append, evalSU4List]
    rw [show List.map invSU4Factor fs.reverse = invSU4List fs from rfl]
    calc (LinearMap.id ∘ₗ evalSU4Factor (invSU4Factor f) ∘ₗ evalSU4List (invSU4List fs)) ∘ₗ
            (evalSU4List fs ∘ₗ evalSU4Factor f)
        = evalSU4Factor (invSU4Factor f) ∘ₗ (evalSU4List (invSU4List fs) ∘ₗ evalSU4List fs) ∘ₗ
            evalSU4Factor f := by rfl
      _ = LinearMap.id := by rw [ih, LinearMap.id_comp, evalSU4Factor_inv_left]

private lemma isUnitaryOp_evalSU4List (fs : List SU4Factor) :
    IsUnitaryOp (evalSU4List fs) := by
  induction fs with
  | nil => exact IsUnitaryOp.id
  | cons f fs ih =>
    refine ih.comp ?_
    cases f with
    | v2 u => exact isUnitaryOp_embedTwoQubitV2 u
    | z0 => exact TwoQubitElemGate.z0.isUnitaryOp_evalOp
    | z1 => exact TwoQubitElemGate.z1.isUnitaryOp_evalOp

private lemma det_matTwoQubitE_evalSU4List (fs : List SU4Factor) :
    (matTwoQubitE (evalSU4List fs)).det = 1 := by
  induction fs with
  | nil => simp [evalSU4List, matTwoQubitE_id]
  | cons f fs ih =>
    rw [evalSU4List, matTwoQubitE_comp, Matrix.det_mul, ih, one_mul]
    cases f with
    | v2 u => exact det_matTwoQubitE_embedTwoQubitV2 u
    | z0 => exact det_matTwoQubitE_z0
    | z1 => exact det_matTwoQubitE_z1

private def FixesE3 (f : SU4Factor) : Prop :=
  match f with
  | .v2 _ => True
  | .z1 => True
  | .z0 => False

private lemma evalSU4List_eVec3_of_fixesE3 {fs : List SU4Factor}
    (h : ∀ f ∈ fs, FixesE3 f) : evalSU4List fs (eVec 3) = eVec 3 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [evalSU4List, LinearMap.comp_apply]
    have hf : evalSU4Factor f (eVec 3) = eVec 3 := by
      cases f with
      | v2 u => simp [evalSU4Factor, embedTwoQubitV2_apply, inner_twoQubitBasisE]
      | z1 => exact z1_twoQubitBasisE3_and_E2.1
      | z0 => exact False.elim (h .z0 List.mem_cons_self)
    rw [hf, ih (fun g hg ↦ h g (List.mem_cons_of_mem _ hg))]

private lemma fixesE3_invSU4List {fs : List SU4Factor} (h : ∀ f ∈ fs, FixesE3 f) :
    ∀ f ∈ invSU4List fs, FixesE3 f := by
  intro f hf
  simp only [invSU4List, List.mem_map, List.mem_reverse] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  cases g with
  | v2 _ => trivial
  | z1 => trivial
  | z0 => exact h .z0 hg

private lemma exists_e3_to_e0 (ψ : Qubits 2) :
    let R := Real.sqrt (‖⟪eVec 0, ψ⟫_ℂ‖ ^ 2 + ‖⟪eVec 1, ψ⟫_ℂ‖ ^ 2 + ‖⟪eVec 2, ψ⟫_ℂ‖ ^ 2)
    ∃ fs : List SU4Factor, fs.length ≤ 4 ∧ (∀ f ∈ fs, FixesE3 f) ∧
      evalSU4List fs ψ = (R : ℂ) • eVec 0 + ⟪eVec 3, ψ⟫_ℂ • eVec 3 := by
  intro R
  have hR_sq : R ^ 2 = ‖⟪eVec 0, ψ⟫_ℂ‖ ^ 2 + ‖⟪eVec 1, ψ⟫_ℂ‖ ^ 2 + ‖⟪eVec 2, ψ⟫_ℂ‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hstepA : ∃ fsA : List SU4Factor, fsA.length ≤ 1 ∧ (∀ f ∈ fsA, FixesE3 f) ∧
      ⟪eVec 3, evalSU4List fsA ψ⟫_ℂ = ⟪eVec 3, ψ⟫_ℂ ∧
      ‖⟪eVec 0, evalSU4List fsA ψ⟫_ℂ‖ ^ 2 + ‖⟪eVec 1, evalSU4List fsA ψ⟫_ℂ‖ ^ 2 +
        ‖⟪eVec 2, evalSU4List fsA ψ⟫_ℂ‖ ^ 2 = R ^ 2 ∧
      ‖⟪eVec 2, evalSU4List fsA ψ⟫_ℂ‖ ^ 2 ≤ (8 / 9 : ℝ) * R ^ 2 := by
    by_cases hle : ‖⟪eVec 2, ψ⟫_ℂ‖ ^ 2 ≤ (8 / 9 : ℝ) * R ^ 2
    · exact ⟨[], by simp, by simp, rfl, hR_sq.symm, hle⟩
    · push Not at hle
      refine ⟨[.z1], by simp, fun f hf ↦ by obtain rfl := List.mem_singleton.mp hf; trivial,
        ?_, ?_, ?_⟩
      · have hunit := TwoQubitElemGate.z1.isUnitaryOp_evalOp (eVec 3) ψ
        rw [z1_twoQubitBasisE3_and_E2.1] at hunit
        simpa [evalSU4List, evalSU4Factor] using hunit
      · have hn1 : ‖evalSU4List [.z1] ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
          rw [(isUnitaryOp_evalSU4List [.z1]).norm_map]
        have he3 : ⟪eVec 3, evalSU4List [.z1] ψ⟫_ℂ = ⟪eVec 3, ψ⟫_ℂ := by
          have hunit := TwoQubitElemGate.z1.isUnitaryOp_evalOp (eVec 3) ψ
          rw [z1_twoQubitBasisE3_and_E2.1] at hunit
          simpa [evalSU4List, evalSU4Factor] using hunit
        rw [norm_sq_eq_sum_twoQubitBasisE, norm_sq_eq_sum_twoQubitBasisE, Fin.sum_univ_four,
          Fin.sum_univ_four, he3] at hn1
        linarith
      · simp only [evalSU4List, evalSU4Factor, LinearMap.id_comp]
        rw [z1_twoQubitBasisE3_and_E2.2 ψ]
        have hR_pos : 0 < R := by
          by_contra hR0
          have hR_zero : R = 0 := le_antisymm (not_lt.mp hR0) (Real.sqrt_nonneg _)
          nlinarith [hR_zero, hle, hR_sq, sq_nonneg ‖⟪eVec 0, ψ⟫_ℂ‖, sq_nonneg ‖⟪eVec 1, ψ⟫_ℂ‖]
        have _ha1_sq : ‖⟪eVec 1, ψ⟫_ℂ‖ ^ 2 ≤ (1 / 9 : ℝ) * R ^ 2 := by
          nlinarith [sq_nonneg ‖⟪eVec 0, ψ⟫_ℂ‖]
        have ha1 : ‖⟪eVec 1, ψ⟫_ℂ‖ ≤ (1 / 3 : ℝ) * R :=
          le_of_sq_le_sq (by nlinarith) (by positivity)
        have ha2 : ‖⟪eVec 2, ψ⟫_ℂ‖ ≤ R :=
          le_of_sq_le_sq (by nlinarith [sq_nonneg ‖⟪eVec 0, ψ⟫_ℂ‖, sq_nonneg ‖⟪eVec 1, ψ⟫_ℂ‖])
            hR_pos.le
        have htri : ‖((2 * Real.sqrt 2 / 3 : ℝ) : ℂ) * ⟪eVec 1, ψ⟫_ℂ -
            (1 / 3 : ℂ) * ⟪eVec 2, ψ⟫_ℂ‖ ≤ ((2 * Real.sqrt 2 + 3) / 9 : ℝ) * R := by
          calc ‖((2 * Real.sqrt 2 / 3 : ℝ) : ℂ) * ⟪eVec 1, ψ⟫_ℂ - (1 / 3 : ℂ) * ⟪eVec 2, ψ⟫_ℂ‖
              ≤ ‖((2 * Real.sqrt 2 / 3 : ℝ) : ℂ) * ⟪eVec 1, ψ⟫_ℂ‖ +
                  ‖(1 / 3 : ℂ) * ⟪eVec 2, ψ⟫_ℂ‖ := norm_sub_le _ _
            _ = (2 * Real.sqrt 2 / 3) * ‖⟪eVec 1, ψ⟫_ℂ‖ + (1 / 3) * ‖⟪eVec 2, ψ⟫_ℂ‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2 / 3)]
                norm_num
            _ ≤ (2 * Real.sqrt 2 / 3) * ((1 / 3) * R) + (1 / 3) * R := by gcongr
            _ = ((2 * Real.sqrt 2 + 3) / 9) * R := by ring
        have hsq_coef : ((2 * Real.sqrt 2 + 3) / 9 : ℝ) ^ 2 ≤ 8 / 9 := by
          have hs2_lt : Real.sqrt 2 ≤ 3 / 2 :=
            le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)
          have hsum_le : (2 * Real.sqrt 2 + 3) / 9 ≤ 6 / 9 := by linarith
          calc ((2 * Real.sqrt 2 + 3) / 9 : ℝ) ^ 2 ≤ (6 / 9 : ℝ) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hsum_le 2
            _ ≤ 8 / 9 := by norm_num
        calc ‖((2 * Real.sqrt 2 / 3 : ℝ) : ℂ) * ⟪eVec 1, ψ⟫_ℂ - (1 / 3 : ℂ) * ⟪eVec 2, ψ⟫_ℂ‖ ^ 2
            ≤ (((2 * Real.sqrt 2 + 3) / 9) * R) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ = ((2 * Real.sqrt 2 + 3) / 9) ^ 2 * R ^ 2 := by ring
          _ ≤ (8 / 9) * R ^ 2 := mul_le_mul_of_nonneg_right hsq_coef (sq_nonneg R)
  obtain ⟨fsA, hlenA, hfixA, he3A, hnormA, hleA⟩ := hstepA
  let ψ₁ := evalSU4List fsA ψ
  let β₀ := ⟪eVec 0, ψ₁⟫_ℂ
  let β₁ := ⟪eVec 1, ψ₁⟫_ℂ
  let β₂ := ⟪eVec 2, ψ₁⟫_ℂ
  let t₁ : ℂ := ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) * β₂
  have ht1_sq : ‖t₁‖ ^ 2 = (1 / 8 : ℝ) * ‖β₂‖ ^ 2 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [t₁, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.sqrt 2)), mul_pow, div_pow,
      hs2]
    ring
  have ht0_arg : 0 ≤ ‖β₀‖ ^ 2 + ‖β₁‖ ^ 2 - ‖t₁‖ ^ 2 := by linarith
  let t₀ : ℂ := ((Real.sqrt (‖β₀‖ ^ 2 + ‖β₁‖ ^ 2 - ‖t₁‖ ^ 2) : ℝ) : ℂ)
  have ht_norm : ‖β₀‖ ^ 2 + ‖β₁‖ ^ 2 = ‖t₀‖ ^ 2 + ‖t₁‖ ^ 2 := by
    simp only [t₀, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt ht0_arg]
    ring
  obtain ⟨u₁, _hu₁0, hu₁1⟩ := exists_unitQuat_map_pair β₀ β₁ t₀ t₁ ht_norm
  let ψ₂ := embedTwoQubitV2 u₁ ψ₁
  have hψ₂_coords : ⟪eVec 1, ψ₂⟫_ℂ = t₁ ∧ ⟪eVec 2, ψ₂⟫_ℂ = β₂ ∧
      ⟪eVec 3, ψ₂⟫_ℂ = ⟪eVec 3, ψ⟫_ℂ := by
    refine ⟨?_, ?_, ?_⟩
    · simp [ψ₂, embedTwoQubitV2_apply, inner_add_right, inner_smul_right, inner_twoQubitBasisE,
        β₀, β₁, hu₁1]
    · simp [ψ₂, embedTwoQubitV2_apply, inner_add_right, inner_smul_right, inner_twoQubitBasisE, β₂]
    · simp [ψ₂, embedTwoQubitV2_apply, inner_add_right, inner_smul_right, inner_twoQubitBasisE,
        ψ₁, he3A]
  let ψ₃ := TwoQubitElemGate.z1.evalOp ψ₂
  have hψ₃_e2 : ⟪eVec 2, ψ₃⟫_ℂ = 0 := by
    dsimp [ψ₃]
    rw [z1_twoQubitBasisE3_and_E2.2 ψ₂, hψ₂_coords.1, hψ₂_coords.2.1]
    dsimp [t₁]
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    push_cast
    field_simp [h2]
    ring
  have hψ₃_e3 : ⟪eVec 3, ψ₃⟫_ℂ = ⟪eVec 3, ψ⟫_ℂ := by
    dsimp [ψ₃]
    have hunit := TwoQubitElemGate.z1.isUnitaryOp_evalOp (eVec 3) ψ₂
    rw [z1_twoQubitBasisE3_and_E2.1] at hunit
    exact hunit.trans hψ₂_coords.2.2
  have hψ₃_01 : ‖⟪eVec 0, ψ₃⟫_ℂ‖ ^ 2 + ‖⟪eVec 1, ψ₃⟫_ℂ‖ ^ 2 = ‖(R : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 := by
    have hn : ‖ψ₃‖ ^ 2 = ‖ψ₁‖ ^ 2 := by
      dsimp [ψ₃, ψ₂]
      rw [TwoQubitElemGate.z1.isUnitaryOp_evalOp.norm_map,
        (isUnitaryOp_embedTwoQubitV2 u₁).norm_map]
    rw [norm_sq_eq_sum_twoQubitBasisE, norm_sq_eq_sum_twoQubitBasisE, Fin.sum_univ_four,
      Fin.sum_univ_four, show ⟪twoQubitBasisE 2, ψ₃⟫_ℂ = 0 from hψ₃_e2,
      show ⟪twoQubitBasisE 3, ψ₃⟫_ℂ = ⟪eVec 3, ψ⟫_ℂ from hψ₃_e3,
      show ⟪twoQubitBasisE 3, ψ₁⟫_ℂ = ⟪eVec 3, ψ⟫_ℂ from he3A] at hn
    have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
    rw [Complex.norm_real, Real.norm_of_nonneg hR_nn, norm_zero, zero_pow (by norm_num), add_zero]
    rw [norm_zero, zero_pow (by norm_num), add_zero] at hn
    dsimp only [eVec, ψ₁] at hnormA ⊢
    linarith
  obtain ⟨u₂, hu₂0, hu₂1⟩ := exists_unitQuat_map_pair ⟪eVec 0, ψ₃⟫_ℂ ⟪eVec 1, ψ₃⟫_ℂ (R : ℂ) 0
    hψ₃_01
  refine ⟨fsA ++ [.v2 u₁, .z1, .v2 u₂], by simp; omega, fun f hf ↦ ?_, ?_⟩
  · rcases List.mem_append.mp hf with hf | hf
    · exact hfixA f hf
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> trivial
  · rw [evalSU4List_append]
    change embedTwoQubitV2 u₂ ψ₃ = _
    rw [embedTwoQubitV2_apply, hu₂0, hu₂1, hψ₃_e2, hψ₃_e3, zero_smul, add_zero, zero_smul,
      add_zero]

private lemma exists_c4_to_e0 {ψ : Qubits 2} (hψ : ‖ψ‖ = 1) :
    ∃ fs : List SU4Factor, fs.length ≤ 9 ∧ evalSU4List fs ψ = eVec 0 := by
  obtain ⟨fs₁, hlen₁, _, hfs₁⟩ := exists_e3_to_e0 ψ
  let φ := TwoQubitElemGate.z0.evalOp (evalSU4List fs₁ ψ)
  have hφ_e3 : ⟪eVec 3, φ⟫_ℂ = 0 := by
    dsimp [φ]
    rw [hfs₁, map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right,
      z0_inner_twoQubitBasisE3.1, z0_inner_twoQubitBasisE3.2, mul_zero, mul_zero, add_zero]
  have hφ_norm : ‖φ‖ = 1 := by
    dsimp [φ]
    rw [TwoQubitElemGate.z0.isUnitaryOp_evalOp.norm_map, (isUnitaryOp_evalSU4List fs₁).norm_map,
      hψ]
  obtain ⟨fs₂, hlen₂, _, hfs₂⟩ := exists_e3_to_e0 φ
  have hR₂ : Real.sqrt (‖⟪eVec 0, φ⟫_ℂ‖ ^ 2 + ‖⟪eVec 1, φ⟫_ℂ‖ ^ 2 + ‖⟪eVec 2, φ⟫_ℂ‖ ^ 2) = 1 := by
    have hsq := norm_sq_eq_sum_twoQubitBasisE φ
    rw [hφ_norm, one_pow, Fin.sum_univ_four, hφ_e3, norm_zero, zero_pow (by norm_num),
      add_zero] at hsq
    rw [← hsq, Real.sqrt_one]
  refine ⟨fs₁ ++ [.z0] ++ fs₂, by simp; omega, ?_⟩
  rw [evalSU4List_append, evalSU4List_append]
  change evalSU4List fs₂ φ = eVec 0
  rw [hfs₂, hR₂, hφ_e3]
  simp

private lemma exists_su4_factor_list {U : Qubits 2 →ₗ[ℂ] Qubits 2}
    (hU : IsUnitaryOp U) (hdet : (matTwoQubitE U).det = 1) :
    ∃ fs : List SU4Factor, fs.length ≤ 27 ∧ evalSU4List fs = U := by
  have he3_norm : ‖eVec 3‖ = 1 := norm_twoQubitBasisE 3
  have hUe3_norm : ‖U (eVec 3)‖ = 1 := by rw [hU.norm_map, he3_norm]
  obtain ⟨fs₁, hlen₁, hfs₁⟩ := exists_c4_to_e0 hUe3_norm
  obtain ⟨fs₀, hlen₀, hfs₀⟩ := exists_c4_to_e0 he3_norm
  let g₁ := fs₁ ++ invSU4List fs₀
  have hlen_g₁ : g₁.length ≤ 18 := by simp [g₁, length_invSU4List]; omega
  let U₁ := evalSU4List g₁ ∘ₗ U
  have hU₁_unit : IsUnitaryOp U₁ := (isUnitaryOp_evalSU4List g₁).comp hU
  have hU₁_det : (matTwoQubitE U₁).det = 1 := by
    rw [matTwoQubitE_comp, Matrix.det_mul, det_matTwoQubitE_evalSU4List, hdet, one_mul]
  have hU₁_e3 : U₁ (eVec 3) = eVec 3 := by
    dsimp [U₁, g₁]
    rw [evalSU4List_append, LinearMap.comp_apply, hfs₁, ← hfs₀, ← LinearMap.comp_apply,
      evalSU4List_inv_left, LinearMap.id_apply]
  have he2_e3 : ⟪eVec 3, eVec 2⟫_ℂ = 0 := by simp [inner_twoQubitBasisE]
  have hU₁e2_e3 : ⟪eVec 3, U₁ (eVec 2)⟫_ℂ = 0 := by
    rw [← hU₁_e3, hU₁_unit, he2_e3]
  have he2_norm : ‖eVec 2‖ = 1 := norm_twoQubitBasisE 2
  have hU₁e2_norm : ‖U₁ (eVec 2)‖ = 1 := by rw [hU₁_unit.norm_map, he2_norm]
  obtain ⟨hs₁, hlens₁, hfixs₁, hhs₁⟩ := exists_e3_to_e0 (U₁ (eVec 2))
  obtain ⟨hs₀, hlens₀, hfixs₀, hhs₀⟩ := exists_e3_to_e0 (eVec 2)
  have hhs₁_eq : evalSU4List hs₁ (U₁ (eVec 2)) = eVec 0 := by
    have hsq := norm_sq_eq_sum_twoQubitBasisE (U₁ (eVec 2))
    rw [hU₁e2_norm, one_pow, Fin.sum_univ_four, hU₁e2_e3, norm_zero, zero_pow (by norm_num),
      add_zero] at hsq
    rw [hhs₁, hU₁e2_e3, ← hsq, Real.sqrt_one]; simp
  have hhs₀_eq : evalSU4List hs₀ (eVec 2) = eVec 0 := by
    have hsq := norm_sq_eq_sum_twoQubitBasisE (eVec 2)
    rw [he2_norm, one_pow, Fin.sum_univ_four, he2_e3, norm_zero, zero_pow (by norm_num),
      add_zero] at hsq
    rw [hhs₀, he2_e3, ← hsq, Real.sqrt_one]; simp
  let g₂ := hs₁ ++ invSU4List hs₀
  have hlen_g₂ : g₂.length ≤ 8 := by simp [g₂, length_invSU4List]; omega
  have hfix_g₂ : ∀ f ∈ g₂, FixesE3 f := fun f hf ↦ by
    rcases List.mem_append.mp hf with hf | hf
    · exact hfixs₁ f hf
    · exact fixesE3_invSU4List hfixs₀ f hf
  let U₂ := evalSU4List g₂ ∘ₗ U₁
  have hU₂_unit : IsUnitaryOp U₂ := (isUnitaryOp_evalSU4List g₂).comp hU₁_unit
  have hU₂_det : (matTwoQubitE U₂).det = 1 := by
    rw [matTwoQubitE_comp, Matrix.det_mul, det_matTwoQubitE_evalSU4List, hU₁_det, one_mul]
  have hU₂_e3 : U₂ (eVec 3) = eVec 3 := by
    dsimp [U₂]; rw [hU₁_e3, evalSU4List_eVec3_of_fixesE3 hfix_g₂]
  have hU₂_e2 : U₂ (eVec 2) = eVec 2 := by
    dsimp [U₂, g₂]
    rw [evalSU4List_append, LinearMap.comp_apply, hhs₁_eq, ← hhs₀_eq, ← LinearMap.comp_apply,
      evalSU4List_inv_left, LinearMap.id_apply]
  have hU₂_row2 : ∀ j : Fin 2, ⟪eVec 2, U₂ (eVec ⟨j.val, by omega⟩)⟫_ℂ = 0 := fun j ↦ by
    rw [← hU₂_e2, hU₂_unit, inner_twoQubitBasisE]; fin_cases j <;> simp
  have hU₂_row3 : ∀ j : Fin 2, ⟪eVec 3, U₂ (eVec ⟨j.val, by omega⟩)⟫_ℂ = 0 := fun j ↦ by
    rw [← hU₂_e3, hU₂_unit, inner_twoQubitBasisE]; fin_cases j <;> simp
  let M₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    fun i j ↦ matTwoQubitE U₂ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  have hmatE_block : ∀ i j : Fin 4, matTwoQubitE U₂ i j =
      if h : i.val < 2 ∧ j.val < 2 then M₂ ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
      else if i = j then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · simp [matTwoQubitE_apply, hU₂_e2, inner_twoQubitBasisE]
    · simp [matTwoQubitE_apply, hU₂_e3, inner_twoQubitBasisE]
    · rfl
    · rfl
    · simp [matTwoQubitE_apply, hU₂_e2, inner_twoQubitBasisE]
    · simp [matTwoQubitE_apply, hU₂_e3, inner_twoQubitBasisE]
    · simpa [matTwoQubitE_apply] using hU₂_row2 0
    · simpa [matTwoQubitE_apply] using hU₂_row2 1
    · simp [matTwoQubitE_apply, hU₂_e2]
    · simp [matTwoQubitE_apply, hU₂_e3, inner_twoQubitBasisE]
    · simpa [matTwoQubitE_apply] using hU₂_row3 0
    · simpa [matTwoQubitE_apply] using hU₂_row3 1
    · simp [matTwoQubitE_apply, hU₂_e2, inner_twoQubitBasisE]
    · simp [matTwoQubitE_apply, hU₂_e3]
  have hM₂_unit : M₂.conjTranspose * M₂ = 1 := by
    have h4 := conjTranspose_mul_matTwoQubitE hU₂_unit
    ext i j
    have hij := congrFun (congrFun h4 ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_four,
      Fin.sum_univ_two] at hij ⊢
    rw [hmatE_block 2 ⟨i.val, by omega⟩, hmatE_block 2 ⟨j.val, by omega⟩,
      hmatE_block 3 ⟨i.val, by omega⟩, hmatE_block 3 ⟨j.val, by omega⟩] at hij
    fin_cases i <;> fin_cases j <;> simpa [M₂] using hij
  have hM₂_det : M₂ 0 0 * M₂ 1 1 - M₂ 0 1 * M₂ 1 0 = 1 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four] at hU₂_det
    simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.isValue, Fin.succAbove,
      hmatE_block] at hU₂_det
    norm_num at hU₂_det
    exact hU₂_det
  obtain ⟨u₃, hu₃⟩ := UnitQuat.exists_of_unitary_det_one M₂ hM₂_unit hM₂_det
  have hU₂_eq : U₂ = embedTwoQubitV2 u₃ := by
    refine eq_of_matTwoQubitE_eq ?_
    ext i j
    rw [hmatE_block i j]
    fin_cases i <;> fin_cases j <;>
      simp [matTwoQubitE_apply, embedTwoQubitV2_apply, inner_add_right, inner_smul_right,
        inner_twoQubitBasisE, hu₃]
  refine ⟨[.v2 u₃] ++ invSU4List g₂ ++ invSU4List g₁, by simp [length_invSU4List]; omega, ?_⟩
  rw [evalSU4List_append, evalSU4List_append]
  calc evalSU4List (invSU4List g₁) ∘ₗ evalSU4List (invSU4List g₂) ∘ₗ embedTwoQubitV2 u₃
      = evalSU4List (invSU4List g₁) ∘ₗ (evalSU4List (invSU4List g₂) ∘ₗ evalSU4List g₂) ∘ₗ U₁ := by
        rw [← hU₂_eq]; rfl
    _ = (evalSU4List (invSU4List g₁) ∘ₗ evalSU4List g₁) ∘ₗ U := by
        rw [evalSU4List_inv_left, LinearMap.id_comp]; rfl
    _ = U := by rw [evalSU4List_inv_left, LinearMap.id_comp]

private lemma exists_phase_det_matTwoQubitE_eq_one {U : Qubits 2 →ₗ[ℂ] Qubits 2}
    (hU : IsUnitaryOp U) :
    ∃ θ : ℝ, IsUnitaryOp (Complex.exp ((-θ) * Complex.I) • U) ∧
      (matTwoQubitE (Complex.exp ((-θ) * Complex.I) • U)).det = 1 := by
  let d := (matTwoQubitE U).det
  have hd_norm : d.re ^ 2 + d.im ^ 2 = 1 := by
    have h1 := congrArg Matrix.det (conjTranspose_mul_matTwoQubitE hU)
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h1
    have hre := congrArg Complex.re h1
    simpa [d, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, sq] using hre
  have ha_le : -1 ≤ d.re ∧ d.re ≤ 1 :=
    ⟨by nlinarith [sq_nonneg d.im], by nlinarith [sq_nonneg d.im]⟩
  let α : ℝ := if 0 ≤ d.im then Real.arccos d.re else 2 * Real.pi - Real.arccos d.re
  have hcos : Real.cos α = d.re := by
    dsimp [α]; split_ifs
    · exact Real.cos_arccos ha_le.1 ha_le.2
    · rw [Real.cos_two_pi_sub, Real.cos_arccos ha_le.1 ha_le.2]
  have hsin : Real.sin α = d.im := by
    have hs : Real.sin (Real.arccos d.re) = |d.im| := by
      rw [Real.sin_arccos, show 1 - d.re ^ 2 = d.im ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    dsimp [α]; split_ifs with him
    · rw [hs, abs_of_nonneg him]
    · rw [show 2 * Real.pi - Real.arccos d.re = -(Real.arccos d.re) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_neg, hs, abs_of_neg (not_le.mp him), neg_neg]
  have hexp_d : Complex.exp ((α : ℂ) * Complex.I) = d := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    exact Complex.re_add_im d
  refine ⟨α / 4, fun ψ φ ↦ ?_, ?_⟩
  · simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, hU ψ φ, ← mul_assoc]
    have hnorm1 : Complex.exp (-((α / 4 : ℝ) : ℂ) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp (-((α / 4 : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_conj]
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [hnorm1, one_mul]
  · have hmat_smul : matTwoQubitE (Complex.exp (-((α / 4 : ℝ) : ℂ) * Complex.I) • U) =
        Complex.exp (-((α / 4 : ℝ) : ℂ) * Complex.I) • matTwoQubitE U := by
      ext i j; simp [matTwoQubitE_apply, inner_smul_right]
    rw [hmat_smul, Matrix.det_smul, Fintype.card_fin]
    change (Complex.exp (-((α / 4 : ℝ) : ℂ) * Complex.I)) ^ 4 * d = 1
    rw [← Complex.exp_nat_mul, ← hexp_d, ← Complex.exp_add]
    have hzero : (4 : ℕ) * (-((α / 4 : ℝ) : ℂ) * Complex.I) + (α : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [hzero, Complex.exp_zero]

/-! ### Section 2: Polynomial-Length Two-Qubit and Two-Local Synthesis Theorems -/

/-- **Polynomial-Length Synthesis over `TwoQubitElemGate`**: there exists `C₁ : ℕ` such that for
every unitary `U` on `Qubits 2` and `k : ℕ`, there exist `θ : ℝ` and `gs : List TwoQubitElemGate`
of length `≤ C₁ * (k + 1) ^ 3` with
`opNorm (U - exp(i θ) • evalTwoQubitElemGates gs) ≤ 1 / (k + 1)`. -/
theorem exists_twoQubitElemGates_approx :
    ∃ C₁ : ℕ, ∀ (U : Qubits 2 →ₗ[ℂ] Qubits 2), IsUnitaryOp U → ∀ k : ℕ,
      ∃ (θ : ℝ) (gs : List TwoQubitElemGate),
        gs.length ≤ C₁ * (k + 1) ^ 3 ∧
        opNorm (U - Complex.exp ((θ : ℂ) * Complex.I) • evalTwoQubitElemGates gs) ≤
          1 / ((k : ℝ) + 1) := by
  obtain ⟨C₀, hsu2⟩ := exists_su2Word_approx
  let C₁ : ℕ := 27 * (2 * C₀ * 27 ^ 3 + 1)
  refine ⟨C₁, fun U hU k ↦ ?_⟩
  obtain ⟨θ, hU'_unit, hU'_det⟩ := exists_phase_det_matTwoQubitE_eq_one hU
  obtain ⟨fs, hfs_len, hfs_eq⟩ := exists_su4_factor_list hU'_unit hU'_det
  let K : ℕ := 27 * (k + 1) - 1
  have hK_real : (K : ℝ) + 1 = 27 * ((k : ℝ) + 1) := by
    have hpos : 1 ≤ 27 * (k + 1) := by omega
    dsimp [K]; rw [Nat.cast_sub hpos]; push_cast; ring
  have hK_nat : K + 1 = 27 * (k + 1) := by dsimp [K]; omega
  let stepLen : ℕ := 2 * C₀ * 27 ^ 3 * (k + 1) ^ 3 + 1
  have hstep_Factor : ∀ f : SU4Factor, ∃ gs_f : List TwoQubitElemGate,
      gs_f.length ≤ stepLen ∧
      opNorm (evalSU4Factor f - evalTwoQubitElemGates gs_f) ≤ 1 / (27 * ((k : ℝ) + 1)) := by
    intro f
    cases f with
    | z0 =>
      exact ⟨[.z0], by simp [stepLen],
        by rw [evalSU4Factor, evalTwoQubitElemGates_singleton, sub_self, opNorm_zero]; positivity⟩
    | z1 =>
      exact ⟨[.z1], by simp [stepLen],
        by rw [evalSU4Factor, evalTwoQubitElemGates_singleton, sub_self, opNorm_zero]; positivity⟩
    | v2 u =>
      obtain ⟨w, hw_len, hw_dist⟩ := hsu2 u K
      refine ⟨su2WordToElemGates w, ?_, ?_⟩
      · rw [length_su2WordToElemGates]
        rw [hK_nat] at hw_len
        calc 2 * w.length ≤ 2 * (C₀ * (27 * (k + 1)) ^ 3) := Nat.mul_le_mul_left 2 hw_len
          _ ≤ stepLen := by dsimp [stepLen]; linarith
      · rw [evalSU4Factor, evalTwoQubitElemGates_su2Word, ← hK_real]
        exact (opNorm_embedTwoQubitV2_sub_le u (evalSU2Word w)).trans hw_dist
  have hlist_approx : ∀ L : List SU4Factor, ∃ gs : List TwoQubitElemGate,
      gs.length ≤ L.length * stepLen ∧
      opNorm (evalSU4List L - evalTwoQubitElemGates gs) ≤
        (L.length : ℝ) * (1 / (27 * ((k : ℝ) + 1))) := by
    intro L
    induction L with
    | nil =>
      exact ⟨[], by simp, by simp [evalSU4List]⟩
    | cons f L ih =>
      obtain ⟨gs_f, hlen_f, herr_f⟩ := hstep_Factor f
      obtain ⟨gs_L, hlen_L, herr_L⟩ := ih
      refine ⟨gs_f ++ gs_L, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons]
        rw [Nat.succ_mul]
        omega
      · simp only [evalSU4List, evalTwoQubitElemGates_append, List.length_cons, Nat.cast_add,
          Nat.cast_one]
        have hsplit : evalSU4List L ∘ₗ evalSU4Factor f -
            evalTwoQubitElemGates gs_L ∘ₗ evalTwoQubitElemGates gs_f =
            (evalSU4List L - evalTwoQubitElemGates gs_L) ∘ₗ evalSU4Factor f +
              evalTwoQubitElemGates gs_L ∘ₗ (evalSU4Factor f - evalTwoQubitElemGates gs_f) := by
          ext ψ x; simp [LinearMap.comp_apply, sub_add_sub_cancel]
        rw [hsplit]
        have h1 : opNorm ((evalSU4List L - evalTwoQubitElemGates gs_L) ∘ₗ evalSU4Factor f) ≤
            opNorm (evalSU4List L - evalTwoQubitElemGates gs_L) := by
          have hu_f : IsUnitaryOp (evalSU4Factor f) := by
            simpa [evalSU4List] using isUnitaryOp_evalSU4List [f]
          calc _ ≤ opNorm (evalSU4List L - evalTwoQubitElemGates gs_L) *
                opNorm (evalSU4Factor f) := opNorm_comp_le _ _
            _ ≤ opNorm (evalSU4List L - evalTwoQubitElemGates gs_L) * 1 :=
                mul_le_mul_of_nonneg_left hu_f.opNorm_le_one (opNorm_nonneg _)
            _ = _ := mul_one _
        have h2 : opNorm (evalTwoQubitElemGates gs_L ∘ₗ
            (evalSU4Factor f - evalTwoQubitElemGates gs_f)) ≤
            opNorm (evalSU4Factor f - evalTwoQubitElemGates gs_f) := by
          calc _ ≤ opNorm (evalTwoQubitElemGates gs_L) *
                opNorm (evalSU4Factor f - evalTwoQubitElemGates gs_f) := opNorm_comp_le _ _
            _ ≤ 1 * opNorm (evalSU4Factor f - evalTwoQubitElemGates gs_f) :=
                mul_le_mul_of_nonneg_right (isUnitaryOp_evalTwoQubitElemGates gs_L).opNorm_le_one
                  (opNorm_nonneg _)
            _ = _ := one_mul _
        calc _ ≤ opNorm ((evalSU4List L - evalTwoQubitElemGates gs_L) ∘ₗ evalSU4Factor f) +
                opNorm (evalTwoQubitElemGates gs_L ∘ₗ
                  (evalSU4Factor f - evalTwoQubitElemGates gs_f)) := opNorm_add_le _ _
          _ ≤ (L.length : ℝ) * (1 / (27 * ((k : ℝ) + 1))) + 1 / (27 * ((k : ℝ) + 1)) :=
              by linarith
          _ = ((L.length : ℝ) + 1) * (1 / (27 * ((k : ℝ) + 1))) := by ring
  obtain ⟨gs, hgs_len, hgs_err⟩ := hlist_approx fs
  refine ⟨θ, gs, ?_, ?_⟩
  · have h1_le : 1 ≤ (k + 1) ^ 3 := Nat.one_le_pow 3 (k + 1) (Nat.succ_pos k)
    calc gs.length ≤ fs.length * stepLen := hgs_len
      _ ≤ 27 * stepLen := Nat.mul_le_mul_right stepLen hfs_len
      _ = 27 * (2 * C₀ * 27 ^ 3 * (k + 1) ^ 3 + 1) := rfl
      _ ≤ 27 * (2 * C₀ * 27 ^ 3 * (k + 1) ^ 3 + (k + 1) ^ 3) := by omega
      _ = C₁ * (k + 1) ^ 3 := by dsimp [C₁]; ring
  · rw [hfs_eq] at hgs_err
    have hU_eq : U - Complex.exp ((θ : ℂ) * Complex.I) • evalTwoQubitElemGates gs =
        Complex.exp ((θ : ℂ) * Complex.I) •
          (Complex.exp (-(θ : ℂ) * Complex.I) • U - evalTwoQubitElemGates gs) := by
      rw [smul_sub, smul_smul, ← Complex.exp_add]
      have hz : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
      rw [hz, Complex.exp_zero, one_smul]
    rw [hU_eq, opNorm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hfs_real : (fs.length : ℝ) ≤ 27 := by exact_mod_cast hfs_len
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc opNorm (Complex.exp (-(θ : ℂ) * Complex.I) • U - evalTwoQubitElemGates gs)
        ≤ (fs.length : ℝ) * (1 / (27 * ((k : ℝ) + 1))) := hgs_err
      _ ≤ 27 * (1 / (27 * ((k : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hfs_real (by positivity)
      _ = 1 / ((k : ℝ) + 1) := by field_simp [hk_pos.ne']

end SU4Decomposition

/-- **Exact-Length Synthesis over `TwoQubitElemGate`**: padding with `TwoQubitElemGate.id` yields
exact length `C₁ * (k + 1) ^ 3`. -/
theorem exists_twoQubitElemGates_approx_exact :
    ∃ C₁ : ℕ, 0 < C₁ ∧ ∀ (U : Qubits 2 →ₗ[ℂ] Qubits 2), IsUnitaryOp U → ∀ k : ℕ,
      ∃ (θ : ℝ) (gs : List TwoQubitElemGate),
        gs.length = C₁ * (k + 1) ^ 3 ∧
        opNorm (U - Complex.exp ((θ : ℂ) * Complex.I) • evalTwoQubitElemGates gs) ≤
          1 / ((k : ℝ) + 1) := by
  obtain ⟨C₁, h⟩ := exists_twoQubitElemGates_approx
  refine ⟨C₁ + 1, Nat.succ_pos C₁, fun U hU k ↦ ?_⟩
  obtain ⟨θ, gs, hlen, herr⟩ := h U hU k
  let target := (C₁ + 1) * (k + 1) ^ 3
  have hle : gs.length ≤ target := hlen.trans (Nat.mul_le_mul_right _ (Nat.le_succ C₁))
  let pad := List.replicate (target - gs.length) TwoQubitElemGate.id
  have heval_pad : evalTwoQubitElemGates pad = LinearMap.id := by
    dsimp [pad]
    generalize target - gs.length = m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, show TwoQubitElemGate.id :: List.replicate m .id =
        [.id] ++ List.replicate m .id from rfl, evalTwoQubitElemGates_append, ih,
        evalTwoQubitElemGates_singleton, TwoQubitElemGate.evalOp_id, LinearMap.id_comp]
  refine ⟨θ, gs ++ pad, by simp [pad]; omega, ?_⟩
  rw [evalTwoQubitElemGates_append, heval_pad, LinearMap.id_comp]
  exact herr

/-- **Polynomial-Length Two-Qubit `PhaseGateCode` Synthesis**: there exists `C₂ : ℕ` such that for
every unitary `U` on `Qubits 2` and `k : ℕ`, some list `gs : List PhaseGateCode` of length
`≤ C₂ * (k + 1) ^ 3` of well-formed two-qubit codes approximates `U` up to global phase within
operator-norm error `1 / (k + 1)`. -/
theorem exists_phaseGateCodes_approx_unitary_two :
    ∃ C₂ : ℕ, ∀ (U : Qubits 2 →ₗ[ℂ] Qubits 2), IsUnitaryOp U → ∀ k : ℕ,
      ∃ (θ : ℝ) (gs : List PhaseGateCode),
        gs.length ≤ C₂ * (k + 1) ^ 3 ∧
        (∀ g ∈ gs, g.WellFormed 2) ∧
        opNorm
            (U - Complex.exp ((θ : ℂ) * Complex.I) • (Circuit.ofPhaseCodes 2 gs).eval.toLinearMap) ≤
          1 / ((k : ℝ) + 1) := by
  obtain ⟨C₁, h⟩ := exists_twoQubitElemGates_approx
  refine ⟨5 * C₁, fun U hU k ↦ ?_⟩
  obtain ⟨θ, gs, hlen, herr⟩ := h U hU k
  rw [evalTwoQubitElemGates_eq_ofPhaseCodes] at herr
  refine ⟨θ, elemGatesToPhaseCodes gs, ?_, wellFormed_elemGatesToPhaseCodes gs, herr⟩
  calc (elemGatesToPhaseCodes gs).length ≤ 5 * gs.length := length_elemGatesToPhaseCodes_le gs
    _ ≤ 5 * (C₁ * (k + 1) ^ 3) := Nat.mul_le_mul_left 5 hlen
    _ = (5 * C₁) * (k + 1) ^ 3 := by ring

private def remapWire {n : ℕ} (ι : Fin 2 ↪ Fin n) (w : ℕ) : ℕ :=
  if w = 0 then (ι 0).val else (ι 1).val

private def remapPhaseCode {n : ℕ} (ι : Fin 2 ↪ Fin n) : PhaseGateCode → PhaseGateCode
  | (p, b, t, cs) => (p, b, remapWire ι t, cs.map (remapWire ι))

private lemma liftLocalOp_elemGate_toPhaseCodes {n : ℕ} (ι : Fin 2 ↪ Fin n)
    (g : TwoQubitElemGate) :
    (∀ c ∈ g.toPhaseCodes.map (remapPhaseCode ι), c.WellFormed n) ∧
    (Circuit.ofPhaseCodes n (g.toPhaseCodes.map (remapPhaseCode ι))).eval.toLinearMap =
      liftLocalOp ι g.evalOp := by
  have h0_lt : (ι 0).val < n := (ι 0).isLt
  have h1_lt : (ι 1).val < n := (ι 1).isLt
  have h01_ne : (ι 0).val ≠ (ι 1).val := fun h ↦
    (show (0 : Fin 2) ≠ 1 by decide) (ι.injective (Fin.ext h))
  have hsingle : ∀ c ∈ ([((false, true, 0, []) : PhaseGateCode), (false, true, 1, []),
      (true, false, 0, []), (true, false, 1, []), (true, false, 1, [0]),
      (true, true, 1, [0])] : List PhaseGateCode),
      (remapPhaseCode ι c).WellFormed n ∧
      (Circuit.ofPhaseCodes n [remapPhaseCode ι c]).eval.toLinearMap =
        liftLocalOp ι (Circuit.ofPhaseCodes 2 [c]).eval.toLinearMap := by
    intro c hc
    have hket_eq : ((Circuit.ofPhaseCodes n [remapPhaseCode ι c]).eval.toLinearMap =
        liftLocalOp ι (Circuit.ofPhaseCodes 2 [c]).eval.toLinearMap) ↔
        ∀ z : Fin n → Bool,
          (Circuit.ofPhaseCodes n [remapPhaseCode ι c]).eval (ket z) =
            liftLocalOp ι (Circuit.ofPhaseCodes 2 [c]).eval.toLinearMap (ket z) :=
      ⟨fun h z ↦ congrFun (congrArg DFunLike.coe h) (ket z), fun h ↦ by
        ext ψ x
        conv_lhs => rw [← ket_sum_repr_synth ψ]
        conv_rhs => rw [← ket_sum_repr_synth ψ]
        simp only [map_sum, map_smul, LinearEquiv.coe_toLinearMap,
          LinearIsometryEquiv.coe_toLinearEquiv, h]⟩
    have hpatch_upd : ∀ (z : Fin n → Bool) (w : Fin 2) (b : Bool),
        patchBits ι z (Function.update (z ∘ ι) w b) = Function.update z (ι w) b := fun z w b ↦ by
      ext r
      by_cases hr : r ∈ Set.range ι
      · obtain ⟨j, rfl⟩ := hr
        rw [patchBits_apply_emb]
        fin_cases w <;> fin_cases j <;>
          simp [show ι 1 ≠ ι 0 from fun h ↦
            (show (1 : Fin 2) ≠ 0 by decide) (ι.injective h),
            show ι 0 ≠ ι 1 from fun h ↦ (show (0 : Fin 2) ≠ 1 by decide) (ι.injective h)]
      · rw [patchBits_apply_of_notMem_range ι z _ hr,
          Function.update_of_ne fun h ↦ hr ⟨w, h.symm⟩]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by simp [remapPhaseCode, remapWire, PhaseGateCode.WellFormed, GateCode.WellFormed,
          h0_lt], hket_eq.mpr fun z ↦ ?_⟩
      obtain ⟨p, hp⟩ : ∃ p, GateCode.toPlacedGate? n (true, (ι 0).val, []) = some p :=
        Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨h0_lt, rfl⟩)
      have hlhs : (Circuit.ofPhaseCodes n [remapPhaseCode ι (false, true, 0, [])]).eval (ket z) =
          p.eval (ket z) := by
        simp [remapPhaseCode, remapWire, Circuit.ofPhaseCodes, PhaseGateCode.toPlacedGate?, hp]
      have hrhs : (Circuit.ofPhaseCodes 2 [(false, true, 0, [])]).eval (ket (z ∘ ι)) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update (z ∘ ι) 0 false) +
            ((if (z ∘ ι) 0 then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
              ket (Function.update (z ∘ ι) 0 true) := eval_single_hadamard_two 0 (z ∘ ι)
      rw [hlhs, GateCode.eval_toPlacedGate_hadamard_ket hp h0_lt z, Fintype.sum_bool,
        liftLocalOp_ket_cslib, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
        hrhs]
      simp only [Fin.eta, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul,
        Function.comp_apply, inner_add_right, inner_smul_right, inner_ket_ket, add_smul,
        Finset.sum_add_distrib, mul_ite, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, hpatch_upd z 0]
      module
    · refine ⟨by simp [remapPhaseCode, remapWire, PhaseGateCode.WellFormed, GateCode.WellFormed,
          h1_lt], hket_eq.mpr fun z ↦ ?_⟩
      obtain ⟨p, hp⟩ : ∃ p, GateCode.toPlacedGate? n (true, (ι 1).val, []) = some p :=
        Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨h1_lt, rfl⟩)
      have hlhs : (Circuit.ofPhaseCodes n [remapPhaseCode ι (false, true, 1, [])]).eval (ket z) =
          p.eval (ket z) := by
        simp [remapPhaseCode, remapWire, Circuit.ofPhaseCodes, PhaseGateCode.toPlacedGate?, hp]
      have hrhs : (Circuit.ofPhaseCodes 2 [(false, true, 1, [])]).eval (ket (z ∘ ι)) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update (z ∘ ι) 1 false) +
            ((if (z ∘ ι) 1 then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
              ket (Function.update (z ∘ ι) 1 true) := eval_single_hadamard_two 1 (z ∘ ι)
      rw [hlhs, GateCode.eval_toPlacedGate_hadamard_ket hp h1_lt z, Fintype.sum_bool,
        liftLocalOp_ket_cslib, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
        hrhs]
      simp only [Fin.eta, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul,
        Function.comp_apply, inner_add_right, inner_smul_right, inner_ket_ket, add_smul,
        Finset.sum_add_distrib, mul_ite, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, hpatch_upd z 1]
      module
    · refine ⟨by simp [remapPhaseCode, remapWire, PhaseGateCode.WellFormed, h0_lt],
        hket_eq.mpr fun z ↦ ?_⟩
      let emb0 : Fin 1 ↪ Fin n := ⟨![ι 0], fun i j _ ↦ Subsingleton.elim i j⟩
      have hemb0 : emb0 0 = ι 0 := rfl
      have hrhs : (Circuit.ofPhaseCodes 2 [(true, false, 0, [])]).eval (ket (z ∘ ι)) =
          (if (z ∘ ι) 0 then Complex.I else 1) • ket (z ∘ ι) := eval_single_phase_two 0 (z ∘ ι)
      rw [liftLocalOp_ket_cslib, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv, hrhs]
      simp_rw [inner_smul_right, inner_ket_ket, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, patchBits_self, Function.comp_apply]
      have heq0 : Circuit.ofPhaseCodes n [remapPhaseCode ι (true, false, 0, [])] =
          [PlacedGate.ctrlPhase false emb0] := by
        simp [remapPhaseCode, remapWire, Circuit.ofPhaseCodes, PhaseGateCode.toPlacedGate?, h0_lt,
          emb0]
      rw [heq0, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval_ctrlPhase_ket]
      simp [Fin.forall_fin_one, hemb0]
    · refine ⟨by simp [remapPhaseCode, remapWire, PhaseGateCode.WellFormed, h1_lt],
        hket_eq.mpr fun z ↦ ?_⟩
      let emb1 : Fin 1 ↪ Fin n := ⟨![ι 1], fun i j _ ↦ Subsingleton.elim i j⟩
      have hemb1 : emb1 0 = ι 1 := rfl
      have hrhs : (Circuit.ofPhaseCodes 2 [(true, false, 1, [])]).eval (ket (z ∘ ι)) =
          (if (z ∘ ι) 1 then Complex.I else 1) • ket (z ∘ ι) := eval_single_phase_two 1 (z ∘ ι)
      rw [liftLocalOp_ket_cslib, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv, hrhs]
      simp_rw [inner_smul_right, inner_ket_ket, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, patchBits_self, Function.comp_apply]
      have heq1 : Circuit.ofPhaseCodes n [remapPhaseCode ι (true, false, 1, [])] =
          [PlacedGate.ctrlPhase false emb1] := by
        simp [remapPhaseCode, remapWire, Circuit.ofPhaseCodes, PhaseGateCode.toPlacedGate?, h1_lt,
          emb1]
      rw [heq1, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval_ctrlPhase_ket]
      simp [Fin.forall_fin_one, hemb1]
    · refine ⟨by simp [remapPhaseCode, remapWire, PhaseGateCode.WellFormed, h0_lt, h1_lt,
          Ne.symm h01_ne], hket_eq.mpr fun z ↦ ?_⟩
      let emb01 : Fin 2 ↪ Fin n := ⟨![ι 0, ι 1], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
      have he0 : emb01 0 = ι 0 := rfl
      have he1 : emb01 1 = ι 1 := rfl
      have hrhs := eval_single_ctrlPhase_two false (z ∘ ι)
      rw [liftLocalOp_ket_cslib, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv, hrhs]
      simp_rw [inner_smul_right, inner_ket_ket, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, patchBits_self, Function.comp_apply]
      have heq01 : Circuit.ofPhaseCodes n [remapPhaseCode ι (true, false, 1, [0])] =
          [PlacedGate.ctrlPhase false emb01] := by
        simp [remapPhaseCode, remapWire, Circuit.ofPhaseCodes, PhaseGateCode.toPlacedGate?,
          h0_lt, h1_lt, h01_ne, emb01]
      rw [heq01, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval_ctrlPhase_ket]
      by_cases hz0 : z (ι 0) <;> by_cases hz1 : z (ι 1) <;>
        simp [Fin.forall_fin_two, he0, he1, hz0, hz1]
    · refine ⟨by simp [remapPhaseCode, remapWire, PhaseGateCode.WellFormed, h0_lt, h1_lt,
          Ne.symm h01_ne], hket_eq.mpr fun z ↦ ?_⟩
      let emb01 : Fin 2 ↪ Fin n := ⟨![ι 0, ι 1], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
      have he0 : emb01 0 = ι 0 := rfl
      have he1 : emb01 1 = ι 1 := rfl
      have hrhs := eval_single_ctrlPhase_two true (z ∘ ι)
      rw [liftLocalOp_ket_cslib, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv, hrhs]
      simp_rw [inner_smul_right, inner_ket_ket, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, patchBits_self, Function.comp_apply]
      have heq01 : Circuit.ofPhaseCodes n [remapPhaseCode ι (true, true, 1, [0])] =
          [PlacedGate.ctrlPhase true emb01] := by
        simp [remapPhaseCode, remapWire, Circuit.ofPhaseCodes, PhaseGateCode.toPlacedGate?,
          h0_lt, h1_lt, h01_ne, emb01]
      rw [heq01, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval_ctrlPhase_ket]
      by_cases hz0 : z (ι 0) <;> by_cases hz1 : z (ι 1) <;>
        simp [Fin.forall_fin_two, he0, he1, hz0, hz1]
  have hmem := g.mem_basis_toPhaseCodes
  rw [g.evalOp_eq_ofPhaseCodes]
  generalize g.toPhaseCodes = cs at hmem ⊢
  induction cs with
  | nil =>
    have hnil : ∀ m : ℕ, (Circuit.ofPhaseCodes m []).eval.toLinearMap = LinearMap.id := fun m ↦ by
      ext ψ x; simp [Circuit.ofPhaseCodes]
    refine ⟨by simp, ?_⟩
    rw [List.map_nil, hnil n, hnil 2, liftLocalOp_id]
  | cons c cs ih =>
    obtain ⟨hwf_c, heq_c⟩ := hsingle c (hmem c List.mem_cons_self)
    obtain ⟨hwf_cs, heq_cs⟩ := ih (fun d hd ↦ hmem d (List.mem_cons_of_mem _ hd))
    refine ⟨fun d hd ↦ ?_, ?_⟩
    · simp only [List.map_cons, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hwf_c
      · exact hwf_cs d hd
    · have hcons_eval : ∀ (m : ℕ) (x : PhaseGateCode) (xs : List PhaseGateCode),
          (Circuit.ofPhaseCodes m (x :: xs)).eval.toLinearMap =
            (Circuit.ofPhaseCodes m xs).eval.toLinearMap ∘ₗ
              (Circuit.ofPhaseCodes m [x]).eval.toLinearMap := fun m x xs ↦ by
        ext ψ y
        rw [Circuit.ofPhaseCodes_cons]
        simp [Circuit.eval_append]
      rw [List.map_cons, hcons_eval n (remapPhaseCode ι c) (cs.map (remapPhaseCode ι)),
        hcons_eval 2 c cs, liftLocalOp_comp, heq_c, heq_cs]

/-- **Polynomial-Length Two-Local `PhaseGateCode` Synthesis on `Qubits n` (`2 ≤ n`)**: there exists
`C₂ : ℕ` such that for every `n ≥ 2`, every `2`-local unitary `U` on `Qubits n`, and every `k : ℕ`,
there exist `θ : ℝ`, distinct wires `q₁ ≠ q₂`, and `gs : List PhaseGateCode` of length
`≤ C₂ * (k + 1) ^ 3` of well-formed `n`-qubit codes approximating `U` up to `exp(i θ)` within
operator-norm error `1 / (k + 1)`. -/
theorem exists_phaseGateCodes_approx_localUnitary_two :
    ∃ C₂ : ℕ, ∀ {n : ℕ}, 2 ≤ n → ∀ (U : Qubits n →ₗ[ℂ] Qubits n), IsLocalUnitary 2 U → ∀ k : ℕ,
      ∃ (θ : ℝ) (q₁ q₂ : Fin n) (gs : List PhaseGateCode),
        q₁ ≠ q₂ ∧
        gs.length ≤ C₂ * (k + 1) ^ 3 ∧
        (∀ g ∈ gs, g.WellFormed n) ∧
        opNorm
            (U - Complex.exp ((θ : ℂ) * Complex.I) • (Circuit.ofPhaseCodes n gs).eval.toLinearMap) ≤
          1 / ((k : ℝ) + 1) := by
  obtain ⟨C₁, h⟩ := exists_twoQubitElemGates_approx
  refine ⟨5 * C₁, fun {n} hn U hU k ↦ ?_⟩
  obtain ⟨S, hcardS, hactsS⟩ := hU.2
  obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hcardS (by simpa using hn)
  have hactsT : ActsOn T U := actsOn_mono hST hactsS
  obtain ⟨k₀, ι₀, L₀, hι₀T, rfl⟩ := hactsT
  let ι : Fin 2 ↪ Fin n := (T.orderEmbOfFin hTcard).toEmbedding
  let σ : Fin k₀ ↪ Fin 2 :=
    { toFun := fun j ↦ (T.orderIsoOfFin hTcard).symm
        ⟨ι₀ j, hι₀T (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
      inj' := fun _ _ heq ↦
        ι₀.injective (congrArg Subtype.val ((T.orderIsoOfFin hTcard).symm.injective heq)) }
  have htrans : σ.trans ι = ι₀ :=
    Function.Embedding.ext fun j ↦ by
      change T.orderEmbOfFin hTcard (σ j) = ι₀ j
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val ((T.orderIsoOfFin hTcard).apply_symm_apply
        ⟨ι₀ j, hι₀T (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)
  let U₂ : Qubits 2 →ₗ[ℂ] Qubits 2 := liftLocalOp σ L₀
  have hU_eq : liftLocalOp ι₀ L₀ = liftLocalOp ι U₂ := by
    have hpatch_iff : ∀ {a b : ℕ} (α : Fin a ↪ Fin b) (x z : Fin b → Bool),
        patchBits α x (z ∘ α) = z ↔ ∀ r : Fin b, r ∉ Set.range α → x r = z r := fun α x z ↦ by
      refine ⟨fun hp r hr ↦ ?_, fun hp ↦ funext fun r ↦ ?_⟩
      · rw [← hp, patchBits_apply_of_notMem_range α x (z ∘ α) hr]
      · by_cases hr : r ∈ Set.range α
        · obtain ⟨j, rfl⟩ := hr; simp
        · rw [patchBits_apply_of_notMem_range α x (z ∘ α) hr, hp r hr]
    have hmat_eq : ∀ x z : Fin n → Bool,
        ⟪ket x, liftLocalOp ι₀ L₀ (ket z)⟫_ℂ = ⟪ket x, liftLocalOp ι U₂ (ket z)⟫_ℂ := fun x z ↦ by
      dsimp only [U₂]
      rw [inner_ket_liftLocalOp_ket_cslib, inner_ket_liftLocalOp_ket_cslib,
        inner_ket_liftLocalOp_ket_cslib]
      have hcomp_x : (x ∘ ι) ∘ σ = x ∘ ι₀ := by rw [← htrans]; rfl
      have hcomp_z : (z ∘ ι) ∘ σ = z ∘ ι₀ := by rw [← htrans]; rfl
      simp only [hpatch_iff]
      simp only [hcomp_x, hcomp_z]
      by_cases hp0 : ∀ r : Fin n, r ∉ Set.range ι₀ → x r = z r
      · have hp1 : ∀ r : Fin n, r ∉ Set.range ι → x r = z r := fun r hr ↦
          hp0 r fun ⟨i, hi⟩ ↦ hr ⟨σ i, by rw [← hi, ← htrans]; rfl⟩
        have hp2 : ∀ j : Fin 2, j ∉ Set.range σ → (x ∘ ι) j = (z ∘ ι) j := fun j hj ↦
          hp0 (ι j) fun ⟨i, hi⟩ ↦ hj ⟨i, ι.injective (by rw [← hi, ← htrans]; rfl)⟩
        simp only [eq_true hp0, eq_true hp1, eq_true hp2, ↓reduceIte]
      · simp only [eq_false hp0, ↓reduceIte]
        by_cases hp1 : ∀ r : Fin n, r ∉ Set.range ι → x r = z r
        · have hnot2 : ¬ ∀ j : Fin 2, j ∉ Set.range σ → (x ∘ ι) j = (z ∘ ι) j := fun hp2 ↦
            hp0 fun r hr ↦ by
              by_cases hrι : r ∈ Set.range ι
              · obtain ⟨j, rfl⟩ := hrι
                exact hp2 j fun ⟨i, hi⟩ ↦ hr ⟨i, by rw [← htrans]; exact congrArg ι hi⟩
              · exact hp1 r hrι
          simp only [eq_true hp1, eq_false hnot2, ↓reduceIte]
        · simp only [eq_false hp1, ↓reduceIte]
    ext ψ x
    conv_lhs => rw [← ket_sum_repr_synth ψ]
    conv_rhs => rw [← ket_sum_repr_synth ψ]
    simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← inner_ket_left x (liftLocalOp ι₀ L₀ (ket z)),
      ← inner_ket_left x (liftLocalOp ι U₂ (ket z)), hmat_eq x z]
  have hU₂_unit : IsUnitaryOp U₂ := by
    let D : Qubits 2 →ₗ[ℂ] Qubits 2 := U₂.adjoint ∘ₗ U₂ - LinearMap.id
    have hcomp : liftLocalOp ι D = 0 := by
      dsimp only [D]
      rw [liftLocalOp_sub, liftLocalOp_comp, ← liftLocalOp_adjoint, liftLocalOp_id, ← hU_eq,
        hU.1.adjoint_comp_self, sub_self]
    have hL0 : D = 0 := by
      ext ψ y
      conv_lhs => rw [← ket_sum_repr_synth ψ]
      simp only [map_sum, map_smul, LinearMap.zero_apply, WithLp.ofLp_zero, Pi.zero_apply]
      have hmat : ∀ y₁ y₂ : Fin 2 → Bool, ⟪ket y₁, D (ket y₂)⟫_ℂ = 0 := fun y₁ y₂ ↦ by
        have hz := inner_ket_liftLocalOp_ket_cslib ι D
          (patchBits ι (fun _ ↦ false) y₁) (patchBits ι (fun _ ↦ false) y₂)
        rw [hcomp] at hz
        simpa [patchBits_comp_emb, patchBits_patchBits] using hz.symm
      have hy : ∀ y₂ : Fin 2 → Bool, (D (ket y₂)).ofLp y = 0 :=
        fun y₂ ↦ by rw [← inner_ket_left]; exact hmat y y₂
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul, hy]
    have hadj : U₂.adjoint ∘ₗ U₂ = LinearMap.id := sub_eq_zero.mp hL0
    intro ψ φ
    rw [← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, hadj, LinearMap.id_apply]
  obtain ⟨θ, gs₂, hlen₂, herr₂⟩ := h U₂ hU₂_unit k
  let codes_n := (elemGatesToPhaseCodes gs₂).map (remapPhaseCode ι)
  have hlift_gs : ∀ L : List TwoQubitElemGate,
      (∀ c ∈ (elemGatesToPhaseCodes L).map (remapPhaseCode ι), c.WellFormed n) ∧
      (Circuit.ofPhaseCodes n ((elemGatesToPhaseCodes L).map (remapPhaseCode ι))).eval.toLinearMap =
        liftLocalOp ι (evalTwoQubitElemGates L) := by
    intro L
    induction L with
    | nil =>
      refine ⟨by simp, ?_⟩
      rw [evalTwoQubitElemGates_nil, liftLocalOp_id, elemGatesToPhaseCodes_nil]
      ext ψ x; simp [Circuit.ofPhaseCodes]
    | cons g L ih =>
      obtain ⟨hwf_g, heq_g⟩ := liftLocalOp_elemGate_toPhaseCodes ι g
      obtain ⟨hwf_L, heq_L⟩ := ih
      refine ⟨fun c hc ↦ ?_, ?_⟩
      · simp only [elemGatesToPhaseCodes_cons, List.map_append, List.mem_append] at hc
        rcases hc with hc | hc
        · exact hwf_g c hc
        · exact hwf_L c hc
      · have happ : ∀ (a b : List PhaseGateCode),
            (Circuit.ofPhaseCodes n (a ++ b)).eval.toLinearMap =
              (Circuit.ofPhaseCodes n b).eval.toLinearMap ∘ₗ
                (Circuit.ofPhaseCodes n a).eval.toLinearMap := fun a b ↦ by
          ext ψ x
          simp [Circuit.ofPhaseCodes, List.filterMap_append, Circuit.eval_append]
        rw [elemGatesToPhaseCodes_cons, List.map_append, happ, heq_g, heq_L,
          show g :: L = [g] ++ L from rfl, evalTwoQubitElemGates_append,
          evalTwoQubitElemGates_singleton, liftLocalOp_comp]
  obtain ⟨hwf_n, heq_n⟩ := hlift_gs gs₂
  refine ⟨θ, ι 0, ι 1, codes_n, fun h01 ↦ (show (0 : Fin 2) ≠ 1 by decide) (ι.injective h01),
    ?_, hwf_n, ?_⟩
  · dsimp [codes_n]
    rw [List.length_map]
    calc (elemGatesToPhaseCodes gs₂).length ≤ 5 * gs₂.length := length_elemGatesToPhaseCodes_le gs₂
      _ ≤ 5 * (C₁ * (k + 1) ^ 3) := Nat.mul_le_mul_left 5 hlen₂
      _ = (5 * C₁) * (k + 1) ^ 3 := by ring
  · rw [hU_eq, heq_n, ← liftLocalOp_smul, ← liftLocalOp_sub]
    exact (opNorm_liftLocalOp_le ι _).trans herr₂

private theorem exists_phaseGateCodes_approx_nonid_witness :
    ∃ (U : Qubits 2 →ₗ[ℂ] Qubits 2) (θ : ℝ) (gs : List PhaseGateCode),
      U ≠ LinearMap.id ∧ (∀ g ∈ gs, g.WellFormed 2) ∧
      opNorm
          (U - Complex.exp ((θ : ℂ) * Complex.I) • (Circuit.ofPhaseCodes 2 gs).eval.toLinearMap) ≤
        1 / 4 := by
  obtain ⟨_, h⟩ := exists_phaseGateCodes_approx_unitary_two
  have hne : cnotTwoOp ≠ LinearMap.id := fun heq ↦ by
    have h1 := congrFun (congrArg DFunLike.coe heq) (ket ![true, false])
    rw [cnotTwoOp_ket] at h1
    have hflip : bitFlip 1 (![true, false] : Fin 2 → Bool) = ![true, true] := by
      ext r; fin_cases r
      · simp [bitFlip_ne _ (by decide : (0 : Fin 2) ≠ 1)]
      · simp [bitFlip_same]
    have hval := congrArg (fun ψ : Qubits 2 ↦ ψ.ofLp ![true, true]) h1
    simp [hflip, ket_apply] at hval
  obtain ⟨θ, gs, _, hwf, herr⟩ := h cnotTwoOp isUnitaryOp_cnotTwoOp 3
  norm_num at herr
  exact ⟨cnotTwoOp, θ, gs, hne, hwf, herr⟩

end PaperLib.Quantum
