/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Pentagon

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Filter

/-!
# Quantum 6j orthogonality, naturality, and Biedenharn–Elliott recoupling sums

This module develops finite-sum and linear-algebraic interoperability for the generic-parameter
`U_q(sl₂)` six-weight recoupling (`F`-matrix) entries `TauCeti.UqSl2.sixJ` and
`TauCeti.UqSl2.invSixJ` and the fourfold recoupling intertwiner `TauCeti.UqSl2.quadRecouplingHom`.
All proofs use only standard Lean axioms.

## Main declarations

* Channel membership, boundary uniqueness, and cardinality equality:
  `Algebra.QuantumSixJInterop.mem_leftSixJChannel_iff`,
  `Algebra.QuantumSixJInterop.mem_rightSixJChannel_iff`,
  `Algebra.QuantumSixJInterop.leftSixJChannel_add_mem`,
  `Algebra.QuantumSixJInterop.rightSixJChannel_add_mem`,
  `Algebra.QuantumSixJInterop.leftSixJChannel_zero_left_unique`,
  `Algebra.QuantumSixJInterop.rightSixJChannel_zero_right_unique`,
  `Algebra.QuantumSixJInterop.card_leftSixJChannel_eq_card_rightSixJChannel`.
* Unconditional and subtype orthogonality, invertibility, and inverse boundary values:
  `Algebra.QuantumSixJInterop.sum_invSixJ_mul_sixJ_uncond`,
  `Algebra.QuantumSixJInterop.sum_sixJ_mul_invSixJ_uncond`,
  `Algebra.QuantumSixJInterop.sum_rightSixJChannel_invSixJ_mul_sixJ`,
  `Algebra.QuantumSixJInterop.sum_leftSixJChannel_sixJ_mul_invSixJ`,
  `Algebra.QuantumSixJInterop.sixJ_invSixJ_kronecker_sum`,
  `Algebra.QuantumSixJInterop.sixJMatrix_isUnit`,
  `Algebra.QuantumSixJInterop.sixJMatrix_det_ne_zero`,
  `Algebra.QuantumSixJInterop.sixJChannelLinearEquiv`,
  `Algebra.QuantumSixJInterop.invSixJ_add_add`,
  `Algebra.QuantumSixJInterop.invSixJ_zero_left`,
  `Algebra.QuantumSixJInterop.invSixJ_zero_right`.
* Triple-product channel basis expansions and Schur-scalar naturality:
  `Algebra.QuantumSixJInterop.assoc_clebschGordanLeftInclusion_sixJ_vec`,
  `Algebra.QuantumSixJInterop.assoc_symm_clebschGordanRightInclusion_invSixJ_vec`,
  `Algebra.QuantumSixJInterop.sixJ_tensorMap_naturality`,
  `Algebra.QuantumSixJInterop.clebschGordanRecouplingEquiv_tensorMap_naturality`.
* Fourfold recoupling kernels, mixed Racah--Elliott contraction, inverse Biedenharn--Elliott
  pentagon identity, unified pentagon coherence, and a concrete non-degenerate witness:
  `Algebra.QuantumSixJInterop.fourfoldRecouplingKernel`,
  `Algebra.QuantumSixJInterop.invFourfoldRecouplingKernel`,
  `Algebra.QuantumSixJInterop.fourfoldRecouplingKernel_eq_threeStep_sum`,
  `Algebra.QuantumSixJInterop.fourfoldRecouplingKernel_mul_inv`,
  `Algebra.QuantumSixJInterop.invFourfoldRecouplingKernel_mul`,
  `Algebra.QuantumSixJInterop.sixJ_mixed_racah_elliott_sum`,
  `Algebra.QuantumSixJInterop.invSixJ_pentagon`,
  `Algebra.QuantumSixJInterop.sixJ_pentagon_recoupling_coherence`,
  `Algebra.QuantumSixJInterop.sixJ_nondegenerate_witness`.
-/

public noncomputable section

namespace Algebra.QuantumSixJInterop

open TauCeti TauCeti.UqSl2 BialgebraModule LadderModule

/-! ### Auxiliary generic parameter and channel membership -/

/-- `2 : ℂ` is a generic quantum parameter. -/
private theorem isGenericQuantumParameter_two : IsGenericQuantumParameter (2 : ℂ) := by
  rw [isGenericQuantumParameter_iff]
  refine ⟨by norm_num, fun n hn h => ?_⟩
  have hnat : (2 : ℕ) ^ n = 1 := by
    exact_mod_cast h
  have hge : 2 ≤ 2 ^ n := Nat.le_self_pow (Nat.ne_of_gt hn) 2
  omega

/-- Triangle-and-parity characterization of admissibility in `LeftSixJChannel m n p k`. -/
theorem mem_leftSixJChannel_iff {m n p k u : ℕ} :
    (IsClebschGordanChannel m n u ∧ IsClebschGordanChannel u p k) ↔
      (u ≤ m + n ∧ m ≤ n + u ∧ n ≤ m + u ∧ Even (m + n - u)) ∧
        (k ≤ u + p ∧ u ≤ p + k ∧ p ≤ u + k ∧ Even (u + p - k)) := by
  rw [isClebschGordanChannel_iff, isClebschGordanChannel_iff]

/-- Triangle-and-parity characterization of admissibility in `RightSixJChannel m n p k`. -/
theorem mem_rightSixJChannel_iff {m n p k v : ℕ} :
    (IsClebschGordanChannel n p v ∧ IsClebschGordanChannel m v k) ↔
      (v ≤ n + p ∧ n ≤ p + v ∧ p ≤ n + v ∧ Even (n + p - v)) ∧
        (k ≤ m + v ∧ m ≤ v + k ∧ v ≤ m + k ∧ Even (m + v - k)) := by
  rw [isClebschGordanChannel_iff, isClebschGordanChannel_iff]

/-- The stretched intermediate weight `m + n` is admissible in `LeftSixJChannel m n p (m + n + p)`.
-/
theorem leftSixJChannel_add_mem (m n p : ℕ) :
    IsClebschGordanChannel m n (m + n) ∧ IsClebschGordanChannel (m + n) p (m + n + p) :=
  ⟨isClebschGordanChannel_add m n, isClebschGordanChannel_add (m + n) p⟩

/-- The stretched intermediate weight `n + p` is admissible in `RightSixJChannel m n p (m + n + p)`.
-/
theorem rightSixJChannel_add_mem (m n p : ℕ) :
    IsClebschGordanChannel n p (n + p) ∧ IsClebschGordanChannel m (n + p) (m + n + p) := by
  refine ⟨isClebschGordanChannel_add n p, ?_⟩
  simpa [Nat.add_assoc] using isClebschGordanChannel_add m (n + p)

/-- When the first factor has highest weight `0`, every left channel has intermediate weight `n`. -/
theorem leftSixJChannel_zero_left_unique {n p k : ℕ} (u : LeftSixJChannel 0 n p k) :
    u.1 = n :=
  isClebschGordanChannel_zero_left.mp u.2.1

/-- When the third factor has highest weight `0`, every right channel has intermediate weight `n`.
-/
theorem rightSixJChannel_zero_right_unique {m n k : ℕ} (v : RightSixJChannel m n 0 k) :
    v.1 = n :=
  isClebschGordanChannel_zero_right.mp v.2.1

/-- When the first factor has highest weight `0`, every right channel has intermediate weight `k`.
-/
private theorem rightSixJChannel_zero_left_unique {n p k : ℕ} (v : RightSixJChannel 0 n p k) :
    v.1 = k :=
  (isClebschGordanChannel_zero_left.mp v.2.2).symm

/-- On the stretched total weight `m + n + p`, every right channel has intermediate weight `n + p`.
-/
private theorem rightSixJChannel_add_add_unique {m n p : ℕ}
    (v : RightSixJChannel m n p (m + n + p)) : v.1 = n + p := by
  have h1 : v.1 ≤ n + p := v.2.1.le_add
  have h2 : m + n + p ≤ m + v.1 := v.2.2.le_add
  omega

/-- Left and right admissible six-weight channels have the same cardinality. -/
theorem card_leftSixJChannel_eq_card_rightSixJChannel (m n p k : ℕ) :
    Fintype.card (LeftSixJChannel m n p k) = Fintype.card (RightSixJChannel m n p k) := by
  have hq := isGenericQuantumParameter_two
  have hL := congrArg Matrix.trace (invSixJMatrix_mul_sixJMatrix hq 1 1 1 m n p k)
  have hR := congrArg Matrix.trace (sixJMatrix_mul_invSixJMatrix hq 1 1 1 m n p k)
  rw [Matrix.trace_one] at hL hR
  have hcast : (Fintype.card (LeftSixJChannel m n p k) : ℂ) =
      (Fintype.card (RightSixJChannel m n p k) : ℂ) := by
    rw [← hL, Matrix.trace_mul_comm, hR]
  exact Nat.cast_injective hcast

/-! ### Unconditional and subtype orthogonality, invertibility, and inverse boundary values -/

section Orthogonality

variable {q : ℂ}

/-- Unconditional orthogonality of `invSixJ` and `sixJ` summed over `v ∈ Finset.range (n + p + 1)`.
-/
theorem sum_invSixJ_mul_sixJ_uncond (hq : IsGenericQuantumParameter q) (ε δ ζ : ℤˣ)
    (m n p k u₁ u₂ : ℕ) :
    ∑ v ∈ Finset.range (n + p + 1),
        invSixJ hq ε δ ζ m n p k v u₁ * sixJ hq ε δ ζ m n p k u₂ v =
      if u₁ = u₂ ∧ IsClebschGordanChannel m n u₁ ∧ IsClebschGordanChannel u₁ p k then 1 else 0 := by
  by_cases hu₁ : IsClebschGordanChannel m n u₁ ∧ IsClebschGordanChannel u₁ p k
  · by_cases hu₂ : IsClebschGordanChannel m n u₂ ∧ IsClebschGordanChannel u₂ p k
    · rw [sum_invSixJ_mul_sixJ hq ε δ ζ hu₁ hu₂]
      simp [hu₁]
    · have hne : u₁ ≠ u₂ := fun h => hu₂ (h ▸ hu₁)
      rw [ite_eq_right (fun h => hne h.1)]
      exact Finset.sum_eq_zero fun v _ => by
        rw [sixJ_eq_zero_of_not hq ε δ ζ (fun h => hu₂ h.1), mul_zero]
  · rw [ite_eq_right (fun h => hu₁ ⟨h.2.1, h.2.2⟩)]
    exact Finset.sum_eq_zero fun v _ => by
      rw [invSixJ_eq_zero_of_not hq ε δ ζ (fun h => hu₁ h.2), zero_mul]

/-- Unconditional orthogonality of `sixJ` and `invSixJ` summed over `u ∈ Finset.range (m + n + 1)`.
-/
theorem sum_sixJ_mul_invSixJ_uncond (hq : IsGenericQuantumParameter q) (ε δ ζ : ℤˣ)
    (m n p k v₁ v₂ : ℕ) :
    ∑ u ∈ Finset.range (m + n + 1),
        sixJ hq ε δ ζ m n p k u v₁ * invSixJ hq ε δ ζ m n p k v₂ u =
      if v₁ = v₂ ∧ IsClebschGordanChannel n p v₁ ∧ IsClebschGordanChannel m v₁ k then 1 else 0 := by
  by_cases hv₁ : IsClebschGordanChannel n p v₁ ∧ IsClebschGordanChannel m v₁ k
  · by_cases hv₂ : IsClebschGordanChannel n p v₂ ∧ IsClebschGordanChannel m v₂ k
    · rw [sum_sixJ_mul_invSixJ hq ε δ ζ hv₁ hv₂]
      simp [hv₁]
    · have hne : v₁ ≠ v₂ := fun h => hv₂ (h ▸ hv₁)
      rw [ite_eq_right (fun h => hne h.1)]
      exact Finset.sum_eq_zero fun u _ => by
        rw [invSixJ_eq_zero_of_not hq ε δ ζ (fun h => hv₂ h.1), mul_zero]
  · rw [ite_eq_right (fun h => hv₁ ⟨h.2.1, h.2.2⟩)]
    exact Finset.sum_eq_zero fun u _ => by
      rw [sixJ_eq_zero_of_not hq ε δ ζ (fun h => hv₁ h.2), zero_mul]

/-- Subtype-summed orthogonality of `invSixJ` and `sixJ` over `RightSixJChannel m n p k`. -/
theorem sum_rightSixJChannel_invSixJ_mul_sixJ (hq : IsGenericQuantumParameter q) (ε δ ζ : ℤˣ)
    {m n p k : ℕ} (u₁ u₂ : LeftSixJChannel m n p k) :
    ∑ v : RightSixJChannel m n p k,
        invSixJ hq ε δ ζ m n p k v.1 u₁.1 * sixJ hq ε δ ζ m n p k u₂.1 v.1 =
      if u₁ = u₂ then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.one_apply, invSixJMatrix_apply, sixJMatrix_apply] using
    congrFun (congrFun (invSixJMatrix_mul_sixJMatrix hq ε δ ζ m n p k) u₁) u₂

/-- Subtype-summed orthogonality of `sixJ` and `invSixJ` over `LeftSixJChannel m n p k`. -/
theorem sum_leftSixJChannel_sixJ_mul_invSixJ (hq : IsGenericQuantumParameter q) (ε δ ζ : ℤˣ)
    {m n p k : ℕ} (v₁ v₂ : RightSixJChannel m n p k) :
    ∑ u : LeftSixJChannel m n p k,
        sixJ hq ε δ ζ m n p k u.1 v₁.1 * invSixJ hq ε δ ζ m n p k v₂.1 u.1 =
      if v₁ = v₂ then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.one_apply, sixJMatrix_apply, invSixJMatrix_apply] using
    congrFun (congrFun (sixJMatrix_mul_invSixJMatrix hq ε δ ζ m n p k) v₁) v₂

/-- Full subtype row- and column-orthogonality Kronecker-delta identities for `sixJ` and
`invSixJ` across `LeftSixJChannel` and `RightSixJChannel`. -/
theorem sixJ_invSixJ_kronecker_sum (hq : IsGenericQuantumParameter q) (ε δ ζ : ℤˣ)
    (m n p k : ℕ) :
    (∀ u₁ u₂ : LeftSixJChannel m n p k,
      ∑ v : RightSixJChannel m n p k,
          invSixJ hq ε δ ζ m n p k v.1 u₁.1 * sixJ hq ε δ ζ m n p k u₂.1 v.1 =
        if u₁ = u₂ then 1 else 0) ∧
    (∀ v₁ v₂ : RightSixJChannel m n p k,
      ∑ u : LeftSixJChannel m n p k,
          sixJ hq ε δ ζ m n p k u.1 v₁.1 * invSixJ hq ε δ ζ m n p k v₂.1 u.1 =
        if v₁ = v₂ then 1 else 0) :=
  ⟨sum_rightSixJChannel_invSixJ_mul_sixJ hq ε δ ζ,
   sum_leftSixJChannel_sixJ_mul_invSixJ hq ε δ ζ⟩

/-- For any channel bijection `e : LeftSixJChannel m n p k ≃ RightSixJChannel m n p k`, the
reindexed square matrix `(sixJMatrix hq ε δ ζ m n p k).submatrix e _root_.id` is a unit. -/
theorem sixJMatrix_isUnit (hq : IsGenericQuantumParameter q) (ε δ ζ : ℤˣ) {m n p k : ℕ}
    (e : LeftSixJChannel m n p k ≃ RightSixJChannel m n p k) :
    IsUnit ((sixJMatrix hq ε δ ζ m n p k).submatrix e _root_.id) := by
  refine ⟨⟨(sixJMatrix hq ε δ ζ m n p k).submatrix e _root_.id,
    (invSixJMatrix hq ε δ ζ m n p k).submatrix _root_.id e, ?_, ?_⟩, rfl⟩
  · ext u₁ u₂
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      sixJMatrix_apply, invSixJMatrix_apply]
    rw [sum_leftSixJChannel_sixJ_mul_invSixJ hq ε δ ζ (e u₁) (e u₂)]
    simp [e.injective.eq_iff]
  · ext u₁ u₂
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      invSixJMatrix_apply, sixJMatrix_apply]
    rw [Equiv.sum_comp e fun v =>
      invSixJ hq ε δ ζ m n p k v.1 u₁.1 * sixJ hq ε δ ζ m n p k u₂.1 v.1]
    exact sum_rightSixJChannel_invSixJ_mul_sixJ hq ε δ ζ u₁ u₂

/-- For any channel bijection `e : LeftSixJChannel m n p k ≃ RightSixJChannel m n p k`, the
reindexed square six-weight recoupling matrix has nonzero determinant. -/
theorem sixJMatrix_det_ne_zero (hq : IsGenericQuantumParameter q) (ε δ ζ : ℤˣ) {m n p k : ℕ}
    (e : LeftSixJChannel m n p k ≃ RightSixJChannel m n p k) :
    ((sixJMatrix hq ε δ ζ m n p k).submatrix e _root_.id).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (sixJMatrix_isUnit hq ε δ ζ e)).ne_zero

/-- Linear equivalence on complex channel coordinate functions induced by `sixJMatrix` and its
two-sided inverse `invSixJMatrix`. -/
def sixJChannelLinearEquiv (hq : IsGenericQuantumParameter q) (ε δ ζ : ℤˣ) (m n p k : ℕ) :
    (LeftSixJChannel m n p k → ℂ) ≃ₗ[ℂ] (RightSixJChannel m n p k → ℂ) :=
  { Matrix.mulVecLin (sixJMatrix hq ε δ ζ m n p k) with
    invFun := Matrix.mulVecLin (invSixJMatrix hq ε δ ζ m n p k)
    left_inv := fun x => by
      change (invSixJMatrix hq ε δ ζ m n p k).mulVec
        ((sixJMatrix hq ε δ ζ m n p k).mulVec x) = x
      rw [Matrix.mulVec_mulVec, invSixJMatrix_mul_sixJMatrix, Matrix.one_mulVec]
    right_inv := fun y => by
      change (sixJMatrix hq ε δ ζ m n p k).mulVec
        ((invSixJMatrix hq ε δ ζ m n p k).mulVec y) = y
      rw [Matrix.mulVec_mulVec, sixJMatrix_mul_invSixJMatrix, Matrix.one_mulVec] }

/-- Evaluation formula for `sixJChannelLinearEquiv`. -/
@[simp] theorem sixJChannelLinearEquiv_apply (hq : IsGenericQuantumParameter q) (ε δ ζ : ℤˣ)
    (m n p k : ℕ) (x : LeftSixJChannel m n p k → ℂ) (v : RightSixJChannel m n p k) :
    sixJChannelLinearEquiv hq ε δ ζ m n p k x v =
      ∑ u : LeftSixJChannel m n p k, sixJ hq ε δ ζ m n p k u.1 v.1 * x u := by
  simp [sixJChannelLinearEquiv, Matrix.mulVec, dotProduct]

/-- Evaluation formula for `(sixJChannelLinearEquiv).symm`. -/
@[simp] theorem sixJChannelLinearEquiv_symm_apply (hq : IsGenericQuantumParameter q) (ε δ ζ : ℤˣ)
    (m n p k : ℕ) (y : RightSixJChannel m n p k → ℂ) (u : LeftSixJChannel m n p k) :
    (sixJChannelLinearEquiv hq ε δ ζ m n p k).symm y u =
      ∑ v : RightSixJChannel m n p k, invSixJ hq ε δ ζ m n p k v.1 u.1 * y v := by
  simp [sixJChannelLinearEquiv, Matrix.mulVec, dotProduct]

/-- On the leading stretched channel `k = m + n + p`, `invSixJ` equals `1`. -/
@[scoped simp] theorem invSixJ_add_add (hq : IsGenericQuantumParameter q) (ε δ ζ : ℤˣ)
    (m n p : ℕ) : invSixJ hq ε δ ζ m n p (m + n + p) (n + p) (m + n) = 1 := by
  have horth := sum_invSixJ_mul_sixJ hq ε δ ζ
    (leftSixJChannel_add_mem m n p) (leftSixJChannel_add_mem m n p)
  rw [Finset.sum_eq_single (n + p)] at horth
  · simpa [sixJ_add_add] using horth
  · intro v _ hv
    by_cases hrv : IsClebschGordanChannel n p v ∧ IsClebschGordanChannel m v (m + n + p)
    · exact absurd (rightSixJChannel_add_add_unique ⟨v, hrv⟩) hv
    · rw [sixJ_eq_zero_of_not hq ε δ ζ (fun h => hrv h.2), mul_zero]
  · simp

/-- When the first factor is `L_0^ε`, `invSixJ` on any admissible channel `k` of `L_n^δ ⊗ L_p^ζ`
equals `1`. -/
@[scoped simp] theorem invSixJ_zero_left (hq : IsGenericQuantumParameter q) (ε δ ζ : ℤˣ)
    {n p k : ℕ} (hk : IsClebschGordanChannel n p k) : invSixJ hq ε δ ζ 0 n p k k n = 1 := by
  have hu : IsClebschGordanChannel 0 n n ∧ IsClebschGordanChannel n p k :=
    ⟨isClebschGordanChannel_zero_left.mpr rfl, hk⟩
  have horth := sum_invSixJ_mul_sixJ hq ε δ ζ hu hu
  rw [Finset.sum_eq_single k] at horth
  · simpa [sixJ_zero_left hq ε δ ζ hk] using horth
  · intro v _ hv
    by_cases hrv : IsClebschGordanChannel n p v ∧ IsClebschGordanChannel 0 v k
    · exact absurd (rightSixJChannel_zero_left_unique ⟨v, hrv⟩) hv
    · rw [sixJ_eq_zero_of_not hq ε δ ζ (fun h => hrv h.2), mul_zero]
  · simp [Nat.lt_succ_of_le hk.le_add]

/-- When the third factor is `L_0^ζ`, `invSixJ` on any admissible channel `k` of `L_m^ε ⊗ L_n^δ`
equals `ζ^((m + n - k) / 2)`. -/
@[scoped simp] theorem invSixJ_zero_right (hq : IsGenericQuantumParameter q) (ε δ ζ : ℤˣ)
    {m n k : ℕ} (hk : IsClebschGordanChannel m n k) :
    invSixJ hq ε δ ζ m n 0 k n k = (ζ : ℂ) ^ ((m + n - k) / 2) := by
  have hu : IsClebschGordanChannel m n k ∧ IsClebschGordanChannel k 0 k :=
    ⟨hk, isClebschGordanChannel_zero_right.mpr rfl⟩
  have horth := sum_invSixJ_mul_sixJ hq ε δ ζ hu hu
  rw [Finset.sum_eq_single n] at horth
  · rw [ite_eq_left rfl, sixJ_zero_right hq ε δ ζ hk] at horth
    have hsq : ((ζ : ℂ) ^ ((m + n - k) / 2)) * ((ζ : ℂ) ^ ((m + n - k) / 2)) = 1 := by
      rw [← mul_pow]
      rcases Int.units_eq_one_or ζ with rfl | rfl <;> simp
    calc
      invSixJ hq ε δ ζ m n 0 k n k
          = invSixJ hq ε δ ζ m n 0 k n k *
              (((ζ : ℂ) ^ ((m + n - k) / 2)) * ((ζ : ℂ) ^ ((m + n - k) / 2))) := by
              rw [hsq, mul_one]
      _ = (invSixJ hq ε δ ζ m n 0 k n k * ((ζ : ℂ) ^ ((m + n - k) / 2))) *
            ((ζ : ℂ) ^ ((m + n - k) / 2)) := by ring
      _ = (ζ : ℂ) ^ ((m + n - k) / 2) := by rw [horth, one_mul]
  · intro v _ hv
    by_cases hrv : IsClebschGordanChannel n 0 v ∧ IsClebschGordanChannel m v k
    · exact absurd (rightSixJChannel_zero_right_unique ⟨v, hrv⟩) hv
    · rw [sixJ_eq_zero_of_not hq ε δ ζ (fun h => hrv h.2), mul_zero]
  · simp

end Orthogonality

/-! ### Triple-product channel basis expansions and Schur-scalar naturality -/

section Naturality

variable {q : ℂ} [Fact (q ≠ 0)] {m n p : ℕ} {ε δ ζ : ℤˣ}

/-- Helper: congruence for `clebschGordanRightInclusion` on ladder vectors when indices agree. -/
private theorem clebschGordanRightInclusion_vec_congr (hq : IsGenericQuantumParameter q)
    {r₁ r₂ : Fin (min n p + 1)}
    {s₁ : Fin (min m (n + p - 2 * (r₁ : ℕ)) + 1)}
    {s₂ : Fin (min m (n + p - 2 * (r₂ : ℕ)) + 1)}
    (hr : r₁ = r₂) (hs : (s₁ : ℕ) = (s₂ : ℕ)) (l : ℤ) :
    clebschGordanRightInclusion (m := m) (n := n) (p := p) (ε := ε) (δ := δ) (ζ := ζ)
        hq r₁ s₁ (vec q _ _ l) =
      clebschGordanRightInclusion (m := m) (n := n) (p := p) (ε := ε) (δ := δ) (ζ := ζ)
        hq r₂ s₂ (vec q _ _ l) := by
  subst hr
  have hs' : s₁ = s₂ := Fin.ext hs
  subst hs'
  rfl

/-- Helper: congruence for `clebschGordanLeftInclusion` on ladder vectors when indices agree. -/
private theorem clebschGordanLeftInclusion_vec_congr (hq : IsGenericQuantumParameter q)
    {i₁ i₂ : Fin (min m n + 1)}
    {j₁ : Fin (min (m + n - 2 * (i₁ : ℕ)) p + 1)}
    {j₂ : Fin (min (m + n - 2 * (i₂ : ℕ)) p + 1)}
    (hi : i₁ = i₂) (hj : (j₁ : ℕ) = (j₂ : ℕ)) (l : ℤ) :
    clebschGordanLeftInclusion (m := m) (n := n) (p := p) (ε := ε) (δ := δ) (ζ := ζ)
        hq i₁ j₁ (vec q _ _ l) =
      clebschGordanLeftInclusion (m := m) (n := n) (p := p) (ε := ε) (δ := δ) (ζ := ζ)
        hq i₂ j₂ (vec q _ _ l) := by
  subst hi
  have hj' : j₁ = j₂ := Fin.ext hj
  subst hj'
  rfl

/-- Under `BialgebraModule.assoc`, every ladder vector `v_l` of left channel `(i, j)` expands over
`RightSixJChannel` with coefficients `sixJ`. -/
theorem assoc_clebschGordanLeftInclusion_sixJ_vec (hq : IsGenericQuantumParameter q)
    (i : Fin (min m n + 1)) (j : Fin (min (m + n - 2 * (i : ℕ)) p + 1)) (l : ℤ) :
    assoc ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ) (LadderModule q p ζ)
        (clebschGordanLeftInclusion hq i j (vec q _ _ l)) =
      ∑ v : RightSixJChannel m n p (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)),
        sixJ hq ε δ ζ m n p (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ))
          (m + n - 2 * (i : ℕ)) v.1 •
          clebschGordanRightInclusion hq v.2.1.index
            (v.2.2.index.cast (congrArg (min m · + 1) v.2.1.sub_two_mul_index.symm))
            (vec q _ _ l) := by
  rw [assoc_clebschGordanLeftInclusion_vec hq i j l]
  set k := m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)
  have hinner (r : Fin (min n p + 1)) :
      (∑ s : Fin (min m (n + p - 2 * (r : ℕ)) + 1),
          recouplingCoeff hq ε δ ζ i j r s •
            clebschGordanRightInclusion (ε := ε) (δ := δ) (ζ := ζ) hq r s (vec q _ _ l)) =
        if hmv : IsClebschGordanChannel m (n + p - 2 * (r : ℕ)) k then
          sixJ hq ε δ ζ m n p k (m + n - 2 * (i : ℕ)) (n + p - 2 * (r : ℕ)) •
            clebschGordanRightInclusion (ε := ε) (δ := δ) (ζ := ζ) hq r hmv.index (vec q _ _ l)
        else 0 := by
    split_ifs with hmv
    · rw [Finset.sum_eq_single hmv.index]
      · rw [sixJ_eq_recouplingCoeff hq ε δ ζ rfl rfl rfl hmv.sub_two_mul_index]
      · intro s _ hs
        rw [recouplingCoeff_eq_zero_of_ne_index_right hq ε δ ζ rfl hmv hs, zero_smul]
      · simp
    · exact Finset.sum_eq_zero fun s _ => by
        rw [recouplingCoeff_eq_zero_of_not_channel_right hq ε δ ζ rfl hmv, zero_smul]
  simp_rw [hinner]
  rw [← Finset.sum_subset (Finset.filter_subset
      (fun r : Fin (min n p + 1) => IsClebschGordanChannel m (n + p - 2 * (r : ℕ)) k) Finset.univ)
      (fun r _ hr => by rw [dite_eq_right (by simpa using hr)])]
  refine Finset.sum_bij (fun r hr =>
      ⟨n + p - 2 * (r : ℕ), isClebschGordanChannel_sub_two_mul r,
        (Finset.mem_filter.mp hr).2⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro r₁ _ r₂ _ h
    have hval : n + p - 2 * (r₁ : ℕ) = n + p - 2 * (r₂ : ℕ) := congrArg Subtype.val h
    have hr₁ := (isClebschGordanChannel_sub_two_mul r₁).index_eq_of_eq hval.symm
    simpa [IsClebschGordanChannel.index_sub_two_mul] using hr₁
  · intro v _
    refine ⟨v.2.1.index, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa [v.2.1.sub_two_mul_index] using v.2.2
    · exact Subtype.ext v.2.1.sub_two_mul_index
  · intro r hr
    have hmv : IsClebschGordanChannel m (n + p - 2 * (r : ℕ)) k := (Finset.mem_filter.mp hr).2
    rw [dite_eq_left hmv]
    congr 1
    exact clebschGordanRightInclusion_vec_congr hq
      (IsClebschGordanChannel.index_sub_two_mul r).symm rfl l

/-- Under `(BialgebraModule.assoc).symm`, every ladder vector `v_l` of right channel `(r, s)`
expands over `LeftSixJChannel` with coefficients `invSixJ`. -/
theorem assoc_symm_clebschGordanRightInclusion_invSixJ_vec (hq : IsGenericQuantumParameter q)
    (r : Fin (min n p + 1)) (s : Fin (min m (n + p - 2 * (r : ℕ)) + 1)) (l : ℤ) :
    (assoc ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ) (LadderModule q p ζ)).symm
        (clebschGordanRightInclusion hq r s (vec q _ _ l)) =
      ∑ u : LeftSixJChannel m n p (m + (n + p - 2 * (r : ℕ)) - 2 * (s : ℕ)),
        invSixJ hq ε δ ζ m n p (m + (n + p - 2 * (r : ℕ)) - 2 * (s : ℕ))
          (n + p - 2 * (r : ℕ)) u.1 •
          clebschGordanLeftInclusion hq u.2.1.index
            (u.2.2.index.cast (congrArg (min · p + 1) u.2.1.sub_two_mul_index.symm))
            (vec q _ _ l) := by
  rw [assoc_symm_clebschGordanRightInclusion_vec hq r s l]
  set k := m + (n + p - 2 * (r : ℕ)) - 2 * (s : ℕ)
  have hinner (i : Fin (min m n + 1)) :
      (∑ j : Fin (min (m + n - 2 * (i : ℕ)) p + 1),
          invRecouplingCoeff hq ε δ ζ r s i j •
            clebschGordanLeftInclusion (ε := ε) (δ := δ) (ζ := ζ) hq i j (vec q _ _ l)) =
        if hup : IsClebschGordanChannel (m + n - 2 * (i : ℕ)) p k then
          invSixJ hq ε δ ζ m n p k (n + p - 2 * (r : ℕ)) (m + n - 2 * (i : ℕ)) •
            clebschGordanLeftInclusion (ε := ε) (δ := δ) (ζ := ζ) hq i hup.index (vec q _ _ l)
        else 0 := by
    split_ifs with hup
    · rw [Finset.sum_eq_single hup.index]
      · rw [invSixJ_eq_invRecouplingCoeff hq ε δ ζ rfl rfl rfl hup.sub_two_mul_index]
      · intro j _ hj
        rw [invRecouplingCoeff_eq_zero_of_ne_index_left hq ε δ ζ rfl hup hj, zero_smul]
      · simp
    · exact Finset.sum_eq_zero fun j _ => by
        rw [invRecouplingCoeff_eq_zero_of_not_channel_left hq ε δ ζ rfl hup, zero_smul]
  simp_rw [hinner]
  rw [← Finset.sum_subset (Finset.filter_subset
      (fun i : Fin (min m n + 1) => IsClebschGordanChannel (m + n - 2 * (i : ℕ)) p k) Finset.univ)
      (fun i _ hi => by rw [dite_eq_right (by simpa using hi)])]
  refine Finset.sum_bij (fun i hi =>
      ⟨m + n - 2 * (i : ℕ), isClebschGordanChannel_sub_two_mul i,
        (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro i₁ _ i₂ _ h
    have hval : m + n - 2 * (i₁ : ℕ) = m + n - 2 * (i₂ : ℕ) := congrArg Subtype.val h
    have hi₁ := (isClebschGordanChannel_sub_two_mul i₁).index_eq_of_eq hval.symm
    simpa [IsClebschGordanChannel.index_sub_two_mul] using hi₁
  · intro u _
    refine ⟨u.2.1.index, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa [u.2.1.sub_two_mul_index] using u.2.2
    · exact Subtype.ext u.2.1.sub_two_mul_index
  · intro i hi
    have hup : IsClebschGordanChannel (m + n - 2 * (i : ℕ)) p k := (Finset.mem_filter.mp hi).2
    rw [dite_eq_left hup]
    congr 1
    exact clebschGordanLeftInclusion_vec_congr hq
      (IsClebschGordanChannel.index_sub_two_mul i).symm rfl l

/-- Triple left-associated `tensorMap` of ladder endomorphisms acts as scalar multiplication by
`schurScalar f * schurScalar g * schurScalar h`. -/
private theorem triple_tensorMap_left_apply (hq : IsGenericQuantumParameter q)
    (f : Module.End (UqSl2 q) (LadderModule q m ε))
    (g : Module.End (UqSl2 q) (LadderModule q n δ))
    (h : Module.End (UqSl2 q) (LadderModule q p ζ))
    (z : Tensor ℂ (UqSl2 q) (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
      (LadderModule q p ζ)) :
    tensorMap ℂ (UqSl2 q) (tensorMap ℂ (UqSl2 q) f g) h z =
      (schurScalar f * schurScalar g * schurScalar h) • z := by
  induction z using Tensor.inductionOn with
  | htmul a c =>
    rw [tensorMap_tmul, tensorMap_apply_eq_schurScalar_smul hq f g a,
      apply_eq_schurScalar_smul hq h c, tmul_smul, ← smul_tmul', smul_smul]
    congr 1
    ring
  | hadd x y hx hy =>
    simp only [map_add, smul_add, hx, hy]

/-- Triple right-associated `tensorMap` of ladder endomorphisms acts as scalar multiplication by
`schurScalar f * schurScalar g * schurScalar h`. -/
private theorem triple_tensorMap_right_apply (hq : IsGenericQuantumParameter q)
    (f : Module.End (UqSl2 q) (LadderModule q m ε))
    (g : Module.End (UqSl2 q) (LadderModule q n δ))
    (h : Module.End (UqSl2 q) (LadderModule q p ζ))
    (z : Tensor ℂ (UqSl2 q) (LadderModule q m ε)
      (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ))) :
    tensorMap ℂ (UqSl2 q) f (tensorMap ℂ (UqSl2 q) g h) z =
      (schurScalar f * schurScalar g * schurScalar h) • z := by
  induction z using Tensor.inductionOn with
  | htmul a bc =>
    rw [tensorMap_tmul, apply_eq_schurScalar_smul hq f a,
      tensorMap_apply_eq_schurScalar_smul hq g h bc, tmul_smul, ← smul_tmul', smul_smul]
    congr 1
    ring
  | hadd x y hx hy =>
    simp only [map_add, smul_add, hx, hy]

/-- Naturality of `clebschGordanRecouplingEquiv` with respect to factor endomorphisms `f, g, h` on
`L_m^ε`, `L_n^δ`, and `L_p^ζ`, together with its explicit Schur-scalar action. -/
theorem clebschGordanRecouplingEquiv_tensorMap_naturality (hq : IsGenericQuantumParameter q)
    (f : Module.End (UqSl2 q) (LadderModule q m ε))
    (g : Module.End (UqSl2 q) (LadderModule q n δ))
    (h : Module.End (UqSl2 q) (LadderModule q p ζ))
    (x : ClebschGordanLeft q m n p ε δ ζ) :
    (clebschGordanRightEquiv hq).symm
        (tensorMap ℂ (UqSl2 q) f (tensorMap ℂ (UqSl2 q) g h)
          (clebschGordanRightEquiv hq (clebschGordanRecouplingEquiv hq x))) =
      clebschGordanRecouplingEquiv hq
        ((clebschGordanLeftEquiv hq).symm
          (tensorMap ℂ (UqSl2 q) (tensorMap ℂ (UqSl2 q) f g) h
            (clebschGordanLeftEquiv hq x))) ∧
    clebschGordanRecouplingEquiv hq
        ((clebschGordanLeftEquiv hq).symm
          (tensorMap ℂ (UqSl2 q) (tensorMap ℂ (UqSl2 q) f g) h
            (clebschGordanLeftEquiv hq x))) =
      (schurScalar f * schurScalar g * schurScalar h) •
        clebschGordanRecouplingEquiv hq x := by
  have h1 :
      (clebschGordanRightEquiv hq).symm
          (tensorMap ℂ (UqSl2 q) f (tensorMap ℂ (UqSl2 q) g h)
            (clebschGordanRightEquiv hq (clebschGordanRecouplingEquiv hq x))) =
        (schurScalar f * schurScalar g * schurScalar h) •
          clebschGordanRecouplingEquiv hq x := by
    rw [triple_tensorMap_right_apply hq f g h, LinearMapClass.map_smul_of_tower,
      LinearEquiv.symm_apply_apply]
  have h2 :
      clebschGordanRecouplingEquiv hq
          ((clebschGordanLeftEquiv hq).symm
            (tensorMap ℂ (UqSl2 q) (tensorMap ℂ (UqSl2 q) f g) h
              (clebschGordanLeftEquiv hq x))) =
        (schurScalar f * schurScalar g * schurScalar h) •
          clebschGordanRecouplingEquiv hq x := by
    rw [triple_tensorMap_left_apply hq f g h, LinearMapClass.map_smul_of_tower,
      LinearEquiv.symm_apply_apply, LinearMapClass.map_smul_of_tower]
  exact ⟨h1.trans h2.symm, h2⟩

/-- Naturality of `sixJChannelLinearEquiv` under factor endomorphisms `f, g, h` on `L_m^ε`,
`L_n^δ`, and `L_p^ζ`, expressed on `assoc`-transported channel superpositions. -/
theorem sixJ_tensorMap_naturality (hq : IsGenericQuantumParameter q) {k : ℕ}
    (f : Module.End (UqSl2 q) (LadderModule q m ε))
    (g : Module.End (UqSl2 q) (LadderModule q n δ))
    (h : Module.End (UqSl2 q) (LadderModule q p ζ))
    (x : LeftSixJChannel m n p k → ℂ) (l : ℤ) :
    tensorMap ℂ (UqSl2 q) f (tensorMap ℂ (UqSl2 q) g h)
        (assoc ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ) (LadderModule q p ζ)
          (∑ u : LeftSixJChannel m n p k,
            x u • clebschGordanLeftInclusion hq u.2.1.index
              (u.2.2.index.cast (congrArg (min · p + 1) u.2.1.sub_two_mul_index.symm))
              (vec q _ _ l))) =
      ∑ v : RightSixJChannel m n p k,
        sixJChannelLinearEquiv hq ε δ ζ m n p k
            ((schurScalar f * schurScalar g * schurScalar h) • x) v •
          clebschGordanRightInclusion hq v.2.1.index
            (v.2.2.index.cast (congrArg (min m · + 1) v.2.1.sub_two_mul_index.symm))
            (vec q _ _ l) := by
  have hassoc :
      assoc ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ) (LadderModule q p ζ)
          (∑ u : LeftSixJChannel m n p k,
            x u • clebschGordanLeftInclusion hq u.2.1.index
              (u.2.2.index.cast (congrArg (min · p + 1) u.2.1.sub_two_mul_index.symm))
              (vec q _ _ l)) =
        ∑ v : RightSixJChannel m n p k,
          sixJChannelLinearEquiv hq ε δ ζ m n p k x v •
            clebschGordanRightInclusion hq v.2.1.index
              (v.2.2.index.cast (congrArg (min m · + 1) v.2.1.sub_two_mul_index.symm))
              (vec q _ _ l) := by
    rw [map_sum]
    have hterm (u : LeftSixJChannel m n p k) :
        assoc ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ) (LadderModule q p ζ)
            (x u • clebschGordanLeftInclusion hq u.2.1.index
              (u.2.2.index.cast (congrArg (min · p + 1) u.2.1.sub_two_mul_index.symm))
              (vec q _ _ l)) =
          ∑ v : RightSixJChannel m n p k,
            (sixJ hq ε δ ζ m n p k u.1 v.1 * x u) •
              clebschGordanRightInclusion hq v.2.1.index
                (v.2.2.index.cast (congrArg (min m · + 1) v.2.1.sub_two_mul_index.symm))
                (vec q _ _ l) := by
      have hk_eq : m + n - 2 * (u.2.1.index : ℕ) + p -
          2 * ((u.2.2.index.cast (congrArg (min · p + 1) u.2.1.sub_two_mul_index.symm) :
            Fin _) : ℕ) = k := by
        simp [u.2.1.sub_two_mul_index, u.2.2.sub_two_mul_index]
      rw [LinearMapClass.map_smul_of_tower,
        assoc_clebschGordanLeftInclusion_sixJ_vec hq u.2.1.index
          (u.2.2.index.cast (congrArg (min · p + 1) u.2.1.sub_two_mul_index.symm)) l,
        Finset.smul_sum]
      refine Finset.sum_bij (fun v _ =>
          ⟨v.1, v.2.1, Eq.mp (congrArg (IsClebschGordanChannel m v.1) hk_eq) v.2.2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro v₁ _ v₂ _ hv
        exact Subtype.ext (congrArg (Subtype.val : RightSixJChannel m n p k → ℕ) hv)
      · intro v _
        exact ⟨⟨v.1, v.2.1, Eq.mpr (congrArg (IsClebschGordanChannel m v.1) hk_eq) v.2.2⟩,
          Finset.mem_univ _, Subtype.ext rfl⟩
      · intro v _
        rw [smul_smul, mul_comm]
        congr 1
        · change sixJ hq ε δ ζ m n p
              (m + n - 2 * (u.2.1.index : ℕ) + p -
                2 * ((u.2.2.index.cast (congrArg (min · p + 1) u.2.1.sub_two_mul_index.symm) :
                  Fin _) : ℕ))
              (m + n - 2 * (u.2.1.index : ℕ)) v.1 * x u =
            sixJ hq ε δ ζ m n p k u.1 v.1 * x u
          have hv1 : ∃ vn : ℕ, v.1 = vn := ⟨v.1, rfl⟩
          rcases hv1 with ⟨vn, hvn⟩
          rw [hvn, hk_eq, u.2.1.sub_two_mul_index]
        · refine clebschGordanRightInclusion_vec_congr hq rfl ?_ l
          have hL := IsClebschGordanChannel.val_index v.2.2
          have hR := IsClebschGordanChannel.val_index
            (Eq.mp (congrArg (IsClebschGordanChannel m v.1) hk_eq) v.2.2)
          exact hL.trans ((congrArg (fun t => (m + v.1 - t) / 2) hk_eq).trans hR.symm)
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sixJChannelLinearEquiv_apply, Finset.sum_smul]
  rw [triple_tensorMap_right_apply hq f g h, hassoc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_smul]

end Naturality

/-! ### Fourfold recoupling kernels, mixed Racah–Elliott sum, and inverse pentagon -/

section PentagonSums

variable {q : ℂ}

/-- Two-step fourfold recoupling kernel from left channel `(u, w)` to right channel `(y, x)` at
total highest weight `e`. -/
def fourfoldRecouplingKernel (hq : IsGenericQuantumParameter q) (ε δ ζ θ : ℤˣ)
    (a b c d e u w y x : ℕ) : ℂ :=
  sixJ hq ε δ (ζ * θ) a b y e u x * sixJ hq (ε * δ) ζ θ u c d e w y

/-- Definitional formula for `fourfoldRecouplingKernel`. -/
theorem fourfoldRecouplingKernel_def (hq : IsGenericQuantumParameter q) (ε δ ζ θ : ℤˣ)
    (a b c d e u w y x : ℕ) :
    fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u w y x =
      sixJ hq ε δ (ζ * θ) a b y e u x * sixJ hq (ε * δ) ζ θ u c d e w y := by
  rw [fourfoldRecouplingKernel]

/-- Inverse two-step fourfold recoupling kernel from right channel `(y, x)` to left channel
`(u, w)` at total highest weight `e`. -/
def invFourfoldRecouplingKernel (hq : IsGenericQuantumParameter q) (ε δ ζ θ : ℤˣ)
    (a b c d e y x u w : ℕ) : ℂ :=
  invSixJ hq (ε * δ) ζ θ u c d e y w * invSixJ hq ε δ (ζ * θ) a b y e x u

/-- Definitional formula for `invFourfoldRecouplingKernel`. -/
theorem invFourfoldRecouplingKernel_def (hq : IsGenericQuantumParameter q) (ε δ ζ θ : ℤˣ)
    (a b c d e y x u w : ℕ) :
    invFourfoldRecouplingKernel hq ε δ ζ θ a b c d e y x u w =
      invSixJ hq (ε * δ) ζ θ u c d e y w * invSixJ hq ε δ (ζ * θ) a b y e x u := by
  rw [invFourfoldRecouplingKernel]

/-- The two-step fourfold recoupling kernel equals the three-step Biedenharn–Elliott sum over
`z ∈ Finset.range (b + c + 1)`. -/
theorem fourfoldRecouplingKernel_eq_threeStep_sum (hq : IsGenericQuantumParameter q)
    (ε δ ζ θ : ℤˣ) (a b c d e u w y x : ℕ) :
    fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u w y x =
      ∑ z ∈ Finset.range (b + c + 1),
        sixJ hq δ ζ θ b c d x z y *
          sixJ hq ε (δ * ζ) θ a z d e w x *
          sixJ hq ε δ ζ a b c w u z := by
  rw [fourfoldRecouplingKernel_def]
  exact sixJ_pentagon hq ε δ ζ θ a b c d e u w x y

/-- Helper: extending a `Finset.range` sum when all terms beyond `M` vanish. -/
private theorem sum_range_eq_sum_range_of_le {M N : ℕ} (hMN : M ≤ N) (f : ℕ → ℂ)
    (hf : ∀ i, M ≤ i → f i = 0) :
    ∑ i ∈ Finset.range N, f i = ∑ i ∈ Finset.range M, f i := by
  symm
  refine Finset.sum_subset (Finset.range_mono hMN) fun i _ hi => ?_
  exact hf i (Nat.not_lt.mp (by simpa [Finset.mem_range] using hi))

/-- Right-channel summation of `invFourfoldRecouplingKernel * fourfoldRecouplingKernel` yields the
left fourfold channel Kronecker delta. -/
theorem invFourfoldRecouplingKernel_mul (hq : IsGenericQuantumParameter q) (ε δ ζ θ : ℤˣ)
    (a b c d e u₁ w₁ u₂ w₂ : ℕ) :
    ∑ y ∈ Finset.range (c + d + 1), ∑ x ∈ Finset.range (b + c + d + 1),
        invFourfoldRecouplingKernel hq ε δ ζ θ a b c d e y x u₁ w₁ *
          fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u₂ w₂ y x =
      if u₁ = u₂ ∧ w₁ = w₂ ∧ IsClebschGordanChannel a b u₁ ∧
          IsClebschGordanChannel u₁ c w₁ ∧ IsClebschGordanChannel w₁ d e
      then 1 else 0 := by
  have hinner (y : ℕ) (hy : y ∈ Finset.range (c + d + 1)) :
      (∑ x ∈ Finset.range (b + c + d + 1),
          invFourfoldRecouplingKernel hq ε δ ζ θ a b c d e y x u₁ w₁ *
            fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u₂ w₂ y x) =
        (if u₁ = u₂ ∧ IsClebschGordanChannel a b u₁ then 1 else 0) *
          (invSixJ hq (ε * δ) ζ θ u₁ c d e y w₁ * sixJ hq (ε * δ) ζ θ u₂ c d e w₂ y) := by
    have hrearr :
        (∑ x ∈ Finset.range (b + c + d + 1),
            invFourfoldRecouplingKernel hq ε δ ζ θ a b c d e y x u₁ w₁ *
              fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u₂ w₂ y x) =
          (∑ x ∈ Finset.range (b + c + d + 1),
              invSixJ hq ε δ (ζ * θ) a b y e x u₁ * sixJ hq ε δ (ζ * θ) a b y e u₂ x) *
            (invSixJ hq (ε * δ) ζ θ u₁ c d e y w₁ * sixJ hq (ε * δ) ζ θ u₂ c d e w₂ y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [invFourfoldRecouplingKernel_def, fourfoldRecouplingKernel_def]
      ring
    rw [hrearr]
    have hy_le : b + y + 1 ≤ b + c + d + 1 := by
      have := Nat.le_of_lt_succ (Finset.mem_range.mp hy)
      omega
    rw [sum_range_eq_sum_range_of_le hy_le _ (fun x hx => by
      rw [sixJ_eq_zero_of_not hq ε δ (ζ * θ) (fun h => by
        have := h.2.1.le_add; omega), mul_zero]),
      sum_invSixJ_mul_sixJ_uncond hq ε δ (ζ * θ) a b y e u₁ u₂]
    by_cases hcond : u₁ = u₂ ∧ IsClebschGordanChannel a b u₁
    · rcases hcond with ⟨rfl, hab⟩
      by_cases huy : IsClebschGordanChannel u₁ y e
      · simp [hab, huy]
      · simp only [hab, huy, and_false, ↓reduceIte, zero_mul, and_self, one_mul]
        rw [sixJ_eq_zero_of_not hq (ε * δ) ζ θ (fun h => huy h.2.2), mul_zero]
    · have hnot : ¬ (u₁ = u₂ ∧ IsClebschGordanChannel a b u₁ ∧ IsClebschGordanChannel u₁ y e) :=
        fun h => hcond ⟨h.1, h.2.1⟩
      rw [ite_eq_right hnot, ite_eq_right hcond]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  by_cases hcond : u₁ = u₂ ∧ IsClebschGordanChannel a b u₁
  · rcases hcond with ⟨rfl, hab⟩
    rw [ite_eq_left ⟨rfl, hab⟩, one_mul,
      sum_invSixJ_mul_sixJ_uncond hq (ε * δ) ζ θ u₁ c d e w₁ w₂]
    simp [hab]
  · rw [ite_eq_right hcond, zero_mul]
    rw [ite_eq_right (fun h => hcond ⟨h.1, h.2.2.1⟩)]

/-- Left-channel summation of `fourfoldRecouplingKernel * invFourfoldRecouplingKernel` yields the
right fourfold channel Kronecker delta. -/
theorem fourfoldRecouplingKernel_mul_inv (hq : IsGenericQuantumParameter q) (ε δ ζ θ : ℤˣ)
    (a b c d e y₁ x₁ y₂ x₂ : ℕ) :
    ∑ u ∈ Finset.range (a + b + 1), ∑ w ∈ Finset.range (a + b + c + 1),
        fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u w y₁ x₁ *
          invFourfoldRecouplingKernel hq ε δ ζ θ a b c d e y₂ x₂ u w =
      if y₁ = y₂ ∧ x₁ = x₂ ∧ IsClebschGordanChannel c d y₁ ∧
          IsClebschGordanChannel b y₁ x₁ ∧ IsClebschGordanChannel a x₁ e
      then 1 else 0 := by
  have hinner (u : ℕ) (hu : u ∈ Finset.range (a + b + 1)) :
      (∑ w ∈ Finset.range (a + b + c + 1),
          fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u w y₁ x₁ *
            invFourfoldRecouplingKernel hq ε δ ζ θ a b c d e y₂ x₂ u w) =
        (if y₁ = y₂ ∧ IsClebschGordanChannel c d y₁ then 1 else 0) *
          (sixJ hq ε δ (ζ * θ) a b y₁ e u x₁ * invSixJ hq ε δ (ζ * θ) a b y₂ e x₂ u) := by
    have hrearr :
        (∑ w ∈ Finset.range (a + b + c + 1),
            fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u w y₁ x₁ *
              invFourfoldRecouplingKernel hq ε δ ζ θ a b c d e y₂ x₂ u w) =
          (∑ w ∈ Finset.range (a + b + c + 1),
              sixJ hq (ε * δ) ζ θ u c d e w y₁ * invSixJ hq (ε * δ) ζ θ u c d e y₂ w) *
            (sixJ hq ε δ (ζ * θ) a b y₁ e u x₁ * invSixJ hq ε δ (ζ * θ) a b y₂ e x₂ u) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [fourfoldRecouplingKernel_def, invFourfoldRecouplingKernel_def]
      ring
    rw [hrearr]
    have hu_le : u + c + 1 ≤ a + b + c + 1 := by
      have := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
      omega
    rw [sum_range_eq_sum_range_of_le hu_le _ (fun w hw => by
      rw [sixJ_eq_zero_of_not hq (ε * δ) ζ θ (fun h => by
        have := h.1.1.le_add; omega), zero_mul]),
      sum_sixJ_mul_invSixJ_uncond hq (ε * δ) ζ θ u c d e y₁ y₂]
    by_cases hcond : y₁ = y₂ ∧ IsClebschGordanChannel c d y₁
    · rcases hcond with ⟨rfl, hcd⟩
      by_cases huy : IsClebschGordanChannel u y₁ e
      · simp [hcd, huy]
      · simp only [hcd, huy, and_false, ↓reduceIte, zero_mul, and_self, one_mul]
        rw [sixJ_eq_zero_of_not hq ε δ (ζ * θ) (fun h => huy h.1.2), zero_mul]
    · have hnot : ¬ (y₁ = y₂ ∧ IsClebschGordanChannel c d y₁ ∧ IsClebschGordanChannel u y₁ e) :=
        fun h => hcond ⟨h.1, h.2.1⟩
      rw [ite_eq_right hnot, ite_eq_right hcond]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  by_cases hcond : y₁ = y₂ ∧ IsClebschGordanChannel c d y₁
  · rcases hcond with ⟨rfl, hcd⟩
    rw [ite_eq_left ⟨rfl, hcd⟩, one_mul,
      sum_sixJ_mul_invSixJ_uncond hq ε δ (ζ * θ) a b y₁ e x₁ x₂]
    simp [hcd]
  · rw [ite_eq_right hcond, zero_mul]
    rw [ite_eq_right (fun h => hcond ⟨h.1, h.2.2.1⟩)]

/-- **Mixed Racah–Elliott contraction sum**: contracting the Biedenharn–Elliott pentagon identity
against `invSixJ` over `y ∈ Finset.range (c + d + 1)` collapses the three-step sum to a product of
two `sixJ` entries. -/
theorem sixJ_mixed_racah_elliott_sum (hq : IsGenericQuantumParameter q) (ε δ ζ θ : ℤˣ)
    (a b c d e u w x z' : ℕ) :
    ∑ y ∈ Finset.range (c + d + 1),
        invSixJ hq δ ζ θ b c d x y z' *
          sixJ hq ε δ (ζ * θ) a b y e u x *
          sixJ hq (ε * δ) ζ θ u c d e w y =
      sixJ hq ε (δ * ζ) θ a z' d e w x * sixJ hq ε δ ζ a b c w u z' := by
  have hstep :
      (∑ y ∈ Finset.range (c + d + 1),
          invSixJ hq δ ζ θ b c d x y z' *
            sixJ hq ε δ (ζ * θ) a b y e u x *
            sixJ hq (ε * δ) ζ θ u c d e w y) =
        ∑ y ∈ Finset.range (c + d + 1), ∑ z ∈ Finset.range (b + c + 1),
          (invSixJ hq δ ζ θ b c d x y z' * sixJ hq δ ζ θ b c d x z y) *
            (sixJ hq ε (δ * ζ) θ a z d e w x * sixJ hq ε δ ζ a b c w u z) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_assoc, sixJ_pentagon hq ε δ ζ θ a b c d e u w x y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [hstep, Finset.sum_comm]
  have hcollapse :
      (∑ z ∈ Finset.range (b + c + 1), ∑ y ∈ Finset.range (c + d + 1),
          (invSixJ hq δ ζ θ b c d x y z' * sixJ hq δ ζ θ b c d x z y) *
            (sixJ hq ε (δ * ζ) θ a z d e w x * sixJ hq ε δ ζ a b c w u z)) =
        ∑ z ∈ Finset.range (b + c + 1),
          (if z' = z ∧ IsClebschGordanChannel b c z' ∧ IsClebschGordanChannel z' d x
            then 1 else 0) *
            (sixJ hq ε (δ * ζ) θ a z d e w x * sixJ hq ε δ ζ a b c w u z) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_mul, sum_invSixJ_mul_sixJ_uncond hq δ ζ θ b c d x z' z]
  rw [hcollapse]
  by_cases hz' : IsClebschGordanChannel b c z' ∧ IsClebschGordanChannel z' d x
  · rw [Finset.sum_eq_single z']
    · simp [hz']
    · intro z _ hz
      rw [ite_eq_right (fun h => hz h.1.symm), zero_mul]
    · simp [Nat.lt_succ_of_le hz'.1.le_add]
  · trans 0
    · exact Finset.sum_eq_zero fun z _ => by
        rw [ite_eq_right (fun h => hz' ⟨h.2.1, h.2.2⟩), zero_mul]
    · symm
      by_cases hbc : IsClebschGordanChannel b c z'
      · have hzd : ¬ IsClebschGordanChannel z' d x := fun h => hz' ⟨hbc, h⟩
        rw [sixJ_eq_zero_of_not hq ε (δ * ζ) θ (fun h => hzd h.2.1), zero_mul]
      · rw [sixJ_eq_zero_of_not hq ε δ ζ (fun h => hbc h.2.1), mul_zero]

/-- **Inverse Biedenharn–Elliott pentagon identity** for `invSixJ`, proved purely by finite-sum
contraction from `sixJ_pentagon` and two-sided fourfold kernel invertibility. -/
theorem invSixJ_pentagon (hq : IsGenericQuantumParameter q) (ε δ ζ θ : ℤˣ)
    (a b c d e u w x y : ℕ) :
    invSixJ hq (ε * δ) ζ θ u c d e y w * invSixJ hq ε δ (ζ * θ) a b y e x u =
      ∑ z ∈ Finset.range (b + c + 1),
        invSixJ hq ε δ ζ a b c w z u *
          invSixJ hq ε (δ * ζ) θ a z d e x w *
          invSixJ hq δ ζ θ b c d x y z := by
  let G : ℕ → ℕ → ℕ → ℕ → ℂ := fun y' x' u' w' =>
    ∑ z ∈ Finset.range (b + c + 1),
      invSixJ hq ε δ ζ a b c w' z u' *
        invSixJ hq ε (δ * ζ) θ a z d e x' w' *
        invSixJ hq δ ζ θ b c d x' y' z
  -- Step 1: `G` is a left inverse to `fourfoldRecouplingKernel` on admissible left channels.
  have hGF (u' w' : ℕ) :
      (∑ y' ∈ Finset.range (c + d + 1), ∑ x' ∈ Finset.range (b + c + d + 1),
          G y' x' u w * fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u' w' y' x') =
        if u = u' ∧ w = w' ∧ IsClebschGordanChannel a b u ∧
            IsClebschGordanChannel u c w ∧ IsClebschGordanChannel w d e
        then 1 else 0 := by
    have hswap :
        (∑ y' ∈ Finset.range (c + d + 1), ∑ x' ∈ Finset.range (b + c + d + 1),
            G y' x' u w * fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u' w' y' x') =
          ∑ z ∈ Finset.range (b + c + 1), invSixJ hq ε δ ζ a b c w z u *
            ∑ x' ∈ Finset.range (b + c + d + 1), invSixJ hq ε (δ * ζ) θ a z d e x' w *
              ∑ y' ∈ Finset.range (c + d + 1),
                invSixJ hq δ ζ θ b c d x' y' z *
                  sixJ hq ε δ (ζ * θ) a b y' e u' x' *
                  sixJ hq (ε * δ) ζ θ u' c d e w' y' := by
      calc
        _ = ∑ y' ∈ Finset.range (c + d + 1), ∑ x' ∈ Finset.range (b + c + d + 1),
              ∑ z ∈ Finset.range (b + c + 1),
                invSixJ hq ε δ ζ a b c w z u *
                  (invSixJ hq ε (δ * ζ) θ a z d e x' w *
                    (invSixJ hq δ ζ θ b c d x' y' z *
                      sixJ hq ε δ (ζ * θ) a b y' e u' x' *
                      sixJ hq (ε * δ) ζ θ u' c d e w' y')) := by
              refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x' _ => ?_
              simp only [G, fourfoldRecouplingKernel_def, Finset.sum_mul]
              refine Finset.sum_congr rfl fun z _ => ?_
              ring
        _ = ∑ y' ∈ Finset.range (c + d + 1), ∑ z ∈ Finset.range (b + c + 1),
              ∑ x' ∈ Finset.range (b + c + d + 1),
                invSixJ hq ε δ ζ a b c w z u *
                  (invSixJ hq ε (δ * ζ) θ a z d e x' w *
                    (invSixJ hq δ ζ θ b c d x' y' z *
                      sixJ hq ε δ (ζ * θ) a b y' e u' x' *
                      sixJ hq (ε * δ) ζ θ u' c d e w' y')) := by
              refine Finset.sum_congr rfl fun y' _ => Finset.sum_comm
        _ = ∑ z ∈ Finset.range (b + c + 1), ∑ y' ∈ Finset.range (c + d + 1),
              ∑ x' ∈ Finset.range (b + c + d + 1),
                invSixJ hq ε δ ζ a b c w z u *
                  (invSixJ hq ε (δ * ζ) θ a z d e x' w *
                    (invSixJ hq δ ζ θ b c d x' y' z *
                      sixJ hq ε δ (ζ * θ) a b y' e u' x' *
                      sixJ hq (ε * δ) ζ θ u' c d e w' y')) := Finset.sum_comm
        _ = ∑ z ∈ Finset.range (b + c + 1), ∑ x' ∈ Finset.range (b + c + d + 1),
              ∑ y' ∈ Finset.range (c + d + 1),
                invSixJ hq ε δ ζ a b c w z u *
                  (invSixJ hq ε (δ * ζ) θ a z d e x' w *
                    (invSixJ hq δ ζ θ b c d x' y' z *
                      sixJ hq ε δ (ζ * θ) a b y' e u' x' *
                      sixJ hq (ε * δ) ζ θ u' c d e w' y')) := by
              refine Finset.sum_congr rfl fun z _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x' _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
    rw [hswap]
    have hmid (z : ℕ) (hz : z ∈ Finset.range (b + c + 1)) :
        (∑ x' ∈ Finset.range (b + c + d + 1), invSixJ hq ε (δ * ζ) θ a z d e x' w *
            ∑ y' ∈ Finset.range (c + d + 1),
              invSixJ hq δ ζ θ b c d x' y' z *
                sixJ hq ε δ (ζ * θ) a b y' e u' x' *
                sixJ hq (ε * δ) ζ θ u' c d e w' y') =
          (if w = w' ∧ IsClebschGordanChannel w d e then 1 else 0) *
            sixJ hq ε δ ζ a b c w' u' z := by
      have hz_le : z + d + 1 ≤ b + c + d + 1 := by
        have := Nat.le_of_lt_succ (Finset.mem_range.mp hz)
        omega
      calc
        _ = ∑ x' ∈ Finset.range (b + c + d + 1),
              (invSixJ hq ε (δ * ζ) θ a z d e x' w * sixJ hq ε (δ * ζ) θ a z d e w' x') *
                sixJ hq ε δ ζ a b c w' u' z := by
              refine Finset.sum_congr rfl fun x' _ => ?_
              rw [sixJ_mixed_racah_elliott_sum hq ε δ ζ θ a b c d e u' w' x' z, mul_assoc]
        _ = (∑ x' ∈ Finset.range (b + c + d + 1),
              invSixJ hq ε (δ * ζ) θ a z d e x' w * sixJ hq ε (δ * ζ) θ a z d e w' x') *
              sixJ hq ε δ ζ a b c w' u' z := (Finset.sum_mul _ _ _).symm
        _ = (∑ x' ∈ Finset.range (z + d + 1),
              invSixJ hq ε (δ * ζ) θ a z d e x' w * sixJ hq ε (δ * ζ) θ a z d e w' x') *
              sixJ hq ε δ ζ a b c w' u' z := by
              rw [sum_range_eq_sum_range_of_le hz_le _ (fun x' hx' => by
                rw [invSixJ_eq_zero_of_not hq ε (δ * ζ) θ (fun h => by
                  have := h.1.1.le_add; omega), zero_mul])]
        _ = (if w = w' ∧ IsClebschGordanChannel a z w ∧ IsClebschGordanChannel w d e
              then 1 else 0) * sixJ hq ε δ ζ a b c w' u' z := by
              rw [sum_invSixJ_mul_sixJ_uncond hq ε (δ * ζ) θ a z d e w w']
        _ = _ := by
              by_cases hw : w = w' ∧ IsClebschGordanChannel w d e
              · rcases hw with ⟨rfl, hwd⟩
                by_cases haz : IsClebschGordanChannel a z w
                · simp [hwd, haz]
                · rw [sixJ_eq_zero_of_not hq ε δ ζ (fun h => haz h.2.2), mul_zero, mul_zero]
              · have hnot : ¬ (w = w' ∧ IsClebschGordanChannel a z w ∧
                    IsClebschGordanChannel w d e) := fun h => hw ⟨h.1, h.2.2⟩
                rw [ite_eq_right hnot, ite_eq_right hw]
    rw [Finset.sum_congr rfl fun z hz => by rw [hmid z hz]]
    by_cases hw : w = w' ∧ IsClebschGordanChannel w d e
    · rcases hw with ⟨rfl, hwd⟩
      simp only [hwd, and_self, ↓reduceIte, one_mul, true_and, and_true]
      exact sum_invSixJ_mul_sixJ_uncond hq ε δ ζ a b c w u u'
    · simp only [hw, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero]
      rw [ite_eq_right (fun h => hw ⟨h.2.1, h.2.2.2.2⟩)]
  -- Step 2: contract `G * F = I_left` on the right against `invFourfoldRecouplingKernel`.
  have hcontract :
      (∑ u' ∈ Finset.range (a + b + 1), ∑ w' ∈ Finset.range (a + b + c + 1),
          (∑ y' ∈ Finset.range (c + d + 1), ∑ x' ∈ Finset.range (b + c + d + 1),
            G y' x' u w * fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u' w' y' x') *
            invFourfoldRecouplingKernel hq ε δ ζ θ a b c d e y x u' w') =
        (∑ y' ∈ Finset.range (c + d + 1), ∑ x' ∈ Finset.range (b + c + d + 1),
          G y' x' u w *
            (∑ u' ∈ Finset.range (a + b + 1), ∑ w' ∈ Finset.range (a + b + c + 1),
              fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u' w' y' x' *
                invFourfoldRecouplingKernel hq ε δ ζ θ a b c d e y x u' w')) := by
    calc
      _ = ∑ u' ∈ Finset.range (a + b + 1), ∑ w' ∈ Finset.range (a + b + c + 1),
            ∑ y' ∈ Finset.range (c + d + 1), ∑ x' ∈ Finset.range (b + c + d + 1),
              G y' x' u w *
                (fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u' w' y' x' *
                  invFourfoldRecouplingKernel hq ε δ ζ θ a b c d e y x u' w') := by
            refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun w' _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y' _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x' _ => mul_assoc _ _ _
      _ = ∑ u' ∈ Finset.range (a + b + 1), ∑ y' ∈ Finset.range (c + d + 1),
            ∑ w' ∈ Finset.range (a + b + c + 1), ∑ x' ∈ Finset.range (b + c + d + 1),
              G y' x' u w *
                (fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u' w' y' x' *
                  invFourfoldRecouplingKernel hq ε δ ζ θ a b c d e y x u' w') := by
            refine Finset.sum_congr rfl fun u' _ => Finset.sum_comm
      _ = ∑ y' ∈ Finset.range (c + d + 1), ∑ u' ∈ Finset.range (a + b + 1),
            ∑ w' ∈ Finset.range (a + b + c + 1), ∑ x' ∈ Finset.range (b + c + d + 1),
              G y' x' u w *
                (fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u' w' y' x' *
                  invFourfoldRecouplingKernel hq ε δ ζ θ a b c d e y x u' w') := Finset.sum_comm
      _ = ∑ y' ∈ Finset.range (c + d + 1), ∑ u' ∈ Finset.range (a + b + 1),
            ∑ x' ∈ Finset.range (b + c + d + 1), ∑ w' ∈ Finset.range (a + b + c + 1),
              G y' x' u w *
                (fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u' w' y' x' *
                  invFourfoldRecouplingKernel hq ε δ ζ θ a b c d e y x u' w') := by
            refine Finset.sum_congr rfl fun y' _ =>
              Finset.sum_congr rfl fun u' _ => Finset.sum_comm
      _ = ∑ y' ∈ Finset.range (c + d + 1), ∑ x' ∈ Finset.range (b + c + d + 1),
            ∑ u' ∈ Finset.range (a + b + 1), ∑ w' ∈ Finset.range (a + b + c + 1),
              G y' x' u w *
                (fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u' w' y' x' *
                  invFourfoldRecouplingKernel hq ε δ ζ θ a b c d e y x u' w') := by
            refine Finset.sum_congr rfl fun y' _ => Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u' _ => (Finset.mul_sum _ _ _).symm
  -- Evaluate both sides of `hcontract`.
  have hlhs :
      (∑ u' ∈ Finset.range (a + b + 1), ∑ w' ∈ Finset.range (a + b + c + 1),
          (∑ y' ∈ Finset.range (c + d + 1), ∑ x' ∈ Finset.range (b + c + d + 1),
            G y' x' u w * fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u' w' y' x') *
            invFourfoldRecouplingKernel hq ε δ ζ θ a b c d e y x u' w') =
        invFourfoldRecouplingKernel hq ε δ ζ θ a b c d e y x u w := by
    simp_rw [hGF]
    by_cases hL : IsClebschGordanChannel a b u ∧ IsClebschGordanChannel u c w ∧
        IsClebschGordanChannel w d e
    · have hu_mem : u ∈ Finset.range (a + b + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hL.1.le_add)
      have hw_mem : w ∈ Finset.range (a + b + c + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hL.2.1.le_add (by
          have := hL.1.le_add; omega)))
      rw [Finset.sum_eq_single u, Finset.sum_eq_single w]
      · simp [hL]
      · intro w' _ hw'
        rw [ite_eq_right (fun h => hw' h.2.1.symm), zero_mul]
      · intro hw_not; exact absurd hw_mem hw_not
      · intro u' _ hu'
        exact Finset.sum_eq_zero fun w' _ => by
          rw [ite_eq_right (fun h => hu' h.1.symm), zero_mul]
      · intro hu_not; exact absurd hu_mem hu_not
    · trans 0
      · exact Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun w' _ => by
          rw [ite_eq_right (fun h => hL ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩), zero_mul]
      · symm
        simp only [invFourfoldRecouplingKernel_def]
        by_cases hucw : IsClebschGordanChannel u c w ∧ IsClebschGordanChannel w d e
        · have hab : ¬ IsClebschGordanChannel a b u := fun h => hL ⟨h, hucw.1, hucw.2⟩
          rw [invSixJ_eq_zero_of_not hq ε δ (ζ * θ) (fun h => hab h.2.1), mul_zero]
        · rw [invSixJ_eq_zero_of_not hq (ε * δ) ζ θ (fun h => hucw h.2), zero_mul]
  have hrhs :
      (∑ y' ∈ Finset.range (c + d + 1), ∑ x' ∈ Finset.range (b + c + d + 1),
          G y' x' u w *
            (∑ u' ∈ Finset.range (a + b + 1), ∑ w' ∈ Finset.range (a + b + c + 1),
              fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u' w' y' x' *
                invFourfoldRecouplingKernel hq ε δ ζ θ a b c d e y x u' w')) =
        G y x u w := by
    simp_rw [fourfoldRecouplingKernel_mul_inv]
    by_cases hR : IsClebschGordanChannel c d y ∧ IsClebschGordanChannel b y x ∧
        IsClebschGordanChannel a x e
    · have hy_mem : y ∈ Finset.range (c + d + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hR.1.le_add)
      have hx_mem : x ∈ Finset.range (b + c + d + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hR.2.1.le_add (by
          have := hR.1.le_add; omega)))
      rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
      · simp [hR]
      · intro x' _ hx'
        rw [ite_eq_right (fun h => hx' h.2.1), mul_zero]
      · intro hx_not; exact absurd hx_mem hx_not
      · intro y' _ hy'
        exact Finset.sum_eq_zero fun x' _ => by
          rw [ite_eq_right (fun h => hy' h.1), mul_zero]
      · intro hy_not; exact absurd hy_mem hy_not
    · trans 0
      · exact Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun x' _ => by
          have hnot : ¬ (y' = y ∧ x' = x ∧ IsClebschGordanChannel c d y' ∧
              IsClebschGordanChannel b y' x' ∧ IsClebschGordanChannel a x' e) := by
            rintro ⟨rfl, rfl, h1, h2, h3⟩
            exact hR ⟨h1, h2, h3⟩
          rw [ite_eq_right hnot, mul_zero]
      · symm
        exact Finset.sum_eq_zero fun z _ => by
          by_cases hcdx : IsClebschGordanChannel c d y ∧ IsClebschGordanChannel b y x
          · have hax : ¬ IsClebschGordanChannel a x e := fun h => hR ⟨hcdx.1, hcdx.2, h⟩
            rw [invSixJ_eq_zero_of_not hq ε (δ * ζ) θ (fun h => hax h.1.2), mul_zero, zero_mul]
          · rw [invSixJ_eq_zero_of_not hq δ ζ θ (fun h => hcdx h.1), mul_zero]
  exact hlhs.symm.trans (hcontract.trans hrhs)

/-- Helper: on matching total highest weight `e`, `quadRecouplingHom` acts on every ladder vector
`v_l` by scalar multiplication by `fourfoldRecouplingKernel`. -/
private theorem quadRecouplingHom_vec_eq_fourfoldRecouplingKernel_smul [Fact (q ≠ 0)]
    (hq : IsGenericQuantumParameter q) {a b c d : ℕ} {ε δ ζ θ : ℤˣ}
    (i₁ : Fin (min a b + 1)) (i₂ : Fin (min (a + b - 2 * (i₁ : ℕ)) c + 1))
    (i₃ : Fin (min (a + b - 2 * (i₁ : ℕ) + c - 2 * (i₂ : ℕ)) d + 1))
    (r₁ : Fin (min c d + 1)) (r₂ : Fin (min b (c + d - 2 * (r₁ : ℕ)) + 1))
    (r₃ : Fin (min a (b + (c + d - 2 * (r₁ : ℕ)) - 2 * (r₂ : ℕ)) + 1))
    (he : a + b - 2 * (i₁ : ℕ) + c - 2 * (i₂ : ℕ) + d - 2 * (i₃ : ℕ) =
      a + (b + (c + d - 2 * (r₁ : ℕ)) - 2 * (r₂ : ℕ)) - 2 * (r₃ : ℕ)) (l : ℤ) :
    quadRecouplingHom (ε := ε) (δ := δ) (ζ := ζ) (θ := θ) hq i₁ i₂ i₃ r₁ r₂ r₃ (vec q _ _ l) =
      fourfoldRecouplingKernel hq ε δ ζ θ a b c d
          (a + b - 2 * (i₁ : ℕ) + c - 2 * (i₂ : ℕ) + d - 2 * (i₃ : ℕ))
          (a + b - 2 * (i₁ : ℕ))
          (a + b - 2 * (i₁ : ℕ) + c - 2 * (i₂ : ℕ))
          (c + d - 2 * (r₁ : ℕ))
          (b + (c + d - 2 * (r₁ : ℕ)) - 2 * (r₂ : ℕ)) •
        vec q _ _ l := by
  rw [quadRecouplingHom_vec_eq_sum_recouplingCoeff_mul_smul hq i₁ i₂ i₃ r₁ r₂ r₃ l]
  congr 1
  simp only [fourfoldRecouplingKernel_def]
  by_cases huy : IsClebschGordanChannel (a + b - 2 * (i₁ : ℕ)) (c + d - 2 * (r₁ : ℕ))
      (a + b - 2 * (i₁ : ℕ) + c - 2 * (i₂ : ℕ) + d - 2 * (i₃ : ℕ))
  · rw [Finset.sum_eq_single huy.index]
    · have he_uy := huy.sub_two_mul_index
      rw [recouplingCoeff_eq_ite hq ε δ (ζ * θ), ite_eq_left (he_uy.trans he),
        recouplingCoeff_eq_ite hq (ε * δ) ζ θ, ite_eq_left he_uy.symm, he_uy]
    · intro p₂ _ hp₂
      rw [recouplingCoeff_eq_zero_of_ne_index_right hq (ε * δ) ζ θ rfl huy hp₂, mul_zero]
    · simp
  · rw [sixJ_eq_zero_of_not hq ε δ (ζ * θ) (fun h => huy h.1.2), zero_mul]
    exact Finset.sum_eq_zero fun p₂ _ => by
      rw [recouplingCoeff_eq_zero_of_not_channel_right hq (ε * δ) ζ θ rfl huy, mul_zero]

/-- **Unified pentagon recoupling coherence theorem**: on any fourfold channel with matching total
highest weight `e`, `quadRecouplingHom` along Mac Lane's pentagon acts on every ladder vector `v_l`
by the two-step kernel `fourfoldRecouplingKernel`, which satisfies the forward Biedenharn–Elliott
pentagon identity, the mixed Racah–Elliott contraction sum, and the inverse Biedenharn–Elliott
pentagon identity. -/
theorem sixJ_pentagon_recoupling_coherence [Fact (q ≠ 0)] (hq : IsGenericQuantumParameter q)
    (ε δ ζ θ : ℤˣ) {a b c d : ℕ}
    (i₁ : Fin (min a b + 1)) (i₂ : Fin (min (a + b - 2 * (i₁ : ℕ)) c + 1))
    (i₃ : Fin (min (a + b - 2 * (i₁ : ℕ) + c - 2 * (i₂ : ℕ)) d + 1))
    (r₁ : Fin (min c d + 1)) (r₂ : Fin (min b (c + d - 2 * (r₁ : ℕ)) + 1))
    (r₃ : Fin (min a (b + (c + d - 2 * (r₁ : ℕ)) - 2 * (r₂ : ℕ)) + 1))
    (he : a + b - 2 * (i₁ : ℕ) + c - 2 * (i₂ : ℕ) + d - 2 * (i₃ : ℕ) =
      a + (b + (c + d - 2 * (r₁ : ℕ)) - 2 * (r₂ : ℕ)) - 2 * (r₃ : ℕ)) :
    let u := a + b - 2 * (i₁ : ℕ)
    let w := u + c - 2 * (i₂ : ℕ)
    let e := w + d - 2 * (i₃ : ℕ)
    let y := c + d - 2 * (r₁ : ℕ)
    let x := b + y - 2 * (r₂ : ℕ)
    (∀ l : ℤ,
      quadRecouplingHom (ε := ε) (δ := δ) (ζ := ζ) (θ := θ) hq i₁ i₂ i₃ r₁ r₂ r₃ (vec q _ _ l) =
        (∑ z ∈ Finset.range (b + c + 1),
          sixJ hq δ ζ θ b c d x z y *
            sixJ hq ε (δ * ζ) θ a z d e w x *
            sixJ hq ε δ ζ a b c w u z) • vec q _ _ l) ∧
    (fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u w y x =
      ∑ z ∈ Finset.range (b + c + 1),
        sixJ hq δ ζ θ b c d x z y *
          sixJ hq ε (δ * ζ) θ a z d e w x *
          sixJ hq ε δ ζ a b c w u z) ∧
    (∀ z' : ℕ,
      ∑ y' ∈ Finset.range (c + d + 1),
          invSixJ hq δ ζ θ b c d x y' z' *
            fourfoldRecouplingKernel hq ε δ ζ θ a b c d e u w y' x =
        sixJ hq ε (δ * ζ) θ a z' d e w x * sixJ hq ε δ ζ a b c w u z') ∧
    (invFourfoldRecouplingKernel hq ε δ ζ θ a b c d e y x u w =
      ∑ z ∈ Finset.range (b + c + 1),
        invSixJ hq ε δ ζ a b c w z u *
          invSixJ hq ε (δ * ζ) θ a z d e x w *
          invSixJ hq δ ζ θ b c d x y z) := by
  intro u w e y x
  refine ⟨fun l => ?_, fourfoldRecouplingKernel_eq_threeStep_sum hq ε δ ζ θ a b c d e u w y x,
    fun z' => ?_, invSixJ_pentagon hq ε δ ζ θ a b c d e u w x y⟩
  · rw [quadRecouplingHom_vec_eq_fourfoldRecouplingKernel_smul hq i₁ i₂ i₃ r₁ r₂ r₃ he l,
      fourfoldRecouplingKernel_eq_threeStep_sum]
  · simpa only [fourfoldRecouplingKernel_def, mul_assoc] using
      sixJ_mixed_racah_elliott_sum hq ε δ ζ θ a b c d e u w x z'

end PentagonSums

/-! ### Concrete non-degenerate witness -/

/-- Explicit channel bijection between `LeftSixJChannel 1 1 1 1` and `RightSixJChannel 1 1 1 1`. -/
private def channelEquiv1111 :
    LeftSixJChannel 1 1 1 1 ≃ RightSixJChannel 1 1 1 1 where
  toFun u := ⟨u.1, u.2.1, by
    have hu2 := u.2.2
    rw [isClebschGordanChannel_iff] at hu2 ⊢
    rcases hu2 with ⟨h1, h2, h3, ⟨t, ht⟩⟩
    exact ⟨by omega, by omega, by omega, ⟨t, by omega⟩⟩⟩
  invFun v := ⟨v.1, v.2.1, by
    have hv2 := v.2.2
    rw [isClebschGordanChannel_iff] at hv2 ⊢
    rcases hv2 with ⟨h1, h2, h3, ⟨t, ht⟩⟩
    exact ⟨by omega, by omega, by omega, ⟨t, by omega⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Concrete non-degenerate witness at the generic parameter `q = 2` on the four-weight spin-`1/2`
triple product `(m, n, p, k) = (1, 1, 1, 1)`: the channel spaces have cardinality `2`, the reindexed
`2 × 2` six-weight matrix is invertible with nonzero determinant, and the stretched boundary values
of `sixJ` and `invSixJ` both equal `1`. -/
theorem sixJ_nondegenerate_witness :
    ∃ (hq : IsGenericQuantumParameter (2 : ℂ))
      (e : LeftSixJChannel 1 1 1 1 ≃ RightSixJChannel 1 1 1 1),
      Fintype.card (LeftSixJChannel 1 1 1 1) = 2 ∧
      Fintype.card (RightSixJChannel 1 1 1 1) = 2 ∧
      IsUnit ((sixJMatrix hq 1 1 1 1 1 1 1).submatrix e _root_.id) ∧
      ((sixJMatrix hq 1 1 1 1 1 1 1).submatrix e _root_.id).det ≠ 0 ∧
      sixJ hq 1 1 1 1 1 1 3 2 2 = 1 ∧
      invSixJ hq 1 1 1 1 1 1 3 2 2 = 1 := by
  have hq := isGenericQuantumParameter_two
  have hcardL : Fintype.card (LeftSixJChannel 1 1 1 1) = 2 := by
    have hmem0 : IsClebschGordanChannel 1 1 0 ∧ IsClebschGordanChannel 0 1 1 :=
      mem_leftSixJChannel_iff.mpr
        ⟨⟨by omega, by omega, by omega, ⟨1, by omega⟩⟩,
         ⟨by omega, by omega, by omega, ⟨0, by omega⟩⟩⟩
    have hmem2 : IsClebschGordanChannel 1 1 2 ∧ IsClebschGordanChannel 2 1 1 :=
      mem_leftSixJChannel_iff.mpr
        ⟨⟨by omega, by omega, by omega, ⟨0, by omega⟩⟩,
         ⟨by omega, by omega, by omega, ⟨1, by omega⟩⟩⟩
    let eqv : LeftSixJChannel 1 1 1 1 ≃ Bool :=
      { toFun := fun u => u.1 == 0
        invFun := fun b => if b then ⟨0, hmem0⟩ else ⟨2, hmem2⟩
        left_inv := fun u => by
          have hu := mem_leftSixJChannel_iff.mp u.2
          have hval : u.1 = 0 ∨ u.1 = 2 := by
            rcases hu.1.2.2.2 with ⟨t, ht⟩
            omega
          rcases hval with h0 | h2
          · exact Subtype.ext (by simp [h0])
          · exact Subtype.ext (by simp [h2])
        right_inv := fun b => by cases b <;> rfl }
    rw [Fintype.card_congr eqv, Fintype.card_bool]
  refine ⟨hq, channelEquiv1111, hcardL,
    (card_leftSixJChannel_eq_card_rightSixJChannel 1 1 1 1).symm.trans hcardL,
    sixJMatrix_isUnit hq 1 1 1 channelEquiv1111,
    sixJMatrix_det_ne_zero hq 1 1 1 channelEquiv1111,
    sixJ_add_add hq 1 1 1 1 1 1,
    invSixJ_add_add hq 1 1 1 1 1 1⟩

end Algebra.QuantumSixJInterop
