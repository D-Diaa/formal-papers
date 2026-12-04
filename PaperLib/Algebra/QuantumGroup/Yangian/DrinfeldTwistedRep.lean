/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.Yangian.DrinfeldTwisted

/-!
# Evaluation Representation and Witnesses for Type AIII Twisted Yangians

This module constructs an explicit evaluation representation in `M₄(M₂(R))` of the quasi-split
twisted Yangian `TwistedYangian R (CartanMatrix.A 3) (TauCeti.graphPermA 3) 1` over any
commutative `ℚ`-algebra `R`, proving `h_{0, 0} ≠ 0` and `h_{1, 0} = 0` under standard Lean axioms.

## Main declarations

* `Yangian.DrinfeldTwisted.typeAIIIThreeEvalHom`: explicit `M₄(M₂(R))` representation of the
  type `AIII₃` twisted Yangian at `ℏ = 1`.
* `Yangian.DrinfeldTwisted.typeAIIIThreeEvalHom_hGen`,
  `Yangian.DrinfeldTwisted.typeAIIIThreeEvalHom_bGen`, `Yangian.DrinfeldTwisted.a3Hg`,
  `Yangian.DrinfeldTwisted.a3Bg`: generator images and `@[simp]` evaluation API.
* `Yangian.DrinfeldTwisted.typeAIII_three_hGen_zero_ne_zero`: non-vanishing of `h_{0, 0}` over any
  nontrivial commutative `ℚ`-algebra `R`.
* `Yangian.DrinfeldTwisted.typeAIII_three_witness`: simultaneous witness `h_{0, 0} ≠ 0` and
  `h_{1, 0} = 0` over `ℚ`.
-/

public section

namespace Yangian.DrinfeldTwisted

/-- Base `4 × 4` integer Cartan matrices `H₀, H₁, H₂` for the type `AIII₃` evaluation
representation. -/
@[expose]
def a3MatH (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℤ :=
  match i.1 with
  | 0 => Matrix.diagonal ![-1, 1, 1, -1]
  | 1 => Matrix.diagonal ![0, -1, -1, 0]
  | _ => Matrix.diagonal ![1, -1, -1, 1]

/-- Definitional unfolding of `a3MatH`. -/
theorem a3MatH_def (i : Fin 3) :
    a3MatH i =
      match i.1 with
      | 0 => Matrix.diagonal ![-1, 1, 1, -1]
      | 1 => Matrix.diagonal ![0, -1, -1, 0]
      | _ => Matrix.diagonal ![1, -1, -1, 1] := rfl

/-- Entrywise evaluation of `a3MatH`. -/
@[simp]
theorem a3MatH_apply (i : Fin 3) (a b : Fin 4) :
    a3MatH i a b =
      (match i.1 with
        | 0 => Matrix.diagonal ![-1, 1, 1, -1]
        | 1 => Matrix.diagonal ![0, -1, -1, 0]
        | _ => Matrix.diagonal ![1, -1, -1, 1]) a b := rfl

/-- Base `4 × 4` integer twisted root matrices `B₀, B₁, B₂` for the type `AIII₃` evaluation
representation. -/
@[expose]
def a3MatB (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun a b => match i.1 with
    | 0 => if (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) then 1 else 0
    | 1 => if (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) then 1 else 0
    | _ => if (a = 0 ∧ b = 1) ∨ (a = 3 ∧ b = 2) then 1 else 0

/-- Definitional unfolding of `a3MatB`. -/
theorem a3MatB_def (i : Fin 3) :
    a3MatB i =
      Matrix.of fun a b => match i.1 with
        | 0 => if (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) then 1 else 0
        | 1 => if (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) then 1 else 0
        | _ => if (a = 0 ∧ b = 1) ∨ (a = 3 ∧ b = 2) then 1 else 0 := rfl

/-- Entrywise evaluation of `a3MatB`. -/
@[simp]
theorem a3MatB_apply (i : Fin 3) (a b : Fin 4) :
    a3MatB i a b =
      match i.1 with
      | 0 => if (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) then 1 else 0
      | 1 => if (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) then 1 else 0
      | _ => if (a = 0 ∧ b = 1) ∨ (a = 3 ∧ b = 2) then 1 else 0 := rfl

private def a3CommHB (i j : Fin 3) : ℤ :=
  match i.1, j.1 with
  | 0, 0 => 2
  | 0, 2 => -2
  | 1, 0 => -1
  | 1, 2 => 1
  | 2, 0 => -2
  | 2, 2 => 2
  | _, _ => 0

private def a3AntiHB (i j : Fin 3) : ℤ :=
  match i.1, j.1 with
  | 0, 1 => 2
  | 1, 0 => -1
  | 1, 1 => -2
  | 1, 2 => -1
  | 2, 1 => -2
  | _, _ => 0

private def a3SignBB (i j : Fin 3) : ℤ :=
  match i.1, j.1 with
  | 1, 0 => 1
  | 2, 1 => 1
  | _, _ => -1

/-- Scalar integer time-mode table for Cartan generators `h_{i, r}` in `typeAIIIThreeEvalHom`. -/
@[expose]
def a3CHZ (i : Fin 3) (r : ℕ) : ℤ :=
  match i.1 with
  | 0 => 1
  | 1 => if r = 1 then 2 else 0
  | _ => (-1 : ℤ) ^ r

/-- Definitional unfolding of `a3CHZ`. -/
theorem a3CHZ_def (i : Fin 3) (r : ℕ) :
    a3CHZ i r =
      match i.1 with
      | 0 => 1
      | 1 => if r = 1 then 2 else 0
      | _ => (-1 : ℤ) ^ r := rfl

/-- Scalar integer time-mode table for twisted root generators `b_{i, r}` in
`typeAIIIThreeEvalHom`. -/
@[expose]
def a3CBZ (i : Fin 3) (r : ℕ) : ℤ :=
  match i.1 with
  | 0 => 1
  | 1 => if r = 0 then 1 else 0
  | _ => (-1 : ℤ) ^ r

/-- Definitional unfolding of `a3CBZ`. -/
theorem a3CBZ_def (i : Fin 3) (r : ℕ) :
    a3CBZ i r =
      match i.1 with
      | 0 => 1
      | 1 => if r = 0 then 1 else 0
      | _ => (-1 : ℤ) ^ r := rfl

private lemma a3MatH_mul_comm (i j : Fin 3) : a3MatH i * a3MatH j = a3MatH j * a3MatH i := by
  fin_cases i <;> fin_cases j <;> decide

private lemma a3MatH_comm_B (i j : Fin 3) :
    a3MatH i * a3MatB j - a3MatB j * a3MatH i = a3CommHB i j • a3MatB j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma a3MatH_anti_B (i j : Fin 3) :
    a3MatH i * a3MatB j + a3MatB j * a3MatH i = a3AntiHB i j • a3MatB j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma a3MatB_sq_zero (i : Fin 3) (hi : i = 0 ∨ i = 2) :
    a3MatB i * a3MatB i = 0 := by
  fin_cases i
  · decide
  · rcases hi with h | h <;> exact absurd h (by decide)
  · decide

private lemma a3MatB_sq_1 : a3MatB 1 * a3MatB 1 = -a3MatH 1 := by decide

private lemma a3MatB_comm_tau (i j : Fin 3) (hC : CartanMatrix.A 3 i j = 0) :
    a3MatB i * a3MatB j - a3MatB j * a3MatB i = -a3MatH j := by
  fin_cases i <;> fin_cases j <;> revert hC <;> decide

private lemma a3MatB_adj_comm (i j : Fin 3) (hC : CartanMatrix.A 3 i j = -1) :
    a3MatB i * a3MatB j + a3MatB j * a3MatB i =
      a3SignBB i j • (a3MatB i * a3MatB j - a3MatB j * a3MatB i) := by
  fin_cases i <;> fin_cases j <;> revert hC <;> decide

private lemma a3MatB_serre_nf (i j : Fin 3) (hC : CartanMatrix.A 3 i j = -1)
    (hi : TauCeti.graphPermA 3 i ≠ i) :
    a3MatB i * (a3MatB i * a3MatB j - a3MatB j * a3MatB i) -
      (a3MatB i * a3MatB j - a3MatB j * a3MatB i) * a3MatB i = 0 := by
  rw [TauCeti.graphPermA_apply] at hi
  fin_cases i <;> fin_cases j <;> revert hC hi <;> decide

private lemma a3MatB_serre_fix (i j : Fin 3) (hC : CartanMatrix.A 3 i j = -1)
    (hi : TauCeti.graphPermA 3 i = i) :
    a3MatB i * (a3MatB i * a3MatB j - a3MatB j * a3MatB i) -
      (a3MatB i * a3MatB j - a3MatB j * a3MatB i) * a3MatB i = a3MatB j := by
  rw [TauCeti.graphPermA_apply] at hi
  fin_cases i <;> fin_cases j <;> revert hC hi <;> decide

private lemma a3_cartan_cases (i j : Fin 3) :
    CartanMatrix.A 3 i j = 0 ∨ CartanMatrix.A 3 i j = -1 ∨ (i = j ∧ CartanMatrix.A 3 i j = 2) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma a3_tau_ne_of_adj (i j : Fin 3) (hC : CartanMatrix.A 3 i j = -1) :
    TauCeti.graphPermA 3 i ≠ j := by
  rw [TauCeti.graphPermA_apply]; fin_cases i <;> fin_cases j <;> revert hC <;> decide

private lemma a3_tau_of_orth (i j : Fin 3) (hC : CartanMatrix.A 3 i j = 0) :
    TauCeti.graphPermA 3 i = j ∧ (i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0) := by
  rw [TauCeti.graphPermA_apply]; fin_cases i <;> fin_cases j <;> revert hC <;> decide

private lemma a3_hsct (i : Fin 3) :
    CartanMatrix.A 3 i (TauCeti.graphPermA 3 i) ≠ -1 := by
  rw [TauCeti.graphPermA_apply]; fin_cases i <;> decide

private lemma a3_h0b_z (i j : Fin 3) :
    a3CHZ i 0 * a3CommHB i j =
      CartanMatrix.A 3 i j - CartanMatrix.A 3 (TauCeti.graphPermA 3 i) j := by
  rw [TauCeti.graphPermA_apply]; fin_cases i <;> fin_cases j <;> decide

private lemma a3_h1b_z (i j : Fin 3) (r : ℕ) :
    a3CHZ i 1 * a3CBZ j r * a3CommHB i j =
      (CartanMatrix.A 3 i j + CartanMatrix.A 3 (TauCeti.graphPermA 3 i) j) * a3CBZ j (r + 1) +
        (CartanMatrix.A 3 i j - CartanMatrix.A 3 (TauCeti.graphPermA 3 i) j) *
          (a3CHZ i 0 * a3CBZ j r * a3AntiHB i j) := by
  rw [TauCeti.graphPermA_apply]
  rcases r with _ | r <;> fin_cases i <;> fin_cases j <;>
    simp [a3CHZ, a3CBZ, a3CommHB, a3AntiHB, CartanMatrix.A, pow_succ'] <;>
    ring

private lemma a3_hbr_z (i j : Fin 3) (r s : ℕ) :
    a3CHZ i (r + 2) * a3CBZ j s * a3CommHB i j - a3CHZ i r * a3CBZ j (s + 2) * a3CommHB i j =
      (CartanMatrix.A 3 i j - CartanMatrix.A 3 (TauCeti.graphPermA 3 i) j) *
          (a3CHZ i (r + 1) * a3CBZ j s * a3AntiHB i j) +
        (CartanMatrix.A 3 i j + CartanMatrix.A 3 (TauCeti.graphPermA 3 i) j) *
          (a3CHZ i r * a3CBZ j (s + 1) * a3AntiHB i j) +
        (CartanMatrix.A 3 i j * CartanMatrix.A 3 (TauCeti.graphPermA 3 i) j) *
          (a3CHZ i r * a3CBZ j s * a3CommHB i j) := by
  rcases r with _ | _ | r <;> rcases s with _ | s <;>
    fin_cases i <;> fin_cases j <;>
    simp [TauCeti.graphPermA_apply, Fin.rev, a3CHZ, a3CBZ, a3CommHB, a3AntiHB,
      CartanMatrix.A, pow_succ'];
    ring

private lemma a3_bbr_adj_z (i j : Fin 3) (hC : CartanMatrix.A 3 i j = -1) (r s : ℕ) :
    a3CBZ i (r + 1) * a3CBZ j s - a3CBZ i r * a3CBZ j (s + 1) =
      CartanMatrix.A 3 i j * (a3CBZ i r * a3CBZ j s * a3SignBB i j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [CartanMatrix.A, Matrix.of_apply] at hC ⊢ <;>
    (try exact absurd hC (by decide)) <;>
    simp [a3CBZ, a3SignBB, pow_succ'] <;>
    split_ifs <;>
    ring

/-- Symplectic `2 × 2` block `J₂ = [[0, -1], [1, 0]]`. -/
@[expose]
def jMat2 (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun a b => if a = 0 ∧ b = 1 then -1 else if a = 1 ∧ b = 0 then 1 else 0

/-- Definitional unfolding of `jMat2`. -/
theorem jMat2_def (R : Type*) [Ring R] :
    jMat2 R =
      Matrix.of fun a b => if a = 0 ∧ b = 1 then -1 else if a = 1 ∧ b = 0 then 1 else 0 := rfl

/-- Entrywise evaluation of `jMat2`. -/
@[simp]
theorem jMat2_apply (R : Type*) [Ring R] (a b : Fin 2) :
    jMat2 R a b = if a = 0 ∧ b = 1 then -1 else if a = 1 ∧ b = 0 then 1 else 0 := rfl

private lemma jMat2_sq (R : Type*) [Ring R] : jMat2 R * jMat2 R = -1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [jMat2, Matrix.mul_apply]

private lemma smul_half_two_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    algebraMap ℚ R (1 / 2) * (2 : R) = 1 := by
  rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num

private lemma comm_smul_l {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (c : R) (x y : A) :
    comm (c • x) y = c • comm x y := by
  simp only [comm_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma comm_smul_r {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (c : R) (x y : A) :
    comm x (c • y) = c • comm x y := by
  simp only [comm_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma anticomm_smul_l {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (c : R) (x y : A) :
    anticomm (c • x) y = c • anticomm x y := by
  simp only [anticomm_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add]

private lemma anticomm_smul_r {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (c : R) (x y : A) :
    anticomm x (c • y) = c • anticomm x y := by
  simp only [anticomm_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add]

/-- Block-scalar embedding `M₄(ℤ) →+* M₄(M₂(R))` sending `(X)_{a, b}` to `X_{a, b} · I₂`. -/
@[expose]
def a3Embed (R : Type*) [CommRing R] :
    Matrix (Fin 4) (Fin 4) ℤ →+* Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) R) :=
  (Int.castRingHom (Matrix (Fin 2) (Fin 2) R)).mapMatrix

/-- Definitional unfolding of `a3Embed`. -/
theorem a3Embed_def (R : Type*) [CommRing R] :
    a3Embed R = (Int.castRingHom (Matrix (Fin 2) (Fin 2) R)).mapMatrix := rfl

/-- Block-entry evaluation of `a3Embed`. -/
@[simp]
theorem a3Embed_apply (R : Type*) [CommRing R] (M : Matrix (Fin 4) (Fin 4) ℤ) (a b : Fin 4) :
    a3Embed R M a b = ((M a b : ℤ) : Matrix (Fin 2) (Fin 2) R) := rfl

/-- Block-diagonal symplectic form `J₄ = diag(J₂, J₂, J₂, J₂) ∈ M₄(M₂(R))`. -/
@[expose]
def a3J4 (R : Type*) [CommRing R] :
    Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) R) :=
  Matrix.scalar (Fin 4) (jMat2 R)

/-- Definitional unfolding of `a3J4`. -/
theorem a3J4_def (R : Type*) [CommRing R] :
    a3J4 R = Matrix.scalar (Fin 4) (jMat2 R) := rfl

/-- Block-entry evaluation of `a3J4`. -/
@[simp]
theorem a3J4_apply (R : Type*) [CommRing R] (a b : Fin 4) :
    a3J4 R a b = Matrix.diagonal (fun (_ : Fin 4) => jMat2 R) a b := rfl

private lemma a3J4_sq (R : Type*) [CommRing R] : a3J4 R * a3J4 R = -1 := by
  rw [a3J4, ← map_mul, jMat2_sq, map_neg, map_one]

private lemma a3J4_comm (R : Type*) [CommRing R] (M : Matrix (Fin 4) (Fin 4) ℤ) :
    a3J4 R * a3Embed R M = a3Embed R M * a3J4 R := by
  ext i j; simp [a3J4, a3Embed, Matrix.scalar_apply, Int.cast_comm]

private lemma a3J_mul_J (R : Type*) [CommRing R] (X Y : Matrix (Fin 4) (Fin 4) ℤ) :
    (a3J4 R * a3Embed R X) * (a3J4 R * a3Embed R Y) = -a3Embed R (X * Y) := by
  rw [mul_assoc, ← mul_assoc (a3Embed R X), ← a3J4_comm, mul_assoc (a3J4 R), ← map_mul,
    ← mul_assoc, a3J4_sq, neg_one_mul]

private lemma a3_comm_JB (R : Type*) [CommRing R] (X Y : Matrix (Fin 4) (Fin 4) ℤ) :
    comm (a3J4 R * a3Embed R X) (a3J4 R * a3Embed R Y) = -a3Embed R (X * Y - Y * X) := by
  simp only [comm_def, a3J_mul_J, map_sub]; abel

private lemma a3_anti_JB (R : Type*) [CommRing R] (X Y : Matrix (Fin 4) (Fin 4) ℤ) :
    anticomm (a3J4 R * a3Embed R X) (a3J4 R * a3Embed R Y) = -a3Embed R (X * Y + Y * X) := by
  simp only [anticomm_def, a3J_mul_J, map_add]; abel

private lemma a3_anti_adj_JB (R : Type*) [CommRing R] (i j : Fin 3)
    (hC : CartanMatrix.A 3 i j = -1) :
    anticomm (a3J4 R * a3Embed R (a3MatB i)) (a3J4 R * a3Embed R (a3MatB j)) =
      (a3SignBB i j : R) •
        comm (a3J4 R * a3Embed R (a3MatB i)) (a3J4 R * a3Embed R (a3MatB j)) := by
  rw [a3_anti_JB, a3MatB_adj_comm i j hC, map_zsmul, ← Int.cast_smul_eq_zsmul R,
    a3_comm_JB, smul_neg]

private lemma a3_serre_J (R : Type*) [CommRing R] (X Y Z : Matrix (Fin 4) (Fin 4) ℤ)
    (h : X * (X * Y - Y * X) - (X * Y - Y * X) * X = Z) :
    comm (a3J4 R * a3Embed R X) (comm (a3J4 R * a3Embed R X) (a3J4 R * a3Embed R Y)) =
      -(a3J4 R * a3Embed R Z) := by
  rw [a3_comm_JB, comm_def, mul_neg, neg_mul, mul_assoc, ← map_mul,
    ← mul_assoc (a3Embed R (X * Y - Y * X)) (a3J4 R) (a3Embed R X), ← a3J4_comm,
    mul_assoc (a3J4 R), ← map_mul]
  have hsub : -(a3J4 R * a3Embed R (X * (X * Y - Y * X))) -
      -(a3J4 R * a3Embed R ((X * Y - Y * X) * X)) =
      -(a3J4 R * a3Embed R (X * (X * Y - Y * X) - (X * Y - Y * X) * X)) := by
    simp only [map_sub, mul_sub]; abel
  rw [hsub, h]

/-- Image of the Cartan generator `h_{i, r}` under the type `AIII₃` evaluation representation. -/
@[expose]
def a3Hg (R : Type*) [CommRing R] [Algebra ℚ R] (i : Fin 3) (r : ℕ) :
    Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) R) :=
  (algebraMap ℚ R (1 / 2) ^ r * (a3CHZ i r : R)) • a3Embed R (a3MatH i)

/-- Explicit formula for `a3Hg` on each node `i : Fin 3`. -/
theorem a3Hg_def (R : Type*) [CommRing R] [Algebra ℚ R] (i : Fin 3) (r : ℕ) :
    a3Hg R i r =
      (algebraMap ℚ R (1 / 2) ^ r *
          ((match i.1 with
            | 0 => (1 : ℤ)
            | 1 => if r = 1 then 2 else 0
            | _ => (-1 : ℤ) ^ r : ℤ) : R)) • a3Embed R (a3MatH i) :=
  rfl

/-- Image of the twisted root generator `b_{i, r}` under the type `AIII₃` evaluation
representation. -/
@[expose]
def a3Bg (R : Type*) [CommRing R] [Algebra ℚ R] (i : Fin 3) (r : ℕ) :
    Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) R) :=
  (algebraMap ℚ R (1 / 2) ^ r * (a3CBZ i r : R)) • (a3J4 R * a3Embed R (a3MatB i))

/-- Explicit formula for `a3Bg` on each node `i : Fin 3`. -/
theorem a3Bg_def (R : Type*) [CommRing R] [Algebra ℚ R] (i : Fin 3) (r : ℕ) :
    a3Bg R i r =
      (algebraMap ℚ R (1 / 2) ^ r *
          ((match i.1 with
            | 0 => (1 : ℤ)
            | 1 => if r = 0 then 1 else 0
            | _ => (-1 : ℤ) ^ r : ℤ) : R)) • (a3J4 R * a3Embed R (a3MatB i)) :=
  rfl

private lemma a3_comm_E_JB (R : Type*) [CommRing R] (i j : Fin 3) :
    comm (a3Embed R (a3MatH i)) (a3J4 R * a3Embed R (a3MatB j)) =
      (a3CommHB i j : R) • (a3J4 R * a3Embed R (a3MatB j)) := by
  rw [comm_def, ← mul_assoc, ← a3J4_comm, mul_assoc (a3J4 R), mul_assoc (a3J4 R), ← mul_sub,
    ← map_mul, ← map_mul, ← map_sub, a3MatH_comm_B, map_zsmul, ← Int.cast_smul_eq_zsmul R,
    Algebra.mul_smul_comm]

private lemma a3_anti_E_JB (R : Type*) [CommRing R] (i j : Fin 3) :
    anticomm (a3Embed R (a3MatH i)) (a3J4 R * a3Embed R (a3MatB j)) =
      (a3AntiHB i j : R) • (a3J4 R * a3Embed R (a3MatB j)) := by
  rw [anticomm_def, ← mul_assoc, ← a3J4_comm, mul_assoc (a3J4 R), mul_assoc (a3J4 R), ← mul_add,
    ← map_mul, ← map_mul, ← map_add, a3MatH_anti_B, map_zsmul, ← Int.cast_smul_eq_zsmul R,
    Algebra.mul_smul_comm]

private lemma a3_hh (R : Type*) [CommRing R] [Algebra ℚ R] (i j : Fin 3) (r s : ℕ) :
    comm (a3Hg R i r) (a3Hg R j s) = 0 := by
  rw [a3Hg, a3Hg, comm_smul_l, comm_smul_r]
  have h0 : comm (a3Embed R (a3MatH i)) (a3Embed R (a3MatH j)) = 0 := by
    simp [comm_def, ← map_mul, a3MatH_mul_comm i j]
  rw [h0, smul_zero, smul_zero]

private lemma a3_h0tau (R : Type*) [CommRing R] [Algebra ℚ R] (i : Fin 3) :
    a3Hg R (TauCeti.graphPermA 3 i) 0 = -a3Hg R i 0 := by
  simp only [a3Hg, pow_zero, one_mul]
  by_cases hi : i = 1
  · subst hi
    have ht : TauCeti.graphPermA 3 1 = 1 := by rw [TauCeti.graphPermA_apply]; decide
    have h0 : a3CHZ 1 0 = 0 := rfl
    rw [ht, h0, Int.cast_zero, zero_smul, neg_zero]
  · have hc : a3CHZ (TauCeti.graphPermA 3 i) 0 = a3CHZ i 0 := by
      rw [TauCeti.graphPermA_apply]; fin_cases i <;> decide
    have hm : a3MatH (TauCeti.graphPermA 3 i) = -a3MatH i := by
      rw [TauCeti.graphPermA_apply]; fin_cases i <;> revert hi <;> decide
    rw [hc, hm, map_neg, smul_neg]

private lemma a3_h0b (R : Type*) [CommRing R] [Algebra ℚ R] (i j : Fin 3) (r : ℕ) :
    comm (a3Hg R i 0) (a3Bg R j r) =
      ((CartanMatrix.A 3 i j - CartanMatrix.A 3 (TauCeti.graphPermA 3 i) j : ℤ) : R) •
        a3Bg R j r := by
  simp only [a3Hg, a3Bg, pow_zero, one_mul, comm_smul_l, comm_smul_r, a3_comm_E_JB, smul_smul]
  congr 1
  have hz := congrArg (Int.cast (R := R)) (a3_h0b_z i j)
  rw [Int.cast_mul] at hz
  calc _
      = algebraMap ℚ R (1 / 2) ^ r * (a3CBZ j r : R) * ((a3CHZ i 0 : R) * (a3CommHB i j : R)) := by
        ring
    _ = _ := by rw [hz]; ring

private lemma a3_h1b (R : Type*) [CommRing R] [Algebra ℚ R] (i j : Fin 3) (r : ℕ) :
    comm (a3Hg R i 1) (a3Bg R j r) =
      ((CartanMatrix.A 3 i j + CartanMatrix.A 3 (TauCeti.graphPermA 3 i) j : ℤ) : R) •
          a3Bg R j (r + 1) +
        (algebraMap ℚ R (1 / 2) * (1 : R) *
            ((CartanMatrix.A 3 i j - CartanMatrix.A 3 (TauCeti.graphPermA 3 i) j : ℤ) : R)) •
          anticomm (a3Hg R i 0) (a3Bg R j r) := by
  simp only [a3Hg, a3Bg, comm_smul_l, comm_smul_r, anticomm_smul_l, anticomm_smul_r,
    a3_comm_E_JB, a3_anti_E_JB, smul_smul, ← add_smul]
  congr 1
  have hz := congrArg (Int.cast (R := R)) (a3_h1b_z i j r)
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul] at hz ⊢
  rw [pow_zero, one_mul, mul_one]
  calc _
      = algebraMap ℚ R (1 / 2) ^ (r + 1) *
          ((a3CHZ i 1 : R) * (a3CBZ j r : R) * (a3CommHB i j : R)) := by
        rw [pow_succ']; ring
    _ = _ := by rw [hz, pow_succ']; ring

private lemma a3_hbr (R : Type*) [CommRing R] [Algebra ℚ R] (i j : Fin 3) (r s : ℕ) :
    comm (a3Hg R i (r + 2)) (a3Bg R j s) - comm (a3Hg R i r) (a3Bg R j (s + 2)) =
      (algebraMap ℚ R (1 / 2) *
          ((CartanMatrix.A 3 i j - CartanMatrix.A 3 (TauCeti.graphPermA 3 i) j : ℤ) : R) * 1) •
          anticomm (a3Hg R i (r + 1)) (a3Bg R j s) +
        (algebraMap ℚ R (1 / 2) *
          ((CartanMatrix.A 3 i j + CartanMatrix.A 3 (TauCeti.graphPermA 3 i) j : ℤ) : R) * 1) •
          anticomm (a3Hg R i r) (a3Bg R j (s + 1)) +
        (algebraMap ℚ R (1 / 4) *
          ((CartanMatrix.A 3 i j * CartanMatrix.A 3 (TauCeti.graphPermA 3 i) j : ℤ) : R) * 1 ^ 2) •
          comm (a3Hg R i r) (a3Bg R j s) := by
  have h14 : algebraMap ℚ R (1 / 4) = algebraMap ℚ R (1 / 2) ^ 2 := by
    rw [← map_pow]; norm_num
  simp only [a3Hg, a3Bg, comm_smul_l, comm_smul_r, anticomm_smul_l, anticomm_smul_r,
    a3_comm_E_JB, a3_anti_E_JB, smul_smul, ← sub_smul, ← add_smul]
  congr 1
  have hz := congrArg (Int.cast (R := R)) (a3_hbr_z i j r s)
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul] at hz ⊢
  rw [h14, mul_one, one_pow]
  calc _
      = algebraMap ℚ R (1 / 2) ^ (r + s + 2) *
          ((a3CHZ i (r + 2) : R) * (a3CBZ j s : R) * (a3CommHB i j : R) -
            (a3CHZ i r : R) * (a3CBZ j (s + 2) : R) * (a3CommHB i j : R)) := by
        rw [pow_add, pow_add, pow_add]; ring
    _ = _ := by
        rw [hz, pow_add (algebraMap ℚ R (1 / 2)) (r + s) 2,
          pow_add (algebraMap ℚ R (1 / 2)) r s,
          pow_succ' (algebraMap ℚ R (1 / 2)) r, pow_succ' (algebraMap ℚ R (1 / 2)) s]
        ring

private lemma a3_bb0 (R : Type*) [CommRing R] [Algebra ℚ R] (i j : Fin 3) (r s : ℕ)
    (hC : CartanMatrix.A 3 i j = 0) :
    comm (a3Bg R i r) (a3Bg R j s) =
      (if TauCeti.graphPermA 3 i = j then (-1 : R) ^ r else 0) • a3Hg R j (r + s) := by
  obtain ⟨htau, hij⟩ := a3_tau_of_orth i j hC
  rw [ite_eq_left_of_eq_true _ _ (eq_true htau)]
  simp only [a3Bg, a3Hg, comm_smul_l, comm_smul_r, a3_comm_JB, a3MatB_comm_tau i j hC,
    map_neg, neg_neg, smul_smul]
  congr 1
  have hz : a3CBZ i r * a3CBZ j s = (-1 : ℤ) ^ r * a3CHZ j (r + s) := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [a3CBZ, a3CHZ, Fin.val_zero, Fin.val_two, one_mul, ← pow_add]
      rw [show r + (r + s) = 2 * r + s by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    · simp only [a3CBZ, a3CHZ, Fin.val_zero, Fin.val_two, mul_one]
  have hz' := congrArg (Int.cast (R := R)) hz
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at hz'
  rw [pow_add]
  calc _
      = algebraMap ℚ R (1 / 2) ^ r * algebraMap ℚ R (1 / 2) ^ s *
          ((a3CBZ i r : R) * (a3CBZ j s : R)) := by ring
    _ = _ := by rw [hz']; ring

private lemma a3_bbr_diag1_coeff (R : Type*) [CommRing R] [Algebra ℚ R] (r s : ℕ) :
    algebraMap ℚ R (1 / 2) * 2 * 1 *
        (algebraMap ℚ R (1 / 2) ^ r * (a3CBZ 1 r : R) *
          (algebraMap ℚ R (1 / 2) ^ s * (a3CBZ 1 s : R) * 2)) =
      2 * (-1 : R) ^ r *
        (algebraMap ℚ R (1 / 2) ^ (r + s + 1) * (a3CHZ 1 (r + s + 1) : R)) := by
  have h2 : algebraMap ℚ R (1 / 2) * (2 : R) = 1 := smul_half_two_one R
  rcases r with _ | r <;> rcases s with _ | s
  · have hb0 : a3CBZ 1 0 = 1 := rfl
    have hh1 : a3CHZ 1 (0 + 0 + 1) = 2 := rfl
    rw [hb0, hh1]
    simp only [zero_add, pow_zero, pow_one, Int.cast_one, Int.cast_ofNat, mul_one, one_mul, h2]
  · have hs1 : a3CBZ 1 (s + 1) = 0 := rfl
    have hh : a3CHZ 1 (0 + (s + 1) + 1) = 0 := by simp [a3CHZ]
    rw [hs1, hh, Int.cast_zero]
    ring
  · have hr1 : a3CBZ 1 (r + 1) = 0 := rfl
    have hh : a3CHZ 1 (r + 1 + 0 + 1) = 0 := by simp [a3CHZ]
    rw [hr1, hh, Int.cast_zero]
    ring
  · have hr1 : a3CBZ 1 (r + 1) = 0 := rfl
    have hh : a3CHZ 1 (r + 1 + (s + 1) + 1) = 0 := by simp [a3CHZ]
    rw [hr1, hh, Int.cast_zero]
    ring

private lemma a3_bbr (R : Type*) [CommRing R] [Algebra ℚ R] (i j : Fin 3) (r s : ℕ) :
    comm (a3Bg R i (r + 1)) (a3Bg R j s) - comm (a3Bg R i r) (a3Bg R j (s + 1)) =
      (algebraMap ℚ R (1 / 2) * (CartanMatrix.A 3 i j : R) * 1) •
          anticomm (a3Bg R i r) (a3Bg R j s) -
        (if TauCeti.graphPermA 3 i = j then (2 : R) * (-1 : R) ^ r else 0) •
          a3Hg R j (r + s + 1) := by
  rcases a3_cartan_cases i j with hC | hC | ⟨rfl, hC⟩
  · have htau : TauCeti.graphPermA 3 i = j := (a3_tau_of_orth i j hC).1
    rw [a3_bb0 R i j (r + 1) s hC, a3_bb0 R i j r (s + 1) hC]
    simp only [htau, ↓reduceIte, hC, Int.cast_zero, mul_zero, zero_mul, zero_smul, zero_sub,
      show r + 1 + s = r + s + 1 by omega, show r + (s + 1) = r + s + 1 by omega,
      ← neg_smul, ← sub_smul]
    congr 1; rw [pow_succ']; ring
  · have htau : TauCeti.graphPermA 3 i ≠ j := a3_tau_ne_of_adj i j hC
    rw [ite_eq_right_of_eq_false _ _ (eq_false htau), zero_smul, sub_zero]
    simp only [a3Bg, comm_smul_l, comm_smul_r, anticomm_smul_l, anticomm_smul_r,
      a3_anti_adj_JB R i j hC, smul_smul, ← sub_smul]
    congr 1
    have hz := congrArg (Int.cast (R := R)) (a3_bbr_adj_z i j hC r s)
    simp only [Int.cast_sub, Int.cast_mul] at hz
    calc _
        = algebraMap ℚ R (1 / 2) ^ (r + s + 1) *
            ((a3CBZ i (r + 1) : R) * (a3CBZ j s : R) -
              (a3CBZ i r : R) * (a3CBZ j (s + 1) : R)) := by
          rw [pow_add, pow_add, pow_succ']; ring
      _ = _ := by rw [hz, pow_add, pow_succ']; ring
  · have hb : comm (a3J4 R * a3Embed R (a3MatB i)) (a3J4 R * a3Embed R (a3MatB i)) = 0 := by
      rw [comm_def, sub_self]
    by_cases hi : i = 1
    · subst hi
      have htau : TauCeti.graphPermA 3 1 = 1 := by rw [TauCeti.graphPermA_apply]; decide
      have ha11 : anticomm (a3J4 R * a3Embed R (a3MatB 1)) (a3J4 R * a3Embed R (a3MatB 1)) =
          (2 : R) • a3Embed R (a3MatH 1) := by
        rw [a3_anti_JB, ← two_smul ℤ (a3MatB 1 * a3MatB 1), a3MatB_sq_1, smul_neg, map_neg,
          neg_neg, two_smul, map_add, two_smul]
      rw [ite_eq_left_of_eq_true _ _ (eq_true htau), hC]
      simp only [a3Bg, a3Hg, comm_smul_l, comm_smul_r, anticomm_smul_l, anticomm_smul_r,
        hb, ha11, smul_zero, sub_zero, Int.cast_ofNat, smul_smul, ← sub_smul]
      have hcomm :
          (algebraMap ℚ R (1 / 2) ^ s * (a3CBZ 1 s : R)) *
            ((algebraMap ℚ R (1 / 2) ^ r * (a3CBZ 1 r : R)) * 2) =
          (algebraMap ℚ R (1 / 2) ^ r * (a3CBZ 1 r : R)) *
            ((algebraMap ℚ R (1 / 2) ^ s * (a3CBZ 1 s : R)) * 2) := by
        ring
      rw [hcomm, a3_bbr_diag1_coeff, sub_self, zero_smul]
    · have htau : TauCeti.graphPermA 3 i ≠ i := by
        rw [TauCeti.graphPermA_apply]; fin_cases i <;> revert hi <;> decide
      have ha : anticomm (a3J4 R * a3Embed R (a3MatB i)) (a3J4 R * a3Embed R (a3MatB i)) = 0 := by
        rw [a3_anti_JB, a3MatB_sq_zero i (by fin_cases i <;> revert hi <;> decide), add_zero,
          map_zero, neg_zero]
      rw [ite_eq_right_of_eq_false _ _ (eq_false htau), a3Bg, a3Bg, a3Bg, a3Bg,
        comm_smul_l, comm_smul_r, comm_smul_l, comm_smul_r, anticomm_smul_l, anticomm_smul_r,
        hb, ha]
      simp only [smul_zero, zero_smul, sub_self]

private lemma a3_hsnf (R : Type*) [CommRing R] [Algebra ℚ R] (i j : Fin 3) (k₁ k₂ r : ℕ)
    (hC : CartanMatrix.A 3 i j = -1) (_ : j ≠ TauCeti.graphPermA 3 i)
    (hi : TauCeti.graphPermA 3 i ≠ i) :
    comm (a3Bg R i k₁) (comm (a3Bg R i k₂) (a3Bg R j r)) +
      comm (a3Bg R i k₂) (comm (a3Bg R i k₁) (a3Bg R j r)) = 0 := by
  have ht : ∀ a b c : ℕ, comm (a3Bg R i a) (comm (a3Bg R i b) (a3Bg R j c)) = 0 := fun a b c => by
    have h0 := a3_serre_J R (a3MatB i) (a3MatB j) 0 (a3MatB_serre_nf i j hC hi)
    rw [map_zero, mul_zero, neg_zero] at h0
    simp only [a3Bg, comm_smul_l, comm_smul_r, h0, smul_zero]
  rw [ht, ht, add_zero]

private lemma a3_hsf_step_z (i j : Fin 3) (hi1 : i = 1) (hj1 : j ≠ 1) (s : ℕ) :
    a3CHZ i 1 * a3CBZ j (s + 1) * a3CommHB i j -
      2 * (a3CHZ i 1 * a3CBZ j s * a3AntiHB i j) = 2 * a3CBZ j s := by
  subst hi1
  fin_cases j
  · simp [a3CHZ, a3CBZ, a3CommHB, a3AntiHB]
  · exact absurd rfl hj1
  · simp [a3CHZ, a3CBZ, a3CommHB, a3AntiHB, pow_succ']; ring

private lemma a3_hsf (R : Type*) [CommRing R] [Algebra ℚ R] (i j : Fin 3) (k₁ k₂ r : ℕ)
    (hC : CartanMatrix.A 3 i j = -1) (hi : TauCeti.graphPermA 3 i = i) :
    comm (a3Bg R i k₁) (comm (a3Bg R i k₂) (a3Bg R j r)) +
        comm (a3Bg R i k₂) (comm (a3Bg R i k₁) (a3Bg R j r)) =
      (-1 : R) ^ k₁ • ∑ p ∈ Finset.range ((k₁ + k₂ + 1) / 2),
        (algebraMap ℚ R ((1 / 2 : ℚ) ^ (2 * p)) * (1 : R) ^ (2 * p)) •
          (comm (a3Hg R i (k₁ + k₂ - 2 * p - 1)) (a3Bg R j (r + 1)) -
            (1 : R) • anticomm (a3Hg R i (k₁ + k₂ - 2 * p - 1)) (a3Bg R j r)) -
        (if Even (k₁ + k₂) then
          ((2 : R) * (-1 : R) ^ k₁ * algebraMap ℚ R ((1 / 2 : ℚ) ^ (k₁ + k₂)) *
            (1 : R) ^ (k₁ + k₂)) • a3Bg R j r
        else 0) := by
  have h2 : algebraMap ℚ R (1 / 2) * (2 : R) = 1 := smul_half_two_one R
  have hi1 : i = 1 := by
    rw [TauCeti.graphPermA_apply] at hi; fin_cases i <;> revert hi <;> decide
  have hj1 : j ≠ 1 := by fin_cases i <;> fin_cases j <;> revert hi1 hC <;> decide
  have hstep : ∀ s : ℕ,
      comm (a3Hg R i 1) (a3Bg R j (s + 1)) - (1 : R) • anticomm (a3Hg R i 1) (a3Bg R j s) =
        algebraMap ℚ R (1 / 2) • a3Bg R j s := fun s => by
    simp only [a3Hg, a3Bg, comm_smul_l, comm_smul_r, anticomm_smul_l, anticomm_smul_r,
      a3_comm_E_JB, a3_anti_E_JB, smul_smul, ← sub_smul]
    congr 1
    have hz' := congrArg (Int.cast (R := R)) (a3_hsf_step_z i j hi1 hj1 s)
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hz'
    have hcomm1 : (a3CHZ i 1 : R) * (a3CBZ j (s + 1) : R) * (a3CommHB i j : R) =
        2 * (a3CBZ j s : R) + 2 * ((a3CHZ i 1 : R) * (a3CBZ j s : R) * (a3AntiHB i j : R)) :=
      sub_eq_iff_eq_add.mp hz'
    calc _
        = algebraMap ℚ R (1 / 2) ^ (s + 2) *
            ((a3CHZ i 1 : R) * (a3CBZ j (s + 1) : R) * (a3CommHB i j : R)) -
          algebraMap ℚ R (1 / 2) ^ (s + 1) *
            ((a3CHZ i 1 : R) * (a3CBZ j s : R) * (a3AntiHB i j : R)) := by
          rw [pow_one, pow_add, pow_succ']; ring
      _ = algebraMap ℚ R (1 / 2) ^ (s + 2) *
            (2 * (a3CBZ j s : R) + 2 * ((a3CHZ i 1 : R) * (a3CBZ j s : R) * (a3AntiHB i j : R))) -
          algebraMap ℚ R (1 / 2) ^ (s + 1) *
            ((a3CHZ i 1 : R) * (a3CBZ j s : R) * (a3AntiHB i j : R)) := by
          rw [hcomm1]
      _ = (algebraMap ℚ R (1 / 2) * 2) * (algebraMap ℚ R (1 / 2) ^ (s + 1) * (a3CBZ j s : R)) +
          ((algebraMap ℚ R (1 / 2) * 2) - 1) *
            (algebraMap ℚ R (1 / 2) ^ (s + 1) *
              ((a3CHZ i 1 : R) * (a3CBZ j s : R) * (a3AntiHB i j : R))) := by
          rw [pow_succ' (algebraMap ℚ R (1 / 2)) (s + 1)]; ring
      _ = _ := by
          rw [h2, sub_self, zero_mul, add_zero, one_mul, pow_succ']; ring
  rcases (by omega : (k₁ = 0 ∧ k₂ = 0) ∨ (k₁ ≠ 0 ∨ k₂ ≠ 0)) with ⟨rfl, rfl⟩ | hne
  · have hserre : comm (a3Bg R i 0) (comm (a3Bg R i 0) (a3Bg R j r)) = -a3Bg R j r := by
      have hcb0 : a3CBZ i 0 = 1 := by simp [hi1, a3CBZ]
      rw [a3Bg, pow_zero, one_mul, hcb0, Int.cast_one, one_smul, a3Bg, comm_smul_r, comm_smul_r,
        a3_serre_J R (a3MatB i) (a3MatB j) (a3MatB j) (a3MatB_serre_fix i j hC hi), smul_neg]
    simp [hserre, two_smul]
  · have hlhs : comm (a3Bg R i k₁) (comm (a3Bg R i k₂) (a3Bg R j r)) +
        comm (a3Bg R i k₂) (comm (a3Bg R i k₁) (a3Bg R j r)) = 0 := by
      rcases hne with h1 | h2
      · have hz : a3Bg R i k₁ = 0 := by simp [a3Bg, hi1, a3CBZ, h1]
        simp [hz, comm_def]
      · have hz : a3Bg R i k₂ = 0 := by simp [a3Bg, hi1, a3CBZ, h2]
        simp [hz, comm_def]
    rw [hlhs]
    by_cases hev : Even (k₁ + k₂)
    · rcases hev with ⟨m, hm⟩
      have hm1 : 1 ≤ m := by omega
      have hev' : Even (k₁ + k₂) := ⟨m, hm⟩
      have hsum : ∑ p ∈ Finset.range ((k₁ + k₂ + 1) / 2),
          (algebraMap ℚ R ((1 / 2 : ℚ) ^ (2 * p)) * (1 : R) ^ (2 * p)) •
            (comm (a3Hg R i (k₁ + k₂ - 2 * p - 1)) (a3Bg R j (r + 1)) -
              (1 : R) • anticomm (a3Hg R i (k₁ + k₂ - 2 * p - 1)) (a3Bg R j r)) =
          (algebraMap ℚ R ((1 / 2 : ℚ) ^ (2 * (m - 1))) * algebraMap ℚ R (1 / 2)) •
            a3Bg R j r := by
        rw [Finset.sum_eq_single (m - 1)]
        · have hidx : k₁ + k₂ - 2 * (m - 1) - 1 = 1 := by omega
          rw [hidx, hstep r, one_pow, mul_one, smul_smul]
        · intro p _ hpne
          have hidx : k₁ + k₂ - 2 * p - 1 ≠ 1 := by omega
          have hz : a3Hg R i (k₁ + k₂ - 2 * p - 1) = 0 := by simp [a3Hg, hi1, a3CHZ, hidx]
          simp [hz, comm_def, anticomm_def]
        · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
      rw [hsum, ite_eq_left_of_eq_true _ _ (eq_true hev'), smul_smul, one_pow, mul_one]
      symm
      rw [sub_eq_zero]
      congr 1
      have hexp : 2 * (m - 1) + 1 = k₁ + k₂ - 1 := by omega
      have h12 : algebraMap ℚ R ((1 / 2 : ℚ) ^ (2 * (m - 1))) * algebraMap ℚ R (1 / 2) =
          algebraMap ℚ R (1 / 2) ^ (k₁ + k₂ - 1) := by
        rw [← map_mul, ← pow_succ, hexp, map_pow]
      have h12' : algebraMap ℚ R ((1 / 2 : ℚ) ^ (k₁ + k₂)) =
          algebraMap ℚ R (1 / 2) ^ (k₁ + k₂ - 1) * algebraMap ℚ R (1 / 2) := by
        rw [map_pow]
        conv_lhs => rw [show k₁ + k₂ = k₁ + k₂ - 1 + 1 by omega, pow_succ]
      rw [h12, h12']
      calc (-1 : R) ^ k₁ * algebraMap ℚ R (1 / 2) ^ (k₁ + k₂ - 1)
          = (algebraMap ℚ R (1 / 2) * 2) *
              ((-1 : R) ^ k₁ * algebraMap ℚ R (1 / 2) ^ (k₁ + k₂ - 1)) := by
            rw [h2, one_mul]
        _ = 2 * (-1 : R) ^ k₁ *
              (algebraMap ℚ R (1 / 2) ^ (k₁ + k₂ - 1) * algebraMap ℚ R (1 / 2)) := by
            ring
    · have hsum : ∑ p ∈ Finset.range ((k₁ + k₂ + 1) / 2),
          (algebraMap ℚ R ((1 / 2 : ℚ) ^ (2 * p)) * (1 : R) ^ (2 * p)) •
            (comm (a3Hg R i (k₁ + k₂ - 2 * p - 1)) (a3Bg R j (r + 1)) -
              (1 : R) • anticomm (a3Hg R i (k₁ + k₂ - 2 * p - 1)) (a3Bg R j r)) = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        have hidx : k₁ + k₂ - 2 * p - 1 ≠ 1 := fun h => hev ⟨p + 1, by omega⟩
        have hz : a3Hg R i (k₁ + k₂ - 2 * p - 1) = 0 := by simp [a3Hg, hi1, a3CHZ, hidx]
        simp [hz, comm_def, anticomm_def]
      rw [hsum, smul_zero, ite_eq_right_of_eq_false _ _ (eq_false hev), sub_zero]

/-- Explicit `M₄(M₂(R))` evaluation representation of `TwistedYangian R (CartanMatrix.A 3)
(TauCeti.graphPermA 3) 1` for any commutative `ℚ`-algebra `R`. -/
def typeAIIIThreeEvalHom (R : Type*) [CommRing R] [Algebra ℚ R] :
    TwistedYangian R (CartanMatrix.A 3) (TauCeti.graphPermA 3) (1 : R) →ₐ[R]
      Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) R) :=
  lift (a3Hg R) (a3Bg R) (a3_hh R) (a3_h0tau R) (a3_h0b R) (a3_h1b R) (a3_hbr R) (a3_bbr R)
    (a3_bb0 R) (a3_hsnf R) (a3_hsf R) (fun i _ _ _ hC => False.elim (a3_hsct i hC))

/-- Evaluation of `typeAIIIThreeEvalHom R` on every Cartan generator `h_{i, r}`. -/
@[simp]
theorem typeAIIIThreeEvalHom_hGen (R : Type*) [CommRing R] [Algebra ℚ R] (i : Fin 3) (r : ℕ) :
    typeAIIIThreeEvalHom R (hGen i r) = a3Hg R i r :=
  lift_hGen (a3Hg R) (a3Bg R) (a3_hh R) (a3_h0tau R) (a3_h0b R) (a3_h1b R) (a3_hbr R) (a3_bbr R)
    (a3_bb0 R) (a3_hsnf R) (a3_hsf R) (fun i _ _ _ hC => False.elim (a3_hsct i hC)) i r

/-- Evaluation of `typeAIIIThreeEvalHom R` on every twisted root generator `b_{i, r}`. -/
@[simp]
theorem typeAIIIThreeEvalHom_bGen (R : Type*) [CommRing R] [Algebra ℚ R] (i : Fin 3) (r : ℕ) :
    typeAIIIThreeEvalHom R (bGen i r) = a3Bg R i r :=
  lift_bGen (a3Hg R) (a3Bg R) (a3_hh R) (a3_h0tau R) (a3_h0b R) (a3_h1b R) (a3_hbr R) (a3_bbr R)
    (a3_bb0 R) (a3_hsnf R) (a3_hsf R) (fun i _ _ _ hC => False.elim (a3_hsct i hC)) i r

/-- Action of `typeAIIIThreeEvalHom R` on `hGen 0 0` at entry `(0, 0, 0, 0)`. -/
@[simp]
theorem typeAIIIThreeEvalHom_hGen_zero_entry (R : Type*) [CommRing R] [Algebra ℚ R] :
    (typeAIIIThreeEvalHom R (hGen 0 0)) 0 0 0 0 = -1 := by
  simp [a3Hg, a3CHZ, a3Embed, a3MatH]

/-- Non-vanishing of `h_{0, 0}` in the type `AIII₃` twisted Yangian with `ℏ = 1` over any
nontrivial commutative `ℚ`-algebra `R`, witnessed by `typeAIIIThreeEvalHom R`. -/
theorem typeAIII_three_hGen_zero_ne_zero {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R] :
    hGen (R := R) (C := CartanMatrix.A 3) (τ := TauCeti.graphPermA 3) (ℏ := (1 : R)) 0 0 ≠ 0 := by
  intro hzero
  have h00 : (typeAIIIThreeEvalHom R (hGen 0 0)) 0 0 0 0 = 0 := by rw [hzero, map_zero]; rfl
  rw [typeAIIIThreeEvalHom_hGen_zero_entry] at h00
  exact neg_ne_zero.mpr (one_ne_zero (α := R)) h00

/-- Concrete witness on `CartanMatrix.A 3` and `TauCeti.graphPermA 3` over `ℚ` with `ℏ = 1`:
the non-fixed Cartan generator `h_{0, 0}` is nonzero while the fixed middle generator `h_{1, 0}`
vanishes. -/
theorem typeAIII_three_witness :
    hGen (R := ℚ) (C := CartanMatrix.A 3) (τ := TauCeti.graphPermA 3) (ℏ := (1 : ℚ)) 0 0 ≠ 0 ∧
      hGen (R := ℚ) (C := CartanMatrix.A 3) (τ := TauCeti.graphPermA 3) (ℏ := (1 : ℚ)) 1 0 = 0 := by
  have hτ := LieAlgebra.typeAIII_isDiagramInvolution 3
  have htau1 : TauCeti.graphPermA 3 1 = 1 := by rw [TauCeti.graphPermA_apply]; decide
  have hfix : hGen (R := ℚ) (C := CartanMatrix.A 3) (τ := TauCeti.graphPermA 3)
      (ℏ := (1 : ℚ)) 1 0 = 0 := by
    simpa only [mul_zero] using hGen_even_eq_zero_of_fixed (R := ℚ) (C := CartanMatrix.A 3)
      (τ := TauCeti.graphPermA 3) (ℏ := (1 : ℚ)) hτ htau1 0
  exact ⟨typeAIII_three_hGen_zero_ne_zero, hfix⟩

end Yangian.DrinfeldTwisted
