module

public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Algebra.Ring.GeomSum

/-!
# Strongly Stable Linear Dynamical Systems and Disturbance-Action Control

Foundational definitions and algebraic/operator-norm identities for discrete-time linear
dynamical systems with additive disturbances and Disturbance-Action Control (DAC) policies:

1. **Linear plants and Euclidean matrix-vector action (`Optimization.LinearPlant`,
   `Optimization.matMulVecEuc`)**: state-space pairs `(A, B)` over `ℝ`, Euclidean action
   `matMulVecEuc` with `@[simp]` linearity, associativity, and `ℓ²` operator-norm bound
   `norm_matMulVecEuc_le`.
2. **Closed-loop trajectories and DAC policies (`Optimization.ldsNextState`,
   `Optimization.ldsTraj`, `Optimization.dacControl`)**: recursive state rollout
   `x (t + 1) = A x t + B u t + w t`, variation-of-constants expansion
   `ldsTraj_add_eq_pow_add_sum`, finite-memory Disturbance-Action Control `dacControl`, and
   invertible disturbance reparameterization `dacControl_comp_inv`.
3. **Strong stability and finite-horizon unrolling (`Optimization.IsStronglyStable`,
   `Optimization.transferPsi`)**: similarity contraction `A = Q * L * Q⁻¹` with `‖Q‖ ≤ κ`,
   `‖Q⁻¹‖ ≤ κ`, and `‖L‖ ≤ 1 - α`, power bound `IsStronglyStable.norm_pow_le`, geometric sum
   bound `sum_one_sub_pow_le`, disturbance-state transfer matrices `transferPsi`, and exact
   `(h + 1)`-step unrolling `ldsTraj_add_eq_unroll`.

## Main declarations

- `Optimization.LinearPlant`, `Optimization.matMulVecEuc`, `Optimization.ldsNextState`,
  `Optimization.ldsTraj`, `Optimization.dacControl`, `Optimization.IsStronglyStable`,
  `Optimization.transferPsi`, `Optimization.dampedPlant`.
- `Optimization.matMulVecEuc_apply`, `Optimization.matMulVecEuc_add`,
  `Optimization.matMulVecEuc_smul`, `Optimization.matMulVecEuc_zero`,
  `Optimization.zero_matMulVecEuc`, `Optimization.one_matMulVecEuc`,
  `Optimization.matMulVecEuc_mul`, `Optimization.matMulVecEuc_sum_right`,
  `Optimization.norm_matMulVecEuc_le`.
- `Optimization.ldsNextState_def`, `Optimization.ldsTraj_def`, `Optimization.ldsTraj_zero`,
  `Optimization.ldsTraj_succ`, `Optimization.ldsTraj_add_eq_pow_add_sum`,
  `Optimization.ldsTraj_eq_pow_add_sum`, `Optimization.ldsTraj_zero_init_eq_sum`.
- `Optimization.dacControl_def`, `Optimization.dacControl_comp_inv`.
- `Optimization.isStronglyStable_def`, `Optimization.IsStronglyStable.pow_eq`,
  `Optimization.IsStronglyStable.norm_pow_le`, `Optimization.sum_one_sub_pow_le`,
  `Optimization.isStronglyStable_dampedPlant`.
- `Optimization.transferPsi_def`, `Optimization.sum_transferPsi_mulVec`,
  `Optimization.ldsTraj_add_eq_unroll`, `Optimization.ldsTraj_zero_dac_eq_unroll`,
  `Optimization.ldsTraj_zero_dac_eq_of_lt`.
-/

@[expose] public section

namespace Optimization

open scoped Matrix.Norms.L2Operator

/-! ### Linear plants and Euclidean matrix-vector action -/

/-- Discrete-time linear dynamical plant `x_{t+1} = A x_t + B u_t + w_t` with state dimension `dx`
and input dimension `du`. -/
@[ext]
structure LinearPlant (dx du : ℕ) where
  /-- State transition matrix `A ∈ ℝ^{dx × dx}`. -/
  A : Matrix (Fin dx) (Fin dx) ℝ
  /-- Input matrix `B ∈ ℝ^{dx × du}`. -/
  B : Matrix (Fin dx) (Fin du) ℝ

/-- Action of a real matrix `M : Matrix (Fin m) (Fin n) ℝ` on a vector in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def matMulVecEuc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm (Matrix.mulVec M x.ofLp)

/-- Coordinate evaluation of `Optimization.matMulVecEuc`. -/
@[simp]
theorem matMulVecEuc_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    matMulVecEuc M x i = ∑ j : Fin n, M i j * x j := by
  simp [matMulVecEuc, Matrix.mulVec, dotProduct]

/-- Additivity of `Optimization.matMulVecEuc` in the vector argument. -/
@[simp]
theorem matMulVecEuc_add {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    matMulVecEuc M (x + y) = matMulVecEuc M x + matMulVecEuc M y := by
  ext i
  simp only [matMulVecEuc_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `Optimization.matMulVecEuc` in the vector argument. -/
@[simp]
theorem matMulVecEuc_smul {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matMulVecEuc M (c • x) = c • matMulVecEuc M x := by
  ext i
  simp only [matMulVecEuc_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- Zero vector property of `Optimization.matMulVecEuc`. -/
@[simp]
theorem matMulVecEuc_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    matMulVecEuc M 0 = 0 := by
  ext i
  simp

/-- Zero matrix property of `Optimization.matMulVecEuc`. -/
@[simp]
theorem zero_matMulVecEuc {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    matMulVecEuc (0 : Matrix (Fin m) (Fin n) ℝ) x = 0 := by
  ext i
  simp

/-- Identity matrix action of `Optimization.matMulVecEuc`. -/
@[simp]
theorem one_matMulVecEuc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    matMulVecEuc (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  ext i
  simp [Matrix.one_apply]

/-- Compatibility of `Optimization.matMulVecEuc` with matrix multiplication. -/
@[simp]
theorem matMulVecEuc_mul {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (N : Matrix (Fin n) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    matMulVecEuc (M * N) x = matMulVecEuc M (matMulVecEuc N x) := by
  ext i
  simp only [matMulVecEuc_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Euclidean `ℓ²` operator-norm bound for `Optimization.matMulVecEuc`. -/
@[simp]
theorem norm_matMulVecEuc_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖matMulVecEuc M x‖ ≤ ‖M‖ * ‖x‖ := by
  simpa [matMulVecEuc] using Matrix.l2_opNorm_mulVec M x

/-! ### Linear trajectories and Disturbance-Action Control -/

/-- One-step state transition `A x + B u + w` of `plant`. -/
noncomputable def ldsNextState {dx du : ℕ} (plant : LinearPlant dx du)
    (x : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du))
    (w : EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dx) :=
  matMulVecEuc plant.A x + matMulVecEuc plant.B u + w

/-- Definitional unfolding of `Optimization.ldsNextState`. -/
theorem ldsNextState_def {dx du : ℕ} (plant : LinearPlant dx du)
    (x : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du))
    (w : EuclideanSpace ℝ (Fin dx)) :
    ldsNextState plant x u w = matMulVecEuc plant.A x + matMulVecEuc plant.B u + w :=
  rfl

/-- Discrete-time state trajectory of `plant` starting at `x₀` under controls `u` and
disturbances `w`. -/
noncomputable def ldsTraj {dx du : ℕ} (plant : LinearPlant dx du)
    (x₀ : EuclideanSpace ℝ (Fin dx)) (u : ℕ → EuclideanSpace ℝ (Fin du))
    (w : ℕ → EuclideanSpace ℝ (Fin dx)) : ℕ → EuclideanSpace ℝ (Fin dx) :=
  Nat.rec x₀ (fun t x ↦ ldsNextState plant x (u t) (w t))

/-- Definitional unfolding of `Optimization.ldsTraj`. -/
theorem ldsTraj_def {dx du : ℕ} (plant : LinearPlant dx du)
    (x₀ : EuclideanSpace ℝ (Fin dx)) (u : ℕ → EuclideanSpace ℝ (Fin du))
    (w : ℕ → EuclideanSpace ℝ (Fin dx)) :
    ldsTraj plant x₀ u w = Nat.rec x₀ (fun t x ↦ ldsNextState plant x (u t) (w t)) :=
  rfl

/-- Initial state `ldsTraj plant x₀ u w 0 = x₀`. -/
@[simp, grind =]
theorem ldsTraj_zero {dx du : ℕ} (plant : LinearPlant dx du)
    (x₀ : EuclideanSpace ℝ (Fin dx)) (u : ℕ → EuclideanSpace ℝ (Fin du))
    (w : ℕ → EuclideanSpace ℝ (Fin dx)) :
    ldsTraj plant x₀ u w 0 = x₀ :=
  rfl

/-- One-step recurrence for `Optimization.ldsTraj`. -/
@[simp, grind =]
theorem ldsTraj_succ {dx du : ℕ} (plant : LinearPlant dx du)
    (x₀ : EuclideanSpace ℝ (Fin dx)) (u : ℕ → EuclideanSpace ℝ (Fin du))
    (w : ℕ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) :
    ldsTraj plant x₀ u w (t + 1) =
      ldsNextState plant (ldsTraj plant x₀ u w t) (u t) (w t) :=
  rfl

/-- Linearity of `Optimization.matMulVecEuc` over finite sums. -/
theorem matMulVecEuc_sum_right {ι : Type*} {m n : ℕ} (s : Finset ι)
    (M : Matrix (Fin m) (Fin n) ℝ) (f : ι → EuclideanSpace ℝ (Fin n)) :
    matMulVecEuc M (∑ j ∈ s, f j) = ∑ j ∈ s, matMulVecEuc M (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, matMulVecEuc_add, ih, Finset.sum_insert ha]

/-- Multi-step variation-of-constants expansion of `Optimization.ldsTraj` from step `s` to
`s + m`. -/
theorem ldsTraj_add_eq_pow_add_sum {dx du : ℕ} (plant : LinearPlant dx du)
    (x₀ : EuclideanSpace ℝ (Fin dx)) (u : ℕ → EuclideanSpace ℝ (Fin du))
    (w : ℕ → EuclideanSpace ℝ (Fin dx)) (s m : ℕ) :
    ldsTraj plant x₀ u w (s + m) =
      matMulVecEuc (plant.A ^ m) (ldsTraj plant x₀ u w s) +
        ∑ j ∈ Finset.range m,
          matMulVecEuc (plant.A ^ j)
            (matMulVecEuc plant.B (u (s + m - 1 - j)) + w (s + m - 1 - j)) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [← add_assoc, ldsTraj_succ, ldsNextState_def, ih, matMulVecEuc_add,
      ← matMulVecEuc_mul, ← pow_succ', matMulVecEuc_sum_right]
    have hsum :
        (∑ j ∈ Finset.range m,
          matMulVecEuc plant.A
            (matMulVecEuc (plant.A ^ j)
              (matMulVecEuc plant.B (u (s + m - 1 - j)) + w (s + m - 1 - j)))) =
          ∑ j ∈ Finset.range m,
            matMulVecEuc (plant.A ^ (j + 1))
              (matMulVecEuc plant.B (u (s + m - (j + 1))) + w (s + m - (j + 1))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hid : s + m - (j + 1) = s + m - 1 - j := by omega
      rw [hid, ← matMulVecEuc_mul, ← pow_succ']
    have hrhs :
        (∑ j ∈ Finset.range (m + 1),
          matMulVecEuc (plant.A ^ j)
            (matMulVecEuc plant.B (u (s + m + 1 - 1 - j)) + w (s + m + 1 - 1 - j))) =
          ∑ j ∈ Finset.range (m + 1),
            matMulVecEuc (plant.A ^ j)
              (matMulVecEuc plant.B (u (s + m - j)) + w (s + m - j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hid : s + m + 1 - 1 - j = s + m - j := by omega
      rw [hid]
    rw [hsum, hrhs, Finset.sum_range_succ' (fun j ↦ matMulVecEuc (plant.A ^ j)
      (matMulVecEuc plant.B (u (s + m - j)) + w (s + m - j)))]
    simp only [Nat.sub_zero, pow_zero, one_matMulVecEuc]
    abel

/-- Variation-of-constants formula for `Optimization.ldsTraj` starting from `0`. -/
theorem ldsTraj_eq_pow_add_sum {dx du : ℕ} (plant : LinearPlant dx du)
    (x₀ : EuclideanSpace ℝ (Fin dx)) (u : ℕ → EuclideanSpace ℝ (Fin du))
    (w : ℕ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) :
    ldsTraj plant x₀ u w t =
      matMulVecEuc (plant.A ^ t) x₀ +
        ∑ j ∈ Finset.range t,
          matMulVecEuc (plant.A ^ j)
            (matMulVecEuc plant.B (u (t - 1 - j)) + w (t - 1 - j)) := by
  simpa using ldsTraj_add_eq_pow_add_sum plant x₀ u w 0 t

/-- Variation-of-constants formula for `Optimization.ldsTraj` with zero initial state. -/
theorem ldsTraj_zero_init_eq_sum {dx du : ℕ} (plant : LinearPlant dx du)
    (u : ℕ → EuclideanSpace ℝ (Fin du)) (w : ℕ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) :
    ldsTraj plant 0 u w t =
      ∑ j ∈ Finset.range t,
        matMulVecEuc (plant.A ^ j)
          (matMulVecEuc plant.B (u (t - 1 - j)) + w (t - 1 - j)) := by
  simp [ldsTraj_eq_pow_add_sum]

/-- Disturbance-Action Control (DAC) policy evaluation at step `t` with history length `h`,
feedback matrices `M : Fin h → Matrix (Fin du) (Fin dx) ℝ`, and disturbance sequence `w`. -/
noncomputable def dacControl {dx du : ℕ} (h : ℕ)
    (M : Fin h → Matrix (Fin du) (Fin dx) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) : EuclideanSpace ℝ (Fin du) :=
  ∑ i : Fin h, matMulVecEuc (M i) (w ((t : ℤ) - (i.1 + 1 : ℕ)))

/-- Definitional unfolding of `Optimization.dacControl`. -/
theorem dacControl_def {dx du : ℕ} (h : ℕ)
    (M : Fin h → Matrix (Fin du) (Fin dx) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) :
    dacControl h M w t =
      ∑ i : Fin h, matMulVecEuc (M i) (w ((t : ℤ) - (i.1 + 1 : ℕ))) :=
  rfl

/-- Invertible linear disturbance reparameterization leaves `Optimization.dacControl`
invariant. -/
theorem dacControl_comp_inv {dx dw du : ℕ} (h : ℕ)
    (M : Fin h → Matrix (Fin du) (Fin dx) ℝ)
    (T : Matrix (Fin dw) (Fin dx) ℝ) (Tinv : Matrix (Fin dx) (Fin dw) ℝ)
    (hT : Tinv * T = 1) (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) :
    dacControl h (fun i ↦ M i * Tinv) (fun s ↦ matMulVecEuc T (w s)) t =
      dacControl h M w t := by
  simp only [dacControl_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [matMulVecEuc_mul, ← matMulVecEuc_mul Tinv T, hT, one_matMulVecEuc]

/-! ### Strong stability and geometric power bounds -/

/-- `(κ, α)`-strong stability of a square matrix `A`: `A = Q * L * Q⁻¹` for an invertible matrix
`Q` with `‖Q‖ ≤ κ`, `‖Q⁻¹‖ ≤ κ`, and `‖L‖ ≤ 1 - α`. -/
def IsStronglyStable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (κ α : ℝ) : Prop :=
  ∃ Q L : Matrix (Fin n) (Fin n) ℝ,
    IsUnit Q ∧ Q * L * Q⁻¹ = A ∧ ‖Q‖ ≤ κ ∧ ‖Q⁻¹‖ ≤ κ ∧ ‖L‖ ≤ 1 - α

/-- Definitional characterization of `Optimization.IsStronglyStable`. -/
theorem isStronglyStable_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (κ α : ℝ) :
    IsStronglyStable A κ α ↔
      ∃ Q L : Matrix (Fin n) (Fin n) ℝ,
        IsUnit Q ∧ Q * L * Q⁻¹ = A ∧ ‖Q‖ ≤ κ ∧ ‖Q⁻¹‖ ≤ κ ∧ ‖L‖ ≤ 1 - α :=
  Iff.rfl

private lemma conj_pow_eq {n : ℕ} {Q L A : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsUnit Q) (hQL : Q * L * Q⁻¹ = A) (k : ℕ) :
    A ^ k = Q * L ^ k * Q⁻¹ := by
  have hdet : IsUnit Q.det := hQ.map Matrix.detMonoidHom
  have hQQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hdet
  have hQinvQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hdet
  induction k with
  | zero =>
    simp [hQQinv]
  | succ k ih =>
    calc A ^ (k + 1)
        = A ^ k * A := pow_succ A k
      _ = (Q * L ^ k * Q⁻¹) * (Q * L * Q⁻¹) := by rw [ih, hQL]
      _ = Q * L ^ k * (Q⁻¹ * Q) * L * Q⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Q * (L ^ k * L) * Q⁻¹ := by rw [hQinvQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Q * L ^ (k + 1) * Q⁻¹ := by rw [← pow_succ]

/-- Similarity power identity for strongly stable matrices. -/
theorem IsStronglyStable.pow_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {κ α : ℝ}
    (h : IsStronglyStable A κ α) :
    ∃ Q L : Matrix (Fin n) (Fin n) ℝ,
      IsUnit Q ∧ ‖Q‖ ≤ κ ∧ ‖Q⁻¹‖ ≤ κ ∧ ‖L‖ ≤ 1 - α ∧
        ∀ k : ℕ, A ^ k = Q * L ^ k * Q⁻¹ := by
  obtain ⟨Q, L, hQ, hQL, hQn, hQinvn, hLn⟩ := h
  exact ⟨Q, L, hQ, hQn, hQinvn, hLn, conj_pow_eq hQ hQL⟩

private lemma l2_opNorm_one_le_nat (n : ℕ) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp

private lemma l2_opNorm_pow_le {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ‖L ^ k‖ ≤ ‖L‖ ^ k := by
  induction k with
  | zero =>
    simpa using l2_opNorm_one_le_nat n
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul (L ^ k) L).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg L))

/-- Operator-norm power decay `‖A ^ k‖ ≤ κ ^ 2 * (1 - α) ^ k` for `(κ, α)`-strongly stable
matrices. -/
theorem IsStronglyStable.norm_pow_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {κ α : ℝ}
    (h : IsStronglyStable A κ α) (hκ : 0 ≤ κ) (hα : 0 ≤ 1 - α) (k : ℕ) :
    ‖A ^ k‖ ≤ κ ^ 2 * (1 - α) ^ k := by
  obtain ⟨Q, L, _, hQn, hQinvn, hLn, hpow⟩ := h.pow_eq
  rw [hpow k]
  have hLk : ‖L ^ k‖ ≤ (1 - α) ^ k :=
    (l2_opNorm_pow_le L k).trans (pow_le_pow_left₀ (norm_nonneg L) hLn k)
  calc ‖Q * L ^ k * Q⁻¹‖
      ≤ ‖Q * L ^ k‖ * ‖Q⁻¹‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Q‖ * ‖L ^ k‖) * ‖Q⁻¹‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul Q (L ^ k)) (norm_nonneg Q⁻¹)
    _ ≤ (κ * (1 - α) ^ k) * κ :=
        mul_le_mul (mul_le_mul hQn hLk (norm_nonneg _) hκ) hQinvn (norm_nonneg _)
          (mul_nonneg hκ (pow_nonneg hα k))
    _ = κ ^ 2 * (1 - α) ^ k := by ring

/-- Finite geometric series bound `∑ k ∈ Finset.range m, (1 - α) ^ k ≤ 1 / α` for `0 < α ≤ 1`. -/
theorem sum_one_sub_pow_le (m : ℕ) {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    ∑ k ∈ Finset.range m, (1 - α) ^ k ≤ 1 / α := by
  have hsub_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have hgeom : (∑ k ∈ Finset.range m, (1 - α) ^ k) * α = 1 - (1 - α) ^ m := by
    have h := geom_sum_mul (1 - α) m
    have hsub : (1 - α) - 1 = -α := by ring
    rw [hsub] at h
    linarith
  rw [le_div_iff₀ hα_pos, hgeom]
  linarith [pow_nonneg hsub_nonneg m]

/-! ### Disturbance-state transfer matrices and `(h + 1)`-step unrolling -/

/-- Disturbance-to-state transfer matrix `Ψ_i(N)` at lag `i` for an `(h + 1)`-step window of
DAC policies `N : Fin (h + 1) → Fin h → Matrix (Fin du) (Fin dx) ℝ`. -/
noncomputable def transferPsi {dx du : ℕ} (plant : LinearPlant dx du) (h : ℕ)
    (N : Fin (h + 1) → Fin h → Matrix (Fin du) (Fin dx) ℝ) (i : ℕ) :
    Matrix (Fin dx) (Fin dx) ℝ :=
  (if i ≤ h then plant.A ^ i else 0) +
    ∑ j : Fin (h + 1),
      if h₁ : 1 ≤ i - j.1 then
        if h₂ : i - j.1 ≤ h then
          plant.A ^ j.1 * plant.B * N ⟨h - j.1, by omega⟩ ⟨i - j.1 - 1, by omega⟩
        else 0
      else 0

/-- Definitional unfolding of `Optimization.transferPsi`. -/
theorem transferPsi_def {dx du : ℕ} (plant : LinearPlant dx du) (h : ℕ)
    (N : Fin (h + 1) → Fin h → Matrix (Fin du) (Fin dx) ℝ) (i : ℕ) :
    transferPsi plant h N i =
      (if i ≤ h then plant.A ^ i else 0) +
        ∑ j : Fin (h + 1),
          if h₁ : 1 ≤ i - j.1 then
            if h₂ : i - j.1 ≤ h then
              plant.A ^ j.1 * plant.B * N ⟨h - j.1, by omega⟩ ⟨i - j.1 - 1, by omega⟩
            else 0
          else 0 :=
  rfl

private lemma matMulVecEuc_add_left {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matMulVecEuc (M + N) x = matMulVecEuc M x + matMulVecEuc N x := by
  ext i
  simp only [matMulVecEuc_apply, PiLp.add_apply, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib]

private lemma matMulVecEuc_sum_left {ι : Type*} [Fintype ι] {m n : ℕ}
    (M : ι → Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matMulVecEuc (∑ j : ι, M j) x = ∑ j : ι, matMulVecEuc (M j) x := by
  classical
  have h : ∀ s : Finset ι, matMulVecEuc (∑ j ∈ s, M j) x = ∑ j ∈ s, matMulVecEuc (M j) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, matMulVecEuc_add_left, ih, Finset.sum_insert ha]
  exact h Finset.univ

/-- Expansion of the `Optimization.transferPsi` convolution sum over `(h + 1)`-step windows. -/
theorem sum_transferPsi_mulVec {dx du : ℕ} (plant : LinearPlant dx du) (h : ℕ)
    (N : Fin (h + 1) → Fin h → Matrix (Fin du) (Fin dx) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) :
    (∑ i : Fin (2 * h + 1),
      matMulVecEuc (transferPsi plant h N i.1) (w ((t : ℤ) - i.1))) =
      ∑ j : Fin (h + 1),
        matMulVecEuc (plant.A ^ j.1)
          (matMulVecEuc plant.B
            (∑ k : Fin h,
              matMulVecEuc (N ⟨h - j.1, by omega⟩ k)
                (w ((t : ℤ) - (j.1 + k.1 + 1 : ℕ)))) +
            w ((t : ℤ) - j.1)) := by
  have hsplit_rhs :
      (∑ j : Fin (h + 1),
        matMulVecEuc (plant.A ^ j.1)
          (matMulVecEuc plant.B
            (∑ k : Fin h,
              matMulVecEuc (N ⟨h - j.1, by omega⟩ k)
                (w ((t : ℤ) - (j.1 + k.1 + 1 : ℕ)))) +
            w ((t : ℤ) - j.1))) =
      (∑ j : Fin (h + 1), matMulVecEuc (plant.A ^ j.1) (w ((t : ℤ) - j.1))) +
        ∑ j : Fin (h + 1), ∑ k : Fin h,
          matMulVecEuc (plant.A ^ j.1 * plant.B * N ⟨h - j.1, by omega⟩ k)
            (w ((t : ℤ) - (j.1 + k.1 + 1 : ℕ))) := by
    have hterm : ∀ j : Fin (h + 1),
        matMulVecEuc (plant.A ^ j.1)
          (matMulVecEuc plant.B
            (∑ k : Fin h,
              matMulVecEuc (N ⟨h - j.1, by omega⟩ k)
                (w ((t : ℤ) - (j.1 + k.1 + 1 : ℕ)))) +
            w ((t : ℤ) - j.1)) =
        matMulVecEuc (plant.A ^ j.1) (w ((t : ℤ) - j.1)) +
          ∑ k : Fin h,
            matMulVecEuc (plant.A ^ j.1 * plant.B * N ⟨h - j.1, by omega⟩ k)
              (w ((t : ℤ) - (j.1 + k.1 + 1 : ℕ))) := by
      intro j
      rw [matMulVecEuc_add, matMulVecEuc_sum_right, matMulVecEuc_sum_right]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← matMulVecEuc_mul, ← matMulVecEuc_mul, Matrix.mul_assoc]
    simp_rw [hterm, Finset.sum_add_distrib]
  rw [hsplit_rhs]
  simp_rw [transferPsi_def, matMulVecEuc_add_left, Finset.sum_add_distrib,
    matMulVecEuc_sum_left]
  congr 1
  · rw [Fin.sum_univ_eq_sum_range (fun x ↦
        matMulVecEuc (if x ≤ h then plant.A ^ x else 0) (w ((t : ℤ) - (x : ℕ)))) (2 * h + 1),
      Fin.sum_univ_eq_sum_range (fun x ↦
        matMulVecEuc (plant.A ^ x) (w ((t : ℤ) - (x : ℕ)))) (h + 1)]
    have hsplit_range : 2 * h + 1 = (h + 1) + h := by omega
    rw [hsplit_range, Finset.sum_range_add]
    have hfirst :
        (∑ x ∈ Finset.range (h + 1),
          matMulVecEuc (if x ≤ h then plant.A ^ x else 0) (w ((t : ℤ) - (x : ℕ)))) =
        ∑ x ∈ Finset.range (h + 1), matMulVecEuc (plant.A ^ x) (w ((t : ℤ) - (x : ℕ))) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_range] at hx
      have hxle : x ≤ h := by omega
      rw [ite_eq_left_iff.2 fun hnot ↦ (hnot hxle).elim]
    have hsecond :
        (∑ x ∈ Finset.range h,
          matMulVecEuc (if h + 1 + x ≤ h then plant.A ^ (h + 1 + x) else 0)
            (w ((t : ℤ) - (h + 1 + x : ℕ)))) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hxnot : ¬ (h + 1 + x ≤ h) := by omega
      rw [ite_eq_right_iff.2 fun hle ↦ (hxnot hle).elim, zero_matMulVecEuc]
    rw [hfirst, hsecond, add_zero]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpoint : ∀ i : Fin (2 * h + 1),
        matMulVecEuc
          (if h₁ : 1 ≤ i.1 - j.1 then
            if h₂ : i.1 - j.1 ≤ h then
              plant.A ^ j.1 * plant.B *
                N ⟨h - j.1, by omega⟩ ⟨i.1 - j.1 - 1, by omega⟩
            else 0
          else 0)
          (w ((t : ℤ) - i.1)) =
        ∑ k : Fin h,
          if i = ⟨j.1 + k.1 + 1, by omega⟩ then
            matMulVecEuc (plant.A ^ j.1 * plant.B * N ⟨h - j.1, by omega⟩ k)
              (w ((t : ℤ) - (j.1 + k.1 + 1 : ℕ)))
          else 0 := by
      intro i
      split_ifs with h₁ h₂
      · symm
        let k₀ : Fin h := ⟨i.1 - j.1 - 1, by omega⟩
        have hk_iff : ∀ k : Fin h,
            i = ⟨j.1 + k.1 + 1, by omega⟩ ↔ k = k₀ := by
          intro k
          simp only [Fin.ext_iff, k₀]
          omega
        have hsum_k :
            (∑ k : Fin h,
              if i = ⟨j.1 + k.1 + 1, by omega⟩ then
                matMulVecEuc (plant.A ^ j.1 * plant.B * N ⟨h - j.1, by omega⟩ k)
                  (w ((t : ℤ) - (j.1 + k.1 + 1 : ℕ)))
              else 0) =
            matMulVecEuc (plant.A ^ j.1 * plant.B * N ⟨h - j.1, by omega⟩ k₀)
              (w ((t : ℤ) - (j.1 + k₀.1 + 1 : ℕ))) := by
          rw [Finset.sum_congr rfl fun k _ ↦ if_congr (hk_iff k) rfl rfl]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsum_k]
        have hi_val : (j.1 + k₀.1 + 1 : ℕ) = i.1 := by
          dsimp [k₀]
          omega
        rw [hi_val]
      · rw [zero_matMulVecEuc]
        symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : i ≠ ⟨j.1 + k.1 + 1, by omega⟩ := by
          intro h_eq
          have := congrArg Fin.val h_eq
          dsimp at this
          omega
        exact ite_eq_right_iff.2 fun heq ↦ (hne heq).elim
      · rw [zero_matMulVecEuc]
        symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : i ≠ ⟨j.1 + k.1 + 1, by omega⟩ := by
          intro h_eq
          have := congrArg Fin.val h_eq
          dsimp at this
          omega
        exact ite_eq_right_iff.2 fun heq ↦ (hne heq).elim
    simp_rw [hpoint]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact `(h + 1)`-step unrolling identity for a linear plant driven by a time-varying
Disturbance-Action Control policy `M` with additive exploration noise `δ • n`. -/
theorem ldsTraj_add_eq_unroll {dx du : ℕ} (plant : LinearPlant dx du)
    (x₀ : EuclideanSpace ℝ (Fin dx)) (h : ℕ)
    (M : ℕ → Fin h → Matrix (Fin du) (Fin dx) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (δ : ℝ)
    (n : ℕ → EuclideanSpace ℝ (Fin du))
    (u : ℕ → EuclideanSpace ℝ (Fin du))
    (hu : ∀ s : ℕ, u s = dacControl h (M s) w s + δ • n s)
    {t : ℕ} (ht : h ≤ t) :
    ldsTraj plant x₀ u (fun k ↦ w k) (t + 1) =
      matMulVecEuc (plant.A ^ (h + 1)) (ldsTraj plant x₀ u (fun k ↦ w k) (t - h)) +
        ∑ i : Fin (2 * h + 1),
          matMulVecEuc
            (transferPsi plant h (fun j ↦ M (t - (h - j.1))) i.1)
            (w ((t : ℤ) - i.1)) +
        δ • ∑ j : Fin (h + 1),
          matMulVecEuc (plant.A ^ j.1 * plant.B) (n (t - j.1)) := by
  have ht1 : t - h + (h + 1) = t + 1 := by omega
  have hbase := ldsTraj_add_eq_pow_add_sum plant x₀ u (fun k ↦ w k) (t - h) (h + 1)
  rw [ht1] at hbase
  have hrange :
      (∑ j ∈ Finset.range (h + 1),
        matMulVecEuc (plant.A ^ j)
          (matMulVecEuc plant.B (u (t + 1 - 1 - j)) + w ((t + 1 - 1 - j : ℕ)))) =
      ∑ j : Fin (h + 1),
        matMulVecEuc (plant.A ^ j.1)
          (matMulVecEuc plant.B (u (t - j.1)) + w ((t - j.1 : ℕ))) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htj : t + 1 - 1 - j.1 = t - j.1 := by omega
    rw [htj]
  rw [hrange] at hbase
  have hpsi := sum_transferPsi_mulVec plant h (fun j ↦ M (t - (h - j.1))) w t
  have hterm :
      (∑ j : Fin (h + 1),
        matMulVecEuc (plant.A ^ j.1)
          (matMulVecEuc plant.B (u (t - j.1)) + w ((t - j.1 : ℕ)))) =
      (∑ j : Fin (h + 1),
        matMulVecEuc (plant.A ^ j.1)
          (matMulVecEuc plant.B
            (∑ k : Fin h,
              matMulVecEuc (M (t - (h - (⟨h - j.1, by omega⟩ : Fin (h + 1)).1)) k)
                (w ((t : ℤ) - (j.1 + k.1 + 1 : ℕ)))) +
            w ((t : ℤ) - j.1))) +
        δ • ∑ j : Fin (h + 1), matMulVecEuc (plant.A ^ j.1 * plant.B) (n (t - j.1)) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_le : j.1 ≤ t := by omega
    have hsub1 : ((t - j.1 : ℕ) : ℤ) = (t : ℤ) - j.1 := Int.ofNat_sub hj_le
    have hj_inv : t - (h - (⟨h - j.1, by omega⟩ : Fin (h + 1)).1) = t - j.1 := by
      dsimp
      omega
    simp only [hu (t - j.1), dacControl_def, matMulVecEuc_add, matMulVecEuc_smul,
      ← matMulVecEuc_mul (plant.A ^ j.1) plant.B, hsub1, hj_inv]
    have hdac :
        (∑ k : Fin h,
          matMulVecEuc (M (t - j.1) k) (w ((t : ℤ) - j.1 - (k.1 + 1 : ℕ)))) =
          ∑ k : Fin h,
            matMulVecEuc (M (t - j.1) k) (w ((t : ℤ) - (j.1 + k.1 + 1 : ℕ))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub2 : ((t : ℤ) - j.1 - (k.1 + 1 : ℕ)) =
          (t : ℤ) - (j.1 + k.1 + 1 : ℕ) := by
        push_cast
        ring
      rw [hsub2]
    rw [hdac]
    abel
  rw [hbase, hterm, ← hpsi]
  abel

/-- Noiseless `(h + 1)`-step unrolling identity from zero initial state for `h ≤ t`. -/
theorem ldsTraj_zero_dac_eq_unroll {dx du : ℕ} (plant : LinearPlant dx du) (h : ℕ)
    (M : ℕ → Fin h → Matrix (Fin du) (Fin dx) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) {t : ℕ} (ht : h ≤ t) :
    ldsTraj plant 0 (fun s ↦ dacControl h (M s) w s) (fun k ↦ w k) (t + 1) =
      matMulVecEuc (plant.A ^ (h + 1))
        (ldsTraj plant 0 (fun s ↦ dacControl h (M s) w s) (fun k ↦ w k) (t - h)) +
        ∑ i : Fin (2 * h + 1),
          matMulVecEuc
            (transferPsi plant h (fun j ↦ M (t - (h - j.1))) i.1)
            (w ((t : ℤ) - i.1)) := by
  have h0 := ldsTraj_add_eq_unroll plant 0 h M w 0 (fun _ ↦ 0)
    (fun s ↦ dacControl h (M s) w s) (fun s ↦ by simp) ht
  simpa using h0

/-- Exact agreement between zero-initialized DAC trajectory and the `transferPsi` sum for
`t < h` when negative-time disturbances vanish (`∀ s < 0, w s = 0`). -/
theorem ldsTraj_zero_dac_eq_of_lt {dx du : ℕ} (plant : LinearPlant dx du) (h : ℕ)
    (M : ℕ → Fin h → Matrix (Fin du) (Fin dx) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (hw0 : ∀ s : ℤ, s < 0 → w s = 0)
    {t : ℕ} (ht : t < h) :
    ldsTraj plant 0 (fun s ↦ dacControl h (M s) w s) (fun k ↦ w k) (t + 1) =
      ∑ i : Fin (2 * h + 1),
        matMulVecEuc
          (transferPsi plant h (fun j ↦ M (t - (h - j.1))) i.1)
          (w ((t : ℤ) - i.1)) := by
  rw [ldsTraj_zero_init_eq_sum, sum_transferPsi_mulVec]
  have hsub_lt : ∀ x : ℕ, h - x < h + 1 := fun x ↦ Nat.lt_succ_of_le (Nat.sub_le h x)
  have hcongr :
      (∑ j : Fin (h + 1),
        matMulVecEuc (plant.A ^ j.1)
          (matMulVecEuc plant.B
            (∑ k : Fin h,
              matMulVecEuc (M (t - (h - (⟨h - j.1, by omega⟩ : Fin (h + 1)).1)) k)
                (w ((t : ℤ) - (j.1 + k.1 + 1 : ℕ)))) +
            w ((t : ℤ) - j.1))) =
      ∑ x ∈ Finset.range (h + 1),
        matMulVecEuc (plant.A ^ x)
          (matMulVecEuc plant.B
            (∑ k : Fin h,
              matMulVecEuc (M (t - (h - (⟨h - x, hsub_lt x⟩ : Fin (h + 1)).1)) k)
                (w ((t : ℤ) - (x + k.1 + 1 : ℕ)))) +
            w ((t : ℤ) - (x : ℕ))) := by
    rw [← Fin.sum_univ_eq_sum_range]
  have hsplit : h + 1 = (t + 1) + (h - t) := by omega
  rw [hcongr]
  conv_rhs => arg 1; rw [hsplit]
  let f : ℕ → EuclideanSpace ℝ (Fin dx) := fun x ↦
    matMulVecEuc (plant.A ^ x)
      (matMulVecEuc plant.B
        (∑ k : Fin h,
          matMulVecEuc (M (t - (h - (⟨h - x, hsub_lt x⟩ : Fin (h + 1)).1)) k)
            (w ((t : ℤ) - (x + k.1 + 1 : ℕ)))) +
        w ((t : ℤ) - (x : ℕ)))
  change _ = ∑ x ∈ Finset.range (t + 1 + (h - t)), f x
  rw [Finset.sum_range_add f (t + 1) (h - t)]
  have hfirst :
      (∑ x ∈ Finset.range (t + 1),
        matMulVecEuc (plant.A ^ x)
          (matMulVecEuc plant.B
            (dacControl h (M (t + 1 - 1 - x)) w (t + 1 - 1 - x)) +
            w ((t + 1 - 1 - x : ℕ)))) =
      ∑ x ∈ Finset.range (t + 1), f x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_range] at hx
    have hx_le : x ≤ t := by omega
    have hsub1 : ((t - x : ℕ) : ℤ) = (t : ℤ) - x := Int.ofNat_sub hx_le
    have hx_inv : h - (h - x) = x := by omega
    dsimp [f]
    simp only [hsub1, hx_inv, dacControl_def]
    have hsum_k :
        (∑ k : Fin h,
          matMulVecEuc (M (t - x) k) (w ((t : ℤ) - x - (k.1 + 1 : ℕ)))) =
          ∑ k : Fin h,
            matMulVecEuc (M (t - x) k) (w ((t : ℤ) - (x + k.1 + 1))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub2 : ((t : ℤ) - x - (k.1 + 1 : ℕ)) = (t : ℤ) - (x + k.1 + 1) := by
        push_cast
        ring
      rw [hsub2]
    rw [hsum_k]
  have hsecond : (∑ x ∈ Finset.range (h - t), f (t + 1 + x)) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    dsimp [f]
    have hw1 : w ((t : ℤ) - ((t : ℤ) + 1 + x)) = 0 := hw0 _ (by omega)
    have hsum0 :
        (∑ k : Fin h,
          matMulVecEuc (M (t - (h - (h - (t + 1 + x)))) k)
            (w ((t : ℤ) - ((t : ℤ) + 1 + x + k.1 + 1)))) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk_neg : (t : ℤ) - ((t : ℤ) + 1 + x + k.1 + 1) < 0 := by omega
      rw [hw0 _ hk_neg, matMulVecEuc_zero]
    rw [hw1, hsum0, matMulVecEuc_zero, add_zero, matMulVecEuc_zero]
  rw [hfirst, hsecond, add_zero]

/-- Benchmark `2 × 1` damped linear plant `A = diag(1/2, 1/4)`, `B = [1; 0]`. -/
noncomputable def dampedPlant : LinearPlant 2 1 where
  A := Matrix.diagonal ![1 / 2, 1 / 4]
  B := Matrix.of ![![1], ![0]]

/-- Strong stability witness `(κ = 1, α = 1/2)` for `Optimization.dampedPlant`. -/
theorem isStronglyStable_dampedPlant :
    IsStronglyStable dampedPlant.A 1 (1 / 2) := by
  refine ⟨1, dampedPlant.A, isUnit_one, by simp, ?_, ?_, ?_⟩
  · exact l2_opNorm_one_le_nat 2
  · simp
  · rw [dampedPlant, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> norm_num

end Optimization
