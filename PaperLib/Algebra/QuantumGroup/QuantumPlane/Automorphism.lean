/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.QuantumPlane.Center
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Automorphism Group of the Quantum Plane (Alev–Chamarie Classification)

This module classifies the `K`-algebra automorphisms of the quantum plane
`TauCeti.QuantumPlane q` (`R⟨x, y⟩ / (x y - q y x)`):

1. **Swap isomorphisms and diagonal torus automorphisms**: the inverse-parameter swap
   `swapAlgEquiv : QuantumPlane q ≃ₐ[K] QuantumPlane q⁻¹`, the involutive swap
   `swapNegOneAlgEquiv` at `q = -1`, diagonal torus automorphisms `diagAlgEquiv`, and the
   injective group homomorphism `diagAutHom : Rˣ × Rˣ →* (QuantumPlane q ≃ₐ[R] QuantumPlane q)`.
2. **Coordinate-axis evaluations**: `evalYZero` and `evalXZero` into `R[X]`, characterizing
   left-divisibility by `y` and right-divisibility by `x`.
3. **Alev–Chamarie Proposition 1.4.4**: over a field `K` with `q ≠ 0` and `q ^ 2 ≠ 1`, every
   `K`-algebra automorphism of `QuantumPlane q` is diagonal (`aut_eq_diag_of_sq_ne_one`), yielding
   the group isomorphism
   `autMulEquivOfSqNeOne : (Kˣ × Kˣ) ≃* (QuantumPlane q ≃ₐ[K] QuantumPlane q)`;
   at `q = -1` (`-1 ≠ 1`), every automorphism is either diagonal or diagonal composed with
   `swapNegOneAlgEquiv` (`aut_eq_diag_or_swap_of_eq_neg_one`).

## Main declarations

* `TauCeti.QuantumPlane.swapAlgEquiv`, `TauCeti.QuantumPlane.swapNegOneAlgEquiv`,
  `TauCeti.QuantumPlane.diagAlgEquiv`, `TauCeti.QuantumPlane.diagAutHom`,
  `TauCeti.QuantumPlane.diagAutHom_injective`: swap isomorphisms and diagonal automorphisms.
* `TauCeti.QuantumPlane.evalYZero`, `TauCeti.QuantumPlane.evalXZero`: coordinate-axis evaluations.
* `TauCeti.QuantumPlane.aut_eq_diag_of_sq_ne_one`,
  `TauCeti.QuantumPlane.autMulEquivOfSqNeOne`,
  `TauCeti.QuantumPlane.aut_eq_diag_or_swap_of_eq_neg_one`: Alev–Chamarie classification of the
  automorphism group.
-/

public section

noncomputable section

namespace TauCeti.QuantumPlane

open Polynomial

/-! ### 1. Swap isomorphisms and diagonal torus automorphisms -/

section SwapAndDiag

/-- Over a field `K` with `q ≠ 0`, the swap `K`-algebra isomorphism
`QuantumPlane q ≃ₐ[K] QuantumPlane q⁻¹` sending `x q ↦ y q⁻¹` and `y q ↦ x q⁻¹`. -/
def swapAlgEquiv {K : Type*} [Field K] {q : K} (hq : q ≠ 0) :
    QuantumPlane q ≃ₐ[K] QuantumPlane q⁻¹ :=
  let fwd : QuantumPlane q →ₐ[K] QuantumPlane q⁻¹ :=
    lift (y q⁻¹) (x q⁻¹) <| by
      rw [x_mul_y, smul_smul, mul_inv_cancel₀ hq, one_smul]
  let bwd : QuantumPlane q⁻¹ →ₐ[K] QuantumPlane q :=
    lift (y q) (x q) <| by
      rw [x_mul_y, smul_smul, inv_mul_cancel₀ hq, one_smul]
  AlgEquiv.ofAlgHom fwd bwd
    (algHom_ext (by simp [fwd, bwd]) (by simp [fwd, bwd]))
    (algHom_ext (by simp [fwd, bwd]) (by simp [fwd, bwd]))

@[simp]
theorem swapAlgEquiv_x {K : Type*} [Field K] {q : K} (hq : q ≠ 0) :
    swapAlgEquiv hq (x q) = y q⁻¹ :=
  lift_x _

@[simp]
theorem swapAlgEquiv_y {K : Type*} [Field K] {q : K} (hq : q ≠ 0) :
    swapAlgEquiv hq (y q) = x q⁻¹ :=
  lift_y _

@[simp]
theorem swapAlgEquiv_symm_x {K : Type*} [Field K] {q : K} (hq : q ≠ 0) :
    (swapAlgEquiv hq).symm (x q⁻¹) = y q :=
  lift_x _

@[simp]
theorem swapAlgEquiv_symm_y {K : Type*} [Field K] {q : K} (hq : q ≠ 0) :
    (swapAlgEquiv hq).symm (y q⁻¹) = x q :=
  lift_y _

/-- Over any commutative ring `R`, the involutive swap automorphism of `QuantumPlane (-1 : R)`
exchanging `x (-1)` and `y (-1)`. -/
def swapNegOneAlgEquiv {R : Type*} [CommRing R] :
    QuantumPlane (-1 : R) ≃ₐ[R] QuantumPlane (-1 : R) :=
  let fwd : QuantumPlane (-1 : R) →ₐ[R] QuantumPlane (-1 : R) :=
    lift (y (-1 : R)) (x (-1 : R)) <| by
      rw [x_mul_y, smul_smul]
      norm_num
  AlgEquiv.ofAlgHom fwd fwd
    (algHom_ext (by simp [fwd]) (by simp [fwd]))
    (algHom_ext (by simp [fwd]) (by simp [fwd]))

@[simp]
theorem swapNegOneAlgEquiv_x {R : Type*} [CommRing R] :
    swapNegOneAlgEquiv (x (-1 : R)) = y (-1 : R) :=
  lift_x _

@[simp]
theorem swapNegOneAlgEquiv_y {R : Type*} [CommRing R] :
    swapNegOneAlgEquiv (y (-1 : R)) = x (-1 : R) :=
  lift_y _

@[simp]
theorem swapNegOneAlgEquiv_symm {R : Type*} [CommRing R] :
    (swapNegOneAlgEquiv (R := R)).symm = swapNegOneAlgEquiv := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact algHom_ext (by simp [swapNegOneAlgEquiv]) (by simp [swapNegOneAlgEquiv])

section Diag

variable {R : Type*} [CommSemiring R]

/-- Diagonal torus automorphism of `TauCeti.QuantumPlane q` scaling `x q ↦ μ₁ • x q` and
`y q ↦ μ₂ • y q`. -/
def diagAlgEquiv (q : R) (μ₁ μ₂ : Rˣ) : QuantumPlane q ≃ₐ[R] QuantumPlane q :=
  let fwd : QuantumPlane q →ₐ[R] QuantumPlane q :=
    lift ((μ₁ : R) • x q) ((μ₂ : R) • y q) <| by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, x_mul_y, smul_smul, smul_smul,
        mul_comm (μ₂ : R) (μ₁ : R), mul_comm ((μ₁ : R) * (μ₂ : R)) q]
  let bwd : QuantumPlane q →ₐ[R] QuantumPlane q :=
    lift ((↑μ₁⁻¹ : R) • x q) ((↑μ₂⁻¹ : R) • y q) <| by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, x_mul_y, smul_smul, smul_smul,
        mul_comm (↑μ₂⁻¹ : R) (↑μ₁⁻¹ : R), mul_comm ((↑μ₁⁻¹ : R) * (↑μ₂⁻¹ : R)) q]
  AlgEquiv.ofAlgHom fwd bwd
    (algHom_ext (by simp [fwd, bwd, smul_smul]) (by simp [fwd, bwd, smul_smul]))
    (algHom_ext (by simp [fwd, bwd, smul_smul]) (by simp [fwd, bwd, smul_smul]))

@[simp]
theorem diagAlgEquiv_x (q : R) (μ₁ μ₂ : Rˣ) :
    diagAlgEquiv q μ₁ μ₂ (x q) = (μ₁ : R) • x q :=
  lift_x _

@[simp]
theorem diagAlgEquiv_y (q : R) (μ₁ μ₂ : Rˣ) :
    diagAlgEquiv q μ₁ μ₂ (y q) = (μ₂ : R) • y q :=
  lift_y _

@[simp]
theorem diagAlgEquiv_basis (q : R) (μ₁ μ₂ : Rˣ) (j k : ℕ) :
    diagAlgEquiv q μ₁ μ₂ (basis q (j, k)) =
      ((μ₁ : R) ^ k * (μ₂ : R) ^ j) • basis q (j, k) := by
  rw [basis_apply, map_mul, map_pow, map_pow, diagAlgEquiv_y, diagAlgEquiv_x,
    smul_pow, smul_pow, smul_mul_smul_comm, mul_comm ((μ₂ : R) ^ j)]

@[simp]
theorem coeff_diagAlgEquiv (q : R) (μ₁ μ₂ : Rˣ) (w : QuantumPlane q) (j k : ℕ) :
    coeff q (diagAlgEquiv q μ₁ μ₂ w) (j, k) =
      (μ₁ : R) ^ k * (μ₂ : R) ^ j * coeff q w (j, k) := by
  classical
  conv_lhs => rw [eq_sum_basis q w]
  rw [map_sum, coeff_sum]
  have hterm : ∀ p : ℕ × ℕ,
      coeff q (diagAlgEquiv q μ₁ μ₂ (coeff q w p • basis q p)) (j, k) =
        if p = (j, k) then (μ₁ : R) ^ k * (μ₂ : R) ^ j * coeff q w p else 0 := by
    rintro ⟨a, b⟩
    rw [map_smul, diagAlgEquiv_basis, smul_smul, coeff_smul, coeff_basis]
    split_ifs with hp
    · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; ring
    · ring
  simp_rw [hterm, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · have h0 : coeff q w (j, k) = 0 := by
      rw [coeff_def]
      exact Finsupp.notMem_support_iff.mp h
    rw [h0, mul_zero]

@[simp]
theorem diagAlgEquiv_symm (q : R) (μ₁ μ₂ : Rˣ) :
    (diagAlgEquiv q μ₁ μ₂).symm = diagAlgEquiv q μ₁⁻¹ μ₂⁻¹ := by
  apply AlgEquiv.coe_toAlgHom_injective
  refine algHom_ext ?_ ?_
  · apply (diagAlgEquiv q μ₁ μ₂).injective
    simp [smul_smul]
  · apply (diagAlgEquiv q μ₁ μ₂).injective
    simp [smul_smul]

@[simp]
theorem diagAlgEquiv_one (q : R) :
    diagAlgEquiv q (1 : Rˣ) (1 : Rˣ) = AlgEquiv.refl := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact algHom_ext (by simp) (by simp)

@[simp]
theorem diagAlgEquiv_mul (q : R) (μ₁ μ₂ ν₁ ν₂ : Rˣ) :
    diagAlgEquiv q μ₁ μ₂ * diagAlgEquiv q ν₁ ν₂ =
      diagAlgEquiv q (μ₁ * ν₁) (μ₂ * ν₂) := by
  apply AlgEquiv.coe_toAlgHom_injective
  refine algHom_ext ?_ ?_
  · change (diagAlgEquiv q μ₁ μ₂ * diagAlgEquiv q ν₁ ν₂) (x q) =
      diagAlgEquiv q (μ₁ * ν₁) (μ₂ * ν₂) (x q)
    rw [AlgEquiv.mul_apply, diagAlgEquiv_x, map_smul, diagAlgEquiv_x, diagAlgEquiv_x, smul_smul,
      Units.val_mul, mul_comm (ν₁ : R)]
  · change (diagAlgEquiv q μ₁ μ₂ * diagAlgEquiv q ν₁ ν₂) (y q) =
      diagAlgEquiv q (μ₁ * ν₁) (μ₂ * ν₂) (y q)
    rw [AlgEquiv.mul_apply, diagAlgEquiv_y, map_smul, diagAlgEquiv_y, diagAlgEquiv_y, smul_smul,
      Units.val_mul, mul_comm (ν₂ : R)]

/-- Group homomorphism embedding the diagonal torus `Rˣ × Rˣ` into the automorphism group of
`TauCeti.QuantumPlane q`. -/
def diagAutHom (q : R) : Rˣ × Rˣ →* (QuantumPlane q ≃ₐ[R] QuantumPlane q) where
  toFun p := diagAlgEquiv q p.1 p.2
  map_one' := diagAlgEquiv_one q
  map_mul' p₁ p₂ := (diagAlgEquiv_mul q p₁.1 p₁.2 p₂.1 p₂.2).symm

@[simp]
theorem diagAutHom_apply (q : R) (p : Rˣ × Rˣ) :
    diagAutHom q p = diagAlgEquiv q p.1 p.2 :=
  (rfl)

/-- The diagonal torus homomorphism `diagAutHom q` is injective. -/
theorem diagAutHom_injective (q : R) : Function.Injective (diagAutHom q) := by
  rintro ⟨μ₁, μ₂⟩ ⟨ν₁, ν₂⟩ h
  have hx := congrArg (fun ρ ↦ coeff q (ρ (x q)) (0, 1)) h
  have hy := congrArg (fun ρ ↦ coeff q (ρ (y q)) (1, 0)) h
  simp only [diagAutHom_apply, diagAlgEquiv_x, diagAlgEquiv_y, coeff_smul, coeff_x, coeff_y,
    ↓reduceIte, mul_one] at hx hy
  exact Prod.ext (Units.ext hx) (Units.ext hy)

end Diag

end SwapAndDiag

/-! ### 2. Coordinate-axis evaluations and Alev–Chamarie Proposition 1.4.4 -/

section EvalAxes

variable {R : Type*} [CommSemiring R]

/-- Coordinate-axis evaluation `QuantumPlane q →ₐ[R] R[X]` sending `x q ↦ X` and `y q ↦ 0`. -/
def evalYZero (q : R) : QuantumPlane q →ₐ[R] R[X] :=
  lift Polynomial.X 0 (by simp)

/-- Coordinate-axis evaluation `QuantumPlane q →ₐ[R] R[X]` sending `x q ↦ 0` and `y q ↦ X`. -/
def evalXZero (q : R) : QuantumPlane q →ₐ[R] R[X] :=
  lift 0 Polynomial.X (by simp)

@[simp]
theorem evalYZero_x (q : R) : evalYZero q (x q) = Polynomial.X :=
  lift_x _

@[simp]
theorem evalYZero_y (q : R) : evalYZero q (y q) = 0 :=
  lift_y _

@[simp]
theorem evalXZero_x (q : R) : evalXZero q (x q) = 0 :=
  lift_x _

@[simp]
theorem evalXZero_y (q : R) : evalXZero q (y q) = Polynomial.X :=
  lift_y _

@[simp]
theorem evalYZero_basis (q : R) (j k : ℕ) :
    evalYZero q (basis q (j, k)) = if j = 0 then Polynomial.X ^ k else 0 := by
  rw [basis_apply, map_mul, map_pow, map_pow, evalYZero_y, evalYZero_x]
  cases j with
  | zero => simp
  | succ j => simp

@[simp]
theorem evalXZero_basis (q : R) (j k : ℕ) :
    evalXZero q (basis q (j, k)) = if k = 0 then Polynomial.X ^ j else 0 := by
  rw [basis_apply, map_mul, map_pow, map_pow, evalXZero_y, evalXZero_x]
  cases k with
  | zero => simp
  | succ k => simp

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha _ => simp [Finset.sum_insert ha]

/-- The `k`-th polynomial coefficient of `evalYZero q w` is `coeff q w (0, k)`. -/
@[simp]
theorem coeff_evalYZero (q : R) (w : QuantumPlane q) (k : ℕ) :
    (evalYZero q w).coeff k = coeff q w (0, k) := by
  classical
  conv_lhs => rw [eq_sum_basis q w]
  rw [map_sum, poly_coeff_sum]
  have hterm : ∀ p : ℕ × ℕ,
      (evalYZero q (coeff q w p • basis q p)).coeff k =
        if p = (0, k) then coeff q w p else 0 := by
    rintro ⟨j, m⟩
    rw [map_smul, evalYZero_basis, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    cases j with
    | zero =>
      simp only [↓reduceIte, Polynomial.coeff_X_pow, Prod.mk.injEq, true_and]
      split_ifs with h1 h2
      · simp
      · omega
      · omega
      · simp
    | succ j =>
      simp
  simp_rw [hterm, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [coeff_def]
    exact (Finsupp.notMem_support_iff.mp h).symm

/-- The `j`-th polynomial coefficient of `evalXZero q w` is `coeff q w (j, 0)`. -/
@[simp]
theorem coeff_evalXZero (q : R) (w : QuantumPlane q) (j : ℕ) :
    (evalXZero q w).coeff j = coeff q w (j, 0) := by
  classical
  conv_lhs => rw [eq_sum_basis q w]
  rw [map_sum, poly_coeff_sum]
  have hterm : ∀ p : ℕ × ℕ,
      (evalXZero q (coeff q w p • basis q p)).coeff j =
        if p = (j, 0) then coeff q w p else 0 := by
    rintro ⟨m, k⟩
    rw [map_smul, evalXZero_basis, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    cases k with
    | zero =>
      simp only [↓reduceIte, Polynomial.coeff_X_pow, Prod.mk.injEq, and_true]
      split_ifs with h1 h2
      · simp
      · omega
      · omega
      · simp
    | succ k =>
      simp
  simp_rw [hterm, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [coeff_def]
    exact (Finsupp.notMem_support_iff.mp h).symm

/-- An element vanishes under `evalYZero q` iff it is left-divisible by `y q`. -/
theorem evalYZero_eq_zero_iff (q : R) (w : QuantumPlane q) :
    evalYZero q w = 0 ↔ ∃ h : QuantumPlane q, w = y q * h := by
  constructor
  · intro hw
    refine ⟨∑ p ∈ ((basis q).repr w).support, coeff q w p • basis q (p.1 - 1, p.2), ?_⟩
    conv_lhs => rw [eq_sum_basis q w]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp0 : p.1 ≠ 0 := by
      intro h0
      have hne : coeff q w p ≠ 0 := by
        rw [coeff_def]; exact Finsupp.mem_support_iff.mp hp
      have hcz : (evalYZero q w).coeff p.2 = 0 := by rw [hw, Polynomial.coeff_zero]
      rw [coeff_evalYZero] at hcz
      exact hne (by rwa [show p = (0, p.2) from Prod.ext h0 rfl])
    rw [mul_smul_comm, y_eq_basis, basis_mul_basis, zero_mul, pow_zero, one_smul]
    congr 1
    exact congrArg (basis q) (Prod.ext (by omega) (by omega))
  · rintro ⟨h, rfl⟩
    simp

/-- An element vanishes under `evalXZero q` iff it is right-divisible by `x q`. -/
theorem evalXZero_eq_zero_iff (q : R) (w : QuantumPlane q) :
    evalXZero q w = 0 ↔ ∃ h : QuantumPlane q, w = h * x q := by
  constructor
  · intro hw
    refine ⟨∑ p ∈ ((basis q).repr w).support, coeff q w p • basis q (p.1, p.2 - 1), ?_⟩
    conv_lhs => rw [eq_sum_basis q w]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp0 : p.2 ≠ 0 := by
      intro h0
      have hne : coeff q w p ≠ 0 := by
        rw [coeff_def]; exact Finsupp.mem_support_iff.mp hp
      have hcz : (evalXZero q w).coeff p.1 = 0 := by rw [hw, Polynomial.coeff_zero]
      rw [coeff_evalXZero] at hcz
      exact hne (by rwa [show p = (p.1, 0) from Prod.ext rfl h0])
    rw [smul_mul_assoc, x_eq_basis, basis_mul_basis, mul_zero, pow_zero, one_smul]
    congr 1
    exact congrArg (basis q) (Prod.ext (by omega) (by omega))
  · rintro ⟨h, rfl⟩
    simp

/-- An element vanishes under both `evalYZero q` and `evalXZero q` iff it factors as
`y q * h * x q`. -/
theorem evalYZero_and_evalXZero_eq_zero_iff (q : R) (w : QuantumPlane q) :
    evalYZero q w = 0 ∧ evalXZero q w = 0 ↔ ∃ h : QuantumPlane q, w = y q * h * x q := by
  constructor
  · rintro ⟨hy0, hx0⟩
    refine ⟨∑ p ∈ ((basis q).repr w).support, coeff q w p • basis q (p.1 - 1, p.2 - 1), ?_⟩
    conv_lhs => rw [eq_sum_basis q w]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp1 : p.1 ≠ 0 := by
      intro h0
      have hne : coeff q w p ≠ 0 := by
        rw [coeff_def]; exact Finsupp.mem_support_iff.mp hp
      have hcz : (evalYZero q w).coeff p.2 = 0 := by rw [hy0, Polynomial.coeff_zero]
      rw [coeff_evalYZero] at hcz
      exact hne (by rwa [show p = (0, p.2) from Prod.ext h0 rfl])
    have hp2 : p.2 ≠ 0 := by
      intro h0
      have hne : coeff q w p ≠ 0 := by
        rw [coeff_def]; exact Finsupp.mem_support_iff.mp hp
      have hcz : (evalXZero q w).coeff p.1 = 0 := by rw [hx0, Polynomial.coeff_zero]
      rw [coeff_evalXZero] at hcz
      exact hne (by rwa [show p = (p.1, 0) from Prod.ext rfl h0])
    rw [mul_smul_comm, smul_mul_assoc, y_eq_basis, basis_mul_basis, zero_mul, pow_zero, one_smul,
      x_eq_basis, basis_mul_basis, mul_zero, pow_zero, one_smul]
    congr 1
    exact congrArg (basis q) (Prod.ext (by omega) (by omega))
  · rintro ⟨h, rfl⟩
    simp

end EvalAxes

section AlevChamarie

variable {K : Type*} [Field K]

private lemma one_le_totDeg_of_aut {q : K} (ρ : QuantumPlane q ≃ₐ[K] QuantumPlane q)
    {w : QuantumPlane q} (hw : totDeg w = 1) : 1 ≤ totDeg (ρ w) := by
  by_contra hlt
  have h0 : totDeg (ρ w) = 0 := by omega
  obtain ⟨c, hc⟩ := (totDeg_eq_zero_iff _).mp h0
  have hw_eq : w = algebraMap K (QuantumPlane q) c := by
    apply ρ.injective
    rw [hc, ρ.commutes]
  have hw0 : totDeg w = 0 := (totDeg_eq_zero_iff _).mpr ⟨c, hw_eq⟩
  omega

private lemma not_both_eval_zero_of_aut {q : K} (hq0 : q ≠ 0)
    (ρ : QuantumPlane q ≃ₐ[K] QuantumPlane q) {w : QuantumPlane q} (hw : totDeg w = 1) :
    ¬ (evalYZero q (ρ w) = 0 ∧ evalXZero q (ρ w) = 0) := by
  intro hboth
  obtain ⟨h, hfac⟩ := (evalYZero_and_evalXZero_eq_zero_iff q (ρ w)).mp hboth
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, totDeg_zero] at hw; omega
  have hpre : w = ρ.symm (y q) * ρ.symm h * ρ.symm (x q) := by
    have := congrArg ρ.symm hfac
    simpa [map_mul] using this
  have h_yh_ne : ρ.symm (y q) * ρ.symm h ≠ 0 := by
    intro hz; rw [hz, zero_mul] at hpre; exact hw_ne hpre
  have hx_ne : ρ.symm (x q) ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hpre; exact hw_ne hpre
  have hy_ne : ρ.symm (y q) ≠ 0 := by
    intro hz; rw [hz, zero_mul] at h_yh_ne; exact h_yh_ne rfl
  have hh_ne : ρ.symm h ≠ 0 := by
    intro hz; rw [hz, mul_zero] at h_yh_ne; exact h_yh_ne rfl
  have hdy : 1 ≤ totDeg (ρ.symm (y q)) := one_le_totDeg_of_aut ρ.symm (totDeg_y q)
  have hdx : 1 ≤ totDeg (ρ.symm (x q)) := one_le_totDeg_of_aut ρ.symm (totDeg_x q)
  have hdeg : totDeg w = totDeg (ρ.symm (y q)) + totDeg (ρ.symm h) + totDeg (ρ.symm (x q)) := by
    rw [hpre, totDeg_mul hq0 h_yh_ne hx_ne, totDeg_mul hq0 hy_ne hh_ne]
  omega

private lemma exists_unit_smul_of_eq_mul_right {q : K} (hq0 : q ≠ 0)
    (ρ : QuantumPlane q ≃ₐ[K] QuantumPlane q) {w₁ w₂ a : QuantumPlane q}
    (hw₁ : totDeg w₁ = 1) (hw₂ : totDeg w₂ = 1) (h : ρ w₁ = a * w₂) :
    ∃ μ : Kˣ, ρ w₁ = (μ : K) • w₂ := by
  have hw₁_ne : w₁ ≠ 0 := by intro h0; rw [h0, totDeg_zero] at hw₁; omega
  have hpre : w₁ = ρ.symm a * ρ.symm w₂ := by
    have := congrArg ρ.symm h; simpa [map_mul] using this
  have ha_ne : ρ.symm a ≠ 0 := by intro hz; rw [hz, zero_mul] at hpre; exact hw₁_ne hpre
  have hw₂_ne : ρ.symm w₂ ≠ 0 := by intro hz; rw [hz, mul_zero] at hpre; exact hw₁_ne hpre
  have hd₂ : 1 ≤ totDeg (ρ.symm w₂) := one_le_totDeg_of_aut ρ.symm hw₂
  have hdeg : totDeg w₁ = totDeg (ρ.symm a) + totDeg (ρ.symm w₂) := by
    rw [hpre, totDeg_mul hq0 ha_ne hw₂_ne]
  have hda : totDeg (ρ.symm a) = 0 := by omega
  obtain ⟨c, hc⟩ := (totDeg_eq_zero_iff _).mp hda
  have ha_eq : a = algebraMap K (QuantumPlane q) c := by
    have := congrArg ρ hc
    rwa [AlgEquiv.apply_symm_apply, ρ.commutes] at this
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, map_zero] at ha_eq
    rw [ha_eq, zero_mul] at h
    exact hw₁_ne (ρ.injective (by rw [h, map_zero]))
  refine ⟨Units.mk0 c hc_ne, ?_⟩
  rw [h, ha_eq, Units.val_mk0, Algebra.smul_def]

private lemma exists_unit_smul_of_eq_mul_left {q : K} (hq0 : q ≠ 0)
    (ρ : QuantumPlane q ≃ₐ[K] QuantumPlane q) {w₁ w₂ a : QuantumPlane q}
    (hw₁ : totDeg w₁ = 1) (hw₂ : totDeg w₂ = 1) (h : ρ w₁ = w₂ * a) :
    ∃ μ : Kˣ, ρ w₁ = (μ : K) • w₂ := by
  have hw₁_ne : w₁ ≠ 0 := by intro h0; rw [h0, totDeg_zero] at hw₁; omega
  have hpre : w₁ = ρ.symm w₂ * ρ.symm a := by
    have := congrArg ρ.symm h; simpa [map_mul] using this
  have ha_ne : ρ.symm a ≠ 0 := by intro hz; rw [hz, mul_zero] at hpre; exact hw₁_ne hpre
  have hw₂_ne : ρ.symm w₂ ≠ 0 := by intro hz; rw [hz, zero_mul] at hpre; exact hw₁_ne hpre
  have hd₂ : 1 ≤ totDeg (ρ.symm w₂) := one_le_totDeg_of_aut ρ.symm hw₂
  have hdeg : totDeg w₁ = totDeg (ρ.symm w₂) + totDeg (ρ.symm a) := by
    rw [hpre, totDeg_mul hq0 hw₂_ne ha_ne]
  have hda : totDeg (ρ.symm a) = 0 := by omega
  obtain ⟨c, hc⟩ := (totDeg_eq_zero_iff _).mp hda
  have ha_eq : a = algebraMap K (QuantumPlane q) c := by
    have := congrArg ρ hc
    rwa [AlgEquiv.apply_symm_apply, ρ.commutes] at this
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, map_zero] at ha_eq
    rw [ha_eq, mul_zero] at h
    exact hw₁_ne (ρ.injective (by rw [h, map_zero]))
  refine ⟨Units.mk0 c hc_ne, ?_⟩
  rw [h, ha_eq, Units.val_mk0, ← Algebra.commutes, Algebra.smul_def]

private lemma aut_dichotomy {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (ρ : QuantumPlane q ≃ₐ[K] QuantumPlane q) :
    (∃ μ₁ μ₂ : Kˣ, ρ = diagAlgEquiv q μ₁ μ₂) ∨
      (q ^ 2 = 1 ∧ ∃ μ₁ μ₂ : Kˣ, ρ (x q) = (μ₁ : K) • y q ∧ ρ (y q) = (μ₂ : K) • x q) := by
  have hrel : ρ (x q) * ρ (y q) = q • (ρ (y q) * ρ (x q)) := by
    rw [← map_mul, x_mul_y, map_smul, map_mul]
  have hprod : ∀ f : QuantumPlane q →ₐ[K] K[X], f (ρ (x q)) = 0 ∨ f (ρ (y q)) = 0 := by
    intro f
    have hf := congrArg f hrel
    rw [map_mul, map_smul, map_mul, mul_comm (f (ρ (y q)))] at hf
    have hsub : (1 - q) • (f (ρ (x q)) * f (ρ (y q))) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact hf
    have h1q : (1 : K) - q ≠ 0 := sub_ne_zero.mpr hq1.symm
    exact mul_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left h1q)
  have hY := hprod (evalYZero q)
  have hX := hprod (evalXZero q)
  have hx_not := not_both_eval_zero_of_aut hq0 ρ (totDeg_x q)
  have hy_not := not_both_eval_zero_of_aut hq0 ρ (totDeg_y q)
  rcases hX with hXx | hXy <;> rcases hY with hYx | hYy
  · exact absurd ⟨hYx, hXx⟩ hx_not
  · left
    obtain ⟨a, ha⟩ := (evalXZero_eq_zero_iff q _).mp hXx
    obtain ⟨b, hb⟩ := (evalYZero_eq_zero_iff q _).mp hYy
    obtain ⟨μ₁, hμ₁⟩ := exists_unit_smul_of_eq_mul_right hq0 ρ (totDeg_x q) (totDeg_x q) ha
    obtain ⟨μ₂, hμ₂⟩ := exists_unit_smul_of_eq_mul_left hq0 ρ (totDeg_y q) (totDeg_y q) hb
    refine ⟨μ₁, μ₂, AlgEquiv.coe_toAlgHom_injective (algHom_ext ?_ ?_)⟩
    · simpa using hμ₁
    · simpa using hμ₂
  · right
    obtain ⟨a, ha⟩ := (evalYZero_eq_zero_iff q _).mp hYx
    obtain ⟨b, hb⟩ := (evalXZero_eq_zero_iff q _).mp hXy
    obtain ⟨μ₁, hμ₁⟩ := exists_unit_smul_of_eq_mul_left hq0 ρ (totDeg_x q) (totDeg_y q) ha
    obtain ⟨μ₂, hμ₂⟩ := exists_unit_smul_of_eq_mul_right hq0 ρ (totDeg_y q) (totDeg_x q) hb
    rw [hμ₁, hμ₂, smul_mul_smul_comm, smul_mul_smul_comm, x_mul_y, smul_smul, smul_smul] at hrel
    have hc := congrArg (fun w ↦ coeff q w (1, 1)) hrel
    have hyx11 : coeff q (y q * x q) (1, 1) = 1 := by
      rw [y_eq_basis, x_eq_basis, basis_mul_basis]
      simp
    simp only [coeff_smul, hyx11, mul_one] at hc
    have hq2 : q ^ 2 = 1 := by
      have hmul : (q ^ 2 - 1) * ((μ₁ : K) * (μ₂ : K)) = 0 := by
        calc
          (q ^ 2 - 1) * ((μ₁ : K) * (μ₂ : K))
            = q * ((μ₂ : K) * (μ₁ : K)) * q - (μ₁ : K) * (μ₂ : K) := by ring
          _ = (μ₁ : K) * (μ₂ : K) - (μ₁ : K) * (μ₂ : K) := by rw [← hc]
          _ = 0 := sub_self _
      rcases mul_eq_zero.mp hmul with h0 | hu
      · exact sub_eq_zero.mp h0
      · exact absurd hu (mul_ne_zero μ₁.ne_zero μ₂.ne_zero)
    exact ⟨hq2, μ₁, μ₂, hμ₁, hμ₂⟩
  · exact absurd ⟨hYy, hXy⟩ hy_not

/-- **Alev–Chamarie Proposition 1.4.4**: over a field `K` with `q ≠ 0` and `q ^ 2 ≠ 1`, every
`K`-algebra automorphism of `TauCeti.QuantumPlane q` is a diagonal torus automorphism. -/
theorem aut_eq_diag_of_sq_ne_one {q : K} (hq0 : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    (ρ : QuantumPlane q ≃ₐ[K] QuantumPlane q) :
    ∃ μ₁ μ₂ : Kˣ, ρ = diagAlgEquiv q μ₁ μ₂ := by
  have hq1 : q ≠ 1 := fun h ↦ hq2 (by simp [h])
  rcases aut_dichotomy hq0 hq1 ρ with hdiag | ⟨hsq, _⟩
  · exact hdiag
  · exact absurd hsq hq2

/-- Group isomorphism `(Kˣ × Kˣ) ≃* (QuantumPlane q ≃ₐ[K] QuantumPlane q)` for `q ≠ 0` and
`q ^ 2 ≠ 1` (Alev–Chamarie Proposition 1.4.4). -/
def autMulEquivOfSqNeOne {q : K} (hq0 : q ≠ 0) (hq2 : q ^ 2 ≠ 1) :
    (Kˣ × Kˣ) ≃* (QuantumPlane q ≃ₐ[K] QuantumPlane q) :=
  MulEquiv.ofBijective (diagAutHom q)
    ⟨diagAutHom_injective q, fun ρ ↦ by
      obtain ⟨μ₁, μ₂, rfl⟩ := aut_eq_diag_of_sq_ne_one hq0 hq2 ρ
      exact ⟨(μ₁, μ₂), rfl⟩⟩

@[simp]
theorem autMulEquivOfSqNeOne_apply {q : K} (hq0 : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (p : Kˣ × Kˣ) :
    autMulEquivOfSqNeOne hq0 hq2 p = diagAlgEquiv q p.1 p.2 :=
  (rfl)

@[simp]
theorem autMulEquivOfSqNeOne_symm_apply {q : K} (hq0 : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (μ₁ μ₂ : Kˣ) :
    (autMulEquivOfSqNeOne hq0 hq2).symm (diagAlgEquiv q μ₁ μ₂) = (μ₁, μ₂) :=
  (autMulEquivOfSqNeOne hq0 hq2).symm_apply_apply (μ₁, μ₂)

/-- First torus coordinate of `(autMulEquivOfSqNeOne hq0 hq2).symm ρ` extracted from `ρ (x q)`. -/
theorem autMulEquivOfSqNeOne_symm_fst {q : K} (hq0 : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    (ρ : QuantumPlane q ≃ₐ[K] QuantumPlane q) :
    (((autMulEquivOfSqNeOne hq0 hq2).symm ρ).1 : K) = coeff q (ρ (x q)) (0, 1) := by
  obtain ⟨μ₁, μ₂, rfl⟩ := aut_eq_diag_of_sq_ne_one hq0 hq2 ρ
  simp

/-- Second torus coordinate of `(autMulEquivOfSqNeOne hq0 hq2).symm ρ` extracted from `ρ (y q)`. -/
theorem autMulEquivOfSqNeOne_symm_snd {q : K} (hq0 : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    (ρ : QuantumPlane q ≃ₐ[K] QuantumPlane q) :
    (((autMulEquivOfSqNeOne hq0 hq2).symm ρ).2 : K) = coeff q (ρ (y q)) (1, 0) := by
  obtain ⟨μ₁, μ₂, rfl⟩ := aut_eq_diag_of_sq_ne_one hq0 hq2 ρ
  simp

/-- Classification of `K`-algebra automorphisms of `TauCeti.QuantumPlane (-1 : K)` when
`(-1 : K) ≠ 1`: every automorphism is either diagonal or diagonal followed by the swap involution
`swapNegOneAlgEquiv`. -/
theorem aut_eq_diag_or_swap_of_eq_neg_one (hneg : (-1 : K) ≠ 1)
    (ρ : QuantumPlane (-1 : K) ≃ₐ[K] QuantumPlane (-1 : K)) :
    (∃ μ₁ μ₂ : Kˣ, ρ = diagAlgEquiv (-1 : K) μ₁ μ₂) ∨
      (∃ μ₁ μ₂ : Kˣ, ρ = (diagAlgEquiv (-1 : K) μ₁ μ₂).trans swapNegOneAlgEquiv) := by
  have hq0 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rcases aut_dichotomy hq0 hneg ρ with hdiag | ⟨_, μ₁, μ₂, hx, hy⟩
  · exact Or.inl hdiag
  · right
    refine ⟨μ₁, μ₂, AlgEquiv.coe_toAlgHom_injective (algHom_ext ?_ ?_)⟩
    · simpa [AlgEquiv.trans_apply] using hx
    · simpa [AlgEquiv.trans_apply] using hy

end AlevChamarie

/-! ### 3. Concrete witnesses over `ℚ` at `q = 2` and `q = -1` -/

section Witnesses

/-- At `q = 2` over `ℚ`, every `ℚ`-algebra automorphism of `TauCeti.QuantumPlane (2 : ℚ)` is
diagonal. -/
theorem ratTwo_aut_eq_diag (ρ : QuantumPlane (2 : ℚ) ≃ₐ[ℚ] QuantumPlane (2 : ℚ)) :
    ∃ μ₁ μ₂ : ℚˣ, ρ = diagAlgEquiv (2 : ℚ) μ₁ μ₂ :=
  aut_eq_diag_of_sq_ne_one (by norm_num) (by norm_num) ρ

/-- Witness of a nontrivial diagonal automorphism of `TauCeti.QuantumPlane (2 : ℚ)`. -/
theorem ratTwo_diag_ne_refl :
    diagAlgEquiv (2 : ℚ) (Units.mk0 (2 : ℚ) (by norm_num)) 1 ≠ AlgEquiv.refl := by
  intro h
  have hx := congrArg (fun ρ ↦ coeff (2 : ℚ) (ρ (x (2 : ℚ))) (0, 1)) h
  simp at hx

/-- At `q = -1` over `ℚ`, `swapNegOneAlgEquiv` is not a diagonal automorphism, demonstrating the
sharpness of `q ^ 2 ≠ 1` in `aut_eq_diag_of_sq_ne_one`. -/
theorem ratNegOne_swap_not_diag (μ₁ μ₂ : ℚˣ) :
    (swapNegOneAlgEquiv : QuantumPlane (-1 : ℚ) ≃ₐ[ℚ] QuantumPlane (-1 : ℚ)) ≠
      diagAlgEquiv (-1 : ℚ) μ₁ μ₂ := by
  intro h
  have hx := congrArg (fun ρ ↦ coeff (-1 : ℚ) (ρ (x (-1 : ℚ))) (1, 0)) h
  simp at hx

end Witnesses

end TauCeti.QuantumPlane
