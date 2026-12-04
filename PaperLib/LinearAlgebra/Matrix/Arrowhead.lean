/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.PosDef

/-!
# Arrowhead Matrices, Rank-Two Resolvents, and Congruence Positivity

This module develops the algebraic and rank-two resolvent theory of $(n + 1) \times (n + 1)$
symmetric arrowhead matrices
$$\mathrm{arrowheadMatrix}(d, v) = \mathrm{diag}(d) + \mathrm{hollowArrowhead}(v)
= \begin{bmatrix} d_0 & v^{\mathsf{T}} \\ v & \mathrm{diag}(d_1, \dots, d_n) \end{bmatrix}$$
and the associated rank-two congruence resolvents
$(I - \gamma^{-1} M \mathrm{hollowArrowhead}(v))^{-1} M$ for symmetric matrices $M$.

## Main declarations

- **Hollow and bordered arrowhead matrices (`ArrowheadDef`)**:
  `Matrix.hollowArrowhead`, `Matrix.arrowheadMatrix`, `Matrix.basisZero`, `Matrix.tailVec`,
  entrywise `@[simp]` evaluation lemmas, linearity, transpose/Hermitian symmetry, Frobenius trace
  pairing `Matrix.trace_mul_hollowArrowhead`, and quadratic form
  `Matrix.dotProduct_hollowArrowhead_mulVec`.
- **Rank-two decomposition & exact polynomial resolvents (`ArrowheadResolvent`)**:
  `Matrix.arrowheadResolventNumer`, `Matrix.sub_hollowArrowhead_mul_resolventNumer`,
  `Matrix.inv_sub_hollowArrowhead_eq`, `Matrix.inv_sub_hollowArrowhead_nonneg`,
  `Matrix.congruenceArrowheadNumer`, `Matrix.congruence_resolvent_eq`,
  `Matrix.posDef_and_nonneg_congruence_resolvent`.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace Matrix

/-! ### Hollow and Diagonal-Plus-Arrowhead Matrices -/

section ArrowheadDef

/-- The `(n + 1) × (n + 1)` symmetric hollow arrowhead matrix with first row and first column
bordered by `(0, vᵀ)` and `(0; v)` and zero trailing `n × n` block. -/
def hollowArrowhead {α : Type*} [Zero α] {n : ℕ} (v : Fin n → α) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) α :=
  Matrix.of (Fin.cases (Fin.cases 0 v) (fun i ↦ Fin.cases (v i) (fun _ ↦ 0)))

@[simp]
theorem hollowArrowhead_zero_zero {α : Type*} [Zero α] {n : ℕ} (v : Fin n → α) :
    hollowArrowhead v 0 0 = 0 := rfl

@[simp]
theorem hollowArrowhead_zero_succ {α : Type*} [Zero α] {n : ℕ} (v : Fin n → α) (k : Fin n) :
    hollowArrowhead v 0 k.succ = v k := rfl

@[simp]
theorem hollowArrowhead_succ_zero {α : Type*} [Zero α] {n : ℕ} (v : Fin n → α) (k : Fin n) :
    hollowArrowhead v k.succ 0 = v k := rfl

@[simp]
theorem hollowArrowhead_succ_succ {α : Type*} [Zero α] {n : ℕ} (v : Fin n → α)
    (k l : Fin n) : hollowArrowhead v k.succ l.succ = 0 := rfl

@[simp]
theorem hollowArrowhead_zero {α : Type*} [Zero α] {n : ℕ} :
    hollowArrowhead (0 : Fin n → α) = 0 := by
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j <;> rfl

@[simp]
theorem hollowArrowhead_add {α : Type*} [AddZeroClass α] {n : ℕ} (u v : Fin n → α) :
    hollowArrowhead (u + v) = hollowArrowhead u + hollowArrowhead v := by
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j <;> simp

@[simp]
theorem hollowArrowhead_neg {α : Type*} [AddGroup α] {n : ℕ} (v : Fin n → α) :
    hollowArrowhead (-v) = -hollowArrowhead v := by
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j <;> simp

@[simp]
theorem hollowArrowhead_sub {α : Type*} [AddGroup α] {n : ℕ} (u v : Fin n → α) :
    hollowArrowhead (u - v) = hollowArrowhead u - hollowArrowhead v := by
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j <;> simp

@[simp]
theorem hollowArrowhead_smul {R α : Type*} [Zero α] [SMulZeroClass R α] (c : R)
    {n : ℕ} (v : Fin n → α) :
    hollowArrowhead (c • v) = c • hollowArrowhead v := by
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j <;> simp

@[simp]
theorem hollowArrowhead_transpose {α : Type*} [Zero α] {n : ℕ} (v : Fin n → α) :
    (hollowArrowhead v)ᵀ = hollowArrowhead v := by
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j <;> rfl

/-- A real hollow arrowhead matrix is Hermitian. -/
theorem isHermitian_hollowArrowhead {n : ℕ} (v : Fin n → ℝ) :
    (hollowArrowhead v).IsHermitian := by
  simp [IsHermitian, conjTranspose_eq_transpose_of_trivial]

@[simp]
theorem hollowArrowhead_eq_zero_iff {α : Type*} [Zero α] {n : ℕ} (v : Fin n → α) :
    hollowArrowhead v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ h ▸ hollowArrowhead_zero⟩
  simpa using congrFun (congrFun h 0) k.succ

/-- Every entry of `hollowArrowhead v` is nonnegative whenever all entries of `v` are
nonnegative. -/
theorem hollowArrowhead_nonneg {α : Type*} [Preorder α] [Zero α] {n : ℕ} (v : Fin n → α)
    (hv : ∀ k : Fin n, 0 ≤ v k) : ∀ i j : Fin (n + 1), 0 ≤ hollowArrowhead v i j := by
  intro i j
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j
  · exact le_rfl
  · exact hv l
  · exact hv k
  · exact le_rfl

/-- Frobenius trace pairing `(M * hollowArrowhead v).trace = 2 * ∑ k, M 0 k.succ * v k` for
any symmetric matrix `M` over a commutative semiring. -/
theorem trace_mul_hollowArrowhead {R : Type*} [CommSemiring R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hM : Mᵀ = M) (v : Fin n → R) :
    (M * hollowArrowhead v).trace = 2 * ∑ k : Fin n, M 0 k.succ * v k := by
  have hM0 : ∀ k : Fin n, M k.succ 0 = M 0 k.succ := fun k ↦ by
    simpa [transpose_apply] using (congrFun (congrFun hM k.succ) 0).symm
  simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_succ, hollowArrowhead_zero_zero,
    hollowArrowhead_zero_succ, hollowArrowhead_succ_zero, hollowArrowhead_succ_succ,
    mul_zero, zero_add, add_zero, Finset.sum_const_zero]
  simp_rw [hM0]
  rw [two_mul]

/-- Quadratic form `x ⬝ᵥ (hollowArrowhead v *ᵥ x) = 2 * x 0 * ∑ k, v k * x k.succ` over a
commutative semiring. -/
theorem dotProduct_hollowArrowhead_mulVec {R : Type*} [CommSemiring R] {n : ℕ}
    (v : Fin n → R) (x : Fin (n + 1) → R) :
    x ⬝ᵥ (hollowArrowhead v *ᵥ x) = 2 * x 0 * ∑ k : Fin n, v k * x k.succ := by
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, hollowArrowhead_zero_zero,
    hollowArrowhead_zero_succ, hollowArrowhead_succ_zero, hollowArrowhead_succ_succ,
    zero_mul, zero_add, Finset.sum_const_zero, add_zero]
  rw [two_mul (x 0), add_mul, Finset.mul_sum]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun k _ ↦ by ac_rfl)
    (Finset.sum_congr rfl fun k _ ↦ by ac_rfl)

/-- The `(n + 1) × (n + 1)` bordered symmetric arrowhead matrix `diagonal d + hollowArrowhead v`
defined directly without requiring `[DecidableEq α]` on the entry type. -/
def arrowheadMatrix {α : Type*} [Zero α] {n : ℕ}
    (d : Fin (n + 1) → α) (v : Fin n → α) : Matrix (Fin (n + 1)) (Fin (n + 1)) α :=
  Matrix.of
    (Fin.cases (Fin.cases (d 0) v)
      (fun k ↦ Fin.cases (v k) (fun l ↦ if k = l then d k.succ else 0)))

@[simp]
theorem arrowheadMatrix_zero_zero {α : Type*} [Zero α] {n : ℕ}
    (d : Fin (n + 1) → α) (v : Fin n → α) : arrowheadMatrix d v 0 0 = d 0 := rfl

@[simp]
theorem arrowheadMatrix_zero_succ {α : Type*} [Zero α] {n : ℕ}
    (d : Fin (n + 1) → α) (v : Fin n → α) (k : Fin n) :
    arrowheadMatrix d v 0 k.succ = v k := rfl

@[simp]
theorem arrowheadMatrix_succ_zero {α : Type*} [Zero α] {n : ℕ}
    (d : Fin (n + 1) → α) (v : Fin n → α) (k : Fin n) :
    arrowheadMatrix d v k.succ 0 = v k := rfl

@[simp]
theorem arrowheadMatrix_succ_succ {α : Type*} [Zero α] {n : ℕ}
    (d : Fin (n + 1) → α) (v : Fin n → α) (k l : Fin n) :
    arrowheadMatrix d v k.succ l.succ = if k = l then d k.succ else 0 := rfl

theorem arrowheadMatrix_eq_diagonal_add_hollowArrowhead {α : Type*} [AddZeroClass α] {n : ℕ}
    (d : Fin (n + 1) → α) (v : Fin n → α) :
    arrowheadMatrix d v = diagonal d + hollowArrowhead v := by
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j
  · simp
  · simp [diagonal_apply_ne _ (Fin.succ_ne_zero l).symm]
  · simp
  · simp [diagonal_apply]

@[simp]
theorem arrowheadMatrix_transpose {α : Type*} [Zero α] {n : ℕ}
    (d : Fin (n + 1) → α) (v : Fin n → α) :
    (arrowheadMatrix d v)ᵀ = arrowheadMatrix d v := by
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j
  · rfl
  · rfl
  · rfl
  · simp only [transpose_apply, arrowheadMatrix_succ_succ]
    split_ifs with h1 h2 <;> simp_all

/-- A real bordered arrowhead matrix is Hermitian. -/
theorem isHermitian_arrowheadMatrix {n : ℕ} (d : Fin (n + 1) → ℝ) (v : Fin n → ℝ) :
    (arrowheadMatrix d v).IsHermitian := by
  simp [IsHermitian, conjTranspose_eq_transpose_of_trivial]

/-- Every entry of `arrowheadMatrix d v` is nonnegative whenever all entries of `d` and `v` are
nonnegative. -/
theorem arrowheadMatrix_nonneg {α : Type*} [Preorder α] [Zero α] {n : ℕ}
    (d : Fin (n + 1) → α) (v : Fin n → α)
    (hd : ∀ i : Fin (n + 1), 0 ≤ d i) (hv : ∀ k : Fin n, 0 ≤ v k) :
    ∀ i j : Fin (n + 1), 0 ≤ arrowheadMatrix d v i j := by
  intro i j
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j
  · exact hd 0
  · exact hv l
  · exact hv k
  · simp only [arrowheadMatrix_succ_succ]
    split_ifs
    · exact hd k.succ
    · exact le_rfl

end ArrowheadDef

/-! ### Rank-Two Decomposition and Exact Polynomial Resolvents -/

section ArrowheadResolvent

/-- Standard first coordinate vector `(1, 0, …, 0) ∈ R^(n + 1)`. -/
def basisZero (R : Type*) [Semiring R] (n : ℕ) : Fin (n + 1) → R :=
  Pi.single 0 1

@[simp]
theorem basisZero_zero {R : Type*} [Semiring R] (n : ℕ) : basisZero R n 0 = 1 := by
  simp [basisZero]

@[simp]
theorem basisZero_succ {R : Type*} [Semiring R] (n : ℕ) (k : Fin n) :
    basisZero R n k.succ = 0 := by
  simp [basisZero, Fin.succ_ne_zero]

/-- Embedded tail vector `(0, v₀, …, v_{n-1}) ∈ R^(n + 1)`. -/
def tailVec {R : Type*} [Zero R] {n : ℕ} (v : Fin n → R) : Fin (n + 1) → R :=
  Fin.cases 0 v

@[simp]
theorem tailVec_zero {R : Type*} [Zero R] {n : ℕ} (v : Fin n → R) : tailVec v 0 = 0 := rfl

@[simp]
theorem tailVec_succ {R : Type*} [Zero R] {n : ℕ} (v : Fin n → R) (k : Fin n) :
    tailVec v k.succ = v k := rfl

private lemma basisZero_dotProduct {R : Type*} [Semiring R] {n : ℕ} (x : Fin (n + 1) → R) :
    basisZero R n ⬝ᵥ x = x 0 := by
  simp [basisZero]

private lemma mulVec_vecMulVec_eq {R : Type*} [CommRing R] {m : ℕ}
    (u v x : Fin m → R) : vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma hollowArrowhead_eq_vecMulVec {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    hollowArrowhead v =
      vecMulVec (basisZero R n) (tailVec v) + vecMulVec (tailVec v) (basisZero R n) := by
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j <;>
    simp [vecMulVec]

/-- Exact ring-general adjugate/resolvent numerator `P₀(γ, v)` for `γ • 1 - hollowArrowhead v`
satisfying `(γ • 1 - hollowArrowhead v) * P₀(γ, v) = (γ * (γ ^ 2 - ∑ j, v j ^ 2)) • 1`. -/
def arrowheadResolventNumer {R : Type*} [CommRing R] {n : ℕ} (γ : R) (v : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of
    (Fin.cases
      (Fin.cases (γ ^ 2) (fun l ↦ γ * v l))
      (fun k ↦ Fin.cases (γ * v k) (fun l ↦
        (if k = l then γ ^ 2 - ∑ j : Fin n, v j ^ 2 else 0) + v k * v l)))

@[simp]
theorem arrowheadResolventNumer_zero_zero {R : Type*} [CommRing R] {n : ℕ}
    (γ : R) (v : Fin n → R) : arrowheadResolventNumer γ v 0 0 = γ ^ 2 := rfl

@[simp]
theorem arrowheadResolventNumer_zero_succ {R : Type*} [CommRing R] {n : ℕ}
    (γ : R) (v : Fin n → R) (l : Fin n) :
    arrowheadResolventNumer γ v 0 l.succ = γ * v l := rfl

@[simp]
theorem arrowheadResolventNumer_succ_zero {R : Type*} [CommRing R] {n : ℕ}
    (γ : R) (v : Fin n → R) (k : Fin n) :
    arrowheadResolventNumer γ v k.succ 0 = γ * v k := rfl

@[simp]
theorem arrowheadResolventNumer_succ_succ {R : Type*} [CommRing R] {n : ℕ}
    (γ : R) (v : Fin n → R) (k l : Fin n) :
    arrowheadResolventNumer γ v k.succ l.succ =
      (if k = l then γ ^ 2 - ∑ j : Fin n, v j ^ 2 else 0) + v k * v l := rfl

@[simp]
theorem arrowheadResolventNumer_transpose {R : Type*} [CommRing R] {n : ℕ}
    (γ : R) (v : Fin n → R) :
    (arrowheadResolventNumer γ v)ᵀ = arrowheadResolventNumer γ v := by
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j
  · rfl
  · rfl
  · rfl
  · simp only [transpose_apply, arrowheadResolventNumer_succ_succ, mul_comm]
    split_ifs with h1 h2 <;> simp_all

/-- Exact polynomial resolvent identity over any commutative ring:
`(γ • 1 - hollowArrowhead v) * arrowheadResolventNumer γ v = (γ * (γ ^ 2 - ∑ j, v j ^ 2)) • 1`. -/
theorem sub_hollowArrowhead_mul_resolventNumer {R : Type*} [CommRing R] {n : ℕ}
    (γ : R) (v : Fin n → R) :
    (γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) - hollowArrowhead v) *
        arrowheadResolventNumer γ v =
      (γ * (γ ^ 2 - ∑ j : Fin n, v j ^ 2)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j
  · have h0s : ∀ x : Fin n, ((0 : Fin (n + 1)) = x.succ) = False :=
      fun x ↦ eq_false (Fin.succ_ne_zero x).symm
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, h0s, ↓reduceIte,
      hollowArrowhead_zero_zero, hollowArrowhead_zero_succ, arrowheadResolventNumer_zero_zero,
      arrowheadResolventNumer_succ_zero, mul_one, sub_zero, mul_zero, zero_sub]
    have hsum : (∑ x : Fin n, -v x * (γ * v x)) = -(γ * ∑ x : Fin n, v x ^ 2) := by
      have hneg : (∑ x : Fin n, -v x * (γ * v x)) = -∑ x : Fin n, v x * (γ * v x) := by
        simp_rw [neg_mul]
        rw [Finset.sum_neg_distrib]
      rw [hneg, Finset.mul_sum (a := γ)]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun x _ ↦ ?_)
      ring
    rw [hsum]
    ring
  · have h0s : ∀ x : Fin n, ((0 : Fin (n + 1)) = x.succ) = False :=
      fun x ↦ eq_false (Fin.succ_ne_zero x).symm
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, h0s, ↓reduceIte,
      hollowArrowhead_zero_zero, hollowArrowhead_zero_succ, arrowheadResolventNumer_zero_succ,
      arrowheadResolventNumer_succ_succ, mul_one, sub_zero, mul_zero, zero_sub]
    have hneg : (∑ x : Fin n, -v x * ((if x = l then γ ^ 2 - ∑ j : Fin n, v j ^ 2 else 0) +
        v x * v l)) = -∑ x : Fin n, ((if x = l then v x * (γ ^ 2 - ∑ j : Fin n, v j ^ 2) else 0) +
          v x * (v x * v l)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> ring
    rw [hneg, Finset.sum_add_distrib (f := fun x : Fin n ↦
        if x = l then v x * (γ ^ 2 - ∑ j : Fin n, v j ^ 2) else 0)
        (g := fun x : Fin n ↦ v x * (v x * v l)),
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hsum : (∑ x : Fin n, v x * (v x * v l)) = (∑ x : Fin n, v x ^ 2) * v l := by
      rw [Finset.sum_mul (a := v l)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hsum]
    ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, one_apply_ne (Fin.succ_ne_zero k), hollowArrowhead_succ_zero,
      hollowArrowhead_succ_succ, arrowheadResolventNumer_zero_zero,
      arrowheadResolventNumer_succ_zero, mul_zero, zero_sub, sub_zero]
    rw [Finset.sum_eq_single k]
    · simp only [one_apply_eq, mul_one]
      ring
    · intro x _ hxk
      rw [one_apply_ne (fun h ↦ hxk (Fin.succ_inj.mp h).symm), mul_zero, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, one_apply_ne (Fin.succ_ne_zero k), hollowArrowhead_succ_zero,
      hollowArrowhead_succ_succ, arrowheadResolventNumer_zero_succ,
      arrowheadResolventNumer_succ_succ, mul_zero, zero_sub, sub_zero]
    rw [Finset.sum_eq_single k]
    · simp only [one_apply_eq, mul_one]
      split_ifs with hkl
      · subst hkl; simp only [one_apply_eq]; ring
      · have hne : k.succ ≠ l.succ := fun h ↦ hkl (Fin.succ_inj.mp h)
        simp only [one_apply_ne hne]; ring
    · intro x _ hxk
      rw [one_apply_ne (fun h ↦ hxk (Fin.succ_inj.mp h).symm), mul_zero, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Exact left polynomial resolvent identity over any commutative ring:
`arrowheadResolventNumer γ v * (γ • 1 - hollowArrowhead v) = (γ * (γ ^ 2 - ∑ j, v j ^ 2)) • 1`. -/
theorem resolventNumer_mul_sub_hollowArrowhead {R : Type*} [CommRing R] {n : ℕ}
    (γ : R) (v : Fin n → R) :
    arrowheadResolventNumer γ v *
        (γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) - hollowArrowhead v) =
      (γ * (γ ^ 2 - ∑ j : Fin n, v j ^ 2)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
  have h := congrArg transpose (sub_hollowArrowhead_mul_resolventNumer γ v)
  simpa [transpose_mul, transpose_sub, transpose_smul, transpose_one,
    hollowArrowhead_transpose, arrowheadResolventNumer_transpose] using h

/-- Explicit closed-form inverse `(γ • 1 - hollowArrowhead v)⁻¹` over any field when
`γ * (γ ^ 2 - ∑ j, v j ^ 2) ≠ 0`. -/
theorem inv_sub_hollowArrowhead_eq {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (γ : 𝕜) (v : Fin n → 𝕜) (hγ : γ * (γ ^ 2 - ∑ j : Fin n, v j ^ 2) ≠ 0) :
    (γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) - hollowArrowhead v)⁻¹ =
      (γ * (γ ^ 2 - ∑ j : Fin n, v j ^ 2))⁻¹ • arrowheadResolventNumer γ v := by
  refine Matrix.inv_eq_right_inv ?_
  rw [mul_smul_comm, sub_hollowArrowhead_mul_resolventNumer, smul_smul, inv_mul_cancel₀ hγ,
    one_smul]

/-- Entrywise nonnegativity of `(γ • 1 - hollowArrowhead v)⁻¹` over `ℝ` whenever
`Real.sqrt (∑ j, v j ^ 2) < γ` and `∀ j, 0 ≤ v j`. -/
theorem inv_sub_hollowArrowhead_nonneg {n : ℕ} {γ : ℝ} {v : Fin n → ℝ}
    (hγ : Real.sqrt (∑ j : Fin n, v j ^ 2) < γ) (hv : ∀ j : Fin n, 0 ≤ v j) :
    ∀ i j : Fin (n + 1),
      0 ≤ ((γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) - hollowArrowhead v)⁻¹) i j := by
  have hsqrt_nn : 0 ≤ Real.sqrt (∑ j : Fin n, v j ^ 2) := Real.sqrt_nonneg _
  have hγ_pos : 0 < γ := lt_of_le_of_lt hsqrt_nn hγ
  have hsum_nn : 0 ≤ ∑ j : Fin n, v j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (v j)
  have hdiff_pos : 0 < γ ^ 2 - ∑ j : Fin n, v j ^ 2 := by
    have hsq : Real.sqrt (∑ j : Fin n, v j ^ 2) ^ 2 < γ ^ 2 :=
      pow_lt_pow_left₀ hγ hsqrt_nn two_ne_zero
    rw [Real.sq_sqrt hsum_nn] at hsq
    linarith
  have hden_pos : 0 < γ * (γ ^ 2 - ∑ j : Fin n, v j ^ 2) := mul_pos hγ_pos hdiff_pos
  rw [inv_sub_hollowArrowhead_eq γ v hden_pos.ne']
  intro i j
  change 0 ≤ (γ * (γ ^ 2 - ∑ j : Fin n, v j ^ 2))⁻¹ * arrowheadResolventNumer γ v i j
  refine mul_nonneg (inv_nonneg.mpr hden_pos.le) ?_
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j
  · exact sq_nonneg γ
  · exact mul_nonneg hγ_pos.le (hv l)
  · exact mul_nonneg hγ_pos.le (hv k)
  · simp only [arrowheadResolventNumer_succ_succ]
    refine add_nonneg ?_ (mul_nonneg (hv k) (hv l))
    split_ifs
    · exact hdiff_pos.le
    · exact le_rfl

/-- Exact rank-two congruence resolvent numerator `Q_M(γ, v)` for symmetric `M`, satisfying
`M * (1 - γ⁻¹ • (M * hollowArrowhead v))⁻¹ = D⁻¹ • congruenceArrowheadNumer M γ v` where
`D = (γ - b) ^ 2 - a * c`. When `M` and `v` are entrywise nonnegative and `γ > b + √(a c) ≥ 0`,
every term of `Q_M(γ, v)` has nonnegative coefficient and nonnegative factors without requiring
`M^{1/2}` to be entrywise nonnegative. -/
def congruenceArrowheadNumer {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (γ : R) (v : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  let ω₀ : Fin (n + 1) → R := M *ᵥ basisZero R n
  let ωw : Fin (n + 1) → R := M *ᵥ tailVec v
  let a : R := M 0 0
  let b : R := tailVec v ⬝ᵥ ω₀
  let c : R := tailVec v ⬝ᵥ ωw
  let D : R := (γ - b) ^ 2 - a * c
  D • M + c • vecMulVec ω₀ ω₀ + (γ - b) • (vecMulVec ω₀ ωw + vecMulVec ωw ω₀) +
    a • vecMulVec ωw ωw

private lemma basisZero_dotProduct_mulVec {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (x : Fin (n + 1) → R) :
    basisZero R n ⬝ᵥ (M *ᵥ x) = (M *ᵥ x) 0 := by
  simp [basisZero]

private lemma dotProduct_tailVec_mulVec_basisZero {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hM : Mᵀ = M) (v : Fin n → R) :
    tailVec v ⬝ᵥ (M *ᵥ basisZero R n) = (M *ᵥ tailVec v) 0 := by
  simp only [dotProduct, mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hM0 : M i 0 = M 0 i := by
    have h0 := congrArg (fun N : Matrix (Fin (n + 1)) (Fin (n + 1)) R ↦ N i 0) hM
    simpa [transpose_apply] using h0.symm
  simp [basisZero, Pi.single_apply, hM0, mul_comm]

/-- Exact commutative-ring resolvent identity for symmetric `M`:
`(γ • 1 - M * hollowArrowhead v) * congruenceArrowheadNumer M γ v = (γ * D) • M`
where `D = (γ - b) ^ 2 - a * c`. -/
theorem sub_mul_hollowArrowhead_mul_congruenceNumer {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hM : Mᵀ = M) (γ : R) (v : Fin n → R) :
    let ω₀ : Fin (n + 1) → R := M *ᵥ basisZero R n
    let ωw : Fin (n + 1) → R := M *ᵥ tailVec v
    let a : R := M 0 0
    let b : R := tailVec v ⬝ᵥ ω₀
    let c : R := tailVec v ⬝ᵥ ωw
    let D : R := (γ - b) ^ 2 - a * c
    (γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) - M * hollowArrowhead v) *
        congruenceArrowheadNumer M γ v = (γ * D) • M := by
  intro ω₀ ωw a b c D
  have hMH : M * hollowArrowhead v =
      vecMulVec ω₀ (tailVec v) + vecMulVec ωw (basisZero R n) := by
    rw [hollowArrowhead_eq_vecMulVec, mul_add, mul_vecMulVec, mul_vecMulVec]
  have hvecM0 : basisZero R n ᵥ* M = ω₀ := by
    rw [← mulVec_transpose, hM]
  have hvecMw : tailVec v ᵥ* M = ωw := by
    rw [← mulVec_transpose, hM]
  have he0_0 : basisZero R n ⬝ᵥ ω₀ = a := by
    rw [basisZero_dotProduct_mulVec]
    simp [a, mulVec, basisZero]
  have he0_w : basisZero R n ⬝ᵥ ωw = b := by
    rw [basisZero_dotProduct_mulVec]
    exact (dotProduct_tailVec_mulVec_basisZero M hM v).symm
  have hw_0 : tailVec v ⬝ᵥ ω₀ = b := rfl
  have hw_w : tailVec v ⬝ᵥ ωw = c := rfl
  rw [hMH, congruenceArrowheadNumer]
  have h1 : vecMulVec ω₀ (tailVec v) * M = vecMulVec ω₀ ωw := by
    rw [vecMulVec_mul, hvecMw]
  have h2 : vecMulVec ωw (basisZero R n) * M = vecMulVec ωw ω₀ := by
    rw [vecMulVec_mul, hvecM0]
  rw [sub_mul, add_mul]
  simp only [mul_add, smul_add, mul_smul_comm, smul_mul_assoc, one_mul]
  rw [h1, h2]
  simp only [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  rw [hw_0, hw_w, he0_0, he0_w]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
  ring

/-- Congruence resolvent formula over a field: for invertible symmetric `S` (`Sᵀ = S`),
`M = S * S`, and nonzero `γ * D`,
`S * (1 - γ⁻¹ • (S * hollowArrowhead v * S))⁻¹ * S = D⁻¹ • congruenceArrowheadNumer M γ v`. -/
theorem congruence_resolvent_eq {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (hS_sym : Sᵀ = S) (hS_unit : IsUnit S)
    {γ : 𝕜} (v : Fin n → 𝕜)
    (hγ_ne : γ ≠ 0)
    (hD_ne : (γ - tailVec v ⬝ᵥ ((S * S) *ᵥ basisZero 𝕜 n)) ^ 2 -
      (S * S) 0 0 * (tailVec v ⬝ᵥ ((S * S) *ᵥ tailVec v)) ≠ 0) :
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := S * S
    let b : 𝕜 := tailVec v ⬝ᵥ (M *ᵥ basisZero 𝕜 n)
    let a : 𝕜 := M 0 0
    let c : 𝕜 := tailVec v ⬝ᵥ (M *ᵥ tailVec v)
    let D : 𝕜 := (γ - b) ^ 2 - a * c
    S * ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) -
        γ⁻¹ • (S * hollowArrowhead v * S))⁻¹ * S =
      D⁻¹ • congruenceArrowheadNumer M γ v := by
  intro M b a c D
  have hM_sym : Mᵀ = M := by simp [M, transpose_mul, hS_sym]
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hconj :
      S * (γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) - S * hollowArrowhead v * S) =
        (γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) - M * hollowArrowhead v) * S := by
    simp only [M, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_assoc]
  have hprod :
      (γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) - S * hollowArrowhead v * S) *
          (S⁻¹ * (D⁻¹ • congruenceArrowheadNumer M γ v) * S⁻¹) =
        γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) := by
    have hnum := sub_mul_hollowArrowhead_mul_congruenceNumer M hM_sym γ v
    calc
      (γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) - S * hollowArrowhead v * S) *
          (S⁻¹ * (D⁻¹ • congruenceArrowheadNumer M γ v) * S⁻¹)
        = (S⁻¹ * (S * (γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) -
            S * hollowArrowhead v * S))) *
            (S⁻¹ * (D⁻¹ • congruenceArrowheadNumer M γ v) * S⁻¹) := by
          rw [← mul_assoc S⁻¹ S, nonsing_inv_mul S hS_det, one_mul]
      _ = S⁻¹ * ((γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) - M * hollowArrowhead v) *
            (S * S⁻¹) * (D⁻¹ • congruenceArrowheadNumer M γ v)) * S⁻¹ := by
          rw [hconj]
          simp only [mul_assoc]
      _ = S⁻¹ * (D⁻¹ • ((γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) -
            M * hollowArrowhead v) * congruenceArrowheadNumer M γ v)) * S⁻¹ := by
          rw [mul_nonsing_inv S hS_det, mul_one, mul_smul_comm]
      _ = S⁻¹ * ((D⁻¹ * (γ * D)) • M) * S⁻¹ := by
          rw [hnum, smul_smul]
      _ = γ • (S⁻¹ * (S * S) * S⁻¹) := by
          have hcoef : D⁻¹ * (γ * D) = γ := by
            rw [mul_comm γ D, ← mul_assoc, inv_mul_cancel₀ hD_ne, one_mul]
          rw [hcoef]
          dsimp only [M]
          simp only [smul_mul_assoc, mul_smul_comm]
      _ = γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) := by
          rw [← mul_assoc S⁻¹ S, nonsing_inv_mul S hS_det, one_mul, mul_nonsing_inv S hS_det]
  have hinv_eq :
      ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) - γ⁻¹ • (S * hollowArrowhead v * S))⁻¹ =
        S⁻¹ * (D⁻¹ • congruenceArrowheadNumer M γ v) * S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [show (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) - γ⁻¹ • (S * hollowArrowhead v * S) =
      γ⁻¹ • (γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) - S * hollowArrowhead v * S) from by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hγ_ne, one_smul],
      smul_mul_assoc, hprod, smul_smul, inv_mul_cancel₀ hγ_ne, one_smul]
  rw [hinv_eq]
  simp only [mul_assoc]
  rw [nonsing_inv_mul S hS_det, mul_one, ← mul_assoc S S⁻¹, mul_nonsing_inv S hS_det, one_mul]

/-- If `M = S * S` is entrywise nonnegative with `S.PosDef`, `v` is entrywise nonnegative, and
`(γ • 1 - S * hollowArrowhead v * S).PosDef` with `γ > 0`, then the congruence resolvent
`S * (1 - γ⁻¹ • (S * hollowArrowhead v * S))⁻¹ * S` is both positive definite and entrywise
nonnegative (even when `S = M^{1/2}` has negative entries). -/
theorem posDef_and_nonneg_congruence_resolvent {n : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosDef)
    (hM_nn : ∀ i j : Fin (n + 1), 0 ≤ (S * S) i j)
    {v : Fin n → ℝ} (hv : ∀ k : Fin n, 0 ≤ v k)
    {γ : ℝ} (hγ : 0 < γ)
    (hP : (γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) -
      S * hollowArrowhead v * S).PosDef) :
    let Ω := S * ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) -
      γ⁻¹ • (S * hollowArrowhead v * S))⁻¹ * S
    Ω.PosDef ∧ ∀ i j : Fin (n + 1), 0 ≤ Ω i j := by
  intro Ω
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := S * S
  set ω₀ : Fin (n + 1) → ℝ := M *ᵥ basisZero ℝ n
  set ωw : Fin (n + 1) → ℝ := M *ᵥ tailVec v
  set a : ℝ := M 0 0
  set b : ℝ := tailVec v ⬝ᵥ ω₀
  set c : ℝ := tailVec v ⬝ᵥ ωw
  set D : ℝ := (γ - b) ^ 2 - a * c
  have hS_sym : Sᵀ = S := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hS.isHermitian
  have hM_sym : Mᵀ = M := by simp [M, transpose_mul, hS_sym]
  have hS_det : IsUnit S.det := hS.det_pos.ne.symm.isUnit
  have hS_inj : ∀ z : Fin (n + 1) → ℝ, S *ᵥ z = 0 → z = 0 := fun z h0 ↦ by
    have := congrArg (S⁻¹ *ᵥ ·) h0
    rw [mulVec_mulVec, nonsing_inv_mul S hS_det, one_mulVec, mulVec_zero] at this
    exact this
  have hM_pd : M.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [IsHermitian, conjTranspose_eq_transpose_of_trivial, hM_sym], fun x hx ↦ ?_⟩
    simp only [star_trivial]
    have hSx : S *ᵥ x ≠ 0 := fun h0 ↦ hx (hS_inj x h0)
    have heq : x ⬝ᵥ (M *ᵥ x) = (S *ᵥ x) ⬝ᵥ (S *ᵥ x) := by
      calc x ⬝ᵥ (M *ᵥ x)
        _ = x ⬝ᵥ (S *ᵥ (S *ᵥ x)) := by simp [M, mulVec_mulVec]
        _ = (x ᵥ* S) ⬝ᵥ (S *ᵥ x) := dotProduct_mulVec x S (S *ᵥ x)
        _ = (S *ᵥ x) ⬝ᵥ (S *ᵥ x) := by rw [← mulVec_transpose, hS_sym]
    rw [heq]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hSx
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg ((S *ᵥ x) j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have he0_ne : basisZero ℝ n ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 (0 : Fin (n + 1))
    rw [basisZero_zero, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have he0_0 : basisZero ℝ n ⬝ᵥ ω₀ = a := by
    rw [basisZero_dotProduct_mulVec]
    simp [a, mulVec, basisZero]
  have he0_w : basisZero ℝ n ⬝ᵥ ωw = b := by
    rw [basisZero_dotProduct_mulVec]
    exact (dotProduct_tailVec_mulVec_basisZero M hM_sym v).symm
  have hw_0 : tailVec v ⬝ᵥ ω₀ = b := rfl
  have hw_w : tailVec v ⬝ᵥ ωw = c := rfl
  have hw_nn : ∀ i : Fin (n + 1), 0 ≤ tailVec v i :=
    Fin.cases le_rfl hv
  have hω₀_nn : ∀ i : Fin (n + 1), 0 ≤ ω₀ i := fun i ↦ by
    change 0 ≤ ∑ j : Fin (n + 1), M i j * basisZero ℝ n j
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM_nn i j) ?_
    refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp
  have hωw_nn : ∀ i : Fin (n + 1), 0 ≤ ωw i := fun i ↦ by
    change 0 ≤ ∑ j : Fin (n + 1), M i j * tailVec v j
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM_nn i j) (hw_nn j)
  have ha_pos : 0 < a := he0_0 ▸ hM_pd.dotProduct_mulVec_pos he0_ne
  have hb_nn : 0 ≤ b := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (hω₀_nn i)
  have hc_nn : 0 ≤ c :=
    hM_pd.posSemidef.dotProduct_mulVec_nonneg (tailVec v)
  have hsym_dot : ∀ (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), Xᵀ = X →
      ∀ u w : Fin (n + 1) → ℝ, (X *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (X *ᵥ w) := fun X hX u w ↦ by
    rw [← hX, mulVec_transpose, dotProduct_mulVec, hX]
  have hP_pos : ∀ z : Fin (n + 1) → ℝ, z ≠ 0 →
      0 < γ * (z ⬝ᵥ (M *ᵥ z)) - (z ⬝ᵥ (M *ᵥ (hollowArrowhead v *ᵥ (M *ᵥ z)))) := by
    intro z hz
    have hSz_ne : S *ᵥ z ≠ 0 := fun h0 ↦ hz (hS_inj z h0)
    have hpos := hP.dotProduct_mulVec_pos hSz_ne
    have h1 : (S *ᵥ z) ⬝ᵥ ((γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) *ᵥ (S *ᵥ z)) =
        γ * (z ⬝ᵥ (M *ᵥ z)) := by
      simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hsym_dot S hS_sym z (S *ᵥ z), mulVec_mulVec]
    have h2 : (S *ᵥ z) ⬝ᵥ ((S * hollowArrowhead v * S) *ᵥ (S *ᵥ z)) =
        z ⬝ᵥ (M *ᵥ (hollowArrowhead v *ᵥ (M *ᵥ z))) := by
      have hR : (S * hollowArrowhead v * S) *ᵥ (S *ᵥ z) =
          S *ᵥ (hollowArrowhead v *ᵥ (M *ᵥ z)) := by
        simp only [M, ← mulVec_mulVec, mul_assoc]
      rw [hR, hsym_dot S hS_sym z (S *ᵥ (hollowArrowhead v *ᵥ (M *ᵥ z))), mulVec_mulVec]
    have hsub : (S *ᵥ z) ⬝ᵥ ((γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) -
        S * hollowArrowhead v * S) *ᵥ (S *ᵥ z)) =
        γ * (z ⬝ᵥ (M *ᵥ z)) - z ⬝ᵥ (M *ᵥ (hollowArrowhead v *ᵥ (M *ᵥ z))) := by
      rw [sub_mulVec, dotProduct_sub, h1, h2]
    simp only [star_trivial] at hpos
    rw [hsub] at hpos
    exact hpos
  have hgb_and_D : 0 < γ - b ∧ 0 < D := by
    by_cases hc0 : c = 0
    · have h0 := hP_pos (basisZero ℝ n) he0_ne
      have hzMz : basisZero ℝ n ⬝ᵥ (M *ᵥ basisZero ℝ n) = a := he0_0
      have hHM : hollowArrowhead v *ᵥ ω₀ = a • tailVec v + b • basisZero ℝ n := by
        rw [hollowArrowhead_eq_vecMulVec, add_mulVec, mulVec_vecMulVec_eq, mulVec_vecMulVec_eq,
          hw_0, he0_0]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hzMHMz : basisZero ℝ n ⬝ᵥ (M *ᵥ (hollowArrowhead v *ᵥ (M *ᵥ basisZero ℝ n))) =
          2 * a * b := by
        change basisZero ℝ n ⬝ᵥ (M *ᵥ (hollowArrowhead v *ᵥ ω₀)) = 2 * a * b
        rw [hHM, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
          dotProduct_smul, smul_eq_mul, smul_eq_mul, he0_w, he0_0]
        ring
      rw [hzMz, hzMHMz] at h0
      have hgb : 0 < γ - b := by nlinarith [ha_pos]
      exact ⟨hgb, by simp [D, hc0, hgb]⟩
    · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
      set s : ℝ := Real.sqrt (a * c)
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hs2 : s ^ 2 = a * c := Real.sq_sqrt (mul_nonneg ha_pos.le hc_nn)
      set z : Fin (n + 1) → ℝ := c • basisZero ℝ n + s • tailVec v
      have hz_ne : z ≠ 0 := fun h0 ↦ by
        have h00 := congrFun h0 0
        simp [z, hc_pos.ne'] at h00
      have hzMz : z ⬝ᵥ (M *ᵥ z) = 2 * a * c ^ 2 + 2 * c * s * b := by
        have h1 : M *ᵥ z = c • ω₀ + s • ωw := by simp [z, ω₀, ωw, mulVec_add, mulVec_smul]
        rw [h1]
        simp only [z, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, he0_0, he0_w, hw_0, hw_w]
        linear_combination c * hs2
      have hHM : hollowArrowhead v *ᵥ (M *ᵥ z) =
          (c * a + s * b) • tailVec v + (c * b + s * c) • basisZero ℝ n := by
        have h1 : M *ᵥ z = c • ω₀ + s • ωw := by simp [z, ω₀, ωw, mulVec_add, mulVec_smul]
        rw [h1, hollowArrowhead_eq_vecMulVec]
        simp only [add_mulVec, mulVec_add, mulVec_smul, mulVec_vecMulVec_eq,
          he0_0, he0_w, hw_0, hw_w]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hzMHMz : z ⬝ᵥ (M *ᵥ (hollowArrowhead v *ᵥ (M *ᵥ z))) =
          2 * (a * c + b * s) * (c * b + s * c) := by
        rw [hHM, mulVec_add, mulVec_smul, mulVec_smul]
        simp only [z, ω₀, ωw, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, he0_0, he0_w, hw_0, hw_w]
        ring
      have h0 := hP_pos z hz_ne
      rw [hzMz, hzMHMz] at h0
      have hfac : γ * (2 * a * c ^ 2 + 2 * c * s * b) -
          2 * (a * c + b * s) * (c * b + s * c) =
          2 * c * (a * c + b * s) * (γ - b - s) := by ring
      have hpos_prod : 0 < 2 * c * (a * c + b * s) * (γ - b - s) := by linarith
      have hac_pos : 0 < a * c + b * s := by positivity
      have hsub_pos : 0 < γ - b - s :=
        pos_of_mul_pos_right hpos_prod (by positivity)
      have hgb : 0 < γ - b := by linarith
      have hD_eq : D = (γ - b - s) * (γ - b + s) := by
        calc D = (γ - b) ^ 2 - a * c := rfl
        _ = (γ - b) ^ 2 - s ^ 2 := by rw [hs2]
        _ = (γ - b - s) * (γ - b + s) := by ring
      exact ⟨hgb, hD_eq ▸ mul_pos hsub_pos (by linarith)⟩
  obtain ⟨hgb_pos, hD_pos⟩ := hgb_and_D
  have hP_smul_pd : ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) -
      γ⁻¹ • (S * hollowArrowhead v * S)).PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · simp [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
        hollowArrowhead_transpose, hS_sym, mul_assoc]
    · simp only [star_trivial, sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have hpos := hP.dotProduct_mulVec_pos hx
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul] at hpos
      have heq : x ⬝ᵥ x - γ⁻¹ * (x ⬝ᵥ ((S * hollowArrowhead v * S) *ᵥ x)) =
          γ⁻¹ * (γ * (x ⬝ᵥ x) - x ⬝ᵥ ((S * hollowArrowhead v * S) *ᵥ x)) := by
        field_simp [hγ.ne']
      rw [heq]
      exact mul_pos (inv_pos.mpr hγ) hpos
  have hΩ_sym : Ωᵀ = Ω := by
    simp only [Ω, transpose_mul, Matrix.transpose_nonsing_inv, transpose_sub, transpose_one,
      transpose_smul, hollowArrowhead_transpose, hS_sym, mul_assoc]
  have hΩ_pd : Ω.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [IsHermitian, conjTranspose_eq_transpose_of_trivial, hΩ_sym], fun x hx ↦ ?_⟩
    simp only [star_trivial]
    have hSx : S *ᵥ x ≠ 0 := fun h0 ↦ hx (hS_inj x h0)
    have hpos := hP_smul_pd.inv.dotProduct_mulVec_pos hSx
    have heq : x ⬝ᵥ (Ω *ᵥ x) =
        (S *ᵥ x) ⬝ᵥ
          (((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) -
            γ⁻¹ • (S * hollowArrowhead v * S))⁻¹ *ᵥ (S *ᵥ x)) := by
      dsimp only [Ω]
      simp only [← mulVec_mulVec, mul_assoc]
      rw [← hsym_dot S hS_sym x]
    simp only [star_trivial] at hpos
    rw [heq]
    exact hpos
  refine ⟨hΩ_pd, ?_⟩
  have hres := congruence_resolvent_eq S hS_sym hS.isUnit v hγ.ne' hD_pos.ne'
  have hΩ_eq : Ω = D⁻¹ • congruenceArrowheadNumer M γ v := hres
  rw [hΩ_eq]
  intro i j
  simp only [congruenceArrowheadNumer, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply,
    smul_eq_mul]
  refine mul_nonneg (inv_nonneg.mpr hD_pos.le) ?_
  exact add_nonneg
    (add_nonneg
      (add_nonneg
        (mul_nonneg hD_pos.le (hM_nn i j))
        (mul_nonneg hc_nn (mul_nonneg (hω₀_nn i) (hω₀_nn j))))
      (mul_nonneg hgb_pos.le
        (add_nonneg (mul_nonneg (hω₀_nn i) (hωw_nn j)) (mul_nonneg (hωw_nn i) (hω₀_nn j)))))
    (mul_nonneg ha_pos.le (mul_nonneg (hωw_nn i) (hωw_nn j)))

end ArrowheadResolvent

end Matrix

end
