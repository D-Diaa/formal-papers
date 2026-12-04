/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.KacMurdockSzego
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Dist
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Tridiagonal Inverse and Rank-One Updates for Kac–Murdock–Szegő Matrices

This module develops the exact tridiagonal inversion theory, telescoping quadratic-form
positivity of the inverse numerator, and Sherman–Morrison rank-one all-ones update calculus
for the `n × n` Kac–Murdock–Szegő Toeplitz matrix `Matrix.kacMurdockSzego n r` under standard
Lean axioms (Kac, Murdock, and Szegő, *J. Rational Mech. Anal.* 2 (1953), 767–800; Trench,
*SIAM J. Appl. Math.* 12 (1964), 515–522):

- **Inverse numerator and border vector** (`Matrix.kacMurdockSzegoInvNum`,
  `Matrix.kacMurdockSzegoBorderVec`): the symmetric tridiagonal inverse numerator `X_r` with
  diagonal `1` at the boundary indices `0, n - 1` and `1 + r ^ 2` in the interior and
  sub/superdiagonal `-r`, together with the border vector `b_r` having entries `1` at the
  boundary and `1 - r` in the interior.
- **Product and inverse identities** (`Matrix.kacMurdockSzego_mul_invNum`,
  `Matrix.kacMurdockSzegoInvNum_mul`, `Matrix.isUnit_kacMurdockSzego`,
  `Matrix.isUnit_kacMurdockSzego_iff`, `Matrix.kacMurdockSzego_inv`,
  `Matrix.kacMurdockSzego_inv_isSymm`): for `2 ≤ n`,
  `K_n(r) * X_r = X_r * K_n(r) = (1 - r ^ 2) • 1`, yielding invertibility iff
  `n ≤ 1 ∨ r ^ 2 ≠ 1` over a field and `(K_n(r))⁻¹ = (1 - r ^ 2)⁻¹ • X_r` for `2 ≤ n`
  and `r ^ 2 ≠ 1`.
- **Telescoping quadratic form and positive definiteness**
  (`Matrix.dotProduct_kacMurdockSzegoInvNum_mulVec`, `Matrix.kacMurdockSzegoInvNum_posDef`):
  exact telescoping factorization of `v ⬝ᵥ (X_r *ᵥ v)` and positive definiteness of `X_r` for
  `2 ≤ n` and `|r| < 1` over `ℝ`.
- **Rank-one all-ones Sherman–Morrison formulas** (`Matrix.kacMurdockSzegoInvNum_mulVec_const`,
  `Matrix.kacMurdockSzego_inv_mulVec_const`,
  `Matrix.dotProduct_const_kacMurdockSzego_inv_mulVec_const`,
  `Matrix.kacMurdockSzego_inv_mul_allOnes_mul_inv`,
  `Matrix.kacMurdockSzego_add_smul_allOnes_isUnit`,
  `Matrix.kacMurdockSzego_add_smul_allOnes_inv`,
  `Matrix.kacMurdockSzego_add_smul_allOnes_posDef`): closed-form action on the all-ones
  vector, quadratic form `(2 * r + (1 - r) * n) / (1 + r)`, explicit inverse of
  `K_n(r) + c • (1 ⊗ 1)` via `Matrix.sherman_morrison_inv_add_smul_vecMulVec`, and positive
  definiteness for `0 ≤ c`.
- **Witnesses and sharpness** (`Matrix.kacMurdockSzego_finThree_posDef_witness`,
  `Matrix.kacMurdockSzego_singular_at_one_sharpness`,
  `Matrix.kacMurdockSzego_finOne_invNum_sharpness`): concrete `3 × 3` real positive-definite
  inverse check plus `Fin 2` (`r = 1`) singularity and `Fin 1` scaled-inverse counterexamples.

## Main declarations

* `Matrix.kacMurdockSzegoInvNum`, `Matrix.kacMurdockSzegoInvNum_def`,
  `Matrix.kacMurdockSzegoInvNum_apply`, `Matrix.kacMurdockSzegoInvNum_apply_diag_boundary`,
  `Matrix.kacMurdockSzegoInvNum_apply_diag_interior`,
  `Matrix.kacMurdockSzegoInvNum_apply_off_one`, `Matrix.kacMurdockSzegoInvNum_apply_far`,
  `Matrix.kacMurdockSzegoInvNum_transpose`, `Matrix.kacMurdockSzegoInvNum_isSymm`
* `Matrix.kacMurdockSzegoBorderVec`, `Matrix.kacMurdockSzegoBorderVec_def`,
  `Matrix.kacMurdockSzegoBorderVec_apply`, `Matrix.sum_kacMurdockSzegoBorderVec`
* `Matrix.kacMurdockSzego_mul_invNum`, `Matrix.kacMurdockSzegoInvNum_mul`,
  `Matrix.isUnit_kacMurdockSzego`, `Matrix.isUnit_kacMurdockSzego_iff`,
  `Matrix.kacMurdockSzego_inv`, `Matrix.kacMurdockSzego_inv_isSymm`
* `Matrix.dotProduct_kacMurdockSzegoInvNum_mulVec`,
  `Matrix.kacMurdockSzegoInvNum_posDef`
* `Matrix.kacMurdockSzegoInvNum_mulVec_const`, `Matrix.kacMurdockSzego_inv_mulVec_const`,
  `Matrix.dotProduct_const_kacMurdockSzego_inv_mulVec_const`,
  `Matrix.kacMurdockSzego_inv_mul_allOnes_mul_inv`,
  `Matrix.kacMurdockSzego_add_smul_allOnes_isUnit`,
  `Matrix.kacMurdockSzego_add_smul_allOnes_inv`,
  `Matrix.kacMurdockSzego_add_smul_allOnes_posDef`
* `Matrix.kacMurdockSzego_finThree_posDef_witness`,
  `Matrix.kacMurdockSzego_singular_at_one_sharpness`,
  `Matrix.kacMurdockSzego_finOne_invNum_sharpness`
-/

public section

namespace Matrix

open scoped BigOperators Matrix

/-! ### 1. Inverse Numerator and Border Vector Definitions -/

section Definitions

private lemma kacMurdockSzego_apply_dist (n : ℕ) {R : Type*} [Monoid R] (r : R)
    (i j : Fin n) :
    kacMurdockSzego n r i j = r ^ Nat.dist i.1 j.1 := by
  rw [kacMurdockSzego_apply]
  congr 1
  rcases le_total i.1 j.1 with h | h
  · rw [Nat.dist_eq_sub_of_le h]; omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h]; omega

private lemma kacMurdockSzego_eq_one_of_le_one {n : ℕ} {R : Type*} [MonoidWithZero R]
    (hn : n ≤ 1) (r : R) [DecidableEq (Fin n)] :
    kacMurdockSzego n r = 1 := by
  ext i j
  have hij : i = j := Fin.ext (by omega)
  subst hij
  simp

/-- The tridiagonal inverse numerator matrix `X_r` of `Matrix.kacMurdockSzego n r`, having
diagonal entries `1` at the boundary indices `0` and `n - 1` and `1 + r ^ 2` in the interior,
first off-diagonal entries `-r`, and `0` elsewhere. -/
def kacMurdockSzegoInvNum (n : ℕ) {R : Type*} [Ring R] (r : R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i = j then (if i.1 = 0 ∨ i.1 + 1 = n then 1 else 1 + r ^ 2)
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -r
    else 0

/-- Definitional expansion of `Matrix.kacMurdockSzegoInvNum`. -/
theorem kacMurdockSzegoInvNum_def (n : ℕ) {R : Type*} [Ring R] (r : R) :
    kacMurdockSzegoInvNum n r = Matrix.of fun (i j : Fin n) ↦
      if i = j then (if i.1 = 0 ∨ i.1 + 1 = n then 1 else 1 + r ^ 2)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -r
      else 0 := by
  unfold kacMurdockSzegoInvNum
  rfl

/-- Entrywise evaluation of `Matrix.kacMurdockSzegoInvNum`. -/
@[simp, grind =]
theorem kacMurdockSzegoInvNum_apply (n : ℕ) {R : Type*} [Ring R] (r : R) (i j : Fin n) :
    kacMurdockSzegoInvNum n r i j =
      if i = j then (if i.1 = 0 ∨ i.1 + 1 = n then 1 else 1 + r ^ 2)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -r
      else 0 := by
  unfold kacMurdockSzegoInvNum
  rfl

/-- Boundary diagonal entry (`i.1 = 0 ∨ i.1 + 1 = n`) of `Matrix.kacMurdockSzegoInvNum`
is `1`. -/
theorem kacMurdockSzegoInvNum_apply_diag_boundary {n : ℕ} {R : Type*} [Ring R] (r : R)
    {i : Fin n} (hi : i.1 = 0 ∨ i.1 + 1 = n) :
    kacMurdockSzegoInvNum n r i i = 1 := by
  simp [hi]

/-- Interior diagonal entry (`0 < i.1` and `i.1 + 1 < n`) of `Matrix.kacMurdockSzegoInvNum`
is `1 + r ^ 2`. -/
theorem kacMurdockSzegoInvNum_apply_diag_interior {n : ℕ} {R : Type*} [Ring R] (r : R)
    {i : Fin n} (hi0 : 0 < i.1) (hin : i.1 + 1 < n) :
    kacMurdockSzegoInvNum n r i i = 1 + r ^ 2 := by
  have hnot : ¬ (i.1 = 0 ∨ i.1 + 1 = n) := by omega
  simp [hnot]

/-- Subdiagonal and superdiagonal entries (`i.1 + 1 = j.1 ∨ j.1 + 1 = i.1`) of
`Matrix.kacMurdockSzegoInvNum` equal `-r`. -/
theorem kacMurdockSzegoInvNum_apply_off_one {n : ℕ} {R : Type*} [Ring R] (r : R)
    {i j : Fin n} (h : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    kacMurdockSzegoInvNum n r i j = -r := by
  have hne : i ≠ j := fun heq ↦ by subst heq; omega
  simp [hne, h]

/-- Far off-diagonal entries (`1 < Nat.dist i.1 j.1`) of `Matrix.kacMurdockSzegoInvNum`
equal `0`. -/
theorem kacMurdockSzegoInvNum_apply_far {n : ℕ} {R : Type*} [Ring R] (r : R)
    {i j : Fin n} (h : 1 < Nat.dist i.1 j.1) :
    kacMurdockSzegoInvNum n r i j = 0 := by
  have hne : i ≠ j := fun heq ↦ by subst heq; simp [Nat.dist_self] at h
  have hnot : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
    rw [Nat.dist] at h
    omega
  simp [hne, hnot]

/-- `Matrix.kacMurdockSzegoInvNum` equals its own transpose. -/
@[simp]
theorem kacMurdockSzegoInvNum_transpose (n : ℕ) {R : Type*} [Ring R] (r : R) :
    (kacMurdockSzegoInvNum n r)ᵀ = kacMurdockSzegoInvNum n r := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [transpose_apply, kacMurdockSzegoInvNum_apply, hij, hji, ↓reduceIte, or_comm]

/-- `Matrix.kacMurdockSzegoInvNum` is symmetric. -/
theorem kacMurdockSzegoInvNum_isSymm (n : ℕ) {R : Type*} [Ring R] (r : R) :
    (kacMurdockSzegoInvNum n r).IsSymm :=
  kacMurdockSzegoInvNum_transpose n r

/-- The border vector `b_r : Fin n → R` with entries `1` at `i.1 = 0 ∨ i.1 + 1 = n` and
`1 - r` at interior indices. -/
def kacMurdockSzegoBorderVec (n : ℕ) {R : Type*} [Ring R] (r : R) : Fin n → R :=
  fun i ↦ if i.1 = 0 ∨ i.1 + 1 = n then 1 else 1 - r

/-- Definitional expansion of `Matrix.kacMurdockSzegoBorderVec`. -/
theorem kacMurdockSzegoBorderVec_def (n : ℕ) {R : Type*} [Ring R] (r : R) :
    kacMurdockSzegoBorderVec n r =
      fun (i : Fin n) ↦ if i.1 = 0 ∨ i.1 + 1 = n then 1 else 1 - r := by
  unfold kacMurdockSzegoBorderVec
  rfl

/-- Entrywise evaluation of `Matrix.kacMurdockSzegoBorderVec`. -/
@[simp, grind =]
theorem kacMurdockSzegoBorderVec_apply (n : ℕ) {R : Type*} [Ring R] (r : R) (i : Fin n) :
    kacMurdockSzegoBorderVec n r i = if i.1 = 0 ∨ i.1 + 1 = n then 1 else 1 - r := by
  unfold kacMurdockSzegoBorderVec
  rfl

/-- Sum of entries of `Matrix.kacMurdockSzegoBorderVec` for `2 ≤ n`. -/
theorem sum_kacMurdockSzegoBorderVec {n : ℕ} {R : Type*} [Ring R] (hn : 2 ≤ n) (r : R) :
    ∑ i : Fin n, kacMurdockSzegoBorderVec n r i = 2 * r + (1 - r) * (n : R) := by
  let z₀ : Fin n := ⟨0, by omega⟩
  let z₁ : Fin n := ⟨n - 1, by omega⟩
  have hz : z₀ ≠ z₁ := Fin.ne_of_val_ne (by simp [z₀, z₁]; omega)
  have hdecomp : ∀ i : Fin n, kacMurdockSzegoBorderVec n r i =
      (1 - r) + (if i = z₀ then r else 0) + (if i = z₁ then r else 0) := by
    intro i
    by_cases h0 : i = z₀
    · subst h0
      have hne1 : z₀ ≠ z₁ := hz
      have h0val : z₀.1 = 0 := rfl
      simp [hne1, h0val, sub_add_cancel]
    · by_cases h1 : i = z₁
      · subst h1
        have h1val : z₁.1 + 1 = n := by simp [z₁]; omega
        simp [h0, h1val, sub_add_cancel]
      · have hnot : ¬ (i.1 = 0 ∨ i.1 + 1 = n) := by
          intro h
          rcases h with h | h
          · exact h0 (Fin.ext h)
          · exact h1 (Fin.ext (by simp [z₁]; omega))
        simp [h0, h1, hnot]
  simp only [hdecomp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcomm : (n : R) * (1 - r) = (1 - r) * (n : R) := Nat.cast_commute n (1 - r)
  rw [hcomm]
  abel_nf
  rw [two_mul]
  abel

end Definitions

/-! ### 2. Product Identities, Invertibility, and Explicit Inverse -/

section Inverse

private lemma commute_kacMurdockSzego_invNum {n : ℕ} {R : Type*} [Ring R] (r : R)
    (a b c d : Fin n) :
    Commute (kacMurdockSzego n r a b) (kacMurdockSzegoInvNum n r c d) := by
  simp only [kacMurdockSzego_apply, kacMurdockSzegoInvNum_apply]
  split_ifs
  · exact Commute.one_right _
  · exact (Commute.one_right _).add_right ((Commute.pow_self r _).pow_right 2)
  · exact (Commute.pow_self r _).neg_right
  · exact Commute.zero_right _

private lemma sum_kacMurdockSzego_mul_invNum_entry {n : ℕ} {R : Type*} [Ring R]
    (hn : 2 ≤ n) (r : R) (i j : Fin n) :
    (kacMurdockSzego n r * kacMurdockSzegoInvNum n r) i j =
      if i = j then 1 - r ^ 2 else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj0 : j.1 = 0
  · let k₀ : Fin n := ⟨0, by omega⟩
    let k₁ : Fin n := ⟨1, by omega⟩
    have hk0 : k₀ = j := Fin.ext hj0.symm
    have hne : k₀ ≠ k₁ := Fin.ne_of_val_ne (by simp [k₀, k₁])
    have hzero : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        k ∉ ({k₀, k₁} : Finset (Fin n)) →
        kacMurdockSzego n r i k * kacMurdockSzegoInvNum n r k j = 0 := by
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk0' : k.1 ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
      have hk1' : k.1 ≠ 1 := fun h ↦ hk.2 (Fin.ext h)
      have hdist : 1 < Nat.dist k.1 j.1 := by
        rw [Nat.dist]
        omega
      rw [kacMurdockSzegoInvNum_apply_far r hdist, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ {k₀, k₁}) hzero, Finset.sum_pair hne]
    rw [hk0, kacMurdockSzegoInvNum_apply_diag_boundary r (Or.inl hj0)]
    rw [kacMurdockSzegoInvNum_apply_off_one r (Or.inr (by simp [k₁, hj0]))]
    simp only [kacMurdockSzego_apply_dist, mul_one, mul_neg]
    by_cases hij : i = j
    · subst hij
      have hd1 : Nat.dist i.1 k₁.1 = 1 := by rw [Nat.dist]; simp [k₁, hj0]
      simp [Nat.dist_self, hd1, pow_two, sub_eq_add_neg]
    · have hi1 : 1 ≤ i.1 := by
        have : i.1 ≠ 0 := fun h ↦ hij (Fin.ext (by omega))
        omega
      have hd0 : Nat.dist i.1 j.1 = i.1 := by rw [hj0, Nat.dist_zero_right]
      have hd1 : Nat.dist i.1 k₁.1 = i.1 - 1 := by
        rw [Nat.dist]
        simp only [k₁]
        omega
      rw [hd0, hd1, ← pow_succ r (i.1 - 1), Nat.sub_add_cancel hi1, add_neg_cancel,
        ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)]
  · by_cases hjn : j.1 + 1 = n
    · let k₀ : Fin n := ⟨n - 2, by omega⟩
      let k₁ : Fin n := ⟨n - 1, by omega⟩
      have hk1 : k₁ = j := Fin.ext (by simp [k₁]; omega)
      have hne : k₀ ≠ k₁ := Fin.ne_of_val_ne (by simp [k₀, k₁]; omega)
      have hzero : ∀ k ∈ (Finset.univ : Finset (Fin n)),
          k ∉ ({k₀, k₁} : Finset (Fin n)) →
          kacMurdockSzego n r i k * kacMurdockSzegoInvNum n r k j = 0 := by
        intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hk0' : k.1 ≠ n - 2 := fun h ↦ hk.1 (Fin.ext h)
        have hk1' : k.1 ≠ n - 1 := fun h ↦ hk.2 (Fin.ext h)
        have hdist : 1 < Nat.dist k.1 j.1 := by
          rw [Nat.dist]
          omega
        rw [kacMurdockSzegoInvNum_apply_far r hdist, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ {k₀, k₁}) hzero, Finset.sum_pair hne]
      rw [hk1, kacMurdockSzegoInvNum_apply_diag_boundary r (Or.inr hjn)]
      rw [kacMurdockSzegoInvNum_apply_off_one r (Or.inl (by simp [k₀]; omega))]
      simp only [kacMurdockSzego_apply_dist, mul_one, mul_neg]
      by_cases hij : i = j
      · subst hij
        have hd0 : Nat.dist i.1 k₀.1 = 1 := by
          rw [Nat.dist]
          simp only [k₀]
          omega
        rw [hd0, Nat.dist_self, pow_zero, pow_one, ← sq, neg_add_eq_sub]
        simp only [↓reduceIte]
      · have hin : i.1 ≤ n - 2 := by
          have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
          omega
        have hd0 : Nat.dist i.1 k₀.1 = (n - 2) - i.1 := by
          rw [Nat.dist]
          simp only [k₀]
          omega
        have hd1 : Nat.dist i.1 j.1 = ((n - 2) - i.1) + 1 := by
          rw [Nat.dist]
          omega
        rw [hd0, hd1, ← pow_succ r ((n - 2) - i.1), neg_add_cancel,
          ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)]
    · have hj0' : 0 < j.1 := Nat.pos_of_ne_zero hj0
      have hjn' : j.1 + 1 < n := lt_of_le_of_ne j.2 hjn
      let km : Fin n := ⟨j.1 - 1, by omega⟩
      let kp : Fin n := ⟨j.1 + 1, hjn'⟩
      have hmk : km ≠ j := Fin.ne_of_val_ne (by simp [km]; omega)
      have hmp : km ≠ kp := Fin.ne_of_val_ne (by dsimp [km, kp]; omega)
      have hkp : j ≠ kp := Fin.ne_of_val_ne (by simp [kp])
      have hzero : ∀ k ∈ (Finset.univ : Finset (Fin n)),
          k ∉ ({km, j, kp} : Finset (Fin n)) →
          kacMurdockSzego n r i k * kacMurdockSzegoInvNum n r k j = 0 := by
        intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hkm' : k.1 ≠ j.1 - 1 := fun h ↦ hk.1 (Fin.ext h)
        have hkj' : k.1 ≠ j.1 := fun h ↦ hk.2.1 (Fin.ext h)
        have hkp' : k.1 ≠ j.1 + 1 := fun h ↦ hk.2.2 (Fin.ext h)
        have hdist : 1 < Nat.dist k.1 j.1 := by
          rw [Nat.dist]
          omega
        rw [kacMurdockSzegoInvNum_apply_far r hdist, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ {km, j, kp}) hzero]
      rw [Finset.sum_insert (by simp [hmk, hmp]), Finset.sum_pair hkp]
      rw [kacMurdockSzegoInvNum_apply_off_one r (Or.inl (by simp [km]; omega))]
      rw [kacMurdockSzegoInvNum_apply_diag_interior r hj0' hjn']
      rw [kacMurdockSzegoInvNum_apply_off_one r (Or.inr (by simp [kp]))]
      simp only [kacMurdockSzego_apply_dist, mul_neg]
      by_cases hij : i = j
      · subst hij
        have hdm : Nat.dist i.1 km.1 = 1 := by
          rw [Nat.dist]
          simp only [km]
          omega
        have hdp : Nat.dist i.1 kp.1 = 1 := by
          rw [Nat.dist]
          simp only [kp]
          omega
        rw [hdm, hdp, Nat.dist_self, pow_zero, pow_one, one_mul, ← sq]
        simp only [↓reduceIte]
        abel
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · set d : ℕ := (j.1 - 1) - i.1
          have hdm : Nat.dist i.1 km.1 = d := by
            rw [Nat.dist]
            simp only [km, d]
            omega
          have hdj : Nat.dist i.1 j.1 = d + 1 := by
            rw [Nat.dist]
            omega
          have hdp : Nat.dist i.1 kp.1 = d + 2 := by
            rw [Nat.dist]
            simp only [kp]
            omega
          rw [hdm, hdj, hdp, ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), mul_add, mul_one,
            ← pow_add r (d + 1) 2, ← pow_succ r d, ← pow_succ r (d + 2)]
          have : d + 1 + 2 = d + 2 + 1 := by omega
          rw [this]
          abel
        · set d : ℕ := i.1 - (j.1 + 1)
          have hdp : Nat.dist i.1 kp.1 = d := by
            rw [Nat.dist]
            simp only [kp, d]
            omega
          have hdj : Nat.dist i.1 j.1 = d + 1 := by
            rw [Nat.dist]
            omega
          have hdm : Nat.dist i.1 km.1 = d + 2 := by
            rw [Nat.dist]
            simp only [km]
            omega
          rw [hdm, hdj, hdp, ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), mul_add, mul_one,
            ← pow_add r (d + 1) 2, ← pow_succ r (d + 2), ← pow_succ r d]
          have : d + 1 + 2 = d + 2 + 1 := by omega
          rw [this]
          abel

/-- **Right product identity**: for `2 ≤ n` over any ring `R`,
`kacMurdockSzego n r * kacMurdockSzegoInvNum n r = (1 - r ^ 2) • 1`. -/
theorem kacMurdockSzego_mul_invNum {n : ℕ} {R : Type*} [Ring R] (hn : 2 ≤ n) (r : R) :
    kacMurdockSzego n r * kacMurdockSzegoInvNum n r =
      (1 - r ^ 2) • (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j
  rw [sum_kacMurdockSzego_mul_invNum_entry hn r i j, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  split_ifs <;> simp

/-- **Left product identity**: for `2 ≤ n` over any ring `R`,
`kacMurdockSzegoInvNum n r * kacMurdockSzego n r = (1 - r ^ 2) • 1`. -/
theorem kacMurdockSzegoInvNum_mul {n : ℕ} {R : Type*} [Ring R] (hn : 2 ≤ n) (r : R) :
    kacMurdockSzegoInvNum n r * kacMurdockSzego n r =
      (1 - r ^ 2) • (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j
  have hcomm : (kacMurdockSzegoInvNum n r * kacMurdockSzego n r) i j =
      (kacMurdockSzego n r * kacMurdockSzegoInvNum n r) j i := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : kacMurdockSzegoInvNum n r i k = kacMurdockSzegoInvNum n r k i := by
      rw [← transpose_apply (kacMurdockSzegoInvNum n r) k i, kacMurdockSzegoInvNum_transpose]
    have hk2 : kacMurdockSzego n r k j = kacMurdockSzego n r j k := by
      simp only [kacMurdockSzego_apply]
      rw [← Int.natAbs_neg, neg_sub]
    rw [hk1, hk2]
    exact (commute_kacMurdockSzego_invNum r j k k i).symm.eq
  rw [hcomm, kacMurdockSzego_mul_invNum hn r]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, eq_comm]

/-- Over a field `K`, `kacMurdockSzego n r` is a unit whenever `n ≤ 1 ∨ r ^ 2 ≠ 1`. -/
theorem isUnit_kacMurdockSzego {n : ℕ} {K : Type*} [Field K] {r : K}
    (h : n ≤ 1 ∨ r ^ 2 ≠ 1) :
    IsUnit (kacMurdockSzego n r) := by
  rcases h with hn | hr
  · rw [kacMurdockSzego_eq_one_of_le_one hn r]
    exact isUnit_one
  · by_cases hn : n ≤ 1
    · rw [kacMurdockSzego_eq_one_of_le_one hn r]
      exact isUnit_one
    · have hn2 : 2 ≤ n := by omega
      have hne : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hr.symm
      refine ⟨⟨kacMurdockSzego n r, (1 - r ^ 2)⁻¹ • kacMurdockSzegoInvNum n r, ?_, ?_⟩, rfl⟩
      · rw [Matrix.mul_smul, kacMurdockSzego_mul_invNum hn2 r, smul_smul, inv_mul_cancel₀ hne,
          one_smul]
      · rw [Matrix.smul_mul, kacMurdockSzegoInvNum_mul hn2 r, smul_smul, inv_mul_cancel₀ hne,
          one_smul]

/-- Over a field `K`, `kacMurdockSzego n r` is invertible if and only if
`n ≤ 1 ∨ r ^ 2 ≠ 1`. -/
theorem isUnit_kacMurdockSzego_iff {n : ℕ} {K : Type*} [Field K] (r : K) :
    IsUnit (kacMurdockSzego n r) ↔ n ≤ 1 ∨ r ^ 2 ≠ 1 := by
  constructor
  · intro hu
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hn1, hr2⟩
    have hn2 : 2 ≤ n := by omega
    have hmul : kacMurdockSzego n r * kacMurdockSzegoInvNum n r = 0 := by
      rw [kacMurdockSzego_mul_invNum hn2 r, hr2, sub_self, zero_smul]
    rcases hu with ⟨u, hu⟩
    have hX0 : kacMurdockSzegoInvNum n r = 0 := by
      calc kacMurdockSzegoInvNum n r
          = u.inv * (u.val * kacMurdockSzegoInvNum n r) := by
            rw [← Matrix.mul_assoc, u.inv_val, Matrix.one_mul]
        _ = u.inv * 0 := by rw [hu, hmul]
        _ = 0 := Matrix.mul_zero _
    have h00 := congrFun₂ hX0 ⟨0, by omega⟩ ⟨0, by omega⟩
    rw [kacMurdockSzegoInvNum_apply_diag_boundary r (Or.inl rfl)] at h00
    simp only [Matrix.zero_apply] at h00
    exact one_ne_zero h00
  · exact isUnit_kacMurdockSzego

/-- **Explicit closed-form inverse** of `Matrix.kacMurdockSzego`: for `2 ≤ n` and `r ^ 2 ≠ 1`
over a field `K`, `(kacMurdockSzego n r)⁻¹ = (1 - r ^ 2)⁻¹ • kacMurdockSzegoInvNum n r`. -/
theorem kacMurdockSzego_inv {n : ℕ} {K : Type*} [Field K] (hn : 2 ≤ n) {r : K}
    (hr : r ^ 2 ≠ 1) :
    (kacMurdockSzego n r)⁻¹ = (1 - r ^ 2)⁻¹ • kacMurdockSzegoInvNum n r := by
  apply Matrix.inv_eq_right_inv
  have hne : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hr.symm
  rw [Matrix.mul_smul, kacMurdockSzego_mul_invNum hn r, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- The inverse `(kacMurdockSzego n r)⁻¹` is symmetric for every `n` and `r`. -/
theorem kacMurdockSzego_inv_isSymm (n : ℕ) {K : Type*} [CommRing K] (r : K) :
    ((kacMurdockSzego n r)⁻¹).IsSymm := by
  rw [IsSymm, Matrix.transpose_nonsing_inv, (isSymm_kacMurdockSzego n r).eq]

end Inverse

/-! ### 3. Telescoping Quadratic Form and Positive Definiteness -/

section PosDef

private def diffVec {n : ℕ} {R : Type*} [Ring R] (r : R) (j : Fin (n - 1)) : Fin n → R :=
  fun i ↦ if i.1 = j.1 then 1 else if i.1 = j.1 + 1 then -r else 0

private def lastVec (n : ℕ) {R : Type*} [Ring R] : Fin n → R :=
  fun i ↦ if i.1 + 1 = n then 1 else 0

private lemma kacMurdockSzegoInvNum_eq_sum_vecMulVec {n : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) (r : R) :
    kacMurdockSzegoInvNum n r =
      ∑ j : Fin (n - 1), vecMulVec (diffVec r j) (diffVec r j) +
        (1 - r ^ 2) • vecMulVec (lastVec n (R := R)) (lastVec n (R := R)) := by
  ext a b
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply]
  by_cases hab : a = b
  · subst hab
    have hlast : lastVec n (R := R) a * lastVec n (R := R) a =
        if a.1 + 1 = n then 1 else 0 := by
      simp only [lastVec]; split_ifs <;> simp
    rw [hlast]
    by_cases ha0 : a.1 = 0
    · let j₀ : Fin (n - 1) := ⟨0, by omega⟩
      have h1n : (1 : ℕ) ≠ n := by omega
      have hzero : ∀ j ∈ (Finset.univ : Finset (Fin (n - 1))), j ≠ j₀ →
          diffVec r j a * diffVec r j a = 0 := by
        intro j _ hj
        have hj' : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        have h0j : (0 : ℕ) ≠ j.1 := hj'.symm
        simp [diffVec, ha0, h0j]
      rw [Finset.sum_eq_single j₀ (fun j hj hne ↦ hzero j hj hne) (by simp)]
      rw [kacMurdockSzegoInvNum_apply_diag_boundary r (Or.inl ha0)]
      simp [diffVec, j₀, ha0, h1n]
    · by_cases han : a.1 + 1 = n
      · let j₁ : Fin (n - 1) := ⟨n - 2, by omega⟩
        have hzero : ∀ j ∈ (Finset.univ : Finset (Fin (n - 1))), j ≠ j₁ →
            diffVec r j a * diffVec r j a = 0 := by
          intro j _ hj
          have hj' : j.1 ≠ n - 2 := fun h ↦ hj (Fin.ext h)
          have h1 : a.1 ≠ j.1 := by omega
          have h2 : a.1 ≠ j.1 + 1 := by omega
          simp [diffVec, h1, h2]
        rw [Finset.sum_eq_single j₁ (fun j hj hne ↦ hzero j hj hne) (by simp)]
        rw [kacMurdockSzegoInvNum_apply_diag_boundary r (Or.inr han)]
        have h2 : a.1 = j₁.1 + 1 := by simp [j₁]; omega
        have hjn : j₁.1 + 1 + 1 = n := by simp [j₁]; omega
        simp [diffVec, h2, hjn]
        ring
      · have ha0' : 0 < a.1 := Nat.pos_of_ne_zero ha0
        have han' : a.1 + 1 < n := lt_of_le_of_ne a.2 han
        let jm : Fin (n - 1) := ⟨a.1 - 1, by omega⟩
        let ja : Fin (n - 1) := ⟨a.1, by omega⟩
        have hne : jm ≠ ja := Fin.ne_of_val_ne (by simp [jm, ja]; omega)
        have hzero : ∀ j ∈ (Finset.univ : Finset (Fin (n - 1))),
            j ∉ ({jm, ja} : Finset (Fin (n - 1))) →
            diffVec r j a * diffVec r j a = 0 := by
          intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have h1 : a.1 ≠ j.1 := fun h ↦ hj.2 (Fin.ext h.symm)
          have h2 : a.1 ≠ j.1 + 1 := fun h ↦ hj.1 (Fin.ext (by simp [jm]; omega))
          simp [diffVec, h1, h2]
        rw [← Finset.sum_subset (Finset.subset_univ {jm, ja}) hzero, Finset.sum_pair hne]
        rw [kacMurdockSzegoInvNum_apply_diag_interior r ha0' han']
        have hm2 : a.1 = jm.1 + 1 := by simp [jm]; omega
        have hdm : diffVec r jm a = -r := by simp [diffVec, hm2]
        have hda : diffVec r ja a = 1 := by simp [diffVec, ja]
        rw [hdm, hda, ite_eq_right_iff.mpr (fun h ↦ (han h).elim)]
        ring
  · have hlast : lastVec n (R := R) a * lastVec n (R := R) b = 0 := by
      simp only [lastVec]
      split_ifs with ha hb
      · exact False.elim (hab (Fin.ext (by omega)))
      · simp
      · simp
      · simp
    rw [hlast, mul_zero, add_zero]
    by_cases hstep : a.1 + 1 = b.1
    · let ja : Fin (n - 1) := ⟨a.1, by omega⟩
      have hzero : ∀ j ∈ (Finset.univ : Finset (Fin (n - 1))), j ≠ ja →
          diffVec r j a * diffVec r j b = 0 := by
        intro j _ hj
        have hj' : j.1 ≠ a.1 := fun h ↦ hj (Fin.ext h)
        by_cases ha_next : a.1 = j.1 + 1
        · have hb1 : b.1 ≠ j.1 := by omega
          have hb2 : b.1 ≠ j.1 + 1 := by omega
          simp [diffVec, hb1, hb2]
        · simp [diffVec, hj'.symm, ha_next]
      rw [Finset.sum_eq_single ja (fun j hj hne ↦ hzero j hj hne) (by simp)]
      rw [kacMurdockSzegoInvNum_apply_off_one r (Or.inl hstep)]
      have hb2 : b.1 = ja.1 + 1 := hstep.symm
      simp [diffVec, ja, hb2]
    · by_cases hstep' : b.1 + 1 = a.1
      · let jb : Fin (n - 1) := ⟨b.1, by omega⟩
        have hzero : ∀ j ∈ (Finset.univ : Finset (Fin (n - 1))), j ≠ jb →
            diffVec r j a * diffVec r j b = 0 := by
          intro j _ hj
          have hj' : j.1 ≠ b.1 := fun h ↦ hj (Fin.ext h)
          by_cases hb_next : b.1 = j.1 + 1
          · have ha1 : a.1 ≠ j.1 := by omega
            have ha2 : a.1 ≠ j.1 + 1 := by omega
            simp [diffVec, ha1, ha2]
          · simp [diffVec, hj'.symm, hb_next]
        rw [Finset.sum_eq_single jb (fun j hj hne ↦ hzero j hj hne) (by simp)]
        rw [kacMurdockSzegoInvNum_apply_off_one r (Or.inr hstep')]
        have ha2 : a.1 = jb.1 + 1 := hstep'.symm
        simp [diffVec, jb, ha2]
      · have hdist : 1 < Nat.dist a.1 b.1 := by
          rw [Nat.dist]
          omega
        rw [kacMurdockSzegoInvNum_apply_far r hdist]
        symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases ha1 : a.1 = j.1
        · have hb1 : b.1 ≠ j.1 := by omega
          have hb2 : b.1 ≠ j.1 + 1 := by omega
          simp [diffVec, hb1, hb2]
        · by_cases ha2 : a.1 = j.1 + 1
          · have hb1 : b.1 ≠ j.1 := by omega
            have hb2 : b.1 ≠ j.1 + 1 := by omega
            simp [diffVec, hb1, hb2]
          · simp [diffVec, ha1, ha2]

/-- **Telescoping quadratic form of `Matrix.kacMurdockSzegoInvNum`**: for `2 ≤ n` over any
commutative ring `R`,
`v ⬝ᵥ (kacMurdockSzegoInvNum n r *ᵥ v)` equals
`∑ j : Fin (n - 1), (v j - r * v (j + 1)) ^ 2 + (1 - r ^ 2) * (v (n - 1)) ^ 2`. -/
theorem dotProduct_kacMurdockSzegoInvNum_mulVec {n : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) (r : R) (v : Fin n → R) :
    v ⬝ᵥ (kacMurdockSzegoInvNum n r *ᵥ v) =
      ∑ j : Fin (n - 1), (v ⟨j.1, by omega⟩ - r * v ⟨j.1 + 1, by omega⟩) ^ 2 +
        (1 - r ^ 2) * (v ⟨n - 1, by omega⟩) ^ 2 := by
  rw [kacMurdockSzegoInvNum_eq_sum_vecMulVec hn r, Matrix.add_mulVec, Matrix.sum_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdot : v ⬝ᵥ (vecMulVec (diffVec r j) (diffVec r j) *ᵥ v) =
        (diffVec r j ⬝ᵥ v) ^ 2 := by
      rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
        dotProduct_comm, sq]
    have hj : diffVec r j ⬝ᵥ v = v ⟨j.1, by omega⟩ - r * v ⟨j.1 + 1, by omega⟩ := by
      let a₀ : Fin n := ⟨j.1, by omega⟩
      let a₁ : Fin n := ⟨j.1 + 1, by omega⟩
      have hne : a₀ ≠ a₁ := Fin.ne_of_val_ne (by simp [a₀, a₁])
      have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          i ∉ ({a₀, a₁} : Finset (Fin n)) → diffVec r j i * v i = 0 := by
        intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have h1 : i.1 ≠ j.1 := fun h ↦ hi.1 (Fin.ext h)
        have h2 : i.1 ≠ j.1 + 1 := fun h ↦ hi.2 (Fin.ext h)
        simp [diffVec, h1, h2]
      rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ {a₀, a₁}) hzero,
        Finset.sum_pair hne]
      simp [diffVec, a₀, a₁, sub_eq_add_neg]
    rw [hdot, hj]
  · have hdot : v ⬝ᵥ (vecMulVec (lastVec n (R := R)) (lastVec n (R := R)) *ᵥ v) =
        (lastVec n (R := R) ⬝ᵥ v) ^ 2 := by
      rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
        dotProduct_comm, sq]
    have hl : lastVec n (R := R) ⬝ᵥ v = v ⟨n - 1, by omega⟩ := by
      let aₙ : Fin n := ⟨n - 1, by omega⟩
      have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          i ≠ aₙ → lastVec n (R := R) i * v i = 0 := by
        intro i _ hi
        have hi' : i.1 + 1 ≠ n := fun h ↦ hi (Fin.ext (by simp [aₙ]; omega))
        simp [lastVec, hi']
      rw [dotProduct, Finset.sum_eq_single aₙ (fun i hi hne ↦ hzero i hi hne) (by simp)]
      simp [lastVec, aₙ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [hdot, hl]

/-- For `2 ≤ n` and `|r| < 1` over `ℝ`, `Matrix.kacMurdockSzegoInvNum n r` is positive
definite. -/
theorem kacMurdockSzegoInvNum_posDef {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : |r| < 1) :
    (kacMurdockSzegoInvNum n r).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, kacMurdockSzegoInvNum_transpose]
  · simp only [star_trivial]
    rw [dotProduct_kacMurdockSzegoInvNum_mulVec hn r v]
    have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith [abs_lt.mp hr]
    have hsum_nonneg : 0 ≤ ∑ j : Fin (n - 1),
        (v ⟨j.1, by omega⟩ - r * v ⟨j.1 + 1, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have htail_nonneg : 0 ≤ (1 - r ^ 2) * (v ⟨n - 1, by omega⟩) ^ 2 :=
      mul_nonneg h1mr2.le (sq_nonneg _)
    refine lt_of_le_of_ne (add_nonneg hsum_nonneg htail_nonneg) (fun heq ↦ hv ?_)
    have heq' := heq.symm
    have hsum_zero : ∑ j : Fin (n - 1),
        (v ⟨j.1, by omega⟩ - r * v ⟨j.1 + 1, by omega⟩) ^ 2 = 0 := by linarith
    have htail_zero : (1 - r ^ 2) * (v ⟨n - 1, by omega⟩) ^ 2 = 0 := by linarith
    have hlast : v ⟨n - 1, by omega⟩ = 0 := by
      rcases mul_eq_zero.mp htail_zero with h | h
      · exact False.elim (h1mr2.ne' h)
      · exact sq_eq_zero_iff.mp h
    have hstep : ∀ j : Fin (n - 1), v ⟨j.1, by omega⟩ = r * v ⟨j.1 + 1, by omega⟩ := by
      intro j
      have hterm := Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _) |>.mp hsum_zero
        j (Finset.mem_univ j)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hterm)
    have hback : ∀ d k (hk : k < n), k + d = n - 1 → v ⟨k, hk⟩ = 0 := by
      intro d
      induction d with
      | zero =>
        intro k hk hkd
        have hk' : k = n - 1 := by omega
        subst hk'
        exact hlast
      | succ d ih =>
        intro k hk hkd
        have hk1 : k < n - 1 := by omega
        have hk_eq := hstep ⟨k, hk1⟩
        have hnext := ih (k + 1) (by omega) (by omega)
        rw [hk_eq, hnext, mul_zero]
    ext i
    exact hback ((n - 1) - i.1) i.1 i.2 (by omega)

end PosDef

/-! ### 4. All-Ones Action and Sherman–Morrison Rank-One Updates -/

section AllOnes

/-- For `2 ≤ n` over any ring `R`, `kacMurdockSzegoInvNum n r *ᵥ (fun _ ↦ 1)` equals
`(1 - r) • kacMurdockSzegoBorderVec n r`. -/
theorem kacMurdockSzegoInvNum_mulVec_const {n : ℕ} {R : Type*} [Ring R] (hn : 2 ≤ n) (r : R) :
    kacMurdockSzegoInvNum n r *ᵥ (fun _ ↦ (1 : R)) =
      (1 - r) • kacMurdockSzegoBorderVec n r := by
  ext i
  rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, kacMurdockSzegoBorderVec_apply]
  by_cases hi0 : i.1 = 0
  · let j₀ : Fin n := ⟨0, by omega⟩
    let j₁ : Fin n := ⟨1, by omega⟩
    have hi_eq : i = j₀ := Fin.ext hi0
    have hne : j₀ ≠ j₁ := Fin.ne_of_val_ne (by simp [j₀, j₁])
    have hzero : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        j ∉ ({j₀, j₁} : Finset (Fin n)) → kacMurdockSzegoInvNum n r i j * 1 = 0 := by
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hj0' : j.1 ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
      have hj1' : j.1 ≠ 1 := fun h ↦ hj.2 (Fin.ext h)
      have hdist : 1 < Nat.dist i.1 j.1 := by
        rw [hi0, Nat.dist_zero_left]
        omega
      rw [kacMurdockSzegoInvNum_apply_far r hdist, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ {j₀, j₁}) hzero, Finset.sum_pair hne]
    rw [← hi_eq, kacMurdockSzegoInvNum_apply_diag_boundary r (Or.inl hi0)]
    rw [kacMurdockSzegoInvNum_apply_off_one r (Or.inl (by simp [j₁, hi0]))]
    simp [hi0, sub_eq_add_neg]
  · by_cases hin : i.1 + 1 = n
    · let jm : Fin n := ⟨n - 2, by omega⟩
      let jn : Fin n := ⟨n - 1, by omega⟩
      have hi_eq : i = jn := Fin.ext (by simp [jn]; omega)
      have hne : jm ≠ jn := Fin.ne_of_val_ne (by simp [jm, jn]; omega)
      have hzero : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          j ∉ ({jm, jn} : Finset (Fin n)) → kacMurdockSzegoInvNum n r i j * 1 = 0 := by
        intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hjm' : j.1 ≠ n - 2 := fun h ↦ hj.1 (Fin.ext h)
        have hjn' : j.1 ≠ n - 1 := fun h ↦ hj.2 (Fin.ext h)
        have hdist : 1 < Nat.dist i.1 j.1 := by
          rw [Nat.dist]
          omega
        rw [kacMurdockSzegoInvNum_apply_far r hdist, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ {jm, jn}) hzero, Finset.sum_pair hne]
      rw [← hi_eq, kacMurdockSzegoInvNum_apply_diag_boundary r (Or.inr hin)]
      rw [kacMurdockSzegoInvNum_apply_off_one r (Or.inr (by simp [jm]; omega))]
      simp [hin, add_comm, sub_eq_add_neg]
    · have hi0' : 0 < i.1 := Nat.pos_of_ne_zero hi0
      have hin' : i.1 + 1 < n := lt_of_le_of_ne i.2 hin
      let jm : Fin n := ⟨i.1 - 1, by omega⟩
      let jp : Fin n := ⟨i.1 + 1, hin'⟩
      have hmi : jm ≠ i := Fin.ne_of_val_ne (by simp [jm]; omega)
      have hmp : jm ≠ jp := Fin.ne_of_val_ne (by dsimp [jm, jp]; omega)
      have hip : i ≠ jp := Fin.ne_of_val_ne (by simp [jp])
      have hzero : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          j ∉ ({jm, i, jp} : Finset (Fin n)) → kacMurdockSzegoInvNum n r i j * 1 = 0 := by
        intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hjm' : j.1 ≠ i.1 - 1 := fun h ↦ hj.1 (Fin.ext h)
        have hji' : j.1 ≠ i.1 := fun h ↦ hj.2.1 (Fin.ext h)
        have hjp' : j.1 ≠ i.1 + 1 := fun h ↦ hj.2.2 (Fin.ext h)
        have hdist : 1 < Nat.dist i.1 j.1 := by
          rw [Nat.dist]
          omega
        rw [kacMurdockSzegoInvNum_apply_far r hdist, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ {jm, i, jp}) hzero]
      rw [Finset.sum_insert (by simp [hmi, hmp]), Finset.sum_pair hip]
      rw [kacMurdockSzegoInvNum_apply_off_one r (Or.inr (by simp [jm]; omega))]
      rw [kacMurdockSzegoInvNum_apply_diag_interior r hi0' hin']
      rw [kacMurdockSzegoInvNum_apply_off_one r (Or.inl (by simp [jp]))]
      have hnot : ¬ (i.1 = 0 ∨ i.1 + 1 = n) := by omega
      simp only [hnot, ↓reduceIte, mul_one, mul_sub, sub_mul, one_mul, sq]
      abel

/-- For `2 ≤ n` and `r ^ 2 ≠ 1` over a field `K`,
`(kacMurdockSzego n r)⁻¹ *ᵥ (fun _ ↦ 1) = (1 + r)⁻¹ • kacMurdockSzegoBorderVec n r`. -/
theorem kacMurdockSzego_inv_mulVec_const {n : ℕ} {K : Type*} [Field K] (hn : 2 ≤ n) {r : K}
    (hr : r ^ 2 ≠ 1) :
    (kacMurdockSzego n r)⁻¹ *ᵥ (fun _ ↦ (1 : K)) =
      (1 + r)⁻¹ • kacMurdockSzegoBorderVec n r := by
  have h1mr : 1 - r ≠ 0 := by
    intro h
    apply hr
    have : r = 1 := (sub_eq_zero.mp h).symm
    rw [this, one_pow]
  have h1pr : 1 + r ≠ 0 := by
    intro h
    apply hr
    have : r = -1 := eq_neg_of_add_eq_zero_right h
    rw [this, neg_sq, one_pow]
  rw [kacMurdockSzego_inv hn hr, Matrix.smul_mulVec, kacMurdockSzegoInvNum_mulVec_const hn r,
    smul_smul]
  congr 1
  field_simp
  ring

private lemma vecMul_const_kacMurdockSzego_inv {n : ℕ} {K : Type*} [Field K] (hn : 2 ≤ n)
    {r : K} (hr : r ^ 2 ≠ 1) :
    (fun _ ↦ (1 : K)) ᵥ* (kacMurdockSzego n r)⁻¹ =
      (1 + r)⁻¹ • kacMurdockSzegoBorderVec n r := by
  rw [← Matrix.mulVec_transpose, (kacMurdockSzego_inv_isSymm n r).eq,
    kacMurdockSzego_inv_mulVec_const hn hr]

/-- Closed-form quadratic form on the all-ones vector: for `1 ≤ n`, `r + 1 ≠ 0`, and
`2 ≤ n → r ≠ 1` over a field `K`,
`(fun _ ↦ 1) ⬝ᵥ ((kacMurdockSzego n r)⁻¹ *ᵥ (fun _ ↦ 1)) = (2 * r + (1 - r) * n) / (1 + r)`. -/
theorem dotProduct_const_kacMurdockSzego_inv_mulVec_const {n : ℕ} {K : Type*} [Field K]
    (hn : 1 ≤ n) {r : K} (hr1 : r + 1 ≠ 0) (hr2 : 2 ≤ n → r ≠ 1) :
    (fun _ : Fin n ↦ (1 : K)) ⬝ᵥ ((kacMurdockSzego n r)⁻¹ *ᵥ (fun _ ↦ 1)) =
      (2 * r + (1 - r) * (n : K)) / (1 + r) := by
  have h1pr : 1 + r ≠ 0 := by rwa [add_comm]
  by_cases hn1 : n = 1
  · subst hn1
    rw [kacMurdockSzego_eq_one_of_le_one (by omega) r, inv_one, Matrix.one_mulVec]
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      mul_one, Nat.cast_one]
    field_simp
    ring
  · have hn2 : 2 ≤ n := by omega
    have hr_neq1 : r ≠ 1 := hr2 hn2
    have hr2' : r ^ 2 ≠ 1 := by
      intro h
      rcases sq_eq_one_iff.mp h with h1 | hm1
      · exact hr_neq1 h1
      · exact hr1 (by rw [hm1, neg_add_cancel])
    rw [kacMurdockSzego_inv_mulVec_const hn2 hr2', dotProduct_smul, smul_eq_mul]
    have hsum : (fun _ : Fin n ↦ (1 : K)) ⬝ᵥ kacMurdockSzegoBorderVec n r =
        2 * r + (1 - r) * (n : K) := by
      simp only [dotProduct, one_mul]
      exact sum_kacMurdockSzegoBorderVec hn2 r
    rw [hsum, inv_mul_eq_div]

/-- Exact rank-one congruence `(K_n(r))⁻¹ * (1 ⊗ 1) * (K_n(r))⁻¹` for `2 ≤ n` and `r ^ 2 ≠ 1`
over a field `K`. -/
theorem kacMurdockSzego_inv_mul_allOnes_mul_inv {n : ℕ} {K : Type*} [Field K] (hn : 2 ≤ n)
    {r : K} (hr : r ^ 2 ≠ 1) :
    (kacMurdockSzego n r)⁻¹ * vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) * (kacMurdockSzego n r)⁻¹ =
      ((1 + r) ^ 2)⁻¹ •
        vecMulVec (kacMurdockSzegoBorderVec n r) (kacMurdockSzegoBorderVec n r) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, kacMurdockSzego_inv_mulVec_const hn hr,
    vecMul_const_kacMurdockSzego_inv hn hr, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
    smul_smul, ← sq, inv_pow]

/-- Invertibility criterion for the rank-one all-ones update
`kacMurdockSzego n r + c • (1 ⊗ 1)` when `2 ≤ n` and `r ^ 2 ≠ 1` over a field `K`. -/
theorem kacMurdockSzego_add_smul_allOnes_isUnit {n : ℕ} {K : Type*} [Field K] (hn : 2 ≤ n)
    {r : K} (hr : r ^ 2 ≠ 1) (c : K) :
    IsUnit (kacMurdockSzego n r + c • vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)) ↔
      1 + c * ((2 * r + (1 - r) * (n : K)) / (1 + r)) ≠ 0 := by
  have hU : IsUnit (kacMurdockSzego n r) := isUnit_kacMurdockSzego (Or.inr hr)
  have h1pr : r + 1 ≠ 0 := fun h ↦ hr (by rw [eq_neg_of_add_eq_zero_left h, neg_sq, one_pow])
  have hr1 : r ≠ 1 := fun h ↦ hr (by rw [h, one_pow])
  rw [Matrix.sherman_morrison_isUnit_add_smul_iff hU c (fun _ ↦ 1) (fun _ ↦ 1),
    dotProduct_const_kacMurdockSzego_inv_mulVec_const (by omega) h1pr (fun _ ↦ hr1)]

/-- **Sherman–Morrison closed-form inverse** of `kacMurdockSzego n r + c • (1 ⊗ 1)` for
`2 ≤ n`, `r ^ 2 ≠ 1`, and `1 + c * ((2 * r + (1 - r) * n) / (1 + r)) ≠ 0` over a field `K`. -/
theorem kacMurdockSzego_add_smul_allOnes_inv {n : ℕ} {K : Type*} [Field K] (hn : 2 ≤ n)
    {r : K} (hr : r ^ 2 ≠ 1) (c : K)
    (hd : 1 + c * ((2 * r + (1 - r) * (n : K)) / (1 + r)) ≠ 0) :
    (kacMurdockSzego n r + c • vecMulVec (fun _ ↦ 1) (fun _ ↦ 1))⁻¹ =
      (1 - r ^ 2)⁻¹ • kacMurdockSzegoInvNum n r -
        (c / ((1 + r) * (1 + r + c * (2 * r + (1 - r) * (n : K))))) •
          vecMulVec (kacMurdockSzegoBorderVec n r) (kacMurdockSzegoBorderVec n r) := by
  have hU : IsUnit (kacMurdockSzego n r) := isUnit_kacMurdockSzego (Or.inr hr)
  have hrp1 : r + 1 ≠ 0 := fun h ↦ hr (by rw [eq_neg_of_add_eq_zero_left h, neg_sq, one_pow])
  have h1pr : 1 + r ≠ 0 := by rwa [add_comm]
  have hr1 : r ≠ 1 := fun h ↦ hr (by rw [h, one_pow])
  have hdot := dotProduct_const_kacMurdockSzego_inv_mulVec_const (n := n) (by omega) hrp1
    (fun _ ↦ hr1)
  have hd' :
      1 + c * ((fun _ : Fin n ↦ (1 : K)) ⬝ᵥ
        ((kacMurdockSzego n r)⁻¹ *ᵥ (fun _ ↦ 1))) ≠ 0 := by
    rwa [hdot]
  rw [Matrix.sherman_morrison_inv_add_smul_vecMulVec hU c hd', hdot,
    kacMurdockSzego_inv_mulVec_const hn hr, vecMul_const_kacMurdockSzego_inv hn hr,
    kacMurdockSzego_inv hn hr, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
    smul_smul, smul_smul]
  congr 2
  field_simp

/-- For every `n : ℕ`, `|r| < 1`, and `0 ≤ c` over `ℝ`, the rank-one all-ones update
`kacMurdockSzego n r + c • vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)` is positive definite. -/
theorem kacMurdockSzego_add_smul_allOnes_posDef {n : ℕ} {r c : ℝ} (hr : |r| < 1) (hc : 0 ≤ c) :
    (kacMurdockSzego n r + c • vecMulVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1)).PosDef := by
  have hpsd : (c • vecMulVec (fun _ : Fin n ↦ (1 : ℝ)) (fun _ : Fin n ↦ 1)).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · ext i j
      simp [conjTranspose_apply, vecMulVec_apply]
    · simp only [star_trivial, smul_mulVec, dotProduct_smul, smul_eq_mul,
        Matrix.vecMulVec_mulVec, op_smul_eq_smul]
      rw [dotProduct_comm, ← sq]
      exact mul_nonneg hc (sq_nonneg _)
  exact (posDef_kacMurdockSzego (𝕜 := ℝ) n hr).add_posSemidef hpsd

end AllOnes

/-! ### 5. Concrete Low-Dimensional Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- **Concrete `3 × 3` real positive-definite Kac–Murdock–Szegő and Sherman–Morrison witness**:
for `n = 3`, `r = 1/2`, and `c = 1/4`, `kacMurdockSzegoInvNum 3 (1/2)`, `kacMurdockSzego 3 (1/2)`,
and `kacMurdockSzego 3 (1/2) + (1/4) • (1 ⊗ 1)` are all positive definite, the all-ones
quadratic form equals `5/3`, and both inverses match their exact closed-form rational
matrices. -/
theorem kacMurdockSzego_finThree_posDef_witness :
    let K := kacMurdockSzego 3 (1 / 2 : ℝ)
    let J := vecMulVec (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ : Fin 3 ↦ (1 : ℝ))
    (kacMurdockSzegoInvNum 3 (1 / 2 : ℝ)).PosDef ∧
      K.PosDef ∧
      (K + (1 / 4 : ℝ) • J).PosDef ∧
      (fun _ : Fin 3 ↦ (1 : ℝ)) ⬝ᵥ (K⁻¹ *ᵥ (fun _ ↦ 1)) = 5 / 3 ∧
      K⁻¹ = Matrix.of
        ![![(4 / 3 : ℝ), -(2 / 3), 0],
          ![-(2 / 3), 5 / 3, -(2 / 3)],
          ![0, -(2 / 3), 4 / 3]] ∧
      (K + (1 / 4 : ℝ) • J)⁻¹ = Matrix.of
        ![![(64 / 51 : ℝ), -(12 / 17), -(4 / 51)],
          ![-(12 / 17), 28 / 17, -(12 / 17)],
          ![-(4 / 51), -(12 / 17), 64 / 51]] := by
  have hr : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hc : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hr2 : (1 / 2 : ℝ) ^ 2 ≠ 1 := by norm_num
  have hr1 : (1 / 2 : ℝ) + 1 ≠ 0 := by norm_num
  have hden :
      1 + (1 / 4 : ℝ) * ((2 * (1 / 2) + (1 - 1 / 2) * (3 : ℝ)) / (1 + 1 / 2)) ≠ 0 := by
    norm_num
  refine ⟨kacMurdockSzegoInvNum_posDef (by norm_num) hr, posDef_kacMurdockSzego (𝕜 := ℝ) 3 hr,
    kacMurdockSzego_add_smul_allOnes_posDef hr hc, ?_, ?_, ?_⟩
  · have hval := dotProduct_const_kacMurdockSzego_inv_mulVec_const (n := 3) (by norm_num) hr1
      (fun _ ↦ by norm_num)
    norm_num at hval
    exact hval
  · rw [kacMurdockSzego_inv (by norm_num) hr2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kacMurdockSzegoInvNum_apply] <;> norm_num
  · rw [kacMurdockSzego_add_smul_allOnes_inv (by norm_num) hr2 (1 / 4) hden]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kacMurdockSzegoInvNum_apply, kacMurdockSzegoBorderVec_apply, vecMulVec_apply] <;>
      norm_num

/-- **Sharpness at `r = 1`**: for `n = 2` and `r = 1` over `ℝ`, `kacMurdockSzego 2 1` is neither
invertible nor positive definite. -/
theorem kacMurdockSzego_singular_at_one_sharpness :
    ¬ IsUnit (kacMurdockSzego 2 (1 : ℝ)) ∧ ¬ (kacMurdockSzego 2 (1 : ℝ)).PosDef := by
  have hnotU : ¬ IsUnit (kacMurdockSzego 2 (1 : ℝ)) := by
    rw [isUnit_kacMurdockSzego_iff]
    norm_num
  exact ⟨hnotU, fun hpd ↦ hnotU hpd.isUnit⟩

/-- **Sharpness at `n = 1`**: for `n = 1` and `r = 1/2` over `ℝ`, the `2 ≤ n` scaled inverse
formula `(1 - r ^ 2)⁻¹ • kacMurdockSzegoInvNum 1 r` differs from `1 = (kacMurdockSzego 1 r)⁻¹`. -/
theorem kacMurdockSzego_finOne_invNum_sharpness :
    (1 - (1 / 2 : ℝ) ^ 2)⁻¹ • kacMurdockSzegoInvNum 1 (1 / 2 : ℝ) ≠ 1 := by
  intro h
  have h00 := congrFun₂ h 0 0
  simp only [Matrix.smul_apply, smul_eq_mul,
    kacMurdockSzegoInvNum_apply_diag_boundary _ (Or.inl (Fin.val_zero _)),
    Matrix.one_apply_eq] at h00
  norm_num at h00

end Witnesses

end Matrix

end
