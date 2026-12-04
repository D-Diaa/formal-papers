/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Circulant
public import PaperLib.LinearAlgebra.Matrix.Centrosymmetric
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Fin.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $g$-Row Circulant Matrices, Reverse-Circulant Unitary Diagonalization, and Relative Bauer–Fike

This module develops $g$-row circulant matrices, unitary discrete Fourier diagonalization of
row-circulant and odd-order real reverse-circulant matrices, and relative Euclidean Bauer–Fike
eigenvalue perturbation bounds:

1. **$g$-Row Circulant Matrices**:
   - `Matrix.gRowCirculant` and `Matrix.IsGRowCirculant`: matrices whose rows shift cyclically by
     `g` positions per row step (`A (i + k) (j + g * k) = A i j` modulo `n`), reducing to
     `Matrix.rowCirculant` when `g = 1`.
   - `Matrix.gRowCirculantPerm`: the `g`-row circulant permutation/selection matrix factoring
     `gRowCirculant g a = gRowCirculantPerm R n g * rowCirculant a`, orthogonal when
     `Nat.Coprime g n`, and always fixing the all-ones vector.
   - `Matrix.reversal_mul_rowCirculant_eq_gRowCirculant`: identification of odd- or even-order
     reverse-circulant matrices `PaperLib.Matrix.reversal (m + 1) R * rowCirculant a` as `m`-row
     circulant matrices.
2. **Unitary DFT and Reverse-Circulant Unitary Diagonalization**:
   - `Matrix.dftOmega` and `Matrix.unitaryDFT`: primitive `n`-th root `exp (-2 * π * I / n)` and
     normalized unitary DFT matrix diagonalizing `Matrix.rowCirculant a`.
   - `Matrix.reversal_mulVec_fourierMode_dftOmega`, `Matrix.revCirculantUnitary`, and
     `Matrix.revCirculantEigs`: explicit unitary diagonalization of odd-order real reverse-circulant
     matrices `PaperLib.Matrix.reversal (2 * m + 1) ℂ * rowCirculant (fun r ↦ (a r : ℂ))` with
     paired signed-modulus eigenvalues `±‖λ_{j+1}‖` and normalized all-ones zeroth eigenvector.
3. **Relative Bauer–Fike Eigenvalue Perturbation Bounds**:
   - `Matrix.exists_norm_sub_div_norm_le_l2CondNumber_mul_of_mulVec_eq_smul` and
     `Matrix.exists_norm_sub_div_norm_le_l2_opNorm_of_mem_unitaryGroup_of_mulVec_eq_smul`:
     relative eigenvalue perturbation bounds `‖μ - d i‖ / ‖d i‖ ≤ V.l2CondNumber * ‖A⁻¹ * E‖`
     (and `≤ ‖A⁻¹ * E‖` when `V` is unitary).
   - `Matrix.exists_norm_sub_div_norm_le_l2_opNorm_of_mem_unitaryGroup_of_perp`: orthogonal-deflated
     relative Bauer–Fike bound excluding `i₀` when `(V⁻¹ *ᵥ x) i₀ = 0`, `E *ᵥ col_{i₀}(V) = 0`, and
     `‖A⁻¹ * E‖ < 1`.
4. **Non-Vacuity and Sharpness Witnesses**:
   - Concrete `Fin 3` coprime vs `Fin 4` non-coprime `gRowCirculant` witnesses, `Fin 3` reverse
     circulant unitary diagonalization witness, and `Fin 2` relative Bauer–Fike witness.

## Main declarations

- `Matrix.gRowCirculant`, `Matrix.IsGRowCirculant`, `Matrix.gRowCirculantPerm`,
  `Matrix.gRowCirculant_eq_perm_mul_rowCirculant`,
  `Matrix.gRowCirculantPerm_transpose_mul_self_of_coprime`,
  `Matrix.gRowCirculantPerm_mul_transpose_of_coprime`, `Matrix.gRowCirculantPerm_mulVec_const`.
- `Matrix.dftOmega`, `Matrix.unitaryDFT`, `Matrix.unitaryDFT_mem_unitaryGroup`,
  `Matrix.unitaryDFT_conjTranspose_mul_rowCirculant_mul_unitaryDFT`,
  `Matrix.reversal_mulVec_fourierMode_dftOmega`, `Matrix.revCirculantUnitary`,
  `Matrix.revCirculantEigs`, `Matrix.revCirculantUnitary_mem_unitaryGroup`,
  `Matrix.col_zero_revCirculantUnitary`, `Matrix.reversal_mul_rowCirculant_eq_unitary_conj`.
- `Matrix.exists_norm_sub_div_norm_le_l2CondNumber_mul_of_mulVec_eq_smul`,
  `Matrix.exists_norm_sub_div_norm_le_l2_opNorm_of_mem_unitaryGroup_of_mulVec_eq_smul`,
  `Matrix.exists_norm_sub_div_norm_le_l2_opNorm_of_mem_unitaryGroup_of_perp`.
- `Matrix.gRowCirculant_fin3_coprime_witness`, `Matrix.gRowCirculant_fin4_noncoprime_witness`,
  `Matrix.revCirculant_fin3_unitary_witness`, `Matrix.relativeBauerFike_fin2_witness`.
-/

public section

open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

open PaperLib.Matrix (fourierMode fourierMode_apply sum_fourierMode_eq_zero
  fourierVandermonde fourierVandermonde_apply reversal reversal_mul_apply reversal_mulVec)

/-! ### 1. $g$-Row Circulant Matrices and Permutation Factorizations -/

section GRowCirculantBasic

private abbrev finNatMul (n g : ℕ) (k : Fin n) : Fin n :=
  ⟨(g * k.val) % n, Nat.mod_lt _ k.pos⟩

private lemma finNatMul_add {m : ℕ} (g : ℕ) (i k : Fin (m + 1)) :
    finNatMul (m + 1) g (i + k) = finNatMul (m + 1) g i + finNatMul (m + 1) g k := by
  ext
  simp only [finNatMul, Fin.val_add]
  rw [Nat.mul_mod g, Nat.mod_mod_of_dvd _ (dvd_refl _), ← Nat.mul_mod g, Nat.mul_add, Nat.add_mod]

private lemma finNatMul_injective_of_coprime {m g : ℕ} (hcop : Nat.Coprime g (m + 1)) :
    Function.Injective (finNatMul (m + 1) g) := by
  intro i j hij
  have hmod : (g * i.val) % (m + 1) = (g * j.val) % (m + 1) := congrArg Fin.val hij
  have hdiff : ∀ a b : Fin (m + 1), b.val ≤ a.val →
      (g * a.val) % (m + 1) = (g * b.val) % (m + 1) → a = b := by
    intro a b hba hab
    have hda := Nat.div_add_mod (g * a.val) (m + 1)
    have hdb := Nat.div_add_mod (g * b.val) (m + 1)
    have hdiv_le : (g * b.val) / (m + 1) ≤ (g * a.val) / (m + 1) :=
      Nat.div_le_div_right (Nat.mul_le_mul_left g hba)
    have hdvd : (m + 1) ∣ g * (a.val - b.val) := by
      refine ⟨(g * a.val) / (m + 1) - (g * b.val) / (m + 1), ?_⟩
      zify [hba, hdiv_le, Nat.mul_le_mul_left g hba]
      linarith
    have hdvd_sub : (m + 1) ∣ a.val - b.val := hcop.symm.dvd_of_dvd_mul_left hdvd
    have hzero : a.val - b.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_sub (by omega)
    exact Fin.ext (by omega)
  rcases le_total i.val j.val with hij_le | hji_le
  · exact (hdiff j i hij_le hmod.symm).symm
  · exact hdiff i j hji_le hmod

/-- The `n × n` `g`-row circulant matrix with first row `a : Fin n → R`, whose `(i, j)` entry is
`a (j - ⟨(g * i.val) % n, Nat.mod_lt _ i.pos⟩)`. -/
@[expose] def gRowCirculant {R : Type*} {n : ℕ} (g : ℕ) (a : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ a (j - ⟨(g * i.val) % n, Nat.mod_lt _ i.pos⟩)

/-- Definitional expansion of `Matrix.gRowCirculant`. -/
theorem gRowCirculant_def {R : Type*} {n : ℕ} (g : ℕ) (a : Fin n → R) :
    gRowCirculant g a =
      Matrix.of fun i j ↦ a (j - ⟨(g * i.val) % n, Nat.mod_lt _ i.pos⟩) := rfl

/-- Entrywise evaluation of `Matrix.gRowCirculant`. -/
@[simp, grind =]
theorem gRowCirculant_apply {R : Type*} {n : ℕ} (g : ℕ) (a : Fin n → R) (i j : Fin n) :
    gRowCirculant g a i j = a (j - ⟨(g * i.val) % n, Nat.mod_lt _ i.pos⟩) := rfl

private lemma finNatMul_eq_ofNat_mul {n : ℕ} [NeZero n] (g : ℕ) (k : Fin n) :
    (⟨(g * k.val) % n, Nat.mod_lt _ k.pos⟩ : Fin n) = Fin.ofNat n g * k := by
  ext; rw [Fin.val_mul, Fin.val_ofNat, Nat.mod_mul_mod]

/-- For `[NeZero n]`, `Matrix.gRowCirculant g a i j` equals `a (j - Fin.ofNat n g * i)`. -/
theorem gRowCirculant_apply_of_neZero {R : Type*} {n : ℕ} [NeZero n] (g : ℕ) (a : Fin n → R)
    (i j : Fin n) : gRowCirculant g a i j = a (j - Fin.ofNat n g * i) := by
  rw [gRowCirculant_apply, finNatMul_eq_ofNat_mul]

/-- The `0`-th row of `Matrix.gRowCirculant g a` is `a`. -/
@[grind =]
theorem gRowCirculant_row_zero {R : Type*} {n : ℕ} [NeZero n] (g : ℕ) (a : Fin n → R)
    (j : Fin n) : gRowCirculant g a 0 j = a j := by
  simp [gRowCirculant_apply]

/-- For `g = 1`, `Matrix.gRowCirculant 1 a` coincides with `Matrix.rowCirculant a`. -/
@[simp]
theorem gRowCirculant_one_eq_rowCirculant {R : Type*} {n : ℕ} (a : Fin n → R) :
    gRowCirculant 1 a = rowCirculant a := by
  ext i j; rw [gRowCirculant_apply, rowCirculant_apply]
  congr 1; ext; simp [Nat.mod_eq_of_lt i.isLt]

/-- `Matrix.gRowCirculant g` preserves pointwise addition. -/
theorem gRowCirculant_add {R : Type*} [Add R] {n : ℕ} (g : ℕ) (a b : Fin n → R) :
    gRowCirculant g (a + b) = gRowCirculant g a + gRowCirculant g b := ext fun _ _ ↦ rfl

/-- `Matrix.gRowCirculant g` preserves pointwise subtraction. -/
theorem gRowCirculant_sub {R : Type*} [Sub R] {n : ℕ} (g : ℕ) (a b : Fin n → R) :
    gRowCirculant g (a - b) = gRowCirculant g a - gRowCirculant g b := ext fun _ _ ↦ rfl

/-- `Matrix.gRowCirculant g` preserves pointwise negation. -/
theorem gRowCirculant_neg {R : Type*} [Neg R] {n : ℕ} (g : ℕ) (a : Fin n → R) :
    gRowCirculant g (-a) = -gRowCirculant g a := ext fun _ _ ↦ rfl

/-- `Matrix.gRowCirculant g` maps `0` to `0`. -/
@[simp, grind =]
theorem gRowCirculant_zero {R : Type*} [Zero R] {n : ℕ} (g : ℕ) :
    gRowCirculant g (0 : Fin n → R) = 0 := ext fun _ _ ↦ rfl

/-- `Matrix.gRowCirculant g` commutes with scalar multiplication. -/
theorem gRowCirculant_smul {S R : Type*} [SMul S R] {n : ℕ} (g : ℕ) (c : S) (a : Fin n → R) :
    gRowCirculant g (c • a) = c • gRowCirculant g a := ext fun _ _ ↦ rfl

/-- Entrywise map of `Matrix.gRowCirculant g a` is `Matrix.gRowCirculant g (fun k ↦ f (a k))`. -/
theorem map_gRowCirculant {R S : Type*} {n : ℕ} (g : ℕ) (a : Fin n → R) (f : R → S) :
    (gRowCirculant g a).map f = gRowCirculant g (fun k ↦ f (a k)) := ext fun _ _ ↦ rfl

/-- A square matrix `A : Matrix (Fin n) (Fin n) R` is `g`-row circulant if shifting the row index
by `k` and the column index by `g * k` modulo `n` leaves every entry invariant. -/
@[expose] def IsGRowCirculant {R : Type*} {n : ℕ} (g : ℕ) (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j k : Fin n, A (i + k) (j + ⟨(g * k.val) % n, Nat.mod_lt _ k.pos⟩) = A i j

/-- Definitional expansion of `Matrix.IsGRowCirculant`. -/
theorem isGRowCirculant_def {R : Type*} {n : ℕ} (g : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    IsGRowCirculant g A ↔
      ∀ i j k : Fin n, A (i + k) (j + ⟨(g * k.val) % n, Nat.mod_lt _ k.pos⟩) = A i j := Iff.rfl

/-- Shift-invariance characterization of `Matrix.IsGRowCirculant`. -/
@[simp, grind =]
theorem isGRowCirculant_iff {R : Type*} {n : ℕ} (g : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    IsGRowCirculant g A ↔
      ∀ i j k : Fin n, A (i + k) (j + ⟨(g * k.val) % n, Nat.mod_lt _ k.pos⟩) = A i j := Iff.rfl

/-- For `[NeZero n]`, `Matrix.IsGRowCirculant g A` is
`∀ i j k, A (i + k) (j + Fin.ofNat n g * k) = A i j`. -/
theorem isGRowCirculant_iff_of_neZero {R : Type*} {n : ℕ} [NeZero n] (g : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    IsGRowCirculant g A ↔ ∀ i j k : Fin n, A (i + k) (j + Fin.ofNat n g * k) = A i j := by
  rw [isGRowCirculant_iff]; refine forall₃_congr fun i j k ↦ ?_; rw [finNatMul_eq_ofNat_mul]

/-- Every `Matrix.gRowCirculant g a` satisfies `Matrix.IsGRowCirculant g`. -/
theorem isGRowCirculant_gRowCirculant {R : Type*} {n : ℕ} (g : ℕ) (a : Fin n → R) :
    IsGRowCirculant g (gRowCirculant g a) := by
  intro i j k
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [gRowCirculant_apply, gRowCirculant_apply]
    change a ((j + finNatMul (m + 1) g k) - finNatMul (m + 1) g (i + k)) =
      a (j - finNatMul (m + 1) g i)
    rw [finNatMul_add, add_sub_add_right_eq_sub]

/-- A matrix satisfies `Matrix.IsGRowCirculant g` if and only if it equals
`Matrix.gRowCirculant g a` for some first-row generator `a : Fin n → R`. -/
theorem isGRowCirculant_iff_exists_gRowCirculant {R : Type*} {n : ℕ} (g : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    IsGRowCirculant g A ↔ ∃ a : Fin n → R, A = gRowCirculant g a := by
  constructor
  · intro hA
    cases n with
    | zero => exact ⟨fun i ↦ Fin.elim0 i, ext fun i ↦ Fin.elim0 i⟩
    | succ m =>
      refine ⟨A 0, ext fun i j ↦ ?_⟩
      rw [gRowCirculant_apply]
      let r : Fin (m + 1) := finNatMul (m + 1) g i
      have h0 := hA 0 (j - r) i
      change A (0 + i) ((j - r) + r) = A 0 (j - r) at h0
      rw [zero_add, sub_add_cancel] at h0
      exact h0
  · rintro ⟨a, rfl⟩
    exact isGRowCirculant_gRowCirculant g a

/-- A matrix satisfies `Matrix.IsGRowCirculant 1` if and only if it is `Matrix.rowCirculant a` for
some `a : Fin n → R`. -/
theorem isGRowCirculant_one_iff {R : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    IsGRowCirculant 1 A ↔ ∃ a : Fin n → R, A = rowCirculant a := by
  rw [isGRowCirculant_iff_exists_gRowCirculant]; simp_rw [gRowCirculant_one_eq_rowCirculant]

/-- The `n × n` `g`-row circulant permutation/selection matrix generated by the zeroth standard
basis vector `fun j : Fin n ↦ if j.val = 0 then 1 else 0`. -/
@[expose] def gRowCirculantPerm (R : Type*) [Zero R] [One R] (n g : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  gRowCirculant g (fun j : Fin n ↦ if j.val = 0 then 1 else 0)

/-- Definitional expansion of `Matrix.gRowCirculantPerm`. -/
theorem gRowCirculantPerm_def (R : Type*) [Zero R] [One R] (n g : ℕ) :
    gRowCirculantPerm R n g =
      gRowCirculant g (fun j : Fin n ↦ if j.val = 0 then 1 else 0) := rfl

/-- For `[NeZero n]`, `Matrix.gRowCirculantPerm R n g` equals `gRowCirculant g (Pi.single 0 1)`. -/
theorem gRowCirculantPerm_eq_gRowCirculant_single (R : Type*) [Zero R] [One R] (n g : ℕ)
    [NeZero n] :
    gRowCirculantPerm R n g = gRowCirculant g (Pi.single 0 1) := by
  rw [gRowCirculantPerm_def]; congr 1; ext j
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext (hj.trans (Fin.val_zero n).symm)
    simp [hj0]
  · have hj0 : j ≠ 0 := fun h ↦ hj (congrArg Fin.val h)
    simp [hj, hj0]

/-- Entrywise evaluation of `Matrix.gRowCirculantPerm R n g`. -/
@[simp, grind =]
theorem gRowCirculantPerm_apply (R : Type*) [Zero R] [One R] (n g : ℕ) (i j : Fin n) :
    gRowCirculantPerm R n g i j =
      if j = ⟨(g * i.val) % n, Nat.mod_lt _ i.pos⟩ then 1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [gRowCirculantPerm_def, gRowCirculant_apply]
    let r : Fin (m + 1) := finNatMul (m + 1) g i
    have hiff : (j - r).val = 0 ↔ j = r := by
      rw [← sub_eq_zero (a := j) (b := r), Fin.ext_iff]; rfl
    simp only [r, hiff]

/-- Every `g`-row circulant matrix factors as `gRowCirculantPerm R n g * rowCirculant a`. -/
theorem gRowCirculant_eq_perm_mul_rowCirculant {R : Type*} [Semiring R] {n : ℕ} (g : ℕ)
    (a : Fin n → R) :
    gRowCirculant g a = gRowCirculantPerm R n g * rowCirculant a := by
  ext i j
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [gRowCirculant_apply, Matrix.mul_apply]
    let r : Fin (m + 1) := finNatMul (m + 1) g i
    rw [Finset.sum_eq_single r]
    · simp [r, rowCirculant_apply]
    · intro k _ hk; simp [r, hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- When `Nat.Coprime g n`, `(gRowCirculantPerm R n g)ᵀ * gRowCirculantPerm R n g = 1`. -/
theorem gRowCirculantPerm_transpose_mul_self_of_coprime (R : Type*) [Semiring R] {n g : ℕ}
    (hcop : Nat.Coprime g n) :
    (gRowCirculantPerm R n g)ᵀ * gRowCirculantPerm R n g = 1 := by
  ext i j
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e : Fin (m + 1) ≃ Fin (m + 1) :=
      Equiv.ofBijective (finNatMul (m + 1) g)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨finNatMul_injective_of_coprime hcop, rfl⟩)
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ k : Fin (m + 1),
        (gRowCirculantPerm R (m + 1) g)ᵀ i k * gRowCirculantPerm R (m + 1) g k j) =
        ∑ y : Fin (m + 1), (if y = i then (1 : R) else 0) * (if y = j then 1 else 0) := by
      refine Fintype.sum_equiv e _ _ fun k ↦ ?_
      simp only [transpose_apply, gRowCirculantPerm_apply, e, Equiv.ofBijective_apply]
      simp [eq_comm]
    rw [hsum, Finset.sum_eq_single i]
    · simp
    · intro y _ hy; simp [hy]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- When `Nat.Coprime g n`, `gRowCirculantPerm R n g * (gRowCirculantPerm R n g)ᵀ = 1`. -/
theorem gRowCirculantPerm_mul_transpose_of_coprime (R : Type*) [Semiring R] {n g : ℕ}
    (hcop : Nat.Coprime g n) :
    gRowCirculantPerm R n g * (gRowCirculantPerm R n g)ᵀ = 1 := by
  ext i j
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [Matrix.mul_apply, Matrix.one_apply]
    let ri : Fin (m + 1) := finNatMul (m + 1) g i
    let rj : Fin (m + 1) := finNatMul (m + 1) g j
    rw [Finset.sum_eq_single ri]
    · simp only [transpose_apply, gRowCirculantPerm_apply]
      have hri : ri = ⟨(g * i.val) % (m + 1), Nat.mod_lt _ i.pos⟩ := rfl
      have hrj : rj = ⟨(g * j.val) % (m + 1), Nat.mod_lt _ j.pos⟩ := rfl
      rw [← hri, ← hrj]
      by_cases hij : i = j
      · subst hij; have hrr : ri = rj := rfl; simp [hrr]
      · have hne : ri ≠ rj := fun h ↦ hij ((finNatMul_injective_of_coprime hcop) h)
        simp [hne, hij]
    · intro k _ hk; simp [ri, hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Over a commutative star ring, `gRowCirculantPerm R n g ∈ unitaryGroup (Fin n) R` whenever
`Nat.Coprime g n`. -/
theorem gRowCirculantPerm_mem_unitaryGroup_of_coprime (R : Type*) [CommRing R] [StarRing R]
    {n g : ℕ} (hcop : Nat.Coprime g n) :
    gRowCirculantPerm R n g ∈ unitaryGroup (Fin n) R := by
  have hstar : star (gRowCirculantPerm R n g) = (gRowCirculantPerm R n g)ᵀ := by
    ext i j
    simp only [star_eq_conjTranspose, conjTranspose_apply, transpose_apply, gRowCirculantPerm_apply]
    split_ifs <;> simp
  rw [mem_unitaryGroup_iff, hstar]
  exact gRowCirculantPerm_mul_transpose_of_coprime R hcop

/-- For every `n` and `g`, `gRowCirculantPerm R n g` fixes the all-ones vector `fun _ ↦ 1`. -/
theorem gRowCirculantPerm_mulVec_const (R : Type*) [Semiring R] (n g : ℕ) :
    gRowCirculantPerm R n g *ᵥ (fun _ ↦ (1 : R)) = fun _ ↦ 1 := by
  ext i
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [mulVec, dotProduct]
    let r : Fin (m + 1) := finNatMul (m + 1) g i
    rw [Finset.sum_eq_single r]
    · simp [r]
    · intro k _ hk; simp [r, hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Multiplying a row-circulant matrix of size `m + 1` on the left by
`PaperLib.Matrix.reversal (m + 1) R` produces the `m`-row circulant matrix generated by the
cyclically shifted row `k ↦ a (k + 1)`. -/
theorem reversal_mul_rowCirculant_eq_gRowCirculant {R : Type*} [Semiring R] {m : ℕ}
    (a : Fin (m + 1) → R) :
    reversal (m + 1) R * rowCirculant a = gRowCirculant m (fun k ↦ a (k + 1)) := by
  ext i j
  rw [reversal_mul_apply, rowCirculant_apply, gRowCirculant_apply]
  congr 1
  revert i
  cases m with
  | zero =>
    intro i; ext; omega
  | succ m' =>
    intro i
    have hidx : i.rev + 1 = ⟨((m' + 1) * i.val) % (m' + 2), Nat.mod_lt _ i.pos⟩ := by
      rw [Fin.add_def, Fin.val_rev]; ext; dsimp only
      have hi1 : i.val + 1 ≤ m' + 2 := Nat.succ_le_of_lt i.isLt
      have h1 : ((1 : Fin (m' + 2)) : ℕ) = 1 := rfl
      rw [h1]; zify [hi1]
      have hdiv : ((m' + 2 : ℕ) : ℤ) ∣
          (((m' : ℤ) + 1 + 1 - ((i.val : ℤ) + 1) + 1) - ((m' : ℤ) + 1) * (i.val : ℤ)) :=
        ⟨1 - (i.val : ℤ), by push_cast; ring⟩
      exact_mod_cast Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiv)
    rw [← hidx, sub_add_eq_sub_sub, sub_add_cancel]

end GRowCirculantBasic

/-! ### 2. Unitary DFT and Reverse-Circulant Unitary Diagonalization -/

section UnitaryDFTAndRevCirculant

/-- The primitive `n`-th root of unity `exp (-2 * π * I / n)` used in the unitary DFT. -/
@[expose] noncomputable def dftOmega (n : ℕ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I / n)

/-- Definitional expansion of `Matrix.dftOmega`. -/
theorem dftOmega_def (n : ℕ) :
    dftOmega n = Complex.exp (-2 * Real.pi * Complex.I / n) := rfl

private lemma dftOmega_eq_inv_exp (n : ℕ) :
    dftOmega n = (Complex.exp (2 * Real.pi * Complex.I / n))⁻¹ := by
  rw [dftOmega_def, ← Complex.exp_neg]; congr 1; ring

/-- For `[NeZero n]`, `Matrix.dftOmega n` is a primitive `n`-th root of unity. -/
theorem isPrimitiveRoot_dftOmega {n : ℕ} [NeZero n] :
    IsPrimitiveRoot (dftOmega n) n := by
  rw [dftOmega_eq_inv_exp]
  exact (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).inv

/-- For every `n : ℕ`, `dftOmega n ^ n = 1`. -/
theorem dftOmega_pow_eq_one (n : ℕ) : dftOmega n ^ n = 1 := by
  cases n with
  | zero => simp
  | succ m => exact (isPrimitiveRoot_dftOmega (n := m + 1)).pow_eq_one

private lemma pow_eq_pow_mod_of_pow_eq_one {M : Type*} [Monoid M] {ω : M} {n : ℕ}
    (hω : ω ^ n = 1) (a : ℕ) : ω ^ a = ω ^ (a % n) := by
  conv_lhs => rw [← Nat.div_add_mod a n, pow_add, pow_mul, hω, one_pow, one_mul]

/-- Complex conjugation sends `dftOmega n` to `(dftOmega n)⁻¹`. -/
theorem star_dftOmega (n : ℕ) : star (dftOmega n) = (dftOmega n)⁻¹ := by
  rw [dftOmega_def, ← Complex.exp_neg, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp [map_div₀, map_neg, map_ofNat, Complex.conj_I]; ring

private lemma star_dftOmega_mul_self (n : ℕ) : star (dftOmega n) * dftOmega n = 1 := by
  rw [star_dftOmega, dftOmega_def, inv_mul_cancel₀ (Complex.exp_ne_zero _)]

private lemma norm_dftOmega (n : ℕ) : ‖dftOmega n‖ = 1 := by
  rw [dftOmega_def]
  have harg : (-2 * Real.pi * Complex.I / n : ℂ) = ((-2 * Real.pi / n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma dftOmega_pow_neg_eq_star_pow {n : ℕ} (k : Fin n) (r : ℕ) :
    dftOmega n ^ (r * ((-k : Fin n) : ℕ)) = (star (dftOmega n)) ^ (r * (k : ℕ)) := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    have hmod : ((k : ℕ) + ((-k : Fin (m + 1)) : ℕ)) % (m + 1) = 0 := by
      have h0 : ((k + (-k) : Fin (m + 1)) : ℕ) = 0 := by simp
      rwa [Fin.val_add] at h0
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
    have h1 : dftOmega (m + 1) ^ (r * (k : ℕ)) *
        dftOmega (m + 1) ^ (r * ((-k : Fin (m + 1)) : ℕ)) = 1 := by
      rw [← pow_add, ← Nat.mul_add, hq, mul_left_comm, pow_mul, dftOmega_pow_eq_one, one_pow]
    have h2 : dftOmega (m + 1) ^ (r * (k : ℕ)) *
        (star (dftOmega (m + 1))) ^ (r * (k : ℕ)) = 1 := by
      rw [← mul_pow, mul_comm (dftOmega _), star_dftOmega_mul_self, one_pow]
    exact mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) (h1.trans h2.symm)

/-- Orthogonality of discrete Fourier modes at `Matrix.dftOmega n`:
`star (fourierMode (dftOmega n) i) ⬝ᵥ fourierMode (dftOmega n) j = if i = j then n else 0`. -/
theorem fourierMode_dftOmega_inner {n : ℕ} (i j : Fin n) :
    star (fourierMode (dftOmega n) i) ⬝ᵥ fourierMode (dftOmega n) j =
      if i = j then (n : ℂ) else 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [dotProduct]
    have hterm : ∀ r : Fin (m + 1),
        star (fourierMode (dftOmega (m + 1)) i) r * fourierMode (dftOmega (m + 1)) j r =
          fourierMode (dftOmega (m + 1)) (j - i) r := by
      intro r
      simp only [Pi.star_apply, fourierMode_apply, star_pow, ← dftOmega_pow_neg_eq_star_pow,
        ← pow_add, ← Nat.mul_add]
      have hmod : (((-i : Fin (m + 1)) : ℕ) + (j : ℕ)) % (m + 1) =
          ((j - i : Fin (m + 1)) : ℕ) := by
        have hsub : -i + j = j - i := neg_add_eq_sub i j
        rw [← hsub, Fin.val_add]
      rw [pow_eq_pow_mod_of_pow_eq_one (dftOmega_pow_eq_one (m + 1))
        ((r : ℕ) * (((-i : Fin (m + 1)) : ℕ) + (j : ℕ)))]
      rw [pow_eq_pow_mod_of_pow_eq_one (dftOmega_pow_eq_one (m + 1))
        ((r : ℕ) * ((j - i : Fin (m + 1)) : ℕ))]
      rw [← Nat.mul_mod_mod (r : ℕ) (((-i : Fin (m + 1)) : ℕ) + (j : ℕ)) (m + 1), hmod]
    simp_rw [hterm]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij]
      exact sum_fourierMode_eq_zero isPrimitiveRoot_dftOmega (sub_ne_zero.mpr (Ne.symm hij))

/-- The `n × n` normalized unitary discrete Fourier transform matrix
`((1 / Real.sqrt n : ℝ) : ℂ) • fourierVandermonde (dftOmega n)`. -/
@[expose] noncomputable def unitaryDFT (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  ((1 / Real.sqrt n : ℝ) : ℂ) • fourierVandermonde (dftOmega n)

/-- Definitional expansion of `Matrix.unitaryDFT`. -/
theorem unitaryDFT_def (n : ℕ) :
    unitaryDFT n = ((1 / Real.sqrt n : ℝ) : ℂ) • fourierVandermonde (dftOmega n) := rfl

/-- Entrywise evaluation of `Matrix.unitaryDFT`. -/
@[simp, grind =]
theorem unitaryDFT_apply (n : ℕ) (r j : Fin n) :
    unitaryDFT n r j = ((1 / Real.sqrt n : ℝ) : ℂ) * dftOmega n ^ ((r : ℕ) * (j : ℕ)) := by
  rw [unitaryDFT_def, Matrix.smul_apply, fourierVandermonde_apply, smul_eq_mul]

/-- The `j`-th column of `Matrix.unitaryDFT n` is the normalized Fourier mode
`((1 / Real.sqrt n : ℝ) : ℂ) • fourierMode (dftOmega n) j`. -/
theorem col_unitaryDFT (n : ℕ) (j : Fin n) :
    (fun r ↦ unitaryDFT n r j) = ((1 / Real.sqrt n : ℝ) : ℂ) • fourierMode (dftOmega n) j := by
  ext r; simp [unitaryDFT_apply, fourierMode_apply]

/-- For `[NeZero n]`, `(unitaryDFT n)ᴴ * unitaryDFT n = 1`. -/
theorem unitaryDFT_conjTranspose_mul_unitaryDFT (n : ℕ) [NeZero n] :
    (unitaryDFT n)ᴴ * unitaryDFT n = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : (∑ r : Fin n, (unitaryDFT n)ᴴ i r * unitaryDFT n r j) =
      (((1 / Real.sqrt n : ℝ) * (1 / Real.sqrt n : ℝ) : ℝ) : ℂ) *
        (star (fourierMode (dftOmega n) i) ⬝ᵥ fourierMode (dftOmega n) j) := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [conjTranspose_apply, unitaryDFT_apply, star_mul, Complex.star_def,
      Complex.conj_ofReal, fourierMode_apply, Pi.star_apply, Complex.ofReal_mul]
    ring
  rw [hsum, fourierMode_dftOmega_inner,
    show (1 / Real.sqrt n) * (1 / Real.sqrt n) = (1 : ℝ) / n by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_pos.mpr (NeZero.pos n)).le]]
  split_ifs with hij
  · subst hij; have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    push_cast; exact one_div_mul_cancel hn_ne
  · simp

/-- For `[NeZero n]`, `unitaryDFT n * (unitaryDFT n)ᴴ = 1`. -/
theorem unitaryDFT_mul_conjTranspose (n : ℕ) [NeZero n] :
    unitaryDFT n * (unitaryDFT n)ᴴ = 1 :=
  mul_eq_one_comm.mp (unitaryDFT_conjTranspose_mul_unitaryDFT n)

/-- For `[NeZero n]`, `unitaryDFT n` belongs to `Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem unitaryDFT_mem_unitaryGroup (n : ℕ) [NeZero n] : unitaryDFT n ∈ unitaryGroup (Fin n) ℂ :=
  (mem_unitaryGroup_iff).mpr (unitaryDFT_mul_conjTranspose n)

/-- Over any commutative ring `R`, if `ω ^ n = 1`, then `rowCirculant a` acts on
`fourierMode ω j` by scalar multiplication with `∑ r : Fin n, a r * ω ^ ((r : ℕ) * (j : ℕ))`. -/
theorem rowCirculant_mulVec_fourierMode {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R)
    {ω : R} (hω : ω ^ n = 1) (j : Fin n) :
    rowCirculant a *ᵥ fourierMode ω j =
      (∑ r : Fin n, a r * ω ^ ((r : ℕ) * (j : ℕ))) • fourierMode ω j := by
  have hpow : (ω ^ (j : ℕ)) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hω, one_pow]
  have hmode : (fun r : Fin n ↦ (ω ^ (j : ℕ)) ^ (r : ℕ)) = fourierMode ω j := by
    ext r; rw [fourierMode_apply, ← pow_mul, mul_comm]
  have hrow := rowCirculant_mulVec_pow hpow a
  rw [hmode, eval_circulantPoly] at hrow
  have heig : (∑ r : Fin n, a r * (ω ^ (j : ℕ)) ^ (r : ℕ)) =
      ∑ r : Fin n, a r * ω ^ ((r : ℕ) * (j : ℕ)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← pow_mul, mul_comm (j : ℕ) (r : ℕ)]
  rwa [heig] at hrow

/-- Recovery of the `j`-th eigenvalue of `rowCirculant a` via normalized inner product with
`fourierMode (dftOmega n) j`. -/
theorem rowCirculant_eigenvalue_eq_inner {n : ℕ} (a : Fin n → ℂ) (j : Fin n) :
    ∑ r : Fin n, a r * dftOmega n ^ ((r : ℕ) * (j : ℕ)) =
      (1 / (n : ℂ)) *
        (star (fourierMode (dftOmega n) j) ⬝ᵥ
          (rowCirculant a *ᵥ fourierMode (dftOmega n) j)) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    rw [rowCirculant_mulVec_fourierMode a (dftOmega_pow_eq_one (m + 1)) j, dotProduct_smul,
      fourierMode_dftOmega_inner j j]
    have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    simp only [↓reduceIte, smul_eq_mul]
    field_simp [hm_ne]

/-- Unitary DFT diagonalization of row-circulant matrices over `ℂ`: for `[NeZero n]`,
`(unitaryDFT n)ᴴ * rowCirculant a * unitaryDFT n` is the diagonal matrix of DFT eigenvalues. -/
theorem unitaryDFT_conjTranspose_mul_rowCirculant_mul_unitaryDFT {n : ℕ} [NeZero n]
    (a : Fin n → ℂ) :
    (unitaryDFT n)ᴴ * rowCirculant a * unitaryDFT n =
      diagonal fun j : Fin n ↦ ∑ r : Fin n, a r * dftOmega n ^ ((r : ℕ) * (j : ℕ)) := by
  let d : Fin n → ℂ := fun j ↦ ∑ r : Fin n, a r * dftOmega n ^ ((r : ℕ) * (j : ℕ))
  have hinter : rowCirculant a * unitaryDFT n = unitaryDFT n * diagonal d := by
    ext r j
    have heig := congrFun (rowCirculant_mulVec_fourierMode a (dftOmega_pow_eq_one n) j) r
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, fourierMode_apply] at heig
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, unitaryDFT_apply]
    have hsum : (∑ x : Fin n, rowCirculant a r x * (((1 / Real.sqrt n : ℝ) : ℂ) *
        dftOmega n ^ ((x : ℕ) * (j : ℕ)))) =
        ((1 / Real.sqrt n : ℝ) : ℂ) *
          (∑ x : Fin n, rowCirculant a r x * dftOmega n ^ ((x : ℕ) * (j : ℕ))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum, heig]; ring
  rw [Matrix.mul_assoc, hinter, ← Matrix.mul_assoc, unitaryDFT_conjTranspose_mul_unitaryDFT,
    Matrix.one_mul]

/-- Action of `PaperLib.Matrix.reversal n ℂ` on `fourierMode (dftOmega n) j` in conjugate-power
form: `reversal n ℂ *ᵥ fourierMode (dftOmega n) j =`
`(star (dftOmega n)) ^ j.val • fourierMode (dftOmega n) (-j)`. -/
theorem reversal_mulVec_fourierMode_dftOmega' {n : ℕ} (j : Fin n) :
    reversal n ℂ *ᵥ fourierMode (dftOmega n) j =
      (star (dftOmega n)) ^ (j : ℕ) • fourierMode (dftOmega n) (-j) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    ext r
    have h1 : (star (dftOmega (m + 1))) ^ (j : ℕ) =
        dftOmega (m + 1) ^ (1 * ((-j : Fin (m + 1)) : ℕ)) := by
      have h := (dftOmega_pow_neg_eq_star_pow j 1).symm
      rwa [one_mul (j : ℕ)] at h
    rw [reversal_mulVec, Function.comp_apply, Pi.smul_apply, smul_eq_mul, fourierMode_apply,
      fourierMode_apply, h1, ← pow_add]
    have hmod : (((r.rev : ℕ) * (j : ℕ)) % (m + 1)) =
        (((1 * ((-j : Fin (m + 1)) : ℕ) + (r : ℕ) * ((-j : Fin (m + 1)) : ℕ))) % (m + 1)) := by
      have hrev : (r.rev : ℕ) + (r : ℕ) = m := by rw [Fin.val_rev]; have := r.isLt; omega
      have hj0 : ((j + (-j) : Fin (m + 1)) : ℕ) = 0 := by simp
      rw [Fin.val_add] at hj0
      zify
      have hdiv : ((m + 1 : ℕ) : ℤ) ∣
          ((r.rev : ℤ) * (j : ℤ) - (1 * ((-j : Fin (m + 1)) : ℤ) +
            (r : ℤ) * ((-j : Fin (m + 1)) : ℤ))) := by
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hj0
        have hqz : (j : ℤ) + ((-j : Fin (m + 1)) : ℤ) = ((m : ℤ) + 1) * q := by exact_mod_cast hq
        have hrevz : (r.rev : ℤ) + r = m := by exact_mod_cast hrev
        have hgoal : (r.rev : ℤ) * (j : ℤ) - (1 * ((-j : Fin (m + 1)) : ℤ) +
            (r : ℤ) * ((-j : Fin (m + 1)) : ℤ)) =
            ((m : ℤ) + 1) * ((r.rev : ℤ) * q - ((-j : Fin (m + 1)) : ℤ)) := by
          linear_combination (r.rev : ℤ) * hqz - ((-j : Fin (m + 1)) : ℤ) * hrevz
        exact ⟨(r.rev : ℤ) * q - ((-j : Fin (m + 1)) : ℤ), by exact_mod_cast hgoal⟩
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiv)
    rw [pow_eq_pow_mod_of_pow_eq_one (dftOmega_pow_eq_one (m + 1)) ((r.rev : ℕ) * (j : ℕ)),
      pow_eq_pow_mod_of_pow_eq_one (dftOmega_pow_eq_one (m + 1))
        (1 * ((-j : Fin (m + 1)) : ℕ) + (r : ℕ) * ((-j : Fin (m + 1)) : ℕ)), hmod]

/-- Action of `PaperLib.Matrix.reversal n ℂ` on `fourierMode (dftOmega n) j` in
`(dftOmega n) ^ (n - j.val)` form: `reversal n ℂ *ᵥ fourierMode (dftOmega n) j =`
`(dftOmega n) ^ (n - j.val) • fourierMode (dftOmega n) (-j)`. -/
theorem reversal_mulVec_fourierMode_dftOmega {n : ℕ} (j : Fin n) :
    reversal n ℂ *ᵥ fourierMode (dftOmega n) j =
      dftOmega n ^ (n - (j : ℕ)) • fourierMode (dftOmega n) (-j) := by
  rw [reversal_mulVec_fourierMode_dftOmega']
  congr 1
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    have h1 : dftOmega (m + 1) ^ (m + 1 - (j : ℕ)) * dftOmega (m + 1) ^ (j : ℕ) = 1 := by
      rw [← pow_add, Nat.sub_add_cancel j.isLt.le, dftOmega_pow_eq_one]
    have h2 : (star (dftOmega (m + 1))) ^ (j : ℕ) * dftOmega (m + 1) ^ (j : ℕ) = 1 := by
      rw [← mul_pow, star_dftOmega_mul_self, one_pow]
    exact mul_right_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) (h2.trans h1.symm)

private noncomputable def revCirculantPhase (m : ℕ) (a : Fin (2 * m + 1) → ℝ) (j : Fin m) : ℂ :=
  let k : Fin (2 * m + 1) := ⟨j.val + 1, by omega⟩
  let lam_k : ℂ :=
    ∑ r : Fin (2 * m + 1), (a r : ℂ) * dftOmega (2 * m + 1) ^ ((r : ℕ) * (k : ℕ))
  let α : ℂ := lam_k * (star (dftOmega (2 * m + 1))) ^ (k : ℕ)
  if α = 0 then 1 else α / (‖α‖ : ℂ)

private lemma norm_revCirculantPhase (m : ℕ) (a : Fin (2 * m + 1) → ℝ) (j : Fin m) :
    ‖revCirculantPhase m a j‖ = 1 := by
  dsimp only [revCirculantPhase]; split_ifs with hα
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hα),
      div_self (norm_ne_zero_iff.mpr hα)]

private lemma star_revCirculantPhase_mul (m : ℕ) (a : Fin (2 * m + 1) → ℝ) (j : Fin m) :
    star (revCirculantPhase m a j) * revCirculantPhase m a j = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', norm_revCirculantPhase]; simp

private lemma revCirculantPhase_mul_star (m : ℕ) (a : Fin (2 * m + 1) → ℝ) (j : Fin m) :
    revCirculantPhase m a j * star (revCirculantPhase m a j) = 1 := by
  rw [mul_comm, star_revCirculantPhase_mul]

private lemma revCirculantPhase_spec (m : ℕ) (a : Fin (2 * m + 1) → ℝ) (j : Fin m) :
    let k : Fin (2 * m + 1) := ⟨j.val + 1, by omega⟩
    let lam_k : ℂ :=
      ∑ r : Fin (2 * m + 1), (a r : ℂ) * dftOmega (2 * m + 1) ^ ((r : ℕ) * (k : ℕ))
    (‖lam_k‖ : ℂ) * revCirculantPhase m a j =
      lam_k * (star (dftOmega (2 * m + 1))) ^ (k : ℕ) := by
  intro k lam_k
  set α : ℂ := lam_k * (star (dftOmega (2 * m + 1))) ^ (k : ℕ)
  have hnorm_eq : ‖α‖ = ‖lam_k‖ := by
    rw [norm_mul, norm_pow, norm_star, norm_dftOmega, one_pow, mul_one]
  change (‖lam_k‖ : ℂ) * (if α = 0 then 1 else α / (‖α‖ : ℂ)) = α
  split_ifs with hα
  · rw [show ‖lam_k‖ = 0 by rw [← hnorm_eq, hα, norm_zero], Complex.ofReal_zero, zero_mul, hα]
  · rw [← hnorm_eq, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα))]

private lemma revCirculantPhase_conj_spec (m : ℕ) (a : Fin (2 * m + 1) → ℝ) (j : Fin m) :
    let k : Fin (2 * m + 1) := ⟨j.val + 1, by omega⟩
    let lam_k : ℂ :=
      ∑ r : Fin (2 * m + 1), (a r : ℂ) * dftOmega (2 * m + 1) ^ ((r : ℕ) * (k : ℕ))
    let lam_neg : ℂ :=
      ∑ r : Fin (2 * m + 1),
        (a r : ℂ) * dftOmega (2 * m + 1) ^ ((r : ℕ) * ((-k : Fin (2 * m + 1)) : ℕ))
    (‖lam_k‖ : ℂ) * star (revCirculantPhase m a j) =
      lam_neg * dftOmega (2 * m + 1) ^ (k : ℕ) := by
  intro k lam_k lam_neg
  have hconj_lam : star lam_k = lam_neg := by
    dsimp only [lam_k, lam_neg]; rw [star_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_pow,
      dftOmega_pow_neg_eq_star_pow, mul_comm]
  have hspec := congrArg star (revCirculantPhase_spec m a j)
  change star ((‖lam_k‖ : ℂ) * revCirculantPhase m a j) =
    star (lam_k * (star (dftOmega (2 * m + 1))) ^ (k : ℕ)) at hspec
  rw [star_mul, star_mul, star_pow, star_star, hconj_lam, Complex.star_def, Complex.conj_ofReal]
    at hspec
  rw [Complex.star_def]; linear_combination hspec

private def revRowEquiv (m : ℕ) : Fin 1 ⊕ (Fin m ⊕ Fin m) ≃ Fin (2 * m + 1) where
  toFun
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl j) => ⟨j.val + 1, by omega⟩
    | Sum.inr (Sum.inr j) => ⟨2 * m - j.val, by omega⟩
  invFun q :=
    if h0 : q.val = 0 then Sum.inl 0
    else if hm : q.val ≤ m then Sum.inr (Sum.inl ⟨q.val - 1, by omega⟩)
    else Sum.inr (Sum.inr ⟨2 * m - q.val, by omega⟩)
  left_inv
    | Sum.inl i => by obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
    | Sum.inr (Sum.inl j) => by
      have h0 : ¬((⟨j.val + 1, by omega⟩ : Fin (2 * m + 1)).val = 0) := by dsimp; omega
      have hm : (⟨j.val + 1, by omega⟩ : Fin (2 * m + 1)).val ≤ m := j.isLt
      dsimp only; rw [dite_eq_right h0, dite_eq_left hm]; rfl
    | Sum.inr (Sum.inr j) => by
      have h0 : ¬((⟨2 * m - j.val, by omega⟩ : Fin (2 * m + 1)).val = 0) := by dsimp; omega
      have hm : ¬((⟨2 * m - j.val, by omega⟩ : Fin (2 * m + 1)).val ≤ m) := by dsimp; omega
      dsimp only; rw [dite_eq_right h0, dite_eq_right hm]
      congr 2; ext; dsimp; omega
  right_inv q := by
    dsimp only; split_ifs with h0 hm
    · dsimp only; ext; exact h0.symm
    · dsimp only; ext; dsimp only; omega
    · dsimp only; ext; dsimp only; omega

private def revColEquiv (m : ℕ) : Fin 1 ⊕ (Fin m ⊕ Fin m) ≃ Fin (2 * m + 1) where
  toFun
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl j) => ⟨j.val + 1, by omega⟩
    | Sum.inr (Sum.inr j) => ⟨m + 1 + j.val, by omega⟩
  invFun q :=
    if h0 : q.val = 0 then Sum.inl 0
    else if hm : q.val ≤ m then Sum.inr (Sum.inl ⟨q.val - 1, by omega⟩)
    else Sum.inr (Sum.inr ⟨q.val - (m + 1), by omega⟩)
  left_inv
    | Sum.inl i => by obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
    | Sum.inr (Sum.inl j) => by
      have h0 : ¬((⟨j.val + 1, by omega⟩ : Fin (2 * m + 1)).val = 0) := by dsimp; omega
      have hm : (⟨j.val + 1, by omega⟩ : Fin (2 * m + 1)).val ≤ m := j.isLt
      dsimp only; rw [dite_eq_right h0, dite_eq_left hm]; rfl
    | Sum.inr (Sum.inr j) => by
      have h0 : ¬((⟨m + 1 + j.val, by omega⟩ : Fin (2 * m + 1)).val = 0) := by dsimp; omega
      have hm : ¬((⟨m + 1 + j.val, by omega⟩ : Fin (2 * m + 1)).val ≤ m) := by dsimp; omega
      dsimp only; rw [dite_eq_right h0, dite_eq_right hm]
      congr 2; ext; dsimp; omega
  right_inv q := by
    dsimp only; split_ifs with h0 hm
    · dsimp only; ext; exact h0.symm
    · dsimp only; ext; dsimp only; omega
    · dsimp only; ext; dsimp only; omega

private noncomputable def revPairBlock (m : ℕ) (a : Fin (2 * m + 1) → ℝ) :
    Matrix (Fin 1 ⊕ (Fin m ⊕ Fin m)) (Fin 1 ⊕ (Fin m ⊕ Fin m)) ℂ :=
  let s2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let Dζ : Matrix (Fin m) (Fin m) ℂ := diagonal (revCirculantPhase m a)
  Matrix.fromBlocks 1 0 0 (s2 • Matrix.fromBlocks 1 1 Dζ (-Dζ))

private noncomputable def revPairUnitary (m : ℕ) (a : Fin (2 * m + 1) → ℝ) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ :=
  (revPairBlock m a).reindex (revRowEquiv m) (revColEquiv m)

private lemma revPairUnitary_mem_unitaryGroup (m : ℕ) (a : Fin (2 * m + 1) → ℝ) :
    revPairUnitary m a ∈ unitaryGroup (Fin (2 * m + 1)) ℂ := by
  let s2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let Dζ : Matrix (Fin m) (Fin m) ℂ := diagonal (revCirculantPhase m a)
  have hDζ : Dζᴴ * Dζ = 1 := by
    ext i j; dsimp only [Dζ]
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; exact star_revCirculantPhase_mul m a i
    · rfl
  have hs2 : star s2 * s2 = (1 / 2 : ℂ) := by
    simp only [s2, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
  let H : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks 1 1 Dζ (-Dζ)
  have hH : (s2 • H)ᴴ * (s2 • H) = 1 := by
    have hH2 : Hᴴ * H = Matrix.fromBlocks (2 : Matrix (Fin m) (Fin m) ℂ) 0 0 2 := by
      simp only [H, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_neg,
        fromBlocks_multiply, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_neg, hDζ]
      congr 1 <;> [exact one_add_one_eq_two; exact sub_self 1; exact sub_self 1;
        exact one_add_one_eq_two]
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2, hH2]
    ext (i | i) (j | j) <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Matrix.ofNat_apply, Matrix.one_apply,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte] <;>
      norm_num
  have hblock : (revPairBlock m a)ᴴ * revPairBlock m a = 1 := by
    change (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (s2 • H))ᴴ *
      Matrix.fromBlocks 1 0 0 (s2 • H) = 1
    rw [fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero, fromBlocks_multiply,
      Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hH]
    simp [fromBlocks_one]
  have hconj : (revPairUnitary m a)ᴴ * revPairUnitary m a = 1 := by
    rw [revPairUnitary, reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv, hblock,
      submatrix_one_equiv]
  exact (mem_unitaryGroup_iff).mpr (mul_eq_one_comm.mp hconj)

/-- Eigenvalue vector `revCirculantEigs m a : Fin (2 * m + 1) → ℂ` of the odd-order real
reverse-circulant matrix
`PaperLib.Matrix.reversal (2 * m + 1) ℂ * rowCirculant (fun r ↦ (a r : ℂ))`: entry `0` is
`∑ r, (a r : ℂ)`, entry `j + 1` (`j : Fin m`) is `‖λ_{j+1}‖`, and entry `m + 1 + j` is
`-‖λ_{j+1}‖`. -/
@[expose] noncomputable def revCirculantEigs (m : ℕ) (a : Fin (2 * m + 1) → ℝ)
    (q : Fin (2 * m + 1)) : ℂ :=
  let lam : Fin (2 * m + 1) → ℂ := fun k ↦
    ∑ r : Fin (2 * m + 1), (a r : ℂ) * dftOmega (2 * m + 1) ^ ((r : ℕ) * (k : ℕ))
  if q.val = 0 then ∑ r : Fin (2 * m + 1), (a r : ℂ)
  else if q.val ≤ m then (‖lam q‖ : ℂ)
  else -(‖lam ⟨q.val - m, by omega⟩‖ : ℂ)

/-- Definitional expansion of `Matrix.revCirculantEigs`. -/
theorem revCirculantEigs_def (m : ℕ) (a : Fin (2 * m + 1) → ℝ) (q : Fin (2 * m + 1)) :
    revCirculantEigs m a q =
      let lam : Fin (2 * m + 1) → ℂ := fun k ↦
        ∑ r : Fin (2 * m + 1), (a r : ℂ) * dftOmega (2 * m + 1) ^ ((r : ℕ) * (k : ℕ))
      if q.val = 0 then ∑ r : Fin (2 * m + 1), (a r : ℂ)
      else if q.val ≤ m then (‖lam q‖ : ℂ)
      else -(‖lam ⟨q.val - m, by omega⟩‖ : ℂ) := rfl

/-- The `0`-th eigenvalue in `Matrix.revCirculantEigs m a` is `∑ r, (a r : ℂ)`. -/
@[simp]
theorem revCirculantEigs_zero (m : ℕ) (a : Fin (2 * m + 1) → ℝ) :
    revCirculantEigs m a 0 = ∑ r : Fin (2 * m + 1), (a r : ℂ) := rfl

/-- For `j : Fin m`, the `(j + 1)`-th eigenvalue in `Matrix.revCirculantEigs m a` is `‖λ_{j+1}‖`. -/
theorem revCirculantEigs_succ_le (m : ℕ) (a : Fin (2 * m + 1) → ℝ) (j : Fin m) :
    revCirculantEigs m a ⟨j.val + 1, by omega⟩ =
      (‖∑ r : Fin (2 * m + 1),
        (a r : ℂ) * dftOmega (2 * m + 1) ^ ((r : ℕ) * (j.val + 1))‖ : ℂ) := by
  have h0 : ¬((⟨j.val + 1, by omega⟩ : Fin (2 * m + 1)).val = 0) := by dsimp; omega
  have hm : (⟨j.val + 1, by omega⟩ : Fin (2 * m + 1)).val ≤ m := j.isLt
  rw [revCirculantEigs_def, ite_eq_right h0, ite_eq_left hm]

/-- For `j : Fin m`, the `(m + 1 + j)`-th eigenvalue in `Matrix.revCirculantEigs m a` is
`-‖λ_{j+1}‖`. -/
theorem revCirculantEigs_add_succ (m : ℕ) (a : Fin (2 * m + 1) → ℝ) (j : Fin m) :
    revCirculantEigs m a ⟨m + 1 + j.val, by omega⟩ =
      -(‖∑ r : Fin (2 * m + 1),
        (a r : ℂ) * dftOmega (2 * m + 1) ^ ((r : ℕ) * (j.val + 1))‖ : ℂ) := by
  have h0 : ¬((⟨m + 1 + j.val, by omega⟩ : Fin (2 * m + 1)).val = 0) := by dsimp; omega
  have hm : ¬((⟨m + 1 + j.val, by omega⟩ : Fin (2 * m + 1)).val ≤ m) := by dsimp; omega
  have hfin : (⟨(⟨m + 1 + j.val, by omega⟩ : Fin (2 * m + 1)).val - m, by omega⟩ :
      Fin (2 * m + 1)) = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [revCirculantEigs_def, ite_eq_right h0, ite_eq_right hm, hfin]

/-- Explicit unitary matrix diagonalizing
`PaperLib.Matrix.reversal (2 * m + 1) ℂ * rowCirculant (fun r ↦ (a r : ℂ))`. -/
noncomputable def revCirculantUnitary (m : ℕ) (a : Fin (2 * m + 1) → ℝ) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ := unitaryDFT (2 * m + 1) * revPairUnitary m a

/-- `Matrix.revCirculantUnitary m a` belongs to `Matrix.unitaryGroup (Fin (2 * m + 1)) ℂ`. -/
theorem revCirculantUnitary_mem_unitaryGroup (m : ℕ) (a : Fin (2 * m + 1) → ℝ) :
    revCirculantUnitary m a ∈ unitaryGroup (Fin (2 * m + 1)) ℂ :=
  Submonoid.mul_mem _ (unitaryDFT_mem_unitaryGroup (2 * m + 1))
    (revPairUnitary_mem_unitaryGroup m a)

private lemma col_revPairUnitary_zero (m : ℕ) (a : Fin (2 * m + 1) → ℝ) :
    (fun s ↦ revPairUnitary m a s 0) = Pi.single 0 1 := by
  ext s; obtain ⟨si, rfl⟩ := (revRowEquiv m).surjective s
  change revPairUnitary m a (revRowEquiv m si) (revColEquiv m (Sum.inl 0)) =
    (Pi.single (revRowEquiv m (Sum.inl 0)) (1 : ℂ) : Fin (2 * m + 1) → ℂ) (revRowEquiv m si)
  rw [revPairUnitary, reindex_apply, submatrix_apply, (revRowEquiv m).symm_apply_apply,
    (revColEquiv m).symm_apply_apply]
  rcases si with i | (j | j)
  · obtain rfl : i = 0 := Subsingleton.elim i 0; simp [revPairBlock]
  · have hne : revRowEquiv m (Sum.inr (Sum.inl j)) ≠ revRowEquiv m (Sum.inl 0) :=
      (revRowEquiv m).injective.ne (by simp)
    simp [revPairBlock, hne]
  · have hne : revRowEquiv m (Sum.inr (Sum.inr j)) ≠ revRowEquiv m (Sum.inl 0) :=
      (revRowEquiv m).injective.ne (by simp)
    simp [revPairBlock, hne]

private lemma col_revPairUnitary_pair (m : ℕ) (a : Fin (2 * m + 1) → ℝ) (j : Fin m)
    (b : Bool) :
    let k : Fin (2 * m + 1) := ⟨j.val + 1, by omega⟩
    let q : Fin (2 * m + 1) := revColEquiv m (Sum.inr (if b then Sum.inl j else Sum.inr j))
    let sgn : ℂ := if b then 1 else -1
    (fun s ↦ revPairUnitary m a s q) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        (Pi.single k 1 + (sgn * revCirculantPhase m a j) • Pi.single (-k) 1) := by
  intro k q sgn
  have hk_row : k = revRowEquiv m (Sum.inr (Sum.inl j)) := rfl
  have hnegk_row : -k = revRowEquiv m (Sum.inr (Sum.inr j)) := by
    ext; simp [k, Fin.val_neg, revRowEquiv]
  ext s
  obtain ⟨si, rfl⟩ := (revRowEquiv m).surjective s
  conv_lhs =>
    rw [revPairUnitary, reindex_apply, submatrix_apply, (revRowEquiv m).symm_apply_apply,
      (revColEquiv m).symm_apply_apply]
  rw [hnegk_row, hk_row]
  rcases si with i | (j' | j')
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    have h1 : revRowEquiv m (Sum.inl 0) ≠ revRowEquiv m (Sum.inr (Sum.inl j)) :=
      (revRowEquiv m).injective.ne (by simp)
    have h2 : revRowEquiv m (Sum.inl 0) ≠ revRowEquiv m (Sum.inr (Sum.inr j)) :=
      (revRowEquiv m).injective.ne (by simp)
    cases b <;> simp [revPairBlock, h1, h2]
  · have hiff : revRowEquiv m (Sum.inr (Sum.inl j')) = revRowEquiv m (Sum.inr (Sum.inl j)) ↔
        j' = j := (revRowEquiv m).injective.eq_iff.trans (by simp)
    have h2 : revRowEquiv m (Sum.inr (Sum.inl j')) ≠ revRowEquiv m (Sum.inr (Sum.inr j)) :=
      (revRowEquiv m).injective.ne (by simp)
    cases b <;>
      simp [sgn, revPairBlock, Pi.single_apply, Matrix.one_apply, hiff, h2, eq_comm]
  · have h1 : revRowEquiv m (Sum.inr (Sum.inr j')) ≠ revRowEquiv m (Sum.inr (Sum.inl j)) :=
      (revRowEquiv m).injective.ne (by simp)
    have hiff : revRowEquiv m (Sum.inr (Sum.inr j')) = revRowEquiv m (Sum.inr (Sum.inr j)) ↔
        j' = j := (revRowEquiv m).injective.eq_iff.trans (by simp)
    cases b <;> by_cases hj : j' = j
    · subst hj; simp [sgn, revPairBlock, h1]
    · simp [sgn, revPairBlock, h1, hiff, hj]
    · subst hj; simp [sgn, revPairBlock, h1]
    · simp [sgn, revPairBlock, h1, hiff, hj]

/-- The `0`-th column of `Matrix.revCirculantUnitary m a` is the normalized all-ones vector
`((1 / Real.sqrt (2 * m + 1) : ℝ) : ℂ) • (fun _ ↦ 1)`. -/
theorem col_zero_revCirculantUnitary (m : ℕ) (a : Fin (2 * m + 1) → ℝ) :
    (fun r ↦ revCirculantUnitary m a r 0) =
      ((1 / Real.sqrt (2 * m + 1) : ℝ) : ℂ) • (fun _ ↦ 1) := by
  ext r
  rw [revCirculantUnitary, Matrix.mul_apply]
  have hcol := col_revPairUnitary_zero m a
  have hsum : (∑ s : Fin (2 * m + 1), unitaryDFT (2 * m + 1) r s * revPairUnitary m a s 0) =
      unitaryDFT (2 * m + 1) r 0 := by
    rw [Finset.sum_eq_single 0]
    · have h00 : revPairUnitary m a 0 0 = 1 := by simpa using congrFun hcol 0
      rw [h00, mul_one]
    · intro s _ hs
      have hs0 : revPairUnitary m a s 0 = 0 := by simpa [hs] using congrFun hcol s
      rw [hs0, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum, unitaryDFT_apply]; simp

private lemma unitaryDFT_mulVec_single {n : ℕ} (k : Fin n) :
    unitaryDFT n *ᵥ Pi.single k 1 =
      ((1 / Real.sqrt n : ℝ) : ℂ) • fourierMode (dftOmega n) k := by
  ext r
  rw [mulVec, dotProduct, Finset.sum_eq_single k]
  · simp [unitaryDFT_apply, fourierMode_apply]
  · intro s _ hs; simp [hs]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma revCirculant_mulVec_fourierMode (m : ℕ) (a : Fin (2 * m + 1) → ℝ)
    (k : Fin (2 * m + 1)) :
    let aC : Fin (2 * m + 1) → ℂ := fun r ↦ (a r : ℂ)
    let lam_k : ℂ :=
      ∑ r : Fin (2 * m + 1), aC r * dftOmega (2 * m + 1) ^ ((r : ℕ) * (k : ℕ))
    (reversal (2 * m + 1) ℂ * rowCirculant aC) *ᵥ fourierMode (dftOmega (2 * m + 1)) k =
      (lam_k * (star (dftOmega (2 * m + 1))) ^ (k : ℕ)) •
        fourierMode (dftOmega (2 * m + 1)) (-k) := by
  intro aC lam_k
  rw [← mulVec_mulVec, rowCirculant_mulVec_fourierMode aC (dftOmega_pow_eq_one (2 * m + 1)) k,
    mulVec_smul, reversal_mulVec_fourierMode_dftOmega', smul_smul]

private lemma revCirculant_pair_mulVec (m : ℕ) (a : Fin (2 * m + 1) → ℝ) (j : Fin m)
    (sgn : ℂ) (hsgn : sgn ^ 2 = 1) :
    let k : Fin (2 * m + 1) := ⟨j.val + 1, by omega⟩
    let ω : ℂ := dftOmega (2 * m + 1)
    let L : ℂ := ∑ r : Fin (2 * m + 1), (a r : ℂ) * ω ^ ((r : ℕ) * (k : ℕ))
    let ζ : ℂ := revCirculantPhase m a j
    (reversal (2 * m + 1) ℂ * rowCirculant (fun r ↦ (a r : ℂ))) *ᵥ
        (fourierMode ω k + (sgn * ζ) • fourierMode ω (-k)) =
      (sgn * (‖L‖ : ℂ)) • (fourierMode ω k + (sgn * ζ) • fourierMode ω (-k)) := by
  intro k ω L ζ
  have hk1 := revCirculant_mulVec_fourierMode m a k
  have hk2 := revCirculant_mulVec_fourierMode m a (-k)
  rw [neg_neg] at hk2
  have hneg_pow : (star ω) ^ ((-k : Fin (2 * m + 1)) : ℕ) = ω ^ (k : ℕ) := by
    have h := dftOmega_pow_neg_eq_star_pow (-k) 1; simpa [ω] using h.symm
  rw [hneg_pow] at hk2
  have hspec1 : (‖L‖ : ℂ) * ζ = L * (star ω) ^ (k : ℕ) := revCirculantPhase_spec m a j
  have hspec2 : (‖L‖ : ℂ) * star ζ =
      (∑ r : Fin (2 * m + 1), (a r : ℂ) * ω ^ ((r : ℕ) * ((-k : Fin (2 * m + 1)) : ℕ))) *
        ω ^ (k : ℕ) := revCirculantPhase_conj_spec m a j
  have hzz : ζ * star ζ = 1 := revCirculantPhase_mul_star m a j
  rw [mulVec_add, mulVec_smul, hk1, hk2, smul_smul, ← hspec1, ← hspec2]
  ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (‖L‖ : ℂ) * ζ * fourierMode ω (-k) s +
        sgn * ζ * ((‖L‖ : ℂ) * star ζ) * fourierMode ω k s
      = sgn * (‖L‖ : ℂ) * (ζ * star ζ) * fourierMode ω k s +
          ((‖L‖ : ℂ) * ζ) * fourierMode ω (-k) s := by ring
    _ = sgn * (‖L‖ : ℂ) * (fourierMode ω k s + sgn * ζ * fourierMode ω (-k) s) := by
          rw [hzz, mul_one]; linear_combination -((‖L‖ : ℂ) * ζ * fourierMode ω (-k) s) * hsgn

private lemma reversal_mul_rowCirculant_pair_entry (m : ℕ) (a : Fin (2 * m + 1) → ℝ)
    (j : Fin m) (b : Bool) (r : Fin (2 * m + 1)) :
    let aC : Fin (2 * m + 1) → ℂ := fun s ↦ (a s : ℂ)
    let B : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ := reversal (2 * m + 1) ℂ * rowCirculant aC
    let U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ := revCirculantUnitary m a
    let q : Fin (2 * m + 1) := revColEquiv m (Sum.inr (if b then Sum.inl j else Sum.inr j))
    (B * U) r q = U r q * revCirculantEigs m a q := by
  intro aC B U q
  let k : Fin (2 * m + 1) := ⟨j.val + 1, by omega⟩
  let sgn : ℂ := if b then 1 else -1
  have hsgn : sgn ^ 2 = 1 := by cases b <;> norm_num [sgn]
  have hcol_mul : (B * U) r q = (B *ᵥ fun s ↦ U s q) r := rfl
  have hcol : (fun s ↦ U s q) =
      (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt (2 * m + 1) : ℝ) : ℂ)) •
        (fourierMode (dftOmega (2 * m + 1)) k +
          (sgn * revCirculantPhase m a j) • fourierMode (dftOmega (2 * m + 1)) (-k)) := by
    have h1 : (fun s ↦ U s q) = unitaryDFT (2 * m + 1) *ᵥ (fun s ↦ revPairUnitary m a s q) := rfl
    rw [h1, col_revPairUnitary_pair m a j b, mulVec_smul, mulVec_add, mulVec_smul,
      unitaryDFT_mulVec_single k, unitaryDFT_mulVec_single (-k)]
    ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sgn]; push_cast; ring
  have heig := revCirculant_pair_mulVec m a j sgn hsgn
  have hlam : revCirculantEigs m a q =
      sgn * (‖∑ s : Fin (2 * m + 1),
        (a s : ℂ) * dftOmega (2 * m + 1) ^ ((s : ℕ) * (k : ℕ))‖ : ℂ) := by
    cases b
    · have hq : q = ⟨m + 1 + j.val, by omega⟩ := rfl
      rw [hq, revCirculantEigs_add_succ]; simp [sgn, k]
    · have hq : q = ⟨j.val + 1, by omega⟩ := rfl
      rw [hq, revCirculantEigs_succ_le]; simp [sgn, k]
  rw [hcol_mul, hcol, mulVec_smul, heig, ← hlam, smul_comm, ← hcol, Pi.smul_apply, smul_eq_mul,
    mul_comm]

/-- Unitary diagonalization of odd-order real reverse-circulant matrices:
`PaperLib.Matrix.reversal (2 * m + 1) ℂ * rowCirculant (fun r ↦ (a r : ℂ)) =`
`revCirculantUnitary m a * diagonal (revCirculantEigs m a) * (revCirculantUnitary m a)⁻¹`. -/
theorem reversal_mul_rowCirculant_eq_unitary_conj (m : ℕ) (a : Fin (2 * m + 1) → ℝ) :
    reversal (2 * m + 1) ℂ * rowCirculant (fun r ↦ (a r : ℂ)) =
      revCirculantUnitary m a * diagonal (revCirculantEigs m a) *
        (revCirculantUnitary m a)⁻¹ := by
  let aC : Fin (2 * m + 1) → ℂ := fun r ↦ (a r : ℂ)
  let B : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ := reversal (2 * m + 1) ℂ * rowCirculant aC
  let U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ := revCirculantUnitary m a
  have hU_unit : IsUnit U := isUnit_iff_exists_inv.mpr
    ⟨star U, Unitary.mul_star_self_of_mem (revCirculantUnitary_mem_unitaryGroup m a)⟩
  have hBU : B * U = U * diagonal (revCirculantEigs m a) := by
    ext r q; rw [Matrix.mul_diagonal]
    obtain ⟨qi, rfl⟩ := (revColEquiv m).surjective q
    rcases qi with i | (j | j)
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      change (B *ᵥ fun s ↦ U s 0) r = U r 0 * revCirculantEigs m a 0
      have hcol0 : (fun s ↦ U s 0) =
          ((1 / Real.sqrt (2 * m + 1) : ℝ) : ℂ) • fourierMode (dftOmega (2 * m + 1)) 0 := by
        rw [col_zero_revCirculantUnitary]; simp
      have heig0 : B *ᵥ fourierMode (dftOmega (2 * m + 1)) 0 =
          revCirculantEigs m a 0 • fourierMode (dftOmega (2 * m + 1)) 0 := by
        simpa [B, aC] using revCirculant_mulVec_fourierMode m a 0
      rw [hcol0, mulVec_smul, heig0, smul_comm, ← hcol0, Pi.smul_apply, smul_eq_mul, mul_comm]
    · exact reversal_mul_rowCirculant_pair_entry m a j true r
    · exact reversal_mul_rowCirculant_pair_entry m a j false r
  change B = U * diagonal (revCirculantEigs m a) * U⁻¹
  rw [← Matrix.mul_one B, ← Matrix.mul_nonsing_inv U (U.isUnit_iff_isUnit_det.mp hU_unit),
    ← Matrix.mul_assoc B U U⁻¹, hBU]

end UnitaryDFTAndRevCirculant

/-! ### 3. Relative Bauer–Fike Eigenvalue Perturbation Theorems -/

section RelativeBauerFike

private lemma inv_conj_diagonal {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {V : Matrix n n K} {d : n → K} (hV : IsUnit V) (hd : ∀ i : n, d i ≠ 0) :
    (V * diagonal d * V⁻¹)⁻¹ = V * diagonal (fun i ↦ (d i)⁻¹) * V⁻¹ := by
  have hdetV : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hV
  refine Matrix.inv_eq_right_inv ?_
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V⁻¹ V, nonsing_inv_mul V hdetV, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal d), diagonal_mul_diagonal,
    show (fun i : n ↦ d i * (d i)⁻¹) = fun _ ↦ 1 from funext fun i ↦ mul_inv_cancel₀ (hd i),
    diagonal_one, Matrix.one_mul, mul_nonsing_inv V hdetV]

private lemma not_isUnit_one_sub_rel_diagonal_inv_mul {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] {A V E : Matrix n n K} {d : n → K} (hV : IsUnit V) (hA : A = V * diagonal d * V⁻¹)
    (hd : ∀ i : n, d i ≠ 0) {x : n → K} {μ : K} (hEx : (A + E) *ᵥ x = μ • x) (hx : x ≠ 0)
    (hne : ∀ i : n, μ - d i ≠ 0) :
    ¬ IsUnit (1 - diagonal (fun i ↦ d i / (μ - d i)) * (V⁻¹ * (A⁻¹ * E) * V)) := by
  have hdetV : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hV
  let y : n → K := V⁻¹ *ᵥ x
  have hVy : V *ᵥ y = x := by rw [mulVec_mulVec, mul_nonsing_inv V hdetV, one_mulVec]
  have hy_ne : y ≠ 0 := fun hy0 ↦ hx (by rw [← hVy, hy0, mulVec_zero])
  have hAinv : A⁻¹ = V * diagonal (fun i ↦ (d i)⁻¹) * V⁻¹ := hA ▸ inv_conj_diagonal hV hd
  have hVAV : V⁻¹ * (A⁻¹ * E) * V = diagonal (fun i ↦ (d i)⁻¹) * (V⁻¹ * E * V) := by
    rw [hAinv]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V⁻¹ V _, nonsing_inv_mul V hdetV, Matrix.one_mul]
  have hDy : diagonal (fun i ↦ μ - d i) *ᵥ y = (V⁻¹ * E * V) *ᵥ y := by
    have hsim : V⁻¹ * (A + E) * V = diagonal d + V⁻¹ * E * V := by
      rw [hA, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        nonsing_inv_mul V hdetV, Matrix.one_mul, Matrix.mul_assoc _ V⁻¹ V,
        nonsing_inv_mul V hdetV, Matrix.mul_one]
    have hμy : μ • y = (diagonal d + V⁻¹ * E * V) *ᵥ y := by
      dsimp only [y]
      rw [← hsim, mulVec_mulVec, Matrix.mul_assoc (V⁻¹ * (A + E)),
        mul_nonsing_inv V hdetV, Matrix.mul_one, ← mulVec_mulVec, hEx, mulVec_smul]
    ext i; have hi := congr_fun hμy i
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, add_mulVec, Pi.add_apply] at hi ⊢
    linear_combination hi
  have hker : (1 - diagonal (fun i ↦ d i / (μ - d i)) * (V⁻¹ * (A⁻¹ * E) * V)) *ᵥ y = 0 := by
    rw [sub_mulVec, one_mulVec, hVAV, ← Matrix.mul_assoc, diagonal_mul_diagonal,
      ← mulVec_mulVec, ← hDy, mulVec_mulVec, diagonal_mul_diagonal]
    have hid : (fun i : n ↦ d i / (μ - d i) * (d i)⁻¹ * (μ - d i)) = fun _ ↦ 1 :=
      funext fun i ↦ by field_simp [hd i, hne i]
    rw [hid, diagonal_one, one_mulVec, sub_self]
  exact fun hu ↦ hy_ne (mulVec_injective_iff_isUnit.mpr hu (hker.trans (mulVec_zero _).symm))

/-- **Relative Euclidean `ℓ₂` Bauer–Fike perturbation theorem (`mulVec` form)**: over `[RCLike 𝕜]`,
if `IsUnit V`, `A = V * diagonal d * V⁻¹`, `∀ i, d i ≠ 0`, and `(A + E) *ᵥ x = μ • x` (`x ≠ 0`),
then some `i : n` satisfies `‖μ - d i‖ / ‖d i‖ ≤ V.l2CondNumber * ‖A⁻¹ * E‖`. -/
theorem exists_norm_sub_div_norm_le_l2CondNumber_mul_of_mulVec_eq_smul {n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A V E : Matrix n n 𝕜} {d : n → 𝕜} (hV : IsUnit V)
    (hA : A = V * diagonal d * V⁻¹) (hd : ∀ i : n, d i ≠ 0) {x : n → 𝕜} {μ : 𝕜}
    (hEx : (A + E) *ᵥ x = μ • x) (hx : x ≠ 0) :
    ∃ i : n, ‖μ - d i‖ / ‖d i‖ ≤ V.l2CondNumber * ‖A⁻¹ * E‖ := by
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hx
  let : Nonempty n := ⟨i₀⟩
  by_cases hmem : ∃ i : n, μ = d i
  · obtain ⟨i, rfl⟩ := hmem
    refine ⟨i, ?_⟩
    rw [sub_self, norm_zero, zero_div]
    exact mul_nonneg V.l2CondNumber_nonneg (norm_nonneg _)
  push Not at hmem
  have hne : ∀ i : n, μ - d i ≠ 0 := fun i ↦ sub_ne_zero.mpr (hmem i)
  let w : n → 𝕜 := fun i ↦ d i / (μ - d i)
  have hnot := not_isUnit_one_sub_rel_diagonal_inv_mul hV hA hd hEx hx hne
  have hprod : 1 ≤ ‖w‖ * (V.l2CondNumber * ‖A⁻¹ * E‖) := by
    have h1 : 1 ≤ ‖diagonal w * (V⁻¹ * (A⁻¹ * E) * V)‖ :=
      not_lt.mp fun hlt ↦ hnot (isUnit_one_sub_of_norm_lt_one hlt)
    have h2 : ‖diagonal w * (V⁻¹ * (A⁻¹ * E) * V)‖ ≤
        ‖diagonal w‖ * (‖V⁻¹‖ * ‖A⁻¹ * E‖ * ‖V‖) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
        (norm_nonneg _))
    rw [l2_opNorm_diagonal] at h2; rw [l2CondNumber_def]; linarith
  obtain ⟨⟨i, hi⟩, -⟩ := IsGreatest.pi_norm w
  dsimp only [w] at hi
  rw [← hi, norm_div] at hprod
  have hpos : 0 < ‖μ - d i‖ / ‖d i‖ :=
    div_pos (norm_pos_iff.mpr (hne i)) (norm_pos_iff.mpr (hd i))
  rw [← inv_div ‖μ - d i‖ ‖d i‖] at hprod
  exact ⟨i, (one_le_inv_mul₀ hpos).mp hprod⟩

/-- **Relative Euclidean `ℓ₂` Bauer–Fike perturbation theorem (`HasEigenvalue` form)**: over
`[RCLike 𝕜]`, if `IsUnit V`, `A = V * diagonal d * V⁻¹`, and `∀ i, d i ≠ 0`, every eigenvalue `μ`
of `Matrix.toLin' (A + E)` satisfies `‖μ - d i‖ / ‖d i‖ ≤ V.l2CondNumber * ‖A⁻¹ * E‖` for some
`i : n`. -/
theorem exists_norm_sub_div_norm_le_l2CondNumber_mul_of_hasEigenvalue {n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A V E : Matrix n n 𝕜} {d : n → 𝕜} (hV : IsUnit V)
    (hA : A = V * diagonal d * V⁻¹) (hd : ∀ i : n, d i ≠ 0) {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A + E)) μ) :
    ∃ i : n, ‖μ - d i‖ / ‖d i‖ ≤ V.l2CondNumber * ‖A⁻¹ * E‖ :=
  let ⟨_, hx_eig, hx_ne⟩ := hμ.exists_hasEigenvector
  exists_norm_sub_div_norm_le_l2CondNumber_mul_of_mulVec_eq_smul hV hA hd
    (Module.End.mem_eigenspace_iff.mp hx_eig) hx_ne

/-- **Unitary relative Bauer–Fike corollary (`mulVec` form)**: if `V ∈ unitaryGroup n 𝕜`,
`A = V * diagonal d * V⁻¹`, `∀ i, d i ≠ 0`, and `(A + E) *ᵥ x = μ • x` (`x ≠ 0`), then some
`i : n` satisfies `‖μ - d i‖ / ‖d i‖ ≤ ‖A⁻¹ * E‖`. -/
theorem exists_norm_sub_div_norm_le_l2_opNorm_of_mem_unitaryGroup_of_mulVec_eq_smul
    {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A V E : Matrix n n 𝕜} {d : n → 𝕜}
    (hV : V ∈ unitaryGroup n 𝕜) (hA : A = V * diagonal d * V⁻¹) (hd : ∀ i : n, d i ≠ 0)
    {x : n → 𝕜} {μ : 𝕜} (hEx : (A + E) *ᵥ x = μ • x) (hx : x ≠ 0) :
    ∃ i : n, ‖μ - d i‖ / ‖d i‖ ≤ ‖A⁻¹ * E‖ := by
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hx
  let : Nonempty n := ⟨i₀⟩
  have hV_unit : IsUnit V := isUnit_iff_exists_inv.mpr ⟨star V, Unitary.mul_star_self_of_mem hV⟩
  obtain ⟨i, hi⟩ :=
    exists_norm_sub_div_norm_le_l2CondNumber_mul_of_mulVec_eq_smul hV_unit hA hd hEx hx
  rw [l2CondNumber_eq_one_of_mem_unitaryGroup hV, one_mul] at hi
  exact ⟨i, hi⟩

/-- **Unitary relative Bauer–Fike corollary (`HasEigenvalue` form)**: if `V ∈ unitaryGroup n 𝕜`,
`A = V * diagonal d * V⁻¹`, and `∀ i, d i ≠ 0`, every eigenvalue `μ` of `Matrix.toLin' (A + E)`
satisfies `‖μ - d i‖ / ‖d i‖ ≤ ‖A⁻¹ * E‖` for some `i : n`. -/
theorem exists_norm_sub_div_norm_le_l2_opNorm_of_mem_unitaryGroup_of_hasEigenvalue
    {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A V E : Matrix n n 𝕜} {d : n → 𝕜}
    (hV : V ∈ unitaryGroup n 𝕜) (hA : A = V * diagonal d * V⁻¹) (hd : ∀ i : n, d i ≠ 0)
    {μ : 𝕜} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A + E)) μ) :
    ∃ i : n, ‖μ - d i‖ / ‖d i‖ ≤ ‖A⁻¹ * E‖ :=
  let ⟨_, hx_eig, hx_ne⟩ := hμ.exists_hasEigenvector
  exists_norm_sub_div_norm_le_l2_opNorm_of_mem_unitaryGroup_of_mulVec_eq_smul hV hA hd
    (Module.End.mem_eigenspace_iff.mp hx_eig) hx_ne

/-- **Orthogonal-deflated unitary relative Bauer–Fike theorem (`mulVec` form)**: when
`V ∈ unitaryGroup n ℂ`, `A = V * diagonal d * V⁻¹`, `∀ i, d i ≠ 0`, `(A + E) *ᵥ x = μ • x`
(`x ≠ 0`), `(V⁻¹ *ᵥ x) i₀ = 0`, `E *ᵥ (fun r ↦ V r i₀) = 0`, and `‖A⁻¹ * E‖ < 1`, there exists
`i ≠ i₀` such that `‖μ - d i‖ / ‖d i‖ ≤ ‖A⁻¹ * E‖`. -/
theorem exists_norm_sub_div_norm_le_l2_opNorm_of_mem_unitaryGroup_of_perp {n : Type*} [Fintype n]
    [DecidableEq n] {A V E : Matrix n n ℂ} {d : n → ℂ} (hV : V ∈ unitaryGroup n ℂ)
    (hA : A = V * diagonal d * V⁻¹) (hd : ∀ i : n, d i ≠ 0) {x : n → ℂ} {μ : ℂ}
    (hEx : (A + E) *ᵥ x = μ • x) (hx : x ≠ 0) (i₀ : n) (hy0 : (V⁻¹ *ᵥ x) i₀ = 0)
    (_hE_col : E *ᵥ (fun r ↦ V r i₀) = 0) (hlt : ‖A⁻¹ * E‖ < 1) :
    ∃ i : n, i ≠ i₀ ∧ ‖μ - d i‖ / ‖d i‖ ≤ ‖A⁻¹ * E‖ := by
  have h1sub_pos : 0 < 1 - ‖A⁻¹ * E‖ := sub_pos.mpr hlt
  let t : ℝ := max 1 ((‖μ‖ / ‖d i₀‖ + 1) / (1 - ‖A⁻¹ * E‖) + 1)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have ht_lt : (‖μ‖ / ‖d i₀‖ + 1) / (1 - ‖A⁻¹ * E‖) < t :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  let d' : n → ℂ := fun i ↦ if i = i₀ then (t : ℂ) * d i₀ else d i
  let A' : Matrix n n ℂ := V * diagonal d' * V⁻¹
  have hd' : ∀ i : n, d' i ≠ 0 := fun i ↦ by
    by_cases hi : i = i₀ <;> simp [d', hi, hd, ht_pos.ne']
  have hV_unit : IsUnit V := isUnit_iff_exists_inv.mpr ⟨star V, Unitary.mul_star_self_of_mem hV⟩
  have hdetV : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hV_unit
  have hA'x : A' *ᵥ x = A *ᵥ x := by
    dsimp only [A']
    rw [hA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    congr 1; ext i
    by_cases hi : i = i₀
    · subst hi; simp only [mulVec_diagonal, d', ↓reduceIte, hy0, mul_zero]
    · simp only [mulVec_diagonal, d', hi, ↓reduceIte]
  have hA'Ex : (A' + E) *ᵥ x = μ • x := by rw [add_mulVec, hA'x, ← add_mulVec, hEx]
  let c : n → ℂ := fun i ↦ if i = i₀ then ((t⁻¹ : ℝ) : ℂ) else 1
  have hc_norm : ‖c‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    by_cases hi : i = i₀
    · simp only [c, hi, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht_pos)]
      exact inv_le_one_of_one_le₀ ht1
    · simp [c, hi]
  have hA'invE : ‖A'⁻¹ * E‖ ≤ ‖A⁻¹ * E‖ := by
    have hinv : A⁻¹ = V * diagonal (fun i ↦ (d i)⁻¹) * V⁻¹ := hA ▸ inv_conj_diagonal hV_unit hd
    have hinv' : A'⁻¹ = V * diagonal (fun i ↦ (d' i)⁻¹) * V⁻¹ := inv_conj_diagonal hV_unit hd'
    have hd'_inv : (fun i ↦ (d' i)⁻¹) = fun i ↦ c i * (d i)⁻¹ := funext fun i ↦ by
      by_cases hi : i = i₀
      · simp [d', c, hi]; ring
      · simp [d', c, hi]
    have hfac : A'⁻¹ * E = (V * diagonal c * V⁻¹) * (A⁻¹ * E) := by
      rw [hinv', hd'_inv, ← diagonal_mul_diagonal, hinv]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V⁻¹ V _, nonsing_inv_mul V hdetV, Matrix.one_mul]
    have hconj_norm : ‖V * diagonal c * V⁻¹‖ ≤ 1 := by
      rw [Matrix.inv_eq_left_inv (Unitary.star_mul_self_of_mem hV)]
      change ‖((⟨V, hV⟩ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) * diagonal c *
        ((⟨star V, Unitary.star_mem hV⟩ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤ 1
      rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
      exact hc_norm
    rw [hfac]
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hconj_norm (norm_nonneg _)).trans
      (one_mul _).le)
  obtain ⟨i, hi⟩ :=
    exists_norm_sub_div_norm_le_l2_opNorm_of_mem_unitaryGroup_of_mulVec_eq_smul
      hV rfl hd' hA'Ex hx
  have hi_le : ‖μ - d' i‖ / ‖d' i‖ ≤ ‖A⁻¹ * E‖ := hi.trans hA'invE
  have hi_ne : i ≠ i₀ := by
    rintro rfl
    simp only [d', ↓reduceIte] at hi_le
    have hdi_pos : 0 < ‖d i‖ := norm_pos_iff.mpr (hd i)
    have hnorm_den : ‖(t : ℂ) * d i‖ = t * ‖d i‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hrev : t * ‖d i‖ - ‖μ‖ ≤ ‖μ - (t : ℂ) * d i‖ := by
      rw [← hnorm_den, norm_sub_rev μ]; exact norm_sub_norm_le _ _
    rw [hnorm_den, div_le_iff₀ (mul_pos ht_pos hdi_pos)] at hi_le
    have h1 : (1 - ‖A⁻¹ * E‖) * t ≤ ‖μ‖ / ‖d i‖ := (le_div_iff₀ hdi_pos).mpr (by linarith)
    have h2 : ‖μ‖ / ‖d i‖ + 1 < (1 - ‖A⁻¹ * E‖) * t := by
      have hmul := mul_lt_mul_of_pos_left ht_lt h1sub_pos
      rwa [mul_div_cancel₀ _ h1sub_pos.ne'] at hmul
    linarith
  exact ⟨i, hi_ne, by simpa [d', hi_ne] using hi_le⟩

/-- **Orthogonal-deflated unitary relative Bauer–Fike theorem (`HasEigenvalue` form)**: when
`V ∈ unitaryGroup n ℂ`, `A = V * diagonal d * V⁻¹`, `∀ i, d i ≠ 0`, `μ` is an eigenvalue of
`Matrix.toLin' (A + E)` whose eigenvector `x` satisfies `(V⁻¹ *ᵥ x) i₀ = 0`,
`E *ᵥ (fun r ↦ V r i₀) = 0`, and `‖A⁻¹ * E‖ < 1`, there exists `i ≠ i₀` such that
`‖μ - d i‖ / ‖d i‖ ≤ ‖A⁻¹ * E‖`. -/
theorem exists_norm_sub_div_norm_le_l2_opNorm_of_mem_unitaryGroup_of_hasEigenvalue_of_perp
    {n : Type*} [Fintype n] [DecidableEq n] {A V E : Matrix n n ℂ} {d : n → ℂ}
    (hV : V ∈ unitaryGroup n ℂ) (hA : A = V * diagonal d * V⁻¹) (hd : ∀ i : n, d i ≠ 0)
    (i₀ : n) (hE_col : E *ᵥ (fun r ↦ V r i₀) = 0) (hlt : ‖A⁻¹ * E‖ < 1) {μ : ℂ}
    (hμ : ∃ x : n → ℂ, x ≠ 0 ∧ (A + E) *ᵥ x = μ • x ∧ (V⁻¹ *ᵥ x) i₀ = 0) :
    ∃ i : n, i ≠ i₀ ∧ ‖μ - d i‖ / ‖d i‖ ≤ ‖A⁻¹ * E‖ :=
  let ⟨_, hx_ne, hEx, hy0⟩ := hμ
  exists_norm_sub_div_norm_le_l2_opNorm_of_mem_unitaryGroup_of_perp
    hV hA hd hEx hx_ne i₀ hy0 hE_col hlt

end RelativeBauerFike

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 3` coprime `g`-row circulant witness (`g = 2`, `n = 3`) over `ℚ`:
`gRowCirculant 2 ![1, 2, 0]` is `2`-row circulant, differs from `rowCirculant ![1, 2, 0]`,
factors as `gRowCirculantPerm ℚ 3 2 * rowCirculant ![1, 2, 0]`, has orthogonal
`gRowCirculantPerm ℚ 3 2`, fixes the all-ones vector, and is invertible with determinant `-9`. -/
theorem gRowCirculant_fin3_coprime_witness :
    let a : Fin 3 → ℚ := ![1, 2, 0]
    let P : Matrix (Fin 3) (Fin 3) ℚ := gRowCirculantPerm ℚ 3 2
    IsGRowCirculant 2 (gRowCirculant 2 a) ∧ gRowCirculant 2 a ≠ rowCirculant a ∧
      gRowCirculant 2 a = P * rowCirculant a ∧ Pᵀ * P = 1 ∧ P * Pᵀ = 1 ∧
      P *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) ∧ (gRowCirculant 2 a).det = -9 ∧
      IsUnit (gRowCirculant 2 a) := by
  intro a P
  have hmat : gRowCirculant 2 a = Matrix.of ![![(1 : ℚ), 2, 0], ![2, 0, 1], ![0, 1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hne : gRowCirculant 2 a ≠ rowCirculant a := fun h ↦ by
    have h10 := congrFun (congrFun h 1) 0; simp [a] at h10
  have hdet : (gRowCirculant 2 a).det = -9 := by rw [hmat, det_fin_three]; norm_num
  exact ⟨isGRowCirculant_gRowCirculant 2 a, hne, gRowCirculant_eq_perm_mul_rowCirculant 2 a,
    gRowCirculantPerm_transpose_mul_self_of_coprime ℚ (by decide),
    gRowCirculantPerm_mul_transpose_of_coprime ℚ (by decide),
    gRowCirculantPerm_mulVec_const ℚ 3 2, hdet,
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; norm_num)⟩

/-- Concrete `Fin 4` non-coprime `g`-row circulant witness (`g = 2`, `n = 4`) over `ℚ`:
`gRowCirculantPerm ℚ 4 2` still fixes `fun _ ↦ 1` yet fails `Pᵀ * P = 1` and `P * Pᵀ = 1`, and
`gRowCirculant 2 ![2, 1, 0, 0]` is singular (`det = 0`, `¬ IsUnit`) even though
`rowCirculant ![2, 1, 0, 0]` is invertible. -/
theorem gRowCirculant_fin4_noncoprime_witness :
    let a : Fin 4 → ℚ := ![2, 1, 0, 0]
    let P : Matrix (Fin 4) (Fin 4) ℚ := gRowCirculantPerm ℚ 4 2
    ¬ Nat.Coprime 2 4 ∧ P *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) ∧ Pᵀ * P ≠ 1 ∧ P * Pᵀ ≠ 1 ∧
      (gRowCirculant 2 a).det = 0 ∧ ¬ IsUnit (gRowCirculant 2 a) := by
  intro a P
  have hPtP : Pᵀ * P ≠ 1 := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1; simp [P, Matrix.mul_apply, Fin.sum_univ_four] at h11
  have hPPt : P * Pᵀ ≠ 1 := fun h ↦ by
    have h02 := congrFun (congrFun h 0) 2; simp [P, Matrix.mul_apply] at h02
  have hdet0 : (gRowCirculant 2 a).det = 0 :=
    Matrix.det_zero_of_row_eq (by decide : (0 : Fin 4) ≠ 2) (by ext j; fin_cases j <;> decide)
  exact ⟨by decide, gRowCirculantPerm_mulVec_const ℚ 4 2, hPtP, hPPt, hdet0,
    by rw [Matrix.isUnit_iff_isUnit_det, hdet0]; exact not_isUnit_zero⟩

/-- Concrete `Fin 3` reverse-circulant unitary diagonalization witness over `ℂ`: for `m = 1` and
`a = ![2, 1, 0] : Fin 3 → ℝ`, `revCirculantUnitary 1 a` is unitary with zeroth column
`((1 / Real.sqrt 3 : ℝ) : ℂ) • (fun _ ↦ 1)` and conjugates
`PaperLib.Matrix.reversal 3 ℂ * rowCirculant (fun r ↦ (a r : ℂ))` to
`diagonal ![3, (Real.sqrt 3 : ℂ), -(Real.sqrt 3 : ℂ)]`. -/
theorem revCirculant_fin3_unitary_witness :
    let a : Fin 3 → ℝ := ![2, 1, 0]
    let d : Fin 3 → ℂ := ![3, (Real.sqrt 3 : ℂ), -(Real.sqrt 3 : ℂ)]
    revCirculantUnitary 1 a ∈ unitaryGroup (Fin 3) ℂ ∧
      (fun r ↦ revCirculantUnitary 1 a r 0) = ((1 / Real.sqrt 3 : ℝ) : ℂ) • (fun _ ↦ 1) ∧
      revCirculantEigs 1 a = d ∧
      reversal 3 ℂ * rowCirculant (fun r ↦ (a r : ℂ)) =
        revCirculantUnitary 1 a * diagonal d * (revCirculantUnitary 1 a)⁻¹ := by
  intro a d
  have hω3 : dftOmega 3 ^ 3 = 1 := dftOmega_pow_eq_one 3
  have hgeom : 1 + dftOmega 3 + dftOmega 3 ^ 2 = 0 := by
    have hg := (isPrimitiveRoot_dftOmega (n := 3)).geom_sum_eq_zero (by decide : 1 < 3)
    rwa [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      at hg
  have hlam1_norm :
      ‖∑ r : Fin 3, (a r : ℂ) * dftOmega 3 ^ ((r : ℕ) * 1)‖ = Real.sqrt 3 := by
    rw [show (∑ r : Fin 3, (a r : ℂ) * dftOmega 3 ^ ((r : ℕ) * 1)) = 2 + dftOmega 3 by
      simp [a, Fin.sum_univ_three]]
    have hsq_c : ((‖2 + dftOmega 3‖ ^ 2 : ℝ) : ℂ) = 3 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_add, map_ofNat,
        ← Complex.star_def, star_dftOmega]
      have hinv : (dftOmega 3)⁻¹ = dftOmega 3 ^ 2 := by
        rw [← mul_one (dftOmega 3)⁻¹, ← hω3]; field_simp [Complex.exp_ne_zero _]
      rw [hinv, show (2 + dftOmega 3 ^ 2) * (2 + dftOmega 3) =
        3 + 2 * (1 + dftOmega 3 + dftOmega 3 ^ 2) + (dftOmega 3 ^ 3 - 1) by ring, hgeom, hω3]
      norm_num
    have hsq : ‖2 + dftOmega 3‖ ^ 2 = 3 := by exact_mod_cast hsq_c
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hlam1' : ‖∑ r : Fin 3, (a r : ℂ) * dftOmega 3 ^ (r : ℕ)‖ = Real.sqrt 3 := by
    simpa using hlam1_norm
  have heigs : revCirculantEigs 1 a = d := by
    ext q; fin_cases q
    · simp [revCirculantEigs_zero, a, d, Fin.sum_univ_three]; norm_num
    · have h1 := revCirculantEigs_succ_le 1 a 0; simpa [d, hlam1'] using h1
    · have h2 := revCirculantEigs_add_succ 1 a 0; simpa [d, hlam1'] using h2
  have hcol0 : (fun r ↦ revCirculantUnitary 1 a r 0) =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) • (fun _ ↦ 1) := by
    have hc := col_zero_revCirculantUnitary 1 a; norm_num at hc ⊢; exact hc
  exact ⟨revCirculantUnitary_mem_unitaryGroup 1 a, hcol0, heigs,
    by rw [← heigs]; exact reversal_mul_rowCirculant_eq_unitary_conj 1 a⟩

private lemma l2_opNorm_unitary_conj_diag2 {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V ∈ unitaryGroup (Fin 2) ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖V * diagonal ![0, (r : ℂ)] * V⁻¹‖ = r := by
  rw [Matrix.inv_eq_left_inv (Unitary.star_mul_self_of_mem hV)]
  change ‖((⟨V, hV⟩ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
    diagonal ![0, (r : ℂ)] *
    ((⟨star V, Unitary.star_mem hV⟩ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ)‖ = r
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hr).mpr fun i ↦ ?_) ?_
  · fin_cases i <;> [simpa using hr; simp [abs_of_nonneg hr]]
  · have h1 := norm_le_pi_norm ![0, (r : ℂ)] 1; simpa [abs_of_nonneg hr] using h1

/-- Concrete `Fin 2` relative Bauer–Fike witness over `ℂ`: for `V = unitaryDFT 2`, `d = ![1, 4]`,
`A = V * diagonal d * V⁻¹`, and rank-one perturbation
`E = Matrix.of ![![1 / 4, -1 / 4], ![-1 / 4, 1 / 4]]`, we have `V ∈ unitaryGroup (Fin 2) ℂ`,
`‖E‖ = 1 / 2`, `‖A⁻¹ * E‖ = 1 / 8 < 1`, `E *ᵥ col_0(V) = 0`, eigenvector `x = ![1, -1]` with
`(V⁻¹ *ᵥ x) 0 = 0` and `(A + E) *ᵥ x = (9 / 2 : ℂ) • x`, and
`‖(9 / 2 : ℂ) - d 1‖ / ‖d 1‖ = 1 / 8 = ‖A⁻¹ * E‖ < ‖(9 / 2 : ℂ) - d 0‖ / ‖d 0‖`. -/
theorem relativeBauerFike_fin2_witness :
    let V : Matrix (Fin 2) (Fin 2) ℂ := unitaryDFT 2
    let d : Fin 2 → ℂ := ![1, 4]
    let A : Matrix (Fin 2) (Fin 2) ℂ := V * diagonal d * V⁻¹
    let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1 / 4, -1 / 4], ![-1 / 4, 1 / 4]]
    let x : Fin 2 → ℂ := ![1, -1]
    let μ : ℂ := 9 / 2
    V ∈ unitaryGroup (Fin 2) ℂ ∧ ‖E‖ = 1 / 2 ∧ ‖A⁻¹ * E‖ = 1 / 8 ∧
      E *ᵥ (fun r ↦ V r 0) = 0 ∧ (V⁻¹ *ᵥ x) 0 = 0 ∧ (A + E) *ᵥ x = μ • x ∧
      ‖μ - d 1‖ / ‖d 1‖ = 1 / 8 ∧ ‖μ - d 1‖ / ‖d 1‖ ≤ ‖A⁻¹ * E‖ ∧
      ‖A⁻¹ * E‖ < ‖μ - d 0‖ / ‖d 0‖ := by
  intro V d A E x μ
  have hV : V ∈ unitaryGroup (Fin 2) ℂ := unitaryDFT_mem_unitaryGroup 2
  have hV_unit : IsUnit V := isUnit_iff_exists_inv.mpr ⟨star V, Unitary.mul_star_self_of_mem hV⟩
  have hVinv : V⁻¹ = Vᴴ := Matrix.inv_eq_left_inv (unitaryDFT_conjTranspose_mul_unitaryDFT 2)
  have hω2 : dftOmega 2 = -1 := by
    rw [dftOmega_def, show (-2 * Real.pi * Complex.I / (2 : ℕ) : ℂ) = -(Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hs2_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hconj : ∀ v : Fin 2 → ℂ,
      V * diagonal v * V⁻¹ =
        ((1 / 2 : ℂ)) • Matrix.of ![![v 0 + v 1, v 0 - v 1], ![v 0 - v 1, v 0 + v 1]] := by
    intro v; rw [hVinv]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [V, Matrix.mul_apply, Matrix.diagonal_apply, conjTranspose_apply,
        unitaryDFT_apply, hω2, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        mul_zero, mul_ite, map_mul, Complex.star_def, map_pow, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul]
    all_goals (norm_num; ring_nf; rw [hs2_sq]; ring)
  have hE_diag : E = V * diagonal ![0, ((1 / 2 : ℝ) : ℂ)] * V⁻¹ := by
    rw [hconj]; ext i j; fin_cases i <;> fin_cases j <;> simp [E] <;> norm_num
  have hd : ∀ i : Fin 2, d i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [d]
  have hAinvE_diag : A⁻¹ * E = V * diagonal ![0, ((1 / 8 : ℝ) : ℂ)] * V⁻¹ := by
    have hAinv : A⁻¹ = V * diagonal (fun i ↦ (d i)⁻¹) * V⁻¹ := inv_conj_diagonal hV_unit hd
    have hdetV : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hV_unit
    rw [hAinv, hE_diag]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V⁻¹ V _, nonsing_inv_mul V hdetV, Matrix.one_mul,
      ← Matrix.mul_assoc _ (diagonal ![0, ((1 / 2 : ℝ) : ℂ)]), diagonal_mul_diagonal]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [d]; norm_num
  have hAinvE_norm : ‖A⁻¹ * E‖ = 1 / 8 :=
    hAinvE_diag ▸ l2_opNorm_unitary_conj_diag2 hV (by norm_num)
  have hEcol : E *ᵥ (fun r ↦ V r 0) = 0 := by
    ext i
    fin_cases i <;> simp [E, V, unitaryDFT_apply, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hy0 : (V⁻¹ *ᵥ x) 0 = 0 := by
    rw [hVinv]; simp [V, x, unitaryDFT_apply, mulVec, dotProduct, Fin.sum_univ_two]
  have hAE : A + E = V * diagonal ![1, (9 / 2 : ℂ)] * V⁻¹ := by
    dsimp only [A]; rw [hE_diag, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [d]; norm_num
  have hEx : (A + E) *ᵥ x = μ • x := by
    rw [hAE, hconj]; ext i
    fin_cases i <;> simp [x, μ, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hrel1 : ‖μ - d 1‖ / ‖d 1‖ = 1 / 8 := by
    simp only [μ, d, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  exact ⟨hV, hE_diag ▸ l2_opNorm_unitary_conj_diag2 hV (by norm_num), hAinvE_norm, hEcol, hy0, hEx,
    hrel1, by rw [hrel1, hAinvE_norm],
    by rw [hAinvE_norm]; simp only [μ, d, Matrix.cons_val_zero]; norm_num⟩
end Witnesses
end Matrix
