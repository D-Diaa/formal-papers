/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CStarAlgebra.MagicUnitary
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Data.Fintype.BigOperators

/-!
# Orthogonal and Unitary Bistochastic Matrix Groups and Involutive Real Forms

Structure theorems for orthogonal and unitary affine bistochastic matrix groups and twisted real
forms of the unitary group:

1. **All-ones Householder reflection (`Matrix.allOnesHouseholder`)**: an explicit real symmetric
   involutive orthogonal matrix $F \in \mathrm{O}_{n+1}(\mathbb{R})$ mapping the standard basis
   vector $e_0$ to the normalized all-ones vector $(n + 1)^{-1/2}(1, \dots, 1)$.
2. **Bistochastic matrix group isomorphisms (`Matrix.orthogonalLineSumOneMulEquiv`,
   `Matrix.unitaryLineSumOneMulEquiv`)**: conjugation by $F$ identifies the subgroup of
   $(n + 1) \times (n + 1)$ orthogonal (respectively, unitary) matrices having unit row and column
   sums (`Matrix.IsLineSumOne`) with $\mathrm{O}_n(\mathbb{R})$ (respectively,
   $\mathrm{U}_n(\mathbb{C})$).
3. **Symmetric-involution real forms of the unitary group
   (`Matrix.orthogonalConjSymmUnitaryMulEquiv`)**: for any finite index type $\iota$ and real
   symmetric involutive matrix $J \in \mathrm{M}_\iota(\mathbb{R})$ ($J^{\mathsf{T}} = J$,
   $J^2 = I$), Cayley conjugation by $C = \frac{1 + i}{2} I + \frac{1 - i}{2} J_{\mathbb{C}}$
   identifies $\mathrm{O}_\iota(\mathbb{R})$ with the subgroup of unitary matrices $U \in
   \mathrm{U}_\iota(\mathbb{C})$ satisfying $U J_{\mathbb{C}} = J_{\mathbb{C}} \overline{U}$.

## Main declarations

* `Matrix.allOnesHouseholder`, `Matrix.allOnesHouseholder_transpose`,
  `Matrix.allOnesHouseholder_mul_self`, `Matrix.allOnesHouseholder_apply_zero`,
  `Matrix.zero_apply_allOnesHouseholder`: symmetric involutive orthogonal reflection sending $e_0$
  to the normalized all-ones vector.
* `Matrix.orthogonalLineSumOneSubgroup`, `Matrix.unitaryLineSumOneSubgroup`,
  `Matrix.orthogonalLineSumOneMulEquiv`, `Matrix.unitaryLineSumOneMulEquiv`: group isomorphisms
  $B_{n+1} \simeq \mathrm{O}_n(\mathbb{R})$ and $C_{n+1} \simeq \mathrm{U}_n(\mathbb{C})$.
* `Matrix.conjSymmUnitarySubgroup`, `Matrix.orthogonalConjSymmUnitaryMulEquiv`: group isomorphism
  $\mathrm{O}_\iota(\mathbb{R}) \simeq \{U \in \mathrm{U}_\iota(\mathbb{C}) \mid U J =
  J \overline{U}\}$ for any real symmetric involution $J$.
-/

public section

open Finset

namespace Matrix

private lemma map_real_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).map (Algebra.cast : ℝ → ℂ) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma map_real_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    (A * B).map (Algebra.cast : ℝ → ℂ) =
      A.map (Algebra.cast : ℝ → ℂ) * B.map (Algebra.cast : ℝ → ℂ) := by
  ext i k
  simp [Matrix.mul_apply]

private lemma map_real_transpose_eq_conjTranspose {ι : Type*} (A : Matrix ι ι ℝ) :
    A.transpose.map (Algebra.cast : ℝ → ℂ) = (A.map (Algebra.cast : ℝ → ℂ)).conjTranspose := by
  ext i j
  simp [Matrix.conjTranspose_apply]

section HouseholderAndBistochastic

private noncomputable def householderVec (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  if i = 0 then ((n + 1 : ℝ).sqrt)⁻¹ + 1 else ((n + 1 : ℝ).sqrt)⁻¹

private lemma householderVec_zero_pos (n : ℕ) : 0 < householderVec n 0 := by
  have hs : 0 < (n + 1 : ℝ).sqrt := Real.sqrt_pos.mpr (by positivity)
  simp only [householderVec, ↓reduceIte]
  positivity

private lemma householderVec_zero_ne_zero (n : ℕ) : householderVec n 0 ≠ 0 :=
  (householderVec_zero_pos n).ne'

private lemma sum_sq_householderVec (n : ℕ) :
    (∑ j : Fin (n + 1), (householderVec n j) ^ 2) = 2 * householderVec n 0 := by
  have hpos : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
  have hs_ne : (n + 1 : ℝ).sqrt ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : ((n + 1 : ℝ).sqrt) ^ 2 = (n + 1 : ℝ) := Real.sq_sqrt hpos
  rw [Fin.sum_univ_succ]
  have htail : ∀ j : Fin n, householderVec n j.succ = ((n + 1 : ℝ).sqrt)⁻¹ := by
    intro j
    simp [householderVec, Fin.succ_ne_zero]
  simp_rw [htail]
  simp only [householderVec, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hs_ne]
  nlinarith [hsq]

private noncomputable def householderRaw (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    householderVec n i * householderVec n j / householderVec n 0 - if i = j then 1 else 0

private lemma householderRaw_transpose (n : ℕ) :
    (householderRaw n).transpose = householderRaw n := by
  ext i j
  simp only [transpose_apply, householderRaw, of_apply]
  rw [mul_comm (householderVec n j) (householderVec n i)]
  by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma householderRaw_mul_self (n : ℕ) :
    householderRaw n * householderRaw n = 1 := by
  have hw0 : householderVec n 0 ≠ 0 := householderVec_zero_ne_zero n
  ext i k
  simp only [Matrix.mul_apply, householderRaw, of_apply, Matrix.one_apply]
  have hexpand : ∀ j : Fin (n + 1),
      (householderVec n i * householderVec n j / householderVec n 0 -
          if i = j then (1 : ℝ) else 0) *
        (householderVec n j * householderVec n k / householderVec n 0 -
          if j = k then 1 else 0) =
        (householderVec n i * householderVec n k / (householderVec n 0) ^ 2) *
            (householderVec n j) ^ 2 -
          (if j = k then householderVec n i * householderVec n j / householderVec n 0 else 0) -
          (if i = j then householderVec n j * householderVec n k / householderVec n 0 else 0) +
          (if i = j then (1 : ℝ) else 0) * (if j = k then 1 else 0) := by
    intro j
    split_ifs <;> ring
  simp_rw [hexpand]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_sq_householderVec]
  have hs1 :
      (∑ j : Fin (n + 1),
          if j = k then householderVec n i * householderVec n j / householderVec n 0 else 0) =
        householderVec n i * householderVec n k / householderVec n 0 := by
    simp
  have hs2 :
      (∑ j : Fin (n + 1),
          if i = j then householderVec n j * householderVec n k / householderVec n 0 else 0) =
        householderVec n i * householderVec n k / householderVec n 0 := by
    simp
  have hs3 :
      (∑ j : Fin (n + 1), (if i = j then (1 : ℝ) else 0) * (if j = k then 1 else 0)) =
        if i = k then 1 else 0 := by
    rw [sum_eq_single k]
    · by_cases hik : i = k <;> simp [hik]
    · intro j _ hjk
      simp [hjk]
    · intro hmem
      exact False.elim (hmem (mem_univ k))
  rw [hs1, hs2, hs3]
  by_cases hik : i = k <;> simp only [hik, ↓reduceIte] <;> field_simp [hw0] <;> ring

/-- Symmetric involutive orthogonal matrix `F ∈ O_{n+1}(ℝ)` whose `0`-th row and column equal the
normalized all-ones vector `(n + 1)^{-1/2} (1, ..., 1)`. -/
noncomputable def allOnesHouseholder (n : ℕ) : Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  ⟨householderRaw n, by
    rw [Matrix.mem_orthogonalGroup_iff, householderRaw_transpose]
    exact householderRaw_mul_self n⟩

/-- `Matrix.allOnesHouseholder n` is symmetric. -/
@[simp]
theorem allOnesHouseholder_transpose (n : ℕ) :
    (allOnesHouseholder n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).transpose =
      (allOnesHouseholder n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  householderRaw_transpose n

/-- `Matrix.allOnesHouseholder n` is an involution in `O_{n+1}(ℝ)`. -/
@[simp]
theorem allOnesHouseholder_mul_self (n : ℕ) :
    allOnesHouseholder n * allOnesHouseholder n = 1 :=
  Subtype.ext (householderRaw_mul_self n)

private lemma coe_allOnesHouseholder_mul_self (n : ℕ) :
    (allOnesHouseholder n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
      (allOnesHouseholder n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 :=
  householderRaw_mul_self n

/-- Column `0` of `Matrix.allOnesHouseholder n` is constant with value `((n + 1 : ℝ).sqrt)⁻¹`. -/
@[simp]
theorem allOnesHouseholder_apply_zero (n : ℕ) (i : Fin (n + 1)) :
    (allOnesHouseholder n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i 0 =
      ((n + 1 : ℝ).sqrt)⁻¹ := by
  have hw0 : householderVec n 0 ≠ 0 := householderVec_zero_ne_zero n
  change householderVec n i * householderVec n 0 / householderVec n 0 -
      (if i = 0 then (1 : ℝ) else 0) = ((n + 1 : ℝ).sqrt)⁻¹
  rw [mul_div_cancel_right₀ _ hw0]
  by_cases hi : i = 0 <;> simp [householderVec, hi]

/-- Row `0` of `Matrix.allOnesHouseholder n` is constant with value `((n + 1 : ℝ).sqrt)⁻¹`. -/
@[simp]
theorem zero_apply_allOnesHouseholder (n : ℕ) (j : Fin (n + 1)) :
    (allOnesHouseholder n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 j =
      ((n + 1 : ℝ).sqrt)⁻¹ := by
  rw [← allOnesHouseholder_transpose n, transpose_apply, allOnesHouseholder_apply_zero]

/-- Subgroup `B_N ≤ O_N(ℝ)` of orthogonal matrices with unit row and column sums. -/
def orthogonalLineSumOneSubgroup (N : ℕ) : Subgroup (Matrix.orthogonalGroup (Fin N) ℝ) where
  carrier := {U | (U : Matrix (Fin N) (Fin N) ℝ).IsLineSumOne}
  one_mem' := Matrix.isLineSumOne_one
  mul_mem' hU hV := hU.mul hV
  inv_mem' hU := hU.transpose

/-- Membership characterization for `Matrix.orthogonalLineSumOneSubgroup`. -/
@[simp, grind =]
theorem mem_orthogonalLineSumOneSubgroup_iff {N : ℕ} (U : Matrix.orthogonalGroup (Fin N) ℝ) :
    U ∈ orthogonalLineSumOneSubgroup N ↔ (U : Matrix (Fin N) (Fin N) ℝ).IsLineSumOne :=
  Iff.rfl

/-- Subgroup `C_N ≤ U_N(ℂ)` of unitary matrices with unit row and column sums. -/
def unitaryLineSumOneSubgroup (N : ℕ) : Subgroup (Matrix.unitaryGroup (Fin N) ℂ) where
  carrier := {U | (U : Matrix (Fin N) (Fin N) ℂ).IsLineSumOne}
  one_mem' := Matrix.isLineSumOne_one
  mul_mem' hU hV := hU.mul hV
  inv_mem' hU := hU.conjTranspose

/-- Membership characterization for `Matrix.unitaryLineSumOneSubgroup`. -/
@[simp, grind =]
theorem mem_unitaryLineSumOneSubgroup_iff {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    U ∈ unitaryLineSumOneSubgroup N ↔ (U : Matrix (Fin N) (Fin N) ℂ).IsLineSumOne :=
  Iff.rfl

private def diagOneSucc {α : Type*} [Zero α] [One α] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) α) : Matrix (Fin (n + 1)) (Fin (n + 1)) α :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ B i' j') j) i

@[simp]
private lemma diagOneSucc_zero_zero {α : Type*} [Zero α] [One α] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) α) : diagOneSucc B 0 0 = 1 := rfl

@[simp]
private lemma diagOneSucc_zero_succ {α : Type*} [Zero α] [One α] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) α) (j : Fin n) : diagOneSucc B 0 j.succ = 0 := rfl

@[simp]
private lemma diagOneSucc_succ_zero {α : Type*} [Zero α] [One α] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) α) (i : Fin n) : diagOneSucc B i.succ 0 = 0 := rfl

@[simp]
private lemma diagOneSucc_succ_succ {α : Type*} [Zero α] [One α] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) α) (i j : Fin n) : diagOneSucc B i.succ j.succ = B i j := rfl

private lemma diagOneSucc_one {α : Type*} [Zero α] [One α] (n : ℕ) :
    diagOneSucc (1 : Matrix (Fin n) (Fin n) α) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp
  · have hne : (0 : Fin (n + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
    simp [hne]
  · simp [Fin.succ_ne_zero]
  · simp [Matrix.one_apply, Fin.succ_inj]

private lemma diagOneSucc_mul {α : Type*} [Semiring α] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) α) :
    diagOneSucc A * diagOneSucc B = diagOneSucc (A * B) := by
  ext i k
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun k' ↦ ?_) k <;>
    simp [Matrix.mul_apply]

private lemma diagOneSucc_conjTranspose {α : Type*} [Semiring α] [StarRing α] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) α) :
    (diagOneSucc B).conjTranspose = diagOneSucc B.conjTranspose := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

private lemma diagOneSucc_transpose {α : Type*} [Zero α] [One α] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) α) :
    (diagOneSucc B).transpose = diagOneSucc B.transpose := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

private def diagOneOrthogonalHom (n : ℕ) :
    Matrix.orthogonalGroup (Fin n) ℝ →* Matrix.orthogonalGroup (Fin (n + 1)) ℝ where
  toFun B := ⟨diagOneSucc B.1, by
    have hB : B.1 * B.1.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp B.2
    rw [Matrix.mem_orthogonalGroup_iff, diagOneSucc_transpose, diagOneSucc_mul, hB,
      diagOneSucc_one]⟩
  map_one' := Subtype.ext (diagOneSucc_one n)
  map_mul' A B := Subtype.ext (diagOneSucc_mul A.1 B.1).symm

private def diagOneUnitaryHom (n : ℕ) :
    Matrix.unitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup (Fin (n + 1)) ℂ where
  toFun B := ⟨diagOneSucc B.1, by
    have hB : B.1 * B.1.conjTranspose = 1 := by
      have h := (Matrix.mem_unitaryGroup_iff).mp B.2
      rwa [Matrix.star_eq_conjTranspose] at h
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, diagOneSucc_conjTranspose,
      diagOneSucc_mul, hB, diagOneSucc_one]⟩
  map_one' := Subtype.ext (diagOneSucc_one n)
  map_mul' A B := Subtype.ext (diagOneSucc_mul A.1 B.1).symm

private lemma householder_conj_isLineSumOne_real {n : ℕ}
    (B : Matrix.orthogonalGroup (Fin n) ℝ) :
    ((allOnesHouseholder n * diagOneOrthogonalHom n B * allOnesHouseholder n :
        Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).IsLineSumOne := by
  let F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := allOnesHouseholder n
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := diagOneSucc B.1
  have hu : ((n + 1 : ℝ).sqrt)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  have hFsq : F * F = 1 := coe_allOnesHouseholder_mul_self n
  rw [Matrix.isLineSumOne_iff]
  change (∀ i, ∑ j, (F * M * F) i j = 1) ∧ ∀ k, ∑ i, (F * M * F) i k = 1
  refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
  · apply mul_right_cancel₀ hu
    rw [one_mul, sum_mul]
    have hmulF : (∑ j : Fin (n + 1), (F * M * F) i j * ((n + 1 : ℝ).sqrt)⁻¹) =
        ((F * M * F) * F) i 0 := by
      simp [Matrix.mul_apply, F, allOnesHouseholder_apply_zero]
    have hassoc : (F * M * F) * F = F * M := by
      rw [mul_assoc (F * M) F F, hFsq, mul_one]
    rw [hmulF, hassoc, Matrix.mul_apply, Fin.sum_univ_succ]
    simp [F, M, allOnesHouseholder_apply_zero]
  · apply mul_left_cancel₀ hu
    rw [mul_one, mul_sum]
    have hFmul : (∑ i : Fin (n + 1), ((n + 1 : ℝ).sqrt)⁻¹ * (F * M * F) i k) =
        (F * (F * M * F)) 0 k := by
      simp [Matrix.mul_apply, F, zero_apply_allOnesHouseholder]
    have hassoc : F * (F * M * F) = M * F := by
      calc
        F * (F * M * F) = ((F * F) * M) * F := by simp only [mul_assoc]
        _ = M * F := by rw [hFsq, one_mul]
    rw [hFmul, hassoc, Matrix.mul_apply, Fin.sum_univ_succ]
    simp [F, M, zero_apply_allOnesHouseholder]

private noncomputable def allOnesHouseholderUnitary (n : ℕ) :
    Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  ⟨(allOnesHouseholder n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).map (Algebra.cast : ℝ → ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      ← map_real_transpose_eq_conjTranspose, allOnesHouseholder_transpose, ← map_real_mul,
      coe_allOnesHouseholder_mul_self, map_real_one]⟩

private lemma coe_allOnesHouseholderUnitary_mul_self (n : ℕ) :
    (allOnesHouseholderUnitary n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
      (allOnesHouseholderUnitary n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 1 := by
  change (allOnesHouseholder n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).map (Algebra.cast : ℝ → ℂ) *
    (allOnesHouseholder n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).map (Algebra.cast : ℝ → ℂ) = 1
  rw [← map_real_mul, coe_allOnesHouseholder_mul_self, map_real_one]

private lemma allOnesHouseholderUnitary_mul_self (n : ℕ) :
    allOnesHouseholderUnitary n * allOnesHouseholderUnitary n = 1 :=
  Subtype.ext (coe_allOnesHouseholderUnitary_mul_self n)

private lemma allOnesHouseholderUnitary_apply_zero (n : ℕ) (i : Fin (n + 1)) :
    (allOnesHouseholderUnitary n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0 =
      ((((n + 1 : ℝ).sqrt)⁻¹ : ℝ) : ℂ) := by
  change (((allOnesHouseholder n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i 0 : ℝ) : ℂ) = _
  rw [allOnesHouseholder_apply_zero]

private lemma zero_apply_allOnesHouseholderUnitary (n : ℕ) (j : Fin (n + 1)) :
    (allOnesHouseholderUnitary n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 0 j =
      ((((n + 1 : ℝ).sqrt)⁻¹ : ℝ) : ℂ) := by
  change (((allOnesHouseholder n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 j : ℝ) : ℂ) = _
  rw [zero_apply_allOnesHouseholder]

private lemma householder_conj_isLineSumOne_complex {n : ℕ}
    (B : Matrix.unitaryGroup (Fin n) ℂ) :
    ((allOnesHouseholderUnitary n * diagOneUnitaryHom n B * allOnesHouseholderUnitary n :
        Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).IsLineSumOne := by
  let F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := allOnesHouseholderUnitary n
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := diagOneSucc B.1
  let u : ℂ := (((n + 1 : ℝ).sqrt)⁻¹ : ℝ)
  have hu_re : ((n + 1 : ℝ).sqrt)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr hu_re
  have hFsq : F * F = 1 := coe_allOnesHouseholderUnitary_mul_self n
  have hFcol : ∀ i, F i 0 = u := allOnesHouseholderUnitary_apply_zero n
  have hFrow : ∀ j, F 0 j = u := zero_apply_allOnesHouseholderUnitary n
  rw [Matrix.isLineSumOne_iff]
  change (∀ i, ∑ j, (F * M * F) i j = 1) ∧ ∀ k, ∑ i, (F * M * F) i k = 1
  refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
  · apply mul_right_cancel₀ hu
    rw [one_mul, sum_mul]
    have hmulF : (∑ j : Fin (n + 1), (F * M * F) i j * u) = ((F * M * F) * F) i 0 := by
      simp [Matrix.mul_apply, hFcol]
    have hassoc : (F * M * F) * F = F * M := by
      rw [mul_assoc (F * M) F F, hFsq, mul_one]
    rw [hmulF, hassoc, Matrix.mul_apply, Fin.sum_univ_succ]
    simp [M, hFcol]
  · apply mul_left_cancel₀ hu
    rw [mul_one, mul_sum]
    have hFmul : (∑ i : Fin (n + 1), u * (F * M * F) i k) = (F * (F * M * F)) 0 k := by
      simp [Matrix.mul_apply, hFrow]
    have hassoc : F * (F * M * F) = M * F := by
      calc
        F * (F * M * F) = ((F * F) * M) * F := by simp only [mul_assoc]
        _ = M * F := by rw [hFsq, one_mul]
    rw [hFmul, hassoc, Matrix.mul_apply, Fin.sum_univ_succ]
    simp [M, hFrow]

/-- Canonical group isomorphism `O_n(ℝ) ≃* B_{n+1}` onto the real bistochastic orthogonal matrix
subgroup `Matrix.orthogonalLineSumOneSubgroup (n + 1)` via conjugation by
`Matrix.allOnesHouseholder n`. -/
noncomputable def orthogonalLineSumOneMulEquiv (n : ℕ) :
    Matrix.orthogonalGroup (Fin n) ℝ ≃* orthogonalLineSumOneSubgroup (n + 1) := by
  let embed : Matrix.orthogonalGroup (Fin n) ℝ →* orthogonalLineSumOneSubgroup (n + 1) :=
    { toFun := fun B ↦
        ⟨allOnesHouseholder n * diagOneOrthogonalHom n B * allOnesHouseholder n,
          householder_conj_isLineSumOne_real B⟩
      map_one' := by
        apply Subtype.ext
        change allOnesHouseholder n * diagOneOrthogonalHom n 1 * allOnesHouseholder n = 1
        rw [map_one, mul_one, allOnesHouseholder_mul_self]
      map_mul' := fun A B ↦ by
        apply Subtype.ext
        change allOnesHouseholder n * diagOneOrthogonalHom n (A * B) * allOnesHouseholder n =
          (allOnesHouseholder n * diagOneOrthogonalHom n A * allOnesHouseholder n) *
            (allOnesHouseholder n * diagOneOrthogonalHom n B * allOnesHouseholder n)
        rw [map_mul]
        calc
          allOnesHouseholder n * (diagOneOrthogonalHom n A * diagOneOrthogonalHom n B) *
              allOnesHouseholder n
              = allOnesHouseholder n * diagOneOrthogonalHom n A *
                  (allOnesHouseholder n * allOnesHouseholder n) *
                  diagOneOrthogonalHom n B * allOnesHouseholder n := by
                rw [allOnesHouseholder_mul_self, mul_one]
                simp only [mul_assoc]
          _ = (allOnesHouseholder n * diagOneOrthogonalHom n A * allOnesHouseholder n) *
                (allOnesHouseholder n * diagOneOrthogonalHom n B * allOnesHouseholder n) := by
                simp only [mul_assoc] }
  refine MulEquiv.ofBijective embed ⟨?_, ?_⟩
  · intro A B hAB
    have hval : allOnesHouseholder n * diagOneOrthogonalHom n A * allOnesHouseholder n =
        allOnesHouseholder n * diagOneOrthogonalHom n B * allOnesHouseholder n :=
      congrArg Subtype.val hAB
    have hconj : diagOneOrthogonalHom n A = diagOneOrthogonalHom n B := by
      calc
        diagOneOrthogonalHom n A
            = (allOnesHouseholder n * allOnesHouseholder n) * diagOneOrthogonalHom n A *
                (allOnesHouseholder n * allOnesHouseholder n) := by
              rw [allOnesHouseholder_mul_self, one_mul, mul_one]
        _ = allOnesHouseholder n *
              (allOnesHouseholder n * diagOneOrthogonalHom n A * allOnesHouseholder n) *
              allOnesHouseholder n := by simp only [mul_assoc]
        _ = allOnesHouseholder n *
              (allOnesHouseholder n * diagOneOrthogonalHom n B * allOnesHouseholder n) *
              allOnesHouseholder n := by rw [hval]
        _ = (allOnesHouseholder n * allOnesHouseholder n) * diagOneOrthogonalHom n B *
              (allOnesHouseholder n * allOnesHouseholder n) := by simp only [mul_assoc]
        _ = diagOneOrthogonalHom n B := by rw [allOnesHouseholder_mul_self, one_mul, mul_one]
    apply Subtype.ext
    ext i j
    have hij := congrFun (congrFun (congrArg Subtype.val hconj) i.succ) j.succ
    simpa [diagOneOrthogonalHom] using hij
  · rintro ⟨U, hU⟩
    let Fmat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := allOnesHouseholder n
    let M : Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
      allOnesHouseholder n * U * allOnesHouseholder n
    have hcol0 : ∀ p : Fin (n + 1), M.1 p 0 = if p = 0 then 1 else 0 := by
      intro p
      have hcalc : M.1 p 0 = (Fmat * Fmat) p 0 := by
        change (∑ j, (Fmat * U.1) p j * Fmat j 0) = (Fmat * Fmat) p 0
        simp only [Matrix.mul_apply, Fmat, allOnesHouseholder_apply_zero, sum_mul, mul_assoc]
        rw [sum_comm]
        have hinner : ∀ k, (∑ j,
            (allOnesHouseholder n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) p k *
            (U.1 k j * ((n + 1 : ℝ).sqrt)⁻¹)) =
            (allOnesHouseholder n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) p k *
            ((n + 1 : ℝ).sqrt)⁻¹ := by
          intro k
          rw [← mul_sum, ← sum_mul, hU.row_sum k, one_mul]
        simp_rw [hinner]
      rw [hcalc, coe_allOnesHouseholder_mul_self, Matrix.one_apply]
    have hrow0 : ∀ j : Fin n, M.1 0 j.succ = 0 := by
      intro j
      have horth := congrFun (congrFun
        ((Matrix.mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ).mp M.2) 0) j.succ
      rw [Matrix.mul_apply, Fin.sum_univ_succ] at horth
      have hne : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simpa [transpose_apply, hcol0, Matrix.one_apply, Fin.succ_ne_zero, hne] using horth
    let Bmat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ M.1 i.succ j.succ
    have hM_eq : M.1 = diagOneSucc Bmat := by
      ext p q
      refine Fin.cases ?_ (fun i' ↦ ?_) p <;> refine Fin.cases ?_ (fun j' ↦ ?_) q
      · simpa using hcol0 0
      · simpa using hrow0 j'
      · simpa [Fin.succ_ne_zero] using hcol0 i'.succ
      · rfl
    have hB_orth : Bmat ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      have hM_orth := (Matrix.mem_orthogonalGroup_iff (Fin (n + 1)) ℝ).mp M.2
      rw [hM_eq, diagOneSucc_transpose, diagOneSucc_mul] at hM_orth
      ext i j
      have hij := congrFun (congrFun hM_orth i.succ) j.succ
      simpa [Matrix.one_apply, Fin.succ_inj] using hij
    let B : Matrix.orthogonalGroup (Fin n) ℝ := ⟨Bmat, hB_orth⟩
    have hdiag_eq : diagOneOrthogonalHom n B = M := Subtype.ext hM_eq.symm
    refine ⟨B, Subtype.ext ?_⟩
    change allOnesHouseholder n * diagOneOrthogonalHom n B * allOnesHouseholder n = U
    rw [hdiag_eq]
    calc
      allOnesHouseholder n * (allOnesHouseholder n * U * allOnesHouseholder n) *
          allOnesHouseholder n
          = (allOnesHouseholder n * allOnesHouseholder n) * U *
              (allOnesHouseholder n * allOnesHouseholder n) := by simp only [mul_assoc]
      _ = U := by rw [allOnesHouseholder_mul_self, one_mul, mul_one]

/-- Canonical group isomorphism `U_n(ℂ) ≃* C_{n+1}` onto the complex bistochastic unitary matrix
subgroup `Matrix.unitaryLineSumOneSubgroup (n + 1)` via conjugation by `Matrix.allOnesHouseholder n`
extended to `ℂ`. -/
noncomputable def unitaryLineSumOneMulEquiv (n : ℕ) :
    Matrix.unitaryGroup (Fin n) ℂ ≃* unitaryLineSumOneSubgroup (n + 1) := by
  let embed : Matrix.unitaryGroup (Fin n) ℂ →* unitaryLineSumOneSubgroup (n + 1) :=
    { toFun := fun B ↦
        ⟨allOnesHouseholderUnitary n * diagOneUnitaryHom n B * allOnesHouseholderUnitary n,
          householder_conj_isLineSumOne_complex B⟩
      map_one' := by
        apply Subtype.ext
        change allOnesHouseholderUnitary n * diagOneUnitaryHom n 1 *
          allOnesHouseholderUnitary n = 1
        rw [map_one, mul_one, allOnesHouseholderUnitary_mul_self]
      map_mul' := fun A B ↦ by
        apply Subtype.ext
        change allOnesHouseholderUnitary n * diagOneUnitaryHom n (A * B) *
            allOnesHouseholderUnitary n =
          (allOnesHouseholderUnitary n * diagOneUnitaryHom n A * allOnesHouseholderUnitary n) *
            (allOnesHouseholderUnitary n * diagOneUnitaryHom n B * allOnesHouseholderUnitary n)
        rw [map_mul]
        calc
          allOnesHouseholderUnitary n * (diagOneUnitaryHom n A * diagOneUnitaryHom n B) *
              allOnesHouseholderUnitary n
              = allOnesHouseholderUnitary n * diagOneUnitaryHom n A *
                  (allOnesHouseholderUnitary n * allOnesHouseholderUnitary n) *
                  diagOneUnitaryHom n B * allOnesHouseholderUnitary n := by
                rw [allOnesHouseholderUnitary_mul_self, mul_one]
                simp only [mul_assoc]
          _ = (allOnesHouseholderUnitary n * diagOneUnitaryHom n A * allOnesHouseholderUnitary n) *
                (allOnesHouseholderUnitary n * diagOneUnitaryHom n B *
                  allOnesHouseholderUnitary n) := by simp only [mul_assoc] }
  refine MulEquiv.ofBijective embed ⟨?_, ?_⟩
  · intro A B hAB
    have hval : allOnesHouseholderUnitary n * diagOneUnitaryHom n A * allOnesHouseholderUnitary n =
        allOnesHouseholderUnitary n * diagOneUnitaryHom n B * allOnesHouseholderUnitary n :=
      congrArg Subtype.val hAB
    have hconj : diagOneUnitaryHom n A = diagOneUnitaryHom n B := by
      calc
        diagOneUnitaryHom n A
            = (allOnesHouseholderUnitary n * allOnesHouseholderUnitary n) * diagOneUnitaryHom n A *
                (allOnesHouseholderUnitary n * allOnesHouseholderUnitary n) := by
              rw [allOnesHouseholderUnitary_mul_self, one_mul, mul_one]
        _ = allOnesHouseholderUnitary n *
              (allOnesHouseholderUnitary n * diagOneUnitaryHom n A * allOnesHouseholderUnitary n) *
              allOnesHouseholderUnitary n := by simp only [mul_assoc]
        _ = allOnesHouseholderUnitary n *
              (allOnesHouseholderUnitary n * diagOneUnitaryHom n B * allOnesHouseholderUnitary n) *
              allOnesHouseholderUnitary n := by rw [hval]
        _ = (allOnesHouseholderUnitary n * allOnesHouseholderUnitary n) * diagOneUnitaryHom n B *
              (allOnesHouseholderUnitary n * allOnesHouseholderUnitary n) := by
              simp only [mul_assoc]
        _ = diagOneUnitaryHom n B := by
              rw [allOnesHouseholderUnitary_mul_self, one_mul, mul_one]
    apply Subtype.ext
    ext i j
    have hij := congrFun (congrFun (congrArg Subtype.val hconj) i.succ) j.succ
    simpa [diagOneUnitaryHom] using hij
  · rintro ⟨U, hU⟩
    let Fmat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := allOnesHouseholderUnitary n
    let M : Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
      allOnesHouseholderUnitary n * U * allOnesHouseholderUnitary n
    have hcol0 : ∀ p : Fin (n + 1), M.1 p 0 = if p = 0 then 1 else 0 := by
      intro p
      have hcalc : M.1 p 0 = (Fmat * Fmat) p 0 := by
        change (∑ j, (Fmat * U.1) p j * Fmat j 0) = (Fmat * Fmat) p 0
        simp only [Matrix.mul_apply, Fmat, allOnesHouseholderUnitary_apply_zero, sum_mul, mul_assoc]
        rw [sum_comm]
        have hinner : ∀ k, (∑ j,
            (allOnesHouseholderUnitary n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) p k *
            (U.1 k j * ((((n + 1 : ℝ).sqrt)⁻¹ : ℝ) : ℂ))) =
            (allOnesHouseholderUnitary n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) p k *
            ((((n + 1 : ℝ).sqrt)⁻¹ : ℝ) : ℂ) := by
          intro k
          rw [← mul_sum, ← sum_mul, hU.row_sum k, one_mul]
        simp_rw [hinner]
      rw [hcalc, coe_allOnesHouseholderUnitary_mul_self, Matrix.one_apply]
    have hrow0 : ∀ j : Fin n, M.1 0 j.succ = 0 := by
      intro j
      have hunit : M.1.conjTranspose * M.1 = 1 := by
        have h := Matrix.mem_unitaryGroup_iff'.mp M.2
        rwa [Matrix.star_eq_conjTranspose] at h
      have hij := congrFun (congrFun hunit 0) j.succ
      rw [Matrix.mul_apply, Fin.sum_univ_succ] at hij
      have hne : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simpa [conjTranspose_apply, hcol0, Matrix.one_apply, Fin.succ_ne_zero, hne] using hij
    let Bmat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ M.1 i.succ j.succ
    have hM_eq : M.1 = diagOneSucc Bmat := by
      ext p q
      refine Fin.cases ?_ (fun i' ↦ ?_) p <;> refine Fin.cases ?_ (fun j' ↦ ?_) q
      · simpa using hcol0 0
      · simpa using hrow0 j'
      · simpa [Fin.succ_ne_zero] using hcol0 i'.succ
      · rfl
    have hB_unit : Bmat ∈ Matrix.unitaryGroup (Fin n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      have hM_unit : M.1 * M.1.conjTranspose = 1 := by
        have h := Matrix.mem_unitaryGroup_iff.mp M.2
        rwa [Matrix.star_eq_conjTranspose] at h
      rw [hM_eq, diagOneSucc_conjTranspose, diagOneSucc_mul] at hM_unit
      ext i j
      have hij := congrFun (congrFun hM_unit i.succ) j.succ
      simpa [Matrix.one_apply, Fin.succ_inj] using hij
    let B : Matrix.unitaryGroup (Fin n) ℂ := ⟨Bmat, hB_unit⟩
    have hdiag_eq : diagOneUnitaryHom n B = M := Subtype.ext hM_eq.symm
    refine ⟨B, Subtype.ext ?_⟩
    change allOnesHouseholderUnitary n * diagOneUnitaryHom n B * allOnesHouseholderUnitary n = U
    rw [hdiag_eq]
    calc
      allOnesHouseholderUnitary n *
          (allOnesHouseholderUnitary n * U * allOnesHouseholderUnitary n) *
          allOnesHouseholderUnitary n
          = (allOnesHouseholderUnitary n * allOnesHouseholderUnitary n) * U *
              (allOnesHouseholderUnitary n * allOnesHouseholderUnitary n) := by
            simp only [mul_assoc]
      _ = U := by rw [allOnesHouseholderUnitary_mul_self, one_mul, mul_one]

end HouseholderAndBistochastic

section ConjSymmUnitary

private lemma map_star_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i k
  simp [Matrix.mul_apply]

private lemma smul_one_add_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₁ y₁ x₂ y₂ : ℂ) (M : Matrix ι ι ℂ) (hM : M * M = 1) :
    (x₁ • (1 : Matrix ι ι ℂ) + y₁ • M) * (x₂ • (1 : Matrix ι ι ℂ) + y₂ • M) =
      (x₁ * x₂ + y₁ * y₂) • (1 : Matrix ι ι ℂ) + (x₁ * y₂ + y₁ * x₂) • M := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hM]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Subgroup of `U_ι(ℂ)` consisting of unitary matrices `U` satisfying `U * J_ℂ = J_ℂ * Ū` for a
real symmetric involutive matrix `J : Matrix ι ι ℝ`. -/
def conjSymmUnitarySubgroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Matrix ι ι ℝ) (hJ_symm : J.transpose = J) (hJ_sq : J * J = 1) :
    Subgroup (Matrix.unitaryGroup ι ℂ) where
  carrier := {U | (U : Matrix ι ι ℂ) * J.map (Algebra.cast : ℝ → ℂ) =
    J.map (Algebra.cast : ℝ → ℂ) * (U : Matrix ι ι ℂ).map star}
  one_mem' := by
    change (1 : Matrix ι ι ℂ) * J.map (Algebra.cast : ℝ → ℂ) =
      J.map (Algebra.cast : ℝ → ℂ) * (1 : Matrix ι ι ℂ).map star
    have h1 : (1 : Matrix ι ι ℂ).map star = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [h1, one_mul, mul_one]
  mul_mem' {U V} hU hV := by
    change (U.1 * V.1) * J.map (Algebra.cast : ℝ → ℂ) =
      J.map (Algebra.cast : ℝ → ℂ) * (U.1 * V.1).map star
    rw [mul_assoc, hV, ← mul_assoc, hU, mul_assoc, map_star_mul]
  inv_mem' {U} hU := by
    let Jℂ : Matrix ι ι ℂ := J.map (Algebra.cast : ℝ → ℂ)
    have hJℂ_sq : Jℂ * Jℂ = 1 := by
      change J.map (Algebra.cast : ℝ → ℂ) * J.map (Algebra.cast : ℝ → ℂ) = 1
      rw [← map_real_mul, hJ_sq, map_real_one]
    have hJℂ_ct : Jℂ.conjTranspose = Jℂ := by
      change (J.map (Algebra.cast : ℝ → ℂ)).conjTranspose = J.map (Algebra.cast : ℝ → ℂ)
      rw [← map_real_transpose_eq_conjTranspose, hJ_symm]
    change U.1.conjTranspose * Jℂ = Jℂ * (U.1.conjTranspose).map star
    have hct := congrArg Matrix.conjTranspose hU
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hJℂ_ct] at hct
    have hmap_ct : (U.1.map star).conjTranspose = U.1.transpose := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    have hct_map : (U.1.conjTranspose).map star = U.1.transpose := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    rw [hmap_ct] at hct
    rw [hct_map]
    calc
      U.1.conjTranspose * Jℂ
          = (Jℂ * Jℂ) * U.1.conjTranspose * Jℂ := by rw [hJℂ_sq, one_mul]
      _ = Jℂ * (Jℂ * U.1.conjTranspose) * Jℂ := by simp only [mul_assoc]
      _ = Jℂ * (U.1.transpose * Jℂ) * Jℂ := by rw [hct]
      _ = Jℂ * U.1.transpose * (Jℂ * Jℂ) := by simp only [mul_assoc]
      _ = Jℂ * U.1.transpose := by rw [hJℂ_sq, mul_one]

/-- Membership characterization for `Matrix.conjSymmUnitarySubgroup`. -/
@[simp, grind =]
theorem mem_conjSymmUnitarySubgroup_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Matrix ι ι ℝ} (hJ_symm : J.transpose = J) (hJ_sq : J * J = 1)
    (U : Matrix.unitaryGroup ι ℂ) :
    U ∈ conjSymmUnitarySubgroup J hJ_symm hJ_sq ↔
      (U : Matrix ι ι ℂ) * J.map (Algebra.cast : ℝ → ℂ) =
        J.map (Algebra.cast : ℝ → ℂ) * (U : Matrix ι ι ℂ).map star :=
  Iff.rfl

/-- Canonical group isomorphism `O_ι(ℝ) ≃* conjSymmUnitarySubgroup J hJ_symm hJ_sq` identifying
the real orthogonal group with `{U ∈ U_ι(ℂ) | U * J_ℂ = J_ℂ * Ū}` via Cayley conjugation
`W ↦ Cᴴ * W_ℂ * C` where `C = ((1 + i)/2) I + ((1 - i)/2) J_ℂ`. -/
noncomputable def orthogonalConjSymmUnitaryMulEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Matrix ι ι ℝ} (hJ_symm : J.transpose = J) (hJ_sq : J * J = 1) :
    Matrix.orthogonalGroup ι ℝ ≃* conjSymmUnitarySubgroup J hJ_symm hJ_sq := by
  let Jℂ : Matrix ι ι ℂ := J.map (Algebra.cast : ℝ → ℂ)
  have hJℂ_sq : Jℂ * Jℂ = 1 := by
    change J.map (Algebra.cast : ℝ → ℂ) * J.map (Algebra.cast : ℝ → ℂ) = 1
    rw [← map_real_mul, hJ_sq, map_real_one]
  have hJℂ_ct : Jℂ.conjTranspose = Jℂ := by
    change (J.map (Algebra.cast : ℝ → ℂ)).conjTranspose = J.map (Algebra.cast : ℝ → ℂ)
    rw [← map_real_transpose_eq_conjTranspose, hJ_symm]
  let a : ℂ := (1 + Complex.I) / 2
  let b : ℂ := (1 - Complex.I) / 2
  have ha_star : star a = b := by simp [a, b]; ring
  have hb_star : star b = a := by simp [a, b]
  have hab_norm : a * b + b * a = 1 := by
    simp [a, b]
    ring_nf
    simp
    norm_num
  have hab_cross : a * a + b * b = 0 := by
    simp [a, b]
    ring_nf
    simp
  let Cmat : Matrix ι ι ℂ := a • (1 : Matrix ι ι ℂ) + b • Jℂ
  let Cct : Matrix ι ι ℂ := b • (1 : Matrix ι ι ℂ) + a • Jℂ
  have hC_ct : Cmat.conjTranspose = Cct := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hJℂ_ct, ha_star, hb_star]
  have hC_bar : Cmat.map star = Cct := by
    ext i j
    change star (Cmat i j) = Cct i j
    by_cases hij : i = j <;> simp [Cmat, Cct, Jℂ, hij, star_add, star_mul, ha_star, hb_star] <;>
      ring
  have hCct_bar : Cct.map star = Cmat := by
    ext i j
    change star (Cct i j) = Cmat i j
    by_cases hij : i = j <;> simp [Cmat, Cct, Jℂ, hij, star_add, star_mul, ha_star, hb_star] <;>
      ring
  have hC_mul_Cct : Cmat * Cct = 1 := by
    rw [smul_one_add_mul a b b a Jℂ hJℂ_sq, hab_norm, hab_cross, one_smul, zero_smul, add_zero]
  have hCct_mul_C : Cct * Cmat = 1 := by
    rw [smul_one_add_mul b a a b Jℂ hJℂ_sq, add_comm (b * a) (a * b), hab_norm,
      add_comm (b * b) (a * a), hab_cross, one_smul, zero_smul, add_zero]
  have hC_sq : Cmat * Cmat = Jℂ := by
    rw [smul_one_add_mul a b a b Jℂ hJℂ_sq, hab_cross, hab_norm, zero_smul, one_smul, zero_add]
  have hCct_sq : Cct * Cct = Jℂ := by
    rw [smul_one_add_mul b a b a Jℂ hJℂ_sq, add_comm (b * b) (a * a), hab_cross,
      add_comm (b * a) (a * b), hab_norm, zero_smul, one_smul, zero_add]
  let C : Matrix.unitaryGroup ι ℂ :=
    ⟨Cmat, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hC_ct]
      exact hC_mul_Cct⟩
  let Cin : Matrix.unitaryGroup ι ℂ :=
    ⟨Cct, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      have hCct_ct : Cct.conjTranspose = Cmat := by
        rw [← hC_ct, Matrix.conjTranspose_conjTranspose]
      rw [hCct_ct]
      exact hCct_mul_C⟩
  have hC_Cin : C * Cin = 1 := Subtype.ext hC_mul_Cct
  have hCin_C : Cin * C = 1 := Subtype.ext hCct_mul_C
  have hCmat_J : Cmat * Jℂ = Cct := by
    rw [← hCct_sq, ← mul_assoc, hC_mul_Cct, one_mul]
  have hJ_Cmat : Jℂ * Cmat = Cct := by
    rw [← hCct_sq, mul_assoc, hCct_mul_C, mul_one]
  let realToUnitary : Matrix.orthogonalGroup ι ℝ →* Matrix.unitaryGroup ι ℂ :=
    { toFun := fun W ↦ ⟨W.1.map (Algebra.cast : ℝ → ℂ), by
        have horth : W.1 * W.1.transpose = 1 := (Matrix.mem_orthogonalGroup_iff ι ℝ).mp W.2
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          ← map_real_transpose_eq_conjTranspose, ← map_real_mul, horth, map_real_one]⟩
      map_one' := Subtype.ext map_real_one
      map_mul' := fun W₁ W₂ ↦ Subtype.ext (map_real_mul W₁.1 W₂.1) }
  let embed : Matrix.orthogonalGroup ι ℝ →* conjSymmUnitarySubgroup J hJ_symm hJ_sq :=
    { toFun := fun W ↦
        ⟨Cin * realToUnitary W * C, by
          rw [mem_conjSymmUnitarySubgroup_iff]
          have hW_bar : (realToUnitary W).1.map star = (realToUnitary W).1 := by
            ext i j
            simp [realToUnitary]
          change (Cct * (realToUnitary W).1 * Cmat) * Jℂ =
            Jℂ * (Cct * (realToUnitary W).1 * Cmat).map star
          rw [map_star_mul, map_star_mul, hCct_bar, hW_bar, hC_bar]
          calc
            (Cct * (realToUnitary W).1 * Cmat) * Jℂ
                = Cct * (realToUnitary W).1 * (Cmat * Jℂ) := by simp only [mul_assoc]
            _ = Cct * (realToUnitary W).1 * Cct := by rw [hCmat_J]
            _ = (Jℂ * Cmat) * (realToUnitary W).1 * Cct := by rw [hJ_Cmat]
            _ = Jℂ * (Cmat * (realToUnitary W).1 * Cct) := by simp only [mul_assoc]⟩
      map_one' := by
        apply Subtype.ext
        change Cin * realToUnitary 1 * C = 1
        rw [map_one, mul_one, hCin_C]
      map_mul' := fun W₁ W₂ ↦ by
        apply Subtype.ext
        change Cin * realToUnitary (W₁ * W₂) * C =
          (Cin * realToUnitary W₁ * C) * (Cin * realToUnitary W₂ * C)
        rw [map_mul]
        calc
          Cin * (realToUnitary W₁ * realToUnitary W₂) * C
              = Cin * realToUnitary W₁ * (C * Cin) * realToUnitary W₂ * C := by
                rw [hC_Cin, mul_one]; simp only [mul_assoc]
          _ = (Cin * realToUnitary W₁ * C) * (Cin * realToUnitary W₂ * C) := by
                simp only [mul_assoc] }
  refine MulEquiv.ofBijective embed ⟨?_, ?_⟩
  · intro W₁ W₂ hW
    have hval : Cin * realToUnitary W₁ * C = Cin * realToUnitary W₂ * C :=
      congrArg Subtype.val hW
    have hconj : realToUnitary W₁ = realToUnitary W₂ := by
      calc
        realToUnitary W₁
            = (C * Cin) * realToUnitary W₁ * (C * Cin) := by rw [hC_Cin, one_mul, mul_one]
        _ = C * (Cin * realToUnitary W₁ * C) * Cin := by simp only [mul_assoc]
        _ = C * (Cin * realToUnitary W₂ * C) * Cin := by rw [hval]
        _ = (C * Cin) * realToUnitary W₂ * (C * Cin) := by simp only [mul_assoc]
        _ = realToUnitary W₂ := by rw [hC_Cin, one_mul, mul_one]
    apply Subtype.ext
    ext i j
    have hij := congrFun (congrFun (congrArg Subtype.val hconj) i) j
    exact Complex.ofReal_injective (by simpa [realToUnitary] using hij)
  · rintro ⟨U, hU⟩
    rw [mem_conjSymmUnitarySubgroup_iff] at hU
    let V : Matrix.unitaryGroup ι ℂ := C * U * Cin
    have hV_bar : V.1.map star = V.1 := by
      change (Cmat * U.1 * Cct).map star = Cmat * U.1 * Cct
      rw [map_star_mul, map_star_mul, hC_bar, hCct_bar]
      calc
        Cct * U.1.map star * Cmat
            = (Cmat * Jℂ) * U.1.map star * Cmat := by rw [hCmat_J]
        _ = Cmat * (Jℂ * U.1.map star) * Cmat := by simp only [mul_assoc]
        _ = Cmat * (U.1 * Jℂ) * Cmat := by rw [← hU]
        _ = Cmat * U.1 * (Jℂ * Cmat) := by simp only [mul_assoc]
        _ = Cmat * U.1 * Cct := by rw [hJ_Cmat]
    let Wmat : Matrix ι ι ℝ := Matrix.of fun i j ↦ (V.1 i j).re
    have hW_cast : Wmat.map (Algebra.cast : ℝ → ℂ) = V.1 := by
      ext i j
      have hij : star (V.1 i j) = V.1 i j := by
        simpa using congrFun (congrFun hV_bar i) j
      simpa [Wmat] using Complex.conj_eq_iff_re.mp hij
    have hW_orth : Wmat ∈ Matrix.orthogonalGroup ι ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      have hV_unit : V.1 * V.1.conjTranspose = 1 := by
        have h := Matrix.mem_unitaryGroup_iff.mp V.2
        rwa [Matrix.star_eq_conjTranspose] at h
      have hW_ct : (Wmat * Wmat.transpose).map (Algebra.cast : ℝ → ℂ) = 1 := by
        rw [map_real_mul, map_real_transpose_eq_conjTranspose, hW_cast, hV_unit]
      ext i k
      have hik := congrFun (congrFun hW_ct i) k
      by_cases hik' : i = k <;>
        exact Complex.ofReal_injective (by simpa [Matrix.one_apply, hik'] using hik)
    refine ⟨⟨Wmat, hW_orth⟩, Subtype.ext ?_⟩
    have hrealV : realToUnitary ⟨Wmat, hW_orth⟩ = V := Subtype.ext hW_cast
    change Cin * realToUnitary ⟨Wmat, hW_orth⟩ * C = U
    rw [hrealV]
    calc
      Cin * (C * U * Cin) * C
          = (Cin * C) * U * (Cin * C) := by simp only [mul_assoc]
      _ = U := by rw [hCin_C, one_mul, mul_one]

end ConjSymmUnitary

end Matrix
