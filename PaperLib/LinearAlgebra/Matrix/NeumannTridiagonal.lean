/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Symmetric Neumann Tridiagonal Matrices and DCT-II Spectral Diagonalization

This module develops the exact spectral theory of the `N × N` symmetric Neumann tridiagonal
matrix `Matrix.neumannTridiag N p` (the reflected random-walk / discrete Neumann heat-kernel
operator with step weight `p : ℝ`), finite trigonometric arithmetic-progression sum identities,
the orthonormal Discrete Cosine Transform Type II (DCT-II) eigenbasis, spectral diagonalization
and mixed-parameter power formulas, and concrete low-dimensional witnesses. All results are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.neumannTridiag`: the `N × N` symmetric Neumann tridiagonal matrix with boundary
  diagonal `1 - p`, interior diagonal `1 - 2 * p`, and sub- and super-diagonal `p` (identity for
  `N ≤ 1`).
* `Matrix.neumannEigenvalue`: the `k`-th eigenvalue `1 - 2 * p + 2 * p * cos (k * π / N)`.
* `Matrix.neumannEigenvec`: the `k`-th `L²`-normalized DCT-II cosine eigenvector.
* `Matrix.neumannEigenMatrix`: the `N × N` orthonormal DCT-II eigenvector matrix.

## Main results

* `Matrix.isSymm_neumannTridiag`, `Matrix.isHermitian_neumannTridiag`,
  `Matrix.sum_row_neumannTridiag`, `Matrix.neumannTridiag_nonneg`:
  symmetry, Hermitianness, unit row sums, and entrywise nonnegativity for `0 ≤ p ≤ 1 / 2`.
* `Real.sin_half_mul_sum_cos_arith`, `Real.sum_cos_arith`,
  `Real.sin_half_mul_sum_sin_arith`, `Real.sum_sin_arith`:
  closed-form finite cosine and sine sums over real arithmetic progressions.
* `Matrix.neumannEigenMatrix_transpose_mul_self`, `Matrix.neumannEigenMatrix_mul_transpose`,
  `Matrix.neumannEigenMatrix_mem_orthogonalGroup`, `Matrix.neumannEigenMatrix_inv`:
  orthonormality and orthogonality of the DCT-II matrix for `1 ≤ N`.
* `Matrix.neumannTridiag_mulVec_eigenvec`, `Matrix.neumannTridiag_eq_eigenMatrix_mul_diagonal`,
  `Matrix.neumannTridiag_pow_eq`, `Matrix.neumannTridiag_pow_mul_pow_eq`,
  `Matrix.commute_neumannTridiag`:
  exact DCT-II eigenpairs, spectral diagonalization, joint mixed-parameter power formula, and
  commutativity across parameters `p, q : ℝ`.

## References

* Gilbert Strang, *The Discrete Cosine Transform*, SIAM Review **41** (1999), no. 1, 135–147,
  doi:10.1137/S0036144598336745.
* Wen-Chyuan Yueh, *Eigenvalues of Several Tridiagonal Matrices*, Applied Mathematics E-Notes
  **5** (2005), 66–74.
* Gene H. Golub and Charles F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins
  University Press, 2012, ISBN 978-1-4214-0794-4.
* Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2013, ISBN 978-0-521-83940-2.

## Tags

tridiagonal matrix, Neumann Laplacian, discrete cosine transform, DCT-II, orthogonal matrix,
spectral diagonalization, trigonometric sum
-/

public section

open scoped BigOperators Matrix

/-! ### 1. Symmetric Neumann Tridiagonal Matrices -/

namespace Matrix

section NeumannTridiag

/-- The `N × N` symmetric Neumann tridiagonal matrix with parameter `p : ℝ`:
identity for `N ≤ 1`, and for `2 ≤ N` having diagonal `1 - p` at the boundary indices `0` and
`N - 1`, diagonal `1 - 2 * p` at interior indices, `p` on the first sub- and super-diagonals,
and `0` elsewhere. -/
@[expose]
def neumannTridiag (N : ℕ) (p : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  if N ≤ 1 then (1 : Matrix (Fin N) (Fin N) ℝ)
  else Matrix.of fun i j ↦
    if i = j then
      if i.1 = 0 ∨ i.1 + 1 = N then 1 - p else 1 - 2 * p
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then p
    else 0

/-- Definitional expansion of `Matrix.neumannTridiag`. -/
theorem neumannTridiag_def (N : ℕ) (p : ℝ) :
    neumannTridiag N p =
      if N ≤ 1 then (1 : Matrix (Fin N) (Fin N) ℝ)
      else Matrix.of fun i j ↦
        if i = j then
          if i.1 = 0 ∨ i.1 + 1 = N then 1 - p else 1 - 2 * p
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then p
        else 0 :=
  rfl

/-- For `N ≤ 1`, `Matrix.neumannTridiag N p` equals the identity matrix. -/
theorem neumannTridiag_of_le_one {N : ℕ} (hN : N ≤ 1) (p : ℝ) :
    neumannTridiag N p = 1 := by
  simp only [neumannTridiag_def, hN, ↓reduceIte]

/-- Entrywise evaluation of `Matrix.neumannTridiag`. -/
theorem neumannTridiag_apply (N : ℕ) (p : ℝ) (i j : Fin N) :
    neumannTridiag N p i j =
      if i = j then
        if N ≤ 1 then 1 else if i.1 = 0 ∨ i.1 + 1 = N then 1 - p else 1 - 2 * p
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then p
      else 0 := by
  by_cases hN : N ≤ 1
  · have hij : i = j := Fin.ext (by omega)
    subst hij
    simp only [neumannTridiag_of_le_one hN, Matrix.one_apply_eq, hN, ↓reduceIte]
  · simp only [neumannTridiag_def, hN, ↓reduceIte, Matrix.of_apply]

/-- Diagonal entry formula for `Matrix.neumannTridiag`. -/
@[simp, grind =]
theorem neumannTridiag_apply_self (N : ℕ) (p : ℝ) (i : Fin N) :
    neumannTridiag N p i i =
      if N ≤ 1 then 1 else if i.1 = 0 ∨ i.1 + 1 = N then 1 - p else 1 - 2 * p := by
  simp [neumannTridiag_apply]

/-- Off-diagonal adjacent entry formula for `Matrix.neumannTridiag`. -/
theorem neumannTridiag_apply_of_adj {N : ℕ} (p : ℝ) {i j : Fin N}
    (hij : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    neumannTridiag N p i j = p := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  simp [neumannTridiag_apply, hne, hij]

/-- Off-tridiagonal entry formula for `Matrix.neumannTridiag`. -/
theorem neumannTridiag_apply_of_ne {N : ℕ} (p : ℝ) {i j : Fin N} (hne : i ≠ j)
    (hadj : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) :
    neumannTridiag N p i j = 0 := by
  simp [neumannTridiag_apply, hne, hadj]

/-- `Matrix.neumannTridiag` equals its own transpose. -/
@[simp]
theorem neumannTridiag_transpose (N : ℕ) (p : ℝ) :
    (neumannTridiag N p)ᵀ = neumannTridiag N p := by
  ext i j
  simp only [transpose_apply, neumannTridiag_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji, or_comm]

/-- `Matrix.neumannTridiag` is symmetric. -/
theorem isSymm_neumannTridiag (N : ℕ) (p : ℝ) : (neumannTridiag N p).IsSymm :=
  neumannTridiag_transpose N p

/-- `Matrix.neumannTridiag` is Hermitian over `ℝ`. -/
theorem isHermitian_neumannTridiag (N : ℕ) (p : ℝ) : (neumannTridiag N p).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_neumannTridiag N p)

private lemma neumannTridiag_mulVec_apply {N : ℕ} (p : ℝ) (v : Fin N → ℝ) (i : Fin N) :
    (neumannTridiag N p *ᵥ v) i =
      (if h1 : 0 < i.1 then p * v ⟨i.1 - 1, by omega⟩ else 0) +
      neumannTridiag N p i i * v i +
      (if h2 : i.1 + 1 < N then p * v ⟨i.1 + 1, h2⟩ else 0) := by
  have hpt : ∀ j : Fin N, neumannTridiag N p i j * v j =
      (if h1 : 0 < i.1 then if j = ⟨i.1 - 1, by omega⟩ then p * v j else 0 else 0) +
      (if j = i then neumannTridiag N p i i * v j else 0) +
      (if h2 : i.1 + 1 < N then if j = ⟨i.1 + 1, h2⟩ then p * v j else 0 else 0) := by
    intro j
    have ht1 : (if h1 : 0 < i.1 then if j = ⟨i.1 - 1, by omega⟩ then p * v j else 0 else 0) =
        if j.1 + 1 = i.1 then p * v j else 0 := by
      split_ifs <;> first | rfl | omega | (simp only [Fin.ext_iff] at *; omega)
    have ht3 : (if h2 : i.1 + 1 < N then if j = ⟨i.1 + 1, h2⟩ then p * v j else 0 else 0) =
        if i.1 + 1 = j.1 then p * v j else 0 := by
      split_ifs <;> first | rfl | omega | (simp only [Fin.ext_iff] at *; omega)
    rw [ht1, ht3]
    by_cases hij : j = i
    · subst hij
      have h1 : j.1 + 1 ≠ j.1 := by omega
      simp only [h1, ↓reduceIte, zero_add, add_zero]
    · by_cases hnext : i.1 + 1 = j.1
      · have hprev : j.1 + 1 ≠ i.1 := by omega
        rw [neumannTridiag_apply_of_adj p (Or.inl hnext)]
        simp only [hij, hnext, hprev, ↓reduceIte, zero_add]
      · by_cases hprev : j.1 + 1 = i.1
        · rw [neumannTridiag_apply_of_adj p (Or.inr hprev)]
          simp only [hij, hnext, hprev, ↓reduceIte, add_zero]
        · rw [neumannTridiag_apply_of_ne p (Ne.symm hij) (by tauto)]
          simp only [hij, hnext, hprev, ↓reduceIte, zero_mul, add_zero]
  rw [mulVec, dotProduct, Finset.sum_congr rfl fun j _ ↦ hpt j]
  simp only [Finset.sum_add_distrib]
  congr 1
  · congr 1
    · split_ifs <;> simp
    · simp
  · split_ifs <;> simp

/-- Every row of `Matrix.neumannTridiag N p` sums to `1`. -/
theorem sum_row_neumannTridiag (N : ℕ) (p : ℝ) (i : Fin N) :
    ∑ j : Fin N, neumannTridiag N p i j = 1 := by
  by_cases hN : N ≤ 1
  · rw [neumannTridiag_of_le_one hN]
    simp [Matrix.one_apply]
  · have hmul := neumannTridiag_mulVec_apply p (fun _ ↦ 1) i
    simp only [mulVec, dotProduct, mul_one] at hmul
    rw [hmul, neumannTridiag_apply_self]
    split_ifs <;> first | omega | ring

/-- Entrywise nonnegativity of `Matrix.neumannTridiag N p` when `0 ≤ p ≤ 1 / 2`. -/
theorem neumannTridiag_nonneg {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (i j : Fin N) :
    0 ≤ neumannTridiag N p i j := by
  rw [neumannTridiag_apply]
  split_ifs <;> linarith

end NeumannTridiag

end Matrix

/-! ### 2. Trigonometric Arithmetic-Progression Sums -/

namespace Real

/-- Telescoping identity for finite cosine sums over arithmetic progressions:
`sin(d / 2) * ∑ k ∈ range n, cos(a + k * d) = sin(n * d / 2) * cos((2 * a + (n - 1) * d) / 2)`. -/
theorem sin_half_mul_sum_cos_arith (n : ℕ) (a d : ℝ) :
    Real.sin (d / 2) * ∑ k ∈ Finset.range n, Real.cos (a + k * d) =
      Real.sin (n * d / 2) * Real.cos ((2 * a + ((n : ℝ) - 1) * d) / 2) := by
  let f : ℕ → ℝ := fun k ↦ Real.sin (a + ((k : ℝ) - 1 / 2) * d)
  have hstep : ∀ k : ℕ, 2 * Real.sin (d / 2) * Real.cos (a + (k : ℝ) * d) = f (k + 1) - f k := by
    intro k
    dsimp [f]
    have ha1 : a + (((k + 1 : ℕ) : ℝ) - 1 / 2) * d = (a + (k : ℝ) * d) + d / 2 := by
      push_cast; ring
    have ha2 : a + ((k : ℝ) - 1 / 2) * d = (a + (k : ℝ) * d) - d / 2 := by ring
    rw [ha1, ha2, Real.sin_add, Real.sin_sub]
    ring
  have htele :
      2 * (Real.sin (d / 2) * ∑ k ∈ Finset.range n, Real.cos (a + (k : ℝ) * d)) =
        f n - f 0 := by
    rw [← mul_assoc, Finset.mul_sum]
    calc
      ∑ k ∈ Finset.range n, 2 * Real.sin (d / 2) * Real.cos (a + (k : ℝ) * d)
          = ∑ k ∈ Finset.range n, (f (k + 1) - f k) := Finset.sum_congr rfl fun k _ ↦ hstep k
      _ = f n - f 0 := Finset.sum_range_sub f n
  have hdiff : f n - f 0 =
      2 * (Real.sin ((n : ℝ) * d / 2) * Real.cos ((2 * a + ((n : ℝ) - 1) * d) / 2)) := by
    let mid : ℝ := (2 * a + ((n : ℝ) - 1) * d) / 2
    let half : ℝ := (n : ℝ) * d / 2
    have h1 : a + ((n : ℝ) - 1 / 2) * d = mid + half := by dsimp [mid, half]; ring
    have h2 : a + ((0 : ℝ) - 1 / 2) * d = mid - half := by dsimp [mid, half]; ring
    dsimp [f]
    rw [Nat.cast_zero, h1, h2, Real.sin_add, Real.sin_sub]
    dsimp [mid, half]
    ring
  rw [hdiff] at htele
  linarith

/-- Closed form for finite cosine sums over arithmetic progressions when `sin(d / 2) ≠ 0`. -/
theorem sum_cos_arith (n : ℕ) {a d : ℝ} (hd : Real.sin (d / 2) ≠ 0) :
    ∑ k ∈ Finset.range n, Real.cos (a + k * d) =
      (Real.sin (n * d / 2) / Real.sin (d / 2)) * Real.cos ((2 * a + ((n : ℝ) - 1) * d) / 2) := by
  rw [div_mul_eq_mul_div, eq_div_iff hd, mul_comm _ (Real.sin (d / 2))]
  exact sin_half_mul_sum_cos_arith n a d

/-- Telescoping identity for finite sine sums over arithmetic progressions:
`sin(d / 2) * ∑ k ∈ range n, sin(a + k * d) = sin(n * d / 2) * sin((2 * a + (n - 1) * d) / 2)`. -/
theorem sin_half_mul_sum_sin_arith (n : ℕ) (a d : ℝ) :
    Real.sin (d / 2) * ∑ k ∈ Finset.range n, Real.sin (a + k * d) =
      Real.sin (n * d / 2) * Real.sin ((2 * a + ((n : ℝ) - 1) * d) / 2) := by
  let g : ℕ → ℝ := fun k ↦ -Real.cos (a + ((k : ℝ) - 1 / 2) * d)
  have hstep : ∀ k : ℕ, 2 * Real.sin (d / 2) * Real.sin (a + (k : ℝ) * d) = g (k + 1) - g k := by
    intro k
    dsimp [g]
    have ha1 : a + (((k + 1 : ℕ) : ℝ) - 1 / 2) * d = (a + (k : ℝ) * d) + d / 2 := by
      push_cast; ring
    have ha2 : a + ((k : ℝ) - 1 / 2) * d = (a + (k : ℝ) * d) - d / 2 := by ring
    rw [ha1, ha2, Real.cos_add, Real.cos_sub]
    ring
  have htele :
      2 * (Real.sin (d / 2) * ∑ k ∈ Finset.range n, Real.sin (a + (k : ℝ) * d)) =
        g n - g 0 := by
    rw [← mul_assoc, Finset.mul_sum]
    calc
      ∑ k ∈ Finset.range n, 2 * Real.sin (d / 2) * Real.sin (a + (k : ℝ) * d)
          = ∑ k ∈ Finset.range n, (g (k + 1) - g k) := Finset.sum_congr rfl fun k _ ↦ hstep k
      _ = g n - g 0 := Finset.sum_range_sub g n
  have hdiff : g n - g 0 =
      2 * (Real.sin ((n : ℝ) * d / 2) * Real.sin ((2 * a + ((n : ℝ) - 1) * d) / 2)) := by
    let mid : ℝ := (2 * a + ((n : ℝ) - 1) * d) / 2
    let half : ℝ := (n : ℝ) * d / 2
    have h1 : a + ((n : ℝ) - 1 / 2) * d = mid + half := by dsimp [mid, half]; ring
    have h2 : a + ((0 : ℝ) - 1 / 2) * d = mid - half := by dsimp [mid, half]; ring
    dsimp [g]
    rw [Nat.cast_zero, h1, h2, Real.cos_add, Real.cos_sub]
    dsimp [mid, half]
    ring
  rw [hdiff] at htele
  linarith

/-- Closed form for finite sine sums over arithmetic progressions when `sin(d / 2) ≠ 0`. -/
theorem sum_sin_arith (n : ℕ) {a d : ℝ} (hd : Real.sin (d / 2) ≠ 0) :
    ∑ k ∈ Finset.range n, Real.sin (a + k * d) =
      (Real.sin (n * d / 2) / Real.sin (d / 2)) * Real.sin ((2 * a + ((n : ℝ) - 1) * d) / 2) := by
  rw [div_mul_eq_mul_div, eq_div_iff hd, mul_comm _ (Real.sin (d / 2))]
  exact sin_half_mul_sum_sin_arith n a d

end Real

/-! ### 3. DCT-II Orthonormal Cosine Eigenbasis and Spectral Diagonalization -/

namespace Matrix

section Spectral

/-- The `k`-th eigenvalue of `Matrix.neumannTridiag N p`:
`1 - 2 * p + 2 * p * cos (k * π / N)`. -/
@[expose]
noncomputable def neumannEigenvalue (N : ℕ) (p : ℝ) (k : Fin N) : ℝ :=
  1 - 2 * p + 2 * p * Real.cos (k.1 * Real.pi / N)

/-- Definitional expansion of `Matrix.neumannEigenvalue`. -/
theorem neumannEigenvalue_def (N : ℕ) (p : ℝ) (k : Fin N) :
    neumannEigenvalue N p k = 1 - 2 * p + 2 * p * Real.cos (k.1 * Real.pi / N) :=
  rfl

/-- The zero-frequency eigenvalue of `Matrix.neumannTridiag N p` is `1`. -/
@[simp]
theorem neumannEigenvalue_zero (N : ℕ) [NeZero N] (p : ℝ) :
    neumannEigenvalue N p 0 = 1 := by
  simp [neumannEigenvalue_def]

/-- Spectral interval bound for `0 ≤ p ≤ 1 / 2`: every eigenvalue lies in `[-1, 1]`. -/
theorem neumannEigenvalue_mem_Icc {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (k : Fin N) :
    neumannEigenvalue N p k ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [neumannEigenvalue_def]
  have h1 := Real.neg_one_le_cos (k.1 * Real.pi / N)
  have h2 := Real.cos_le_one (k.1 * Real.pi / N)
  constructor <;> nlinarith

/-- The `k`-th `L²`-normalized DCT-II cosine eigenvector `neumannEigenvec N k : Fin N → ℝ`. -/
@[expose]
noncomputable def neumannEigenvec (N : ℕ) (k j : Fin N) : ℝ :=
  if k.1 = 0 then (1 / Real.sqrt N)
  else Real.sqrt (2 / N) * Real.cos (k.1 * Real.pi * (2 * j.1 + 1) / (2 * N))

/-- Definitional expansion of `Matrix.neumannEigenvec`. -/
theorem neumannEigenvec_def (N : ℕ) (k j : Fin N) :
    neumannEigenvec N k j =
      if k.1 = 0 then (1 / Real.sqrt N)
      else Real.sqrt (2 / N) * Real.cos (k.1 * Real.pi * (2 * j.1 + 1) / (2 * N)) :=
  rfl

/-- Zero-frequency eigenvector formula: `neumannEigenvec N 0 j = 1 / √N`. -/
@[simp]
theorem neumannEigenvec_zero (N : ℕ) [NeZero N] (j : Fin N) :
    neumannEigenvec N 0 j = 1 / Real.sqrt N := by
  simp [neumannEigenvec_def]

/-- The `N × N` orthonormal DCT-II eigenvector matrix whose `k`-th column is
`neumannEigenvec N k`. -/
@[expose]
noncomputable def neumannEigenMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ neumannEigenvec N k j

/-- Definitional expansion of `Matrix.neumannEigenMatrix`. -/
theorem neumannEigenMatrix_def (N : ℕ) :
    neumannEigenMatrix N = Matrix.of fun j k ↦ neumannEigenvec N k j :=
  rfl

/-- Entrywise evaluation of `Matrix.neumannEigenMatrix`. -/
@[simp, grind =]
theorem neumannEigenMatrix_apply (N : ℕ) (j k : Fin N) :
    neumannEigenMatrix N j k = neumannEigenvec N k j :=
  rfl

private lemma cos_arith_mode_sum_eq_zero {N : ℕ} (hN : 1 ≤ N) {m : ℤ}
    (hm : ¬ (2 * (N : ℤ)) ∣ m) :
    ∑ j ∈ Finset.range N,
      Real.cos ((m : ℝ) * Real.pi * (2 * (j : ℝ) + 1) / (2 * (N : ℝ))) = 0 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let a : ℝ := (m : ℝ) * Real.pi / (2 * (N : ℝ))
  let d : ℝ := (m : ℝ) * Real.pi / (N : ℝ)
  have harg : ∀ j : ℕ, (m : ℝ) * Real.pi * (2 * (j : ℝ) + 1) / (2 * (N : ℝ)) = a + j * d := by
    intro j; dsimp [a, d]; ring
  have hsin_ne : Real.sin (d / 2) ≠ 0 := by
    intro hz
    rw [Real.sin_eq_zero_iff] at hz
    rcases hz with ⟨q, hq⟩
    have hd2 : d / 2 = ((m : ℝ) / (2 * (N : ℝ))) * Real.pi := by
      dsimp [d]; ring
    rw [hd2] at hq
    have hdiv : (m : ℝ) / (2 * (N : ℝ)) = q := mul_right_cancel₀ Real.pi_ne_zero hq.symm
    have hmul : (m : ℝ) = (q : ℝ) * (2 * (N : ℝ)) := (div_eq_iff (by positivity)).mp hdiv
    have hint : m = (2 * (N : ℤ)) * q := by
      exact_mod_cast (by linarith : (m : ℝ) = (2 * (N : ℝ)) * q)
    exact hm ⟨q, hint⟩
  simp_rw [harg]
  rw [Real.sum_cos_arith N hsin_ne]
  have hleft : (N : ℝ) * d / 2 = (m : ℝ) * Real.pi / 2 := by
    dsimp [d]; field_simp [hN_ne]
  have hright : (2 * a + ((N : ℝ) - 1) * d) / 2 = (m : ℝ) * Real.pi / 2 := by
    dsimp [a, d]; field_simp [hN_ne]; ring
  rw [hleft, hright]
  have hprod : 2 * (Real.sin ((m : ℝ) * Real.pi / 2) * Real.cos ((m : ℝ) * Real.pi / 2)) =
      Real.sin ((m : ℝ) * Real.pi) := by
    have h2 : (m : ℝ) * Real.pi = 2 * ((m : ℝ) * Real.pi / 2) := by ring
    conv_rhs => rw [h2, Real.sin_two_mul]
    rw [mul_assoc]
  rw [Real.sin_int_mul_pi] at hprod
  have hzero : Real.sin ((m : ℝ) * Real.pi / 2) * Real.cos ((m : ℝ) * Real.pi / 2) = 0 := by
    linarith
  rw [div_mul_eq_mul_div, hzero, zero_div]

private lemma sum_cos_dct_mode_mul (N : ℕ) (hN : 1 ≤ N) (k l : Fin N) :
    ∑ j : Fin N,
        Real.cos ((k.1 : ℝ) * Real.pi * (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ))) *
          Real.cos ((l.1 : ℝ) * Real.pi * (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ))) =
      if k = l then (if k.1 = 0 then (N : ℝ) else (N : ℝ) / 2) else 0 := by
  let S : ℤ → ℝ := fun m ↦
    ∑ j ∈ Finset.range N, Real.cos ((m : ℝ) * Real.pi * (2 * (j : ℝ) + 1) / (2 * (N : ℝ)))
  have hprod : ∀ j : Fin N,
      Real.cos ((k.1 : ℝ) * Real.pi * (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ))) *
        Real.cos ((l.1 : ℝ) * Real.pi * (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ))) =
        (Real.cos ((((k.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ) * Real.pi *
            (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ))) +
          Real.cos ((((k.1 : ℤ) + (l.1 : ℤ) : ℤ) : ℝ) * Real.pi *
            (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ)))) / 2 := by
    intro j
    let A := (k.1 : ℝ) * Real.pi * (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ))
    let B := (l.1 : ℝ) * Real.pi * (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ))
    have hsub : A - B = (((k.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ) * Real.pi *
        (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ)) := by
      dsimp [A, B]; push_cast; ring
    have hadd : A + B = (((k.1 : ℤ) + (l.1 : ℤ) : ℤ) : ℝ) * Real.pi *
        (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ)) := by
      dsimp [A, B]; push_cast; ring
    have hcs := Real.cos_sub A B
    have hca := Real.cos_add A B
    rw [hsub] at hcs
    rw [hadd] at hca
    change Real.cos A * Real.cos B = _
    linarith
  have hsum : (∑ j : Fin N,
      Real.cos ((k.1 : ℝ) * Real.pi * (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ))) *
        Real.cos ((l.1 : ℝ) * Real.pi * (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ)))) =
      (S ((k.1 : ℤ) - (l.1 : ℤ)) + S ((k.1 : ℤ) + (l.1 : ℤ))) / 2 := by
    have hhalf : ∀ a b : ℝ, (a + b) / 2 = a * (2 : ℝ)⁻¹ + b * (2 : ℝ)⁻¹ := fun a b ↦ by ring
    simp_rw [hprod, hhalf, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
        Real.cos ((((k.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ) * Real.pi *
          (2 * (j : ℝ) + 1) / (2 * (N : ℝ)))),
      Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
        Real.cos ((((k.1 : ℤ) + (l.1 : ℤ) : ℤ) : ℝ) * Real.pi *
          (2 * (j : ℝ) + 1) / (2 * (N : ℝ))))]
  rw [hsum]
  have hS0 : S 0 = (N : ℝ) := by simp [S]
  have hSadd_zero : ¬ (k.1 = 0 ∧ l.1 = 0) → S ((k.1 : ℤ) + (l.1 : ℤ)) = 0 := by
    intro hne
    apply cos_arith_mode_sum_eq_zero hN
    rintro ⟨q, hq⟩
    have hN_int : (1 : ℤ) ≤ N := Int.ofNat_le.mpr hN
    have hk_lt : (k.1 : ℤ) < N := Int.ofNat_lt.mpr k.isLt
    have hl_lt : (l.1 : ℤ) < N := Int.ofNat_lt.mpr l.isLt
    have hpos : 0 < (k.1 : ℤ) + (l.1 : ℤ) := by omega
    have hupp : (k.1 : ℤ) + (l.1 : ℤ) < 2 * (N : ℤ) := by omega
    have hq_pos : 0 < q := by nlinarith [hN_int, hpos, hq]
    nlinarith [hN_int, hupp, hq, hq_pos]
  by_cases hkl : k = l
  · subst hkl
    rw [sub_self, hS0]
    simp only [↓reduceIte]
    by_cases hk0 : k.1 = 0
    · simp [S, hk0]
    · rw [hSadd_zero (fun h ↦ hk0 h.1)]
      simp only [hk0, ↓reduceIte, add_zero]
  · simp only [hkl, ↓reduceIte]
    have hsub_ne : (k.1 : ℤ) - (l.1 : ℤ) ≠ 0 := fun h ↦ hkl (Fin.ext (by omega))
    have hsub0 : S ((k.1 : ℤ) - (l.1 : ℤ)) = 0 := by
      apply cos_arith_mode_sum_eq_zero hN
      rintro ⟨q, hq⟩
      have hN_int : (1 : ℤ) ≤ N := Int.ofNat_le.mpr hN
      have hk_lt : (k.1 : ℤ) < N := Int.ofNat_lt.mpr k.isLt
      have hl_lt : (l.1 : ℤ) < N := Int.ofNat_lt.mpr l.isLt
      have hlo : -(2 * (N : ℤ)) < (k.1 : ℤ) - (l.1 : ℤ) := by omega
      have hhi : (k.1 : ℤ) - (l.1 : ℤ) < 2 * (N : ℤ) := by omega
      have hq0 : q = 0 := by nlinarith [hN_int, hlo, hhi, hq]
      subst hq0
      omega
    have hnotboth : ¬ (k.1 = 0 ∧ l.1 = 0) :=
      fun ⟨hk0, hl0⟩ ↦ hkl (Fin.ext (hk0.trans hl0.symm))
    rw [hsub0, hSadd_zero hnotboth]
    norm_num

/-- Column orthonormality of the DCT-II eigenvector matrix for `1 ≤ N`:
`(neumannEigenMatrix N)ᵀ * neumannEigenMatrix N = 1`. -/
theorem neumannEigenMatrix_transpose_mul_self (N : ℕ) (hN : 1 ≤ N) :
    (neumannEigenMatrix N)ᵀ * neumannEigenMatrix N = 1 := by
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let scale : Fin N → ℝ := fun m ↦ if m.1 = 0 then 1 / Real.sqrt N else Real.sqrt (2 / N)
  have hterm : ∀ j : Fin N,
      (neumannEigenMatrix N)ᵀ k j * neumannEigenMatrix N j l =
        (scale k * scale l) *
          (Real.cos ((k.1 : ℝ) * Real.pi * (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ))) *
            Real.cos ((l.1 : ℝ) * Real.pi * (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ)))) := by
    intro j
    simp only [transpose_apply, neumannEigenMatrix_apply, neumannEigenvec_def, scale]
    by_cases hk0 : k.1 = 0 <;> by_cases hl0 : l.1 = 0
    · simp only [hk0, hl0, ↓reduceIte, Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, mul_one]
    · simp only [hk0, hl0, ↓reduceIte, Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, one_mul]
      ring
    · simp only [hk0, hl0, ↓reduceIte, Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, mul_one]
      ring
    · simp only [hk0, hl0, ↓reduceIte]
      ring
  simp_rw [hterm, ← Finset.mul_sum, sum_cos_dct_mode_mul N hN]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    dsimp [scale]
    split_ifs with hk0
    · have hsqrt : Real.sqrt (N : ℝ) ^ 2 = N := Real.sq_sqrt hN_pos.le
      field_simp
      exact hsqrt.symm
    · have hsqrt : Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / (N : ℝ)) = 2 / N :=
        Real.mul_self_sqrt (by positivity)
      calc Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / (N : ℝ)) * ((N : ℝ) / 2)
          = (2 / (N : ℝ)) * ((N : ℝ) / 2) := by rw [hsqrt]
        _ = 1 := by field_simp [hN_ne]
  · simp [hkl]

/-- Row orthonormality of the DCT-II eigenvector matrix for `1 ≤ N`:
`neumannEigenMatrix N * (neumannEigenMatrix N)ᵀ = 1`. -/
theorem neumannEigenMatrix_mul_transpose (N : ℕ) (hN : 1 ≤ N) :
    neumannEigenMatrix N * (neumannEigenMatrix N)ᵀ = 1 := by
  rw [mul_eq_one_comm]
  exact neumannEigenMatrix_transpose_mul_self N hN

/-- `Matrix.neumannEigenMatrix N` lies in the orthogonal group `O(N)` for `1 ≤ N`. -/
theorem neumannEigenMatrix_mem_orthogonalGroup (N : ℕ) (hN : 1 ≤ N) :
    neumannEigenMatrix N ∈ orthogonalGroup (Fin N) ℝ := by
  rw [mem_orthogonalGroup_iff]
  exact neumannEigenMatrix_mul_transpose N hN

/-- `Matrix.neumannEigenMatrix N` is invertible for `1 ≤ N`. -/
theorem isUnit_neumannEigenMatrix (N : ℕ) (hN : 1 ≤ N) :
    IsUnit (neumannEigenMatrix N) :=
  ⟨⟨neumannEigenMatrix N, (neumannEigenMatrix N)ᵀ,
    neumannEigenMatrix_mul_transpose N hN, neumannEigenMatrix_transpose_mul_self N hN⟩, rfl⟩

/-- For `1 ≤ N`, `(neumannEigenMatrix N)⁻¹ = (neumannEigenMatrix N)ᵀ`. -/
theorem neumannEigenMatrix_inv (N : ℕ) (hN : 1 ≤ N) :
    (neumannEigenMatrix N)⁻¹ = (neumannEigenMatrix N)ᵀ :=
  inv_eq_right_inv (neumannEigenMatrix_mul_transpose N hN)

private lemma neumannTridiag_mulVec_cos_mode (N : ℕ) (p : ℝ) (k : Fin N) (hk : k.1 ≠ 0) :
    neumannTridiag N p *ᵥ
        (fun j : Fin N ↦ Real.cos ((k.1 : ℝ) * Real.pi * (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ)))) =
      neumannEigenvalue N p k •
        (fun j : Fin N ↦ Real.cos ((k.1 : ℝ) * Real.pi * (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ)))) := by
  have hN2 : 2 ≤ N := by
    have := k.isLt
    omega
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let θ : ℝ := (k.1 : ℝ) * Real.pi / N
  let f : ℤ → ℝ := fun r ↦ Real.cos ((2 * (r : ℝ) + 1) * θ / 2)
  have hf_eq : ∀ r : Fin N,
      Real.cos ((k.1 : ℝ) * Real.pi * (2 * (r.1 : ℝ) + 1) / (2 * (N : ℝ))) = f r.1 := by
    intro r
    dsimp [f, θ]
    congr 1
    push_cast
    ring
  have hf_left : f (-1) = f 0 := by
    dsimp [f]
    have hneg : (2 * ((-1 : ℤ) : ℝ) + 1) * θ / 2 = -((2 * ((0 : ℤ) : ℝ) + 1) * θ / 2) := by
      push_cast; ring
    rw [hneg, Real.cos_neg]
  have hf_right : f N = f ((N : ℤ) - 1) := by
    dsimp [f]
    have h1 : (2 * ((N : ℤ) : ℝ) + 1) * θ / 2 = (k.1 : ℝ) * Real.pi + θ / 2 := by
      dsimp [θ]; push_cast; field_simp [hN_ne]
    have h2 : (2 * (((N : ℤ) - 1 : ℤ) : ℝ) + 1) * θ / 2 = (k.1 : ℝ) * Real.pi - θ / 2 := by
      dsimp [θ]; push_cast; field_simp [hN_ne]; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub, Real.sin_nat_mul_pi]
    ring
  ext i
  rw [Pi.smul_apply, smul_eq_mul, hf_eq]
  have hmv := neumannTridiag_mulVec_apply p (fun r ↦ f r.1) i
  have harg : (fun j : Fin N ↦
      Real.cos ((k.1 : ℝ) * Real.pi * (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ)))) =
      fun r : Fin N ↦ f r.1 := funext hf_eq
  rw [harg, hmv, neumannTridiag_apply_self]
  have hprev : (if h1 : 0 < i.1 then p * f (⟨i.1 - 1, by omega⟩ : Fin N).1 else 0) =
      if 0 < i.1 then p * f ((i.1 : ℤ) - 1) else 0 := by
    split_ifs with h1
    · simp [Int.natCast_sub h1]
    · rfl
  have hnext : (if h2 : i.1 + 1 < N then p * f (⟨i.1 + 1, h2⟩ : Fin N).1 else 0) =
      if i.1 + 1 < N then p * f ((i.1 : ℤ) + 1) else 0 := by
    split_ifs with h2
    · simp
    · rfl
  rw [hprev, hnext]
  have hrow : (if 0 < i.1 then p * f ((i.1 : ℤ) - 1) else 0) +
      (if N ≤ 1 then 1 else if i.1 = 0 ∨ i.1 + 1 = N then 1 - p else 1 - 2 * p) * f i.1 +
      (if i.1 + 1 < N then p * f ((i.1 : ℤ) + 1) else 0) =
      (1 - 2 * p) * f i.1 + p * (f ((i.1 : ℤ) - 1) + f ((i.1 : ℤ) + 1)) := by
    split_ifs with h1 hN1 hbd h2
    all_goals try omega
    · have hiN : (i.1 : ℤ) + 1 = N := by omega
      have hiN1 : (i.1 : ℤ) = N - 1 := by omega
      rw [hiN, hf_right, ← hiN1]; ring
    · ring
    · rw [show (i.1 : ℤ) = 0 by omega, zero_sub, hf_left]; ring
  rw [hrow, neumannEigenvalue_def]
  have hcos_sum : f ((i.1 : ℤ) - 1) + f ((i.1 : ℤ) + 1) = 2 * Real.cos θ * f i.1 := by
    dsimp [f]
    have hm : (2 * (((i.1 : ℤ) - 1 : ℤ) : ℝ) + 1) * θ / 2 =
        (2 * (i.1 : ℝ) + 1) * θ / 2 - θ := by
      push_cast; ring
    have hp : (2 * (((i.1 : ℤ) + 1 : ℤ) : ℝ) + 1) * θ / 2 =
        (2 * (i.1 : ℝ) + 1) * θ / 2 + θ := by
      push_cast; ring
    rw [hm, hp, Real.cos_sub, Real.cos_add]
    push_cast
    ring
  rw [hcos_sum]
  change (1 - 2 * p) * f i.1 + p * (2 * Real.cos θ * f i.1) =
    (1 - 2 * p + 2 * p * Real.cos ((k.1 : ℝ) * Real.pi / (N : ℝ))) * f i.1
  dsimp [θ]
  ring

/-- **Exact DCT-II cosine eigenpair identity for `Matrix.neumannTridiag`**:
`neumannTridiag N p *ᵥ neumannEigenvec N k = neumannEigenvalue N p k • neumannEigenvec N k`. -/
theorem neumannTridiag_mulVec_eigenvec (N : ℕ) (p : ℝ) (k : Fin N) :
    neumannTridiag N p *ᵥ neumannEigenvec N k =
      neumannEigenvalue N p k • neumannEigenvec N k := by
  by_cases hk : k.1 = 0
  · ext i
    have hvec : neumannEigenvec N k = Function.const (Fin N) (1 / Real.sqrt N) := by
      ext j; simp [neumannEigenvec_def, hk]
    have heig : neumannEigenvalue N p k = 1 := by
      simp [neumannEigenvalue_def, hk]
    rw [hvec, heig, one_smul, mulVec, dotProduct]
    simp_rw [Function.const_apply, ← Finset.sum_mul, sum_row_neumannTridiag, one_mul]
  · have hvec : neumannEigenvec N k = Real.sqrt (2 / N) •
        (fun j : Fin N ↦ Real.cos ((k.1 : ℝ) * Real.pi * (2 * (j.1 : ℝ) + 1) / (2 * (N : ℝ)))) := by
      ext j
      simp [neumannEigenvec_def, hk]
    rw [hvec, mulVec_smul, neumannTridiag_mulVec_cos_mode N p k hk, smul_comm]

/-- Eigenvector matrix equation:
`neumannTridiag N p * neumannEigenMatrix N =`
`neumannEigenMatrix N * diagonal (neumannEigenvalue N p)`. -/
theorem neumannTridiag_mul_eigenMatrix (N : ℕ) (p : ℝ) :
    neumannTridiag N p * neumannEigenMatrix N =
      neumannEigenMatrix N * Matrix.diagonal (neumannEigenvalue N p) := by
  ext i k
  rw [Matrix.mul_diagonal]
  have hcol := congrFun (neumannTridiag_mulVec_eigenvec N p k) i
  simpa [Matrix.mul_apply, mulVec, dotProduct, neumannEigenMatrix_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm] using hcol

/-- **Exact DCT-II spectral diagonalization of `Matrix.neumannTridiag`**:
`neumannTridiag N p =`
`neumannEigenMatrix N * diagonal (neumannEigenvalue N p) * (neumannEigenMatrix N)ᵀ`. -/
theorem neumannTridiag_eq_eigenMatrix_mul_diagonal (N : ℕ) (p : ℝ) :
    neumannTridiag N p =
      neumannEigenMatrix N * Matrix.diagonal (neumannEigenvalue N p) *
        (neumannEigenMatrix N)ᵀ := by
  by_cases hN : 1 ≤ N
  · calc neumannTridiag N p
        = neumannTridiag N p * (neumannEigenMatrix N * (neumannEigenMatrix N)ᵀ) := by
            rw [neumannEigenMatrix_mul_transpose N hN, Matrix.mul_one]
      _ = (neumannTridiag N p * neumannEigenMatrix N) * (neumannEigenMatrix N)ᵀ := by
            rw [Matrix.mul_assoc]
      _ = neumannEigenMatrix N * Matrix.diagonal (neumannEigenvalue N p) *
            (neumannEigenMatrix N)ᵀ := by
            rw [neumannTridiag_mul_eigenMatrix]
  · have hN0 : N = 0 := by omega
    subst hN0
    ext i
    exact i.elim0

/-- Spectral power formula for `Matrix.neumannTridiag`:
`(neumannTridiag N p) ^ k = Q * diagonal (fun r ↦ (neumannEigenvalue N p r) ^ k) * Qᵀ`. -/
theorem neumannTridiag_pow_eq (N : ℕ) (p : ℝ) (k : ℕ) :
    (neumannTridiag N p) ^ k =
      neumannEigenMatrix N * Matrix.diagonal (fun r ↦ (neumannEigenvalue N p r) ^ k) *
        (neumannEigenMatrix N)ᵀ := by
  by_cases hN : 1 ≤ N
  · induction k with
    | zero =>
      simp [Matrix.diagonal_one, neumannEigenMatrix_mul_transpose N hN]
    | succ k ih =>
      have hdiag : (fun r : Fin N ↦
          (neumannEigenvalue N p r) ^ k * neumannEigenvalue N p r) =
          fun r : Fin N ↦ (neumannEigenvalue N p r) ^ (k + 1) :=
        funext fun r ↦ (pow_succ _ k).symm
      calc (neumannTridiag N p) ^ (k + 1)
          = (neumannTridiag N p) ^ k * neumannTridiag N p := pow_succ _ k
        _ = (neumannEigenMatrix N * Matrix.diagonal (fun r ↦ (neumannEigenvalue N p r) ^ k) *
              (neumannEigenMatrix N)ᵀ) *
              (neumannEigenMatrix N * Matrix.diagonal (neumannEigenvalue N p) *
                (neumannEigenMatrix N)ᵀ) := by
              rw [ih, ← neumannTridiag_eq_eigenMatrix_mul_diagonal]
        _ = neumannEigenMatrix N *
              (Matrix.diagonal (fun r ↦ (neumannEigenvalue N p r) ^ k) *
                ((neumannEigenMatrix N)ᵀ * neumannEigenMatrix N) *
                Matrix.diagonal (neumannEigenvalue N p)) *
              (neumannEigenMatrix N)ᵀ := by
              simp only [Matrix.mul_assoc]
        _ = neumannEigenMatrix N *
              Matrix.diagonal (fun r ↦ (neumannEigenvalue N p r) ^ (k + 1)) *
              (neumannEigenMatrix N)ᵀ := by
              rw [neumannEigenMatrix_transpose_mul_self N hN, Matrix.mul_one,
                Matrix.diagonal_mul_diagonal, hdiag]
  · have hN0 : N = 0 := by omega
    subst hN0
    ext i
    exact i.elim0

/-- **Joint spectral power formula across parameters `p` and `q`**:
`(neumannTridiag N p) ^ k * (neumannTridiag N q) ^ l` is diagonalized in the shared DCT-II
eigenbasis `neumannEigenMatrix N`. -/
theorem neumannTridiag_pow_mul_pow_eq (N : ℕ) (p q : ℝ) (k l : ℕ) :
    (neumannTridiag N p) ^ k * (neumannTridiag N q) ^ l =
      neumannEigenMatrix N *
        Matrix.diagonal (fun r ↦ (neumannEigenvalue N p r) ^ k * (neumannEigenvalue N q r) ^ l) *
        (neumannEigenMatrix N)ᵀ := by
  by_cases hN : 1 ≤ N
  · calc (neumannTridiag N p) ^ k * (neumannTridiag N q) ^ l
        = (neumannEigenMatrix N * Matrix.diagonal (fun r ↦ (neumannEigenvalue N p r) ^ k) *
            (neumannEigenMatrix N)ᵀ) *
            (neumannEigenMatrix N * Matrix.diagonal (fun r ↦ (neumannEigenvalue N q r) ^ l) *
              (neumannEigenMatrix N)ᵀ) := by
            rw [neumannTridiag_pow_eq N p k, neumannTridiag_pow_eq N q l]
      _ = neumannEigenMatrix N *
            (Matrix.diagonal (fun r ↦ (neumannEigenvalue N p r) ^ k) *
              ((neumannEigenMatrix N)ᵀ * neumannEigenMatrix N) *
              Matrix.diagonal (fun r ↦ (neumannEigenvalue N q r) ^ l)) *
            (neumannEigenMatrix N)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = neumannEigenMatrix N *
            Matrix.diagonal
              (fun r ↦ (neumannEigenvalue N p r) ^ k * (neumannEigenvalue N q r) ^ l) *
            (neumannEigenMatrix N)ᵀ := by
            rw [neumannEigenMatrix_transpose_mul_self N hN, Matrix.mul_one,
              Matrix.diagonal_mul_diagonal]
  · have hN0 : N = 0 := by omega
    subst hN0
    ext i
    exact i.elim0

/-- `Matrix.neumannTridiag N p` and `Matrix.neumannTridiag N q` commute for all `p, q : ℝ`. -/
theorem commute_neumannTridiag (N : ℕ) (p q : ℝ) :
    Commute (neumannTridiag N p) (neumannTridiag N q) := by
  have h1 := neumannTridiag_pow_mul_pow_eq N p q 1 1
  have h2 := neumannTridiag_pow_mul_pow_eq N q p 1 1
  simp only [pow_one] at h1 h2
  have hdiag : (fun r : Fin N ↦ neumannEigenvalue N p r * neumannEigenvalue N q r) =
      fun r : Fin N ↦ neumannEigenvalue N q r * neumannEigenvalue N p r :=
    funext fun r ↦ mul_comm _ _
  change neumannTridiag N p * neumannTridiag N q = neumannTridiag N q * neumannTridiag N p
  rw [h1, h2, hdiag]

end Spectral

/-! ### 4. Concrete Witnesses for `N = 2` and `N = 3` -/

section Witnesses

/-- Concrete `N = 2` witness: explicit matrix entries, unit row sums, eigenvalues `1` and
`1 - 2 * p`, and eigenpair equations for both DCT-II eigenvectors and `![1, -1]`. -/
theorem neumannTridiag_finTwo_witness (p : ℝ) :
    neumannTridiag 2 p = Matrix.of ![![1 - p, p], ![p, 1 - p]] ∧
      (∀ i : Fin 2, ∑ j : Fin 2, neumannTridiag 2 p i j = 1) ∧
      neumannEigenvalue 2 p 0 = 1 ∧
      neumannEigenvalue 2 p 1 = 1 - 2 * p ∧
      neumannTridiag 2 p *ᵥ neumannEigenvec 2 0 = (1 : ℝ) • neumannEigenvec 2 0 ∧
      neumannTridiag 2 p *ᵥ neumannEigenvec 2 1 = (1 - 2 * p) • neumannEigenvec 2 1 ∧
      neumannTridiag 2 p *ᵥ (![1, -1] : Fin 2 → ℝ) = (1 - 2 * p) • (![1, -1] : Fin 2 → ℝ) := by
  have heig0 : neumannEigenvalue 2 p 0 = 1 := neumannEigenvalue_zero 2 p
  have heig1 : neumannEigenvalue 2 p 1 = 1 - 2 * p := by
    rw [neumannEigenvalue_def]
    have ha : ((1 : Fin 2).1 : ℝ) * Real.pi / (2 : ℕ) = Real.pi / 2 := by norm_num
    rw [ha, Real.cos_pi_div_two]
    ring
  refine ⟨?_, fun i ↦ sum_row_neumannTridiag 2 p i, heig0, heig1, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [neumannTridiag_apply]
  · simpa [heig0] using neumannTridiag_mulVec_eigenvec 2 p 0
  · simpa [heig1] using neumannTridiag_mulVec_eigenvec 2 p 1
  · ext i
    fin_cases i <;>
      (norm_num [mulVec, dotProduct, Fin.sum_univ_two, neumannTridiag_apply]; ring)

/-- Concrete `N = 3` witness: explicit tridiagonal entries distinguishing boundary (`1 - p`) and
interior (`1 - 2 * p`) diagonal entries, unit row sums, eigenvalues `1`, `1 - p`, `1 - 3 * p`,
and eigenpair verification for both DCT-II eigenvectors and `![1, 1, 1]`, `![1, 0, -1]`,
`![1, -2, 1]`. -/
theorem neumannTridiag_finThree_witness (p : ℝ) :
    neumannTridiag 3 p = Matrix.of ![![1 - p, p, 0], ![p, 1 - 2 * p, p], ![0, p, 1 - p]] ∧
      (∀ i : Fin 3, ∑ j : Fin 3, neumannTridiag 3 p i j = 1) ∧
      neumannEigenvalue 3 p 0 = 1 ∧
      neumannEigenvalue 3 p 1 = 1 - p ∧
      neumannEigenvalue 3 p 2 = 1 - 3 * p ∧
      neumannTridiag 3 p *ᵥ neumannEigenvec 3 0 = (1 : ℝ) • neumannEigenvec 3 0 ∧
      neumannTridiag 3 p *ᵥ neumannEigenvec 3 1 = (1 - p) • neumannEigenvec 3 1 ∧
      neumannTridiag 3 p *ᵥ neumannEigenvec 3 2 = (1 - 3 * p) • neumannEigenvec 3 2 ∧
      neumannTridiag 3 p *ᵥ (![1, 1, 1] : Fin 3 → ℝ) = (1 : ℝ) • (![1, 1, 1] : Fin 3 → ℝ) ∧
      neumannTridiag 3 p *ᵥ (![1, 0, -1] : Fin 3 → ℝ) =
        (1 - p) • (![1, 0, -1] : Fin 3 → ℝ) ∧
      neumannTridiag 3 p *ᵥ (![1, -2, 1] : Fin 3 → ℝ) =
        (1 - 3 * p) • (![1, -2, 1] : Fin 3 → ℝ) := by
  have heig0 : neumannEigenvalue 3 p 0 = 1 := neumannEigenvalue_zero 3 p
  have heig1 : neumannEigenvalue 3 p 1 = 1 - p := by
    rw [neumannEigenvalue_def]
    have ha : ((1 : Fin 3).1 : ℝ) * Real.pi / (3 : ℕ) = Real.pi / 3 := by norm_num
    rw [ha, Real.cos_pi_div_three]
    ring
  have heig2 : neumannEigenvalue 3 p 2 = 1 - 3 * p := by
    rw [neumannEigenvalue_def]
    have ha : ((2 : Fin 3).1 : ℝ) * Real.pi / (3 : ℕ) = Real.pi - Real.pi / 3 := by
      norm_num; ring
    rw [ha, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  refine ⟨?_, fun i ↦ sum_row_neumannTridiag 3 p i, heig0, heig1, heig2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [neumannTridiag_apply]
  · simpa [heig0] using neumannTridiag_mulVec_eigenvec 3 p 0
  · simpa [heig1] using neumannTridiag_mulVec_eigenvec 3 p 1
  · simpa [heig2] using neumannTridiag_mulVec_eigenvec 3 p 2
  · ext i
    fin_cases i
    all_goals norm_num [mulVec, dotProduct, Fin.sum_univ_three, neumannTridiag_apply]
    ring
  · ext i
    fin_cases i <;>
      norm_num [mulVec, dotProduct, Fin.sum_univ_three, neumannTridiag_apply]
  · ext i
    fin_cases i <;>
      (norm_num [mulVec, dotProduct, Fin.sum_univ_three, neumannTridiag_apply]; ring)

/-- Sharpness witness for `Matrix.neumannTridiag_nonneg`: at the threshold `p = 1 / 2`, the
interior diagonal entry of `neumannTridiag 3 (1 / 2)` is `0`, while for `p = 1 > 1 / 2` it is
strictly negative (`-1`). -/
theorem neumannTridiag_nonneg_sharpness :
    neumannTridiag 3 (1 / 2 : ℝ) 1 1 = 0 ∧ neumannTridiag 3 (1 : ℝ) 1 1 < 0 := by
  simp [neumannTridiag_apply_self]

end Witnesses

end Matrix
