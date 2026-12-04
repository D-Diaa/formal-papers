module

public import PaperLib.InformationTheory.Coding.LinearProgrammingBound.TridiagonalPerron
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Maximal Eigenvalues and Rayleigh Quotients of Binary Truncated Krawtchouk Matrices

This module develops the maximal-eigenvalue and Rayleigh-quotient theory of the symmetric
tridiagonal binary Krawtchouk truncation matrices `Real.krawtchoukTruncMatrix 2 n t` over the
shared carriers in
`PaperLib.InformationTheory.Coding.LinearProgrammingBound.TridiagonalPerron`, under standard
Lean axioms:

1. **Row action and quadratic forms**: expresses row sums `∑ j, M i j * y j` in closed tridiagonal
   form (`sum_krawtchoukTruncMatrix_two_mul`) and bounds `∑ i, ∑ j, M i j * u i * u j` by both the
   Gershgorin bound `2 √(t n) ∑ u_i^2` and `krawtchoukTruncMaxEig n t * ∑ u_i^2`.
2. **Perron–Frobenius maximal eigenvalue `krawtchoukTruncMaxEig`**: characterizes `λ_t` via
   strictly positive eigenvectors (`krawtchoukTruncMaxEig_eq_of_pos_eigenvector`), evaluates
   `λ_0 = 0` and `λ_n = n`, proves `√n ≤ λ_k < n` for `1 ≤ k < n`, strict monotonicity
   `λ_t < λ_{t + 1}` for `t < n`, and `λ_k ≤ 2 √(k n)`.
3. **All-ones Rayleigh quotient `krawtchoukRayleighQuot`**: proves the closed-form off-diagonal
   sum and the chain `√(k (n - k)) ≤ R(n, k) ≤ λ_k`.

## Main declarations

* `InformationTheory.sum_krawtchoukTruncMatrix_two_mul`
* `InformationTheory.krawtchoukTruncMaxEig`, `InformationTheory.krawtchoukTruncMaxEig_def`,
  `InformationTheory.quadForm_krawtchoukTruncMatrix_two_le`,
  `InformationTheory.krawtchoukTruncMaxEig_eq_of_pos_eigenvector`,
  `InformationTheory.krawtchoukTruncMaxEig_zero`, `InformationTheory.krawtchoukTruncMaxEig_self`,
  `InformationTheory.krawtchoukTruncMaxEig_le_two_mul_sqrt`,
  `InformationTheory.sqrt_le_krawtchoukTruncMaxEig`, `InformationTheory.krawtchoukTruncMaxEig_pos`,
  `InformationTheory.krawtchoukTruncMaxEig_lt_self`,
  `InformationTheory.krawtchoukTruncMaxEig_strictMono`.
* `InformationTheory.krawtchoukRayleighQuot`, `InformationTheory.krawtchoukRayleighQuot_def`,
  `InformationTheory.krawtchoukRayleighQuot_zero_right`,
  `InformationTheory.krawtchoukRayleighQuot_eq_two_mul_sum_div`,
  `InformationTheory.sqrt_mul_sub_le_krawtchoukRayleighQuot`,
  `InformationTheory.krawtchoukRayleighQuot_le_krawtchoukTruncMaxEig`.
-/

public section

namespace InformationTheory

open Finset

/-! ### 1. Tridiagonal Action and Quadratic Form Bounds -/

section ActionAndQuadForm

private lemma truncMatrix_two_diag (n t : ℕ) (i : Fin (t + 1)) :
    Real.krawtchoukTruncMatrix 2 n t i i = 0 := by
  simp

private lemma truncMatrix_two_super (n t : ℕ) {i j : Fin (t + 1)} (hij : j.val = i.val + 1) :
    Real.krawtchoukTruncMatrix 2 n t i j =
      Real.sqrt (((i.val : ℝ) + 1) * ((n - i.val : ℕ) : ℝ)) := by
  rw [Real.krawtchoukTruncMatrix_super 2 n t hij]
  norm_num

private lemma truncMatrix_two_sub (n t : ℕ) {i j : Fin (t + 1)} (hij : i.val = j.val + 1) :
    Real.krawtchoukTruncMatrix 2 n t i j =
      Real.sqrt (((j.val : ℝ) + 1) * ((n - j.val : ℕ) : ℝ)) := by
  rw [Real.krawtchoukTruncMatrix_sub 2 n t hij]
  norm_num

/-- Explicit row action of `Real.krawtchoukTruncMatrix 2 n t` on any vector `y : Fin (t + 1) → ℝ`,
splitting into its single superdiagonal and single subdiagonal neighbors. -/
theorem sum_krawtchoukTruncMatrix_two_mul (n t : ℕ) (i : Fin (t + 1)) (y : Fin (t + 1) → ℝ) :
    ∑ j : Fin (t + 1), Real.krawtchoukTruncMatrix 2 n t i j * y j =
      (if hi : i.val < t then
        Real.sqrt (((i.val : ℝ) + 1) * ((n - i.val : ℕ) : ℝ)) * y ⟨i.val + 1, by omega⟩
      else 0) +
      (if hi0 : 0 < i.val then
        Real.sqrt ((i.val : ℝ) * ((n + 1 - i.val : ℕ) : ℝ)) * y ⟨i.val - 1, by omega⟩
      else 0) := by
  have hmem : ∀ j : Fin (t + 1), Real.krawtchoukTruncMatrix 2 n t i j * y j =
      (if j.val = i.val + 1 then Real.krawtchoukTruncMatrix 2 n t i j * y j else 0) +
      (if i.val = j.val + 1 then Real.krawtchoukTruncMatrix 2 n t i j * y j else 0) :=
    fun j ↦ by
      by_cases h1 : j.val = i.val + 1
      · rw [ite_eq_left h1, ite_eq_right (by omega : i.val ≠ j.val + 1), add_zero]
      · by_cases h2 : i.val = j.val + 1
        · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
        · have h0 : Real.krawtchoukTruncMatrix 2 n t i j = 0 := by
            by_cases h00 : i.val = j.val
            · rw [Fin.ext h00]; exact truncMatrix_two_diag n t j
            · rw [Real.krawtchoukTruncMatrix_def, ite_eq_right h00, ite_eq_right h1,
                ite_eq_right h2]
          rw [h0, zero_mul, ite_eq_right h1, ite_eq_right h2, add_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hmem j, Finset.sum_add_distrib]
  congr 1
  · split_ifs with hit
    · rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
      · rw [ite_eq_left rfl, truncMatrix_two_super n t rfl]
      · intro j _ hj; exact ite_eq_right (fun heq ↦ hj (Fin.ext heq))
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
  · split_ifs with hi0
    · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · rw [ite_eq_left (by dsimp; omega), truncMatrix_two_sub n t (by dsimp; omega)]
        have hcast : (((i.val - 1 : ℕ) : ℝ) + 1) = (i.val : ℝ) := by
          rw [Nat.cast_sub hi0, Nat.cast_one]; ring
        have hsub : n - (i.val - 1) = n + 1 - i.val := by omega
        rw [hcast, hsub]
      · intro j _ hj; exact ite_eq_right (fun heq ↦ hj (Fin.ext (by dsimp; omega)))
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)

private lemma truncMatrix_two_row_sum_le (n t : ℕ) (i : Fin (t + 1)) :
    ∑ j : Fin (t + 1), Real.krawtchoukTruncMatrix 2 n t i j ≤
      2 * Real.sqrt ((t : ℝ) * (n : ℝ)) := by
  have hact := sum_krawtchoukTruncMatrix_two_mul n t i (fun _ ↦ 1)
  simp only [mul_one, dite_eq_ite] at hact
  rw [hact]
  have h1 : (if i.val < t then Real.sqrt (((i.val : ℝ) + 1) * ((n - i.val : ℕ) : ℝ)) else 0) ≤
      Real.sqrt ((t : ℝ) * (n : ℝ)) := by
    split_ifs with hit
    · refine Real.sqrt_le_sqrt (mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      · exact_mod_cast (by omega : i.val + 1 ≤ t)
      · exact_mod_cast Nat.sub_le n i.val
    · exact Real.sqrt_nonneg _
  have h2 : (if 0 < i.val then Real.sqrt ((i.val : ℝ) * ((n + 1 - i.val : ℕ) : ℝ)) else 0) ≤
      Real.sqrt ((t : ℝ) * (n : ℝ)) := by
    split_ifs with hi0
    · refine Real.sqrt_le_sqrt (mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      · exact_mod_cast (Nat.lt_succ_iff.mp i.2)
      · exact_mod_cast (by omega : n + 1 - i.val ≤ n)
    · exact Real.sqrt_nonneg _
  linarith

private lemma quadForm_truncMatrix_two_le_two_mul_sqrt (n t : ℕ) (u : Fin (t + 1) → ℝ) :
    ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * u i * u j ≤
      2 * Real.sqrt ((t : ℝ) * (n : ℝ)) * ∑ i, u i ^ 2 := by
  have h2 : ∀ i j : Fin (t + 1),
      2 * (Real.krawtchoukTruncMatrix 2 n t i j * u i * u j) ≤
        Real.krawtchoukTruncMatrix 2 n t i j * (u i ^ 2 + u j ^ 2) := fun i j ↦ by
    have hnn := mul_nonneg (Real.krawtchoukTruncMatrix_nonneg (by norm_num : (2 : ℝ) ≤ 2) n t i j)
      (sq_nonneg (u i - u j))
    linarith
  have hsum : 2 * (∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * u i * u j) ≤
      ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * (u i ^ 2 + u j ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ h2 i j
  have hsplit : ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * (u i ^ 2 + u j ^ 2) =
      (∑ i, (∑ j, Real.krawtchoukTruncMatrix 2 n t i j) * u i ^ 2) +
        ∑ j, (∑ i, Real.krawtchoukTruncMatrix 2 n t j i) * u j ^ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul ..).symm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.krawtchoukTruncMatrix_symm]
  have hrow1 : ∑ i, (∑ j, Real.krawtchoukTruncMatrix 2 n t i j) * u i ^ 2 ≤
      2 * Real.sqrt ((t : ℝ) * n) * ∑ i, u i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (truncMatrix_two_row_sum_le n t i) (sq_nonneg _)
  have hrow2 : ∑ j, (∑ i, Real.krawtchoukTruncMatrix 2 n t j i) * u j ^ 2 ≤
      2 * Real.sqrt ((t : ℝ) * n) * ∑ j, u j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (truncMatrix_two_row_sum_le n t j) (sq_nonneg _)
  linarith

end ActionAndQuadForm

/-! ### 2. Maximal Eigenvalue of `Real.krawtchoukTruncMatrix 2` -/

section MaxEigenvalue

/-- Maximal eigenvalue (Rayleigh quotient supremum) of the `(t + 1) × (t + 1)` binary
tridiagonal Krawtchouk matrix `Real.krawtchoukTruncMatrix 2 n t`. -/
noncomputable def krawtchoukTruncMaxEig (n t : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ u : Fin (t + 1) → ℝ, ∑ i, u i ^ 2 = 1 ∧
    x = ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * u i * u j}

/-- Definitional expansion of `InformationTheory.krawtchoukTruncMaxEig`. -/
theorem krawtchoukTruncMaxEig_def (n t : ℕ) :
    krawtchoukTruncMaxEig n t =
      sSup {x : ℝ | ∃ u : Fin (t + 1) → ℝ, ∑ i, u i ^ 2 = 1 ∧
        x = ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * u i * u j} := by
  rfl

private lemma rayleighSet_nonempty (n t : ℕ) :
    {x : ℝ | ∃ u : Fin (t + 1) → ℝ, ∑ i, u i ^ 2 = 1 ∧
      x = ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * u i * u j}.Nonempty := by
  refine ⟨_, Pi.single 0 1, ?_, rfl⟩
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro hm; exact absurd (Finset.mem_univ 0) hm

private lemma rayleighSet_bddAbove (n t : ℕ) :
    BddAbove {x : ℝ | ∃ u : Fin (t + 1) → ℝ, ∑ i, u i ^ 2 = 1 ∧
      x = ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * u i * u j} := by
  refine ⟨2 * Real.sqrt ((t : ℝ) * (n : ℝ)), ?_⟩
  rintro x ⟨u, hu, rfl⟩
  have h := quadForm_truncMatrix_two_le_two_mul_sqrt n t u
  rwa [hu, mul_one] at h

/-- **Rayleigh quadratic form bound**: for any vector `u : Fin (t + 1) → ℝ`,
`∑ i, ∑ j, M i j * u i * u j ≤ krawtchoukTruncMaxEig n t * ∑ i, u i ^ 2`. -/
theorem quadForm_krawtchoukTruncMatrix_two_le (n t : ℕ) (u : Fin (t + 1) → ℝ) :
    ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * u i * u j ≤
      krawtchoukTruncMaxEig n t * ∑ i, u i ^ 2 := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i)) with h0 | hpos
  · have hu : ∀ i, u i = 0 := fun i ↦ by
      have hsq : u i ^ 2 ≤ 0 :=
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans_eq h0.symm
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    simp [hu]
  · let c : ℝ := Real.sqrt (∑ i, u i ^ 2)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hpos
    let u' : Fin (t + 1) → ℝ := fun i ↦ u i / c
    have hu'_norm : ∑ i, u' i ^ 2 = 1 := by
      simp only [u', div_pow, ← Finset.sum_div, c, Real.sq_sqrt hpos.le, div_self hpos.ne']
    have hsup : ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * u' i * u' j ≤
        krawtchoukTruncMaxEig n t := by
      rw [krawtchoukTruncMaxEig_def]
      exact le_csSup (rayleighSet_bddAbove n t) ⟨u', hu'_norm, rfl⟩
    have hscale : ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * u i * u j =
        (∑ i, u i ^ 2) * ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * u' i * u' j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc2 : c ^ 2 = ∑ r, u r ^ 2 := Real.sq_sqrt hpos.le
      dsimp [u']; field_simp [hc_pos.ne']; rw [hc2]
    rw [hscale, mul_comm (krawtchoukTruncMaxEig n t)]
    exact mul_le_mul_of_nonneg_left hsup hpos.le

private lemma quadForm_truncMatrix_two_le_of_pos_eigenvector {n t : ℕ}
    {v : Fin (t + 1) → ℝ} {lam : ℝ} (hv : ∀ i, 0 < v i)
    (heig : ∀ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * v j = lam * v i)
    (u : Fin (t + 1) → ℝ) :
    ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * u i * u j ≤ lam * ∑ i, u i ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
      Real.krawtchoukTruncMatrix 2 n t i j * v i * v j * (u i / v i - u j / v j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg
      (mul_nonneg (Real.krawtchoukTruncMatrix_nonneg (by norm_num : (2 : ℝ) ≤ 2) n t i j)
        (hv i).le) (hv j).le) (sq_nonneg _)
  have hterm : ∀ i j : Fin (t + 1),
      Real.krawtchoukTruncMatrix 2 n t i j * v i * v j * (u i / v i - u j / v j) ^ 2 =
        Real.krawtchoukTruncMatrix 2 n t i j * (u i ^ 2 / v i) * v j +
          Real.krawtchoukTruncMatrix 2 n t i j * v i * (u j ^ 2 / v j) -
          2 * (Real.krawtchoukTruncMatrix 2 n t i j * u i * u j) := fun i j ↦ by
    have hvi : v i ≠ 0 := (hv i).ne'
    have hvj : v j ≠ 0 := (hv j).ne'
    field_simp [hvi, hvj]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hnn
  have hs1 : ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * (u i ^ 2 / v i) * v j =
      lam * ∑ i, u i ^ 2 := by
    calc ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * (u i ^ 2 / v i) * v j
        = ∑ i, (u i ^ 2 / v i) * ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * v j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i, (u i ^ 2 / v i) * (lam * v i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [heig i]
      _ = lam * ∑ i, u i ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hvi : v i ≠ 0 := (hv i).ne'
          field_simp [hvi]
  have hs2 : ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * v i * (u j ^ 2 / v j) =
      lam * ∑ j, u j ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, Real.krawtchoukTruncMatrix 2 n t i j * v i * (u j ^ 2 / v j)
        = ∑ j, (u j ^ 2 / v j) * ∑ i, Real.krawtchoukTruncMatrix 2 n t j i * v i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.krawtchoukTruncMatrix_symm]; ring
      _ = ∑ j, (u j ^ 2 / v j) * (lam * v j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [heig j]
      _ = lam * ∑ j, u j ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hvj : v j ≠ 0 := (hv j).ne'
          field_simp [hvj]
  have hs3 : ∑ i, ∑ j, 2 * (Real.krawtchoukTruncMatrix 2 n t i j * u i * u j) =
      2 * ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * u i * u j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
  rw [hs1, hs2, hs3] at hnn
  linarith

/-- If `Real.krawtchoukTruncMatrix 2 n t` has an entrywise strictly positive eigenvector `v` with
eigenvalue `lam`, then `krawtchoukTruncMaxEig n t = lam`. -/
theorem krawtchoukTruncMaxEig_eq_of_pos_eigenvector {n t : ℕ}
    {v : Fin (t + 1) → ℝ} {lam : ℝ} (hv : ∀ i, 0 < v i)
    (heig : ∀ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * v j = lam * v i) :
    krawtchoukTruncMaxEig n t = lam := by
  have hnorm_pos : 0 < ∑ i, v i ^ 2 :=
    Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hv i)) Finset.univ_nonempty
  let c : ℝ := Real.sqrt (∑ i, v i ^ 2)
  let v' : Fin (t + 1) → ℝ := fun i ↦ v i / c
  have hv'_norm : ∑ i, v' i ^ 2 = 1 := by
    simp only [v', div_pow, ← Finset.sum_div, c, Real.sq_sqrt hnorm_pos.le,
      div_self hnorm_pos.ne']
  have hv'_quad : ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * v' i * v' j = lam := by
    calc ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * (v i / c) * (v j / c)
        = ∑ i, (v i / c ^ 2) * ∑ j, Real.krawtchoukTruncMatrix 2 n t i j * v j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i, (v i / c ^ 2) * (lam * v i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [heig i]
      _ = lam * ((∑ i, v i ^ 2) / c ^ 2) := by
          rw [Finset.sum_div, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = lam := by rw [Real.sq_sqrt hnorm_pos.le, div_self hnorm_pos.ne', mul_one]
  refine le_antisymm ?_ ?_
  · refine csSup_le (rayleighSet_nonempty n t) ?_
    rintro x ⟨u, hu, rfl⟩
    have h := quadForm_truncMatrix_two_le_of_pos_eigenvector hv heig u
    rwa [hu, mul_one] at h
  · rw [krawtchoukTruncMaxEig_def]
    exact le_csSup (rayleighSet_bddAbove n t) ⟨v', hv'_norm, hv'_quad.symm⟩

/-- Boundary value at `t = 0`: the `1 × 1` matrix `S_0 = [0]` has maximal eigenvalue `0`. -/
@[simp, grind =]
theorem krawtchoukTruncMaxEig_zero (n : ℕ) : krawtchoukTruncMaxEig n 0 = 0 := by
  refine krawtchoukTruncMaxEig_eq_of_pos_eigenvector (v := fun _ ↦ 1) (fun _ ↦ one_pos) fun i ↦ ?_
  simp [Fin.eq_zero i]

/-- Boundary value at `t = n`: the `(n + 1) × (n + 1)` matrix `S_n` has maximal eigenvalue `n`,
attained at the strictly positive vector `j ↦ √(n.choose j)`. -/
@[simp]
theorem krawtchoukTruncMaxEig_self (n : ℕ) : krawtchoukTruncMaxEig n n = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let v : Fin (n + 1) → ℝ := fun i ↦ Real.krawtchoukOrtho 2 n i.1 0
  have hv_pos : ∀ i : Fin (n + 1), 0 < v i := fun i ↦ by
    dsimp [v]
    rw [Real.krawtchoukOrtho_zero_wt (by norm_num : (1 : ℝ) ≤ 2)]
    exact Real.krawtchoukNormWeight_pos (by norm_num) (Nat.lt_succ_iff.mp i.2)
  refine krawtchoukTruncMaxEig_eq_of_pos_eigenvector hv_pos fun i ↦ ?_
  rw [sum_krawtchoukTruncMatrix_two_mul]
  by_cases hlt : i.1 < n
  · have h3 := Real.krawtchoukOrtho_three_term (by norm_num : (1 : ℝ) < 2) hlt (Nat.zero_le n)
    simp only [Nat.cast_zero, mul_zero, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num, mul_one,
      show (2 : ℝ) - 2 = 0 by norm_num, zero_mul, add_zero] at h3
    rw [dite_eq_left hlt]
    by_cases hgt : 0 < i.1
    · rw [dite_eq_left hgt]
      rw [ite_eq_right (by omega : i.1 ≠ 0)] at h3
      have hcast : (((i.1 - 1 : ℕ) : ℝ) + 1) = (i.1 : ℝ) := by
        rw [Nat.cast_sub hgt, Nat.cast_one]; ring
      have hsub : n - (i.1 - 1) = n + 1 - i.1 := by omega
      dsimp [v] at h3 ⊢
      rw [hcast, hsub] at h3
      linarith
    · have hi0 : i.1 = 0 := by omega
      rw [dite_eq_right hgt, add_zero]
      rw [hi0, ite_eq_left rfl, add_zero] at h3
      dsimp [v]; rw [hi0]; linarith
  · have hin : i.1 = n := by omega
    rw [dite_eq_right hlt, zero_add, dite_eq_left (by omega : 0 < i.1)]
    have hv_eq : ∀ m (hm : m ≤ n), v ⟨m, Nat.lt_succ_of_le hm⟩ = Real.sqrt (n.choose m) :=
      fun m _ ↦ by
      dsimp [v]
      rw [Real.krawtchoukOrtho_zero_wt (by norm_num : (1 : ℝ) ≤ 2), Real.krawtchoukNormWeight_def]
      norm_num
    rw [hv_eq (i.1 - 1) (by omega), hv_eq i.1 (by omega), hin, Nat.choose_self, Nat.cast_one,
      Real.sqrt_one, mul_one, show n + 1 - n = 1 by omega, Nat.cast_one, mul_one,
      Nat.choose_symm hn, Nat.choose_one_right]
    norm_num [Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- **Gershgorin / row-sum upper bound**: `krawtchoukTruncMaxEig n k ≤ 2 √(k n)` for all
`n k : ℕ`. -/
theorem krawtchoukTruncMaxEig_le_two_mul_sqrt (n k : ℕ) :
    krawtchoukTruncMaxEig n k ≤ 2 * Real.sqrt ((k : ℝ) * (n : ℝ)) := by
  refine csSup_le (rayleighSet_nonempty n k) ?_
  rintro x ⟨u, hu, rfl⟩
  have h := quadForm_truncMatrix_two_le_two_mul_sqrt n k u
  rwa [hu, mul_one] at h

/-- For `1 ≤ k` and `1 ≤ n`, testing `(1/√2, 1/√2, 0, …)` gives
`√n ≤ krawtchoukTruncMaxEig n k`. -/
theorem sqrt_le_krawtchoukTruncMaxEig {n k : ℕ} (hk : 1 ≤ k) (_hn : 1 ≤ n) :
    Real.sqrt n ≤ krawtchoukTruncMaxEig n k := by
  let i₀ : Fin (k + 1) := ⟨0, by omega⟩
  let i₁ : Fin (k + 1) := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let u : Fin (k + 1) → ℝ := fun i ↦ if i = i₀ ∨ i = i₁ then 1 / Real.sqrt 2 else 0
  have hu_norm : ∑ i : Fin (k + 1), u i ^ 2 = 1 := by
    have hsplit : ∑ i : Fin (k + 1), u i ^ 2 = u i₀ ^ 2 + u i₁ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, u i ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have h1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
          have h0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [u, h0, h1]
      rw [hrest, add_zero]
    rw [hsplit]
    simp only [u, true_or, or_true, ↓reduceIte, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hu_quad : ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n k i j * u i * u j = Real.sqrt n := by
    have hterm : ∀ i : Fin (k + 1),
        (∑ j : Fin (k + 1), Real.krawtchoukTruncMatrix 2 n k i j * u i * u j) =
          if i = i₀ then Real.krawtchoukTruncMatrix 2 n k i₀ i₁ * (1 / 2 : ℝ)
          else if i = i₁ then Real.krawtchoukTruncMatrix 2 n k i₁ i₀ * (1 / 2 : ℝ)
          else 0 := fun i ↦ by
      by_cases hi0 : i = i₀
      · subst hi0
        rw [ite_eq_left rfl, Finset.sum_eq_single i₁]
        · simp [u, mul_assoc]; ring_nf; norm_num
        · intro j _ hj1
          by_cases hj0 : j = i₀
          · subst hj0; rw [truncMatrix_two_diag]; simp
          · simp [u, hj0, hj1]
        · intro hm; exact absurd (Finset.mem_univ i₁) hm
      · by_cases hi1 : i = i₁
        · subst hi1
          rw [ite_eq_right hi0, ite_eq_left rfl, Finset.sum_eq_single i₀]
          · simp [u, mul_assoc]; ring_nf; norm_num
          · intro j _ hj0
            by_cases hj1 : j = i₁
            · subst hj1; rw [truncMatrix_two_diag]; simp
            · simp [u, hj0, hj1]
          · intro hm; exact absurd (Finset.mem_univ i₀) hm
        · rw [ite_eq_right hi0, ite_eq_right hi1]
          exact Finset.sum_eq_zero fun j _ ↦ by simp [u, hi0, hi1]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁,
        (if i = i₀ then Real.krawtchoukTruncMatrix 2 n k i₀ i₁ * (1 / 2 : ℝ)
        else if i = i₁ then Real.krawtchoukTruncMatrix 2 n k i₁ i₀ * (1 / 2 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have h1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
        have h0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [h0, h1]
    rw [ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl, hrest, add_zero,
      Real.krawtchoukTruncMatrix_symm 2 n k i₁ i₀, truncMatrix_two_super n k (by simp [i₀, i₁])]
    simp [i₀]; ring
  rw [krawtchoukTruncMaxEig_def]
  exact le_csSup (rayleighSet_bddAbove n k) ⟨u, hu_norm, hu_quad.symm⟩

/-- Strict positivity of `krawtchoukTruncMaxEig n k` for `1 ≤ k` and `1 ≤ n`. -/
theorem krawtchoukTruncMaxEig_pos {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    0 < krawtchoukTruncMaxEig n k :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) (sqrt_le_krawtchoukTruncMaxEig hk hn)

/-- Whenever `k < n`, `krawtchoukTruncMaxEig n k < n`. -/
theorem krawtchoukTruncMaxEig_lt_self {n k : ℕ} (hkn : k < n) :
    krawtchoukTruncMaxEig n k < n := by
  obtain ⟨v, lam, hv_pos, _, _, heig, _⟩ :=
    Real.exists_pos_eigenvector_krawtchoukTruncMatrix (by norm_num : (2 : ℝ) ≤ 2) hkn
  have hlam : krawtchoukTruncMaxEig n k = lam :=
    krawtchoukTruncMaxEig_eq_of_pos_eigenvector hv_pos heig
  have hlin := Real.krawtchoukOrtho_weighted_linear_eq (by norm_num : (1 : ℝ) < 2) hkn heig
    (Nat.zero_le n)
  simp only [Nat.cast_zero, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num, one_mul, mul_one] at hlin
  have hrhs_pos : 0 < (v ⟨k, Nat.lt_succ_self k⟩ *
      Real.sqrt (((k : ℝ) + 1) * ((n - k : ℕ) : ℝ)) / 2) *
      Real.krawtchoukOrtho 2 n (k + 1) 0 := by
    have hvk : 0 < v ⟨k, Nat.lt_succ_self k⟩ := hv_pos _
    have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
    have hwt : 0 < Real.krawtchoukOrtho 2 n (k + 1) 0 := by
      rw [Real.krawtchoukOrtho_zero_wt (by norm_num : (1 : ℝ) ≤ 2)]
      exact Real.krawtchoukNormWeight_pos (by norm_num) hkn
    positivity
  have hsum_pos : 0 < ∑ j : Fin (k + 1), v j * Real.krawtchoukOrtho 2 n j.1 0 :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hv_pos j) (by
      rw [Real.krawtchoukOrtho_zero_wt (by norm_num : (1 : ℝ) ≤ 2)]
      exact Real.krawtchoukNormWeight_pos (by norm_num) (by omega))) Finset.univ_nonempty
  have hfac_pos : 0 < ((n : ℝ) - lam) / 2 :=
    pos_of_mul_pos_left (hlin ▸ hrhs_pos) hsum_pos.le
  linarith

/-- Strict monotonicity of the maximal eigenvalue across matrix sizes: for `t < n`,
`krawtchoukTruncMaxEig n t < krawtchoukTruncMaxEig n (t + 1)`. -/
theorem krawtchoukTruncMaxEig_strictMono {n t : ℕ} (htn : t < n) :
    krawtchoukTruncMaxEig n t < krawtchoukTruncMaxEig n (t + 1) := by
  obtain ⟨v, lam, hv_pos, hv_norm, hlam_nn, heig, _⟩ :=
    Real.exists_pos_eigenvector_krawtchoukTruncMatrix (by norm_num : (2 : ℝ) ≤ 2) htn
  have hlam : krawtchoukTruncMaxEig n t = lam :=
    krawtchoukTruncMaxEig_eq_of_pos_eigenvector hv_pos heig
  rw [hlam]
  let bt : ℝ := Real.sqrt (((t : ℝ) + 1) * ((n - t : ℕ) : ℝ))
  have hbt_pos : 0 < bt := by
    dsimp [bt]
    have hnt : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt htn
    positivity
  have hvt_pos : 0 < v ⟨t, Nat.lt_succ_self t⟩ := hv_pos _
  let s : ℝ := bt * v ⟨t, Nat.lt_succ_self t⟩ / (lam + 1)
  have hs_pos : 0 < s := by dsimp [s]; positivity
  let normFac : ℝ := Real.sqrt (1 + s ^ 2)
  let w : Fin (t + 2) → ℝ := fun j ↦ if hj : j.1 < t + 1 then v ⟨j.1, hj⟩ else s
  let u : Fin (t + 2) → ℝ := fun j ↦ w j / normFac
  have hw_cast : ∀ j : Fin (t + 1), w j.castSucc = v j := fun j ↦ dite_eq_left j.2
  have hw_last : w (Fin.last (t + 1)) = s :=
    dite_eq_right (lt_irrefl (t + 1))
  have hu_norm : ∑ j : Fin (t + 2), u j ^ 2 = 1 := by
    have hw_sq : ∑ j : Fin (t + 2), w j ^ 2 = 1 + s ^ 2 := by
      rw [Fin.sum_univ_castSucc, hw_last]
      have hpre : ∑ j : Fin (t + 1), w j.castSucc ^ 2 = 1 := by
        simpa [hw_cast] using hv_norm
      rw [hpre]
    simp only [u, div_pow, ← Finset.sum_div, hw_sq, normFac,
      Real.sq_sqrt (by positivity : 0 ≤ 1 + s ^ 2)]
    exact div_self (by positivity)
  have hw_quad : ∑ i : Fin (t + 2), ∑ j : Fin (t + 2),
      Real.krawtchoukTruncMatrix 2 n (t + 1) i j * w i * w j =
        lam + 2 * bt * v ⟨t, Nat.lt_succ_self t⟩ * s := by
    have hrow : ∀ i : Fin (t + 2),
        (∑ j : Fin (t + 2), Real.krawtchoukTruncMatrix 2 n (t + 1) i j * w i * w j) =
          w i * ∑ j : Fin (t + 2), Real.krawtchoukTruncMatrix 2 n (t + 1) i j * w j := fun i ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hrow]
    rw [Fin.sum_univ_castSucc]
    have hpre_row : ∀ i : Fin (t + 1),
        w i.castSucc *
            ∑ j : Fin (t + 2), Real.krawtchoukTruncMatrix 2 n (t + 1) i.castSucc j * w j =
          v i * (lam * v i) + (if i.1 = t then v ⟨t, Nat.lt_succ_self t⟩ * bt * s else 0) :=
      fun i ↦ by
        rw [hw_cast i, Fin.sum_univ_castSucc, hw_last]
        have hsub_sum : ∑ j : Fin (t + 1),
            Real.krawtchoukTruncMatrix 2 n (t + 1) i.castSucc j.castSucc * w j.castSucc =
              lam * v i := by
          rw [← heig i]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hw_cast j]; rfl
        rw [hsub_sum]
        by_cases hit : i.1 = t
        · have hij : (Fin.last (t + 1) : Fin (t + 2)).1 = i.castSucc.1 + 1 := by simp [hit]
          rw [ite_eq_left hit, truncMatrix_two_super n (t + 1) hij]
          have hi_eq : i = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext hit
          simp only [Fin.val_castSucc, hi_eq]
          dsimp [bt]; ring
        · have hne1 : i.castSucc.1 ≠ (Fin.last (t + 1)).1 := by simp; omega
          have hne2 : (Fin.last (t + 1)).1 ≠ i.castSucc.1 + 1 := by simp; omega
          have hne3 : i.castSucc.1 ≠ (Fin.last (t + 1)).1 + 1 := by simp; omega
          have h0 : Real.krawtchoukTruncMatrix 2 n (t + 1) i.castSucc (Fin.last (t + 1)) = 0 := by
            rw [Real.krawtchoukTruncMatrix_def, ite_eq_right hne1, ite_eq_right hne2,
              ite_eq_right hne3]
          rw [ite_eq_right hit, h0, zero_mul, add_zero, add_zero]
    have hfirst : ∑ i : Fin (t + 1), w i.castSucc *
        ∑ j : Fin (t + 2), Real.krawtchoukTruncMatrix 2 n (t + 1) i.castSucc j * w j =
          lam + bt * v ⟨t, Nat.lt_succ_self t⟩ * s := by
      simp_rw [hpre_row, Finset.sum_add_distrib]
      have hlam_eq : ∑ i : Fin (t + 1), v i * (lam * v i) = lam := by
        calc ∑ i : Fin (t + 1), v i * (lam * v i) = lam * ∑ i, v i ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = lam := by rw [hv_norm, mul_one]
      have hs_eq : ∑ i : Fin (t + 1),
          (if i.1 = t then v ⟨t, Nat.lt_succ_self t⟩ * bt * s else 0) =
            bt * v ⟨t, Nat.lt_succ_self t⟩ * s := by
        rw [Finset.sum_eq_single ⟨t, Nat.lt_succ_self t⟩]
        · rw [ite_eq_left rfl]; ring
        · intro i _ hi; exact ite_eq_right (fun h ↦ hi (Fin.ext h))
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hlam_eq, hs_eq]
    have hlast : w (Fin.last (t + 1)) *
        ∑ j : Fin (t + 2), Real.krawtchoukTruncMatrix 2 n (t + 1) (Fin.last (t + 1)) j * w j =
          bt * v ⟨t, Nat.lt_succ_self t⟩ * s := by
      rw [sum_krawtchoukTruncMatrix_two_mul, hw_last,
        dite_eq_right (by simp : ¬ (Fin.last (t + 1)).1 < t + 1), zero_add,
        dite_eq_left (by simp : 0 < (Fin.last (t + 1)).1)]
      have hsub_idx : (⟨(Fin.last (t + 1)).1 - 1, by simp⟩ : Fin (t + 2)) =
          (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)).castSucc := by
        ext; simp
      rw [hsub_idx, hw_cast]
      have hcast : (((Fin.last (t + 1)).1 : ℝ) * ((n + 1 - (Fin.last (t + 1)).1 : ℕ) : ℝ)) =
          ((t : ℝ) + 1) * ((n - t : ℕ) : ℝ) := by
        simp only [Fin.val_last, Nat.succ_sub_succ_eq_sub]; push_cast; ring
      rw [hcast]; dsimp [bt]; ring
    rw [hfirst, hlast]; ring
  have hu_quad : ∑ i : Fin (t + 2), ∑ j : Fin (t + 2),
      Real.krawtchoukTruncMatrix 2 n (t + 1) i j * u i * u j =
        (lam + 2 * bt * v ⟨t, Nat.lt_succ_self t⟩ * s) / (1 + s ^ 2) := by
    calc ∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n (t + 1) i j * (w i / normFac) * (w j / normFac)
        = (∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n (t + 1) i j * w i * w j) / normFac ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (lam + 2 * bt * v ⟨t, Nat.lt_succ_self t⟩ * s) / (1 + s ^ 2) := by
          rw [hw_quad, Real.sq_sqrt (by positivity)]
  have hlt_quot : lam < (lam + 2 * bt * v ⟨t, Nat.lt_succ_self t⟩ * s) / (1 + s ^ 2) := by
    rw [lt_div_iff₀ (by positivity : 0 < 1 + s ^ 2)]
    have h1 : lam * s < bt * v ⟨t, Nat.lt_succ_self t⟩ := by
      have hs_eq : (lam + 1) * s = bt * v ⟨t, Nat.lt_succ_self t⟩ := by
        dsimp [s]; field_simp [(by positivity : lam + 1 ≠ 0)]
      nlinarith
    nlinarith
  exact hlt_quot.trans_le (by
    rw [krawtchoukTruncMaxEig_def]
    exact le_csSup (rayleighSet_bddAbove n (t + 1)) ⟨u, hu_norm, hu_quad.symm⟩)

end MaxEigenvalue

/-! ### 3. All-Ones Rayleigh Quotient -/

section RayleighQuotient

/-- The all-ones Rayleigh quotient
`(∑ i, ∑ j, Real.krawtchoukTruncMatrix 2 n k i j) / (k + 1)` of the binary Krawtchouk
tridiagonal matrix. -/
noncomputable def krawtchoukRayleighQuot (n k : ℕ) : ℝ :=
  (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), Real.krawtchoukTruncMatrix 2 n k i j) / ((k : ℝ) + 1)

/-- Definitional expansion of `InformationTheory.krawtchoukRayleighQuot`. -/
theorem krawtchoukRayleighQuot_def (n k : ℕ) :
    krawtchoukRayleighQuot n k =
      (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), Real.krawtchoukTruncMatrix 2 n k i j) /
        ((k : ℝ) + 1) := by
  rfl

@[simp, grind =]
theorem krawtchoukRayleighQuot_zero_right (n : ℕ) :
    krawtchoukRayleighQuot n 0 = 0 := by
  simp [krawtchoukRayleighQuot_def]

/-- Closed-form sum of off-diagonal entries for `krawtchoukRayleighQuot n k`. -/
theorem krawtchoukRayleighQuot_eq_two_mul_sum_div (n k : ℕ) :
    krawtchoukRayleighQuot n k =
      (2 * ∑ i ∈ Finset.range k, Real.sqrt (((i : ℝ) + 1) * ((n - i : ℕ) : ℝ))) /
        ((k : ℝ) + 1) := by
  rw [krawtchoukRayleighQuot_def]; congr 1
  have hrow : ∀ i : Fin (k + 1),
      ∑ j : Fin (k + 1), Real.krawtchoukTruncMatrix 2 n k i j =
        (if i.1 < k then Real.sqrt (((i.1 : ℝ) + 1) * ((n - i.1 : ℕ) : ℝ)) else 0) +
        (if 0 < i.1 then Real.sqrt ((i.1 : ℝ) * ((n + 1 - i.1 : ℕ) : ℝ)) else 0) := fun i ↦ by
    have hact := sum_krawtchoukTruncMatrix_two_mul n k i (fun _ ↦ 1)
    simpa only [mul_one, dite_eq_ite] using hact
  simp_rw [hrow, Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦
      if i < k then Real.sqrt (((i : ℝ) + 1) * ((n - i : ℕ) : ℝ)) else 0),
    Fin.sum_univ_eq_sum_range (fun i ↦
      if 0 < i then Real.sqrt ((i : ℝ) * ((n + 1 - i : ℕ) : ℝ)) else 0)]
  have hs1 : ∑ i ∈ Finset.range (k + 1),
        (if i < k then Real.sqrt (((i : ℝ) + 1) * ((n - i : ℕ) : ℝ)) else 0) =
      ∑ i ∈ Finset.range k, Real.sqrt (((i : ℝ) + 1) * ((n - i : ℕ) : ℝ)) := by
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl k), add_zero]
    exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_range.mp hi)
  have hs2 : ∑ i ∈ Finset.range (k + 1),
        (if 0 < i then Real.sqrt ((i : ℝ) * ((n + 1 - i : ℕ) : ℝ)) else 0) =
      ∑ i ∈ Finset.range k, Real.sqrt (((i : ℝ) + 1) * ((n - i : ℕ) : ℝ)) := by
    rw [Finset.sum_range_succ', ite_eq_right (lt_irrefl 0), add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ite_eq_left (Nat.succ_pos i), Nat.succ_sub_succ_eq_sub]
    push_cast; rfl
  rw [hs1, hs2, two_mul]

private lemma mul_add_one_sqrt_le_two_mul_sum_sqrt (k : ℕ) :
    ((k : ℝ) + 1) * Real.sqrt (k : ℝ) ≤
      2 * ∑ i ∈ Finset.range k, Real.sqrt ((i : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hmul : (m : ℝ) * Real.sqrt (m + 1 : ℝ) ≤ ((m : ℝ) + 1) * Real.sqrt (m : ℝ) := by
      have hsq : ((m : ℝ) * Real.sqrt (m + 1 : ℝ)) ^ 2 ≤
          (((m : ℝ) + 1) * Real.sqrt (m : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (m : ℝ) * Real.sqrt (m + 1 : ℝ)),
        ← Real.sqrt_sq (by positivity : 0 ≤ ((m : ℝ) + 1) * Real.sqrt (m : ℝ))]
      exact Real.sqrt_le_sqrt hsq
    push_cast; linarith

/-- **All-ones Rayleigh quotient lower bound**: `√(k (n - k)) ≤ krawtchoukRayleighQuot n k`. -/
theorem sqrt_mul_sub_le_krawtchoukRayleighQuot (n k : ℕ) :
    Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) ≤ krawtchoukRayleighQuot n k := by
  rw [krawtchoukRayleighQuot_eq_two_mul_sum_div, le_div_iff₀ (by positivity)]
  have hterm : ∀ i ∈ Finset.range k,
      Real.sqrt ((i : ℝ) + 1) * Real.sqrt ((n - k : ℕ) : ℝ) ≤
        Real.sqrt (((i : ℝ) + 1) * ((n - i : ℕ) : ℝ)) := fun i hi ↦ by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact_mod_cast Nat.sub_le_sub_left (Finset.mem_range.mp hi).le n
  calc Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * ((k : ℝ) + 1)
      = (((k : ℝ) + 1) * Real.sqrt (k : ℝ)) * Real.sqrt ((n - k : ℕ) : ℝ) := by
        rw [Real.sqrt_mul (by positivity)]; ring
    _ ≤ (2 * ∑ i ∈ Finset.range k, Real.sqrt ((i : ℝ) + 1)) * Real.sqrt ((n - k : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_add_one_sqrt_le_two_mul_sum_sqrt k) (by positivity)
    _ = 2 * ∑ i ∈ Finset.range k, Real.sqrt ((i : ℝ) + 1) * Real.sqrt ((n - k : ℕ) : ℝ) := by
        rw [mul_assoc, Finset.sum_mul]
    _ ≤ 2 * ∑ i ∈ Finset.range k, Real.sqrt (((i : ℝ) + 1) * ((n - i : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)

/-- **Rayleigh comparison**: `krawtchoukRayleighQuot n k ≤ krawtchoukTruncMaxEig n k`. -/
theorem krawtchoukRayleighQuot_le_krawtchoukTruncMaxEig (n k : ℕ) :
    krawtchoukRayleighQuot n k ≤ krawtchoukTruncMaxEig n k := by
  let c : ℝ := 1 / Real.sqrt ((k : ℝ) + 1)
  have hc2 : c ^ 2 = 1 / ((k : ℝ) + 1) := by
    dsimp [c]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  let u : Fin (k + 1) → ℝ := fun _ ↦ c
  have hu_norm : ∑ _i : Fin (k + 1), u _i ^ 2 = 1 := by
    simp [u, hc2]; field_simp
  have hu_quad : ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      Real.krawtchoukTruncMatrix 2 n k i j * u i * u j = krawtchoukRayleighQuot n k := by
    calc ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
          Real.krawtchoukTruncMatrix 2 n k i j * u i * u j
        = (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
            Real.krawtchoukTruncMatrix 2 n k i j) * c ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp [u]; ring
      _ = krawtchoukRayleighQuot n k := by
          rw [hc2, krawtchoukRayleighQuot_def]; ring
  rw [krawtchoukTruncMaxEig_def]
  exact le_csSup (rayleighSet_bddAbove n k) ⟨u, hu_norm, hu_quad.symm⟩

end RayleighQuotient

end InformationTheory
