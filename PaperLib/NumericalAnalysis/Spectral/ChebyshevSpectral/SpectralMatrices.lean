module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv

/-!
# Chebyshev Spectral Differentiation and Product Convolution Matrices

This module constructs the finite-dimensional modal spectral differentiation matrix $\mathbf{D}$,
the endpoint evaluation row vectors $\mathbf{t}$ (at $+1$) and $\mathbf{s}$ (at $-1$), and the
Chebyshev product convolution matrix $\mathbf{C}_v$ in the basis of Chebyshev polynomials of the
first kind $\{T_0, \dots, T_N\}$ over an arbitrary commutative ring $R$. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Polynomial.Chebyshev.chebyshevDiffMatrix`: the $(N + 1) \times (N + 1)$ Chebyshev
  spectral differentiation matrix $\mathbf{D}$ over a commutative ring $R$, with entries
  $D_{k,j} = j$ for $k = 0 < j$ odd, $D_{k,j} = 2j$ for $0 < k < j$ with $j + k$ odd, and $0$
  otherwise.
* `PaperLib.Polynomial.Chebyshev.chebyshevPosOneRow`,
  `PaperLib.Polynomial.Chebyshev.chebyshevNegOneRow`: the endpoint evaluation row vectors
  $t_k = T_k(1) = 1$ and $s_k = T_k(-1) = (-1)^k$.
* `PaperLib.Polynomial.Chebyshev.chebyshevMulMatrix`: the $(N + 1) \times (N + 1)$ Chebyshev
  product convolution matrix $\mathbf{C}_v$ over a commutative ring $R$ with invertible $2$.

## Main results

* `PaperLib.Polynomial.Chebyshev.derivative_T_eq_sum_chebyshevDiffMatrix`,
  `PaperLib.Polynomial.Chebyshev.derivative_sum_chebyshevT`,
  `PaperLib.Polynomial.Chebyshev.eval_derivative_sum_chebyshevT`: exact polynomial and pointwise
  differentiation identities $p'(x) = \sum_{k=0}^N (\mathbf{D}\hat{\mathbf{u}})_k T_k(x)$ for any
  polynomial $p = \sum_{j=0}^N \hat{u}_j T_j$ of degree at most $N$.
* `PaperLib.Polynomial.Chebyshev.chebyshevPosOneRow_dotProduct`,
  `PaperLib.Polynomial.Chebyshev.chebyshevNegOneRow_dotProduct`,
  `PaperLib.Polynomial.Chebyshev.chebyshevPosOneRow_vecMul_diffMatrix_apply`,
  `PaperLib.Polynomial.Chebyshev.chebyshevNegOneRow_vecMul_diffMatrix_apply`,
  `PaperLib.Polynomial.Chebyshev.chebyshevPosOneRow_vecMul_diffMatrix_dotProduct`,
  `PaperLib.Polynomial.Chebyshev.chebyshevNegOneRow_vecMul_diffMatrix_dotProduct`: exact boundary
  value and boundary derivative evaluations $\mathbf{t} \cdot \hat{\mathbf{u}} = p(1)$,
  $\mathbf{s} \cdot \hat{\mathbf{u}} = p(-1)$,
  $(\mathbf{t}\mathbf{D}) \cdot \hat{\mathbf{u}} = p'(1)$, and
  $(\mathbf{s}\mathbf{D}) \cdot \hat{\mathbf{u}} = p'(-1)$.
* `PaperLib.Polynomial.Chebyshev.chebyshevMulMatrix_one`,
  `PaperLib.Polynomial.Chebyshev.mul_sum_chebyshevT_eq_of_support_le`: exact polynomial
  multiplication law $u v = \sum_{k=0}^N (\mathbf{C}_v \hat{\mathbf{u}})_k T_k$ whenever
  $\deg u + \deg v \le N$.

## References

* J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC, Boca Raton, FL,
  2003, ISBN 978-0-8493-0355-5, doi:10.1201/9781420036114.
* J. Shen, T. Tang, and L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer Series in Computational Mathematics **41**, Springer, Berlin, 2011,
  doi:10.1007/978-3-540-71041-7.
* D. Gottlieb and S. A. Orszag, *Numerical Analysis of Spectral Methods: Theory and Applications*,
  SIAM, Philadelphia, PA, 1977, doi:10.1137/1.9781611970425.

## Tags

Chebyshev polynomials, spectral differentiation matrix, product convolution matrix, spectral methods
-/

public section

open scoped Matrix Polynomial
open Polynomial (X derivative)
open Polynomial.Chebyshev

namespace PaperLib.Polynomial.Chebyshev

/-! ### Section 1: Chebyshev Spectral Differentiation Matrix -/

section DiffMatrix

/-- The `(N + 1) × (N + 1)` Chebyshev spectral differentiation matrix `D` over a commutative ring
`R`, satisfying `(∑ j, c j • T_j)' = ∑ k, (D *ᵥ c) k • T_k`. Its `(k, j)` entry is `j` when
`k = 0 < j` with `j` odd, `2 * j` when `0 < k < j` with `j + k` odd, and `0` otherwise. -/
def chebyshevDiffMatrix (R : Type*) [CommRing R] (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun k j ↦
    if k.1 < j.1 ∧ Odd (j.1 + k.1) then
      if k.1 = 0 then (j.1 : R) else 2 * (j.1 : R)
    else 0

/-- Definitional unfolding of `PaperLib.Polynomial.Chebyshev.chebyshevDiffMatrix`. -/
theorem chebyshevDiffMatrix_def (R : Type*) [CommRing R] (N : ℕ) :
    chebyshevDiffMatrix R N = Matrix.of fun k j ↦
      if k.1 < j.1 ∧ Odd (j.1 + k.1) then
        if k.1 = 0 then (j.1 : R) else 2 * (j.1 : R)
      else 0 := by
  rfl

/-- Pointwise `(k, j)` entry formula for `chebyshevDiffMatrix R N`. -/
@[simp]
theorem chebyshevDiffMatrix_apply (R : Type*) [CommRing R] (N : ℕ) (k j : Fin (N + 1)) :
    chebyshevDiffMatrix R N k j =
      if k.1 < j.1 ∧ Odd (j.1 + k.1) then
        if k.1 = 0 then (j.1 : R) else 2 * (j.1 : R)
      else 0 := by
  rfl

/-- Entries of `chebyshevDiffMatrix R N` on or below the diagonal (`j ≤ k`) vanish. -/
theorem chebyshevDiffMatrix_apply_of_le {R : Type*} [CommRing R] {N : ℕ} {k j : Fin (N + 1)}
    (hkj : j.1 ≤ k.1) : chebyshevDiffMatrix R N k j = 0 := by
  simp [not_lt_of_ge hkj]

/-- Entries of `chebyshevDiffMatrix R N` vanish when `j + k` is even. -/
theorem chebyshevDiffMatrix_apply_of_not_odd {R : Type*} [CommRing R] {N : ℕ} {k j : Fin (N + 1)}
    (hodd : ¬Odd (j.1 + k.1)) : chebyshevDiffMatrix R N k j = 0 := by
  simp [hodd]

/-- Closed form for the `0`-th row of `chebyshevDiffMatrix R N`. -/
theorem chebyshevDiffMatrix_zero_row (R : Type*) [CommRing R] (N : ℕ) (j : Fin (N + 1)) :
    chebyshevDiffMatrix R N ⟨0, Nat.zero_lt_succ N⟩ j =
      if Odd j.1 then (j.1 : R) else 0 := by
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · simp [hj0]
  · simp [hjpos]

/-- Closed form for positive-index rows (`k = m + 1`) of `chebyshevDiffMatrix R N`. -/
theorem chebyshevDiffMatrix_succ_row (R : Type*) [CommRing R] (N : ℕ) (m : ℕ)
    (hm : m + 1 < N + 1) (j : Fin (N + 1)) :
    chebyshevDiffMatrix R N ⟨m + 1, hm⟩ j =
      if m + 1 < j.1 ∧ Odd (j.1 + (m + 1)) then 2 * (j.1 : R) else 0 := by
  simp

private def chebyshevDiffUnitEntry (R : Type*) [CommRing R] (k j : ℕ) : R :=
  if k < j ∧ Odd (j + k) then if k = 0 then 1 else 2 else 0

private lemma chebyshevDiffMatrix_eq_mul_unit (R : Type*) [CommRing R] (N : ℕ)
    (k j : Fin (N + 1)) :
    chebyshevDiffMatrix R N k j = (j.1 : R) * chebyshevDiffUnitEntry R k.1 j.1 := by
  simp only [chebyshevDiffMatrix_apply, chebyshevDiffUnitEntry]
  split_ifs <;> ring

private lemma chebyshevDiffUnitEntry_step (R : Type*) [CommRing R] (k m : ℕ) :
    chebyshevDiffUnitEntry R k (m + 3) - chebyshevDiffUnitEntry R k (m + 1) =
      if k = m + 2 then 2 else 0 := by
  simp only [chebyshevDiffUnitEntry]
  by_cases hkm2 : k = m + 2
  · subst hkm2
    have hlt1 : ¬(m + 2 < m + 1) := by omega
    have hlt2 : m + 2 < m + 3 := by omega
    have hodd : Odd (m + 3 + (m + 2)) := ⟨m + 2, by ring⟩
    simp [hlt1, hlt2, hodd]
  · have hodd_iff : Odd (m + 3 + k) ↔ Odd (m + 1 + k) := by
      refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨r + 1, by omega⟩⟩
      rcases r with _ | r'
      · exfalso
        omega
      · refine ⟨r', ?_⟩
        ring_nf at hr ⊢
        omega
    by_cases hlt1 : k < m + 1
    · have hlt2 : k < m + 3 := by omega
      simp only [hlt1, hlt2, true_and, hodd_iff, hkm2, ↓reduceIte]
      split_ifs <;> ring
    · by_cases hlt2 : k < m + 3
      · have hkeq : k = m + 1 := by omega
        subst hkeq
        have hnot1 : ¬Odd (m + 3 + (m + 1)) := by
          rintro ⟨r, hr⟩
          omega
        have hnot2 : ¬Odd (m + 1 + (m + 1)) := by
          rintro ⟨r, hr⟩
          omega
        simp [hnot1, hnot2]
      · simp [hlt1, hlt2, hkm2]

private lemma derivative_T_two_int : (T ℤ 2).derivative = 4 * X := by
  rw [T_two]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
    zero_mul, zero_add, Polynomial.derivative_X_pow, Nat.cast_ofNat, Polynomial.derivative_one,
    sub_zero, Polynomial.C_ofNat]
  ring

private lemma natCast_mul_derivative_T_add_two_sub_int (n : ℕ) :
    Polynomial.C (n : ℤ) * (T ℤ (n + 2)).derivative -
      Polynomial.C ((n : ℤ) + 2) * (T ℤ n).derivative =
      Polynomial.C (2 * (n : ℤ) * ((n : ℤ) + 2)) * T ℤ (n + 1) := by
  have h₁ := T_derivative_eq_U (R := ℤ) (n + 2)
  have h₂ := T_derivative_eq_U (R := ℤ) n
  have h₃ := two_mul_T_eq_U_sub_U ℤ ((n : ℤ) - 1)
  push_cast at h₁ h₂
  rw [show (n : ℤ) + 2 - 1 = (n : ℤ) + 1 by ring] at h₁
  rw [show (n : ℤ) - 1 + 2 = (n : ℤ) + 1 by ring] at h₃
  rw [h₁, h₂]
  simp only [map_add, map_mul, map_ofNat, Polynomial.C_eq_natCast]
  linear_combination (norm := ring_nf) -(n : ℤ[X]) * ((n : ℤ[X]) + 2) * h₃

private lemma derivative_T_int_eq_sum (N : ℕ) (j : Fin (N + 1)) :
    (T ℤ j.1).derivative =
      ∑ k : Fin (N + 1), Polynomial.C (chebyshevDiffMatrix ℤ N k j) * T ℤ k.1 := by
  rcases j with ⟨j, hj⟩
  induction j using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    have hone : (T ℤ 1).derivative = 1 := Polynomial.Chebyshev.derivative_T_one
    change (T ℤ 1).derivative = _
    rw [hone, Finset.sum_eq_single ⟨0, Nat.zero_lt_succ N⟩]
    · simp
    · intro k _ hk
      have hkpos : 1 ≤ k.1 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hk0 ↦ hk (Fin.ext hk0))
      have hzero : chebyshevDiffMatrix ℤ N k ⟨1, hj⟩ = 0 :=
        chebyshevDiffMatrix_apply_of_le (R := ℤ) (N := N) (k := k) (j := ⟨1, hj⟩) hkpos
      rw [hzero]
      simp
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  | more j ih0 _ =>
    rcases j with _ | m
    · have htwo : (T ℤ 2).derivative = 4 * X := derivative_T_two_int
      have h1lt : 1 < N + 1 := by omega
      change (T ℤ 2).derivative = _
      rw [htwo, Finset.sum_eq_single ⟨1, h1lt⟩]
      · simp [show Odd (2 + 1) from ⟨1, rfl⟩, show (2 : ℤ) * 2 = 4 by norm_num, T_one]
      · intro k _ hk
        have hkne : k.1 ≠ 1 := fun hk1 ↦ hk (Fin.ext hk1)
        rcases k with ⟨_ | k', hk'⟩
        · simp
        · simp only at hkne
          have hkgt : 2 ≤ k' + 1 := by omega
          have hzero : chebyshevDiffMatrix ℤ N ⟨k' + 1, hk'⟩ ⟨0 + 2, hj⟩ = 0 :=
            chebyshevDiffMatrix_apply_of_le (R := ℤ) (N := N)
              (k := ⟨k' + 1, hk'⟩) (j := ⟨0 + 2, hj⟩) hkgt
          rw [hzero]
          simp
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · have hm1 : m + 1 < N + 1 := by omega
      have hrec := natCast_mul_derivative_T_add_two_sub_int (m + 1)
      push_cast at hrec
      rw [show (m : ℤ) + 1 + 2 = (m : ℤ) + 3 by ring,
        show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring] at hrec
      have hrec' :
          Polynomial.C ((m : ℤ) + 1) * (T ℤ (m + 3)).derivative =
            Polynomial.C ((m : ℤ) + 3) * (T ℤ (m + 1)).derivative +
              Polynomial.C (2 * ((m : ℤ) + 1) * ((m : ℤ) + 3)) * T ℤ (m + 2) := by
        linear_combination hrec
      have ih_m1 :
          (T ℤ (m + 1)).derivative =
            ∑ k : Fin (N + 1), Polynomial.C (chebyshevDiffMatrix ℤ N k ⟨m + 1, hm1⟩) * T ℤ k.1 :=
        ih0 hm1
      rw [ih_m1] at hrec'
      have hsum_diff :
          (∑ k : Fin (N + 1), Polynomial.C (chebyshevDiffMatrix ℤ N k ⟨m + 3, hj⟩) * T ℤ k.1) -
            (∑ k : Fin (N + 1), Polynomial.C (chebyshevDiffMatrix ℤ N k ⟨m + 1, hm1⟩) * T ℤ k.1) =
              Polynomial.C ((m : ℤ) + 3) *
                (∑ k : Fin (N + 1),
                  Polynomial.C (chebyshevDiffUnitEntry ℤ k.1 (m + 3) -
                    chebyshevDiffUnitEntry ℤ k.1 (m + 1)) * T ℤ k.1) +
              Polynomial.C 2 * (∑ k : Fin (N + 1),
                Polynomial.C (chebyshevDiffUnitEntry ℤ k.1 (m + 1)) * T ℤ k.1) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [chebyshevDiffMatrix_eq_mul_unit, ← sub_mul, ← mul_assoc, ← map_mul, ← map_sub,
          ← add_mul, ← map_add]
        congr 2
        push_cast
        ring
      have hunit_sum :
          (∑ k : Fin (N + 1),
            Polynomial.C (chebyshevDiffUnitEntry ℤ k.1 (m + 3) -
              chebyshevDiffUnitEntry ℤ k.1 (m + 1)) * T ℤ k.1) =
            Polynomial.C 2 * T ℤ (m + 2) := by
        have hm2 : m + 2 < N + 1 := by omega
        rw [Finset.sum_eq_single ⟨m + 2, hm2⟩]
        · simp [chebyshevDiffUnitEntry_step]
        · intro k _ hk
          have hkne : k.1 ≠ m + 2 := fun h ↦ hk (Fin.ext h)
          simp [chebyshevDiffUnitEntry_step, hkne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      have hmul_unit :
          Polynomial.C ((m : ℤ) + 1) *
            (∑ k : Fin (N + 1),
              Polynomial.C (chebyshevDiffUnitEntry ℤ k.1 (m + 1)) * T ℤ k.1) =
            ∑ k : Fin (N + 1),
              Polynomial.C (chebyshevDiffMatrix ℤ N k ⟨m + 1, hm1⟩) * T ℤ k.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [chebyshevDiffMatrix_eq_mul_unit, ← mul_assoc, ← map_mul]
        congr 2
      have hsum_target :
          Polynomial.C ((m : ℤ) + 1) *
            (∑ k : Fin (N + 1), Polynomial.C (chebyshevDiffMatrix ℤ N k ⟨m + 3, hj⟩) * T ℤ k.1) =
            Polynomial.C ((m : ℤ) + 3) *
              (∑ k : Fin (N + 1),
                Polynomial.C (chebyshevDiffMatrix ℤ N k ⟨m + 1, hm1⟩) * T ℤ k.1) +
              Polynomial.C (2 * ((m : ℤ) + 1) * ((m : ℤ) + 3)) * T ℤ (m + 2) := by
        have hstep1 :
            (∑ k : Fin (N + 1), Polynomial.C (chebyshevDiffMatrix ℤ N k ⟨m + 3, hj⟩) * T ℤ k.1) =
              (∑ k : Fin (N + 1),
                Polynomial.C (chebyshevDiffMatrix ℤ N k ⟨m + 1, hm1⟩) * T ℤ k.1) +
                Polynomial.C ((m : ℤ) + 3) * (Polynomial.C 2 * T ℤ (m + 2)) +
                Polynomial.C 2 * (∑ k : Fin (N + 1),
                  Polynomial.C (chebyshevDiffUnitEntry ℤ k.1 (m + 1)) * T ℤ k.1) := by
          rw [← hunit_sum]
          linear_combination hsum_diff
        rw [hstep1]
        have hcoeff1 :
            Polynomial.C ((m : ℤ) + 1) + Polynomial.C 2 = Polynomial.C ((m : ℤ) + 3) := by
          rw [← map_add]
          congr 1
        have hcoeff2 :
            Polynomial.C ((m : ℤ) + 1) * (Polynomial.C ((m : ℤ) + 3) * Polynomial.C 2) =
              Polynomial.C (2 * ((m : ℤ) + 1) * ((m : ℤ) + 3)) := by
          rw [← map_mul, ← map_mul]
          congr 1
          ring
        calc
          Polynomial.C ((m : ℤ) + 1) *
              ((∑ k : Fin (N + 1),
                  Polynomial.C (chebyshevDiffMatrix ℤ N k ⟨m + 1, hm1⟩) * T ℤ k.1) +
                Polynomial.C ((m : ℤ) + 3) * (Polynomial.C 2 * T ℤ (m + 2)) +
                Polynomial.C 2 * (∑ k : Fin (N + 1),
                  Polynomial.C (chebyshevDiffUnitEntry ℤ k.1 (m + 1)) * T ℤ k.1))
            = (Polynomial.C ((m : ℤ) + 1) + Polynomial.C 2) *
                (∑ k : Fin (N + 1),
                  Polynomial.C (chebyshevDiffMatrix ℤ N k ⟨m + 1, hm1⟩) * T ℤ k.1) +
                (Polynomial.C ((m : ℤ) + 1) * (Polynomial.C ((m : ℤ) + 3) * Polynomial.C 2)) *
                  T ℤ (m + 2) := by
                linear_combination Polynomial.C 2 * hmul_unit
          _ = Polynomial.C ((m : ℤ) + 3) *
                (∑ k : Fin (N + 1),
                  Polynomial.C (chebyshevDiffMatrix ℤ N k ⟨m + 1, hm1⟩) * T ℤ k.1) +
                Polynomial.C (2 * ((m : ℤ) + 1) * ((m : ℤ) + 3)) * T ℤ (m + 2) := by
                rw [hcoeff1, hcoeff2]
      have hne0 : Polynomial.C ((m : ℤ) + 1) ≠ 0 := by
        rw [Ne, Polynomial.C_eq_zero]
        omega
      have hfinal := mul_left_cancel₀ hne0 (hrec'.trans hsum_target.symm)
      have hcast : ((m + 1 + 2 : ℕ) : ℤ) = (m : ℤ) + 3 := by
        push_cast
        ring
      change (T ℤ ((m + 1 + 2 : ℕ) : ℤ)).derivative = _
      rw [hcast]
      exact hfinal

private lemma map_intCast_T (R : Type*) [CommRing R] (n : ℕ) :
    (T ℤ n).map (Int.castRingHom R) = T R n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hZ : T ℤ (k + 2 : ℕ) = 2 * X * T ℤ (k + 1 : ℕ) - T ℤ (k : ℕ) := by
      have h := T_add_two ℤ (k : ℕ)
      norm_cast at h ⊢
    have hR : T R (k + 2 : ℕ) = 2 * X * T R (k + 1 : ℕ) - T R (k : ℕ) := by
      have h := T_add_two R (k : ℕ)
      norm_cast at h ⊢
    rw [hZ, hR, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_ofNat, Polynomial.map_X, ih0, ih1]

private lemma map_intCast_chebyshevDiffMatrix (R : Type*) [CommRing R] (N : ℕ)
    (k j : Fin (N + 1)) :
    Int.castRingHom R (chebyshevDiffMatrix ℤ N k j) = chebyshevDiffMatrix R N k j := by
  simp only [chebyshevDiffMatrix_apply]
  split_ifs <;> simp

/-- Exact spectral differentiation of the `j`-th Chebyshev polynomial `T_j` (`j ≤ N`) in the basis
`{T_0, ..., T_N}` over any commutative ring `R`. -/
theorem derivative_T_eq_sum_chebyshevDiffMatrix (R : Type*) [CommRing R] (N : ℕ)
    (j : Fin (N + 1)) :
    (T R j.1).derivative =
      ∑ k : Fin (N + 1), Polynomial.C (chebyshevDiffMatrix R N k j) * T R k.1 := by
  have h := congrArg (Polynomial.map (Int.castRingHom R)) (derivative_T_int_eq_sum N j)
  rw [← Polynomial.derivative_map, map_intCast_T, Polynomial.map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Polynomial.map_mul, Polynomial.map_C, map_intCast_T, map_intCast_chebyshevDiffMatrix]

/-- Exact spectral differentiation theorem: for any coefficient vector `c : Fin (N + 1) → R`, the
formal derivative of `∑ j, C (c j) * T_j` equals `∑ k, C ((D *ᵥ c) k) * T_k`. -/
theorem derivative_sum_chebyshevT (R : Type*) [CommRing R] (N : ℕ) (c : Fin (N + 1) → R) :
    (∑ j : Fin (N + 1), Polynomial.C (c j) * T R j.1).derivative =
      ∑ k : Fin (N + 1), Polynomial.C ((chebyshevDiffMatrix R N *ᵥ c) k) * T R k.1 := by
  rw [Polynomial.derivative_sum]
  have hterm :
      ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
        (Polynomial.C (c j) * T R j.1).derivative =
          ∑ k : Fin (N + 1),
            Polynomial.C (chebyshevDiffMatrix R N k j * c j) * T R k.1 := by
    intro j _
    rw [Polynomial.derivative_C_mul, derivative_T_eq_sum_chebyshevDiffMatrix, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← map_mul, mul_comm (c j)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, map_sum, Finset.sum_mul]

/-- Pointwise evaluation of the spectral differentiation identity at any `x : R`. -/
theorem eval_derivative_sum_chebyshevT (R : Type*) [CommRing R] (N : ℕ) (c : Fin (N + 1) → R)
    (x : R) :
    (∑ j : Fin (N + 1), Polynomial.C (c j) * T R j.1).derivative.eval x =
      ∑ k : Fin (N + 1), (chebyshevDiffMatrix R N *ᵥ c) k * (T R k.1).eval x := by
  rw [derivative_sum_chebyshevT]
  change Polynomial.evalRingHom x _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

end DiffMatrix

/-! ### Section 2: Endpoint Evaluation Row Vectors `t` and `s` -/

section EndpointRows

/-- The right-endpoint (`x = +1`) Chebyshev evaluation row vector `t_k = T_k(1) = 1`. -/
def chebyshevPosOneRow (R : Type*) [One R] (N : ℕ) : Fin (N + 1) → R :=
  fun _ ↦ 1

/-- Definitional unfolding of `PaperLib.Polynomial.Chebyshev.chebyshevPosOneRow`. -/
theorem chebyshevPosOneRow_def (R : Type*) [One R] (N : ℕ) :
    chebyshevPosOneRow R N = fun _ ↦ 1 := by
  rfl

/-- Pointwise entry formula for `chebyshevPosOneRow R N`. -/
@[simp]
theorem chebyshevPosOneRow_apply (R : Type*) [One R] (N : ℕ) (k : Fin (N + 1)) :
    chebyshevPosOneRow R N k = 1 := by
  rfl

/-- The left-endpoint (`x = -1`) Chebyshev evaluation row vector `s_k = T_k(-1) = (-1)^k`. -/
def chebyshevNegOneRow (R : Type*) [Ring R] (N : ℕ) : Fin (N + 1) → R :=
  fun k ↦ (-1 : R) ^ k.1

/-- Definitional unfolding of `PaperLib.Polynomial.Chebyshev.chebyshevNegOneRow`. -/
theorem chebyshevNegOneRow_def (R : Type*) [Ring R] (N : ℕ) :
    chebyshevNegOneRow R N = fun k ↦ (-1 : R) ^ k.1 := by
  rfl

/-- Pointwise entry formula for `chebyshevNegOneRow R N`. -/
@[simp]
theorem chebyshevNegOneRow_apply (R : Type*) [Ring R] (N : ℕ) (k : Fin (N + 1)) :
    chebyshevNegOneRow R N k = (-1 : R) ^ k.1 := by
  rfl

/-- Dot product with `t` evaluates a Chebyshev polynomial expansion at `x = +1`. -/
theorem chebyshevPosOneRow_dotProduct (R : Type*) [CommRing R] (N : ℕ) (c : Fin (N + 1) → R) :
    chebyshevPosOneRow R N ⬝ᵥ c =
      (∑ k : Fin (N + 1), Polynomial.C (c k) * T R k.1).eval 1 := by
  change _ = Polynomial.evalRingHom 1 _
  rw [map_sum]
  simp [dotProduct, T_eval_one]

/-- Dot product with `s` evaluates a Chebyshev polynomial expansion at `x = -1`. -/
theorem chebyshevNegOneRow_dotProduct (R : Type*) [CommRing R] (N : ℕ) (c : Fin (N + 1) → R) :
    chebyshevNegOneRow R N ⬝ᵥ c =
      (∑ k : Fin (N + 1), Polynomial.C (c k) * T R k.1).eval (-1) := by
  change _ = Polynomial.evalRingHom (-1) _
  rw [map_sum]
  simp only [dotProduct, chebyshevNegOneRow_apply, Polynomial.coe_evalRingHom,
    Polynomial.eval_mul, Polynomial.eval_C, T_eval_neg_one_nat]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Closed-form entries of the boundary derivative row vector `t * D`: `(t * D)_j = j^2`. -/
theorem chebyshevPosOneRow_vecMul_diffMatrix_apply (R : Type*) [CommRing R] (N : ℕ)
    (j : Fin (N + 1)) :
    (chebyshevPosOneRow R N ᵥ* chebyshevDiffMatrix R N) j = (j.1 : R) ^ 2 := by
  have h := congrArg (Polynomial.eval (1 : R)) (derivative_T_eq_sum_chebyshevDiffMatrix R N j)
  have h1 : (derivative (T R (j.1 : ℤ))).eval (1 : R) = ((j.1 : ℤ) : R) ^ 2 :=
    derivative_T_eval_one (R := R) (j.1 : ℤ)
  simp only [Int.cast_natCast] at h1
  rw [h1] at h
  change (j.1 : R) ^ 2 = Polynomial.evalRingHom 1 _ at h
  rw [map_sum] at h
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, T_eval_one,
    mul_one] at h
  simpa [Matrix.vecMul, dotProduct] using h.symm

/-- Closed-form entries of the boundary derivative row vector `s * D`:
`(s * D)_j = (-1)^(j + 1) * j^2`. -/
theorem chebyshevNegOneRow_vecMul_diffMatrix_apply (R : Type*) [CommRing R] (N : ℕ)
    (j : Fin (N + 1)) :
    (chebyshevNegOneRow R N ᵥ* chebyshevDiffMatrix R N) j =
      (-1 : R) ^ (j.1 + 1) * (j.1 : R) ^ 2 := by
  have h := congrArg (Polynomial.eval (-1 : R)) (derivative_T_eq_sum_chebyshevDiffMatrix R N j)
  rw [derivative_T_eval_neg_one] at h
  change (-1 : R) ^ (j.1 + 1) * (j.1 : R) ^ 2 = Polynomial.evalRingHom (-1) _ at h
  rw [map_sum] at h
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    T_eval_neg_one_nat] at h
  rw [h]
  simp only [Matrix.vecMul, dotProduct, chebyshevNegOneRow_apply]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma vecMul_dotProduct_comm {R : Type*} [CommRing R] {m n : Type*}
    [Fintype m] [Fintype n] (v : m → R) (M : Matrix m n R) (w : n → R) :
    (v ᵥ* M) ⬝ᵥ w = v ⬝ᵥ (M *ᵥ w) := by
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Dot product with `t * D` evaluates the formal derivative of a Chebyshev expansion at `+1`. -/
theorem chebyshevPosOneRow_vecMul_diffMatrix_dotProduct (R : Type*) [CommRing R] (N : ℕ)
    (c : Fin (N + 1) → R) :
    (chebyshevPosOneRow R N ᵥ* chebyshevDiffMatrix R N) ⬝ᵥ c =
      (∑ k : Fin (N + 1), Polynomial.C (c k) * T R k.1).derivative.eval 1 := by
  rw [vecMul_dotProduct_comm, chebyshevPosOneRow_dotProduct, derivative_sum_chebyshevT]

/-- Dot product with `s * D` evaluates the formal derivative of a Chebyshev expansion at `-1`. -/
theorem chebyshevNegOneRow_vecMul_diffMatrix_dotProduct (R : Type*) [CommRing R] (N : ℕ)
    (c : Fin (N + 1) → R) :
    (chebyshevNegOneRow R N ᵥ* chebyshevDiffMatrix R N) ⬝ᵥ c =
      (∑ k : Fin (N + 1), Polynomial.C (c k) * T R k.1).derivative.eval (-1) := by
  rw [vecMul_dotProduct_comm, chebyshevNegOneRow_dotProduct, derivative_sum_chebyshevT]

end EndpointRows

/-! ### Section 3: Chebyshev Product Convolution Matrix -/

section MulMatrix

/-- The `(N + 1) × (N + 1)` Chebyshev spectral product convolution matrix `C_v` associated to a
coefficient vector `v : Fin (N + 1) → R`, defined via the product-to-sum formula
`2 T_m T_n = T_{m + n} + T_{|m - n|}`. -/
def chebyshevMulMatrix (R : Type*) [CommRing R] [Invertible (2 : R)] (N : ℕ)
    (v : Fin (N + 1) → R) : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun k m ↦
    ⅟(2 : R) *
      ((∑ n : Fin (N + 1), if m.1 + n.1 = k.1 then v n else 0) +
        (∑ n : Fin (N + 1), if Int.natAbs ((m.1 : ℤ) - n.1) = k.1 then v n else 0))

/-- Definitional unfolding of `PaperLib.Polynomial.Chebyshev.chebyshevMulMatrix`. -/
theorem chebyshevMulMatrix_def (R : Type*) [CommRing R] [Invertible (2 : R)] (N : ℕ)
    (v : Fin (N + 1) → R) :
    chebyshevMulMatrix R N v = Matrix.of fun k m ↦
      ⅟(2 : R) *
        ((∑ n : Fin (N + 1), if m.1 + n.1 = k.1 then v n else 0) +
          (∑ n : Fin (N + 1), if Int.natAbs ((m.1 : ℤ) - n.1) = k.1 then v n else 0)) := by
  rfl

/-- Pointwise `(k, m)` entry formula for `chebyshevMulMatrix R N v`. -/
@[simp]
theorem chebyshevMulMatrix_apply (R : Type*) [CommRing R] [Invertible (2 : R)] (N : ℕ)
    (v : Fin (N + 1) → R) (k m : Fin (N + 1)) :
    chebyshevMulMatrix R N v k m =
      ⅟(2 : R) *
        ((∑ n : Fin (N + 1), if m.1 + n.1 = k.1 then v n else 0) +
          (∑ n : Fin (N + 1), if Int.natAbs ((m.1 : ℤ) - n.1) = k.1 then v n else 0)) := by
  rfl

/-- The Chebyshev product convolution matrix of the zero coefficient vector is `0`. -/
@[simp]
theorem chebyshevMulMatrix_zero (R : Type*) [CommRing R] [Invertible (2 : R)] (N : ℕ) :
    chebyshevMulMatrix R N 0 = 0 := by
  ext k m
  simp

/-- Additivity of `chebyshevMulMatrix R N` in the coefficient vector. -/
theorem chebyshevMulMatrix_add (R : Type*) [CommRing R] [Invertible (2 : R)] (N : ℕ)
    (u v : Fin (N + 1) → R) :
    chebyshevMulMatrix R N (u + v) = chebyshevMulMatrix R N u + chebyshevMulMatrix R N v := by
  ext k m
  simp only [chebyshevMulMatrix_apply, Pi.add_apply, Matrix.add_apply]
  rw [← mul_add]
  congr 1
  simp only [ite_add_zero]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- Scalar linearity of `chebyshevMulMatrix R N` in the coefficient vector. -/
theorem chebyshevMulMatrix_smul (R : Type*) [CommRing R] [Invertible (2 : R)] (N : ℕ)
    (a : R) (v : Fin (N + 1) → R) :
    chebyshevMulMatrix R N (a • v) = a • chebyshevMulMatrix R N v := by
  ext k m
  simp only [chebyshevMulMatrix_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  have h1 :
      (∑ n : Fin (N + 1), if m.1 + n.1 = k.1 then a * v n else 0) =
        a * ∑ n : Fin (N + 1), if m.1 + n.1 = k.1 then v n else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> ring
  have h2 :
      (∑ n : Fin (N + 1), if Int.natAbs ((m.1 : ℤ) - n.1) = k.1 then a * v n else 0) =
        a * ∑ n : Fin (N + 1), if Int.natAbs ((m.1 : ℤ) - n.1) = k.1 then v n else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> ring
  rw [h1, h2]
  ring

/-- Multiplication by the constant Chebyshev basis vector `(1, 0, ..., 0)` (representing `T_0 = 1`)
is the identity matrix. -/
theorem chebyshevMulMatrix_one (R : Type*) [CommRing R] [Invertible (2 : R)] (N : ℕ) :
    chebyshevMulMatrix R N (Pi.single ⟨0, Nat.zero_lt_succ N⟩ (1 : R)) = 1 := by
  ext k m
  simp only [chebyshevMulMatrix_apply, Matrix.one_apply]
  have h0 : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) ∈ (Finset.univ : Finset (Fin (N + 1))) :=
    Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ N⟩, Finset.sum_eq_single ⟨0, Nat.zero_lt_succ N⟩]
  · simp only [Pi.single_eq_same, add_zero, Nat.cast_zero, sub_zero, Int.natAbs_natCast]
    by_cases hmk : m = k
    · subst hmk
      simp only [↓reduceIte]
      rw [← two_mul, mul_one, invOf_mul_self']
    · have hval : m.1 ≠ k.1 := fun h ↦ hmk (Fin.ext h)
      have hkm : k ≠ m := Ne.symm hmk
      split_ifs <;> simp_all
  · intro n _ hn
    rw [Pi.single_eq_of_ne hn, ite_self]
  · intro hmem
    exact absurd h0 hmem
  · intro n _ hn
    rw [Pi.single_eq_of_ne hn, ite_self]
  · intro hmem
    exact absurd h0 hmem

/-- Exact spectral multiplication theorem: if `u` has support in `{0, ..., M}`, `v` has support in
`{0, ..., K}`, and `M + K ≤ N`, then the polynomial product `(∑ u_m T_m) * (∑ v_n T_n)` equals
`∑ k, (C_v *ᵥ u)_k T_k` with zero truncation error. -/
theorem mul_sum_chebyshevT_eq_of_support_le (R : Type*) [CommRing R] [Invertible (2 : R)]
    {N M K : ℕ} (hMK : M + K ≤ N) {u v : Fin (N + 1) → R}
    (hu : ∀ m : Fin (N + 1), M < m.1 → u m = 0)
    (hv : ∀ n : Fin (N + 1), K < n.1 → v n = 0) :
    (∑ m : Fin (N + 1), Polynomial.C (u m) * T R m.1) *
      (∑ n : Fin (N + 1), Polynomial.C (v n) * T R n.1) =
      ∑ k : Fin (N + 1), Polynomial.C ((chebyshevMulMatrix R N v *ᵥ u) k) * T R k.1 := by
  rw [Finset.sum_mul]
  have hpair :
      ∀ m : Fin (N + 1),
        (Polynomial.C (u m) * T R m.1) *
          (∑ n : Fin (N + 1), Polynomial.C (v n) * T R n.1) =
          ∑ n : Fin (N + 1),
            Polynomial.C (u m * v n * ⅟(2 : R)) *
              (T R (m.1 + n.1) + T R (Int.natAbs ((m.1 : ℤ) - n.1))) := by
    intro m
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    calc
      (Polynomial.C (u m) * T R m.1) * (Polynomial.C (v n) * T R n.1)
          = Polynomial.C (u m * v n) * (T R m.1 * T R n.1) := by
              rw [map_mul]
              ring
      _ = Polynomial.C (u m * v n) *
            (⅟(2 : R) • (T R (m.1 + n.1) + T R (Int.natAbs ((m.1 : ℤ) - n.1)))) := by
              rw [T_mul_T_nat]
      _ = Polynomial.C (u m * v n * ⅟(2 : R)) *
            (T R (m.1 + n.1) + T R (Int.natAbs ((m.1 : ℤ) - n.1))) := by
              rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
  simp_rw [hpair]
  have hexpand :
      ∀ (m n : Fin (N + 1)),
        Polynomial.C (u m * v n * ⅟(2 : R)) *
          (T R (m.1 + n.1) + T R (Int.natAbs ((m.1 : ℤ) - n.1))) =
          (∑ k : Fin (N + 1),
            Polynomial.C (u m * v n * ⅟(2 : R) * (if m.1 + n.1 = k.1 then 1 else 0)) *
              T R k.1) +
          (∑ k : Fin (N + 1),
            Polynomial.C
              (u m * v n * ⅟(2 : R) *
                (if Int.natAbs ((m.1 : ℤ) - n.1) = k.1 then 1 else 0)) * T R k.1) := by
    intro m n
    by_cases hum : M < m.1
    · simp [hu m hum]
    by_cases hvn : K < n.1
    · simp [hv n hvn]
    have hadd_le : m.1 + n.1 ≤ N := by omega
    have habs_le : Int.natAbs ((m.1 : ℤ) - n.1) ≤ N := by omega
    rw [Finset.sum_eq_single ⟨m.1 + n.1, Nat.lt_succ_of_le hadd_le⟩,
      Finset.sum_eq_single ⟨Int.natAbs ((m.1 : ℤ) - n.1), Nat.lt_succ_of_le habs_le⟩]
    · simp [mul_add]
    · intro k _ hk
      have hkne : Int.natAbs ((m.1 : ℤ) - n.1) ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
      simp [hkne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
    · intro k _ hk
      have hkne : m.1 + n.1 ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
      simp [hkne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp_rw [hexpand, Finset.sum_add_distrib]
  have hswap_triple :
      ∀ f : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R[X],
        (∑ m : Fin (N + 1), ∑ n : Fin (N + 1), ∑ k : Fin (N + 1), f m n k) =
          ∑ k : Fin (N + 1), ∑ m : Fin (N + 1), ∑ n : Fin (N + 1), f m n k := by
    intro f
    calc
      (∑ m : Fin (N + 1), ∑ n : Fin (N + 1), ∑ k : Fin (N + 1), f m n k)
          = ∑ n : Fin (N + 1), ∑ m : Fin (N + 1), ∑ k : Fin (N + 1), f m n k := Finset.sum_comm
      _ = ∑ n : Fin (N + 1), ∑ k : Fin (N + 1), ∑ m : Fin (N + 1), f m n k :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin (N + 1), ∑ n : Fin (N + 1), ∑ m : Fin (N + 1), f m n k := Finset.sum_comm
      _ = ∑ k : Fin (N + 1), ∑ m : Fin (N + 1), ∑ n : Fin (N + 1), f m n k :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hlhs_swap :
      (∑ m : Fin (N + 1), ∑ n : Fin (N + 1), ∑ k : Fin (N + 1),
        Polynomial.C (u m * v n * ⅟(2 : R) * (if m.1 + n.1 = k.1 then 1 else 0)) *
          T R k.1) +
      (∑ m : Fin (N + 1), ∑ n : Fin (N + 1), ∑ k : Fin (N + 1),
        Polynomial.C
          (u m * v n * ⅟(2 : R) *
            (if Int.natAbs ((m.1 : ℤ) - n.1) = k.1 then 1 else 0)) * T R k.1) =
        (∑ k : Fin (N + 1), ∑ m : Fin (N + 1), ∑ n : Fin (N + 1),
          Polynomial.C (u m * v n * ⅟(2 : R) * (if m.1 + n.1 = k.1 then 1 else 0)) *
            T R k.1) +
        (∑ k : Fin (N + 1), ∑ m : Fin (N + 1), ∑ n : Fin (N + 1),
          Polynomial.C
            (u m * v n * ⅟(2 : R) *
              (if Int.natAbs ((m.1 : ℤ) - n.1) = k.1 then 1 else 0)) * T R k.1) := by
    congr 1
    · exact hswap_triple _
    · exact hswap_triple _
  rw [hlhs_swap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  have hrhs_m :
      Polynomial.C ((chebyshevMulMatrix R N v *ᵥ u) k) * T R k.1 =
        ∑ m : Fin (N + 1),
          ((∑ n : Fin (N + 1),
              Polynomial.C (u m * v n * ⅟(2 : R) * (if m.1 + n.1 = k.1 then 1 else 0)) *
                T R k.1) +
            (∑ n : Fin (N + 1),
              Polynomial.C
                (u m * v n * ⅟(2 : R) *
                  (if Int.natAbs ((m.1 : ℤ) - n.1) = k.1 then 1 else 0)) * T R k.1)) := by
    simp only [Matrix.mulVec, dotProduct, chebyshevMulMatrix_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    conv_rhs => rw [← Finset.sum_add_distrib]
    have hsum_factor :
        (∑ x : Fin (N + 1),
          (Polynomial.C (u m * v x * ⅟(2 : R) * (if m.1 + x.1 = k.1 then 1 else 0)) * T R k.1 +
            Polynomial.C (u m * v x * ⅟(2 : R) *
              (if Int.natAbs ((m.1 : ℤ) - x.1) = k.1 then 1 else 0)) * T R k.1)) =
          Polynomial.C (∑ x : Fin (N + 1),
            (u m * v x * ⅟(2 : R) * (if m.1 + x.1 = k.1 then 1 else 0) +
              u m * v x * ⅟(2 : R) *
                (if Int.natAbs ((m.1 : ℤ) - x.1) = k.1 then 1 else 0))) * T R k.1 := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_add, add_mul]
    rw [hsum_factor]
    refine congrArg (fun a : R ↦ Polynomial.C a * T R k.1) ?_
    rw [mul_add, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h1 : m.1 + n.1 = k.1 <;> by_cases h2 : Int.natAbs ((m.1 : ℤ) - n.1) = k.1 <;>
      simp [h1, h2] <;> ring
  exact hrhs_m.symm

end MulMatrix

end PaperLib.Polynomial.Chebyshev

end
