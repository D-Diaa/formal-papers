/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial

import PaperLib.Algebra.QuantumGroup.QuantumInteger.Chebyshev

/-!
# Quantum Binomial Inversion and Symmetric Quantum Catalan Numbers

This module develops trinomial revision, Cauchy's alternating Gaussian vanishing identity, dual
triangular matrix orthogonality relations, and module-valued symmetric quantum binomial inversion
over any $\mathbb{Z}[T, T^{-1}]$-module, followed by the denominator-free construction of symmetric
Laurent and ring-valued quantum Catalan numbers (`TauCeti.laurentQuantumCatalan` and
`TauCeti.quantumCatalan`), their central-binomial absorption identities, bar-invariance,
$\mathbb{Z}[T + T^{-1}]$ membership, and classical specialization to `catalan`.

## Main declarations

- `TauCeti.laurentQuantumBinomial_mul_laurentQuantumBinomial`,
  `TauCeti.quantumBinomial_mul_quantumBinomial`,
  `TauCeti.sum_alternating_laurentQuantumBinomial`, `TauCeti.sum_alternating_quantumBinomial`,
  `TauCeti.sum_orthogonality_laurentQuantumBinomial`,
  `TauCeti.sum_orthogonality_laurentQuantumBinomial_dual`,
  `TauCeti.laurentQuantumBinomial_inversion_iff`: trinomial revision, alternating vanishing,
  triangular orthogonality, and module-valued quantum binomial inversion.
- `TauCeti.laurentQuantumCatalan`, `TauCeti.quantumCatalan`,
  `TauCeti.laurentQuantumInteger_succ_mul_laurentQuantumCatalan`,
  `TauCeti.invert_laurentQuantumCatalan`, `TauCeti.laurentQuantumCatalan_eq_sub_neg`,
  `TauCeti.exists_eval₂_add_T_neg_eq_laurentQuantumCatalan`,
  `TauCeti.laurentEval_one_laurentQuantumCatalan`, `TauCeti.laurentEval_laurentQuantumCatalan`,
  `TauCeti.qInt_add_inv_succ_mul_quantumCatalan`, `TauCeti.quantumCatalan_inv`,
  `TauCeti.quantumInteger_succ_mul_quantumCatalan`, `TauCeti.quantumCatalan_eq_div`,
  `TauCeti.quantumCatalan_one_left`: symmetric quantum Catalan numbers and their algebraic API,
  with concrete witnesses `TauCeti.quantumCatalan_two_rat` and `TauCeti.quantumCatalan_I_two`.
-/

@[expose] public section

open Finset LaurentPolynomial

namespace TauCeti

/-! ### 1. Trinomial revision, alternating orthogonality, and quantum binomial inversion -/

section BinomialInversion

/-- Trinomial revision for symmetric Laurent Gaussian binomials: for $m \le k \le n$,
$\begin{bmatrix} n \\ k \end{bmatrix}_v \begin{bmatrix} k \\ m \end{bmatrix}_v =
\begin{bmatrix} n \\ m \end{bmatrix}_v \begin{bmatrix} n - m \\ k - m \end{bmatrix}_v$. -/
theorem laurentQuantumBinomial_mul_laurentQuantumBinomial {m k n : ℕ} (hmk : m ≤ k)
    (hkn : k ≤ n) :
    laurentQuantumBinomial n k * laurentQuantumBinomial k m =
      laurentQuantumBinomial n m * laurentQuantumBinomial (n - m) (k - m) := by
  have hmn : m ≤ n := hmk.trans hkn
  have hsub : k - m ≤ n - m := Nat.sub_le_sub_right hkn m
  have hsub2 : n - m - (k - m) = n - k := by omega
  have hden : laurentQuantumFactorial m * laurentQuantumFactorial (k - m) *
      laurentQuantumFactorial (n - k) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (laurentQuantumFactorial_ne_zero m) (laurentQuantumFactorial_ne_zero (k - m)))
      (laurentQuantumFactorial_ne_zero (n - k))
  apply mul_right_cancel₀ hden
  have h1 := laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial hmk
  have h2 := laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial hkn
  have h3 := laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial hsub
  have h4 := laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial hmn
  rw [hsub2] at h3
  calc
    (laurentQuantumBinomial n k * laurentQuantumBinomial k m) *
        (laurentQuantumFactorial m * laurentQuantumFactorial (k - m) *
          laurentQuantumFactorial (n - k))
      = laurentQuantumBinomial n k *
          (laurentQuantumBinomial k m * laurentQuantumFactorial m *
            laurentQuantumFactorial (k - m)) * laurentQuantumFactorial (n - k) := by ring
    _ = laurentQuantumFactorial n := by rw [h1, h2]
    _ = laurentQuantumBinomial n m * laurentQuantumFactorial m *
          (laurentQuantumBinomial (n - m) (k - m) * laurentQuantumFactorial (k - m) *
            laurentQuantumFactorial (n - k)) := by rw [h3, h4]
    _ = (laurentQuantumBinomial n m * laurentQuantumBinomial (n - m) (k - m)) *
        (laurentQuantumFactorial m * laurentQuantumFactorial (k - m) *
          laurentQuantumFactorial (n - k)) := by ring

private lemma quantumBinomial_zero_left {K : Type*} [Field K] {a b : ℕ} (hba : b ≤ a) :
    quantumBinomial (0 : K) a b = if b = 0 ∨ b = a then 1 else 0 := by
  induction a generalizing b with
  | zero =>
    obtain rfl : b = 0 := by omega
    simp
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      rw [quantumBinomial_succ_succ]
      simp only [inv_zero, zero_pow (Nat.succ_ne_zero b), zero_mul, add_zero]
      rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hba) with rfl | hlt
      · simp
      · have hpos : a - b ≠ 0 := by omega
        rw [zero_pow hpos, zero_mul, ite_eq_right]
        rintro (h0 | heq) <;> omega

/-- Trinomial revision for field-valued symmetric Gaussian binomials over any field `K` and any
parameter `q : K` (including $q = 0$ and roots of unity). -/
theorem quantumBinomial_mul_quantumBinomial {K : Type*} [Field K] (q : K) {m k n : ℕ}
    (hmk : m ≤ k) (hkn : k ≤ n) :
    quantumBinomial q n k * quantumBinomial q k m =
      quantumBinomial q n m * quantumBinomial q (n - m) (k - m) := by
  by_cases hq : q = 0
  · subst hq
    have hmn : m ≤ n := hmk.trans hkn
    have hsub : k - m ≤ n - m := Nat.sub_le_sub_right hkn m
    rw [quantumBinomial_zero_left hkn, quantumBinomial_zero_left hmk,
      quantumBinomial_zero_left hmn, quantumBinomial_zero_left hsub]
    split_ifs <;> simp <;> omega
  · let u : Kˣ := Units.mk0 q hq
    have h := congrArg (laurentEval u)
      (laurentQuantumBinomial_mul_laurentQuantumBinomial hmk hkn)
    simpa [u] using h

/-- Cauchy's alternating Gaussian vanishing identity over any field `K` and nonzero `q : K`:
$\sum_{k = 0}^n (-1)^k q^{k(n - 1)} \begin{bmatrix} n \\ k \end{bmatrix}_q = \delta_{n, 0}$. -/
theorem sum_alternating_quantumBinomial {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : K) ^ k * q ^ ((k : ℤ) * ((n : ℤ) - 1)) * quantumBinomial q n k =
      if n = 0 then 1 else 0 := by
  set P : Polynomial K := ∏ j ∈ Finset.range n, (1 + Polynomial.C ((q ^ 2) ^ j) * Polynomial.X)
  have hsupp : P.support ⊆ Finset.range (n + 1) := by
    intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra! hnk
    rw [Polynomial.mem_support_iff, coeff_prod_range_one_add_C_mul_X hq,
      quantumBinomial_eq_zero_of_lt q hnk, mul_zero] at hk
    exact hk rfl
  have heval : P.eval (-1 : K) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * q ^ ((k : ℤ) * ((n : ℤ) - 1)) * quantumBinomial q n k := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def,
      Finset.sum_subset hsupp (fun k _ hk ↦ by simp [Polynomial.notMem_support_iff.mp hk])]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_prod_range_one_add_C_mul_X hq]
    ring
  rw [← heval]
  rcases n with _ | n
  · simp [P]
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ n)) ?_
    simp

/-- Cauchy's alternating Gaussian vanishing identity in $\mathbb{Z}[T, T^{-1}]$:
$\sum_{k = 0}^n (-1)^k T^{k(n - 1)} \begin{bmatrix} n \\ k \end{bmatrix}_v = \delta_{n, 0}$. -/
theorem sum_alternating_laurentQuantumBinomial (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ[T;T⁻¹]) ^ k * LaurentPolynomial.T ((k : ℤ) * ((n : ℤ) - 1)) *
        laurentQuantumBinomial n k =
      if n = 0 then 1 else 0 := by
  refine eq_of_forall_laurentEval_eq fun K _ u _ ↦ ?_
  rw [map_sum]
  have hsum : (∑ k ∈ Finset.range (n + 1),
      laurentEval u ((-1 : ℤ[T;T⁻¹]) ^ k * T ((k : ℤ) * ((n : ℤ) - 1)) *
        laurentQuantumBinomial n k)) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * (u : K) ^ ((k : ℤ) * ((n : ℤ) - 1)) * quantumBinomial (u : K) n k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Units.val_zpow_eq_zpow_val]
  rw [hsum, sum_alternating_quantumBinomial u.ne_zero]
  split_ifs <;> simp

/-- Primary triangular orthogonality relation for symmetric Laurent Gaussian binomials in
$\mathbb{Z}[T, T^{-1}]$ for $m \le n$. -/
theorem sum_orthogonality_laurentQuantumBinomial {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc m n,
      (-1 : ℤ[T;T⁻¹]) ^ (n - k) *
        LaurentPolynomial.T (((n - k : ℕ) : ℤ) * ((n : ℤ) - 1) + (m : ℤ) * ((k - m : ℕ) : ℤ)) *
        laurentQuantumBinomial n k * laurentQuantumBinomial k m =
      if m = n then 1 else 0 := by
  set r := n - m
  have hbij : (∑ k ∈ Finset.Icc m n,
      (-1 : ℤ[T;T⁻¹]) ^ (n - k) *
        T (((n - k : ℕ) : ℤ) * ((n : ℤ) - 1) + (m : ℤ) * ((k - m : ℕ) : ℤ)) *
        laurentQuantumBinomial n k * laurentQuantumBinomial k m) =
      ∑ j ∈ Finset.range (r + 1),
        (laurentQuantumBinomial n m * T ((m : ℤ) * (r : ℤ))) *
          ((-1 : ℤ[T;T⁻¹]) ^ j * T ((j : ℤ) * ((r : ℤ) - 1)) *
            laurentQuantumBinomial r j) := by
    refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have htri := laurentQuantumBinomial_mul_laurentQuantumBinomial hk.1 hk.2
      have hsym : laurentQuantumBinomial r (k - m) = laurentQuantumBinomial r (n - k) := by
        have hsub : r - (n - k) = k - m := by omega
        rw [← hsub]
        exact laurentQuantumBinomial_symm (by omega)
      have hexp : ((n - k : ℕ) : ℤ) * ((n : ℤ) - 1) + (m : ℤ) * ((k - m : ℕ) : ℤ) =
          (m : ℤ) * (r : ℤ) + ((n - k : ℕ) : ℤ) * ((r : ℤ) - 1) := by
        have h1 : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := Nat.cast_sub hk.2
        have h2 : ((k - m : ℕ) : ℤ) = (k : ℤ) - m := Nat.cast_sub hk.1
        have h3 : (r : ℤ) = (n : ℤ) - m := Nat.cast_sub hmn
        rw [h1, h2, h3]
        ring
      rw [mul_assoc _ (laurentQuantumBinomial n k), htri, hsym, hexp, T_add]
      ring
  rw [hbij, ← Finset.mul_sum, sum_alternating_laurentQuantumBinomial]
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · simp [r]
  · have hr : r ≠ 0 := by omega
    simp [hr, hlt.ne]

/-- Dual triangular orthogonality relation for symmetric Laurent Gaussian binomials in
$\mathbb{Z}[T, T^{-1}]$ for $m \le n$. -/
theorem sum_orthogonality_laurentQuantumBinomial_dual {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc m n,
      (-1 : ℤ[T;T⁻¹]) ^ (k - m) *
        LaurentPolynomial.T (((k * (n - k) : ℕ) : ℤ) + ((k - m : ℕ) : ℤ) * ((k : ℤ) - 1)) *
        laurentQuantumBinomial n k * laurentQuantumBinomial k m =
      if m = n then 1 else 0 := by
  set r := n - m
  have hbij : (∑ k ∈ Finset.Icc m n,
      (-1 : ℤ[T;T⁻¹]) ^ (k - m) *
        T (((k * (n - k) : ℕ) : ℤ) + ((k - m : ℕ) : ℤ) * ((k : ℤ) - 1)) *
        laurentQuantumBinomial n k * laurentQuantumBinomial k m) =
      ∑ j ∈ Finset.range (r + 1),
        (laurentQuantumBinomial n m * T ((m : ℤ) * (r : ℤ))) *
          ((-1 : ℤ[T;T⁻¹]) ^ j * T ((j : ℤ) * ((r : ℤ) - 1)) *
            laurentQuantumBinomial r j) := by
    refine Finset.sum_bij (fun k _ ↦ k - m) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨m + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have htri := laurentQuantumBinomial_mul_laurentQuantumBinomial hk.1 hk.2
      have hexp : ((k * (n - k) : ℕ) : ℤ) + ((k - m : ℕ) : ℤ) * ((k : ℤ) - 1) =
          (m : ℤ) * (r : ℤ) + ((k - m : ℕ) : ℤ) * ((r : ℤ) - 1) := by
        have h1 : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := Nat.cast_sub hk.2
        have h2 : ((k - m : ℕ) : ℤ) = (k : ℤ) - m := Nat.cast_sub hk.1
        have h3 : (r : ℤ) = (n : ℤ) - m := Nat.cast_sub hmn
        push_cast
        rw [h1, h2, h3]
        ring
      rw [mul_assoc _ (laurentQuantumBinomial n k), htri, hexp, T_add]
      ring
  rw [hbij, ← Finset.mul_sum, sum_alternating_laurentQuantumBinomial]
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · simp [r]
  · have hr : r ≠ 0 := by omega
    simp [hr, hlt.ne]

private lemma triangular_inversion {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M]
    (A B : ℕ → ℕ → ℤ[T;T⁻¹])
    (horth : ∀ m n, m ≤ n → ∑ k ∈ Finset.Icc m n, B n k * A k m = if m = n then 1 else 0)
    {f g : ℕ → M}
    (hg : ∀ n, g n = ∑ k ∈ Finset.range (n + 1), A n k • f k) :
    ∀ n, f n = ∑ k ∈ Finset.range (n + 1), B n k • g k := by
  intro n
  have h1 : ∑ k ∈ Finset.range (n + 1), B n k • g k =
      ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
        (if m ≤ k then (B n k * A k m) • f m else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hg k, Finset.smul_sum]
    have hsub : Finset.range (k + 1) = (Finset.range (n + 1)).filter (· ≤ k) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp [mul_smul]
  rw [h1, Finset.sum_comm]
  have h2 : ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        (if m ≤ k then (B n k * A k m) • f m else 0) =
      ∑ m ∈ Finset.range (n + 1), (if m = n then (1 : ℤ[T;T⁻¹]) else 0) • f m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hIcc : Finset.Icc m n = (Finset.range (n + 1)).filter (m ≤ ·) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.sum_filter, ← hIcc, ← Finset.sum_smul, horth m n hmn]
  rw [h2, Finset.sum_eq_single n]
  · simp
  · intro m _ hne
    simp [hne]
  · intro hn
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

/-- Module-valued symmetric quantum binomial inversion over any $\mathbb{Z}[T, T^{-1}]$-module `M`:
$g(n) = \sum_{k = 0}^n T^{k(n - k)} \begin{bmatrix} n \\ k \end{bmatrix}_v \cdot f(k)$ for all $n$
if and only if
$f(n) = \sum_{k = 0}^n (-1)^{n - k} T^{(n - k)(n - 1)} \begin{bmatrix} n \\ k \end{bmatrix}_v
\cdot g(k)$ for all $n$. -/
theorem laurentQuantumBinomial_inversion_iff {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M]
    (f g : ℕ → M) :
    (∀ n, g n = ∑ k ∈ Finset.range (n + 1),
      (LaurentPolynomial.T ((k * (n - k) : ℕ) : ℤ) * laurentQuantumBinomial n k) • f k) ↔
    (∀ n, f n = ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℤ[T;T⁻¹]) ^ (n - k) *
        LaurentPolynomial.T (((n - k : ℕ) : ℤ) * ((n : ℤ) - 1)) *
        laurentQuantumBinomial n k) • g k) := by
  let A : ℕ → ℕ → ℤ[T;T⁻¹] := fun n k ↦ T ((k * (n - k) : ℕ) : ℤ) * laurentQuantumBinomial n k
  let B : ℕ → ℕ → ℤ[T;T⁻¹] := fun n k ↦
    (-1 : ℤ[T;T⁻¹]) ^ (n - k) * T (((n - k : ℕ) : ℤ) * ((n : ℤ) - 1)) * laurentQuantumBinomial n k
  have hBA : ∀ m n, m ≤ n → ∑ k ∈ Finset.Icc m n, B n k * A k m = if m = n then 1 else 0 := by
    intro m n hmn
    rw [← sum_orthogonality_laurentQuantumBinomial hmn]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [A, B]
    have hmul : (T (((n - k : ℕ) : ℤ) * ((n : ℤ) - 1)) : ℤ[T;T⁻¹]) *
          T ((m * (k - m) : ℕ) : ℤ) =
        T (((n - k : ℕ) : ℤ) * ((n : ℤ) - 1) + (m : ℤ) * ((k - m : ℕ) : ℤ)) := by
      rw [← T_add, Nat.cast_mul]
    calc
      (-1 : ℤ[T;T⁻¹]) ^ (n - k) * T (((n - k : ℕ) : ℤ) * ((n : ℤ) - 1)) *
          laurentQuantumBinomial n k *
          (T ((m * (k - m) : ℕ) : ℤ) * laurentQuantumBinomial k m)
        = (-1 : ℤ[T;T⁻¹]) ^ (n - k) *
            (T (((n - k : ℕ) : ℤ) * ((n : ℤ) - 1)) * T ((m * (k - m) : ℕ) : ℤ)) *
            laurentQuantumBinomial n k * laurentQuantumBinomial k m := by ring
      _ = _ := by rw [hmul]
  have hAB : ∀ m n, m ≤ n → ∑ k ∈ Finset.Icc m n, A n k * B k m = if m = n then 1 else 0 := by
    intro m n hmn
    rw [← sum_orthogonality_laurentQuantumBinomial_dual hmn]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [A, B]
    have hmul : (T ((k * (n - k) : ℕ) : ℤ) : ℤ[T;T⁻¹]) *
          T (((k - m : ℕ) : ℤ) * ((k : ℤ) - 1)) =
        T (((k * (n - k) : ℕ) : ℤ) + ((k - m : ℕ) : ℤ) * ((k : ℤ) - 1)) := by
      rw [← T_add]
    calc
      T ((k * (n - k) : ℕ) : ℤ) * laurentQuantumBinomial n k *
          ((-1 : ℤ[T;T⁻¹]) ^ (k - m) * T (((k - m : ℕ) : ℤ) * ((k : ℤ) - 1)) *
            laurentQuantumBinomial k m)
        = (-1 : ℤ[T;T⁻¹]) ^ (k - m) *
            (T ((k * (n - k) : ℕ) : ℤ) * T (((k - m : ℕ) : ℤ) * ((k : ℤ) - 1))) *
            laurentQuantumBinomial n k * laurentQuantumBinomial k m := by ring
      _ = _ := by rw [hmul]
  exact ⟨triangular_inversion A B hBA, triangular_inversion B A hAB⟩

end BinomialInversion

/-! ### 2. Symmetric quantum Catalan numbers and concrete witnesses -/

section QuantumCatalan

/-- The symmetric Laurent quantum Catalan number
$C_n(v) = v^n \begin{bmatrix} 2n \\ n \end{bmatrix}_v -
v^{n + 1} \begin{bmatrix} 2n \\ n + 1 \end{bmatrix}_v \in \mathbb{Z}[T, T^{-1}]$, defined without
division. -/
noncomputable def laurentQuantumCatalan (n : ℕ) : ℤ[T;T⁻¹] :=
  LaurentPolynomial.T (n : ℤ) * laurentQuantumBinomial (2 * n) n -
    LaurentPolynomial.T ((n : ℤ) + 1) * laurentQuantumBinomial (2 * n) (n + 1)

/-- Defining difference formula for `TauCeti.laurentQuantumCatalan`. -/
theorem laurentQuantumCatalan_def (n : ℕ) :
    laurentQuantumCatalan n =
      LaurentPolynomial.T (n : ℤ) * laurentQuantumBinomial (2 * n) n -
        LaurentPolynomial.T ((n : ℤ) + 1) * laurentQuantumBinomial (2 * n) (n + 1) := rfl

/-- Base case $C_0(v) = 1$ in $\mathbb{Z}[T, T^{-1}]$. -/
@[simp, grind =]
theorem laurentQuantumCatalan_zero : laurentQuantumCatalan 0 = 1 := by
  simp [laurentQuantumCatalan_def]

/-- Evaluation $C_1(v) = 1$ in $\mathbb{Z}[T, T^{-1}]$. -/
@[simp, grind =]
theorem laurentQuantumCatalan_one : laurentQuantumCatalan 1 = 1 := by
  rw [laurentQuantumCatalan_def]
  change T 1 * laurentQuantumBinomial 2 1 - T (1 + 1) * laurentQuantumBinomial 2 2 = 1
  rw [laurentQuantumBinomial_one_right, Nat.cast_ofNat, laurentQuantumInteger_two,
    laurentQuantumBinomial_self, mul_one, mul_add, ← T_add, ← T_add]
  have e1 : (1 : ℤ) + -1 = 0 := by decide
  rw [e1, T_zero]
  ring

/-- Explicit Laurent polynomial value $C_2(v) = v^2 + v^{-2}$ in $\mathbb{Z}[T, T^{-1}]$. -/
theorem laurentQuantumCatalan_two :
    laurentQuantumCatalan 2 = LaurentPolynomial.T 2 + LaurentPolynomial.T (-2) := by
  have h31 : laurentQuantumBinomial 3 1 = T 2 + 1 + T (-2) := by
    rw [laurentQuantumBinomial_one_right, Nat.cast_ofNat, laurentQuantumInteger_three]
  have h32 : laurentQuantumBinomial 3 2 = T 2 + 1 + T (-2) :=
    (laurentQuantumBinomial_symm (n := 3) (r := 1) (by decide)).trans h31
  have h42 : laurentQuantumBinomial 4 2 = T 4 + T 2 + 2 + T (-2) + T (-4) := by
    rw [laurentQuantumBinomial_succ_succ (n := 3) (r := 1), h31, h32]
    simp only [Nat.cast_ofNat, Nat.cast_one, mul_add, mul_one, ← T_add]
    norm_num
    ring
  have h43 : laurentQuantumBinomial 4 3 = T 3 + T 1 + T (-1) + T (-3) := by
    have h41 : laurentQuantumBinomial 4 1 = T 3 + T 1 + T (-1) + T (-3) := by
      rw [laurentQuantumBinomial_succ_succ (n := 3) (r := 0), h31]
      simp only [Nat.cast_ofNat, Nat.cast_zero, sub_zero, laurentQuantumBinomial_zero_right,
        mul_one, zero_add, mul_add, ← T_add]
      norm_num
      ring
    exact (laurentQuantumBinomial_symm (n := 4) (r := 1) (by decide)).trans h41
  rw [laurentQuantumCatalan_def]
  change T 2 * laurentQuantumBinomial 4 2 - T 3 * laurentQuantumBinomial 4 3 = T 2 + T (-2)
  rw [h42, h43]
  simp only [mul_add, ← T_add]
  norm_num
  ring

/-- Central-binomial absorption identity
$[n + 1]_v C_n(v) = \begin{bmatrix} 2n \\ n \end{bmatrix}_v$ in $\mathbb{Z}[T, T^{-1}]$. -/
theorem laurentQuantumInteger_succ_mul_laurentQuantumCatalan (n : ℕ) :
    laurentQuantumInteger (n + 1) * laurentQuantumCatalan n = laurentQuantumBinomial (2 * n) n := by
  have h1 : (1 : ℤ[T;T⁻¹]) =
      T (n : ℤ) * laurentQuantumInteger (n + 1) - T ((n : ℤ) + 1) * laurentQuantumInteger n := by
    have hadd := laurentQuantumInteger_add ((n : ℤ) + 1) (-(n : ℤ))
    rw [show ((n : ℤ) + 1) + -(n : ℤ) = 1 by ring, laurentQuantumInteger_one,
      laurentQuantumInteger_neg, neg_neg] at hadd
    linear_combination hadd
  have habs := laurentQuantumBinomial_succ_right_eq (2 * n) n
  have hsub : ((2 * n : ℕ) : ℤ) - (n : ℤ) = (n : ℤ) := by push_cast; ring
  rw [hsub] at habs
  rw [laurentQuantumCatalan_def, mul_sub]
  calc
    laurentQuantumInteger ((n : ℤ) + 1) * (T (n : ℤ) * laurentQuantumBinomial (2 * n) n) -
        laurentQuantumInteger ((n : ℤ) + 1) * (T ((n : ℤ) + 1) *
          laurentQuantumBinomial (2 * n) (n + 1))
      = T (n : ℤ) * laurentQuantumInteger ((n : ℤ) + 1) * laurentQuantumBinomial (2 * n) n -
          T ((n : ℤ) + 1) * (laurentQuantumBinomial (2 * n) (n + 1) *
            laurentQuantumInteger ((n : ℤ) + 1)) := by ring
    _ = (T (n : ℤ) * laurentQuantumInteger ((n : ℤ) + 1) -
          T ((n : ℤ) + 1) * laurentQuantumInteger (n : ℤ)) *
          laurentQuantumBinomial (2 * n) n := by rw [habs]; ring
    _ = laurentQuantumBinomial (2 * n) n := by rw [← h1, one_mul]

/-- Bar-invariance of the symmetric Laurent quantum Catalan number under $T \mapsto T^{-1}$. -/
@[simp, grind =]
theorem invert_laurentQuantumCatalan (n : ℕ) :
    LaurentPolynomial.invert (laurentQuantumCatalan n) = laurentQuantumCatalan n := by
  have hne : laurentQuantumInteger ((n : ℤ) + 1) ≠ 0 := by
    intro h0
    have hev : laurentEval (1 : ℤˣ) (laurentQuantumInteger ((n : ℤ) + 1)) = 0 := by
      rw [h0, map_zero]
    rw [laurentEval_one_laurentQuantumInteger, Int.cast_id] at hev
    omega
  have hinv_int : invert (laurentQuantumInteger ((n : ℤ) + 1)) =
      laurentQuantumInteger ((n : ℤ) + 1) := by
    refine eq_of_forall_laurentEval_eq fun K _ u hu ↦ ?_
    have hu' : ((u⁻¹ : Kˣ) : K) - ((u⁻¹ : Kˣ) : K)⁻¹ ≠ 0 := by
      rw [Units.val_inv_eq_inv_val, inv_inv]
      exact sub_ne_zero.mpr (sub_ne_zero.mp hu).symm
    rw [laurentEval_invert, laurentEval_laurentQuantumInteger hu',
      laurentEval_laurentQuantumInteger hu, Units.val_inv_eq_inv_val, quantumInteger_inv]
  apply mul_left_cancel₀ hne
  have h := congrArg invert (laurentQuantumInteger_succ_mul_laurentQuantumCatalan n)
  rw [map_mul, hinv_int, invert_laurentQuantumBinomial] at h
  exact h.trans (laurentQuantumInteger_succ_mul_laurentQuantumCatalan n).symm

/-- Dual subtraction formula for `TauCeti.laurentQuantumCatalan` with negative $T$-shifts. -/
theorem laurentQuantumCatalan_eq_sub_neg (n : ℕ) :
    laurentQuantumCatalan n =
      LaurentPolynomial.T (-(n : ℤ)) * laurentQuantumBinomial (2 * n) n -
        LaurentPolynomial.T (-((n : ℤ) + 1)) * laurentQuantumBinomial (2 * n) (n + 1) := by
  conv_lhs => rw [← invert_laurentQuantumCatalan n, laurentQuantumCatalan_def]
  simp [invert_laurentQuantumBinomial]

/-- Every symmetric Laurent quantum Catalan number belongs to the subring
$\mathbb{Z}[T + T^{-1}] \subseteq \mathbb{Z}[T, T^{-1}]$. -/
theorem exists_eval₂_add_T_neg_eq_laurentQuantumCatalan (n : ℕ) :
    ∃ p : Polynomial ℤ,
      Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) p =
        laurentQuantumCatalan n :=
  (invert_eq_self_iff_exists_eval₂ (laurentQuantumCatalan n)).mp (invert_laurentQuantumCatalan n)

/-- Over any ring `R`, evaluating `TauCeti.laurentQuantumCatalan n` at $1 \in R^\times$ yields the
classical Catalan number `catalan n`. -/
@[simp, grind =]
theorem laurentEval_one_laurentQuantumCatalan {R : Type*} [Ring R] (n : ℕ) :
    laurentEval (1 : Rˣ) (laurentQuantumCatalan n) = (catalan n : R) := by
  have hZ : laurentEval (1 : ℤˣ) (laurentQuantumCatalan n) = (catalan n : ℤ) := by
    have h := congrArg (laurentEval (1 : ℤˣ))
      (laurentQuantumInteger_succ_mul_laurentQuantumCatalan n)
    rw [map_mul, laurentEval_one_laurentQuantumInteger, laurentEval_one_laurentQuantumBinomial,
      Int.cast_id] at h
    have hc : ((n : ℤ) + 1) * (catalan n : ℤ) = ((2 * n).choose n : ℤ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom n
    exact mul_left_cancel₀ (by omega : (n : ℤ) + 1 ≠ 0) (h.trans hc.symm)
  have hcomp := comp_laurentEval (Int.castRingHom R).toIntAlgHom (1 : ℤˣ)
  have happ : (Int.castRingHom R) (laurentEval (1 : ℤˣ) (laurentQuantumCatalan n)) =
      laurentEval (Units.map ((Int.castRingHom R).toIntAlgHom : ℤ →* R) (1 : ℤˣ))
        (laurentQuantumCatalan n) := DFunLike.congr_fun hcomp (laurentQuantumCatalan n)
  have hu : Units.map ((Int.castRingHom R).toIntAlgHom : ℤ →* R) (1 : ℤˣ) = (1 : Rˣ) := by
    ext; simp
  rw [hu, hZ, eq_intCast, Int.cast_natCast] at happ
  exact happ.symm

/-- The symmetric quantum Catalan number
$C_n(q) = q^n \begin{bmatrix} 2n \\ n \end{bmatrix}_q -
q^{n + 1} \begin{bmatrix} 2n \\ n + 1 \end{bmatrix}_q$ over any commutative ring `K` equipped with
an inversion operation. -/
def quantumCatalan {K : Type*} [CommRing K] [Inv K] (q : K) (n : ℕ) : K :=
  q ^ n * quantumBinomial q (2 * n) n - q ^ (n + 1) * quantumBinomial q (2 * n) (n + 1)

/-- Defining difference formula for `TauCeti.quantumCatalan`. -/
theorem quantumCatalan_def {K : Type*} [CommRing K] [Inv K] (q : K) (n : ℕ) :
    quantumCatalan q n =
      q ^ n * quantumBinomial q (2 * n) n - q ^ (n + 1) * quantumBinomial q (2 * n) (n + 1) := rfl

/-- Base case $C_0(q) = 1$ over any commutative ring `K` with `Inv K`. -/
@[simp, grind =]
theorem quantumCatalan_zero {K : Type*} [CommRing K] [Inv K] (q : K) :
    quantumCatalan q 0 = 1 := by
  simp [quantumCatalan_def]

/-- Evaluating `TauCeti.laurentQuantumCatalan n` at a unit `u` of a field `K` yields
`TauCeti.quantumCatalan (u : K) n`. -/
@[simp, grind =]
theorem laurentEval_laurentQuantumCatalan {K : Type*} [Field K] (u : Kˣ) (n : ℕ) :
    laurentEval u (laurentQuantumCatalan n) = quantumCatalan (u : K) n := by
  rw [laurentQuantumCatalan_def, quantumCatalan_def, map_sub, map_mul, map_mul,
    laurentEval_laurentQuantumBinomial, laurentEval_laurentQuantumBinomial,
    laurentEval_T, laurentEval_T, ← Nat.cast_add_one, zpow_natCast, zpow_natCast,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

/-- Evaluation $C_1(q) = 1$ for any nonzero parameter `q` in a field `K`. -/
@[simp, grind =]
theorem quantumCatalan_one {K : Type*} [Field K] {q : K} (hq : q ≠ 0) :
    quantumCatalan q 1 = 1 := by
  let u : Kˣ := Units.mk0 q hq
  have h := congrArg (laurentEval u) laurentQuantumCatalan_one
  rw [laurentEval_laurentQuantumCatalan, map_one] at h
  exact h

/-- Boundary evaluation $C_{n + 1}(0) = 0$ at $q = 0$ over any commutative ring `K` with `Inv K`,
showing that `hq : q ≠ 0` in `quantumCatalan_one` is sharp. -/
@[simp, grind =]
theorem quantumCatalan_zero_left_succ {K : Type*} [CommRing K] [Inv K] (n : ℕ) :
    quantumCatalan (0 : K) (n + 1) = 0 := by
  simp [quantumCatalan_def]

/-- Loop-parameter central-binomial absorption identity $[n + 1]_{u + u^{-1}} C_n(u) =
\begin{bmatrix} 2n \\ n \end{bmatrix}_u$ for any unit `u` of a field `K`. -/
theorem qInt_add_inv_succ_mul_quantumCatalan {K : Type*} [Field K] (u : Kˣ) (n : ℕ) :
    qInt K ((u : K) + ↑u⁻¹) (n + 1) * quantumCatalan (u : K) n =
      quantumBinomial (u : K) (2 * n) n := by
  rw [qInt_add_inv_eq_laurentEval, ← laurentEval_laurentQuantumCatalan, ← map_mul,
    Nat.cast_add_one, laurentQuantumInteger_succ_mul_laurentQuantumCatalan,
    laurentEval_laurentQuantumBinomial]

/-- Inversion symmetry $C_n(q^{-1}) = C_n(q)$ over any field `K` (including $q = 0$ via
$0^{-1} = 0$). -/
@[simp, grind =]
theorem quantumCatalan_inv {K : Type*} [Field K] (q : K) (n : ℕ) :
    quantumCatalan q⁻¹ n = quantumCatalan q n := by
  by_cases hq : q = 0
  · simp [hq]
  · let u : Kˣ := Units.mk0 q hq
    have h := congrArg (laurentEval u) (invert_laurentQuantumCatalan n)
    rw [laurentEval_invert, laurentEval_laurentQuantumCatalan,
      laurentEval_laurentQuantumCatalan] at h
    simpa [u, Units.val_inv_eq_inv_val] using h

/-- Field-valued central-binomial absorption identity $[n + 1]_q C_n(q) =
\begin{bmatrix} 2n \\ n \end{bmatrix}_q$ whenever $q - q^{-1} \ne 0$. -/
theorem quantumInteger_succ_mul_quantumCatalan {K : Type*} [Field K] {q : K}
    (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    quantumInteger q (n + 1) * quantumCatalan q n = quantumBinomial q (2 * n) n := by
  let u : Kˣ := Units.mk0 q (ne_zero_of_sub_inv_ne_zero hq)
  have h := qInt_add_inv_succ_mul_quantumCatalan u n
  have hqInt : qInt K ((u : K) + ↑u⁻¹) (n + 1) = quantumInteger q (n + 1) := by
    rw [Units.val_inv_eq_inv_val]
    simpa [u, Nat.cast_add_one] using qInt_add_inv_eq_quantumInteger hq (n + 1)
  change quantumInteger (u : K) (n + 1) * quantumCatalan (u : K) n =
    quantumBinomial (u : K) (2 * n) n
  rwa [hqInt] at h

/-- Quotient formula $C_n(q) = \begin{bmatrix} 2n \\ n \end{bmatrix}_q / [n + 1]_q$ over a field `K`
whenever $[n + 1]_q \ne 0$. -/
theorem quantumCatalan_eq_div {K : Type*} [Field K] {q : K} {n : ℕ}
    (h : quantumInteger q (n + 1) ≠ 0) :
    quantumCatalan q n = quantumBinomial q (2 * n) n / quantumInteger q (n + 1) := by
  have hq : q - q⁻¹ ≠ 0 := by
    intro hd
    exact h (by simp [quantumInteger_def, hd])
  rw [eq_div_iff h, mul_comm, quantumInteger_succ_mul_quantumCatalan hq n]

/-- Classical specialization $C_n(1) = C_n$ over any field `K`. -/
@[simp, grind =]
theorem quantumCatalan_one_left {K : Type*} [Field K] (n : ℕ) :
    quantumCatalan (1 : K) n = (catalan n : K) := by
  have h := laurentEval_one_laurentQuantumCatalan (R := K) n
  rw [laurentEval_laurentQuantumCatalan] at h
  simpa using h

/-- Concrete rational witness: $C_2(2) = 2^2 + 2^{-2} = 17 / 4$ in $\mathbb{Q}$. -/
theorem quantumCatalan_two_rat : quantumCatalan (2 : ℚ) 2 = 17 / 4 := by
  have h := congrArg (laurentEval (Units.mk0 (2 : ℚ) (by norm_num))) laurentQuantumCatalan_two
  rw [laurentEval_laurentQuantumCatalan] at h
  norm_num [laurentEval_T] at h
  exact h

/-- Concrete root-of-unity witness on $\mathbb{C}$: at $q = i$ ($q^2 = -1$ of primitive order $2$),
$C_2(i) = i^2 + i^{-2} = -2$. -/
theorem quantumCatalan_I_two : quantumCatalan Complex.I 2 = -2 := by
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have h := congrArg (laurentEval (Units.mk0 Complex.I hI)) laurentQuantumCatalan_two
  rw [laurentEval_laurentQuantumCatalan, map_add, laurentEval_T, laurentEval_T,
    Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_mk0] at h
  have hsq : Complex.I ^ (2 : ℤ) = -1 := by
    rw [zpow_ofNat, Complex.I_sq]
  have hinv : Complex.I ^ (-2 : ℤ) = -1 := by
    rw [zpow_neg, hsq, inv_neg, inv_one]
  rw [hsq, hinv] at h
  norm_num at h
  exact h

end QuantumCatalan

end TauCeti
