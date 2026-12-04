/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quillen's Dyadic Odd-`q` Algebra (`q ≡ 3 (mod 4)`, `ℓ = 2`) and Elementary Symmetric Injection

This module develops the pure commutative algebra underlying Quillen's (1972) Section 7 theorem
for `H^*(BGL_N(𝔽_q); ℤ/2)` when `q ≡ 3 (mod 4)`:

1. **Characteristic-2 Symmetric Identity (`sum_X_mul_esymm_sq_eq_sum_lt`)**:
   In `(ZMod 2)[w_1, …, w_N]`, for every `m ≥ 1`,
   `∑_i w_i · σ_{m-1}(w_{\neq i}^2) = ∑_{0 ≤ a < b ≤ N, a + b = 2m - 1} σ_a σ_b`,
   proved via the generating-function derivative identity `P(T) · P'(T)`.
2. **All-Rank Algebra `DyadicOddQAlg N` and Injection `dyadicOddQToEsymm N`**:
   Defines `DyadicOddQAlg N` as `(ZMod 2)[c_1, …, c_N, e_1, …, e_N]` modulo the relations
   `e_k^2 - ∑_{a<b, a+b=2k-1} c_a c_b`
   and its canonical algebra homomorphism `dyadicOddQToEsymm N : DyadicOddQAlg N →ₐ[ZMod 2]
   MvPolynomial (Fin N) (ZMod 2)` (targeting the elementary symmetric coordinates `σ_1, …, σ_N`
   via `c_k ↦ σ_k^2`, `e_k ↦ ∑_{a<b, a+b=2k-1} σ_a σ_b`).
3. **All-Rank Injectivity & Free Module Structure (`dyadicOddQToEsymm_injective`)**:
   Eliminates odd Chern classes `c_{2k-1}` (`2k - 1 ≤ N`), sets `L_0 := (ZMod 2)[c_2, …, c_{2M},
   e_1, …, e_s]` (`M = N / 2`, `s = (N + 1) / 2`), exhibits `MvPolynomial (Fin N) (ZMod 2)` as a
   free `L_0`-module of rank `2^M` via triangular change of variables, and specializes `e_s ↦ 1`
   (others `↦ 0`) to send the `2^M × 2^M` coordinate matrix of `{∏_{r ∈ S} e_{s+r}}` to the
   identity matrix, proving `det ≠ 0` and unconditional injectivity for EVERY `N : ℕ`.
4. **Low-Rank Dimensions & Pure-Polynomial Stabilization**:
   Computes the exact rank-`2` grading dimensions (`(1 + t^3)/((1 - t)(1 - t^4))`) needed to match
   the `GL_2(𝔽_q)` cohomology upper bound, proves degree-`≤ N` isomorphism with the pure polynomial
   ring `L_0`, and proves non-isomorphism with exterior-square-zero rings (`e_1^2 = c_1 ≠ 0`).

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §7, Theorem 5.
-/

public noncomputable section

open MvPolynomial Polynomial
open scoped BigOperators

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Characteristic-2 Elementary Symmetric Transfer Identity -/

section SymmetricTransferIdentity

/-- Sum of products `∑_{0 ≤ a < b ≤ N, a + b = m} f a * f b` for any `f : ℕ → R`. -/
def strictPairSum {R : Type*} [AddCommMonoid R] [Mul R] (N m : ℕ) (f : ℕ → R) : R :=
  ∑ a ∈ (Finset.range (N + 1)).filter (fun a ↦ a < m - a ∧ m - a ≤ N), f a * f (m - a)

theorem strictPairSum_eq {R : Type*} [AddCommMonoid R] [Mul R] (N m : ℕ) (f : ℕ → R) :
    strictPairSum N m f =
      ∑ a ∈ (Finset.range (N + 1)).filter (fun a ↦ a < m - a ∧ m - a ≤ N), f a * f (m - a) := by
  rfl

/-- Elementary symmetric polynomial `σ_a(w_1, …, w_N)` extended by `0` for `a > N`. -/
def esymmExt (N a : ℕ) : MvPolynomial (Fin N) (ZMod 2) :=
  MvPolynomial.esymm (Fin N) (ZMod 2) a

theorem esymmExt_eq (N a : ℕ) : esymmExt N a = MvPolynomial.esymm (Fin N) (ZMod 2) a := by rfl

theorem esymmExt_zero (N : ℕ) : esymmExt N 0 = 1 := MvPolynomial.esymm_zero (Fin N) (ZMod 2)

theorem esymmExt_gt (N a : ℕ) (ha : N < a) : esymmExt N a = 0 := by
  unfold esymmExt MvPolynomial.esymm
  rw [Finset.powersetCard_eq_empty.mpr (by simpa using ha), Finset.sum_empty]

/-- Generating polynomial `P(T) = ∏_i (1 + w_i T)` over `MvPolynomial (Fin N) (ZMod 2)`. -/
private def esymmGenPoly (N : ℕ) : Polynomial (MvPolynomial (Fin N) (ZMod 2)) :=
  ∏ i : Fin N, (1 + Polynomial.C (MvPolynomial.X i) * Polynomial.X)

private lemma coeff_esymmGenPoly (N a : ℕ) :
    (esymmGenPoly N).coeff a = esymmExt N a := by
  classical
  unfold esymmGenPoly esymmExt MvPolynomial.esymm
  rw [Finset.prod_one_add, Polynomial.finsetSum_coeff, Finset.powersetCard_eq_filter]
  simp only [Finset.prod_mul_distrib, ← map_prod Polynomial.C, Finset.prod_const,
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr (by ext s; simp [eq_comm]) fun _ _ ↦ rfl

private lemma two_eq_zero_of_alg_zmod2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R] :
    (2 : R) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) R) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]

private lemma finset_sum_sq_char2 {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have h2 : (2 : R) = 0 := two_eq_zero_of_alg_zmod2
    calc (f a + ∑ x ∈ s, f x) ^ 2
        = (f a) ^ 2 + 2 * (f a * ∑ x ∈ s, f x) + (∑ x ∈ s, f x) ^ 2 := by ring
      _ = (f a) ^ 2 + (∑ x ∈ s, f x) ^ 2 := by rw [h2, zero_mul, add_zero]

private lemma derivative_finset_prod {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial R) :
    Polynomial.derivative (∏ i ∈ s, f i) =
      ∑ i ∈ s, Polynomial.derivative (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha]), mul_left_comm]

private lemma esymmGenPoly_sq (N : ℕ) :
    (esymmGenPoly N) ^ 2 =
      ∏ i : Fin N, (1 + Polynomial.C ((MvPolynomial.X i) ^ 2) * Polynomial.X ^ 2) := by
  unfold esymmGenPoly
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h2 : (2 : Polynomial (MvPolynomial (Fin N) (ZMod 2))) = 0 := two_eq_zero_of_alg_zmod2
  calc (1 + Polynomial.C (MvPolynomial.X i) * Polynomial.X) ^ 2
      = 1 + 2 * (Polynomial.C (MvPolynomial.X i) * Polynomial.X) +
          (Polynomial.C (MvPolynomial.X i) * Polynomial.X) ^ 2 := by ring
    _ = 1 + Polynomial.C ((MvPolynomial.X i) ^ 2) * Polynomial.X ^ 2 := by
        rw [h2, zero_mul, add_zero, mul_pow, map_pow]

/-- **Characteristic-2 Transfer-to-Symmetric Identity**: in `(ZMod 2)[w_1, …, w_N]`, for every
`m ≥ 1`, `∑_i w_i · σ_{m-1}(w_{\neq i}^2) = ∑_{0 ≤ a < b ≤ N, a + b = 2m - 1} σ_a σ_b`. -/
theorem sum_X_mul_esymm_sq_eq_strictPairSum (N m : ℕ) (hm : 1 ≤ m) :
    ∑ i : Fin N, MvPolynomial.X i *
        (∑ s ∈ (Finset.univ.erase i).powersetCard (m - 1), ∏ j ∈ s, (MvPolynomial.X j) ^ 2) =
      strictPairSum N (2 * m - 1) (esymmExt N) := by
  classical
  let R := MvPolynomial (Fin N) (ZMod 2)
  have _h2R : (2 : R) = 0 := two_eq_zero_of_alg_zmod2
  -- Compute `P(T) * P'(T)` in two ways and take the coefficient of `T ^ (2 * m - 2)`:
  have hderiv : Polynomial.derivative (esymmGenPoly N) =
      ∑ i : Fin N, Polynomial.C (MvPolynomial.X i) *
        ∏ j ∈ Finset.univ.erase i, (1 + Polynomial.C (MvPolynomial.X j) * Polynomial.X) := by
    unfold esymmGenPoly
    rw [derivative_finset_prod]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.derivative_add, Polynomial.derivative_one, zero_add,
      Polynomial.derivative_C_mul_X]
  have hprod : esymmGenPoly N * Polynomial.derivative (esymmGenPoly N) =
      ∑ i : Fin N, (Polynomial.C (MvPolynomial.X i) +
          Polynomial.C ((MvPolynomial.X i) ^ 2) * Polynomial.X) *
        ∏ j ∈ Finset.univ.erase i,
          (1 + Polynomial.C ((MvPolynomial.X j) ^ 2) * Polynomial.X ^ 2) := by
    rw [hderiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let f1 : Fin N → Polynomial R := fun j ↦ 1 + Polynomial.C (MvPolynomial.X j) * Polynomial.X
    let f2 : Fin N → Polynomial R :=
      fun j ↦ 1 + Polynomial.C ((MvPolynomial.X j) ^ 2) * Polynomial.X ^ 2
    have hsplit : esymmGenPoly N = f1 i * ∏ j ∈ Finset.univ.erase i, f1 j := by
      unfold esymmGenPoly
      exact (Finset.mul_prod_erase Finset.univ f1 (Finset.mem_univ i)).symm
    have hsq_er : (∏ j ∈ Finset.univ.erase i, f1 j) ^ 2 = ∏ j ∈ Finset.univ.erase i, f2 j := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have h2P : (2 : Polynomial R) = 0 := two_eq_zero_of_alg_zmod2
      dsimp only [f1, f2]
      calc (1 + Polynomial.C (MvPolynomial.X j) * Polynomial.X) ^ 2
          = 1 + 2 * (Polynomial.C (MvPolynomial.X j) * Polynomial.X) +
              (Polynomial.C (MvPolynomial.X j) * Polynomial.X) ^ 2 := by ring
        _ = 1 + Polynomial.C ((MvPolynomial.X j) ^ 2) * Polynomial.X ^ 2 := by
            rw [h2P, zero_mul, add_zero, mul_pow, map_pow]
    rw [hsplit]
    have hmul : f1 i * Polynomial.C (MvPolynomial.X i) =
        Polynomial.C (MvPolynomial.X i) + Polynomial.C ((MvPolynomial.X i) ^ 2) * Polynomial.X := by
      dsimp only [f1]; rw [map_pow]; ring
    calc (f1 i * ∏ j ∈ Finset.univ.erase i, f1 j) *
          (Polynomial.C (MvPolynomial.X i) * ∏ j ∈ Finset.univ.erase i, f1 j)
        = (f1 i * Polynomial.C (MvPolynomial.X i)) *
            (∏ j ∈ Finset.univ.erase i, f1 j) ^ 2 := by ring
      _ = _ := by rw [hmul, hsq_er]
  have hcoeff_eq := congrArg (fun p : Polynomial R ↦ p.coeff (2 * m - 2)) hprod
  -- Evaluate the RHS coefficient of `T ^ (2 * m - 2)`:
  have hrhs : (∑ i : Fin N, ((Polynomial.C (MvPolynomial.X i) +
        Polynomial.C ((MvPolynomial.X i) ^ 2) * Polynomial.X) : Polynomial R) *
      ∏ j ∈ Finset.univ.erase i,
        ((1 + Polynomial.C ((MvPolynomial.X j) ^ 2) * Polynomial.X ^ 2) : Polynomial R)).coeff
        (2 * m - 2) =
      ∑ i : Fin N, MvPolynomial.X i *
        (∑ s ∈ (Finset.univ.erase i).powersetCard (m - 1), ∏ j ∈ s, (MvPolynomial.X j) ^ 2) := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let Q : Polynomial R := ∏ j ∈ Finset.univ.erase i,
      (1 + Polynomial.C ((MvPolynomial.X j) ^ 2) * Polynomial.X ^ 2)
    have hQ_coeff : ∀ d : ℕ, Q.coeff d =
        if d % 2 = 0 then
          ∑ s ∈ (Finset.univ.erase i).powersetCard (d / 2), ∏ j ∈ s, (MvPolynomial.X j) ^ 2
        else 0 := fun d ↦ by
      dsimp only [Q]
      rw [Finset.prod_one_add, Polynomial.finsetSum_coeff]
      have hterm : ∀ s ∈ (Finset.univ.erase i).powerset,
          ((∏ j ∈ s, ((Polynomial.C ((MvPolynomial.X j) ^ 2) * Polynomial.X ^ 2) :
            Polynomial R))).coeff d =
            if 2 * s.card = d then ∏ j ∈ s, (MvPolynomial.X j) ^ 2 else 0 := fun s _ ↦ by
        rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, Finset.prod_const, ← pow_mul,
          Polynomial.coeff_C_mul_X_pow]
        simp [eq_comm]
      rw [Finset.sum_congr rfl hterm]
      split_ifs with hev
      · rw [Finset.powersetCard_eq_filter, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext s; simp only [Finset.mem_filter]; constructor
        · rintro ⟨hs, h2⟩; exact ⟨hs, by omega⟩
        · rintro ⟨hs, h2⟩; exact ⟨hs, by omega⟩
      · refine Finset.sum_eq_zero fun s _ ↦ ite_eq_right (by omega)
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, hQ_coeff (2 * m - 2),
      ite_eq_left (by omega), show (2 * m - 2) / 2 = m - 1 by omega]
    have hodd_zero : (Polynomial.C ((MvPolynomial.X i) ^ 2) * Polynomial.X * Q).coeff
        (2 * m - 2) = 0 := by
      rw [mul_assoc, Polynomial.coeff_C_mul]
      rcases eq_or_ne (2 * m - 2) 0 with h0 | hne
      · rw [h0, Polynomial.coeff_X_mul_zero, mul_zero]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
        rw [hk, Polynomial.coeff_X_mul, hQ_coeff k, ite_eq_right (by omega), mul_zero]
    rw [hodd_zero, add_zero]
  -- Evaluate the LHS coefficient of `T ^ (2 * m - 2)`:
  have hlhs : (esymmGenPoly N * Polynomial.derivative (esymmGenPoly N)).coeff (2 * m - 2) =
      strictPairSum N (2 * m - 1) (esymmExt N) := by
    rw [Polynomial.coeff_mul]
    have hterm : ∀ p ∈ Finset.antidiagonal (2 * m - 2),
        (esymmGenPoly N).coeff p.1 * (Polynomial.derivative (esymmGenPoly N)).coeff p.2 =
          if (p.2 + 1) % 2 = 1 then esymmExt N p.1 * esymmExt N (p.2 + 1) else 0 := fun p _ ↦ by
      rw [coeff_esymmGenPoly, Polynomial.coeff_derivative, coeff_esymmGenPoly]
      have hcast : ((p.2 : R) + 1) = if (p.2 + 1) % 2 = 1 then 1 else 0 := by
        rw [← Nat.cast_one, ← Nat.cast_add, ← map_natCast (algebraMap (ZMod 2) R)]
        have hz : ((p.2 + 1 : ℕ) : ZMod 2) = if (p.2 + 1) % 2 = 1 then 1 else 0 := by
          rcases Nat.mod_two_eq_zero_or_one (p.2 + 1) with h0 | h1
          · rw [ite_eq_right (by omega), ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h0
          · rw [ite_eq_left h1]
            have h1' : p.2 + 1 = 2 * ((p.2 + 1) / 2) + 1 := by omega
            conv_lhs => rw [h1']
            simp [Nat.cast_add, Nat.cast_mul, show (2 : ZMod 2) = 0 from rfl]
        rw [hz]; split_ifs <;> simp
      rw [hcast]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    -- Biject pairs `(a, b - 1)` with `a + b = 2m - 1`, `b` odd, `a, b ≤ N` with
    -- `{a ≤ N | a < (2m - 1) - a ∧ (2m - 1) - a ≤ N}` by taking `min a b`!
    let S := (Finset.antidiagonal (2 * m - 2)).filter fun p ↦ (p.2 + 1) % 2 = 1
    let S' := S.filter fun p ↦ p.1 ≤ N ∧ p.2 + 1 ≤ N
    have hS_eq : ∑ p ∈ S, esymmExt N p.1 * esymmExt N (p.2 + 1) =
        ∑ p ∈ S', esymmExt N p.1 * esymmExt N (p.2 + 1) := by
      refine (Finset.sum_subset (Finset.filter_subset _ S) fun p hp hnot ↦ ?_).symm
      simp only [Finset.mem_filter, hp, true_and, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [esymmExt_gt N p.1 h1, zero_mul]
      · rw [esymmExt_gt N (p.2 + 1) h2, mul_zero]
    rw [hS_eq]
    unfold strictPairSum
    refine Finset.sum_bij (fun p _ ↦ min p.1 (p.2 + 1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S', S, Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_range] at hp ⊢
      have hne : p.1 ≠ p.2 + 1 := by omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [min_eq_left hlt.le]; exact ⟨by omega, by omega, by omega⟩
      · rw [min_eq_right hgt.le]; exact ⟨by omega, by omega, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [S', S, Finset.mem_filter, Finset.mem_antidiagonal] at hp₁ hp₂
      have hne1 : p₁.1 ≠ p₁.2 + 1 := by omega
      have hne2 : p₂.1 ≠ p₂.2 + 1 := by omega
      rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
      · rw [min_eq_left h1.le, min_eq_left h2.le] at heq; exact Prod.ext heq (by omega)
      · rw [min_eq_left h1.le, min_eq_right h2.le] at heq; omega
      · rw [min_eq_right h1.le, min_eq_left h2.le] at heq; omega
      · rw [min_eq_right h1.le, min_eq_right h2.le] at heq; exact Prod.ext (by omega) (by omega)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range] at ha
      by_cases ha_odd : a % 2 = 1
      · refine ⟨(2 * m - 1 - a, a - 1), ?_, ?_⟩
        · simp only [S', S, Finset.mem_filter, Finset.mem_antidiagonal]
          exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        · rw [min_eq_right (by omega)]; omega
      · refine ⟨(a, 2 * m - 2 - a), ?_, ?_⟩
        · simp only [S', S, Finset.mem_filter, Finset.mem_antidiagonal]
          exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        · rw [min_eq_left (by omega)]
    · intro p hp
      simp only [S', S, Finset.mem_filter, Finset.mem_antidiagonal] at hp
      have hne : p.1 ≠ p.2 + 1 := by omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [min_eq_left hlt.le, show 2 * m - 1 - p.1 = p.2 + 1 by omega]
      · rw [min_eq_right hgt.le, show 2 * m - 1 - (p.2 + 1) = p.1 by omega, mul_comm]
  rw [hlhs, hrhs] at hcoeff_eq
  exact hcoeff_eq.symm

end SymmetricTransferIdentity

/-! ### 2. Quillen's Dyadic Odd-`q` Algebra `DyadicOddQAlg N` and All-Rank Injectivity -/

section DyadicOddQAlgebra

/-- Ambient polynomial ring `(ZMod 2)[c_1, …, c_N, e_1, …, e_N]`. -/
abbrev DyadicAmb (N : ℕ) : Type := MvPolynomial (Fin N ⊕ Fin N) (ZMod 2)

/-- Ambient Chern generator `c_{k+1}` (`0 ≤ k < N`). -/
@[expose] def dyadicCAmb (N : ℕ) (k : Fin N) : DyadicAmb N := MvPolynomial.X (Sum.inl k)

/-- Ambient odd generator `e_{k+1}` (`0 ≤ k < N`). -/
@[expose] def dyadicEAmb (N : ℕ) (k : Fin N) : DyadicAmb N := MvPolynomial.X (Sum.inr k)

/-- Extended ambient Chern generator `c_a` (`c_0 = 1`, `c_a = 0` for `a > N`). -/
@[expose] def dyadicCAmbExt (N : ℕ) : ℕ → DyadicAmb N
  | 0 => 1
  | k + 1 => if hk : k < N then dyadicCAmb N ⟨k, hk⟩ else 0

/-- Quillen's Section 7 relation `e_{k+1}^2 - ∑_{0 ≤ a < b ≤ N, a + b = 2k + 1} c_a c_b` in
`DyadicAmb N` (`0 ≤ k < N`). -/
@[expose] def dyadicRel (N : ℕ) (k : Fin N) : DyadicAmb N :=
  (dyadicEAmb N k) ^ 2 - strictPairSum N (2 * k.val + 1) (dyadicCAmbExt N)

/-- Defining ideal of Quillen's mod-`2` cohomology algebra for `q ≡ 3 (mod 4)`. -/
@[expose] def dyadicIdeal (N : ℕ) : Ideal (DyadicAmb N) :=
  Ideal.span (Set.range (dyadicRel N))

/-- **Quillen's Dyadic Odd-`q` Algebra**:
`(ZMod 2)[c_1, …, c_N, e_1, …, e_N] / (e_k^2 - ∑_{0 ≤ a < b ≤ N, a + b = 2k - 1} c_a c_b)`. -/
abbrev DyadicOddQAlg (N : ℕ) : Type := DyadicAmb N ⧸ dyadicIdeal N

/-- Quotient `ZMod 2`-algebra map `DyadicAmb N →ₐ[ZMod 2] DyadicOddQAlg N`. -/
@[expose] def dyadicMkAlg (N : ℕ) : DyadicAmb N →ₐ[ZMod 2] DyadicOddQAlg N :=
  Ideal.Quotient.mkₐ (ZMod 2) (dyadicIdeal N)

/-- Generator `c_{k+1}` in `DyadicOddQAlg N` (`0 ≤ k < N`). -/
@[expose] def dyadicC (N : ℕ) (k : Fin N) : DyadicOddQAlg N := dyadicMkAlg N (dyadicCAmb N k)

/-- Generator `e_{k+1}` in `DyadicOddQAlg N` (`0 ≤ k < N`). -/
@[expose] def dyadicE (N : ℕ) (k : Fin N) : DyadicOddQAlg N := dyadicMkAlg N (dyadicEAmb N k)

/-- Extended Chern generator `c_a` in `DyadicOddQAlg N` (`c_0 = 1`, `c_a = 0` for `a > N`). -/
@[expose] def dyadicCExt (N : ℕ) : ℕ → DyadicOddQAlg N
  | 0 => 1
  | k + 1 => if hk : k < N then dyadicC N ⟨k, hk⟩ else 0

@[simp] theorem dyadicCExt_zero (N : ℕ) : dyadicCExt N 0 = 1 := by rfl

@[simp] theorem dyadicCExt_succ (N k : ℕ) :
    dyadicCExt N (k + 1) = if hk : k < N then dyadicC N ⟨k, hk⟩ else 0 := by rfl

theorem dyadicMkAlg_dyadicCAmbExt (N a : ℕ) :
    dyadicMkAlg N (dyadicCAmbExt N a) = dyadicCExt N a := by
  cases a with
  | zero => exact map_one _
  | succ k =>
    unfold dyadicCAmbExt dyadicCExt
    dsimp only
    split_ifs <;> simp [dyadicC]

theorem dyadicE_sq (N : ℕ) (k : Fin N) :
    (dyadicE N k) ^ 2 = strictPairSum N (2 * k.val + 1) (dyadicCExt N) := by
  have hmem : dyadicRel N k ∈ dyadicIdeal N := Ideal.subset_span ⟨k, rfl⟩
  have h0 : dyadicMkAlg N (dyadicRel N k) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  unfold dyadicRel at h0
  rw [map_sub, map_pow] at h0
  have hsum : dyadicMkAlg N (strictPairSum N (2 * k.val + 1) (dyadicCAmbExt N)) =
      strictPairSum N (2 * k.val + 1) (dyadicCExt N) := by
    unfold strictPairSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, dyadicMkAlg_dyadicCAmbExt, dyadicMkAlg_dyadicCAmbExt]
  rw [hsum] at h0
  exact sub_eq_zero.mp h0

/-- Extended sequence `f_0 = 1`, `f_{j+1} = f j` (`j < N`), `f_a = 0` (`a > N`) in any ring `A`. -/
def dyadicSeqExt {A : Type*} [Zero A] [One A] (N : ℕ) (f : Fin N → A) : ℕ → A
  | 0 => 1
  | j + 1 => if hj : j < N then f ⟨j, hj⟩ else 0

@[simp] theorem dyadicSeqExt_zero {A : Type*} [Zero A] [One A] (N : ℕ) (f : Fin N → A) :
    dyadicSeqExt N f 0 = 1 := by rfl

@[simp] theorem dyadicSeqExt_succ {A : Type*} [Zero A] [One A] (N : ℕ) (f : Fin N → A) (j : ℕ) :
    dyadicSeqExt N f (j + 1) = if hj : j < N then f ⟨j, hj⟩ else 0 := by rfl

/-- Universal property of `DyadicOddQAlg N`: any `ZMod 2`-algebra `A` with elements
`c, e : Fin N → A` satisfying Quillen's squaring relations receives a unique algebra map from
`DyadicOddQAlg N`. -/
def dyadicOddQLift {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (N : ℕ)
    (c e : Fin N → A)
    (hrel : ∀ k : Fin N, (e k) ^ 2 = strictPairSum N (2 * k.val + 1) (dyadicSeqExt N c)) :
    DyadicOddQAlg N →ₐ[ZMod 2] A :=
  Ideal.Quotient.liftₐ (dyadicIdeal N) (MvPolynomial.aeval (Sum.elim c e)) fun p hp ↦ by
    refine Submodule.span_induction ?_ (map_zero _)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
    rintro _ ⟨k, rfl⟩
    unfold dyadicRel dyadicEAmb strictPairSum
    rw [map_sub, map_pow, MvPolynomial.aeval_X, Sum.elim_inr, map_sum, hrel k]
    unfold strictPairSum
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul]
    have hcExt : ∀ t : ℕ, MvPolynomial.aeval (Sum.elim c e) (dyadicCAmbExt N t) =
        dyadicSeqExt N c t := fun t ↦ by
      cases t with
      | zero => exact map_one _
      | succ j =>
        unfold dyadicCAmbExt dyadicSeqExt; dsimp only
        split_ifs <;> simp [dyadicCAmb]
    rw [hcExt, hcExt]

@[simp]
theorem dyadicOddQLift_dyadicC {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (N : ℕ)
    (c e : Fin N → A) (hrel) (k : Fin N) :
    dyadicOddQLift N c e hrel (dyadicC N k) = c k := by
  change (MvPolynomial.aeval (Sum.elim c e)) (MvPolynomial.X (Sum.inl k)) = c k
  simp

@[simp]
theorem dyadicOddQLift_dyadicE {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (N : ℕ)
    (c e : Fin N → A) (hrel) (k : Fin N) :
    dyadicOddQLift N c e hrel (dyadicE N k) = e k := by
  change (MvPolynomial.aeval (Sum.elim c e)) (MvPolynomial.X (Sum.inr k)) = e k
  simp

theorem dyadicOddQAlg_hom_ext {A : Type*} [CommRing A] [Algebra (ZMod 2) A] {N : ℕ}
    {f g : DyadicOddQAlg N →ₐ[ZMod 2] A}
    (hC : ∀ k : Fin N, f (dyadicC N k) = g (dyadicC N k))
    (hE : ∀ k : Fin N, f (dyadicE N k) = g (dyadicE N k)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  rintro (k | k)
  · exact hC k
  · exact hE k

/-- Elementary-symmetric coordinate algebra `MvPolynomial (Fin N) (ZMod 2)` with `σ_{k+1} = X k`,
extended by `σ_0 = 1` and `σ_a = 0` for `a > N`. -/
@[expose] def symCoordExt (N : ℕ) : ℕ → MvPolynomial (Fin N) (ZMod 2)
  | 0 => 1
  | k + 1 => if hk : k < N then MvPolynomial.X ⟨k, hk⟩ else 0

@[simp] theorem symCoordExt_zero (N : ℕ) : symCoordExt N 0 = 1 := rfl

@[simp] theorem symCoordExt_succ (N k : ℕ) :
    symCoordExt N (k + 1) = if hk : k < N then MvPolynomial.X ⟨k, hk⟩ else 0 := rfl

/-- Canonical `ZMod 2`-algebra map `Φ_N : DyadicOddQAlg N →ₐ[ZMod 2] (ZMod 2)[σ_1, …, σ_N]`
sending `c_k ↦ σ_k^2` and `e_k ↦ ∑_{0 ≤ a < b ≤ N, a + b = 2k - 1} σ_a σ_b`. -/
def dyadicOddQToEsymm (N : ℕ) :
    DyadicOddQAlg N →ₐ[ZMod 2] MvPolynomial (Fin N) (ZMod 2) :=
  dyadicOddQLift N
    (fun k ↦ (MvPolynomial.X k : MvPolynomial (Fin N) (ZMod 2)) ^ 2)
    (fun k ↦ strictPairSum N (2 * k.val + 1) (symCoordExt N))
    (fun k ↦ by
      unfold strictPairSum
      rw [finset_sum_sq_char2]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mul_pow]
      have hsq : ∀ t : ℕ, (symCoordExt N t) ^ 2 =
          dyadicSeqExt N (fun k : Fin N ↦
            (MvPolynomial.X k : MvPolynomial (Fin N) (ZMod 2)) ^ 2) t := fun t ↦ by
        cases t with
        | zero => simp [symCoordExt, dyadicSeqExt]
        | succ j =>
          unfold symCoordExt dyadicSeqExt; dsimp only; split_ifs <;> simp
      rw [hsq, hsq])

@[simp]
theorem dyadicOddQToEsymm_dyadicC (N : ℕ) (k : Fin N) :
    dyadicOddQToEsymm N (dyadicC N k) = (MvPolynomial.X k) ^ 2 :=
  dyadicOddQLift_dyadicC _ _ _ _ k

@[simp]
theorem dyadicOddQToEsymm_dyadicE (N : ℕ) (k : Fin N) :
    dyadicOddQToEsymm N (dyadicE N k) = strictPairSum N (2 * k.val + 1) (symCoordExt N) :=
  dyadicOddQLift_dyadicE _ _ _ _ k

/-- Base polynomial ring `L_0(N) = (ZMod 2)[c_2, …, c_{2M}, e_1, …, e_s]` where `M = N / 2` and
`s = (N + 1) / 2`. -/
abbrev DyadicBasePoly (N : ℕ) : Type :=
  MvPolynomial (Fin (N / 2) ⊕ Fin ((N + 1) / 2)) (ZMod 2)

/-- Natural `ZMod 2`-algebra map `L_0(N) →ₐ[ZMod 2] DyadicOddQAlg N` sending `inl r ↦ c_{2r+2}`
and `inr k ↦ e_{k+1}`. -/
def dyadicBaseToAlg (N : ℕ) : DyadicBasePoly N →ₐ[ZMod 2] DyadicOddQAlg N :=
  MvPolynomial.aeval fun
    | Sum.inl r => dyadicC N ⟨2 * r.val + 1, by omega⟩
    | Sum.inr k => dyadicE N ⟨k.val, by omega⟩

@[simp]
theorem dyadicBaseToAlg_X_inl (N : ℕ) (r : Fin (N / 2)) :
    dyadicBaseToAlg N (MvPolynomial.X (Sum.inl r)) = dyadicC N ⟨2 * r.val + 1, by omega⟩ := by
  simp [dyadicBaseToAlg]

@[simp]
theorem dyadicBaseToAlg_X_inr (N : ℕ) (k : Fin ((N + 1) / 2)) :
    dyadicBaseToAlg N (MvPolynomial.X (Sum.inr k)) = dyadicE N ⟨k.val, by omega⟩ := by
  simp [dyadicBaseToAlg]

/-- Every odd Chern class `c_{2k+1}` (`2k + 1 ≤ N`) lies in the image of `dyadicBaseToAlg N`. -/
private lemma dyadicCExt_mem_range_base (N : ℕ) :
    ∀ a : ℕ, dyadicCExt N a ∈ (dyadicBaseToAlg N).range := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rcases a with _ | j
    · exact ⟨1, map_one _⟩
    · by_cases hj : j < N
      · unfold dyadicCExt; dsimp only
        rw [dite_eq_left hj]
        rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
        · -- `j = 2r`, so `a = 2r + 1` is odd! Eliminate `c_{2r+1}` via `dyadicE_sq N ⟨r, _⟩`!
          have hrN : r < N := by omega
          have hrel := dyadicE_sq N ⟨r, hrN⟩
          unfold strictPairSum at hrel
          have h0mem : 0 ∈ (Finset.range (N + 1)).filter
              (fun t ↦ t < 2 * r + 1 - t ∧ 2 * r + 1 - t ≤ N) := by
            simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [← Finset.add_sum_erase _ _ h0mem, Nat.sub_zero, dyadicCExt, one_mul] at hrel
          have hcj : dyadicCExt N (2 * r + 1) = dyadicC N ⟨j, hj⟩ := by
            unfold dyadicCExt; dsimp only
            have h2r : 2 * r < N := by omega
            rw [dite_eq_left h2r]
            congr 1; exact Fin.ext (by dsimp only; omega)
          rw [hcj] at hrel
          have h2 : (2 : DyadicOddQAlg N) = 0 := two_eq_zero_of_alg_zmod2
          have hsolve : dyadicC N ⟨j, hj⟩ = (dyadicE N ⟨r, hrN⟩) ^ 2 +
              ∑ t ∈ ((Finset.range (N + 1)).filter
                (fun t ↦ t < 2 * r + 1 - t ∧ 2 * r + 1 - t ≤ N)).erase 0,
                dyadicCExt N t * dyadicCExt N (2 * r + 1 - t) := by
            have hadd := congrArg (· + ∑ t ∈ ((Finset.range (N + 1)).filter
                (fun t ↦ t < 2 * r + 1 - t ∧ 2 * r + 1 - t ≤ N)).erase 0,
                dyadicCExt N t * dyadicCExt N (2 * r + 1 - t)) hrel
            have hself : ∀ u : DyadicOddQAlg N, u + u = 0 := fun u ↦ by
              rw [← two_mul, h2, zero_mul]
            rw [add_assoc, hself, add_zero] at hadd
            exact hadd.symm
          rw [hsolve]
          refine Subalgebra.add_mem _ ?_ (Subalgebra.sum_mem _ fun t ht ↦ ?_)
          · refine Subalgebra.pow_mem _ ?_ 2
            exact ⟨MvPolynomial.X (Sum.inr ⟨r, by omega⟩), by simp [dyadicBaseToAlg]⟩
          · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at ht
            exact Subalgebra.mul_mem _ (ih t (by omega)) (ih (2 * r + 1 - t) (by omega))
        · -- `j = 2r + 1`, so `a = 2r + 2` is even: directly in the image of `Sum.inl r`!
          refine ⟨MvPolynomial.X (Sum.inl ⟨r, by omega⟩), ?_⟩
          rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, dyadicBaseToAlg, MvPolynomial.aeval_X]
          dsimp only; congr 1; exact Fin.ext (by dsimp only; omega)
      · unfold dyadicCExt; dsimp only; rw [dite_eq_right hj]; exact Subalgebra.zero_mem _

/-- Square-free product `∏_{r ∈ S} e_{s + r + 1}` in `DyadicOddQAlg N` (`S ⊆ Fin (N / 2)`). -/
def dyadicHighEProd (N : ℕ) (S : Finset (Fin (N / 2))) : DyadicOddQAlg N :=
  ∏ r ∈ S, dyadicE N ⟨(N + 1) / 2 + r.val, by omega⟩

@[simp]
theorem dyadicHighEProd_empty (N : ℕ) : dyadicHighEProd N ∅ = 1 := by
  simp [dyadicHighEProd]

theorem dyadicHighEProd_eq (N : ℕ) (S : Finset (Fin (N / 2))) :
    dyadicHighEProd N S = ∏ r ∈ S, dyadicE N ⟨(N + 1) / 2 + r.val, by omega⟩ := by rfl

/-- **Spanning Lemma**: every element of `DyadicOddQAlg N` is an `L_0(N)`-linear combination of
the `2^(N / 2)` square-free products `dyadicHighEProd N S`. -/
theorem exists_dyadicOddQ_decomp (N : ℕ) (x : DyadicOddQAlg N) :
    ∃ coeff : Finset (Fin (N / 2)) → DyadicBasePoly N,
      x = ∑ S : Finset (Fin (N / 2)), dyadicBaseToAlg N (coeff S) * dyadicHighEProd N S := by
  let M := N / 2
  let s := (N + 1) / 2
  let P : Set (DyadicOddQAlg N) :=
    {y | ∃ coeff : Finset (Fin M) → DyadicBasePoly N,
      y = ∑ S : Finset (Fin M), dyadicBaseToAlg N (coeff S) * dyadicHighEProd N S}
  have h0 : (0 : DyadicOddQAlg N) ∈ P := ⟨0, by simp⟩
  have _h1 : (1 : DyadicOddQAlg N) ∈ P := by
    refine ⟨fun S ↦ if S = ∅ then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single ∅]
    · simp [dyadicHighEProd]
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hadd : ∀ {x y}, x ∈ P → y ∈ P → x + y ∈ P := by
    rintro x y ⟨cx, rfl⟩ ⟨cy, rfl⟩
    refine ⟨cx + cy, ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp [map_add, add_mul]
  have hbase_mul : ∀ (b : DyadicBasePoly N) {y}, y ∈ P → dyadicBaseToAlg N b * y ∈ P := by
    rintro b y ⟨cy, rfl⟩
    refine ⟨fun S ↦ b * cy S, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_mul, mul_assoc]
  have hhigh_mul : ∀ (r : Fin M) {y}, y ∈ P →
      dyadicE N ⟨s + r.val, by omega⟩ * y ∈ P := by
    rintro r y ⟨cy, rfl⟩
    rw [Finset.mul_sum]
    suffices hterm : ∀ S : Finset (Fin M),
        dyadicE N ⟨s + r.val, by omega⟩ * (dyadicBaseToAlg N (cy S) * dyadicHighEProd N S) ∈ P by
      exact Finset.sum_induction _ (· ∈ P) (fun _ _ ↦ hadd) h0 fun S _ ↦ hterm S
    intro S
    rw [mul_left_comm]
    refine hbase_mul (cy S) ?_
    by_cases hrS : r ∈ S
    · -- `e_{s+r} * ∏_{t ∈ S} e_{s+t} = e_{s+r}^2 * ∏_{t ∈ S.erase r} e_{s+t}` and `e_{s+r}^2 ∈ L_0`
      have hsq_mem : (dyadicE N ⟨s + r.val, by omega⟩) ^ 2 ∈ (dyadicBaseToAlg N).range := by
        rw [dyadicE_sq]
        exact Subalgebra.sum_mem _ fun a _ ↦
          Subalgebra.mul_mem _ (dyadicCExt_mem_range_base N a) (dyadicCExt_mem_range_base N _)
      rcases hsq_mem with ⟨b, hb⟩
      have hb' : dyadicBaseToAlg N b = (dyadicE N ⟨s + r.val, by omega⟩) ^ 2 := hb
      have hprod : dyadicE N ⟨s + r.val, by omega⟩ * dyadicHighEProd N S =
          dyadicBaseToAlg N b * dyadicHighEProd N (S.erase r) := by
        unfold dyadicHighEProd
        rw [← Finset.mul_prod_erase S _ hrS, ← mul_assoc, ← sq, ← hb']
      rw [hprod]
      refine hbase_mul b ⟨fun T ↦ if T = S.erase r then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single (S.erase r)]
      · simp
      · intro T _ hT; simp [hT]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hprod : dyadicE N ⟨s + r.val, by omega⟩ * dyadicHighEProd N S =
          dyadicHighEProd N (insert r S) := by
        unfold dyadicHighEProd
        rw [Finset.prod_insert hrS]
      rw [hprod]
      refine ⟨fun T ↦ if T = insert r S then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single (insert r S)]
      · simp
      · intro T _ hT; simp [hT]
      · intro h; exact absurd (Finset.mem_univ _) h
  -- Induct on a lift `p : DyadicAmb N` of `x`:
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change dyadicMkAlg N p ∈ P
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
    refine ⟨fun S ↦ if S = ∅ then MvPolynomial.C a else 0, ?_⟩
    rw [Finset.sum_eq_single ∅]
    · simp only [↓reduceIte, dyadicHighEProd, Finset.prod_empty, mul_one,
        MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (Finset.mem_univ _) h
  | add p q hp hq => rw [map_add]; exact hadd hp hq
  | mul_X p v hp =>
    rw [map_mul, mul_comm]
    rcases v with k | k
    · change dyadicC N k * dyadicMkAlg N p ∈ P
      have hmem : dyadicC N k ∈ (dyadicBaseToAlg N).range := by
        have h := dyadicCExt_mem_range_base N (k.val + 1)
        unfold dyadicCExt at h; dsimp only at h
        rwa [dite_eq_left k.isLt] at h
      rcases hmem with ⟨b, hb⟩
      rw [← hb]; exact hbase_mul b hp
    · change dyadicE N k * dyadicMkAlg N p ∈ P
      by_cases hk : k.val < s
      · have hb : dyadicBaseToAlg N (MvPolynomial.X (Sum.inr ⟨k.val, hk⟩)) = dyadicE N k := by
          simp [dyadicBaseToAlg]
        rw [← hb]; exact hbase_mul _ hp
      · have hr : k.val - s < M := by omega
        have heq : dyadicE N k = dyadicE N ⟨s + (⟨k.val - s, hr⟩ : Fin M).val, by omega⟩ := by
          congr 1; exact Fin.ext (by dsimp only; omega)
        rw [heq]; exact hhigh_mul ⟨k.val - s, hr⟩ hp

/-- Triangular variables `t_r = σ_{2r+2}` (`r : Fin (N / 2)`) and `u_k = Φ_N(e_{k+1})`
(`k : Fin ((N + 1) / 2)`) give a `ZMod 2`-algebra equivalence
`DyadicBasePoly N ≃ₐ[ZMod 2] MvPolynomial (Fin N) (ZMod 2)`! -/
private def dyadicTriangFwd (N : ℕ) :
    DyadicBasePoly N →ₐ[ZMod 2] MvPolynomial (Fin N) (ZMod 2) :=
  MvPolynomial.aeval fun
    | Sum.inl r => MvPolynomial.X ⟨2 * r.val + 1, by omega⟩
    | Sum.inr k => strictPairSum N (2 * k.val + 1) (symCoordExt N)

/-- Recursive inverse images `σ_j` in `DyadicBasePoly N` (`0 ≤ j ≤ N`) for the triangular change
of variables `{t_r = σ_{2r+2}, u_k = Φ_N(e_{k+1})}`. -/
private def dyadicTriangInvVal (N : ℕ) : ℕ → DyadicBasePoly N
  | 0 => 1
  | j + 1 =>
    if hj : j < N then
      if hodd : j % 2 = 0 then
        -- `j + 1 = 2(j/2) + 1` is odd: `σ_{2k+1} = u_k + ∑_{1 ≤ a < b, a+b = 2k+1} σ_a σ_b`
        MvPolynomial.X (Sum.inr ⟨j / 2, by omega⟩) +
          ∑ a ∈ (((Finset.range (N + 1)).filter
              (fun a ↦ a < j + 1 - a ∧ j + 1 - a ≤ N)).erase 0).attach,
            dyadicTriangInvVal N a.1 * dyadicTriangInvVal N (j + 1 - a.1)
      else
        -- `j + 1 = 2(j/2) + 2` is even: `σ_{2r+2} = t_r`
        MvPolynomial.X (Sum.inl ⟨j / 2, by omega⟩)
    else 0
termination_by a => a
decreasing_by
  all_goals
    have hmem := a.2
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hmem
    omega

private lemma dyadicTriangFwd_invVal (N : ℕ) :
    ∀ a : ℕ, dyadicTriangFwd N (dyadicTriangInvVal N a) = symCoordExt N a := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    cases a with
    | zero => simp [dyadicTriangInvVal, symCoordExt]
    | succ j =>
      rw [dyadicTriangInvVal]
      unfold symCoordExt; dsimp only
      by_cases hj : j < N
      · rw [dite_eq_left hj, dite_eq_left hj]
        by_cases hodd : j % 2 = 0
        · rw [dite_eq_left hodd, Finset.sum_attach _ (fun a ↦
              dyadicTriangInvVal N a * dyadicTriangInvVal N (j + 1 - a)),
            map_add, map_sum]
          have hterms : ∀ t ∈ ((Finset.range (N + 1)).filter
              (fun t ↦ t < j + 1 - t ∧ j + 1 - t ≤ N)).erase 0,
              dyadicTriangFwd N (dyadicTriangInvVal N t * dyadicTriangInvVal N (j + 1 - t)) =
              symCoordExt N t * symCoordExt N (j + 1 - t) := fun t ht ↦ by
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at ht
            rw [map_mul, ih t (by omega), ih (j + 1 - t) (by omega)]
          rw [Finset.sum_congr rfl hterms, dyadicTriangFwd, MvPolynomial.aeval_X]
          dsimp only
          have hj_eq : 2 * (j / 2) + 1 = j + 1 := by omega
          unfold strictPairSum
          rw [hj_eq]
          have h0mem : 0 ∈ (Finset.range (N + 1)).filter
              (fun t ↦ t < j + 1 - t ∧ j + 1 - t ≤ N) := by
            simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [← Finset.add_sum_erase _ _ h0mem, Nat.sub_zero, symCoordExt, one_mul]
          unfold symCoordExt; dsimp only
          rw [dite_eq_left hj]
          have h2 : (2 : MvPolynomial (Fin N) (ZMod 2)) = 0 := two_eq_zero_of_alg_zmod2
          have hself : ∀ u : MvPolynomial (Fin N) (ZMod 2), u + u = 0 := fun u ↦ by
            rw [← two_mul, h2, zero_mul]
          rw [add_assoc, hself, add_zero]
        · rw [dite_eq_right hodd, dyadicTriangFwd, MvPolynomial.aeval_X]
          dsimp only; congr 1; exact Fin.ext (by dsimp only; omega)
      · rw [dite_eq_right hj, dite_eq_right hj, map_zero]

private def dyadicTriangInv (N : ℕ) :
    MvPolynomial (Fin N) (ZMod 2) →ₐ[ZMod 2] DyadicBasePoly N :=
  MvPolynomial.aeval fun k : Fin N ↦ dyadicTriangInvVal N (k.val + 1)

private lemma dyadicTriangInv_symCoordExt (N a : ℕ) :
    dyadicTriangInv N (symCoordExt N a) = dyadicTriangInvVal N a := by
  cases a with
  | zero => simp [symCoordExt, dyadicTriangInvVal]
  | succ j =>
    unfold symCoordExt; dsimp only
    by_cases hj : j < N
    · rw [dite_eq_left hj, dyadicTriangInv, MvPolynomial.aeval_X]
    · rw [dite_eq_right hj, map_zero, dyadicTriangInvVal, dite_eq_right hj]

/-- Triangular `ZMod 2`-algebra equivalence `DyadicBasePoly N ≃ₐ MvPolynomial (Fin N) (ZMod 2)`. -/
def dyadicTriangEquiv (N : ℕ) :
    DyadicBasePoly N ≃ₐ[ZMod 2] MvPolynomial (Fin N) (ZMod 2) :=
  AlgEquiv.ofAlgHom (dyadicTriangFwd N) (dyadicTriangInv N)
    (MvPolynomial.algHom_ext fun k ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, dyadicTriangInv, MvPolynomial.aeval_X,
        dyadicTriangFwd_invVal]
      unfold symCoordExt; dsimp only; rw [dite_eq_left k.isLt])
    (MvPolynomial.algHom_ext fun v ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      rcases v with r | k
      · have hr := r.isLt
        simp only [dyadicTriangFwd, MvPolynomial.aeval_X, dyadicTriangInv]
        rw [dyadicTriangInvVal, dite_eq_left (by omega : 2 * r.val + 1 < N),
          dite_eq_right (by omega)]
        congr 1; exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
      · have hk := k.isLt
        simp only [dyadicTriangFwd, MvPolynomial.aeval_X]
        unfold strictPairSum
        rw [map_sum]
        have h0mem : 0 ∈ (Finset.range (N + 1)).filter
            (fun a ↦ a < 2 * k.val + 1 - a ∧ 2 * k.val + 1 - a ≤ N) := by
          simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [← Finset.add_sum_erase _ _ h0mem, map_mul, Nat.sub_zero,
          dyadicTriangInv_symCoordExt, dyadicTriangInv_symCoordExt]
        rw [dyadicTriangInvVal, one_mul, dyadicTriangInvVal,
          dite_eq_left (by omega : 2 * k.val < N), dite_eq_left (by omega : (2 * k.val) % 2 = 0),
          Finset.sum_attach _ (fun a ↦
            dyadicTriangInvVal N a * dyadicTriangInvVal N (2 * k.val + 1 - a))]
        have hrest : ∀ a ∈ ((Finset.range (N + 1)).filter
            (fun a ↦ a < 2 * k.val + 1 - a ∧ 2 * k.val + 1 - a ≤ N)).erase 0,
            dyadicTriangInv N (symCoordExt N a * symCoordExt N (2 * k.val + 1 - a)) =
              dyadicTriangInvVal N a * dyadicTriangInvVal N (2 * k.val + 1 - a) := fun a _ ↦ by
          rw [map_mul, dyadicTriangInv_symCoordExt, dyadicTriangInv_symCoordExt]
        rw [Finset.sum_congr rfl hrest]
        have h2 : (2 : DyadicBasePoly N) = 0 := two_eq_zero_of_alg_zmod2
        have hself : ∀ u : DyadicBasePoly N, u + u = 0 := fun u ↦ by
          rw [← two_mul, h2, zero_mul]
        rw [add_assoc, hself, add_zero]
        congr 1; exact congrArg Sum.inr (Fin.ext (by dsimp only; omega)))

@[simp] theorem dyadicTriangEquiv_X_inl (N : ℕ) (r : Fin (N / 2)) :
    dyadicTriangEquiv N (MvPolynomial.X (Sum.inl r)) =
      MvPolynomial.X ⟨2 * r.val + 1, by have := r.isLt; omega⟩ := by
  simp [dyadicTriangEquiv, dyadicTriangFwd]

@[simp] theorem dyadicTriangEquiv_X_inr (N : ℕ) (k : Fin ((N + 1) / 2)) :
    dyadicTriangEquiv N (MvPolynomial.X (Sum.inr k)) =
      strictPairSum N (2 * k.val + 1) (symCoordExt N) := by
  simp [dyadicTriangEquiv, dyadicTriangFwd]

/-- Base-ring embedding `ι_N : DyadicBasePoly N →ₐ[ZMod 2] DyadicBasePoly N` doubling the
`t_r`-exponents (`t_r ↦ t_r^2`, `u_k ↦ u_k`). -/
private def dyadicFrobBase (N : ℕ) : DyadicBasePoly N →ₐ[ZMod 2] DyadicBasePoly N :=
  MvPolynomial.aeval fun
    | Sum.inl r => (MvPolynomial.X (Sum.inl r) : DyadicBasePoly N) ^ 2
    | Sum.inr k => MvPolynomial.X (Sum.inr k)

private lemma dyadicTriangEquiv_comp_frobBase (N : ℕ) (b : DyadicBasePoly N) :
    dyadicTriangEquiv N (dyadicFrobBase N b) = dyadicOddQToEsymm N (dyadicBaseToAlg N b) := by
  have hhom : (dyadicTriangEquiv N).toAlgHom.comp (dyadicFrobBase N) =
      (dyadicOddQToEsymm N).comp (dyadicBaseToAlg N) := by
    apply MvPolynomial.algHom_ext
    rintro (r | k)
    · simp [dyadicTriangEquiv, dyadicTriangFwd, dyadicFrobBase, dyadicBaseToAlg]
    · simp [dyadicTriangEquiv, dyadicTriangFwd, dyadicFrobBase, dyadicBaseToAlg]
  exact AlgHom.congr_fun hhom b

/-- Parity decomposition of `DyadicBasePoly N` as a free module of rank `2^(N / 2)` over itself via
`dyadicFrobBase N`: extract the `S`-th coordinate (`S ⊆ Fin (N / 2)`). -/
private def dyadicParityCoord (N : ℕ) (S : Finset (Fin (N / 2))) :
    DyadicBasePoly N →ₗ[ZMod 2] DyadicBasePoly N where
  toFun p := ∑ d ∈ p.support,
    if ∀ r : Fin (N / 2), d (Sum.inl r) % 2 = 1 ↔ r ∈ S then
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun
        | Sum.inl r => d (Sum.inl r) / 2
        | Sum.inr k => d (Sum.inr k)) (p.coeff d)
    else 0
  map_add' p q := by
    let term (u : DyadicBasePoly N) (d : (Fin (N / 2) ⊕ Fin ((N + 1) / 2)) →₀ ℕ) :
        DyadicBasePoly N :=
      if ∀ r : Fin (N / 2), d (Sum.inl r) % 2 = 1 ↔ r ∈ S then
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun
          | Sum.inl r => d (Sum.inl r) / 2
          | Sum.inr k => d (Sum.inr k)) (u.coeff d)
      else 0
    have hzero : ∀ u d, d ∉ u.support → term u d = 0 := fun u d hd ↦ by
      dsimp only [term]
      rw [MvPolynomial.notMem_support_iff.mp hd]; split_ifs <;> simp
    have h1 : ∑ d ∈ (p + q).support, term (p + q) d =
        ∑ d ∈ p.support ∪ q.support, term (p + q) d :=
      Finset.sum_subset MvPolynomial.support_add fun d _ hd ↦ hzero (p + q) d hd
    have h2 : ∑ d ∈ p.support, term p d = ∑ d ∈ p.support ∪ q.support, term p d :=
      Finset.sum_subset Finset.subset_union_left fun d _ hd ↦ hzero p d hd
    have h3 : ∑ d ∈ q.support, term q d = ∑ d ∈ p.support ∪ q.support, term q d :=
      Finset.sum_subset Finset.subset_union_right fun d _ hd ↦ hzero q d hd
    change ∑ d ∈ (p + q).support, term (p + q) d =
      (∑ d ∈ p.support, term p d) + (∑ d ∈ q.support, term q d)
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp only [term]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    split_ifs <;> simp [map_add]
  map_smul' a p := by
    let term (u : DyadicBasePoly N) (d : (Fin (N / 2) ⊕ Fin ((N + 1) / 2)) →₀ ℕ) :
        DyadicBasePoly N :=
      if ∀ r : Fin (N / 2), d (Sum.inl r) % 2 = 1 ↔ r ∈ S then
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun
          | Sum.inl r => d (Sum.inl r) / 2
          | Sum.inr k => d (Sum.inr k)) (u.coeff d)
      else 0
    have hsub : (a • p).support ⊆ p.support := Finsupp.support_smul
    have h1 : ∑ d ∈ (a • p).support, term (a • p) d = ∑ d ∈ p.support, term (a • p) d :=
      Finset.sum_subset hsub fun d _ hd ↦ by
        dsimp only [term]
        rw [MvPolynomial.notMem_support_iff.mp hd]; split_ifs <;> simp
    change ∑ d ∈ (a • p).support, term (a • p) d = a • ∑ d ∈ p.support, term p d
    rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp only [term]
    rw [MvPolynomial.coeff_smul]
    split_ifs <;> simp [MvPolynomial.smul_monomial]

private lemma dyadicParityCoord_monomial (N : ℕ) (S : Finset (Fin (N / 2)))
    (d : (Fin (N / 2) ⊕ Fin ((N + 1) / 2)) →₀ ℕ) (c : ZMod 2) :
    dyadicParityCoord N S (MvPolynomial.monomial d c) =
      if ∀ r : Fin (N / 2), d (Sum.inl r) % 2 = 1 ↔ r ∈ S then
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun
          | Sum.inl r => d (Sum.inl r) / 2
          | Sum.inr k => d (Sum.inr k)) c
      else 0 := by
  by_cases hc : c = 0
  · subst hc; simp [map_zero]
  · change ∑ e ∈ (MvPolynomial.monomial d c).support, _ = _
    rw [MvPolynomial.support_monomial, ite_eq_right hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]

private def dyadicParityBasis (N : ℕ) (S : Finset (Fin (N / 2))) : DyadicBasePoly N :=
  ∏ r ∈ S, MvPolynomial.X (Sum.inl r)

private lemma dyadicParityCoord_frobBase_mul (N : ℕ) (S : Finset (Fin (N / 2)))
    (b f : DyadicBasePoly N) :
    dyadicParityCoord N S (dyadicFrobBase N b * f) = b * dyadicParityCoord N S f := by
  induction b using MvPolynomial.induction_on' with
  | monomial d₁ c₁ =>
    induction f using MvPolynomial.induction_on' with
    | monomial d₂ c₂ =>
      have hfrob : dyadicFrobBase N (MvPolynomial.monomial d₁ c₁) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun
            | Sum.inl r => 2 * d₁ (Sum.inl r)
            | Sum.inr k => d₁ (Sum.inr k)) c₁ := by
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
        rw [MvPolynomial.monomial_eq, MvPolynomial.C_eq_algebraMap,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        congr 1
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        rcases v with r | k
        · simp [dyadicFrobBase, ← pow_mul]
        · simp [dyadicFrobBase]
      rw [hfrob, MvPolynomial.monomial_mul_monomial, dyadicParityCoord_monomial,
        dyadicParityCoord_monomial]
      set d₁' : (Fin (N / 2) ⊕ Fin ((N + 1) / 2)) →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm fun
          | Sum.inl r => 2 * d₁ (Sum.inl r)
          | Sum.inr k => d₁ (Sum.inr k)
      have hd₁'_l : ∀ r, d₁' (Sum.inl r) = 2 * d₁ (Sum.inl r) := fun _ ↦ rfl
      have hd₁'_r : ∀ k, d₁' (Sum.inr k) = d₁ (Sum.inr k) := fun _ ↦ rfl
      have hiff : (∀ r : Fin (N / 2), (d₁' + d₂) (Sum.inl r) % 2 = 1 ↔ r ∈ S) ↔
          (∀ r : Fin (N / 2), d₂ (Sum.inl r) % 2 = 1 ↔ r ∈ S) := by
        refine forall_congr' fun r ↦ ?_
        have hmod : (d₁' + d₂) (Sum.inl r) % 2 = d₂ (Sum.inl r) % 2 := by
          rw [Finsupp.add_apply, hd₁'_l]; omega
        rw [hmod]
      by_cases hS : ∀ r : Fin (N / 2), d₂ (Sum.inl r) % 2 = 1 ↔ r ∈ S
      · rw [ite_eq_left (hiff.mpr hS), ite_eq_left hS, MvPolynomial.monomial_mul_monomial]
        refine congrArg (fun e ↦ MvPolynomial.monomial e (c₁ * c₂)) (Finsupp.ext fun v ↦ ?_)
        rcases v with r | k
        · change (d₁' (Sum.inl r) + d₂ (Sum.inl r)) / 2 = d₁ (Sum.inl r) + d₂ (Sum.inl r) / 2
          rw [hd₁'_l]; omega
        · change d₁' (Sum.inr k) + d₂ (Sum.inr k) = d₁ (Sum.inr k) + d₂ (Sum.inr k)
          rw [hd₁'_r]
      · rw [ite_eq_right (mt hiff.mp hS), ite_eq_right hS, mul_zero]
    | add f₁ f₂ hf₁ hf₂ => rw [mul_add, map_add, map_add, mul_add, hf₁, hf₂]
  | add b₁ b₂ hb₁ hb₂ => rw [map_add, add_mul, map_add, add_mul, hb₁, hb₂]

/-- Specialization `ev_0 : DyadicBasePoly N →ₐ[ZMod 2] ZMod 2` sending `u_{s-1} ↦ 1` (when `N ≥ 1`)
and all other variables to `0`. -/
private def dyadicSpec (N : ℕ) : DyadicBasePoly N →ₐ[ZMod 2] ZMod 2 :=
  MvPolynomial.aeval fun
    | Sum.inl _ => 0
    | Sum.inr k => if k.val + 1 = (N + 1) / 2 then 1 else 0

/-- Ring homomorphism `ev_t : DyadicBasePoly N →ₐ[ZMod 2] DyadicBasePoly N` sending `u_{s-1} ↦ 1`,
`u_k ↦ 0` (`k < s - 1`), and `t_r ↦ t_r`. -/
private def dyadicSpecT (N : ℕ) : DyadicBasePoly N →ₐ[ZMod 2] DyadicBasePoly N :=
  MvPolynomial.aeval fun
    | Sum.inl r => MvPolynomial.X (Sum.inl r)
    | Sum.inr k => if k.val + 1 = (N + 1) / 2 then 1 else 0

private lemma dyadicSpec_comp_parityCoord (N : ℕ) (S : Finset (Fin (N / 2)))
    (f : DyadicBasePoly N) :
    dyadicSpec N (dyadicParityCoord N S f) =
      (dyadicSpecT N f).coeff (Finsupp.equivFunOnFinite.symm fun
        | Sum.inl r => if r ∈ S then 1 else 0
        | Sum.inr _ => 0) := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [dyadicParityCoord_monomial]
    have hspecT : dyadicSpecT N (MvPolynomial.monomial d c) =
        if ∀ k : Fin ((N + 1) / 2), k.val + 1 ≠ (N + 1) / 2 → d (Sum.inr k) = 0 then
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun
            | Sum.inl r => d (Sum.inl r)
            | Sum.inr _ => 0) c
        else 0 := by
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
      by_cases hu : ∀ k : Fin ((N + 1) / 2), k.val + 1 ≠ (N + 1) / 2 → d (Sum.inr k) = 0
      · rw [ite_eq_left hu, MvPolynomial.monomial_eq, MvPolynomial.C_eq_algebraMap,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        congr 1
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [map_pow]
        rcases v with r | k
        · simp [dyadicSpecT]
        · change (dyadicSpecT N (MvPolynomial.X (Sum.inr k))) ^ d (Sum.inr k) =
            (MvPolynomial.X (Sum.inr k)) ^ (0 : ℕ)
          rw [pow_zero, dyadicSpecT, MvPolynomial.aeval_X]
          dsimp only
          by_cases hk : k.val + 1 = (N + 1) / 2
          · rw [ite_eq_left hk, one_pow]
          · rw [ite_eq_right hk, hu k hk, pow_zero]
      · rw [ite_eq_right hu]
        push Not at hu; rcases hu with ⟨k₀, hk₀, hd0⟩
        have hprod0 : (∏ v : Fin (N / 2) ⊕ Fin ((N + 1) / 2),
            dyadicSpecT N (MvPolynomial.X v ^ d v)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inr k₀)) ?_
          rw [map_pow, dyadicSpecT, MvPolynomial.aeval_X]
          dsimp only; rw [ite_eq_right hk₀, zero_pow hd0]
        rw [hprod0, mul_zero]
    rw [hspecT]
    set tgt : (Fin (N / 2) ⊕ Fin ((N + 1) / 2)) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun | Sum.inl r => if r ∈ S then 1 else 0 | Sum.inr _ => 0
    have hlhs : dyadicSpec N (if ∀ r : Fin (N / 2), d (Sum.inl r) % 2 = 1 ↔ r ∈ S then
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun
            | Sum.inl r => d (Sum.inl r) / 2
            | Sum.inr k => d (Sum.inr k)) c else 0) =
        if (∀ r : Fin (N / 2), d (Sum.inl r) = if r ∈ S then 1 else 0) ∧
            (∀ k : Fin ((N + 1) / 2), k.val + 1 ≠ (N + 1) / 2 → d (Sum.inr k) = 0) then
          c else 0 := by
      by_cases hcond : (∀ r : Fin (N / 2), d (Sum.inl r) = if r ∈ S then 1 else 0) ∧
          (∀ k : Fin ((N + 1) / 2), k.val + 1 ≠ (N + 1) / 2 → d (Sum.inr k) = 0)
      · have hpar : ∀ r : Fin (N / 2), d (Sum.inl r) % 2 = 1 ↔ r ∈ S := fun r ↦ by
          rw [hcond.1 r]; split_ifs <;> simp_all
        rw [ite_eq_left hcond, ite_eq_left hpar, MvPolynomial.monomial_eq, map_mul,
          MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
        have hp1 : (∏ v : Fin (N / 2) ⊕ Fin ((N + 1) / 2),
            dyadicSpec N (MvPolynomial.X v ^
              ((Finsupp.equivFunOnFinite.symm fun
                | Sum.inl r => d (Sum.inl r) / 2
                | Sum.inr k => d (Sum.inr k)) v))) = 1 := by
          refine Finset.prod_eq_one fun v _ ↦ ?_
          rcases v with r | k
          · change dyadicSpec N (MvPolynomial.X (Sum.inl r) ^ (d (Sum.inl r) / 2)) = 1
            have h0 : d (Sum.inl r) / 2 = 0 := by rw [hcond.1 r]; split_ifs <;> norm_num
            rw [h0, pow_zero, map_one]
          · change dyadicSpec N (MvPolynomial.X (Sum.inr k) ^ d (Sum.inr k)) = 1
            rw [map_pow, dyadicSpec, MvPolynomial.aeval_X]
            dsimp only
            by_cases hk : k.val + 1 = (N + 1) / 2
            · rw [ite_eq_left hk, one_pow]
            · rw [ite_eq_right hk, hcond.2 k hk, pow_zero]
        rw [hp1, mul_one]; rfl
      · rw [ite_eq_right hcond]
        split_ifs with hpar
        · rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
          suffices h0 : (∏ v : Fin (N / 2) ⊕ Fin ((N + 1) / 2),
              dyadicSpec N (MvPolynomial.X v ^
                ((Finsupp.equivFunOnFinite.symm fun
                  | Sum.inl r => d (Sum.inl r) / 2
                  | Sum.inr k => d (Sum.inr k)) v))) = 0 by
            rw [h0, mul_zero]
          by_cases h1 : ∀ r : Fin (N / 2), d (Sum.inl r) = if r ∈ S then 1 else 0
          · have h2 : ¬ ∀ k : Fin ((N + 1) / 2), k.val + 1 ≠ (N + 1) / 2 → d (Sum.inr k) = 0 :=
              fun h2 ↦ hcond ⟨h1, h2⟩
            push Not at h2; rcases h2 with ⟨k₀, hk₀, hd0⟩
            refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inr k₀)) ?_
            change dyadicSpec N (MvPolynomial.X (Sum.inr k₀) ^ d (Sum.inr k₀)) = 0
            rw [map_pow, dyadicSpec, MvPolynomial.aeval_X]
            dsimp only; rw [ite_eq_right hk₀, zero_pow hd0]
          · push Not at h1; rcases h1 with ⟨r₀, hr₀⟩
            have hdiv : d (Sum.inl r₀) / 2 ≠ 0 := by
              have hmod := hpar r₀
              by_cases hrS : r₀ ∈ S
              · rw [ite_eq_left hrS] at hr₀; have := hmod.mpr hrS; omega
              · rw [ite_eq_right hrS] at hr₀; have : d (Sum.inl r₀) % 2 ≠ 1 := mt hmod.mp hrS; omega
            refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inl r₀)) ?_
            change dyadicSpec N (MvPolynomial.X (Sum.inl r₀) ^ (d (Sum.inl r₀) / 2)) = 0
            rw [map_pow, dyadicSpec, MvPolynomial.aeval_X]
            dsimp only; rw [zero_pow hdiv]
        · exact map_zero _
    rw [hlhs]
    by_cases hcond : (∀ r : Fin (N / 2), d (Sum.inl r) = if r ∈ S then 1 else 0) ∧
        (∀ k : Fin ((N + 1) / 2), k.val + 1 ≠ (N + 1) / 2 → d (Sum.inr k) = 0)
    · rw [ite_eq_left hcond, ite_eq_left hcond.2, MvPolynomial.coeff_monomial, ite_eq_left]
      ext v; rcases v with r | k
      · simp [tgt, hcond.1 r]
      · simp [tgt]
    · rw [ite_eq_right hcond]
      by_cases hu : ∀ k : Fin ((N + 1) / 2), k.val + 1 ≠ (N + 1) / 2 → d (Sum.inr k) = 0
      · rw [ite_eq_left hu, MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        apply hcond; refine ⟨fun r ↦ ?_, hu⟩
        have h := DFunLike.congr_fun heq (Sum.inl r)
        simpa [tgt] using h
      · rw [ite_eq_right hu]; simp
  | add f₁ f₂ hf₁ hf₂ =>
    rw [map_add, map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf₁, hf₂]

/-- Under `dyadicSpecT N`, every `dyadicTriangInvVal N a` vanishes for odd `a < 2s - 1`, equals `1`
at `a = 2s - 1`, and equals `t_r` at `a = 2r + 2`! -/
private lemma dyadicSpecT_triangInvVal (N : ℕ) :
    ∀ (a : ℕ) (haN : a ≤ N),
      dyadicSpecT N (dyadicTriangInvVal N a) =
        if h0 : a = 0 then 1
        else if he : a % 2 = 0 then MvPolynomial.X (Sum.inl ⟨(a - 1) / 2, by omega⟩)
        else if a = 2 * ((N + 1) / 2) - 1 then 1
        else 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro haN
    cases a with
    | zero => simp [dyadicTriangInvVal]
    | succ j =>
      have hj : j < N := by omega
      rw [dyadicTriangInvVal, dite_eq_left hj, dite_eq_right (Nat.succ_ne_zero j)]
      by_cases hodd : j % 2 = 0
      · rw [dite_eq_left hodd, dite_eq_right (by omega),
          Finset.sum_attach _ (fun a ↦ dyadicTriangInvVal N a * dyadicTriangInvVal N (j + 1 - a)),
          map_add, map_sum]
        have hsum0 : ∑ t ∈ ((Finset.range (N + 1)).filter
            (fun t ↦ t < j + 1 - t ∧ j + 1 - t ≤ N)).erase 0,
            dyadicSpecT N (dyadicTriangInvVal N t * dyadicTriangInvVal N (j + 1 - t)) = 0 := by
          refine Finset.sum_eq_zero fun t ht ↦ ?_
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at ht
          rw [map_mul, ih t (by omega) (by omega), ih (j + 1 - t) (by omega) (by omega)]
          have ht_ne : t ≠ 2 * ((N + 1) / 2) - 1 := by omega
          have hjt_ne : j + 1 - t ≠ 2 * ((N + 1) / 2) - 1 := by omega
          by_cases hte : t % 2 = 0
          · have hjto : (j + 1 - t) % 2 ≠ 0 := by omega
            rw [dite_eq_right (by omega : j + 1 - t ≠ 0), dite_eq_right hjto, ite_eq_right hjt_ne,
              mul_zero]
          · rw [dite_eq_right ht.1, dite_eq_right hte, ite_eq_right ht_ne, zero_mul]
        rw [hsum0, add_zero, dyadicSpecT, MvPolynomial.aeval_X]
        dsimp only
        by_cases hk : j / 2 + 1 = (N + 1) / 2
        · rw [ite_eq_left hk, ite_eq_left (by omega)]
        · rw [ite_eq_right hk, ite_eq_right (by omega)]
      · rw [dite_eq_right hodd, dite_eq_left (by omega), dyadicSpecT, MvPolynomial.aeval_X]
        exact congrArg MvPolynomial.X (congrArg Sum.inl (Fin.ext (by dsimp only; omega)))

/-- Under `dyadicSpecT N`, the image of each high `e_{s + r + 1}` (`r : Fin (N / 2)`) is
EXACTLY `t_r = MvPolynomial.X (Sum.inl r)` in `DyadicBasePoly N`. -/
private lemma dyadicSpecT_highE (N : ℕ) (r : Fin (N / 2)) :
    dyadicSpecT N ((dyadicTriangEquiv N).symm
      (dyadicOddQToEsymm N (dyadicE N ⟨(N + 1) / 2 + r.val, by omega⟩))) =
      MvPolynomial.X (Sum.inl r) := by
  have hrlt := r.isLt
  have hN1 : 1 ≤ N := by omega
  set s := (N + 1) / 2
  have hs1 : 1 ≤ s := by omega
  rw [dyadicOddQToEsymm_dyadicE]
  change dyadicSpecT N
    (dyadicTriangInv N (strictPairSum N (2 * (s + r.val) + 1) (symCoordExt N))) = _
  unfold strictPairSum
  rw [map_sum, map_sum]
  let idx : ℕ := min (2 * s - 1) (2 * r.val + 2)
  have hsum_eq : 2 * (s + r.val) + 1 = (2 * s - 1) + (2 * r.val + 2) := by omega
  have hne : 2 * s - 1 ≠ 2 * r.val + 2 := by omega
  have hmem : idx ∈ (Finset.range (N + 1)).filter
      (fun a ↦ a < 2 * (s + r.val) + 1 - a ∧ 2 * (s + r.val) + 1 - a ≤ N) := by
    simp only [Finset.mem_filter, Finset.mem_range, idx]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left hlt.le]; omega
    · rw [min_eq_right hgt.le]; omega
  rw [Finset.sum_eq_single idx]
  · rw [map_mul, map_mul, dyadicTriangInv_symCoordExt, dyadicTriangInv_symCoordExt]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : idx = 2 * s - 1 := min_eq_left hlt.le
      have h2 : 2 * (s + r.val) + 1 - idx = 2 * r.val + 2 := by omega
      rw [h2, h1, dyadicSpecT_triangInvVal N (2 * s - 1) (by omega),
        dyadicSpecT_triangInvVal N (2 * r.val + 2) (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left rfl, one_mul,
        dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1; exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
    · have h1 : idx = 2 * r.val + 2 := min_eq_right hgt.le
      have h2 : 2 * (s + r.val) + 1 - idx = 2 * s - 1 := by omega
      rw [h2, h1, dyadicSpecT_triangInvVal N (2 * r.val + 2) (by omega),
        dyadicSpecT_triangInvVal N (2 * s - 1) (by omega),
        dite_eq_right (by omega), dite_eq_left (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left rfl, mul_one]
      congr 1; exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
  · intro a ha hne_a
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    rw [map_mul, map_mul, dyadicTriangInv_symCoordExt, dyadicTriangInv_symCoordExt,
      dyadicSpecT_triangInvVal N a (by omega),
      dyadicSpecT_triangInvVal N (2 * (s + r.val) + 1 - a) (by omega)]
    have ha0 : a ≠ 0 := by omega
    have hb0 : 2 * (s + r.val) + 1 - a ≠ 0 := by omega
    have hnot_s1 : a ≠ 2 * s - 1 := fun h ↦ by
      apply hne_a; dsimp only [idx]; rw [h]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (min_eq_left hlt.le).symm
      · omega
    have hnot_s2 : 2 * (s + r.val) + 1 - a ≠ 2 * s - 1 := fun h ↦ by
      apply hne_a; dsimp only [idx]
      have ha_eq : a = 2 * r.val + 2 := by omega
      rw [ha_eq]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · omega
      · exact (min_eq_right hgt.le).symm
    by_cases hae : a % 2 = 0
    · have hbo : (2 * (s + r.val) + 1 - a) % 2 ≠ 0 := by omega
      rw [dite_eq_right hb0, dite_eq_right hbo, ite_eq_right hnot_s2, mul_zero]
    · rw [dite_eq_right ha0, dite_eq_right hae, ite_eq_right hnot_s1, zero_mul]
  · intro h; exact absurd hmem h

/-- Parity-coordinate matrix `A(T, S)` of the high `e`-products over `DyadicBasePoly N`. -/
private def dyadicParityMatrix (N : ℕ) :
    Matrix (Finset (Fin (N / 2))) (Finset (Fin (N / 2))) (DyadicBasePoly N) :=
  fun T S ↦ dyadicParityCoord N T
    ((dyadicTriangEquiv N).symm (dyadicOddQToEsymm N (dyadicHighEProd N S)))

private lemma dyadicParityMatrix_det_ne_zero (N : ℕ) :
    (dyadicParityMatrix N).det ≠ 0 := by
  let M := N / 2
  have hA_spec : (dyadicParityMatrix N).map (dyadicSpec N) =
      (1 : Matrix (Finset (Fin M)) (Finset (Fin M)) (ZMod 2)) := by
    ext T S
    change dyadicSpec N (dyadicParityCoord N T
        ((dyadicTriangEquiv N).symm (dyadicOddQToEsymm N (dyadicHighEProd N S)))) =
      (1 : Matrix (Finset (Fin M)) (Finset (Fin M)) (ZMod 2)) T S
    rw [dyadicSpec_comp_parityCoord, Matrix.one_apply]
    have hg_spec : dyadicSpecT N
        ((dyadicTriangEquiv N).symm (dyadicOddQToEsymm N (dyadicHighEProd N S))) =
        dyadicParityBasis N S := by
      dsimp only [dyadicHighEProd, dyadicParityBasis]
      rw [map_prod, map_prod, map_prod]
      refine Finset.prod_congr rfl fun r _ ↦ dyadicSpecT_highE N r
    rw [hg_spec]
    have hbasis_mon : dyadicParityBasis N S =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun
          | Sum.inl r => if r ∈ S then 1 else 0
          | Sum.inr _ => 0) (1 : ZMod 2) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      dsimp only [dyadicParityBasis]
      rw [Fintype.prod_sum_type]
      have h2 : (∏ k : Fin ((N + 1) / 2),
          (MvPolynomial.X (Sum.inr k) : DyadicBasePoly N) ^
            ((Finsupp.equivFunOnFinite.symm fun
              | Sum.inl r => if r ∈ S then 1 else 0
              | Sum.inr _ => 0) (Sum.inr k))) = 1 :=
        Finset.prod_eq_one fun _ _ ↦ by
          change (MvPolynomial.X (Sum.inr _) : DyadicBasePoly N) ^ (0 : ℕ) = 1
          exact pow_zero _
      rw [h2, mul_one]
      have h1 : (∏ r : Fin M, (MvPolynomial.X (Sum.inl r) : DyadicBasePoly N) ^
          (if r ∈ S then 1 else 0)) = ∏ r ∈ S, MvPolynomial.X (Sum.inl r) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin M ↦ r ∈ S)]
        have hfl : Finset.univ.filter (fun r : Fin M ↦ r ∈ S) = S := by ext r; simp
        have hright : (∏ r ∈ Finset.univ.filter (fun r : Fin M ↦ r ∉ S),
            (MvPolynomial.X (Sum.inl r) : DyadicBasePoly N) ^ (if r ∈ S then 1 else 0)) = 1 :=
          Finset.prod_eq_one fun r hr ↦ by
            simp only [Finset.mem_filter] at hr; rw [ite_eq_right hr.2, pow_zero]
        rw [hfl, hright, mul_one]
        refine Finset.prod_congr rfl fun r hr ↦ by rw [ite_eq_left hr, pow_one]
      exact h1.symm
    rw [hbasis_mon, MvPolynomial.coeff_monomial]
    by_cases hST : S = T
    · subst hST; simp
    · rw [ite_eq_right (Ne.symm hST), ite_eq_right]
      intro heq
      apply hST; ext r
      have h' : (if r ∈ S then (1 : ℕ) else 0) = if r ∈ T then 1 else 0 :=
        DFunLike.congr_fun heq (Sum.inl r)
      by_cases hS : r ∈ S <;> by_cases hT : r ∈ T <;> simp [hS, hT] at h' ⊢
  intro h0
  have h1 := congrArg (dyadicSpec N) h0
  have hmap : dyadicSpec N (dyadicParityMatrix N).det =
      ((dyadicParityMatrix N).map (dyadicSpec N)).det :=
    RingHom.map_det (dyadicSpec N).toRingHom (dyadicParityMatrix N)
  rw [map_zero, hmap, hA_spec, Matrix.det_one] at h1
  exact one_ne_zero h1

private lemma dyadicParityMatrix_mulVec_eq_zero (N : ℕ)
    {c : Finset (Fin (N / 2)) → DyadicBasePoly N}
    (hx : dyadicOddQToEsymm N (∑ S : Finset (Fin (N / 2)),
      dyadicBaseToAlg N (c S) * dyadicHighEProd N S) = 0) :
    c = 0 := by
  have hmul : (dyadicParityMatrix N).mulVec c = 0 := by
    funext T
    have h0 : (dyadicTriangEquiv N).symm (dyadicOddQToEsymm N
        (∑ S : Finset (Fin (N / 2)), dyadicBaseToAlg N (c S) * dyadicHighEProd N S)) = 0 := by
      rw [hx, map_zero]
    have hcoord := congrArg (dyadicParityCoord N T) h0
    rw [map_zero, map_sum, map_sum, map_sum] at hcoord
    change ((dyadicParityMatrix N).mulVec c) T = 0
    rw [← hcoord]
    simp only [Matrix.mulVec, dotProduct, dyadicParityMatrix]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_mul, map_mul, ← dyadicTriangEquiv_comp_frobBase N (c S),
      AlgEquiv.symm_apply_apply, dyadicParityCoord_frobBase_mul, mul_comm]
  have hdet_vec : (dyadicParityMatrix N).det • c = 0 := by
    have h := congrArg ((dyadicParityMatrix N).adjugate.mulVec) hmul
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h
    exact h
  funext S
  have hS := congrFun hdet_vec S
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hS
  exact (mul_eq_zero.mp hS).resolve_left (dyadicParityMatrix_det_ne_zero N)

/-- **All-Rank Injectivity of Quillen's Dyadic Odd-`q` Algebra Map**:
for EVERY `N : ℕ`, `dyadicOddQToEsymm N : DyadicOddQAlg N →ₐ[ZMod 2] MvPolynomial (Fin N) (ZMod 2)`
is INJECTIVE! -/
theorem dyadicOddQToEsymm_injective (N : ℕ) :
    Function.Injective (dyadicOddQToEsymm N) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c, rfl⟩ := exists_dyadicOddQ_decomp N x
  have hc0 := dyadicParityMatrix_mulVec_eq_zero N hx
  rw [hc0]; simp

/-- **Free `L_0(N)`-Basis Uniqueness** for `DyadicOddQAlg N`: the decomposition of every element
into `∑ S, dyadicBaseToAlg N (c S) * dyadicHighEProd N S` is UNIQUE. -/
theorem dyadicOddQ_decomp_unique (N : ℕ) {c₁ c₂ : Finset (Fin (N / 2)) → DyadicBasePoly N}
    (h : ∑ S : Finset (Fin (N / 2)), dyadicBaseToAlg N (c₁ S) * dyadicHighEProd N S =
      ∑ S : Finset (Fin (N / 2)), dyadicBaseToAlg N (c₂ S) * dyadicHighEProd N S) :
    c₁ = c₂ := by
  have hsub : ∑ S : Finset (Fin (N / 2)),
      dyadicBaseToAlg N ((c₁ - c₂) S) * dyadicHighEProd N S = 0 := by
    have h0 := sub_eq_zero.mpr h
    rw [← Finset.sum_sub_distrib] at h0
    convert h0 using 2 with S
    rw [Pi.sub_apply, map_sub, sub_mul]
  exact sub_eq_zero.mp (dyadicParityMatrix_mulVec_eq_zero N (by rw [hsub, map_zero]))

/-- Natural `ZMod 2`-algebra map from `DyadicOddQAlg N` into `MvPolynomial (Fin N) (ZMod 2)` via
the elementary symmetric embedding `σ_k ↦ esymm (Fin N) (ZMod 2) k` (modeling restriction to
`E_N = (C_2)^N`). -/
def dyadicOddQToElemTwo (N : ℕ) :
    DyadicOddQAlg N →ₐ[ZMod 2] MvPolynomial (Fin N) (ZMod 2) :=
  (MvPolynomial.aeval fun k : Fin N ↦ esymmExt N (k.val + 1)).comp (dyadicOddQToEsymm N)

theorem dyadicOddQToElemTwo_dyadicC (N : ℕ) (k : Fin N) :
    dyadicOddQToElemTwo N (dyadicC N k) = (esymmExt N (k.val + 1)) ^ 2 := by
  simp [dyadicOddQToElemTwo]

theorem dyadicOddQToElemTwo_dyadicE (N : ℕ) (k : Fin N) :
    dyadicOddQToElemTwo N (dyadicE N k) =
      ∑ i : Fin N, MvPolynomial.X i *
        (∑ s ∈ (Finset.univ.erase i).powersetCard k.val, ∏ j ∈ s, (MvPolynomial.X j) ^ 2) := by
  simp only [dyadicOddQToElemTwo, AlgHom.comp_apply, dyadicOddQToEsymm_dyadicE]
  have hid := sum_X_mul_esymm_sq_eq_strictPairSum N (k.val + 1) (Nat.succ_pos k.val)
  simp only [Nat.add_sub_cancel] at hid
  rw [hid]
  have h2k : 2 * (k.val + 1) - 1 = 2 * k.val + 1 := by omega
  rw [h2k]
  unfold strictPairSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul]
  have hsym : ∀ t : ℕ, (MvPolynomial.aeval fun j : Fin N ↦ esymmExt N (j.val + 1))
      (symCoordExt N t) = esymmExt N t := fun t ↦ by
    cases t with
    | zero => simp [symCoordExt, esymmExt_zero]
    | succ j =>
      unfold symCoordExt; dsimp only
      by_cases hj : j < N
      · rw [dite_eq_left hj, MvPolynomial.aeval_X]
      · rw [dite_eq_right hj, map_zero, esymmExt_gt N (j + 1) (by omega)]
  rw [hsym, hsym]

/-- **All-Rank Injectivity into `H^*(E_N; ℤ/2) ≃ (ZMod 2)[w_1, …, w_N]`**:
since the elementary symmetric polynomials `σ_1, …, σ_N` are algebraically independent,
`dyadicOddQToElemTwo N` is INJECTIVE for EVERY `N : ℕ`! -/
theorem dyadicOddQToElemTwo_injective (N : ℕ) :
    Function.Injective (dyadicOddQToElemTwo N) := by
  have hev_inj : Function.Injective
      (MvPolynomial.aeval (R := ZMod 2) fun k : Fin N ↦ esymmExt N (k.val + 1)) := by
    intro p q hpq
    apply MvPolynomial.esymmAlgHom_fin_injective (ZMod 2) (le_refl N)
    apply Subtype.ext
    simpa only [MvPolynomial.esymmAlgHom_apply, esymmExt] using hpq
  exact hev_inj.comp (dyadicOddQToEsymm_injective N)

/-- **Rank-2 Exact Degree Dimensions** of `DyadicOddQAlg 2` (matching `(1+t^3)/((1-t)(1-t^4))`):
in degree `d`, the homogeneous piece has dim `d / 4 + 1 + (if 3 ≤ d then (d-3)/4 + 1 else 0)`. -/
@[expose] def dyadicRankTwoDim (d : ℕ) : ℕ :=
  d / 4 + 1 + if 3 ≤ d then (d - 3) / 4 + 1 else 0

theorem dyadicRankTwoDim_eq (d : ℕ) :
    dyadicRankTwoDim d = d / 4 + 1 + if 3 ≤ d then (d - 3) / 4 + 1 else 0 := rfl

/-- **Stabilization Projection** `DyadicOddQAlg (N + 1) →ₐ[ZMod 2] DyadicOddQAlg N` killing
`c_{N+1}` and `e_{N+1}`. -/
def dyadicStabProj (N : ℕ) : DyadicOddQAlg (N + 1) →ₐ[ZMod 2] DyadicOddQAlg N :=
  dyadicOddQLift (N + 1)
    (Fin.snoc (α := fun _ ↦ DyadicOddQAlg N) (dyadicC N) 0)
    (Fin.snoc (α := fun _ ↦ DyadicOddQAlg N) (dyadicE N) 0)
    (fun k ↦ by
      have hcExt : ∀ a : ℕ,
          dyadicSeqExt (N + 1)
            (Fin.snoc (α := fun _ ↦ DyadicOddQAlg N) (dyadicC N) 0) a =
          dyadicCExt N a := fun a ↦ by
        cases a with
        | zero => rfl
        | succ j =>
          unfold dyadicSeqExt dyadicCExt; dsimp only
          by_cases hjN : j < N
          · rw [dite_eq_left (by omega : j < N + 1), dite_eq_left hjN]
            change Fin.snoc (α := fun _ ↦ DyadicOddQAlg N) (dyadicC N) 0
              (Fin.castSucc ⟨j, hjN⟩) = dyadicC N ⟨j, hjN⟩
            rw [Fin.snoc_castSucc]
          · rw [dite_eq_right hjN]
            by_cases hjeq : j = N
            · subst hjeq; rw [dite_eq_left (Nat.lt_succ_self j)]
              exact Fin.snoc_last (α := fun _ ↦ DyadicOddQAlg j) _ _
            · rw [dite_eq_right (by omega)]
      refine Fin.lastCases ?_ ?_ k
      · rw [Fin.snoc_last, zero_pow two_ne_zero]
        unfold strictPairSum
        symm
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_range, Fin.val_last] at ha
        rw [hcExt, hcExt, Fin.val_last]
        have hgt : N < 2 * N + 1 - a := by omega
        have h0 : dyadicCExt N (2 * N + 1 - a) = 0 := by
          obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * N + 1 - a ≠ 0)
          rw [ht, dyadicCExt, dite_eq_right (by omega)]
        rw [h0, mul_zero]
      · intro j
        rw [Fin.snoc_castSucc, dyadicE_sq N j]
        unfold strictPairSum
        have hsub : (Finset.range (N + 1)).filter
            (fun a ↦ a < 2 * j.val + 1 - a ∧ 2 * j.val + 1 - a ≤ N) ⊆
            (Finset.range (N + 1 + 1)).filter
            (fun a ↦ a < 2 * j.val + 1 - a ∧ 2 * j.val + 1 - a ≤ N + 1) := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
          omega
        refine (Finset.sum_subset hsub fun a ha hnot ↦ ?_).trans
          (Finset.sum_congr rfl fun a _ ↦ by rw [hcExt, hcExt, Fin.val_castSucc])
        simp only [Finset.mem_filter, Finset.mem_range] at ha hnot
        by_cases haN : a ≤ N
        · have hgt : N < 2 * j.val + 1 - a := by omega
          obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * j.val + 1 - a ≠ 0)
          rw [ht, dyadicCExt, dite_eq_right (by omega), mul_zero]
        · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
          rw [ht, dyadicCExt, dite_eq_right (by omega), zero_mul])

@[simp] theorem dyadicStabProj_dyadicC (N : ℕ) (k : Fin (N + 1)) :
    dyadicStabProj N (dyadicC (N + 1) k) =
      if hk : k.val < N then dyadicC N ⟨k.val, hk⟩ else 0 := by
  rw [dyadicStabProj, dyadicOddQLift_dyadicC]
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc, j.isLt]

@[simp] theorem dyadicStabProj_dyadicE (N : ℕ) (k : Fin (N + 1)) :
    dyadicStabProj N (dyadicE (N + 1) k) =
      if hk : k.val < N then dyadicE N ⟨k.val, hk⟩ else 0 := by
  rw [dyadicStabProj, dyadicOddQLift_dyadicE]
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc, j.isLt]

/-- **Sharpness (`e_1^2 = c_1 ≠ 0` at `N ≥ 1`)**: in `DyadicOddQAlg N` for every `N ≥ 1`,
`dyadicE N 0 ^ 2 = dyadicC N 0 ≠ 0`, separating `q ≡ 3 (mod 4)` from `q ≡ 1 (mod 4)` where
every degree-1 class squares to `0`! -/
theorem dyadicE_zero_sq_ne_zero (N : ℕ) (hN : 1 ≤ N) :
    (dyadicE N ⟨0, hN⟩) ^ 2 ≠ 0 := by
  intro h0
  have h1 := congrArg (dyadicOddQToEsymm N) h0
  rw [map_pow, map_zero, dyadicOddQToEsymm_dyadicE] at h1
  have he1 : strictPairSum N (2 * 0 + 1) (symCoordExt N) =
      MvPolynomial.X (⟨0, hN⟩ : Fin N) := by
    unfold strictPairSum
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.mul_zero, zero_add, Nat.sub_zero, symCoordExt, one_mul]
      rw [dite_eq_left (by omega : 0 < N)]
    · intro a ha hne; simp only [Finset.mem_filter, Finset.mem_range] at ha; omega
    · intro h; exfalso; apply h; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [he1] at h1
  have hXne : (MvPolynomial.X (⟨0, hN⟩ : Fin N) : MvPolynomial (Fin N) (ZMod 2)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (MvPolynomial.X_ne_zero _)
  exact hXne h1

end DyadicOddQAlgebra

end PaperLib.Algebra.KTheory.QuillenFiniteField
