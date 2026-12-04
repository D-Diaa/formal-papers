/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.Hyperkahler.Invariants

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial Hyper-Kähler Riemann--Roch Polynomials and Open Conjectures

Explicit binomial Huybrechts--Riemann--Roch polynomials of known deformation types of compact
hyper-Kähler manifolds ($\mathrm{K3}^{[n]}$ / $\mathrm{OG10}$ and $\mathrm{Kum}_n$), integer-valued
rising binomial polynomials, negative-integer root factorizations, and canonical formulations of
open hyper-Kähler numerical conjectures:
(1) rising integer factorial divisibility and `risingBinomPoly`;
(2) `k3nHRRPoly` and `kumHRRPoly`, their degrees, constant/leading coefficients, even-integer
integrality, negative even integer root factorizations (`HasNegativeIntRoots`), and explicit cubic
expansion for $n = 3$;
(3) canonical `Prop` formulations of `DHMVConjecture`, `SmallIsotropicIntersectionConjecture`, and
`JiangNegativeIntRootsConjecture`.

## Main declarations
- §1: `factorial_dvd_prod_range_add_int`, `risingBinomPoly`, `risingBinomPoly_natDegree_le`,
  `risingBinomPoly_coeff_top`, `risingBinomPoly_coeff_sub_one`, `risingBinomPoly_eval_int`.
- §2: `k3nHRRPoly`, `kumHRRPoly`, `k3nHRRPoly_eval_zero`, `k3nHRRPoly_coeff_self`,
  `k3nHRRPoly_natDegree`, `k3nHRRPoly_eval_two_mul_int`, `k3nHRRPoly_three`, `HasNegativeIntRoots`,
  `hasNegativeIntRoots_k3nHRRPoly`, `hasNegativeIntRoots_kumHRRPoly`,
  `not_hasNegativeIntRoots_X_add_one`.
- §3: `DHMVConjecture`, `SmallIsotropicIntersectionConjecture`, `JiangNegativeIntRootsConjecture`.
-/

public section
noncomputable section

open Module Polynomial TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold TensorProduct

namespace ComplexManifold

/-! ### 1. Rising binomial polynomials and integer-value divisibility -/

section RisingBinom

private theorem prod_range_add_nat_eq_choose_mul_factorial (n a : ℕ) (ha : 1 ≤ a) :
    (∏ j ∈ Finset.range n, (a + j)) = (a + n - 1).choose n * n.factorial := by
  have h1 : (∏ j ∈ Finset.range n, (a + j)) * (a - 1).factorial = (a + n - 1).factorial := by
    induction n with
    | zero =>
      rw [Finset.prod_range_zero, one_mul, Nat.add_zero]
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_right_comm, ih,
        show a + (n + 1) - 1 = (a + n - 1) + 1 by omega, Nat.factorial_succ, mul_comm]
      congr 1
      omega
  have hch := Nat.choose_mul_factorial_mul_factorial (show n ≤ a + n - 1 by omega)
  rw [show a + n - 1 - n = a - 1 by omega] at hch
  have hfac_pos : 0 < (a - 1).factorial := Nat.factorial_pos _
  exact Nat.eq_of_mul_eq_mul_right hfac_pos (h1.trans hch.symm)

/-- The product of any `n` consecutive integers is divisible by `n!`. -/
theorem factorial_dvd_prod_range_add_int (n : ℕ) (m : ℤ) :
    (n.factorial : ℤ) ∣ ∏ j ∈ Finset.range n, (m + (j : ℤ)) := by
  by_cases hm1 : 1 ≤ m
  · lift m to ℕ using (by omega)
    have hpos : 1 ≤ m := by omega
    have hnat := prod_range_add_nat_eq_choose_mul_factorial n m hpos
    refine ⟨(m + n - 1).choose n, ?_⟩
    have hcast : (∏ j ∈ Finset.range n, ((m : ℤ) + (j : ℤ))) =
        ((∏ j ∈ Finset.range n, (m + j) : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast, hnat, Nat.cast_mul, mul_comm]
  · by_cases hmn : 0 ≤ m + (n : ℤ) - 1
    · have hj_mem : (-m).toNat ∈ Finset.range n := by
        rw [Finset.mem_range]; omega
      have hzero : ∏ j ∈ Finset.range n, (m + (j : ℤ)) = 0 :=
        Finset.prod_eq_zero hj_mem (by omega)
      rw [hzero]
      exact dvd_zero _
    · let a : ℕ := (-(m + (n : ℤ) - 1)).toNat
      have ha1 : 1 ≤ a := by omega
      have hrefl : (∏ j ∈ Finset.range n, (m + (j : ℤ))) =
          (-1 : ℤ) ^ n * ∏ i ∈ Finset.range n, ((a : ℤ) + (i : ℤ)) := by
        conv_lhs => rw [← Finset.prod_range_reflect]
        have hcongr : ∀ i ∈ Finset.range n,
            m + ((n - 1 - i : ℕ) : ℤ) = (-1 : ℤ) * ((a : ℤ) + (i : ℤ)) := by
          intro i hi
          rw [Finset.mem_range] at hi
          have haZ : (a : ℤ) = -(m + (n : ℤ) - 1) := Int.toNat_of_nonneg (by omega)
          omega
        rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_range]
      rw [hrefl]
      have hnat := prod_range_add_nat_eq_choose_mul_factorial n a ha1
      refine ⟨(-1 : ℤ) ^ n * ((a + n - 1).choose n : ℤ), ?_⟩
      have hcast : (∏ i ∈ Finset.range n, ((a : ℤ) + (i : ℤ))) =
          ((∏ i ∈ Finset.range n, (a + i) : ℕ) : ℤ) := by
        push_cast; rfl
      rw [hcast, hnat, Nat.cast_mul]
      ring

/-- The rational rising binomial polynomial $\binom{T + n - 1}{n} = \frac{1}{n!} \prod_{j=0}^{n-1}
(T + j) \in \mathbb{Q}[T]$. -/
def risingBinomPoly (n : ℕ) : ℚ[X] :=
  Polynomial.C ((n.factorial : ℚ)⁻¹) *
    ∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (j : ℚ))

/-- Definitional formula for `risingBinomPoly`. -/
theorem risingBinomPoly_def (n : ℕ) :
    risingBinomPoly n =
      Polynomial.C ((n.factorial : ℚ)⁻¹) *
        ∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (j : ℚ)) := (rfl)

private theorem monic_prod_X_add_C_range (n : ℕ) :
    (∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (j : ℚ))).Monic :=
  monic_prod_of_monic _ _ fun j _ ↦ monic_X_add_C (j : ℚ)

private theorem natDegree_prod_X_add_C_range (n : ℕ) :
    (∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (j : ℚ))).natDegree = n := by
  rw [natDegree_prod_of_monic (Finset.range n) (fun j : ℕ ↦ Polynomial.X + Polynomial.C (j : ℚ))
    (fun j _ ↦ monic_X_add_C (j : ℚ)),
    Finset.sum_congr rfl (fun (j : ℕ) _ ↦ natDegree_X_add_C (j : ℚ)), Finset.sum_const,
    Finset.card_range, smul_eq_mul, mul_one]

/-- `risingBinomPoly n` has degree at most `n`. -/
theorem risingBinomPoly_natDegree_le (n : ℕ) : (risingBinomPoly n).natDegree ≤ n := by
  rw [risingBinomPoly_def]
  exact (natDegree_C_mul_le _ _).trans (natDegree_prod_X_add_C_range n).le

/-- Leading coefficient `(risingBinomPoly n).coeff n = (n!)⁻¹`. -/
theorem risingBinomPoly_coeff_top (n : ℕ) :
    (risingBinomPoly n).coeff n = (n.factorial : ℚ)⁻¹ := by
  rw [risingBinomPoly_def, coeff_C_mul]
  have hmon := monic_prod_X_add_C_range n
  have hdeg := natDegree_prod_X_add_C_range n
  have h1 : (∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (j : ℚ))).coeff n = 1 := by
    have hc := hmon.coeff_natDegree
    rwa [hdeg] at hc
  rw [h1, mul_one]

private theorem coeff_sub_one_prod_X_add_C_range :
    ∀ n : ℕ, 1 ≤ n →
      (∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (j : ℚ))).coeff (n - 1) =
        ((n : ℚ) * ((n : ℚ) - 1)) / 2
  | 0, hn => absurd hn (by decide)
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := coeff_sub_one_prod_X_add_C_range (n + 1) (by omega)
    rw [show n + 1 - 1 = n by omega] at ih
    rw [show n + 2 - 1 = n + 1 by omega, Finset.prod_range_succ, mul_add, coeff_add, coeff_mul_X,
      ih]
    have hmon := monic_prod_X_add_C_range (n + 1)
    have hdeg := natDegree_prod_X_add_C_range (n + 1)
    have htop : (∏ j ∈ Finset.range (n + 1), (Polynomial.X + Polynomial.C (j : ℚ))).coeff
        (n + 1) = 1 := by
      have hc := hmon.coeff_natDegree
      rwa [hdeg] at hc
    rw [mul_comm _ (Polynomial.C ((n + 1 : ℕ) : ℚ)), coeff_C_mul, htop, mul_one]
    push_cast
    ring

/-- Sub-leading coefficient of `risingBinomPoly n` for `1 ≤ n`:
`(risingBinomPoly n).coeff (n - 1) = (n - 1) / (2 * (n - 1)!)`. -/
theorem risingBinomPoly_coeff_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (risingBinomPoly n).coeff (n - 1) =
      ((n : ℚ) - 1) / (2 * ((n - 1).factorial : ℚ)) := by
  rw [risingBinomPoly_def, coeff_C_mul, coeff_sub_one_prod_X_add_C_range n hn]
  have hfac : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.factorial_succ]
    simp [mul_comm]
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hkm : ((n - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac]
  field_simp

/-- `risingBinomPoly n` takes integer values at every integer `t : ℤ`. -/
theorem risingBinomPoly_eval_int (n : ℕ) (t : ℤ) :
    ∃ z : ℤ, (risingBinomPoly n).eval (t : ℚ) = (z : ℚ) := by
  obtain ⟨z, hz⟩ := factorial_dvd_prod_range_add_int n t
  refine ⟨z, ?_⟩
  rw [risingBinomPoly_def, eval_mul, eval_C, eval_prod]
  have hprod : (∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (j : ℚ)).eval (t : ℚ)) =
      ((∏ j ∈ Finset.range n, (t + (j : ℤ)) : ℤ) : ℚ) := by
    push_cast
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp
  rw [hprod, hz, Int.cast_mul, Int.cast_natCast]
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

end RisingBinom

/-! ### 2. Binomial HRR polynomials of K3^[n]/OG10 and Kum_n types -/

section BinomialHRR

/-- The Huybrechts--Riemann--Roch polynomial $\binom{\frac{1}{2}T + 1 + n}{n} \in \mathbb{Q}[T]$
of hyper-Kähler manifolds of $\mathrm{K3}^{[n]}$ or $\mathrm{OG10}$ deformation type. -/
def k3nHRRPoly (n : ℕ) : ℚ[X] :=
  Polynomial.C ((n.factorial : ℚ)⁻¹) *
    ∏ j ∈ Finset.range n,
      (Polynomial.C (1 / 2 : ℚ) * Polynomial.X + Polynomial.C ((j : ℚ) + 2))

/-- Definitional formula for `k3nHRRPoly`. -/
theorem k3nHRRPoly_def (n : ℕ) :
    k3nHRRPoly n =
      Polynomial.C ((n.factorial : ℚ)⁻¹) *
        ∏ j ∈ Finset.range n,
          (Polynomial.C (1 / 2 : ℚ) * Polynomial.X + Polynomial.C ((j : ℚ) + 2)) := (rfl)

/-- Composition bridge `k3nHRRPoly n = (risingBinomPoly n).comp ((1 / 2) X + 2)`. -/
theorem k3nHRRPoly_eq_risingBinomPoly_comp (n : ℕ) :
    k3nHRRPoly n =
      (risingBinomPoly n).comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X + 2) := by
  rw [k3nHRRPoly_def, risingBinomPoly_def, mul_comp, C_comp, prod_comp]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [add_comp, X_comp, C_comp, ← C_ofNat (R := ℚ) 2, add_assoc, ← C_add]
  ring_nf

/-- The Huybrechts--Riemann--Roch polynomial $(n + 1)\binom{\frac{1}{2}T + n}{n} \in
\mathbb{Q}[T]$ of generalized Kummer manifolds $\mathrm{Kum}_n$. -/
def kumHRRPoly (n : ℕ) : ℚ[X] :=
  Polynomial.C (((n : ℚ) + 1) / (n.factorial : ℚ)) *
    ∏ j ∈ Finset.range n,
      (Polynomial.C (1 / 2 : ℚ) * Polynomial.X + Polynomial.C ((j : ℚ) + 1))

/-- Definitional formula for `kumHRRPoly`. -/
theorem kumHRRPoly_def (n : ℕ) :
    kumHRRPoly n =
      Polynomial.C (((n : ℚ) + 1) / (n.factorial : ℚ)) *
        ∏ j ∈ Finset.range n,
          (Polynomial.C (1 / 2 : ℚ) * Polynomial.X + Polynomial.C ((j : ℚ) + 1)) := (rfl)

/-- Constant evaluation `(k3nHRRPoly n).eval 0 = n + 1`. -/
@[simp]
theorem k3nHRRPoly_eval_zero (n : ℕ) : (k3nHRRPoly n).eval 0 = (n : ℚ) + 1 := by
  rw [k3nHRRPoly_def, eval_mul, eval_C, eval_prod]
  have hprod : (∏ j ∈ Finset.range n,
      (Polynomial.C (1 / 2 : ℚ) * Polynomial.X + Polynomial.C ((j : ℚ) + 2)).eval 0) =
      ((n + 1).factorial : ℚ) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]
      simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add]
      push_cast
      ring
  rw [hprod, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- Constant evaluation `(kumHRRPoly n).eval 0 = n + 1`. -/
@[simp]
theorem kumHRRPoly_eval_zero (n : ℕ) : (kumHRRPoly n).eval 0 = (n : ℚ) + 1 := by
  rw [kumHRRPoly_def, eval_mul, eval_C, eval_prod]
  have hprod : (∏ j ∈ Finset.range n,
      (Polynomial.C (1 / 2 : ℚ) * Polynomial.X + Polynomial.C ((j : ℚ) + 1)).eval 0) =
      (n.factorial : ℚ) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      ring
  rw [hprod]
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private theorem factor_half_X_add (c : ℚ) :
    Polynomial.C (1 / 2 : ℚ) * Polynomial.X + Polynomial.C c =
      Polynomial.C (1 / 2 : ℚ) * (Polynomial.X - Polynomial.C (-2 * c)) := by
  apply Polynomial.funext
  intro t
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
  ring

/-- Factorization of `k3nHRRPoly n` over its negative even integer roots `-2 * (j + 2)`. -/
theorem k3nHRRPoly_eq_C_mul_prod_roots (n : ℕ) :
    k3nHRRPoly n =
      Polynomial.C (1 / ((n.factorial : ℚ) * (2 : ℚ) ^ n)) *
        ∏ j ∈ Finset.range n,
          (Polynomial.X - Polynomial.C ((-2 * ((j : ℤ) + 2) : ℤ) : ℚ)) := by
  rw [k3nHRRPoly_def]
  have hcongr : (∏ j ∈ Finset.range n,
      (Polynomial.C (1 / 2 : ℚ) * Polynomial.X + Polynomial.C ((j : ℚ) + 2))) =
      Polynomial.C ((1 / 2 : ℚ) ^ n) *
        ∏ j ∈ Finset.range n,
          (Polynomial.X - Polynomial.C ((-2 * ((j : ℤ) + 2) : ℤ) : ℚ)) := by
    have hstep : ∀ j ∈ Finset.range n,
        Polynomial.C (1 / 2 : ℚ) * Polynomial.X + Polynomial.C ((j : ℚ) + 2) =
          Polynomial.C (1 / 2 : ℚ) *
            (Polynomial.X - Polynomial.C ((-2 * ((j : ℤ) + 2) : ℤ) : ℚ)) := by
      intro j _
      rw [factor_half_X_add]
      congr 3
      push_cast
      ring
    rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, ← C_pow]
  rw [hcongr, ← mul_assoc, ← C_mul]
  congr 2
  rw [one_div_pow]
  field_simp

/-- Factorization of `kumHRRPoly n` over its negative even integer roots `-2 * (j + 1)`. -/
theorem kumHRRPoly_eq_C_mul_prod_roots (n : ℕ) :
    kumHRRPoly n =
      Polynomial.C (((n : ℚ) + 1) / ((n.factorial : ℚ) * (2 : ℚ) ^ n)) *
        ∏ j ∈ Finset.range n,
          (Polynomial.X - Polynomial.C ((-2 * ((j : ℤ) + 1) : ℤ) : ℚ)) := by
  rw [kumHRRPoly_def]
  have hcongr : (∏ j ∈ Finset.range n,
      (Polynomial.C (1 / 2 : ℚ) * Polynomial.X + Polynomial.C ((j : ℚ) + 1))) =
      Polynomial.C ((1 / 2 : ℚ) ^ n) *
        ∏ j ∈ Finset.range n,
          (Polynomial.X - Polynomial.C ((-2 * ((j : ℤ) + 1) : ℤ) : ℚ)) := by
    have hstep : ∀ j ∈ Finset.range n,
        Polynomial.C (1 / 2 : ℚ) * Polynomial.X + Polynomial.C ((j : ℚ) + 1) =
          Polynomial.C (1 / 2 : ℚ) *
            (Polynomial.X - Polynomial.C ((-2 * ((j : ℤ) + 1) : ℤ) : ℚ)) := by
      intro j _
      rw [factor_half_X_add]
      congr 3
      push_cast
      ring
    rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, ← C_pow]
  rw [hcongr, ← mul_assoc, ← C_mul]
  congr 2
  rw [one_div_pow]
  field_simp

/-- Exact `natDegree` of `k3nHRRPoly n` is `n`. -/
@[simp]
theorem k3nHRRPoly_natDegree (n : ℕ) : (k3nHRRPoly n).natDegree = n := by
  rw [k3nHRRPoly_eq_C_mul_prod_roots]
  have hc : (1 / ((n.factorial : ℚ) * (2 : ℚ) ^ n)) ≠ 0 := by positivity
  rw [natDegree_C_mul hc, natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C _),
    Finset.sum_congr rfl fun j _ ↦ natDegree_X_sub_C _, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one]

/-- Exact `natDegree` of `kumHRRPoly n` is `n`. -/
@[simp]
theorem kumHRRPoly_natDegree (n : ℕ) : (kumHRRPoly n).natDegree = n := by
  rw [kumHRRPoly_eq_C_mul_prod_roots]
  have hc : (((n : ℚ) + 1) / ((n.factorial : ℚ) * (2 : ℚ) ^ n)) ≠ 0 := by positivity
  rw [natDegree_C_mul hc, natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C _),
    Finset.sum_congr rfl fun j _ ↦ natDegree_X_sub_C _, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one]

/-- Leading degree-`n` coefficient of `k3nHRRPoly n`:
`(k3nHRRPoly n).coeff n = 1 / (n! * 2 ^ n)`. -/
theorem k3nHRRPoly_coeff_self (n : ℕ) :
    (k3nHRRPoly n).coeff n = 1 / ((n.factorial : ℚ) * (2 : ℚ) ^ n) := by
  rw [k3nHRRPoly_eq_C_mul_prod_roots, coeff_C_mul]
  have hmon : (∏ j ∈ Finset.range n,
      (Polynomial.X - Polynomial.C ((-2 * ((j : ℤ) + 2) : ℤ) : ℚ))).Monic :=
    monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _
  have hdeg : (∏ j ∈ Finset.range n,
      (Polynomial.X - Polynomial.C ((-2 * ((j : ℤ) + 2) : ℤ) : ℚ))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C _),
      Finset.sum_congr rfl fun j _ ↦ natDegree_X_sub_C _, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one]
  have h1 : (∏ j ∈ Finset.range n,
      (Polynomial.X - Polynomial.C ((-2 * ((j : ℤ) + 2) : ℤ) : ℚ))).coeff n = 1 := by
    have hc := hmon.coeff_natDegree
    rwa [hdeg] at hc
  rw [h1, mul_one]

/-- For `1 ≤ n`, `(k3nHRRPoly n).coeff n = (2n - 1)!! / (2n)!`. -/
theorem k3nHRRPoly_coeff_self_eq_doubleFactorial {n : ℕ} (hn : 1 ≤ n) :
    (k3nHRRPoly n).coeff n =
      ((2 * n - 1).doubleFactorial : ℚ) / ((2 * n).factorial : ℚ) := by
  rw [k3nHRRPoly_coeff_self, doubleFactorial_two_mul_sub_one_eq n hn]
  have hfac2 : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2p : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp

/-- `k3nHRRPoly n` takes integer values on all even integers `2 * k`. -/
theorem k3nHRRPoly_eval_two_mul_int (n : ℕ) (k : ℤ) :
    ∃ z : ℤ, (k3nHRRPoly n).eval ((2 * k : ℤ) : ℚ) = (z : ℚ) := by
  rw [k3nHRRPoly_eq_risingBinomPoly_comp, eval_comp]
  have harg : (Polynomial.C (1 / 2 : ℚ) * Polynomial.X + 2).eval ((2 * k : ℤ) : ℚ) =
      ((k + 2 : ℤ) : ℚ) := by
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_ofNat]
    push_cast
    ring
  rw [harg]
  exact risingBinomPoly_eval_int n (k + 2)

/-- Explicit cubic expansion of `k3nHRRPoly 3`:
$\binom{T/2 + 4}{3} = \frac{1}{48}T^3 + \frac{3}{8}T^2 + \frac{13}{6}T + 4$. -/
theorem k3nHRRPoly_three :
    k3nHRRPoly 3 =
      Polynomial.C (1 / 48 : ℚ) * Polynomial.X ^ 3 +
        Polynomial.C (3 / 8 : ℚ) * Polynomial.X ^ 2 +
        Polynomial.C (13 / 6 : ℚ) * Polynomial.X + 4 := by
  rw [k3nHRRPoly_def, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  apply Polynomial.funext
  intro t
  simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat,
    eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_ofNat]
  ring

/-- Predicate asserting that a rational polynomial `P` splits completely into linear factors
over negative integer roots (with nonzero leading coefficient). -/
def HasNegativeIntRoots (P : ℚ[X]) : Prop :=
  P ≠ 0 ∧ ∃ r : Multiset ℤ, (∀ z ∈ r, z < 0) ∧
    P = Polynomial.C P.leadingCoeff *
      (r.map fun z : ℤ ↦ Polynomial.X - Polynomial.C (z : ℚ)).prod

/-- Definitional formula for `HasNegativeIntRoots`. -/
theorem hasNegativeIntRoots_def (P : ℚ[X]) :
    HasNegativeIntRoots P =
      (P ≠ 0 ∧ ∃ r : Multiset ℤ, (∀ z ∈ r, z < 0) ∧
        P = Polynomial.C P.leadingCoeff *
          (r.map fun z : ℤ ↦ Polynomial.X - Polynomial.C (z : ℚ)).prod) := (rfl)

/-- Unfolding characterization of `HasNegativeIntRoots`. -/
@[simp, grind =]
theorem hasNegativeIntRoots_iff {P : ℚ[X]} :
    HasNegativeIntRoots P ↔
      P ≠ 0 ∧ ∃ r : Multiset ℤ, (∀ z ∈ r, z < 0) ∧
        P = Polynomial.C P.leadingCoeff *
          (r.map fun z : ℤ ↦ Polynomial.X - Polynomial.C (z : ℚ)).prod := Iff.rfl

/-- Every `k3nHRRPoly n` splits into linear factors over negative even integers. -/
theorem hasNegativeIntRoots_k3nHRRPoly (n : ℕ) : HasNegativeIntRoots (k3nHRRPoly n) := by
  have hfac := k3nHRRPoly_eq_C_mul_prod_roots n
  have hlc : (k3nHRRPoly n).leadingCoeff = 1 / ((n.factorial : ℚ) * (2 : ℚ) ^ n) := by
    rw [leadingCoeff, k3nHRRPoly_natDegree, k3nHRRPoly_coeff_self]
  have hne : k3nHRRPoly n ≠ 0 := by
    rw [← leadingCoeff_ne_zero, hlc]; positivity
  refine ⟨hne, (Finset.range n).val.map (fun j : ℕ ↦ -2 * ((j : ℤ) + 2)), ?_, ?_⟩
  · intro z hz
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hz
    omega
  · rw [hlc, Multiset.map_map, Function.comp_def]
    exact hfac

/-- Every `kumHRRPoly n` splits into linear factors over negative even integers. -/
theorem hasNegativeIntRoots_kumHRRPoly (n : ℕ) : HasNegativeIntRoots (kumHRRPoly n) := by
  have hfac := kumHRRPoly_eq_C_mul_prod_roots n
  have hlc : (kumHRRPoly n).leadingCoeff =
      ((n : ℚ) + 1) / ((n.factorial : ℚ) * (2 : ℚ) ^ n) := by
    rw [leadingCoeff, kumHRRPoly_natDegree, kumHRRPoly_eq_C_mul_prod_roots, coeff_C_mul]
    have hmon : (∏ j ∈ Finset.range n,
        (Polynomial.X - Polynomial.C ((-2 * ((j : ℤ) + 1) : ℤ) : ℚ))).Monic :=
      monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _
    have hdeg : (∏ j ∈ Finset.range n,
        (Polynomial.X - Polynomial.C ((-2 * ((j : ℤ) + 1) : ℤ) : ℚ))).natDegree = n := by
      rw [natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C _),
        Finset.sum_congr rfl fun j _ ↦ natDegree_X_sub_C _, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one]
    have h1 : (∏ j ∈ Finset.range n,
        (Polynomial.X - Polynomial.C ((-2 * ((j : ℤ) + 1) : ℤ) : ℚ))).coeff n = 1 := by
      have hc := hmon.coeff_natDegree
      rwa [hdeg] at hc
    rw [h1, mul_one]
  have hne : kumHRRPoly n ≠ 0 := by
    rw [← leadingCoeff_ne_zero, hlc]; positivity
  refine ⟨hne, (Finset.range n).val.map (fun j : ℕ ↦ -2 * ((j : ℤ) + 1)), ?_, ?_⟩
  · intro z hz
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hz
    omega
  · rw [hlc, Multiset.map_map, Function.comp_def]
    exact hfac

/-- Sharpness witness: `X - 1` does not have negative integer roots. -/
theorem not_hasNegativeIntRoots_X_sub_one :
    ¬ HasNegativeIntRoots (Polynomial.X - 1 : ℚ[X]) := by
  rintro ⟨-, r, hrneg, heq⟩
  have hev := congrArg (·.eval (1 : ℚ)) heq
  simp only [eval_sub, eval_X, eval_one, sub_self, eval_mul, eval_C, eval_multiset_prod,
    Multiset.map_map, Function.comp_def] at hev
  have hlc : (Polynomial.X - 1 : ℚ[X]).leadingCoeff = 1 :=
    (monic_X_sub_C (1 : ℚ)).leadingCoeff
  rw [hlc, one_mul] at hev
  have hy := Multiset.prod_eq_zero_iff.mp hev.symm
  obtain ⟨z, hzr, hyz⟩ := Multiset.mem_map.mp hy
  have hz1 : (z : ℚ) = 1 := by linarith
  have hz_eq : z = 1 := by exact_mod_cast hz1
  have hlt := hrneg z hzr
  omega

end BinomialHRR

/-! ### 3. Canonical open conjectures on hyper-Kähler numerical invariants -/

section Conjectures

/-- **Debarre--Huybrechts--Macrì--Voisin Conjecture** (Debarre, Huybrechts, Macrì, and Voisin,
*J. Amer. Math. Soc.* 37 (2024), 151--185, Conjecture 1.4): on any compact hyper-Kähler manifold
$X$ of dimension $2n$ carrying integral $H^2$-classes $\ell, m$ with $\int_X \ell^{2n} = 0$ and
$\int_X \ell^n \smile m^n = n!$, the Fujiki constant is $c_X = (2n - 1)!!$ and any characteristic
HRR polynomial $P_{RR}$ equals $\binom{\frac{1}{2}T + 1 + n}{n}$. -/
def DHMVConjecture : Prop :=
  ∀ (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    (h : IsCompactHyperkahler E X)
    (L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2))
    (cX : ℚ) (P_RR : ℚ[X]) (c₂ : deRhamCohomology 𝓘(ℝ, E) X 4)
    (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k))
    (mX A_X : ℚ) (Q_RR : ℚ[X]),
    IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR →
    ∀ ℓ m : (TopCat.of X).integralCohomology 2,
      integralH2TopPow E X h.finrank_pos ℓ = 0 →
      integralH2CupProd E X h.finrank_pos
        (show hyperkahlerHalfDim E + hyperkahlerHalfDim E = finrank ℂ E by
          have := two_mul_hyperkahlerHalfDim_eq_finrank h; omega) ℓ m =
        ((hyperkahlerHalfDim E).factorial : ℤ) →
      cX = ((2 * hyperkahlerHalfDim E - 1).doubleFactorial : ℚ) ∧
        P_RR = k3nHRRPoly (hyperkahlerHalfDim E)

/-- Definitional formula for `DHMVConjecture`. -/
theorem dhmvConjecture_def :
    DHMVConjecture =
      (∀ (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
        [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
        [T2Space X] [CompactSpace X] (h : IsCompactHyperkahler E X)
        (L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2))
        (cX : ℚ) (P_RR : ℚ[X]) (c₂ : deRhamCohomology 𝓘(ℝ, E) X 4)
        (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k))
        (mX A_X : ℚ) (Q_RR : ℚ[X]),
        IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR →
        ∀ ℓ m : (TopCat.of X).integralCohomology 2,
          integralH2TopPow E X h.finrank_pos ℓ = 0 →
          integralH2CupProd E X h.finrank_pos
            (show hyperkahlerHalfDim E + hyperkahlerHalfDim E = finrank ℂ E by
              have := two_mul_hyperkahlerHalfDim_eq_finrank h; omega) ℓ m =
            ((hyperkahlerHalfDim E).factorial : ℤ) →
          cX = ((2 * hyperkahlerHalfDim E - 1).doubleFactorial : ℚ) ∧
            P_RR = k3nHRRPoly (hyperkahlerHalfDim E)) := (rfl)

/-- Unfolding characterization of `DHMVConjecture`. -/
theorem dhmvConjecture_iff :
    DHMVConjecture ↔
      ∀ (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
        [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
        [T2Space X] [CompactSpace X] (h : IsCompactHyperkahler E X)
        (L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2))
        (cX : ℚ) (P_RR : ℚ[X]) (c₂ : deRhamCohomology 𝓘(ℝ, E) X 4)
        (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k))
        (mX A_X : ℚ) (Q_RR : ℚ[X]),
        IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR →
        ∀ ℓ m : (TopCat.of X).integralCohomology 2,
          integralH2TopPow E X h.finrank_pos ℓ = 0 →
          integralH2CupProd E X h.finrank_pos
            (show hyperkahlerHalfDim E + hyperkahlerHalfDim E = finrank ℂ E by
              have := two_mul_hyperkahlerHalfDim_eq_finrank h; omega) ℓ m =
            ((hyperkahlerHalfDim E).factorial : ℤ) →
          cX = ((2 * hyperkahlerHalfDim E - 1).doubleFactorial : ℚ) ∧
            P_RR = k3nHRRPoly (hyperkahlerHalfDim E) := Iff.rfl

/-- **Small Isotropic Intersection Multiplicity Conjecture** (numerical invariant assertion
 generalizing Debarre, Huybrechts, Macrì, and Voisin, *J. Amer. Math. Soc.* 37 (2024), Theorem 9.3):
on any compact hyper-Kähler manifold $X$ of dimension $2n$ with classes $\ell, m \in H^2(X;
\mathbb{Z})$ satisfying $\int_X \ell^{2n} = 0$ and $\int_X \ell^n \smile m^n = a\,n!$ for an
integer $a \in \{1, \dots, n\}$, one necessarily has $a = 1$. -/
def SmallIsotropicIntersectionConjecture : Prop :=
  ∀ (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    (h : IsCompactHyperkahler E X) (ℓ m : (TopCat.of X).integralCohomology 2) (a : ℕ),
    1 ≤ a → a ≤ hyperkahlerHalfDim E →
    integralH2TopPow E X h.finrank_pos ℓ = 0 →
    integralH2CupProd E X h.finrank_pos
      (show hyperkahlerHalfDim E + hyperkahlerHalfDim E = finrank ℂ E by
        have := two_mul_hyperkahlerHalfDim_eq_finrank h; omega) ℓ m =
      (a : ℤ) * ((hyperkahlerHalfDim E).factorial : ℤ) →
    a = 1

/-- Definitional formula for `SmallIsotropicIntersectionConjecture`. -/
theorem smallIsotropicIntersectionConjecture_def :
    SmallIsotropicIntersectionConjecture =
      (∀ (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
        [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
        [T2Space X] [CompactSpace X] (h : IsCompactHyperkahler E X)
        (ℓ m : (TopCat.of X).integralCohomology 2) (a : ℕ),
        1 ≤ a → a ≤ hyperkahlerHalfDim E →
        integralH2TopPow E X h.finrank_pos ℓ = 0 →
        integralH2CupProd E X h.finrank_pos
          (show hyperkahlerHalfDim E + hyperkahlerHalfDim E = finrank ℂ E by
            have := two_mul_hyperkahlerHalfDim_eq_finrank h; omega) ℓ m =
          (a : ℤ) * ((hyperkahlerHalfDim E).factorial : ℤ) →
        a = 1) := (rfl)

/-- Unfolding characterization of `SmallIsotropicIntersectionConjecture`. -/
theorem smallIsotropicIntersectionConjecture_iff :
    SmallIsotropicIntersectionConjecture ↔
      ∀ (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
        [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
        [T2Space X] [CompactSpace X] (h : IsCompactHyperkahler E X)
        (ℓ m : (TopCat.of X).integralCohomology 2) (a : ℕ),
        1 ≤ a → a ≤ hyperkahlerHalfDim E →
        integralH2TopPow E X h.finrank_pos ℓ = 0 →
        integralH2CupProd E X h.finrank_pos
          (show hyperkahlerHalfDim E + hyperkahlerHalfDim E = finrank ℂ E by
            have := two_mul_hyperkahlerHalfDim_eq_finrank h; omega) ℓ m =
          (a : ℤ) * ((hyperkahlerHalfDim E).factorial : ℤ) →
        a = 1 := Iff.rfl

/-- **Jiang's Negative Integer Roots Conjecture** (C. Jiang, *J. Algebraic Geom.* 32 (2023),
239--269, Conjecture 1.3): for every compact hyper-Kähler manifold $X$, the
Huybrechts--Riemann--Roch polynomial $P_{RR, X}(T)$ splits completely into linear factors whose
roots are negative integers. -/
def JiangNegativeIntRootsConjecture : Prop :=
  ∀ (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    (h : IsCompactHyperkahler E X)
    (L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2))
    (cX : ℚ) (P_RR : ℚ[X]) (c₂ : deRhamCohomology 𝓘(ℝ, E) X 4)
    (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k))
    (mX A_X : ℚ) (Q_RR : ℚ[X]),
    IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR →
    HasNegativeIntRoots P_RR

/-- Definitional formula for `JiangNegativeIntRootsConjecture`. -/
theorem jiangNegativeIntRootsConjecture_def :
    JiangNegativeIntRootsConjecture =
      (∀ (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
        [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
        [T2Space X] [CompactSpace X] (h : IsCompactHyperkahler E X)
        (L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2))
        (cX : ℚ) (P_RR : ℚ[X]) (c₂ : deRhamCohomology 𝓘(ℝ, E) X 4)
        (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k))
        (mX A_X : ℚ) (Q_RR : ℚ[X]),
        IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR →
        HasNegativeIntRoots P_RR) := (rfl)

/-- Unfolding characterization of `JiangNegativeIntRootsConjecture`. -/
theorem jiangNegativeIntRootsConjecture_iff :
    JiangNegativeIntRootsConjecture ↔
      ∀ (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
        [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
        [T2Space X] [CompactSpace X] (h : IsCompactHyperkahler E X)
        (L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2))
        (cX : ℚ) (P_RR : ℚ[X]) (c₂ : deRhamCohomology 𝓘(ℝ, E) X 4)
        (chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k))
        (mX A_X : ℚ) (Q_RR : ℚ[X]),
        IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR →
        HasNegativeIntRoots P_RR := Iff.rfl

end Conjectures

end ComplexManifold
