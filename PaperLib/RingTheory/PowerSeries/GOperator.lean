/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.RatFunc.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

import PaperLib.RingTheory.Polynomial.LagrangeInterpolation.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Normalized $D$-Module Remainder Sequences, $G$-Operators, and Multinomial-Binomial Formula

This module develops normalized $D$-module remainder sequences for univariate linear differential
operators, $G$-operators over $\overline{\mathbb{Q}}$ with clearing-polynomial invariance, and
partial-fraction / multinomial-binomial formulas for first-order operators with simple poles,
proved under standard Lean axioms:

1. **Normalized $D$-module remainder sequences (`GOperator.dModCoeff`, `GOperator.clearedPoly`,
   `GOperator.clearedPolyWith`)**: for $L = \partial_z^r + \sum_{i < r} a_i(z) \partial_z^i$,
   `GOperator.dModCoeff a k i` defines $g_{k, i} \in K(z)$ with
   $\frac{1}{k!} \partial_z^k \equiv \sum_{i < r} g_{k, i} \partial_z^i \pmod{L}$, and
   `GOperator.clearedPoly p hr k i` gives $p_r(z)^k g_{k, i}(z) \in K[z]$.
2. **Order-one operators and $G$-operators (`GOperator.OrderOnePolyDiffOp`,
   `GOperator.HasGOperatorBounds`, `GOperator.IsGOperator`,
   `GOperator.isGOperator_iff_exists_clearingPoly`)**: specialization to
   $D = -a(z)\partial_z + b(z)$, exponential denominator bounds for $G$-operators over
   $\overline{\mathbb{Q}}$, and invariance under changing the clearing polynomial $T$.
3. **Partial fractions and multinomial-binomial remainder formula (`GOperator.frA`,
   `GOperator.frB`, `GOperator.frResidue`, `GOperator.frDiffOp`, `GOperator.frClearedPolyFormula`,
   `GOperator.eval_clearedPoly_frDiffOp`)**: partial-fraction expansion
   $\frac{b(z)}{a(z)} = \sum_i \frac{\rho_i}{z - \alpha_i}$, explicit formula for $P_k(z)$,
   and its evaluation $P_k(\alpha_i) = a'(\alpha_i)^k \binom{\rho_i}{k}$.

## Main declarations

* `GOperator.dModCoeff`, `GOperator.dModCoeff_def`, `GOperator.dModCoeff_zero`,
  `GOperator.dModCoeff_succ`.
* `GOperator.clearedPolyWith`, `GOperator.clearedPolyWith_zero`,
  `GOperator.clearedPolyWith_succ`, `GOperator.algebraMap_clearedPolyWith`,
  `GOperator.clearedPoly`, `GOperator.clearedPoly_def`, `GOperator.clearedPoly_zero`,
  `GOperator.clearedPoly_succ`, `GOperator.algebraMap_clearedPoly`,
  `GOperator.pow_mul_dModCoeff_mem_range`, `GOperator.natDegree_clearedPolyWith_le`.
* `GOperator.OrderOnePolyDiffOp`, `GOperator.OrderOnePolyDiffOp.polyCoeff`,
  `GOperator.OrderOnePolyDiffOp.ratCoeffs`, `GOperator.dModCoeff_orderOne_succ`,
  `GOperator.dModCoeff_orderOne_succ'`,
  `GOperator.OrderOnePolyDiffOp.clearedPoly_eq_neg_one_pow_mul`.
* `GOperator.HasGOperatorBounds`, `GOperator.IsGOperator`,
  `GOperator.OrderOnePolyDiffOp.IsGOperator`, `GOperator.exists_pos_nat_mul_isIntegral`,
  `GOperator.exists_pos_nat_mul_poly_isIntegral`, `GOperator.isIntegral_coeff_pow`,
  `GOperator.hasGOperatorBounds_iff_of_rat_eq`, `GOperator.isGOperator_iff_exists_clearingPoly`,
  `GOperator.OrderOnePolyDiffOp.isGOperator_iff_monic_clearing`.
* `GOperator.frA`, `GOperator.frB`, `GOperator.frResidue`, `GOperator.frDiffOp`,
  `GOperator.frB_eq_sum_frResidue_mul_prod_erase`, `GOperator.frB_div_frA_eq_sum_frResidue`,
  `GOperator.multiIndices`, `GOperator.mem_multiIndices_iff`, `GOperator.frClearedPolyFormula`,
  `GOperator.dModCoeff_frDiffOp_eq`, `GOperator.clearedPolyWith_frDiffOp_eq`,
  `GOperator.clearedPoly_frDiffOp_eq`, `GOperator.eval_derivative_frA`,
  `GOperator.eval_frClearedPolyFormula`, `GOperator.eval_clearedPoly_frDiffOp`.
-/

@[expose] public section

open scoped Polynomial BigOperators

namespace GOperator

/-! ### 1. Normalized $D$-module remainder sequences and polynomial clearing -/

section RemainderSequence

variable {K : Type*} [Field K]

/-- Normalized $D$-module remainder coefficients $g_{k, i} \in K(X)$. -/
noncomputable def dModCoeff {r : ℕ} (a : Fin r → RatFunc K) : ℕ → Fin r → RatFunc K
  | 0, i => if i.1 = 0 then 1 else 0
  | k + 1, i => (RatFunc.deriv (dModCoeff a k i) +
      (if _h : 0 < i.1 then dModCoeff a k ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
      else 0) -
      dModCoeff a k ⟨r - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ * a i) /
      ((k + 1 : ℕ) : RatFunc K)

theorem dModCoeff_def {r : ℕ} (a : Fin r → RatFunc K) (k : ℕ) (i : Fin r) :
    dModCoeff a k i = match k with
      | 0 => if i.1 = 0 then 1 else 0
      | m + 1 => (RatFunc.deriv (dModCoeff a m i) +
          (if _h : 0 < i.1 then
            dModCoeff a m ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
          else 0) -
          dModCoeff a m ⟨r - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ * a i) /
          ((m + 1 : ℕ) : RatFunc K) := by cases k <;> rfl

@[simp, grind =]
theorem dModCoeff_zero {r : ℕ} (a : Fin r → RatFunc K) (i : Fin r) :
    dModCoeff a 0 i = if i.1 = 0 then 1 else 0 := rfl

theorem dModCoeff_succ {r : ℕ} (a : Fin r → RatFunc K) (k : ℕ) (i : Fin r) :
    dModCoeff a (k + 1) i = (RatFunc.deriv (dModCoeff a k i) +
      (if _h : 0 < i.1 then dModCoeff a k ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
      else 0) -
      dModCoeff a k ⟨r - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩ * a i) /
      ((k + 1 : ℕ) : RatFunc K) := rfl

/-- Polynomial sequence $T(z)^k g_{k, i}(z) \in K[X]$ for clearing polynomial $T$. -/
noncomputable def clearedPolyWith {r : ℕ} (T : K[X]) (q : Fin r → K[X]) (hr : 0 < r) :
    ℕ → Fin r → K[X]
  | 0, i => if i.1 = 0 then 1 else 0
  | k + 1, i => Polynomial.C (((k + 1 : ℕ) : K)⁻¹) *
      (T * (clearedPolyWith T q hr k i).derivative -
        (k : K) • T.derivative * clearedPolyWith T q hr k i +
        T * (if _h : 0 < i.1 then
          clearedPolyWith T q hr k ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        else 0) -
        clearedPolyWith T q hr k ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ * q i)

@[simp, grind =]
theorem clearedPolyWith_zero {r : ℕ} (T : K[X]) (q : Fin r → K[X]) (hr : 0 < r) (i : Fin r) :
    clearedPolyWith T q hr 0 i = if i.1 = 0 then 1 else 0 := rfl

theorem clearedPolyWith_succ {r : ℕ} (T : K[X]) (q : Fin r → K[X]) (hr : 0 < r)
    (k : ℕ) (i : Fin r) :
    clearedPolyWith T q hr (k + 1) i = Polynomial.C (((k + 1 : ℕ) : K)⁻¹) *
      (T * (clearedPolyWith T q hr k i).derivative -
        (k : K) • T.derivative * clearedPolyWith T q hr k i +
        T * (if _h : 0 < i.1 then
          clearedPolyWith T q hr k ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        else 0) -
        clearedPolyWith T q hr k ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ * q i) := rfl

/-- Canonical cleared polynomial sequence $p_r(z)^k g_{k, i}(z) \in K[X]$. -/
noncomputable def clearedPoly {r : ℕ} (p : ℕ → K[X]) (hr : 0 < r) (k : ℕ) (i : Fin r) : K[X] :=
  clearedPolyWith (p r) (fun j : Fin r ↦ p j) hr k i

theorem clearedPoly_def {r : ℕ} (p : ℕ → K[X]) (hr : 0 < r) (k : ℕ) (i : Fin r) :
    clearedPoly p hr k i = clearedPolyWith (p r) (fun j : Fin r ↦ p j) hr k i := rfl

@[simp, grind =]
theorem clearedPoly_zero {r : ℕ} (p : ℕ → K[X]) (hr : 0 < r) (i : Fin r) :
    clearedPoly p hr 0 i = if i.1 = 0 then 1 else 0 := rfl

theorem clearedPoly_succ {r : ℕ} (p : ℕ → K[X]) (hr : 0 < r) (k : ℕ) (i : Fin r) :
    clearedPoly p hr (k + 1) i = Polynomial.C (((k + 1 : ℕ) : K)⁻¹) *
      (p r * (clearedPoly p hr k i).derivative -
        (k : K) • (p r).derivative * clearedPoly p hr k i +
        p r * (if _h : 0 < i.1 then
          clearedPoly p hr k ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        else 0) -
        clearedPoly p hr k ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ * p i) := rfl

section CharZero

variable [CharZero K]

theorem algebraMap_clearedPolyWith {r : ℕ} (T : K[X]) (q : Fin r → K[X]) (hr : 0 < r)
    (hT : T ≠ 0) (k : ℕ) (i : Fin r) :
    algebraMap K[X] (RatFunc K) (clearedPolyWith T q hr k i) =
      algebraMap K[X] (RatFunc K) (T ^ k) * dModCoeff (fun j : Fin r ↦
        algebraMap K[X] (RatFunc K) (q j) / algebraMap K[X] (RatFunc K) T) k i := by
  let a : Fin r → RatFunc K := fun j ↦
    algebraMap K[X] (RatFunc K) (q j) / algebraMap K[X] (RatFunc K) T
  change algebraMap K[X] (RatFunc K) (clearedPolyWith T q hr k i) =
    algebraMap K[X] (RatFunc K) (T ^ k) * dModCoeff a k i
  induction k generalizing i with
  | zero =>
    simp only [clearedPolyWith_zero, pow_zero, map_one, one_mul, dModCoeff_zero]
    split_ifs <;> simp
  | succ k ih =>
    have hT_rf : algebraMap K[X] (RatFunc K) T ≠ 0 := RatFunc.algebraMap_ne_zero hT
    have hTk_rf : algebraMap K[X] (RatFunc K) (T ^ k) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (pow_ne_zero k hT)
    have h_ih : ∀ j, dModCoeff a k j = algebraMap K[X] (RatFunc K) (clearedPolyWith T q hr k j) /
        algebraMap K[X] (RatFunc K) (T ^ k) := fun j ↦
      (eq_div_iff hTk_rf).mpr (by rw [mul_comm, ih j])
    have h_shift : algebraMap K[X] (RatFunc K) (T ^ (k + 1)) *
        (if _h : 0 < i.1 then dModCoeff a k ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        else 0) = algebraMap K[X] (RatFunc K) (T * if _h : 0 < i.1 then
          clearedPolyWith T q hr k ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
        else 0) := by
      split_ifs with hi
      · rw [pow_succ', map_mul, mul_assoc,
          ← ih ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, ← map_mul]
      · simp
    have h_last : algebraMap K[X] (RatFunc K) (T ^ (k + 1)) *
        (dModCoeff a k ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ * a i) =
        algebraMap K[X] (RatFunc K)
          (clearedPolyWith T q hr k ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ * q i) := by
      rw [h_ih ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩]
      simp only [a, map_pow, map_mul]; field_simp; ring
    have h_term1 : algebraMap K[X] (RatFunc K) (T ^ (k + 1)) * RatFunc.deriv (dModCoeff a k i) =
        algebraMap K[X] (RatFunc K) (T * (clearedPolyWith T q hr k i).derivative -
          (k : K) • T.derivative * clearedPolyWith T q hr k i) := by
      rw [h_ih i, RatFunc.deriv_div]
      cases k with
      | zero => simp [← map_mul]
      | succ m =>
        have h_pow_deriv : (T ^ (m + 1)).derivative =
            ((m + 1 : ℕ) : K) • T.derivative * T ^ m := by
          rw [Polynomial.derivative_pow, Nat.add_sub_cancel, Polynomial.smul_eq_C_mul,
            Polynomial.C_eq_natCast]
          ring
        rw [h_pow_deriv]
        simp only [map_pow, map_sub, map_mul, Algebra.smul_def, Polynomial.algebraMap_eq,
          map_natCast]
        field_simp; ring
    have h_c : algebraMap K[X] (RatFunc K) (Polynomial.C (((k + 1 : ℕ) : K)⁻¹)) =
        (((k + 1 : ℕ) : RatFunc K))⁻¹ := by
      simp only [RatFunc.algebraMap_C, map_inv₀, map_natCast]
    rw [clearedPolyWith_succ, dModCoeff_succ, map_mul, h_c, inv_mul_eq_div, mul_div_assoc',
      mul_sub, mul_add, h_term1, h_shift, h_last]; simp only [← map_add, ← map_sub]

theorem algebraMap_clearedPoly {r : ℕ} (p : ℕ → K[X]) (hr : 0 < r) (hpr : p r ≠ 0)
    (k : ℕ) (i : Fin r) :
    algebraMap K[X] (RatFunc K) (clearedPoly p hr k i) =
      algebraMap K[X] (RatFunc K) (p r ^ k) * dModCoeff (fun j : Fin r ↦
        algebraMap K[X] (RatFunc K) (p j) / algebraMap K[X] (RatFunc K) (p r)) k i :=
  algebraMap_clearedPolyWith (p r) (fun j : Fin r ↦ p j) hr hpr k i

theorem pow_mul_dModCoeff_mem_range {r : ℕ} (p : ℕ → K[X]) (hr : 0 < r) (hpr : p r ≠ 0)
    (k : ℕ) (i : Fin r) :
    algebraMap K[X] (RatFunc K) (p r ^ k) * dModCoeff (fun j : Fin r ↦
      algebraMap K[X] (RatFunc K) (p j) / algebraMap K[X] (RatFunc K) (p r)) k i ∈
      Set.range (algebraMap K[X] (RatFunc K)) :=
  ⟨clearedPoly p hr k i, algebraMap_clearedPoly p hr hpr k i⟩

theorem mul_clearedPolyWith_eq_of_rat_eq {r : ℕ} {T₁ T₂ : K[X]} {q₁ q₂ : Fin r → K[X]}
    (hr : 0 < r) (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (hq : ∀ j : Fin r,
      algebraMap K[X] (RatFunc K) (q₁ j) / algebraMap K[X] (RatFunc K) T₁ =
        algebraMap K[X] (RatFunc K) (q₂ j) / algebraMap K[X] (RatFunc K) T₂)
    (k : ℕ) (i : Fin r) :
    T₂ ^ k * clearedPolyWith T₁ q₁ hr k i = T₁ ^ k * clearedPolyWith T₂ q₂ hr k i := by
  apply RatFunc.algebraMap_injective K
  simp only [map_mul, algebraMap_clearedPolyWith T₁ q₁ hr hT₁,
    algebraMap_clearedPolyWith T₂ q₂ hr hT₂, funext hq]; ring

end CharZero

theorem natDegree_clearedPolyWith_le {r : ℕ} (T : K[X]) (q : Fin r → K[X]) (hr : 0 < r)
    (k : ℕ) (i : Fin r) :
    (clearedPolyWith T q hr k i).natDegree ≤
      k * max T.natDegree (Finset.univ.sup fun j : Fin r ↦ (q j).natDegree) := by
  set M := max T.natDegree (Finset.univ.sup fun j : Fin r ↦ (q j).natDegree)
  have hTM : T.natDegree ≤ M := le_max_left _ _
  have hqM : ∀ j : Fin r, (q j).natDegree ≤ M := fun j ↦
    (Finset.le_sup (f := fun j : Fin r ↦ (q j).natDegree) (Finset.mem_univ j)).trans
      (le_max_right _ _)
  induction k generalizing i with
  | zero => rw [clearedPolyWith_zero, zero_mul]; split_ifs <;> simp
  | succ k ih =>
    rw [clearedPolyWith_succ, Nat.succ_mul]
    refine (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_))
    · rw [add_comm (k * M) M]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hTM
            (((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (ih i)))
        · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add
            (((Polynomial.natDegree_smul_le (k : K) T.derivative).trans
              ((Polynomial.natDegree_derivative_le T).trans (Nat.sub_le _ _))).trans hTM) (ih i))
      · split_ifs with hi
        · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hTM (ih ⟨i.1 - 1, _⟩))
        · simp
    · exact Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add (ih ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) (hqM i))

end RemainderSequence

/-! ### 2. Order-one polynomial differential operators -/

section OrderOne

/-- An order-one polynomial differential operator $D = -a(z) \partial_z + b(z)$ with $a \ne 0$. -/
@[ext]
structure OrderOnePolyDiffOp (K : Type*) [CommRing K] where
  /-- Leading polynomial coefficient $a(z)$ in $-a(z)\partial_z + b(z)$. -/
  a : K[X]
  /-- Zero-order polynomial coefficient $b(z)$ in $-a(z)\partial_z + b(z)$. -/
  b : K[X]
  /-- Nonvanishing of the leading polynomial coefficient $a(z)$. -/
  ha : a ≠ 0

namespace OrderOnePolyDiffOp

/-- Polynomial coefficient sequence $p_0 = b$, $p_1 = -a$, $p_n = 0$ ($n \ge 2$) of
$D = -a(z)\partial_z + b(z)$. -/
noncomputable def polyCoeff {K : Type*} [CommRing K] (D : OrderOnePolyDiffOp K) : ℕ → K[X]
  | 0 => D.b
  | 1 => -D.a
  | _ + 2 => 0

@[simp] theorem polyCoeff_zero {K : Type*} [CommRing K] (D : OrderOnePolyDiffOp K) :
    D.polyCoeff 0 = D.b := rfl

@[simp] theorem polyCoeff_one {K : Type*} [CommRing K] (D : OrderOnePolyDiffOp K) :
    D.polyCoeff 1 = -D.a := rfl

@[simp] theorem polyCoeff_add_two {K : Type*} [CommRing K] (D : OrderOnePolyDiffOp K) (n : ℕ) :
    D.polyCoeff (n + 2) = 0 := rfl

theorem polyCoeff_one_ne_zero {K : Type*} [CommRing K] (D : OrderOnePolyDiffOp K) :
    D.polyCoeff 1 ≠ 0 := by simp [D.ha]

/-- Monic rational coefficient tuple $i \mapsto -b(z)/a(z)$ of $D = -a(z)\partial_z + b(z)$. -/
noncomputable def ratCoeffs {K : Type*} [Field K] (D : OrderOnePolyDiffOp K) : Fin 1 → RatFunc K :=
  fun _ ↦ -(algebraMap K[X] (RatFunc K) D.b / algebraMap K[X] (RatFunc K) D.a)

@[simp] theorem ratCoeffs_apply {K : Type*} [Field K] (D : OrderOnePolyDiffOp K) (i : Fin 1) :
    D.ratCoeffs i = -(algebraMap K[X] (RatFunc K) D.b / algebraMap K[X] (RatFunc K) D.a) := rfl

theorem ratCoeffs_eq_div {K : Type*} [Field K] (D : OrderOnePolyDiffOp K) (i : Fin 1) :
    D.ratCoeffs i = algebraMap K[X] (RatFunc K) (D.polyCoeff i) /
      algebraMap K[X] (RatFunc K) (D.polyCoeff 1) := by fin_cases i; simp [map_neg, div_neg]

end OrderOnePolyDiffOp

theorem dModCoeff_orderOne_succ {K : Type*} [Field K] (D : OrderOnePolyDiffOp K) (k : ℕ) :
    dModCoeff D.ratCoeffs (k + 1) 0 = (RatFunc.deriv (dModCoeff D.ratCoeffs k 0) +
      (algebraMap K[X] (RatFunc K) D.b / algebraMap K[X] (RatFunc K) D.a) *
        dModCoeff D.ratCoeffs k 0) / ((k + 1 : ℕ) : RatFunc K) := by
  rw [dModCoeff_succ]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, add_zero,
    OrderOnePolyDiffOp.ratCoeffs_apply]
  have h0 : (⟨1 - 1, Nat.sub_lt (Nat.zero_lt_of_lt (0 : Fin 1).isLt) Nat.one_pos⟩ : Fin 1) = 0 :=
    Fin.ext rfl
  rw [h0]; ring

theorem dModCoeff_orderOne_succ' {K : Type*} [Field K] (a b : K[X]) (k : ℕ) :
    let coeff : Fin 1 → RatFunc K :=
      fun _ ↦ -(algebraMap K[X] (RatFunc K) b / algebraMap K[X] (RatFunc K) a)
    dModCoeff coeff (k + 1) 0 = (RatFunc.deriv (dModCoeff coeff k 0) +
      (algebraMap K[X] (RatFunc K) b / algebraMap K[X] (RatFunc K) a) *
        dModCoeff coeff k 0) / ((k + 1 : ℕ) : RatFunc K) := by
  intro coeff; rw [dModCoeff_succ]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, add_zero, coeff]
  have h0 : (⟨1 - 1, Nat.sub_lt (Nat.zero_lt_of_lt (0 : Fin 1).isLt) Nat.one_pos⟩ : Fin 1) = 0 :=
    Fin.ext rfl
  rw [h0]; ring

theorem OrderOnePolyDiffOp.clearedPoly_eq_neg_one_pow_mul {K : Type*} [Field K] [CharZero K]
    (D : OrderOnePolyDiffOp K) (k : ℕ) :
    clearedPoly D.polyCoeff Nat.one_pos k 0 =
      (-1 : K[X]) ^ k * clearedPolyWith D.a (fun _ ↦ -D.b) Nat.one_pos k 0 := by
  refine mul_left_cancel₀ (pow_ne_zero k D.ha) ?_
  have h_mul := mul_clearedPolyWith_eq_of_rat_eq (K := K)
    (T₁ := D.polyCoeff 1) (T₂ := D.a)
    (q₁ := fun j : Fin 1 ↦ D.polyCoeff j) (q₂ := fun _ ↦ -D.b)
    Nat.one_pos D.polyCoeff_one_ne_zero D.ha
    (fun j ↦ by fin_cases j; simp [OrderOnePolyDiffOp.polyCoeff, map_neg, div_neg, neg_div]) k 0
  rw [clearedPoly_def, h_mul, OrderOnePolyDiffOp.polyCoeff_one, neg_eq_neg_one_mul, mul_pow]
  ring

end OrderOne

/-! ### 3. $G$-operators over $\overline{\mathbb{Q}}$ and clearing-polynomial invariance -/

section GOperatorDef

/-- Exponential denominator bounds for the $T$-cleared remainder sequence of $(T, q)$ over
$\overline{\mathbb{Q}}$. -/
def HasGOperatorBounds {r : ℕ} (hr : 0 < r) (T : (AlgebraicClosure ℚ)[X])
    (q : Fin r → (AlgebraicClosure ℚ)[X]) : Prop :=
  ∃ (C : ℝ) (d : ℕ → ℕ), 1 ≤ C ∧ ∀ n, 1 ≤ n → 0 < d n ∧ (d n : ℝ) ≤ C ^ n ∧
    ∀ k ≤ n, ∀ (i : Fin r) (m : ℕ),
      IsIntegral ℤ ((d n : AlgebraicClosure ℚ) * (clearedPolyWith T q hr k i).coeff m)

theorem hasGOperatorBounds_def {r : ℕ} (hr : 0 < r) (T : (AlgebraicClosure ℚ)[X])
    (q : Fin r → (AlgebraicClosure ℚ)[X]) :
    HasGOperatorBounds hr T q ↔ ∃ (C : ℝ) (d : ℕ → ℕ), 1 ≤ C ∧
      ∀ n, 1 ≤ n → 0 < d n ∧ (d n : ℝ) ≤ C ^ n ∧ ∀ k ≤ n, ∀ (i : Fin r) (m : ℕ),
        IsIntegral ℤ ((d n : AlgebraicClosure ℚ) * (clearedPolyWith T q hr k i).coeff m) := Iff.rfl

/-- A polynomial linear differential operator $L = \sum_{i = 0}^r p_i(z)\partial_z^i$ over
$\overline{\mathbb{Q}}$ is a $G$-operator when $p_r \ne 0$ and its canonical cleared remainder
sequence satisfies exponential denominator bounds. -/
def IsGOperator {r : ℕ} (hr : 0 < r) (p : ℕ → (AlgebraicClosure ℚ)[X]) : Prop :=
  p r ≠ 0 ∧ HasGOperatorBounds hr (p r) (fun i : Fin r ↦ p i)

theorem isGOperator_def {r : ℕ} (hr : 0 < r) (p : ℕ → (AlgebraicClosure ℚ)[X]) :
    IsGOperator hr p ↔ p r ≠ 0 ∧ ∃ (C : ℝ) (d : ℕ → ℕ), 1 ≤ C ∧
      ∀ n, 1 ≤ n → 0 < d n ∧ (d n : ℝ) ≤ C ^ n ∧ ∀ k ≤ n, ∀ (i : Fin r) (m : ℕ),
        IsIntegral ℤ ((d n : AlgebraicClosure ℚ) * (clearedPoly p hr k i).coeff m) := Iff.rfl

/-- An order-one polynomial differential operator $D = -a(z)\partial_z + b(z)$ over
$\overline{\mathbb{Q}}$ is a $G$-operator when its coefficient sequence is a $G$-operator. -/
def OrderOnePolyDiffOp.IsGOperator (D : OrderOnePolyDiffOp (AlgebraicClosure ℚ)) : Prop :=
  GOperator.IsGOperator Nat.one_pos D.polyCoeff

theorem OrderOnePolyDiffOp.isGOperator_def (D : OrderOnePolyDiffOp (AlgebraicClosure ℚ)) :
    D.IsGOperator ↔ GOperator.IsGOperator Nat.one_pos D.polyCoeff := Iff.rfl

end GOperatorDef

section ClearingInvariance

/-- Every algebraic number $x \in \overline{\mathbb{Q}}$ becomes an algebraic integer after
multiplying by a suitable positive natural number. -/
theorem exists_pos_nat_mul_isIntegral (x : AlgebraicClosure ℚ) :
    ∃ N : ℕ, 0 < N ∧ IsIntegral ℤ ((N : AlgebraicClosure ℚ) * x) := by
  let P := minpoly ℚ x
  have hP_monic : P.Monic := minpoly.monic (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let d := P.natDegree; let N : ℕ := ∏ j ∈ Finset.range d, (P.coeff j).den
  refine ⟨N, Finset.prod_pos fun j _ ↦ Rat.den_pos (P.coeff j), ?_⟩
  let Q : ℤ[X] := Polynomial.X ^ d +
    ∑ j ∈ Finset.range d, Polynomial.C (((N : ℚ) ^ (d - j) * P.coeff j).num) * Polynomial.X ^ j
  have h_sum_deg : (∑ j ∈ Finset.range d,
      Polynomial.C (((N : ℚ) ^ (d - j) * P.coeff j).num) * Polynomial.X ^ j).degree <
      (d : WithBot ℕ) :=
    (Polynomial.degree_sum_le _ _).trans_lt <| (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr
      fun j hj ↦ (Polynomial.degree_C_mul_X_pow_le j _).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))
  refine ⟨Q, Polynomial.monic_of_natDegree_le_of_coeff_eq_one d
    (Polynomial.natDegree_le_of_degree_le
      ((Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_X_pow_le d) h_sum_deg.le)))
    (by simp [Q]), ?_⟩
  have h_aeval_P : Polynomial.aeval x P = 0 := minpoly.aeval ℚ x
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
    hP_monic.coeff_natDegree, map_one, one_mul] at h_aeval_P
  dsimp only [Q]
  have h_term : ∀ j ∈ Finset.range d,
      ((((N : ℚ) ^ (d - j) * P.coeff j).num : ℤ) : AlgebraicClosure ℚ) *
        ((N : AlgebraicClosure ℚ) * x) ^ j =
      (N : AlgebraicClosure ℚ) ^ d *
        (algebraMap ℚ (AlgebraicClosure ℚ) (P.coeff j) * x ^ j) := fun j hj ↦ by
    have hj_lt : j < d := Finset.mem_range.mp hj
    obtain ⟨k_j, hk_j⟩ := Finset.dvd_prod_of_mem (fun u ↦ (P.coeff u).den) hj
    have h_prod_q : (N : ℚ) ^ (d - j) * P.coeff j =
        (((N ^ (d - j - 1) * k_j : ℕ) : ℤ) * (P.coeff j).num : ℤ) := by
      have hN_pow : (N : ℚ) ^ (d - j) = (N : ℚ) ^ (d - j - 1) * (N : ℚ) := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.sub_pos_of_lt hj_lt)]
      rw [hN_pow]; dsimp only [N]; rw [hk_j]; push_cast
      linear_combination ((P.coeff j).den * (k_j : ℚ)) ^ (d - j - 1) * (k_j : ℚ) *
        Rat.mul_den_eq_num (P.coeff j)
    have h_num : ((((N : ℚ) ^ (d - j) * P.coeff j).num : ℤ) : AlgebraicClosure ℚ) =
        (N : AlgebraicClosure ℚ) ^ (d - j) *
          algebraMap ℚ (AlgebraicClosure ℚ) (P.coeff j) := by
      rw [h_prod_q, Rat.num_intCast]
      have h1 : (N : AlgebraicClosure ℚ) ^ (d - j) *
          algebraMap ℚ (AlgebraicClosure ℚ) (P.coeff j) =
          algebraMap ℚ (AlgebraicClosure ℚ) ((N : ℚ) ^ (d - j) * P.coeff j) := by
        rw [map_mul, map_pow, map_natCast]
      rw [h1, h_prod_q]; push_cast; rfl
    have h_exp : (N : AlgebraicClosure ℚ) ^ (d - j) * (N : AlgebraicClosure ℚ) ^ j =
        (N : AlgebraicClosure ℚ) ^ d := by rw [← pow_add, Nat.sub_add_cancel hj_lt.le]
    rw [h_num, mul_pow, ← h_exp]; ring
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  simp only [eq_intCast]
  rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum, mul_pow, add_comm, ← mul_add, h_aeval_P,
    mul_zero]

/-- Every polynomial over $\overline{\mathbb{Q}}$ has all coefficients rendered algebraically
integral upon multiplying by a suitable positive natural number. -/
theorem exists_pos_nat_mul_poly_isIntegral (P : (AlgebraicClosure ℚ)[X]) :
    ∃ N : ℕ, 0 < N ∧ ∀ m : ℕ, IsIntegral ℤ ((N : AlgebraicClosure ℚ) * P.coeff m) := by
  classical
  choose f hf_pos hf_int using exists_pos_nat_mul_isIntegral
  let N : ℕ := ∏ j ∈ Finset.range (P.natDegree + 1), f (P.coeff j)
  refine ⟨N, Finset.prod_pos fun j _ ↦ hf_pos (P.coeff j), fun m ↦ ?_⟩
  by_cases hm : m ≤ P.natDegree
  · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun j ↦ f (P.coeff j))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    rw [show (N : AlgebraicClosure ℚ) * P.coeff m =
      (q : AlgebraicClosure ℚ) * ((f (P.coeff m) : AlgebraicClosure ℚ) * P.coeff m) by
      dsimp only [N]; rw [hq, Nat.cast_mul]; ring]
    exact (isIntegral_natCast q).mul (hf_int (P.coeff m))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hm), mul_zero]; exact isIntegral_zero

private lemma isIntegral_coeff_of_mul_monic {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {G F : S[X]} (hGm : G.Monic) (hGi : ∀ j, IsIntegral R (G.coeff j))
    (hGFi : ∀ j, IsIntegral R ((G * F).coeff j)) : ∀ j, IsIntegral R (F.coeff j) := by
  suffices h : ∀ n : ℕ, ∀ F : S[X], F.natDegree ≤ n →
      (∀ j, IsIntegral R ((G * F).coeff j)) → ∀ j, IsIntegral R (F.coeff j) from
    h F.natDegree F le_rfl hGFi
  intro n; induction n with
  | zero =>
    intro F hFdeg hGF j
    have hF_eq : F = Polynomial.C (F.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hFdeg
    rcases eq_or_ne j 0 with rfl | hj
    · by_cases hF0 : F.coeff 0 = 0
      · rw [hF0]; exact isIntegral_zero
      · have hF_ne : F ≠ 0 := fun h ↦ hF0 (by simp [h])
        have h_nat : (G * F).natDegree = G.natDegree + F.natDegree := hGm.natDegree_mul' hF_ne
        have h_lc_ne : G.leadingCoeff * F.leadingCoeff ≠ 0 := by
          rw [hGm.leadingCoeff, one_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hF_ne
        have h_lead : F.coeff 0 = (G * F).coeff (G.natDegree + F.natDegree) := by
          rw [← h_nat, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul' h_lc_ne,
            hGm.leadingCoeff, one_mul]
          nth_rw 2 [hF_eq]; rw [Polynomial.leadingCoeff_C]
        exact h_lead ▸ hGF _
    · rw [hF_eq, Polynomial.coeff_C_of_ne_zero hj]; exact isIntegral_zero
  | succ n ih =>
    intro F hFdeg hGF j
    by_cases hF_lt : F.natDegree ≤ n
    · exact ih F hF_lt hGF j
    · have hF_eq_deg : F.natDegree = n + 1 := by omega
      have hF_ne : F ≠ 0 := fun h ↦ by simp [h] at hF_eq_deg
      have h_lc_ne : G.leadingCoeff * F.leadingCoeff ≠ 0 := by
        rw [hGm.leadingCoeff, one_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hF_ne
      have h_lead : F.leadingCoeff = (G * F).coeff (G.natDegree + (n + 1)) := by
        have h_nat : (G * F).natDegree = G.natDegree + (n + 1) := by
          rw [← hF_eq_deg]; exact hGm.natDegree_mul' hF_ne
        rw [← h_nat, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul' h_lc_ne,
          hGm.leadingCoeff, one_mul]
      have h_lead_int : IsIntegral R F.leadingCoeff := h_lead ▸ hGF _
      let F' : S[X] := F - Polynomial.C F.leadingCoeff * Polynomial.X ^ (n + 1)
      have hF'_deg : F'.natDegree ≤ n :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun s hs ↦ by
          simp only [F', Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
          split_ifs with hs_eq
          · subst hs_eq; rw [← hF_eq_deg, Polynomial.leadingCoeff, sub_self]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
      have hGF'_int : ∀ s, IsIntegral R ((G * F').coeff s) := fun s ↦ by
        rw [show G * F' = G * F - Polynomial.C F.leadingCoeff * (G * Polynomial.X ^ (n + 1)) by
          simp only [F']; ring, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_mul_X_pow']
        refine (hGF s).sub (h_lead_int.mul ?_)
        split_ifs <;> [exact hGi _; exact isIntegral_zero]
      rw [show F = F' + Polynomial.C F.leadingCoeff * Polynomial.X ^ (n + 1) by
        simp only [F', sub_add_cancel], Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
      refine (ih F' hF'_deg hGF'_int j).add ?_
      split_ifs <;> [exact h_lead_int; exact isIntegral_zero]

private noncomputable def rescaleBoundPoly {K : Type*} [CommRing K] (M D : ℕ) (P : K[X]) : K[X] :=
  ∑ j ∈ Finset.range (D + 1), Polynomial.C ((M : K) ^ (D - j) * P.coeff j) * Polynomial.X ^ j

private lemma coeff_rescaleBoundPoly {K : Type*} [CommRing K] (M D : ℕ) (P : K[X]) (s : ℕ) :
    (rescaleBoundPoly M D P).coeff s = if s ≤ D then (M : K) ^ (D - s) * P.coeff s else 0 := by
  simp only [rescaleBoundPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

private lemma rescaleBoundPoly_mul {K : Type*} [CommRing K] (M D₁ D₂ : ℕ) {P₁ P₂ : K[X]}
    (hP₁ : P₁.natDegree ≤ D₁) (hP₂ : P₂.natDegree ≤ D₂) :
    rescaleBoundPoly M D₁ P₁ * rescaleBoundPoly M D₂ P₂ =
      rescaleBoundPoly M (D₁ + D₂) (P₁ * P₂) := by
  ext s; rw [Polynomial.coeff_mul, coeff_rescaleBoundPoly]
  split_ifs with hs
  · rw [Polynomial.coeff_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun uv huv ↦ ?_
    have huv_add : uv.1 + uv.2 = s := Finset.mem_antidiagonal.mp huv
    rw [coeff_rescaleBoundPoly M D₁ P₁ uv.1, coeff_rescaleBoundPoly M D₂ P₂ uv.2]
    split_ifs with h1 h2
    · have h_exp : (M : K) ^ (D₁ - uv.1) * (M : K) ^ (D₂ - uv.2) =
          (M : K) ^ (D₁ + D₂ - s) := by
        rw [← pow_add, show (D₁ - uv.1) + (D₂ - uv.2) = D₁ + D₂ - s by omega]
      rw [← h_exp]; ring
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P₂.natDegree < uv.2)]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P₁.natDegree < uv.1)]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P₁.natDegree < uv.1)]
  · refine Finset.sum_eq_zero fun uv huv ↦ ?_
    have huv_add : uv.1 + uv.2 = s := Finset.mem_antidiagonal.mp huv
    rw [coeff_rescaleBoundPoly M D₁ P₁ uv.1, coeff_rescaleBoundPoly M D₂ P₂ uv.2]
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · simp

private lemma rescaleBoundPoly_pow {K : Type*} [CommRing K] (M D : ℕ) {P : K[X]}
    (hPD : P.natDegree ≤ D) (k : ℕ) :
    (rescaleBoundPoly M D P) ^ k = rescaleBoundPoly M (k * D) (P ^ k) := by
  induction k with
  | zero =>
    ext s; rw [pow_zero, zero_mul, pow_zero, coeff_rescaleBoundPoly]
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · simp [hs, Polynomial.coeff_one]
  | succ k ih =>
    rw [pow_succ, ih, rescaleBoundPoly_mul M (k * D) D
      (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left k hPD)) hPD, Nat.succ_mul, pow_succ]

private lemma rescaleBoundPoly_smul {K : Type*} [CommRing K] (M D : ℕ) (c : K) (P : K[X]) :
    rescaleBoundPoly M D (Polynomial.C c * P) = Polynomial.C c * rescaleBoundPoly M D P := by
  ext s; simp only [coeff_rescaleBoundPoly, Polynomial.coeff_C_mul]; split_ifs <;> ring

private lemma rescaleBoundPoly_eq_C_mul_of_le {K : Type*} [CommRing K] (M A B : ℕ) {P : K[X]}
    (hPA : P.natDegree ≤ A) (hAB : A ≤ B) :
    rescaleBoundPoly M B P = Polynomial.C ((M : K) ^ (B - A)) * rescaleBoundPoly M A P := by
  ext s; rw [coeff_rescaleBoundPoly, Polynomial.coeff_C_mul, coeff_rescaleBoundPoly]
  split_ifs with hsB hsA hsA
  · rw [← mul_assoc, ← pow_add, Nat.sub_add_sub_cancel hAB hsA]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, mul_zero]
  · omega
  · rw [mul_zero]

/-- If every coefficient of a polynomial `G` is integral over `R`, then every coefficient of
`G ^ k` is integral over `R`. -/
theorem isIntegral_coeff_pow {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {G : S[X]} (hG : ∀ j, IsIntegral R (G.coeff j)) (k s : ℕ) :
    IsIntegral R ((G ^ k).coeff s) := by
  induction k generalizing s with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> [exact isIntegral_one; exact isIntegral_zero]
  | succ k ih =>
    rw [pow_succ, Polynomial.coeff_mul]; exact IsIntegral.sum _ fun uv _ ↦ (ih uv.1).mul (hG uv.2)

private lemma isIntegral_rescaleBoundPoly {M D : ℕ}
    (Q : (AlgebraicClosure ℚ)[X]) (hQ : ∀ j, IsIntegral ℤ (Q.coeff j)) (s : ℕ) :
    IsIntegral ℤ ((rescaleBoundPoly M D Q).coeff s) := by
  rw [coeff_rescaleBoundPoly]
  split_ifs with hs
  · rw [← Nat.cast_pow]; exact (isIntegral_natCast (M ^ (D - s))).mul (hQ s)
  · exact isIntegral_zero

private lemma hasGOperatorBounds_of_rat_eq {r : ℕ} (hr : 0 < r)
    {T₁ T₂ : (AlgebraicClosure ℚ)[X]} {q₁ q₂ : Fin r → (AlgebraicClosure ℚ)[X]}
    (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (hq : ∀ j : Fin r,
      algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ)) (q₁ j) /
          algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ)) T₁ =
        algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ)) (q₂ j) /
          algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ)) T₂)
    (h1 : HasGOperatorBounds hr T₁ q₁) : HasGOperatorBounds hr T₂ q₂ := by
  rcases h1 with ⟨C₁, d₁, hC₁, hd₁⟩
  let c : AlgebraicClosure ℚ := T₁.leadingCoeff
  have hc_ne : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hT₁
  let T₁m : (AlgebraicClosure ℚ)[X] := Polynomial.C c⁻¹ * T₁
  have hT₁m_monic : T₁m.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one T₁.natDegree
    (Polynomial.natDegree_C_mul_le c⁻¹ T₁)
    (by rw [Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff, inv_mul_cancel₀ hc_ne])
  have hT₁_eq : T₁ = Polynomial.C c * T₁m := by
    simp only [T₁m, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul]
  let D₁ := T₁.natDegree; let D₂ := T₂.natDegree
  have hT₁m_deg : T₁m.natDegree = D₁ := by
    dsimp only [D₁]; rw [hT₁_eq, Polynomial.natDegree_C_mul hc_ne]
  obtain ⟨N₁, hN₁_pos, hN₁_int⟩ := exists_pos_nat_mul_isIntegral c⁻¹
  obtain ⟨M₁, hM₁_pos, hM₁_int⟩ := exists_pos_nat_mul_poly_isIntegral T₁m
  obtain ⟨M₂, hM₂_pos, hM₂_int⟩ := exists_pos_nat_mul_poly_isIntegral T₂
  let D := D₁ + D₂ + max D₂ (Finset.univ.sup fun j : Fin r ↦ (q₂ j).natDegree)
  let G : (AlgebraicClosure ℚ)[X] := rescaleBoundPoly M₁ D₁ T₁m
  have hG_monic : G.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one D₁
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun s hs ↦ by
      rw [coeff_rescaleBoundPoly, ite_eq_right_iff]; intro h; omega)
    (by
      simp only [G, coeff_rescaleBoundPoly, le_refl, ↓reduceIte, Nat.sub_self, pow_zero, one_mul]
      rw [← hT₁m_deg, hT₁m_monic.coeff_natDegree])
  have hG_int : ∀ s, IsIntegral ℤ (G.coeff s) := fun s ↦ by
    rw [coeff_rescaleBoundPoly]; split_ifs with hs
    · rcases eq_or_ne s D₁ with rfl | hs_ne
      · rw [Nat.sub_self, pow_zero, one_mul, ← hT₁m_deg, hT₁m_monic.coeff_natDegree]
        exact isIntegral_one
      · rw [show D₁ - s = (D₁ - s - 1) + 1 by omega, pow_succ, mul_assoc, ← Nat.cast_pow]
        exact (isIntegral_natCast (M₁ ^ (D₁ - s - 1))).mul (hM₁_int s)
    · exact isIntegral_zero
  let D₀ : ℕ := N₁ * M₂ * M₁ ^ (D₁ + D₂ + D)
  have hD₀_pos : 0 < D₀ := mul_pos (mul_pos hN₁_pos hM₂_pos) (pow_pos hM₁_pos _)
  have hD₀_ge : (1 : ℝ) ≤ D₀ := by exact_mod_cast hD₀_pos
  refine ⟨(D₀ : ℝ) * C₁, fun n ↦ D₀ ^ n * d₁ n, one_le_mul_of_one_le_of_one_le hD₀_ge hC₁,
    fun n hn ↦ ?_⟩
  rcases hd₁ n hn with ⟨hd₁_pos, hd₁_le, hd₁_int⟩
  refine ⟨mul_pos (pow_pos hD₀_pos n) hd₁_pos,
    by rw [Nat.cast_mul, Nat.cast_pow, mul_pow]
       exact mul_le_mul_of_nonneg_left hd₁_le (by positivity),
    fun k hk i s ↦ ?_⟩
  have hQ₂_deg0 : (clearedPolyWith T₂ q₂ hr k i).natDegree ≤
      k * max D₂ (Finset.univ.sup fun j : Fin r ↦ (q₂ j).natDegree) :=
    natDegree_clearedPolyWith_le T₂ q₂ hr k i
  have hQ₂_deg : (clearedPolyWith T₂ q₂ hr k i).natDegree ≤ k * D :=
    hQ₂_deg0.trans (Nat.mul_le_mul_left k (by omega))
  have h_eq_poly := mul_clearedPolyWith_eq_of_rat_eq hr hT₁ hT₂ hq k i
  have hQ₁_deg : (clearedPolyWith T₁ q₁ hr k i).natDegree ≤ k * D := by
    by_cases h0 : clearedPolyWith T₁ q₁ hr k i = 0
    · simp [h0]
    · have h0₂ : clearedPolyWith T₂ q₂ hr k i ≠ 0 := fun h2 ↦
        mul_ne_zero (pow_ne_zero k hT₂) h0 (h_eq_poly.trans (by simp [h2]))
      have hdeg : k * D₂ + (clearedPolyWith T₁ q₁ hr k i).natDegree =
          k * D₁ + (clearedPolyWith T₂ q₂ hr k i).natDegree := by
        have hL : (T₂ ^ k * clearedPolyWith T₁ q₁ hr k i).natDegree =
            k * D₂ + (clearedPolyWith T₁ q₁ hr k i).natDegree := by
          rw [Polynomial.natDegree_mul (pow_ne_zero k hT₂) h0, Polynomial.natDegree_pow]
        have hR : (T₁ ^ k * clearedPolyWith T₂ q₂ hr k i).natDegree =
            k * D₁ + (clearedPolyWith T₂ q₂ hr k i).natDegree := by
          rw [Polynomial.natDegree_mul (pow_ne_zero k hT₁) h0₂, Polynomial.natDegree_pow]
        rw [← hL, ← hR, h_eq_poly]
      have h_kD : k * D = k * D₁ + k * D₂ +
          k * max D₂ (Finset.univ.sup fun j : Fin r ↦ (q₂ j).natDegree) := by
        simp only [D, Nat.mul_add]
      rw [h_kD]; omega
  let F : (AlgebraicClosure ℚ)[X] :=
    Polynomial.C ((N₁ : AlgebraicClosure ℚ) ^ k * (M₂ : AlgebraicClosure ℚ) ^ k *
      (M₁ : AlgebraicClosure ℚ) ^ (k * D₁) * (M₁ : AlgebraicClosure ℚ) ^ (k * D₂) *
      (d₁ n : AlgebraicClosure ℚ)) *
      rescaleBoundPoly M₁ (k * D) (clearedPolyWith T₂ q₂ hr k i)
  have hT₁m_pow_deg : (T₁m ^ k).natDegree ≤ k * D₁ :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left k hT₁m_deg.le)
  have h_res1 := rescaleBoundPoly_eq_C_mul_of_le M₁ (k * D₁ + k * D) (k * D₁ + k * D₂ + k * D)
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hT₁m_pow_deg hQ₂_deg)) (by omega)
  rw [← rescaleBoundPoly_mul M₁ (k * D₁) (k * D) hT₁m_pow_deg hQ₂_deg,
    show k * D₁ + k * D₂ + k * D - (k * D₁ + k * D) = k * D₂ by omega] at h_res1
  have h_res2 := rescaleBoundPoly_eq_C_mul_of_le M₁ (k * D₂ + k * D) (k * D₁ + k * D₂ + k * D)
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add Polynomial.natDegree_pow_le hQ₁_deg))
    (by omega)
  rw [← rescaleBoundPoly_mul M₁ (k * D₂) (k * D) Polynomial.natDegree_pow_le hQ₁_deg,
    show k * D₁ + k * D₂ + k * D - (k * D₂ + k * D) = k * D₁ by omega] at h_res2
  have h_base : T₁m ^ k * clearedPolyWith T₂ q₂ hr k i =
      Polynomial.C (c⁻¹ ^ k) * (T₂ ^ k * clearedPolyWith T₁ q₁ hr k i) := by
    rw [h_eq_poly]; dsimp only [T₁m]; rw [mul_pow, ← Polynomial.C_pow, mul_assoc]
  let R₂ : (AlgebraicClosure ℚ)[X] :=
    rescaleBoundPoly M₁ D₂ (Polynomial.C (M₂ : AlgebraicClosure ℚ) * T₂)
  have hR₂_pow : R₂ ^ k =
      Polynomial.C ((M₂ : AlgebraicClosure ℚ) ^ k) * rescaleBoundPoly M₁ (k * D₂) (T₂ ^ k) := by
    dsimp only [R₂]
    rw [rescaleBoundPoly_smul, mul_pow, ← Polynomial.C_pow, rescaleBoundPoly_pow M₁ D₂ le_rfl k]
  have hGkF_eq : G ^ k * F =
      Polynomial.C (((N₁ : AlgebraicClosure ℚ) * c⁻¹) ^ k *
        ((M₁ : AlgebraicClosure ℚ) ^ (k * D₁) * (M₁ : AlgebraicClosure ℚ) ^ (k * D₁))) * R₂ ^ k *
        (Polynomial.C (d₁ n : AlgebraicClosure ℚ) *
          rescaleBoundPoly M₁ (k * D) (clearedPolyWith T₁ q₁ hr k i)) := by
    rw [rescaleBoundPoly_pow M₁ D₁ hT₁m_deg.le k]
    calc rescaleBoundPoly M₁ (k * D₁) (T₁m ^ k) * F
        = Polynomial.C ((N₁ : AlgebraicClosure ℚ) ^ k * (M₂ : AlgebraicClosure ℚ) ^ k *
            (M₁ : AlgebraicClosure ℚ) ^ (k * D₁) * (d₁ n : AlgebraicClosure ℚ)) *
            (Polynomial.C ((M₁ : AlgebraicClosure ℚ) ^ (k * D₂)) *
              (rescaleBoundPoly M₁ (k * D₁) (T₁m ^ k) *
                rescaleBoundPoly M₁ (k * D) (clearedPolyWith T₂ q₂ hr k i))) := by
          simp only [F, map_mul]; ring
      _ = Polynomial.C ((N₁ : AlgebraicClosure ℚ) ^ k * (M₂ : AlgebraicClosure ℚ) ^ k *
            (M₁ : AlgebraicClosure ℚ) ^ (k * D₁) * (d₁ n : AlgebraicClosure ℚ) *
            c⁻¹ ^ k * (M₁ : AlgebraicClosure ℚ) ^ (k * D₁)) *
            (rescaleBoundPoly M₁ (k * D₂) (T₂ ^ k) *
              rescaleBoundPoly M₁ (k * D) (clearedPolyWith T₁ q₁ hr k i)) := by
          rw [← h_res1, h_base, rescaleBoundPoly_smul, h_res2]; simp only [map_mul]; ring
      _ = _ := by rw [hR₂_pow]; simp only [map_mul, map_pow]; ring
  have hGkF_int : ∀ j, IsIntegral ℤ ((G ^ k * F).coeff j) := fun j ↦ by
    rw [hGkF_eq, Polynomial.coeff_mul]; refine IsIntegral.sum _ fun uv _ ↦ ?_
    have h_c1 : IsIntegral ℤ (((N₁ : AlgebraicClosure ℚ) * c⁻¹) ^ k *
        ((M₁ : AlgebraicClosure ℚ) ^ (k * D₁) * (M₁ : AlgebraicClosure ℚ) ^ (k * D₁))) :=
      (hN₁_int.pow k).mul (((isIntegral_natCast M₁).pow _).mul ((isIntegral_natCast M₁).pow _))
    have h_R2 : IsIntegral ℤ ((R₂ ^ k).coeff uv.1) := isIntegral_coeff_pow (fun u ↦
      isIntegral_rescaleBoundPoly _ (fun m ↦ by
        rw [Polynomial.coeff_C_mul]; exact hM₂_int m) u) k uv.1
    rw [Polynomial.coeff_C_mul, ← rescaleBoundPoly_smul]
    exact (h_c1.mul h_R2).mul (isIntegral_rescaleBoundPoly _ (fun m ↦ by
      rw [Polynomial.coeff_C_mul]; exact hd₁_int k hk i m) uv.2)
  have hF_int : ∀ j, IsIntegral ℤ (F.coeff j) :=
    isIntegral_coeff_of_mul_monic (hG_monic.pow k) (isIntegral_coeff_pow hG_int k) hGkF_int
  by_cases hs_le : s ≤ k * D
  · have hFs : F.coeff s = (N₁ : AlgebraicClosure ℚ) ^ k * (M₂ : AlgebraicClosure ℚ) ^ k *
        (M₁ : AlgebraicClosure ℚ) ^ (k * D₁ + k * D₂ + (k * D - s)) *
        (d₁ n : AlgebraicClosure ℚ) * (clearedPolyWith T₂ q₂ hr k i).coeff s := by
      simp only [F, Polynomial.coeff_C_mul, coeff_rescaleBoundPoly, hs_le, ↓reduceIte, pow_add]
      ring
    have h1 : (N₁ : AlgebraicClosure ℚ) ^ (n - k) * (N₁ : AlgebraicClosure ℚ) ^ k =
        (N₁ : AlgebraicClosure ℚ) ^ n := by rw [← pow_add, Nat.sub_add_cancel hk]
    have h2 : (M₂ : AlgebraicClosure ℚ) ^ (n - k) * (M₂ : AlgebraicClosure ℚ) ^ k =
        (M₂ : AlgebraicClosure ℚ) ^ n := by rw [← pow_add, Nat.sub_add_cancel hk]
    have h_exp_eq : (n - k) * (D₁ + D₂ + D) + s + (k * D₁ + k * D₂ + (k * D - s)) =
        (D₁ + D₂ + D) * n := by
      have h_add : k * D₁ + k * D₂ + (k * D - s) + s = k * (D₁ + D₂ + D) := by
        have h_sa : k * D - s + s = k * D := Nat.sub_add_cancel hs_le
        calc k * D₁ + k * D₂ + (k * D - s) + s = k * D₁ + k * D₂ + (k * D - s + s) := by ring
          _ = k * D₁ + k * D₂ + k * D := by rw [h_sa]
          _ = k * (D₁ + D₂ + D) := by ring
      calc (n - k) * (D₁ + D₂ + D) + s + (k * D₁ + k * D₂ + (k * D - s))
          = (n - k) * (D₁ + D₂ + D) + (k * D₁ + k * D₂ + (k * D - s) + s) := by ring
        _ = (n - k) * (D₁ + D₂ + D) + k * (D₁ + D₂ + D) := by rw [h_add]
        _ = (D₁ + D₂ + D) * n := by rw [← Nat.add_mul, Nat.sub_add_cancel hk, mul_comm]
    have h3 : (M₁ : AlgebraicClosure ℚ) ^ ((n - k) * (D₁ + D₂ + D) + s) *
        (M₁ : AlgebraicClosure ℚ) ^ (k * D₁ + k * D₂ + (k * D - s)) =
        (M₁ : AlgebraicClosure ℚ) ^ ((D₁ + D₂ + D) * n) := by rw [← pow_add, h_exp_eq]
    have h_target : (D₀ ^ n * d₁ n : AlgebraicClosure ℚ) * (clearedPolyWith T₂ q₂ hr k i).coeff s =
        ((N₁ ^ (n - k) * M₂ ^ (n - k) *
          M₁ ^ ((n - k) * (D₁ + D₂ + D) + s) : ℕ) : AlgebraicClosure ℚ) * F.coeff s := by
      rw [hFs]; simp only [D₀, Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul]
      rw [← h1, ← h2, ← h3]; ring
    rw [Nat.cast_mul, Nat.cast_pow, h_target]; exact (isIntegral_natCast _).mul (hF_int s)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]; exact isIntegral_zero

theorem hasGOperatorBounds_iff_of_rat_eq {r : ℕ} (hr : 0 < r)
    {T₁ T₂ : (AlgebraicClosure ℚ)[X]} {q₁ q₂ : Fin r → (AlgebraicClosure ℚ)[X]}
    (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (hq : ∀ j : Fin r,
      algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ)) (q₁ j) /
          algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ)) T₁ =
        algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ)) (q₂ j) /
          algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ)) T₂) :
    HasGOperatorBounds hr T₁ q₁ ↔ HasGOperatorBounds hr T₂ q₂ :=
  ⟨hasGOperatorBounds_of_rat_eq hr hT₁ hT₂ hq,
    hasGOperatorBounds_of_rat_eq hr hT₂ hT₁ (fun j ↦ (hq j).symm)⟩

theorem isGOperator_iff_exists_clearingPoly {r : ℕ} (hr : 0 < r)
    (p : ℕ → (AlgebraicClosure ℚ)[X]) (hpr : p r ≠ 0) :
    IsGOperator hr p ↔ ∃ (T : (AlgebraicClosure ℚ)[X]) (q : Fin r → (AlgebraicClosure ℚ)[X]),
      T ≠ 0 ∧
      (∀ i : Fin r, algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ)) (q i) =
        algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ)) T *
          (algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ)) (p i) /
            algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ)) (p r))) ∧
      HasGOperatorBounds hr T q := by
  refine ⟨fun hp ↦ ⟨p r, fun i ↦ p i, hpr, fun i ↦ ?_, hp.2⟩, ?_⟩
  · have hpr_rf : algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ)) (p r) ≠ 0 :=
      RatFunc.algebraMap_ne_zero hpr
    field_simp
  · rintro ⟨T, q, hT, hq, hbounds⟩
    refine ⟨hpr, (hasGOperatorBounds_iff_of_rat_eq hr hpr hT fun i ↦ ?_).mpr hbounds⟩
    exact (eq_div_iff (RatFunc.algebraMap_ne_zero hT)).mpr (by rw [hq i, mul_comm])

theorem OrderOnePolyDiffOp.isGOperator_iff_monic_clearing
    (D : OrderOnePolyDiffOp (AlgebraicClosure ℚ)) :
    D.IsGOperator ↔ HasGOperatorBounds Nat.one_pos D.a (fun _ ↦ -D.b) := by
  change D.polyCoeff 1 ≠ 0 ∧
    HasGOperatorBounds Nat.one_pos (D.polyCoeff 1) (fun i : Fin 1 ↦ D.polyCoeff i) ↔ _
  rw [and_iff_right D.polyCoeff_one_ne_zero]
  exact hasGOperatorBounds_iff_of_rat_eq Nat.one_pos D.polyCoeff_one_ne_zero D.ha fun j ↦ by
    fin_cases j; simp only [OrderOnePolyDiffOp.polyCoeff_zero,
      OrderOnePolyDiffOp.polyCoeff_one, map_neg]; ring

end ClearingInvariance

/-! ### 4. Partial fractions and explicit multinomial-binomial formula -/

section FischlerRivoalFormula

section Field

variable {K : Type*} [Field K]

/-- Monic nodal polynomial $a(z) = \prod_{i = 0}^{m - 1} (z - \alpha_i)$. -/
noncomputable def frA {m : ℕ} (α : Fin m → K) : K[X] :=
  ∏ i : Fin m, (Polynomial.X - Polynomial.C (α i))

theorem frA_def {m : ℕ} (α : Fin m → K) :
    frA α = ∏ i : Fin m, (Polynomial.X - Polynomial.C (α i)) := rfl

/-- Zero-order polynomial $b(z) = \gamma \prod_{j = 0}^{m - 2} (z - \beta_j)$. -/
noncomputable def frB {m : ℕ} (β : Fin (m - 1) → K) (γ : K) : K[X] :=
  Polynomial.C γ * ∏ j : Fin (m - 1), (Polynomial.X - Polynomial.C (β j))

theorem frB_def {m : ℕ} (β : Fin (m - 1) → K) (γ : K) :
    frB β γ = Polynomial.C γ * ∏ j : Fin (m - 1), (Polynomial.X - Polynomial.C (β j)) := rfl

/-- Partial-fraction residue $\rho_i = \gamma \frac{\prod_j (\alpha_i - \beta_j)}{\prod_{i' \ne i}
(\alpha_i - \alpha_{i'})}$ of $b(z) / a(z)$ at $z = \alpha_i$. -/
noncomputable def frResidue {m : ℕ} (α : Fin m → K) (β : Fin (m - 1) → K) (γ : K) (i : Fin m) :
    K :=
  γ * (∏ j : Fin (m - 1), (α i - β j)) / (∏ i' ∈ Finset.univ.erase i, (α i - α i'))

theorem frResidue_def {m : ℕ} (α : Fin m → K) (β : Fin (m - 1) → K) (γ : K) (i : Fin m) :
    frResidue α β γ i =
      γ * (∏ j : Fin (m - 1), (α i - β j)) / (∏ i' ∈ Finset.univ.erase i, (α i - α i')) := rfl

theorem frA_ne_zero {m : ℕ} (α : Fin m → K) : frA α ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (α i)

/-- Order-one differential operator $D = -a(z)\partial_z + b(z)$ associated to nodal roots $\alpha$,
numerator roots $\beta$, and scalar $\gamma$. -/
noncomputable def frDiffOp {m : ℕ} (α : Fin m → K) (β : Fin (m - 1) → K) (γ : K) :
    OrderOnePolyDiffOp K where
  a := frA α
  b := frB β γ
  ha := frA_ne_zero α

@[simp] theorem frDiffOp_a {m : ℕ} (α : Fin m → K) (β : Fin (m - 1) → K) (γ : K) :
    (frDiffOp α β γ).a = frA α := rfl

@[simp] theorem frDiffOp_b {m : ℕ} (α : Fin m → K) (β : Fin (m - 1) → K) (γ : K) :
    (frDiffOp α β γ).b = frB β γ := rfl

theorem frB_eq_sum_frResidue_mul_prod_erase {m : ℕ} (hm : 1 ≤ m)
    {α : Fin m → K} (hα : Function.Injective α) (β : Fin (m - 1) → K) (γ : K) :
    frB β γ = ∑ i : Fin m,
      Polynomial.C (frResidue α β γ i) *
        ∏ i' ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α i')) := by
  have h_nodes : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise
      fun i j ↦ IsUnit (α i - α j) :=
    fun i _ j _ hij ↦ IsUnit.mk0 _ (sub_ne_zero.mpr (hα.ne hij))
  refine PaperLib.Polynomial.eq_of_degrees_lt_of_eval_index_eq_of_isUnit_sub Finset.univ h_nodes ?_
    ?_ ?_
  · rw [Finset.card_univ, Fintype.card_fin]
    have h_nat : (frB β γ).natDegree ≤ m - 1 := (Polynomial.natDegree_C_mul_le _ _).trans <| by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (β j)]; simp
    exact (Polynomial.degree_le_natDegree).trans_lt
      (Nat.cast_lt.mpr (Nat.lt_of_le_of_lt h_nat (by omega)))
  · rw [Finset.card_univ, Fintype.card_fin]
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr
      fun i _ ↦ ?_)
    have hdeg_i : (Polynomial.C (frResidue α β γ i) *
        ∏ i' ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α i'))).natDegree ≤ m - 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans <| by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (α j)]
        simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    exact (Polynomial.degree_le_natDegree).trans_lt
      (Nat.cast_lt.mpr (Nat.lt_of_le_of_lt hdeg_i (by omega)))
  · intro i _
    rw [frB_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X]
    rw [Finset.sum_eq_single i]
    · have hden : (∏ i' ∈ Finset.univ.erase i, (α i - α i')) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i' hi' ↦
          sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hi').symm)
      rw [frResidue_def, div_mul_cancel₀ _ hden]
    · intro i₀ _ hi₀
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi₀.symm, Finset.mem_univ i⟩) (sub_self _),
        mul_zero]
    · intro hi_abs; exact absurd (Finset.mem_univ i) hi_abs

theorem frB_div_frA_eq_sum_frResidue {m : ℕ} (hm : 1 ≤ m)
    {α : Fin m → K} (hα : Function.Injective α) (β : Fin (m - 1) → K) (γ : K) :
    algebraMap K[X] (RatFunc K) (frB β γ) / algebraMap K[X] (RatFunc K) (frA α) =
      ∑ i : Fin m, RatFunc.C (frResidue α β γ i) / (RatFunc.X - RatFunc.C (α i)) := by
  rw [frB_eq_sum_frResidue_mul_prod_erase hm hα β γ, map_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← div_eq_mul_inv]
  have h_split : frA α = (Polynomial.X - Polynomial.C (α i)) *
      ∏ i' ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α i')) := by
    rw [frA_def, ← Finset.mul_prod_erase Finset.univ
      (fun j ↦ Polynomial.X - Polynomial.C (α j)) (Finset.mem_univ i)]
  have h1 : algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C (α i)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (α i))
  have h2 : algebraMap K[X] (RatFunc K)
      (∏ i' ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α i'))) ≠ 0 :=
    RatFunc.algebraMap_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero (α j))
  rw [h_split, map_mul, map_mul]
  simp only [map_sub, ← RatFunc.algebraMap_C, RatFunc.algebraMap_X]; field_simp

end Field

section CharZero

variable {K : Type*} [Field K] [CharZero K]

/-- Finite set of multi-indices $c \in \mathbb{N}^m$ with total degree $\sum_i c_i = k$. -/
def multiIndices (m k : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (k + 1)).filter (fun c ↦ ∑ i, c i = k)

@[simp]
theorem mem_multiIndices_iff {m k : ℕ} {c : Fin m → ℕ} :
    c ∈ multiIndices m k ↔ ∑ i, c i = k := by
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  exact fun hc i ↦ hc ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Explicit multinomial-binomial formula for the monic-cleared polynomial $P_k(z) = a(z)^k
g_{k, 0}(z)$. -/
noncomputable def frClearedPolyFormula {m : ℕ} (α : Fin m → K) (β : Fin (m - 1) → K)
    (γ : K) (k : ℕ) : K[X] :=
  ∑ c ∈ multiIndices m k,
    ∏ i : Fin m,
      Polynomial.C (Ring.choose (frResidue α β γ i) (c i)) *
        (Polynomial.X - Polynomial.C (α i)) ^ (k - c i)

theorem frClearedPolyFormula_def {m : ℕ} (α : Fin m → K) (β : Fin (m - 1) → K)
    (γ : K) (k : ℕ) :
    frClearedPolyFormula α β γ k = ∑ c ∈ multiIndices m k,
      ∏ i : Fin m, Polynomial.C (Ring.choose (frResidue α β γ i) (c i)) *
        (Polynomial.X - Polynomial.C (α i)) ^ (k - c i) := rfl

private def multiIndexStepEquiv (m k : ℕ) :
    (↥(multiIndices m k) × Fin m) ≃
      {p : ↥(multiIndices m (k + 1)) × Fin m // 0 < p.1.1 p.2} where
  toFun cj :=
    ⟨(⟨Function.update cj.1.1 cj.2 (cj.1.1 cj.2 + 1), mem_multiIndices_iff.mpr <| by
      have hsum : ∑ x, cj.1.1 x = k := mem_multiIndices_iff.mp cj.1.2
      have hadd := Finset.add_sum_erase Finset.univ cj.1.1 (Finset.mem_univ cj.2)
      rw [Finset.sum_update_of_mem (Finset.mem_univ cj.2), Finset.sdiff_singleton_eq_erase]
      omega⟩, cj.2), by simp⟩
  invFun p :=
    (⟨Function.update p.1.1.1 p.1.2 (p.1.1.1 p.1.2 - 1), mem_multiIndices_iff.mpr <| by
      have hpos : 0 < p.1.1.1 p.1.2 := p.2
      have hsum : ∑ i, p.1.1.1 i = k + 1 := mem_multiIndices_iff.mp p.1.1.2
      have hadd := Finset.add_sum_erase Finset.univ p.1.1.1 (Finset.mem_univ p.1.2)
      rw [Finset.sum_update_of_mem (Finset.mem_univ p.1.2), Finset.sdiff_singleton_eq_erase]
      omega⟩, p.1.2)
  left_inv cj := Prod.ext (Subtype.ext (funext fun i ↦ by by_cases hi : i = cj.2 <;> simp [hi])) rfl
  right_inv p := Subtype.ext (Prod.ext (Subtype.ext (funext fun i ↦ by
    dsimp only
    by_cases hi : i = p.1.2
    · rw [hi, Function.update_self, Function.update_self]; have hpos : 0 < p.1.1.1 p.1.2 := p.2
      omega
    · simp [hi])) rfl)

private lemma natCast_succ_mul_choose_succ (r : K) (n : ℕ) :
    ((n + 1 : ℕ) : K) * Ring.choose r (n + 1) = (r - (n : K)) * Ring.choose r n := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right, Polynomial.smeval_mul]
  simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, smul_eq_mul,
    Nat.factorial_succ, Nat.cast_mul]
  have hn : ((n.factorial : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp; ring

private lemma deriv_inv_X_sub_C_pow (α : K) (c : ℕ) :
    RatFunc.deriv ((RatFunc.X - RatFunc.C α)⁻¹ ^ c) =
      -((c : ℕ) : RatFunc K) * (RatFunc.X - RatFunc.C α)⁻¹ ^ (c + 1) := by
  cases c with
  | zero => simp
  | succ c =>
    have hne : RatFunc.X - RatFunc.C α ≠ 0 := sub_ne_zero.mpr fun h ↦
      Polynomial.X_sub_C_ne_zero α (RatFunc.algebraMap_injective K (by
        rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, h, sub_self, map_zero]))
    rw [RatFunc.deriv_pow, RatFunc.deriv_inv, RatFunc.deriv_sub, RatFunc.deriv_X, RatFunc.deriv_C]
    simp only [sub_zero, inv_pow, neg_div, one_div, Nat.add_sub_cancel]; field_simp; ring

omit [CharZero K] in
private lemma deriv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc K) :
    RatFunc.deriv (∑ i ∈ s, f i) = ∑ i ∈ s, RatFunc.deriv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, RatFunc.deriv_add, ih]

omit [CharZero K] in
private lemma deriv_finset_prod_of_ne_zero {ι : Type*} (s : Finset ι) (f : ι → RatFunc K)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    RatFunc.deriv (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ j ∈ s, RatFunc.deriv (f j) / f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_ne : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, RatFunc.deriv_mul,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]; field_simp

theorem dModCoeff_frDiffOp_eq {m : ℕ} (hm : 1 ≤ m) {α : Fin m → K}
    (hα : Function.Injective α) (β : Fin (m - 1) → K) (γ : K) (k : ℕ) :
    dModCoeff (frDiffOp α β γ).ratCoeffs k 0 =
      ∑ c ∈ multiIndices m k, ∏ i : Fin m,
        RatFunc.C (Ring.choose (frResidue α β γ i) (c i)) *
          (RatFunc.X - RatFunc.C (α i))⁻¹ ^ (c i) := by
  have h_rf_sub : ∀ x : K,
      RatFunc.X - RatFunc.C x = algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C x) :=
    fun x ↦ by rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  induction k with
  | zero =>
    have h0 : multiIndices m 0 = {fun _ ↦ 0} := by
      ext c; simp only [mem_multiIndices_iff, Finset.mem_singleton, funext_iff]
      exact ⟨fun h i ↦ Nat.eq_zero_of_le_zero (h ▸ Finset.single_le_sum
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)), fun h ↦ by simp [h]⟩
    simp [h0]
  | succ k ih =>
    rw [dModCoeff_orderOne_succ, frDiffOp_a, frDiffOp_b,
      frB_div_frA_eq_sum_frResidue hm hα β γ, ih]
    let u : Fin m → RatFunc K := fun i ↦ (RatFunc.X - RatFunc.C (α i))⁻¹
    have hu_ne : ∀ i : Fin m, u i ≠ 0 := fun i ↦ inv_ne_zero (sub_ne_zero.mpr fun h ↦
      Polynomial.X_sub_C_ne_zero (α i) (RatFunc.algebraMap_injective K (by
        rw [← h_rf_sub (α i), h, sub_self, map_zero])))
    let term : (Fin m → ℕ) → RatFunc K := fun c ↦
      ∏ i : Fin m, RatFunc.C (Ring.choose (frResidue α β γ i) (c i)) * u i ^ (c i)
    have h_deriv_term : ∀ c : Fin m → ℕ,
        RatFunc.deriv (term c) = term c * ∑ j : Fin m, -((c j : ℕ) : RatFunc K) * u j := fun c ↦ by
      have h_split : term c = (∏ i : Fin m, RatFunc.C (Ring.choose (frResidue α β γ i) (c i))) *
          (∏ i : Fin m, u i ^ (c i)) := by simp only [term, Finset.prod_mul_distrib]
      have h_const : ∏ i : Fin m, RatFunc.C (Ring.choose (frResidue α β γ i) (c i)) =
          RatFunc.C (∏ i : Fin m, Ring.choose (frResidue α β γ i) (c i)) := by
        simp [← RatFunc.algebraMap_C]
      rw [h_split, h_const, RatFunc.deriv_mul, RatFunc.deriv_C, zero_mul, zero_add,
        deriv_finset_prod_of_ne_zero Finset.univ (fun i ↦ u i ^ (c i))
          (fun i _ ↦ pow_ne_zero _ (hu_ne i))]
      have h_log : ∀ j : Fin m,
          RatFunc.deriv (u j ^ (c j)) / u j ^ (c j) = -((c j : ℕ) : RatFunc K) * u j := fun j ↦ by
        dsimp only [u]; rw [deriv_inv_X_sub_C_pow]
        have hxj : RatFunc.X - RatFunc.C (α j) ≠ 0 := fun h ↦ hu_ne j (by simp [u, h])
        simp only [inv_pow]; field_simp; ring
      have h1 : (∏ i, RatFunc.C (Ring.choose (frResidue α β γ i) (c i))) * ∏ i, u i ^ c i =
          term c := h_split.symm
      rw [Finset.sum_congr rfl fun j _ ↦ h_log j, ← mul_assoc, ← h_const, h1, mul_comm]
    have h_inner : ∀ c : Fin m → ℕ,
        term c * (∑ j : Fin m, -((c j : ℕ) : RatFunc K) * u j) +
          (∑ j : Fin m, RatFunc.C (frResidue α β γ j) / (RatFunc.X - RatFunc.C (α j))) * term c =
        ∑ j : Fin m,
          ((c j + 1 : ℕ) : RatFunc K) * term (Function.update c j (c j + 1)) := fun c ↦ by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h_prod_split : term (Function.update c j (c j + 1)) =
          (RatFunc.C (Ring.choose (frResidue α β γ j) (c j + 1)) * u j ^ (c j + 1)) *
            ∏ i ∈ Finset.univ.erase j,
              RatFunc.C (Ring.choose (frResidue α β γ i) (c i)) * u i ^ (c i) := by
        simp only [term, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          Function.update_self]
        exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
      have h_term_split : term c =
          (RatFunc.C (Ring.choose (frResidue α β γ j) (c j)) * u j ^ (c j)) *
            ∏ i ∈ Finset.univ.erase j,
              RatFunc.C (Ring.choose (frResidue α β γ i) (c i)) * u i ^ (c i) := by
        simp only [term, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have h_choose_rf : RatFunc.C (Ring.choose (frResidue α β γ j) (c j + 1)) *
          ((c j + 1 : ℕ) : RatFunc K) = RatFunc.C (Ring.choose (frResidue α β γ j) (c j)) *
            (RatFunc.C (frResidue α β γ j) - ((c j : ℕ) : RatFunc K)) := by
        have h1 : ((c j + 1 : ℕ) : RatFunc K) = RatFunc.C ((c j + 1 : ℕ) : K) := by
          rw [← RatFunc.algebraMap_C, Polynomial.C_eq_natCast, map_natCast]
        have h2 : ((c j : ℕ) : RatFunc K) = RatFunc.C ((c j : ℕ) : K) := by
          rw [← RatFunc.algebraMap_C, Polynomial.C_eq_natCast, map_natCast]
        rw [h1, h2]; simp only [← RatFunc.algebraMap_C, ← map_sub, ← map_mul]
        exact congrArg (fun x ↦ algebraMap K[X] (RatFunc K) (Polynomial.C x))
          (by rw [mul_comm, natCast_succ_mul_choose_succ]; ring)
      have h_upd : term (Function.update c j (c j + 1)) * ((c j + 1 : ℕ) : RatFunc K) =
          term c * (RatFunc.C (frResidue α β γ j) - ((c j : ℕ) : RatFunc K)) * u j := by
        rw [h_prod_split, h_term_split, pow_succ]
        linear_combination (u j ^ (c j) * u j * ∏ i ∈ Finset.univ.erase j,
          RatFunc.C (Ring.choose (frResidue α β γ i) (c i)) * u i ^ (c i)) * h_choose_rf
      rw [mul_comm ((c j + 1 : ℕ) : RatFunc K), h_upd]; dsimp only [u]; ring
    have h_num : RatFunc.deriv (∑ c ∈ multiIndices m k, term c) +
        (∑ j : Fin m, RatFunc.C (frResidue α β γ j) / (RatFunc.X - RatFunc.C (α j))) *
          (∑ c ∈ multiIndices m k, term c) =
        ((k + 1 : ℕ) : RatFunc K) * ∑ c' ∈ multiIndices m (k + 1), term c' := by
      rw [deriv_finset_sum, Finset.sum_congr rfl fun c _ ↦ h_deriv_term c,
        Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun c _ ↦ h_inner c,
        ← Finset.sum_coe_sort (multiIndices m k), ← Fintype.sum_prod_type']
      rw [Fintype.sum_equiv (multiIndexStepEquiv m k)
        (fun x : ↥(multiIndices m k) × Fin m ↦
          ((x.1.1 x.2 + 1 : ℕ) : RatFunc K) * term (Function.update x.1.1 x.2 (x.1.1 x.2 + 1)))
        (fun y : {p : ↥(multiIndices m (k + 1)) × Fin m // 0 < p.1.1 p.2} ↦
          ((y.1.1.1 y.1.2 : ℕ) : RatFunc K) * term y.1.1.1)
        (fun x ↦ by simp [multiIndexStepEquiv])]
      have h_sub_sum : (∑ y : {p : ↥(multiIndices m (k + 1)) × Fin m // 0 < p.1.1 p.2},
          ((y.1.1.1 y.1.2 : ℕ) : RatFunc K) * term y.1.1.1) =
          ∑ p : ↥(multiIndices m (k + 1)) × Fin m,
            ((p.1.1 p.2 : ℕ) : RatFunc K) * term p.1.1 := by
        rw [← Fintype.sum_subtype_add_sum_subtype
          (fun p : ↥(multiIndices m (k + 1)) × Fin m ↦ 0 < p.1.1 p.2)
          (fun p ↦ ((p.1.1 p.2 : ℕ) : RatFunc K) * term p.1.1)]
        have h_zero : (∑ y : {p : ↥(multiIndices m (k + 1)) × Fin m // ¬ 0 < p.1.1 p.2},
            ((y.1.1.1 y.1.2 : ℕ) : RatFunc K) * term y.1.1.1) = 0 :=
          Finset.sum_eq_zero fun y _ ↦ by
            have hy0 : y.1.1.1 y.1.2 = 0 := Nat.eq_zero_of_not_pos y.2
            simp [hy0]
        rw [h_zero, add_zero]
      rw [h_sub_sum, Fintype.sum_prod_type, ← Finset.sum_coe_sort (multiIndices m (k + 1)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_; dsimp only
      rw [← Finset.sum_mul, ← Nat.cast_sum, mem_multiIndices_iff.mp c'.2]
    rw [h_num]; exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))

theorem clearedPolyWith_frDiffOp_eq {m : ℕ} (hm : 1 ≤ m) {α : Fin m → K}
    (hα : Function.Injective α) (β : Fin (m - 1) → K) (γ : K) (k : ℕ) :
    clearedPolyWith (frA α) (fun _ ↦ -frB β γ) Nat.one_pos k 0 = frClearedPolyFormula α β γ k := by
  apply RatFunc.algebraMap_injective K
  have h_rf_sub : ∀ x : K,
      RatFunc.X - RatFunc.C x = algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C x) :=
    fun x ↦ by rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have h_rat : (fun j : Fin 1 ↦
      algebraMap K[X] (RatFunc K) ((-frB β γ)) / algebraMap K[X] (RatFunc K) (frA α)) =
      (frDiffOp α β γ).ratCoeffs := by ext j; fin_cases j; simp [map_neg, neg_div]
  rw [algebraMap_clearedPolyWith (frA α) (fun _ ↦ -frB β γ) Nat.one_pos (frA_ne_zero α) k 0,
    h_rat, dModCoeff_frDiffOp_eq hm hα β γ k, frClearedPolyFormula_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have h_frA_pow : algebraMap K[X] (RatFunc K) (frA α ^ k) =
      ∏ i : Fin m, algebraMap K[X] (RatFunc K) ((Polynomial.X - Polynomial.C (α i)) ^ k) := by
    rw [frA_def, ← Finset.prod_pow]; simp only [map_prod]
  rw [h_frA_pow, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hci : c i ≤ k :=
    mem_multiIndices_iff.mp hc ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have h_pow_split : (Polynomial.X - Polynomial.C (α i)) ^ k =
      (Polynomial.X - Polynomial.C (α i)) ^ (k - c i) *
        (Polynomial.X - Polynomial.C (α i)) ^ (c i) := by rw [← pow_add, Nat.sub_add_cancel hci]
  have h_ne : RatFunc.X - RatFunc.C (α i) ≠ 0 := fun h ↦
    Polynomial.X_sub_C_ne_zero (α i) (RatFunc.algebraMap_injective K (by
      rw [← h_rf_sub (α i), h, map_zero]))
  rw [h_pow_split, map_mul, map_mul, map_pow, map_pow, ← h_rf_sub (α i), RatFunc.algebraMap_C,
    inv_pow]
  field_simp

theorem clearedPoly_frDiffOp_eq {m : ℕ} (hm : 1 ≤ m) {α : Fin m → K}
    (hα : Function.Injective α) (β : Fin (m - 1) → K) (γ : K) (k : ℕ) :
    clearedPoly (frDiffOp α β γ).polyCoeff Nat.one_pos k 0 =
      (-1 : K[X]) ^ k * frClearedPolyFormula α β γ k := by
  rw [(frDiffOp α β γ).clearedPoly_eq_neg_one_pow_mul k, frDiffOp_a, frDiffOp_b,
    clearedPolyWith_frDiffOp_eq hm hα β γ k]

omit [CharZero K] in
theorem eval_derivative_frA {m : ℕ} (α : Fin m → K) (i : Fin m) :
    (frA α).derivative.eval (α i) = ∏ i' ∈ Finset.univ.erase i, (α i - α i') := by
  rw [frA_def, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum, Finset.sum_eq_single i]
  · simp [Polynomial.eval_prod]
  · intro j _ hj
    simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ i⟩) (sub_self _),
      zero_mul]
  · intro hi_abs; exact absurd (Finset.mem_univ i) hi_abs

theorem eval_frClearedPolyFormula {m : ℕ} (α : Fin m → K) (β : Fin (m - 1) → K)
    (γ : K) (k : ℕ) (i : Fin m) :
    (frClearedPolyFormula α β γ k).eval (α i) =
      (frA α).derivative.eval (α i) ^ k * Ring.choose (frResidue α β γ i) k := by
  classical
  rw [frClearedPolyFormula_def, Polynomial.eval_finsetSum]
  let c₀ : Fin m → ℕ := fun x ↦ if x = i then k else 0
  have hc₀_mem : c₀ ∈ multiIndices m k := by rw [mem_multiIndices_iff]; simp [c₀]
  rw [Finset.sum_eq_single c₀]
  · simp only [Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, c₀, ↓reduceIte, Nat.sub_self, pow_zero, mul_one,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have h_erase : (∏ x ∈ Finset.univ.erase i,
        Ring.choose (frResidue α β γ x) (if x = i then k else 0) *
          (α i - α x) ^ (k - if x = i then k else 0)) =
        ∏ x ∈ Finset.univ.erase i, (α i - α x) ^ k :=
      Finset.prod_congr rfl fun x hx ↦ by
        have hxi : x ≠ i := Finset.ne_of_mem_erase hx
        simp [hxi]
    rw [h_erase, Finset.prod_pow, eval_derivative_frA]; ring
  · intro c hc hne
    have hci_lt : c i < k := by
      have hle : c i ≤ k := mem_multiIndices_iff.mp hc ▸
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      by_contra hge
      have hci_eq : c i = k := by omega
      apply hne; ext j
      rcases eq_or_ne j i with rfl | hj
      · simp [c₀, hci_eq]
      · have hsum : ∑ x, c x = k := mem_multiIndices_iff.mp hc
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hsum
        have hj_le : c j ≤ ∑ x ∈ Finset.univ.erase i, c x :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        have hcj0 : c j = 0 := by omega
        simp [c₀, hj, hcj0]
    simp only [Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [zero_pow (Nat.sub_ne_zero_of_lt hci_lt)])
  · intro hc₀_abs; exact absurd hc₀_mem hc₀_abs

theorem eval_clearedPoly_frDiffOp {m : ℕ} (hm : 1 ≤ m) {α : Fin m → K}
    (hα : Function.Injective α) (β : Fin (m - 1) → K) (γ : K) (k : ℕ) (i : Fin m) :
    (clearedPoly (frDiffOp α β γ).polyCoeff Nat.one_pos k 0).eval (α i) =
      (-1 : K) ^ k * (frA α).derivative.eval (α i) ^ k * Ring.choose (frResidue α β γ i) k := by
  rw [clearedPoly_frDiffOp_eq hm hα β γ k, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_neg, Polynomial.eval_one, eval_frClearedPolyFormula, mul_assoc]

end CharZero

end FischlerRivoalFormula

end GOperator
