/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Analysis.SpecialFunctions.ConfluentHypergeometric
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiLaguerreHermiteAPI.ClassicalRodriguesNorms
import PaperLib.Analysis.SpecialFunctions.GeneralizedHypergeometricPFq.PochhammerGaussSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Terminating
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gauss Contiguous Relations, Pfaff–Euler Transformations, and Kummer Confluent Theory

This module provides a unified, self-contained development in
`PaperLib.Analysis.ClassicalOrthogHypergeom` of hypergeometric recurrence, transformation, and
orthogonal-polynomial identities under standard Lean axioms:

1. **All 15 Gauss three-term contiguous relations** among `₂F₁(a, b; c; z)` and every unordered pair
   from `F(a ± 1)`, `F(b ± 1)`, `F(c ± 1)` on `‖z‖ < 1`, proved uniformly from a single power-series
   coefficient lemma without dividing by `a`, `b`, `a - 1`, or `b - 1`.
2. **Pfaff and Euler transformations and Gauss's continued-fraction recurrence**, exposing
   `ordinaryHypergeometric_pfaff_{left,right}{,_of_re_lt_half}`,
   `ordinaryHypergeometric_euler_transform_{complex,real}`, and
   `ordinaryHypergeometric_gaussCF_{sub,ratio}`, packaged in `gauss2F1_contiguous_and_pfaffEuler`.
3. **Kummer's confluent ODE, first transformation, and Laguerre/Jacobi identities**, exposing
   `confluentHypergeometric_ode`, `confluentHypergeometric_first_transform{,_real}`,
   `genLaguerre_eval_eq_confluentHypergeometric_{complex,real,real_to_complex}`,
   `genLaguerre_eval_eq_ascPochhammer_div_fact_mul_confluent_complex`,
   `jacobiOrthogPoly_eval_eq_ordinaryHypergeometric{,_real_of_gt_neg_one}`, and
   `kummer1F1_firstTransform_laguerreJacobi_eq`.
-/

public section

namespace PaperLib.Analysis.ClassicalOrthogHypergeom

open _root_.Analysis.ClassicalOrthogHypergeom
open scoped Hypergeometric

section ContiguousHelpers

/-- Symmetry `₂F₁(a, b; c; z) = ₂F₁(b, a; c; z)` in the two upper parameters. -/
private lemma ordinaryHypergeometric_symm {𝕂 : Type*} [RCLike 𝕂] (a b c z : 𝕂) :
    ₂F₁ a b c z = ₂F₁ b a c z := by
  change (ordinaryHypergeometricSeries 𝕂 a b c).sum z =
    (ordinaryHypergeometricSeries 𝕂 b a c).sum z
  rw [ordinaryHypergeometricSeries_symm]

/-- Power-series `HasSum` for `₂F₁(a, b; c; z)` on the open unit disk `‖z‖ < 1`. -/
private lemma hasSum_ordinaryHypergeometric {𝕂 : Type*} [RCLike 𝕂]
    (a b c : 𝕂) {z : 𝕂} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n * z ^ n) (₂F₁ a b c z) := by
  have hrad : (1 : ENNReal) ≤ (ordinaryHypergeometricSeries 𝕂 a b c).radius := by
    by_cases ha : ∃ k : ℕ, (k : 𝕂) = -a
    · obtain ⟨k, hk⟩ := ha
      rw [show a = -(k : 𝕂) by linear_combination -hk.symm,
        ordinaryHypergeometric_radius_top_of_neg_nat₁]; exact le_top
    · by_cases hb : ∃ k : ℕ, (k : 𝕂) = -b
      · obtain ⟨k, hk⟩ := hb
        rw [show b = -(k : 𝕂) by linear_combination -hk.symm,
          ordinaryHypergeometric_radius_top_of_neg_nat₂]; exact le_top
      · by_cases hc : ∃ k : ℕ, (k : 𝕂) = -c
        · obtain ⟨k, hk⟩ := hc
          rw [show c = -(k : 𝕂) by linear_combination -hk.symm,
            ordinaryHypergeometric_radius_top_of_neg_nat₃]; exact le_top
        · push Not at ha hb hc
          rw [ordinaryHypergeometricSeries_radius_eq_one 𝕂 a b c fun k ↦ ⟨ha k, hb k, hc k⟩]
  have hmem : z ∈ Metric.eball (0 : 𝕂) (ordinaryHypergeometricSeries 𝕂 a b c).radius := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact lt_of_lt_of_le (ENNReal.coe_lt_one_iff.mpr (NNReal.coe_lt_coe.mp hz)) hrad
  refine ((ordinaryHypergeometricSeries 𝕂 a b c).hasSum hmem).congr_fun fun n ↦ ?_
  simpa [ordinaryHypergeometricCoefficient, smul_eq_mul] using
    (ordinaryHypergeometricSeries_apply_eq a b c z n).symm

/-- Convert `∀ n : ℕ, c ≠ -(n : 𝕂)` to the shifted form `∀ n : ℕ, c + n ≠ 0`. -/
private lemma add_natCast_ne_zero_of_ne_neg {𝕂 : Type*} [Ring 𝕂] {c : 𝕂}
    (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) : ∀ n : ℕ, c + (n : 𝕂) ≠ 0 :=
  fun n h ↦ hc n (eq_neg_of_add_eq_zero_left h)

/-- The ascending Pochhammer symbol `(c)_n` is nonzero whenever `c` avoids `-ℕ`. -/
private lemma ascPochhammer_eval_ne_zero {𝕂 : Type*} [Field 𝕂] {c : 𝕂}
    (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (n : ℕ) : (ascPochhammer 𝕂 n).eval c ≠ 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]
    exact mul_ne_zero ih (add_natCast_ne_zero_of_ne_neg hc k)

/-- The ascending Pochhammer symbol `(c - 1)_n` is nonzero whenever `c ∉ -ℕ` and `c ≠ 1`. -/
private lemma ascPochhammer_eval_sub_one_ne_zero {𝕂 : Type*} [Field 𝕂] {c : 𝕂}
    (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (hc1 : c ≠ 1) (n : ℕ) :
    (ascPochhammer 𝕂 n).eval (c - 1) ≠ 0 := by
  refine ascPochhammer_eval_ne_zero (fun k hk ↦ ?_) n
  cases k with
  | zero => simp only [Nat.cast_zero, neg_zero] at hk; exact hc1 (sub_eq_zero.mp hk)
  | succ m => exact hc m (by push_cast at hk; linear_combination hk)

/-- The ascending Pochhammer symbol `(c + 1)_n` is nonzero whenever `c ∉ -ℕ`. -/
private lemma ascPochhammer_eval_add_one_ne_zero {𝕂 : Type*} [Field 𝕂] {c : 𝕂}
    (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (n : ℕ) :
    (ascPochhammer 𝕂 n).eval (c + 1) ≠ 0 :=
  ascPochhammer_eval_ne_zero (fun k hk ↦ hc (k + 1) (by push_cast; linear_combination hk)) n

/-- Right-shift Pochhammer identity `(a)_{k+1} = (a)_k * (a + k)`. -/
private lemma ascPochhammer_eval_succ_right {𝕂 : Type*} [CommRing 𝕂] (a : 𝕂) (k : ℕ) :
    (ascPochhammer 𝕂 (k + 1)).eval a = (ascPochhammer 𝕂 k).eval a * (a + k) := by
  rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast]

/-- Left-shift Pochhammer identity `(a)_{k+1} = a * (a + 1)_k`. -/
private lemma ascPochhammer_eval_succ_left {𝕂 : Type*} [CommRing 𝕂] (a : 𝕂) (k : ℕ) :
    (ascPochhammer 𝕂 (k + 1)).eval a = a * (ascPochhammer 𝕂 k).eval (a + 1) := by
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

/-- Shifted-down Pochhammer identity `(a - 1)_{k+1} = (a - 1) * (a)_k`. -/
private lemma ascPochhammer_eval_sub_one_succ {𝕂 : Type*} [CommRing 𝕂] (a : 𝕂) (k : ℕ) :
    (ascPochhammer 𝕂 (k + 1)).eval (a - 1) = (a - 1) * (ascPochhammer 𝕂 k).eval a := by
  simpa [sub_add_cancel] using ascPochhammer_eval_succ_left (a - 1) k

/-- Double-shift Pochhammer identity `a * (a + 1)_{k+1} = (a)_k * (a + k) * (a + k + 1)`. -/
private lemma mul_ascPochhammer_eval_add_one_succ {𝕂 : Type*} [CommRing 𝕂] (a : 𝕂) (k : ℕ) :
    a * (ascPochhammer 𝕂 (k + 1)).eval (a + 1) =
      (ascPochhammer 𝕂 k).eval a * (a + k) * (a + k + 1) := by
  rw [ascPochhammer_eval_succ_right, ← mul_assoc, ← ascPochhammer_eval_succ_left,
    ascPochhammer_eval_succ_right]; ring

/-- Common base factor for `(k + 1)`-st Taylor coefficients in contiguous relations:
`P(a, b, c, k) = (a)_k (b)_k / ((c)_{k+1} (k + 1)!)`. -/
private noncomputable def contigBase {𝕂 : Type*} [Field 𝕂] (a b c : 𝕂) (k : ℕ) : 𝕂 :=
  (ascPochhammer 𝕂 k).eval a * (ascPochhammer 𝕂 k).eval b /
    ((ascPochhammer 𝕂 (k + 1)).eval c * ((k + 1).factorial : 𝕂))

private lemma coeff_succ_eq_contigBase {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂] (a b c : 𝕂) (k : ℕ) :
    ordinaryHypergeometricCoefficient a b c (k + 1) = (a + k) * (b + k) * contigBase a b c k := by
  simp only [ordinaryHypergeometricCoefficient, contigBase]
  rw [ascPochhammer_eval_succ_right a k, ascPochhammer_eval_succ_right b k, div_eq_mul_inv, mul_inv]
  ring

private lemma coeff_eq_contigBase {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂] (a b : 𝕂) {c : 𝕂}
    (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (k : ℕ) :
    ordinaryHypergeometricCoefficient a b c k = ((k : 𝕂) + 1) * (c + k) * contigBase a b c k := by
  have hc_k := ascPochhammer_eval_ne_zero hc k
  have hc_sk := add_natCast_ne_zero_of_ne_neg hc k
  have hk_fac : (k.factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : 𝕂) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  simp only [ordinaryHypergeometricCoefficient, contigBase, ascPochhammer_eval_succ_right,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hc_k, hc_sk, hk_fac, hk1]

private lemma mul_coeff_a_succ_succ_eq_contigBase {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
    (a b c : 𝕂) (k : ℕ) :
    a * ordinaryHypergeometricCoefficient (a + 1) b c (k + 1) =
      (a + k + 1) * (a + k) * (b + k) * contigBase a b c k := by
  simp only [ordinaryHypergeometricCoefficient, contigBase]
  rw [ascPochhammer_eval_succ_right b k, div_eq_mul_inv, mul_inv]
  linear_combination ((ascPochhammer 𝕂 k).eval b * (b + k) *
    (((ascPochhammer 𝕂 (k + 1)).eval c)⁻¹ * ((k + 1).factorial : 𝕂)⁻¹)) *
    mul_ascPochhammer_eval_add_one_succ a k

private lemma mul_coeff_a_succ_eq_contigBase {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
    (a b : 𝕂) {c : 𝕂} (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (k : ℕ) :
    a * ordinaryHypergeometricCoefficient (a + 1) b c k =
      (a + k) * (c + k) * ((k : 𝕂) + 1) * contigBase a b c k := by
  have hc_k := ascPochhammer_eval_ne_zero hc k
  have hc_sk := add_natCast_ne_zero_of_ne_neg hc k
  have hk_fac : (k.factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : 𝕂) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have ha : a * (ascPochhammer 𝕂 k).eval (a + 1) = (ascPochhammer 𝕂 k).eval a * (a + k) := by
    rw [← ascPochhammer_eval_succ_left, ascPochhammer_eval_succ_right]
  simp only [ordinaryHypergeometricCoefficient, contigBase, ascPochhammer_eval_succ_right,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [show a * ((k.factorial : 𝕂)⁻¹ * (ascPochhammer 𝕂 k).eval (a + 1) *
      (ascPochhammer 𝕂 k).eval b * ((ascPochhammer 𝕂 k).eval c)⁻¹) =
      (a * (ascPochhammer 𝕂 k).eval (a + 1)) * (k.factorial : 𝕂)⁻¹ *
      (ascPochhammer 𝕂 k).eval b * ((ascPochhammer 𝕂 k).eval c)⁻¹ by ring, ha]
  field_simp [hc_k, hc_sk, hk_fac, hk1]

private lemma coeff_a_pred_succ_eq_contigBase {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
    (a b c : 𝕂) (k : ℕ) :
    ordinaryHypergeometricCoefficient (a - 1) b c (k + 1) =
      (a - 1) * (b + k) * contigBase a b c k := by
  simp only [ordinaryHypergeometricCoefficient, contigBase]
  rw [ascPochhammer_eval_sub_one_succ a k, ascPochhammer_eval_succ_right b k, div_eq_mul_inv,
    mul_inv]; ring

private lemma mul_coeff_b_succ_succ_eq_contigBase {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
    (a b c : 𝕂) (k : ℕ) :
    b * ordinaryHypergeometricCoefficient a (b + 1) c (k + 1) =
      (a + k) * (b + k) * (b + k + 1) * contigBase a b c k := by
  have h := mul_coeff_a_succ_succ_eq_contigBase b a c k
  rw [show ordinaryHypergeometricCoefficient a (b + 1) c (k + 1) =
      ordinaryHypergeometricCoefficient (b + 1) a c (k + 1) by
    simp only [ordinaryHypergeometricCoefficient]; ring, h,
    show contigBase b a c k = contigBase a b c k by simp only [contigBase]; ring]; ring

private lemma coeff_b_pred_succ_eq_contigBase {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
    (a b c : 𝕂) (k : ℕ) :
    ordinaryHypergeometricCoefficient a (b - 1) c (k + 1) =
      (a + k) * (b - 1) * contigBase a b c k := by
  have h := coeff_a_pred_succ_eq_contigBase b a c k
  rw [show ordinaryHypergeometricCoefficient a (b - 1) c (k + 1) =
      ordinaryHypergeometricCoefficient (b - 1) a c (k + 1) by
    simp only [ordinaryHypergeometricCoefficient]; ring, h,
    show contigBase b a c k = contigBase a b c k by simp only [contigBase]; ring]; ring

private lemma coeff_c_succ_eq_contigBase {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
    (a b : 𝕂) {c : 𝕂} (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (k : ℕ) :
    ordinaryHypergeometricCoefficient a b (c + 1) k = c * ((k : 𝕂) + 1) * contigBase a b c k := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc_k := ascPochhammer_eval_add_one_ne_zero hc k
  have hk_fac : (k.factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : 𝕂) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  simp only [ordinaryHypergeometricCoefficient, contigBase, ascPochhammer_eval_succ_left,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hc0, hc_k, hk_fac, hk1]

private lemma mul_coeff_c_pred_succ_eq_contigBase {𝕂 : Type*} [Field 𝕂]
    (a b : 𝕂) {c : 𝕂} (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (hc1 : c ≠ 1) (k : ℕ) :
    (c - 1) * ordinaryHypergeometricCoefficient a b (c - 1) (k + 1) =
      (a + k) * (b + k) * (c + k) * contigBase a b c k := by
  have hc_k := ascPochhammer_eval_ne_zero hc k
  have hc_sk := add_natCast_ne_zero_of_ne_neg hc k
  have hc1' : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  simp only [ordinaryHypergeometricCoefficient, contigBase]
  rw [ascPochhammer_eval_sub_one_succ c k, ascPochhammer_eval_succ_right a k,
    ascPochhammer_eval_succ_right b k, ascPochhammer_eval_succ_right c k]
  field_simp [hc_k, hc_sk, hc1']

private lemma mul_coeff_c_pred_eq_contigBase {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
    (a b : 𝕂) {c : 𝕂} (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (hc1 : c ≠ 1) (k : ℕ) :
    (c - 1) * ordinaryHypergeometricCoefficient a b (c - 1) k =
      ((k : 𝕂) + 1) * (c + k) * (c + k - 1) * contigBase a b c k := by
  have hc_k := ascPochhammer_eval_ne_zero hc k
  have hc_sk := add_natCast_ne_zero_of_ne_neg hc k
  have hc_mk := ascPochhammer_eval_sub_one_ne_zero hc hc1 k
  have hk_fac : (k.factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : 𝕂) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hrel : (c - 1) * ((ascPochhammer 𝕂 k).eval (c - 1))⁻¹ =
      (c + k - 1) * ((ascPochhammer 𝕂 k).eval c)⁻¹ := by
    have h1 := ascPochhammer_eval_succ_right (c - 1) k
    rw [show c - 1 + (k : 𝕂) = c + k - 1 by ring] at h1
    field_simp [hc_k, hc_mk]; exact (ascPochhammer_eval_sub_one_succ c k).symm.trans h1
  simp only [ordinaryHypergeometricCoefficient, contigBase, ascPochhammer_eval_succ_right,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [show (c - 1) * ((k.factorial : 𝕂)⁻¹ * (ascPochhammer 𝕂 k).eval a *
      (ascPochhammer 𝕂 k).eval b * ((ascPochhammer 𝕂 k).eval (c - 1))⁻¹) =
      ((c - 1) * ((ascPochhammer 𝕂 k).eval (c - 1))⁻¹) *
      ((k.factorial : 𝕂)⁻¹ * (ascPochhammer 𝕂 k).eval a * (ascPochhammer 𝕂 k).eval b) by ring,
    hrel]
  field_simp [hc_k, hc_sk, hk_fac, hk1]

/-- Generic power-series vanishing criterion for three-term linear relations
`(A₀ + A₁ z) F(a₀, b₀; c₀; z) + (B₀ + B₁ z) F(a₁, b₁; c₁; z) + (C₀ + C₁ z) F(a₂, b₂; c₂; z) = 0`
on the open unit disk `‖z‖ < 1`. -/
private lemma contiguous_three_term_eq_zero {𝕂 : Type*} [RCLike 𝕂]
    {a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ z : 𝕂} (hz : ‖z‖ < 1) {A₀ A₁ B₀ B₁ C₀ C₁ : 𝕂}
    (h0 : A₀ + B₀ + C₀ = 0)
    (hsucc : ∀ k : ℕ,
      A₀ * ordinaryHypergeometricCoefficient a₀ b₀ c₀ (k + 1) +
        A₁ * ordinaryHypergeometricCoefficient a₀ b₀ c₀ k +
      B₀ * ordinaryHypergeometricCoefficient a₁ b₁ c₁ (k + 1) +
        B₁ * ordinaryHypergeometricCoefficient a₁ b₁ c₁ k +
      C₀ * ordinaryHypergeometricCoefficient a₂ b₂ c₂ (k + 1) +
        C₁ * ordinaryHypergeometricCoefficient a₂ b₂ c₂ k = 0) :
    (A₀ + A₁ * z) * ₂F₁ a₀ b₀ c₀ z +
      (B₀ + B₁ * z) * ₂F₁ a₁ b₁ c₁ z +
      (C₀ + C₁ * z) * ₂F₁ a₂ b₂ c₂ z = 0 := by
  have hF0 := hasSum_ordinaryHypergeometric a₀ b₀ c₀ hz
  have hF1 := hasSum_ordinaryHypergeometric a₁ b₁ c₁ hz
  have hF2 := hasSum_ordinaryHypergeometric a₂ b₂ c₂ hz
  have hs0 : HasSum (fun n : ℕ ↦ (A₀ * ordinaryHypergeometricCoefficient a₀ b₀ c₀ n +
        B₀ * ordinaryHypergeometricCoefficient a₁ b₁ c₁ n +
        C₀ * ordinaryHypergeometricCoefficient a₂ b₂ c₂ n) * z ^ n)
      (A₀ * ₂F₁ a₀ b₀ c₀ z + B₀ * ₂F₁ a₁ b₁ c₁ z + C₀ * ₂F₁ a₂ b₂ c₂ z) :=
    (((hF0.mul_left A₀).add (hF1.mul_left B₀)).add (hF2.mul_left C₀)).congr_fun fun _ ↦ by ring
  have hs1 : HasSum (fun n : ℕ ↦ (A₁ * ordinaryHypergeometricCoefficient a₀ b₀ c₀ n +
        B₁ * ordinaryHypergeometricCoefficient a₁ b₁ c₁ n +
        C₁ * ordinaryHypergeometricCoefficient a₂ b₂ c₂ n) * z ^ (n + 1))
      (A₁ * z * ₂F₁ a₀ b₀ c₀ z + B₁ * z * ₂F₁ a₁ b₁ c₁ z + C₁ * z * ₂F₁ a₂ b₂ c₂ z) :=
    (((hF0.mul_left (A₁ * z)).add (hF1.mul_left (B₁ * z))).add
      (hF2.mul_left (C₁ * z))).congr_fun fun _ ↦ by rw [pow_succ']; ring
  have hs0_shift : HasSum (fun k : ℕ ↦ (A₀ * ordinaryHypergeometricCoefficient a₀ b₀ c₀ (k + 1) +
        B₀ * ordinaryHypergeometricCoefficient a₁ b₁ c₁ (k + 1) +
        C₀ * ordinaryHypergeometricCoefficient a₂ b₂ c₂ (k + 1)) * z ^ (k + 1))
      (A₀ * ₂F₁ a₀ b₀ c₀ z + B₀ * ₂F₁ a₁ b₁ c₁ z + C₀ * ₂F₁ a₂ b₂ c₂ z) := by
    have hzero : A₀ * ordinaryHypergeometricCoefficient a₀ b₀ c₀ 0 +
        B₀ * ordinaryHypergeometricCoefficient a₁ b₁ c₁ 0 +
        C₀ * ordinaryHypergeometricCoefficient a₂ b₂ c₂ 0 = 0 := by
      simp [ordinaryHypergeometricCoefficient, h0]
    simpa [Finset.sum_range_one, hzero] using (hasSum_nat_add_iff' 1).mpr hs0
  have htot := (hs0_shift.add hs1).congr_fun (g := fun _ ↦ (0 : 𝕂)) fun k ↦ by
    linear_combination -(z ^ (k + 1)) * hsucc k
  linear_combination htot.unique hasSum_zero

end ContiguousHelpers

section GaussContiguousRelations

/-! ### All 15 Gauss three-term contiguous relations -/

/-- Gauss contiguous relation 1 (`{a+, a-}`):
`(c - 2a - (b - a)z) F(a, b; c; z) + a(1 - z) F(a + 1, b; c; z) - (c - a) F(a - 1, b; c; z) = 0`.
-/
theorem ordinaryHypergeometric_contiguous_a_plus_a_minus {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c z : 𝕂} (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (hz : ‖z‖ < 1) :
    (c - 2 * a - (b - a) * z) * ₂F₁ a b c z +
      a * (1 - z) * ₂F₁ (a + 1) b c z - (c - a) * ₂F₁ (a - 1) b c z = 0 := by
  have h := contiguous_three_term_eq_zero (a₀ := a) (b₀ := b) (c₀ := c)
    (a₁ := a + 1) (b₁ := b) (c₁ := c) (a₂ := a - 1) (b₂ := b) (c₂ := c)
    (A₀ := c - 2 * a) (A₁ := -(b - a)) (B₀ := a) (B₁ := -a) (C₀ := -(c - a)) (C₁ := 0) hz
    (by ring) fun k ↦ by
      rw [coeff_succ_eq_contigBase a b c k, coeff_eq_contigBase a b hc k,
        mul_coeff_a_succ_succ_eq_contigBase a b c k,
        show -a * ordinaryHypergeometricCoefficient (a + 1) b c k =
          -(a * ordinaryHypergeometricCoefficient (a + 1) b c k) by ring,
        mul_coeff_a_succ_eq_contigBase a b hc k, coeff_a_pred_succ_eq_contigBase a b c k]
      ring
  linear_combination h

/-- Gauss contiguous relation 2 (`{a+, b+}`):
`(b - a) F(a, b; c; z) + a F(a + 1, b; c; z) - b F(a, b + 1; c; z) = 0`. -/
theorem ordinaryHypergeometric_contiguous_a_plus_b_plus {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c z : 𝕂} (_hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (hz : ‖z‖ < 1) :
    (b - a) * ₂F₁ a b c z + a * ₂F₁ (a + 1) b c z - b * ₂F₁ a (b + 1) c z = 0 := by
  have h := contiguous_three_term_eq_zero (a₀ := a) (b₀ := b) (c₀ := c)
    (a₁ := a + 1) (b₁ := b) (c₁ := c) (a₂ := a) (b₂ := b + 1) (c₂ := c)
    (A₀ := b - a) (A₁ := 0) (B₀ := a) (B₁ := 0) (C₀ := -b) (C₁ := 0) hz
    (by ring) fun k ↦ by
      rw [coeff_succ_eq_contigBase a b c k, mul_coeff_a_succ_succ_eq_contigBase a b c k,
        show -b * ordinaryHypergeometricCoefficient a (b + 1) c (k + 1) =
          -(b * ordinaryHypergeometricCoefficient a (b + 1) c (k + 1)) by ring,
        mul_coeff_b_succ_succ_eq_contigBase a b c k]
      ring
  linear_combination h

/-- Gauss contiguous relation 3 (`{a+, b-}`):
`(c - a - b) F(a, b; c; z) + a(1 - z) F(a + 1, b; c; z) - (c - b) F(a, b - 1; c; z) = 0`. -/
theorem ordinaryHypergeometric_contiguous_a_plus_b_minus {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c z : 𝕂} (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (hz : ‖z‖ < 1) :
    (c - a - b) * ₂F₁ a b c z + a * (1 - z) * ₂F₁ (a + 1) b c z -
      (c - b) * ₂F₁ a (b - 1) c z = 0 := by
  have h := contiguous_three_term_eq_zero (a₀ := a) (b₀ := b) (c₀ := c)
    (a₁ := a + 1) (b₁ := b) (c₁ := c) (a₂ := a) (b₂ := b - 1) (c₂ := c)
    (A₀ := c - a - b) (A₁ := 0) (B₀ := a) (B₁ := -a) (C₀ := -(c - b)) (C₁ := 0) hz
    (by ring) fun k ↦ by
      rw [coeff_succ_eq_contigBase a b c k, mul_coeff_a_succ_succ_eq_contigBase a b c k,
        show -a * ordinaryHypergeometricCoefficient (a + 1) b c k =
          -(a * ordinaryHypergeometricCoefficient (a + 1) b c k) by ring,
        mul_coeff_a_succ_eq_contigBase a b hc k, coeff_b_pred_succ_eq_contigBase a b c k]
      ring
  linear_combination h

/-- Gauss contiguous relation 4 (`{a+, c+}`):
`c(a - (c - b)z) F(a, b; c; z) - ac(1 - z) F(a + 1, b; c; z)`
`+ (c - a)(c - b)z F(a, b; c + 1; z) = 0`. -/
theorem ordinaryHypergeometric_contiguous_a_plus_c_plus {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c z : 𝕂} (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (hz : ‖z‖ < 1) :
    c * (a - (c - b) * z) * ₂F₁ a b c z - a * c * (1 - z) * ₂F₁ (a + 1) b c z +
      (c - a) * (c - b) * z * ₂F₁ a b (c + 1) z = 0 := by
  have h := contiguous_three_term_eq_zero (a₀ := a) (b₀ := b) (c₀ := c)
    (a₁ := a + 1) (b₁ := b) (c₁ := c) (a₂ := a) (b₂ := b) (c₂ := c + 1)
    (A₀ := c * a) (A₁ := -(c * (c - b))) (B₀ := -(c * a)) (B₁ := c * a)
    (C₀ := 0) (C₁ := (c - a) * (c - b)) hz
    (by ring) fun k ↦ by
      rw [coeff_succ_eq_contigBase a b c k, coeff_eq_contigBase a b hc k,
        show -(c * a) * ordinaryHypergeometricCoefficient (a + 1) b c (k + 1) =
          -c * (a * ordinaryHypergeometricCoefficient (a + 1) b c (k + 1)) by ring,
        show c * a * ordinaryHypergeometricCoefficient (a + 1) b c k =
          c * (a * ordinaryHypergeometricCoefficient (a + 1) b c k) by ring,
        mul_coeff_a_succ_succ_eq_contigBase a b c k, mul_coeff_a_succ_eq_contigBase a b hc k,
        coeff_c_succ_eq_contigBase a b hc k]
      ring
  linear_combination h

/-- Gauss contiguous relation 5 (`{a+, c-}`):
`(c - a - 1) F(a, b; c; z) + a F(a + 1, b; c; z) - (c - 1) F(a, b; c - 1; z) = 0`. -/
theorem ordinaryHypergeometric_contiguous_a_plus_c_minus {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c z : 𝕂} (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (hc1 : c ≠ 1) (hz : ‖z‖ < 1) :
    (c - a - 1) * ₂F₁ a b c z + a * ₂F₁ (a + 1) b c z - (c - 1) * ₂F₁ a b (c - 1) z = 0 := by
  have h := contiguous_three_term_eq_zero (a₀ := a) (b₀ := b) (c₀ := c)
    (a₁ := a + 1) (b₁ := b) (c₁ := c) (a₂ := a) (b₂ := b) (c₂ := c - 1)
    (A₀ := c - a - 1) (A₁ := 0) (B₀ := a) (B₁ := 0) (C₀ := -(c - 1)) (C₁ := 0) hz
    (by ring) fun k ↦ by
      rw [coeff_succ_eq_contigBase a b c k, mul_coeff_a_succ_succ_eq_contigBase a b c k,
        show -(c - 1) * ordinaryHypergeometricCoefficient a b (c - 1) (k + 1) =
          -((c - 1) * ordinaryHypergeometricCoefficient a b (c - 1) (k + 1)) by ring,
        mul_coeff_c_pred_succ_eq_contigBase a b hc hc1 k]
      ring
  linear_combination h

/-- Gauss contiguous relation 6 (`{a-, b+}`):
`(c - a - b) F(a, b; c; z) + b(1 - z) F(a, b + 1; c; z) - (c - a) F(a - 1, b; c; z) = 0`. -/
theorem ordinaryHypergeometric_contiguous_a_minus_b_plus {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c z : 𝕂} (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (hz : ‖z‖ < 1) :
    (c - a - b) * ₂F₁ a b c z + b * (1 - z) * ₂F₁ a (b + 1) c z -
      (c - a) * ₂F₁ (a - 1) b c z = 0 := by
  have h := ordinaryHypergeometric_contiguous_a_plus_b_minus b a hc hz
  rw [ordinaryHypergeometric_symm b a c, ordinaryHypergeometric_symm (b + 1) a c,
    ordinaryHypergeometric_symm b (a - 1) c] at h
  linear_combination h

/-- Gauss contiguous relation 7 (`{a-, b-}`):
`(a - b)(1 - z) F(a, b; c; z) + (c - a) F(a - 1, b; c; z) - (c - b) F(a, b - 1; c; z) = 0`. -/
theorem ordinaryHypergeometric_contiguous_a_minus_b_minus {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c z : 𝕂} (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (hz : ‖z‖ < 1) :
    (a - b) * (1 - z) * ₂F₁ a b c z + (c - a) * ₂F₁ (a - 1) b c z -
      (c - b) * ₂F₁ a (b - 1) c z = 0 := by
  have h := contiguous_three_term_eq_zero (a₀ := a) (b₀ := b) (c₀ := c)
    (a₁ := a - 1) (b₁ := b) (c₁ := c) (a₂ := a) (b₂ := b - 1) (c₂ := c)
    (A₀ := a - b) (A₁ := -(a - b)) (B₀ := c - a) (B₁ := 0) (C₀ := -(c - b)) (C₁ := 0) hz
    (by ring) fun k ↦ by
      rw [coeff_succ_eq_contigBase a b c k, coeff_eq_contigBase a b hc k,
        coeff_a_pred_succ_eq_contigBase a b c k, coeff_b_pred_succ_eq_contigBase a b c k]; ring
  linear_combination h

/-- Gauss contiguous relation 8 (`{a-, c+}`):
`c(1 - z) F(a, b; c; z) - c F(a - 1, b; c; z) + (c - b)z F(a, b; c + 1; z) = 0`. -/
theorem ordinaryHypergeometric_contiguous_a_minus_c_plus {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c z : 𝕂} (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (hz : ‖z‖ < 1) :
    c * (1 - z) * ₂F₁ a b c z - c * ₂F₁ (a - 1) b c z +
      (c - b) * z * ₂F₁ a b (c + 1) z = 0 := by
  have h := contiguous_three_term_eq_zero (a₀ := a) (b₀ := b) (c₀ := c)
    (a₁ := a - 1) (b₁ := b) (c₁ := c) (a₂ := a) (b₂ := b) (c₂ := c + 1)
    (A₀ := c) (A₁ := -c) (B₀ := -c) (B₁ := 0) (C₀ := 0) (C₁ := c - b) hz
    (by ring) fun k ↦ by
      rw [coeff_succ_eq_contigBase a b c k, coeff_eq_contigBase a b hc k,
        coeff_a_pred_succ_eq_contigBase a b c k, coeff_c_succ_eq_contigBase a b hc k]; ring
  linear_combination h

/-- Gauss contiguous relation 9 (`{a-, c-}`):
`(a - 1 + (b + 1 - c)z) F(a, b; c; z) + (c - a) F(a - 1, b; c; z)`
`- (c - 1)(1 - z) F(a, b; c - 1; z) = 0`. -/
theorem ordinaryHypergeometric_contiguous_a_minus_c_minus {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c z : 𝕂} (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (hc1 : c ≠ 1) (hz : ‖z‖ < 1) :
    (a - 1 + (b + 1 - c) * z) * ₂F₁ a b c z + (c - a) * ₂F₁ (a - 1) b c z -
      (c - 1) * (1 - z) * ₂F₁ a b (c - 1) z = 0 := by
  have h := contiguous_three_term_eq_zero (a₀ := a) (b₀ := b) (c₀ := c)
    (a₁ := a - 1) (b₁ := b) (c₁ := c) (a₂ := a) (b₂ := b) (c₂ := c - 1)
    (A₀ := a - 1) (A₁ := b + 1 - c) (B₀ := c - a) (B₁ := 0) (C₀ := -(c - 1)) (C₁ := c - 1) hz
    (by ring) fun k ↦ by
      rw [coeff_succ_eq_contigBase a b c k, coeff_eq_contigBase a b hc k,
        coeff_a_pred_succ_eq_contigBase a b c k,
        show -(c - 1) * ordinaryHypergeometricCoefficient a b (c - 1) (k + 1) =
          -((c - 1) * ordinaryHypergeometricCoefficient a b (c - 1) (k + 1)) by ring,
        mul_coeff_c_pred_succ_eq_contigBase a b hc hc1 k,
        mul_coeff_c_pred_eq_contigBase a b hc hc1 k]
      ring
  linear_combination h

/-- Gauss contiguous relation 10 (`{b+, b-}`):
`(c - 2b - (a - b)z) F(a, b; c; z) + b(1 - z) F(a, b + 1; c; z) - (c - b) F(a, b - 1; c; z) = 0`.
-/
theorem ordinaryHypergeometric_contiguous_b_plus_b_minus {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c z : 𝕂} (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (hz : ‖z‖ < 1) :
    (c - 2 * b - (a - b) * z) * ₂F₁ a b c z + b * (1 - z) * ₂F₁ a (b + 1) c z -
      (c - b) * ₂F₁ a (b - 1) c z = 0 := by
  have h := ordinaryHypergeometric_contiguous_a_plus_a_minus b a hc hz
  rwa [ordinaryHypergeometric_symm b a c, ordinaryHypergeometric_symm (b + 1) a c,
    ordinaryHypergeometric_symm (b - 1) a c] at h

/-- Gauss contiguous relation 11 (`{b+, c+}`):
`c(b - (c - a)z) F(a, b; c; z) - bc(1 - z) F(a, b + 1; c; z)`
`+ (c - a)(c - b)z F(a, b; c + 1; z) = 0`. -/
theorem ordinaryHypergeometric_contiguous_b_plus_c_plus {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c z : 𝕂} (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (hz : ‖z‖ < 1) :
    c * (b - (c - a) * z) * ₂F₁ a b c z - b * c * (1 - z) * ₂F₁ a (b + 1) c z +
      (c - a) * (c - b) * z * ₂F₁ a b (c + 1) z = 0 := by
  have h := ordinaryHypergeometric_contiguous_a_plus_c_plus b a hc hz
  rw [ordinaryHypergeometric_symm b a c, ordinaryHypergeometric_symm (b + 1) a c,
    ordinaryHypergeometric_symm b a (c + 1)] at h
  linear_combination h

/-- Gauss contiguous relation 12 (`{b+, c-}`):
`(c - b - 1) F(a, b; c; z) + b F(a, b + 1; c; z) - (c - 1) F(a, b; c - 1; z) = 0`. -/
theorem ordinaryHypergeometric_contiguous_b_plus_c_minus {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c z : 𝕂} (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (hc1 : c ≠ 1) (hz : ‖z‖ < 1) :
    (c - b - 1) * ₂F₁ a b c z + b * ₂F₁ a (b + 1) c z - (c - 1) * ₂F₁ a b (c - 1) z = 0 := by
  have h := ordinaryHypergeometric_contiguous_a_plus_c_minus b a hc hc1 hz
  rwa [ordinaryHypergeometric_symm b a c, ordinaryHypergeometric_symm (b + 1) a c,
    ordinaryHypergeometric_symm b a (c - 1)] at h

/-- Gauss contiguous relation 13 (`{b-, c+}`):
`c(1 - z) F(a, b; c; z) - c F(a, b - 1; c; z) + (c - a)z F(a, b; c + 1; z) = 0`. -/
theorem ordinaryHypergeometric_contiguous_b_minus_c_plus {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c z : 𝕂} (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (hz : ‖z‖ < 1) :
    c * (1 - z) * ₂F₁ a b c z - c * ₂F₁ a (b - 1) c z + (c - a) * z * ₂F₁ a b (c + 1) z = 0 := by
  have h := ordinaryHypergeometric_contiguous_a_minus_c_plus b a hc hz
  rwa [ordinaryHypergeometric_symm b a c, ordinaryHypergeometric_symm (b - 1) a c,
    ordinaryHypergeometric_symm b a (c + 1)] at h

/-- Gauss contiguous relation 14 (`{b-, c-}`):
`(b - 1 + (a + 1 - c)z) F(a, b; c; z) + (c - b) F(a, b - 1; c; z)`
`- (c - 1)(1 - z) F(a, b; c - 1; z) = 0`. -/
theorem ordinaryHypergeometric_contiguous_b_minus_c_minus {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c z : 𝕂} (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (hc1 : c ≠ 1) (hz : ‖z‖ < 1) :
    (b - 1 + (a + 1 - c) * z) * ₂F₁ a b c z + (c - b) * ₂F₁ a (b - 1) c z -
      (c - 1) * (1 - z) * ₂F₁ a b (c - 1) z = 0 := by
  have h := ordinaryHypergeometric_contiguous_a_minus_c_minus b a hc hc1 hz
  rwa [ordinaryHypergeometric_symm b a c, ordinaryHypergeometric_symm (b - 1) a c,
    ordinaryHypergeometric_symm b a (c - 1)] at h

/-- Gauss contiguous relation 15 (`{c+, c-}`):
`c(c - 1 - (2c - a - b - 1)z) F(a, b; c; z) + (c - a)(c - b)z F(a, b; c + 1; z)`
`- c(c - 1)(1 - z) F(a, b; c - 1; z) = 0`. -/
theorem ordinaryHypergeometric_contiguous_c_plus_c_minus {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c z : 𝕂} (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (hc1 : c ≠ 1) (hz : ‖z‖ < 1) :
    c * (c - 1 - (2 * c - a - b - 1) * z) * ₂F₁ a b c z +
      (c - a) * (c - b) * z * ₂F₁ a b (c + 1) z -
      c * (c - 1) * (1 - z) * ₂F₁ a b (c - 1) z = 0 := by
  have h := contiguous_three_term_eq_zero (a₀ := a) (b₀ := b) (c₀ := c)
    (a₁ := a) (b₁ := b) (c₁ := c + 1) (a₂ := a) (b₂ := b) (c₂ := c - 1)
    (A₀ := c * (c - 1)) (A₁ := -(c * (2 * c - a - b - 1)))
    (B₀ := 0) (B₁ := (c - a) * (c - b))
    (C₀ := -(c * (c - 1))) (C₁ := c * (c - 1)) hz
    (by ring) fun k ↦ by
      rw [coeff_succ_eq_contigBase a b c k, coeff_eq_contigBase a b hc k,
        coeff_c_succ_eq_contigBase a b hc k,
        show -(c * (c - 1)) * ordinaryHypergeometricCoefficient a b (c - 1) (k + 1) =
          -c * ((c - 1) * ordinaryHypergeometricCoefficient a b (c - 1) (k + 1)) by ring,
        show c * (c - 1) * ordinaryHypergeometricCoefficient a b (c - 1) k =
          c * ((c - 1) * ordinaryHypergeometricCoefficient a b (c - 1) k) by ring,
        mul_coeff_c_pred_succ_eq_contigBase a b hc hc1 k,
        mul_coeff_c_pred_eq_contigBase a b hc hc1 k]
      ring
  linear_combination h

end GaussContiguousRelations

section PfaffEulerAndGaussCF

/-! ### Pfaff and Euler transformations and Gauss's continued-fraction recurrence -/

/-- Möbius disk equivalence on `z ≠ 1`: `z.re < 1 / 2` implies `‖z / (z - 1)‖ < 1`. -/
private lemma norm_div_sub_one_lt_one_of_re_lt_half {z : ℂ} (hz1 : z ≠ 1) (hre : z.re < 1 / 2) :
    ‖z / (z - 1)‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr hz1))]
  have hsq : ‖z‖ ^ 2 < ‖z - 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      sub_zero]
    nlinarith
  nlinarith [norm_nonneg z, norm_nonneg (z - 1)]

/-- Complex Pfaff transformation (left form) on the disk `‖z‖ < 1` and `‖z / (z - 1)‖ < 1`:
`₂F₁(a, b; c; z) = (1 - z)^(-a) ₂F₁(a, c - b; c; z / (z - 1))`. -/
theorem ordinaryHypergeometric_pfaff_left (a b : ℂ) {c z : ℂ}
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (hz : ‖z‖ < 1) (hz' : ‖z / (z - 1)‖ < 1) :
    ₂F₁ a b c z = (1 - z) ^ (-a) * ₂F₁ a (c - b) c (z / (z - 1)) :=
  gauss2F1_pfaff_transform_complex a b hc hz hz'

/-- Complex Pfaff transformation (left form) phrased via the half-plane condition `z.re < 1 / 2`
together with `‖z‖ < 1`. -/
theorem ordinaryHypergeometric_pfaff_left_of_re_lt_half (a b : ℂ) {c z : ℂ}
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (hz : ‖z‖ < 1) (hre : z.re < 1 / 2) :
    ₂F₁ a b c z = (1 - z) ^ (-a) * ₂F₁ a (c - b) c (z / (z - 1)) := by
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz; exact lt_irrefl 1 hz
  exact ordinaryHypergeometric_pfaff_left a b hc hz (norm_div_sub_one_lt_one_of_re_lt_half hz1 hre)

/-- Complex Pfaff transformation (right form) on `‖z‖ < 1` and `‖z / (z - 1)‖ < 1`:
`₂F₁(a, b; c; z) = (1 - z)^(-b) ₂F₁(c - a, b; c; z / (z - 1))`. -/
theorem ordinaryHypergeometric_pfaff_right (a b : ℂ) {c z : ℂ}
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (hz : ‖z‖ < 1) (hz' : ‖z / (z - 1)‖ < 1) :
    ₂F₁ a b c z = (1 - z) ^ (-b) * ₂F₁ (c - a) b c (z / (z - 1)) := by
  rw [ordinaryHypergeometric_symm a b c z, gauss2F1_pfaff_transform_complex b a hc hz hz',
    ordinaryHypergeometric_symm b (c - a) c (z / (z - 1))]

/-- Complex Pfaff transformation (right form) under `‖z‖ < 1` and `z.re < 1 / 2`. -/
theorem ordinaryHypergeometric_pfaff_right_of_re_lt_half (a b : ℂ) {c z : ℂ}
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (hz : ‖z‖ < 1) (hre : z.re < 1 / 2) :
    ₂F₁ a b c z = (1 - z) ^ (-b) * ₂F₁ (c - a) b c (z / (z - 1)) := by
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz; exact lt_irrefl 1 hz
  exact ordinaryHypergeometric_pfaff_right a b hc hz (norm_div_sub_one_lt_one_of_re_lt_half hz1 hre)

/-- Complex Euler transformation on the open unit disk `‖z‖ < 1`:
`₂F₁(a, b; c; z) = (1 - z)^(c - a - b) ₂F₁(c - a, c - b; c; z)`. -/
theorem ordinaryHypergeometric_euler_transform_complex (a b : ℂ) {c z : ℂ}
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (hz : ‖z‖ < 1) :
    ₂F₁ a b c z = (1 - z) ^ (c - a - b) * ₂F₁ (c - a) (c - b) c z :=
  gauss2F1_euler_transform_complex a b hc hz

/-- Real Euler transformation on `|x| < 1`. -/
theorem ordinaryHypergeometric_euler_transform_real (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, c ≠ -(n : ℝ)) (hx : |x| < 1) :
    ₂F₁ a b c x = (1 - x) ^ (c - a - b) * ₂F₁ (c - a) (c - b) c x :=
  gauss2F1_euler_transform_real a b hc hx

/-- Gauss's three-term difference recurrence generating the Gauss continued fraction on `‖z‖ < 1`:
`₂F₁(a, b; c; z) - ₂F₁(a, b + 1; c + 1; z)`
`= -(a(c - b) / (c(c + 1))) z ₂F₁(a + 1, b + 1; c + 2; z)`. -/
theorem ordinaryHypergeometric_gaussCF_sub {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c z : 𝕂} (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (hz : ‖z‖ < 1) :
    ₂F₁ a b c z - ₂F₁ a (b + 1) (c + 1) z =
      -(a * (c - b) / (c * (c + 1))) * z * ₂F₁ (a + 1) (b + 1) (c + 2) z := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc1 : c + 1 ≠ 0 := by simpa using add_natCast_ne_zero_of_ne_neg hc 1
  have h := contiguous_three_term_eq_zero (a₀ := a) (b₀ := b) (c₀ := c)
    (a₁ := a) (b₁ := b + 1) (c₁ := c + 1) (a₂ := a + 1) (b₂ := b + 1) (c₂ := c + 2)
    (A₀ := 1) (A₁ := 0) (B₀ := -1) (B₁ := 0) (C₀ := 0) (C₁ := a * (c - b) / (c * (c + 1))) hz
    (by ring) fun k ↦ by
      have hc_sk := ascPochhammer_eval_ne_zero hc (k + 1)
      have hc_sk1 : c + (k : 𝕂) + 1 ≠ 0 := by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using add_natCast_ne_zero_of_ne_neg hc (k + 1)
      have hk_fac : (k.factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : ((k : 𝕂) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hc1_rel : (ascPochhammer 𝕂 (k + 1)).eval (c + 1) =
          (ascPochhammer 𝕂 (k + 1)).eval c * (c + (k : 𝕂) + 1) / c := by
        apply eq_div_of_mul_eq hc0
        rw [mul_comm, ← ascPochhammer_eval_succ_left, ascPochhammer_eval_succ_right]
        push_cast; ring
      have hc2_rel : (ascPochhammer 𝕂 k).eval (c + 2) =
          (ascPochhammer 𝕂 (k + 1)).eval c * (c + (k : 𝕂) + 1) / (c * (c + 1)) := by
        apply eq_div_of_mul_eq (mul_ne_zero hc0 hc1)
        have hs := ascPochhammer_eval_succ_left (c + 1) k
        rw [show c + 1 + 1 = c + 2 by ring, mul_comm] at hs
        rw [show (ascPochhammer 𝕂 k).eval (c + 2) * (c * (c + 1)) =
            ((ascPochhammer 𝕂 k).eval (c + 2) * (c + 1)) * c by ring, ← hs, hc1_rel]
        exact div_mul_cancel₀ _ hc0
      simp only [ordinaryHypergeometricCoefficient, one_mul, zero_mul, add_zero, neg_one_mul,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [ascPochhammer_eval_succ_left a k, ascPochhammer_eval_succ_left b k,
        ascPochhammer_eval_succ_right (b + 1) k, hc1_rel, hc2_rel]
      field_simp [hc0, hc1, hc_sk, hc_sk1, hk_fac, hk1]; ring
  linear_combination h

/-- Quotient form of Gauss's continued-fraction recurrence on `‖z‖ < 1`:
`₂F₁(a, b + 1; c + 1; z) / ₂F₁(a, b; c; z)` equals
`1 / (1 - (a(c - b)/(c(c + 1))) z (₂F₁(a + 1, b + 1; c + 2; z) / ₂F₁(a, b + 1; c + 1; z)))`. -/
theorem ordinaryHypergeometric_gaussCF_ratio {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c z : 𝕂} (hc : ∀ n : ℕ, c ≠ -(n : 𝕂)) (hz : ‖z‖ < 1)
    (hF0 : ₂F₁ a b c z ≠ 0) (hF1 : ₂F₁ a (b + 1) (c + 1) z ≠ 0) :
    ₂F₁ a (b + 1) (c + 1) z / ₂F₁ a b c z =
      1 / (1 - (a * (c - b) / (c * (c + 1))) * z *
        (₂F₁ (a + 1) (b + 1) (c + 2) z / ₂F₁ a (b + 1) (c + 1) z)) := by
  have hsub := ordinaryHypergeometric_gaussCF_sub a b hc hz
  set K : 𝕂 := a * (c - b) / (c * (c + 1)) * z
  have hsub' : ₂F₁ a b c z - ₂F₁ a (b + 1) (c + 1) z = -K * ₂F₁ (a + 1) (b + 1) (c + 2) z := by
    simpa [K, neg_mul] using hsub
  have hEq : ₂F₁ a (b + 1) (c + 1) z *
      (1 - K * (₂F₁ (a + 1) (b + 1) (c + 2) z / ₂F₁ a (b + 1) (c + 1) z)) = ₂F₁ a b c z := by
    field_simp [hF1]; linear_combination -hsub'
  have hden : 1 - K * (₂F₁ (a + 1) (b + 1) (c + 2) z / ₂F₁ a (b + 1) (c + 1) z) ≠ 0 := fun h ↦
    hF0 (by rw [← hEq, h, mul_zero])
  rw [eq_div_iff hden, div_mul_eq_mul_div, hEq, div_self hF0]

/-- Aggregate theorem packaging all 15 Gauss three-term contiguous relations, the left and right
Pfaff transformations, the Euler transformation, and Gauss's continued-fraction recurrence
(both the direct `₂F₁` difference form and the quotient form). -/
theorem gauss2F1_contiguous_and_pfaffEuler (a b : ℂ) {c z : ℂ}
    (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (hc1 : c ≠ 1) (hz : ‖z‖ < 1) :
    ((c - 2 * a - (b - a) * z) * ₂F₁ a b c z +
        a * (1 - z) * ₂F₁ (a + 1) b c z - (c - a) * ₂F₁ (a - 1) b c z = 0) ∧
    ((b - a) * ₂F₁ a b c z + a * ₂F₁ (a + 1) b c z - b * ₂F₁ a (b + 1) c z = 0) ∧
    ((c - a - b) * ₂F₁ a b c z +
        a * (1 - z) * ₂F₁ (a + 1) b c z - (c - b) * ₂F₁ a (b - 1) c z = 0) ∧
    (c * (a - (c - b) * z) * ₂F₁ a b c z - a * c * (1 - z) * ₂F₁ (a + 1) b c z +
        (c - a) * (c - b) * z * ₂F₁ a b (c + 1) z = 0) ∧
    ((c - a - 1) * ₂F₁ a b c z + a * ₂F₁ (a + 1) b c z - (c - 1) * ₂F₁ a b (c - 1) z = 0) ∧
    ((c - a - b) * ₂F₁ a b c z +
        b * (1 - z) * ₂F₁ a (b + 1) c z - (c - a) * ₂F₁ (a - 1) b c z = 0) ∧
    ((a - b) * (1 - z) * ₂F₁ a b c z +
        (c - a) * ₂F₁ (a - 1) b c z - (c - b) * ₂F₁ a (b - 1) c z = 0) ∧
    (c * (1 - z) * ₂F₁ a b c z - c * ₂F₁ (a - 1) b c z +
        (c - b) * z * ₂F₁ a b (c + 1) z = 0) ∧
    ((a - 1 + (b + 1 - c) * z) * ₂F₁ a b c z +
        (c - a) * ₂F₁ (a - 1) b c z - (c - 1) * (1 - z) * ₂F₁ a b (c - 1) z = 0) ∧
    ((c - 2 * b - (a - b) * z) * ₂F₁ a b c z +
        b * (1 - z) * ₂F₁ a (b + 1) c z - (c - b) * ₂F₁ a (b - 1) c z = 0) ∧
    (c * (b - (c - a) * z) * ₂F₁ a b c z - b * c * (1 - z) * ₂F₁ a (b + 1) c z +
        (c - a) * (c - b) * z * ₂F₁ a b (c + 1) z = 0) ∧
    ((c - b - 1) * ₂F₁ a b c z + b * ₂F₁ a (b + 1) c z - (c - 1) * ₂F₁ a b (c - 1) z = 0) ∧
    (c * (1 - z) * ₂F₁ a b c z - c * ₂F₁ a (b - 1) c z +
        (c - a) * z * ₂F₁ a b (c + 1) z = 0) ∧
    ((b - 1 + (a + 1 - c) * z) * ₂F₁ a b c z +
        (c - b) * ₂F₁ a (b - 1) c z - (c - 1) * (1 - z) * ₂F₁ a b (c - 1) z = 0) ∧
    (c * (c - 1 - (2 * c - a - b - 1) * z) * ₂F₁ a b c z +
        (c - a) * (c - b) * z * ₂F₁ a b (c + 1) z -
        c * (c - 1) * (1 - z) * ₂F₁ a b (c - 1) z = 0) ∧
    (‖z / (z - 1)‖ < 1 →
        ₂F₁ a b c z = (1 - z) ^ (-a) * ₂F₁ a (c - b) c (z / (z - 1)) ∧
        ₂F₁ a b c z = (1 - z) ^ (-b) * ₂F₁ (c - a) b c (z / (z - 1))) ∧
    (₂F₁ a b c z = (1 - z) ^ (c - a - b) * ₂F₁ (c - a) (c - b) c z) ∧
    (₂F₁ a b c z - ₂F₁ a (b + 1) (c + 1) z =
        -(a * (c - b) / (c * (c + 1))) * z * ₂F₁ (a + 1) (b + 1) (c + 2) z) ∧
    (₂F₁ a b c z ≠ 0 → ₂F₁ a (b + 1) (c + 1) z ≠ 0 →
        ₂F₁ a (b + 1) (c + 1) z / ₂F₁ a b c z =
          1 / (1 - (a * (c - b) / (c * (c + 1))) * z *
            (₂F₁ (a + 1) (b + 1) (c + 2) z / ₂F₁ a (b + 1) (c + 1) z))) :=
  ⟨ordinaryHypergeometric_contiguous_a_plus_a_minus a b hc hz,
    ordinaryHypergeometric_contiguous_a_plus_b_plus a b hc hz,
    ordinaryHypergeometric_contiguous_a_plus_b_minus a b hc hz,
    ordinaryHypergeometric_contiguous_a_plus_c_plus a b hc hz,
    ordinaryHypergeometric_contiguous_a_plus_c_minus a b hc hc1 hz,
    ordinaryHypergeometric_contiguous_a_minus_b_plus a b hc hz,
    ordinaryHypergeometric_contiguous_a_minus_b_minus a b hc hz,
    ordinaryHypergeometric_contiguous_a_minus_c_plus a b hc hz,
    ordinaryHypergeometric_contiguous_a_minus_c_minus a b hc hc1 hz,
    ordinaryHypergeometric_contiguous_b_plus_b_minus a b hc hz,
    ordinaryHypergeometric_contiguous_b_plus_c_plus a b hc hz,
    ordinaryHypergeometric_contiguous_b_plus_c_minus a b hc hc1 hz,
    ordinaryHypergeometric_contiguous_b_minus_c_plus a b hc hz,
    ordinaryHypergeometric_contiguous_b_minus_c_minus a b hc hc1 hz,
    ordinaryHypergeometric_contiguous_c_plus_c_minus a b hc hc1 hz,
    fun hz' ↦ ⟨ordinaryHypergeometric_pfaff_left a b hc hz hz',
      ordinaryHypergeometric_pfaff_right a b hc hz hz'⟩,
    ordinaryHypergeometric_euler_transform_complex a b hc hz,
    ordinaryHypergeometric_gaussCF_sub a b hc hz,
    fun hF0 hF1 ↦ ordinaryHypergeometric_gaussCF_ratio a b hc hz hF0 hF1⟩

end PfaffEulerAndGaussCF

section KummerAndOrthogonalPolynomials

/-! ### Kummer's confluent ODE, first transformation, and Laguerre/Jacobi identifications -/

/-- Definitional formula for `SpecialFunctions.confluentHypergeometricCoefficient`. -/
private lemma confluentCoeff_eq {𝕂 : Type*} [Field 𝕂] (a b : 𝕂) (n : ℕ) :
    SpecialFunctions.confluentHypergeometricCoefficient a b n =
      (n.factorial : 𝕂)⁻¹ * (ascPochhammer 𝕂 n).eval a * ((ascPochhammer 𝕂 n).eval b)⁻¹ := rfl

/-- Shift `∀ n : ℕ, b ≠ -n` upward by `+ 1`. -/
private lemma ne_neg_nat_add_one {𝕂 : Type*} [CommRing 𝕂] {b : 𝕂}
    (hb : ∀ n : ℕ, b ≠ -(n : 𝕂)) : ∀ n : ℕ, b + 1 ≠ -(n : 𝕂) :=
  fun n h ↦ hb (n + 1) (by push_cast; linear_combination h)

/-- Convert `∀ n : ℕ, b ≠ -n` to `∀ kn : ℕ, (kn : 𝕂) ≠ -b`. -/
private lemma natCast_ne_neg_of_ne_neg {𝕂 : Type*} [CommRing 𝕂] {b : 𝕂}
    (hb : ∀ n : ℕ, b ≠ -(n : 𝕂)) : ∀ kn : ℕ, (kn : 𝕂) ≠ -b :=
  fun kn h ↦ hb kn (by rw [h, neg_neg])

/-- `HasSum` for `SpecialFunctions.confluentHypergeometric a b z` over `[RCLike 𝕂]`. -/
private lemma hasSum_confluentHypergeometric {𝕂 : Type*} [RCLike 𝕂] (a : 𝕂) {b : 𝕂}
    (hb : ∀ n : ℕ, b ≠ -(n : 𝕂)) (z : 𝕂) :
    HasSum (fun n : ℕ ↦ SpecialFunctions.confluentHypergeometricCoefficient a b n * z ^ n)
      (SpecialFunctions.confluentHypergeometric a b z) := by
  have hs := SpecialFunctions.summable_confluentHypergeometric (𝔸 := 𝕂) a b
    (natCast_ne_neg_of_ne_neg hb) z
  have heq : SpecialFunctions.confluentHypergeometric a b z =
      ∑' n : ℕ, SpecialFunctions.confluentHypergeometricCoefficient a b n * z ^ n := by
    simpa [smul_eq_mul] using congrFun (SpecialFunctions.confluentHypergeometric_eq_tsum a b) z
  rw [heq]; simpa [smul_eq_mul] using hs.hasSum

/-- First derivative of `SpecialFunctions.confluentHypergeometric a b` on `ℂ`. -/
private lemma deriv_confluentHypergeometric (a : ℂ) {b : ℂ}
    (hb : ∀ n : ℕ, b ≠ -(n : ℂ)) (z : ℂ) :
    deriv (SpecialFunctions.confluentHypergeometric a b : ℂ → ℂ) z =
      (a / b) * SpecialFunctions.confluentHypergeometric (a + 1) (b + 1) z := by
  have hfun : (SpecialFunctions.confluentHypergeometric a b : ℂ → ℂ) =
      Hypergeometric.generalized ![a] ![b] :=
    funext fun w ↦ (Hypergeometric.generalized_one_one_eq_confluentHypergeometric a b w).symm
  have hb' : ∀ j : Fin 1, ∀ n : ℕ, (![b] j) ≠ -(n : ℂ) := fun j n ↦ by fin_cases j; exact hb n
  have hd := hypergeomPFq_deriv_of_le (p := 1) (q := 1) le_rfl ![a] hb' z
  have ha1 : (fun i : Fin 1 ↦ ![a] i + 1) = ![a + 1] := by ext i; fin_cases i; simp
  have hb1 : (fun j : Fin 1 ↦ ![b] j + 1) = ![b + 1] := by ext j; fin_cases j; simp
  rw [hfun, hd, ha1, hb1, Hypergeometric.generalized_one_one_eq_confluentHypergeometric]; simp

/-- Kummer's confluent hypergeometric ODE for `SpecialFunctions.confluentHypergeometric` on `ℂ`:
`z * deriv^[2] (₁F₁ a b) z + (b - z) * deriv (₁F₁ a b) z - a * (₁F₁ a b z) = 0`. -/
theorem confluentHypergeometric_ode (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b ≠ -(n : ℂ)) (z : ℂ) :
    z * deriv^[2] (SpecialFunctions.confluentHypergeometric a b : ℂ → ℂ) z +
      (b - z) * deriv (SpecialFunctions.confluentHypergeometric a b : ℂ → ℂ) z -
      a * SpecialFunctions.confluentHypergeometric a b z = 0 := by
  have hb1 := ne_neg_nat_add_one hb
  have hb2 : ∀ n : ℕ, b + 2 ≠ -(n : ℂ) := by
    simpa [add_assoc, one_add_one_eq_two] using ne_neg_nat_add_one hb1
  have hd1_fun : deriv (SpecialFunctions.confluentHypergeometric a b : ℂ → ℂ) =
      fun w ↦ (a / b) * SpecialFunctions.confluentHypergeometric (a + 1) (b + 1) w :=
    funext (deriv_confluentHypergeometric a hb)
  have hd1 := congrFun hd1_fun z
  have hd2 : deriv^[2] (SpecialFunctions.confluentHypergeometric a b : ℂ → ℂ) z =
      (a / b) * ((a + 1) / (b + 1)) *
        SpecialFunctions.confluentHypergeometric (a + 2) (b + 2) z := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hd1_fun, deriv_const_mul_field,
      deriv_confluentHypergeometric (a + 1) hb1 z, show a + 1 + 1 = a + 2 by ring,
      show b + 1 + 1 = b + 2 by ring]
    ring
  rw [hd1, hd2]
  have hF0 := hasSum_confluentHypergeometric a hb z
  have hF1 := hasSum_confluentHypergeometric (a + 1) hb1 z
  have hF2 := hasSum_confluentHypergeometric (a + 2) hb2 z
  have hb0 : b ≠ 0 := by simpa using hb 0
  have hb1_0 : b + 1 ≠ 0 := by simpa using hb1 0
  have hA : HasSum
      (fun n : ℕ ↦ (b * (a / b) *
          SpecialFunctions.confluentHypergeometricCoefficient (a + 1) (b + 1) n -
        a * SpecialFunctions.confluentHypergeometricCoefficient a b n) * z ^ n)
      (b * (a / b * SpecialFunctions.confluentHypergeometric (a + 1) (b + 1) z) -
        a * SpecialFunctions.confluentHypergeometric a b z) := by
    refine (((hF1.mul_left (a / b)).mul_left b).sub (hF0.mul_left a)).congr_fun fun n ↦ ?_
    ring
  have hA_shift : HasSum
      (fun k : ℕ ↦ (b * (a / b) *
          SpecialFunctions.confluentHypergeometricCoefficient (a + 1) (b + 1) (k + 1) -
        a * SpecialFunctions.confluentHypergeometricCoefficient a b (k + 1)) * z ^ (k + 1))
      (b * (a / b * SpecialFunctions.confluentHypergeometric (a + 1) (b + 1) z) -
        a * SpecialFunctions.confluentHypergeometric a b z) := by
    have h0 : b * (a / b) *
        SpecialFunctions.confluentHypergeometricCoefficient (a + 1) (b + 1) 0 -
        a * SpecialFunctions.confluentHypergeometricCoefficient a b 0 = 0 := by
      rw [confluentCoeff_eq, confluentCoeff_eq]; simp; field_simp [hb0]; ring
    simpa [Finset.sum_range_one, h0] using (hasSum_nat_add_iff' 1).mpr hA
  have hB : HasSum (fun k : ℕ ↦ ((a / b) * ((a + 1) / (b + 1)) *
          SpecialFunctions.confluentHypergeometricCoefficient (a + 2) (b + 2) k -
        (a / b) * SpecialFunctions.confluentHypergeometricCoefficient (a + 1) (b + 1) k) *
          z ^ (k + 1))
      (z * ((a / b) * ((a + 1) / (b + 1)) *
          SpecialFunctions.confluentHypergeometric (a + 2) (b + 2) z) -
        z * ((a / b) * SpecialFunctions.confluentHypergeometric (a + 1) (b + 1) z)) := by
    refine (((hF2.mul_left ((a / b) * ((a + 1) / (b + 1)))).mul_left z).sub
      ((hF1.mul_left (a / b)).mul_left z)).congr_fun fun k ↦ ?_
    rw [pow_succ']; ring
  have htot := (hA_shift.add hB).congr_fun (g := fun _ ↦ (0 : ℂ)) fun k ↦ by
    have hbk1 := ascPochhammer_eval_ne_zero hb1 k
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have ha2_s : (a + 1) * (ascPochhammer ℂ k).eval (a + 2) =
        (ascPochhammer ℂ k).eval (a + 1) * (a + 1 + k) := by
      have h' := ascPochhammer_eval_succ_left (a + 1) k
      rw [show a + 1 + 1 = a + 2 by ring] at h'
      exact h'.symm.trans (ascPochhammer_eval_succ_right (a + 1) k)
    have hb2_s : (ascPochhammer ℂ k).eval (b + 2) =
        (ascPochhammer ℂ k).eval (b + 1) * (b + 1 + k) / (b + 1) := by
      have h' := ascPochhammer_eval_succ_left (b + 1) k
      rw [show b + 1 + 1 = b + 2 by ring, mul_comm] at h'
      exact eq_div_of_mul_eq hb1_0 (h'.symm.trans (ascPochhammer_eval_succ_right (b + 1) k))
    have hcoeff : b * (a / b) *
          SpecialFunctions.confluentHypergeometricCoefficient (a + 1) (b + 1) (k + 1) -
          a * SpecialFunctions.confluentHypergeometricCoefficient a b (k + 1) +
        ((a / b) * ((a + 1) / (b + 1)) *
            SpecialFunctions.confluentHypergeometricCoefficient (a + 2) (b + 2) k -
          (a / b) * SpecialFunctions.confluentHypergeometricCoefficient (a + 1) (b + 1) k) = 0 := by
      rw [confluentCoeff_eq, confluentCoeff_eq, confluentCoeff_eq, confluentCoeff_eq]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [ascPochhammer_eval_succ_left a k, ascPochhammer_eval_succ_right (a + 1) k,
        ascPochhammer_eval_succ_left b k, ascPochhammer_eval_succ_right (b + 1) k, hb2_s]
      rw [show (a / b) * ((a + 1) / (b + 1)) *
          ((k.factorial : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (a + 2) *
            ((ascPochhammer ℂ k).eval (b + 1) * (b + 1 + ↑k) / (b + 1))⁻¹) =
          a * ((a + 1) * (ascPochhammer ℂ k).eval (a + 2)) /
            (b * (k.factorial : ℂ) * (ascPochhammer ℂ k).eval (b + 1) * (b + 1 + ↑k)) by
          field_simp [hb0, hb1_0, hbk1, add_natCast_ne_zero_of_ne_neg hb1 k, hfac],
        ha2_s]
      field_simp [hb0, hb1_0, hbk1, add_natCast_ne_zero_of_ne_neg hb1 k, hfac, hk1]; ring
    rw [← add_mul, hcoeff, zero_mul]
  linear_combination htot.unique hasSum_zero

/-- Kummer's first transformation for `SpecialFunctions.confluentHypergeometric` on `ℂ`:
`₁F₁(a; b; z) = exp(z) ₁F₁(b - a; b; -z)`. -/
theorem confluentHypergeometric_first_transform (a : ℂ) {b : ℂ}
    (hb : ∀ n : ℕ, b ≠ -(n : ℂ)) (z : ℂ) :
    SpecialFunctions.confluentHypergeometric a b z =
      Complex.exp z * SpecialFunctions.confluentHypergeometric (b - a) b (-z) := by
  have hexp : Complex.exp z = ∑' k : ℕ, z ^ k / (k.factorial : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have h1f1 : SpecialFunctions.confluentHypergeometric (b - a) b (-z) =
      ∑' m : ℕ, SpecialFunctions.confluentHypergeometricCoefficient (b - a) b m * (-z) ^ m := by
    simpa [smul_eq_mul] using
      congrFun (SpecialFunctions.confluentHypergeometric_eq_tsum (b - a) b) (-z)
  have h1f1_lhs : SpecialFunctions.confluentHypergeometric a b z =
      ∑' n : ℕ, SpecialFunctions.confluentHypergeometricCoefficient a b n * z ^ n := by
    simpa [smul_eq_mul] using congrFun (SpecialFunctions.confluentHypergeometric_eq_tsum a b) z
  have hs_exp : Summable fun k : ℕ ↦ ‖z ^ k / (k.factorial : ℂ)‖ := by
    refine (Real.summable_pow_div_factorial ‖z‖).congr fun k ↦ ?_; simp
  have hs_1f1 : Summable fun m : ℕ ↦
      ‖SpecialFunctions.confluentHypergeometricCoefficient (b - a) b m * (-z) ^ m‖ := by
    have hb' : ∀ j : Fin 1, ∀ n : ℕ, (![b] j) ≠ -(n : ℂ) := fun j n ↦ by fin_cases j; exact hb n
    refine (hypergeomPFq_summable_norm_of_le (p := 1) (q := 1) le_rfl ![b - a] hb' (-z)).congr
      fun m ↦ ?_
    congr 1; rw [generalizedCoeff_eq_pochhammerRising, confluentCoeff_eq]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, pochhammerRising_def]; ring
  rw [h1f1_lhs, hexp, h1f1, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs_exp hs_1f1]
  refine tsum_congr fun n ↦ ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hbn : (ascPochhammer ℂ n).eval b ≠ 0 := ascPochhammer_eval_ne_zero hb n
  have hnfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcv := chu_vandermonde_commRing n (b - a) b
  rw [show b - (b - a) = a by ring] at hcv
  have hsum :
      ∑ k ∈ Finset.range (n + 1), z ^ (n - k) / ((n - k).factorial : ℂ) *
            (SpecialFunctions.confluentHypergeometricCoefficient (b - a) b k * (-z) ^ k) =
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k * pochhammerRising (b - a) k *
            pochhammerRising (b + (k : ℂ)) (n - k)) /
          ((n.factorial : ℂ) * pochhammerRising b n) * z ^ n := by
    rw [Finset.sum_div, Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hbk : pochhammerRising b k ≠ 0 := by
      rw [pochhammerRising_def]; exact ascPochhammer_eval_ne_zero hb k
    have hbn' : pochhammerRising b n ≠ 0 := by rw [pochhammerRising_def]; exact hbn
    have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnkfac : ((n - k).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hch : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
        (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hpoch : pochhammerRising b k * pochhammerRising (b + (k : ℂ)) (n - k) =
        pochhammerRising b n := by rw [← pochhammerRising_add, Nat.add_sub_of_le hkn]
    have hpow : z ^ (n - k) * (-z) ^ k = (-1 : ℂ) ^ k * z ^ n := by
      rw [neg_eq_neg_one_mul, mul_pow, ← mul_assoc, mul_comm (z ^ (n - k)), mul_assoc, ← pow_add,
        Nat.sub_add_cancel hkn]
    rw [confluentCoeff_eq, ← pochhammerRising_def, ← pochhammerRising_def]
    calc z ^ (n - k) / ((n - k).factorial : ℂ) *
          ((k.factorial : ℂ)⁻¹ * pochhammerRising (b - a) k * (pochhammerRising b k)⁻¹ * (-z) ^ k)
        = (z ^ (n - k) * (-z) ^ k) * (pochhammerRising (b - a) k /
            ((k.factorial : ℂ) * ((n - k).factorial : ℂ) * pochhammerRising b k)) := by
          field_simp [hkfac, hnkfac, hbk]
      _ = ((-1 : ℂ) ^ k * z ^ n) * (pochhammerRising (b - a) k /
            ((k.factorial : ℂ) * ((n - k).factorial : ℂ) * pochhammerRising b k)) := by rw [hpow]
      _ = (n.choose k : ℂ) * (-1 : ℂ) ^ k * pochhammerRising (b - a) k *
            pochhammerRising (b + (k : ℂ)) (n - k) /
            ((n.factorial : ℂ) * pochhammerRising b n) * z ^ n := by
          field_simp [hkfac, hnkfac, hbk, hnfac, hbn']; rw [← hch, ← hpoch]; ring
  have hrefl :
      ∑ i ∈ Finset.range (n + 1), z ^ i / (i.factorial : ℂ) *
          (SpecialFunctions.confluentHypergeometricCoefficient (b - a) b (n - i) * (-z) ^ (n - i)) =
        ∑ k ∈ Finset.range (n + 1), z ^ (n - k) / ((n - k).factorial : ℂ) *
          (SpecialFunctions.confluentHypergeometricCoefficient (b - a) b k * (-z) ^ k) := by
    rw [← Finset.sum_range_reflect (fun k ↦ z ^ (n - k) / ((n - k).factorial : ℂ) *
      (SpecialFunctions.confluentHypergeometricCoefficient (b - a) b k * (-z) ^ k)) (n + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show n + 1 - 1 - i = n - i by omega, Nat.sub_sub_self hi']
  rw [hrefl, hsum, hcv, confluentCoeff_eq, pochhammerRising_def, pochhammerRising_def]
  field_simp [hnfac, hbn]

/-- Real Kummer's first transformation for `SpecialFunctions.confluentHypergeometric` on `ℝ`:
`₁F₁(a; b; x) = Real.exp x * ₁F₁(b - a; b; -x)`. -/
theorem confluentHypergeometric_first_transform_real (a : ℝ) {b : ℝ}
    (hb : ∀ n : ℕ, b ≠ -(n : ℝ)) (x : ℝ) :
    SpecialFunctions.confluentHypergeometric a b x =
      Real.exp x * SpecialFunctions.confluentHypergeometric (b - a) b (-x) := by
  have hbC : ∀ n : ℕ, (b : ℂ) ≠ -(n : ℂ) := fun n h ↦ hb n (by exact_mod_cast h)
  have hofReal : ∀ (u v y : ℝ), (∀ n : ℕ, v ≠ -(n : ℝ)) →
      ((SpecialFunctions.confluentHypergeometric u v y : ℝ) : ℂ) =
        SpecialFunctions.confluentHypergeometric (u : ℂ) (v : ℂ) (y : ℂ) := by
    intro u v y hv
    have hs := hasSum_confluentHypergeometric u hv y
    have hsC := hs.map Complex.ofRealHom Complex.continuous_ofReal
    have hvC : ∀ n : ℕ, (v : ℂ) ≠ -(n : ℂ) := fun n h ↦ hv n (by exact_mod_cast h)
    have hsC' := hasSum_confluentHypergeometric (u : ℂ) hvC (y : ℂ)
    refine hsC.unique (hsC'.congr_fun fun n ↦ ?_)
    simp only [Function.comp_apply, Complex.ofRealHom_eq_coe]
    rw [confluentCoeff_eq, confluentCoeff_eq]
    have hpu : (((ascPochhammer ℝ n).eval u : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (u : ℂ) := by
      simpa [ascPochhammer_map] using
        (Polynomial.eval_map_apply (f := Complex.ofRealHom) (p := ascPochhammer ℝ n) (x := u)).symm
    have hpv : (((ascPochhammer ℝ n).eval v : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (v : ℂ) := by
      simpa [ascPochhammer_map] using
        (Polynomial.eval_map_apply (f := Complex.ofRealHom) (p := ascPochhammer ℝ n) (x := v)).symm
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_pow]
    rw [hpu, hpv]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_exp, hofReal a b x hb, hofReal (b - a) b (-x) hb]
  push_cast; exact confluentHypergeometric_first_transform (a : ℂ) hbC (x : ℂ)

/-- Binomial-to-ascending-Pochhammer bridge:
`Ring.choose (α + n) m = (ascPochhammer 𝕂 m).eval (α + (n - m : ℕ) + 1) / m!` for `m ≤ n`. -/
private lemma ringChoose_add_nat_eq_ascPochhammer_div {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
    (α : 𝕂) {m n : ℕ} (hmn : m ≤ n) :
    Ring.choose (α + (n : 𝕂)) m =
      (ascPochhammer 𝕂 m).eval (α + ((n - m : ℕ) : 𝕂) + 1) / (m.factorial : 𝕂) := by
  have hdesc : Ring.choose (α + (n : 𝕂)) m =
      (descPochhammer 𝕂 m).eval (α + (n : 𝕂)) / (m.factorial : 𝕂) := by
    rw [Ring.choose_eq_smul, smul_eq_mul, div_eq_inv_mul]; congr 1
    rw [← show (descPochhammer ℤ m).map (Int.castRingHom 𝕂) = descPochhammer 𝕂 m by
        simp [descPochhammer_map],
      Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.smeval_eq_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [Polynomial.smul_pow, zsmul_eq_mul]
  rw [hdesc, descPochhammer_eval_eq_ascPochhammer]; congr 2
  have hcast : (n : 𝕂) - (m : 𝕂) = ((n - m : ℕ) : 𝕂) := by exact_mod_cast (Int.ofNat_sub hmn).symm
  linear_combination hcast

/-- Generic generalized Laguerre polynomial evaluation as terminating `₁F₁` over `[RCLike 𝕂]`. -/
private lemma genLaguerre_eval_eq_confluentHypergeometric {𝕂 : Type*} [RCLike 𝕂] (n : ℕ) {α : 𝕂}
    (hα : ∀ k < n, α + 1 + (k : 𝕂) ≠ 0) (z : 𝕂) :
    (Polynomial.genLaguerre 𝕂 α n).eval z =
      Ring.choose (α + n) n *
        SpecialFunctions.confluentHypergeometric (-(n : 𝕂)) (α + 1) z := by
  rw [Polynomial.genLaguerre_def, Polynomial.eval_finsetSum,
    Hypergeometric.confluentHypergeometric_neg_nat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    smul_eq_mul]
  rw [← mul_assoc]; congr 1
  rw [confluentCoeff_eq, Hypergeometric.ascPochhammer_eval_neg_nat_of_le hkn,
    ringChoose_add_nat_eq_ascPochhammer_div α (Nat.sub_le n k),
    ringChoose_add_nat_eq_ascPochhammer_div α le_rfl]
  simp only [Nat.sub_self, Nat.cast_zero, add_zero, Nat.sub_sub_self hkn]
  have hpoch : (ascPochhammer 𝕂 n).eval (α + 1) =
      (ascPochhammer 𝕂 k).eval (α + 1) * (ascPochhammer 𝕂 (n - k)).eval (α + 1 + (k : 𝕂)) := by
    rw [← pochhammerRising_def, ← pochhammerRising_def, ← pochhammerRising_def,
      ← pochhammerRising_add, Nat.add_sub_of_le hkn]
  have hαk : (ascPochhammer 𝕂 k).eval (α + 1) ≠ 0 := by
    rw [← pochhammerRising_def, pochhammerRising_ne_zero_iff]
    exact fun j hj ↦ hα j (lt_of_lt_of_le hj hkn)
  have hfac_n : (n.factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_k : (k.factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac_nk : ((n - k).factorial : 𝕂) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hdiv : ((n.factorial / (n - k).factorial : ℕ) : 𝕂) * ((n - k).factorial : 𝕂) =
      (n.factorial : 𝕂) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.sub_le n k))
  rw [show α + (k : 𝕂) + 1 = α + 1 + (k : 𝕂) by ring, hpoch]
  field_simp [hαk, hfac_n, hfac_k, hfac_nk]; rw [← hdiv]; ring

/-- Generalized Laguerre polynomial as a terminating complex `₁F₁`:
`L_n^(α)(z) = Ring.choose (α + n) n * ₁F₁(-n; α + 1; z)`. -/
theorem genLaguerre_eval_eq_confluentHypergeometric_complex (n : ℕ) {α : ℂ}
    (hα : ∀ k < n, α + 1 + (k : ℂ) ≠ 0) (z : ℂ) :
    (Polynomial.genLaguerre ℂ α n).eval z =
      Ring.choose (α + n) n *
        SpecialFunctions.confluentHypergeometric (-(n : ℂ)) (α + 1) z :=
  genLaguerre_eval_eq_confluentHypergeometric n hα z

/-- Generalized Laguerre polynomial as a Pochhammer-scaled `₁F₁` on `ℂ`:
`L_n^(α)(z) = ((α + 1)_n / n!) * ₁F₁(-n; α + 1; z)`. -/
theorem genLaguerre_eval_eq_ascPochhammer_div_fact_mul_confluent_complex (n : ℕ) {α : ℂ}
    (hα : ∀ k < n, α + 1 + (k : ℂ) ≠ 0) (z : ℂ) :
    (Polynomial.genLaguerre ℂ α n).eval z =
      (ascPochhammer ℂ n).eval (α + 1) / (n.factorial : ℂ) *
        SpecialFunctions.confluentHypergeometric (-(n : ℂ)) (α + 1) z := by
  rw [genLaguerre_eval_eq_confluentHypergeometric_complex n hα z,
    ringChoose_add_nat_eq_ascPochhammer_div α le_rfl]; simp

/-- Real generalized Laguerre polynomial as a terminating real `₁F₁`:
`L_n^(α)(x) = Ring.choose (α + n) n * ₁F₁(-n; α + 1; x)`. -/
theorem genLaguerre_eval_eq_confluentHypergeometric_real (n : ℕ) {α : ℝ}
    (hα : ∀ k < n, α + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    (Polynomial.genLaguerre ℝ α n).eval x =
      Ring.choose (α + n) n *
        SpecialFunctions.confluentHypergeometric (-(n : ℝ)) (α + 1) x :=
  genLaguerre_eval_eq_confluentHypergeometric n hα x

/-- Ring-homomorphism compatibility of terminating `₁F₁(-n; b; x)` under `ℝ →+* ℂ`. -/
private lemma complex_confluentHypergeometric_ofReal_neg_nat (n : ℕ) (b x : ℝ) :
    ((SpecialFunctions.confluentHypergeometric (-(n : ℝ)) b x : ℝ) : ℂ) =
      SpecialFunctions.confluentHypergeometric (-(n : ℂ)) (b : ℂ) (x : ℂ) := by
  rw [Hypergeometric.confluentHypergeometric_neg_nat_eq_terminatingGeneralized,
    Hypergeometric.confluentHypergeometric_neg_nat_eq_terminatingGeneralized]
  have h := Hypergeometric.map_terminatingGeneralized Complex.ofRealHom n ![-(n : ℝ)] ![b] x
  have ha : (Complex.ofRealHom ∘ ![-(n : ℝ)]) = ![-(n : ℂ)] := by ext i; fin_cases i; simp
  have hb : (Complex.ofRealHom ∘ ![b]) = ![(b : ℂ)] := by ext i; fin_cases i; simp
  simpa [ha, hb] using h

/-- Real generalized Laguerre polynomial coerced into `ℂ` equals the binomial coefficient times
complex `₁F₁(-n; α + 1; x)`. -/
theorem genLaguerre_eval_eq_confluentHypergeometric_real_to_complex (n : ℕ) {α : ℝ}
    (hα : ∀ k < n, α + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    (((Polynomial.genLaguerre ℝ α n).eval x : ℝ) : ℂ) =
      Ring.choose ((α : ℂ) + n) n *
        SpecialFunctions.confluentHypergeometric (-(n : ℂ)) ((α : ℂ) + 1) (x : ℂ) := by
  have hch : ((Ring.choose (α + (n : ℝ)) n : ℝ) : ℂ) = Ring.choose ((α : ℂ) + n) n := by
    simpa using Ring.map_choose Complex.ofRealHom (α + (n : ℝ)) n
  rw [genLaguerre_eval_eq_confluentHypergeometric_real n hα x, Complex.ofReal_mul, hch,
    complex_confluentHypergeometric_ofReal_neg_nat]; simp

/-- Binomial product splitting used in the Jacobi-to-`₂F₁` re-expansion:
`choose (α + n) (n - r) * (n - r).choose (m - r) = choose (α + n) (n - m) * choose (α + m) (m - r)`
for `r ≤ m ≤ n`. -/
private lemma ringChoose_mul_natChoose_split {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
    (α : 𝕂) {r m n : ℕ} (hrm : r ≤ m) (hmn : m ≤ n) :
    Ring.choose (α + (n : 𝕂)) (n - r) * ((n - r).choose (m - r) : 𝕂) =
      Ring.choose (α + (n : 𝕂)) (n - m) * Ring.choose (α + (m : 𝕂)) (m - r) := by
  have hrn : r ≤ n := le_trans hrm hmn
  rw [ringChoose_add_nat_eq_ascPochhammer_div α (Nat.sub_le n r),
    ringChoose_add_nat_eq_ascPochhammer_div α (Nat.sub_le n m),
    ringChoose_add_nat_eq_ascPochhammer_div α (Nat.sub_le m r)]
  simp only [Nat.sub_sub_self hrn, Nat.sub_sub_self hmn, Nat.sub_sub_self hrm]
  have hnr_fac : ((n - r).factorial : 𝕂) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))
  have hnm_fac : ((n - m).factorial : 𝕂) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
  have hmr_fac : ((m - r).factorial : 𝕂) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - r))
  have hch : ((n - r).choose (m - r) : 𝕂) * ((m - r).factorial : 𝕂) * ((n - m).factorial : 𝕂) =
      ((n - r).factorial : 𝕂) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hmn r)
    rw [show (n - r) - (m - r) = n - m by omega] at hnat; exact_mod_cast hnat
  have hpoch : (ascPochhammer 𝕂 (n - r)).eval (α + (r : 𝕂) + 1) =
      (ascPochhammer 𝕂 (m - r)).eval (α + (r : 𝕂) + 1) *
        (ascPochhammer 𝕂 (n - m)).eval (α + (m : 𝕂) + 1) := by
    have hshift : α + (r : 𝕂) + 1 + ((m - r : ℕ) : 𝕂) = α + (m : 𝕂) + 1 := by
      have hrm_cast : (r : 𝕂) + ((m - r : ℕ) : 𝕂) = (m : 𝕂) := by
        exact_mod_cast Nat.add_sub_of_le hrm
      linear_combination hrm_cast
    rw [← show (m - r) + (n - m) = n - r by omega, ← pochhammerRising_def, pochhammerRising_add,
      hshift, pochhammerRising_def, pochhammerRising_def]
  rw [hpoch]; field_simp [hnr_fac, hnm_fac, hmr_fac]; rw [← hch]; ring

/-- Canonical Jacobi polynomial evaluated as a terminating Gauss hypergeometric polynomial
`₂F₁(-n, n + α + β + 1; α + 1; (1 - z) / 2)` over any `[RCLike 𝕂]`. -/
theorem jacobiOrthogPoly_eval_eq_ordinaryHypergeometric {𝕂 : Type*} [RCLike 𝕂]
    (α β : 𝕂) (n : ℕ) (hα : ∀ k < n, α + 1 + (k : 𝕂) ≠ 0) (z : 𝕂) :
    (jacobiOrthogPoly 𝕂 α β n).eval z =
      Ring.choose (α + n) n *
        ₂F₁ (-(n : 𝕂)) ((n : 𝕂) + α + β + 1) (α + 1) ((1 - z) / 2) := by
  rw [jacobiOrthogPoly_def]
  set u : 𝕂 := (z - 1) / 2
  have hu1 : (2 : 𝕂)⁻¹ * (z - 1) = u := by simp only [u]; ring
  have hu2 : (2 : 𝕂)⁻¹ * (z + 1) = 1 + u := by simp only [u]; ring
  have hu3 : (1 - z) / 2 = -u := by simp only [u]; ring
  rw [Polynomial.eval_finsetSum]
  have hlhs1 :
      ∑ k ∈ Finset.range (n + 1),
          (Polynomial.C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) *
            (Polynomial.C (2 : 𝕂)⁻¹ * (Polynomial.X - 1)) ^ (n - k) *
            (Polynomial.C (2 : 𝕂)⁻¹ * (Polynomial.X + 1)) ^ k).eval z =
        ∑ r ∈ Finset.range (n + 1),
          Ring.choose (α + n) (n - r) * Ring.choose (β + n) r * u ^ r * (1 + u) ^ (n - r) := by
    rw [← Finset.sum_range_reflect (fun r ↦ Ring.choose (α + n) (n - r) * Ring.choose (β + n) r *
      u ^ r * (1 + u) ^ (n - r)) (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, hu1, hu2,
      show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hk']
  have hlhs2 :
      ∑ r ∈ Finset.range (n + 1),
          Ring.choose (α + n) (n - r) * Ring.choose (β + n) r * u ^ r * (1 + u) ^ (n - r) =
        ∑ m ∈ Finset.range (n + 1),
          (∑ r ∈ Finset.range (m + 1),
            Ring.choose (α + n) (n - r) * Ring.choose (β + n) r *
              ((n - r).choose (m - r) : 𝕂)) * u ^ m := by
    have hexp : ∀ r : ℕ,
        Ring.choose (α + n) (n - r) * Ring.choose (β + n) r * u ^ r * (1 + u) ^ (n - r) =
          ∑ j ∈ Finset.range (n - r + 1), Ring.choose (α + n) (n - r) * Ring.choose (β + n) r *
            ((n - r).choose j : 𝕂) * u ^ (r + j) := fun r ↦ by
      rw [add_comm (1 : 𝕂) u, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [one_pow, mul_one, pow_add]; ring
    simp_rw [hexp, Finset.sum_mul]; rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ ⟨p.1 + p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1 - q.2⟩)
      (fun _ hp ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega)
      (fun _ hq ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega)
      (fun _ _ ↦ by ext <;> simp)
      (fun q hq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hq
        exact Sigma.ext (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hq.2)) (by simp))
      (fun p _ ↦ by rw [Nat.add_sub_cancel_left p.1 p.2])
  rw [hlhs1, hlhs2, hu3, Hypergeometric.ordinaryHypergeometric_neg_nat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hinner : ∑ r ∈ Finset.range (m + 1),
        Ring.choose (α + n) (n - r) * Ring.choose (β + n) r * ((n - r).choose (m - r) : 𝕂) =
      Ring.choose (α + n) (n - m) * Ring.choose ((n : 𝕂) + α + β + m) m := by
    have hsplit : ∑ r ∈ Finset.range (m + 1),
          Ring.choose (α + n) (n - r) * Ring.choose (β + n) r * ((n - r).choose (m - r) : 𝕂) =
        Ring.choose (α + n) (n - m) * ∑ r ∈ Finset.range (m + 1),
            Ring.choose (α + (m : 𝕂)) (m - r) * Ring.choose (β + (n : 𝕂)) r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hs := ringChoose_mul_natChoose_split α (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hmn
      linear_combination Ring.choose (β + (n : 𝕂)) r * hs
    rw [hsplit]; congr 1
    have hv := Ring.add_choose_eq (r := α + (m : 𝕂)) (s := β + (n : 𝕂)) m (Commute.all _ _)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
    have hrefl : ∑ r ∈ Finset.range (m + 1),
          Ring.choose (α + (m : 𝕂)) (m - r) * Ring.choose (β + (n : 𝕂)) r =
        ∑ i ∈ Finset.range (m + 1),
          Ring.choose (α + (m : 𝕂)) i * Ring.choose (β + (n : 𝕂)) (m - i) := by
      rw [← Finset.sum_range_reflect (fun i ↦ Ring.choose (α + (m : 𝕂)) i *
        Ring.choose (β + (n : 𝕂)) (m - i)) (m + 1)]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr' : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [show m + 1 - 1 - r = m - r by omega, Nat.sub_sub_self hr']
    rw [hrefl, ← hv]; congr 1; ring
  rw [hinner]; simp only [smul_eq_mul, ordinaryHypergeometricCoefficient]
  rw [Hypergeometric.ascPochhammer_eval_neg_nat_of_le hmn,
    ringChoose_add_nat_eq_ascPochhammer_div α (Nat.sub_le n m),
    ringChoose_add_nat_eq_ascPochhammer_div α le_rfl,
    ringChoose_add_nat_eq_ascPochhammer_div ((n : 𝕂) + α + β) le_rfl]
  simp only [Nat.sub_self, Nat.cast_zero, add_zero, Nat.sub_sub_self hmn]
  have hpoch : (ascPochhammer 𝕂 n).eval (α + 1) =
      (ascPochhammer 𝕂 m).eval (α + 1) * (ascPochhammer 𝕂 (n - m)).eval (α + 1 + (m : 𝕂)) := by
    rw [← pochhammerRising_def, ← pochhammerRising_def, ← pochhammerRising_def,
      ← pochhammerRising_add, Nat.add_sub_of_le hmn]
  have hαm : (ascPochhammer 𝕂 m).eval (α + 1) ≠ 0 := by
    rw [← pochhammerRising_def, pochhammerRising_ne_zero_iff]
    exact fun j hj ↦ hα j (lt_of_lt_of_le hj hmn)
  have hfac_n : (n.factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_m : (m.factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfac_nm : ((n - m).factorial : 𝕂) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
  have hdiv : ((n.factorial / (n - m).factorial : ℕ) : 𝕂) * ((n - m).factorial : 𝕂) =
      (n.factorial : 𝕂) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.sub_le n m))
  have hnegpow : (-1 : 𝕂) ^ m * (-u) ^ m = u ^ m := by rw [← mul_pow]; simp
  rw [show α + (m : 𝕂) + 1 = α + 1 + (m : 𝕂) by ring, hpoch]
  field_simp [hαm, hfac_n, hfac_m, hfac_nm]
  calc (ascPochhammer 𝕂 (n - m)).eval (α + 1 + (m : 𝕂)) *
        (ascPochhammer 𝕂 m).eval ((n : 𝕂) + α + β + 1) * u ^ m * (n.factorial : 𝕂)
      = (ascPochhammer 𝕂 (n - m)).eval (α + 1 + (m : 𝕂)) *
          (ascPochhammer 𝕂 m).eval ((n : 𝕂) + α + β + 1) * ((-1 : 𝕂) ^ m * (-u) ^ m) *
          (((n.factorial / (n - m).factorial : ℕ) : 𝕂) * ((n - m).factorial : 𝕂)) := by
        rw [hnegpow, hdiv]
    _ = _ := by ring

/-- Real Jacobi polynomial as `₂F₁` under the classical orthogonality parameter range
`α > -1`. -/
theorem jacobiOrthogPoly_eval_eq_ordinaryHypergeometric_real_of_gt_neg_one {α : ℝ} (hα : -1 < α)
    (β : ℝ) (n : ℕ) (x : ℝ) :
    (jacobiOrthogPoly ℝ α β n).eval x =
      Ring.choose (α + n) n *
        ₂F₁ (-(n : ℝ)) ((n : ℝ) + α + β + 1) (α + 1) ((1 - x) / 2) :=
  jacobiOrthogPoly_eval_eq_ordinaryHypergeometric α β n
    (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) x

/-- Aggregate theorem packaging Kummer's confluent ODE and first transformation for
`SpecialFunctions.confluentHypergeometric`, the Laguerre-as-`₁F₁` identifications (complex and
real), and the Jacobi-as-`₂F₁` identifications (complex and real). -/
theorem kummer1F1_firstTransform_laguerreJacobi_eq (a : ℂ) {b : ℂ}
    (hb : ∀ n : ℕ, b ≠ -(n : ℂ)) (z : ℂ) :
    (z * deriv^[2] (SpecialFunctions.confluentHypergeometric a b : ℂ → ℂ) z +
        (b - z) * deriv (SpecialFunctions.confluentHypergeometric a b : ℂ → ℂ) z -
        a * SpecialFunctions.confluentHypergeometric a b z = 0) ∧
    (SpecialFunctions.confluentHypergeometric a b z =
        Complex.exp z * SpecialFunctions.confluentHypergeometric (b - a) b (-z)) ∧
    (∀ (n : ℕ) (α : ℂ), (∀ k < n, α + 1 + (k : ℂ) ≠ 0) →
        (Polynomial.genLaguerre ℂ α n).eval z =
          Ring.choose (α + n) n *
            SpecialFunctions.confluentHypergeometric (-(n : ℂ)) (α + 1) z) ∧
    (∀ (n : ℕ) (α : ℝ) (x : ℝ), (∀ k < n, α + 1 + (k : ℝ) ≠ 0) →
        (Polynomial.genLaguerre ℝ α n).eval x =
          Ring.choose (α + n) n *
            SpecialFunctions.confluentHypergeometric (-(n : ℝ)) (α + 1) x) ∧
    (∀ (n : ℕ) (α β : ℂ), (∀ k < n, α + 1 + (k : ℂ) ≠ 0) →
        (jacobiOrthogPoly ℂ α β n).eval z =
          Ring.choose (α + n) n *
            ₂F₁ (-(n : ℂ)) ((n : ℂ) + α + β + 1) (α + 1) ((1 - z) / 2)) ∧
    (∀ (n : ℕ) (α β x : ℝ), (∀ k < n, α + 1 + (k : ℝ) ≠ 0) →
        (jacobiOrthogPoly ℝ α β n).eval x =
          Ring.choose (α + n) n *
            ₂F₁ (-(n : ℝ)) ((n : ℝ) + α + β + 1) (α + 1) ((1 - x) / 2)) :=
  ⟨confluentHypergeometric_ode a hb z, confluentHypergeometric_first_transform a hb z,
    fun n _ hα ↦ genLaguerre_eval_eq_confluentHypergeometric_complex n hα z,
    fun n _ x hα ↦ genLaguerre_eval_eq_confluentHypergeometric_real n hα x,
    fun n α β hα ↦ jacobiOrthogPoly_eval_eq_ordinaryHypergeometric α β n hα z,
    fun n α β x hα ↦ jacobiOrthogPoly_eval_eq_ordinaryHypergeometric α β n hα x⟩

end KummerAndOrthogonalPolynomials

section Witnesses

/-! ### Concrete evaluation and non-vacuity witnesses -/

/-- Diagonal Kummer witness: `₁F₁(1; 1; z) = Complex.exp z`, and Kummer's first transformation
holds concretely at `a = b = 1`. -/
private theorem kummer_diag_one_one_witness (z : ℂ) :
    SpecialFunctions.confluentHypergeometric (1 : ℂ) 1 z = Complex.exp z ∧
      SpecialFunctions.confluentHypergeometric (1 : ℂ) 1 z =
        Complex.exp z * SpecialFunctions.confluentHypergeometric (0 : ℂ) 1 (-z) := by
  have h1 : ∀ n : ℕ, (1 : ℂ) ≠ -(n : ℂ) := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdiag : SpecialFunctions.confluentHypergeometric (1 : ℂ) 1 z = Complex.exp z := by
    simpa [Complex.exp_eq_exp_ℂ] using SpecialFunctions.confluentHypergeometric_diag_eq_exp
      (𝕂 := ℂ) (𝔸 := ℂ) (a := (1 : ℂ)) (natCast_ne_neg_of_ne_neg h1) z
  exact ⟨hdiag, by simpa using confluentHypergeometric_first_transform (1 : ℂ) h1 z⟩

/-- Degree-two generalized Laguerre hypergeometric witness:
`L_2^(1)(x) = 3 * ₁F₁(-2; 2; x) = (x^2 - 6x + 6) / 2`. -/
private theorem genLaguerre_two_hypergeometric_witness (x : ℝ) :
    (Polynomial.genLaguerre ℝ 1 2).eval x =
      Ring.choose ((1 : ℝ) + 2) 2 *
        SpecialFunctions.confluentHypergeometric (-(2 : ℝ)) (1 + 1) x ∧
      (Polynomial.genLaguerre ℝ 1 2).eval x = (x ^ 2 - 6 * x + 6) / 2 := by
  refine ⟨genLaguerre_eval_eq_confluentHypergeometric_real 2 (fun k _ ↦ by positivity) x, ?_⟩
  rw [Polynomial.genLaguerre_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  rw [show Ring.choose ((1 : ℝ) + (2 : ℕ)) 2 = 3 by
      rw [show (1 : ℝ) + (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]; norm_num,
    show Ring.choose ((1 : ℝ) + (2 : ℕ)) 1 = 3 by
      rw [show (1 : ℝ) + (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]; norm_num,
    Ring.choose_zero_right]; ring

/-- Degree-two Jacobi polynomial hypergeometric witness at `α = 0, β = 0` (Legendre `P_2`):
`P_2^(0, 0)(x) = ₂F₁(-2, 3; 1; (1 - x) / 2) = (3 x^2 - 1) / 2`. -/
private theorem jacobiOrthogPoly_two_hypergeometric_witness (x : ℝ) :
    (jacobiOrthogPoly ℝ 0 0 2).eval x =
      Ring.choose ((0 : ℝ) + 2) 2 *
        ₂F₁ (-(2 : ℝ)) ((2 : ℝ) + 0 + 0 + 1) (0 + 1) ((1 - x) / 2) ∧
      (jacobiOrthogPoly ℝ 0 0 2).eval x = (3 * x ^ 2 - 1) / 2 := by
  refine ⟨jacobiOrthogPoly_eval_eq_ordinaryHypergeometric_real_of_gt_neg_one (by norm_num) 0 2 x,
    ?_⟩
  rw [jacobiOrthogPoly_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Ring.choose_natCast]
  norm_num; ring

/-- Concrete non-vacuous Gauss contiguous evaluation witness at `(a, b, c, z) = (-1, 2, 3, 1/2)`:
`F(-1, 2; 3; 1/2) = 2/3`, `F(0, 2; 3; 1/2) = 1`, `F(-1, 3; 3; 1/2) = 1/2`, satisfying the
`{a+, b+}` contiguous relation `(2 - (-1)) F + (-1) F(a+) - 2 F(b+) = 0`. -/
private theorem gauss_contiguous_concrete_witness :
    (∀ n : ℕ, (3 : ℂ) ≠ -(n : ℂ)) ∧ ‖(1 / 2 : ℂ)‖ < 1 ∧
      ₂F₁ (-1 : ℂ) 2 3 (1 / 2 : ℂ) = 2 / 3 ∧ ₂F₁ (-1 + 1 : ℂ) 2 3 (1 / 2 : ℂ) = 1 ∧
      ₂F₁ (-1 : ℂ) (2 + 1) 3 (1 / 2 : ℂ) = 1 / 2 ∧
      ((2 - (-1 : ℂ)) * ₂F₁ (-1 : ℂ) 2 3 (1 / 2 : ℂ) +
        (-1 : ℂ) * ₂F₁ (-1 + 1 : ℂ) 2 3 (1 / 2 : ℂ) -
        (2 : ℂ) * ₂F₁ (-1 : ℂ) (2 + 1) 3 (1 / 2 : ℂ) = 0) := by
  have hc : ∀ n : ℕ, (3 : ℂ) ≠ -(n : ℂ) := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.re_ofNat, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hF : ₂F₁ (-1 : ℂ) 2 3 (1 / 2 : ℂ) = 2 / 3 := by
    have h := Hypergeometric.ordinaryHypergeometric_neg_nat (𝕂 := ℂ) (𝔸 := ℂ) 1 2 3 (1 / 2 : ℂ)
    simp only [Nat.cast_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, ordinaryHypergeometricCoefficient, smul_eq_mul, ascPochhammer_zero,
      ascPochhammer_one, Polynomial.eval_one, Polynomial.eval_X] at h; rw [h]; norm_num
  have hFa : ₂F₁ (-1 + 1 : ℂ) 2 3 (1 / 2 : ℂ) = 1 := by
    have h := Hypergeometric.ordinaryHypergeometric_neg_nat (𝕂 := ℂ) (𝔸 := ℂ) 0 2 3 (1 / 2 : ℂ)
    simp only [Nat.cast_zero, neg_zero, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, ordinaryHypergeometricCoefficient, smul_eq_mul,
      ascPochhammer_zero, Polynomial.eval_one, pow_zero, mul_one] at h
    norm_num at h; simpa [neg_add_cancel] using h
  have hFb : ₂F₁ (-1 : ℂ) (2 + 1) 3 (1 / 2 : ℂ) = 1 / 2 := by
    have h := Hypergeometric.ordinaryHypergeometric_neg_nat (𝕂 := ℂ) (𝔸 := ℂ) 1 (2 + 1) 3
      (1 / 2 : ℂ)
    simp only [Nat.cast_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, ordinaryHypergeometricCoefficient, smul_eq_mul, ascPochhammer_zero,
      ascPochhammer_one, Polynomial.eval_one, Polynomial.eval_X] at h; rw [h]; norm_num
  exact ⟨hc, hz, hF, hFa, hFb, ordinaryHypergeometric_contiguous_a_plus_b_plus (-1 : ℂ) 2 hc hz⟩

end Witnesses

end PaperLib.Analysis.ClassicalOrthogHypergeom
