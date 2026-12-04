/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.MPolynomial.EdgeDegree
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Euler Differential and Volterra Integral Operators on the $M$-Polynomial

This module defines the Euler differential operators $D_x, D_y$ and Volterra singular integral
operators $S_x, S_y$ on $\mathbb{R} \times \mathbb{R} \to \mathbb{R}$ under standard Lean axioms,
establishes polynomial and Laurent operator evaluation formulas at $(1, 1)$ for $M_G$, and
recovers the first, second, and second modified Zagreb indices, integer-exponent general Randić
indices, and the symmetric division deg index.

## Main declarations

- `PaperLib.SimpleGraph.mPolyOpDx`, `PaperLib.SimpleGraph.mPolyOpDy`,
  `PaperLib.SimpleGraph.mPolyOpSx`, `PaperLib.SimpleGraph.mPolyOpSy`,
  `PaperLib.SimpleGraph.mPolyOpZPowX`, `PaperLib.SimpleGraph.mPolyOpZPowY`.
- `PaperLib.SimpleGraph.bivarDiffOp`, `PaperLib.SimpleGraph.bivarDiffOp_mPolyFun_one_one`,
  `PaperLib.SimpleGraph.degreeTopologicalIndex_eq_bivarDiffOp_mPolyFun`.
- `PaperLib.SimpleGraph.bivarLaurentEval`, `PaperLib.SimpleGraph.bivarLaurentOp`,
  `PaperLib.SimpleGraph.bivarLaurentOp_mPolyFun_one_one`,
  `PaperLib.SimpleGraph.degreeTopologicalIndex_eq_bivarLaurentOp_mPolyFun`.
- `PaperLib.SimpleGraph.firstZagrebIndex_eq_mPolyOp`,
  `PaperLib.SimpleGraph.secondZagrebIndex_eq_mPolyOp`,
  `PaperLib.SimpleGraph.secondModifiedZagrebIndex`,
  `PaperLib.SimpleGraph.secondModifiedZagrebIndex_eq_mPolyOp`,
  `PaperLib.SimpleGraph.generalRandicNatIndex`,
  `PaperLib.SimpleGraph.generalRandicNatIndex_eq_mPolyOp`,
  `PaperLib.SimpleGraph.generalRandicNegNatIndex`,
  `PaperLib.SimpleGraph.generalRandicNegNatIndex_eq_mPolyOp`,
  `PaperLib.SimpleGraph.symmetricDivisionIndex`,
  `PaperLib.SimpleGraph.symmetricDivisionIndex_eq_mPolyOp`.

## References

- B. Furtula and I. Gutman, *A forgotten topological index*, Journal of Mathematical Chemistry
  (2015), doi:10.1007/s10910-015-0480-z.
- I. Gutman and O. E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986,
  doi:10.1007/978-3-642-70982-1.
- I. Gutman and N. Trinajstić, *Graph theory and molecular orbitals. Total pi-electron energy of
  alternant hydrocarbons*, Chemical Physics Letters (1972), doi:10.1016/0009-2614(72)85099-1.
- M. Randić, *Characterization of molecular branching*, Journal of the American Chemical Society
  (1975), doi:10.1021/ja00856a001.
- S. Wagner and H. Wang, *Introduction to Chemical Graph Theory*, Chapman and Hall/CRC, 2018,
  doi:10.1201/9780429450532.
-/

public section

open scoped Polynomial.Bivariate

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section OperatorDefs

/-- Euler differential operator $D_x(F)(x, y) = x \frac{\partial F}{\partial x}(x, y)$. -/
noncomputable def mPolyOpDx (F : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x y ↦ x * deriv (fun t ↦ F t y) x

lemma mPolyOpDx_def (F : ℝ → ℝ → ℝ) :
    mPolyOpDx F = fun x y ↦ x * deriv (fun t ↦ F t y) x := by
  with_unfolding_all rfl

@[grind =]
theorem mPolyOpDx_apply (F : ℝ → ℝ → ℝ) (x y : ℝ) :
    mPolyOpDx F x y = x * deriv (fun t ↦ F t y) x := by
  with_unfolding_all rfl

/-- Euler differential operator $D_y(F)(x, y) = y \frac{\partial F}{\partial y}(x, y)$. -/
noncomputable def mPolyOpDy (F : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x y ↦ y * deriv (fun t ↦ F x t) y

lemma mPolyOpDy_def (F : ℝ → ℝ → ℝ) :
    mPolyOpDy F = fun x y ↦ y * deriv (fun t ↦ F x t) y := by
  with_unfolding_all rfl

@[grind =]
theorem mPolyOpDy_apply (F : ℝ → ℝ → ℝ) (x y : ℝ) :
    mPolyOpDy F x y = y * deriv (fun t ↦ F x t) y := by
  with_unfolding_all rfl

/-- Singular integral operator $S_x(F)(x, y) = \int_0^x \frac{F(t, y)}{t}\,dt$. -/
noncomputable def mPolyOpSx (F : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x y ↦ ∫ t in (0 : ℝ)..x, F t y / t

lemma mPolyOpSx_def (F : ℝ → ℝ → ℝ) :
    mPolyOpSx F = fun x y ↦ ∫ t in (0 : ℝ)..x, F t y / t := by
  with_unfolding_all rfl

@[grind =]
theorem mPolyOpSx_apply (F : ℝ → ℝ → ℝ) (x y : ℝ) :
    mPolyOpSx F x y = ∫ t in (0 : ℝ)..x, F t y / t := by
  with_unfolding_all rfl

/-- Singular integral operator $S_y(F)(x, y) = \int_0^y \frac{F(x, t)}{t}\,dt$. -/
noncomputable def mPolyOpSy (F : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x y ↦ ∫ t in (0 : ℝ)..y, F x t / t

lemma mPolyOpSy_def (F : ℝ → ℝ → ℝ) :
    mPolyOpSy F = fun x y ↦ ∫ t in (0 : ℝ)..y, F x t / t := by
  with_unfolding_all rfl

@[grind =]
theorem mPolyOpSy_apply (F : ℝ → ℝ → ℝ) (x y : ℝ) :
    mPolyOpSy F x y = ∫ t in (0 : ℝ)..y, F x t / t := by
  with_unfolding_all rfl

/-- Real bivariate monomial function $(x, y) \mapsto x^i y^j$. -/
def bivarMonomial (i j : ℕ) : ℝ → ℝ → ℝ :=
  fun x y ↦ x ^ i * y ^ j

lemma bivarMonomial_def (i j : ℕ) : bivarMonomial i j = fun x y ↦ x ^ i * y ^ j := by
  with_unfolding_all rfl

@[grind =]
theorem bivarMonomial_apply (i j : ℕ) (x y : ℝ) : bivarMonomial i j x y = x ^ i * y ^ j := by
  with_unfolding_all rfl

end OperatorDefs

section MonomialAction

private lemma mPolyOpDx_smul (c : ℝ) (F : ℝ → ℝ → ℝ) :
    mPolyOpDx (c • F) = c • mPolyOpDx F := by
  ext x y
  simp only [mPolyOpDx_apply, Pi.smul_apply, smul_eq_mul, deriv_const_mul_field]
  ring

private lemma mPolyOpDy_smul (c : ℝ) (F : ℝ → ℝ → ℝ) :
    mPolyOpDy (c • F) = c • mPolyOpDy F := by
  ext x y
  simp only [mPolyOpDy_apply, Pi.smul_apply, smul_eq_mul, deriv_const_mul_field]
  ring

private lemma mPolyOpSx_smul (c : ℝ) (F : ℝ → ℝ → ℝ) :
    mPolyOpSx (c • F) = c • mPolyOpSx F := by
  ext x y
  simp only [mPolyOpSx_apply, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
    intervalIntegral.integral_const_mul]

private lemma mPolyOpSy_smul (c : ℝ) (F : ℝ → ℝ → ℝ) :
    mPolyOpSy (c • F) = c • mPolyOpSy F := by
  ext x y
  simp only [mPolyOpSy_apply, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
    intervalIntegral.integral_const_mul]

private lemma mPolyOpSx_iter_smul (r : ℕ) (c : ℝ) (F : ℝ → ℝ → ℝ) :
    mPolyOpSx^[r] (c • F) = c • mPolyOpSx^[r] F := by
  induction r generalizing F with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, mPolyOpSx_smul, ih, Function.iterate_succ_apply]

private lemma mPolyOpDx_bivarMonomial (i j : ℕ) :
    mPolyOpDx (bivarMonomial i j) = (i : ℝ) • bivarMonomial i j := by
  ext x y
  simp only [mPolyOpDx_apply, bivarMonomial_apply, Pi.smul_apply, smul_eq_mul]
  have hd : deriv (fun t : ℝ ↦ t ^ i * y ^ j) x = (i : ℝ) * x ^ (i - 1) * y ^ j := by
    have hmul : (fun t : ℝ ↦ t ^ i * y ^ j) = fun t : ℝ ↦ y ^ j * t ^ i := by
      ext t; ring
    rw [hmul, deriv_const_mul_field, deriv_pow_field]
    ring
  rw [hd]
  cases i with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

private lemma mPolyOpDy_bivarMonomial (i j : ℕ) :
    mPolyOpDy (bivarMonomial i j) = (j : ℝ) • bivarMonomial i j := by
  ext x y
  simp only [mPolyOpDy_apply, bivarMonomial_apply, Pi.smul_apply, smul_eq_mul]
  rw [deriv_const_mul_field, deriv_pow_field]
  cases j with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

private lemma ae_ne_zero_volume : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 0 := by
  rw [MeasureTheory.ae_iff]
  simp

private lemma intervalIntegrable_pow_div_self {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ m / t) MeasureTheory.volume 0 x := by
  have hcont : IntervalIntegrable (fun t : ℝ ↦ t ^ (m - 1)) MeasureTheory.volume 0 x :=
    intervalIntegral.intervalIntegrable_pow (m - 1)
  refine hcont.congr_ae ?_
  filter_upwards [MeasureTheory.ae_restrict_of_ae ae_ne_zero_volume] with t ht
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ]
    exact (mul_div_cancel_right₀ (t ^ k) ht).symm

private lemma integral_pow_div_self {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (∫ t : ℝ in (0 : ℝ)..x, t ^ m / t) = (m : ℝ)⁻¹ * x ^ m := by
  have hae : ∀ᵐ t : ℝ ∂MeasureTheory.volume,
      t ∈ Set.uIoc 0 x → t ^ m / t = t ^ (m - 1) := by
    filter_upwards [ae_ne_zero_volume] with t ht _
    cases m with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      exact mul_div_cancel_right₀ (t ^ k) ht
  rw [intervalIntegral.integral_congr_ae hae, integral_pow]
  have hm1 : m - 1 + 1 = m := by omega
  have hm0 : m ≠ 0 := by omega
  rw [hm1, zero_pow hm0, sub_zero, Nat.cast_pred hm, sub_add_cancel, div_eq_inv_mul]

private lemma intervalIntegrable_bivarMonomial_div_left {i : ℕ} (hi : 1 ≤ i) (j : ℕ) (x y : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ bivarMonomial i j t y / t) MeasureTheory.volume 0 x := by
  have heq : (fun t : ℝ ↦ bivarMonomial i j t y / t) = fun t : ℝ ↦ y ^ j * (t ^ i / t) := by
    ext t; rw [bivarMonomial_apply]; ring
  rw [heq]
  exact (intervalIntegrable_pow_div_self hi x).const_mul (y ^ j)

private lemma intervalIntegrable_bivarMonomial_div_right (i : ℕ) {j : ℕ} (hj : 1 ≤ j) (x y : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ bivarMonomial i j x t / t) MeasureTheory.volume 0 y := by
  have heq : (fun t : ℝ ↦ bivarMonomial i j x t / t) = fun t : ℝ ↦ x ^ i * (t ^ j / t) := by
    ext t; rw [bivarMonomial_apply]; ring
  rw [heq]
  exact (intervalIntegrable_pow_div_self hj y).const_mul (x ^ i)

private lemma mPolyOpSx_bivarMonomial {i : ℕ} (hi : 1 ≤ i) (j : ℕ) :
    mPolyOpSx (bivarMonomial i j) = (i : ℝ)⁻¹ • bivarMonomial i j := by
  ext x y
  simp only [mPolyOpSx_apply, bivarMonomial_apply, Pi.smul_apply, smul_eq_mul]
  have heq : (fun t : ℝ ↦ t ^ i * y ^ j / t) = fun t : ℝ ↦ y ^ j * (t ^ i / t) := by
    ext t; ring
  rw [heq, intervalIntegral.integral_const_mul, integral_pow_div_self hi x]
  ring

private lemma mPolyOpSy_bivarMonomial (i : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    mPolyOpSy (bivarMonomial i j) = (j : ℝ)⁻¹ • bivarMonomial i j := by
  ext x y
  simp only [mPolyOpSy_apply, bivarMonomial_apply, Pi.smul_apply, smul_eq_mul]
  have heq : (fun t : ℝ ↦ x ^ i * t ^ j / t) = fun t : ℝ ↦ x ^ i * (t ^ j / t) := by
    ext t; ring
  rw [heq, intervalIntegral.integral_const_mul, integral_pow_div_self hj y]
  ring

private lemma mPolyOpSx_iter_bivarMonomial (r : ℕ) {i : ℕ} (hi : 1 ≤ i) (j : ℕ) :
    mPolyOpSx^[r] (bivarMonomial i j) = ((i : ℝ)⁻¹ ^ r) • bivarMonomial i j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, mPolyOpSx_smul, mPolyOpSx_bivarMonomial hi j,
      smul_smul, pow_succ]

private lemma mPolyOpDx_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (a b : ι → ℕ) :
    mPolyOpDx (∑ k ∈ s, c k • bivarMonomial (a k) (b k)) =
      ∑ k ∈ s, c k • mPolyOpDx (bivarMonomial (a k) (b k)) := by
  ext x y
  simp only [mPolyOpDx_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hdiff : ∀ k ∈ s, DifferentiableAt ℝ (fun t : ℝ ↦ c k * bivarMonomial (a k) (b k) t y) x :=
    fun k _ ↦ DifferentiableAt.const_mul
      ((differentiableAt_id.pow (a k)).mul (differentiableAt_const _)) _
  have hfn : (fun t : ℝ ↦ ∑ k ∈ s, c k * bivarMonomial (a k) (b k) t y) =
      ∑ k ∈ s, fun t : ℝ ↦ c k * bivarMonomial (a k) (b k) t y := by
    ext t; simp
  rw [hfn, deriv_sum hdiff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [deriv_const_mul_field]
  ring

private lemma mPolyOpDy_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (a b : ι → ℕ) :
    mPolyOpDy (∑ k ∈ s, c k • bivarMonomial (a k) (b k)) =
      ∑ k ∈ s, c k • mPolyOpDy (bivarMonomial (a k) (b k)) := by
  ext x y
  simp only [mPolyOpDy_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hdiff : ∀ k ∈ s, DifferentiableAt ℝ (fun t : ℝ ↦ c k * bivarMonomial (a k) (b k) x t) y :=
    fun k _ ↦ DifferentiableAt.const_mul
      ((differentiableAt_const _).mul (differentiableAt_id.pow (b k))) _
  have hfn : (fun t : ℝ ↦ ∑ k ∈ s, c k * bivarMonomial (a k) (b k) x t) =
      ∑ k ∈ s, fun t : ℝ ↦ c k * bivarMonomial (a k) (b k) x t := by
    ext t; simp
  rw [hfn, deriv_sum hdiff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [deriv_const_mul_field]
  ring

/-- Action of iterated `mPolyOpDx` on a finite linear combination of bivariate monomials. -/
lemma mPolyOpDx_iter_finset_sum (r : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (a b : ι → ℕ) :
    mPolyOpDx^[r] (∑ k ∈ s, c k • bivarMonomial (a k) (b k)) =
      ∑ k ∈ s, (c k * (a k : ℝ) ^ r) • bivarMonomial (a k) (b k) := by
  induction r with
  | zero => ext x y; simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, mPolyOpDx_finset_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mPolyOpDx_bivarMonomial, smul_smul, pow_succ, mul_assoc]

/-- Action of iterated `mPolyOpDy` on a finite linear combination of bivariate monomials. -/
lemma mPolyOpDy_iter_finset_sum (q : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (a b : ι → ℕ) :
    mPolyOpDy^[q] (∑ k ∈ s, c k • bivarMonomial (a k) (b k)) =
      ∑ k ∈ s, (c k * (b k : ℝ) ^ q) • bivarMonomial (a k) (b k) := by
  induction q with
  | zero => ext x y; simp
  | succ q ih =>
    rw [Function.iterate_succ_apply', ih, mPolyOpDy_finset_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mPolyOpDy_bivarMonomial, smul_smul, pow_succ, mul_assoc]

private lemma mPolyOpSx_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (a b : ι → ℕ)
    (ha : ∀ k ∈ s, 1 ≤ a k) :
    mPolyOpSx (∑ k ∈ s, c k • bivarMonomial (a k) (b k)) =
      ∑ k ∈ s, c k • mPolyOpSx (bivarMonomial (a k) (b k)) := by
  ext x y
  simp only [mPolyOpSx_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hfn : (fun t : ℝ ↦ (∑ k ∈ s, c k * bivarMonomial (a k) (b k) t y) / t) =
      fun t : ℝ ↦ ∑ k ∈ s, c k * (bivarMonomial (a k) (b k) t y / t) := by
    ext t; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ mul_div_assoc _ _ _
  have hint : ∀ k ∈ s,
      IntervalIntegrable (fun t : ℝ ↦ c k * (bivarMonomial (a k) (b k) t y / t))
        MeasureTheory.volume 0 x :=
    fun k hk ↦ (intervalIntegrable_bivarMonomial_div_left (ha k hk) (b k) x y).const_mul (c k)
  rw [hfn, intervalIntegral.integral_finsetSum hint]
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _

private lemma mPolyOpSy_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (a b : ι → ℕ)
    (hb : ∀ k ∈ s, 1 ≤ b k) :
    mPolyOpSy (∑ k ∈ s, c k • bivarMonomial (a k) (b k)) =
      ∑ k ∈ s, c k • mPolyOpSy (bivarMonomial (a k) (b k)) := by
  ext x y
  simp only [mPolyOpSy_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hfn : (fun t : ℝ ↦ (∑ k ∈ s, c k * bivarMonomial (a k) (b k) x t) / t) =
      fun t : ℝ ↦ ∑ k ∈ s, c k * (bivarMonomial (a k) (b k) x t / t) := by
    ext t; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ mul_div_assoc _ _ _
  have hint : ∀ k ∈ s,
      IntervalIntegrable (fun t : ℝ ↦ c k * (bivarMonomial (a k) (b k) x t / t))
        MeasureTheory.volume 0 y :=
    fun k hk ↦ (intervalIntegrable_bivarMonomial_div_right (a k) (hb k hk) x y).const_mul (c k)
  rw [hfn, intervalIntegral.integral_finsetSum hint]
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _

/-- Action of iterated `mPolyOpSx` on a finite linear combination of positive-x-degree monomials. -/
lemma mPolyOpSx_iter_finset_sum (r : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (a b : ι → ℕ) (ha : ∀ k ∈ s, 1 ≤ a k) :
    mPolyOpSx^[r] (∑ k ∈ s, c k • bivarMonomial (a k) (b k)) =
      ∑ k ∈ s, (c k * (a k : ℝ)⁻¹ ^ r) • bivarMonomial (a k) (b k) := by
  induction r with
  | zero => ext x y; simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, mPolyOpSx_finset_sum s _ a b ha]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [mPolyOpSx_bivarMonomial (ha k hk) (b k), smul_smul, pow_succ, mul_assoc]

private lemma mPolyOpSy_iter_finset_sum (q : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (a b : ι → ℕ) (hb : ∀ k ∈ s, 1 ≤ b k) :
    mPolyOpSy^[q] (∑ k ∈ s, c k • bivarMonomial (a k) (b k)) =
      ∑ k ∈ s, (c k * (b k : ℝ)⁻¹ ^ q) • bivarMonomial (a k) (b k) := by
  induction q with
  | zero => ext x y; simp
  | succ q ih =>
    rw [Function.iterate_succ_apply', ih, mPolyOpSy_finset_sum s _ a b hb]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [mPolyOpSy_bivarMonomial (a k) (hb k hk), smul_smul, pow_succ, mul_assoc]

end MonomialAction

section MainTheorems

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Ordered positive integer degree pairs `{(i, j) | 1 ≤ i ≤ j ≤ N}`. -/
def orderedDegreePairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≤ p.2

lemma orderedDegreePairs_def (N : ℕ) :
    orderedDegreePairs N = (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≤ p.2 := by
  with_unfolding_all rfl

private lemma mem_orderedDegreePairs {N i j : ℕ} :
    (i, j) ∈ orderedDegreePairs N ↔ 1 ≤ i ∧ i ≤ j ∧ j ≤ N := by
  simp only [orderedDegreePairs_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

private lemma sum_orderedDegreePairs {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → ℕ → M) :
    (∑ p ∈ orderedDegreePairs N, f p.1 p.2) =
      ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc i N, f i j := by
  simp only [orderedDegreePairs_def, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  omega

/-- Expansion of `mPolyFun G` over `orderedDegreePairs (Fintype.card V)`. -/
lemma mPolyFun_eq_sum_orderedDegreePairs :
    mPolyFun G =
      ∑ p ∈ orderedDegreePairs (Fintype.card V),
        (edgeDegreeCount G p.1 p.2 : ℝ) • bivarMonomial p.1 p.2 := by
  ext x y
  rw [mPolyFun_apply, mPolynomial_eq_sum_Icc G ℝ (maxDegree_le_card G),
    Polynomial.evalEval_finsetSum, Finset.sum_apply, Finset.sum_apply,
    sum_orderedDegreePairs (Fintype.card V)
      (fun i j ↦ ((edgeDegreeCount G i j : ℝ) • bivarMonomial i j) x y)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.evalEval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [bivarMonomial_apply, Polynomial.Bivariate.bivarX_def, Polynomial.evalEval_C, mul_assoc]

/-- Rewriting an `edgeDegreeCount`-weighted sum over `orderedDegreePairs` as nested `range`/`Ico`
sums. -/
lemma sum_orderedDegreePairs_eq_sum_range (g : ℕ → ℕ → ℝ) :
    (∑ p ∈ orderedDegreePairs (Fintype.card V),
      (edgeDegreeCount G p.1 p.2 : ℝ) * g p.1 p.2) =
    ∑ i ∈ Finset.range (Fintype.card V + 1),
      ∑ j ∈ Finset.Ico i (Fintype.card V + 1), (edgeDegreeCount G i j : ℝ) * g i j := by
  rw [sum_orderedDegreePairs (Fintype.card V)
    (fun i j ↦ (edgeDegreeCount G i j : ℝ) * g i j)]
  have hrange : Finset.range (Fintype.card V + 1) =
      insert 0 (Finset.Icc 1 (Fintype.card V)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  have h0 : (∑ j ∈ Finset.Ico 0 (Fintype.card V + 1),
      (edgeDegreeCount G 0 j : ℝ) * g 0 j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

/-- Action of $D_x^r D_y^s$ on `mPolyFun G`: multiplies each $(i, j)$-monomial by $i^r j^s$. -/
theorem mPolyOpDx_iter_mPolyOpDy_iter_mPolyFun (r s : ℕ) (x y : ℝ) :
    (mPolyOpDx^[r] (mPolyOpDy^[s] (mPolyFun G))) x y =
      ∑ i ∈ Finset.range (Fintype.card V + 1),
        ∑ j ∈ Finset.Ico i (Fintype.card V + 1),
          (edgeDegreeCount G i j : ℝ) * (i : ℝ) ^ r * (j : ℝ) ^ s * x ^ i * y ^ j := by
  rw [mPolyFun_eq_sum_orderedDegreePairs G, mPolyOpDy_iter_finset_sum, mPolyOpDx_iter_finset_sum,
    Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, bivarMonomial_apply, smul_eq_mul]
  refine (Finset.sum_congr (g := fun p ↦ (edgeDegreeCount G p.1 p.2 : ℝ) *
      ((p.1 : ℝ) ^ r * (p.2 : ℝ) ^ s * x ^ p.1 * y ^ p.2)) rfl fun p _ ↦ by ring).trans ?_
  refine (sum_orderedDegreePairs_eq_sum_range G
    (fun i j ↦ (i : ℝ) ^ r * (j : ℝ) ^ s * x ^ i * y ^ j)).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Action of a bivariate polynomial operator $f(D_x, D_y) = \sum_{r,s} \alpha_{r,s} D_x^r D_y^s$
on a real two-variable function `F`. -/
noncomputable def bivarDiffOp (f : ℝ[X][Y]) (F : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  ∑ s ∈ f.support, ∑ r ∈ (f.coeff s).support,
    ((f.coeff s).coeff r) • (mPolyOpDx^[r] (mPolyOpDy^[s] F))

lemma bivarDiffOp_def (f : ℝ[X][Y]) (F : ℝ → ℝ → ℝ) :
    bivarDiffOp f F =
      ∑ s ∈ f.support, ∑ r ∈ (f.coeff s).support,
        ((f.coeff s).coeff r) • (mPolyOpDx^[r] (mPolyOpDy^[s] F)) := by
  with_unfolding_all rfl

private lemma evalEval_eq_sum_support (f : ℝ[X][Y]) (x y : ℝ) :
    f.evalEval x y =
      ∑ s ∈ f.support, ∑ r ∈ (f.coeff s).support,
        ((f.coeff s).coeff r) * x ^ r * y ^ s := by
  rw [Polynomial.evalEval, Polynomial.eval_eq_sum (p := f), Polynomial.sum_def,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_eq_sum,
    Polynomial.sum_def, Finset.sum_mul]

/-- Evaluating $f(D_x, D_y)(M(G; x, y))$ at $(1, 1)$ yields $\sum_{i \le j} m_{ij}(G) f(i, j)$
for every bivariate polynomial `f : ℝ[X][Y]` (without requiring symmetry of `f`). -/
theorem bivarDiffOp_mPolyFun_one_one (f : ℝ[X][Y]) :
    bivarDiffOp f (mPolyFun G) 1 1 =
      ∑ i ∈ Finset.range (Fintype.card V + 1),
        ∑ j ∈ Finset.Ico i (Fintype.card V + 1),
          (edgeDegreeCount G i j : ℝ) * f.evalEval (i : ℝ) (j : ℝ) := by
  rw [bivarDiffOp_def]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mPolyOpDx_iter_mPolyOpDy_iter_mPolyFun G, one_pow, mul_one]
  simp_rw [evalEval_eq_sum_support]
  have h1 : ∀ s ∈ f.support,
      (∑ r ∈ (f.coeff s).support,
        ((f.coeff s).coeff r) *
          ∑ i ∈ Finset.range (Fintype.card V + 1),
            ∑ j ∈ Finset.Ico i (Fintype.card V + 1),
              (edgeDegreeCount G i j : ℝ) * (i : ℝ) ^ r * (j : ℝ) ^ s) =
      ∑ i ∈ Finset.range (Fintype.card V + 1),
        ∑ j ∈ Finset.Ico i (Fintype.card V + 1),
          ∑ r ∈ (f.coeff s).support,
            (edgeDegreeCount G i j : ℝ) *
              (((f.coeff s).coeff r) * (i : ℝ) ^ r * (j : ℝ) ^ s) := by
    intro s _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm

/-- Polynomial operator formula: if `f : ℝ[X][Y]` is symmetric in `(x, y)`, then
$I(G) = f(D_x, D_y)(M(G; x, y))\big|_{x=y=1}$. -/
theorem degreeTopologicalIndex_eq_bivarDiffOp_mPolyFun (f : ℝ[X][Y])
    (hf : ∀ x y : ℝ, f.evalEval x y = f.evalEval y x) :
    G.degreeTopologicalIndex (fun x y ↦ f.evalEval x y) = bivarDiffOp f (mPolyFun G) 1 1 := by
  rw [degreeTopologicalIndex_eq_sum_edgeDegreeCount G (fun x y ↦ f.evalEval x y) hf,
    bivarDiffOp_mPolyFun_one_one G]

/-- Integer-exponent operator in the first variable: $D_x^p$ for $p \ge 0$ and $S_x^{-p}$ for
$p < 0$. -/
noncomputable def mPolyOpZPowX : ℤ → (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ)
  | Int.ofNat r => mPolyOpDx^[r]
  | Int.negSucc r => mPolyOpSx^[r + 1]

lemma mPolyOpZPowX_def (p : ℤ) :
    mPolyOpZPowX p =
      match p with
      | Int.ofNat r => mPolyOpDx^[r]
      | Int.negSucc r => mPolyOpSx^[r + 1] := by
  with_unfolding_all rfl

@[simp, grind =]
theorem mPolyOpZPowX_natCast (r : ℕ) : mPolyOpZPowX (r : ℤ) = mPolyOpDx^[r] := by
  with_unfolding_all rfl

@[simp, grind =]
theorem mPolyOpZPowX_negSucc (r : ℕ) : mPolyOpZPowX (Int.negSucc r) = mPolyOpSx^[r + 1] := by
  with_unfolding_all rfl

/-- Integer-exponent operator in the second variable: $D_y^q$ for $q \ge 0$ and $S_y^{-q}$ for
$q < 0$. -/
noncomputable def mPolyOpZPowY : ℤ → (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ)
  | Int.ofNat s => mPolyOpDy^[s]
  | Int.negSucc s => mPolyOpSy^[s + 1]

lemma mPolyOpZPowY_def (q : ℤ) :
    mPolyOpZPowY q =
      match q with
      | Int.ofNat s => mPolyOpDy^[s]
      | Int.negSucc s => mPolyOpSy^[s + 1] := by
  with_unfolding_all rfl

@[simp, grind =]
theorem mPolyOpZPowY_natCast (s : ℕ) : mPolyOpZPowY (s : ℤ) = mPolyOpDy^[s] := by
  with_unfolding_all rfl

@[simp, grind =]
theorem mPolyOpZPowY_negSucc (s : ℕ) : mPolyOpZPowY (Int.negSucc s) = mPolyOpSy^[s + 1] := by
  with_unfolding_all rfl

/-- Evaluation of a finite bivariate Laurent polynomial $\sum_{(p, q) \in \mathbb{Z}^2} \alpha_{pq}
x^p y^q$ represented by `α : (ℤ × ℤ) →₀ ℝ`. -/
noncomputable def bivarLaurentEval (α : (ℤ × ℤ) →₀ ℝ) (x y : ℝ) : ℝ :=
  ∑ pq ∈ α.support, α pq * x ^ pq.1 * y ^ pq.2

lemma bivarLaurentEval_def (α : (ℤ × ℤ) →₀ ℝ) (x y : ℝ) :
    bivarLaurentEval α x y = ∑ pq ∈ α.support, α pq * x ^ pq.1 * y ^ pq.2 := by
  with_unfolding_all rfl

/-- Finite Laurent operator $\sum_{(p, q) \in \mathbb{Z}^2} \alpha_{pq} \mathcal{O}_x^p
\mathcal{O}_y^q$ built from $D_x, D_y, S_x, S_y$. -/
noncomputable def bivarLaurentOp (α : (ℤ × ℤ) →₀ ℝ) (F : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  ∑ pq ∈ α.support, α pq • mPolyOpZPowX pq.1 (mPolyOpZPowY pq.2 F)

lemma bivarLaurentOp_def (α : (ℤ × ℤ) →₀ ℝ) (F : ℝ → ℝ → ℝ) :
    bivarLaurentOp α F =
      ∑ pq ∈ α.support, α pq • mPolyOpZPowX pq.1 (mPolyOpZPowY pq.2 F) := by
  with_unfolding_all rfl

private lemma mPolyOpZPowX_mPolyOpZPowY_mPolyFun (p q : ℤ) (x y : ℝ) :
    mPolyOpZPowX p (mPolyOpZPowY q (mPolyFun G)) x y =
      ∑ i ∈ Finset.range (Fintype.card V + 1),
        ∑ j ∈ Finset.Ico i (Fintype.card V + 1),
          (edgeDegreeCount G i j : ℝ) * (i : ℝ) ^ p * (j : ℝ) ^ q * x ^ i * y ^ j := by
  have ha : ∀ uv ∈ orderedDegreePairs (Fintype.card V), 1 ≤ uv.1 :=
    fun uv huv ↦ (mem_orderedDegreePairs.mp huv).1
  have hb : ∀ uv ∈ orderedDegreePairs (Fintype.card V), 1 ≤ uv.2 := by
    intro uv huv
    rcases mem_orderedDegreePairs.mp huv with ⟨h1, h2, _⟩
    omega
  rw [mPolyFun_eq_sum_orderedDegreePairs G]
  have hy : mPolyOpZPowY q
      (∑ uv ∈ orderedDegreePairs (Fintype.card V),
        (edgeDegreeCount G uv.1 uv.2 : ℝ) • bivarMonomial uv.1 uv.2) =
      ∑ uv ∈ orderedDegreePairs (Fintype.card V),
        ((edgeDegreeCount G uv.1 uv.2 : ℝ) * (uv.2 : ℝ) ^ q) • bivarMonomial uv.1 uv.2 := by
    cases q with
    | ofNat s =>
      rw [Int.ofNat_eq_natCast, mPolyOpZPowY_natCast]
      simpa using mPolyOpDy_iter_finset_sum s (orderedDegreePairs (Fintype.card V))
        (fun uv ↦ (edgeDegreeCount G uv.1 uv.2 : ℝ)) Prod.fst Prod.snd
    | negSucc s =>
      rw [mPolyOpZPowY_negSucc, mPolyOpSy_iter_finset_sum (s + 1) _ _ _ _ hb]
      refine Finset.sum_congr rfl fun uv _ ↦ ?_
      rw [zpow_negSucc, inv_pow]
  rw [hy]
  have hx : mPolyOpZPowX p
      (∑ uv ∈ orderedDegreePairs (Fintype.card V),
        ((edgeDegreeCount G uv.1 uv.2 : ℝ) * (uv.2 : ℝ) ^ q) • bivarMonomial uv.1 uv.2) =
      ∑ uv ∈ orderedDegreePairs (Fintype.card V),
        (((edgeDegreeCount G uv.1 uv.2 : ℝ) * (uv.2 : ℝ) ^ q) * (uv.1 : ℝ) ^ p) •
          bivarMonomial uv.1 uv.2 := by
    cases p with
    | ofNat r =>
      rw [Int.ofNat_eq_natCast, mPolyOpZPowX_natCast]
      simpa using mPolyOpDx_iter_finset_sum r (orderedDegreePairs (Fintype.card V))
        (fun uv ↦ (edgeDegreeCount G uv.1 uv.2 : ℝ) * (uv.2 : ℝ) ^ q) Prod.fst Prod.snd
    | negSucc r =>
      rw [mPolyOpZPowX_negSucc, mPolyOpSx_iter_finset_sum (r + 1) _ _ _ _ ha]
      refine Finset.sum_congr rfl fun uv _ ↦ ?_
      rw [zpow_negSucc, inv_pow]
  rw [hx, Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, bivarMonomial_apply, smul_eq_mul]
  refine (Finset.sum_congr (g := fun uv ↦ (edgeDegreeCount G uv.1 uv.2 : ℝ) *
      ((uv.1 : ℝ) ^ p * (uv.2 : ℝ) ^ q * x ^ uv.1 * y ^ uv.2)) rfl fun uv _ ↦ by ring).trans ?_
  refine (sum_orderedDegreePairs_eq_sum_range G
    (fun i j ↦ (i : ℝ) ^ p * (j : ℝ) ^ q * x ^ i * y ^ j)).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Evaluating the Laurent operator `bivarLaurentOp α` on `mPolyFun G` at $(1, 1)$ computes
$\sum_{i \le j} m_{ij}(G) f(i, j)$ for every finite Laurent polynomial `α`. -/
theorem bivarLaurentOp_mPolyFun_one_one (α : (ℤ × ℤ) →₀ ℝ) :
    bivarLaurentOp α (mPolyFun G) 1 1 =
      ∑ i ∈ Finset.range (Fintype.card V + 1),
        ∑ j ∈ Finset.Ico i (Fintype.card V + 1),
          (edgeDegreeCount G i j : ℝ) * bivarLaurentEval α (i : ℝ) (j : ℝ) := by
  rw [bivarLaurentOp_def]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mPolyOpZPowX_mPolyOpZPowY_mPolyFun G, one_pow, mul_one]
  simp_rw [bivarLaurentEval_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun pq _ ↦ by ring

/-- Laurent operator formula: for any symmetric finite Laurent polynomial
$f(x, y) = \sum_{p, q \in \mathbb{Z}} \alpha_{pq} x^p y^q$, $I(G)$ is obtained from $M(G; x, y)$
via $D_x, D_y, S_x, S_y$ evaluated at $x = y = 1$. -/
theorem degreeTopologicalIndex_eq_bivarLaurentOp_mPolyFun (α : (ℤ × ℤ) →₀ ℝ)
    (hα : ∀ x y : ℝ, bivarLaurentEval α x y = bivarLaurentEval α y x) :
    G.degreeTopologicalIndex (bivarLaurentEval α) = bivarLaurentOp α (mPolyFun G) 1 1 := by
  rw [degreeTopologicalIndex_eq_sum_edgeDegreeCount G (bivarLaurentEval α) hα,
    bivarLaurentOp_mPolyFun_one_one G]

end MainTheorems

section Table1

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Operator evaluation formula: $M_1(G) = (D_x + D_y)(M(G; x, y))\big|_{x=y=1}$ for the first
Zagreb index. -/
theorem firstZagrebIndex_eq_mPolyOp :
    G.firstZagrebIndex = mPolyOpDx (mPolyFun G) 1 1 + mPolyOpDy (mPolyFun G) 1 1 := by
  rw [G.firstZagrebIndex_eq_degreeTopologicalIndex,
    degreeTopologicalIndex_eq_sum_edgeDegreeCount G firstZagrebWeight firstZagrebWeight_comm]
  have hx := mPolyOpDx_iter_mPolyOpDy_iter_mPolyFun G 1 0 1 1
  have hy := mPolyOpDx_iter_mPolyOpDy_iter_mPolyFun G 0 1 1 1
  simp only [Function.iterate_one, Function.iterate_zero, id_eq, pow_one, pow_zero, one_pow,
    mul_one] at hx hy
  rw [hx, hy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [firstZagrebWeight_def]
  ring

/-- Operator evaluation formula: $M_2(G) = (D_x D_y)(M(G; x, y))\big|_{x=y=1}$ for the second
Zagreb index. -/
theorem secondZagrebIndex_eq_mPolyOp :
    G.secondZagrebIndex = mPolyOpDx (mPolyOpDy (mPolyFun G)) 1 1 := by
  rw [G.secondZagrebIndex_eq_degreeTopologicalIndex,
    degreeTopologicalIndex_eq_sum_edgeDegreeCount G secondZagrebWeight secondZagrebWeight_comm]
  have hxy := mPolyOpDx_iter_mPolyOpDy_iter_mPolyFun G 1 1 1 1
  simp only [Function.iterate_one, pow_one, one_pow, mul_one] at hxy
  rw [hxy]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [secondZagrebWeight_def]
  ring

/-- The second modified Zagreb index ${}^m M_2(G) = \sum_{uv \in E(G)} \frac{1}{d_u d_v}$ (every
edge has positive endpoint degrees, so $d_u d_v \ge 1 > 0$). -/
noncomputable def secondModifiedZagrebIndex : ℝ :=
  G.degreeTopologicalIndex fun x y ↦ 1 / (x * y)

lemma secondModifiedZagrebIndex_def :
    secondModifiedZagrebIndex G = G.degreeTopologicalIndex fun x y ↦ 1 / (x * y) := by
  with_unfolding_all rfl

/-- Operator evaluation formula: ${}^m M_2(G) = (S_x S_y)(M(G; x, y))\big|_{x=y=1}$. -/
theorem secondModifiedZagrebIndex_eq_mPolyOp :
    secondModifiedZagrebIndex G = mPolyOpSx (mPolyOpSy (mPolyFun G)) 1 1 := by
  rw [secondModifiedZagrebIndex_def,
    degreeTopologicalIndex_eq_sum_edgeDegreeCount G (fun x y ↦ 1 / (x * y))
      (fun x y ↦ by rw [mul_comm])]
  have hs := mPolyOpZPowX_mPolyOpZPowY_mPolyFun G (Int.negSucc 0) (Int.negSucc 0) 1 1
  rw [mPolyOpZPowX_negSucc, mPolyOpZPowY_negSucc] at hs
  simp only [zero_add, Function.iterate_one] at hs
  rw [hs]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [zpow_negSucc, one_pow, mul_one, one_div, mul_inv]
  ring

/-- The general Randić index $R_k(G) = \sum_{uv \in E(G)} (d_u d_v)^k$ for $k \in \mathbb{N}$. -/
noncomputable def generalRandicNatIndex (k : ℕ) : ℝ :=
  G.degreeTopologicalIndex fun x y ↦ (x * y) ^ k

lemma generalRandicNatIndex_def (k : ℕ) :
    generalRandicNatIndex G k = G.degreeTopologicalIndex fun x y ↦ (x * y) ^ k := by
  with_unfolding_all rfl

/-- Operator evaluation formula: $R_k(G) = (D_x^k D_y^k)(M(G; x, y))\big|_{x=y=1}$ for
$k \in \mathbb{N}$. -/
theorem generalRandicNatIndex_eq_mPolyOp (k : ℕ) :
    generalRandicNatIndex G k = (mPolyOpDx^[k] (mPolyOpDy^[k] (mPolyFun G))) 1 1 := by
  rw [generalRandicNatIndex_def,
    degreeTopologicalIndex_eq_sum_edgeDegreeCount G (fun x y ↦ (x * y) ^ k)
      (fun x y ↦ by rw [mul_comm]),
    mPolyOpDx_iter_mPolyOpDy_iter_mPolyFun G k k 1 1]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow]
  ring

/-- The negative-integer general Randić index $R_{-k}(G) = \sum_{uv \in E(G)} \frac{1}{(d_u d_v)^k}$
for $k \in \mathbb{N}$ (every edge has $d_u d_v \ge 1 > 0$). -/
noncomputable def generalRandicNegNatIndex (k : ℕ) : ℝ :=
  G.degreeTopologicalIndex fun x y ↦ 1 / (x * y) ^ k

lemma generalRandicNegNatIndex_def (k : ℕ) :
    generalRandicNegNatIndex G k = G.degreeTopologicalIndex fun x y ↦ 1 / (x * y) ^ k := by
  with_unfolding_all rfl

/-- Operator evaluation formula: $R_{-k}(G) = (S_x^k S_y^k)(M(G; x, y))\big|_{x=y=1}$ for
$k \in \mathbb{N}$. -/
theorem generalRandicNegNatIndex_eq_mPolyOp (k : ℕ) :
    generalRandicNegNatIndex G k = (mPolyOpSx^[k] (mPolyOpSy^[k] (mPolyFun G))) 1 1 := by
  rw [generalRandicNegNatIndex_def,
    degreeTopologicalIndex_eq_sum_edgeDegreeCount G (fun x y ↦ 1 / (x * y) ^ k)
      (fun x y ↦ by rw [mul_comm])]
  cases k with
  | zero =>
    simp only [pow_zero, div_one, mul_one, Function.iterate_zero, id_eq, mPolyFun_apply,
      evalEval_mPolynomial_one_one]
    exact_mod_cast sum_edgeDegreeCount_eq_card_edgeFinset G
  | succ m =>
    have hs := mPolyOpZPowX_mPolyOpZPowY_mPolyFun G (Int.negSucc m) (Int.negSucc m) 1 1
    rw [mPolyOpZPowX_negSucc, mPolyOpZPowY_negSucc] at hs
    rw [hs]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [zpow_negSucc, one_pow, mul_one, mul_pow, one_div, mul_inv]
    ring

/-- The symmetric division deg index $SDD(G) = \sum_{uv \in E(G)} \frac{d_u^2 + d_v^2}{d_u d_v}$
(every edge has $d_u d_v \ge 1 > 0$). -/
noncomputable def symmetricDivisionIndex : ℝ :=
  G.degreeTopologicalIndex fun x y ↦ (x ^ 2 + y ^ 2) / (x * y)

lemma symmetricDivisionIndex_def :
    symmetricDivisionIndex G =
      G.degreeTopologicalIndex fun x y ↦ (x ^ 2 + y ^ 2) / (x * y) := by
  with_unfolding_all rfl

/-- Operator evaluation formula: $SDD(G) = (D_x S_y + D_y S_x)(M(G; x, y))\big|_{x=y=1}$. -/
theorem symmetricDivisionIndex_eq_mPolyOp :
    symmetricDivisionIndex G =
      mPolyOpDx (mPolyOpSy (mPolyFun G)) 1 1 + mPolyOpDy (mPolyOpSx (mPolyFun G)) 1 1 := by
  rw [symmetricDivisionIndex_def,
    degreeTopologicalIndex_eq_sum_edgeDegreeCount G
      (fun x y ↦ (x ^ 2 + y ^ 2) / (x * y)) (fun x y ↦ by rw [add_comm, mul_comm])]
  have h1 := mPolyOpZPowX_mPolyOpZPowY_mPolyFun G ((1 : ℕ) : ℤ) (Int.negSucc 0) 1 1
  rw [mPolyOpZPowX_natCast, mPolyOpZPowY_negSucc] at h1
  simp only [zero_add, Function.iterate_one] at h1
  have ha : ∀ uv ∈ orderedDegreePairs (Fintype.card V), 1 ≤ uv.1 :=
    fun uv huv ↦ (mem_orderedDegreePairs.mp huv).1
  have h2 : mPolyOpDy (mPolyOpSx (mPolyFun G)) 1 1 =
      ∑ i ∈ Finset.range (Fintype.card V + 1),
        ∑ j ∈ Finset.Ico i (Fintype.card V + 1),
          (edgeDegreeCount G i j : ℝ) * (i : ℝ) ^ (-1 : ℤ) * (j : ℝ) ^ (1 : ℤ) *
            1 ^ i * 1 ^ j := by
    have hsx := mPolyOpSx_iter_finset_sum 1 (orderedDegreePairs (Fintype.card V))
      (fun uv ↦ (edgeDegreeCount G uv.1 uv.2 : ℝ)) Prod.fst Prod.snd ha
    have hdy := mPolyOpDy_iter_finset_sum 1 (orderedDegreePairs (Fintype.card V))
      (fun uv ↦ (edgeDegreeCount G uv.1 uv.2 : ℝ) * (uv.1 : ℝ)⁻¹ ^ 1) Prod.fst Prod.snd
    simp only [Function.iterate_one] at hsx hdy
    rw [mPolyFun_eq_sum_orderedDegreePairs G, hsx, hdy, Finset.sum_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, bivarMonomial_apply, smul_eq_mul, pow_one, zpow_neg_one, zpow_one,
      one_pow, mul_one]
    refine (Finset.sum_congr (g := fun uv ↦ (edgeDegreeCount G uv.1 uv.2 : ℝ) *
        ((uv.1 : ℝ)⁻¹ * (uv.2 : ℝ))) rfl fun uv _ ↦ by ring).trans ?_
    refine (sum_orderedDegreePairs_eq_sum_range G (fun i j ↦ (i : ℝ)⁻¹ * (j : ℝ))).trans ?_
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · have hij : i ≤ j := (Finset.mem_Ico.mp hj).1
    have hiR : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi0
    have hjR : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [zero_add, zpow_natCast, zpow_negSucc, zpow_one, zpow_neg_one, pow_one,
      one_pow, mul_one]
    field_simp [hiR, hjR]

end Table1

end PaperLib.SimpleGraph
