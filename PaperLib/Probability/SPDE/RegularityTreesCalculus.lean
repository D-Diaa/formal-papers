/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Data.Pi.Interval

import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.ContDiff.Convolution

/-!
# Multivariable Divided-Power Calculus and Smooth Kernel Convolutions

Multi-index factorials, binomial coefficients, centered monomials, iterated coordinate partial
derivatives, and smooth compactly supported Lebesgue kernel convolutions on $\mathbb{R}^{d+1}$
(`Fin (d + 1) → ℝ`), together with smooth compactly supported kernels annihilating all centered
monomials up to a prescribed total degree.

## Main declarations

- **Multi-index combinatorics & centered monomials**: `PaperLib.ProbabilityTheory.multiFactorial`,
  `PaperLib.ProbabilityTheory.multiChoose`, `PaperLib.ProbabilityTheory.centeredMonomial`,
  `PaperLib.ProbabilityTheory.multiChoose_eq_div_multiFactorial`,
  `PaperLib.ProbabilityTheory.sum_centeredMonomial_div_multiFactorial`,
  `PaperLib.ProbabilityTheory.sum_add_eq_centeredMonomial`,
  `PaperLib.ProbabilityTheory.contDiff_centeredMonomial`.
- **Iterated coordinate partial derivatives**: `PaperLib.ProbabilityTheory.coordDeriv`,
  `PaperLib.ProbabilityTheory.multiDeriv`, `PaperLib.ProbabilityTheory.contDiff_coordDeriv`,
  `PaperLib.ProbabilityTheory.contDiff_multiDeriv`, `PaperLib.ProbabilityTheory.coordDeriv_comm`,
  `PaperLib.ProbabilityTheory.multiDeriv_add`, `PaperLib.ProbabilityTheory.multiDeriv_mul`,
  `PaperLib.ProbabilityTheory.multiDeriv_centeredMonomial`,
  `PaperLib.ProbabilityTheory.multiDeriv_centeredMonomial_div`.
- **Smooth kernel convolutions & polynomial-annihilating kernels**:
  `PaperLib.ProbabilityTheory.kernelConv`, `PaperLib.ProbabilityTheory.contDiff_kernelConv`,
  `PaperLib.ProbabilityTheory.multiDeriv_kernelConv`,
  `PaperLib.ProbabilityTheory.multiDeriv_kernelConv_multiDeriv`,
  `PaperLib.ProbabilityTheory.kernelConv_multiDeriv_right`,
  `PaperLib.ProbabilityTheory.kernelConv_multiDeriv_const_eq_zero`,
  `PaperLib.ProbabilityTheory.AnnihilatesMonomialsUpTo`,
  `PaperLib.ProbabilityTheory.exists_smooth_compactSupport_kernel_annihilating`.
-/

public section

open Finset MeasureTheory ContinuousLinearMap
open scoped Convolution ContDiff

namespace PaperLib.ProbabilityTheory

/-! ### Multi-index factorials, binomials, and centered monomials -/

/-- Multi-index factorial $\prod_i (n_i)!$ on $\mathbb{N}^{d+1}$. -/
def multiFactorial {d : ℕ} (n : Fin (d + 1) → ℕ) : ℕ := ∏ i, (n i).factorial

theorem multiFactorial_def {d : ℕ} (n : Fin (d + 1) → ℕ) :
    multiFactorial n = ∏ i, (n i).factorial := by rfl

@[simp, grind =] theorem multiFactorial_zero {d : ℕ} :
    multiFactorial (0 : Fin (d + 1) → ℕ) = 1 := by simp [multiFactorial]

/-- Every multi-index factorial is strictly positive. -/
theorem multiFactorial_pos {d : ℕ} (n : Fin (d + 1) → ℕ) : 0 < multiFactorial n :=
  Finset.prod_pos fun i _ ↦ Nat.factorial_pos (n i)

/-- No multi-index factorial vanishes. -/
theorem multiFactorial_ne_zero {d : ℕ} (n : Fin (d + 1) → ℕ) : multiFactorial n ≠ 0 :=
  (multiFactorial_pos n).ne'

/-- Every multi-index factorial cast to $\mathbb{R}$ is strictly positive. -/
theorem multiFactorial_cast_pos {d : ℕ} (n : Fin (d + 1) → ℕ) :
    (0 : ℝ) < (multiFactorial n : ℝ) := Nat.cast_pos.mpr (multiFactorial_pos n)

/-- No multi-index factorial cast to $\mathbb{R}$ vanishes. -/
theorem multiFactorial_cast_ne_zero {d : ℕ} (n : Fin (d + 1) → ℕ) :
    (multiFactorial n : ℝ) ≠ 0 := (multiFactorial_cast_pos n).ne'

@[simp] theorem multiFactorial_single_one {d : ℕ} (j : Fin (d + 1)) :
    multiFactorial (Pi.single j 1) = 1 := by
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rcases eq_or_ne i j with rfl | h <;> simp [*]

/-- Multi-index binomial coefficient $\prod_i \binom{n_i}{k_i}$ on $\mathbb{N}^{d+1}$. -/
def multiChoose {d : ℕ} (n k : Fin (d + 1) → ℕ) : ℕ := ∏ i, (n i).choose (k i)

theorem multiChoose_def {d : ℕ} (n k : Fin (d + 1) → ℕ) :
    multiChoose n k = ∏ i, (n i).choose (k i) := by rfl

@[simp, grind =] theorem multiChoose_zero_right {d : ℕ} (n : Fin (d + 1) → ℕ) :
    multiChoose n 0 = 1 := by simp [multiChoose]

@[simp, grind =] theorem multiChoose_self {d : ℕ} (n : Fin (d + 1) → ℕ) :
    multiChoose n n = 1 := by simp [multiChoose]

private lemma multiChoose_mul_multiFactorial {d : ℕ} {n k : Fin (d + 1) → ℕ} (h : k ≤ n) :
    multiChoose n k * multiFactorial k * multiFactorial (n - k) = multiFactorial n := by
  rw [multiChoose_def, multiFactorial_def, multiFactorial_def, multiFactorial_def,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Pi.sub_apply, Nat.choose_mul_factorial_mul_factorial (h i)]

/-- Factorial quotient formula for multi-index binomial coefficients when $k \le n$. -/
theorem multiChoose_eq_div_multiFactorial {d : ℕ} {n k : Fin (d + 1) → ℕ} (h : k ≤ n) :
    (multiChoose n k : ℝ) =
      (multiFactorial n : ℝ) / ((multiFactorial k : ℝ) * (multiFactorial (n - k) : ℝ)) := by
  have hmul :
      (multiChoose n k : ℝ) * ((multiFactorial k : ℝ) * (multiFactorial (n - k) : ℝ)) =
        (multiFactorial n : ℝ) := by
    exact_mod_cast (mul_assoc _ _ _).symm.trans (multiChoose_mul_multiFactorial h)
  exact (eq_div_iff (mul_ne_zero (multiFactorial_cast_ne_zero k)
    (multiFactorial_cast_ne_zero (n - k)))).mpr hmul

private lemma multiChoose_eq_zero_of_not_le {d : ℕ} {n k : Fin (d + 1) → ℕ} (h : ¬ k ≤ n) :
    multiChoose n k = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, n i < k i := by by_contra! hle; exact h hle
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)

private lemma multiChoose_add_single_one {d : ℕ} (n k : Fin (d + 1) → ℕ) (i : Fin (d + 1)) :
    multiChoose (n + Pi.single i 1) k =
      multiChoose n k + if k i = 0 then 0 else multiChoose n (k - Pi.single i 1) := by
  classical
  rw [multiChoose_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest :
      ∏ j ∈ Finset.univ.erase i, ((n + Pi.single i 1 : Fin (d + 1) → ℕ) j).choose (k j) =
        ∏ j ∈ Finset.univ.erase i, (n j).choose (k j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest]
  cases hki : k i with
  | zero => simp [hki, multiChoose_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  | succ m =>
    have hni : (n + Pi.single i 1 : Fin (d + 1) → ℕ) i = n i + 1 := by simp
    have hsub : (k - Pi.single i 1 : Fin (d + 1) → ℕ) i = m := by simp [hki]
    have hsub_erase :
        ∏ j ∈ Finset.univ.erase i, (n j).choose ((k - Pi.single i 1 : Fin (d + 1) → ℕ) j) =
          ∏ j ∈ Finset.univ.erase i, (n j).choose (k j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hni, Nat.choose_succ_succ, add_mul, add_comm]
    simp only [Nat.succ_ne_zero, ↓reduceIte]; congr 1
    · rw [multiChoose_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hki]
    · rw [multiChoose_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        hsub, hsub_erase]

/-- Centered monomial $\prod_i (y_i - x_i)^{k_i}$ on $\mathbb{R}^{d+1}$ around basepoint $x$. -/
def centeredMonomial {d : ℕ} (k : Fin (d + 1) → ℕ) (x y : Fin (d + 1) → ℝ) : ℝ :=
  ∏ i, (y i - x i) ^ k i

theorem centeredMonomial_def {d : ℕ} (k : Fin (d + 1) → ℕ) (x y : Fin (d + 1) → ℝ) :
    centeredMonomial k x y = ∏ i, (y i - x i) ^ k i := by rfl

@[simp, grind =] theorem centeredMonomial_zero {d : ℕ} (x y : Fin (d + 1) → ℝ) :
    centeredMonomial 0 x y = 1 := by simp [centeredMonomial]

/-- Product of centered monomials with the same basepoint adds multi-indices. -/
theorem centeredMonomial_add {d : ℕ} (k m : Fin (d + 1) → ℕ) (x y : Fin (d + 1) → ℝ) :
    centeredMonomial (k + m) x y = centeredMonomial k x y * centeredMonomial m x y := by
  simp only [centeredMonomial_def, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

@[simp] theorem centeredMonomial_single_one {d : ℕ} (j : Fin (d + 1)) (x y : Fin (d + 1) → ℝ) :
    centeredMonomial (Pi.single j 1) x y = y j - x j := by
  rw [centeredMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have h1 : (y j - x j) ^ (Pi.single j 1 : Fin (d + 1) → ℕ) j = y j - x j := by simp
  have h2 : ∏ i ∈ Finset.univ.erase j, (y i - x i) ^ (Pi.single j 1 : Fin (d + 1) → ℕ) i = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h1, h2, mul_one]

/-- Evaluating a centered monomial at its own basepoint yields $1$ at multi-index $0$ and $0$
otherwise. -/
theorem centeredMonomial_self {d : ℕ} (k : Fin (d + 1) → ℕ) (x : Fin (d + 1) → ℝ) :
    centeredMonomial k x x = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp
  · obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by by_contra! hall; exact hk (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])

private lemma finset_Iic_pi_eq_fintype_piFinset {d : ℕ} (k : Fin (d + 1) → ℕ) :
    Finset.Iic k = Fintype.piFinset fun i ↦ Finset.range (k i + 1) := by
  ext l; simp [Fintype.mem_piFinset, Pi.le_def]

/-- Divided-power recentering binomial identity (Chen's relation for polynomial models):
re-expanding $(y - x)^k / k!$ around an intermediate point $z$ via $(y - z) + (z - x)$. -/
theorem sum_centeredMonomial_div_multiFactorial {d : ℕ} (k : Fin (d + 1) → ℕ)
    (x z y : Fin (d + 1) → ℝ) :
    ∑ l ∈ Finset.Iic k, (centeredMonomial l z y / (multiFactorial l : ℝ)) *
        (centeredMonomial (k - l) x z / (multiFactorial (k - l) : ℝ)) =
      centeredMonomial k x y / (multiFactorial k : ℝ) := by
  have h1d (i : Fin (d + 1)) :
      ∑ m ∈ Finset.range (k i + 1), ((y i - z i) ^ m / (Nat.factorial m : ℝ)) *
          ((z i - x i) ^ (k i - m) / (Nat.factorial (k i - m) : ℝ)) =
        (y i - x i) ^ k i / (Nat.factorial (k i) : ℝ) := by
    rw [show y i - x i = (y i - z i) + (z i - x i) by ring, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hfac : ((k i).choose m : ℝ) * ((Nat.factorial m : ℝ) * (Nat.factorial (k i - m) : ℝ)) =
        (Nat.factorial (k i) : ℝ) := by
      exact_mod_cast (mul_assoc _ _ _).symm.trans
        (Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k i - m))))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k i))), ← hfac]; ring
  calc
    ∑ l ∈ Finset.Iic k, (centeredMonomial l z y / (multiFactorial l : ℝ)) *
        (centeredMonomial (k - l) x z / (multiFactorial (k - l) : ℝ))
      = ∑ l ∈ Fintype.piFinset (fun i ↦ Finset.range (k i + 1)), ∏ i : Fin (d + 1),
          ((y i - z i) ^ l i / (Nat.factorial (l i) : ℝ)) *
            ((z i - x i) ^ (k i - l i) / (Nat.factorial (k i - l i) : ℝ)) := by
        rw [finset_Iic_pi_eq_fintype_piFinset]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [centeredMonomial_def, multiFactorial_def, Nat.cast_prod, Pi.sub_apply,
          ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    _ = ∏ i : Fin (d + 1), ∑ m ∈ Finset.range (k i + 1),
          ((y i - z i) ^ m / (Nat.factorial m : ℝ)) *
            ((z i - x i) ^ (k i - m) / (Nat.factorial (k i - m) : ℝ)) :=
        (Finset.prod_univ_sum (fun i ↦ Finset.range (k i + 1)) fun i m ↦
          ((y i - z i) ^ m / (Nat.factorial m : ℝ)) *
            ((z i - x i) ^ (k i - m) / (Nat.factorial (k i - m) : ℝ))).symm
    _ = ∏ i : Fin (d + 1), (y i - x i) ^ k i / (Nat.factorial (k i) : ℝ) :=
        Finset.prod_congr rfl fun i _ ↦ h1d i
    _ = centeredMonomial k x y / (multiFactorial k : ℝ) := by
        simp [centeredMonomial_def, multiFactorial_def, Finset.prod_div_distrib]

/-- Multi-index binomial expansion of a centered monomial $(y - x)^k$ around an intermediate point
$z$. -/
theorem sum_add_eq_centeredMonomial {d : ℕ} (k : Fin (d + 1) → ℕ) (x z y : Fin (d + 1) → ℝ) :
    ∑ l ∈ Finset.Iic k,
        (multiChoose k l : ℝ) * centeredMonomial l z y * centeredMonomial (k - l) x z =
      centeredMonomial k x y := by
  calc
    ∑ l ∈ Finset.Iic k,
        (multiChoose k l : ℝ) * centeredMonomial l z y * centeredMonomial (k - l) x z
      = (multiFactorial k : ℝ) * ∑ l ∈ Finset.Iic k,
          (centeredMonomial l z y / (multiFactorial l : ℝ)) *
            (centeredMonomial (k - l) x z / (multiFactorial (k - l) : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [multiChoose_eq_div_multiFactorial (Finset.mem_Iic.mp hl)]; ring
    _ = (multiFactorial k : ℝ) * (centeredMonomial k x y / (multiFactorial k : ℝ)) := by
        rw [sum_centeredMonomial_div_multiFactorial]
    _ = centeredMonomial k x y := mul_div_cancel₀ _ (multiFactorial_cast_ne_zero k)

private lemma contDiff_coord_pow {d : ℕ} (i : Fin (d + 1)) (m : ℕ) (x : Fin (d + 1) → ℝ) :
    ContDiff ℝ ∞ (fun z : Fin (d + 1) → ℝ ↦ (z i - x i) ^ m) :=
  ((contDiff_apply ℝ (fun _ : Fin (d + 1) ↦ ℝ) i).sub contDiff_const).pow m

/-- Every centered monomial $y \mapsto (y - x)^k$ is $C^\infty$ smooth on $\mathbb{R}^{d+1}$. -/
theorem contDiff_centeredMonomial {d : ℕ} (k : Fin (d + 1) → ℕ) (x : Fin (d + 1) → ℝ) :
    ContDiff ℝ ∞ (centeredMonomial k x) := by
  rw [show centeredMonomial k x = fun y ↦ ∏ i ∈ Finset.univ, (y i - x i) ^ k i from rfl]
  exact contDiff_prod fun i _ ↦ contDiff_coord_pow i (k i) x

/-! ### Coordinate and multi-index partial derivatives -/

/-- First-order coordinate partial derivative $\partial_{y_i} f(y)$ along the $i$-th standard
basis vector on $\mathbb{R}^{d+1}$. -/
noncomputable def coordDeriv {d : ℕ} (i : Fin (d + 1)) (f : (Fin (d + 1) → ℝ) → ℝ)
    (y : Fin (d + 1) → ℝ) : ℝ :=
  fderiv ℝ f y (Pi.single i 1)

theorem coordDeriv_def {d : ℕ} (i : Fin (d + 1)) (f : (Fin (d + 1) → ℝ) → ℝ)
    (y : Fin (d + 1) → ℝ) :
    coordDeriv i f y = fderiv ℝ f y (Pi.single i 1) := by rfl

/-- Iterated partial derivative $\partial^n f$ on $\mathbb{R}^{d+1}$ for a multi-index
$n : \mathrm{Fin}(d+1) \to \mathbb{N}$, obtained by folding $(\partial_i)^{n_i}$ across
coordinates. -/
noncomputable def multiDeriv {d : ℕ} (n : Fin (d + 1) → ℕ) (f : (Fin (d + 1) → ℝ) → ℝ) :
    (Fin (d + 1) → ℝ) → ℝ :=
  (List.finRange (d + 1)).foldr (fun i g ↦ (coordDeriv i)^[n i] g) f

theorem multiDeriv_def {d : ℕ} (n : Fin (d + 1) → ℕ) (f : (Fin (d + 1) → ℝ) → ℝ) :
    multiDeriv n f = (List.finRange (d + 1)).foldr (fun i g ↦ (coordDeriv i)^[n i] g) f := by
  rfl

private lemma foldr_coordDeriv_zero {d : ℕ} (l : List (Fin (d + 1)))
    (f : (Fin (d + 1) → ℝ) → ℝ) :
    l.foldr (fun i g ↦ (coordDeriv i)^[(0 : Fin (d + 1) → ℕ) i] g) f = f := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [List.foldr_cons, ih]; rfl

@[simp, grind =] theorem multiDeriv_zero {d : ℕ} (f : (Fin (d + 1) → ℝ) → ℝ) :
    multiDeriv 0 f = f := foldr_coordDeriv_zero (List.finRange (d + 1)) f

private lemma foldr_coordDeriv_single_notMem {d : ℕ} (i : Fin (d + 1)) (m : ℕ)
    (l : List (Fin (d + 1))) (hl : i ∉ l) (f : (Fin (d + 1) → ℝ) → ℝ) :
    l.foldr (fun j g ↦ (coordDeriv j)^[(Pi.single i m : Fin (d + 1) → ℕ) j] g) f = f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.foldr_cons, ih (fun h ↦ hl (by simp [h])),
      Pi.single_eq_of_ne (fun h ↦ hl (by simp [h])), Function.iterate_zero_apply]

private lemma foldr_coordDeriv_single_mem {d : ℕ} (i : Fin (d + 1)) (m : ℕ)
    (l : List (Fin (d + 1))) (hnd : l.Nodup) (hl : i ∈ l) (f : (Fin (d + 1) → ℝ) → ℝ) :
    l.foldr (fun j g ↦ (coordDeriv j)^[(Pi.single i m : Fin (d + 1) → ℕ) j] g) f =
      (coordDeriv i)^[m] f := by
  induction l with
  | nil => cases hl
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hl with rfl | hmem
    · rw [List.foldr_cons, foldr_coordDeriv_single_notMem i m t hnd.1 f, Pi.single_eq_same]
    · have ha : a ≠ i := fun h ↦ hnd.1 (h ▸ hmem)
      rw [List.foldr_cons, ih hnd.2 hmem, Pi.single_eq_of_ne ha, Function.iterate_zero_apply]

/-- Differentiating along the unit multi-index $e_i$ recovers `coordDeriv i`. -/
@[simp] theorem multiDeriv_single_one {d : ℕ} (i : Fin (d + 1)) (f : (Fin (d + 1) → ℝ) → ℝ) :
    multiDeriv (Pi.single i 1) f = coordDeriv i f :=
  foldr_coordDeriv_single_mem i 1 (List.finRange (d + 1))
    (List.nodup_finRange (d + 1)) (List.mem_finRange i) f

/-- Coordinate partial differentiation preserves $C^\infty$ smoothness. -/
theorem contDiff_coordDeriv {d : ℕ} (i : Fin (d + 1)) {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (coordDeriv i f) :=
  (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp (hf.fderiv_right (by simp))

private lemma contDiff_iterate_coordDeriv {d : ℕ} (i : Fin (d + 1)) (k : ℕ)
    {f : (Fin (d + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ ((coordDeriv i)^[k] f) := by
  induction k generalizing f with
  | zero => exact hf
  | succ _ ih => rw [Function.iterate_succ_apply]; exact ih (contDiff_coordDeriv i hf)

private lemma contDiff_foldr_coordDeriv {d : ℕ} (n : Fin (d + 1) → ℕ)
    (l : List (Fin (d + 1))) {f : (Fin (d + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (l.foldr (fun i g ↦ (coordDeriv i)^[n i] g) f) := by
  induction l with
  | nil => exact hf
  | cons a _ ih => rw [List.foldr_cons]; exact contDiff_iterate_coordDeriv a (n a) ih

/-- Multi-index partial differentiation preserves $C^\infty$ smoothness. -/
theorem contDiff_multiDeriv {d : ℕ} (n : Fin (d + 1) → ℕ) {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (multiDeriv n f) :=
  contDiff_foldr_coordDeriv n (List.finRange (d + 1)) hf

private lemma coordDeriv_coordDeriv_eq_fderiv_fderiv {d : ℕ} {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i j : Fin (d + 1)) (y : Fin (d + 1) → ℝ) :
    coordDeriv i (coordDeriv j f) y =
      fderiv ℝ (fderiv ℝ f) y (Pi.single i 1) (Pi.single j 1) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    ((hf.of_le (by simp) : ContDiff ℝ 2 f).contDiffAt.fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hclm := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ)) y)
  rw [coordDeriv_def, show coordDeriv j f = fun z ↦ fderiv ℝ f z (Pi.single j 1) from rfl,
    hclm.fderiv]; simp

/-- Schwarz symmetry of coordinate partial derivatives on $C^\infty$ functions. -/
theorem coordDeriv_comm {d : ℕ} (i j : Fin (d + 1)) {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    coordDeriv i (coordDeriv j f) = coordDeriv j (coordDeriv i f) := by
  ext y
  rw [coordDeriv_coordDeriv_eq_fderiv_fderiv hf i j y,
    coordDeriv_coordDeriv_eq_fderiv_fderiv hf j i y]
  exact ((hf.of_le (by simp) : ContDiff ℝ 2 f).contDiffAt).isSymmSndFDerivAt
    (by simp) (Pi.single i 1) (Pi.single j 1)

private lemma iterate_coordDeriv_comm_single {d : ℕ} (i j : Fin (d + 1)) (k : ℕ)
    {f : (Fin (d + 1) → ℝ) → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    (coordDeriv i)^[k] (coordDeriv j f) = coordDeriv j ((coordDeriv i)^[k] f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih hf,
      coordDeriv_comm i j (contDiff_iterate_coordDeriv i k hf)]

private lemma iterate_coordDeriv_comm {d : ℕ} (i j : Fin (d + 1)) (k m : ℕ)
    {f : (Fin (d + 1) → ℝ) → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    (coordDeriv i)^[k] ((coordDeriv j)^[m] f) = (coordDeriv j)^[m] ((coordDeriv i)^[k] f) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', iterate_coordDeriv_comm_single i j k
      (contDiff_iterate_coordDeriv j m hf), ih hf, Function.iterate_succ_apply']

private lemma foldr_coordDeriv_comm_iterate {d : ℕ} (n : Fin (d + 1) → ℕ)
    (i : Fin (d + 1)) (k : ℕ) (l : List (Fin (d + 1)))
    {f : (Fin (d + 1) → ℝ) → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    l.foldr (fun j g ↦ (coordDeriv j)^[n j] g) ((coordDeriv i)^[k] f) =
      (coordDeriv i)^[k] (l.foldr (fun j g ↦ (coordDeriv j)^[n j] g) f) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.foldr_cons, List.foldr_cons, ih,
      iterate_coordDeriv_comm a i (n a) k (contDiff_foldr_coordDeriv n t hf)]

private lemma foldr_coordDeriv_add {d : ℕ} (m n : Fin (d + 1) → ℕ)
    (l : List (Fin (d + 1))) {f : (Fin (d + 1) → ℝ) → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    l.foldr (fun i g ↦ (coordDeriv i)^[(m + n) i] g) f =
      l.foldr (fun i g ↦ (coordDeriv i)^[m i] g)
        (l.foldr (fun i g ↦ (coordDeriv i)^[n i] g) f) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, Pi.add_apply,
      Function.iterate_add_apply, ih,
      foldr_coordDeriv_comm_iterate m a (n a) t (contDiff_foldr_coordDeriv n t hf)]

/-- Semigroup law for multi-index partial derivatives on $C^\infty$ functions:
$\partial^{m + n} f = \partial^m (\partial^n f)$. -/
theorem multiDeriv_add {d : ℕ} (m n : Fin (d + 1) → ℕ) {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    multiDeriv (m + n) f = multiDeriv m (multiDeriv n f) :=
  foldr_coordDeriv_add m n (List.finRange (d + 1)) hf

private lemma single_one_le_of_pos {d : ℕ} {m : Fin (d + 1) → ℕ} {i : Fin (d + 1)}
    (hi : 0 < m i) : Pi.single i 1 ≤ m := fun j ↦ by
  rcases eq_or_ne j i with rfl | hj
  · simp; omega
  · simp [Pi.single_eq_of_ne hj]

private lemma multiDeriv_induction {d : ℕ} {P : (Fin (d + 1) → ℕ) → Prop}
    (h0 : P 0) (hstep : ∀ n i, P n → P (n + Pi.single i 1)) (n : Fin (d + 1) → ℕ) : P n := by
  suffices ∀ N, ∀ m : Fin (d + 1) → ℕ, (∑ j, m j) = N → P m from this (∑ j, n j) n rfl
  intro N; induction N with
  | zero =>
    intro m hm; rwa [show m = 0 from funext fun j ↦ Finset.sum_eq_zero_iff.mp hm j (mem_univ j)]
  | succ N ih =>
    intro m hm
    obtain ⟨i, hi⟩ : ∃ i, 0 < m i := by
      by_contra! hall
      have hzero : ∑ j, m j = 0 := Finset.sum_eq_zero fun j _ ↦ Nat.le_zero.mp (hall j)
      omega
    let m' : Fin (d + 1) → ℕ := m - Pi.single i 1
    have hm_eq : m = m' + Pi.single i 1 := (tsub_add_cancel_of_le (single_one_le_of_pos hi)).symm
    have h1 : ∑ j, m j = ∑ j, m' j + ∑ j, (Pi.single i 1 : Fin (d + 1) → ℕ) j := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ congrFun hm_eq j
    have h2 : ∑ j, (Pi.single i 1 : Fin (d + 1) → ℕ) j = 1 := by simp
    rw [hm_eq]; exact hstep m' i (ih m' (by omega))

private lemma coordDeriv_const {d : ℕ} (i : Fin (d + 1)) (c : ℝ) :
    coordDeriv i (fun _ ↦ c) = 0 := by ext; simp [coordDeriv_def]

@[simp] private lemma coordDeriv_zero_fn {d : ℕ} (i : Fin (d + 1)) :
    coordDeriv i (0 : (Fin (d + 1) → ℝ) → ℝ) = 0 := by ext; simp [coordDeriv_def]

private lemma foldr_coordDeriv_zero_fn {d : ℕ} (n : Fin (d + 1) → ℕ)
    (l : List (Fin (d + 1))) :
    l.foldr (fun i g ↦ (coordDeriv i)^[n i] g) (0 : (Fin (d + 1) → ℝ) → ℝ) = 0 := by
  induction l with
  | nil => rfl
  | cons a _ ih =>
    rw [List.foldr_cons, ih]
    induction n a with
    | zero => rfl
    | succ _ ihk => rw [Function.iterate_succ_apply', ihk, coordDeriv_zero_fn]

/-- Multi-index partial derivative of the zero function is zero. -/
@[simp, grind =] theorem multiDeriv_zero_fn {d : ℕ} (n : Fin (d + 1) → ℕ) :
    multiDeriv n (0 : (Fin (d + 1) → ℝ) → ℝ) = 0 :=
  foldr_coordDeriv_zero_fn n (List.finRange (d + 1))

/-- Any non-zero multi-index partial derivative of a constant function vanishes. -/
theorem multiDeriv_const_of_ne_zero {d : ℕ} {n : Fin (d + 1) → ℕ} (hn : n ≠ 0) (c : ℝ) :
    multiDeriv n (fun _ ↦ c) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < n i := by
    by_contra! hall; exact hn (funext fun i ↦ Nat.le_zero.mp (hall i))
  rw [(tsub_add_cancel_of_le (single_one_le_of_pos hi)).symm,
    multiDeriv_add _ _ contDiff_const, multiDeriv_single_one, coordDeriv_const, multiDeriv_zero_fn]

private lemma coordDeriv_add_fn {d : ℕ} (i : Fin (d + 1)) {f g : (Fin (d + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    coordDeriv i (fun y ↦ f y + g y) = fun y ↦ coordDeriv i f y + coordDeriv i g y := by
  ext y; rw [coordDeriv_def, show (fun z ↦ f z + g z) = f + g from rfl,
    fderiv_add (hf.differentiable (by simp)).differentiableAt
      (hg.differentiable (by simp)).differentiableAt]; rfl

private lemma coordDeriv_smul_fn {d : ℕ} (i : Fin (d + 1)) (c : ℝ)
    {f : (Fin (d + 1) → ℝ) → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    coordDeriv i (fun y ↦ c * f y) = fun y ↦ c * coordDeriv i f y := by
  ext y; rw [coordDeriv_def, fderiv_const_mul (hf.differentiable (by simp)).differentiableAt]; rfl

/-- Additivity of `multiDeriv` on $C^\infty$ functions. -/
theorem multiDeriv_add_fn {d : ℕ} (n : Fin (d + 1) → ℕ) {f g : (Fin (d + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    multiDeriv n (fun y ↦ f y + g y) = fun y ↦ multiDeriv n f y + multiDeriv n g y := by
  refine multiDeriv_induction
    (P := fun k ↦ multiDeriv k (fun y ↦ f y + g y) = fun y ↦ multiDeriv k f y + multiDeriv k g y)
    (by rw [multiDeriv_zero, multiDeriv_zero, multiDeriv_zero]) (fun m i ih ↦ ?_) n
  rw [add_comm m, multiDeriv_add _ _ (hf.add hg), multiDeriv_add _ _ hf, multiDeriv_add _ _ hg,
    ih, multiDeriv_single_one, multiDeriv_single_one, multiDeriv_single_one,
    coordDeriv_add_fn i (contDiff_multiDeriv m hf) (contDiff_multiDeriv m hg)]

/-- Scalar linearity of `multiDeriv` on $C^\infty$ functions. -/
theorem multiDeriv_smul_fn {d : ℕ} (n : Fin (d + 1) → ℕ) (c : ℝ)
    {f : (Fin (d + 1) → ℝ) → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    multiDeriv n (fun y ↦ c * f y) = fun y ↦ c * multiDeriv n f y := by
  refine multiDeriv_induction
    (P := fun k ↦ multiDeriv k (fun y ↦ c * f y) = fun y ↦ c * multiDeriv k f y)
    (by rw [multiDeriv_zero, multiDeriv_zero]) (fun m i ih ↦ ?_) n
  rw [add_comm m, multiDeriv_add _ _ (contDiff_const.mul hf), multiDeriv_add _ _ hf, ih,
    multiDeriv_single_one, multiDeriv_single_one, coordDeriv_smul_fn i c (contDiff_multiDeriv m hf)]

/-- Negation commutes with `multiDeriv` on $C^\infty$ functions. -/
theorem multiDeriv_neg_fn {d : ℕ} (n : Fin (d + 1) → ℕ) {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) : multiDeriv n (fun y ↦ -f y) = fun y ↦ -multiDeriv n f y := by
  simpa using multiDeriv_smul_fn n (-1) hf

/-- Subtraction linearity of `multiDeriv` on $C^\infty$ functions. -/
theorem multiDeriv_sub_fn {d : ℕ} (n : Fin (d + 1) → ℕ) {f g : (Fin (d + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    multiDeriv n (fun y ↦ f y - g y) = fun y ↦ multiDeriv n f y - multiDeriv n g y := by
  simp only [sub_eq_add_neg]; rw [multiDeriv_add_fn n hf hg.neg, multiDeriv_neg_fn n hg]

/-- Finite-sum linearity of `multiDeriv` on $C^\infty$ families. -/
theorem multiDeriv_sum_fn {d : ℕ} {ι : Type*} (n : Fin (d + 1) → ℕ) (s : Finset ι)
    {f : ι → (Fin (d + 1) → ℝ) → ℝ} (hf : ∀ a ∈ s, ContDiff ℝ (↑(⊤ : ℕ∞)) (f a)) :
    multiDeriv n (fun y ↦ ∑ a ∈ s, f a y) = fun y ↦ ∑ a ∈ s, multiDeriv n (f a) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact multiDeriv_zero_fn (d := d) n
  | insert a t hat ih =>
    simp only [Finset.sum_insert hat]; rw [multiDeriv_add_fn n (hf a (mem_insert_self a t))
      (ContDiff.sum fun b hb ↦ hf b (mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (mem_insert_of_mem hb)]

private lemma coordDeriv_mul {d : ℕ} (i : Fin (d + 1)) {f g : (Fin (d + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (y : Fin (d + 1) → ℝ) :
    coordDeriv i (fun z ↦ f z * g z) y =
      coordDeriv i f y * g y + f y * coordDeriv i g y := by
  rw [coordDeriv_def, show (fun z ↦ f z * g z) = f * g from rfl,
    (((hf.differentiable (by simp)).differentiableAt).hasFDerivAt.mul
      ((hg.differentiable (by simp)).differentiableAt).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, coordDeriv_def]; ring

private lemma leibniz_shifted_sum_eq {d : ℕ} (m : Fin (d + 1) → ℕ) (i : Fin (d + 1))
    (A B : (Fin (d + 1) → ℕ) → ℝ) :
    (∑ k ∈ Finset.Iic m, (multiChoose m k : ℝ) * A (k + Pi.single i 1) * B (m - k)) =
      ∑ k ∈ Finset.Iic (m + Pi.single i 1),
        ((if k i = 0 then 0 else multiChoose m (k - Pi.single i 1) : ℕ) : ℝ) *
          A k * B (m + Pi.single i 1 - k) := by
  symm; refine Finset.sum_bij_ne_zero (fun k _ _ ↦ k - Pi.single i 1) ?_ ?_ ?_ ?_
  · intro k hk _; have hk_le : k ≤ m + Pi.single i 1 := Finset.mem_Iic.mp hk
    refine Finset.mem_Iic.mpr fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hj
    · have := hk_le j; simp at this ⊢; omega
    · have hkj : k j ≤ (m + Pi.single i 1 : Fin (d + 1) → ℕ) j := hk_le j
      simpa [Pi.single_eq_of_ne hj] using hkj
  · intro k₁ _ hne₁ k₂ _ hne₂ heq
    have hpos₁ : 0 < k₁ i := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hne₁
    have hpos₂ : 0 < k₂ i := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hne₂
    rw [← tsub_add_cancel_of_le (single_one_le_of_pos hpos₁), heq,
      tsub_add_cancel_of_le (single_one_le_of_pos hpos₂)]
  · intro b hb hne
    refine ⟨b + Pi.single i 1, Finset.mem_Iic.mpr (add_le_add_left (Finset.mem_Iic.mp hb) _),
      ?_, add_tsub_cancel_right b _⟩
    have hbi : (b + Pi.single i 1 : Fin (d + 1) → ℕ) i ≠ 0 := by simp
    simpa [hbi, add_tsub_cancel_right b _,
      add_tsub_add_eq_tsub_right m (Pi.single i 1) b] using hne
  · intro k _ hne
    have hki : k i ≠ 0 := fun h0 ↦ by simp [h0] at hne
    have hk_add : k - Pi.single i 1 + Pi.single i 1 = k :=
      tsub_add_cancel_of_le (single_one_le_of_pos (Nat.pos_of_ne_zero hki))
    have hsub_eq : m + Pi.single i 1 - k = m - (k - Pi.single i 1) := by
      nth_rw 1 [← hk_add]; exact add_tsub_add_eq_tsub_right m (Pi.single i 1) (k - Pi.single i 1)
    simp [hki, hk_add, hsub_eq]

/-- Multivariable Leibniz rule for `multiDeriv` on $C^\infty$ functions. -/
theorem multiDeriv_mul {d : ℕ} (n : Fin (d + 1) → ℕ) {f g : (Fin (d + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (y : Fin (d + 1) → ℝ) :
    multiDeriv n (fun z ↦ f z * g z) y =
      ∑ k ∈ Finset.Iic n, (multiChoose n k : ℝ) * multiDeriv k f y * multiDeriv (n - k) g y := by
  revert y; refine multiDeriv_induction
    (P := fun n ↦ ∀ y, multiDeriv n (fun z ↦ f z * g z) y =
      ∑ k ∈ Finset.Iic n, (multiChoose n k : ℝ) * multiDeriv k f y * multiDeriv (n - k) g y)
    ?_ (fun m i ih y ↦ ?_) n
  · intro y; rw [show Finset.Iic (0 : Fin (d + 1) → ℕ) = {0} by ext; simp]; simp
  · have hfn : multiDeriv m (fun z ↦ f z * g z) = fun z ↦ ∑ k ∈ Finset.Iic m,
        (multiChoose m k : ℝ) * (multiDeriv k f z * multiDeriv (m - k) g z) := by
      ext z; simpa [mul_assoc] using ih z
    have hstep1 : multiDeriv (m + Pi.single i 1) (fun z ↦ f z * g z) y =
        ∑ k ∈ Finset.Iic m, (multiChoose m k : ℝ) *
          (multiDeriv (k + Pi.single i 1) f y * multiDeriv (m - k) g y +
            multiDeriv k f y * multiDeriv (m - k + Pi.single i 1) g y) := by
      rw [add_comm m, multiDeriv_add _ _ (hf.mul hg), multiDeriv_single_one, hfn]
      have hsum_d := multiDeriv_sum_fn (Pi.single i 1) (Finset.Iic m)
        (f := fun k z ↦ (multiChoose m k : ℝ) * (multiDeriv k f z * multiDeriv (m - k) g z))
        fun k _ ↦ contDiff_const.mul
          ((contDiff_multiDeriv k hf).mul (contDiff_multiDeriv (m - k) hg))
      rw [multiDeriv_single_one] at hsum_d; rw [congrFun hsum_d y]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [multiDeriv_single_one, congrFun (coordDeriv_smul_fn i (multiChoose m k : ℝ)
        ((contDiff_multiDeriv k hf).mul (contDiff_multiDeriv (m - k) hg))) y,
        coordDeriv_mul i (contDiff_multiDeriv k hf) (contDiff_multiDeriv (m - k) hg) y,
        show coordDeriv i (multiDeriv k f) y = multiDeriv (k + Pi.single i 1) f y by
          rw [add_comm k, multiDeriv_add _ _ hf, multiDeriv_single_one],
        show coordDeriv i (multiDeriv (m - k) g) y = multiDeriv (m - k + Pi.single i 1) g y by
          rw [add_comm (m - k), multiDeriv_add _ _ hg, multiDeriv_single_one]]
    have hsplit_lhs :
        (∑ k ∈ Finset.Iic m, (multiChoose m k : ℝ) *
            (multiDeriv (k + Pi.single i 1) f y * multiDeriv (m - k) g y +
              multiDeriv k f y * multiDeriv (m - k + Pi.single i 1) g y)) =
          (∑ k ∈ Finset.Iic m,
              (multiChoose m k : ℝ) * multiDeriv k f y * multiDeriv (m + Pi.single i 1 - k) g y) +
            ∑ k ∈ Finset.Iic m, (multiChoose m k : ℝ) *
              multiDeriv (k + Pi.single i 1) f y * multiDeriv (m - k) g y := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hsub : m - k + Pi.single i 1 = m + Pi.single i 1 - k := by
        ext j; have hkj : k j ≤ m j := Finset.mem_Iic.mp hk j
        rcases eq_or_ne j i with rfl | hj
        · simp; omega
        · simp [Pi.single_eq_of_ne hj]
      rw [hsub]; ring
    have hsplit_rhs :
        (∑ k ∈ Finset.Iic (m + Pi.single i 1), (multiChoose (m + Pi.single i 1) k : ℝ) *
            multiDeriv k f y * multiDeriv (m + Pi.single i 1 - k) g y) =
          (∑ k ∈ Finset.Iic (m + Pi.single i 1),
              (multiChoose m k : ℝ) * multiDeriv k f y * multiDeriv (m + Pi.single i 1 - k) g y) +
            ∑ k ∈ Finset.Iic (m + Pi.single i 1),
              ((if k i = 0 then 0 else multiChoose m (k - Pi.single i 1) : ℕ) : ℝ) *
                multiDeriv k f y * multiDeriv (m + Pi.single i 1 - k) g y := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [multiChoose_add_single_one m k i, Nat.cast_add]; ring
    rw [hstep1, hsplit_lhs, hsplit_rhs]; congr 1
    · refine Finset.sum_subset (Finset.Iic_subset_Iic.mpr le_self_add) fun k _ hnot ↦ ?_
      rw [multiChoose_eq_zero_of_not_le fun hle ↦ hnot (Finset.mem_Iic.mpr hle)]; simp
    · exact leibniz_shifted_sum_eq m i (fun k ↦ multiDeriv k f y) (fun k ↦ multiDeriv k g y)

private lemma coordDeriv_coord_pow {d : ℕ} (i j : Fin (d + 1)) (m : ℕ) (x y : Fin (d + 1) → ℝ) :
    coordDeriv i (fun z : Fin (d + 1) → ℝ ↦ (z j - x j) ^ m) y =
      if i = j then (m : ℝ) * (y j - x j) ^ (m - 1) else 0 := by
  have hsub : HasFDerivAt (fun z : Fin (d + 1) → ℝ ↦ z j - x j)
      (ContinuousLinearMap.proj (R := ℝ) j) y := by
    simpa using (hasFDerivAt_apply (𝕜 := ℝ) j y).sub_const (x j)
  rw [coordDeriv_def, (hsub.pow m).fderiv]
  simp only [smul_apply, proj_apply, smul_eq_mul, nsmul_eq_mul]
  rcases eq_or_ne i j with rfl | hij <;> simp [*]

private lemma coordDeriv_prod_other_coords {d : ℕ} (i : Fin (d + 1))
    (s : Finset (Fin (d + 1))) (his : i ∉ s) (k : Fin (d + 1) → ℕ) (x y : Fin (d + 1) → ℝ) :
    coordDeriv i (fun z : Fin (d + 1) → ℝ ↦ ∏ j ∈ s, (z j - x j) ^ k j) y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using congrFun (coordDeriv_const i (1 : ℝ)) y
  | insert a t hat ih =>
    have hia : i ≠ a := fun h ↦ his (h ▸ Finset.mem_insert_self a t)
    rw [show (fun z : Fin (d + 1) → ℝ ↦ ∏ j ∈ insert a t, (z j - x j) ^ k j) =
      fun z ↦ (z a - x a) ^ k a * ∏ j ∈ t, (z j - x j) ^ k j from funext fun _ ↦
        Finset.prod_insert hat,
      coordDeriv_mul i (contDiff_coord_pow a (k a) x)
        (contDiff_prod fun j _ ↦ contDiff_coord_pow j (k j) x) y,
      coordDeriv_coord_pow i a (k a) x y, ih fun h ↦ his (Finset.mem_insert_of_mem h)]
    simp [hia]

private lemma coordDeriv_centeredMonomial {d : ℕ} (i : Fin (d + 1))
    (k : Fin (d + 1) → ℕ) (x : Fin (d + 1) → ℝ) :
    coordDeriv i (centeredMonomial k x) = if k i = 0 then 0
      else fun y ↦ (k i : ℝ) * centeredMonomial (k - Pi.single i 1) x y := by
  classical
  ext y
  rw [show centeredMonomial k x = fun z ↦ (z i - x i) ^ k i *
      ∏ j ∈ Finset.univ.erase i, (z j - x j) ^ k j from funext fun z ↦ by
        rw [centeredMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)],
    coordDeriv_mul i (contDiff_coord_pow i (k i) x)
      (contDiff_prod fun j _ ↦ contDiff_coord_pow j (k j) x) y,
    coordDeriv_coord_pow i i (k i) x y,
    coordDeriv_prod_other_coords i (Finset.univ.erase i) (Finset.notMem_erase i Finset.univ) k x y]
  simp only [↓reduceIte, mul_zero, add_zero]
  cases hki : k i with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hsub_mon : centeredMonomial (k - Pi.single i 1) x y =
        (y i - x i) ^ m * ∏ j ∈ Finset.univ.erase i, (y j - x j) ^ k j := by
      have h2 : ∏ j ∈ Finset.univ.erase i, (y j - x j) ^ (k - Pi.single i 1 : Fin (d + 1) → ℕ) j =
          ∏ j ∈ Finset.univ.erase i, (y j - x j) ^ k j :=
        Finset.prod_congr rfl fun j hj ↦ by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
      rw [centeredMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        show (k - Pi.single i 1 : Fin (d + 1) → ℕ) i = m by simp [hki], h2]
    rw [hsub_mon, mul_assoc]

private lemma multiFactorial_sub_single_one_mul {d : ℕ} {m : Fin (d + 1) → ℕ}
    {i : Fin (d + 1)} (hi : 1 ≤ m i) :
    (multiFactorial (m - Pi.single i 1) : ℝ) * (m i : ℝ) = (multiFactorial m : ℝ) := by
  classical
  have h2 : ∏ j ∈ Finset.univ.erase i, ((m - Pi.single i 1 : Fin (d + 1) → ℕ) j).factorial =
      ∏ j ∈ Finset.univ.erase i, (m j).factorial :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  have hnat : multiFactorial (m - Pi.single i 1) * m i = multiFactorial m := by
    rw [multiFactorial_def, multiFactorial_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ (m j).factorial) (Finset.mem_univ i),
      show (m - Pi.single i 1 : Fin (d + 1) → ℕ) i = m i - 1 by simp, h2,
      mul_right_comm _ _ (m i), mul_comm _ (m i),
      Nat.mul_factorial_pred (Nat.one_le_iff_ne_zero.mp hi)]
  exact_mod_cast hnat

/-- Exact formula for any multi-index partial derivative of a centered monomial $(y - x)^k$. -/
theorem multiDeriv_centeredMonomial {d : ℕ} (n k : Fin (d + 1) → ℕ) (x y : Fin (d + 1) → ℝ) :
    multiDeriv n (centeredMonomial k x) y = if n ≤ k then
        ((multiFactorial k : ℝ) / (multiFactorial (k - n) : ℝ)) * centeredMonomial (k - n) x y
      else 0 := by
  revert y; refine multiDeriv_induction
    (P := fun n ↦ ∀ y, multiDeriv n (centeredMonomial k x) y = if n ≤ k then
        ((multiFactorial k : ℝ) / (multiFactorial (k - n) : ℝ)) * centeredMonomial (k - n) x y
      else 0)
    ?_ (fun m i ih y ↦ ?_) n
  · intro y; simp [show (0 : Fin (d + 1) → ℕ) ≤ k from fun _ ↦ Nat.zero_le _,
      div_self (multiFactorial_cast_ne_zero k)]
  · have hfn : multiDeriv m (centeredMonomial k x) = if m ≤ k then
        fun z ↦ ((multiFactorial k : ℝ) / (multiFactorial (k - m) : ℝ)) *
          centeredMonomial (k - m) x z
      else 0 := funext fun z ↦ by rw [ih z]; split_ifs <;> rfl
    rw [show multiDeriv (m + Pi.single i 1) (centeredMonomial k x) y =
        coordDeriv i (multiDeriv m (centeredMonomial k x)) y by
          rw [add_comm m, multiDeriv_add _ _ (contDiff_centeredMonomial k x),
            multiDeriv_single_one], hfn]
    by_cases hmk : m ≤ k
    · simp only [hmk, ↓reduceIte]
      rw [coordDeriv_smul_fn i _ (contDiff_centeredMonomial (k - m) x),
        coordDeriv_centeredMonomial i (k - m) x]
      by_cases hki : (k - m) i = 0
      · have hnotle : ¬ m + Pi.single i 1 ≤ k := fun hle ↦ by
          have := hle i; have hkmi : k i - m i = 0 := hki; simp at this; omega
        simp [hki, ite_eq_right_iff.mpr hnotle.elim]
      · have hle_next : m + Pi.single i 1 ≤ k := fun j ↦ by
          rcases eq_or_ne j i with rfl | hj
          · have hkmi : k j - m j ≠ 0 := hki; simp; omega
          · have hmj : m j ≤ k j := hmk j; simpa [Pi.single_eq_of_ne hj] using hmj
        have hsub_eq : k - m - Pi.single i 1 = k - (m + Pi.single i 1) := tsub_tsub k m _
        have hfac := multiFactorial_sub_single_one_mul (Nat.one_le_iff_ne_zero.mpr hki)
        simp only [hki, ↓reduceIte]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hle_next).elim, hsub_eq]
        rw [hsub_eq] at hfac
        rw [← mul_assoc, show ((multiFactorial k : ℝ) / (multiFactorial (k - m) : ℝ)) *
            ((k - m) i : ℝ) =
            (multiFactorial k : ℝ) / (multiFactorial (k - (m + Pi.single i 1)) : ℝ) by
          rw [div_mul_eq_mul_div, div_eq_div_iff (multiFactorial_cast_ne_zero (k - m))
            (multiFactorial_cast_ne_zero _), ← hfac]; ring]
    · have hnotle : ¬ m + Pi.single i 1 ≤ k := fun hle ↦ hmk (le_trans le_self_add hle)
      simp [hmk, ite_eq_right_iff.mpr hnotle.elim]

/-- Divided-power derivative identity: $\partial^n ((y - x)^k / k!) = (y - x)^{k - n} / (k - n)!$
when $n \le k$, and $0$ otherwise. -/
theorem multiDeriv_centeredMonomial_div {d : ℕ} (n k : Fin (d + 1) → ℕ) (x y : Fin (d + 1) → ℝ) :
    multiDeriv n (fun z ↦ centeredMonomial k x z / (multiFactorial k : ℝ)) y =
      if n ≤ k then centeredMonomial (k - n) x y / (multiFactorial (k - n) : ℝ) else 0 := by
  rw [show (fun z ↦ centeredMonomial k x z / (multiFactorial k : ℝ)) =
      fun z ↦ (multiFactorial k : ℝ)⁻¹ * centeredMonomial k x z from funext fun _ ↦ by ring,
    congrFun (multiDeriv_smul_fn n (multiFactorial k : ℝ)⁻¹ (contDiff_centeredMonomial k x)) y,
    multiDeriv_centeredMonomial]
  split_ifs with hnk
  · have hfk : (multiFactorial k : ℝ) ≠ 0 := multiFactorial_cast_ne_zero k; field_simp [hfk]
  · simp

/-! ### Lebesgue kernel convolution and polynomial-annihilating smooth kernels -/

/-- Lebesgue convolution $(K * f)(y) = \int_{\mathbb{R}^{d+1}} K(z) f(y - z)\,dz$ on
$\mathbb{R}^{d+1}$. -/
noncomputable def kernelConv {d : ℕ} (K f : (Fin (d + 1) → ℝ) → ℝ) : (Fin (d + 1) → ℝ) → ℝ :=
  K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume] f

theorem kernelConv_def {d : ℕ} (K f : (Fin (d + 1) → ℝ) → ℝ) :
    kernelConv K f = K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume] f := by rfl

/-- Pointwise integral formula for `kernelConv`. -/
@[simp, grind =] theorem kernelConv_apply {d : ℕ} (K f : (Fin (d + 1) → ℝ) → ℝ)
    (y : Fin (d + 1) → ℝ) : kernelConv K f y = ∫ z, K z * f (y - z) := by rfl

/-- Coordinate partial differentiation preserves compact support. -/
theorem hasCompactSupport_coordDeriv {d : ℕ} (i : Fin (d + 1))
    {K : (Fin (d + 1) → ℝ) → ℝ} (hK : HasCompactSupport K) : HasCompactSupport (coordDeriv i K) :=
  hK.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)

private lemma hasCompactSupport_iterate_coordDeriv {d : ℕ} (i : Fin (d + 1)) (m : ℕ)
    {K : (Fin (d + 1) → ℝ) → ℝ} (hK : HasCompactSupport K) :
    HasCompactSupport ((coordDeriv i)^[m] K) := by
  induction m generalizing K with
  | zero => exact hK
  | succ _ ih => rw [Function.iterate_succ_apply]; exact ih (hasCompactSupport_coordDeriv i hK)

private lemma hasCompactSupport_foldr_coordDeriv {d : ℕ} (n : Fin (d + 1) → ℕ)
    (l : List (Fin (d + 1))) {K : (Fin (d + 1) → ℝ) → ℝ} (hK : HasCompactSupport K) :
    HasCompactSupport (l.foldr (fun i g ↦ (coordDeriv i)^[n i] g) K) := by
  induction l with
  | nil => exact hK
  | cons a _ ih => rw [List.foldr_cons]; exact hasCompactSupport_iterate_coordDeriv a (n a) ih

/-- Multi-index partial differentiation preserves compact support. -/
theorem hasCompactSupport_multiDeriv {d : ℕ} (n : Fin (d + 1) → ℕ)
    {K : (Fin (d + 1) → ℝ) → ℝ} (hK : HasCompactSupport K) : HasCompactSupport (multiDeriv n K) :=
  hasCompactSupport_foldr_coordDeriv n (List.finRange (d + 1)) hK

/-- Convolving a compactly supported $C^\infty$ kernel with a $C^\infty$ function yields a
$C^\infty$ function. -/
theorem contDiff_kernelConv {d : ℕ} {K f : (Fin (d + 1) → ℝ) → ℝ}
    (hKc : HasCompactSupport K) (hKs : ContDiff ℝ (↑(⊤ : ℕ∞)) K)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) : ContDiff ℝ (↑(⊤ : ℕ∞)) (kernelConv K f) :=
  hKc.contDiff_convolution_left (lsmul ℝ ℝ) hKs hf.continuous.locallyIntegrable

/-- Convolving any kernel with the zero function yields zero. -/
@[simp, grind =] theorem kernelConv_zero_right {d : ℕ} (K : (Fin (d + 1) → ℝ) → ℝ) :
    kernelConv K 0 = 0 := by simp [kernelConv]

/-- Right additivity of `kernelConv` for compactly supported $C^\infty$ kernels and $C^\infty$
inputs. -/
theorem kernelConv_add_right {d : ℕ} {K f g : (Fin (d + 1) → ℝ) → ℝ}
    (hKc : HasCompactSupport K) (hKs : ContDiff ℝ (↑(⊤ : ℕ∞)) K)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    kernelConv K (fun y ↦ f y + g y) = fun y ↦ kernelConv K f y + kernelConv K g y :=
  (hKc.convolutionExists_left (lsmul ℝ ℝ) hKs.continuous
    hf.continuous.locallyIntegrable).distrib_add
    (hKc.convolutionExists_left (lsmul ℝ ℝ) hKs.continuous hg.continuous.locallyIntegrable)

/-- Right scalar linearity of `kernelConv`. -/
theorem kernelConv_smul_right {d : ℕ} (K : (Fin (d + 1) → ℝ) → ℝ) (c : ℝ)
    (f : (Fin (d + 1) → ℝ) → ℝ) : kernelConv K (fun y ↦ c * f y) = fun y ↦ c * kernelConv K f y :=
  convolution_smul (L := lsmul ℝ ℝ) (μ := MeasureTheory.volume) (f := K) (g := f) (y := c)

/-- Right subtraction linearity of `kernelConv` for compactly supported $C^\infty$ kernels and
$C^\infty$ inputs. -/
theorem kernelConv_sub_right {d : ℕ} {K f g : (Fin (d + 1) → ℝ) → ℝ}
    (hKc : HasCompactSupport K) (hKs : ContDiff ℝ (↑(⊤ : ℕ∞)) K)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    kernelConv K (fun y ↦ f y - g y) = fun y ↦ kernelConv K f y - kernelConv K g y := by
  simp only [sub_eq_add_neg]; rw [kernelConv_add_right hKc hKs hf hg.neg,
    show (fun y ↦ -g y) = fun y ↦ (-1 : ℝ) * g y from funext fun _ ↦ by ring,
    kernelConv_smul_right]; ext; ring

/-- Right finite-sum linearity of `kernelConv` for compactly supported $C^\infty$ kernels and
$C^\infty$ families. -/
theorem kernelConv_sum_right {d : ℕ} {ι : Type*} {K : (Fin (d + 1) → ℝ) → ℝ}
    (hKc : HasCompactSupport K) (hKs : ContDiff ℝ (↑(⊤ : ℕ∞)) K) (s : Finset ι)
    {f : ι → (Fin (d + 1) → ℝ) → ℝ} (hf : ∀ a ∈ s, ContDiff ℝ (↑(⊤ : ℕ∞)) (f a)) :
    kernelConv K (fun y ↦ ∑ a ∈ s, f a y) = fun y ↦ ∑ a ∈ s, kernelConv K (f a) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact kernelConv_zero_right K
  | insert a t hat ih =>
    simp only [Finset.sum_insert hat]; rw [kernelConv_add_right hKc hKs (hf a (mem_insert_self a t))
      (ContDiff.sum fun b hb ↦ hf b (mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (mem_insert_of_mem hb)]

private lemma coordDeriv_kernelConv {d : ℕ} (i : Fin (d + 1)) {K f : (Fin (d + 1) → ℝ) → ℝ}
    (hKc : HasCompactSupport K) (hKs : ContDiff ℝ (↑(⊤ : ℕ∞)) K) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    coordDeriv i (kernelConv K f) = kernelConv (coordDeriv i K) f := by
  ext y; rw [coordDeriv_def, kernelConv_def, ← convolution_flip,
    hKc.fderiv_convolution_right_apply (lsmul ℝ ℝ).flip hf.continuous.locallyIntegrable
      (hKs.of_le (by simp)) y (Pi.single i 1), ← convolution_flip]; rfl

/-- Differentiation under the convolution integral on the kernel factor:
$\partial^n (K * f) = (\partial^n K) * f$. -/
theorem multiDeriv_kernelConv {d : ℕ} (n : Fin (d + 1) → ℕ) {K f : (Fin (d + 1) → ℝ) → ℝ}
    (hKc : HasCompactSupport K) (hKs : ContDiff ℝ (↑(⊤ : ℕ∞)) K) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    multiDeriv n (kernelConv K f) = kernelConv (multiDeriv n K) f := by
  refine multiDeriv_induction
    (P := fun k ↦ multiDeriv k (kernelConv K f) = kernelConv (multiDeriv k K) f)
    (by rw [multiDeriv_zero, multiDeriv_zero]) (fun m i ih ↦ ?_) n
  rw [add_comm m, multiDeriv_add _ _ (contDiff_kernelConv hKc hKs hf), ih, multiDeriv_single_one,
    coordDeriv_kernelConv i (hasCompactSupport_multiDeriv m hKc) (contDiff_multiDeriv m hKs) hf,
    ← multiDeriv_single_one i (multiDeriv m K), ← multiDeriv_add _ _ hKs]

/-- Iterated differentiation of a pre-differentiated kernel convolution:
$\partial^n ((\partial^a K) * f) = (\partial^{a + n} K) * f$. -/
theorem multiDeriv_kernelConv_multiDeriv {d : ℕ} (a n : Fin (d + 1) → ℕ)
    {K f : (Fin (d + 1) → ℝ) → ℝ} (hKc : HasCompactSupport K) (hKs : ContDiff ℝ (↑(⊤ : ℕ∞)) K)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    multiDeriv n (kernelConv (multiDeriv a K) f) = kernelConv (multiDeriv (a + n) K) f := by
  rw [multiDeriv_kernelConv n (hasCompactSupport_multiDeriv a hKc) (contDiff_multiDeriv a hKs) hf,
    add_comm a n, multiDeriv_add n a hKs]

private lemma coordDeriv_kernelConv_right {d : ℕ} (i : Fin (d + 1)) {K f : (Fin (d + 1) → ℝ) → ℝ}
    (hKc : HasCompactSupport K) (hKs : ContDiff ℝ (↑(⊤ : ℕ∞)) K)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    coordDeriv i (kernelConv K f) = kernelConv K (coordDeriv i f) := by
  ext y; obtain ⟨r, hr⟩ := hKc.isBounded.subset_closedBall (0 : Fin (d + 1) → ℝ)
  let R : ℝ := max r 0 + 1
  have hsupp : Function.support K ⊆ Metric.closedBall (0 : Fin (d + 1) → ℝ) (max r 0) :=
    (subset_tsupport K).trans (hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 0)))
  obtain ⟨C, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Metric.closedBall y R, ‖fderiv ℝ f w‖ ≤ C := by
    rcases (isCompact_closedBall y R).bddAbove_image
      ((hf.continuous_fderiv (by simp)).norm).continuousOn with ⟨B, hB⟩
    exact ⟨max B 0, le_max_right B 0, fun w hw ↦ (hB ⟨w, hw, rfl⟩).trans (le_max_left B 0)⟩
  have hKi : Integrable K MeasureTheory.volume := hKs.continuous.integrable_of_hasCompactSupport hKc
  have hF_int : Integrable (fun z ↦ K z * f (y - z)) MeasureTheory.volume := by
    simpa using (hKc.convolutionExists_left (lsmul ℝ ℝ) hKs.continuous
      hf.continuous.locallyIntegrable y).integrable
  have hF'_int : Integrable (fun z ↦ K z • fderiv ℝ f (y - z)) MeasureTheory.volume := by
    simpa using (hKc.convolutionExists_left (lsmul ℝ ℝ) hKs.continuous
      (hf.continuous_fderiv (by simp)).locallyIntegrable y).integrable
  have hhas : HasFDerivAt (fun x ↦ ∫ z, K z * f (x - z)) (∫ z, K z • fderiv ℝ f (y - z)) y := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x z ↦ K z * f (x - z)) (F' := fun x z ↦ K z • fderiv ℝ f (x - z))
      (s := Metric.ball y 1) (bound := fun z ↦ ‖K z‖ * C)
      (Metric.ball_mem_nhds y zero_lt_one) ?_ hF_int hF'_int.aestronglyMeasurable
      ?_ (hKi.norm.mul_const C) ?_
    · exact Filter.Eventually.of_forall fun _ ↦ (hKs.continuous.mul
        (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun z x hx ↦ ?_
      by_cases hz : K z = 0
      · simp [hz]
      · have hxz : x - z ∈ Metric.closedBall y R := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have h1 : ‖x - y‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
          have h2 : ‖z‖ ≤ max r 0 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hsupp hz
          have htri : ‖x - z - y‖ ≤ ‖x - y‖ + ‖z‖ := by
            simpa [sub_right_comm] using norm_sub_le (x - y) z
          linarith
        rw [norm_smul, Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC.2 (x - z) hxz) (norm_nonneg (K z))
    · refine Filter.Eventually.of_forall fun z x _ ↦ ?_
      have hsub : HasFDerivAt (fun w : Fin (d + 1) → ℝ ↦ w - z)
          (ContinuousLinearMap.id ℝ (Fin (d + 1) → ℝ)) x := (hasFDerivAt_id x).sub_const z
      have hdfx : HasFDerivAt (fun w : Fin (d + 1) → ℝ ↦ f (w - z)) (fderiv ℝ f (x - z)) x := by
        simpa [Function.comp_def] using
          (((hf.differentiable (by simp)) (x - z)).hasFDerivAt).comp x hsub
      exact (hdfx.const_mul (K z)).congr_fderiv (by ext v; simp [smul_eq_mul])
  rw [coordDeriv_def, show kernelConv K f = fun x ↦ ∫ z, K z * f (x - z) from rfl, hhas.fderiv,
    ContinuousLinearMap.integral_apply hF'_int]; simp [kernelConv_apply, coordDeriv_def]

/-- Differentiation under the convolution integral on the right factor:
$\partial^n (K * f) = K * (\partial^n f)$. -/
theorem kernelConv_multiDeriv_right {d : ℕ} (n : Fin (d + 1) → ℕ) {K f : (Fin (d + 1) → ℝ) → ℝ}
    (hKc : HasCompactSupport K) (hKs : ContDiff ℝ (↑(⊤ : ℕ∞)) K)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    multiDeriv n (kernelConv K f) = kernelConv K (multiDeriv n f) := by
  refine multiDeriv_induction
    (P := fun k ↦ multiDeriv k (kernelConv K f) = kernelConv K (multiDeriv k f))
    (by rw [multiDeriv_zero, multiDeriv_zero]) (fun m i ih ↦ ?_) n
  rw [add_comm m, multiDeriv_add _ _ (contDiff_kernelConv hKc hKs hf), ih, multiDeriv_single_one,
    coordDeriv_kernelConv_right i hKc hKs (contDiff_multiDeriv m hf),
    ← multiDeriv_single_one i (multiDeriv m f), ← multiDeriv_add _ _ hf]

/-- Convolving a non-trivial derivative $\partial^a K$ ($a \ne 0$) of a compactly supported smooth
kernel with a constant function yields zero everywhere. -/
theorem kernelConv_multiDeriv_const_eq_zero {d : ℕ} {a : Fin (d + 1) → ℕ} (ha : a ≠ 0)
    {K : (Fin (d + 1) → ℝ) → ℝ} (hKc : HasCompactSupport K) (hKs : ContDiff ℝ (↑(⊤ : ℕ∞)) K)
    (c : ℝ) (y : Fin (d + 1) → ℝ) :
    kernelConv (multiDeriv a K) (fun _ ↦ c) y = 0 := by
  rw [← congrFun (multiDeriv_kernelConv a hKc hKs contDiff_const) y,
    congrFun (kernelConv_multiDeriv_right a hKc hKs contDiff_const) y,
    multiDeriv_const_of_ne_zero ha c, kernelConv_zero_right]; rfl

/-- Predicate stating that a kernel $K$ on $\mathbb{R}^{d+1}$ annihilates via convolution every
centered monomial of total degree $\sum_i k_i \le M$ around every basepoint. -/
def AnnihilatesMonomialsUpTo {d : ℕ} (M : ℕ) (K : (Fin (d + 1) → ℝ) → ℝ) : Prop :=
  ∀ k : Fin (d + 1) → ℕ, (∑ i, k i) ≤ M → ∀ x y, kernelConv K (centeredMonomial k x) y = 0

theorem annihilatesMonomialsUpTo_def {d : ℕ} (M : ℕ) (K : (Fin (d + 1) → ℝ) → ℝ) :
    AnnihilatesMonomialsUpTo M K =
      (∀ k : Fin (d + 1) → ℕ, (∑ i, k i) ≤ M →
        ∀ x y, kernelConv K (centeredMonomial k x) y = 0) := by
  rfl

@[grind =] theorem annihilatesMonomialsUpTo_iff {d : ℕ} {M : ℕ} {K : (Fin (d + 1) → ℝ) → ℝ} :
    AnnihilatesMonomialsUpTo M K ↔
      ∀ k : Fin (d + 1) → ℕ, (∑ i, k i) ≤ M → ∀ x y, kernelConv K (centeredMonomial k x) y = 0 := by
  rfl

/-- For every degree bound $M \in \mathbb{N}$, there exists a compactly supported $C^\infty$
kernel $K$ on $\mathbb{R}^{d+1}$ that annihilates all centered monomials of total degree at most
$M$ while acting non-trivially on $C^\infty(\mathbb{R}^{d+1})$ at the origin. -/
theorem exists_smooth_compactSupport_kernel_annihilating {d : ℕ} (M : ℕ) :
    ∃ K : (Fin (d + 1) → ℝ) → ℝ,
      HasCompactSupport K ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) K ∧ AnnihilatesMonomialsUpTo M K ∧
        ∃ ξ : (Fin (d + 1) → ℝ) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ξ ∧ kernelConv K ξ 0 ≠ 0 := by
  let b : ContDiffBump (0 : Fin (d + 1) → ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ψ : (Fin (d + 1) → ℝ) → ℝ := b.normed MeasureTheory.volume
  have hψc : HasCompactSupport ψ := b.hasCompactSupport_normed
  have hψs : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ := b.contDiff_normed
  let a : Fin (d + 1) → ℕ := Pi.single 0 (M + 1)
  refine ⟨multiDeriv a ψ, hasCompactSupport_multiDeriv a hψc, contDiff_multiDeriv a hψs, ?_, ?_⟩
  · intro k hk x y
    have hnotle : ¬ a ≤ k := fun hle ↦ by
      have h0 : M + 1 ≤ k 0 := by simpa [a] using hle 0
      have hk0 : k 0 ≤ ∑ i, k i := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ 0)
      omega
    rw [← congrFun (multiDeriv_kernelConv a hψc hψs (contDiff_centeredMonomial k x)) y,
      congrFun (kernelConv_multiDeriv_right a hψc hψs (contDiff_centeredMonomial k x)) y,
      show multiDeriv a (centeredMonomial k x) = 0 by
        ext z; simp [multiDeriv_centeredMonomial, hnotle], kernelConv_zero_right]; rfl
  · refine ⟨centeredMonomial a 0, contDiff_centeredMonomial a 0, ?_⟩
    rw [← congrFun (multiDeriv_kernelConv a hψc hψs (contDiff_centeredMonomial a 0)) 0,
      congrFun (kernelConv_multiDeriv_right a hψc hψs (contDiff_centeredMonomial a 0)) 0,
      show multiDeriv a (centeredMonomial a 0) = fun _ ↦ (multiFactorial a : ℝ) by
        ext z; simp [multiDeriv_centeredMonomial],
      kernelConv_apply, integral_mul_const, b.integral_normed, one_mul]
    exact multiFactorial_cast_ne_zero a

end PaperLib.ProbabilityTheory
