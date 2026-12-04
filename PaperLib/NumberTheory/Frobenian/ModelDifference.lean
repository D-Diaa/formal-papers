module

public import PaperLib.NumberTheory.Frobenian.ModelContour
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forward-Difference Operators for Cesàro–Perron Summation and Hankel Terms

This module develops the $K$-fold forward-difference operator $\Delta_h^K$ and its applications
to polynomial annihilation, $K$-th derivative bounds, recovery of unweighted summatory functions
from `NumberTheory.cesaroSum`, and Selberg–Delange asymptotics on Hankel contour terms:

* **Forward-difference operator (`NumberTheory.forwardDiff`)**: defines $\Delta_h^K f(x)$ and
  proves its recursive step `NumberTheory.forwardDiff_succ`, linearity lemmas, annihilation of
  polynomials of degree $< K$ (`NumberTheory.forwardDiff_pow_eq_zero_of_lt`), and evaluation
  $\Delta_h^K (y - n)^K = K!\, h^K$ (`NumberTheory.forwardDiff_sub_pow`).
* **$K$-th derivative bound (`NumberTheory.norm_forwardDiff_le_of_hasDerivAt`)**: bounds
  $\|\Delta_h^K f(x)\| \le h^K \sup_{y \in [x, x + K h]} \|f^{(K)}(y)\|$ from a $K$-step
  `HasDerivAt` chain on $(1, \infty)$ by iterated integration.
* **Cesàro difference recovery (`NumberTheory.forwardDiff_cesaroSum_sub_sum_le`)**: recovers
  $\sum_{1 \le n \le x} a(n)$ from $(K!\, h^K)^{-1} \Delta_h^K \mathcal{S}_K(a; x)$ up to a
  short-interval tail over $\lfloor x \rfloor < n \le \lfloor x + K h \rfloor$.
* **Hankel polynomial-logarithm estimates
  (`NumberTheory.exists_norm_forwardDiff_hankelPoly_sub_le`,
  `NumberTheory.exists_norm_forwardDiff_hankelPoly_tail_le`)**: extracts the leading
  Selberg–Delange main term from $(h^K)^{-1} \Delta_h^K \bigl(y^{K+1} (\log y)^{w-1}\bigr)$ and
  bounds lower-order terms $(h^K)^{-1} \Delta_h^K \bigl(y^{K+1} (\log y)^z\bigr)$.

## Main declarations

* `NumberTheory.forwardDiff`
* `NumberTheory.forwardDiff_def`
* `NumberTheory.forwardDiff_zero`
* `NumberTheory.forwardDiff_succ`
* `NumberTheory.forwardDiff_add`
* `NumberTheory.forwardDiff_sub`
* `NumberTheory.forwardDiff_const_mul`
* `NumberTheory.forwardDiff_smul`
* `NumberTheory.forwardDiff_pow_eq_zero_of_lt`
* `NumberTheory.forwardDiff_pow_self`
* `NumberTheory.forwardDiff_sub_pow`
* `NumberTheory.norm_forwardDiff_le_of_hasDerivAt`
* `NumberTheory.forwardDiff_cesaroSum_sub_sum_le`
* `NumberTheory.exists_norm_forwardDiff_hankelPoly_sub_le`
* `NumberTheory.exists_norm_forwardDiff_hankelPoly_tail_le`
-/

public noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators

namespace NumberTheory

/-! ### Forward-Difference Operator, Linearity, and Polynomial Evaluations -/

/-- The $K$-fold forward-difference operator with step $h$ applied to $f$ at $x$. -/
@[expose] def forwardDiff (K : ℕ) (h : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (K + 1), (-1 : ℂ) ^ (K - j) * (K.choose j : ℂ) * f (x + (j : ℝ) * h)

/-- Definitional formula for `NumberTheory.forwardDiff`. -/
theorem forwardDiff_def (K : ℕ) (h : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    forwardDiff K h f x =
      ∑ j ∈ Finset.range (K + 1), (-1 : ℂ) ^ (K - j) * (K.choose j : ℂ) * f (x + (j : ℝ) * h) :=
  rfl

/-- Base case $K = 0$ of `NumberTheory.forwardDiff`. -/
@[simp] theorem forwardDiff_zero (h : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    forwardDiff 0 h f x = f x := by
  simp [forwardDiff]

/-- Recursive one-step relation for `NumberTheory.forwardDiff`. -/
theorem forwardDiff_succ (K : ℕ) (h : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    forwardDiff (K + 1) h f x = forwardDiff K h (fun y ↦ f (y + h) - f y) x := by
  rw [forwardDiff_def, forwardDiff_def]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  let g1 : ℕ → ℂ := fun m ↦
    if m = 0 then 0 else (-1 : ℂ) ^ (K - (m - 1)) * (K.choose (m - 1) : ℂ) * f (x + (m : ℝ) * h)
  let g2 : ℕ → ℂ := fun m ↦
    if m = K + 1 then 0 else (-1 : ℂ) ^ (K - m) * (K.choose m : ℂ) * f (x + (m : ℝ) * h)
  have h1 : (∑ j ∈ Finset.range (K + 1),
      (-1 : ℂ) ^ (K - j) * (K.choose j : ℂ) * f (x + (j : ℝ) * h + h)) =
      ∑ m ∈ Finset.range (K + 2), g1 m := by
    rw [Finset.sum_range_succ' g1 (K + 1)]
    simp only [g1, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    push_cast
    ring
  have h2 : (∑ m ∈ Finset.range (K + 1),
      (-1 : ℂ) ^ (K - m) * (K.choose m : ℂ) * f (x + (m : ℝ) * h)) =
      ∑ m ∈ Finset.range (K + 2), g2 m := by
    rw [Finset.sum_range_succ g2 (K + 1)]
    simp only [g2, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp [(Finset.mem_range.mp hm).ne]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ K + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rcases m with _ | m
  · simp [g1, g2, pow_succ']
  · rcases eq_or_lt_of_le hm_le with htop | hlt
    · have hmK : m = K := Nat.succ.inj htop
      subst hmK
      simp [g1, g2]
    · have hm_lt : m < K := Nat.lt_of_succ_lt_succ hlt
      have hm1_ne : m + 1 ≠ K + 1 := by omega
      simp only [g1, g2, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, hm1_ne]
      have hpow1 : K - m = K + 1 - (m + 1) := by omega
      have hpow2 : K + 1 - (m + 1) = (K - (m + 1)) + 1 := by omega
      have hneg : (-1 : ℂ) ^ (K + 1 - (m + 1)) = -((-1 : ℂ) ^ (K - (m + 1))) := by
        rw [hpow2, pow_succ']
        ring
      rw [hpow1, Nat.choose_succ_succ', Nat.cast_add, hneg]
      ring

/-- Additivity of `NumberTheory.forwardDiff` in the function argument. -/
theorem forwardDiff_add (K : ℕ) (h : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    forwardDiff K h (fun y ↦ f y + g y) x = forwardDiff K h f x + forwardDiff K h g x := by
  simp only [forwardDiff_def, mul_add, Finset.sum_add_distrib]

/-- Subtraction linearity of `NumberTheory.forwardDiff` in the function argument. -/
theorem forwardDiff_sub (K : ℕ) (h : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    forwardDiff K h (fun y ↦ f y - g y) x = forwardDiff K h f x - forwardDiff K h g x := by
  simp only [forwardDiff_def, mul_sub, Finset.sum_sub_distrib]

/-- Left scalar multiplication by a complex constant commutes with `NumberTheory.forwardDiff`. -/
theorem forwardDiff_const_mul (K : ℕ) (h : ℝ) (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    forwardDiff K h (fun y ↦ c * f y) x = c * forwardDiff K h f x := by
  simp only [forwardDiff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Scalar action commutes with `NumberTheory.forwardDiff`. -/
theorem forwardDiff_smul {R : Type*} [DistribSMul R ℂ] [SMulCommClass R ℂ ℂ]
    (K : ℕ) (h : ℝ) (c : R) (f : ℝ → ℂ) (x : ℝ) :
    forwardDiff K h (fun y ↦ c • f y) x = c • forwardDiff K h f x := by
  rw [forwardDiff_def, forwardDiff_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul_comm]

private lemma forwardDiff_finset_sum {ι : Type*} (s : Finset ι) (K : ℕ) (h : ℝ)
    (f : ι → ℝ → ℂ) (x : ℝ) :
    forwardDiff K h (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, forwardDiff K h (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [forwardDiff_def]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi, forwardDiff_add, ih]

/-- The $K$-fold forward difference annihilates monomials $y^m$ of degree $m < K$. -/
theorem forwardDiff_pow_eq_zero_of_lt {m K : ℕ} (hm : m < K) (h x : ℝ) :
    forwardDiff K h (fun y ↦ (y : ℂ) ^ m) x = 0 := by
  induction K generalizing m x with
  | zero => omega
  | succ K ih =>
    rw [forwardDiff_succ]
    have hfun : (fun y : ℝ ↦ ((y + h : ℝ) : ℂ) ^ m - (y : ℂ) ^ m) =
        fun y : ℝ ↦
          ∑ k ∈ Finset.range m, ((h : ℂ) ^ (m - k) * (m.choose k : ℂ)) * (y : ℂ) ^ k := by
      ext y
      have hbin := add_pow (y : ℂ) (h : ℂ) m
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
        mul_one, ← Complex.ofReal_add] at hbin
      rw [hbin, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hfun, forwardDiff_finset_sum]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [forwardDiff_const_mul, ih (Nat.lt_of_lt_of_le (Finset.mem_range.mp hk)
        (Nat.lt_succ_iff.mp hm)) x, mul_zero]

/-- The $K$-fold forward difference of $y^K$ equals $K!\, h^K$. -/
theorem forwardDiff_pow_self (K : ℕ) (h x : ℝ) :
    forwardDiff K h (fun y ↦ (y : ℂ) ^ K) x = (K.factorial : ℂ) * (h : ℂ) ^ K := by
  induction K generalizing x with
  | zero => simp
  | succ K ih =>
    rw [forwardDiff_succ]
    have hfun : (fun y : ℝ ↦ ((y + h : ℝ) : ℂ) ^ (K + 1) - (y : ℂ) ^ (K + 1)) =
        fun y : ℝ ↦ ((K + 1 : ℂ) * (h : ℂ)) * (y : ℂ) ^ K +
          ∑ k ∈ Finset.range K, ((h : ℂ) ^ (K + 1 - k) * ((K + 1).choose k : ℂ)) *
            (y : ℂ) ^ k := by
      ext y
      have hbin := add_pow (y : ℂ) (h : ℂ) (K + 1)
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
        mul_one, Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one,
        Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one, ← Complex.ofReal_add] at hbin
      rw [hbin]
      have hsum : (∑ k ∈ Finset.range K, (y : ℂ) ^ k * (h : ℂ) ^ (K + 1 - k) *
          ((K + 1).choose k : ℂ)) =
          ∑ k ∈ Finset.range K, ((h : ℂ) ^ (K + 1 - k) * ((K + 1).choose k : ℂ)) *
            (y : ℂ) ^ k :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum]
      ring
    rw [hfun, forwardDiff_add, forwardDiff_const_mul, ih x, forwardDiff_finset_sum]
    have hlow : ∑ k ∈ Finset.range K,
        forwardDiff K h (fun y ↦ ((h : ℂ) ^ (K + 1 - k) * ((K + 1).choose k : ℂ)) *
          (y : ℂ) ^ k) x = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [forwardDiff_const_mul, forwardDiff_pow_eq_zero_of_lt (Finset.mem_range.mp hk) h x,
          mul_zero]
    rw [hlow, add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- Evaluation of the $K$-fold forward difference on $(y - n)^K$. -/
theorem forwardDiff_sub_pow (K : ℕ) (h x n : ℝ) :
    forwardDiff K h (fun y ↦ ((y - n : ℝ) : ℂ) ^ K) x = (K.factorial : ℂ) * (h : ℂ) ^ K := by
  have hfun : (fun y : ℝ ↦ ((y - n : ℝ) : ℂ) ^ K) =
      fun y : ℝ ↦ (y : ℂ) ^ K +
        ∑ k ∈ Finset.range K, ((-(n : ℂ)) ^ (K - k) * (K.choose k : ℂ)) * (y : ℂ) ^ k := by
    ext y
    have hbin := add_pow (y : ℂ) (-(n : ℂ)) K
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
      mul_one, ← sub_eq_add_neg, ← Complex.ofReal_sub] at hbin
    rw [hbin]
    have hsum : (∑ k ∈ Finset.range K, (y : ℂ) ^ k * (-(n : ℂ)) ^ (K - k) * (K.choose k : ℂ)) =
        ∑ k ∈ Finset.range K, ((-(n : ℂ)) ^ (K - k) * (K.choose k : ℂ)) * (y : ℂ) ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, add_comm]
  rw [hfun, forwardDiff_add, forwardDiff_pow_self, forwardDiff_finset_sum]
  have hlow : ∑ k ∈ Finset.range K,
      forwardDiff K h (fun y ↦ ((-(n : ℂ)) ^ (K - k) * (K.choose k : ℂ)) * (y : ℂ) ^ k) x = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [forwardDiff_const_mul, forwardDiff_pow_eq_zero_of_lt (Finset.mem_range.mp hk) h x,
        mul_zero]
  rw [hlow, add_zero]

/-! ### K-th Derivative Bound on Forward Differences -/

private lemma continuousOn_of_hasDerivAt_chain {K : ℕ} {f : Fin (K + 1) → ℝ → ℂ} {x h : ℝ}
    (hderiv : ∀ m : Fin K, ∀ y : ℝ, x ≤ y → y ≤ x + (K : ℝ) * h →
      HasDerivAt (f m.castSucc) (f m.succ y) y)
    (hcont : ContinuousOn (f (Fin.last K)) (Set.Icc x (x + (K : ℝ) * h)))
    (m : Fin (K + 1)) :
    ContinuousOn (f m) (Set.Icc x (x + (K : ℝ) * h)) := by
  rcases Fin.eq_castSucc_or_eq_last m with ⟨k, rfl⟩ | rfl
  · exact fun y hy ↦ (hderiv k y hy.1 hy.2).continuousAt.continuousWithinAt
  · exact hcont

/-- Bounding $\|\Delta_h^K f(x)\|$ by $h^K \sup_{y \in [x, x + K h]} \|f^{(K)}(y)\|$ from a
$K$-step `HasDerivAt` chain on $(1, \infty)$. -/
theorem norm_forwardDiff_le_of_hasDerivAt (K : ℕ) {f : Fin (K + 1) → ℝ → ℂ} {x h B : ℝ}
    (hx : 1 < x) (hh : 0 ≤ h)
    (hderiv : ∀ m : Fin K, ∀ y : ℝ, x ≤ y → y ≤ x + (K : ℝ) * h →
      HasDerivAt (f m.castSucc) (f m.succ y) y)
    (hcont : ContinuousOn (f (Fin.last K)) (Set.Icc x (x + (K : ℝ) * h)))
    (hB : ∀ y : ℝ, x ≤ y → y ≤ x + (K : ℝ) * h → ‖f (Fin.last K) y‖ ≤ B) :
    ‖forwardDiff K h (f 0) x‖ ≤ h ^ K * B := by
  induction K generalizing x with
  | zero =>
    rw [forwardDiff_zero, pow_zero, one_mul]
    exact hB x le_rfl (by simp)
  | succ K ih =>
    rw [forwardDiff_succ]
    let g : Fin (K + 1) → ℝ → ℂ := fun m ↦ f m.succ
    have hf1_cont : ContinuousOn (f 1) (Set.Icc x (x + ((K + 1 : ℕ) : ℝ) * h)) := by
      have h1_eq : (1 : Fin (K + 2)) = (0 : Fin (K + 1)).succ := rfl
      rw [h1_eq]
      exact continuousOn_of_hasDerivAt_chain hderiv hcont (0 : Fin (K + 1)).succ
    have hdiff_eq : ∀ j ∈ Finset.range (K + 1),
        f 0 (x + (j : ℝ) * h + h) - f 0 (x + (j : ℝ) * h) =
          ∫ t in (0 : ℝ)..h, f 1 (x + t + (j : ℝ) * h) := fun j hj ↦ by
      have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hderiv_seg : ∀ t ∈ Set.uIcc (0 : ℝ) h,
          HasDerivAt (fun u : ℝ ↦ f 0 (x + u + (j : ℝ) * h)) (f 1 (x + t + (j : ℝ) * h)) t :=
        fun t ht ↦ by
        rw [Set.uIcc_of_le hh] at ht
        have h1 : x ≤ x + t + (j : ℝ) * h := by
          nlinarith [ht.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
        have hkh : (j : ℝ) * h ≤ (K : ℝ) * h :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjK) hh
        have h2 : x + t + (j : ℝ) * h ≤ x + ((K + 1 : ℕ) : ℝ) * h := by
          calc x + t + (j : ℝ) * h ≤ x + h + (K : ℝ) * h := by linarith [ht.2, hkh]
            _ = x + ((K + 1 : ℕ) : ℝ) * h := by push_cast; ring
        have hd := hderiv 0 (x + t + (j : ℝ) * h) h1 h2
        have hadd : HasDerivAt (fun u : ℝ ↦ x + u + (j : ℝ) * h) 1 t := by
          simpa using ((hasDerivAt_id t).const_add x).add_const ((j : ℝ) * h)
        have h0 : (0 : Fin (K + 1)).castSucc = 0 := rfl
        have h1' : (0 : Fin (K + 1)).succ = 1 := rfl
        rw [h0, h1'] at hd
        simpa [Function.comp_def] using hd.scomp t hadd
      have hint_seg : IntervalIntegrable (fun t : ℝ ↦ f 1 (x + t + (j : ℝ) * h)) volume 0 h := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hh]
        refine (hf1_cont.comp
          (by fun_prop : Continuous fun u : ℝ ↦ x + u + (j : ℝ) * h).continuousOn
          fun t ht ↦ ?_).integrableOn_Icc
        have hkh : (j : ℝ) * h ≤ (K : ℝ) * h :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjK) hh
        refine ⟨by nlinarith [ht.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)], ?_⟩
        calc x + t + (j : ℝ) * h ≤ x + h + (K : ℝ) * h := by linarith [ht.2, hkh]
          _ = x + ((K + 1 : ℕ) : ℝ) * h := by push_cast; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_seg hint_seg
      simp only [add_zero] at hftc
      rw [hftc]
      congr 2
      ring
    have hsum_eq : forwardDiff K h (fun y ↦ f 0 (y + h) - f 0 y) x =
        ∫ t in (0 : ℝ)..h, forwardDiff K h (f 1) (x + t) := by
      rw [forwardDiff_def]
      have hterm_eq : (∑ j ∈ Finset.range (K + 1), (-1 : ℂ) ^ (K - j) * (K.choose j : ℂ) *
            (f 0 (x + (j : ℝ) * h + h) - f 0 (x + (j : ℝ) * h))) =
          ∑ j ∈ Finset.range (K + 1), ∫ t in (0 : ℝ)..h,
            (-1 : ℂ) ^ (K - j) * (K.choose j : ℂ) * f 1 (x + t + (j : ℝ) * h) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hdiff_eq j hj, intervalIntegral.integral_const_mul]
      have hint_j : ∀ j ∈ Finset.range (K + 1), IntervalIntegrable
          (fun t : ℝ ↦ (-1 : ℂ) ^ (K - j) * (K.choose j : ℂ) * f 1 (x + t + (j : ℝ) * h))
          volume 0 h := fun j hj ↦ by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hh]
        have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        refine (ContinuousOn.const_mul (hf1_cont.comp
          (by fun_prop : Continuous fun u : ℝ ↦ x + u + (j : ℝ) * h).continuousOn
          fun t ht ↦ ?_) _).integrableOn_Icc
        have hkh : (j : ℝ) * h ≤ (K : ℝ) * h :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjK) hh
        refine ⟨by nlinarith [ht.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)], ?_⟩
        calc x + t + (j : ℝ) * h ≤ x + h + (K : ℝ) * h := by linarith [ht.2, hkh]
          _ = x + ((K + 1 : ℕ) : ℝ) * h := by push_cast; ring
      rw [hterm_eq, ← intervalIntegral.integral_finsetSum hint_j]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [forwardDiff_def]
    have hnorm_pt : ∀ t ∈ Set.Icc 0 h, ‖forwardDiff K h (f 1) (x + t)‖ ≤ h ^ K * B := by
      intro t ht
      have h1t : 1 < x + t := by linarith [ht.1]
      have hderiv_g : ∀ m : Fin K, ∀ y : ℝ, x + t ≤ y → y ≤ x + t + (K : ℝ) * h →
          HasDerivAt (g m.castSucc) (g m.succ y) y := fun m y hy1 hy2 ↦ by
        have hxy1 : x ≤ y := by linarith [ht.1]
        have hxy2 : y ≤ x + ((K + 1 : ℕ) : ℝ) * h := by
          calc y ≤ x + t + (K : ℝ) * h := hy2
            _ ≤ x + h + (K : ℝ) * h := by linarith [ht.2]
            _ = x + ((K + 1 : ℕ) : ℝ) * h := by push_cast; ring
        dsimp only [g]
        rw [Fin.succ_castSucc]
        exact hderiv m.succ y hxy1 hxy2
      have hcont_g : ContinuousOn (g (Fin.last K)) (Set.Icc (x + t) (x + t + (K : ℝ) * h)) := by
        refine hcont.mono fun y hy ↦ ⟨by linarith [ht.1, hy.1], ?_⟩
        calc y ≤ x + t + (K : ℝ) * h := hy.2
          _ ≤ x + h + (K : ℝ) * h := by linarith [ht.2]
          _ = x + ((K + 1 : ℕ) : ℝ) * h := by push_cast; ring
      have hB_g : ∀ y : ℝ, x + t ≤ y → y ≤ x + t + (K : ℝ) * h →
          ‖g (Fin.last K) y‖ ≤ B := fun y hy1 hy2 ↦ by
        refine hB y (by linarith [ht.1]) ?_
        calc y ≤ x + t + (K : ℝ) * h := hy2
          _ ≤ x + h + (K : ℝ) * h := by linarith [ht.2]
          _ = x + ((K + 1 : ℕ) : ℝ) * h := by push_cast; ring
      exact ih (f := g) h1t hderiv_g hcont_g hB_g
    rw [hsum_eq]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h)
      (C := h ^ K * B) (f := fun t ↦ forwardDiff K h (f 1) (x + t)) fun t ht ↦ by
      rw [Set.uIoc_of_le hh] at ht
      exact hnorm_pt t ⟨ht.1.le, ht.2⟩
    refine hle.trans_eq ?_
    rw [sub_zero, abs_of_nonneg hh]
    ring

/-! ### Recovering Summatory Functions from Riesz–Cesàro Sums -/

private lemma finset_Icc_one_eq_union_Ioc {M N : ℕ} (hMN : M ≤ N) :
    Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Ioc M N := by
  ext n
  simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
  omega

private lemma finset_Icc_one_disjoint_Ioc (M N : ℕ) :
    Disjoint (Finset.Icc 1 M) (Finset.Ioc M N) := by
  rw [Finset.disjoint_left]
  intro n hn1 hn2
  simp only [Finset.mem_Icc, Finset.mem_Ioc] at hn1 hn2
  omega

/-- Recovering $\sum_{1 \le n \le x} a(n)$ from the scaled $K$-fold forward difference of
`NumberTheory.cesaroSum K a` up to a short-interval tail. -/
theorem forwardDiff_cesaroSum_sub_sum_le (K : ℕ) (a : ℕ → ℂ) {x h : ℝ}
    (hx : 0 ≤ x) (hh : 0 < h) :
    ‖((K.factorial : ℂ) * (h : ℂ) ^ K)⁻¹ * forwardDiff K h (cesaroSum K a) x -
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖ ≤
      ((2 * (K : ℝ)) ^ K / (K.factorial : ℝ)) *
        ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (K : ℝ) * h⌋₊, ‖a n‖ := by
  have hsplit : ∀ j ∈ Finset.range (K + 1),
      cesaroSum K a (x + (j : ℝ) * h) =
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x + (j : ℝ) * h - (n : ℝ) : ℝ) : ℂ) ^ K) +
          ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (j : ℝ) * h⌋₊,
            a n * ((x + (j : ℝ) * h - (n : ℝ) : ℝ) : ℂ) ^ K := fun j _ ↦ by
    have hfl : ⌊x⌋₊ ≤ ⌊x + (j : ℝ) * h⌋₊ :=
      Nat.floor_mono (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hh.le))
    rw [cesaroSum_def, finset_Icc_one_eq_union_Ioc hfl,
      Finset.sum_union (finset_Icc_one_disjoint_Ioc _ _)]
  have hfd_split : forwardDiff K h (cesaroSum K a) x =
      (∑ j ∈ Finset.range (K + 1), (-1 : ℂ) ^ (K - j) * (K.choose j : ℂ) *
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x + (j : ℝ) * h - (n : ℝ) : ℝ) : ℂ) ^ K) +
      ∑ j ∈ Finset.range (K + 1), (-1 : ℂ) ^ (K - j) * (K.choose j : ℂ) *
        ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (j : ℝ) * h⌋₊,
          a n * ((x + (j : ℝ) * h - (n : ℝ) : ℝ) : ℂ) ^ K := by
    rw [forwardDiff_def]
    calc ∑ j ∈ Finset.range (K + 1),
          (-1 : ℂ) ^ (K - j) * (K.choose j : ℂ) * cesaroSum K a (x + (j : ℝ) * h)
      _ = ∑ j ∈ Finset.range (K + 1),
            ((-1 : ℂ) ^ (K - j) * (K.choose j : ℂ) *
              ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x + (j : ℝ) * h - (n : ℝ) : ℝ) : ℂ) ^ K +
            (-1 : ℂ) ^ (K - j) * (K.choose j : ℂ) *
              ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (j : ℝ) * h⌋₊,
                a n * ((x + (j : ℝ) * h - (n : ℝ) : ℝ) : ℂ) ^ K) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hsplit j hj, mul_add]
      _ = _ := Finset.sum_add_distrib
  have hmain : (∑ j ∈ Finset.range (K + 1), (-1 : ℂ) ^ (K - j) * (K.choose j : ℂ) *
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x + (j : ℝ) * h - (n : ℝ) : ℝ) : ℂ) ^ K) =
      ((K.factorial : ℂ) * (h : ℂ) ^ K) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hpow_n := forwardDiff_sub_pow K h x (n : ℝ)
    rw [forwardDiff_def] at hpow_n
    calc ∑ j ∈ Finset.range (K + 1), (-1 : ℂ) ^ (K - j) * (K.choose j : ℂ) *
          (a n * ((x + (j : ℝ) * h - (n : ℝ) : ℝ) : ℂ) ^ K)
      _ = a n * ∑ j ∈ Finset.range (K + 1),
            (-1 : ℂ) ^ (K - j) * (K.choose j : ℂ) *
              ((x + (j : ℝ) * h - (n : ℝ) : ℝ) : ℂ) ^ K := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = a n * ((K.factorial : ℂ) * (h : ℂ) ^ K) := by rw [hpow_n]
      _ = (K.factorial : ℂ) * (h : ℂ) ^ K * a n := by ring
  have hfac_ne : (K.factorial : ℂ) * (h : ℂ) ^ K ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K))
      (pow_ne_zero K (ofReal_ne_zero.mpr hh.ne'))
  rw [hfd_split, mul_add, hmain, inv_mul_cancel_left₀ hfac_ne, add_sub_cancel_left]
  rw [norm_mul, norm_inv, Complex.norm_mul, Complex.norm_natCast, Complex.norm_pow,
    Complex.norm_of_nonneg hh.le]
  have htail_bd : ‖∑ j ∈ Finset.range (K + 1), (-1 : ℂ) ^ (K - j) * (K.choose j : ℂ) *
        ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (j : ℝ) * h⌋₊,
          a n * ((x + (j : ℝ) * h - (n : ℝ) : ℝ) : ℂ) ^ K‖ ≤
      (2 : ℝ) ^ K * ((K : ℝ) ^ K * h ^ K *
        ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (K : ℝ) * h⌋₊, ‖a n‖) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range (K + 1), ‖(-1 : ℂ) ^ (K - j) * (K.choose j : ℂ) *
          ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (j : ℝ) * h⌋₊,
            a n * ((x + (j : ℝ) * h - (n : ℝ) : ℝ) : ℂ) ^ K‖
      _ ≤ ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) *
            ((K : ℝ) ^ K * h ^ K * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (K : ℝ) * h⌋₊, ‖a n‖) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
            one_mul, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hsub : Finset.Ioc ⌊x⌋₊ ⌊x + (j : ℝ) * h⌋₊ ⊆ Finset.Ioc ⌊x⌋₊ ⌊x + (K : ℝ) * h⌋₊ :=
            Finset.Ioc_subset_Ioc_right (Nat.floor_mono
              (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjK) hh.le) x))
          refine (norm_sum_le _ _).trans ?_
          calc ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (j : ℝ) * h⌋₊,
                ‖a n * ((x + (j : ℝ) * h - (n : ℝ) : ℝ) : ℂ) ^ K‖
            _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (j : ℝ) * h⌋₊,
                  ‖a n‖ * ((K : ℝ) ^ K * h ^ K) := by
                refine Finset.sum_le_sum fun n hn ↦ ?_
                rw [norm_mul, norm_pow, Complex.norm_real]
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                rw [Finset.mem_Ioc] at hn
                have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt hn.1
                have hnx : (n : ℝ) ≤ x + (j : ℝ) * h := (Nat.le_floor_iff (by positivity)).mp hn.2
                have hnonneg : 0 ≤ x + (j : ℝ) * h - (n : ℝ) := by linarith
                have hle : x + (j : ℝ) * h - (n : ℝ) ≤ (K : ℝ) * h := by
                  have hj_le : (j : ℝ) ≤ K := Nat.cast_le.mpr hjK
                  nlinarith [hh.le]
                rw [Real.norm_of_nonneg hnonneg, ← mul_pow]
                exact pow_le_pow_left₀ hnonneg hle K
            _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (K : ℝ) * h⌋₊, ‖a n‖ * ((K : ℝ) ^ K * h ^ K) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
            _ = (K : ℝ) ^ K * h ^ K * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (K : ℝ) * h⌋₊, ‖a n‖ := by
                rw [← Finset.sum_mul, mul_comm]
      _ = (∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ)) *
            ((K : ℝ) ^ K * h ^ K * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (K : ℝ) * h⌋₊, ‖a n‖) := by
          rw [Finset.sum_mul]
      _ = (2 : ℝ) ^ K * ((K : ℝ) ^ K * h ^ K *
            ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + (K : ℝ) * h⌋₊, ‖a n‖) := by
          have htwo : (∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ)) = (2 : ℝ) ^ K := by
            exact_mod_cast Nat.sum_range_choose K
          rw [htwo]
  refine (mul_le_mul_of_nonneg_left htail_bd (by positivity)).trans_eq ?_
  have hhK_ne : h ^ K ≠ 0 := pow_ne_zero K hh.ne'
  have hKfac_ne : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
  rw [mul_pow]
  field_simp [hhK_ne, hKfac_ne]

/-! ### Hankel Polynomial-Logarithm Forward-Difference Asymptotics -/

private def iterDerivTerm (a₀ : ℕ) (z₀ : ℂ) : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => iterDerivTerm a₀ z₀ m 0 * ((a₀ - m : ℕ) : ℂ)
  | m + 1, r + 1 =>
      iterDerivTerm a₀ z₀ m (r + 1) * ((a₀ - m : ℕ) : ℂ) +
        iterDerivTerm a₀ z₀ m r * (z₀ - (r : ℂ))

private lemma iterDerivTerm_eq_zero_of_lt (a₀ : ℕ) (z₀ : ℂ) :
    ∀ m r : ℕ, m < r → iterDerivTerm a₀ z₀ m r = 0
  | 0, _ + 1, _ => rfl
  | m + 1, r + 1, hlt => by
    have h1 : m < r + 1 := Nat.lt_trans (Nat.lt_of_succ_lt_succ hlt) (Nat.lt_succ_self r)
    have h2 : m < r := Nat.lt_of_succ_lt_succ hlt
    simp [iterDerivTerm, iterDerivTerm_eq_zero_of_lt a₀ z₀ m (r + 1) h1,
      iterDerivTerm_eq_zero_of_lt a₀ z₀ m r h2]

private lemma prod_range_sub_eq_factorial : ∀ n : ℕ, ∏ i ∈ Finset.range n, (n - i) = n.factorial
  | 0 => rfl
  | n + 1 => by
    rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ, mul_comm]
    congr 1
    refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans (prod_range_sub_eq_factorial n)
    omega

private lemma iterDerivTerm_zero_right (a₀ : ℕ) (z₀ : ℂ) :
    ∀ m : ℕ, iterDerivTerm a₀ z₀ m 0 = ∏ i ∈ Finset.range m, ((a₀ - i : ℕ) : ℂ)
  | 0 => rfl
  | m + 1 => by
    rw [iterDerivTerm, iterDerivTerm_zero_right a₀ z₀ m, Finset.prod_range_succ]

private lemma iterDerivTerm_succ_zero_top (K : ℕ) (z₀ : ℂ) :
    iterDerivTerm (K + 1) z₀ K 0 = ((K + 1).factorial : ℂ) := by
  rw [iterDerivTerm_zero_right, ← Nat.cast_prod]
  have hprod : ∏ i ∈ Finset.range K, (K + 1 - i) =
      ∏ i ∈ Finset.range (K + 1), (K + 1 - i) := by
    rw [Finset.prod_range_succ, show K + 1 - K = 1 by omega, mul_one]
  rw [hprod, prod_range_sub_eq_factorial (K + 1)]

private lemma hasDerivAt_natPow_mul_log_cpow (a : ℕ) (ha : 1 ≤ a) (b : ℂ) {y : ℝ} (hy : 1 < y) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ a * ((Real.log t : ℝ) : ℂ) ^ b)
      ((a : ℂ) * (y : ℂ) ^ (a - 1) * ((Real.log y : ℝ) : ℂ) ^ b +
        b * (y : ℂ) ^ (a - 1) * ((Real.log y : ℝ) : ℂ) ^ (b - 1)) y := by
  have hy0 : (0 : ℝ) < y := zero_lt_one.trans hy
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
  have hpow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ a) ((a : ℂ) * (y : ℂ) ^ (a - 1)) y := by
    simpa using (hasDerivAt_pow a (y : ℂ)).comp_ofReal
  have hslit : ((Real.log y : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr (Real.log_pos hy)
  have hcpow : HasDerivAt (fun z : ℂ ↦ z ^ b) (b * ((Real.log y : ℝ) : ℂ) ^ (b - 1))
      ((Real.log y : ℝ) : ℂ) :=
    (Complex.hasStrictDerivAt_cpow_const hslit).hasDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ ((Real.log t : ℝ) : ℂ) ^ b)
      (b * ((Real.log y : ℝ) : ℂ) ^ (b - 1) * ((y⁻¹ : ℝ) : ℂ)) y := by
    simpa [Function.comp_def, Complex.real_smul, mul_comm] using
      hcpow.comp_ofReal.scomp y (Real.hasDerivAt_log hy0.ne')
  refine (hpow.mul hcomp).congr_deriv ?_
  have hpow_mul : (y : ℂ) ^ a * ((y⁻¹ : ℝ) : ℂ) = (y : ℂ) ^ (a - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    rw [Nat.succ_sub_one, pow_succ, Complex.ofReal_inv, mul_assoc, mul_inv_cancel₀ hy_ne, mul_one]
  calc (a : ℂ) * (y : ℂ) ^ (a - 1) * ((Real.log y : ℝ) : ℂ) ^ b +
        (y : ℂ) ^ a * (b * ((Real.log y : ℝ) : ℂ) ^ (b - 1) * ((y⁻¹ : ℝ) : ℂ))
    _ = (a : ℂ) * (y : ℂ) ^ (a - 1) * ((Real.log y : ℝ) : ℂ) ^ b +
          b * ((y : ℂ) ^ a * ((y⁻¹ : ℝ) : ℂ)) * ((Real.log y : ℝ) : ℂ) ^ (b - 1) := by ring
    _ = _ := by rw [hpow_mul]

private def hankelIterDeriv (a₀ : ℕ) (z₀ : ℂ) (m : ℕ) (y : ℝ) : ℂ :=
  ∑ r ∈ Finset.range (m + 1),
    iterDerivTerm a₀ z₀ m r * (y : ℂ) ^ (a₀ - m) * ((Real.log y : ℝ) : ℂ) ^ (z₀ - (r : ℂ))

private lemma hasDerivAt_hankelIterDeriv {a₀ m : ℕ} (hm : m < a₀) (z₀ : ℂ) {y : ℝ}
    (hy : 1 < y) :
    HasDerivAt (hankelIterDeriv a₀ z₀ m) (hankelIterDeriv a₀ z₀ (m + 1) y) y := by
  have ha : 1 ≤ a₀ - m := by omega
  have hterm : ∀ r ∈ Finset.range (m + 1),
      HasDerivAt (fun t : ℝ ↦ iterDerivTerm a₀ z₀ m r *
          ((t : ℂ) ^ (a₀ - m) * ((Real.log t : ℝ) : ℂ) ^ (z₀ - (r : ℂ))))
        (iterDerivTerm a₀ z₀ m r *
          (((a₀ - m : ℕ) : ℂ) * (y : ℂ) ^ (a₀ - m - 1) * ((Real.log y : ℝ) : ℂ) ^ (z₀ - (r : ℂ)) +
            (z₀ - (r : ℂ)) * (y : ℂ) ^ (a₀ - m - 1) *
              ((Real.log y : ℝ) : ℂ) ^ (z₀ - (r : ℂ) - 1))) y := fun r _ ↦
    (hasDerivAt_natPow_mul_log_cpow (a₀ - m) ha (z₀ - (r : ℂ)) hy).const_mul _
  have hsum : HasDerivAt (hankelIterDeriv a₀ z₀ m) (∑ r ∈ Finset.range (m + 1),
      iterDerivTerm a₀ z₀ m r *
        (((a₀ - m : ℕ) : ℂ) * (y : ℂ) ^ (a₀ - m - 1) * ((Real.log y : ℝ) : ℂ) ^ (z₀ - (r : ℂ)) +
          (z₀ - (r : ℂ)) * (y : ℂ) ^ (a₀ - m - 1) *
            ((Real.log y : ℝ) : ℂ) ^ (z₀ - (r : ℂ) - 1))) y := by
    have heq : hankelIterDeriv a₀ z₀ m = fun t : ℝ ↦ ∑ r ∈ Finset.range (m + 1),
        iterDerivTerm a₀ z₀ m r *
          ((t : ℂ) ^ (a₀ - m) * ((Real.log t : ℝ) : ℂ) ^ (z₀ - (r : ℂ))) := by
      ext t
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [heq]
    exact HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  let A : ℕ → ℂ := fun r ↦
    (y : ℂ) ^ (a₀ - (m + 1)) * ((Real.log y : ℝ) : ℂ) ^ (z₀ - (r : ℂ))
  have hA : (∑ r ∈ Finset.range (m + 1), iterDerivTerm a₀ z₀ m r *
      (((a₀ - m : ℕ) : ℂ) * (y : ℂ) ^ (a₀ - m - 1) * ((Real.log y : ℝ) : ℂ) ^ (z₀ - (r : ℂ)) +
        (z₀ - (r : ℂ)) * (y : ℂ) ^ (a₀ - m - 1) *
          ((Real.log y : ℝ) : ℂ) ^ (z₀ - (r : ℂ) - 1))) =
      (∑ r ∈ Finset.range (m + 1),
        iterDerivTerm a₀ z₀ m r * ((a₀ - m : ℕ) : ℂ) * A r) +
      ∑ r ∈ Finset.range (m + 1),
        iterDerivTerm a₀ z₀ m r * (z₀ - (r : ℂ)) * A (r + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [A]
    have hexp : a₀ - m - 1 = a₀ - (m + 1) := by omega
    have hlogexp : z₀ - (r : ℂ) - 1 = z₀ - ((r + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hexp, hlogexp]
    ring
  have hs1 : (∑ r ∈ Finset.range (m + 1), iterDerivTerm a₀ z₀ m r * ((a₀ - m : ℕ) : ℂ) * A r) =
      ∑ r ∈ Finset.range (m + 2), iterDerivTerm a₀ z₀ m r * ((a₀ - m : ℕ) : ℂ) * A r := by
    symm
    rw [Finset.sum_range_succ, iterDerivTerm_eq_zero_of_lt a₀ z₀ m (m + 1) (Nat.lt_succ_self m),
      zero_mul, zero_mul, add_zero]
  let g2 : ℕ → ℂ := fun r ↦
    if r = 0 then 0 else iterDerivTerm a₀ z₀ m (r - 1) * (z₀ - ((r - 1 : ℕ) : ℂ)) * A r
  have hs2 : (∑ r ∈ Finset.range (m + 1), iterDerivTerm a₀ z₀ m r * (z₀ - (r : ℂ)) * A (r + 1)) =
      ∑ r ∈ Finset.range (m + 2), g2 r := by
    symm
    rw [Finset.sum_range_succ' g2 (m + 1)]
    simp [g2]
  rw [hA, hs1, hs2, ← Finset.sum_add_distrib, hankelIterDeriv]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rcases r with _ | r
  · simp [g2, iterDerivTerm, A]; ring
  · simp only [g2, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, iterDerivTerm, A]
    ring

private lemma continuousOn_hankelIterDeriv (a₀ m : ℕ) (z₀ : ℂ) {s : Set ℝ}
    (hs : ∀ y ∈ s, 1 < y) :
    ContinuousOn (hankelIterDeriv a₀ z₀ m) s := by
  refine continuousOn_finsetSum _ fun r _ ↦ ?_
  refine (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow _)).mul ?_
  refine (Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun y hy ↦
    (zero_lt_one.trans (hs y hy)).ne')).cpow_const fun y hy ↦ ?_
  exact Complex.ofReal_mem_slitPlane.mpr (Real.log_pos (hs y hy))

private lemma exp_two_bounds {x h : ℝ} {K : ℕ} (hx : Real.exp 2 ≤ x)
    (hKh : (K : ℝ) * h ≤ x) :
    1 < x ∧ 2 ≤ Real.log x ∧ 1 ≤ Real.log x ∧ 0 < Real.log x ∧
      ∀ y ∈ Set.Icc x (x + (K : ℝ) * h),
        1 < y ∧ y ≤ 2 * x ∧ Real.log x ≤ Real.log y ∧ 1 ≤ Real.log y ∧
          Real.log y ≤ 2 * Real.log x := by
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr two_pos).trans_le hx
  have hlogx : 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hx
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp zero_lt_two]
    linarith [Real.exp_one_gt_d9]
  refine ⟨hx1, hlogx, by linarith, by linarith, fun y hy ↦ ?_⟩
  have hy1 : 1 < y := hx1.trans_le hy.1
  have hy2 : y ≤ 2 * x := by linarith [hy.2]
  have hlogy1 : Real.log x ≤ Real.log y := Real.log_le_log (zero_lt_one.trans hx1) hy.1
  have hlogy2 : Real.log y ≤ 2 * Real.log x := by
    have h1 : Real.log y ≤ Real.log (2 * x) := Real.log_le_log (zero_lt_one.trans hy1) hy2
    rw [Real.log_mul two_ne_zero (zero_lt_one.trans hx1).ne'] at h1
    linarith
  exact ⟨hy1, hy2, hlogy1, by linarith, hlogy2⟩

private lemma rpow_le_max_one_two_rpow_mul {a b : ℝ} (ha : 0 < a) (hb : a ≤ b)
    (hb2 : b ≤ 2 * a) (s : ℝ) :
    b ^ s ≤ max 1 ((2 : ℝ) ^ s) * a ^ s := by
  have ha_nn : 0 ≤ a := ha.le
  rcases le_total 0 s with hs | hs
  · have h1 : b ^ s ≤ (2 * a) ^ s := Real.rpow_le_rpow (ha_nn.trans hb) hb2 hs
    rw [Real.mul_rpow two_pos.le ha_nn] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ha_nn s))
  · have h1 : b ^ s ≤ a ^ s := Real.rpow_le_rpow_of_nonpos ha hb hs
    calc b ^ s ≤ 1 * a ^ s := by simpa using h1
      _ ≤ max 1 ((2 : ℝ) ^ s) * a ^ s :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha_nn s)

/-- Leading asymptotic of $(h^K)^{-1} \Delta_h^K \bigl(y^{K+1} (\log y)^{w-1}\bigr)$. -/
theorem exists_norm_forwardDiff_hankelPoly_sub_le (K : ℕ) (w : ℂ) :
    ∃ C > (0 : ℝ), ∀ x h : ℝ, Real.exp 2 ≤ x → 0 < h → (K : ℝ) * h ≤ x * (Real.log x)⁻¹ →
      ‖((h : ℂ) ^ K)⁻¹ *
          forwardDiff K h (fun y ↦ (y : ℂ) ^ (K + 1) * ((Real.log y : ℝ) : ℂ) ^ (w - 1)) x -
        ((K + 1).factorial : ℂ) * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1)‖ ≤
        C * x * (Real.log x) ^ (w.re - 2) := by
  let M₁ : ℝ := (1 + ‖w - 1‖) * max 1 ((2 : ℝ) ^ (w.re - 1))
  let M₂ : ℝ := 2 * max 1 ((2 : ℝ) ^ (w.re - 2)) *
    ∑ r ∈ Finset.range K, ‖iterDerivTerm (K + 1) (w - 1) K (r + 1)‖
  let C : ℝ := ((K + 1).factorial : ℝ) * M₁ + M₂ + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun x h hx hh hKh ↦ ?_⟩
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr two_pos).trans_le hx
  have hlogx_ge2 : 2 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hx
  have hKh_le : (K : ℝ) * h ≤ x := by
    have hinv_le : (Real.log x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact hKh.trans (mul_le_of_le_one_right (zero_lt_one.trans hx1).le hinv_le)
  obtain ⟨-, -, hlogx_ge1, hlogx_pos, hy_facts⟩ := exp_two_bounds hx hKh_le
  let Ax : ℂ := (K + 1 : ℂ) * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1)
  let fSub : Fin (K + 1) → ℝ → ℂ := fun m y ↦
    hankelIterDeriv (K + 1) (w - 1) m.1 y -
      Ax * (∏ i ∈ Finset.range m.1, ((K - i : ℕ) : ℂ)) * ((y - x : ℝ) : ℂ) ^ (K - m.1)
  have hfSub0 : fSub 0 = fun y : ℝ ↦
      (y : ℂ) ^ (K + 1) * ((Real.log y : ℝ) : ℂ) ^ (w - 1) - Ax * ((y - x : ℝ) : ℂ) ^ K := by
    ext y
    simp [fSub, hankelIterDeriv, iterDerivTerm]
  have hp_eq : ((h : ℂ) ^ K)⁻¹ * forwardDiff K h (fun y ↦ Ax * ((y - x : ℝ) : ℂ) ^ K) x =
      ((K + 1).factorial : ℂ) * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1) := by
    rw [forwardDiff_const_mul, forwardDiff_sub_pow]
    have hhK_ne : (h : ℂ) ^ K ≠ 0 := pow_ne_zero K (Complex.ofReal_ne_zero.mpr hh.ne')
    calc ((h : ℂ) ^ K)⁻¹ * (Ax * ((K.factorial : ℂ) * (h : ℂ) ^ K))
      _ = ((K + 1 : ℂ) * (K.factorial : ℂ)) * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1) *
            (((h : ℂ) ^ K)⁻¹ * (h : ℂ) ^ K) := by dsimp only [Ax]; ring
      _ = ((K + 1).factorial : ℂ) * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1) := by
          rw [inv_mul_cancel₀ hhK_ne, mul_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
            Nat.cast_one]
  have hfd_sub : ((h : ℂ) ^ K)⁻¹ *
        forwardDiff K h (fun y ↦ (y : ℂ) ^ (K + 1) * ((Real.log y : ℝ) : ℂ) ^ (w - 1)) x -
      ((K + 1).factorial : ℂ) * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1) =
      ((h : ℂ) ^ K)⁻¹ * forwardDiff K h (fSub 0) x := by
    rw [← hp_eq, ← mul_sub, ← forwardDiff_sub, hfSub0]
  have hderiv : ∀ m : Fin K, ∀ y : ℝ, x ≤ y → y ≤ x + (K : ℝ) * h →
      HasDerivAt (fSub m.castSucc) (fSub m.succ y) y := fun m y hy1 _ ↦ by
    have hy_gt1 : 1 < y := hx1.trans_le hy1
    have h1 := hasDerivAt_hankelIterDeriv (Nat.lt_succ_of_lt m.isLt) (w - 1) hy_gt1
    have hsub_pow : HasDerivAt (fun t : ℝ ↦ ((t - x : ℝ) : ℂ) ^ (K - m.1))
        (((K - m.1 : ℕ) : ℂ) * ((y - x : ℝ) : ℂ) ^ (K - m.1 - 1)) y := by
      simpa [Function.comp_def, Complex.real_smul] using
        ((hasDerivAt_pow (K - m.1) ((y - x : ℝ) : ℂ)).comp_ofReal).scomp y
          ((hasDerivAt_id y).sub_const x)
    have h2 : HasDerivAt (fun t : ℝ ↦
          Ax * (∏ i ∈ Finset.range m.1, ((K - i : ℕ) : ℂ)) * ((t - x : ℝ) : ℂ) ^ (K - m.1))
        (Ax * (∏ i ∈ Finset.range (m.1 + 1), ((K - i : ℕ) : ℂ)) *
          ((y - x : ℝ) : ℂ) ^ (K - (m.1 + 1))) y := by
      refine (hsub_pow.const_mul _).congr_deriv ?_
      rw [Finset.prod_range_succ, show K - m.1 - 1 = K - (m.1 + 1) by omega]
      ring
    exact h1.sub h2
  have hcont : ContinuousOn (fSub (Fin.last K)) (Set.Icc x (x + (K : ℝ) * h)) := by
    refine (continuousOn_hankelIterDeriv (K + 1) K (w - 1) fun y hy ↦ (hy_facts y hy).1).sub ?_
    simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one]
    exact continuousOn_const
  have hB : ∀ y : ℝ, x ≤ y → y ≤ x + (K : ℝ) * h →
      ‖fSub (Fin.last K) y‖ ≤ C * x * (Real.log x) ^ (w.re - 2) := fun y hy1 hy2 ↦ by
    obtain ⟨hy_gt1, hy_le2x, hlogy_ge, hlogy_ge1, hlogy_le⟩ := hy_facts y ⟨hy1, hy2⟩
    have hlast : fSub (Fin.last K) y =
        ((K + 1).factorial : ℂ) * ((y : ℂ) * ((Real.log y : ℝ) : ℂ) ^ (w - 1) -
          (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1)) +
        ∑ r ∈ Finset.range K, iterDerivTerm (K + 1) (w - 1) K (r + 1) * (y : ℂ) *
          ((Real.log y : ℝ) : ℂ) ^ (w - 1 - ((r + 1 : ℕ) : ℂ)) := by
      dsimp only [fSub]
      simp only [Fin.val_last, hankelIterDeriv, Nat.sub_self, pow_zero, mul_one]
      have hk1 : K + 1 - K = 1 := by omega
      simp_rw [hk1, pow_one]
      rw [Finset.sum_range_succ', Nat.cast_zero, sub_zero, iterDerivTerm_succ_zero_top,
        ← Nat.cast_prod, prod_range_sub_eq_factorial K]
      have hfac_eq : Ax * (K.factorial : ℂ) =
          ((K + 1).factorial : ℂ) * (x : ℂ) * ((Real.log x : ℝ) : ℂ) ^ (w - 1) := by
        dsimp only [Ax]; rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
      rw [hfac_eq]
      ring
    let g : ℝ → ℂ := fun t ↦ (t : ℂ) * ((Real.log t : ℝ) : ℂ) ^ (w - 1)
    let gp : ℝ → ℂ := fun t ↦
      ((Real.log t : ℝ) : ℂ) ^ (w - 1) + (w - 1) * ((Real.log t : ℝ) : ℂ) ^ (w - 2)
    have hmvt_bd : ‖g y - g x‖ ≤ M₁ * x * (Real.log x) ^ (w.re - 2) := by
      have hg_deriv : ∀ t ∈ Set.Icc x y, HasDerivWithinAt g (gp t) (Set.Icc x y) t :=
        fun t ht ↦ by
        have ht1 : 1 < t := hx1.trans_le ht.1
        have hd := hasDerivAt_natPow_mul_log_cpow 1 le_rfl (w - 1) ht1
        simp only [Nat.sub_self, pow_zero, pow_one, Nat.cast_one, one_mul, mul_one] at hd
        rw [show w - 1 - 1 = w - 2 by ring] at hd
        exact hd.hasDerivWithinAt
      have hgp_bd : ∀ t ∈ Set.Icc x y, ‖gp t‖ ≤ M₁ * (Real.log x) ^ (w.re - 1) := fun t ht ↦ by
        obtain ⟨ht1, -, hlogt_ge, hlogt_ge1, hlogt_le⟩ := hy_facts t ⟨ht.1, ht.2.trans hy2⟩
        have hlogt_pos : 0 < Real.log t := Real.log_pos ht1
        have hn1 : ‖((Real.log t : ℝ) : ℂ) ^ (w - 1)‖ ≤
            max 1 ((2 : ℝ) ^ (w.re - 1)) * (Real.log x) ^ (w.re - 1) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hlogt_pos, Complex.sub_re, Complex.one_re]
          exact rpow_le_max_one_two_rpow_mul hlogx_pos hlogt_ge hlogt_le (w.re - 1)
        have hn2 : ‖(w - 1) * ((Real.log t : ℝ) : ℂ) ^ (w - 2)‖ ≤
            ‖w - 1‖ * (max 1 ((2 : ℝ) ^ (w.re - 1)) * (Real.log x) ^ (w.re - 1)) := by
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hlogt_pos, Complex.sub_re]
          have hre2 : (2 : ℂ).re = 2 := rfl
          rw [hre2]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact (Real.rpow_le_rpow_of_exponent_le hlogt_ge1
            (by linarith : w.re - 2 ≤ w.re - 1)).trans
            (rpow_le_max_one_two_rpow_mul hlogx_pos hlogt_ge hlogt_le (w.re - 1))
        refine (norm_add_le _ _).trans ((add_le_add hn1 hn2).trans_eq ?_)
        dsimp only [M₁]; ring
      have hmvt := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hgp_bd
        (Set.left_mem_Icc.mpr hy1) (Set.right_mem_Icc.mpr hy1)
      have hyx_bd : ‖y - x‖ ≤ x * (Real.log x)⁻¹ := by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr hy1)]
        exact (sub_le_iff_le_add'.mpr hy2).trans hKh
      refine hmvt.trans ((mul_le_mul_of_nonneg_left hyx_bd (by positivity)).trans_eq ?_)
      have hrpow_inv :
          (Real.log x) ^ (w.re - 1) * (Real.log x)⁻¹ = (Real.log x) ^ (w.re - 2) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hlogx_pos]
        ring_nf
      calc M₁ * (Real.log x) ^ (w.re - 1) * (x * (Real.log x)⁻¹)
        _ = M₁ * x * ((Real.log x) ^ (w.re - 1) * (Real.log x)⁻¹) := by ring
        _ = M₁ * x * (Real.log x) ^ (w.re - 2) := by rw [hrpow_inv]
    have htail_bd : ‖∑ r ∈ Finset.range K, iterDerivTerm (K + 1) (w - 1) K (r + 1) * (y : ℂ) *
          ((Real.log y : ℝ) : ℂ) ^ (w - 1 - ((r + 1 : ℕ) : ℂ))‖ ≤
        M₂ * x * (Real.log x) ^ (w.re - 2) := by
      refine (norm_sum_le _ _).trans ?_
      have hlogy_pos : 0 < Real.log y := Real.log_pos hy_gt1
      have hterm : ∀ r ∈ Finset.range K,
          ‖iterDerivTerm (K + 1) (w - 1) K (r + 1) * (y : ℂ) *
              ((Real.log y : ℝ) : ℂ) ^ (w - 1 - ((r + 1 : ℕ) : ℂ))‖ ≤
            ‖iterDerivTerm (K + 1) (w - 1) K (r + 1)‖ *
              (2 * max 1 ((2 : ℝ) ^ (w.re - 2)) * x * (Real.log x) ^ (w.re - 2)) :=
        fun r _ ↦ by
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg (zero_lt_one.trans hy_gt1).le,
          Complex.norm_cpow_eq_rpow_re_of_pos hlogy_pos, mul_assoc]
        have hre_le : (w - 1 - ((r + 1 : ℕ) : ℂ)).re ≤ w.re - 2 := by
          rw [Complex.sub_re, Complex.sub_re, Complex.one_re, Complex.natCast_re, Nat.cast_add,
            Nat.cast_one]
          linarith [Nat.cast_nonneg (α := ℝ) r]
        have hlog_bd : (Real.log y) ^ (w - 1 - ((r + 1 : ℕ) : ℂ)).re ≤
            max 1 ((2 : ℝ) ^ (w.re - 2)) * (Real.log x) ^ (w.re - 2) :=
          (Real.rpow_le_rpow_of_exponent_le hlogy_ge1 hre_le).trans
            (rpow_le_max_one_two_rpow_mul hlogx_pos hlogy_ge hlogy_le (w.re - 2))
        have hmul := mul_le_mul hy_le2x hlog_bd (Real.rpow_nonneg hlogy_pos.le _) (by positivity)
        refine (mul_le_mul_of_nonneg_left hmul (norm_nonneg _)).trans_eq ?_
        ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      dsimp only [M₂]
      exact le_of_eq (by ring)
    rw [hlast]
    refine (norm_add_le _ _).trans ?_
    have hmain_bd : ‖((K + 1).factorial : ℂ) * (g y - g x)‖ ≤
        ((K + 1).factorial : ℝ) * M₁ * x * (Real.log x) ^ (w.re - 2) := by
      rw [norm_mul, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left hmvt_bd (Nat.cast_nonneg _)).trans_eq (by ring)
    have h1_nonneg : 0 ≤ 1 * x * (Real.log x) ^ (w.re - 2) := by positivity
    calc ‖((K + 1).factorial : ℂ) * (g y - g x)‖ +
          ‖∑ r ∈ Finset.range K, iterDerivTerm (K + 1) (w - 1) K (r + 1) * (y : ℂ) *
            ((Real.log y : ℝ) : ℂ) ^ (w - 1 - ((r + 1 : ℕ) : ℂ))‖
      _ ≤ ((K + 1).factorial : ℝ) * M₁ * x * (Real.log x) ^ (w.re - 2) +
            M₂ * x * (Real.log x) ^ (w.re - 2) + 1 * x * (Real.log x) ^ (w.re - 2) := by
          linarith [hmain_bd, htail_bd, h1_nonneg]
      _ = C * x * (Real.log x) ^ (w.re - 2) := by dsimp only [C]; ring
  rw [hfd_sub, norm_mul, norm_inv, Complex.norm_pow, Complex.norm_of_nonneg hh.le]
  have hle := norm_forwardDiff_le_of_hasDerivAt K hx1 hh.le hderiv hcont hB
  have hhK_ne : h ^ K ≠ 0 := pow_ne_zero K hh.ne'
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
  rw [← mul_assoc, inv_mul_cancel₀ hhK_ne, one_mul]

/-- Tail bound for $(h^K)^{-1} \Delta_h^K \bigl(y^{K+1} (\log y)^z\bigr)$. -/
theorem exists_norm_forwardDiff_hankelPoly_tail_le (K : ℕ) (z : ℂ) :
    ∃ C > (0 : ℝ), ∀ x h : ℝ, Real.exp 2 ≤ x → 0 < h → (K : ℝ) * h ≤ x →
      ‖((h : ℂ) ^ K)⁻¹ *
          forwardDiff K h (fun y ↦ (y : ℂ) ^ (K + 1) * ((Real.log y : ℝ) : ℂ) ^ z) x‖ ≤
        C * x * (Real.log x) ^ z.re := by
  let C : ℝ := 2 * max 1 ((2 : ℝ) ^ z.re) *
    (∑ r ∈ Finset.range (K + 1), ‖iterDerivTerm (K + 1) z K r‖) + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun x h hx hh hKh ↦ ?_⟩
  obtain ⟨hx1, -, -, hlogx_pos, hy_facts⟩ := exp_two_bounds hx hKh
  let f : Fin (K + 1) → ℝ → ℂ := fun m y ↦ hankelIterDeriv (K + 1) z m.1 y
  have hf0 : f 0 = fun y : ℝ ↦ (y : ℂ) ^ (K + 1) * ((Real.log y : ℝ) : ℂ) ^ z := by
    ext y
    simp [f, hankelIterDeriv, iterDerivTerm]
  have hderiv : ∀ m : Fin K, ∀ y : ℝ, x ≤ y → y ≤ x + (K : ℝ) * h →
      HasDerivAt (f m.castSucc) (f m.succ y) y := fun m y hy1 _ ↦
    hasDerivAt_hankelIterDeriv (Nat.lt_succ_of_lt m.isLt) z (hx1.trans_le hy1)
  have hcont : ContinuousOn (f (Fin.last K)) (Set.Icc x (x + (K : ℝ) * h)) :=
    continuousOn_hankelIterDeriv (K + 1) K z fun y hy ↦ (hy_facts y hy).1
  have hB : ∀ y : ℝ, x ≤ y → y ≤ x + (K : ℝ) * h →
      ‖f (Fin.last K) y‖ ≤ C * x * (Real.log x) ^ z.re := fun y hy1 hy2 ↦ by
    obtain ⟨hy_gt1, hy_le2x, hlogy_ge, hlogy_ge1, hlogy_le⟩ := hy_facts y ⟨hy1, hy2⟩
    have hlogy_pos : 0 < Real.log y := Real.log_pos hy_gt1
    dsimp only [f, hankelIterDeriv]
    have hk1 : K + 1 - K = 1 := by omega
    simp only [Fin.val_last]
    simp_rw [hk1, pow_one]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ r ∈ Finset.range (K + 1),
        ‖iterDerivTerm (K + 1) z K r * (y : ℂ) * ((Real.log y : ℝ) : ℂ) ^ (z - (r : ℂ))‖ ≤
          ‖iterDerivTerm (K + 1) z K r‖ *
            (2 * max 1 ((2 : ℝ) ^ z.re) * x * (Real.log x) ^ z.re) := fun r _ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (zero_lt_one.trans hy_gt1).le,
        Complex.norm_cpow_eq_rpow_re_of_pos hlogy_pos, mul_assoc]
      have hre_le : (z - (r : ℂ)).re ≤ z.re := by
        rw [Complex.sub_re, Complex.natCast_re]
        linarith [Nat.cast_nonneg (α := ℝ) r]
      have hlog_bd : (Real.log y) ^ (z - (r : ℂ)).re ≤
          max 1 ((2 : ℝ) ^ z.re) * (Real.log x) ^ z.re :=
        (Real.rpow_le_rpow_of_exponent_le hlogy_ge1 hre_le).trans
          (rpow_le_max_one_two_rpow_mul hlogx_pos hlogy_ge hlogy_le z.re)
      have hmul := mul_le_mul hy_le2x hlog_bd (Real.rpow_nonneg hlogy_pos.le _) (by positivity)
      refine (mul_le_mul_of_nonneg_left hmul (norm_nonneg _)).trans_eq ?_
      ring
    have h1_nonneg : 0 ≤ 1 * x * (Real.log x) ^ z.re := by positivity
    calc ∑ r ∈ Finset.range (K + 1),
          ‖iterDerivTerm (K + 1) z K r * (y : ℂ) * ((Real.log y : ℝ) : ℂ) ^ (z - (r : ℂ))‖
      _ ≤ ∑ r ∈ Finset.range (K + 1), ‖iterDerivTerm (K + 1) z K r‖ *
            (2 * max 1 ((2 : ℝ) ^ z.re) * x * (Real.log x) ^ z.re) :=
          Finset.sum_le_sum hterm
      _ = (2 * max 1 ((2 : ℝ) ^ z.re) *
            ∑ r ∈ Finset.range (K + 1), ‖iterDerivTerm (K + 1) z K r‖) *
            x * (Real.log x) ^ z.re := by
          rw [← Finset.sum_mul]; ring
      _ ≤ C * x * (Real.log x) ^ z.re := by
          dsimp only [C]; linarith [h1_nonneg]
  rw [← hf0, norm_mul, norm_inv, Complex.norm_pow, Complex.norm_of_nonneg hh.le]
  have hle := norm_forwardDiff_le_of_hasDerivAt K hx1 hh.le hderiv hcont hB
  have hhK_ne : h ^ K ≠ 0 := pow_ne_zero K hh.ne'
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
  rw [← mul_assoc, inv_mul_cancel₀ hhK_ne, one_mul]

end NumberTheory
