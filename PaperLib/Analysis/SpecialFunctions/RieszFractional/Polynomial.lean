/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import PaperLib.Analysis.SpecialFunctions.RieszFractional.Basic

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Shifted Monomials, Polynomial Expansions, and Injectivity of Riesz–Caputo Derivatives

Establishes exact closed-form evaluations and injectivity of the symmetric and asymmetric
Riesz–Caputo fractional derivatives `MeasureTheory.rieszCaputoDeriv` on real polynomials
`Polynomial ℝ`.

## Main definitions

* `MeasureTheory.rieszCaputoPoly`: polynomial operator representing the symmetric Riesz–Caputo
  derivative $D_{l_f, l_f}^\alpha$ on $\mathbb{R}[X]$.

## Main results

* `MeasureTheory.integral_Ioo_sub_rpow_mul_sub_pow`,
  `MeasureTheory.integral_Ioo_rpow_mul_sub_pow`, `MeasureTheory.rieszCaputoDeriv_sub_pow_succ`:
  exact shifted-monomial left and right singular integrals and evaluation on $(s - x)^{k + 1}$.
* `MeasureTheory.rieszCaputoDeriv_poly_eq_sum`, `MeasureTheory.rieszCaputoDeriv_poly_symmetric`,
  `MeasureTheory.rieszCaputoPoly_eval`, `MeasureTheory.rieszCaputoDeriv_cube`: asymmetric Taylor
  expansion, symmetric odd-derivative reduction, pointwise operator evaluation, and the cubic
  benchmark evaluation.
* `MeasureTheory.rieszCaputoDeriv_poly_eq_zero_iff`,
  `MeasureTheory.rieszCaputoDeriv_poly_eq_zero_of_eval_zero_iff`,
  `MeasureTheory.eq_of_rieszCaputoDeriv_poly_eq`: kernel characterization ($p' = 0$), anchored
  injectivity, and uniqueness of polynomial solutions.

## References

* K. Diethelm, *The Analysis of Fractional Differential Equations*, Springer, Berlin, 2010,
  `doi:10.1007/978-3-642-14574-2`.
* Y. Zhou, *Basic Theory of Fractional Differential Equations*, World Scientific, Singapore, 2013,
  `doi:10.1142/9069`.
* C. Li and M. Cai, *Theory and Numerical Approximations of Fractional Integrals and Derivatives*,
  SIAM, Philadelphia, PA, 2019, `doi:10.1137/1.9781611975888`.
* Q. Yang, F. Liu, and I. Turner, *Numerical methods for fractional partial differential equations
  with Riesz space fractional derivatives*, *Appl. Math. Model.* **34** (2009), no. 1, 200–218,
  `doi:10.1016/j.apm.2009.04.006`.
* O. P. Agrawal, *Fractional variational calculus in terms of Riesz fractional derivatives*,
  *J. Phys. A: Math. Theor.* **40** (2007), no. 24, 6287–6303,
  `doi:10.1088/1751-8113/40/24/003`.
* G. S. F. Frederico and D. F. M. Torres, *Fractional Noether's theorem in the Riesz–Caputo sense*,
  *Appl. Math. Comput.* **217** (2010), no. 3, 1023–1033, `doi:10.1016/j.amc.2010.01.100`.
* P. Graczyk, J.-J. Loeb, I. A. López P., A. Nowak, and W. O. Urbina R., *Higher order Riesz
  transforms, fractional derivatives, and Sobolev spaces for Laguerre expansions*, *J. Math. Pures
  Appl.* **84** (2004), no. 3, 375–405, `doi:10.1016/j.matpur.2004.09.003`.

## Tags

Riesz-Caputo derivative, fractional calculus, Taylor expansion, polynomials, uniqueness
-/

public section

open Set

namespace MeasureTheory

/-- Exact shifted-monomial left integral for $\alpha < 1$, $l_A \ge 0$, and $k \in \mathbb{N}$:
$\int_{(x - l_A, x)} (x - s)^{-\alpha} (s - x)^k\,\mathrm{d}s =
\frac{(-1)^k l_A^{k + 1 - \alpha}}{k + 1 - \alpha}$. -/
theorem integral_Ioo_sub_rpow_mul_sub_pow {α lA x : ℝ} (hα : α < 1) (hlA : 0 ≤ lA) (k : ℕ) :
    ∫ s in Ioo (x - lA) x, (x - s) ^ (-α) * (s - x) ^ k =
      (-1 : ℝ) ^ k * lA ^ ((k : ℝ) + 1 - α) / ((k : ℝ) + 1 - α) := by
  have hkpos : 0 < (k : ℝ) + 1 - α := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rcases eq_or_lt_of_le hlA with rfl | _
  · simp [Real.zero_rpow hkpos.ne']
  · have hcongr : ∫ s in Ioo (x - lA) x, (x - s) ^ (-α) * (s - x) ^ k =
        (-1 : ℝ) ^ k * ∫ s in Ioo (x - lA) x, (x - s) ^ ((k : ℝ) - α) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hxs : 0 < x - s := sub_pos.mpr hs.2
      rw [show s - x = (-1) * (x - s) by ring, mul_pow,
        ← Real.rpow_natCast (x - s) k, ← mul_assoc, mul_comm ((x - s) ^ (-α)), mul_assoc,
        ← Real.rpow_add hxs, show -α + (k : ℝ) = (k : ℝ) - α by ring]
    have hint : ∫ s in Ioo (x - lA) x, (x - s) ^ ((k : ℝ) - α) =
        lA ^ ((k : ℝ) + 1 - α) / ((k : ℝ) + 1 - α) := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : x - lA ≤ x),
        intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ ((k : ℝ) - α)) x, sub_self,
        show x - (x - lA) = lA by ring,
        integral_rpow (Or.inl (by linarith)), show (k : ℝ) - α + 1 = (k : ℝ) + 1 - α by ring,
        Real.zero_rpow hkpos.ne', sub_zero]
    rw [hcongr, hint, mul_div_assoc']

/-- Exact shifted-monomial right integral for $\alpha < 1$, $l_B \ge 0$, and $k \in \mathbb{N}$:
$\int_{(x, x + l_B)} (s - x)^{-\alpha} (s - x)^k\,\mathrm{d}s =
\frac{l_B^{k + 1 - \alpha}}{k + 1 - \alpha}$. -/
theorem integral_Ioo_rpow_mul_sub_pow {α lB x : ℝ} (hα : α < 1) (hlB : 0 ≤ lB) (k : ℕ) :
    ∫ s in Ioo x (x + lB), (s - x) ^ (-α) * (s - x) ^ k =
      lB ^ ((k : ℝ) + 1 - α) / ((k : ℝ) + 1 - α) := by
  have hkpos : 0 < (k : ℝ) + 1 - α := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rcases eq_or_lt_of_le hlB with rfl | _
  · simp [Real.zero_rpow hkpos.ne']
  · have hcongr : ∫ s in Ioo x (x + lB), (s - x) ^ (-α) * (s - x) ^ k =
        ∫ s in Ioo x (x + lB), (s - x) ^ ((k : ℝ) - α) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsx : 0 < s - x := sub_pos.mpr hs.1
      rw [← Real.rpow_natCast (s - x) k, ← Real.rpow_add hsx,
        show -α + (k : ℝ) = (k : ℝ) - α by ring]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : x ≤ x + lB),
      intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ ((k : ℝ) - α)) x, sub_self,
      add_sub_cancel_left, integral_rpow (Or.inl (by linarith)),
      show (k : ℝ) - α + 1 = (k : ℝ) + 1 - α by ring, Real.zero_rpow hkpos.ne', sub_zero]

/-- Evaluation of `rieszCaputoDeriv` on shifted monomials $s \mapsto (s - x)^{k + 1}$ for
$\alpha < 1$, $l_A > 0$, $l_B > 0$, and $k \in \mathbb{N}$. -/
theorem rieszCaputoDeriv_sub_pow_succ {α lA lB x : ℝ} (hα : α < 1) (hlA : 0 < lA) (hlB : 0 < lB)
    (k : ℕ) :
    rieszCaputoDeriv α lA lB (fun s ↦ (s - x) ^ (k + 1)) x =
      ((1 - α) / 2) * (((k : ℝ) + 1) / ((k : ℝ) + 1 - α)) *
        ((-1 : ℝ) ^ k * lA ^ k + lB ^ k) := by
  have hd : deriv (fun s : ℝ ↦ (s - x) ^ (k + 1)) =
      fun s ↦ ((k : ℝ) + 1) * (s - x) ^ k := by
    ext s
    have h := ((hasDerivAt_id' s).sub_const x).pow (k + 1)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one] at h
    exact h.deriv
  have hL : ∫ s in Ioo (x - lA) x, (x - s) ^ (-α) * (((k : ℝ) + 1) * (s - x) ^ k) =
      ((k : ℝ) + 1) * ((-1 : ℝ) ^ k * lA ^ ((k : ℝ) + 1 - α) / ((k : ℝ) + 1 - α)) := by
    rw [← integral_Ioo_sub_rpow_mul_sub_pow hα hlA.le k, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
  have hR : ∫ s in Ioo x (x + lB), (s - x) ^ (-α) * (((k : ℝ) + 1) * (s - x) ^ k) =
      ((k : ℝ) + 1) * (lB ^ ((k : ℝ) + 1 - α) / ((k : ℝ) + 1 - α)) := by
    rw [← integral_Ioo_rpow_mul_sub_pow hα hlB.le k, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
  have hpowA : lA ^ (α - 1) * lA ^ ((k : ℝ) + 1 - α) = lA ^ k := by
    rw [← Real.rpow_add hlA, show α - 1 + ((k : ℝ) + 1 - α) = (k : ℝ) by ring, Real.rpow_natCast]
  have hpowB : lB ^ (α - 1) * lB ^ ((k : ℝ) + 1 - α) = lB ^ k := by
    rw [← Real.rpow_add hlB, show α - 1 + ((k : ℝ) + 1 - α) = (k : ℝ) by ring, Real.rpow_natCast]
  rw [rieszCaputoDeriv_eq_integral hα, hd]
  simp only [smul_eq_mul] at hL hR ⊢
  rw [hL, hR]
  calc ((1 - α) / 2) * (lA ^ (α - 1) * (((k : ℝ) + 1) *
          ((-1 : ℝ) ^ k * lA ^ ((k : ℝ) + 1 - α) / ((k : ℝ) + 1 - α))) +
        lB ^ (α - 1) * (((k : ℝ) + 1) * (lB ^ ((k : ℝ) + 1 - α) / ((k : ℝ) + 1 - α))))
      = ((1 - α) / 2) * (((k : ℝ) + 1) / ((k : ℝ) + 1 - α)) *
          ((-1 : ℝ) ^ k * (lA ^ (α - 1) * lA ^ ((k : ℝ) + 1 - α)) +
            lB ^ (α - 1) * lB ^ ((k : ℝ) + 1 - α)) := by ring
    _ = ((1 - α) / 2) * (((k : ℝ) + 1) / ((k : ℝ) + 1 - α)) *
          ((-1 : ℝ) ^ k * lA ^ k + lB ^ k) := by rw [hpowA, hpowB]

private lemma polynomial_taylor_eval_eq (p : Polynomial ℝ) (x s : ℝ) :
    p.eval s = ∑ k ∈ Finset.range (p.natDegree + 1),
      ((Polynomial.derivative^[k] p).eval x / (k.factorial : ℝ)) * (s - x) ^ k := by
  have ht := congrArg (Polynomial.evalRingHom s) (Polynomial.sum_taylor_eq p x)
  rw [Polynomial.sum_def, map_sum, Polynomial.coe_evalRingHom] at ht
  have hsub : (Polynomial.taylor x p).support ⊆ Finset.range (p.natDegree + 1) := by
    intro k hk
    rw [Finset.mem_range]
    exact (Polynomial.le_natDegree_of_mem_supp _ hk).trans_lt
      (by rw [Polynomial.natDegree_taylor]; exact Nat.lt_succ_self _)
  have hcoeff : ∀ k : ℕ, (Polynomial.taylor x p).coeff k =
      (Polynomial.derivative^[k] p).eval x / (k.factorial : ℝ) := fun k ↦ by
    have hfac : (k.factorial : ℝ) * (Polynomial.hasseDeriv k p).eval x =
        (Polynomial.derivative^[k] p).eval x := by
      have hfn := congrArg (fun f : Polynomial ℝ ↦ f.eval x)
        (congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) k) p)
      simpa [nsmul_eq_mul] using hfn
    rw [Polynomial.taylor_coeff, ← hfac, mul_div_cancel_left₀ _
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  rw [← ht]
  have hr : ∑ k ∈ Finset.range (p.natDegree + 1),
      (Polynomial.derivative^[k] p).eval x / (k.factorial : ℝ) * (s - x) ^ k =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        Polynomial.evalRingHom s (Polynomial.C ((Polynomial.taylor x p).coeff k) *
          (Polynomial.X - Polynomial.C x) ^ k) :=
    Finset.sum_congr rfl fun k _ ↦ by simp [hcoeff k]
  rw [hr]
  exact Finset.sum_subset hsub fun k _ hk ↦ by
    simp only [Polynomial.mem_support_iff, not_not] at hk
    simp [hk]

private lemma riemannLiouvilleIntegrableRight_of_continuous {α x b : ℝ} {f : ℝ → ℝ}
    (hα : α < 1) (hf : Continuous f) :
    RiemannLiouvilleIntegrableRight (1 - α) b f x := by
  rw [riemannLiouvilleIntegrableRight_iff_left_comp_sub (1 - α) 0 b f x]
  exact ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα)
    (hf.comp (continuous_const.sub continuous_id)).continuousOn

/-- **Taylor expansion for the Riesz–Caputo derivative of a polynomial**: for $\alpha < 1$,
$l_A > 0$, $l_B > 0$, and $p \in \mathbb{R}[X]$,
$(D_{l_A, l_B}^\alpha p)(x) = \sum_{j = 0}^{\deg p - 1}
\frac{1 - \alpha}{2(j + 1 - \alpha)} \frac{(-1)^j l_A^j + l_B^j}{j!}\,p^{(j + 1)}(x)$. -/
theorem rieszCaputoDeriv_poly_eq_sum {α lA lB x : ℝ} (hα : α < 1) (hlA : 0 < lA) (hlB : 0 < lB)
    (p : Polynomial ℝ) :
    rieszCaputoDeriv α lA lB (fun s ↦ p.eval s) x =
      ∑ j ∈ Finset.range p.natDegree,
        ((1 - α) / (2 * ((j : ℝ) + 1 - α)) * ((-1 : ℝ) ^ j * lA ^ j + lB ^ j) /
          (j.factorial : ℝ)) * (Polynomial.derivative^[j + 1] p).eval x := by
  -- Step 1: Expand `p` via Taylor's polynomial identity around `x` into a constant plus shifted
  -- monomials `(s - x) ^ (j + 1)`.
  let term : ℕ → ℝ → ℝ := fun j s ↦
    ((Polynomial.derivative^[j + 1] p).eval x / ((j + 1).factorial : ℝ)) * (s - x) ^ (j + 1)
  have heq : (fun s ↦ p.eval s) = (fun _ ↦ p.eval x) +
      fun s ↦ ∑ j ∈ Finset.range p.natDegree, term j s := by
    ext s
    rw [polynomial_taylor_eval_eq p x s, Finset.sum_range_succ']
    simp [term, add_comm]
  -- Step 2: Verify differentiability and continuity of derivatives for the constant term, each
  -- shifted monomial term, and their finite sum.
  have hf_diff : Differentiable ℝ (fun _ : ℝ ↦ p.eval x) := differentiable_const _
  have hterm_diff : ∀ j : ℕ, Differentiable ℝ (term j) := fun j ↦
    ((differentiable_id.sub_const x).pow (j + 1)).const_mul _
  have hterm_cont : ∀ j : ℕ, Continuous (deriv (term j)) := fun j ↦ by
    have hd : deriv (term j) = fun s ↦
        ((Polynomial.derivative^[j + 1] p).eval x / ((j + 1).factorial : ℝ)) *
          (((j : ℝ) + 1) * (s - x) ^ j) := by
      ext s
      have h := (((hasDerivAt_id' s).sub_const x).pow (j + 1)).const_mul
        ((Polynomial.derivative^[j + 1] p).eval x / ((j + 1).factorial : ℝ))
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one] at h
      exact h.deriv
    rw [hd]
    fun_prop
  have hsum_diff : Differentiable ℝ (fun s ↦ ∑ j ∈ Finset.range p.natDegree, term j s) :=
    Differentiable.fun_sum fun j _ ↦ hterm_diff j
  have hsum_cont : Continuous (deriv fun s ↦ ∑ j ∈ Finset.range p.natDegree, term j s) := by
    have hd : deriv (fun s ↦ ∑ j ∈ Finset.range p.natDegree, term j s) =
        fun s ↦ ∑ j ∈ Finset.range p.natDegree, deriv (term j) s :=
      funext fun s ↦ deriv_fun_sum fun j _ ↦ hterm_diff j s
    rw [hd]
    fun_prop
  -- Step 3: Apply linearity of `rieszCaputoDeriv` and evaluate on each shifted monomial.
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hrL : ∀ f : ℝ → ℝ, Continuous (deriv f) →
      RiemannLiouvilleIntegrable (1 - α) (x - lA) (deriv f) x := fun _ hc ↦
    ContinuousOn.riemannLiouvilleIntegrable h1α hc.continuousOn
  have hrR : ∀ f : ℝ → ℝ, Continuous (deriv f) →
      RiemannLiouvilleIntegrableRight (1 - α) (x + lB) (deriv f) x := fun _ hc ↦
    riemannLiouvilleIntegrableRight_of_continuous hα hc
  rw [heq, rieszCaputoDeriv_add (fun _ _ ↦ hf_diff.differentiableAt)
    (fun _ _ ↦ hsum_diff.differentiableAt)
    (hrL _ (by simp [continuous_const])) (hrL _ hsum_cont)
    (hrR _ (by simp [continuous_const])) (hrR _ hsum_cont),
    rieszCaputoDeriv_const, zero_add,
    rieszCaputoDeriv_finset_sum _ (fun j _ _ _ ↦ (hterm_diff j).differentiableAt)
      (fun j _ ↦ hrL _ (hterm_cont j)) (fun j _ ↦ hrR _ (hterm_cont j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change rieszCaputoDeriv α lA lB
    (((Polynomial.derivative^[j + 1] p).eval x / ((j + 1).factorial : ℝ)) •
      fun s ↦ (s - x) ^ (j + 1)) x = _
  rw [rieszCaputoDeriv_const_smul, smul_eq_mul, rieszCaputoDeriv_sub_pow_succ hα hlA hlB j]
  have hfac : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [hfac]
  field_simp [hj1, hjf]

private lemma sum_range_even_of_odd_zero (f : ℕ → ℝ) (hf : ∀ k, f (2 * k + 1) = 0) :
    ∀ n : ℕ, ∑ j ∈ Finset.range n, f j = ∑ m ∈ Finset.range ((n + 1) / 2), f (2 * m)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_even_of_odd_zero f hf n]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by ring,
        show (2 * k + 1) / 2 = k by omega,
        show (2 * k + 1 + 1) / 2 = k + 1 by omega, Finset.sum_range_succ]
    · rw [hf k, add_zero, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
        show (2 * k + 1 + 1 + 1) / 2 = k + 1 by omega]

/-- **Symmetric polynomial Riesz–Caputo formula**: for $\alpha < 1$, $l_f > 0$, and
$p \in \mathbb{R}[X]$, only odd-order derivatives survive:
$(D_{l_f, l_f}^\alpha p)(x) = \sum_{m = 0}^{\lfloor (\deg p - 1) / 2 \rfloor}
\frac{1 - \alpha}{2m + 1 - \alpha} \frac{l_f^{2m}}{(2m)!}\,p^{(2m + 1)}(x)$. -/
theorem rieszCaputoDeriv_poly_symmetric {α lf x : ℝ} (hα : α < 1) (hlf : 0 < lf)
    (p : Polynomial ℝ) :
    rieszCaputoDeriv α lf lf (fun s ↦ p.eval s) x =
      ∑ m ∈ Finset.range ((p.natDegree + 1) / 2),
        ((1 - α) / (2 * (m : ℝ) + 1 - α) * lf ^ (2 * m) / ((2 * m).factorial : ℝ)) *
          (Polynomial.derivative^[2 * m + 1] p).eval x := by
  rw [rieszCaputoDeriv_poly_eq_sum hα hlf hlf p,
    sum_range_even_of_odd_zero _ fun k ↦ by
      have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
        rw [pow_add, pow_one, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [h1, neg_one_mul, neg_add_cancel, mul_zero, zero_div, zero_mul]]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  have hden : 2 * (m : ℝ) + 1 - α ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hden2 : 2 * (2 * (m : ℝ) + 1 - α) ≠ 0 := by linarith
  rw [h1, one_mul, ← two_mul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hden, hden2]

/-- Polynomial operator representing the symmetric Riesz–Caputo derivative $D_{l_f, l_f}^\alpha$
on $\mathbb{R}[X]$:
$\sum_{m = 0}^{\lfloor (\deg p - 1) / 2 \rfloor}
\frac{1 - \alpha}{2m + 1 - \alpha} \frac{l_f^{2m}}{(2m)!}\,p^{(2m + 1)}$. -/
@[expose] noncomputable def rieszCaputoPoly (α lf : ℝ) (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ m ∈ Finset.range ((p.natDegree + 1) / 2),
    Polynomial.C ((1 - α) / (2 * (m : ℝ) + 1 - α) * lf ^ (2 * m) / ((2 * m).factorial : ℝ)) *
      Polynomial.derivative^[2 * m + 1] p

/-- Pointwise evaluation identity for `MeasureTheory.rieszCaputoPoly`:
`(rieszCaputoPoly α lf p).eval x = rieszCaputoDeriv α lf lf (fun s ↦ p.eval s) x`. -/
theorem rieszCaputoPoly_eval {α lf x : ℝ} (hα : α < 1) (hlf : 0 < lf) (p : Polynomial ℝ) :
    (rieszCaputoPoly α lf p).eval x = rieszCaputoDeriv α lf lf (fun s ↦ p.eval s) x := by
  dsimp [rieszCaputoPoly]
  rw [← Polynomial.coe_evalRingHom x, map_sum, rieszCaputoDeriv_poly_symmetric hα hlf p]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Function.iterate_succ_apply]

/-- Cubic benchmark evaluation: for $\alpha < 1$ and $l_f > 0$,
$(D_{l_f, l_f}^\alpha (s \mapsto s^3))(x) = 3 x^2 + 3 \frac{1 - \alpha}{3 - \alpha} l_f^2$. -/
theorem rieszCaputoDeriv_cube {α lf x : ℝ} (hα : α < 1) (hlf : 0 < lf) :
    rieszCaputoDeriv α lf lf (fun s ↦ s ^ 3) x =
      3 * x ^ 2 + 3 * ((1 - α) / (3 - α)) * lf ^ 2 := by
  have heq : (fun s : ℝ ↦ s ^ 3) = fun s ↦ (Polynomial.X ^ 3 : Polynomial ℝ).eval s := by
    ext s; simp
  rw [heq, rieszCaputoDeriv_poly_symmetric hα hlf (Polynomial.X ^ 3 : Polynomial ℝ),
    Polynomial.natDegree_X_pow]
  rw [show (3 + 1) / 2 = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  have hd1 : (Polynomial.derivative^[2 * 0 + 1] (Polynomial.X ^ 3 : Polynomial ℝ)).eval x =
      3 * x ^ 2 := by
    rw [mul_zero, zero_add, Function.iterate_one, Polynomial.derivative_X_pow]
    simp
  have hd3 : (Polynomial.derivative^[2 * 1 + 1] (Polynomial.X ^ 3 : Polynomial ℝ)).eval x = 6 := by
    rw [show 2 * 1 + 1 = 3 by norm_num, Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_one, Polynomial.derivative_X_pow]
    simp only [Nat.cast_ofNat, Nat.reduceSub, Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow, pow_one, Polynomial.derivative_X, mul_one,
      Polynomial.eval_mul, Polynomial.eval_C]
    norm_num
  rw [hd1, hd3]
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα).ne'
  have h3α : 3 - α ≠ 0 := by linarith
  norm_num
  field_simp [h1α, h3α]
  ring

/-- **Polynomial kernel characterization**: for $\alpha < 1$, $l_f > 0$, and $p \in \mathbb{R}[X]$,
$D_{l_f, l_f}^\alpha p \equiv 0$ on $\mathbb{R}$ if and only if $p' = 0$ (i.e., $p$ is constant).
-/
theorem rieszCaputoDeriv_poly_eq_zero_iff {α lf : ℝ} (hα : α < 1) (hlf : 0 < lf)
    (p : Polynomial ℝ) :
    (∀ x : ℝ, rieszCaputoDeriv α lf lf (fun s ↦ p.eval s) x = 0) ↔ p.derivative = 0 := by
  constructor
  · intro hzero
    by_contra hp
    -- Step 1: Since `rieszCaputoPoly α lf p` vanishes pointwise on `ℝ`, it is the zero polynomial.
    have hQ_zero : rieszCaputoPoly α lf p = 0 := Polynomial.funext fun x ↦ by
      rw [rieszCaputoPoly_eval hα hlf p, hzero x, Polynomial.eval_zero]
    -- Step 2: Compare the `X^d`-coefficient (`d = deg(p')`) to force `p'.leadingCoeff = 0`.
    let d : ℕ := p.derivative.natDegree
    have hp_pos : 1 ≤ p.natDegree := by
      by_contra hlt
      push Not at hlt
      exact hp (Polynomial.derivative_eq_zero.mpr (by omega))
    have h0_mem : 0 ∈ Finset.range ((p.natDegree + 1) / 2) :=
      Finset.mem_range.mpr (by omega)
    have hd_coeff : (rieszCaputoPoly α lf p).coeff d = p.derivative.leadingCoeff := by
      dsimp [rieszCaputoPoly]
      rw [← Polynomial.lcoeff_apply (R := ℝ), map_sum, Finset.sum_eq_single 0]
      · have hc0 : (1 - α) / (2 * ((0 : ℕ) : ℝ) + 1 - α) * lf ^ (2 * 0) /
            ((2 * 0).factorial : ℝ) = 1 := by
          simp [(sub_pos.mpr hα).ne']
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, hc0, one_mul, mul_zero,
          Function.iterate_zero_apply]
        exact Polynomial.coeff_natDegree
      · intro m _ hm0
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hzero_c : (Polynomial.derivative^[2 * m] p.derivative).coeff d = 0 := by
          by_cases hlt : d < 2 * m
          · rw [Polynomial.iterate_derivative_eq_zero hlt, Polynomial.coeff_zero]
          · apply Polynomial.coeff_eq_zero_of_natDegree_lt
            exact (Polynomial.natDegree_iterate_derivative p.derivative (2 * m)).trans_lt
              (by omega)
        rw [hzero_c, mul_zero]
      · intro hnot
        exact absurd h0_mem hnot
    have hlead : p.derivative.leadingCoeff = 0 := by
      rw [← hd_coeff, hQ_zero, Polynomial.coeff_zero]
    exact hp (Polynomial.leadingCoeff_eq_zero.mp hlead)
  · intro hp x
    rw [Polynomial.eq_C_of_derivative_eq_zero hp]
    simp

/-- **Injectivity on polynomials anchored at a point**: for $\alpha < 1$, $l_f > 0$,
$a \in \mathbb{R}$, and $p \in \mathbb{R}[X]$, $p(a) = 0$ and $D_{l_f, l_f}^\alpha p \equiv 0$ on
$\mathbb{R}$ if and only if $p = 0$. -/
theorem rieszCaputoDeriv_poly_eq_zero_of_eval_zero_iff {α lf a : ℝ} (hα : α < 1) (hlf : 0 < lf)
    (p : Polynomial ℝ) :
    (p.eval a = 0 ∧ ∀ x : ℝ, rieszCaputoDeriv α lf lf (fun s ↦ p.eval s) x = 0) ↔ p = 0 := by
  constructor
  · rintro ⟨ha, hzero⟩
    have hd := (rieszCaputoDeriv_poly_eq_zero_iff hα hlf p).mp hzero
    have hp := Polynomial.eq_C_of_derivative_eq_zero hd
    rw [hp, Polynomial.eval_C] at ha
    rw [hp, ha, Polynomial.C_0]
  · rintro rfl
    simp

/-- **Uniqueness of polynomial solutions**: if $p, q \in \mathbb{R}[X]$ satisfy $p(a) = q(a)$ and
$D_{l_f, l_f}^\alpha p = D_{l_f, l_f}^\alpha q$ everywhere on $\mathbb{R}$ for some $\alpha < 1$
and $l_f > 0$, then $p = q$. -/
theorem eq_of_rieszCaputoDeriv_poly_eq {α lf a : ℝ} (hα : α < 1) (hlf : 0 < lf)
    {p q : Polynomial ℝ} (ha : p.eval a = q.eval a)
    (hder : ∀ x : ℝ, rieszCaputoDeriv α lf lf (fun s ↦ p.eval s) x =
      rieszCaputoDeriv α lf lf (fun s ↦ q.eval s) x) :
    p = q := by
  rw [← sub_eq_zero,
    ← rieszCaputoDeriv_poly_eq_zero_of_eval_zero_iff (a := a) hα hlf (p - q)]
  refine ⟨by simp [ha], fun x ↦ ?_⟩
  have heq : (fun s ↦ (p - q).eval s) = (fun s ↦ p.eval s) - (fun s ↦ q.eval s) := by
    ext s; simp
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hp_diff : Differentiable ℝ (fun s ↦ p.eval s) := p.differentiable
  have hq_diff : Differentiable ℝ (fun s ↦ q.eval s) := q.differentiable
  have hp_cont : Continuous (deriv fun s ↦ p.eval s) := by
    rw [show (deriv fun s ↦ p.eval s) = fun s ↦ p.derivative.eval s from funext fun s ↦ p.deriv]
    exact p.derivative.differentiable.continuous
  have hq_cont : Continuous (deriv fun s ↦ q.eval s) := by
    rw [show (deriv fun s ↦ q.eval s) = fun s ↦ q.derivative.eval s from funext fun s ↦ q.deriv]
    exact q.derivative.differentiable.continuous
  rw [heq, rieszCaputoDeriv_sub (fun _ _ ↦ hp_diff.differentiableAt)
    (fun _ _ ↦ hq_diff.differentiableAt)
    (ContinuousOn.riemannLiouvilleIntegrable h1α hp_cont.continuousOn)
    (ContinuousOn.riemannLiouvilleIntegrable h1α hq_cont.continuousOn)
    (riemannLiouvilleIntegrableRight_of_continuous hα hp_cont)
    (riemannLiouvilleIntegrableRight_of_continuous hα hq_cont),
    hder x, sub_self]

end MeasureTheory
