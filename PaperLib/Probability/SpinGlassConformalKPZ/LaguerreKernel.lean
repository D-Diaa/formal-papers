module

public import PaperLib.Probability.SpinGlassConformalKPZ.KPZSpaces
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Laguerre Polynomial Orthogonality, LUE Fredholm Expansion, and Two-Circle Factorization

Foundations (under standard Lean axioms) for generalized Laguerre polynomials $L_n^{(\alpha)}$,
their
$L^2(0, \infty)$
orthogonality via Rodrigues' formula, the Laguerre Unitary Ensemble (LUE) determinantal Fredholm
expansion via Andréief's identity and principal-minor expansions, gauge invariance of the
conjugated Laguerre kernel, and its exact two-circle integral factorization
$K_{N, \alpha}^{\mathrm{conj}}(x, y) = \int_0^\infty A_{N+\alpha, N, R}(x + t)
B_{N+\alpha, N, r}(y + t) \, dt$.

## Main declarations
- **Laguerre polynomials & orthogonality**: `laguerrePoly`, `laguerrePoly_zero`,
  `laguerrePoly_one`, `integral_pow_mul_exp_neg_Ioi`, `integral_laguerrePoly_mul_laguerrePoly`,
  `laguerreFun`, `integral_laguerreFun_mul`, `laguerreKernel`, `laguerreConjKernel`,
  `laguerreConjKernel_eq_gauge_mul_laguerreKernel`.
- **LUE & Fredholm expansion**: `luePartition`, `luePartition_pos`, `det_laguerreFun_sq`,
  `andreief_integral`, `integral_lue_Ioi_zero`, `lue_cdf_eq_fredholmDet`,
  `fredholmDet_laguerreKernel_eq_conj`.
- **Two-circle representations & factorization**: `laguerreCircleAComplex`,
  `laguerreCircleBComplex`, `laguerreCircleA`, `laguerreCircleB`,
  `laguerreCircleAComplex_im`, `laguerreCircleBComplex_im`,
  `integral_circle_laguerrePoly_one_add`, `integral_circle_laguerrePoly_sub_one`,
  `laguerreConjKernel_eq_integral_circle`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix

namespace ProbabilityTheory

/-! ### 1. Generalized Laguerre Polynomials, Orthogonality, and Kernels -/

section LaguerreOrthogonality

/-- Generalized Laguerre polynomial
$L_n^{(\alpha)}(x) = \sum_{k=0}^n (-1)^k \binom{n + \alpha}{n - k} \frac{x^k}{k!}$. -/
noncomputable def laguerrePoly (α n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ k * ((Nat.choose (n + α) (n - k) : ℕ) : ℝ) * x ^ k / (k.factorial : ℝ)

lemma laguerrePoly_def (α n : ℕ) (x : ℝ) :
    laguerrePoly α n x =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * ((Nat.choose (n + α) (n - k) : ℕ) : ℝ) * x ^ k / (k.factorial : ℝ) := rfl

@[simp] lemma laguerrePoly_zero (α : ℕ) (x : ℝ) : laguerrePoly α 0 x = 1 := by
  simp [laguerrePoly_def]

lemma laguerrePoly_one (α : ℕ) (x : ℝ) : laguerrePoly α 1 x = (α : ℝ) + 1 - x := by
  rw [laguerrePoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_one_right, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.sub_self, Nat.choose_zero_right, Nat.factorial_one,
    Nat.cast_add, mul_one, neg_one_mul]
  ring

private lemma integrableOn_pow_mul_exp_neg_Ioi (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-x)) (Ioi (0 : ℝ)) := by
  refine (Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)).congr_fun
    (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]

/-- Gamma-integral moment formula $\int_0^\infty x^k e^{-x} \, dx = k!$ for all $k \in \mathbb{N}$.
-/
theorem integral_pow_mul_exp_neg_Ioi (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-x) = (k.factorial : ℝ) := by
  have hG := Real.Gamma_eq_integral (s := (k : ℝ) + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial k] at hG
  rw [hG]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
    rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]

private lemma iteratedDeriv_pow_mul_exp_neg (m k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ t ^ m * Real.exp (-t)) x =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (m.descFactorial i : ℝ) * (-1 : ℝ) ^ (k - i) *
          x ^ (m - i) * Real.exp (-x) := by
  have hf : ContDiffAt ℝ k (fun t : ℝ ↦ t ^ m) x := (contDiff_id.pow m).contDiffAt
  have hg : ContDiffAt ℝ k (fun t : ℝ ↦ Real.exp (-t)) x :=
    (Real.contDiff_exp.comp contDiff_neg).contDiffAt
  rw [iteratedDeriv_fun_mul hf hg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : (fun t : ℝ ↦ Real.exp (-t)) = fun t : ℝ ↦ Real.exp ((-1 : ℝ) * t) :=
    funext fun t ↦ by ring_nf
  rw [iteratedDeriv_pow, hexp, iteratedDeriv_exp_const_mul]
  dsimp only; rw [neg_one_mul]; ring

private lemma rodrigues_laguerrePoly (α n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ t ^ (n + α) * Real.exp (-t)) x =
      (n.factorial : ℝ) * x ^ α * Real.exp (-x) * laguerrePoly α n x := by
  rw [iteratedDeriv_pow_mul_exp_neg, laguerrePoly_def, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self hkn, show n + α - (n - k) = k + α by omega, pow_add]
  have hnat : n.choose (n - k) * (n + α).descFactorial (n - k) * k.factorial =
      n.factorial * (n + α).choose (n - k) := by
    rw [Nat.choose_symm hkn, Nat.descFactorial_eq_factorial_mul_choose]
    have h1 := Nat.choose_mul_factorial_mul_factorial hkn
    calc
      n.choose k * ((n - k).factorial * (n + α).choose (n - k)) * k.factorial =
          (n.choose k * k.factorial * (n - k).factorial) * (n + α).choose (n - k) := by ring
      _ = _ := by rw [h1]
  have hreal : (n.choose (n - k) : ℝ) * ((n + α).descFactorial (n - k) : ℝ) =
      (n.factorial : ℝ) * ((n + α).choose (n - k) : ℝ) / (k.factorial : ℝ) := by
    rw [eq_div_iff (by positivity : (k.factorial : ℝ) ≠ 0)]; exact_mod_cast hnat
  rw [hreal]; ring

private lemma pow_mul_iteratedDeriv_eq_sum (m k j : ℕ) :
    (fun x : ℝ ↦ x ^ j * iteratedDeriv k (fun t : ℝ ↦ t ^ m * Real.exp (-t)) x) =
      fun x : ℝ ↦ ∑ i ∈ Finset.range (k + 1),
        ((k.choose i : ℝ) * (m.descFactorial i : ℝ) * (-1 : ℝ) ^ (k - i)) *
          (x ^ (j + (m - i)) * Real.exp (-x)) := by
  ext x; rw [iteratedDeriv_pow_mul_exp_neg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring

private lemma integrableOn_pow_mul_iteratedDeriv_Ioi (m k j : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ j * iteratedDeriv k (fun t : ℝ ↦ t ^ m * Real.exp (-t)) x)
      (Ioi (0 : ℝ)) := by
  rw [pow_mul_iteratedDeriv_eq_sum]
  exact integrable_finsetSum _ fun i _ ↦
    (integrableOn_pow_mul_exp_neg_Ioi (j + (m - i))).const_mul _

private lemma tendsto_pow_mul_iteratedDeriv_atTop (m k j : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ j * iteratedDeriv k (fun t : ℝ ↦ t ^ m * Real.exp (-t)) x)
      atTop (nhds 0) := by
  rw [pow_mul_iteratedDeriv_eq_sum]
  have h := tendsto_finsetSum (Finset.range (k + 1)) fun i _ ↦ by
    simpa only [mul_zero] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (j + (m - i))).const_mul
        ((k.choose i : ℝ) * (m.descFactorial i : ℝ) * (-1 : ℝ) ^ (k - i))
  rwa [Finset.sum_const_zero] at h

private lemma integral_pow_mul_iteratedDeriv_Ioi (m : ℕ) :
    ∀ k, k ≤ m → ∀ j : ℕ,
      ∫ x in Ioi (0 : ℝ), x ^ j * iteratedDeriv k (fun t : ℝ ↦ t ^ m * Real.exp (-t)) x =
        (-1 : ℝ) ^ k * (j.descFactorial k : ℝ) *
          ∫ x in Ioi (0 : ℝ), x ^ (j - k + m) * Real.exp (-x) := by
  intro k; induction k with
  | zero =>
    intro _ j
    simp only [iteratedDeriv_zero, pow_zero, Nat.descFactorial_zero, Nat.cast_one, one_mul,
      Nat.sub_zero]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [pow_add, mul_assoc]
  | succ k ih =>
    intro hkm j
    have hkm_lt : k < m := Nat.lt_of_succ_le hkm
    let h : ℝ → ℝ := iteratedDeriv k (fun t : ℝ ↦ t ^ m * Real.exp (-t))
    have hh_cd : ContDiff ℝ (k + 1 : ℕ) (fun t : ℝ ↦ t ^ m * Real.exp (-t)) :=
      (contDiff_id.pow m).mul (Real.contDiff_exp.comp contDiff_neg)
    have hh_deriv : ∀ x : ℝ, HasDerivAt h
        (iteratedDeriv (k + 1) (fun t : ℝ ↦ t ^ m * Real.exp (-t)) x) x := fun x ↦ by
      rw [iteratedDeriv_succ]; exact (hh_cd.differentiable_iteratedDeriv' k x).hasDerivAt
    have hh0 : h 0 = 0 := by
      dsimp only [h]; rw [iteratedDeriv_pow_mul_exp_neg]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [zero_pow (show m - i ≠ 0 by omega)]
    cases j with
    | zero =>
      simp only [pow_zero, one_mul, Nat.zero_descFactorial_succ, Nat.cast_zero, mul_zero, zero_mul]
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (m := (0 : ℝ))
        (f := h) (f' := iteratedDeriv (k + 1) (fun t : ℝ ↦ t ^ m * Real.exp (-t)))
        (fun x _ ↦ hh_deriv x)
        (by simpa using integrableOn_pow_mul_iteratedDeriv_Ioi m (k + 1) 0)
        (by simpa using tendsto_pow_mul_iteratedDeriv_atTop m k 0)
      rw [hftc, hh0, sub_self]
    | succ j =>
      have hint1 : IntegrableOn (fun x : ℝ ↦ ((j + 1 : ℕ) : ℝ) * x ^ j * h x) (Ioi (0 : ℝ)) := by
        simpa only [IntegrableOn, mul_assoc] using
          (integrableOn_pow_mul_iteratedDeriv_Ioi m k j).const_mul ((j + 1 : ℕ) : ℝ)
      have hint2 := integrableOn_pow_mul_iteratedDeriv_Ioi m (k + 1) (j + 1)
      have hint12 : IntegrableOn (fun x : ℝ ↦ ((j + 1 : ℕ) : ℝ) * x ^ j * h x +
          x ^ (j + 1) * iteratedDeriv (k + 1) (fun t : ℝ ↦ t ^ m * Real.exp (-t)) x)
          (Ioi (0 : ℝ)) := Integrable.add hint1 hint2
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (m := (0 : ℝ))
        (fun x _ ↦ (hasDerivAt_pow (j + 1) x).mul (hh_deriv x))
        (by simpa only [Nat.add_sub_cancel] using hint12)
        (tendsto_pow_mul_iteratedDeriv_atTop m k (j + 1))
      simp only [Nat.add_sub_cancel, Pi.mul_apply, hh0, mul_zero, sub_self] at hftc
      rw [integral_add hint1 hint2,
        show (∫ x in Ioi (0 : ℝ), ((j + 1 : ℕ) : ℝ) * x ^ j * h x) =
          ((j + 1 : ℕ) : ℝ) * ∫ x in Ioi (0 : ℝ), x ^ j * h x by
            simpa only [mul_assoc] using integral_const_mul ((j + 1 : ℕ) : ℝ) (fun x ↦ x ^ j * h x)]
        at hftc
      have hstep : (∫ x in Ioi (0 : ℝ),
          x ^ (j + 1) * iteratedDeriv (k + 1) (fun t : ℝ ↦ t ^ m * Real.exp (-t)) x) =
          -((j + 1 : ℕ) : ℝ) * ∫ x in Ioi (0 : ℝ), x ^ j * h x := by linarith
      rw [hstep, ih hkm_lt.le j, Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.succ_sub_succ,
        pow_succ']; ring

private lemma integral_pow_mul_laguerrePoly_Ioi (α n j : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ j * (laguerrePoly α n x * x ^ α * Real.exp (-x)) =
      if j < n then 0 else if j = n then (-1 : ℝ) ^ n * ((n + α).factorial : ℝ) else
        (-1 : ℝ) ^ n * (j.descFactorial n : ℝ) / (n.factorial : ℝ) *
          ((j - n + (n + α)).factorial : ℝ) := by
  have hn_pos : (n.factorial : ℝ) ≠ 0 := by positivity
  have heq : (fun x : ℝ ↦ x ^ j * (laguerrePoly α n x * x ^ α * Real.exp (-x))) =
      fun x : ℝ ↦ (n.factorial : ℝ)⁻¹ *
        (x ^ j * iteratedDeriv n (fun t : ℝ ↦ t ^ (n + α) * Real.exp (-t)) x) := by
    ext x; rw [rodrigues_laguerrePoly]; field_simp [hn_pos]
  rw [heq, integral_const_mul,
    integral_pow_mul_iteratedDeriv_Ioi (n + α) n (Nat.le_add_right n α) j,
    integral_pow_mul_exp_neg_Ioi]
  split_ifs with hlt heq_jn
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
  · subst heq_jn; rw [Nat.descFactorial_self, Nat.sub_self, zero_add]; field_simp [hn_pos]
  · ring

private lemma integrableOn_laguerrePoly_mul_laguerrePoly (α n m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ laguerrePoly α n x * laguerrePoly α m x * x ^ α * Real.exp (-x))
      (Ioi (0 : ℝ)) := by
  have heq : (fun x : ℝ ↦ laguerrePoly α n x * laguerrePoly α m x * x ^ α * Real.exp (-x)) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        (((-1 : ℝ) ^ k * ((Nat.choose (n + α) (n - k) : ℕ) : ℝ) / (k.factorial : ℝ)) *
          ((-1 : ℝ) ^ j * ((Nat.choose (m + α) (m - j) : ℕ) : ℝ) / (j.factorial : ℝ))) *
          (x ^ (k + j + α) * Real.exp (-x)) := by
    ext x; rw [laguerrePoly_def α n x, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [laguerrePoly_def α m x, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add, pow_add]; ring
  rw [heq]
  exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrableOn_pow_mul_exp_neg_Ioi (k + j + α)).const_mul _

/-- $L^2(0, \infty)$ orthogonality of generalized Laguerre polynomials against weight
$x^\alpha e^{-x}$. -/
theorem integral_laguerrePoly_mul_laguerrePoly (α n m : ℕ) :
    ∫ x in Ioi (0 : ℝ), laguerrePoly α n x * laguerrePoly α m x * x ^ α * Real.exp (-x) =
      if n = m then ((n + α).factorial : ℝ) / (n.factorial : ℝ) else 0 := by
  suffices hle : ∀ a b : ℕ, b ≤ a →
      ∫ x in Ioi (0 : ℝ), laguerrePoly α a x * laguerrePoly α b x * x ^ α * Real.exp (-x) =
        if a = b then ((a + α).factorial : ℝ) / (a.factorial : ℝ) else 0 by
    rcases le_total m n with hmn | hnm
    · exact hle n m hmn
    · rw [show (fun x : ℝ ↦ laguerrePoly α n x * laguerrePoly α m x * x ^ α * Real.exp (-x)) =
          fun x : ℝ ↦ laguerrePoly α m x * laguerrePoly α n x * x ^ α * Real.exp (-x) from
        funext fun x ↦ by ring, hle m n hnm]
      by_cases h : n = m <;> simp [h, Ne.symm]
  intro a b hba
  have hexp : (fun x : ℝ ↦ laguerrePoly α a x * laguerrePoly α b x * x ^ α * Real.exp (-x)) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (b + 1),
        ((-1 : ℝ) ^ j * ((Nat.choose (b + α) (b - j) : ℕ) : ℝ) / (j.factorial : ℝ)) *
          (x ^ j * (laguerrePoly α a x * x ^ α * Real.exp (-x))) := by
    ext x; rw [laguerrePoly_def α b x, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_j : ∀ j : ℕ,
      IntegrableOn (fun x : ℝ ↦ x ^ j * (laguerrePoly α a x * x ^ α * Real.exp (-x)))
        (Ioi (0 : ℝ)) := fun j ↦ by
    rw [show (fun x : ℝ ↦ x ^ j * (laguerrePoly α a x * x ^ α * Real.exp (-x))) =
        fun x : ℝ ↦ (a.factorial : ℝ)⁻¹ *
          (x ^ j * iteratedDeriv a (fun t : ℝ ↦ t ^ (a + α) * Real.exp (-t)) x) from by
      ext x; rw [rodrigues_laguerrePoly]; have ha : (a.factorial : ℝ) ≠ 0 := by positivity
      field_simp [ha]]
    exact (integrableOn_pow_mul_iteratedDeriv_Ioi (a + α) a j).const_mul _
  rw [hexp, integral_finsetSum _ fun j _ ↦ (hint_j j).const_mul _]
  simp_rw [integral_const_mul, integral_pow_mul_laguerrePoly_Ioi]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦ by simp [Finset.mem_range.mp hj]]
    simp only [zero_add, lt_self_iff_false, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, mul_one]
    have hsq : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by rw [← mul_pow]; norm_num
    linear_combination (((a + α).factorial : ℝ) / (a.factorial : ℝ)) * hsq
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hab h).elim)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjlt : j < a := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      (lt_of_le_of_ne hba (Ne.symm hab))
    simp [hjlt]

/-- Orthonormal Laguerre function
$\varphi_n^{(\alpha)}(x) = \sqrt{n! / (n + \alpha)!}\, x^{\alpha / 2} e^{-x / 2}
L_n^{(\alpha)}(x)$ on $(0, \infty)$. -/
noncomputable def laguerreFun (α n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt ((n.factorial : ℝ) / ((n + α).factorial : ℝ)) *
    x ^ ((α : ℝ) / 2) * Real.exp (-x / 2) * laguerrePoly α n x

lemma laguerreFun_def (α n : ℕ) (x : ℝ) :
    laguerreFun α n x =
      Real.sqrt ((n.factorial : ℝ) / ((n + α).factorial : ℝ)) *
        x ^ ((α : ℝ) / 2) * Real.exp (-x / 2) * laguerrePoly α n x := rfl

private lemma laguerreFun_mul_eq_on_Ioi (α n m : ℕ) {x : ℝ} (hx : 0 < x) :
    laguerreFun α n x * laguerreFun α m x =
      (Real.sqrt ((n.factorial : ℝ) / ((n + α).factorial : ℝ)) *
        Real.sqrt ((m.factorial : ℝ) / ((m + α).factorial : ℝ))) *
        (laguerrePoly α n x * laguerrePoly α m x * x ^ α * Real.exp (-x)) := by
  rw [laguerreFun_def, laguerreFun_def]
  have hxpow : x ^ ((α : ℝ) / 2) * x ^ ((α : ℝ) / 2) = x ^ α := by
    rw [← Real.rpow_add hx, add_halves, Real.rpow_natCast]
  have hexp : Real.exp (-x / 2) * Real.exp (-x / 2) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    _ = (Real.sqrt ((n.factorial : ℝ) / ((n + α).factorial : ℝ)) *
          Real.sqrt ((m.factorial : ℝ) / ((m + α).factorial : ℝ))) *
        (laguerrePoly α n x * laguerrePoly α m x *
          (x ^ ((α : ℝ) / 2) * x ^ ((α : ℝ) / 2)) *
          (Real.exp (-x / 2) * Real.exp (-x / 2))) := by ring
    _ = _ := by rw [hxpow, hexp]

private lemma integrableOn_laguerreFun_mul (α n m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ laguerreFun α n x * laguerreFun α m x) (Ioi (0 : ℝ)) := by
  have h : IntegrableOn (fun x : ℝ ↦
      (Real.sqrt ((n.factorial : ℝ) / ((n + α).factorial : ℝ)) *
        Real.sqrt ((m.factorial : ℝ) / ((m + α).factorial : ℝ))) *
        (laguerrePoly α n x * laguerrePoly α m x * x ^ α * Real.exp (-x))) (Ioi (0 : ℝ)) :=
    (integrableOn_laguerrePoly_mul_laguerrePoly α n m).const_mul _
  exact h.congr_fun (fun x hx ↦ (laguerreFun_mul_eq_on_Ioi α n m hx).symm) measurableSet_Ioi

/-- Orthonormality of the Laguerre functions `laguerreFun` on $(0, \infty)$. -/
theorem integral_laguerreFun_mul (α n m : ℕ) :
    ∫ x in Ioi (0 : ℝ), laguerreFun α n x * laguerreFun α m x = if n = m then 1 else 0 := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ laguerreFun_mul_eq_on_Ioi α n m hx,
    integral_const_mul, integral_laguerrePoly_mul_laguerrePoly]
  split_ifs with h
  · subst h; rw [Real.mul_self_sqrt (by positivity)]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hna : ((n + α).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hn, hna]
  · simp

/-- Symmetric $N$-particle Laguerre Christoffel–Darboux kernel
$K_{N, \alpha}(x, y) = \sum_{n=0}^{N-1} \varphi_n^{(\alpha)}(x) \varphi_n^{(\alpha)}(y)$. -/
noncomputable def laguerreKernel (N α : ℕ) (x y : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, laguerreFun α n x * laguerreFun α n y

lemma laguerreKernel_def (N α : ℕ) (x y : ℝ) :
    laguerreKernel N α x y = ∑ n ∈ Finset.range N, laguerreFun α n x * laguerreFun α n y := rfl

@[simp] lemma laguerreKernel_zero (α : ℕ) (x y : ℝ) : laguerreKernel 0 α x y = 0 := by
  simp [laguerreKernel_def]

/-- Conjugated (gauge-transformed) Laguerre kernel
$K_{N, \alpha}^{\mathrm{conj}}(x, y) = \sum_{n=0}^{N-1} \frac{n!}{(n+\alpha)!} y^\alpha e^{-x}
L_n^{(\alpha)}(x) L_n^{(\alpha)}(y)$. -/
noncomputable def laguerreConjKernel (N α : ℕ) (x y : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N,
    ((n.factorial : ℝ) / ((n + α).factorial : ℝ)) * y ^ α * Real.exp (-x) *
      laguerrePoly α n x * laguerrePoly α n y

lemma laguerreConjKernel_def (N α : ℕ) (x y : ℝ) :
    laguerreConjKernel N α x y =
      ∑ n ∈ Finset.range N,
        ((n.factorial : ℝ) / ((n + α).factorial : ℝ)) * y ^ α * Real.exp (-x) *
          laguerrePoly α n x * laguerrePoly α n y := rfl

@[simp] lemma laguerreConjKernel_zero (α : ℕ) (x y : ℝ) : laguerreConjKernel 0 α x y = 0 := by
  simp [laguerreConjKernel_def]

/-- Exact diagonal gauge relation between `laguerreConjKernel` and `laguerreKernel` for $x, y > 0$.
-/
theorem laguerreConjKernel_eq_gauge_mul_laguerreKernel (N α : ℕ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    laguerreConjKernel N α x y =
      (y ^ ((α : ℝ) / 2) * Real.exp (y / 2)) / (x ^ ((α : ℝ) / 2) * Real.exp (x / 2)) *
        laguerreKernel N α x y := by
  rw [laguerreConjKernel_def, laguerreKernel_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [laguerreFun_def, laguerreFun_def]
  have hx_ne : x ^ ((α : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hex_ne : Real.exp (x / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hna : ((n + α).factorial : ℝ) ≠ 0 := by positivity
  have hsq : Real.sqrt ((n.factorial : ℝ) / ((n + α).factorial : ℝ)) ^ 2 =
      (n.factorial : ℝ) / ((n + α).factorial : ℝ) := Real.sq_sqrt (by positivity)
  have hypow : (y ^ ((α : ℝ) / 2)) ^ 2 = y ^ α := by
    rw [sq, ← Real.rpow_add hy, add_halves, Real.rpow_natCast]
  have hey : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hex : Real.exp (-(x / 2)) = Real.exp (-x) * Real.exp (x / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  field_simp [hx_ne, hex_ne]
  rw [hsq, hypow, hex]; field_simp [hna]
  linear_combination -(laguerrePoly α n x * laguerrePoly α n y) * hey

end LaguerreOrthogonality

/-! ### 2. LUE Partition Function, Andréief Identity, Fredholm Expansion & Gauge Invariance -/

section LUEFredholm

/-- Laguerre Unitary Ensemble (LUE) normalization constant
$Z_{N, \alpha} = N! \prod_{j=0}^{N-1} j!\,(j + \alpha)!$. -/
noncomputable def luePartition (N α : ℕ) : ℝ :=
  (N.factorial : ℝ) * ∏ j ∈ Finset.range N, ((j.factorial : ℝ) * ((j + α).factorial : ℝ))

lemma luePartition_def (N α : ℕ) :
    luePartition N α =
      (N.factorial : ℝ) * ∏ j ∈ Finset.range N, ((j.factorial : ℝ) * ((j + α).factorial : ℝ)) :=
  rfl

theorem luePartition_pos (N α : ℕ) : 0 < luePartition N α := by
  rw [luePartition_def]
  exact mul_pos (by positivity) (Finset.prod_pos fun j _ ↦ by positivity)

/-- Vandermonde–Laguerre determinant identity: squaring the determinant of
$(\varphi_j^{(\alpha)}(x_i))_{i, j}$ recovers the LUE joint eigenvalue density up to the explicit
factorial product $\prod_{j < N} (j!\,(j + \alpha)!)^{-1}$. -/
theorem det_laguerreFun_sq (N α : ℕ) {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (Matrix.of fun i j : Fin N ↦ laguerreFun α j.1 (x i)).det ^ 2 =
      (1 / ∏ j ∈ Finset.range N, ((j.factorial : ℝ) * ((j + α).factorial : ℝ))) *
        (∏ i : Fin N, x i ^ α * Real.exp (-x i)) * (Matrix.vandermonde x).det ^ 2 := by
  let U : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun k j ↦
    if k.1 ≤ j.1 then
      (-1 : ℝ) ^ k.1 * ((Nat.choose (j.1 + α) (j.1 - k.1) : ℕ) : ℝ) / (k.1.factorial : ℝ)
    else 0
  have hU_tri : U.IsUpperTriangular := fun i j hij ↦ by
    dsimp only [U, Matrix.of_apply]; exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hij h).elim
  have hU_det : U.det = ∏ j : Fin N, (-1 : ℝ) ^ j.1 / (j.1.factorial : ℝ) := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [U]
  have hL_eq :
      (Matrix.of fun i j : Fin N ↦ laguerrePoly α j.1 (x i)) = Matrix.vandermonde x * U := by
    ext i j
    simp only [U, Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply, laguerrePoly_def]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ x i ^ k *
      if k ≤ j.1 then (-1 : ℝ) ^ k * ((Nat.choose (j.1 + α) (j.1 - k) : ℕ) : ℝ) / (k.factorial : ℝ)
      else 0), ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt j.2))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), ↓reduceIte]; ring
    · intro k _ hkn
      rw [ite_eq_right_iff.mpr fun h ↦
        (hkn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).elim, mul_zero]
  have hdet_fun : (Matrix.of fun i j : Fin N ↦ laguerreFun α j.1 (x i)).det =
      (∏ i : Fin N, x i ^ ((α : ℝ) / 2) * Real.exp (-x i / 2)) *
        (∏ j : Fin N, Real.sqrt ((j.1.factorial : ℝ) / ((j.1 + α).factorial : ℝ))) *
        (Matrix.of fun i j : Fin N ↦ laguerrePoly α j.1 (x i)).det := by
    let P : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ laguerrePoly α j.1 (x i)
    let Q : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦
      Real.sqrt ((j.1.factorial : ℝ) / ((j.1 + α).factorial : ℝ)) * P i j
    have h1 : (Matrix.of fun i j : Fin N ↦ laguerreFun α j.1 (x i)) =
        Matrix.of fun i j ↦ (x i ^ ((α : ℝ) / 2) * Real.exp (-x i / 2)) * Q i j := by
      ext i j; simp only [Q, P, Matrix.of_apply, laguerreFun_def]; ring
    rw [h1, Matrix.det_mul_column, Matrix.det_mul_row, mul_assoc]
  rw [hdet_fun, hL_eq, Matrix.det_mul, hU_det]
  have hwx : (∏ i : Fin N, x i ^ ((α : ℝ) / 2) * Real.exp (-x i / 2)) ^ 2 =
      ∏ i : Fin N, x i ^ α * Real.exp (-x i) := by
    rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_pow, show Real.exp (-x i / 2) ^ 2 = Real.exp (-x i) by
      rw [sq, ← Real.exp_add]; congr 1; ring]
    congr 1; rcases (hx i).eq_or_lt with h0 | hpos
    · rw [← h0]; cases α with
      | zero => simp
      | succ a =>
        rw [Real.zero_rpow (by positivity), zero_pow two_ne_zero, zero_pow (Nat.succ_ne_zero a)]
    · rw [sq, ← Real.rpow_add hpos, add_halves, Real.rpow_natCast]
  have hfac : ((∏ j : Fin N, Real.sqrt ((j.1.factorial : ℝ) / ((j.1 + α).factorial : ℝ))) *
      (∏ j : Fin N, (-1 : ℝ) ^ j.1 / (j.1.factorial : ℝ))) ^ 2 =
      1 / ∏ j ∈ Finset.range N, ((j.factorial : ℝ) * ((j + α).factorial : ℝ)) := by
    rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
      Fin.prod_univ_eq_prod_range (fun j ↦
        Real.sqrt ((j.factorial : ℝ) / ((j + α).factorial : ℝ)) ^ 2 *
          ((-1 : ℝ) ^ j / (j.factorial : ℝ)) ^ 2),
      one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Real.sq_sqrt (by positivity), div_pow, ← pow_mul, mul_comm j 2, pow_mul, neg_one_sq,
      one_pow]
    have hj : (j.factorial : ℝ) ≠ 0 := by positivity
    have hja : ((j + α).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hj, hja]
  calc
    _ = ((∏ j : Fin N, Real.sqrt ((j.1.factorial : ℝ) / ((j.1 + α).factorial : ℝ))) *
          (∏ j : Fin N, (-1 : ℝ) ^ j.1 / (j.1.factorial : ℝ))) ^ 2 *
        (∏ i : Fin N, x i ^ ((α : ℝ) / 2) * Real.exp (-x i / 2)) ^ 2 *
        (Matrix.vandermonde x).det ^ 2 := by ring
    _ = _ := by rw [hfac, hwx]

/-- **Andréief's identity** for finite product measures:
$\int_{E^N} \det(f_j(x_i)) \det(g_j(x_i)) \, d\nu^{\otimes N}(x) =
N! \det\bigl(\int_E f_i(t) g_j(t) \, d\nu(t)\bigr)$. -/
theorem andreief_integral {E : Type*} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    (N : ℕ) (f g : Fin N → E → ℝ) (hfg : ∀ i j, Integrable (fun t ↦ f i t * g j t) ν) :
    ∫ x : Fin N → E,
      (Matrix.of fun i j : Fin N ↦ f j (x i)).det *
        (Matrix.of fun i j : Fin N ↦ g j (x i)).det
      ∂Measure.pi (fun _ : Fin N ↦ ν) =
      (N.factorial : ℝ) * (Matrix.of fun i j : Fin N ↦ ∫ t, f i t * g j t ∂ν).det := by
  have hdet_row : ∀ (h : Fin N → E → ℝ) (x : Fin N → E),
      (Matrix.of fun i j : Fin N ↦ h j (x i)).det =
        ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin N, h (σ i) (x i) := by
    intro h x; rw [← Matrix.det_transpose, Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  have hexpand : (fun x : Fin N → E ↦
      (Matrix.of fun i j : Fin N ↦ f j (x i)).det *
        (Matrix.of fun i j : Fin N ↦ g j (x i)).det) =
      fun x : Fin N → E ↦ ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
          ∏ i : Fin N, (f (σ i) (x i) * g (τ i) (x i)) := by
    ext x; rw [hdet_row f x, hdet_row g x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ ↦ by rw [Finset.prod_mul_distrib]; ring
  rw [hexpand]
  have hint_prod : ∀ σ τ : Equiv.Perm (Fin N),
      Integrable (fun x : Fin N → E ↦ ∏ i : Fin N, (f (σ i) (x i) * g (τ i) (x i)))
        (Measure.pi (fun _ : Fin N ↦ ν)) :=
    fun σ τ ↦ MeasureTheory.Integrable.fintype_prod fun i ↦ hfg (σ i) (τ i)
  rw [integral_finsetSum _ fun σ _ ↦
    integrable_finsetSum _ fun τ _ ↦ (hint_prod σ τ).const_mul _]
  have hinner : ∀ σ : Equiv.Perm (Fin N),
      (∫ x : Fin N → E, ∑ τ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
          ∏ i : Fin N, (f (σ i) (x i) * g (τ i) (x i)) ∂Measure.pi (fun _ : Fin N ↦ ν)) =
        (Matrix.of fun i j : Fin N ↦ ∫ t, f i t * g j t ∂ν).det := by
    intro σ
    rw [integral_finsetSum _ fun τ _ ↦ (hint_prod σ τ).const_mul _]
    simp_rw [integral_const_mul,
      fun τ : Equiv.Perm (Fin N) ↦ MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Fin N ↦ ν) (fun i t ↦ f (σ i) t * g (τ i) t)]
    let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ ∫ t, f i t * g j t ∂ν
    have hreidx : ∀ τ : Equiv.Perm (Fin N),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
          (∏ i : Fin N, ∫ t, f (σ i) t * g (τ i) t ∂ν) =
          ((Equiv.Perm.sign (τ * σ⁻¹) : ℤ) : ℝ) * ∏ j : Fin N, M j ((τ * σ⁻¹) j) := fun τ ↦ by
      rw [show ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) =
          ((Equiv.Perm.sign (τ * σ⁻¹) : ℤ) : ℝ) by
        rw [map_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul, mul_comm]]
      congr 1; rw [← Equiv.prod_comp σ⁻¹ (fun i : Fin N ↦ ∫ t, f (σ i) t * g (τ i) t ∂ν)]
      exact Finset.prod_congr rfl fun j _ ↦ by
        simp only [M, Matrix.of_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
          Equiv.apply_symm_apply]
    simp_rw [hreidx]
    have hsum_eq : (∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign (τ * σ⁻¹) : ℤ) : ℝ) * ∏ j : Fin N, M j ((τ * σ⁻¹) j)) =
        ∑ ρ : Equiv.Perm (Fin N), ((Equiv.Perm.sign ρ : ℤ) : ℝ) * ∏ j : Fin N, M j (ρ j) :=
      Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ (fun _ ↦ rfl)
    rw [hsum_eq, ← Matrix.det_transpose, Matrix.det_apply]
    exact Finset.sum_congr rfl fun ρ _ ↦ by simp [M, Units.smul_def, zsmul_eq_mul]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

private lemma integral_lue_on_subset (N α : ℕ) {s : Set ℝ} (hs : MeasurableSet s)
    (hs0 : s ⊆ Ioi (0 : ℝ)) :
    (∫ x : Fin N → ℝ, (∏ i : Fin N, x i ^ α * Real.exp (-x i)) * (Matrix.vandermonde x).det ^ 2
      ∂Measure.pi (fun _ : Fin N ↦ volume.restrict s)) =
      luePartition N α *
        (Matrix.of fun i j : Fin N ↦ ∫ t in s, laguerreFun α i.1 t * laguerreFun α j.1 t).det := by
  let C : ℝ := ∏ j ∈ Finset.range N, ((j.factorial : ℝ) * ((j + α).factorial : ℝ))
  have hC_pos : 0 < C := Finset.prod_pos fun j _ ↦ by positivity
  have hae : ∀ᵐ x : Fin N → ℝ ∂Measure.pi (fun _ : Fin N ↦ volume.restrict s),
      ∀ i : Fin N, 0 < x i := by
    rw [← Measure.restrict_pi_pi]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ hs)] with x hx i
    exact hs0 (hx i (Set.mem_univ i))
  have hcongr : (fun x : Fin N → ℝ ↦
      (∏ i : Fin N, x i ^ α * Real.exp (-x i)) * (Matrix.vandermonde x).det ^ 2) =ᵐ[
      Measure.pi (fun _ : Fin N ↦ volume.restrict s)]
      fun x : Fin N → ℝ ↦ C * ((Matrix.of fun i j : Fin N ↦ laguerreFun α j.1 (x i)).det *
        (Matrix.of fun i j : Fin N ↦ laguerreFun α j.1 (x i)).det) := by
    filter_upwards [hae] with x hx
    have hsq := det_laguerreFun_sq N α (fun i ↦ (hx i).le)
    rw [sq] at hsq
    have hmul := congrArg (C * ·) hsq
    dsimp only [C] at hC_pos hmul ⊢
    rw [hmul]; field_simp [hC_pos.ne']
  rw [integral_congr_ae hcongr, integral_const_mul,
    andreief_integral (volume.restrict s) N
      (fun j t ↦ laguerreFun α j.1 t) (fun j t ↦ laguerreFun α j.1 t)
      (fun i j ↦ (integrableOn_laguerreFun_mul α i.1 j.1).mono_set hs0),
    luePartition_def]
  change C * ((N.factorial : ℝ) * _) = (N.factorial : ℝ) * C * _; ring

/-- Exact LUE normalization integral over $(0, \infty)^N$:
$\int_{(0, \infty)^N} \prod_i x_i^\alpha e^{-x_i} \, \Delta(x)^2 \, dx = Z_{N, \alpha}$. -/
theorem integral_lue_Ioi_zero (N α : ℕ) :
    (∫ x : Fin N → ℝ, (∏ i : Fin N, x i ^ α * Real.exp (-x i)) * (Matrix.vandermonde x).det ^ 2
      ∂Measure.pi (fun _ : Fin N ↦ volume.restrict (Ioi (0 : ℝ)))) = luePartition N α := by
  rw [integral_lue_on_subset N α measurableSet_Ioi Subset.rfl]
  have hgram : (Matrix.of fun i j : Fin N ↦
      ∫ t in Ioi (0 : ℝ), laguerreFun α i.1 t * laguerreFun α j.1 t) = 1 := by
    ext i j; simp [integral_laguerreFun_mul, Matrix.one_apply, Fin.ext_iff]
  rw [hgram, Matrix.det_one, mul_one]

private lemma det_one_sub_eq_sum_minors {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    (1 - B).det = ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k *
      ∑ s ∈ Finset.univ.powersetCard k,
        (B.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)).det := by
  have hadd : (1 - B).det = ∑ s : Finset (Fin N),
      Matrix.det (Matrix.of (s.piecewise (-B).row (1 : Matrix (Fin N) (Fin N) ℝ).row)) := by
    change Matrix.detRowAlternating (fun i ↦ (1 : Matrix (Fin N) (Fin N) ℝ) i + (-B) i) = _
    conv_lhs =>
      rw [show (fun i ↦ (1 : Matrix (Fin N) (Fin N) ℝ) i + (-B) i) =
          (fun i ↦ (-B) i) + (fun i ↦ (1 : Matrix (Fin N) (Fin N) ℝ) i) from
        funext fun i ↦ add_comm _ _, Matrix.detRowAlternating.map_add_univ]
    rfl
  have hterm : ∀ s : Finset (Fin N),
      Matrix.det (Matrix.of (s.piecewise (-B).row (1 : Matrix (Fin N) (Fin N) ℝ).row)) =
        (-1 : ℝ) ^ s.card *
          (B.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)).det := fun s ↦ by
    have hsmul : Matrix.of (s.piecewise (-B).row (1 : Matrix (Fin N) (Fin N) ℝ).row) =
        Matrix.of fun i j ↦ (if i ∈ s then (-1 : ℝ) else 1) *
          Matrix.of (s.piecewise B.row (1 : Matrix (Fin N) (Fin N) ℝ).row) i j := by
      ext i j; simp only [Matrix.of_apply, Finset.piecewise]; split_ifs
      · change (-B) i j = -1 * B i j; simp
      · simp
    rw [hsmul, Matrix.det_mul_column, Matrix.det_piecewise_one_eq_submatrix_det]
    simp only [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [hadd]; simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (N + 1)) (g := Finset.card)
    (fun s _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.powersetCard_eq_filter]
  exact Finset.sum_congr (by ext s; simp) fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]

private lemma fredholmTerm_finiteRank {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [SigmaFinite ν] (N : ℕ) (φ : Fin N → E → ℝ)
    (hφ : ∀ i j, Integrable (fun t ↦ φ i t * φ j t) ν) (k : ℕ) :
    fredholmTerm ν (fun x y ↦ ∑ m : Fin N, φ m x * φ m y) k =
      (k.factorial : ℝ) * ∑ s ∈ Finset.univ.powersetCard k,
        ((Matrix.of fun i j : Fin N ↦ ∫ t, φ i t * φ j t ∂ν).submatrix
          (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)).det := by
  let G : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ ∫ t, φ i t * φ j t ∂ν
  rw [fredholmTerm_def]
  have hexpand : (fun x : Fin k → E ↦
      (Matrix.of fun i j : Fin k ↦ ∑ m : Fin N, φ m (x i) * φ m (x j)).det) =
      fun x : Fin k → E ↦ ∑ c : Fin k → Fin N, ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin k, (φ (c i) (x i) * φ (c (σ⁻¹ i)) (x i)) := by
    ext x; rw [← Matrix.det_transpose, Matrix.det_apply]
    have h1 : ∀ σ : Equiv.Perm (Fin k),
        (∏ i : Fin k, ∑ m : Fin N, φ m (x i) * φ m (x (σ i))) =
          ∑ c : Fin k → Fin N, ∏ i : Fin k, (φ (c i) (x i) * φ (c (σ⁻¹ i)) (x i)) := by
      intro σ; rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; congr 1
      rw [← Equiv.prod_comp σ⁻¹ (fun i : Fin k ↦ φ (c i) (x (σ i)))]
      exact Finset.prod_congr rfl fun j _ ↦ by simp
    simp_rw [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul, h1,
      Finset.mul_sum]
    exact Finset.sum_comm
  rw [hexpand]
  have hint : ∀ (c : Fin k → Fin N) (σ : Equiv.Perm (Fin k)),
      Integrable (fun x : Fin k → E ↦ ∏ i : Fin k, (φ (c i) (x i) * φ (c (σ⁻¹ i)) (x i)))
        (Measure.pi (fun _ : Fin k ↦ ν)) :=
    fun c σ ↦ MeasureTheory.Integrable.fintype_prod fun i ↦ hφ (c i) (c (σ⁻¹ i))
  rw [integral_finsetSum _ fun c _ ↦
    integrable_finsetSum _ fun σ _ ↦ (hint c σ).const_mul _]
  have hsum_c : ∀ c : Fin k → Fin N,
      (∫ x : Fin k → E, ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin k, (φ (c i) (x i) * φ (c (σ⁻¹ i)) (x i)) ∂Measure.pi (fun _ : Fin k ↦ ν)) =
        (Matrix.of fun i j : Fin k ↦ G (c i) (c j)).det := by
    intro c; rw [integral_finsetSum _ fun σ _ ↦ (hint c σ).const_mul _]
    simp_rw [integral_const_mul,
      fun σ : Equiv.Perm (Fin k) ↦ MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Fin k ↦ ν) (fun i t ↦ φ (c i) t * φ (c (σ⁻¹ i)) t)]
    change (∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin k, G (c i) (c (σ⁻¹ i))) = _
    rw [Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _
      (fun τ : Equiv.Perm (Fin k) ↦ ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin k, G (c i) (c (τ i)))
      (fun σ ↦ by simp [Equiv.Perm.sign_inv]),
      ← Matrix.det_transpose, Matrix.det_apply]
    exact Finset.sum_congr rfl fun τ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  simp_rw [hsum_c]
  have hfilter : (∑ c : Fin k → Fin N, (Matrix.of fun i j : Fin k ↦ G (c i) (c j)).det) =
      ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin N ↦ Function.Injective c),
        (Matrix.of fun i j : Fin k ↦ G (c i) (c j)).det := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc ↦ ?_
    have hni : ¬ Function.Injective c := by simpa using hc
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨i₁, i₂, heq_c, hne⟩ := hni
    exact Matrix.det_zero_of_row_eq hne (funext fun j ↦ by simp [heq_c])
  rw [hfilter, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.powersetCard k)
    (g := fun c : Fin k → Fin N ↦ Finset.image c Finset.univ)
    (fun c hc ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hc).2, Finset.card_univ,
        Fintype.card_fin]⟩),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hscard : s.card = k := (Finset.mem_powersetCard.mp hs).2
  let S : Finset (Fin k → Fin N) :=
    (Finset.univ.filter (fun c : Fin k → Fin N ↦ Function.Injective c)).filter
      (fun c ↦ Finset.image c Finset.univ = s)
  let toEquiv : ∀ c ∈ S, Fin k ≃ s := fun c hc ↦
    Equiv.ofBijective
      (fun i ↦ ⟨c i, (Finset.mem_filter.mp hc).2 ▸ Finset.mem_image_of_mem c (Finset.mem_univ i)⟩)
      ⟨fun i j hij ↦
        (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2 (congrArg Subtype.val hij),
       fun ⟨y, hy⟩ ↦ by
         rw [← (Finset.mem_filter.mp hc).2, Finset.mem_image] at hy
         obtain ⟨i, _, hi⟩ := hy; exact ⟨i, Subtype.ext hi⟩⟩
  have hconst : ∀ c ∈ S, (Matrix.of fun i j : Fin k ↦ G (c i) (c j)).det =
      (G.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)).det := fun c hc ↦ by
    have hsub : (Matrix.of fun i j : Fin k ↦ G (c i) (c j)) =
        (G.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)).submatrix
          (toEquiv c hc) (toEquiv c hc) := by ext i j; rfl
    rw [hsub, Matrix.det_submatrix_equiv_self (toEquiv c hc)]
  change (∑ c ∈ S, (Matrix.of fun i j : Fin k ↦ G (c i) (c j)).det) = _
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; congr 1
  have heq_card : Fintype.card (Fin k ≃ s) = k.factorial := by
    have he : Fin k ≃ s := Fintype.equivOfCardEq (by simp [hscard])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) he.symm),
      Fintype.card_perm, Fintype.card_fin]
  rw [← heq_card]; symm; congr 1
  change (Finset.univ : Finset (Fin k ≃ s)).card = S.card
  refine Finset.card_bij (fun (e : Fin k ≃ s) _ ↦ fun i ↦ (e i).1)
    (fun e _ ↦ by
      dsimp only [S]; rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun i j hij ↦ e.injective (Subtype.ext hij)⟩, ?_⟩
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩)
    (fun _ _ _ _ h ↦ Equiv.ext fun i ↦ Subtype.ext (congrFun h i))
    (fun c hc ↦ ⟨toEquiv c hc, Finset.mem_univ _, rfl⟩)

/-- **LUE Largest-Eigenvalue CDF = Fredholm Determinant**: for every $N, \alpha \in \mathbb{N}$
and $r \ge 0$, the LUE gap probability on $(0, r)^N$ equals the Fredholm determinant of
`laguerreKernel N α` on $(r, \infty)$. -/
theorem lue_cdf_eq_fredholmDet (N α : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (luePartition N α)⁻¹ *
      (∫ x : Fin N → ℝ, (∏ i : Fin N, x i ^ α * Real.exp (-x i)) * (Matrix.vandermonde x).det ^ 2
        ∂Measure.pi (fun _ : Fin N ↦ volume.restrict (Ioo (0 : ℝ) r))) =
      fredholmDet (volume.restrict (Ioi r)) (laguerreKernel N α) := by
  have hint_Ioi_r : ∀ i j : Fin N,
      IntegrableOn (fun t : ℝ ↦ laguerreFun α i.1 t * laguerreFun α j.1 t) (Ioi r) :=
    fun i j ↦ (integrableOn_laguerreFun_mul α i.1 j.1).mono_set (Ioi_subset_Ioi hr)
  let B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦
    ∫ t in Ioi r, laguerreFun α i.1 t * laguerreFun α j.1 t
  have hIoo_eq : (Matrix.of fun i j : Fin N ↦
      ∫ t in Ioo (0 : ℝ) r, laguerreFun α i.1 t * laguerreFun α j.1 t) = 1 - B := by
    ext i j
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply, B, Fin.ext_iff]
    have hsplit : (∫ t in Ioo (0 : ℝ) r, laguerreFun α i.1 t * laguerreFun α j.1 t) +
        (∫ t in Ioi r, laguerreFun α i.1 t * laguerreFun α j.1 t) =
        ∫ t in Ioi (0 : ℝ), laguerreFun α i.1 t * laguerreFun α j.1 t := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          ((integrableOn_laguerreFun_mul α i.1 j.1).mono_set Ioc_subset_Ioi_self)
          (hint_Ioi_r i j),
        Ioc_union_Ioi_eq_Ioi hr]
    rw [integral_laguerreFun_mul] at hsplit; linarith
  rw [integral_lue_on_subset N α measurableSet_Ioo Ioo_subset_Ioi_self, hIoo_eq,
    inv_mul_cancel_left₀ (luePartition_pos N α).ne', det_one_sub_eq_sum_minors B, fredholmDet_def]
  have hker :
      laguerreKernel N α = fun x y ↦ ∑ m : Fin N, laguerreFun α m.1 x * laguerreFun α m.1 y := by
    ext x y; rw [laguerreKernel_def, ← Fin.sum_univ_eq_sum_range]
  rw [hker, tsum_eq_sum (s := Finset.range (N + 1))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fredholmTerm_finiteRank (volume.restrict (Ioi r)) N (fun m t ↦ laguerreFun α m.1 t)
      hint_Ioi_r k]
    have hk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
    change (-1 : ℝ) ^ k * ∑ s ∈ Finset.univ.powersetCard k,
        (B.submatrix Subtype.val Subtype.val).det =
      (-1 : ℝ) ^ k / (k.factorial : ℝ) * ((k.factorial : ℝ) *
        ∑ s ∈ Finset.univ.powersetCard k, (B.submatrix Subtype.val Subtype.val).det)
    field_simp [hk_ne]
  · intro k hk
    rw [fredholmTerm_finiteRank (volume.restrict (Ioi r)) N (fun m t ↦ laguerreFun α m.1 t)
      hint_Ioi_r k]
    have hgt : N < k := Nat.lt_of_succ_le (by simpa [Finset.mem_range] using hk)
    have hemp : (Finset.univ : Finset (Fin N)).powersetCard k = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using hgt)
    simp [hemp]

private lemma det_diagonal_conj {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) {g : Fin k → ℝ}
    (hg : ∀ i, g i ≠ 0) :
    (Matrix.of fun i j : Fin k ↦ (g j / g i) * M i j).det = M.det := by
  have hmat : (Matrix.of fun i j : Fin k ↦ (g j / g i) * M i j) =
      Matrix.diagonal (fun i ↦ (g i)⁻¹) * M * Matrix.diagonal g := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq']
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have hprod : (∏ i : Fin k, (g i)⁻¹) * (∏ i : Fin k, g i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ inv_mul_cancel₀ (hg i)
  linear_combination M.det * hprod

/-- **Gauge invariance of the Fredholm determinant**: for every $r \ge 0$, the Fredholm
determinants of `laguerreKernel N α` and `laguerreConjKernel N α` on $(r, \infty)$ coincide. -/
theorem fredholmDet_laguerreKernel_eq_conj (N α : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    fredholmDet (volume.restrict (Ioi r)) (laguerreKernel N α) =
      fredholmDet (volume.restrict (Ioi r)) (laguerreConjKernel N α) := by
  rw [fredholmDet_def, fredholmDet_def]; congr 1; ext k; congr 1
  rw [fredholmTerm_def, fredholmTerm_def]
  refine integral_congr_ae ?_
  rw [← Measure.restrict_pi_pi]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)] with x hx
  have hxpos : ∀ i : Fin k, 0 < x i := fun i ↦ lt_of_le_of_lt hr (hx i (Set.mem_univ i))
  let g : Fin k → ℝ := fun i ↦ x i ^ ((α : ℝ) / 2) * Real.exp (x i / 2)
  have hg : ∀ i : Fin k, g i ≠ 0 := fun i ↦
    mul_ne_zero (Real.rpow_pos_of_pos (hxpos i) _).ne' (Real.exp_pos _).ne'
  symm
  have hmat : (Matrix.of fun i j : Fin k ↦ laguerreConjKernel N α (x i) (x j)) =
      Matrix.of fun i j : Fin k ↦
        (g j / g i) * (Matrix.of fun a b : Fin k ↦ laguerreKernel N α (x a) (x b)) i j := by
    ext i j; exact laguerreConjKernel_eq_gauge_mul_laguerreKernel N α (hxpos i) (hxpos j)
  rw [hmat, det_diagonal_conj _ hg]

end LUEFredholm

/-! ### 3. Exact Two-Circle Integral Representations and Factorization -/

section TwoCircleFactorization

/-- Complex-valued first circle integral factor $A_{M, N, R}^{\mathbb{C}}(\xi)$ in the two-circle
factorization of `laguerreConjKernel`. -/
noncomputable def laguerreCircleAComplex (M N : ℕ) (R : ℝ) (ξ : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
    Complex.exp (-(ξ : ℂ) * (1 - (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) *
      (1 - (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ M /
      ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ N *
      ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))

lemma laguerreCircleAComplex_def (M N : ℕ) (R : ℝ) (ξ : ℝ) :
    laguerreCircleAComplex M N R ξ =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-(ξ : ℂ) * (1 - (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) *
          (1 - (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ M /
          ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ N *
          ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := rfl

/-- Complex-valued second circle integral factor $B_{M, N, r}^{\mathbb{C}}(\eta)$ in the two-circle
factorization of `laguerreConjKernel`. -/
noncomputable def laguerreCircleBComplex (M N : ℕ) (r : ℝ) (η : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
    Complex.exp ((η : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) *
      (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ N /
      ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ M *
      ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))

lemma laguerreCircleBComplex_def (M N : ℕ) (r : ℝ) (η : ℝ) :
    laguerreCircleBComplex M N r η =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp ((η : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) *
          (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ N /
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ M *
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := rfl

/-- Real-valued first circle integral factor $A_{M, N, R}(\xi)$. -/
noncomputable def laguerreCircleA (M N : ℕ) (R : ℝ) (ξ : ℝ) : ℝ :=
  (laguerreCircleAComplex M N R ξ).re

lemma laguerreCircleA_def (M N : ℕ) (R : ℝ) (ξ : ℝ) :
    laguerreCircleA M N R ξ = (laguerreCircleAComplex M N R ξ).re := rfl

/-- Real-valued second circle integral factor $B_{M, N, r}(\eta)$. -/
noncomputable def laguerreCircleB (M N : ℕ) (r : ℝ) (η : ℝ) : ℝ :=
  (laguerreCircleBComplex M N r η).re

lemma laguerreCircleB_def (M N : ℕ) (r : ℝ) (η : ℝ) :
    laguerreCircleB M N r η = (laguerreCircleBComplex M N r η).re := rfl

private lemma im_circle_integral_eq_zero {f : ℝ → ℂ}
    (hconj : ∀ θ : ℝ, starRingEnd ℂ (f θ) = f (-θ)) :
    ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, f θ).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [map_mul, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal,
    ← intervalIntegral.intervalIntegral_conj]
  congr 1; simp_rw [hconj]
  simpa only [neg_neg] using intervalIntegral.integral_comp_neg f (a := -Real.pi) (b := Real.pi)

@[simp] theorem laguerreCircleAComplex_im (M N : ℕ) (R : ℝ) (ξ : ℝ) :
    (laguerreCircleAComplex M N R ξ).im = 0 := by
  rw [laguerreCircleAComplex_def]
  refine im_circle_integral_eq_zero fun θ ↦ ?_
  simp only [map_mul, map_div₀, map_pow, map_sub, map_one, map_neg, ← Complex.exp_conj,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg]

@[simp] theorem laguerreCircleBComplex_im (M N : ℕ) (r : ℝ) (η : ℝ) :
    (laguerreCircleBComplex M N r η).im = 0 := by
  rw [laguerreCircleBComplex_def]
  refine im_circle_integral_eq_zero fun θ ↦ ?_
  simp only [map_mul, map_div₀, map_pow, map_sub, map_one, ← Complex.exp_conj,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg]

lemma laguerreCircleAComplex_eq_ofReal (M N : ℕ) (R : ℝ) (ξ : ℝ) :
    laguerreCircleAComplex M N R ξ = (laguerreCircleA M N R ξ : ℂ) :=
  Complex.ext (by simp [laguerreCircleA_def]) (by simp)

lemma laguerreCircleBComplex_eq_ofReal (M N : ℕ) (r : ℝ) (η : ℝ) :
    laguerreCircleBComplex M N r η = (laguerreCircleB M N r η : ℂ) :=
  Complex.ext (by simp [laguerreCircleB_def]) (by simp)

private lemma integral_cexp_I_mul_int (k : ℤ) :
    (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one, ↓reduceIte]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [show ((Real.pi - -Real.pi : ℝ) : ℂ) = 2 * Real.pi by push_cast; ring, inv_mul_cancel₀ h2pi]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
    have hc : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [integral_exp_mul_complex hc]
    have hper : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      rw [show Complex.I * (k : ℂ) * (Real.pi : ℂ) =
          Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div, mul_zero]

private lemma integral_circle_pow_div_pow (c : ℂ) (hc : c ≠ 0) (a b : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        (c * Complex.exp (Complex.I * (θ : ℂ))) ^ a /
          (c * Complex.exp (Complex.I * (θ : ℂ))) ^ b =
      if a = b then 1 else 0 := by
  have heq : ∀ θ : ℝ,
      (c * Complex.exp (Complex.I * (θ : ℂ))) ^ a /
        (c * Complex.exp (Complex.I * (θ : ℂ))) ^ b =
      (c ^ a / c ^ b) *
        Complex.exp (Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := fun θ ↦ by
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_div_mul_comm,
      ← Complex.exp_sub]
    congr 2; push_cast; ring
  simp_rw [heq, intervalIntegral.integral_const_mul]
  rw [mul_left_comm, integral_cexp_I_mul_int]
  by_cases hab : a = b
  · subst hab; simp [div_self (pow_ne_zero a hc)]
  · have hne : (a : ℤ) - (b : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
    simp [hab, hne]

private lemma integral_circle_exp_mul_one_add_pow_mul_pow_div_pow
    (c : ℂ) (hc : c ≠ 0) (a : ℂ) (M p N : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (a * (c * Complex.exp (Complex.I * (θ : ℂ)))) *
          (1 + c * Complex.exp (Complex.I * (θ : ℂ))) ^ M *
          (c * Complex.exp (Complex.I * (θ : ℂ))) ^ p /
          (c * Complex.exp (Complex.I * (θ : ℂ))) ^ N =
      if p ≤ N then
        ∑ k ∈ Finset.range (N - p + 1),
          a ^ k / (k.factorial : ℂ) * ((M.choose (N - p - k) : ℕ) : ℂ)
      else 0 := by
  let z : ℝ → ℂ := fun θ ↦ c * Complex.exp (Complex.I * (θ : ℂ))
  let F : ℕ → ℝ → ℂ := fun k θ ↦
    (a ^ k / (k.factorial : ℂ)) * (z θ ^ (k + p) * (1 + z θ) ^ M / z θ ^ N)
  let bound : ℕ → ℝ := fun k ↦
    ((‖a‖ * ‖c‖) ^ k / (k.factorial : ℝ)) * (‖c‖ ^ p * (1 + ‖c‖) ^ M / ‖c‖ ^ N)
  have hnorm_z : ∀ θ : ℝ, ‖z θ‖ = ‖c‖ := fun θ ↦ by simp [z]
  have hz_ne : ∀ θ : ℝ, z θ ≠ 0 := fun θ ↦ mul_ne_zero hc (Complex.exp_ne_zero _)
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (volume.restrict (uIoc (-Real.pi) Real.pi)) :=
    fun k ↦ Continuous.aestronglyMeasurable (by
      dsimp only [F, z]; fun_prop (disch := intro θ; exact pow_ne_zero N (hz_ne θ)))
  have h_bound : ∀ k : ℕ, ∀ᵐ θ ∂volume, θ ∈ uIoc (-Real.pi) Real.pi → ‖F k θ‖ ≤ bound k := by
    intro k; refine Eventually.of_forall fun θ _ ↦ ?_
    dsimp only [F, bound]
    simp only [norm_mul, norm_div, norm_pow, hnorm_z θ, Complex.norm_natCast]
    have h1 : ‖1 + z θ‖ ≤ 1 + ‖c‖ := (norm_add_le _ _).trans (by rw [norm_one, hnorm_z θ])
    have hmul := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 M)
          (pow_nonneg (norm_nonneg c) (k + p)))
        (pow_nonneg (norm_nonneg c) N))
      (div_nonneg (pow_nonneg (norm_nonneg a) k) (Nat.cast_nonneg k.factorial))
    refine hmul.trans_eq ?_; rw [mul_pow, pow_add]; ring
  have hsum := (intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ bound k) hF_meas h_bound
    (Eventually.of_forall fun _ _ ↦ (Real.summable_pow_div_factorial (‖a‖ * ‖c‖)).mul_right _)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ ↦ by
      have hexp :
          HasSum (fun k : ℕ ↦ (a * z θ) ^ k / (k.factorial : ℂ)) (Complex.exp (a * z θ)) := by
        rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _
      refine (hexp.mul_right ((1 + z θ) ^ M * z θ ^ p / z θ ^ N)).congr_fun fun k ↦ ?_
      dsimp only [F]; rw [mul_pow, pow_add]; ring)).mul_left (2 * Real.pi : ℂ)⁻¹
  have hterm : ∀ k : ℕ,
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, F k θ =
        if k + p ≤ N then a ^ k / (k.factorial : ℂ) * ((M.choose (N - (k + p)) : ℕ) : ℂ)
        else 0 := by
    intro k
    have hexp_F : ∀ θ : ℝ, F k θ =
        (a ^ k / (k.factorial : ℂ)) * ∑ j ∈ Finset.range (M + 1),
          ((M.choose j : ℕ) : ℂ) * (z θ ^ (k + p + j) / z θ ^ N) := fun θ ↦ by
      dsimp only [F]; rw [add_comm (1 : ℂ) (z θ), add_pow, Finset.mul_sum, Finset.sum_div]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, pow_add]; ring
    simp_rw [hexp_F, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_finsetSum fun j _ ↦
      (by fun_prop (disch := intro θ; exact pow_ne_zero N (hz_ne θ)) :
        Continuous _).intervalIntegrable _ _,
      mul_left_comm, Finset.mul_sum]
    have hinner : ∑ j ∈ Finset.range (M + 1),
        (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
          ((M.choose j : ℕ) : ℂ) * (z θ ^ (k + p + j) / z θ ^ N) =
        if k + p ≤ N then ((M.choose (N - (k + p)) : ℕ) : ℂ) else 0 := by
      have hj_eq : ∀ j ∈ Finset.range (M + 1),
          (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
            ((M.choose j : ℕ) : ℂ) * (z θ ^ (k + p + j) / z θ ^ N) =
          if k + p + j = N then ((M.choose j : ℕ) : ℂ) else 0 := fun j _ ↦ by
        rw [intervalIntegral.integral_const_mul, mul_left_comm, integral_circle_pow_div_pow c hc]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hj_eq]
      split_ifs with hkp
      · by_cases hM : N - (k + p) ≤ M
        · rw [Finset.sum_eq_single (N - (k + p))
            (fun j _ hjne ↦ ite_eq_right_iff.mpr fun h ↦ (hjne (by omega)).elim)
            (fun hmem ↦ (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hM))).elim)]
          simp [Nat.add_sub_of_le hkp]
        · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hM), Nat.cast_zero]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact ite_eq_right_iff.mpr fun h ↦ by omega
      · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hinner]; split_ifs <;> ring
  have hsum' := hsum.congr_fun fun k ↦ (hterm k).symm
  have hsum_eq : (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (a * z θ) * (1 + z θ) ^ M * z θ ^ p / z θ ^ N =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (a * z θ) * ((1 + z θ) ^ M * z θ ^ p / z θ ^ N) := by
    congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [hsum_eq]
  split_ifs with hpN
  · have hfin : HasSum (fun k : ℕ ↦
        if k + p ≤ N then a ^ k / (k.factorial : ℂ) * ((M.choose (N - (k + p)) : ℕ) : ℂ) else 0)
        (∑ k ∈ Finset.range (N - p + 1),
          if k + p ≤ N then a ^ k / (k.factorial : ℂ) * ((M.choose (N - (k + p)) : ℕ) : ℂ)
          else 0) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦
        ite_eq_right_iff.mpr fun h ↦ (hk (Finset.mem_range.mpr (by omega))).elim
    rw [hsum'.unique hfin]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k + p ≤ N := by have := Finset.mem_range.mp hk; omega
    simp only [hk', ↓reduceIte, show N - (k + p) = N - p - k by omega]
  · exact hsum'.unique (by
      have h0 : ∀ k : ℕ, (if k + p ≤ N then a ^ k / (k.factorial : ℂ) *
          ((M.choose (N - (k + p)) : ℕ) : ℂ) else 0) = 0 := fun k ↦
        ite_eq_right_iff.mpr fun h ↦ by omega
      simp_rw [h0]; exact hasSum_zero)

private lemma integral_circle_laguerrePoly_aux (n α : ℕ) {c : ℂ} (hc : c ≠ 0) (x : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-(x : ℂ) * (1 + c * Complex.exp (Complex.I * (θ : ℂ)))) *
          (1 + c * Complex.exp (Complex.I * (θ : ℂ))) ^ (n + α) /
          (c * Complex.exp (Complex.I * (θ : ℂ))) ^ n =
      ((Real.exp (-x) * laguerrePoly α n x : ℝ) : ℂ) := by
  have hsplit : ∀ θ : ℝ,
      Complex.exp (-(x : ℂ) * (1 + c * Complex.exp (Complex.I * (θ : ℂ)))) *
        (1 + c * Complex.exp (Complex.I * (θ : ℂ))) ^ (n + α) /
        (c * Complex.exp (Complex.I * (θ : ℂ))) ^ n =
      Complex.exp (-(x : ℂ)) *
        (Complex.exp (-(x : ℂ) * (c * Complex.exp (Complex.I * (θ : ℂ)))) *
          (1 + c * Complex.exp (Complex.I * (θ : ℂ))) ^ (n + α) *
          (c * Complex.exp (Complex.I * (θ : ℂ))) ^ 0 /
          (c * Complex.exp (Complex.I * (θ : ℂ))) ^ n) := fun θ ↦ by
    rw [pow_zero, mul_one, mul_add, mul_one, Complex.exp_add]; ring
  simp_rw [hsplit, intervalIntegral.integral_const_mul]
  rw [mul_left_comm,
    integral_circle_exp_mul_one_add_pow_mul_pow_div_pow c hc (-(x : ℂ)) (n + α) 0 n]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, laguerrePoly_def]
  push_cast; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [neg_eq_neg_one_mul (x : ℂ), mul_pow]; ring

/-- Exact single-polynomial circle integral representation for $e^{-x} L_n^{(\alpha)}(x)$. -/
theorem integral_circle_laguerrePoly_one_add (n α : ℕ) {R : ℝ} (hR : 0 < R) (x : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-(x : ℂ) * (1 + (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) *
          (1 + (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (n + α) /
          ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ n =
      ((Real.exp (-x) * laguerrePoly α n x : ℝ) : ℂ) :=
  integral_circle_laguerrePoly_aux n α (Complex.ofReal_ne_zero.mpr hR.ne') x

/-- Exact single-polynomial circle integral representation for
$\frac{n!}{(n + \alpha)!} y^\alpha L_n^{(\alpha)}(y)$. -/
theorem integral_circle_laguerrePoly_sub_one (n α : ℕ) {r : ℝ} (hr : 0 < r) (y : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp ((y : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) *
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - 1) ^ n /
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (n + α) =
      (((n.factorial : ℝ) / ((n + α).factorial : ℝ) * y ^ α * laguerrePoly α n y : ℝ) : ℂ) := by
  have hsplit : ∀ θ : ℝ,
      Complex.exp ((y : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) *
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - 1) ^ n /
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (n + α) =
      (-1 : ℂ) ^ α *
        (Complex.exp (-(y : ℂ) * ((-(r : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)))) *
          (1 + (-(r : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) ^ n *
          ((-(r : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) ^ 0 /
          ((-(r : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) ^ (n + α)) := fun θ ↦ by
    have hsplit_u : ∀ u : ℂ, u ≠ 0 →
        Complex.exp ((y : ℂ) * u) * (u - 1) ^ n / u ^ (n + α) =
        (-1 : ℂ) ^ α *
          (Complex.exp (-(y : ℂ) * (-u)) * (1 + -u) ^ n * (-u) ^ 0 / (-u) ^ (n + α)) := by
      intro u hu
      have hne1 : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      have hne2 : (-1 : ℂ) ^ α ≠ 0 := pow_ne_zero α (by norm_num)
      have hne3 : u ^ (n + α) ≠ 0 := pow_ne_zero (n + α) hu
      rw [pow_zero, mul_one, neg_mul_neg, ← sub_eq_add_neg,
        show u - 1 = -(1 - u) by ring, neg_pow (1 - u) n, neg_pow u (n + α), pow_add (-1 : ℂ) n α]
      field_simp [hne1, hne2, hne3]
      rw [← pow_mul (-1 : ℂ), mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul]
    simpa only [neg_mul] using hsplit_u ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _))
  simp_rw [hsplit, intervalIntegral.integral_const_mul]
  rw [mul_left_comm, integral_circle_exp_mul_one_add_pow_mul_pow_div_pow (-(r : ℂ))
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne')) (-(y : ℂ)) n 0 (n + α)]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  rw [Finset.mul_sum, laguerrePoly_def]; push_cast; rw [Finset.mul_sum]
  rw [show n + α + 1 = α + (n + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp hj; omega)]; simp, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.add_comm α k, show n + α - (k + α) = n - k by omega]
  have hnat : n.choose (n - k) * (n + α).factorial * k.factorial =
      (k + α).factorial * n.factorial * (n + α).choose (n - k) := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n - k)) ?_
    have ha := Nat.choose_mul_factorial_mul_factorial hkn
    have hb := Nat.choose_mul_factorial_mul_factorial (show n - k ≤ n + α by omega)
    rw [show n + α - (n - k) = k + α by omega] at hb; rw [Nat.choose_symm hkn]
    calc
      (n - k).factorial * (n.choose k * (n + α).factorial * k.factorial) =
          (n.choose k * k.factorial * (n - k).factorial) * (n + α).factorial := by ring
      _ = n.factorial * ((n + α).choose (n - k) * (n - k).factorial * (k + α).factorial) := by
          rw [ha, hb]
      _ = _ := by ring
  have hrat : ((n.choose (n - k) : ℕ) : ℂ) / ((k + α).factorial : ℂ) =
      (n.factorial : ℂ) / ((n + α).factorial : ℂ) *
        ((Nat.choose (n + α) (n - k) : ℕ) : ℂ) / (k.factorial : ℂ) := by
    have h1 : ((k + α).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((n + α).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1, h2, h3]; exact_mod_cast hnat
  have hpow : (-1 : ℂ) ^ α * (-(y : ℂ)) ^ (k + α) = (-1 : ℂ) ^ k * (y : ℂ) ^ α * (y : ℂ) ^ k := by
    rw [neg_eq_neg_one_mul (y : ℂ), mul_pow, pow_add (-1 : ℂ) k α, pow_add (y : ℂ) k α]
    have hm1 : (-1 : ℂ) ^ α * (-1 : ℂ) ^ α = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-1 : ℂ) ^ k * (y : ℂ) ^ k * (y : ℂ) ^ α * hm1
  calc
    _ = ((-1 : ℂ) ^ α * (-(y : ℂ)) ^ (k + α)) *
          (((n.choose (n - k) : ℕ) : ℂ) / ((k + α).factorial : ℂ)) := by ring
    _ = _ := by rw [hpow, hrat]; ring

private lemma integral_circle_vanish_pole (α : ℕ) {R r : ℝ} (hR : 0 < R) (hRr : R + r < 1)
    (x : ℝ) {u : ℂ} (hu : ‖u‖ = r) :
    ∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (-(x : ℂ) * (1 - (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) *
        (1 - (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ α *
        ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) /
        (1 - (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - u) = 0 := by
  let z : ℝ → ℂ := fun θ ↦ (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hnorm_z : ∀ θ : ℝ, ‖z θ‖ = R := fun θ ↦ by simp [z, abs_of_pos hR]
  have h1u_lb : 1 - r ≤ ‖1 - u‖ := by
    have h := norm_sub_norm_le (1 : ℂ) u; rw [norm_one, hu] at h; exact h
  have h1r_pos : 0 < 1 - r := by linarith
  have h1u_ne : 1 - u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le h1r_pos h1u_lb)
  have hratio_lt : R / (1 - r) < 1 := (div_lt_one h1r_pos).mpr (by linarith)
  let F : ℕ → ℝ → ℂ := fun k θ ↦
    (1 - u)⁻¹ ^ (k + 1) *
      (Complex.exp (-(x : ℂ) * (1 - z θ)) * (1 - z θ) ^ α * z θ ^ (k + 1))
  let bound : ℕ → ℝ := fun k ↦
    (Real.exp (|x| * (1 + R)) * (1 + R) ^ α * (R / (1 - r))) * (R / (1 - r)) ^ k
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (volume.restrict (uIoc (-Real.pi) Real.pi)) :=
    fun k ↦ Continuous.aestronglyMeasurable (by dsimp only [F, z]; fun_prop)
  have h_bound : ∀ k : ℕ, ∀ᵐ θ ∂volume, θ ∈ uIoc (-Real.pi) Real.pi → ‖F k θ‖ ≤ bound k := by
    intro k; refine Eventually.of_forall fun θ _ ↦ ?_
    dsimp only [F, bound]
    simp only [norm_mul, norm_pow, norm_inv, hnorm_z θ, Complex.norm_exp]
    have h1z : ‖1 - z θ‖ ≤ 1 + R := (norm_sub_le _ _).trans (by rw [norm_one, hnorm_z θ])
    have hre : (-(x : ℂ) * (1 - z θ)).re ≤ |x| * (1 + R) := (Complex.re_le_norm _).trans (by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h1z (abs_nonneg x))
    have hprod := mul_le_mul
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ h1r_pos h1u_lb) (k + 1))
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (Real.exp_le_exp.mpr hre) (pow_le_pow_left₀ (norm_nonneg _) h1z α)
          (by positivity) (Real.exp_nonneg _))
        (pow_nonneg hR.le (k + 1)))
      (by positivity) (by positivity)
    refine hprod.trans_eq ?_; rw [div_pow, pow_succ, pow_succ, inv_pow]; ring
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ bound k) hF_meas h_bound
    (Eventually.of_forall fun _ _ ↦
      (summable_geometric_of_lt_one (by positivity) hratio_lt).mul_left _)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ ↦ by
      have hlt : ‖z θ / (1 - u)‖ < 1 := by
        rw [norm_div, hnorm_z θ]
        exact (div_lt_one (lt_of_lt_of_le h1r_pos h1u_lb)).mpr (lt_of_lt_of_le (by linarith) h1u_lb)
      have hgeom := (hasSum_geometric_of_norm_lt_one hlt).mul_left
        (Complex.exp (-(x : ℂ) * (1 - z θ)) * (1 - z θ) ^ α * z θ * (1 - u)⁻¹)
      have hden : (1 - u) * (1 - z θ / (1 - u)) = 1 - z θ - u := by field_simp [h1u_ne]; ring
      have htarget : Complex.exp (-(x : ℂ) * (1 - z θ)) * (1 - z θ) ^ α * z θ * (1 - u)⁻¹ *
          (1 - z θ / (1 - u))⁻¹ =
          Complex.exp (-(x : ℂ) * (1 - z θ)) * (1 - z θ) ^ α * z θ / (1 - z θ - u) := by
        rw [mul_assoc, ← mul_inv, hden, div_eq_mul_inv]
      rw [htarget] at hgeom
      exact hgeom.congr_fun fun k ↦ by dsimp only [F]; rw [div_pow, pow_succ, pow_succ]; ring)
  have hterm0 : ∀ k : ℕ, ∫ θ in (-Real.pi)..Real.pi, F k θ = 0 := fun k ↦ by
    have h0 := integral_circle_exp_mul_one_add_pow_mul_pow_div_pow (-(R : ℂ))
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hR.ne')) (-(x : ℂ)) α (k + 1) 0
    simp only [show ¬ k + 1 ≤ 0 by omega, ↓reduceIte, pow_zero, div_one] at h0
    have h2pi : (2 * Real.pi : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hint0 := (mul_eq_zero.mp h0).resolve_left h2pi
    have hF_eq : ∀ θ : ℝ, F k θ =
        ((1 - u)⁻¹ ^ (k + 1) * Complex.exp (-(x : ℂ)) * (-1 : ℂ) ^ (k + 1)) *
          (Complex.exp (-(x : ℂ) * (-(R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) *
            (1 + -(R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ α *
            (-(R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (k + 1)) := fun θ ↦ by
      have hce : Complex.exp (-(x : ℂ)) * Complex.exp (-(x : ℂ) * (-z θ)) =
          Complex.exp (-(x : ℂ) * (1 - z θ)) := by rw [← Complex.exp_add]; congr 1; ring
      have hnp : (-z θ) ^ (k + 1) = (-1 : ℂ) ^ (k + 1) * z θ ^ (k + 1) := neg_pow (z θ) (k + 1)
      have hm1 : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
      rw [show -(R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) = -z θ by dsimp only [z]; ring]
      dsimp only [F]; rw [← sub_eq_add_neg, hnp]
      calc
        _ = (1 - u)⁻¹ ^ (k + 1) * (Complex.exp (-(x : ℂ)) * Complex.exp (-(x : ℂ) * (-z θ))) *
              ((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1)) * ((1 - z θ) ^ α * z θ ^ (k + 1)) := by
              rw [hce, hm1, mul_one]; ring
        _ = _ := by ring
    simp_rw [hF_eq, intervalIntegral.integral_const_mul, hint0, mul_zero]
  exact hsum.unique (by simp_rw [hterm0]; exact hasSum_zero)

private lemma geom_laguerre_sum_identity (N α : ℕ) {z u : ℂ}
    (hz : z ≠ 0) (hu : u ≠ 0) (hwu : (1 - z) - u ≠ 0) :
    ∑ n ∈ Finset.range N,
      ((1 - z) ^ (n + α) / (-z) ^ n) * ((u - 1) ^ n / u ^ (n + α)) =
      (1 / ((1 - z) - u)) *
        (((1 - z) ^ (N + α) / z ^ N * z) * ((1 - u) ^ N / u ^ (N + α) * u)) -
      (1 / ((1 - z) - u)) * ((1 - z) ^ α * z) * (u / u ^ α) := by
  set w : ℂ := 1 - z; set q : ℂ := w * (1 - u) / (z * u)
  have hterm : ∀ n : ℕ,
      (w ^ (n + α) / (-z) ^ n) * ((u - 1) ^ n / u ^ (n + α)) = (w ^ α / u ^ α) * q ^ n := fun n ↦ by
    rw [show u - 1 = (-1 : ℂ) * (1 - u) by ring, show -z = (-1 : ℂ) * z by ring,
      mul_pow, mul_pow, pow_add w n α, pow_add u n α]
    have hne1 : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hne2 : z ^ n ≠ 0 := pow_ne_zero n hz
    have hne3 : u ^ n ≠ 0 := pow_ne_zero n hu
    have hne4 : u ^ α ≠ 0 := pow_ne_zero α hu
    dsimp only [q]; rw [div_pow, mul_pow, mul_pow]; field_simp [hne1, hne2, hne3, hne4]
  simp_rw [hterm, ← Finset.mul_sum]
  have hq_sub : q - 1 = (w - u) / (z * u) := by dsimp only [q, w]; field_simp [hz, hu]; ring
  have hq_ne : q ≠ 1 := fun hq1 ↦ hwu <| (div_eq_zero_iff.mp
    (by rw [← hq_sub, hq1, sub_self])).resolve_right (mul_ne_zero hz hu)
  rw [geom_sum_eq hq_ne, hq_sub]
  dsimp only [q]; rw [div_pow, mul_pow, mul_pow, pow_add w N α, pow_add u N α]
  have hne_zN : z ^ N ≠ 0 := pow_ne_zero N hz
  have hne_uN : u ^ N ≠ 0 := pow_ne_zero N hu
  have hne_uα : u ^ α ≠ 0 := pow_ne_zero α hu
  field_simp [hz, hu, hwu, hne_zN, hne_uN, hne_uα]

/-- **Exact Two-Circle Factorization of the Conjugated Laguerre Kernel**: for every $N, \alpha$,
radii $R, r > 0$ with $R + r < 1$, and all $x, y \in \mathbb{R}$,
$$K_{N, \alpha}^{\mathrm{conj}}(x, y) = \int_0^\infty A_{N + \alpha, N, R}(x + t)\,
B_{N + \alpha, N, r}(y + t) \, dt.$$ -/
theorem laguerreConjKernel_eq_integral_circle (N α : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hRr : R + r < 1) (x y : ℝ) :
    laguerreConjKernel N α x y =
      ∫ t in Ioi (0 : ℝ),
        laguerreCircleA (N + α) N R (x + t) * laguerreCircleB (N + α) N r (y + t) := by
  let μ : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let z : ℝ → ℂ := fun θ ↦ (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  let w : ℝ → ℂ := fun θ ↦ 1 - z θ
  let u : ℝ → ℂ := fun φ ↦ (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  have hz_ne : ∀ θ : ℝ, z θ ≠ 0 := fun θ ↦
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
  have hu_ne : ∀ φ : ℝ, u φ ≠ 0 := fun φ ↦
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hnorm_z : ∀ θ : ℝ, ‖z θ‖ = R := fun θ ↦ by simp [z, abs_of_pos hR]
  have hnorm_u : ∀ φ : ℝ, ‖u φ‖ = r := fun φ ↦ by simp [u, abs_of_pos hr]
  have hwu_re : ∀ θ φ : ℝ, 1 - R - r ≤ (w θ - u φ).re := fun θ φ ↦ by
    have hz_le : (z θ).re ≤ R := (Complex.re_le_norm _).trans_eq (hnorm_z θ)
    have hu_le : (u φ).re ≤ r := (Complex.re_le_norm _).trans_eq (hnorm_u φ)
    simp only [w, Complex.sub_re, Complex.one_re]; linarith
  have hwu_ne : ∀ θ φ : ℝ, w θ - u φ ≠ 0 := fun θ φ h ↦ by
    have hre := hwu_re θ φ; rw [h, Complex.zero_re] at hre; linarith
  have hint_prod_cont : ∀ g : ℝ × ℝ → ℂ, Continuous g → Integrable g (μ.prod μ) := fun g hg ↦ by
    have h : IntegrableOn g (Ioc (-Real.pi) Real.pi ×ˢ Ioc (-Real.pi) Real.pi)
        (volume.prod volume) :=
      (hg.continuousOn.integrableOn_compact (μ := volume.prod volume)
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    simpa only [IntegrableOn, ← Measure.prod_restrict] using h
  let c2π : ℂ := (2 * Real.pi : ℂ)⁻¹
  have hstep1 : (laguerreConjKernel N α x y : ℂ) =
      c2π * c2π * ∫ p : ℝ × ℝ,
        Complex.exp (-(x : ℂ) * w p.1) * Complex.exp ((y : ℂ) * u p.2) *
          (∑ n ∈ Finset.range N,
            (w p.1 ^ (n + α) / (-z p.1) ^ n) * ((u p.2 - 1) ^ n / u p.2 ^ (n + α)))
        ∂(μ.prod μ) := by
    rw [laguerreConjKernel_def]; push_cast
    have hterm : ∀ n : ℕ,
        (n.factorial : ℂ) / ((n + α).factorial : ℂ) * (y : ℂ) ^ α *
          Complex.exp (-(x : ℂ)) * (laguerrePoly α n x : ℂ) * (laguerrePoly α n y : ℂ) =
        c2π * c2π * ∫ p : ℝ × ℝ,
          Complex.exp (-(x : ℂ) * w p.1) * Complex.exp ((y : ℂ) * u p.2) *
            ((w p.1 ^ (n + α) / (-z p.1) ^ n) * ((u p.2 - 1) ^ n / u p.2 ^ (n + α)))
          ∂(μ.prod μ) := fun n ↦ by
      have hmul : ((Real.exp (-x) * laguerrePoly α n x : ℝ) : ℂ) *
          (((n.factorial : ℝ) / ((n + α).factorial : ℝ) * y ^ α * laguerrePoly α n y : ℝ) : ℂ) =
          (n.factorial : ℂ) / ((n + α).factorial : ℂ) * (y : ℂ) ^ α *
            Complex.exp (-(x : ℂ)) * (laguerrePoly α n x : ℂ) * (laguerrePoly α n y : ℂ) := by
        push_cast; ring
      have h1 := integral_circle_laguerrePoly_aux n α
        (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hR.ne')) x
      have h1' : c2π * ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-(x : ℂ) * w θ) * w θ ^ (n + α) / (-z θ) ^ n =
          ((Real.exp (-x) * laguerrePoly α n x : ℝ) : ℂ) := by
        rw [← h1]; congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by
          dsimp only [w, z]; rw [show 1 + -(R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
            1 - (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) by ring,
            show -(R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
            -((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) by ring]
      rw [← hmul, ← h1', ← integral_circle_laguerrePoly_sub_one n α hr y]
      simp only [intervalIntegral.integral_of_le hpi_le]
      change (c2π * ∫ θ, Complex.exp (-(x : ℂ) * w θ) * w θ ^ (n + α) / (-z θ) ^ n ∂μ) *
          (c2π * ∫ φ, Complex.exp ((y : ℂ) * u φ) * (u φ - 1) ^ n / u φ ^ (n + α) ∂μ) = _
      rw [mul_mul_mul_comm, ← MeasureTheory.integral_prod_mul]
      congr 2; ext p; ring
    simp_rw [hterm, ← Finset.mul_sum]; congr 1
    rw [← integral_finsetSum]
    · congr 1; ext p; rw [Finset.mul_sum]
    · intro n _; refine hint_prod_cont _ ?_; dsimp only [w, z, u]
      fun_prop (disch := first
        | (intro p; exact pow_ne_zero n (neg_ne_zero.mpr (hz_ne p.1)))
        | (intro p; exact pow_ne_zero (n + α) (hu_ne p.2)))
  let T₁ : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (-(x : ℂ) * w p.1) * Complex.exp ((y : ℂ) * u p.2) *
      ((1 / (w p.1 - u p.2)) *
        ((w p.1 ^ (N + α) / z p.1 ^ N * z p.1) * ((1 - u p.2) ^ N / u p.2 ^ (N + α) * u p.2)))
  let T₂ : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (-(x : ℂ) * w p.1) * Complex.exp ((y : ℂ) * u p.2) *
      ((1 / (w p.1 - u p.2)) * (w p.1 ^ α * z p.1) * (u p.2 / u p.2 ^ α))
  have hT₁_cont : Continuous T₁ := by
    dsimp only [T₁, w, z, u]
    fun_prop (disch := first
      | (intro p; exact hwu_ne p.1 p.2)
      | (intro p; exact pow_ne_zero N (hz_ne p.1))
      | (intro p; exact pow_ne_zero (N + α) (hu_ne p.2)))
  have hT₂_cont : Continuous T₂ := by
    dsimp only [T₂, w, z, u]
    fun_prop (disch := first
      | (intro p; exact hwu_ne p.1 p.2)
      | (intro p; exact pow_ne_zero α (hu_ne p.2)))
  have hT₂_zero : ∫ p : ℝ × ℝ, T₂ p ∂(μ.prod μ) = 0 := by
    rw [MeasureTheory.integral_prod _ (hint_prod_cont T₂ hT₂_cont),
      MeasureTheory.integral_integral_swap (hint_prod_cont T₂ hT₂_cont)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun φ ↦ ?_)
    dsimp only [Pi.zero_apply]
    have hfac : (fun θ : ℝ ↦ T₂ (θ, φ)) = fun θ : ℝ ↦
        (Complex.exp ((y : ℂ) * u φ) * (u φ / u φ ^ α)) *
          (Complex.exp (-(x : ℂ) * w θ) * w θ ^ α * z θ / (w θ - u φ)) :=
      funext fun θ ↦ by dsimp only [T₂]; ring
    rw [hfac, integral_const_mul, ← intervalIntegral.integral_of_le hpi_le,
      integral_circle_vanish_pole α hR hRr x (hnorm_u φ), mul_zero]
  have hstep2 : (laguerreConjKernel N α x y : ℂ) = c2π * c2π * ∫ p : ℝ × ℝ, T₁ p ∂(μ.prod μ) := by
    rw [hstep1]
    have hsub_eq : (fun p : ℝ × ℝ ↦
        Complex.exp (-(x : ℂ) * w p.1) * Complex.exp ((y : ℂ) * u p.2) *
          (∑ n ∈ Finset.range N,
            (w p.1 ^ (n + α) / (-z p.1) ^ n) * ((u p.2 - 1) ^ n / u p.2 ^ (n + α)))) =
        fun p : ℝ × ℝ ↦ T₁ p - T₂ p := by
      ext p; rw [geom_laguerre_sum_identity N α (hz_ne p.1) (hu_ne p.2) (hwu_ne p.1 p.2)]
      dsimp only [T₁, T₂]; ring
    rw [hsub_eq, integral_sub (hint_prod_cont T₁ hT₁_cont) (hint_prod_cont T₂ hT₂_cont),
      hT₂_zero, sub_zero]
  let FA : ℝ → ℝ → ℂ := fun t θ ↦
    Complex.exp (-((x + t : ℝ) : ℂ) * w θ) * w θ ^ (N + α) / z θ ^ N * z θ
  let FB : ℝ → ℝ → ℂ := fun t φ ↦
    Complex.exp (((y + t : ℝ) : ℂ) * u φ) * (1 - u φ) ^ N / u φ ^ (N + α) * u φ
  let G : (ℝ × ℝ) → ℝ → ℂ := fun p t ↦ FA t p.1 * FB t p.2
  have hT₁_eq : ∀ p : ℝ × ℝ, T₁ p = ∫ t in Ioi (0 : ℝ), G p t := fun p ↦ by
    have hexp_int := integral_exp_mul_complex_Ioi
      (a := -(w p.1 - u p.2)) (by rw [Complex.neg_re]; linarith [hwu_re p.1 p.2]) 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq] at hexp_int
    have hpt : ∀ t : ℝ, G p t =
        (Complex.exp (-(x : ℂ) * w p.1) * Complex.exp ((y : ℂ) * u p.2) *
          ((w p.1 ^ (N + α) / z p.1 ^ N * z p.1) *
            ((1 - u p.2) ^ N / u p.2 ^ (N + α) * u p.2))) *
          Complex.exp (-(w p.1 - u p.2) * (t : ℂ)) := fun t ↦ by
      dsimp only [G, FA, FB]
      have hce :
          Complex.exp (-((x + t : ℝ) : ℂ) * w p.1) * Complex.exp (((y + t : ℝ) : ℂ) * u p.2) =
          Complex.exp (-(x : ℂ) * w p.1) * Complex.exp ((y : ℂ) * u p.2) *
            Complex.exp (-(w p.1 - u p.2) * (t : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (w p.1 ^ (N + α) / z p.1 ^ N * z p.1) *
        ((1 - u p.2) ^ N / u p.2 ^ (N + α) * u p.2) * hce
    simp_rw [hpt, integral_const_mul, hexp_int]; dsimp only [T₁]; ring
  have hG_int :
      Integrable (Function.uncurry G) ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    let M₀ : ℝ := Real.exp (|x| * (1 + R) + |y| * r) *
      ((1 + R) ^ (N + α) / R ^ N * R) * ((1 + r) ^ N / r ^ (N + α) * r)
    have hdom : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ M₀ * Real.exp (-(1 - R - r) * q.2))
        ((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      Integrable.mul_prod (integrable_const M₀)
        (integrableOn_exp_mul_Ioi (by linarith : -(1 - R - r) < 0) 0)
    have hcont_G : Continuous (Function.uncurry G) := by
      dsimp only [Function.uncurry, G, FA, FB, w, z, u]
      fun_prop (disch := first
        | (intro q; exact pow_ne_zero N (hz_ne q.1.1))
        | (intro q; exact pow_ne_zero (N + α) (hu_ne q.1.2)))
    refine hdom.mono' hcont_G.aestronglyMeasurable ?_
    have hae_t :
        ∀ᵐ q : (ℝ × ℝ) × ℝ ∂((μ.prod μ).prod (volume.restrict (Ioi (0 : ℝ)))), 0 < q.2 := by
      rw [← Measure.restrict_univ (μ := μ.prod μ), Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with q hq
      exact hq.2
    filter_upwards [hae_t] with ⟨⟨θ, φ⟩, t⟩ ht
    have h1w : ‖w θ‖ ≤ 1 + R := (norm_sub_le _ _).trans (by rw [norm_one, hnorm_z θ])
    have h1u : ‖1 - u φ‖ ≤ 1 + r := (norm_sub_le _ _).trans (by rw [norm_one, hnorm_u φ])
    have hre_x : (-(x : ℂ) * w θ).re ≤ |x| * (1 + R) := (Complex.re_le_norm _).trans (by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h1w (abs_nonneg x))
    have hre_y : ((y : ℂ) * u φ).re ≤ |y| * r := (Complex.re_le_norm _).trans_eq (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_u φ])
    have hre_t : (-(w θ - u φ) * (t : ℂ)).re ≤ -(1 - R - r) * t := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re]
      nlinarith [hwu_re θ φ, ht]
    have hce_norm : ‖Complex.exp (-((x + t : ℝ) : ℂ) * w θ)‖ *
        ‖Complex.exp (((y + t : ℝ) : ℂ) * u φ)‖ ≤
        Real.exp (|x| * (1 + R) + |y| * r) * Real.exp (-(1 - R - r) * t) := by
      rw [← norm_mul, ← Complex.exp_add, Complex.norm_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [show -((x + t : ℝ) : ℂ) * w θ + ((y + t : ℝ) : ℂ) * u φ =
          (-(x : ℂ) * w θ) + ((y : ℂ) * u φ) + (-(w θ - u φ) * (t : ℂ)) by push_cast; ring,
        Complex.add_re, Complex.add_re]
      linarith
    dsimp only [Function.uncurry, G, FA, FB, M₀]
    simp only [norm_mul, norm_div, norm_pow, hnorm_z θ, hnorm_u φ]
    have hA_le : ‖w θ‖ ^ (N + α) / R ^ N * R ≤ (1 + R) ^ (N + α) / R ^ N * R :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) h1w _) (by positivity)) hR.le
    have hB_le : ‖1 - u φ‖ ^ N / r ^ (N + α) * r ≤ (1 + r) ^ N / r ^ (N + α) * r :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) h1u _) (by positivity)) hr.le
    have htot := mul_le_mul hce_norm (mul_le_mul hA_le hB_le (by positivity) (by positivity))
      (by positivity) (by positivity)
    linarith [show ‖Complex.exp (-((x + t : ℝ) : ℂ) * w θ)‖ * ‖w θ‖ ^ (N + α) / R ^ N * R *
        (‖Complex.exp (((y + t : ℝ) : ℂ) * u φ)‖ * ‖1 - u φ‖ ^ N / r ^ (N + α) * r) =
      (‖Complex.exp (-((x + t : ℝ) : ℂ) * w θ)‖ * ‖Complex.exp (((y + t : ℝ) : ℂ) * u φ)‖) *
        ((‖w θ‖ ^ (N + α) / R ^ N * R) * (‖1 - u φ‖ ^ N / r ^ (N + α) * r)) by ring,
      show Real.exp (|x| * (1 + R) + |y| * r) * Real.exp (-(1 - R - r) * t) *
        ((1 + R) ^ (N + α) / R ^ N * R * ((1 + r) ^ N / r ^ (N + α) * r)) =
      Real.exp (|x| * (1 + R) + |y| * r) * ((1 + R) ^ (N + α) / R ^ N * R) *
        ((1 + r) ^ N / r ^ (N + α) * r) * Real.exp (-(1 - R - r) * t) by ring]
  have hcomplex : (laguerreConjKernel N α x y : ℂ) =
      ∫ t in Ioi (0 : ℝ),
        laguerreCircleAComplex (N + α) N R (x + t) *
          laguerreCircleBComplex (N + α) N r (y + t) := by
    rw [hstep2]; simp_rw [hT₁_eq]
    rw [MeasureTheory.integral_integral_swap hG_int, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [G]
    rw [MeasureTheory.integral_prod_mul, laguerreCircleAComplex_def, laguerreCircleBComplex_def]
    simp only [intervalIntegral.integral_of_le hpi_le]
    change c2π * c2π * ((∫ θ, FA t θ ∂μ) * (∫ φ, FB t φ ∂μ)) =
      (c2π * ∫ θ, FA t θ ∂μ) * (c2π * ∫ φ, FB t φ ∂μ)
    ring
  have hreal_int : (∫ t in Ioi (0 : ℝ),
        ((laguerreCircleA (N + α) N R (x + t) * laguerreCircleB (N + α) N r (y + t) : ℝ) : ℂ)) =
      ((∫ t in Ioi (0 : ℝ),
        laguerreCircleA (N + α) N R (x + t) * laguerreCircleB (N + α) N r (y + t) : ℝ) : ℂ) :=
    integral_ofReal
  refine Complex.ofReal_injective ?_
  rw [hcomplex, ← hreal_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [laguerreCircleAComplex_eq_ofReal, laguerreCircleBComplex_eq_ofReal, Complex.ofReal_mul]

end TwoCircleFactorization

end ProbabilityTheory
