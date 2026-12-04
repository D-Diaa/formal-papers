/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Probability.Moments.SubGaussian
import PaperLib.Probability.Distributions.BernsteinMixture
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# Exponential Deviation Bounds for Uniform Order Statistics

This module establishes exponential tail bounds for the maximal grid deviation of order statistics
of i.i.d. standard uniform random variables `V : Fin (n + 1) → Ω → ℝ` with common law
`uniformMeasure 0 1`:

`orderStatMaxDev n V ω := sup_{k : Fin (n + 1)} |V_{(k)}(ω) - k / n|`.

In particular, we prove the general `θ ∈ [0, 2)` exponential tail inequality
`P.real {ω | ε ≤ orderStatMaxDev n V ω} ≤ ((n : ℝ) + 1) / √(1 - θ / 2) * exp (-θ * n * ε ^ 2)`
and its `θ = 3 * r / 2` specialization due to Adell and Cárdenas-Morales (2015, Lemma 2).

## Main definitions

- `ProbabilityTheory.orderStatMaxDev`: maximal absolute deviation between the `k`-th order
  statistic `TauCeti.orderStatistic k (fun j ↦ V j ω)` and the uniform grid point `k / n`,
  with `_def`, `_apply`, nonnegativity, permutation invariance, and measurability API.

## Main results

- `ProbabilityTheory.bernoulli_centered_mgf_le`,
  `ProbabilityTheory.sum_bernsteinPolynomial_mul_exp_linear_le`,
  `ProbabilityTheory.sum_bernsteinPolynomial_mul_exp_sq_le`: Binomial Hoeffding moment generating
  bound via `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero` and the
  resulting Bernstein-polynomial quadratic exponential moment bound for `θ ∈ [0, 2)`.
- `ProbabilityTheory.sum_integral_exp_sq_betaMeasure_le`: exact reduction of the summed Beta
  order-statistic quadratic exponential moments to the Bernstein-polynomial integral on `(0, 1)`.
- `ProbabilityTheory.measureReal_orderStatMaxDev_ge_le_of_mem_Ico`,
  `ProbabilityTheory.measureReal_orderStatMaxDev_gt_le_of_mem_Ico`,
  `ProbabilityTheory.measureReal_pi_uniform_orderStatMaxDev_ge_le_of_mem_Ico`,
  `ProbabilityTheory.measureReal_pi_uniform_orderStatMaxDev_gt_le_of_mem_Ico`: general exponential
  tail bounds `((n : ℝ) + 1) / √(1 - θ / 2) * exp (-θ * n * ε ^ 2)` for `1 ≤ n`, `0 ≤ ε`, and
  `θ ∈ [0, 2)`, in both random-variable and canonical product-measure forms.
- `ProbabilityTheory.measureReal_orderStatMaxDev_ge_le`,
  `ProbabilityTheory.measureReal_orderStatMaxDev_gt_le`,
  `ProbabilityTheory.measureReal_pi_uniform_orderStatMaxDev_ge_le`,
  `ProbabilityTheory.measureReal_pi_uniform_orderStatMaxDev_gt_le`: `r ∈ (0, 1)` specialization
  with bound `((n : ℝ) + 1) / √(1 - r) * exp (-(3 * r / 2) * n * ε ^ 2)`.

## References

- J. A. Adell and D. Cárdenas-Morales (2015), Lemma 2.
- S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013 (`doi:10.1093/acprof:oso/9780199535255.001.0001`).
- H. A. David and H. N. Nagaraja, *Order Statistics*, Wiley, 2003 (`doi:10.1002/0471722162`).
- W. Hoeffding, *On the Distribution of the Number of Successes in Independent Trials*, Ann. Math.
  Statist. 27(3) (1956), 713–721 (`doi:10.1214/aoms/1177728178`).
- G. P. Steck, *Rectangle Probabilities for Uniform Order Statistics*, Ann. Math. Statist. 42(1)
  (1971), 1–11 (`doi:10.1214/aoms/1177693490`).
- R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018
  (`doi:10.1017/9781108231596`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

open TauCeti TauCeti.Probability

section MaxDev

/-- Maximal absolute deviation of the order statistics of `V : Fin (n + 1) → Ω → ℝ` from the
uniform grid `(k : ℝ) / n` over `k : Fin (n + 1)` (intended for `1 ≤ n`). -/
@[expose] def orderStatMaxDev {Ω : Type*} (n : ℕ) (V : Fin (n + 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun k : Fin (n + 1) ↦ |TauCeti.orderStatistic k (fun j ↦ V j ω) - (k : ℝ) / n|)

lemma orderStatMaxDev_def {Ω : Type*} (n : ℕ) (V : Fin (n + 1) → Ω → ℝ) :
    orderStatMaxDev n V = fun ω ↦
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin (n + 1) ↦ |TauCeti.orderStatistic k (fun j ↦ V j ω) - (k : ℝ) / n|) :=
  rfl

lemma orderStatMaxDev_apply {Ω : Type*} (n : ℕ) (V : Fin (n + 1) → Ω → ℝ) (ω : Ω) :
    orderStatMaxDev n V ω = Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin (n + 1) ↦ |TauCeti.orderStatistic k (fun j ↦ V j ω) - (k : ℝ) / n|) :=
  rfl

lemma orderStatMaxDev_nonneg {Ω : Type*} (n : ℕ) (V : Fin (n + 1) → Ω → ℝ) (ω : Ω) :
    0 ≤ orderStatMaxDev n V ω :=
  (abs_nonneg _).trans (Finset.le_sup' (fun k : Fin (n + 1) ↦
    |TauCeti.orderStatistic k (fun j ↦ V j ω) - (k : ℝ) / n|) (Finset.mem_univ (0 : Fin (n + 1))))

lemma abs_orderStatistic_sub_div_le_orderStatMaxDev {Ω : Type*} (n : ℕ)
    (V : Fin (n + 1) → Ω → ℝ) (ω : Ω) (k : Fin (n + 1)) :
    |TauCeti.orderStatistic k (fun j ↦ V j ω) - (k : ℝ) / n| ≤ orderStatMaxDev n V ω :=
  Finset.le_sup' (fun j : Fin (n + 1) ↦
    |TauCeti.orderStatistic j (fun i ↦ V i ω) - (j : ℝ) / n|) (Finset.mem_univ k)

lemma le_orderStatMaxDev_iff {Ω : Type*} (n : ℕ) (V : Fin (n + 1) → Ω → ℝ) (ω : Ω)
    (ε : ℝ) :
    ε ≤ orderStatMaxDev n V ω ↔
      ∃ k : Fin (n + 1), ε ≤ |TauCeti.orderStatistic k (fun j ↦ V j ω) - (k : ℝ) / n| := by
  simp [orderStatMaxDev_apply]

lemma lt_orderStatMaxDev_iff {Ω : Type*} (n : ℕ) (V : Fin (n + 1) → Ω → ℝ) (ω : Ω)
    (ε : ℝ) :
    ε < orderStatMaxDev n V ω ↔
      ∃ k : Fin (n + 1), ε < |TauCeti.orderStatistic k (fun j ↦ V j ω) - (k : ℝ) / n| := by
  simp [orderStatMaxDev_apply]

lemma orderStatMaxDev_comp_perm {Ω : Type*} (n : ℕ) (V : Fin (n + 1) → Ω → ℝ)
    (π : Equiv.Perm (Fin (n + 1))) (ω : Ω) :
    orderStatMaxDev n (V ∘ π) ω = orderStatMaxDev n V ω := by
  simp only [orderStatMaxDev_apply]
  have hfn : (fun k : Fin (n + 1) ↦
        |TauCeti.orderStatistic k (fun j ↦ (V ∘ π) j ω) - (k : ℝ) / n|) =
      fun k : Fin (n + 1) ↦ |TauCeti.orderStatistic k (fun j ↦ V j ω) - (k : ℝ) / n| := by
    funext k
    have hperm := TauCeti.orderStatistic_comp_perm k (fun j ↦ V j ω) π
    simpa only [Function.comp_def] using congrArg (fun t ↦ |t - (k : ℝ) / n|) hperm
  rw [hfn]

private lemma measurable_orderStatMaxDev_uncurry (n : ℕ) :
    Measurable fun x : Fin (n + 1) → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin (n + 1) ↦ |TauCeti.orderStatistic k x - (k : ℝ) / n|) := by
  have hsup : Measurable (Finset.sup' Finset.univ Finset.univ_nonempty fun k : Fin (n + 1) ↦
      fun x : Fin (n + 1) → ℝ ↦ |TauCeti.orderStatistic k x - (k : ℝ) / n|) :=
    Finset.measurable_sup' Finset.univ_nonempty fun k _ ↦
      continuous_abs.measurable.comp ((TauCeti.measurable_orderStatistic k).sub_const _)
  convert hsup using 1
  funext x
  simp [Finset.sup'_apply]

@[fun_prop]
lemma measurable_orderStatMaxDev {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {V : Fin (n + 1) → Ω → ℝ} (hV : ∀ j, Measurable (V j)) :
    Measurable (orderStatMaxDev n V) :=
  (measurable_orderStatMaxDev_uncurry n).comp (Measurable.of_eval hV)

@[fun_prop]
lemma aemeasurable_orderStatMaxDev {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {V : Fin (n + 1) → Ω → ℝ} (hV : ∀ j, AEMeasurable (V j) P) :
    AEMeasurable (orderStatMaxDev n V) P :=
  (measurable_orderStatMaxDev_uncurry n).comp_aemeasurable (AEMeasurable.of_eval hV)

end MaxDev

section BernsteinQuadraticMGF

/-- Single-trial Hoeffding exponential bound for a centered Bernoulli random variable with
parameter `x ∈ [0, 1]`. -/
theorem bernoulli_centered_mgf_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    x * Real.exp ((x - 1) * u) + (1 - x) * Real.exp (x * u) ≤ Real.exp (u ^ 2 / 8) := by
  let p : unitInterval := ⟨x, hx⟩
  let μ : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 p
  let Y : ℝ → ℝ := fun y ↦ x - y
  have hsupp : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    have hzero : μ {y | ¬ y ∈ Icc (0 : ℝ) 1} = 0 :=
      bernoulliMeasure_apply_of_notMem_of_notMem p (measurableSet_Icc.compl)
        (by simp) (by simp)
    simpa [Set.compl_def] using hzero
  have hbound : ∀ᵐ y ∂μ, Y y ∈ Icc (x - 1) x := by
    filter_upwards [hsupp] with y hy
    exact ⟨by dsimp only [Y]; linarith [hy.2], by dsimp only [Y]; linarith [hy.1]⟩
  have hmean : μ[Y] = 0 := by
    rw [integral_bernoulliMeasure]
    simp only [Y, smul_eq_mul, p, sub_zero]
    ring
  have hsubG := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_const.sub measurable_id).aemeasurable hbound hmean
  have hmgf := hsubG.mgf_le u
  change mgf Y μ u ≤ _ at hmgf
  have hlhs : mgf Y μ u = x * Real.exp ((x - 1) * u) + (1 - x) * Real.exp (x * u) := by
    rw [mgf, integral_bernoulliMeasure]
    simp only [Y, smul_eq_mul, p, sub_zero]
    ring_nf
  rw [hlhs] at hmgf
  refine hmgf.trans_eq ?_
  congr 1
  rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat]
  have hnorm : (‖x - (x - 1)‖₊ : ℝ) = 1 := by
    rw [show x - (x - 1) = (1 : ℝ) by ring, nnNorm_one, NNReal.coe_one]
  rw [hnorm]
  ring

/-- Binomial expansion of the tilted Bernstein exponential expectation at `x : ℝ`. -/
theorem sum_bernsteinPolynomial_mul_exp_linear_eq {n : ℕ} (hn : 1 ≤ n) (x lam : ℝ) :
    ∑ k : Fin (n + 1), (bernsteinPolynomial ℝ n k).eval x * Real.exp (lam * (x - (k : ℝ) / n)) =
      (x * Real.exp ((x - 1) * (lam / n)) + (1 - x) * Real.exp (x * (lam / n))) ^ n := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (bernsteinPolynomial ℝ n k).eval x *
    Real.exp (lam * (x - (k : ℝ) / n))) (n + 1)]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (bernsteinPolynomial ℝ n k).eval x * Real.exp (lam * (x - (k : ℝ) / n)) =
        (x * Real.exp ((x - 1) * (lam / n))) ^ k *
          ((1 - x) * Real.exp (x * (lam / n))) ^ (n - k) * (n.choose k : ℝ) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
    have hexp_arg : lam * (x - (k : ℝ) / n) =
        (k : ℝ) * ((x - 1) * (lam / n)) + ((n - k : ℕ) : ℝ) * (x * (lam / n)) := by
      rw [hsub]
      field_simp [hn_ne]
      ring
    rw [hexp_arg, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
    simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      mul_pow]
    ring
  rw [Finset.sum_congr rfl hterm, ← add_pow]

/-- Hoeffding exponential bound for the Bernstein polynomial sum on `x ∈ [0, 1]`. -/
theorem sum_bernsteinPolynomial_mul_exp_linear_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (lam : ℝ) :
    ∑ k : Fin (n + 1), (bernsteinPolynomial ℝ n k).eval x * Real.exp (lam * (x - (k : ℝ) / n)) ≤
      Real.exp (lam ^ 2 / (8 * n)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [sum_bernsteinPolynomial_mul_exp_linear_eq hn x lam]
  have hnonneg : 0 ≤ x * Real.exp ((x - 1) * (lam / n)) +
      (1 - x) * Real.exp (x * (lam / n)) := by
    have hx0 : 0 ≤ x := hx.1
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    positivity
  calc (x * Real.exp ((x - 1) * (lam / n)) + (1 - x) * Real.exp (x * (lam / n))) ^ n
      ≤ (Real.exp ((lam / n) ^ 2 / 8)) ^ n :=
        pow_le_pow_left₀ hnonneg (bernoulli_centered_mgf_le hx (lam / n)) n
    _ = Real.exp ((n : ℝ) * ((lam / n) ^ 2 / 8)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (lam ^ 2 / (8 * n)) := by
        congr 1
        field_simp [hn_pos.ne']

/-- Pointwise Bernstein-polynomial quadratic exponential moment bound for `θ ∈ [0, 2)` and
`x ∈ [0, 1]`: `∑ k, p_{k,n}(x) * exp (θ * n * (x - k / n) ^ 2) ≤ 1 / √(1 - θ / 2)`. -/
theorem sum_bernsteinPolynomial_mul_exp_sq_le {n : ℕ} (hn : 1 ≤ n) {x θ : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Ico (0 : ℝ) 2) :
    ∑ k : Fin (n + 1),
        (bernsteinPolynomial ℝ n k).eval x * Real.exp (θ * n * (x - (k : ℝ) / n) ^ 2) ≤
      1 / Real.sqrt (1 - θ / 2) := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · simp only [zero_mul, Real.exp_zero, mul_one, zero_div, sub_zero, Real.sqrt_one, div_one]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (bernsteinPolynomial ℝ n k).eval x) (n + 1),
      ← Polynomial.eval_finsetSum, bernsteinPolynomial.sum, Polynomial.eval_one]
  · have hn_pos : (0 : ℝ) < n := by positivity
    let c : ℝ := Real.sqrt (2 * θ * n)
    have hc_sq : c ^ 2 = 2 * θ * n := Real.sq_sqrt (by positivity)
    -- Step 1: Represent each quadratic exponential as a standard Gaussian MGF integral.
    have hgauss_repr (k : Fin (n + 1)) :
        Real.exp (θ * n * (x - (k : ℝ) / n) ^ 2) =
          ∫ z, Real.exp (c * (x - (k : ℝ) / n) * z) ∂gaussianReal 0 1 := by
      have hmgf : mgf (fun z ↦ z) (gaussianReal 0 1) (c * (x - (k : ℝ) / n)) =
          Real.exp ((c * (x - (k : ℝ) / n)) ^ 2 / 2) := by
        simpa [zero_mul, zero_add, NNReal.coe_one, one_mul] using
          congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (c * (x - (k : ℝ) / n))
      rw [mgf] at hmgf
      have harg : (c * (x - (k : ℝ) / n)) ^ 2 / 2 = θ * n * (x - (k : ℝ) / n) ^ 2 := by
        rw [mul_pow, hc_sq]
        ring
      rw [harg] at hmgf
      exact hmgf.symm
    -- Step 2: Verify Gaussian integrability and commute sum with expectation.
    have hint_k (k : Fin (n + 1)) :
        Integrable (fun z : ℝ ↦ (bernsteinPolynomial ℝ n k).eval x *
          Real.exp (c * (x - (k : ℝ) / n) * z)) (gaussianReal 0 1) := by
      have h1 : Integrable (fun z : ℝ ↦ Real.exp ((c * (x - (k : ℝ) / n)) * z))
          (gaussianReal 0 1) :=
        integrable_exp_mul_gaussianReal (c * (x - (k : ℝ) / n))
      simpa only [mul_assoc] using h1.const_mul ((bernsteinPolynomial ℝ n k).eval x)
    have hint_sum : Integrable (fun z : ℝ ↦ ∑ k : Fin (n + 1),
        (bernsteinPolynomial ℝ n k).eval x * Real.exp (c * (x - (k : ℝ) / n) * z))
        (gaussianReal 0 1) :=
      integrable_finsetSum Finset.univ fun k _ ↦ hint_k k
    have hint_rhs : Integrable (fun z : ℝ ↦ Real.exp ((θ / 4) * z ^ 2)) (gaussianReal 0 1) := by
      have hmem : (1 : ℝ) ∈ integrableExpSet (fun z : ℝ ↦ (θ / 4) * z ^ 2) (gaussianReal 0 1) := by
        rw [TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff]
        linarith [hθ.2]
      simpa only [integrableExpSet, Set.mem_ofPred_eq, one_mul] using hmem
    have hsum_eq : ∑ k : Fin (n + 1),
        (bernsteinPolynomial ℝ n k).eval x * Real.exp (θ * n * (x - (k : ℝ) / n) ^ 2) =
        ∫ z, (∑ k : Fin (n + 1), (bernsteinPolynomial ℝ n k).eval x *
          Real.exp (c * (x - (k : ℝ) / n) * z)) ∂gaussianReal 0 1 := by
      simp_rw [hgauss_repr, ← integral_const_mul]
      rw [← integral_finsetSum Finset.univ (fun k _ ↦ hint_k k)]
    -- Step 3: Apply the pointwise Hoeffding bound inside the Gaussian integral and evaluate.
    have hpt (z : ℝ) : (∑ k : Fin (n + 1), (bernsteinPolynomial ℝ n k).eval x *
        Real.exp (c * (x - (k : ℝ) / n) * z)) ≤ Real.exp ((θ / 4) * z ^ 2) := by
      have hlin := sum_bernsteinPolynomial_mul_exp_linear_le hn hx (c * z)
      have harg_eq : ∀ k : Fin (n + 1), c * (x - (k : ℝ) / n) * z =
          (c * z) * (x - (k : ℝ) / n) := fun k ↦ by ring
      simp_rw [harg_eq]
      refine hlin.trans_eq ?_
      congr 1
      rw [mul_pow, hc_sq]
      field_simp [hn_pos.ne']
      ring
    have hmono := integral_mono hint_sum hint_rhs hpt
    have hmgf_rhs : ∫ z : ℝ, Real.exp ((θ / 4) * z ^ 2) ∂gaussianReal 0 1 =
        1 / Real.sqrt (1 - θ / 2) := by
      have hm := TauCeti.Probability.mgf_mul_sq_gaussianReal
        (w := θ / 4) (t := 1) (by linarith [hθ.2])
      simp only [mgf, one_mul] at hm
      rw [hm]
      have h1θ : 0 < 1 - θ / 2 := by linarith [hθ.2]
      have h2w : 1 - 2 * 1 * (θ / 4) = 1 - θ / 2 := by ring
      rw [h2w, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg h1θ.le,
        ← Real.sqrt_eq_rpow, one_div]
    rw [hsum_eq]
    exact hmono.trans_eq hmgf_rhs

private lemma div_sqrt_three_half_le {r c : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hc : 0 ≤ c) :
    c / Real.sqrt (1 - (3 * r / 2) / 2) ≤ c / Real.sqrt (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have hle : 1 - r ≤ 1 - (3 * r / 2) / 2 := by linarith [hr.1]
  exact div_le_div_of_nonneg_left hc (Real.sqrt_pos.mpr h1r) (Real.sqrt_le_sqrt hle)

/-- Specialization of `sum_bernsteinPolynomial_mul_exp_sq_le` to `θ = 3 * r / 2` with
`r ∈ (0, 1)`. -/
theorem sum_bernsteinPolynomial_mul_exp_sq_three_half_le {n : ℕ} (hn : 1 ≤ n) {x r : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∑ k : Fin (n + 1), (bernsteinPolynomial ℝ n k).eval x *
        Real.exp ((3 * r / 2) * n * (x - (k : ℝ) / n) ^ 2) ≤
      1 / Real.sqrt (1 - r) := by
  have hθ : 3 * r / 2 ∈ Ico (0 : ℝ) 2 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  exact (sum_bernsteinPolynomial_mul_exp_sq_le hn hx hθ).trans
    (div_sqrt_three_half_le hr zero_le_one)

end BernsteinQuadraticMGF

section BetaMomentBound

private lemma beta_param_sub_pos {n : ℕ} (k : Fin (n + 1)) :
    (0 : ℝ) < (n : ℝ) - k + 1 := by
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  linarith

/-- Exponential quadratic deviation is integrable against the Beta order-statistic law. -/
theorem integrable_exp_mul_sub_sq_betaMeasure {n : ℕ} (k : Fin (n + 1)) (a : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (a * (x - (k : ℝ) / n) ^ 2))
      (betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k + 1)) := by
  have _ : IsProbabilityMeasure (betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k + 1)) :=
    isProbabilityMeasureBeta (by positivity) (beta_param_sub_pos k)
  let C : ℝ := Real.exp (|a| * (1 + |(k : ℝ) / n|) ^ 2)
  refine Integrable.of_bound
    (Measurable.aestronglyMeasurable (by fun_prop)) C ?_
  filter_upwards [ae_mem_Icc_betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k + 1)] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  have hdiff : |x - (k : ℝ) / n| ≤ 1 + |(k : ℝ) / n| := by
    refine (abs_sub x ((k : ℝ) / n)).trans ?_
    have hxabs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    linarith
  have hsq : (x - (k : ℝ) / n) ^ 2 ≤ (1 + |(k : ℝ) / n|) ^ 2 := by
    rw [← sq_abs (x - (k : ℝ) / n)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  calc a * (x - (k : ℝ) / n) ^ 2
      ≤ |a| * (x - (k : ℝ) / n) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self a) (sq_nonneg _)
    _ ≤ |a| * (1 + |(k : ℝ) / n|) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (abs_nonneg a)

/-- Exact identification of the summed Beta order-statistic exponential moments with `(n + 1)`
times the Lebesgue integral on `(0, 1)` of the Bernstein-weighted sum. -/
theorem sum_integral_exp_sq_betaMeasure_eq (n : ℕ) (a : ℝ) :
    ∑ k : Fin (n + 1), ∫ x : ℝ, Real.exp (a * (x - (k : ℝ) / n) ^ 2)
        ∂betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k + 1) =
      ((n : ℝ) + 1) * ∫ x in Ioo (0 : ℝ) 1,
        ∑ k : Fin (n + 1), (bernsteinPolynomial ℝ n k).eval x *
          Real.exp (a * (x - (k : ℝ) / n) ^ 2) := by
  have hint_Ioo (k : Fin (n + 1)) :
      IntegrableOn (fun x : ℝ ↦ (bernsteinPolynomial ℝ n k).eval x *
        Real.exp (a * (x - (k : ℝ) / n) ^ 2)) (Ioo (0 : ℝ) 1) := by
    have hcont : Continuous (fun x : ℝ ↦ (bernsteinPolynomial ℝ n k).eval x *
        Real.exp (a * (x - (k : ℝ) / n) ^ 2)) :=
      (bernsteinPolynomial ℝ n k).continuous.mul (by fun_prop)
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hterm (k : Fin (n + 1)) :
      ∫ x : ℝ, Real.exp (a * (x - (k : ℝ) / n) ^ 2)
          ∂betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k + 1) =
        ((n : ℝ) + 1) * ∫ x in Ioo (0 : ℝ) 1,
          (bernsteinPolynomial ℝ n k).eval x * Real.exp (a * (x - (k : ℝ) / n) ^ 2) := by
    have hkm : (k : ℕ) ≤ n := Nat.le_of_lt_succ k.isLt
    rw [TauCeti.Probability.integral_betaMeasure_eq (by positivity) (beta_param_sub_pos k)]
    simp_rw [smul_eq_mul]
    have hcongr : (fun x : ℝ ↦ betaPDFReal ((k : ℝ) + 1) ((n : ℝ) - k + 1) x *
        Real.exp (a * (x - (k : ℝ) / n) ^ 2)) =
        (Ioo (0 : ℝ) 1).indicator (fun x : ℝ ↦ ((n : ℝ) + 1) *
          ((bernsteinPolynomial ℝ n k).eval x * Real.exp (a * (x - (k : ℝ) / n) ^ 2))) := by
      funext x
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem hx, ← bernsteinBetaPDFReal_eq_betaPDFReal hkm hx,
          bernsteinBetaPDFReal_eq_mul_eval_bernsteinPolynomial, mul_assoc]
      · rw [indicator_of_notMem hx, betaPDFReal, ite_eq_right (mt (fun ⟨h1, h2⟩ ↦ hx ⟨h1, h2⟩) id),
          zero_mul]
    rw [hcongr, integral_indicator measurableSet_Ioo, integral_const_mul]
  simp_rw [hterm, ← Finset.mul_sum, ← integral_finsetSum Finset.univ (fun k _ ↦ hint_Ioo k)]

/-- Uniform upper bound for the summed Beta order-statistic exponential moments for `1 ≤ n` and
`θ ∈ [0, 2)`. -/
theorem sum_integral_exp_sq_betaMeasure_le {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 2) :
    ∑ k : Fin (n + 1), ∫ x : ℝ, Real.exp (θ * n * (x - (k : ℝ) / n) ^ 2)
        ∂betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k + 1) ≤
      ((n : ℝ) + 1) / Real.sqrt (1 - θ / 2) := by
  rw [sum_integral_exp_sq_betaMeasure_eq]
  have hint_lhs : IntegrableOn (fun x : ℝ ↦ ∑ k : Fin (n + 1),
      (bernsteinPolynomial ℝ n k).eval x * Real.exp (θ * n * (x - (k : ℝ) / n) ^ 2))
      (Ioo (0 : ℝ) 1) := by
    refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
    have hcont : Continuous (fun x : ℝ ↦ (bernsteinPolynomial ℝ n k).eval x *
        Real.exp (θ * n * (x - (k : ℝ) / n) ^ 2)) :=
      (bernsteinPolynomial ℝ n k).continuous.mul (by fun_prop)
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_rhs : IntegrableOn (fun _ : ℝ ↦ 1 / Real.sqrt (1 - θ / 2)) (Ioo (0 : ℝ) 1) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hmono : ∫ x in Ioo (0 : ℝ) 1, (∑ k : Fin (n + 1),
      (bernsteinPolynomial ℝ n k).eval x * Real.exp (θ * n * (x - (k : ℝ) / n) ^ 2)) ≤
      ∫ _ in Ioo (0 : ℝ) 1, (1 / Real.sqrt (1 - θ / 2)) := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun x hx ↦ ?_
    exact sum_bernsteinPolynomial_mul_exp_sq_le hn (Ioo_subset_Icc_self hx) hθ
  have hconst : ∫ _ in Ioo (0 : ℝ) 1, (1 / Real.sqrt (1 - θ / 2)) =
      1 / Real.sqrt (1 - θ / 2) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le zero_le_one]
    ring
  calc ((n : ℝ) + 1) * ∫ x in Ioo (0 : ℝ) 1, (∑ k : Fin (n + 1),
        (bernsteinPolynomial ℝ n k).eval x * Real.exp (θ * n * (x - (k : ℝ) / n) ^ 2))
      ≤ ((n : ℝ) + 1) * (1 / Real.sqrt (1 - θ / 2)) :=
        mul_le_mul_of_nonneg_left (hmono.trans_eq hconst) (by positivity)
    _ = ((n : ℝ) + 1) / Real.sqrt (1 - θ / 2) := by ring

/-- Uniform upper bound for the summed Beta order-statistic exponential moments at rate
`3 * r / 2` for `r ∈ (0, 1)`. -/
theorem sum_integral_exp_sq_betaMeasure_three_half_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∑ k : Fin (n + 1), ∫ x : ℝ, Real.exp ((3 * r / 2) * n * (x - (k : ℝ) / n) ^ 2)
        ∂betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k + 1) ≤
      ((n : ℝ) + 1) / Real.sqrt (1 - r) := by
  have hθ : 3 * r / 2 ∈ Ico (0 : ℝ) 2 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  exact (sum_integral_exp_sq_betaMeasure_le hn hθ).trans
    (div_sqrt_three_half_le hr (by positivity))

end BetaMomentBound

section TailBounds

/-- General exponential deviation bound (`≤` threshold) for order statistics of `n + 1` i.i.d.
standard uniform random variables, parameterized by `θ ∈ [0, 2)`. -/
theorem measureReal_orderStatMaxDev_ge_le_of_mem_Ico
    {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Fin (n + 1) → Ω → ℝ}
    (hindep : iIndepFun V P) (hlaw : ∀ j, HasLaw (V j) (uniformMeasure 0 1) P)
    {ε θ : ℝ} (hε : 0 ≤ ε) (hθ : θ ∈ Ico (0 : ℝ) 2) :
    P.real {ω | ε ≤ orderStatMaxDev n V ω} ≤
      ((n : ℝ) + 1) / Real.sqrt (1 - θ / 2) * Real.exp (-θ * n * ε ^ 2) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  -- Step 1: Decompose `{ε ≤ orderStatMaxDev n V ω}` into a union over `k : Fin (n + 1)`.
  have hunion : {ω | ε ≤ orderStatMaxDev n V ω} =
      ⋃ k : Fin (n + 1), {ω | ε ≤ |TauCeti.orderStatistic k (fun j ↦ V j ω) - (k : ℝ) / n|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact le_orderStatMaxDev_iff n V ω ε
  -- Step 2: Bound each order-statistic tail via its Beta law and exponential Markov inequality.
  have hbound_k (k : Fin (n + 1)) :
      P.real {ω | ε ≤ |TauCeti.orderStatistic k (fun j ↦ V j ω) - (k : ℝ) / n|} ≤
        Real.exp (-θ * n * ε ^ 2) *
          ∫ x : ℝ, Real.exp (θ * n * (x - (k : ℝ) / n) ^ 2)
            ∂betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k + 1) := by
    have hlaw_k := TauCeti.Probability.hasLaw_orderStatistic_iid_uniformMeasure hindep hlaw k
    have hcast : ((n + 1 : ℕ) : ℝ) - (k : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
      push_cast
      ring
    rw [hcast] at hlaw_k
    let β_k : Measure ℝ := betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k + 1)
    have _ : IsProbabilityMeasure β_k :=
      isProbabilityMeasureBeta (by positivity) (beta_param_sub_pos k)
    have hmeas_set : MeasurableSet {x : ℝ | ε ≤ |x - (k : ℝ) / n|} :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp (measurable_id'.sub_const _))
    have hpush : P.real {ω | ε ≤ |TauCeti.orderStatistic k (fun j ↦ V j ω) - (k : ℝ) / n|} =
        β_k.real {x : ℝ | ε ≤ |x - (k : ℝ) / n|} :=
      hlaw_k.measureReal_eq hmeas_set
    have hsub : {x : ℝ | ε ≤ |x - (k : ℝ) / n|} ⊆
        {x : ℝ | Real.exp (θ * n * ε ^ 2) ≤ Real.exp (θ * n * (x - (k : ℝ) / n) ^ 2)} := by
      intro x hx
      refine Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hθ.1 (Nat.cast_nonneg n)))
      rw [← sq_abs (x - (k : ℝ) / n)]
      exact pow_le_pow_left₀ hε hx 2
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (μ := β_k) (f := fun x : ℝ ↦ Real.exp (θ * n * (x - (k : ℝ) / n) ^ 2))
      (ae_of_all _ fun x ↦ (Real.exp_pos _).le)
      (integrable_exp_mul_sub_sq_betaMeasure k (θ * n)) (Real.exp (θ * n * ε ^ 2))
    have hmono := (measureReal_mono hsub).trans
      ((le_div_iff₀' (Real.exp_pos (θ * n * ε ^ 2))).mpr hmarkov)
    rw [hpush]
    refine hmono.trans_eq ?_
    rw [div_eq_inv_mul, ← Real.exp_neg, show -(θ * n * ε ^ 2) = -θ * n * ε ^ 2 by ring]
  -- Step 3: Union bound and apply the summed Beta quadratic exponential moment bound.
  have hsum_union :
      P.real {ω | ε ≤ orderStatMaxDev n V ω} ≤
        ∑ k : Fin (n + 1),
          P.real {ω | ε ≤ |TauCeti.orderStatistic k (fun j ↦ V j ω) - (k : ℝ) / n|} := by
    rw [hunion]
    exact measureReal_iUnion_fintype_le _
  calc P.real {ω | ε ≤ orderStatMaxDev n V ω}
      ≤ ∑ k : Fin (n + 1),
          P.real {ω | ε ≤ |TauCeti.orderStatistic k (fun j ↦ V j ω) - (k : ℝ) / n|} := hsum_union
    _ ≤ ∑ k : Fin (n + 1), Real.exp (-θ * n * ε ^ 2) *
          ∫ x : ℝ, Real.exp (θ * n * (x - (k : ℝ) / n) ^ 2)
            ∂betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k + 1) :=
        Finset.sum_le_sum fun k _ ↦ hbound_k k
    _ = Real.exp (-θ * n * ε ^ 2) *
          ∑ k : Fin (n + 1), ∫ x : ℝ, Real.exp (θ * n * (x - (k : ℝ) / n) ^ 2)
            ∂betaMeasure ((k : ℝ) + 1) ((n : ℝ) - k + 1) := by
        rw [← Finset.mul_sum]
    _ ≤ Real.exp (-θ * n * ε ^ 2) * (((n : ℝ) + 1) / Real.sqrt (1 - θ / 2)) :=
        mul_le_mul_of_nonneg_left (sum_integral_exp_sq_betaMeasure_le hn hθ) (Real.exp_pos _).le
    _ = ((n : ℝ) + 1) / Real.sqrt (1 - θ / 2) * Real.exp (-θ * n * ε ^ 2) := by ring

/-- General exponential deviation bound (`<` threshold) for order statistics of `n + 1` i.i.d.
standard uniform random variables, parameterized by `θ ∈ [0, 2)`. -/
theorem measureReal_orderStatMaxDev_gt_le_of_mem_Ico
    {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Fin (n + 1) → Ω → ℝ}
    (hindep : iIndepFun V P) (hlaw : ∀ j, HasLaw (V j) (uniformMeasure 0 1) P)
    {ε θ : ℝ} (hε : 0 ≤ ε) (hθ : θ ∈ Ico (0 : ℝ) 2) :
    P.real {ω | ε < orderStatMaxDev n V ω} ≤
      ((n : ℝ) + 1) / Real.sqrt (1 - θ / 2) * Real.exp (-θ * n * ε ^ 2) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsub : {ω | ε < orderStatMaxDev n V ω} ⊆ {ω | ε ≤ orderStatMaxDev n V ω} :=
    fun _ h ↦ le_of_lt (Set.mem_ofPred_eq.mp h)
  exact (measureReal_mono hsub).trans
    (measureReal_orderStatMaxDev_ge_le_of_mem_Ico hn hindep hlaw hε hθ)

/-- Exponential deviation bound (`≤` threshold) for the maximal grid deviation of order statistics
of `n + 1` i.i.d. `uniformMeasure 0 1` random variables. -/
theorem measureReal_orderStatMaxDev_ge_le
    {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Fin (n + 1) → Ω → ℝ}
    (hindep : iIndepFun V P) (hlaw : ∀ j, HasLaw (V j) (uniformMeasure 0 1) P)
    {ε r : ℝ} (hε : 0 ≤ ε) (hr : r ∈ Ioo (0 : ℝ) 1) :
    P.real {ω | ε ≤ orderStatMaxDev n V ω} ≤
      ((n : ℝ) + 1) / Real.sqrt (1 - r) * Real.exp (-(3 * r / 2) * n * ε ^ 2) := by
  have hθ : 3 * r / 2 ∈ Ico (0 : ℝ) 2 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  refine (measureReal_orderStatMaxDev_ge_le_of_mem_Ico hn hindep hlaw hε hθ).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (div_sqrt_three_half_le hr (by positivity)) (Real.exp_pos _).le).trans_eq ?_
  congr 2

/-- Exponential deviation bound (`<` threshold) for the maximal grid deviation of order statistics
of `n + 1` i.i.d. `uniformMeasure 0 1` random variables. -/
theorem measureReal_orderStatMaxDev_gt_le
    {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : Fin (n + 1) → Ω → ℝ}
    (hindep : iIndepFun V P) (hlaw : ∀ j, HasLaw (V j) (uniformMeasure 0 1) P)
    {ε r : ℝ} (hε : 0 ≤ ε) (hr : r ∈ Ioo (0 : ℝ) 1) :
    P.real {ω | ε < orderStatMaxDev n V ω} ≤
      ((n : ℝ) + 1) / Real.sqrt (1 - r) * Real.exp (-(3 * r / 2) * n * ε ^ 2) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsub : {ω | ε < orderStatMaxDev n V ω} ⊆ {ω | ε ≤ orderStatMaxDev n V ω} :=
    fun _ h ↦ le_of_lt (Set.mem_ofPred_eq.mp h)
  exact (measureReal_mono hsub).trans
    (measureReal_orderStatMaxDev_ge_le hn hindep hlaw hε hr)

/-- Canonical product-measure form (`≤` threshold) of the uniform order-statistic exponential
deviation bound on `Measure.pi (fun _ : Fin (n + 1) ↦ uniformMeasure 0 1)`, parameterized by
`θ ∈ [0, 2)`. -/
theorem measureReal_pi_uniform_orderStatMaxDev_ge_le_of_mem_Ico
    {n : ℕ} (hn : 1 ≤ n) {ε θ : ℝ} (hε : 0 ≤ ε) (hθ : θ ∈ Ico (0 : ℝ) 2) :
    (Measure.pi fun _ : Fin (n + 1) ↦ uniformMeasure 0 1).real
        {x : Fin (n + 1) → ℝ | ε ≤ orderStatMaxDev n (fun j y ↦ y j) x} ≤
      ((n : ℝ) + 1) / Real.sqrt (1 - θ / 2) * Real.exp (-θ * n * ε ^ 2) := by
  let P : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ : Fin (n + 1) ↦ uniformMeasure 0 1
  have hindep : iIndepFun (fun (j : Fin (n + 1)) (y : Fin (n + 1) → ℝ) ↦ y j) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw : ∀ j : Fin (n + 1),
      HasLaw (fun y : Fin (n + 1) → ℝ ↦ y j) (uniformMeasure 0 1) P := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  exact measureReal_orderStatMaxDev_ge_le_of_mem_Ico hn hindep hlaw hε hθ

/-- Canonical product-measure form (`<` threshold) of the uniform order-statistic exponential
deviation bound on `Measure.pi (fun _ : Fin (n + 1) ↦ uniformMeasure 0 1)`, parameterized by
`θ ∈ [0, 2)`. -/
theorem measureReal_pi_uniform_orderStatMaxDev_gt_le_of_mem_Ico
    {n : ℕ} (hn : 1 ≤ n) {ε θ : ℝ} (hε : 0 ≤ ε) (hθ : θ ∈ Ico (0 : ℝ) 2) :
    (Measure.pi fun _ : Fin (n + 1) ↦ uniformMeasure 0 1).real
        {x : Fin (n + 1) → ℝ | ε < orderStatMaxDev n (fun j y ↦ y j) x} ≤
      ((n : ℝ) + 1) / Real.sqrt (1 - θ / 2) * Real.exp (-θ * n * ε ^ 2) := by
  have hsub : {x : Fin (n + 1) → ℝ | ε < orderStatMaxDev n (fun j y ↦ y j) x} ⊆
      {x : Fin (n + 1) → ℝ | ε ≤ orderStatMaxDev n (fun j y ↦ y j) x} :=
    fun _ h ↦ le_of_lt (Set.mem_ofPred_eq.mp h)
  exact (measureReal_mono hsub).trans
    (measureReal_pi_uniform_orderStatMaxDev_ge_le_of_mem_Ico hn hε hθ)

/-- Canonical product-measure form (`≤` threshold) of the uniform order-statistic exponential
deviation bound on `Measure.pi (fun _ : Fin (n + 1) ↦ uniformMeasure 0 1)`. -/
theorem measureReal_pi_uniform_orderStatMaxDev_ge_le
    {n : ℕ} (hn : 1 ≤ n) {ε r : ℝ} (hε : 0 ≤ ε) (hr : r ∈ Ioo (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin (n + 1) ↦ uniformMeasure 0 1).real
        {x : Fin (n + 1) → ℝ | ε ≤ orderStatMaxDev n (fun j y ↦ y j) x} ≤
      ((n : ℝ) + 1) / Real.sqrt (1 - r) * Real.exp (-(3 * r / 2) * n * ε ^ 2) := by
  let P : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ : Fin (n + 1) ↦ uniformMeasure 0 1
  have hindep : iIndepFun (fun (j : Fin (n + 1)) (y : Fin (n + 1) → ℝ) ↦ y j) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw : ∀ j : Fin (n + 1),
      HasLaw (fun y : Fin (n + 1) → ℝ ↦ y j) (uniformMeasure 0 1) P := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  exact measureReal_orderStatMaxDev_ge_le hn hindep hlaw hε hr

/-- Canonical product-measure form (`<` threshold) of the uniform order-statistic exponential
deviation bound on `Measure.pi (fun _ : Fin (n + 1) ↦ uniformMeasure 0 1)`. -/
theorem measureReal_pi_uniform_orderStatMaxDev_gt_le
    {n : ℕ} (hn : 1 ≤ n) {ε r : ℝ} (hε : 0 ≤ ε) (hr : r ∈ Ioo (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin (n + 1) ↦ uniformMeasure 0 1).real
        {x : Fin (n + 1) → ℝ | ε < orderStatMaxDev n (fun j y ↦ y j) x} ≤
      ((n : ℝ) + 1) / Real.sqrt (1 - r) * Real.exp (-(3 * r / 2) * n * ε ^ 2) := by
  have hsub : {x : Fin (n + 1) → ℝ | ε < orderStatMaxDev n (fun j y ↦ y j) x} ⊆
      {x : Fin (n + 1) → ℝ | ε ≤ orderStatMaxDev n (fun j y ↦ y j) x} :=
    fun _ h ↦ le_of_lt (Set.mem_ofPred_eq.mp h)
  exact (measureReal_mono hsub).trans
    (measureReal_pi_uniform_orderStatMaxDev_ge_le hn hε hr)

end TailBounds

end ProbabilityTheory
