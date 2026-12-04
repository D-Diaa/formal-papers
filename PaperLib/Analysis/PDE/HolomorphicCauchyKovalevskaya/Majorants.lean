/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.RingTheory.Binomial

import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.Abel
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Majorant Sequence and Holomorphic Semilinear Cauchy–Kovalevskaya Existence

This module constructs local complex-analytic solutions for first-order in time, first-order in
space semilinear Cauchy problems on an arbitrary complex Banach space `E`:
$$\partial_t u(x, t) = A\bigl(\partial_x u(x, t)\bigr) + P(u(x, t)), \quad u(x, t_0) = \varphi(x),$$
where $A \in \mathcal{L}(E)$ is a bounded complex linear operator,
$P(u) = \sum_{k=0}^D P_k(u, \dots, u)$ is a finite sum of continuous homogeneous multilinear maps
on $E$, and $\varphi$ is complex-analytic at $x_0 \in \mathbb{C}$.

Existence is proved constructively via the method of majorants using the fractional-binomial
majorant sequence `Complex.ckMajorantSeq`, multivariate Chu–Vandermonde identities, Abel's lemma
for two-variable monomial series (`Complex.analyticOnNhd_monomial_tsum_of_norm_smul_le`), and
term-by-term power series differentiation.

## Main declarations

* `Complex.evalPoly` with `evalPoly_zero`, `evalPoly_succ`, `evalPoly_zero_fun`, `evalPoly_add`,
  `evalPoly_smul`, and `Complex.analyticAt_evalPoly`: polynomial nonlinearities on a complex
  normed space.
* `Complex.ckMajorantSeq` with `ckMajorantSeq_zero`, `ckMajorantSeq_succ`, `ckMajorantSeq_pos`,
  `ckMajorantSeq_succ_le`, `ckMajorantSeq_le_one`, `ckMajorantSeq_of_le_two`,
  `one_le_mul_succ_ckMajorantSeq`, `one_le_mul_two_pow_ckMajorantSeq`,
  `sum_antidiagonalTuple_ckMajorantSeq_max_eq`, and `sum_antidiagonalTuple_ckMajorantSeq_le`:
  majorant binomial sequence and its multi-fold convolution estimate.
* `Complex.exists_analyticOnNhd_cauchyKovalevskaya`: local holomorphic existence on an open
  polydisc `Metric.ball x₀ rx ×ˢ Metric.ball t₀ rt`.
-/

@[expose] public section

open Filter Metric Polynomial Set Topology

namespace Complex

/-! ### 1. Multilinear Polynomial Nonlinearities -/

section EvalPoly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Evaluates a finite sum of continuous homogeneous multilinear maps
`∑_{k=0}^D P_k(u, ..., u)` at `u : E`. -/
def evalPoly (P : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E)
    (D : ℕ) (u : E) : E :=
  ∑ k ∈ Finset.range (D + 1), P k (fun _ ↦ u)

/-- Definitional unfolding of `Complex.evalPoly`. -/
theorem evalPoly_def (P : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E)
    (D : ℕ) (u : E) :
    evalPoly P D u = ∑ k ∈ Finset.range (D + 1), P k (fun _ ↦ u) := rfl

/-- Evaluating a degree-0 polynomial nonlinearity returns its constant multilinear term. -/
@[simp]
theorem evalPoly_zero (P : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E)
    (u : E) : evalPoly P 0 u = P 0 (fun _ ↦ u) := by
  simp [evalPoly]

/-- Splitting the top homogeneous degree term off `evalPoly`. -/
@[simp]
theorem evalPoly_succ (P : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E)
    (D : ℕ) (u : E) :
    evalPoly P (D + 1) u = evalPoly P D u + P (D + 1) (fun _ ↦ u) := by
  simp [evalPoly, Finset.sum_range_succ]

/-- Evaluating the zero family of continuous multilinear maps gives `0`. -/
@[simp]
theorem evalPoly_zero_fun (D : ℕ) (u : E) :
    evalPoly (0 : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E) D u = 0 := by
  simp [evalPoly]

/-- `evalPoly` is additive in the multilinear coefficient family `P`. -/
theorem evalPoly_add (P Q : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E)
    (D : ℕ) (u : E) :
    evalPoly (P + Q) D u = evalPoly P D u + evalPoly Q D u := by
  simp [evalPoly, Finset.sum_add_distrib]

/-- `evalPoly` commutes with scalar multiplication of the multilinear coefficient family `P`. -/
@[simp]
theorem evalPoly_smul (c : ℂ) (P : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E)
    (D : ℕ) (u : E) :
    evalPoly (c • P) D u = c • evalPoly P D u := by
  simp [evalPoly, Finset.smul_sum]

end EvalPoly

/-- Composition of an analytic function with `evalPoly P D` is analytic. -/
theorem analyticAt_evalPoly {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : F → E} {z : F} (hf : AnalyticAt ℂ f z)
    (P : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E) (D : ℕ) :
    AnalyticAt ℂ (fun w ↦ evalPoly P D (f w)) z :=
  Finset.analyticAt_fun_sum _ fun k _ ↦ (P k).analyticAt.comp (AnalyticAt.pi fun _ ↦ hf)

/-! ### 2. Majorant Binomial Sequence and Convolution Bounds -/

section MajorantSeq

/-- Majorant binomial sequence `(-1)^n * choose (-1 / (max D 2 - 1)) n`, equal to the
`n`-th Taylor coefficient at `0` of `(1 - z) ^ (-1 / (max D 2 - 1))`. -/
noncomputable def ckMajorantSeq (D n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * Ring.choose (-1 / ((max D 2 - 1 : ℕ) : ℝ)) n

private lemma signedChoose_succ (r : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ (n + 1) * Ring.choose (-r) (n + 1) =
      (r + (n : ℝ)) / ((n : ℝ) + 1) * ((-1 : ℝ) ^ n * Ring.choose (-r) n) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose (-r) (n + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose (-r) n
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, ← Polynomial.C_eq_natCast, Polynomial.smeval_C, h2, Nat.factorial_succ,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
  simp only [pow_one, pow_zero] at h1
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hstep : Ring.choose (-r) (n + 1) = (-r - (n : ℝ)) / ((n : ℝ) + 1) * Ring.choose (-r) n := by
    field_simp [hn1]
    exact mul_left_cancel₀ hfac (by linear_combination -h1)
  rw [hstep, pow_succ]
  ring

private lemma signedChoose_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ (-1 : ℝ) ^ n * Ring.choose (-r) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [signedChoose_succ]
    exact mul_nonneg (div_nonneg (by positivity) (by positivity)) ih

private lemma signedChoose_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (-r) n ≤ (-1 : ℝ) ^ n * Ring.choose (-s) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [signedChoose_succ, signedChoose_succ]
    exact mul_le_mul (div_le_div_of_nonneg_right (by linarith) (by positivity)) ih
      (signedChoose_nonneg hr n) (div_nonneg (by linarith) (by positivity))

private lemma signedChoose_one_add_eq {r : ℝ} (hr : r ≠ 0) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (-(1 + r)) n =
      r⁻¹ * ((n : ℝ) + 1) * ((-1 : ℝ) ^ (n + 1) * Ring.choose (-r) (n + 1)) := by
  induction n with
  | zero =>
    simp only [pow_zero, Ring.choose_zero_right, mul_one, Nat.cast_zero, zero_add]
    rw [signedChoose_succ, pow_zero, Ring.choose_zero_right]
    field_simp [hr]
    ring
  | succ n ih =>
    rw [signedChoose_succ (1 + r) n, ih, signedChoose_succ r (n + 1)]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hr, hn1, hn2]
    ring

private lemma sum_antidiagonalTuple_succ {M : Type*} [AddCommMonoid M] (k n : ℕ)
    (f : (Fin (k + 1) → ℕ) → M) :
    ∑ α ∈ Finset.Nat.antidiagonalTuple (k + 1) n, f α =
      ∑ ni ∈ Finset.antidiagonal n,
        ∑ β ∈ Finset.Nat.antidiagonalTuple k ni.2, f (Fin.cons ni.1 β) := by
  have hsig :
      (∑ p ∈ (Finset.antidiagonal n).sigma (fun ni ↦ Finset.Nat.antidiagonalTuple k ni.2),
          f (Fin.cons p.1.1 p.2)) =
        ∑ ni ∈ Finset.antidiagonal n,
          ∑ β ∈ Finset.Nat.antidiagonalTuple k ni.2, f (Fin.cons ni.1 β) :=
    (Finset.sum_sigma' (Finset.antidiagonal n) (fun ni ↦ Finset.Nat.antidiagonalTuple k ni.2)
      (fun ni β ↦ f (Fin.cons ni.1 β))).symm
  rw [← hsig]
  refine Finset.sum_bij (fun α _ ↦ ⟨(α 0, ∑ j : Fin k, α j.succ), Fin.tail α⟩)
    (fun α hα ↦ ?_) (fun α₁ _ α₂ _ h ↦ ?_) (fun p hp ↦ ?_) (fun α _ ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple]
    have hsum : ∑ i : Fin (k + 1), α i = n := Finset.Nat.mem_antidiagonalTuple.mp hα
    rw [Fin.sum_univ_succ] at hsum
    exact ⟨hsum, rfl⟩
  · have htail : Fin.tail α₁ = Fin.tail α₂ := congr_arg Sigma.snd h
    have hhead : α₁ 0 = α₂ 0 := congr_arg (fun q ↦ q.1.1) h
    ext i
    refine Fin.cases hhead (fun j ↦ ?_) i
    exact congr_fun htail j
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal,
      Finset.Nat.mem_antidiagonalTuple] at hp
    refine ⟨Fin.cons p.1.1 p.2, Finset.Nat.mem_antidiagonalTuple.mpr ?_, ?_⟩
    · simp [Fin.sum_univ_succ, hp.1, hp.2]
    · ext <;> simp [Fin.tail_cons, hp.2]
  · simp only [Fin.cons_self_tail]

private lemma sum_antidiagonalTuple_signedChoose (r : ℝ) (k n : ℕ) :
    ∑ γ ∈ Finset.Nat.antidiagonalTuple k n,
        ∏ j : Fin k, (-1 : ℝ) ^ γ j * Ring.choose (-r) (γ j) =
      (-1 : ℝ) ^ n * Ring.choose (-(k : ℝ) * r) n := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ m => simp [Ring.choose_zero_succ]
  | succ k ih =>
    rw [sum_antidiagonalTuple_succ]
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, ih]
    have hadd : (-(↑(k + 1) : ℝ) * r : ℝ) = -r + -(k : ℝ) * r := by push_cast; ring
    rw [hadd, Ring.add_choose_eq n (Commute.all _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij' := Finset.mem_antidiagonal.mp hij
    rw [← hij', pow_add]
    ring

private lemma max_two_sub_one_pos (D : ℕ) : 0 < max D 2 - 1 := by omega

private lemma max_two_sub_one_cast_pos (D : ℕ) : (0 : ℝ) < ((max D 2 - 1 : ℕ) : ℝ) :=
  Nat.cast_pos.mpr (max_two_sub_one_pos D)

private lemma one_le_max_two_sub_one_cast (D : ℕ) : (1 : ℝ) ≤ ((max D 2 - 1 : ℕ) : ℝ) := by
  exact_mod_cast max_two_sub_one_pos D

/-- The initial majorant coefficient `ckMajorantSeq D 0` is `1`. -/
@[simp]
theorem ckMajorantSeq_zero (D : ℕ) : ckMajorantSeq D 0 = 1 := by
  simp [ckMajorantSeq]

/-- Recurrence relation satisfied by `ckMajorantSeq D`. -/
theorem ckMajorantSeq_succ (D n : ℕ) :
    ckMajorantSeq D (n + 1) =
      (1 / ((max D 2 - 1 : ℕ) : ℝ) + (n : ℝ)) / ((n : ℝ) + 1) * ckMajorantSeq D n := by
  simpa only [ckMajorantSeq, neg_div] using signedChoose_succ (1 / ((max D 2 - 1 : ℕ) : ℝ)) n

/-- Every coefficient `ckMajorantSeq D n` is strictly positive. -/
theorem ckMajorantSeq_pos (D n : ℕ) : 0 < ckMajorantSeq D n := by
  induction n with
  | zero => rw [ckMajorantSeq_zero]; exact zero_lt_one
  | succ n ih =>
    rw [ckMajorantSeq_succ]
    have hm := max_two_sub_one_cast_pos D
    exact mul_pos (div_pos (by positivity) (by positivity)) ih

/-- The sequence `ckMajorantSeq D` is nonincreasing in `n`. -/
theorem ckMajorantSeq_succ_le (D n : ℕ) : ckMajorantSeq D (n + 1) ≤ ckMajorantSeq D n := by
  rw [ckMajorantSeq_succ]
  have hm := one_le_max_two_sub_one_cast D
  have hfrac : (1 / ((max D 2 - 1 : ℕ) : ℝ) + (n : ℝ)) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 : 1 / ((max D 2 - 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ hm (by positivity)
    linarith
  exact mul_le_of_le_one_left (ckMajorantSeq_pos D n).le hfrac

/-- Every majorant coefficient satisfies `ckMajorantSeq D n ≤ 1`. -/
theorem ckMajorantSeq_le_one (D n : ℕ) : ckMajorantSeq D n ≤ 1 := by
  induction n with
  | zero => rw [ckMajorantSeq_zero]
  | succ n ih => exact (ckMajorantSeq_succ_le D n).trans ih

/-- For degree cutoff `D ≤ 2`, the majorant sequence is identically `1`. -/
@[simp]
theorem ckMajorantSeq_of_le_two {D : ℕ} (hD : D ≤ 2) (n : ℕ) : ckMajorantSeq D n = 1 := by
  have hmax : max D 2 - 1 = 1 := by omega
  induction n with
  | zero => exact ckMajorantSeq_zero D
  | succ n ih =>
    rw [ckMajorantSeq_succ, hmax, Nat.cast_one, div_one, ih, mul_one]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [add_comm (1 : ℝ) (n : ℝ), div_self hn1]

private lemma one_le_mul_max_one_ckMajorantSeq (D n : ℕ) :
    1 ≤ ((max D 2 - 1 : ℕ) : ℝ) * ((max n 1 : ℕ) : ℝ) * ckMajorantSeq D n := by
  induction n with
  | zero =>
    rw [ckMajorantSeq_zero, mul_one, Nat.max_eq_right (Nat.zero_le 1), Nat.cast_one, mul_one]
    exact one_le_max_two_sub_one_cast D
  | succ n ih =>
    cases n with
    | zero =>
      rw [ckMajorantSeq_succ, ckMajorantSeq_zero, mul_one]
      have hm : ((max D 2 - 1 : ℕ) : ℝ) ≠ 0 := (max_two_sub_one_cast_pos D).ne'
      simp only [Nat.max_self, Nat.cast_one, Nat.cast_zero, add_zero, zero_add, div_one]
      rw [mul_one, mul_one_div_cancel hm]
    | succ k =>
      have hk1 : max (k + 1) 1 = k + 1 := Nat.max_eq_left (Nat.succ_pos k)
      have hk2 : max (k + 2) 1 = k + 2 := Nat.max_eq_left (Nat.succ_pos (k + 1))
      rw [hk1] at ih
      rw [hk2, ckMajorantSeq_succ]
      have hm : ((max D 2 - 1 : ℕ) : ℝ) ≠ 0 := (max_two_sub_one_cast_pos D).ne'
      have hcalc : ((max D 2 - 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) *
          ((1 / ((max D 2 - 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ)) / (((k + 1 : ℕ) : ℝ) + 1) *
            ckMajorantSeq D (k + 1)) =
          (1 + ((max D 2 - 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * ckMajorantSeq D (k + 1) := by
        push_cast
        have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hm, hk2_ne]
        ring
      rw [hcalc]
      have hstep : ((max D 2 - 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ckMajorantSeq D (k + 1) ≤
          (1 + ((max D 2 - 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * ckMajorantSeq D (k + 1) := by
        nlinarith [ckMajorantSeq_pos D (k + 1)]
      exact ih.trans hstep

/-- Quantitative polynomial lower bound on `ckMajorantSeq D n`:
`1 ≤ (max D 2 - 1) * (n + 1) * ckMajorantSeq D n`. -/
theorem one_le_mul_succ_ckMajorantSeq (D n : ℕ) :
    1 ≤ ((max D 2 - 1 : ℕ) : ℝ) * ((n : ℝ) + 1) * ckMajorantSeq D n := by
  have hle : ((max n 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast Nat.max_le.mpr ⟨by omega, by omega⟩
  have h1 := one_le_mul_max_one_ckMajorantSeq D n
  have hm := (max_two_sub_one_cast_pos D).le
  have hs := (ckMajorantSeq_pos D n).le
  exact h1.trans (by gcongr)

/-- Geometric lower bound `1 ≤ (max D 2 - 1) * 2^n * ckMajorantSeq D n`. -/
theorem one_le_mul_two_pow_ckMajorantSeq (D n : ℕ) :
    1 ≤ ((max D 2 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ n * ckMajorantSeq D n := by
  have h2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.succ_le_of_lt n.lt_two_pow_self
  have h1 := one_le_mul_succ_ckMajorantSeq D n
  have hm := (max_two_sub_one_cast_pos D).le
  have hs := (ckMajorantSeq_pos D n).le
  exact h1.trans (by gcongr)

private lemma ckMajorantSeq_eq_signedChoose (D a : ℕ) :
    ckMajorantSeq D a = (-1 : ℝ) ^ a * Ring.choose (-(1 / ((max D 2 - 1 : ℕ) : ℝ))) a := by
  simp only [ckMajorantSeq, neg_div]

/-- Exact `(max D 2)`-fold Cauchy product identity for `ckMajorantSeq D`. -/
theorem sum_antidiagonalTuple_ckMajorantSeq_max_eq (D n : ℕ) :
    ∑ γ ∈ Finset.Nat.antidiagonalTuple (max D 2) n, ∏ j, ckMajorantSeq D (γ j) =
      ((max D 2 - 1 : ℕ) : ℝ) * ((n : ℝ) + 1) * ckMajorantSeq D (n + 1) := by
  let m : ℝ := ((max D 2 - 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := max_two_sub_one_cast_pos D
  have hr_ne : (1 / m : ℝ) ≠ 0 := by positivity
  have hsum :
      ∑ γ ∈ Finset.Nat.antidiagonalTuple (max D 2) n, ∏ j, ckMajorantSeq D (γ j) =
        (-1 : ℝ) ^ n * Ring.choose (-((max D 2 : ℕ) : ℝ) * (1 / m)) n := by
    simp_rw [ckMajorantSeq_eq_signedChoose]
    exact sum_antidiagonalTuple_signedChoose (1 / m) (max D 2) n
  have hmax_eq : -(((max D 2 : ℕ) : ℝ) * (1 / m)) = -(1 + 1 / m) := by
    have hnat : max D 2 = (max D 2 - 1) + 1 := by omega
    rw [hnat, Nat.cast_add, Nat.cast_one]
    change -((m + 1) * (1 / m)) = -(1 + 1 / m)
    field_simp [hm_pos.ne']
  rw [neg_mul] at hsum
  rw [hsum, hmax_eq, signedChoose_one_add_eq hr_ne n, ckMajorantSeq_eq_signedChoose]
  dsimp [m]
  simp only [one_div, inv_inv]

/-- Convolution upper bound for any `k ≤ max D 2` copies of `ckMajorantSeq D`. -/
theorem sum_antidiagonalTuple_ckMajorantSeq_le {D k : ℕ} (hk : k ≤ max D 2) (n : ℕ) :
    ∑ γ ∈ Finset.Nat.antidiagonalTuple k n, ∏ j, ckMajorantSeq D (γ j) ≤
      ((max D 2 - 1 : ℕ) : ℝ) * ((n : ℝ) + 1) * ckMajorantSeq D (n + 1) := by
  let m : ℝ := ((max D 2 - 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := max_two_sub_one_cast_pos D
  have hsum :
      ∑ γ ∈ Finset.Nat.antidiagonalTuple k n, ∏ j, ckMajorantSeq D (γ j) =
        (-1 : ℝ) ^ n * Ring.choose (-(k : ℝ) * (1 / m)) n := by
    simp_rw [ckMajorantSeq_eq_signedChoose]
    exact sum_antidiagonalTuple_signedChoose (1 / m) k n
  have hmono :
      (-1 : ℝ) ^ n * Ring.choose (-(k : ℝ) * (1 / m)) n ≤
        (-1 : ℝ) ^ n * Ring.choose (-((max D 2 : ℕ) : ℝ) * (1 / m)) n := by
    have hle : (k : ℝ) * (1 / m) ≤ ((max D 2 : ℕ) : ℝ) * (1 / m) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)
    simpa only [← neg_mul] using signedChoose_mono (by positivity) hle n
  have hmax_sum :
      (-1 : ℝ) ^ n * Ring.choose (-((max D 2 : ℕ) : ℝ) * (1 / m)) n =
        ∑ γ ∈ Finset.Nat.antidiagonalTuple (max D 2) n, ∏ j, ckMajorantSeq D (γ j) := by
    simp_rw [ckMajorantSeq_eq_signedChoose]
    exact (sum_antidiagonalTuple_signedChoose (1 / m) (max D 2) n).symm
  rw [hsum]
  exact hmono.trans_eq (hmax_sum.trans (sum_antidiagonalTuple_ckMajorantSeq_max_eq D n))

end MajorantSeq

/-! ### 3. Method of Majorants and Semilinear Holomorphic Existence -/

section ExistenceProof

private lemma sum_antidiagonalTuple_choose_mul (f : ℕ → ℝ) (k a b : ℕ) :
    ∑ α ∈ Finset.Nat.antidiagonalTuple k a,
      ∑ β ∈ Finset.Nat.antidiagonalTuple k b,
        ∏ j : Fin k, (Nat.choose (α j + β j) (α j) : ℝ) * f (α j + β j) =
      (Nat.choose (a + b) a : ℝ) *
        ∑ γ ∈ Finset.Nat.antidiagonalTuple k (a + b), ∏ j : Fin k, f (γ j) := by
  induction k generalizing a b with
  | zero =>
    cases a with
    | zero =>
      cases b with
      | zero => simp
      | succ b => simp
    | succ a =>
      have hzero : a + 1 + b = (a + b) + 1 := by omega
      simp [hzero]
  | succ k ih =>
    rw [sum_antidiagonalTuple_succ]
    simp_rw [sum_antidiagonalTuple_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    calc
      ∑ p ∈ Finset.antidiagonal a, ∑ α' ∈ Finset.Nat.antidiagonalTuple k p.2,
          ∑ q ∈ Finset.antidiagonal b, ∑ β' ∈ Finset.Nat.antidiagonalTuple k q.2,
            ((Nat.choose (p.1 + q.1) p.1 : ℝ) * f (p.1 + q.1)) *
              ∏ j : Fin k, (Nat.choose (α' j + β' j) (α' j) : ℝ) * f (α' j + β' j)
          = ∑ p ∈ Finset.antidiagonal a, ∑ q ∈ Finset.antidiagonal b,
              ((Nat.choose (p.1 + q.1) p.1 : ℝ) * f (p.1 + q.1)) *
                (∑ α' ∈ Finset.Nat.antidiagonalTuple k p.2,
                  ∑ β' ∈ Finset.Nat.antidiagonalTuple k q.2,
                    ∏ j : Fin k, (Nat.choose (α' j + β' j) (α' j) : ℝ) * f (α' j + β' j)) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            simp_rw [Finset.mul_sum]
      _ = ∑ p ∈ Finset.antidiagonal a, ∑ q ∈ Finset.antidiagonal b,
            ((Nat.choose (p.1 + q.1) p.1 : ℝ) * (Nat.choose (p.2 + q.2) p.2 : ℝ)) *
              (f (p.1 + q.1) *
                ∑ γ' ∈ Finset.Nat.antidiagonalTuple k (p.2 + q.2), ∏ j : Fin k, f (γ' j)) := by
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
            rw [ih]
            ring
      _ = ∑ p ∈ Finset.antidiagonal a, ∑ q ∈ Finset.antidiagonal b,
            ∑ γ₀ ∈ Finset.antidiagonal (a + b),
              (if p.1 + q.1 = γ₀.1 then
                (Nat.choose γ₀.1 p.1 : ℝ) * (Nat.choose γ₀.2 p.2 : ℝ) *
                  (f γ₀.1 * ∑ γ' ∈ Finset.Nat.antidiagonalTuple k γ₀.2, ∏ j : Fin k, f (γ' j))
              else 0) := by
            refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
            have hp' := Finset.mem_antidiagonal.mp hp
            have hq' := Finset.mem_antidiagonal.mp hq
            have hsum_mem : (p.1 + q.1, p.2 + q.2) ∈ Finset.antidiagonal (a + b) := by
              rw [Finset.mem_antidiagonal]
              omega
            rw [Finset.sum_eq_single (p.1 + q.1, p.2 + q.2)]
            · simp
            · intro γ₀ hγ₀ hne
              refine ite_eq_right_iff.mpr fun h1 ↦ False.elim (hne ?_)
              have hγ₀' := Finset.mem_antidiagonal.mp hγ₀
              ext
              · exact h1.symm
              · dsimp; omega
            · intro hnot; exact (hnot hsum_mem).elim
      _ = ∑ γ₀ ∈ Finset.antidiagonal (a + b),
            (∑ p ∈ Finset.antidiagonal a,
              (Nat.choose γ₀.1 p.1 : ℝ) * (Nat.choose γ₀.2 p.2 : ℝ)) *
              (f γ₀.1 * ∑ γ' ∈ Finset.Nat.antidiagonalTuple k γ₀.2, ∏ j : Fin k, f (γ' j)) := by
            rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun γ₀ hγ₀ ↦ ?_
            have hγ₀' := Finset.mem_antidiagonal.mp hγ₀
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hp' := Finset.mem_antidiagonal.mp hp
            by_cases h1 : p.1 ≤ γ₀.1 ∧ p.2 ≤ γ₀.2
            · have hq_mem : (γ₀.1 - p.1, γ₀.2 - p.2) ∈ Finset.antidiagonal b := by
                rw [Finset.mem_antidiagonal]
                omega
              rw [Finset.sum_eq_single (γ₀.1 - p.1, γ₀.2 - p.2)]
              · exact ite_eq_left_iff.mpr fun hne ↦ False.elim (hne (by omega))
              · intro q hq hqne
                refine ite_eq_right_iff.mpr fun hsum1 ↦ False.elim (hqne ?_)
                have hsum_b := Finset.mem_antidiagonal.mp hq
                ext
                · omega
                · dsimp; omega
              · intro hnot; exact (hnot hq_mem).elim
            · have hzero : (Nat.choose γ₀.1 p.1 : ℝ) * (Nat.choose γ₀.2 p.2 : ℝ) = 0 := by
                rw [not_and_or] at h1
                rcases h1 with hgt | hgt
                · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hgt)]
                · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hgt)]
              rw [hzero, zero_mul]
              refine Finset.sum_eq_zero fun q hq ↦ ?_
              have hq' := Finset.mem_antidiagonal.mp hq
              exact ite_eq_right_iff.mpr fun _ ↦ False.elim (by omega)
      _ = ∑ γ₀ ∈ Finset.antidiagonal (a + b),
            (Nat.choose (a + b) a : ℝ) *
              (f γ₀.1 * ∑ γ' ∈ Finset.Nat.antidiagonalTuple k γ₀.2, ∏ j : Fin k, f (γ' j)) := by
            refine Finset.sum_congr rfl fun γ₀ hγ₀ ↦ ?_
            have hγ₀' := Finset.mem_antidiagonal.mp hγ₀
            have hcv : ∑ p ∈ Finset.antidiagonal a,
                Nat.choose γ₀.1 p.1 * Nat.choose γ₀.2 p.2 = Nat.choose (γ₀.1 + γ₀.2) a :=
              (Nat.add_choose_eq γ₀.1 γ₀.2 a).symm
            have hcvR : ∑ p ∈ Finset.antidiagonal a,
                (Nat.choose γ₀.1 p.1 : ℝ) * (Nat.choose γ₀.2 p.2 : ℝ) =
                (Nat.choose (a + b) a : ℝ) := by
              rw [← hγ₀']
              exact_mod_cast hcv
            rw [hcvR]
      _ = (Nat.choose (a + b) a : ℝ) *
            ∑ γ₀ ∈ Finset.antidiagonal (a + b),
              ∑ γ' ∈ Finset.Nat.antidiagonalTuple k γ₀.2, f γ₀.1 * ∏ j : Fin k, f (γ' j) := by
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun γ₀ _ ↦ ?_
            rw [Finset.mul_sum]

private lemma exists_powerSeries_complex_at_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {φ : ℂ → E} (hφ : AnalyticAt ℂ φ 0) :
    ∃ (φSeq : ℕ → E) (K₀ R : ℝ), 0 < K₀ ∧ 0 < R ∧
      (∀ a, ‖φSeq a‖ ≤ K₀ * R⁻¹ ^ a) ∧
      ∀ x : ℂ, ‖x‖ < R → HasSum (fun a ↦ x ^ a • φSeq a) (φ x) := by
  obtain ⟨p, r₀, hr₀⟩ := hφ
  obtain ⟨r, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr₀.r_pos
  have hR_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr_pos)
  obtain ⟨K₀, hK₀, hKp⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hR_pos (hr_lt.trans_le hr₀.r_le)
  refine ⟨fun a ↦ p a (fun _ ↦ 1), K₀, (r : ℝ), hK₀, hR_pos, fun a ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 : ‖p a (fun _ ↦ (1 : ℂ))‖ ≤ ‖p a‖ := by
      simpa only [norm_one, Finset.prod_const_one, mul_one] using
        (p a).le_opNorm (fun _ : Fin a ↦ (1 : ℂ))
    exact h1.trans ((hKp a).trans_eq (by rw [div_eq_mul_inv, inv_pow]))
  · have hmem : x ∈ Metric.eball (0 : ℂ) r₀ := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      have hxnn : ‖x‖₊ < r := by exact_mod_cast hx
      exact (ENNReal.coe_lt_coe.mpr hxnn).trans hr_lt
    have hs := hr₀.hasSum hmem
    rw [zero_add] at hs
    refine hs.congr_fun fun a ↦ ?_
    have hfun : (fun _ : Fin a ↦ x) = fun _ : Fin a ↦ x • (1 : ℂ) := by ext; simp
    rw [hfun, (p a).map_smul_univ]
    simp

private noncomputable def ckCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (P : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E)
    (D : ℕ) (φSeq : ℕ → E) : ℕ → ℕ → E
  | 0, a => φSeq a
  | b + 1, a =>
      (((b + 1 : ℕ) : ℂ)⁻¹) •
        (((a + 1 : ℕ) : ℂ) • A (ckCoeff A P D φSeq b (a + 1)) +
          ∑ k ∈ Finset.range (D + 1),
            ∑ α ∈ Finset.Nat.antidiagonalTuple k a,
              ∑ β ∈ (Finset.Nat.antidiagonalTuple k b).attach,
                P k (fun j ↦ ckCoeff A P D φSeq (β.1 j) (α j)))
termination_by b => b
decreasing_by
  · exact Nat.lt_succ_self b
  · have hmem : ∑ i, β.1 i = b := Finset.Nat.mem_antidiagonalTuple.mp β.2
    have hle : β.1 j ≤ b :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq hmem
    omega

private lemma ckCoeff_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (P : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E)
    (D : ℕ) (φSeq : ℕ → E) (a : ℕ) :
    ckCoeff A P D φSeq 0 a = φSeq a := by
  rw [ckCoeff]

private lemma ckCoeff_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (P : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E)
    (D : ℕ) (φSeq : ℕ → E) (b a : ℕ) :
    ckCoeff A P D φSeq (b + 1) a =
      (((b + 1 : ℕ) : ℂ)⁻¹) •
        (((a + 1 : ℕ) : ℂ) • A (ckCoeff A P D φSeq b (a + 1)) +
          ∑ k ∈ Finset.range (D + 1),
            ∑ α ∈ Finset.Nat.antidiagonalTuple k a,
              ∑ β ∈ Finset.Nat.antidiagonalTuple k b,
                P k (fun j ↦ ckCoeff A P D φSeq (β j) (α j))) := by
  rw [ckCoeff]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  exact Finset.sum_attach (Finset.Nat.antidiagonalTuple k b)
    (fun β ↦ P k (fun j ↦ ckCoeff A P D φSeq (β j) (α j)))

private lemma norm_ckCoeff_nonlinear_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E)
    {c : ℕ → ℕ → E} {D b a : ℕ} {K α β : ℝ}
    (hK_one : 1 ≤ K) (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (ih : ∀ m < b + 1, ∀ a', ‖c m a'‖ ≤
      K * (Nat.choose (a' + m) a' : ℝ) * α ^ a' * β ^ m * ckMajorantSeq D (a' + m)) :
    ‖∑ k ∈ Finset.range (D + 1), ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
      ∑ βt ∈ Finset.Nat.antidiagonalTuple k b, P k (fun j ↦ c (βt j) (αt j))‖ ≤
      ((b + 1 : ℕ) : ℝ) * (((max D 2 - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (D + 1), ‖P k‖ * K ^ k) *
        K * (Nat.choose (a + (b + 1)) a : ℝ) * α ^ a * β ^ b * ckMajorantSeq D (a + (b + 1)) := by
  let m : ℝ := ((max D 2 - 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := max_two_sub_one_cast_pos D
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_one
  have hch_ab : ((a + b + 1 : ℕ) : ℝ) * (Nat.choose (a + b) a : ℝ) =
      ((b + 1 : ℕ) : ℝ) * (Nat.choose (a + (b + 1)) a : ℝ) := by
    have h := Nat.add_one_mul_choose_eq (a + b) b
    have hsym1 : Nat.choose (a + b) b = Nat.choose (a + b) a := by
      rw [← Nat.choose_symm (by omega : a ≤ a + b)]; congr 1; omega
    have hsym2 : Nat.choose (a + b + 1) (b + 1) = Nat.choose (a + b + 1) a := by
      rw [← Nat.choose_symm (by omega : a ≤ a + b + 1)]; congr 1; omega
    rw [hsym1, hsym2] at h
    exact_mod_cast (by rw [show a + (b + 1) = a + b + 1 by omega]; exact h.trans (Nat.mul_comm _ _))
  have hterm_k : ∀ k ∈ Finset.range (D + 1),
      ‖∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
        ∑ βt ∈ Finset.Nat.antidiagonalTuple k b, P k (fun j ↦ c (βt j) (αt j))‖ ≤
        ((b + 1 : ℕ) : ℝ) * (m * (‖P k‖ * K ^ k)) * K *
          (Nat.choose (a + (b + 1)) a : ℝ) * α ^ a * β ^ b *
          ckMajorantSeq D (a + (b + 1)) := by
    intro k hk
    have hkD : k ≤ max D 2 := by have hk' := Finset.mem_range.mp hk; omega
    have hinner : ∀ αt ∈ Finset.Nat.antidiagonalTuple k a,
        ∀ βt ∈ Finset.Nat.antidiagonalTuple k b,
          ‖P k (fun j ↦ c (βt j) (αt j))‖ ≤ ‖P k‖ * K ^ k * α ^ a * β ^ b *
            ∏ j : Fin k, (Nat.choose (αt j + βt j) (αt j) : ℝ) *
              ckMajorantSeq D (αt j + βt j) := by
      intro αt hαt βt hβt
      have hαsum : ∑ j : Fin k, αt j = a := Finset.Nat.mem_antidiagonalTuple.mp hαt
      have hβsum : ∑ j : Fin k, βt j = b := Finset.Nat.mem_antidiagonalTuple.mp hβt
      have hβlt : ∀ j : Fin k, βt j < b + 1 := fun j ↦ by
        have hle : βt j ≤ b :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq hβsum
        omega
      calc
        ‖P k (fun j ↦ c (βt j) (αt j))‖
            ≤ ‖P k‖ * ∏ j : Fin k, ‖c (βt j) (αt j)‖ := (P k).le_opNorm _
        _ ≤ ‖P k‖ * ∏ j : Fin k, (K * (Nat.choose (αt j + βt j) (αt j) : ℝ) *
              α ^ αt j * β ^ βt j * ckMajorantSeq D (αt j + βt j)) := by
              gcongr with j _
              exact ih (βt j) (hβlt j) (αt j)
        _ = ‖P k‖ * ((∏ _j : Fin k, K) * (∏ j : Fin k, α ^ αt j) * (∏ j : Fin k, β ^ βt j) *
              ∏ j : Fin k, (Nat.choose (αt j + βt j) (αt j) : ℝ) *
                ckMajorantSeq D (αt j + βt j)) := by
              simp only [Finset.prod_mul_distrib]; ring
        _ = _ := by
              rw [Finset.prod_const, Finset.card_fin, Finset.prod_pow_eq_pow_sum, hαsum,
                Finset.prod_pow_eq_pow_sum, hβsum]
              ring
    have hconv := sum_antidiagonalTuple_ckMajorantSeq_le hkD (a + b)
    push_cast at hconv
    calc
      ‖∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
          ∑ βt ∈ Finset.Nat.antidiagonalTuple k b, P k (fun j ↦ c (βt j) (αt j))‖
          ≤ ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
              ∑ βt ∈ Finset.Nat.antidiagonalTuple k b, ‖P k (fun j ↦ c (βt j) (αt j))‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun αt _ ↦ norm_sum_le _ _)
      _ ≤ ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
            ∑ βt ∈ Finset.Nat.antidiagonalTuple k b, ‖P k‖ * K ^ k * α ^ a * β ^ b *
              ∏ j : Fin k, (Nat.choose (αt j + βt j) (αt j) : ℝ) *
                ckMajorantSeq D (αt j + βt j) :=
            Finset.sum_le_sum fun αt hαt ↦ Finset.sum_le_sum fun βt hβt ↦ hinner αt hαt βt hβt
      _ = ‖P k‖ * K ^ k * α ^ a * β ^ b * ((Nat.choose (a + b) a : ℝ) *
            ∑ γ ∈ Finset.Nat.antidiagonalTuple k (a + b), ∏ j : Fin k, ckMajorantSeq D (γ j)) := by
            simp_rw [← Finset.mul_sum, sum_antidiagonalTuple_choose_mul]
      _ ≤ ‖P k‖ * K ^ k * α ^ a * β ^ b * ((Nat.choose (a + b) a : ℝ) *
            (m * ((a : ℝ) + (b : ℝ) + 1) * ckMajorantSeq D (a + b + 1))) := by
            gcongr
      _ = ‖P k‖ * K ^ k * α ^ a * β ^ b * m *
            (((a + b + 1 : ℕ) : ℝ) * (Nat.choose (a + b) a : ℝ)) *
            ckMajorantSeq D (a + (b + 1)) := by
            push_cast; rw [show a + (b + 1) = a + b + 1 by omega]; ring
      _ = (((b + 1 : ℕ) : ℝ) * (m * (‖P k‖ * K ^ k)) * (Nat.choose (a + (b + 1)) a : ℝ) *
            α ^ a * β ^ b * ckMajorantSeq D (a + (b + 1))) * 1 := by
            rw [hch_ab]; ring
      _ ≤ (((b + 1 : ℕ) : ℝ) * (m * (‖P k‖ * K ^ k)) * (Nat.choose (a + (b + 1)) a : ℝ) *
            α ^ a * β ^ b * ckMajorantSeq D (a + (b + 1))) * K := by
            have := (ckMajorantSeq_pos D (a + (b + 1))).le
            gcongr
      _ = _ := by ring
  calc
    ‖∑ k ∈ Finset.range (D + 1), ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
        ∑ βt ∈ Finset.Nat.antidiagonalTuple k b, P k (fun j ↦ c (βt j) (αt j))‖
        ≤ ∑ k ∈ Finset.range (D + 1), ‖∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
            ∑ βt ∈ Finset.Nat.antidiagonalTuple k b, P k (fun j ↦ c (βt j) (αt j))‖ :=
          norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (D + 1), ((b + 1 : ℕ) : ℝ) * (m * (‖P k‖ * K ^ k)) * K *
          (Nat.choose (a + (b + 1)) a : ℝ) * α ^ a * β ^ b * ckMajorantSeq D (a + (b + 1)) :=
          Finset.sum_le_sum hterm_k
    _ = _ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
            ← Finset.sum_mul]
          simp_rw [← Finset.mul_sum]
          ring

private lemma norm_ckCoeff_majorant_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (P : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E)
    (D : ℕ) {φSeq : ℕ → E} {K₀ R K α β : ℝ} (hR : 0 < R)
    (hφ : ∀ a, ‖φSeq a‖ ≤ K₀ * R⁻¹ ^ a)
    (hK_one : 1 ≤ K) (hK_base : ((max D 2 - 1 : ℕ) : ℝ) * K₀ ≤ K)
    (hα_one : 1 ≤ α) (hα_base : 2 * R⁻¹ ≤ α)
    (hβ_one : 1 ≤ β)
    (hβ_step : ‖A‖ * α + ((max D 2 - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (D + 1), ‖P k‖ * K ^ k ≤ β) :
    ∀ b a, ‖ckCoeff A P D φSeq b a‖ ≤
      K * (Nat.choose (a + b) a : ℝ) * α ^ a * β ^ b * ckMajorantSeq D (a + b) := by
  let m : ℝ := ((max D 2 - 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := max_two_sub_one_cast_pos D
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_one
  have hα_pos : 0 < α := zero_lt_one.trans_le hα_one
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ_one
  intro b
  induction b using Nat.strong_induction_on with
  | ind n ih =>
    intro a
    cases n with
    | zero =>
      rw [ckCoeff_zero, add_zero, Nat.choose_self, Nat.cast_one, mul_one, pow_zero, mul_one]
      have h1 : 1 ≤ m * (2 : ℝ) ^ a * ckMajorantSeq D a := one_le_mul_two_pow_ckMajorantSeq D a
      have hRinv : R⁻¹ ≤ α / 2 := by linarith
      have hK_div : K₀ ≤ K / m := (le_div_iff₀ hm_pos).mpr (by simpa only [mul_comm] using hK_base)
      calc
        ‖φSeq a‖ ≤ K₀ * R⁻¹ ^ a := hφ a
        _ ≤ (K / m) * (α / 2) ^ a :=
          mul_le_mul hK_div (pow_le_pow_left₀ (by positivity) hRinv a)
            (by positivity) (by positivity)
        _ = (K * α ^ a) / (m * (2 : ℝ) ^ a) := by rw [div_pow]; ring
        _ ≤ K * α ^ a * ckMajorantSeq D a := by
          rw [div_le_iff₀ (by positivity)]
          calc
            K * α ^ a = (K * α ^ a) * 1 := by ring
            _ ≤ (K * α ^ a) * (m * (2 : ℝ) ^ a * ckMajorantSeq D a) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = _ := by ring
    | succ b =>
      rw [ckCoeff_succ, norm_smul, norm_inv, Complex.norm_natCast]
      have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
      have hterm1 :
          ‖((a + 1 : ℕ) : ℂ) • A (ckCoeff A P D φSeq b (a + 1))‖ ≤
            ((b + 1 : ℕ) : ℝ) * (‖A‖ * α) * K * (Nat.choose (a + (b + 1)) a : ℝ) *
              α ^ a * β ^ b * ckMajorantSeq D (a + (b + 1)) := by
        rw [norm_smul, Complex.norm_natCast]
        have hih := ih b (Nat.lt_succ_self b) (a + 1)
        have hch : Nat.choose (a + b + 1) (a + 1) * (a + 1) =
            Nat.choose (a + b + 1) a * (b + 1) := by
          have h := Nat.choose_succ_right_eq (a + b + 1) a
          rwa [show a + b + 1 - a = b + 1 by omega] at h
        have hchR : ((a + 1 : ℕ) : ℝ) * (Nat.choose ((a + 1) + b) (a + 1) : ℝ) =
            ((b + 1 : ℕ) : ℝ) * (Nat.choose (a + (b + 1)) a : ℝ) := by
          exact_mod_cast (by
            rw [show a + 1 + b = a + b + 1 by omega, show a + (b + 1) = a + b + 1 by omega]
            linarith [hch])
        calc
          ((a + 1 : ℕ) : ℝ) * ‖A (ckCoeff A P D φSeq b (a + 1))‖
              ≤ ((a + 1 : ℕ) : ℝ) * (‖A‖ * ‖ckCoeff A P D φSeq b (a + 1)‖) := by
                gcongr; exact A.le_opNorm _
          _ ≤ ((a + 1 : ℕ) : ℝ) * (‖A‖ * (K * (Nat.choose ((a + 1) + b) (a + 1) : ℝ) *
                α ^ (a + 1) * β ^ b * ckMajorantSeq D ((a + 1) + b))) := by gcongr
          _ = (((a + 1 : ℕ) : ℝ) * (Nat.choose ((a + 1) + b) (a + 1) : ℝ)) *
                (‖A‖ * K * α ^ (a + 1) * β ^ b * ckMajorantSeq D (a + (b + 1))) := by
                rw [show (a + 1) + b = a + (b + 1) by omega]; ring
          _ = (((b + 1 : ℕ) : ℝ) * (Nat.choose (a + (b + 1)) a : ℝ)) *
                (‖A‖ * K * α ^ (a + 1) * β ^ b * ckMajorantSeq D (a + (b + 1))) := by rw [hchR]
          _ = _ := by rw [pow_succ]; ring
      have hterm2 := norm_ckCoeff_nonlinear_le P hK_one hα_pos hβ_pos ih (a := a)
      calc
        ((b + 1 : ℕ) : ℝ)⁻¹ * ‖((a + 1 : ℕ) : ℂ) • A (ckCoeff A P D φSeq b (a + 1)) +
            ∑ k ∈ Finset.range (D + 1), ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
              ∑ βt ∈ Finset.Nat.antidiagonalTuple k b,
                P k (fun j ↦ ckCoeff A P D φSeq (βt j) (αt j))‖
            ≤ ((b + 1 : ℕ) : ℝ)⁻¹ *
                (‖((a + 1 : ℕ) : ℂ) • A (ckCoeff A P D φSeq b (a + 1))‖ +
                  ‖∑ k ∈ Finset.range (D + 1), ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
                    ∑ βt ∈ Finset.Nat.antidiagonalTuple k b,
                      P k (fun j ↦ ckCoeff A P D φSeq (βt j) (αt j))‖) := by
              gcongr; exact norm_add_le _ _
        _ ≤ ((b + 1 : ℕ) : ℝ)⁻¹ *
              (((b + 1 : ℕ) : ℝ) * (‖A‖ * α) * K * (Nat.choose (a + (b + 1)) a : ℝ) *
                α ^ a * β ^ b * ckMajorantSeq D (a + (b + 1)) +
              ((b + 1 : ℕ) : ℝ) * (m * ∑ k ∈ Finset.range (D + 1), ‖P k‖ * K ^ k) * K *
                (Nat.choose (a + (b + 1)) a : ℝ) * α ^ a * β ^ b *
                ckMajorantSeq D (a + (b + 1))) := by gcongr
        _ = (‖A‖ * α + m * ∑ k ∈ Finset.range (D + 1), ‖P k‖ * K ^ k) * K *
              (Nat.choose (a + (b + 1)) a : ℝ) * α ^ a * β ^ b * ckMajorantSeq D (a + (b + 1)) := by
              field_simp [hb1_pos.ne']
        _ ≤ β * K * (Nat.choose (a + (b + 1)) a : ℝ) * α ^ a * β ^ b *
              ckMajorantSeq D (a + (b + 1)) := by
              have := (ckMajorantSeq_pos D (a + (b + 1))).le
              gcongr
        _ = K * (Nat.choose (a + (b + 1)) a : ℝ) * α ^ a * β ^ (b + 1) *
              ckMajorantSeq D (a + (b + 1)) := by rw [pow_succ]; ring

private lemma norm_ckCoeff_geom_bound {E : Type*} [NormedAddCommGroup E]
    {c : ℕ → ℕ → E} {D : ℕ} {K α β : ℝ} (hK : 0 < K) (hα : 0 < α) (hβ : 0 < β)
    (hc : ∀ b a, ‖c b a‖ ≤ K * (Nat.choose (a + b) a : ℝ) * α ^ a * β ^ b * ckMajorantSeq D (a + b))
    (b a : ℕ) :
    ‖c b a‖ ≤ K * (2 * α) ^ a * (2 * β) ^ b := by
  have hch : (Nat.choose (a + b) a : ℝ) ≤ (2 : ℝ) ^ (a + b) := by
    exact_mod_cast calc
      Nat.choose (a + b) a ≤ ∑ m ∈ Finset.range (a + b + 1), Nat.choose (a + b) m :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (a + b) := Nat.sum_range_choose (a + b)
  calc
    ‖c b a‖ ≤ K * (Nat.choose (a + b) a : ℝ) * α ^ a * β ^ b * ckMajorantSeq D (a + b) := hc b a
    _ ≤ K * (2 : ℝ) ^ (a + b) * α ^ a * β ^ b * 1 := by
      refine mul_le_mul (by gcongr) (ckMajorantSeq_le_one D (a + b))
        (ckMajorantSeq_pos D (a + b)).le (by positivity)
    _ = K * (2 * α) ^ a * (2 * β) ^ b := by rw [pow_add, mul_pow, mul_pow]; ring

private lemma summable_prod_of_summable_nonneg {k : ℕ} {g : Fin k → ℕ → ℝ}
    (hg₀ : ∀ j n, 0 ≤ g j n) (hg : ∀ j, Summable (g j)) :
    Summable (fun β : Fin k → ℕ ↦ ∏ j : Fin k, g j (β j)) := by
  induction k with
  | zero => exact Summable.of_finite
  | succ k ih =>
    let e : (ℕ × (Fin k → ℕ)) ≃ (Fin (k + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun β ↦ (β 0, Fin.tail β)
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun β ↦ Fin.cons_self_tail β }
    rw [← e.summable_iff]
    have hs : Summable fun p : ℕ × (Fin k → ℕ) ↦
        g 0 p.1 * ∏ j : Fin k, g j.succ (p.2 j) :=
      (hg 0).mul_of_nonneg (ih (fun j n ↦ hg₀ j.succ n) (fun j ↦ hg j.succ))
        (fun n ↦ hg₀ 0 n) (fun β' ↦ Finset.prod_nonneg fun j _ ↦ hg₀ j.succ (β' j))
    exact hs.congr fun p ↦ by simp [e, Fin.prod_univ_succ]

private lemma hasSum_multilinear_tsum {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {k : ℕ} (P : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) G)
    {f : Fin k → ℕ → E} (hf : ∀ j, Summable fun n ↦ ‖f j n‖) :
    HasSum (fun β : Fin k → ℕ ↦ P (fun j ↦ f j (β j))) (P (fun j ↦ ∑' n, f j n)) := by
  induction k generalizing G with
  | zero =>
    have heq : (fun j : Fin 0 ↦ ∑' n, f j n) = (fun j : Fin 0 ↦ f j 0) := Subsingleton.elim _ _
    rw [heq]
    refine hasSum_single (0 : Fin 0 → ℕ) fun β hβ ↦ ?_
    exfalso; exact hβ (Subsingleton.elim _ _)
  | succ k ih =>
    let e : (ℕ × (Fin k → ℕ)) ≃ (Fin (k + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun β ↦ (β 0, Fin.tail β)
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun β ↦ Fin.cons_self_tail β }
    have hg_prod : Summable (fun p : ℕ × (Fin k → ℕ) ↦
        ‖f 0 p.1‖ * ∏ j : Fin k, ‖f j.succ (p.2 j)‖) :=
      (hf 0).mul_of_nonneg
        (summable_prod_of_summable_nonneg (fun j n ↦ norm_nonneg _) (fun j ↦ hf j.succ))
        (fun _ ↦ norm_nonneg _) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    have hprod_sum : Summable (fun p : ℕ × (Fin k → ℕ) ↦
        P (Fin.cons (f 0 p.1) (fun j ↦ f j.succ (p.2 j)))) := by
      refine Summable.of_norm_bounded (hg_prod.mul_left ‖P‖) fun p ↦ ?_
      refine (P.le_opNorm _).trans_eq ?_
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp_rw [Fin.cons_succ]
    have hsum_prod : Summable (fun β : Fin (k + 1) → ℕ ↦ P (fun j ↦ f j (β j))) := by
      rw [← e.summable_iff]
      refine hprod_sum.congr fun p ↦ ?_
      congr 1; ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
    refine hsum_prod.hasSum_iff.mpr ?_
    rw [← e.tsum_eq]
    have htsum_congr :
        (∑' p : ℕ × (Fin k → ℕ), P (fun j ↦ f j (e p j))) =
          ∑' p : ℕ × (Fin k → ℕ), P (Fin.cons (f 0 p.1) (fun j ↦ f j.succ (p.2 j))) := by
      refine tsum_congr fun p ↦ ?_
      congr 1; ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
    rw [htsum_congr, hprod_sum.tsum_prod' (fun b₀ ↦ hprod_sum.comp_injective
      (Prod.mk_right_injective b₀))]
    have hinner : ∀ b₀ : ℕ,
        (∑' β' : Fin k → ℕ, P (Fin.cons (f 0 b₀) (fun j ↦ f j.succ (β' j)))) =
          P.curryLeft (f 0 b₀) (fun j ↦ ∑' n, f j.succ n) := fun b₀ ↦ by
      have hs := ih (P.curryLeft (f 0 b₀)) (fun j ↦ hf j.succ)
      simpa only [ContinuousMultilinearMap.curryLeft_apply] using hs.tsum_eq
    simp_rw [hinner]
    let L : E →L[ℂ] G :=
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k ↦ E) G
        (fun j ↦ ∑' n, f j.succ n)).comp P.curryLeft
    have hL : (∑' b₀ : ℕ, L (f 0 b₀)) = L (∑' b₀ : ℕ, f 0 b₀) :=
      (L.map_tsum (hf 0).of_norm).symm
    change (∑' b₀ : ℕ, L (f 0 b₀)) = _
    rw [hL]
    change (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k ↦ E) G
      (fun j ↦ ∑' n, f j.succ n)) (P.curryLeft (∑' b₀ : ℕ, f 0 b₀)) = _
    rw [ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.curryLeft_apply]
    congr 1
    ext j
    exact Fin.cases rfl (fun _ ↦ rfl) j

private lemma hasSum_powerSeries_multilinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {k : ℕ} (P : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E)
    {f : Fin k → ℕ → E} {z : ℂ} (hf : ∀ j, Summable fun n : ℕ ↦ ‖z ^ n • f j n‖) :
    HasSum
      (fun a : ℕ ↦ z ^ a • ∑ α ∈ Finset.Nat.antidiagonalTuple k a, P (fun j ↦ f j (α j)))
      (P (fun j ↦ ∑' n : ℕ, z ^ n • f j n)) := by
  have hs := hasSum_multilinear_tsum P (f := fun j n ↦ z ^ n • f j n) hf
  let e := Finset.Nat.sigmaAntidiagonalTupleEquivTuple k
  have hs_sig : Summable (fun p : (Σ a, Finset.Nat.antidiagonalTuple k a) ↦
      P (fun j ↦ z ^ (e p j) • f j (e p j))) :=
    (e.summable_iff).mpr hs.summable
  have hterm : ∀ a : ℕ,
      (∑' α : Finset.Nat.antidiagonalTuple k a, P (fun j ↦ z ^ (e ⟨a, α⟩ j) • f j (e ⟨a, α⟩ j))) =
        z ^ a • ∑ α ∈ Finset.Nat.antidiagonalTuple k a, P (fun j ↦ f j (α j)) := fun a ↦ by
    rw [tsum_fintype]
    have he_coe : (∑ α : Finset.Nat.antidiagonalTuple k a,
        P (fun j ↦ z ^ (e ⟨a, α⟩ j) • f j (e ⟨a, α⟩ j))) =
        ∑ α ∈ Finset.Nat.antidiagonalTuple k a, P (fun j ↦ z ^ (α j) • f j (α j)) := by
      simpa only [e, Finset.Nat.sigmaAntidiagonalTupleEquivTuple_apply] using
        Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple k a)
          (fun α ↦ P (fun j ↦ z ^ (α j) • f j (α j)))
    rw [he_coe, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [P.map_smul_univ, Finset.prod_pow_eq_pow_sum, Finset.Nat.mem_antidiagonalTuple.mp hα]
  have hsum_sig := hs_sig.sigma' (fun _ ↦ Summable.of_finite)
  have hsum_out : Summable (fun a : ℕ ↦
      z ^ a • ∑ α ∈ Finset.Nat.antidiagonalTuple k a, P (fun j ↦ f j (α j))) :=
    hsum_sig.congr hterm
  refine hsum_out.hasSum_iff.mpr ?_
  rw [← hs.tsum_eq, ← e.tsum_eq, hs_sig.tsum_sigma' (fun _ ↦ Summable.of_finite)]
  exact tsum_congr fun a ↦ (hterm a).symm

private lemma summable_powerSeries_norm_complex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℕ → E} {C A r : ℝ} (hA : 0 < A)
    (hf : ∀ n, ‖f n‖ ≤ C * A ^ n) (hr : r * A < 1) {z : ℂ} (hz : ‖z‖ < r) :
    Summable fun n : ℕ ↦ ‖z ^ n • f n‖ := by
  have hr_pos : 0 < r := (norm_nonneg z).trans_lt hz
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (mul_nonneg hr_pos.le hA.le) hr).mul_left C)
  rw [norm_smul, norm_pow]
  calc
    ‖z‖ ^ n * ‖f n‖ ≤ r ^ n * (C * A ^ n) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz.le n) (hf n) (norm_nonneg _)
        (pow_nonneg hr_pos.le n)
    _ = C * (r * A) ^ n := by rw [mul_pow]; ring

private lemma norm_tsum_powerSeries_le_complex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℕ → E} {C A r : ℝ} (hf : ∀ n, ‖f n‖ ≤ C * A ^ n)
    {z : ℂ} (hz : ‖z‖ ≤ r) (hrA : r * A = 1 / 4) :
    ‖∑' n : ℕ, z ^ n • f n‖ ≤ 2 * C := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg (f 0)).trans (hf 0)
  have hmaj := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left C
  have hbound : ∀ n : ℕ, ‖z ^ n • f n‖ ≤ C * (1 / 4 : ℝ) ^ n := fun n ↦ by
    rw [norm_smul, norm_pow]
    calc
      ‖z‖ ^ n * ‖f n‖ ≤ r ^ n * (C * A ^ n) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz n) (hf n) (norm_nonneg _)
          (pow_nonneg ((norm_nonneg z).trans hz) n)
      _ = C * (r * A) ^ n := by rw [mul_pow]; ring
      _ = C * (1 / 4 : ℝ) ^ n := by rw [hrA]
  have hs : Summable fun n : ℕ ↦ ‖z ^ n • f n‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hmaj.summable
  have hts : ‖∑' n : ℕ, z ^ n • f n‖ ≤ C * (1 - (1 / 4 : ℝ))⁻¹ :=
    (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hbound hmaj.summable).trans_eq hmaj.tsum_eq)
  nlinarith

private lemma deriv_eq_powerSeries_complex_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {F : ℂ → E} {f : ℕ → E} {C A r : ℝ}
    (hA : 0 < A) (hr_pos : 0 < r) (hf : ∀ n, ‖f n‖ ≤ C * A ^ n)
    (hr : 2 * r * A < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r)
    (hF : ∀ w ∈ Metric.ball (0 : ℂ) r, F w = ∑' n : ℕ, w ^ n • f n) :
    deriv F z = ∑' n : ℕ, z ^ n • (((n + 1 : ℕ) : ℂ) • f (n + 1)) := by
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 0 else C * A * (2 * r * A) ^ (n - 1)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using (summable_geometric_of_lt_one (by positivity) hr).mul_left (C * A)
  let g' : ℕ → ℂ → E := fun n w ↦
    if n = 0 then 0 else ((n : ℂ) * w ^ (n - 1)) • f n
  have hg : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r,
      HasDerivAt (fun t : ℂ ↦ t ^ n • f n) (g' n w) w := fun n w _ ↦ by
    cases n with
    | zero => simpa [g'] using hasDerivAt_const w (f 0)
    | succ k =>
      simpa [g', mul_comm] using ((hasDerivAt_pow (k + 1) w).smul_const (f (k + 1)))
  have hg' : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r, ‖g' n w‖ ≤ u n := fun n w hw ↦ by
    cases n with
    | zero => simp [g', u]
    | succ k =>
      simp only [g', u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, norm_smul, norm_mul, Complex.norm_natCast, norm_pow]
      have hw_le : ‖w‖ ≤ r := (mem_ball_zero_iff.mp hw).le
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast Nat.succ_le_of_lt k.lt_two_pow_self
      calc
        ((k + 1 : ℕ) : ℝ) * ‖w‖ ^ k * ‖f (k + 1)‖
            ≤ (2 : ℝ) ^ k * r ^ k * (C * A ^ (k + 1)) := by gcongr; exact hf (k + 1)
        _ = C * A * (2 * r * A) ^ k := by rw [pow_succ, mul_pow, mul_pow]; ring
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hg hg' (mem_ball_self hr_pos)
    (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [zero_pow (show n ≠ 0 by simpa using hn)]) hz
  have hshift : (∑' n : ℕ, g' n z) =
      ∑' n : ℕ, z ^ n • (((n + 1 : ℕ) : ℂ) • f (n + 1)) := by
    rw [(.of_norm_bounded hu fun n ↦ hg' n z hz : Summable fun n ↦ g' n z).tsum_eq_zero_add]
    simp only [g', ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
      zero_add]
    refine tsum_congr fun n ↦ ?_
    rw [smul_smul, mul_comm]
  rw [hshift] at htsum
  exact (Filter.EventuallyEq.deriv_eq
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hF)).trans htsum.deriv

private lemma pow_two_shift_mul_le_complex {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (2 * C * (2 * A) ^ (n + 1)) ≤ (4 * C * A) * (4 * A) ^ n := by
  have hn : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.succ_le_of_lt n.lt_two_pow_self
  calc
    ((n + 1 : ℕ) : ℝ) * (2 * C * (2 * A) ^ (n + 1))
        ≤ (2 : ℝ) ^ n * (2 * C * (2 * A) ^ (n + 1)) := by gcongr
    _ = (4 * C * A) * ((2 : ℝ) ^ n * (2 * A) ^ n) := by rw [pow_succ]; ring
    _ = (4 * C * A) * (4 * A) ^ n := by rw [← mul_pow]; congr 2; ring

private lemma analyticOnNhd_bivariate_complex_tsum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {c : ℕ → ℕ → E} {K α β rx rt : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hrx : rx < (2 * α)⁻¹) (hrt : rt < (2 * β)⁻¹)
    (hc : ∀ b a, ‖c b a‖ ≤ K * (2 * α) ^ a * (2 * β) ^ b) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ ↦ ∑' q : ℕ × ℕ, (p.1 ^ q.1 * p.2 ^ q.2) • c q.2 q.1)
      (Metric.ball 0 rx ×ˢ Metric.ball 0 rt) := by
  let w : Fin 2 → ℂ := ![(((2 * α)⁻¹ : ℝ) : ℂ), (((2 * β)⁻¹ : ℝ) : ℂ)]
  let c₂ : (Fin 2 → ℕ) → E := fun m ↦ c (m 1) (m 0)
  have hw_bound : ∀ m : Fin 2 → ℕ, ‖(∏ i : Fin 2, w i ^ m i) • c₂ m‖ ≤ K := fun m ↦ by
    rw [norm_smul, Fin.prod_univ_two, norm_mul, norm_pow, norm_pow]
    dsimp [w, c₂]
    simp only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * α)),
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * β))]
    calc
      (2 * α)⁻¹ ^ m 0 * (2 * β)⁻¹ ^ m 1 * ‖c (m 1) (m 0)‖
          ≤ (2 * α)⁻¹ ^ m 0 * (2 * β)⁻¹ ^ m 1 * (K * (2 * α) ^ m 0 * (2 * β) ^ m 1) := by
            gcongr; exact hc (m 1) (m 0)
      _ = K * ((2 * α)⁻¹ ^ m 0 * (2 * α) ^ m 0) * ((2 * β)⁻¹ ^ m 1 * (2 * β) ^ m 1) := by ring
      _ = K := by
        rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ (by positivity),
          inv_mul_cancel₀ (by positivity)]
        simp
  have hU := Complex.analyticOnNhd_monomial_tsum_of_norm_smul_le hw_bound
  let L : ℂ × ℂ →L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℂ ℂ ℂ, ContinuousLinearMap.snd ℂ ℂ ℂ]
  have hmem : ∀ p ∈ Metric.ball (0 : ℂ) rx ×ˢ Metric.ball (0 : ℂ) rt,
      L p ∈ Set.univ.pi fun i : Fin 2 ↦ Metric.ball (0 : ℂ) ‖w i‖ := fun p hp i _ ↦ by
    fin_cases i
    · rw [mem_ball_zero_iff]
      change ‖p.1‖ < ‖(((2 * α)⁻¹ : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
      exact (mem_ball_zero_iff.mp hp.1).trans hrx
    · rw [mem_ball_zero_iff]
      change ‖p.2‖ < ‖(((2 * β)⁻¹ : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
      exact (mem_ball_zero_iff.mp hp.2).trans hrt
  have hcomp : AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ ↦ ∑' m : Fin 2 → ℕ, (∏ i : Fin 2, L p i ^ m i) • c₂ m)
      (Metric.ball 0 rx ×ˢ Metric.ball 0 rt) := fun p hp ↦
    (hU (L p) (hmem p hp)).comp (L.analyticAt p)
  refine hcomp.congr (isOpen_ball.prod isOpen_ball) fun p _ ↦ ?_
  let e : (Fin 2 → ℕ) ≃ ℕ × ℕ :=
    { toFun := fun m ↦ (m 0, m 1)
      invFun := fun q ↦ ![q.1, q.2]
      left_inv := fun m ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun q ↦ by cases q; rfl }
  have hsimp : (∑' m : Fin 2 → ℕ, (∏ i : Fin 2, L p i ^ m i) • c₂ m) =
      ∑' m : Fin 2 → ℕ, (p.1 ^ (e m).1 * p.2 ^ (e m).2) • c (e m).2 (e m).1 :=
    tsum_congr fun m ↦ by rw [Fin.prod_univ_two]; rfl
  rw [hsimp]
  exact e.tsum_eq (fun q : ℕ × ℕ ↦ (p.1 ^ q.1 * p.2 ^ q.2) • c q.2 q.1)

private lemma pde_powerSeries_A_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) {c : ℕ → ℕ → E} {K α β rx rt : ℝ}
    (hK : 0 < K) (hα : 0 < α) (hβ : 0 < β) (hrx_pos : 0 < rx) (hrt_pos : 0 < rt)
    (hrx_2α : rx * (2 * α) = 1 / 4) (hrt_2β : rt * (2 * β) = 1 / 4)
    (hc_geom : ∀ b a, ‖c b a‖ ≤ K * (2 * α) ^ a * (2 * β) ^ b)
    {x t : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) rx) (ht : t ∈ Metric.ball (0 : ℂ) rt)
    {u : ℂ × ℂ → E}
    (hu_eq_H : ∀ x ∈ Metric.ball (0 : ℂ) rx, ∀ t ∈ Metric.ball (0 : ℂ) rt,
      u (x, t) = ∑' a : ℕ, x ^ a • ∑' b : ℕ, t ^ b • c b a) :
    A (deriv (fun y ↦ u (y, t)) x) =
        ∑' b : ℕ, t ^ b • ∑' a : ℕ, x ^ a • (((a + 1 : ℕ) : ℂ) • A (c b (a + 1))) ∧
      Summable (fun b : ℕ ↦ t ^ b • ∑' a : ℕ, x ^ a • (((a + 1 : ℕ) : ℂ) • A (c b (a + 1)))) := by
  have hH_bd : ∀ a, ‖∑' b : ℕ, t ^ b • c b a‖ ≤ (2 * K) * (2 * α) ^ a := fun a ↦ by
    have h := norm_tsum_powerSeries_le_complex (C := K * (2 * α) ^ a) (A := 2 * β)
      (fun b ↦ hc_geom b a) (mem_ball_zero_iff.mp ht).le hrt_2β
    linarith
  have hdx : deriv (fun y ↦ u (y, t)) x =
      ∑' a : ℕ, x ^ a • (((a + 1 : ℕ) : ℂ) • ∑' b : ℕ, t ^ b • c b (a + 1)) :=
    deriv_eq_powerSeries_complex_ball (by positivity) hrx_pos hH_bd
      (by linarith [hrx_2α]) hx (fun y hy ↦ hu_eq_H y hy t ht)
  have hH1_bd : ∀ a : ℕ,
      ‖((a + 1 : ℕ) : ℂ) • ∑' b : ℕ, t ^ b • c b (a + 1)‖ ≤ (4 * K * α) * (4 * α) ^ a :=
    fun a ↦ by
      rw [norm_smul, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left (hH_bd (a + 1)) (Nat.cast_nonneg _)).trans
        (pow_two_shift_mul_le_complex hK.le hα.le a)
  have hs1 : Summable fun a : ℕ ↦
      x ^ a • (((a + 1 : ℕ) : ℂ) • ∑' b : ℕ, t ^ b • c b (a + 1)) :=
    (summable_powerSeries_norm_complex (by positivity) hH1_bd
      (by linarith [hrx_2α]) (mem_ball_zero_iff.mp hx)).of_norm
  have hdouble : Summable fun q : ℕ × ℕ ↦
      x ^ q.1 • (((q.1 + 1 : ℕ) : ℂ) • (t ^ q.2 • A (c q.2 (q.1 + 1)))) := by
    have hgeom : Summable fun q : ℕ × ℕ ↦
        (2 * ‖A‖ * K * α) * (1 / 2 : ℝ) ^ q.1 * (1 / 4 : ℝ) ^ q.2 := by
      simpa only [mul_assoc] using
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_of_nonneg
          (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
          (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left (2 * ‖A‖ * K * α)
    refine Summable.of_norm_bounded hgeom fun q ↦ ?_
    have hq1_le : ((q.1 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ q.1 := by
      exact_mod_cast Nat.succ_le_of_lt q.1.lt_two_pow_self
    have hx_le : ‖x‖ ≤ rx := (mem_ball_zero_iff.mp hx).le
    have ht_le : ‖t‖ ≤ rt := (mem_ball_zero_iff.mp ht).le
    rw [norm_smul, norm_smul, norm_smul, norm_pow, norm_pow, Complex.norm_natCast]
    have hA_bd : ‖A (c q.2 (q.1 + 1))‖ ≤ ‖A‖ * (K * (2 * α) ^ (q.1 + 1) * (2 * β) ^ q.2) :=
      (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hc_geom q.2 (q.1 + 1)) (norm_nonneg _))
    calc
      ‖x‖ ^ q.1 * (((q.1 + 1 : ℕ) : ℝ) * (‖t‖ ^ q.2 * ‖A (c q.2 (q.1 + 1))‖))
          ≤ rx ^ q.1 * ((2 : ℝ) ^ q.1 *
              (rt ^ q.2 * (‖A‖ * (K * (2 * α) ^ (q.1 + 1) * (2 * β) ^ q.2)))) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx_le _)
              (mul_le_mul hq1_le (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht_le _) hA_bd
                (norm_nonneg _) (pow_nonneg hrt_pos.le _)) (by positivity) (by positivity))
              (by positivity) (pow_nonneg hrx_pos.le _)
      _ = (2 * ‖A‖ * K * α) * ((2 : ℝ) ^ q.1 * rx ^ q.1 * (2 * α) ^ q.1) *
            (rt ^ q.2 * (2 * β) ^ q.2) := by
            rw [pow_succ]; ring
      _ = (2 * ‖A‖ * K * α) * (2 * (rx * (2 * α))) ^ q.1 * (rt * (2 * β)) ^ q.2 := by
            rw [← mul_pow, ← mul_pow, ← mul_pow, mul_assoc (2 : ℝ) rx (2 * α)]
      _ = (2 * ‖A‖ * K * α) * (1 / 2 : ℝ) ^ q.1 * (1 / 4 : ℝ) ^ q.2 := by
            rw [hrx_2α, hrt_2β]; norm_num
  have hA_eq1 :
      (∑' a : ℕ, A (x ^ a • (((a + 1 : ℕ) : ℂ) • ∑' b : ℕ, t ^ b • c b (a + 1)))) =
        ∑' a : ℕ, ∑' b : ℕ, x ^ a • (((a + 1 : ℕ) : ℂ) • (t ^ b • A (c b (a + 1)))) := by
    refine tsum_congr fun a ↦ ?_
    have hsub : Summable fun b : ℕ ↦ t ^ b • c b (a + 1) :=
      (summable_powerSeries_norm_complex (by positivity)
        (fun b ↦ hc_geom b (a + 1)) (by linarith [hrt_2β]) (mem_ball_zero_iff.mp ht)).of_norm
    rw [map_smul, map_smul, A.map_tsum hsub]
    simp_rw [A.map_smul, ← tsum_const_smul'' ((a + 1 : ℕ) : ℂ), ← tsum_const_smul'' (x ^ a)]
  have hcomm :
      (∑' a : ℕ, ∑' b : ℕ, x ^ a • (((a + 1 : ℕ) : ℂ) • (t ^ b • A (c b (a + 1))))) =
        ∑' b : ℕ, ∑' a : ℕ, x ^ a • (((a + 1 : ℕ) : ℂ) • (t ^ b • A (c b (a + 1)))) :=
    (hdouble.tsum_comm' (fun a ↦ hdouble.comp_injective (Prod.mk_right_injective a))
      (fun b ↦ hdouble.comp_injective (Prod.mk_left_injective b))).symm
  have hrow_swap : ∀ b : ℕ,
      (∑' a : ℕ, x ^ a • (((a + 1 : ℕ) : ℂ) • (t ^ b • A (c b (a + 1))))) =
        t ^ b • ∑' a : ℕ, x ^ a • (((a + 1 : ℕ) : ℂ) • A (c b (a + 1))) := fun b ↦ by
    rw [← tsum_const_smul'' (t ^ b)]
    refine tsum_congr fun a ↦ ?_
    rw [smul_smul, smul_smul, smul_smul, smul_smul, mul_comm (t ^ b), mul_assoc,
      mul_comm ((a + 1 : ℕ) : ℂ) (t ^ b), ← mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [hdx, A.map_tsum hs1, hA_eq1, hcomm]
    exact tsum_congr hrow_swap
  · have hsum_b : Summable fun b : ℕ ↦
        ∑' a : ℕ, x ^ a • (((a + 1 : ℕ) : ℂ) • (t ^ b • A (c b (a + 1)))) :=
      (hdouble.prod_symm.hasSum.prod_fiberwise fun b ↦
        (hdouble.comp_injective (Prod.mk_left_injective b)).hasSum).summable
    exact hsum_b.congr hrow_swap

private lemma pde_powerSeries_evalPoly_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (D : ℕ)
    (P : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E)
    {c : ℕ → ℕ → E} {K α β rx rt : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hrx_2α : rx * (2 * α) = 1 / 4) (hrt_2β : rt * (2 * β) = 1 / 4)
    (hc_geom : ∀ b a, ‖c b a‖ ≤ K * (2 * α) ^ a * (2 * β) ^ b)
    {x t : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) rx) (ht : t ∈ Metric.ball (0 : ℂ) rt)
    {u : ℂ × ℂ → E}
    (hu_eq_G : ∀ x ∈ Metric.ball (0 : ℂ) rx, ∀ t ∈ Metric.ball (0 : ℂ) rt,
      u (x, t) = ∑' b : ℕ, t ^ b • ∑' a : ℕ, x ^ a • c b a) :
    evalPoly P D (u (x, t)) =
        ∑' b : ℕ, t ^ b • ∑' a : ℕ, x ^ a • ∑ k ∈ Finset.range (D + 1),
          ∑ αt ∈ Finset.Nat.antidiagonalTuple k a, ∑ βt ∈ Finset.Nat.antidiagonalTuple k b,
            P k (fun j ↦ c (βt j) (αt j)) ∧
      Summable (fun b : ℕ ↦ t ^ b • ∑' a : ℕ, x ^ a • ∑ k ∈ Finset.range (D + 1),
        ∑ αt ∈ Finset.Nat.antidiagonalTuple k a, ∑ βt ∈ Finset.Nat.antidiagonalTuple k b,
          P k (fun j ↦ c (βt j) (αt j))) := by
  let G : ℕ → ℂ → E := fun b y ↦ ∑' a : ℕ, y ^ a • c b a
  have hG_bd : ∀ b, ‖G b x‖ ≤ (2 * K) * (2 * β) ^ b := fun b ↦ by
    have h := norm_tsum_powerSeries_le_complex (C := K * (2 * β) ^ b) (A := 2 * α)
      (hf := fun a ↦ (hc_geom b a).trans_eq (by ring)) (mem_ball_zero_iff.mp hx).le hrx_2α
    linarith
  have hG_sum : ∀ b, Summable fun a : ℕ ↦ ‖x ^ a • c b a‖ := fun b ↦
    summable_powerSeries_norm_complex (by positivity)
      (C := K * (2 * β) ^ b) (A := 2 * α) (fun a ↦ (hc_geom b a).trans_eq (by ring))
      (by linarith [hrx_2α]) (mem_ball_zero_iff.mp hx)
  have ht_G_sum : Summable fun b : ℕ ↦ ‖t ^ b • G b x‖ :=
    summable_powerSeries_norm_complex (by positivity) hG_bd
      (by linarith [hrt_2β]) (mem_ball_zero_iff.mp ht)
  have hP_inner_pair : ∀ k b : ℕ,
      (∑ βt ∈ Finset.Nat.antidiagonalTuple k b, P k (fun j ↦ G (βt j) x)) =
        ∑' a : ℕ, x ^ a • ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
          ∑ βt ∈ Finset.Nat.antidiagonalTuple k b, P k (fun j ↦ c (βt j) (αt j)) ∧
      Summable (fun a : ℕ ↦ x ^ a • ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
        ∑ βt ∈ Finset.Nat.antidiagonalTuple k b, P k (fun j ↦ c (βt j) (αt j))) := by
    intro k b
    have hβ_hs : ∀ βt ∈ Finset.Nat.antidiagonalTuple k b,
        HasSum (fun a : ℕ ↦ x ^ a • ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
          P k (fun j ↦ c (βt j) (αt j))) (P k (fun j ↦ G (βt j) x)) := fun βt _ ↦
      hasSum_powerSeries_multilinear (P k) (fun j ↦ hG_sum (βt j))
    have hβ_sum : ∀ βt ∈ Finset.Nat.antidiagonalTuple k b,
        Summable (fun a : ℕ ↦ x ^ a • ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
          P k (fun j ↦ c (βt j) (αt j))) := fun βt hβt ↦ (hβ_hs βt hβt).summable
    refine ⟨?_, ?_⟩
    · calc
        ∑ βt ∈ Finset.Nat.antidiagonalTuple k b, P k (fun j ↦ G (βt j) x)
            = ∑ βt ∈ Finset.Nat.antidiagonalTuple k b,
                ∑' a : ℕ, x ^ a • ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
                  P k (fun j ↦ c (βt j) (αt j)) :=
              Finset.sum_congr rfl fun βt hβt ↦ (hβ_hs βt hβt).tsum_eq.symm
        _ = ∑' a : ℕ, ∑ βt ∈ Finset.Nat.antidiagonalTuple k b,
                x ^ a • ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
                  P k (fun j ↦ c (βt j) (αt j)) :=
              (Summable.tsum_finsetSum hβ_sum).symm
        _ = ∑' a : ℕ, x ^ a • ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
                ∑ βt ∈ Finset.Nat.antidiagonalTuple k b, P k (fun j ↦ c (βt j) (αt j)) := by
              refine tsum_congr fun a ↦ ?_
              rw [← Finset.smul_sum, Finset.sum_comm]
    · exact (summable_sum hβ_sum).congr fun a ↦ by rw [← Finset.smul_sum, Finset.sum_comm]
  have hP_k : ∀ k : ℕ, HasSum (fun b : ℕ ↦ t ^ b • ∑' a : ℕ, x ^ a •
      ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
        ∑ βt ∈ Finset.Nat.antidiagonalTuple k b, P k (fun j ↦ c (βt j) (αt j)))
      (P k (fun _ ↦ u (x, t))) := fun k ↦ by
    have hs := hasSum_powerSeries_multilinear (P k) (f := fun _ m ↦ G m x) (fun _ ↦ ht_G_sum)
    rw [hu_eq_G x hx t ht]
    refine hs.congr_fun fun b ↦ ?_
    rw [(hP_inner_pair k b).1]
  have hsum_all : Summable (fun b : ℕ ↦ ∑ k ∈ Finset.range (D + 1),
      t ^ b • ∑' a : ℕ, x ^ a • ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
        ∑ βt ∈ Finset.Nat.antidiagonalTuple k b, P k (fun j ↦ c (βt j) (αt j))) :=
    summable_sum fun k _ ↦ (hP_k k).summable
  have hterm_b : ∀ b : ℕ,
      (∑ k ∈ Finset.range (D + 1), t ^ b • ∑' a : ℕ, x ^ a •
        ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
          ∑ βt ∈ Finset.Nat.antidiagonalTuple k b, P k (fun j ↦ c (βt j) (αt j))) =
        t ^ b • ∑' a : ℕ, x ^ a • ∑ k ∈ Finset.range (D + 1),
          ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
            ∑ βt ∈ Finset.Nat.antidiagonalTuple k b, P k (fun j ↦ c (βt j) (αt j)) := fun b ↦ by
    rw [← Finset.smul_sum, ← Summable.tsum_finsetSum fun k _ ↦ (hP_inner_pair k b).2]
    congr 1
    refine tsum_congr fun a ↦ ?_
    rw [← Finset.smul_sum]
  refine ⟨?_, hsum_all.congr hterm_b⟩
  change (∑ k ∈ Finset.range (D + 1), P k (fun _ ↦ u (x, t))) = _
  calc
    ∑ k ∈ Finset.range (D + 1), P k (fun _ ↦ u (x, t))
        = ∑ k ∈ Finset.range (D + 1), ∑' b : ℕ, t ^ b • ∑' a : ℕ, x ^ a •
            ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
              ∑ βt ∈ Finset.Nat.antidiagonalTuple k b, P k (fun j ↦ c (βt j) (αt j)) :=
          Finset.sum_congr rfl fun k _ ↦ (hP_k k).tsum_eq.symm
    _ = ∑' b : ℕ, ∑ k ∈ Finset.range (D + 1), t ^ b • ∑' a : ℕ, x ^ a •
            ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
              ∑ βt ∈ Finset.Nat.antidiagonalTuple k b, P k (fun j ↦ c (βt j) (αt j)) :=
          (Summable.tsum_finsetSum fun k _ ↦ (hP_k k).summable).symm
    _ = _ := tsum_congr hterm_b

private lemma exists_analyticOnNhd_cauchyKovalevskaya_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (D : ℕ)
    (P : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E)
    {φ : ℂ → E} (hφ : AnalyticAt ℂ φ 0) :
    ∃ (rx rt : ℝ) (u : ℂ × ℂ → E), 0 < rx ∧ 0 < rt ∧
      AnalyticOnNhd ℂ u (Metric.ball 0 rx ×ˢ Metric.ball 0 rt) ∧
      (∀ x ∈ Metric.ball 0 rx, u (x, 0) = φ x) ∧
      (∀ x ∈ Metric.ball 0 rx, ∀ t ∈ Metric.ball 0 rt,
        deriv (fun s ↦ u (x, s)) t =
          A (deriv (fun y ↦ u (y, t)) x) + evalPoly P D (u (x, t))) := by
  obtain ⟨φSeq, K₀, R, hK₀, hR, hφ_bd, hφ_sum⟩ := exists_powerSeries_complex_at_zero hφ
  let m : ℝ := ((max D 2 - 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := max_two_sub_one_cast_pos D
  let K : ℝ := m * max K₀ 1
  have hK_one : 1 ≤ K := by nlinarith [one_le_max_two_sub_one_cast D, le_max_right K₀ 1]
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_one
  have hK_base : m * K₀ ≤ K := mul_le_mul_of_nonneg_left (le_max_left _ _) hm_pos.le
  let α : ℝ := max (2 * R⁻¹) 1
  have hα_pos : 0 < α := zero_lt_one.trans_le (le_max_right _ _)
  let β : ℝ := max 1 (‖A‖ * α + m * ∑ k ∈ Finset.range (D + 1), ‖P k‖ * K ^ k)
  have hβ_pos : 0 < β := zero_lt_one.trans_le (le_max_left _ _)
  let c : ℕ → ℕ → E := ckCoeff A P D φSeq
  have hc_geom : ∀ b a, ‖c b a‖ ≤ K * (2 * α) ^ a * (2 * β) ^ b := fun b a ↦
    norm_ckCoeff_geom_bound hK_pos hα_pos hβ_pos
      (norm_ckCoeff_majorant_le A P D hR hφ_bd hK_one hK_base (le_max_right _ _)
        (le_max_left _ _) (le_max_left _ _) (le_max_right _ _)) b a
  let rx : ℝ := (8 * α)⁻¹
  let rt : ℝ := (8 * β)⁻¹
  have hrx_pos : 0 < rx := inv_pos.mpr (by positivity)
  have hrt_pos : 0 < rt := inv_pos.mpr (by positivity)
  have hrx_2α : rx * (2 * α) = 1 / 4 := by dsimp [rx]; field_simp [hα_pos.ne']; norm_num
  have hrt_2β : rt * (2 * β) = 1 / 4 := by dsimp [rt]; field_simp [hβ_pos.ne']; norm_num
  have hrx_lt_R : rx < R := by
    have h2 : 2 * R⁻¹ ≤ α := le_max_left _ _
    have hlt : R⁻¹ < 8 * α := by linarith [inv_pos.mpr hR]
    simpa only [rx, inv_inv] using (inv_lt_inv₀ (by positivity) (inv_pos.mpr hR)).mpr hlt
  let u : ℂ × ℂ → E := fun p ↦ ∑' q : ℕ × ℕ, (p.1 ^ q.1 * p.2 ^ q.2) • c q.2 q.1
  have hu_sum : ∀ x ∈ Metric.ball (0 : ℂ) rx, ∀ t ∈ Metric.ball (0 : ℂ) rt,
      Summable fun q : ℕ × ℕ ↦ (x ^ q.1 * t ^ q.2) • c q.2 q.1 := fun x hx t ht ↦ by
    have hprod_geom : Summable fun q : ℕ × ℕ ↦ K * (1 / 4 : ℝ) ^ q.1 * (1 / 4 : ℝ) ^ q.2 := by
      simpa only [mul_assoc] using
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_of_nonneg
          (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
          (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left K
    refine Summable.of_norm_bounded hprod_geom fun q ↦ ?_
    have hx_le : ‖x‖ ≤ rx := (mem_ball_zero_iff.mp hx).le
    have ht_le : ‖t‖ ≤ rt := (mem_ball_zero_iff.mp ht).le
    rw [norm_smul, norm_mul, norm_pow, norm_pow]
    calc
      ‖x‖ ^ q.1 * ‖t‖ ^ q.2 * ‖c q.2 q.1‖
          ≤ rx ^ q.1 * rt ^ q.2 * (K * (2 * α) ^ q.1 * (2 * β) ^ q.2) := by
            gcongr; exact hc_geom q.2 q.1
      _ = K * (rx ^ q.1 * (2 * α) ^ q.1) * (rt ^ q.2 * (2 * β) ^ q.2) := by ring
      _ = K * (rx * (2 * α)) ^ q.1 * (rt * (2 * β)) ^ q.2 := by
            rw [← mul_pow, ← mul_pow]
      _ = K * (1 / 4 : ℝ) ^ q.1 * (1 / 4 : ℝ) ^ q.2 := by rw [hrx_2α, hrt_2β]
  have hu_eq_G : ∀ x ∈ Metric.ball (0 : ℂ) rx, ∀ t ∈ Metric.ball (0 : ℂ) rt,
      u (x, t) = ∑' b : ℕ, t ^ b • ∑' a : ℕ, x ^ a • c b a := fun x hx t ht ↦ by
    have hs := hu_sum x hx t ht
    have hcomm : (∑' a : ℕ, ∑' b : ℕ, (x ^ a * t ^ b) • c b a) =
        ∑' b : ℕ, ∑' a : ℕ, (x ^ a * t ^ b) • c b a :=
      (hs.tsum_comm' (fun a ↦ hs.comp_injective (Prod.mk_right_injective a))
        (fun b ↦ hs.comp_injective (Prod.mk_left_injective b))).symm
    change (∑' q : ℕ × ℕ, (x ^ q.1 * t ^ q.2) • c q.2 q.1) = _
    rw [hs.tsum_prod' (fun a ↦ hs.comp_injective (Prod.mk_right_injective a)), hcomm]
    refine tsum_congr fun b ↦ ?_
    rw [← tsum_const_smul'' (t ^ b)]
    exact tsum_congr fun a ↦ by rw [smul_smul, mul_comm]
  have hu_eq_H : ∀ x ∈ Metric.ball (0 : ℂ) rx, ∀ t ∈ Metric.ball (0 : ℂ) rt,
      u (x, t) = ∑' a : ℕ, x ^ a • ∑' b : ℕ, t ^ b • c b a := fun x hx t ht ↦ by
    have hs := hu_sum x hx t ht
    change (∑' q : ℕ × ℕ, (x ^ q.1 * t ^ q.2) • c q.2 q.1) = _
    rw [hs.tsum_prod' (fun a ↦ hs.comp_injective (Prod.mk_right_injective a))]
    refine tsum_congr fun a ↦ ?_
    rw [← tsum_const_smul'' (x ^ a)]
    exact tsum_congr fun b ↦ by rw [smul_smul]
  refine ⟨rx, rt, u, hrx_pos, hrt_pos,
    analyticOnNhd_bivariate_complex_tsum hα_pos hβ_pos
      ((inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith))
      ((inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith)) hc_geom,
    fun x hx ↦ ?_, fun x hx t ht ↦ ?_⟩
  · rw [hu_eq_G x hx 0 (mem_ball_self hrt_pos),
      tsum_eq_single 0 (fun b hb ↦ by simp [zero_pow hb]), pow_zero, one_smul]
    have h0 : (fun a ↦ x ^ a • c 0 a) = fun a ↦ x ^ a • φSeq a :=
      funext fun a ↦ by dsimp [c]; rw [ckCoeff_zero]
    rw [h0]
    exact (hφ_sum x ((mem_ball_zero_iff.mp hx).trans hrx_lt_R)).tsum_eq
  · have hG_bd : ∀ b, ‖∑' a : ℕ, x ^ a • c b a‖ ≤ (2 * K) * (2 * β) ^ b := fun b ↦ by
      have h := norm_tsum_powerSeries_le_complex (C := K * (2 * β) ^ b) (A := 2 * α)
        (hf := fun a ↦ (hc_geom b a).trans_eq (by ring)) (mem_ball_zero_iff.mp hx).le hrx_2α
      linarith
    have hdt : deriv (fun s ↦ u (x, s)) t =
        ∑' b : ℕ, t ^ b • (((b + 1 : ℕ) : ℂ) • ∑' a : ℕ, x ^ a • c (b + 1) a) :=
      deriv_eq_powerSeries_complex_ball (by positivity) hrt_pos hG_bd
        (by linarith [hrt_2β]) ht (fun s hs ↦ hu_eq_G x hx s hs)
    obtain ⟨hA_eq, hA_sum⟩ := pde_powerSeries_A_eq A hK_pos hα_pos hβ_pos hrx_pos hrt_pos
      hrx_2α hrt_2β hc_geom hx ht hu_eq_H
    obtain ⟨hP_eq, hP_sum⟩ := pde_powerSeries_evalPoly_eq D P hα_pos hβ_pos hrx_2α hrt_2β
      hc_geom hx ht hu_eq_G
    rw [hdt, hA_eq, hP_eq, ← hA_sum.tsum_add hP_sum]
    refine tsum_congr fun b ↦ ?_
    rw [← smul_add]
    congr 1
    have hs_a1 : Summable fun a : ℕ ↦ x ^ a • (((a + 1 : ℕ) : ℂ) • A (c b (a + 1))) := by
      have hbd : ∀ a : ℕ, ‖((a + 1 : ℕ) : ℂ) • A (c b (a + 1))‖ ≤
          (2 * ‖A‖ * K * α * (2 * β) ^ b) * (4 * α) ^ a := fun a ↦ by
        rw [norm_smul, Complex.norm_natCast]
        have ha_le : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by
          exact_mod_cast Nat.succ_le_of_lt a.lt_two_pow_self
        calc
          ((a + 1 : ℕ) : ℝ) * ‖A (c b (a + 1))‖
              ≤ (2 : ℝ) ^ a * (‖A‖ * (K * (2 * α) ^ (a + 1) * (2 * β) ^ b)) := by
                gcongr
                exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hc_geom b (a + 1))
                  (norm_nonneg _))
          _ = (2 * ‖A‖ * K * α * (2 * β) ^ b) * ((2 : ℝ) ^ a * (2 * α) ^ a) := by
                rw [pow_succ]; ring
          _ = (2 * ‖A‖ * K * α * (2 * β) ^ b) * (4 * α) ^ a := by
                rw [← mul_pow, show (4 : ℝ) = 2 * 2 by norm_num]; ring
      exact (summable_powerSeries_norm_complex (by positivity) hbd
        (by linarith [hrx_2α]) (mem_ball_zero_iff.mp hx)).of_norm
    have hG_sum : ∀ b', Summable fun a : ℕ ↦ ‖x ^ a • c b' a‖ := fun b' ↦
      summable_powerSeries_norm_complex (by positivity)
        (C := K * (2 * β) ^ b') (A := 2 * α) (fun a ↦ (hc_geom b' a).trans_eq (by ring))
        (by linarith [hrx_2α]) (mem_ball_zero_iff.mp hx)
    have hs_a2 : Summable fun a : ℕ ↦ x ^ a • ∑ k ∈ Finset.range (D + 1),
        ∑ αt ∈ Finset.Nat.antidiagonalTuple k a, ∑ βt ∈ Finset.Nat.antidiagonalTuple k b,
          P k (fun j ↦ c (βt j) (αt j)) := by
      have hk : ∀ k ∈ Finset.range (D + 1),
          Summable fun a : ℕ ↦ x ^ a • ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
            ∑ βt ∈ Finset.Nat.antidiagonalTuple k b, P k (fun j ↦ c (βt j) (αt j)) := by
        intro k _
        have hb : ∀ βt ∈ Finset.Nat.antidiagonalTuple k b,
            Summable fun a : ℕ ↦ x ^ a • ∑ αt ∈ Finset.Nat.antidiagonalTuple k a,
              P k (fun j ↦ c (βt j) (αt j)) := fun βt _ ↦
          (hasSum_powerSeries_multilinear (P k) (fun j ↦ hG_sum (βt j))).summable
        exact (summable_sum hb).congr fun a ↦ by rw [← Finset.smul_sum, Finset.sum_comm]
      exact (summable_sum hk).congr fun a ↦ by rw [← Finset.smul_sum]
    rw [← hs_a1.tsum_add hs_a2, ← tsum_const_smul'' ((b + 1 : ℕ) : ℂ)]
    refine tsum_congr fun a ↦ ?_
    have hrec : ((b + 1 : ℕ) : ℂ) • c (b + 1) a =
        ((a + 1 : ℕ) : ℂ) • A (c b (a + 1)) + ∑ k ∈ Finset.range (D + 1),
          ∑ αt ∈ Finset.Nat.antidiagonalTuple k a, ∑ βt ∈ Finset.Nat.antidiagonalTuple k b,
            P k (fun j ↦ c (βt j) (αt j)) := by
      dsimp [c]
      rw [ckCoeff_succ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)),
        one_smul]
    rw [smul_comm, ← smul_add, hrec]

/-- **Holomorphic Semilinear Cauchy–Kovalevskaya Existence Theorem.**
For any complex Banach space `E`, bounded linear operator `A : E →L[ℂ] E`, polynomial nonlinearity
`evalPoly P D`, and initial datum `φ : ℂ → E` analytic at `x₀ : ℂ`, there exist radii `rx, rt > 0`
and a complex-analytic function `u : ℂ × ℂ → E` on `Metric.ball x₀ rx ×ˢ Metric.ball t₀ rt`
satisfying `u (x, t₀) = φ x` on `Metric.ball x₀ rx` and solving
`∂_t u(x, t) = A (∂_x u(x, t)) + evalPoly P D (u(x, t))` throughout
`Metric.ball x₀ rx ×ˢ Metric.ball t₀ rt`. -/
theorem exists_analyticOnNhd_cauchyKovalevskaya
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (D : ℕ)
    (P : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) E)
    {x₀ t₀ : ℂ} {φ : ℂ → E} (hφ : AnalyticAt ℂ φ x₀) :
    ∃ (rx rt : ℝ) (u : ℂ × ℂ → E), 0 < rx ∧ 0 < rt ∧
      AnalyticOnNhd ℂ u (Metric.ball x₀ rx ×ˢ Metric.ball t₀ rt) ∧
      (∀ x ∈ Metric.ball x₀ rx, u (x, t₀) = φ x) ∧
      (∀ x ∈ Metric.ball x₀ rx, ∀ t ∈ Metric.ball t₀ rt,
        deriv (fun s ↦ u (x, s)) t =
          A (deriv (fun y ↦ u (y, t)) x) + evalPoly P D (u (x, t))) := by
  have hφ₀ : AnalyticAt ℂ (fun y ↦ φ (x₀ + y)) 0 :=
    hφ.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero x₀)
  obtain ⟨rx, rt, u₀, hrx, hrt, hu₀, hinit₀, hpde₀⟩ :=
    exists_analyticOnNhd_cauchyKovalevskaya_zero A D P hφ₀
  let u : ℂ × ℂ → E := fun p ↦ u₀ (p.1 - x₀, p.2 - t₀)
  refine ⟨rx, rt, u, hrx, hrt, fun p hp ↦ ?_, fun x hx ↦ ?_, fun x hx t ht ↦ ?_⟩
  · have hmem : (p.1 - x₀, p.2 - t₀) ∈ Metric.ball (0 : ℂ) rx ×ˢ Metric.ball (0 : ℂ) rt := by
      simp only [mem_prod, mem_ball_zero_iff, ← dist_eq_norm]
      exact ⟨mem_ball.mp hp.1, mem_ball.mp hp.2⟩
    exact (hu₀ _ hmem).comp₂ (analyticAt_fst.sub analyticAt_const)
      (analyticAt_snd.sub analyticAt_const)
  · have hx' : x - x₀ ∈ Metric.ball (0 : ℂ) rx := by
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      exact mem_ball.mp hx
    simpa only [u, sub_self, add_sub_cancel] using hinit₀ (x - x₀) hx'
  · have hx' : x - x₀ ∈ Metric.ball (0 : ℂ) rx := by
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      exact mem_ball.mp hx
    have ht' : t - t₀ ∈ Metric.ball (0 : ℂ) rt := by
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      exact mem_ball.mp ht
    have hdt : deriv (fun s ↦ u (x, s)) t = deriv (fun τ ↦ u₀ (x - x₀, τ)) (t - t₀) := by
      simpa only [u] using deriv_comp_sub_const (fun τ ↦ u₀ (x - x₀, τ)) t₀ t
    have hdx : deriv (fun y ↦ u (y, t)) x = deriv (fun z ↦ u₀ (z, t - t₀)) (x - x₀) := by
      simpa only [u] using deriv_comp_sub_const (fun z ↦ u₀ (z, t - t₀)) x₀ x
    rw [hdt, hdx]
    exact hpde₀ (x - x₀) hx' (t - t₀) ht'

end ExistenceProof

end Complex
