/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.JacobiOperator.Unbounded
public import PaperLib.Analysis.UnboundedOperator.WeylSpectrum

import PaperLib.Analysis.UnboundedOperator.SimpleSpectrum

/-!
# The Hilbert $L$-Operator and the Negative-Parameter Point Spectrum Conjecture

This module defines the unbounded half-line Hilbert Jacobi operator $J_\nu$ and its inverse, the
Hilbert $L$-operator $L_\nu = J_\nu^{-1}$ on $\ell^2(\mathbb{N}; \mathbb{C})$, for real parameters
$\nu \in \mathbb{R} \setminus (-\mathbb{N})$, proves self-adjointness of both $J_\nu$ and $L_\nu$
(together with $0 \notin \sigma_{\mathrm{p}}(J_\nu)$) under standard Lean axioms, and states the
open negative-parameter point spectrum conjecture for $L_\nu$.

## Main definitions

* `PaperLib.Analysis.Spectral.JacobiOperator.hilbertJacobiOffDiag`,
  `PaperLib.Analysis.Spectral.JacobiOperator.hilbertJacobiDiag`: the half-line Jacobi weights
  $a_n(\nu) = -(n + \nu)(n + \nu + 1)$ and $b_0(\nu) = \nu(\nu + 1)$,
  $b_{n+1}(\nu) = 2(n + 1 + \nu)^2$.
* `PaperLib.Analysis.Spectral.JacobiOperator.hilbertJacobiOp`: the maximal half-line Jacobi
  operator $J_\nu$ on $\ell^2(\mathbb{N}; \mathbb{C})$.
* `PaperLib.Analysis.Spectral.JacobiOperator.hilbertLOp`: the Hilbert $L$-operator
  $L_\nu := J_\nu^{-1}$ on $\ell^2(\mathbb{N}; \mathbb{C})$.
* `PaperLib.Analysis.Spectral.JacobiOperator.HilbertLNegativeNuPointSpectrumConjecture`: the
  open conjecture describing $\sigma_{\mathrm{p}}(L_\nu)$ for admissible $\nu < 0$.

## Main results

* `PaperLib.Analysis.Spectral.JacobiOperator.hilbertJacobiOffDiag_ne_zero`,
  `PaperLib.Analysis.Spectral.JacobiOperator.hilbertJacobiDiag_succ_eq`: nonvanishing of the
  off-diagonal weights for $\nu \notin -\mathbb{N}$ and simplified diagonal formula.
* `PaperLib.Analysis.Spectral.JacobiOperator.halfLineFormalDiff_hilbert_const_one`,
  `PaperLib.Analysis.Spectral.JacobiOperator.eq_const_of_halfLineFormalDiff_hilbert_eq_zero`:
  exactness of the constant sequence $1$ as a formal null solution and constancy of all formal
  null solutions when $\nu \notin -\mathbb{N}$.
* `PaperLib.Analysis.Spectral.JacobiOperator.isSelfAdjoint_hilbertJacobiOp`,
  `PaperLib.Analysis.Spectral.JacobiOperator.zero_notMem_pointSpectrum_hilbertJacobiOp`,
  `PaperLib.Analysis.Spectral.JacobiOperator.isSelfAdjoint_hilbertLOp`: self-adjointness of
  $J_\nu$, injectivity ($0 \notin \sigma_{\mathrm{p}}(J_\nu)$), and self-adjointness of $L_\nu$
  for every $\nu \notin -\mathbb{N}$.

All results are proved under standard Lean axioms.

## References

* L. Bouthat and J. Mashreghi, *The norm of an infinite $L$-matrix*, Oper. Matrices 15 (2021),
  no. 1, 47–58.
* M.-D. Choi, *Tricks or treats with the Hilbert matrix*, Amer. Math. Monthly 90 (1983), no. 5,
  301–312.
* G. Teschl, *Jacobi Operators and Completely Integrable Nonlinear Lattices*, Math. Surveys
  Monogr. 72, AMS (2000).
* F. Štampach, *The Hilbert $L$-matrix*, `arXiv:2107.10694v5` (2021), Conjecture 1.
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace LinearPMap

namespace PaperLib.Analysis.Spectral.JacobiOperator

/-! ### Hilbert Jacobi Weights and Operators -/

/-- Off-diagonal Jacobi weight $a_n(\nu) = -(n + \nu)(n + \nu + 1)$ realizing the inverse
$J_\nu = L_\nu^{-1}$ of the Hilbert $L$-operator via `JacobiOperator.maximalHalfLineJacobi`. -/
def hilbertJacobiOffDiag (ν : ℝ) (n : ℕ) : ℝ :=
  -(((n : ℝ) + ν) * ((n : ℝ) + ν + 1))

/-- Pointwise formula for `hilbertJacobiOffDiag`. -/
theorem hilbertJacobiOffDiag_apply (ν : ℝ) (n : ℕ) :
    hilbertJacobiOffDiag ν n = -(((n : ℝ) + ν) * ((n : ℝ) + ν + 1)) := by rfl

/-- Nonvanishing of `hilbertJacobiOffDiag ν n` whenever $\nu \notin -\mathbb{N}$. -/
theorem hilbertJacobiOffDiag_ne_zero {ν : ℝ} (hν : ∀ n : ℕ, ν + (n : ℝ) ≠ 0) (n : ℕ) :
    hilbertJacobiOffDiag ν n ≠ 0 := by
  rw [hilbertJacobiOffDiag_apply, neg_ne_zero]
  refine mul_ne_zero ?_ ?_
  · rw [add_comm]
    exact hν n
  · have h := hν (n + 1)
    push_cast at h
    intro h0
    apply h
    rw [← add_assoc, add_comm ν (n : ℝ)]
    exact h0

/-- Diagonal Jacobi weight $b_n(\nu)$ realizing $J_\nu = L_\nu^{-1}$ via
`JacobiOperator.maximalHalfLineJacobi`, given by $b_0(\nu) = \nu(\nu + 1)$ and
$b_{n+1}(\nu) = (n + \nu)(n + \nu + 1) + (n + \nu + 1)(n + \nu + 2)$. -/
def hilbertJacobiDiag (ν : ℝ) : ℕ → ℝ
  | 0 => ν * (ν + 1)
  | n + 1 => ((n : ℝ) + ν) * ((n : ℝ) + ν + 1) + ((n : ℝ) + ν + 1) * ((n : ℝ) + ν + 2)

/-- Value of `hilbertJacobiDiag` at index `0`. -/
@[simp, grind =]
lemma hilbertJacobiDiag_zero (ν : ℝ) :
    hilbertJacobiDiag ν 0 = ν * (ν + 1) := by rfl

/-- Recurrence formula for `hilbertJacobiDiag` at index `n + 1`. -/
@[simp, grind =]
lemma hilbertJacobiDiag_succ (ν : ℝ) (n : ℕ) :
    hilbertJacobiDiag ν (n + 1) =
      ((n : ℝ) + ν) * ((n : ℝ) + ν + 1) + ((n : ℝ) + ν + 1) * ((n : ℝ) + ν + 2) := by rfl

/-- Simplified closed form $b_{n+1}(\nu) = 2(n + 1 + \nu)^2$ for `hilbertJacobiDiag`. -/
theorem hilbertJacobiDiag_succ_eq (ν : ℝ) (n : ℕ) :
    hilbertJacobiDiag ν (n + 1) = 2 * ((n : ℝ) + 1 + ν) ^ 2 := by
  rw [hilbertJacobiDiag_succ]
  ring

/-- The unbounded Hilbert Jacobi operator $J_\nu$ on $\ell^2(\mathbb{N}; \mathbb{C})$, defined as
the maximal half-line Jacobi operator with off-diagonal weights `hilbertJacobiOffDiag ν` and
diagonal weights `hilbertJacobiDiag ν`. -/
def hilbertJacobiOp (ν : ℝ) : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  JacobiOperator.maximalHalfLineJacobi (hilbertJacobiOffDiag ν) (hilbertJacobiDiag ν)

/-- Identification of `hilbertJacobiOp ν` with `JacobiOperator.maximalHalfLineJacobi`. -/
theorem hilbertJacobiOp_eq_maximalHalfLineJacobi (ν : ℝ) :
    hilbertJacobiOp ν =
      JacobiOperator.maximalHalfLineJacobi (hilbertJacobiOffDiag ν) (hilbertJacobiDiag ν) := by
  rfl

/-- Domain characterization for `hilbertJacobiOp ν`. -/
theorem mem_hilbertJacobiOp_domain_iff (ν : ℝ) (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    f ∈ (hilbertJacobiOp ν).domain ↔
      Memℓp (JacobiOperator.halfLineFormalDiff
        (hilbertJacobiOffDiag ν) (hilbertJacobiDiag ν) (f : ℕ → ℂ)) 2 :=
  JacobiOperator.mem_maximalHalfLineJacobi_domain_iff
    (hilbertJacobiOffDiag ν) (hilbertJacobiDiag ν) f

/-- Coordinatewise action of `hilbertJacobiOp ν`. -/
theorem hilbertJacobiOp_apply (ν : ℝ) (f : (hilbertJacobiOp ν).domain) (n : ℕ) :
    hilbertJacobiOp ν f n =
      JacobiOperator.halfLineFormalDiff
        (hilbertJacobiOffDiag ν) (hilbertJacobiDiag ν) (f : ℕ → ℂ) n :=
  JacobiOperator.maximalHalfLineJacobi_apply
    (hilbertJacobiOffDiag ν) (hilbertJacobiDiag ν) f n

/-- The Hilbert $L$-operator $L_\nu := J_\nu^{-1}$ on $\ell^2(\mathbb{N}; \mathbb{C})$, defined
as the operator inverse of `hilbertJacobiOp ν`. -/
def hilbertLOp (ν : ℝ) : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (hilbertJacobiOp ν).inverse

/-- Identification of `hilbertLOp ν` with `(hilbertJacobiOp ν).inverse`. -/
theorem hilbertLOp_eq_inverse (ν : ℝ) :
    hilbertLOp ν = (hilbertJacobiOp ν).inverse := by
  rfl

/-! ### Formal Null Solutions, Self-Adjointness, and Invertibility -/

/-- The constant sequence $1$ is a formal null solution of the Hilbert Jacobi difference
expression for every parameter $\nu \in \mathbb{R}$. -/
theorem halfLineFormalDiff_hilbert_const_one (ν : ℝ) :
    JacobiOperator.halfLineFormalDiff (hilbertJacobiOffDiag ν) (hilbertJacobiDiag ν)
      (fun _ ↦ 1) = 0 := by
  ext n
  cases n with
  | zero =>
    rw [JacobiOperator.halfLineFormalDiff_zero, hilbertJacobiOffDiag_apply,
      hilbertJacobiDiag_zero]
    push_cast
    change _ = (0 : ℂ)
    ring
  | succ k =>
    rw [JacobiOperator.halfLineFormalDiff_succ, hilbertJacobiOffDiag_apply,
      hilbertJacobiOffDiag_apply, hilbertJacobiDiag_succ]
    push_cast
    change _ = (0 : ℂ)
    ring

private def signSeq (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => if 0 < a n then signSeq a n else -signSeq a n

private lemma signSeq_sq (a : ℕ → ℝ) (n : ℕ) : (signSeq a n) ^ 2 = 1 := by
  induction n with
  | zero =>
    change (1 : ℝ) ^ 2 = 1
    ring
  | succ n ih =>
    change (if 0 < a n then signSeq a n else -signSeq a n) ^ 2 = 1
    split_ifs
    · exact ih
    · rw [neg_sq]
      exact ih

private lemma norm_signSeq (a : ℕ → ℝ) (n : ℕ) : ‖(signSeq a n : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  nlinarith [abs_nonneg (signSeq a n), sq_abs (signSeq a n), signSeq_sq a n]

private lemma signSeq_mul_self (a : ℕ → ℝ) (n : ℕ) :
    (signSeq a n : ℂ) * (signSeq a n : ℂ) = 1 := by
  have h : signSeq a n * signSeq a n = 1 := by
    rw [← sq]
    exact signSeq_sq a n
  exact_mod_cast h

private def posOffDiag (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  signSeq a n * a n * signSeq a (n + 1)

private lemma posOffDiag_pos {a : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) (n : ℕ) :
    0 < posOffDiag a n := by
  have hsq := signSeq_sq a n
  change 0 < signSeq a n * a n * (if 0 < a n then signSeq a n else -signSeq a n)
  split_ifs with hpos
  · rw [mul_right_comm, ← sq, hsq, one_mul]
    exact hpos
  · have hneg : a n < 0 := lt_of_le_of_ne (not_lt.mp hpos) (ha n)
    rw [mul_neg, mul_right_comm, ← sq, hsq, one_mul, neg_pos]
    exact hneg

private lemma memℓp_signSeq_mul (a : ℕ → ℝ) (g : ℕ → ℂ) :
    Memℓp (fun n ↦ (signSeq a n : ℂ) * g n) 2 ↔ Memℓp g 2 := by
  simp only [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  exact summable_congr fun n ↦ by rw [norm_mul, norm_signSeq, one_mul]

private def diagSignUnitary (a : ℕ → ℝ) :
    lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun x :=
    ⟨fun n ↦ (signSeq a n : ℂ) * x n, (memℓp_signSeq_mul a (x : ℕ → ℂ)).mpr (lp.memℓp x)⟩
  invFun x :=
    ⟨fun n ↦ (signSeq a n : ℂ) * x n, (memℓp_signSeq_mul a (x : ℕ → ℂ)).mpr (lp.memℓp x)⟩
  map_add' _ _ := by ext n; exact mul_add _ _ _
  map_smul' _ _ := by ext n; exact mul_left_comm _ _ _
  left_inv x := by
    ext n
    change (signSeq a n : ℂ) * ((signSeq a n : ℂ) * x n) = x n
    rw [← mul_assoc, signSeq_mul_self, one_mul]
  right_inv x := by
    ext n
    change (signSeq a n : ℂ) * ((signSeq a n : ℂ) * x n) = x n
    rw [← mul_assoc, signSeq_mul_self, one_mul]
  norm_map' x := by
    simp only [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    congr 1
    exact tsum_congr fun n ↦ by
      change ‖(signSeq a n : ℂ) * x n‖ ^ _ = _
      rw [norm_mul, norm_signSeq, one_mul]

private lemma halfLineFormalDiff_posOffDiag (a b : ℕ → ℝ) (f : ℕ → ℂ) (n : ℕ) :
    JacobiOperator.halfLineFormalDiff (posOffDiag a) b
        (fun k ↦ (signSeq a k : ℂ) * f k) n =
      (signSeq a n : ℂ) * JacobiOperator.halfLineFormalDiff a b f n := by
  cases n with
  | zero =>
    simp only [JacobiOperator.halfLineFormalDiff_zero, posOffDiag, Complex.ofReal_mul]
    linear_combination (signSeq a 0 : ℂ) * (a 0 : ℂ) * f 1 * signSeq_mul_self a 1
  | succ k =>
    simp only [JacobiOperator.halfLineFormalDiff_succ, posOffDiag, Complex.ofReal_mul]
    linear_combination
      (signSeq a (k + 1) : ℂ) * (a (k + 1) : ℂ) * f (k + 2) * signSeq_mul_self a (k + 2) +
        (signSeq a (k + 1) : ℂ) * (a k : ℂ) * f k * signSeq_mul_self a k

private lemma maximalHalfLineJacobi_eq_unitaryConj_pos (a b : ℕ → ℝ) :
    JacobiOperator.maximalHalfLineJacobi a b =
      LinearPMap.unitaryConj (diagSignUnitary a)
        (JacobiOperator.maximalHalfLineJacobi (posOffDiag a) b) := by
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · ext f
    rw [LinearPMap.mem_unitaryConj_domain_iff,
      JacobiOperator.mem_maximalHalfLineJacobi_domain_iff,
      JacobiOperator.mem_maximalHalfLineJacobi_domain_iff]
    have hcoe : (((diagSignUnitary a).symm f : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) =
        fun k ↦ (signSeq a k : ℂ) * (f : ℕ → ℂ) k := rfl
    have hfun : JacobiOperator.halfLineFormalDiff (posOffDiag a) b
          (fun k ↦ (signSeq a k : ℂ) * (f : ℕ → ℂ) k) =
        fun n ↦ (signSeq a n : ℂ) *
          JacobiOperator.halfLineFormalDiff a b (f : ℕ → ℂ) n := by
      ext n
      exact halfLineFormalDiff_posOffDiag a b (f : ℕ → ℂ) n
    rw [hcoe, hfun, memℓp_signSeq_mul]
  · ext n
    rw [LinearPMap.unitaryConj_apply]
    change JacobiOperator.maximalHalfLineJacobi a b ⟨x, hx₁⟩ n =
      (signSeq a n : ℂ) * JacobiOperator.maximalHalfLineJacobi (posOffDiag a) b _ n
    rw [JacobiOperator.maximalHalfLineJacobi_apply,
      JacobiOperator.maximalHalfLineJacobi_apply]
    have hcoe : (((diagSignUnitary a).symm x : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) =
        fun k ↦ (signSeq a k : ℂ) * (x : ℕ → ℂ) k := rfl
    rw [hcoe, halfLineFormalDiff_posOffDiag, ← mul_assoc, signSeq_mul_self, one_mul]

private lemma isSelfAdjoint_maximalHalfLineJacobi_of_ne_zero {a b : ℕ → ℝ}
    (ha : ∀ n, a n ≠ 0)
    (hv : ∀ n, JacobiOperator.halfLineFormalDiff a b (fun _ ↦ (1 : ℂ)) n = 0) :
    IsSelfAdjoint (JacobiOperator.maximalHalfLineJacobi a b) := by
  rw [maximalHalfLineJacobi_eq_unitaryConj_pos]
  refine LinearPMap.isSelfAdjoint_unitaryConj
    (JacobiOperator.isSelfAdjoint_maximalHalfLineJacobi_of_not_summable_sq
      (posOffDiag_pos ha) (lam := 0) (v := signSeq a) ?_ ?_)
  · intro n
    have h1 : (fun k ↦ (signSeq a k : ℂ)) = fun k ↦ (signSeq a k : ℂ) * (1 : ℂ) := by
      ext k
      exact (mul_one _).symm
    rw [h1, halfLineFormalDiff_posOffDiag, hv n, mul_zero, Complex.ofReal_zero, zero_mul]
  · intro hsum
    have hcof := hsum.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at hcof
    have h1 : (fun n : ℕ ↦ (signSeq a n) ^ 2) = fun _ : ℕ ↦ (1 : ℝ) := by
      ext n
      exact signSeq_sq a n
    rw [h1] at hcof
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hcof)

/-- The unbounded Hilbert Jacobi operator $J_\nu$ is self-adjoint on
$\ell^2(\mathbb{N}; \mathbb{C})$ for every $\nu \in \mathbb{R} \setminus (-\mathbb{N})$. -/
theorem isSelfAdjoint_hilbertJacobiOp {ν : ℝ} (hν : ∀ n : ℕ, ν + (n : ℝ) ≠ 0) :
    IsSelfAdjoint (hilbertJacobiOp ν) := by
  rw [hilbertJacobiOp_eq_maximalHalfLineJacobi]
  exact isSelfAdjoint_maximalHalfLineJacobi_of_ne_zero (hilbertJacobiOffDiag_ne_zero hν)
    (fun n ↦ congrFun (halfLineFormalDiff_hilbert_const_one ν) n)

/-- Every formal null solution of the Hilbert Jacobi difference expression is constant when
$\nu \in \mathbb{R} \setminus (-\mathbb{N})$. -/
theorem eq_const_of_halfLineFormalDiff_hilbert_eq_zero {ν : ℝ}
    (hν : ∀ n : ℕ, ν + (n : ℝ) ≠ 0) {x : ℕ → ℂ}
    (hx : JacobiOperator.halfLineFormalDiff
      (hilbertJacobiOffDiag ν) (hilbertJacobiDiag ν) x = 0)
    (n : ℕ) : x n = x 0 := by
  let u : ℕ → ℂ := x + (-x 0) • (fun _ : ℕ ↦ (1 : ℂ))
  have hx' : ∀ k, JacobiOperator.halfLineFormalDiff
      (hilbertJacobiOffDiag ν) (hilbertJacobiDiag ν) x k = 0 :=
    fun k ↦ congrFun hx k
  have h1' : ∀ k, JacobiOperator.halfLineFormalDiff
      (hilbertJacobiOffDiag ν) (hilbertJacobiDiag ν) (fun _ : ℕ ↦ (1 : ℂ)) k = 0 :=
    fun k ↦ congrFun (halfLineFormalDiff_hilbert_const_one ν) k
  have hu : ∀ k, JacobiOperator.halfLineFormalDiff
      (hilbertJacobiOffDiag ν) (hilbertJacobiDiag ν) u k = 0 * u k := by
    intro k
    rw [JacobiOperator.halfLineFormalDiff_add, JacobiOperator.halfLineFormalDiff_smul,
      hx' k, h1' k, mul_zero, add_zero, zero_mul]
  have h0 : u 0 = 0 := by
    simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, add_neg_cancel]
  have hn := JacobiOperator.eq_zero_of_halfLineFormalDiff_eq_smul_of_zero
    (hilbertJacobiOffDiag_ne_zero hν) hu h0 n
  simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, add_neg_eq_zero] at hn
  exact hn

/-- Zero is not an eigenvalue of `hilbertJacobiOp ν` for any
$\nu \in \mathbb{R} \setminus (-\mathbb{N})$. -/
theorem zero_notMem_pointSpectrum_hilbertJacobiOp {ν : ℝ}
    (hν : ∀ n : ℕ, ν + (n : ℝ) ≠ 0) :
    (0 : ℂ) ∉ (hilbertJacobiOp ν).pointSpectrum := by
  rw [LinearPMap.mem_pointSpectrum_iff]
  rintro ⟨x, hx_ne, hTx⟩
  have hdiff : JacobiOperator.halfLineFormalDiff
      (hilbertJacobiOffDiag ν) (hilbertJacobiDiag ν) (x : ℕ → ℂ) = 0 := by
    ext n
    rw [← hilbertJacobiOp_apply ν x n]
    have hn := congrArg (fun y : lp (fun _ : ℕ ↦ ℂ) 2 ↦ y n) hTx
    rw [zero_smul, lp.coeFn_zero, Pi.zero_apply] at hn
    exact hn
  have hconst : ∀ n : ℕ,
      ((x : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) n =
        ((x : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) 0 :=
    fun n ↦ eq_const_of_halfLineFormalDiff_hilbert_eq_zero hν hdiff n
  have hx0 : ((x : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) 0 = 0 := by
    have hsum : Summable (fun n : ℕ ↦
        ‖((x : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) n‖ ^ (2 : ℝ≥0∞).toReal) :=
      (lp.memℓp (x : lp (fun _ : ℕ ↦ ℂ) 2)).summable
        (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hcof := hsum.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at hcof
    have hconst_fun :
        (fun n : ℕ ↦ ‖((x : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) n‖ ^ (2 : ℝ≥0∞).toReal) =
          fun _ : ℕ ↦ ‖((x : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) 0‖ ^ (2 : ℝ) := by
      ext n
      rw [hconst n, ENNReal.toReal_ofNat]
    rw [hconst_fun] at hcof
    have hpow : ‖((x : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) 0‖ ^ (2 : ℝ) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hcof
    rw [Real.rpow_two] at hpow
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hpow)
  apply hx_ne
  ext n
  rw [hconst n, hx0, lp.coeFn_zero, Pi.zero_apply]

/-- The Hilbert $L$-operator $L_\nu = J_\nu^{-1}$ is self-adjoint on
$\ell^2(\mathbb{N}; \mathbb{C})$ for every $\nu \in \mathbb{R} \setminus (-\mathbb{N})$. -/
theorem isSelfAdjoint_hilbertLOp {ν : ℝ} (hν : ∀ n : ℕ, ν + (n : ℝ) ≠ 0) :
    IsSelfAdjoint (hilbertLOp ν) := by
  rw [hilbertLOp_eq_inverse]
  exact LinearPMap.isSelfAdjoint_inverse (isSelfAdjoint_hilbertJacobiOp hν)
    (zero_notMem_pointSpectrum_hilbertJacobiOp hν)

/-! ### Negative-Parameter Point Spectrum Conjecture -/

/-- **Negative-parameter point spectrum conjecture for the Hilbert $L$-operator**
(Štampach, `arXiv:2107.10694v5`, Conjecture 1): for every admissible $\nu < 0$
($\nu \notin -\mathbb{N}$), the point spectrum $\sigma_{\mathrm{p}}(L_\nu)$ contains
exactly one negative eigenvalue $\lambda_-(\nu) < 0$ and either no eigenvalue or exactly one
eigenvalue $\lambda_+(\nu) > 4$, separated by thresholds $-2 < \nu_3 < \nu_2 < -1 < \nu_1 < 0$
where the single-eigenvalue regime occurs on $(\nu_3, \nu_2) \cup (\nu_1, 0)$. -/
@[expose] def HilbertLNegativeNuPointSpectrumConjecture : Prop :=
  ∃ ν₃ ν₂ ν₁ : ℝ, -2 < ν₃ ∧ ν₃ < ν₂ ∧ ν₂ < -1 ∧ -1 < ν₁ ∧ ν₁ < 0 ∧
    ∀ ν : ℝ, ν < 0 → (∀ n : ℕ, ν + (n : ℝ) ≠ 0) →
      (ν ∈ Set.Ioo ν₃ ν₂ ∪ Set.Ioo ν₁ 0 →
        ∃ lamNeg : ℝ, lamNeg < 0 ∧ (hilbertLOp ν).realPointSpectrum = {lamNeg}) ∧
      (ν ∉ Set.Ioo ν₃ ν₂ ∪ Set.Ioo ν₁ 0 →
        ∃ lamNeg lamPos : ℝ, lamNeg < 0 ∧ 4 < lamPos ∧
          (hilbertLOp ν).realPointSpectrum = {lamNeg, lamPos})

/-- Equivalence form of `HilbertLNegativeNuPointSpectrumConjecture`. -/
theorem hilbertLNegativeNuPointSpectrumConjecture_iff :
    HilbertLNegativeNuPointSpectrumConjecture ↔
      ∃ ν₃ ν₂ ν₁ : ℝ, -2 < ν₃ ∧ ν₃ < ν₂ ∧ ν₂ < -1 ∧ -1 < ν₁ ∧ ν₁ < 0 ∧
        ∀ ν : ℝ, ν < 0 → (∀ n : ℕ, ν + (n : ℝ) ≠ 0) →
          (ν ∈ Set.Ioo ν₃ ν₂ ∪ Set.Ioo ν₁ 0 →
            ∃ lamNeg : ℝ, lamNeg < 0 ∧ (hilbertLOp ν).realPointSpectrum = {lamNeg}) ∧
          (ν ∉ Set.Ioo ν₃ ν₂ ∪ Set.Ioo ν₁ 0 →
            ∃ lamNeg lamPos : ℝ, lamNeg < 0 ∧ 4 < lamPos ∧
              (hilbertLOp ν).realPointSpectrum = {lamNeg, lamPos}) :=
  Iff.rfl

/-! ### Non-Vacuity Examples -/

example : hilbertJacobiOffDiag 1 0 = -2 := by
  rw [hilbertJacobiOffDiag_apply]
  norm_num

example : hilbertJacobiDiag 1 0 = 2 ∧ hilbertJacobiDiag 1 1 = 8 := by
  constructor
  · rw [hilbertJacobiDiag_zero]
    norm_num
  · rw [hilbertJacobiDiag_succ_eq]
    norm_num

example :
    IsSelfAdjoint (hilbertJacobiOp 1) ∧
      IsSelfAdjoint (hilbertLOp 1) ∧
      (0 : ℂ) ∉ (hilbertJacobiOp 1).pointSpectrum := by
  have hν : ∀ n : ℕ, (1 : ℝ) + (n : ℝ) ≠ 0 := fun n ↦ by positivity
  exact ⟨isSelfAdjoint_hilbertJacobiOp hν, isSelfAdjoint_hilbertLOp hν,
    zero_notMem_pointSpectrum_hilbertJacobiOp hν⟩

example :
    IsSelfAdjoint (hilbertJacobiOp (-(1 / 2))) ∧
      IsSelfAdjoint (hilbertLOp (-(1 / 2))) ∧
      (0 : ℂ) ∉ (hilbertJacobiOp (-(1 / 2))).pointSpectrum := by
  have hν : ∀ n : ℕ, (-(1 / 2 : ℝ)) + (n : ℝ) ≠ 0 := by
    intro n hn
    have h2 : ((2 * n : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hnat : 2 * n = 1 := Nat.cast_injective h2
    omega
  exact ⟨isSelfAdjoint_hilbertJacobiOp hν, isSelfAdjoint_hilbertLOp hν,
    zero_notMem_pointSpectrum_hilbertJacobiOp hν⟩

example : ¬ (∀ n : ℕ, (-2 : ℝ) + (n : ℝ) ≠ 0) := by
  intro h
  exact h 2 (by norm_num)

end PaperLib.Analysis.Spectral.JacobiOperator

end
