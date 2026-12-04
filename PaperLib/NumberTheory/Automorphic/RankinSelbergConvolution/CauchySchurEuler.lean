/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Cauchy–Schur Symmetric Function Identity and Local Rankin–Selberg Euler Factors

Formalization of the unramified local Rankin–Selberg Euler factor expansion via Schur polynomials
and the algebraic and complex-analytic Cauchy–Schur identities, following Jacquet and Shalika
(1981, §2.2), Jacquet, Piatetski-Shapiro, and Shalika (1983, §7), and Macdonald (*Symmetric
Functions and Hall Polynomials*, Chapter I, §4):

* **Unramified Satake alphabets and local Euler factors**: conjugate and inverse Satake parameter
  tuples `conjAlphabet` and `invAlphabet`, local standard and Rankin–Selberg inverse Euler
  polynomials `localStandardInvPoly` and `localRankinSelbergInvPoly`, local Euler $L$-factors
  `localStandardLFactor` and `localRankinSelbergLFactor`, constant-term normalizations, formal
  power-series invertibility, swap symmetry, Weyl permutation invariance, and specialization at
  `![1]` recovering the standard factor;
* **Schur polynomial evaluations and formal Cauchy–Schur identity**: `schurEval`, conjugation
  equivariance `schurEval_conj`, degree-$k$ identity `sum_schurEval_mul_eq_hsymm`, self-conjugate
  sum-of-squares positivity `sum_schurEval_mul_conj_eq_sum_norm_sq`, and the formal power-series
  inverse relation `coe_localRankinSelbergInvPoly_mul_mk_sum_schurEval_mul` in `PowerSeries ℂ`;
* **Analytic complex Cauchy–Schur Euler factor expansion**: absolute summability and exact inverse
  product evaluation `tsum_schurEval_mul_pow_eq_inv_prod` on the convergence domain
  `∀ i j, ‖α i * β j * z‖ < 1`, specialization to `z = (q : ℂ) ^ (-s)` giving
  `tsum_schurEval_mul_cpow_eq_inv_prod` and `tsum_schurEval_mul_cpow_eq_localRankinSelbergLFactor`,
  and tempered half-plane corollaries for `1 < q` and `0 < s.re`;
* **Concrete `GL₂ × GL₂` witnesses and spectral-boundary sharpness**: explicit unitary evaluations
  at `q = 2, s = 2` (`256 / 289` and `256 / 225`) inhabiting all convergence hypotheses, together
  with divergence `not_summable_schurEval_boundary_gl1` at the unit-circle threshold `= 1`.

## Main declarations

- `RankinSelbergConvolution.CauchySchur.conjAlphabet`,
  `RankinSelbergConvolution.CauchySchur.conjAlphabet_def`,
  `RankinSelbergConvolution.CauchySchur.conjAlphabet_apply`,
  `RankinSelbergConvolution.CauchySchur.invAlphabet`,
  `RankinSelbergConvolution.CauchySchur.invAlphabet_def`,
  `RankinSelbergConvolution.CauchySchur.invAlphabet_apply`
- `RankinSelbergConvolution.CauchySchur.localStandardInvPoly`,
  `RankinSelbergConvolution.CauchySchur.localStandardInvPoly_def`,
  `RankinSelbergConvolution.CauchySchur.localRankinSelbergInvPoly`,
  `RankinSelbergConvolution.CauchySchur.localRankinSelbergInvPoly_def`,
  `RankinSelbergConvolution.CauchySchur.localStandardLFactor`,
  `RankinSelbergConvolution.CauchySchur.localStandardLFactor_def`,
  `RankinSelbergConvolution.CauchySchur.localRankinSelbergLFactor`,
  `RankinSelbergConvolution.CauchySchur.localRankinSelbergLFactor_def`
- `RankinSelbergConvolution.CauchySchur.conjAlphabet_conjAlphabet`,
  `RankinSelbergConvolution.CauchySchur.invAlphabet_invAlphabet`,
  `RankinSelbergConvolution.CauchySchur.conjAlphabet_eq_invAlphabet_of_norm_eq_one`,
  `RankinSelbergConvolution.CauchySchur.localStandardLFactor_eq_inv_eval`,
  `RankinSelbergConvolution.CauchySchur.localRankinSelbergLFactor_eq_inv_eval`,
  `RankinSelbergConvolution.CauchySchur.eval_zero_localStandardInvPoly`,
  `RankinSelbergConvolution.CauchySchur.coeff_zero_localStandardInvPoly`,
  `RankinSelbergConvolution.CauchySchur.eval_zero_localRankinSelbergInvPoly`,
  `RankinSelbergConvolution.CauchySchur.coeff_zero_localRankinSelbergInvPoly`,
  `RankinSelbergConvolution.CauchySchur.isUnit_coe_localStandardInvPoly`,
  `RankinSelbergConvolution.CauchySchur.isUnit_coe_localRankinSelbergInvPoly`,
  `RankinSelbergConvolution.CauchySchur.localRankinSelbergInvPoly_comm`,
  `RankinSelbergConvolution.CauchySchur.localRankinSelbergLFactor_comm`,
  `RankinSelbergConvolution.CauchySchur.localStandardInvPoly_comp_perm`,
  `RankinSelbergConvolution.CauchySchur.localRankinSelbergInvPoly_comp_perm`,
  `RankinSelbergConvolution.CauchySchur.localStandardLFactor_comp_perm`,
  `RankinSelbergConvolution.CauchySchur.localRankinSelbergLFactor_comp_perm`,
  `RankinSelbergConvolution.CauchySchur.localRankinSelbergInvPoly_singleton_one`,
  `RankinSelbergConvolution.CauchySchur.localRankinSelbergLFactor_singleton_one`,
  `RankinSelbergConvolution.CauchySchur.localRankinSelbergLFactor_ne_zero`
- `RankinSelbergConvolution.CauchySchur.schurEval`,
  `RankinSelbergConvolution.CauchySchur.schurEval_def`,
  `RankinSelbergConvolution.CauchySchur.schurEval_partition_zero`,
  `RankinSelbergConvolution.CauchySchur.schurEval_comp_perm`,
  `RankinSelbergConvolution.CauchySchur.schurEval_eq_zero_of_card_lt`,
  `RankinSelbergConvolution.CauchySchur.schurEval_conj`,
  `RankinSelbergConvolution.CauchySchur.sum_schurEval_mul_eq_hsymm`,
  `RankinSelbergConvolution.CauchySchur.sum_schurEval_mul_conj_eq_sum_norm_sq`,
  `RankinSelbergConvolution.CauchySchur.sum_norm_schurEval_sq_nonneg`,
  `RankinSelbergConvolution.CauchySchur.sum_schurEval_mul_conj_zero`,
  `RankinSelbergConvolution.CauchySchur.sum_norm_schurEval_sq_zero`,
  `RankinSelbergConvolution.CauchySchur.mk_sum_schurEval_mul`,
  `RankinSelbergConvolution.CauchySchur.coe_localRankinSelbergInvPoly_mul_mk_sum_schurEval_mul`
- `RankinSelbergConvolution.CauchySchur.cpow_neg_pow_eq_cpow_neg_natCast_mul`,
  `RankinSelbergConvolution.CauchySchur.norm_cpow_neg_lt_one_of_one_lt`,
  `RankinSelbergConvolution.CauchySchur.summable_norm_schurEval_mul_pow`,
  `RankinSelbergConvolution.CauchySchur.summable_schurEval_mul_pow`,
  `RankinSelbergConvolution.CauchySchur.tsum_schurEval_mul_pow_eq_inv_prod`,
  `RankinSelbergConvolution.CauchySchur.summable_norm_schurEval_mul_cpow`,
  `RankinSelbergConvolution.CauchySchur.summable_schurEval_mul_cpow`,
  `RankinSelbergConvolution.CauchySchur.tsum_schurEval_mul_cpow_eq_inv_prod`,
  `RankinSelbergConvolution.CauchySchur.tsum_schurEval_mul_cpow_eq_localRankinSelbergLFactor`,
  `RankinSelbergConvolution.CauchySchur.summable_schurEval_mul_cpow_of_norm_le_one`,
  `RankinSelbergConvolution.CauchySchur.tsum_schurEval_mul_cpow_of_norm_le_one`,
  `RankinSelbergConvolution.CauchySchur.tsum_norm_schurEval_sq_cpow_eq_localRankinSelbergLFactor`
- `RankinSelbergConvolution.CauchySchur.localRankinSelbergInvPoly_gl2_unitary`,
  `RankinSelbergConvolution.CauchySchur.tsum_schurEval_gl2_unitary_two_two`,
  `RankinSelbergConvolution.CauchySchur.localRankinSelbergInvPoly_gl2_selfConj`,
  `RankinSelbergConvolution.CauchySchur.tsum_schurEval_gl2_selfConj_cpow`,
  `RankinSelbergConvolution.CauchySchur.tsum_schurEval_gl2_selfConj_two_two`,
  `RankinSelbergConvolution.CauchySchur.norm_boundary_gl1_eq_one`,
  `RankinSelbergConvolution.CauchySchur.sum_schurEval_singleton_one_eq_one`,
  `RankinSelbergConvolution.CauchySchur.not_summable_schurEval_boundary_gl1`
-/

public section

namespace PaperLib.RankinSelbergConvolution.CauchySchur

open Finset

/-! ### 1. Unramified Satake alphabets and local inverse Euler polynomials -/

/-- Componentwise complex-conjugate Satake alphabet $\overline{\alpha}_i = \overline{\alpha_i}$. -/
@[expose]
def conjAlphabet {n : ℕ} (α : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ star (α i)

/-- Definitional unfolding of `conjAlphabet`. -/
lemma conjAlphabet_def {n : ℕ} (α : Fin n → ℂ) :
    conjAlphabet α = fun i ↦ star (α i) :=
  rfl

/-- Coordinatewise evaluation of `conjAlphabet`. -/
@[simp]
lemma conjAlphabet_apply {n : ℕ} (α : Fin n → ℂ) (i : Fin n) :
    conjAlphabet α i = star (α i) :=
  rfl

/-- Componentwise multiplicative-inverse Satake alphabet $(\alpha^{-1})_i = \alpha_i^{-1}$. -/
@[expose]
noncomputable def invAlphabet {n : ℕ} (α : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ (α i)⁻¹

/-- Definitional unfolding of `invAlphabet`. -/
lemma invAlphabet_def {n : ℕ} (α : Fin n → ℂ) :
    invAlphabet α = fun i ↦ (α i)⁻¹ :=
  rfl

/-- Coordinatewise evaluation of `invAlphabet`. -/
@[simp]
lemma invAlphabet_apply {n : ℕ} (α : Fin n → ℂ) (i : Fin n) :
    invAlphabet α i = (α i)⁻¹ :=
  rfl

/-- Local standard inverse Euler polynomial $P(X; \alpha) = \prod_i (1 - \alpha_i X)$. -/
@[expose]
noncomputable def localStandardInvPoly {n : ℕ} (α : Fin n → ℂ) : Polynomial ℂ :=
  ∏ i : Fin n, (1 - Polynomial.C (α i) * Polynomial.X)

/-- Definitional unfolding of `localStandardInvPoly`. -/
lemma localStandardInvPoly_def {n : ℕ} (α : Fin n → ℂ) :
    localStandardInvPoly α = ∏ i : Fin n, (1 - Polynomial.C (α i) * Polynomial.X) :=
  rfl

/-- Local Rankin–Selberg inverse Euler polynomial
$P(X; \alpha \times \beta) = \prod_i \prod_j (1 - \alpha_i \beta_j X)$. -/
@[expose]
noncomputable def localRankinSelbergInvPoly {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    Polynomial ℂ :=
  ∏ i : Fin n, ∏ j : Fin m, (1 - Polynomial.C (α i * β j) * Polynomial.X)

/-- Definitional unfolding of `localRankinSelbergInvPoly`. -/
lemma localRankinSelbergInvPoly_def {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    localRankinSelbergInvPoly α β =
      ∏ i : Fin n, ∏ j : Fin m, (1 - Polynomial.C (α i * β j) * Polynomial.X) :=
  rfl

/-- Local standard Euler $L$-factor $L_v(s, \alpha) = (\prod_i (1 - \alpha_i q^{-s}))^{-1}$. -/
@[expose]
noncomputable def localStandardLFactor (q : ℝ) {n : ℕ} (α : Fin n → ℂ) (s : ℂ) : ℂ :=
  (∏ i : Fin n, (1 - α i * (q : ℂ) ^ (-s)))⁻¹

/-- Definitional unfolding of `localStandardLFactor`. -/
lemma localStandardLFactor_def (q : ℝ) {n : ℕ} (α : Fin n → ℂ) (s : ℂ) :
    localStandardLFactor q α s = (∏ i : Fin n, (1 - α i * (q : ℂ) ^ (-s)))⁻¹ :=
  rfl

/-- Local Rankin–Selberg Euler $L$-factor
$L_v(s, \alpha \times \beta) = (\prod_i \prod_j (1 - \alpha_i \beta_j q^{-s}))^{-1}$. -/
@[expose]
noncomputable def localRankinSelbergLFactor (q : ℝ) {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    (s : ℂ) : ℂ :=
  (∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * (q : ℂ) ^ (-s)))⁻¹

/-- Definitional unfolding of `localRankinSelbergLFactor`. -/
lemma localRankinSelbergLFactor_def (q : ℝ) {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) :
    localRankinSelbergLFactor q α β s =
      (∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * (q : ℂ) ^ (-s)))⁻¹ :=
  rfl

/-- Conjugating a Satake alphabet twice recovers the original alphabet. -/
@[simp]
theorem conjAlphabet_conjAlphabet {n : ℕ} (α : Fin n → ℂ) :
    conjAlphabet (conjAlphabet α) = α := by
  ext i
  simp [conjAlphabet]

/-- Inverting a Satake alphabet twice recovers the original alphabet. -/
@[simp]
theorem invAlphabet_invAlphabet {n : ℕ} (α : Fin n → ℂ) :
    invAlphabet (invAlphabet α) = α := by
  ext i
  simp [invAlphabet]

/-- For unitary (tempered) Satake parameters with $\|\alpha_i\| = 1$, the conjugate alphabet agrees
with the multiplicative-inverse contragredient alphabet. -/
theorem conjAlphabet_eq_invAlphabet_of_norm_eq_one {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, ‖α i‖ = 1) :
    conjAlphabet α = invAlphabet α := by
  ext i
  simp only [conjAlphabet_apply, invAlphabet_apply]
  have hmul : α i * star (α i) = 1 := by
    change α i * (starRingEnd ℂ) (α i) = 1
    rw [Complex.mul_conj', hα i]
    norm_num
  exact (inv_eq_of_mul_eq_one_right hmul).symm

/-- The local standard $L$-factor is the reciprocal of `localStandardInvPoly` evaluated at
$q^{-s}$. -/
theorem localStandardLFactor_eq_inv_eval (q : ℝ) {n : ℕ} (α : Fin n → ℂ) (s : ℂ) :
    localStandardLFactor q α s = ((localStandardInvPoly α).eval ((q : ℂ) ^ (-s)))⁻¹ := by
  rw [localStandardLFactor_def, localStandardInvPoly_def, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- The local Rankin–Selberg $L$-factor is the reciprocal of `localRankinSelbergInvPoly` evaluated
at $q^{-s}$. -/
theorem localRankinSelbergLFactor_eq_inv_eval (q : ℝ) {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    (s : ℂ) :
    localRankinSelbergLFactor q α β s =
      ((localRankinSelbergInvPoly α β).eval ((q : ℂ) ^ (-s)))⁻¹ := by
  rw [localRankinSelbergLFactor_def, localRankinSelbergInvPoly_def, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

/-- Evaluating `localStandardInvPoly α` at $0$ gives $1$. -/
@[simp]
theorem eval_zero_localStandardInvPoly {n : ℕ} (α : Fin n → ℂ) :
    (localStandardInvPoly α).eval 0 = 1 := by
  rw [localStandardInvPoly_def, Polynomial.eval_prod]
  simp

/-- The constant coefficient of `localStandardInvPoly α` is $1$. -/
@[simp]
theorem coeff_zero_localStandardInvPoly {n : ℕ} (α : Fin n → ℂ) :
    (localStandardInvPoly α).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact eval_zero_localStandardInvPoly α

/-- Evaluating `localRankinSelbergInvPoly α β` at $0$ gives $1$. -/
@[simp]
theorem eval_zero_localRankinSelbergInvPoly {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    (localRankinSelbergInvPoly α β).eval 0 = 1 := by
  rw [localRankinSelbergInvPoly_def, Polynomial.eval_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Polynomial.eval_prod]
  simp

/-- The constant coefficient of `localRankinSelbergInvPoly α β` is $1$. -/
@[simp]
theorem coeff_zero_localRankinSelbergInvPoly {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    (localRankinSelbergInvPoly α β).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact eval_zero_localRankinSelbergInvPoly α β

/-- Considered as a formal power series in `PowerSeries ℂ`, `localStandardInvPoly α` is a unit. -/
theorem isUnit_coe_localStandardInvPoly {n : ℕ} (α : Fin n → ℂ) :
    IsUnit ((localStandardInvPoly α : Polynomial ℂ) : PowerSeries ℂ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe,
    coeff_zero_localStandardInvPoly]
  exact isUnit_one

/-- Considered as a formal power series in `PowerSeries ℂ`, `localRankinSelbergInvPoly α β` is a
unit. -/
theorem isUnit_coe_localRankinSelbergInvPoly {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    IsUnit ((localRankinSelbergInvPoly α β : Polynomial ℂ) : PowerSeries ℂ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe,
    coeff_zero_localRankinSelbergInvPoly]
  exact isUnit_one

/-- Swap symmetry of the local Rankin–Selberg inverse Euler polynomial. -/
theorem localRankinSelbergInvPoly_comm {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    localRankinSelbergInvPoly α β = localRankinSelbergInvPoly β α := by
  rw [localRankinSelbergInvPoly_def, localRankinSelbergInvPoly_def, Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_comm (α i) (β j)]

/-- Swap symmetry of the local Rankin–Selberg Euler $L$-factor. -/
theorem localRankinSelbergLFactor_comm (q : ℝ) {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) :
    localRankinSelbergLFactor q α β s = localRankinSelbergLFactor q β α s := by
  rw [localRankinSelbergLFactor_eq_inv_eval, localRankinSelbergLFactor_eq_inv_eval,
    localRankinSelbergInvPoly_comm]

/-- Weyl-group permutation invariance of `localStandardInvPoly`. -/
theorem localStandardInvPoly_comp_perm {n : ℕ} (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    localStandardInvPoly (α ∘ σ) = localStandardInvPoly α := by
  rw [localStandardInvPoly_def, localStandardInvPoly_def]
  exact Equiv.prod_comp σ fun i ↦ 1 - Polynomial.C (α i) * Polynomial.X

/-- Weyl-group $\mathfrak{S}_n \times \mathfrak{S}_m$ permutation invariance of
`localRankinSelbergInvPoly`. -/
theorem localRankinSelbergInvPoly_comp_perm {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) :
    localRankinSelbergInvPoly (α ∘ σ) (β ∘ τ) = localRankinSelbergInvPoly α β := by
  rw [localRankinSelbergInvPoly_def, localRankinSelbergInvPoly_def]
  refine (Equiv.prod_comp σ fun i ↦
    ∏ j : Fin m, (1 - Polynomial.C (α i * β (τ j)) * Polynomial.X)).trans ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact Equiv.prod_comp τ fun j ↦ 1 - Polynomial.C (α i * β j) * Polynomial.X

/-- Weyl-group permutation invariance of `localStandardLFactor`. -/
theorem localStandardLFactor_comp_perm (q : ℝ) {n : ℕ} (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n))
    (s : ℂ) :
    localStandardLFactor q (α ∘ σ) s = localStandardLFactor q α s := by
  rw [localStandardLFactor_eq_inv_eval, localStandardLFactor_eq_inv_eval,
    localStandardInvPoly_comp_perm]

/-- Weyl-group $\mathfrak{S}_n \times \mathfrak{S}_m$ permutation invariance of
`localRankinSelbergLFactor`. -/
theorem localRankinSelbergLFactor_comp_perm (q : ℝ) {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) (s : ℂ) :
    localRankinSelbergLFactor q (α ∘ σ) (β ∘ τ) s = localRankinSelbergLFactor q α β s := by
  rw [localRankinSelbergLFactor_eq_inv_eval, localRankinSelbergLFactor_eq_inv_eval,
    localRankinSelbergInvPoly_comp_perm]

/-- Specializing `localRankinSelbergInvPoly` to the trivial rank-$1$ alphabet `![1]` recovers
`localStandardInvPoly`. -/
@[simp]
theorem localRankinSelbergInvPoly_singleton_one {n : ℕ} (α : Fin n → ℂ) :
    localRankinSelbergInvPoly α ![1] = localStandardInvPoly α := by
  rw [localRankinSelbergInvPoly_def, localStandardInvPoly_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Specializing `localRankinSelbergLFactor` to the trivial rank-$1$ alphabet `![1]` recovers
`localStandardLFactor`. -/
@[simp]
theorem localRankinSelbergLFactor_singleton_one (q : ℝ) {n : ℕ} (α : Fin n → ℂ) (s : ℂ) :
    localRankinSelbergLFactor q α ![1] s = localStandardLFactor q α s := by
  rw [localRankinSelbergLFactor_eq_inv_eval, localStandardLFactor_eq_inv_eval,
    localRankinSelbergInvPoly_singleton_one]

/-- Nonvanishing of `localRankinSelbergLFactor` whenever every pairwise eigenvalue multiple has
modulus strictly below $1$. -/
theorem localRankinSelbergLFactor_ne_zero (q : ℝ) {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    (s : ℂ) (hconv : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1) :
    localRankinSelbergLFactor q α β s ≠ 0 := by
  rw [localRankinSelbergLFactor_def]
  refine inv_ne_zero ?_
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  intro hsub
  have heq : α i * β j * (q : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hsub).symm
  have hlt := hconv i j
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-! ### 2. Schur polynomial evaluations and formal power-series Cauchy–Schur identity -/

/-- Evaluation $s_\mu(\alpha) \in \mathbb{C}$ of the Schur polynomial of shape $\mu \vdash k$ on a
complex Satake alphabet $\alpha : \mathrm{Fin}\,n \to \mathbb{C}$. -/
@[expose]
noncomputable def schurEval {n : ℕ} (α : Fin n → ℂ) {k : ℕ} (μ : Nat.Partition k) : ℂ :=
  MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ μ)

/-- Definitional unfolding of `schurEval`. -/
lemma schurEval_def {n : ℕ} (α : Fin n → ℂ) {k : ℕ} (μ : Nat.Partition k) :
    schurEval α μ = MvPolynomial.aeval α (TauCeti.schurPoly (Fin n) ℂ μ) :=
  rfl

/-- At a partition of $0$, the Schur evaluation `schurEval α μ` equals $1$. -/
@[simp]
theorem schurEval_partition_zero {n : ℕ} (α : Fin n → ℂ) (μ : Nat.Partition 0) :
    schurEval α μ = 1 := by
  rw [schurEval_def, TauCeti.schurPoly_partition_zero, map_one]

/-- Weyl-group $\mathfrak{S}_n$ permutation invariance of `schurEval`. -/
theorem schurEval_comp_perm {n : ℕ} (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) {k : ℕ}
    (μ : Nat.Partition k) :
    schurEval (α ∘ σ) μ = schurEval α μ := by
  rw [schurEval_def, schurEval_def, ← MvPolynomial.aeval_rename,
    TauCeti.schurPoly_isSymmetric μ σ]

/-- A partition with strictly more than $n$ parts has vanishing Schur evaluation on an $n$-element
alphabet. -/
theorem schurEval_eq_zero_of_card_lt {n : ℕ} (α : Fin n → ℂ) {k : ℕ} (μ : Nat.Partition k)
    (h : n < μ.parts.card) :
    schurEval α μ = 0 := by
  have hcard : Fintype.card (Fin n) < μ.parts.card := by
    simpa using h
  rw [schurEval_def, TauCeti.schurPoly_eq_zero_of_card_lt μ hcard, map_zero]

/-- Complex conjugation commutes with `schurEval` because all Kostka coefficients of a Schur
polynomial are natural numbers. -/
theorem schurEval_conj {n : ℕ} (α : Fin n → ℂ) {k : ℕ} (μ : Nat.Partition k) :
    schurEval (conjAlphabet α) μ = star (schurEval α μ) := by
  rw [schurEval_def, schurEval_def]
  change MvPolynomial.eval (starRingEnd ℂ ∘ α) (TauCeti.schurPoly (Fin n) ℂ μ) =
    starRingEnd ℂ (MvPolynomial.eval α (TauCeti.schurPoly (Fin n) ℂ μ))
  rw [MvPolynomial.eval₂_comp, ← MvPolynomial.eval_map, TauCeti.map_schurPoly]

/-- **Degree-$k$ Cauchy–Schur identity**: the diagonal sum of $s_\mu(\alpha) s_\mu(\beta)$ over all
partitions $\mu \vdash k$ equals the complete homogeneous symmetric polynomial $h_k$ evaluated on
the pairwise product alphabet $(i, j) \mapsto \alpha_i \beta_j$. -/
theorem sum_schurEval_mul_eq_hsymm {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    ∑ μ : k.Partition, schurEval α μ * schurEval β μ =
      MvPolynomial.aeval (fun p : Fin n × Fin m ↦ α p.1 * β p.2)
        (MvPolynomial.hsymm (Fin n × Fin m) ℂ k) := by
  simpa only [schurEval_def] using
    TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly (R := ℂ) α β k

/-- **Self-conjugate Cauchy–Schur positivity**: pairing an alphabet $\alpha$ with its conjugate
alphabet $\overline{\alpha}$ turns each partition summand into $\|s_\mu(\alpha)\|^2$. -/
theorem sum_schurEval_mul_conj_eq_sum_norm_sq {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    ∑ μ : k.Partition, schurEval α μ * schurEval (conjAlphabet α) μ =
      ∑ μ : k.Partition, (((‖schurEval α μ‖ : ℝ) ^ 2 : ℝ) : ℂ) := by
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [schurEval_conj]
  change schurEval α μ * (starRingEnd ℂ) (schurEval α μ) =
    (((‖schurEval α μ‖ : ℝ) ^ 2 : ℝ) : ℂ)
  rw [Complex.mul_conj', Complex.ofReal_pow]

/-- Real nonnegativity of the degree-$k$ self-conjugate Schur norm-square sum. -/
theorem sum_norm_schurEval_sq_nonneg {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    0 ≤ ∑ μ : k.Partition, ‖schurEval α μ‖ ^ 2 :=
  Finset.sum_nonneg fun μ _ ↦ sq_nonneg ‖schurEval α μ‖

/-- At degree $k = 0$, the self-conjugate diagonal Schur pairing equals $1$. -/
theorem sum_schurEval_mul_conj_zero {n : ℕ} (α : Fin n → ℂ) :
    ∑ μ : (0 : ℕ).Partition, schurEval α μ * schurEval (conjAlphabet α) μ = 1 := by
  rw [Finset.univ_unique, Finset.sum_singleton, schurEval_partition_zero,
    schurEval_partition_zero, mul_one]

/-- At degree $k = 0$, the real sum of squared Schur norms equals $1$. -/
theorem sum_norm_schurEval_sq_zero {n : ℕ} (α : Fin n → ℂ) :
    ∑ μ : (0 : ℕ).Partition, ‖schurEval α μ‖ ^ 2 = 1 := by
  rw [Finset.univ_unique, Finset.sum_singleton, schurEval_partition_zero, norm_one, one_pow]

/-- Formal power-series factorization of the Cauchy–Schur generating series into geometric series
in `PowerSeries ℂ`. -/
theorem mk_sum_schurEval_mul {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    PowerSeries.mk (fun k ↦ ∑ μ : k.Partition, schurEval α μ * schurEval β μ) =
      ∏ i : Fin n, ∏ j : Fin m, PowerSeries.mk (fun r ↦ (α i * β j) ^ r) := by
  simpa only [schurEval_def] using
    TauCeti.mk_sum_aeval_schurPoly_mul_aeval_schurPoly (R := ℂ) α β

private lemma one_sub_C_mul_X_mul_mk_pow (c : ℂ) :
    (1 - PowerSeries.C c * PowerSeries.X) * PowerSeries.mk (fun r ↦ c ^ r) = 1 := by
  ext d
  cases d with
  | zero =>
    simp
  | succ r =>
    rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ',
      sub_self]
    simp

/-- **Formal power-series Cauchy–Schur inverse identity**: in `PowerSeries ℂ`, the local
Rankin–Selberg inverse polynomial `localRankinSelbergInvPoly α β` is the exact multiplicative
inverse of the Cauchy–Schur generating series. -/
theorem coe_localRankinSelbergInvPoly_mul_mk_sum_schurEval_mul {n m : ℕ} (α : Fin n → ℂ)
    (β : Fin m → ℂ) :
    ((localRankinSelbergInvPoly α β : Polynomial ℂ) : PowerSeries ℂ) *
      PowerSeries.mk (fun k ↦ ∑ μ : k.Partition, schurEval α μ * schurEval β μ) = 1 := by
  have hpoly : ((localRankinSelbergInvPoly α β : Polynomial ℂ) : PowerSeries ℂ) =
      ∏ i : Fin n, ∏ j : Fin m, (1 - PowerSeries.C (α i * β j) * PowerSeries.X) := by
    rw [localRankinSelbergInvPoly_def, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [hpoly, mk_sum_schurEval_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  exact one_sub_C_mul_X_mul_mk_pow (α i * β j)

/-! ### 3. Analytic complex Cauchy–Schur Euler factor identity -/

/-- For a positive real local base $q > 0$, natural powers of $q^{-s}$ satisfy
$(q^{-s})^k = q^{-k s}$. -/
theorem cpow_neg_pow_eq_cpow_neg_natCast_mul {q : ℝ} (hq : 0 < q) (s : ℂ) (k : ℕ) :
    ((q : ℂ) ^ (-s)) ^ k = (q : ℂ) ^ (-(k : ℂ) * s) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- For a local base $q > 1$ and $\mathrm{Re}(s) > 0$, we have $\|q^{-s}\| < 1$. -/
theorem norm_cpow_neg_lt_one_of_one_lt {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    ‖(q : ℂ) ^ (-s)‖ < 1 := by
  have hq0 : 0 < q := by linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs)

private lemma summable_norm_and_tsum_coeff_prod {ι : Type*} (s : Finset ι)
    (ψ : ι → ℂ) (z : ℂ) (hz : ∀ p ∈ s, ‖ψ p * z‖ < 1) :
    Summable (fun k : ℕ ↦
        ‖PowerSeries.coeff k (∏ p ∈ s, PowerSeries.mk (fun r ↦ ψ p ^ r)) * z ^ k‖) ∧
      (∑' k : ℕ, PowerSeries.coeff k (∏ p ∈ s, PowerSeries.mk (fun r ↦ ψ p ^ r)) * z ^ k) =
        (∏ p ∈ s, (1 - ψ p * z))⁻¹ := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    have hterm : ∀ k : ℕ,
        PowerSeries.coeff k (∏ p ∈ (∅ : Finset ι), PowerSeries.mk (fun r ↦ ψ p ^ r)) * z ^ k =
          if k = 0 then 1 else 0 := by
      intro k
      rw [Finset.prod_empty, PowerSeries.coeff_one]
      split_ifs with hk
      · subst hk
        simp
      · simp
    constructor
    · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
      rw [Finset.mem_singleton] at hk
      rw [hterm k]
      simp [hk]
    · rw [tsum_eq_single 0]
      · rw [hterm 0]
        simp
      · intro k hk
        rw [hterm k]
        simp [hk]
  | cons a t ha ih =>
    have ha_lt : ‖ψ a * z‖ < 1 := hz a (Finset.mem_cons_self a t)
    have ht_lt : ∀ p ∈ t, ‖ψ p * z‖ < 1 :=
      fun p hp ↦ hz p (Finset.mem_cons_of_mem hp)
    obtain ⟨hsum_t, htsum_t⟩ := ih ht_lt
    let f : ℕ → ℂ := fun r ↦ (ψ a * z) ^ r
    let g : ℕ → ℂ := fun r ↦
      PowerSeries.coeff r (∏ p ∈ t, PowerSeries.mk (fun m ↦ ψ p ^ m)) * z ^ r
    have hsum_f : Summable (fun r : ℕ ↦ ‖f r‖) := by
      simpa only [f, norm_pow] using
        summable_geometric_of_lt_one (norm_nonneg (ψ a * z)) ha_lt
    have htsum_f : (∑' r : ℕ, f r) = (1 - ψ a * z)⁻¹ :=
      tsum_geometric_of_norm_lt_one ha_lt
    have hcongr : ∀ k : ℕ,
        PowerSeries.coeff k (∏ p ∈ Finset.cons a t ha, PowerSeries.mk (fun r ↦ ψ p ^ r)) *
          z ^ k = ∑ kl ∈ Finset.antidiagonal k, f kl.1 * g kl.2 := by
      intro k
      rw [Finset.prod_cons, PowerSeries.coeff_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      have hk_eq : kl.1 + kl.2 = k := Finset.mem_antidiagonal.mp hkl
      rw [PowerSeries.coeff_mk, ← hk_eq, pow_add]
      dsimp only [f, g]
      rw [mul_pow]
      ring
    constructor
    · simpa only [hcongr] using
        summable_norm_sum_mul_antidiagonal_of_summable_norm hsum_f hsum_t
    · simp only [hcongr]
      rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_f hsum_t,
        htsum_f, htsum_t, Finset.prod_cons, mul_inv]

private lemma coeff_prod_univ_eq_sum_schurEval {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    (k : ℕ) :
    PowerSeries.coeff k
        (∏ p : Fin n × Fin m, PowerSeries.mk (fun r ↦ (α p.1 * β p.2) ^ r)) =
      ∑ μ : k.Partition, schurEval α μ * schurEval β μ := by
  rw [Fintype.prod_prod_type, ← mk_sum_schurEval_mul, PowerSeries.coeff_mk]

/-- Absolute summability of the complex Cauchy–Schur power series when
$\|\alpha_i \beta_j z\| < 1$ for all $i, j$. -/
theorem summable_norm_schurEval_mul_pow {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ)
    (hz : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * z‖ < 1) :
    Summable (fun k : ℕ ↦ ‖(∑ μ : k.Partition, schurEval α μ * schurEval β μ) * z ^ k‖) := by
  have h := (summable_norm_and_tsum_coeff_prod (Finset.univ : Finset (Fin n × Fin m))
    (fun p ↦ α p.1 * β p.2) z (fun p _ ↦ hz p.1 p.2)).1
  simpa only [coeff_prod_univ_eq_sum_schurEval] using h

/-- Summability of the complex Cauchy–Schur power series when $\|\alpha_i \beta_j z\| < 1$ for all
$i, j$. -/
theorem summable_schurEval_mul_pow {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ)
    (hz : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * z‖ < 1) :
    Summable (fun k : ℕ ↦ (∑ μ : k.Partition, schurEval α μ * schurEval β μ) * z ^ k) :=
  (summable_norm_schurEval_mul_pow α β z hz).of_norm

/-- **Analytic Cauchy–Schur power-series identity**: for any $z \in \mathbb{C}$ satisfying
$\|\alpha_i \beta_j z\| < 1$ for all $i, j$, the Schur power series sums to the reciprocal of the
local Rankin–Selberg product. -/
theorem tsum_schurEval_mul_pow_eq_inv_prod {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ)
    (hz : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * z‖ < 1) :
    (∑' k : ℕ, (∑ μ : k.Partition, schurEval α μ * schurEval β μ) * z ^ k) =
      (∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * z))⁻¹ := by
  have h := (summable_norm_and_tsum_coeff_prod (Finset.univ : Finset (Fin n × Fin m))
    (fun p ↦ α p.1 * β p.2) z (fun p _ ↦ hz p.1 p.2)).2
  simp only [coeff_prod_univ_eq_sum_schurEval] at h
  rwa [Fintype.prod_prod_type] at h

/-- Absolute summability of the local Cauchy–Schur Dirichlet-type Euler series at $q^{-s}$ for
$q > 0$ when $\|\alpha_i \beta_j q^{-s}\| < 1$ for all $i, j$. -/
theorem summable_norm_schurEval_mul_cpow {q : ℝ} (hq : 0 < q) {n m : ℕ} (α : Fin n → ℂ)
    (β : Fin m → ℂ) (s : ℂ)
    (hconv : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1) :
    Summable (fun k : ℕ ↦
      ‖(∑ μ : k.Partition, schurEval α μ * schurEval β μ) * (q : ℂ) ^ (-(k : ℂ) * s)‖) := by
  have h := summable_norm_schurEval_mul_pow α β ((q : ℂ) ^ (-s)) hconv
  simpa only [cpow_neg_pow_eq_cpow_neg_natCast_mul hq s] using h

/-- Summability of the local Cauchy–Schur Dirichlet-type Euler series at $q^{-s}$ for $q > 0$ when
$\|\alpha_i \beta_j q^{-s}\| < 1$ for all $i, j$. -/
theorem summable_schurEval_mul_cpow {q : ℝ} (hq : 0 < q) {n m : ℕ} (α : Fin n → ℂ)
    (β : Fin m → ℂ) (s : ℂ)
    (hconv : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1) :
    Summable (fun k : ℕ ↦
      (∑ μ : k.Partition, schurEval α μ * schurEval β μ) * (q : ℂ) ^ (-(k : ℂ) * s)) :=
  (summable_norm_schurEval_mul_cpow hq α β s hconv).of_norm

/-- **Exact Cauchy–Schur local Euler factor theorem**: for $q > 0$ and
$\|\alpha_i \beta_j q^{-s}\| < 1$ for all $i, j$, the Dirichlet-type Schur expansion sums to
$(\prod_i \prod_j (1 - \alpha_i \beta_j q^{-s}))^{-1}$. -/
theorem tsum_schurEval_mul_cpow_eq_inv_prod {q : ℝ} (hq : 0 < q) {n m : ℕ} (α : Fin n → ℂ)
    (β : Fin m → ℂ) (s : ℂ)
    (hconv : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1) :
    (∑' k : ℕ,
        (∑ μ : k.Partition, schurEval α μ * schurEval β μ) * (q : ℂ) ^ (-(k : ℂ) * s)) =
      (∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * (q : ℂ) ^ (-s)))⁻¹ := by
  have h := tsum_schurEval_mul_pow_eq_inv_prod α β ((q : ℂ) ^ (-s)) hconv
  simpa only [cpow_neg_pow_eq_cpow_neg_natCast_mul hq s] using h

/-- Reformulation of `tsum_schurEval_mul_cpow_eq_inv_prod` directly in terms of
`localRankinSelbergLFactor`. -/
theorem tsum_schurEval_mul_cpow_eq_localRankinSelbergLFactor {q : ℝ} (hq : 0 < q) {n m : ℕ}
    (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ)
    (hconv : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1) :
    (∑' k : ℕ,
        (∑ μ : k.Partition, schurEval α μ * schurEval β μ) * (q : ℂ) ^ (-(k : ℂ) * s)) =
      localRankinSelbergLFactor q α β s :=
  tsum_schurEval_mul_cpow_eq_inv_prod hq α β s hconv

private lemma norm_mul_cpow_lt_one_of_norm_le_one {q : ℝ} (hq : 1 < q) {n m : ℕ}
    {α : Fin n → ℂ} {β : Fin m → ℂ} (hα : ∀ i : Fin n, ‖α i‖ ≤ 1)
    (hβ : ∀ j : Fin m, ‖β j‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) (i : Fin n) (j : Fin m) :
    ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_mul, norm_mul]
  have hq_lt : ‖(q : ℂ) ^ (-s)‖ < 1 := norm_cpow_neg_lt_one_of_one_lt hq hs
  have hab_le : ‖α i‖ * ‖β j‖ ≤ 1 := by
    nlinarith [hα i, hβ j, norm_nonneg (α i), norm_nonneg (β j)]
  have hprod_le : ‖α i‖ * ‖β j‖ * ‖(q : ℂ) ^ (-s)‖ ≤ ‖(q : ℂ) ^ (-s)‖ := by
    nlinarith [norm_nonneg ((q : ℂ) ^ (-s)), hab_le]
  exact lt_of_le_of_lt hprod_le hq_lt

/-- Summability on the right half-plane $\mathrm{Re}(s) > 0$ for any local base $q > 1$ and
Satake parameters bounded in norm by $1$. -/
theorem summable_schurEval_mul_cpow_of_norm_le_one {q : ℝ} (hq : 1 < q) {n m : ℕ}
    {α : Fin n → ℂ} {β : Fin m → ℂ} (hα : ∀ i : Fin n, ‖α i‖ ≤ 1)
    (hβ : ∀ j : Fin m, ‖β j‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun k : ℕ ↦
      (∑ μ : k.Partition, schurEval α μ * schurEval β μ) * (q : ℂ) ^ (-(k : ℂ) * s)) :=
  summable_schurEval_mul_cpow (by linarith) α β s
    (norm_mul_cpow_lt_one_of_norm_le_one hq hα hβ hs)

/-- Cauchy–Schur local Euler factor expansion on $\mathrm{Re}(s) > 0$ for $q > 1$ and Satake
parameters bounded in norm by $1$. -/
theorem tsum_schurEval_mul_cpow_of_norm_le_one {q : ℝ} (hq : 1 < q) {n m : ℕ}
    {α : Fin n → ℂ} {β : Fin m → ℂ} (hα : ∀ i : Fin n, ‖α i‖ ≤ 1)
    (hβ : ∀ j : Fin m, ‖β j‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    (∑' k : ℕ,
        (∑ μ : k.Partition, schurEval α μ * schurEval β μ) * (q : ℂ) ^ (-(k : ℂ) * s)) =
      localRankinSelbergLFactor q α β s :=
  tsum_schurEval_mul_cpow_eq_localRankinSelbergLFactor (by linarith) α β s
    (norm_mul_cpow_lt_one_of_norm_le_one hq hα hβ hs)

/-- **Self-conjugate local Rankin–Selberg expansion**: for $q > 1$, $\mathrm{Re}(s) > 0$, and
$\|\alpha_i\| \le 1$, the local factor $L_v(s, \alpha \times \overline{\alpha})$ expands with
manifestly nonnegative degree-$k$ coefficients $\sum_{\mu \vdash k} \|s_\mu(\alpha)\|^2$. -/
theorem tsum_norm_schurEval_sq_cpow_eq_localRankinSelbergLFactor {q : ℝ} (hq : 1 < q) {n : ℕ}
    {α : Fin n → ℂ} (hα : ∀ i : Fin n, ‖α i‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    (∑' k : ℕ,
        (∑ μ : k.Partition, (((‖schurEval α μ‖ : ℝ) ^ 2 : ℝ) : ℂ)) *
          (q : ℂ) ^ (-(k : ℂ) * s)) =
      localRankinSelbergLFactor q α (conjAlphabet α) s := by
  have hconj : ∀ i : Fin n, ‖conjAlphabet α i‖ ≤ 1 := by
    intro i
    simpa [conjAlphabet_apply] using hα i
  have h := tsum_schurEval_mul_cpow_of_norm_le_one hq hα hconj hs
  simpa only [sum_schurEval_mul_conj_eq_sum_norm_sq] using h

/-! ### 4. Concrete `GL₂ × GL₂` witnesses and spectral-boundary sharpness -/

/-- Explicit polynomial evaluation for the unitary $\mathrm{GL}_2 \times \mathrm{GL}_2$ Satake pair
$\alpha = (1, -1)$, $\beta = (i, -i)$: $P(X; \alpha \times \beta) = (1 + X^2)^2$. -/
theorem localRankinSelbergInvPoly_gl2_unitary :
    localRankinSelbergInvPoly ![1, -1] ![Complex.I, -Complex.I] =
      (1 + Polynomial.X ^ 2) ^ 2 := by
  rw [localRankinSelbergInvPoly_def]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul,
    mul_neg, neg_neg, map_neg]
  calc
    _ = (1 - (Polynomial.C Complex.I * Polynomial.C Complex.I) * Polynomial.X ^ 2) ^ 2 := by
        ring
    _ = (1 + Polynomial.X ^ 2) ^ 2 := by
        rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
        ring

private lemma cpow_two_neg_two : ((2 : ℝ) : ℂ) ^ (-(2 : ℂ)) = (1 / 4 : ℂ) := by
  have h2 : -(2 : ℂ) = ((-2 : ℤ) : ℂ) := by norm_num
  rw [h2, Complex.cpow_intCast, zpow_neg, zpow_two]
  norm_num

/-- Concrete $\mathrm{GL}_2 \times \mathrm{GL}_2$ Cauchy–Schur evaluation at $q = 2, s = 2$ for the
unitary parameters $\alpha = (1, -1)$ and $\beta = (i, -i)$, inhabiting all convergence hypotheses
and evaluating to $256 / 289$. -/
theorem tsum_schurEval_gl2_unitary_two_two :
    (∑' k : ℕ,
        (∑ μ : k.Partition,
            schurEval ![1, -1] μ * schurEval ![Complex.I, -Complex.I] μ) *
          ((2 : ℝ) : ℂ) ^ (-(k : ℂ) * (2 : ℂ))) =
      (256 / 289 : ℂ) := by
  have hα : ∀ r : Fin 2, ‖(![1, -1] : Fin 2 → ℂ) r‖ ≤ 1 := by
    simp [Fin.forall_fin_two]
  have hβ : ∀ r : Fin 2, ‖(![Complex.I, -Complex.I] : Fin 2 → ℂ) r‖ ≤ 1 := by
    simp [Fin.forall_fin_two]
  have hq : (1 : ℝ) < 2 := by norm_num
  have hs : (0 : ℝ) < (2 : ℂ).re := by simp
  rw [tsum_schurEval_mul_cpow_of_norm_le_one hq hα hβ hs,
    localRankinSelbergLFactor_eq_inv_eval, localRankinSelbergInvPoly_gl2_unitary]
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    cpow_two_neg_two]
  norm_num

/-- Explicit polynomial evaluation for the self-conjugate unitary
$\mathrm{GL}_2 \times \mathrm{GL}_2$ pair $\beta = (i, -i)$ and $\overline{\beta} = (-i, i)$:
$P(X; \beta \times \overline{\beta}) = (1 - X^2)^2$. -/
theorem localRankinSelbergInvPoly_gl2_selfConj :
    localRankinSelbergInvPoly ![Complex.I, -Complex.I] (conjAlphabet ![Complex.I, -Complex.I]) =
      (1 - Polynomial.X ^ 2) ^ 2 := by
  have hstarI : star Complex.I = -Complex.I := Complex.conj_I
  rw [localRankinSelbergInvPoly_def]
  simp only [Fin.prod_univ_two, conjAlphabet_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    star_neg, hstarI, neg_neg]
  have h1 : Complex.I * -Complex.I = (1 : ℂ) := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  have h2 : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
  have h3 : -Complex.I * -Complex.I = (-1 : ℂ) := by
    rw [neg_mul_neg, Complex.I_mul_I]
  have h4 : -Complex.I * Complex.I = (1 : ℂ) := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [h1, h2, h3, h4]
  simp only [map_one, map_neg]
  ring

/-- Self-conjugate $\mathrm{GL}_2 \times \mathrm{GL}_2$ Cauchy–Schur Euler factor identity for
$\beta = (i, -i)$ across the entire half-plane $\mathrm{Re}(s) > 0$ for any $q > 1$, evaluating to
$(1 - q^{-2 s})^{-2}$. -/
theorem tsum_schurEval_gl2_selfConj_cpow {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : 0 < s.re) :
    (∑' k : ℕ,
        (∑ μ : k.Partition, (((‖schurEval ![Complex.I, -Complex.I] μ‖ : ℝ) ^ 2 : ℝ) : ℂ)) *
          (q : ℂ) ^ (-(k : ℂ) * s)) =
      ((1 - (q : ℂ) ^ (-(2 : ℂ) * s)) ^ 2)⁻¹ := by
  have hβ : ∀ r : Fin 2, ‖(![Complex.I, -Complex.I] : Fin 2 → ℂ) r‖ ≤ 1 := by
    simp [Fin.forall_fin_two]
  rw [tsum_norm_schurEval_sq_cpow_eq_localRankinSelbergLFactor hq hβ hs,
    localRankinSelbergLFactor_eq_inv_eval, localRankinSelbergInvPoly_gl2_selfConj]
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  have hpow : ((q : ℂ) ^ (-s)) ^ 2 = (q : ℂ) ^ (-(2 : ℂ) * s) := by
    simpa using cpow_neg_pow_eq_cpow_neg_natCast_mul (by linarith : 0 < q) s 2
  rw [hpow]

/-- Numerical specialization of `tsum_schurEval_gl2_selfConj_cpow` at $q = 2, s = 2$, evaluating
$(1 - 2^{-4})^{-2} = 256 / 225$. -/
theorem tsum_schurEval_gl2_selfConj_two_two :
    (∑' k : ℕ,
        (∑ μ : k.Partition, (((‖schurEval ![Complex.I, -Complex.I] μ‖ : ℝ) ^ 2 : ℝ) : ℂ)) *
          ((2 : ℝ) : ℂ) ^ (-(k : ℂ) * (2 : ℂ))) =
      (256 / 225 : ℂ) := by
  have hq : (1 : ℝ) < 2 := by norm_num
  have hs : (0 : ℝ) < (2 : ℂ).re := by simp
  rw [tsum_schurEval_gl2_selfConj_cpow hq hs]
  have h4 : (-(2 : ℂ) * (2 : ℂ)) = ((-4 : ℤ) : ℂ) := by norm_num
  rw [h4, Complex.cpow_intCast]
  norm_num

/-- At the spectral boundary $\alpha = (1)$, $\beta = (1)$, $q = 2$, $s = 0$, the local parameter
modulus equals $1$. -/
theorem norm_boundary_gl1_eq_one :
    ‖(![1] : Fin 1 → ℂ) 0 * (![1] : Fin 1 → ℂ) 0 * ((2 : ℝ) : ℂ) ^ (-(0 : ℂ))‖ = 1 := by
  simp

/-- For the trivial rank-$1$ alphabet `![1]`, the degree-$k$ Schur sum equals $1$ for every
$k \in \mathbb{N}$. -/
theorem sum_schurEval_singleton_one_eq_one (k : ℕ) :
    (∑ μ : k.Partition, schurEval ![1] μ * schurEval ![1] μ) = 1 := by
  have h := congrArg (PowerSeries.coeff k) (mk_sum_schurEval_mul ![1] ![1])
  simpa [Fin.prod_univ_one] using h

/-- **Spectral-boundary sharpness counterexample**: at $\alpha = (1)$, $\beta = (1)$, $q = 2$,
$s = 0$ where $\|\alpha_0 \beta_0 q^{-s}\| = 1$, the Cauchy–Schur Euler series is not summable,
proving that $< 1$ in `tsum_schurEval_mul_cpow_eq_inv_prod` cannot be weakened to $\le 1$. -/
theorem not_summable_schurEval_boundary_gl1 :
    ¬ Summable (fun k : ℕ ↦
        (∑ μ : k.Partition, schurEval ![1] μ * schurEval ![1] μ) *
          ((2 : ℝ) : ℂ) ^ (-(k : ℂ) * (0 : ℂ))) := by
  have hconst : (fun k : ℕ ↦
      (∑ μ : k.Partition, schurEval ![1] μ * schurEval ![1] μ) *
        ((2 : ℝ) : ℂ) ^ (-(k : ℂ) * (0 : ℂ))) = fun _ : ℕ ↦ (1 : ℂ) := by
    ext k
    rw [sum_schurEval_singleton_one_eq_one k]
    simp
  rw [hconst]
  intro hsum
  have htend := hsum.tendsto_atTop_zero
  rw [tendsto_const_nhds_iff] at htend
  exact one_ne_zero htend

end PaperLib.RankinSelbergConvolution.CauchySchur
