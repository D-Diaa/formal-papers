/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.LinearAlgebra.Lagrange

/-!
# Euler–Jacobi Polynomial Residue Vanishing Theorem

For a univariate polynomial `F : K[X]` over a field `K` of degree `d ≥ 2` that splits into
distinct linear factors `F(X) = c ∏ α ∈ S, (X - C α)` (`c ≠ 0`, `S.card = d`), and any
polynomial `R : K[X]` with `R.natDegree + 2 ≤ d`, the sum of residues of `R / F` over all roots
of `F` vanishes:
$$\sum_{\alpha \in S} \frac{R(\alpha)}{F'(\alpha)} = 0.$$
All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `Polynomial.derivative_prod_X_sub_C_eval`: derivative of `∏ α ∈ S, (X - C α)` evaluated at
  `γ ∈ S` equals `∏ β ∈ S.erase γ, (γ - β)`.
* `Polynomial.derivative_C_mul_prod_X_sub_C_eval_ne_zero`: nonvanishing of `F'(γ)` at each
  root `γ ∈ S` when `F = C c * ∏ α ∈ S, (X - C α)` with `c ≠ 0`.
* `Polynomial.eq_sum_eval_div_derivative_mul_nodal`: Lagrange-type expansion of any polynomial `R`
  of degree `< S.card` in terms of `R.eval α / F'.eval α` and the nodal factors
  `C c * ∏ β ∈ S.erase α, (X - C β)`.
* `Polynomial.sum_eval_div_derivative_eq_zero`: univariate Euler–Jacobi vanishing theorem
  `∑ α ∈ S, R.eval α / F'.eval α = 0` whenever `R.natDegree + 2 ≤ S.card`.
* `Polynomial.sum_roots_eval_div_derivative_eq_zero`: specialization to `F.roots.toFinset` for any
  separable splitting polynomial `F` with `R.natDegree + 2 ≤ F.natDegree`.
* `Polynomial.sum_roots_eval_div_derivative_eq_zero_of_isAlgClosed`: specialization over an
  algebraically closed field `K`.

## References

* Phillip Griffiths and Joseph Harris, *Principles of Algebraic Geometry*, Wiley, 1994
  (original 1978), `doi:10.1002/9781118032527`.
* David A. Cox, John Little, and Donal O'Shea, *Using Algebraic Geometry*, 2nd ed., Graduate Texts
  in Mathematics 185, Springer, 2005, `doi:10.1007/b138611`.

## Tags

polynomials, Lagrange interpolation, Euler–Jacobi residue theorem, roots, derivative
-/

public section

namespace Polynomial

section JacobiResidue

variable {K : Type*} [Field K]

/-- The derivative of the monic nodal polynomial `∏ α ∈ S, (X - C α)` evaluated at a root
`γ ∈ S` equals the product `∏ β ∈ S.erase γ, (γ - β)` over the remaining roots. -/
theorem derivative_prod_X_sub_C_eval [DecidableEq K] (S : Finset K) {γ : K} (hγ : γ ∈ S) :
    (derivative (∏ α ∈ S, (X - C α))).eval γ = ∏ β ∈ S.erase γ, (γ - β) := by
  change (derivative (Lagrange.nodal S id)).eval γ = ∏ β ∈ S.erase γ, (γ - β)
  rw [show γ = id γ from rfl, Lagrange.eval_nodal_derivative_eval_node_eq hγ, Lagrange.eval_nodal]
  rfl

/-- If `F(X) = C c * ∏ α ∈ S, (X - C α)` with `c ≠ 0`, then `F'(γ) ≠ 0` for every
`γ ∈ S`. -/
theorem derivative_C_mul_prod_X_sub_C_eval_ne_zero {c : K} (hc : c ≠ 0)
    (S : Finset K) {γ : K} (hγ : γ ∈ S) :
    (derivative (C c * ∏ α ∈ S, (X - C α))).eval γ ≠ 0 := by
  classical
  rw [derivative_C_mul, eval_mul, eval_C, derivative_prod_X_sub_C_eval S hγ]
  refine mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun β hβ ↦ ?_)
  exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hβ).symm

/-- Every polynomial `R : K[X]` of degree strictly less than `S.card` expands uniquely in the
nodal basis `F_α(X) = C c * ∏ β ∈ S.erase α, (X - C β)` as
`R = ∑ α ∈ S, C (R.eval α / F'.eval α) * F_α`, where
`F = C c * ∏ α ∈ S, (X - C α)` with `c ≠ 0`. -/
theorem eq_sum_eval_div_derivative_mul_nodal [DecidableEq K] {c : K} (hc : c ≠ 0)
    (S : Finset K) {R : K[X]} (hR : R.degree < S.card) :
    R = ∑ α ∈ S, C (R.eval α / (derivative (C c * ∏ β ∈ S, (X - C β))).eval α) *
      (C c * ∏ β ∈ S.erase α, (X - C β)) := by
  conv_lhs =>
    rw [Lagrange.eq_interpolate (Set.injOn_id _) hR, Lagrange.interpolate_eq_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hder : (derivative (C c * ∏ β ∈ S, (X - C β))).eval α =
      c * ∏ β ∈ S.erase α, (α - β) := by
    rw [derivative_C_mul, eval_mul, eval_C, derivative_prod_X_sub_C_eval S hα]
  rw [hder]
  simp only [id_eq]
  rw [← mul_assoc, ← C_mul, div_mul_eq_mul_div, mul_comm (eval α R) c, mul_div_mul_left _ _ hc]

/-- **Univariate Euler–Jacobi polynomial residue theorem**: if
`F = C c * ∏ α ∈ S, (X - C α)` has `c ≠ 0` and `2 ≤ S.card`, and `R : K[X]` satisfies
`R.natDegree + 2 ≤ S.card`, then `∑ α ∈ S, R.eval α / F'.eval α = 0`. -/
theorem sum_eval_div_derivative_eq_zero {c : K} (hc : c ≠ 0)
    (S : Finset K) (hS : 2 ≤ S.card) {R : K[X]} (hR : R.natDegree + 2 ≤ S.card) :
    ∑ α ∈ S, R.eval α / (derivative (C c * ∏ β ∈ S, (X - C β))).eval α = 0 := by
  classical
  have hR_deg : R.degree < S.card := by
    by_cases hR0 : R = 0
    · simp [hR0]
    · rw [degree_eq_natDegree hR0]
      exact_mod_cast (by omega : R.natDegree < S.card)
  have hcoeff := Lagrange.coeff_eq_sum (s := S) (v := id) (Set.injOn_id _) hR_deg
  have hR_coeff : R.coeff (S.card - 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hR_coeff] at hcoeff
  have hsum :
      (∑ α ∈ S, R.eval α / (derivative (C c * ∏ β ∈ S, (X - C β))).eval α) =
      c⁻¹ * ∑ α ∈ S, R.eval α / ∏ β ∈ S.erase α, (α - β) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [derivative_C_mul, eval_mul, eval_C, derivative_prod_X_sub_C_eval S hα]
    field_simp
  simp only [id_eq] at hcoeff
  rw [hsum, ← hcoeff, mul_zero]

/-- **Univariate Euler–Jacobi vanishing theorem for splitting separable polynomials**: if
`F : K[X]` splits over `K`, is separable, and has `2 ≤ F.natDegree`, then for every `R : K[X]`
with `R.natDegree + 2 ≤ F.natDegree`, the sum
`∑ α ∈ F.roots.toFinset, R.eval α / (derivative F).eval α` vanishes. -/
theorem sum_roots_eval_div_derivative_eq_zero [DecidableEq K] {F R : K[X]}
    (hsplit : F.Splits) (hsep : F.Separable) (hF : 2 ≤ F.natDegree)
    (hR : R.natDegree + 2 ≤ F.natDegree) :
    ∑ α ∈ F.roots.toFinset, R.eval α / (derivative F).eval α = 0 := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hnodup : F.roots.Nodup := nodup_roots hsep
  have hcard : F.roots.toFinset.card = F.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hsplit.natDegree_eq_card_roots]
  have hFeq : F = C F.leadingCoeff * ∏ α ∈ F.roots.toFinset, (X - C α) := by
    have hprod := hsplit.eq_prod_roots
    have hset : (∏ α ∈ F.roots.toFinset, (X - C α)) =
        (F.roots.map fun α ↦ X - C α).prod := by
      rw [Finset.prod_mk, Multiset.toFinset_val, hnodup.dedup]
    rwa [← hset] at hprod
  have hlc : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hF0
  have hmain := sum_eval_div_derivative_eq_zero hlc F.roots.toFinset
    (hcard ▸ hF) (hcard ▸ hR)
  rwa [← hFeq] at hmain

/-- **Univariate Euler–Jacobi vanishing theorem over an algebraically closed field**: over an
algebraically closed field `K`, for any separable polynomial `F : K[X]` with `2 ≤ F.natDegree` and
any polynomial `R : K[X]` with `R.natDegree + 2 ≤ F.natDegree`, the sum
`∑ α ∈ F.roots.toFinset, R.eval α / (derivative F).eval α` vanishes. -/
theorem sum_roots_eval_div_derivative_eq_zero_of_isAlgClosed [IsAlgClosed K] [DecidableEq K]
    {F R : K[X]} (hsep : F.Separable) (hF : 2 ≤ F.natDegree)
    (hR : R.natDegree + 2 ≤ F.natDegree) :
    ∑ α ∈ F.roots.toFinset, R.eval α / (derivative F).eval α = 0 :=
  sum_roots_eval_div_derivative_eq_zero (IsAlgClosed.splits F) hsep hF hR

-- Positive non-vacuity witness on `S = {0, 1}` over an arbitrary field `K`.
example [DecidableEq K] :
    (0 : K) ≠ 1 ∧ ({(0 : K), 1} : Finset K).card = 2 ∧
      ∑ α ∈ ({(0 : K), 1} : Finset K),
        (1 : K[X]).eval α / (derivative (C (1 : K) * ∏ β ∈ ({(0 : K), 1} : Finset K),
          (X - C β))).eval α = 0 := by
  refine ⟨zero_ne_one, Finset.card_pair zero_ne_one, ?_⟩
  exact sum_eval_div_derivative_eq_zero one_ne_zero {(0 : K), 1}
    (by rw [Finset.card_pair zero_ne_one]) (by simp [Finset.card_pair zero_ne_one])

-- Sharpness check: the degree bound `R.natDegree + 2 ≤ S.card` is tight for `R = X`, `S = {0, 1}`.
example [DecidableEq K] :
    ∑ α ∈ ({(0 : K), 1} : Finset K),
      (X : K[X]).eval α / (derivative (C (1 : K) * ∏ β ∈ ({(0 : K), 1} : Finset K),
        (X - C β))).eval α ≠ 0 := by
  rw [Finset.sum_pair zero_ne_one]
  simp

end JacobiResidue

end Polynomial
