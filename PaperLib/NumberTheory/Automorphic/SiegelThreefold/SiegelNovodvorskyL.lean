/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelWhittakerBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelBesselModel

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Novodvorsky--Piatetski-Shapiro Zeta Integrals and Spinor $L$-Functions for $\mathrm{GSp}_4$

Textbook foundations of the Novodvorsky--Piatetski-Shapiro zeta integrals and degree-$4$ spinor
$L$-function $L(s, \pi, \mathrm{spin})$ for generic and Bessel-admitting automorphic
representations of $\mathrm{GSp}_4$: matrix spinor Euler polynomial $\det(I_4 - X A_q)$ with
palindromic duality and $W(C_2)$-invariance, exact `HasSum` evaluation of Novodvorsky's local
unramified Whittaker zeta integral reproducing $\det(I_4 - q^{-s} A_q)^{-1}$, exact `HasSum`
evaluation of Piatetski-Shapiro's local unramified Bessel zeta integral recovering
$L_q(s + 1/2, \Lambda)^{-1} L_q(s, A_q, \mathrm{spin})$, functional equation symmetry
$s \leftrightarrow 1 - s$ with root numbers $\epsilon(s, \pi)$ and local $\gamma$-factor duality,
unconditional infinite Euler product convergence and non-vanishing in the convergence half-plane
$\mathrm{Re}(s) > \theta + 1$, critical-strip zero confinement, and analytic continuation
uniqueness, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `spinorEulerPoly`, `localSpinorL`: matrix spinor Euler polynomial $\det(I_4 - X A_q)$ and local
  Euler factor $L_q(s, A_q, \mathrm{spin}) = \det(I_4 - q^{-s} A_q)^{-1}$.
* `novodvorskyZetaTerm`, `novodvorskyLocalZeta`: local unramified Novodvorsky Whittaker zeta
  integral $Z_{\mathrm{Nov}}(s, q, A_q) = \sum_{k \ge 0} W^\circ_q(A_q; k, k, k) q^{-k(s - 3/2)}$.
* `piatetskiShapiroZetaTerm`, `piatetskiShapiroLocalZeta`, `localBesselCharL`: local unramified
  Piatetski-Shapiro Bessel zeta integral $Z_{\mathrm{PS}}(s, q, A_q, \Lambda)$ and torus character
  $L$-factor $L_q(s + 1/2, \Lambda)$.
* `spinorEpsilon`, `spinorLocalGamma`, `HasSpinorFuncEq`: conductor root number
  $\epsilon(s, \pi) = \varepsilon_{1/2} N^{1/2 - s}$, local $\gamma$-factor, and global
  $s \leftrightarrow 1 - s$ functional equation.
* `partialSpinorL`, `spinorEulerTerm`, `spinorLogTerm`: partial and infinite unramified spinor
  Euler products and log-Euler series.

## Main results

* `spinorEulerPoly_eq_prod`, `spinorEulerPoly_expand`, `spinorEulerPoly_palindromic`,
  `localSpinorL_ne_zero_of_bound`, `localSpinorL_differentiableAt`.
* `hasSum_completeHomog4_mul_pow`, `novodvorskyLocalZeta_hasSum`,
  `novodvorskyLocalZeta_eq_localSpinorL`, `novodvorskyLocalZeta_weyl_invariant`.
* `piatetskiShapiroLocalZeta_hasSum`, `piatetskiShapiroLocalZeta_eq_ratio`,
  `localBesselCharL_mul_piatetskiShapiroLocalZeta`, `piatetskiShapiroLocalZeta_saitoKurokawa`.
* `spinorEpsilon_duality`, `spinorLocalGamma_duality`, `spinorFuncEq_central_vanishing_of_neg_one`,
  `spinorFuncEq_zero_symmetry`, `spinorFuncEq_nonvanishing_reflection`.
* `spinorLogTerm_summable_norm`, `spinorEulerProduct_hasProd_and_ne_zero`,
  `spinorFuncEq_zeros_in_critical_strip`, `spinorL_analyticContinuation_unique`.

## References

* M. E. Novodvorsky, *Automorphic $L$-functions for the symplectic group $\mathrm{GSp}_4$*, in
  *Automorphic Forms, Representations and $L$-Functions* (Corvallis, 1977), Proc. Sympos. Pure
  Math. **33**, Part 2, Amer. Math. Soc., 1979, 87--95.
* I. I. Piatetski-Shapiro, *$L$-functions for $\mathrm{GSp}_4$*, Pacific J. Math. **181** (1997),
  259--275.
* A. N. Andrianov, *Euler products corresponding to Siegel modular forms of genus $2$*, Russian
  Math. Surveys **29** (1974), 45--116, doi:10.1070/rm1974v029n03abeh001285.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren Math. Wiss. **286**,
  Springer, Berlin, 1987, doi:10.1007/978-3-642-70341-6.
* D. Bump, *Automorphic Forms and Representations*, Cambridge Univ. Press, 1997,
  doi:10.1017/cbo9780511609572.
* B. Roberts and R. Schmidt, *Local Newforms for $\mathrm{GSp}(4)$*, Lecture Notes in Math.
  **1918**, Springer, Berlin, 2007, doi:10.1007/978-3-540-73324-9.
* H. Jacquet and J. A. Shalika, *A non-vanishing theorem for zeta functions of $\mathrm{GL}_n$*,
  Invent. Math. **38** (1976), 1--16, doi:10.1007/bf01390166.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

open scoped Matrix

/-! ### 1. Degree-$4$ Spinor Euler Polynomial $\det(I_4 - X A_q)$ and Local Euler Factor -/

section SpinorEulerFactor

/-- Degree-$4$ spinor Euler polynomial $\det(I_4 - X A_q)$ attached to a Satake parameter $A$. -/
@[expose] def spinorEulerPoly {R : Type*} [CommRing R] (A : SatakeQuadruple R) (X : R) : R :=
  Matrix.det ((1 : Matrix (Fin 4) (Fin 4) R) - X • A.spinorMat)

/-- Factorization $\det(I_4 - X A_q) = \prod_{i = 0}^3 (1 - \alpha_i X)$ into four linear
factors. -/
theorem spinorEulerPoly_eq_prod {R : Type*} [CommRing R] (A : SatakeQuadruple R) (X : R) :
    spinorEulerPoly A X = ∏ i : Fin 4, (1 - A.spinorParam i * X) := by
  have hdiag : (1 : Matrix (Fin 4) (Fin 4) R) - X • A.spinorMat =
      Matrix.diagonal (fun i : Fin 4 ↦ 1 - A.spinorParam i * X) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [mul_comm]
    · simp [h]
  rw [spinorEulerPoly, hdiag, Matrix.det_diagonal]

/-- Normalization $\det(I_4 - 0 \cdot A_q) = 1$ at $X = 0$. -/
@[simp] theorem spinorEulerPoly_zero {R : Type*} [CommRing R] (A : SatakeQuadruple R) :
    spinorEulerPoly A 0 = 1 := by
  simp [spinorEulerPoly_eq_prod]

/-- Explicit symplectic expansion
$\det(I_4 - X A_q) = 1 - e_1 X + e_2 X^2 - \omega e_1 X^3 + \omega^2 X^4$. -/
theorem spinorEulerPoly_expand {R : Type*} [CommRing R] (A : SatakeQuadruple R) (X : R) :
    spinorEulerPoly A X = 1 - A.elemSym1 * X + A.elemSym2 * X ^ 2 -
      (A.similitude : R) * A.elemSym1 * X ^ 3 + (A.similitude : R) ^ 2 * X ^ 4 := by
  rw [spinorEulerPoly_eq_prod, A.prod_one_sub_spinorParam]

/-- **Palindromic Duality of the Spinor Euler Polynomial**: over any field $K$ and $X \neq 0$,
$\det(I_4 - X A_q) = \omega^2 X^4 \det(I_4 - X^{-1} A_q^\vee)$. -/
theorem spinorEulerPoly_palindromic {K : Type*} [Field K] (A : SatakeQuadruple K) {X : K}
    (hX : X ≠ 0) :
    spinorEulerPoly A X =
      (A.similitude : K) ^ 2 * X ^ 4 * spinorEulerPoly A.contragredient X⁻¹ := by
  rw [spinorEulerPoly_eq_prod, spinorEulerPoly_eq_prod, ← A.prod_spinorParam,
    Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_four]
  have hfac : ∀ i : Fin 4,
      A.spinorParam i * X * (1 - A.contragredient.spinorParam i * X⁻¹) =
        -(1 - A.spinorParam i * X) := fun i ↦ by
    have hi := A.contragredient_spinorParam_mul i
    have hXinv : X * X⁻¹ = 1 := mul_inv_cancel₀ hX
    linear_combination -(X * X⁻¹) * hi - hXinv
  have hprod :
      (A.spinorParam 0 * A.spinorParam 1 * A.spinorParam 2 * A.spinorParam 3) * X ^ 4 *
        ((1 - A.contragredient.spinorParam 0 * X⁻¹) *
          (1 - A.contragredient.spinorParam 1 * X⁻¹) *
          (1 - A.contragredient.spinorParam 2 * X⁻¹) *
          (1 - A.contragredient.spinorParam 3 * X⁻¹)) =
      (A.spinorParam 0 * X * (1 - A.contragredient.spinorParam 0 * X⁻¹)) *
        (A.spinorParam 1 * X * (1 - A.contragredient.spinorParam 1 * X⁻¹)) *
        (A.spinorParam 2 * X * (1 - A.contragredient.spinorParam 2 * X⁻¹)) *
        (A.spinorParam 3 * X * (1 - A.contragredient.spinorParam 3 * X⁻¹)) := by ring
  rw [hprod, hfac 0, hfac 1, hfac 2, hfac 3]; ring

/-- $W(C_2)$-invariance of the spinor Euler polynomial under $s_1$ and $s_2$. -/
theorem spinorEulerPoly_weyl_invariant {R : Type*} [CommRing R] (A : SatakeQuadruple R) (X : R) :
    spinorEulerPoly A.reflS1 X = spinorEulerPoly A X ∧
      spinorEulerPoly A.reflS2 X = spinorEulerPoly A X := by
  constructor
  · rw [spinorEulerPoly_eq_prod, spinorEulerPoly_eq_prod, A.spinorParam_reflS1,
      Fin.prod_univ_four, Fin.prod_univ_four]; dsimp only [Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  · rw [spinorEulerPoly_eq_prod, spinorEulerPoly_eq_prod, A.spinorParam_reflS2,
      Fin.prod_univ_four, Fin.prod_univ_four]; dsimp only [Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Non-vanishing of $\det(I_4 - X A_q)$ whenever $\|\alpha_i X\| < 1$ for all $i$. -/
theorem spinorEulerPoly_ne_zero_of_norm_lt_one (A : SatakeQuadruple ℂ) {X : ℂ}
    (hX : ∀ i : Fin 4, ‖A.spinorParam i * X‖ < 1) : spinorEulerPoly A X ≠ 0 := by
  rw [spinorEulerPoly_eq_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i _ hzero ↦ ?_
  have heq : A.spinorParam i * X = 1 := (sub_eq_zero.mp hzero).symm
  have hlt := hX i
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Local degree-$4$ spinor Euler factor $L_q(s, A_q, \mathrm{spin}) =
\det(I_4 - q^{-s} A_q)^{-1}$. -/
@[expose] noncomputable def localSpinorL (q : ℝ) (A : SatakeQuadruple ℂ) (s : ℂ) : ℂ :=
  (spinorEulerPoly A ((q : ℂ) ^ (-s)))⁻¹

private lemma norm_cpow_neg_eq {q : ℝ} (hq : 0 < q) (s : ℂ) :
    ‖(q : ℂ) ^ (-s)‖ = q ^ (-s.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq]; simp

/-- Under $q > 1$ and the Satake bound $\|\alpha_i\| \le q^\theta$, every point in the half-plane
$\mathrm{Re}(s) > \theta$ satisfies $\|\alpha_i q^{-s}\| \le q^{\theta - \mathrm{Re}(s)} < 1$. -/
theorem norm_spinorParam_mul_cpow_lt_one {q θ : ℝ} (hq : 1 < q) {A : SatakeQuadruple ℂ}
    (hbd : ∀ i : Fin 4, ‖A.spinorParam i‖ ≤ q ^ θ) {s : ℂ} (hs : θ < s.re) (i : Fin 4) :
    ‖A.spinorParam i * (q : ℂ) ^ (-s)‖ < 1 := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  rw [norm_mul, norm_cpow_neg_eq hq0]
  calc ‖A.spinorParam i‖ * q ^ (-s.re)
      ≤ q ^ θ * q ^ (-s.re) := mul_le_mul_of_nonneg_right (hbd i) (Real.rpow_nonneg hq0.le _)
    _ = q ^ (θ + -s.re) := (Real.rpow_add hq0 _ _).symm
    _ < q ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hq (by linarith)
    _ = 1 := Real.rpow_zero q

/-- Non-vanishing of the local spinor Euler factor $L_q(s, A_q, \mathrm{spin})$ in the
convergence half-plane $\mathrm{Re}(s) > \theta$. -/
theorem localSpinorL_ne_zero_of_bound {q θ : ℝ} (hq : 1 < q) {A : SatakeQuadruple ℂ}
    (hbd : ∀ i : Fin 4, ‖A.spinorParam i‖ ≤ q ^ θ) {s : ℂ} (hs : θ < s.re) :
    localSpinorL q A s ≠ 0 :=
  inv_ne_zero
    (spinorEulerPoly_ne_zero_of_norm_lt_one A (norm_spinorParam_mul_cpow_lt_one hq hbd hs))

/-- Complex differentiability (holomorphicity) of $s \mapsto L_q(s, A_q, \mathrm{spin})$ on the
open half-plane $\{\mathrm{Re}(s) > \theta\}$. -/
@[fun_prop]
theorem localSpinorL_differentiableAt {q θ : ℝ} (hq : 1 < q) {A : SatakeQuadruple ℂ}
    (hbd : ∀ i : Fin 4, ‖A.spinorParam i‖ ≤ q ^ θ) {s : ℂ} (hs : θ < s.re) :
    DifferentiableAt ℂ (localSpinorL q A) s := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one hq))
  have hcpow : DifferentiableAt ℂ (fun z : ℂ ↦ (q : ℂ) ^ (-z)) s :=
    DifferentiableAt.const_cpow (differentiableAt_id.neg) (Or.inl hq0)
  have hpoly : DifferentiableAt ℂ (fun z : ℂ ↦ spinorEulerPoly A ((q : ℂ) ^ (-z))) s := by
    have heq : (fun z : ℂ ↦ spinorEulerPoly A ((q : ℂ) ^ (-z))) =
        fun z ↦ ∏ i : Fin 4, (1 - A.spinorParam i * (q : ℂ) ^ (-z)) := by
      funext z; exact spinorEulerPoly_eq_prod A _
    rw [heq]
    refine DifferentiableAt.fun_finsetProd fun i _ ↦ ?_
    exact (differentiableAt_const 1).sub ((differentiableAt_const _).mul hcpow)
  exact hpoly.inv
    (spinorEulerPoly_ne_zero_of_norm_lt_one A (norm_spinorParam_mul_cpow_lt_one hq hbd hs))

end SpinorEulerFactor

/-! ### 2. Novodvorsky Local Unramified Whittaker Zeta Integral -/

section NovodvorskyZeta

/-- The $k$-th summand $W^\circ_q(A; k, k, k) \, q^{-k(s - 3/2)}$ of the local unramified
Novodvorsky zeta integral for $\mathrm{GSp}_4$. -/
@[expose] noncomputable def novodvorskyZetaTerm (q : ℝ) (A : SatakeQuadruple ℂ) (s : ℂ)
    (k : ℕ) : ℂ :=
  casselmanShalikaWhittaker q A (WhittakerCoweight.spinSlice k) *
    ((q : ℂ) ^ (-(k : ℂ) * (s - 3 / 2)))

/-- Local unramified Novodvorsky zeta integral
$Z_{\mathrm{Nov}}(s, q, A) = \sum_{k = 0}^\infty W^\circ_q(A; k, k, k)\, q^{-k(s - 3/2)}$. -/
@[expose] noncomputable def novodvorskyLocalZeta (q : ℝ) (A : SatakeQuadruple ℂ)
    (s : ℂ) : ℂ :=
  ∑' k : ℕ, novodvorskyZetaTerm q A s k

private lemma cpow_rpow_cancel_spin {q : ℝ} (hq : 0 < q) (s : ℂ) (k : ℕ) :
    (Real.rpow q (-(3 * (k : ℝ)) / 2) : ℂ) * (q : ℂ) ^ (-(k : ℂ) * (s - 3 / 2)) =
      ((q : ℂ) ^ (-s)) ^ k := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq)
  change ((q ^ (-(3 * (k : ℝ)) / 2) : ℝ) : ℂ) * _ = _
  rw [Complex.ofReal_cpow hq.le, ← Complex.cpow_add _ _ hq0, ← Complex.cpow_nat_mul]
  congr 1; push_cast; ring

/-- Exact modular-character cancellation in Novodvorsky's local zeta summand:
$W^\circ_q(A; k, k, k) q^{-k(s - 3/2)} = h_k(\vec{\alpha}) (q^{-s})^k$. -/
theorem novodvorskyZetaTerm_eq {q : ℝ} (hq : 0 < q) (A : SatakeQuadruple ℂ) (s : ℂ)
    (k : ℕ) :
    novodvorskyZetaTerm q A s k = completeHomog4 A.spinorParam k * ((q : ℂ) ^ (-s)) ^ k := by
  unfold novodvorskyZetaTerm
  rw [casselmanShalika_spin_slice, mul_right_comm, cpow_rpow_cancel_spin hq s k, mul_comm]

/-- **Universal $4$-Fold Cauchy-Product Generating Identity**: whenever $\|\alpha_i X\| < 1$ for
all $i \in \mathrm{Fin}\, 4$, the series $\sum_{k = 0}^\infty h_k(\vec{\alpha}) X^k$ converges
absolutely and evaluates to $\prod_{i = 0}^3 (1 - \alpha_i X)^{-1}$. -/
theorem hasSum_completeHomog4_mul_pow (α : Fin 4 → ℂ) {X : ℂ}
    (hX : ∀ i : Fin 4, ‖α i * X‖ < 1) :
    Summable (fun k : ℕ ↦ ‖completeHomog4 α k * X ^ k‖) ∧
      HasSum (fun k : ℕ ↦ completeHomog4 α k * X ^ k)
        (∏ i : Fin 4, (1 - α i * X)⁻¹) := by
  have hg : ∀ i : Fin 4, HasSum (fun k : ℕ ↦ (α i * X) ^ k) (1 - α i * X)⁻¹ :=
    fun i ↦ hasSum_geometric_of_norm_lt_one (hX i)
  have hsn : ∀ i : Fin 4, Summable (fun k : ℕ ↦ ‖(α i * X) ^ k‖) := fun i ↦ by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hX i)
  have h01_norm := summable_norm_sum_mul_range_of_summable_norm (hsn 0) (hsn 1)
  have h23_norm := summable_norm_sum_mul_range_of_summable_norm (hsn 2) (hsn 3)
  have h01_sum := hasSum_sum_range_mul_of_summable_norm (hsn 0) (hsn 1)
  have h23_sum := hasSum_sum_range_mul_of_summable_norm (hsn 2) (hsn 3)
  rw [(hg 0).tsum_eq, (hg 1).tsum_eq] at h01_sum
  rw [(hg 2).tsum_eq, (hg 3).tsum_eq] at h23_sum
  have hall_norm := summable_norm_sum_mul_range_of_summable_norm h01_norm h23_norm
  have hall_sum := hasSum_sum_range_mul_of_summable_norm h01_norm h23_norm
  rw [h01_sum.tsum_eq, h23_sum.tsum_eq] at hall_sum
  have hfun : (fun k : ℕ ↦ completeHomog4 α k * X ^ k) =
      fun k ↦ ∑ j ∈ Finset.range (k + 1),
        (∑ m ∈ Finset.range (j + 1), (α 0 * X) ^ m * (α 1 * X) ^ (j - m)) *
          (∑ m ∈ Finset.range (k - j + 1), (α 2 * X) ^ m * (α 3 * X) ^ (k - j - m)) := by
    funext k; exact completeHomog4_mul_pow_eq_sum α X k
  have hfun_norm : (fun k : ℕ ↦ ‖completeHomog4 α k * X ^ k‖) =
      fun k ↦ ‖∑ j ∈ Finset.range (k + 1),
        (∑ m ∈ Finset.range (j + 1), (α 0 * X) ^ m * (α 1 * X) ^ (j - m)) *
          (∑ m ∈ Finset.range (k - j + 1),
            (α 2 * X) ^ m * (α 3 * X) ^ (k - j - m))‖ := by
    funext k; rw [congrFun hfun k]
  have hprod :
      (1 - α 0 * X)⁻¹ * (1 - α 1 * X)⁻¹ * ((1 - α 2 * X)⁻¹ * (1 - α 3 * X)⁻¹) =
        ∏ i : Fin 4, (1 - α i * X)⁻¹ := by
    rw [Fin.prod_univ_four]; ring
  rw [hfun_norm, hfun, ← hprod]
  exact ⟨hall_norm, hall_sum⟩

/-- **Novodvorsky Unramified Local Zeta Integral Theorem**: for $q > 1$, Satake bound
$\|\alpha_i\| \le q^\theta$, and $\mathrm{Re}(s) > \theta$, Novodvorsky's local zeta integral
converges absolutely and reproduces the degree-$4$ spinor Euler factor
$\det(I_4 - q^{-s} A_q)^{-1}$. -/
theorem novodvorskyLocalZeta_hasSum {q θ : ℝ} (hq : 1 < q) {A : SatakeQuadruple ℂ}
    (hbd : ∀ i : Fin 4, ‖A.spinorParam i‖ ≤ q ^ θ) {s : ℂ} (hs : θ < s.re) :
    Summable (fun k : ℕ ↦ ‖novodvorskyZetaTerm q A s k‖) ∧
      HasSum (novodvorskyZetaTerm q A s) (localSpinorL q A s) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hX := norm_spinorParam_mul_cpow_lt_one hq hbd hs
  have hmain := hasSum_completeHomog4_mul_pow A.spinorParam hX
  have hfun : novodvorskyZetaTerm q A s =
      fun k : ℕ ↦ completeHomog4 A.spinorParam k * ((q : ℂ) ^ (-s)) ^ k := by
    funext k; exact novodvorskyZetaTerm_eq hq0 A s k
  have hL : ∏ i : Fin 4, (1 - A.spinorParam i * (q : ℂ) ^ (-s))⁻¹ = localSpinorL q A s := by
    unfold localSpinorL; rw [spinorEulerPoly_eq_prod, Finset.prod_inv_distrib]
  rw [hfun, ← hL]; exact hmain

/-- Direct `tsum` evaluation $Z_{\mathrm{Nov}}(s, q, A_q) = \det(I_4 - q^{-s} A_q)^{-1}$. -/
theorem novodvorskyLocalZeta_eq_localSpinorL {q θ : ℝ} (hq : 1 < q) {A : SatakeQuadruple ℂ}
    (hbd : ∀ i : Fin 4, ‖A.spinorParam i‖ ≤ q ^ θ) {s : ℂ} (hs : θ < s.re) :
    novodvorskyLocalZeta q A s =
      (Matrix.det ((1 : Matrix (Fin 4) (Fin 4) ℂ) - ((q : ℂ) ^ (-s)) • A.spinorMat))⁻¹ :=
  (novodvorskyLocalZeta_hasSum hq hbd hs).2.tsum_eq

/-- $W(C_2)$-invariance of the local Novodvorsky zeta integral under $s_1$ and $s_2$. -/
theorem novodvorskyLocalZeta_weyl_invariant (q : ℝ) (A : SatakeQuadruple ℂ) (s : ℂ) :
    novodvorskyLocalZeta q A.reflS1 s = novodvorskyLocalZeta q A s ∧
      novodvorskyLocalZeta q A.reflS2 s = novodvorskyLocalZeta q A s := by
  constructor
  · unfold novodvorskyLocalZeta; congr 1; funext k; unfold novodvorskyZetaTerm
    rw [(casselmanShalika_weyl_invariant q A _).1]
  · unfold novodvorskyLocalZeta; congr 1; funext k; unfold novodvorskyZetaTerm
    rw [(casselmanShalika_weyl_invariant q A _).2]

end NovodvorskyZeta

/-! ### 3. Piatetski-Shapiro Local Unramified Bessel Zeta Integral -/

section PiatetskiShapiroZeta

/-- The $\ell$-th summand $B^\circ(q, A, \Lambda; \ell) q^{-\ell(s - 3/2)}$ of the local
unramified Piatetski-Shapiro Bessel zeta integral. -/
@[expose] noncomputable def piatetskiShapiroZetaTerm (q : ℝ) (A : SatakeQuadruple ℂ)
    (st : BesselSplitType) (s : ℂ) (ℓ : ℕ) : ℂ :=
  suganoSphericalBessel q A st ℓ * ((q : ℂ) ^ (-(ℓ : ℂ) * (s - 3 / 2)))

/-- Local unramified Piatetski-Shapiro Bessel zeta integral
$Z_{\mathrm{PS}}(s, q, A, \Lambda) = \sum_{\ell = 0}^\infty B^\circ(q, A, \Lambda; \ell)\,
q^{-\ell(s - 3/2)}$. -/
@[expose] noncomputable def piatetskiShapiroLocalZeta (q : ℝ) (A : SatakeQuadruple ℂ)
    (st : BesselSplitType) (s : ℂ) : ℂ :=
  ∑' ℓ : ℕ, piatetskiShapiroZetaTerm q A st s ℓ

/-- Local degree-$2$ quadratic-torus $L$-factor $L_q(s + 1/2, \Lambda) = H_\Lambda(q^{-s})^{-1}$.
-/
@[expose] noncomputable def localBesselCharL (q : ℝ) (st : BesselSplitType) (s : ℂ) : ℂ :=
  (suganoNumerator q st ((q : ℂ) ^ (-s)))⁻¹

private lemma hasSum_shift1 {f : ℕ → ℂ} {L : ℂ} (hf : HasSum f L) :
    HasSum (fun n : ℕ ↦ if 1 ≤ n then f (n - 1) else 0) L := by
  rw [← hasSum_nat_add_iff' 1]
  have hhead : ∑ i ∈ Finset.range 1, (if 1 ≤ i then f (i - 1) else 0) = 0 := by simp
  have htail : (fun n : ℕ ↦ if 1 ≤ n + 1 then f (n + 1 - 1) else 0) = f := by
    funext n; simp
  rw [hhead, sub_zero, htail]; exact hf

private lemma hasSum_shift2 {f : ℕ → ℂ} {L : ℂ} (hf : HasSum f L) :
    HasSum (fun n : ℕ ↦ if 2 ≤ n then f (n - 2) else 0) L := by
  rw [← hasSum_nat_add_iff' 2]
  have hhead : ∑ i ∈ Finset.range 2, (if 2 ≤ i then f (i - 2) else 0) = 0 := by
    simp [Finset.sum_range_succ]
  have htail : (fun n : ℕ ↦ if 2 ≤ n + 2 then f (n + 2 - 2) else 0) = f := by
    funext n; simp
  rw [hhead, sub_zero, htail]; exact hf

/-- **Piatetski-Shapiro Unramified Bessel Zeta Integral Theorem**: for $q > 1$, Satake bound
$\|\alpha_i\| \le q^\theta$, and $\mathrm{Re}(s) > \theta$, the Bessel zeta integral evaluates
exactly to $H_\Lambda(q^{-s}) \det(I_4 - q^{-s} A_q)^{-1}$. -/
theorem piatetskiShapiroLocalZeta_hasSum {q θ : ℝ} (hq : 1 < q) {A : SatakeQuadruple ℂ}
    (hbd : ∀ i : Fin 4, ‖A.spinorParam i‖ ≤ q ^ θ) (st : BesselSplitType) {s : ℂ}
    (hs : θ < s.re) :
    HasSum (piatetskiShapiroZetaTerm q A st s)
      (suganoNumerator q st ((q : ℂ) ^ (-s)) * localSpinorL q A s) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  set X : ℂ := (q : ℂ) ^ (-s)
  have h0 : HasSum (fun n : ℕ ↦ completeHomog4 A.spinorParam n * X ^ n)
      (localSpinorL q A s) := by
    have hnov := (novodvorskyLocalZeta_hasSum hq hbd hs).2
    have hfun : novodvorskyZetaTerm q A s =
        fun n : ℕ ↦ completeHomog4 A.spinorParam n * X ^ n := by
      funext n; exact novodvorskyZetaTerm_eq hq0 A s n
    rwa [hfun] at hnov
  have h1 : HasSum (fun n : ℕ ↦ suganoC1 q st *
      completeHomog4Z A.spinorParam ((n : ℤ) - 1) * X ^ n)
      (suganoC1 q st * X * localSpinorL q A s) := by
    have hs1 := (hasSum_shift1 h0).mul_left (suganoC1 q st * X)
    refine hs1.congr_fun fun n ↦ ?_
    by_cases hn : 1 ≤ n
    · have hnn : (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
      have hto : ((n : ℤ) - 1).toNat = n - 1 := by omega
      simp only [hn, ↓reduceIte]
      rw [completeHomog4Z_of_nonneg _ hnn, hto,
        show X ^ n = X * X ^ (n - 1) by rw [← pow_succ', Nat.sub_add_cancel hn]]; ring
    · have hnn : (n : ℤ) - 1 < 0 := by omega
      simp only [hn, ↓reduceIte]; rw [completeHomog4Z_of_neg _ hnn]; ring
  have h2 : HasSum (fun n : ℕ ↦ suganoC2 q st *
      completeHomog4Z A.spinorParam ((n : ℤ) - 2) * X ^ n)
      (suganoC2 q st * X ^ 2 * localSpinorL q A s) := by
    have hs2 := (hasSum_shift2 h0).mul_left (suganoC2 q st * X ^ 2)
    refine hs2.congr_fun fun n ↦ ?_
    by_cases hn : 2 ≤ n
    · have hnn : (0 : ℤ) ≤ (n : ℤ) - 2 := by omega
      have hto : ((n : ℤ) - 2).toNat = n - 2 := by omega
      simp only [hn, ↓reduceIte]
      rw [completeHomog4Z_of_nonneg _ hnn, hto,
        show X ^ n = X ^ 2 * X ^ (n - 2) by rw [← pow_add, Nat.add_sub_of_le hn]]; ring
    · have hnn : (n : ℤ) - 2 < 0 := by omega
      simp only [hn, ↓reduceIte]; rw [completeHomog4Z_of_neg _ hnn]; ring
  have hcomb := (h0.sub h1).add h2
  have hval : localSpinorL q A s - suganoC1 q st * X * localSpinorL q A s +
      suganoC2 q st * X ^ 2 * localSpinorL q A s =
      suganoNumerator q st X * localSpinorL q A s :=
    (suganoNumerator_mul q st X (localSpinorL q A s)).symm
  rw [hval] at hcomb
  refine hcomb.congr_fun fun ℓ ↦ ?_
  unfold piatetskiShapiroZetaTerm
  rw [suganoSphericalBessel_mul_scale, cpow_rpow_cancel_spin hq0 s ℓ]; ring

/-- **Generic-vs-Bessel Local Zeta Ratio**: $Z_{\mathrm{PS}}(s, q, A, \Lambda) =
H_\Lambda(q^{-s}) Z_{\mathrm{Nov}}(s, q, A)$. -/
theorem piatetskiShapiroLocalZeta_eq_ratio {q θ : ℝ} (hq : 1 < q) {A : SatakeQuadruple ℂ}
    (hbd : ∀ i : Fin 4, ‖A.spinorParam i‖ ≤ q ^ θ) (st : BesselSplitType) {s : ℂ}
    (hs : θ < s.re) :
    piatetskiShapiroLocalZeta q A st s =
      suganoNumerator q st ((q : ℂ) ^ (-s)) * novodvorskyLocalZeta q A s := by
  unfold piatetskiShapiroLocalZeta novodvorskyLocalZeta
  rw [(piatetskiShapiroLocalZeta_hasSum hq hbd st hs).tsum_eq,
    (novodvorskyLocalZeta_hasSum hq hbd hs).2.tsum_eq]

/-- **Spinor Euler Factor Recovery from the Bessel Zeta Integral**: multiplying by
$L_q(s + 1/2, \Lambda) = H_\Lambda(q^{-s})^{-1}$ recovers the exact degree-$4$ spinor Euler
factor $\det(I_4 - q^{-s} A_q)^{-1}$. -/
theorem localBesselCharL_mul_piatetskiShapiroLocalZeta {q θ : ℝ} (hq : 1 < q)
    {A : SatakeQuadruple ℂ} (hbd : ∀ i : Fin 4, ‖A.spinorParam i‖ ≤ q ^ θ)
    (st : BesselSplitType) {s : ℂ} (hs : θ < s.re)
    (hH : suganoNumerator q st ((q : ℂ) ^ (-s)) ≠ 0) :
    localBesselCharL q st s * piatetskiShapiroLocalZeta q A st s = localSpinorL q A s := by
  unfold piatetskiShapiroLocalZeta localBesselCharL
  rw [(piatetskiShapiroLocalZeta_hasSum hq hbd st hs).tsum_eq,
    ← mul_assoc, inv_mul_cancel₀ hH, one_mul]

/-- **Saito--Kurokawa Bessel Zeta Cancellation**: when $A$ has a CAP eigenvalue
$\alpha_3 = q^{-1/2}$ and $\Lambda = 1$, the factor $(1 - q^{-1/2 - s})$ cancels cleanly in
$Z_{\mathrm{PS}}(s, q, A, 1)$ across all three local splitting types. -/
theorem piatetskiShapiroLocalZeta_saitoKurokawa {q θ : ℝ} (hq : 1 < q) {A : SatakeQuadruple ℂ}
    (hbd : ∀ i : Fin 4, ‖A.spinorParam i‖ ≤ q ^ θ)
    (hcap : A.spinorParam 3 = (Real.rpow q (-(1 : ℝ) / 2) : ℂ)) {s : ℂ} (hs : θ < s.re) :
    let X : ℂ := (q : ℂ) ^ (-s)
    let D3 : ℂ := (1 - A.spinorParam 0 * X) * (1 - A.spinorParam 1 * X) *
      (1 - A.spinorParam 2 * X)
    piatetskiShapiroLocalZeta q A (.split 1 1) s =
        (1 - (Real.rpow q (-(1 : ℝ) / 2) : ℂ) * X) / D3 ∧
      piatetskiShapiroLocalZeta q A (.ramified 1) s = 1 / D3 ∧
      piatetskiShapiroLocalZeta q A (.inert 1) s =
        (1 + (Real.rpow q (-(1 : ℝ) / 2) : ℂ) * X) / D3 := by
  intro X D3
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hne3 : 1 - (Real.rpow q (-(1 : ℝ) / 2) : ℂ) * X ≠ 0 := by
    have hlt := norm_spinorParam_mul_cpow_lt_one hq hbd hs 3
    rw [hcap] at hlt
    intro hz; have heq : (Real.rpow q (-(1 : ℝ) / 2) : ℂ) * X = 1 := (sub_eq_zero.mp hz).symm
    rw [heq, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hL : localSpinorL q A s = (D3 * (1 - (Real.rpow q (-(1 : ℝ) / 2) : ℂ) * X))⁻¹ := by
    unfold localSpinorL; rw [spinorEulerPoly_eq_prod, Fin.prod_univ_four, hcap]
  have htriv := suganoNumerator_trivial hq0 X
  have hcancel : ∀ b : ℂ,
      (1 - (Real.rpow q (-(1 : ℝ) / 2) : ℂ) * X) * b *
        (D3 * (1 - (Real.rpow q (-(1 : ℝ) / 2) : ℂ) * X))⁻¹ = b / D3 := fun b ↦ by
    set a : ℂ := 1 - (Real.rpow q (-(1 : ℝ) / 2) : ℂ) * X
    rw [mul_inv, div_eq_mul_inv]
    calc a * b * (D3⁻¹ * a⁻¹) = b * (a * a⁻¹) * D3⁻¹ := by ring
      _ = b * D3⁻¹ := by rw [mul_inv_cancel₀ hne3, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · unfold piatetskiShapiroLocalZeta
    rw [(piatetskiShapiroLocalZeta_hasSum hq hbd (.split 1 1) hs).tsum_eq, hL, htriv.1, hcancel]
  · unfold piatetskiShapiroLocalZeta
    rw [(piatetskiShapiroLocalZeta_hasSum hq hbd (.ramified 1) hs).tsum_eq, hL, htriv.2.1, hcancel]
    simp
  · unfold piatetskiShapiroLocalZeta
    rw [(piatetskiShapiroLocalZeta_hasSum hq hbd (.inert 1) hs).tsum_eq, hL, htriv.2.2, hcancel]

end PiatetskiShapiroZeta

/-! ### 4. Functional Equation Symmetry $s \leftrightarrow 1 - s$ and Root Numbers -/

section FunctionalEquation

/-- Global or local root number function $\epsilon(s, \pi) = \varepsilon_{1/2} N^{1/2 - s}$
with central sign/root number $\varepsilon_{1/2} \in \mathbb{C}^\times$ and conductor $N > 0$. -/
@[expose] noncomputable def spinorEpsilon (epsHalf : ℂ) (N : ℝ) (s : ℂ) : ℂ :=
  epsHalf * ((N : ℂ) ^ ((1 / 2 : ℂ) - s))

/-- Central value $\epsilon(1/2, \pi) = \varepsilon_{1/2}$ for $N > 0$. -/
theorem spinorEpsilon_half (epsHalf : ℂ) (N : ℝ) :
    spinorEpsilon epsHalf N (1 / 2) = epsHalf := by
  simp [spinorEpsilon]

/-- **Root-Number Involution Law**: if $\varepsilon_{1/2} \varepsilon_{1/2}^\vee = 1$ and $N > 0$,
then $\epsilon(s, \pi)\, \epsilon(1 - s, \pi^\vee) = 1$ for every $s \in \mathbb{C}$. -/
theorem spinorEpsilon_duality {epsHalf epsDual : ℂ} (heps : epsHalf * epsDual = 1)
    {N : ℝ} (hN : 0 < N) (s : ℂ) :
    spinorEpsilon epsHalf N s * spinorEpsilon epsDual N (1 - s) = 1 := by
  have hN0 : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hN)
  unfold spinorEpsilon
  calc epsHalf * (N : ℂ) ^ ((1 / 2 : ℂ) - s) * (epsDual * (N : ℂ) ^ ((1 / 2 : ℂ) - (1 - s)))
      = (epsHalf * epsDual) * ((N : ℂ) ^ ((1 / 2 : ℂ) - s) *
          (N : ℂ) ^ ((1 / 2 : ℂ) - (1 - s))) := by ring
    _ = 1 * (N : ℂ) ^ (((1 / 2 : ℂ) - s) + ((1 / 2 : ℂ) - (1 - s))) := by
        rw [heps, ← Complex.cpow_add _ _ hN0]
    _ = 1 := by
        rw [show ((1 / 2 : ℂ) - s) + ((1 / 2 : ℂ) - (1 - s)) = 0 by ring,
          Complex.cpow_zero, mul_one]

/-- Non-vanishing of $\epsilon(s, \pi)$ for every $s \in \mathbb{C}$ when $\varepsilon_{1/2} \neq 0$
and $N > 0$. -/
theorem spinorEpsilon_ne_zero {epsHalf : ℂ} (heps : epsHalf ≠ 0) {N : ℝ} (hN : 0 < N)
    (s : ℂ) :
    spinorEpsilon epsHalf N s ≠ 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hN)
  exact mul_ne_zero heps (by
    rw [Complex.cpow_def_of_ne_zero hN0]; exact Complex.exp_ne_zero _)

/-- Entire differentiability of $s \mapsto \epsilon(s, \pi)$ on $\mathbb{C}$ for $N > 0$. -/
@[fun_prop] theorem spinorEpsilon_differentiable (epsHalf : ℂ) {N : ℝ} (hN : 0 < N) :
    Differentiable ℂ (spinorEpsilon epsHalf N) := fun s ↦ by
  have hN0 : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hN)
  exact (differentiableAt_const epsHalf).mul
    (DifferentiableAt.const_cpow ((differentiableAt_const _).sub differentiableAt_id) (Or.inl hN0))

/-- Local Novodvorsky--Piatetski-Shapiro $\gamma$-factor
$\gamma_v(s, \pi_v) = \epsilon_v(s, \pi_v)\, L_v(1 - s, \pi_v^\vee) / L_v(s, \pi_v)$. -/
@[expose] noncomputable def spinorLocalGamma (eps L Ldual : ℂ → ℂ) (s : ℂ) : ℂ :=
  eps s * Ldual (1 - s) / L s

/-- **Local $\gamma$-Factor Involution Law**: whenever $\epsilon(s) \epsilon^\vee(1 - s) = 1$ and
$L(s), L^\vee(1 - s) \neq 0$, $\gamma(s, \pi)\, \gamma(1 - s, \pi^\vee) = 1$. -/
theorem spinorLocalGamma_duality {eps epsDual L Ldual : ℂ → ℂ} {s : ℂ}
    (heps : eps s * epsDual (1 - s) = 1) (hL : L s ≠ 0) (hLd : Ldual (1 - s) ≠ 0) :
    spinorLocalGamma eps L Ldual s * spinorLocalGamma epsDual Ldual L (1 - s) = 1 := by
  unfold spinorLocalGamma
  rw [show (1 : ℂ) - (1 - s) = s by ring]
  field_simp [hL, hLd]; exact heps

/-- Global functional equation predicate $\Lambda(s, \pi) = \epsilon(s, \pi)\,
\Lambda(1 - s, \pi^\vee)$ for the completed spinor $L$-function. -/
@[expose] def HasSpinorFuncEq (Λ Λdual : ℂ → ℂ) (epsHalf : ℂ) (N : ℝ) : Prop :=
  ∀ s : ℂ, Λ s = spinorEpsilon epsHalf N s * Λdual (1 - s)

/-- **Double-Reflection Consistency**: a dual pair of functional equations
$\Lambda(s) = \epsilon(s) \Lambda^\vee(1 - s)$ and
$\Lambda^\vee(s) = \epsilon^\vee(s) \Lambda(1 - s)$ is consistent at every non-vanishing point
only when $\varepsilon_{1/2} \varepsilon_{1/2}^\vee = 1$. -/
theorem spinorFuncEq_double_reflection {Λ Λdual : ℂ → ℂ} {epsHalf epsDual : ℂ} {N : ℝ}
    (hN : 0 < N) (hfe : HasSpinorFuncEq Λ Λdual epsHalf N)
    (hfed : HasSpinorFuncEq Λdual Λ epsDual N) {s : ℂ} (hs : Λ s ≠ 0) :
    epsHalf * epsDual = 1 := by
  have h1 := hfe s
  have h2 := hfed (1 - s)
  rw [show (1 : ℂ) - (1 - s) = s by ring] at h2
  rw [h2] at h1
  have hN0 : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hN)
  have hmul : spinorEpsilon epsHalf N s * spinorEpsilon epsDual N (1 - s) = epsHalf * epsDual := by
    unfold spinorEpsilon
    calc epsHalf * (N : ℂ) ^ ((1 / 2 : ℂ) - s) *
            (epsDual * (N : ℂ) ^ ((1 / 2 : ℂ) - (1 - s)))
        = (epsHalf * epsDual) * ((N : ℂ) ^ ((1 / 2 : ℂ) - s) *
            (N : ℂ) ^ ((1 / 2 : ℂ) - (1 - s))) := by ring
      _ = (epsHalf * epsDual) * (N : ℂ) ^ (((1 / 2 : ℂ) - s) + ((1 / 2 : ℂ) - (1 - s))) := by
          rw [← Complex.cpow_add _ _ hN0]
      _ = epsHalf * epsDual := by
          rw [show ((1 / 2 : ℂ) - s) + ((1 / 2 : ℂ) - (1 - s)) = 0 by ring,
            Complex.cpow_zero, mul_one]
  rw [← mul_assoc, hmul] at h1
  have h3 : (epsHalf * epsDual - 1) * Λ s = 0 := by linear_combination -h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hs)

/-- **Forced Central Vanishing for Odd Root Number**: for a self-dual completed spinor
$L$-function ($\Lambda^\vee = \Lambda$) with central sign $\epsilon(1/2, \pi) = -1$, we have
$\Lambda(1/2) = 0$. -/
theorem spinorFuncEq_central_vanishing_of_neg_one {Λ : ℂ → ℂ} {N : ℝ}
    (hfe : HasSpinorFuncEq Λ Λ (-1) N) : Λ (1 / 2) = 0 := by
  have h := hfe (1 / 2)
  rw [spinorEpsilon_half, show (1 : ℂ) - 1 / 2 = 1 / 2 by ring] at h
  have h2 : (2 : ℂ) * Λ (1 / 2) = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Zero Symmetry Across the Critical Line $\mathrm{Re}(s) = 1/2$**: when
$\varepsilon_{1/2} \neq 0$ and $N > 0$, $\Lambda(s) = 0 \iff \Lambda^\vee(1 - s) = 0$. -/
theorem spinorFuncEq_zero_symmetry {Λ Λdual : ℂ → ℂ} {epsHalf : ℂ} {N : ℝ}
    (heps : epsHalf ≠ 0) (hN : 0 < N) (hfe : HasSpinorFuncEq Λ Λdual epsHalf N) (s : ℂ) :
    Λ s = 0 ↔ Λdual (1 - s) = 0 := by
  rw [hfe s, mul_eq_zero, or_iff_right_iff_imp]
  intro h0; exact False.elim (spinorEpsilon_ne_zero heps hN s h0)

/-- **Non-Vanishing Reflection**: $\Lambda^\vee(1 - s) \neq 0$ forces $\Lambda(s) \neq 0$. -/
theorem spinorFuncEq_nonvanishing_reflection {Λ Λdual : ℂ → ℂ} {epsHalf : ℂ} {N : ℝ}
    (heps : epsHalf ≠ 0) (hN : 0 < N) (hfe : HasSpinorFuncEq Λ Λdual epsHalf N) {s : ℂ}
    (h : Λdual (1 - s) ≠ 0) : Λ s ≠ 0 := by
  intro hz; exact h ((spinorFuncEq_zero_symmetry heps hN hfe s).mp hz)

end FunctionalEquation

/-! ### 5. Infinite Spinor Euler Products, Non-Vanishing, and Analytic Continuation Structure -/

section GlobalEulerProductAndContinuation

/-- Partial spinor Euler product $L_S(s, A, \mathrm{spin}) = \prod_{p \in S} L_p(s, A_p,
\mathrm{spin})$ over a finite set $S$ of unramified primes. -/
@[expose] noncomputable def partialSpinorL (S : Finset ℕ) (A : ℕ → SatakeQuadruple ℂ)
    (s : ℂ) : ℂ :=
  ∏ p ∈ S, localSpinorL p (A p) s

/-- Empty partial spinor Euler product equals $1$. -/
@[simp] theorem partialSpinorL_empty (A : ℕ → SatakeQuadruple ℂ) (s : ℂ) :
    partialSpinorL ∅ A s = 1 := by
  simp [partialSpinorL]

/-- Non-vanishing and complex differentiability of every finite partial spinor Euler product
$L_S(s)$ on $\{\mathrm{Re}(s) > \theta\}$. -/
theorem partialSpinorL_ne_zero_and_differentiableAt (S : Finset ℕ)
    (A : ℕ → SatakeQuadruple ℂ) {θ : ℝ} (hS : ∀ p ∈ S, p.Prime)
    (hbd : ∀ p ∈ S, ∀ i : Fin 4, ‖(A p).spinorParam i‖ ≤ (p : ℝ) ^ θ) {s : ℂ}
    (hs : θ < s.re) :
    partialSpinorL S A s ≠ 0 ∧ DifferentiableAt ℂ (partialSpinorL S A) s := by
  have hp1 : ∀ p ∈ S, (1 : ℝ) < (p : ℝ) := fun p hp ↦ by
    exact_mod_cast (hS p hp).one_lt
  refine ⟨Finset.prod_ne_zero_iff.mpr fun p hp ↦
      localSpinorL_ne_zero_of_bound (hp1 p hp) (hbd p hp) hs,
    DifferentiableAt.fun_finsetProd fun p hp ↦
      localSpinorL_differentiableAt (hp1 p hp) (hbd p hp) hs⟩

/-- Indicator-extended local spinor Euler factor at $n \in \mathbb{N}$ (equal to
$L_p(s, A_p, \mathrm{spin})$ for unramified primes $p \notin S_{\mathrm{bad}}$, and $1$
otherwise). -/
@[expose] noncomputable def spinorEulerTerm (bad : Finset ℕ) (A : ℕ → SatakeQuadruple ℂ)
    (s : ℂ) (n : ℕ) : ℂ :=
  if n.Prime ∧ n ∉ bad then localSpinorL n (A n) s else 1

/-- Indicator-extended local log-Euler summand
$\sum_{i = 0}^3 -\log(1 - \alpha_{p, i} p^{-s})$ at unramified primes $p \notin S_{\mathrm{bad}}$,
and $0$ otherwise. -/
@[expose] noncomputable def spinorLogTerm (bad : Finset ℕ) (A : ℕ → SatakeQuadruple ℂ)
    (s : ℂ) (n : ℕ) : ℂ :=
  if n.Prime ∧ n ∉ bad then
    ∑ i : Fin 4, -Complex.log (1 - (A n).spinorParam i * (((n : ℝ) : ℂ) ^ (-s)))
  else 0

/-- Exponential link $\exp(\mathrm{spinorLogTerm}(n)) = \mathrm{spinorEulerTerm}(n)$ for every
$n \in \mathbb{N}$ in the convergence half-plane. -/
theorem cexp_spinorLogTerm (bad : Finset ℕ) (A : ℕ → SatakeQuadruple ℂ) {θ : ℝ}
    (hbd : ∀ p : ℕ, p.Prime → p ∉ bad → ∀ i : Fin 4,
      ‖(A p).spinorParam i‖ ≤ (p : ℝ) ^ θ)
    {s : ℂ} (hs : θ < s.re) (n : ℕ) :
    Complex.exp (spinorLogTerm bad A s n) = spinorEulerTerm bad A s n := by
  by_cases hn : n.Prime ∧ n ∉ bad
  · have hcond : (n.Prime ∧ n ∉ bad) ↔ True := iff_true_intro hn
    simp only [spinorLogTerm, spinorEulerTerm, hcond, ↓reduceIte, Complex.exp_sum,
      Complex.exp_neg]
    have hp1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1.one_lt
    have hlt := norm_spinorParam_mul_cpow_lt_one hp1 (hbd n hn.1 hn.2) hs
    have hterm : ∀ i : Fin 4,
        (Complex.exp (Complex.log (1 - (A n).spinorParam i * ((n : ℝ) : ℂ) ^ (-s))))⁻¹ =
          (1 - (A n).spinorParam i * ((n : ℝ) : ℂ) ^ (-s))⁻¹ := fun i ↦ by
      have hne : 1 - (A n).spinorParam i * ((n : ℝ) : ℂ) ^ (-s) ≠ 0 := by
        intro h0
        have heq : (A n).spinorParam i * ((n : ℝ) : ℂ) ^ (-s) = 1 :=
          (sub_eq_zero.mp h0).symm
        have hlti := hlt i; rw [heq, norm_one] at hlti; exact lt_irrefl 1 hlti
      rw [Complex.exp_log hne]
    simp only [hterm, localSpinorL, spinorEulerPoly_eq_prod, Finset.prod_inv_distrib]
  · simp only [spinorLogTerm, spinorEulerTerm, hn, ↓reduceIte, Complex.exp_zero]

/-- **Absolute Convergence of the Spinor Log-Euler Series**: under the uniform Satake bound
$\|\alpha_{p, i}\| \le p^\theta$ for all unramified primes $p \notin S_{\mathrm{bad}}$, the
log-Euler series $\sum_{p \notin S_{\mathrm{bad}}} \sum_{i = 0}^3 -\log(1 - \alpha_{p, i} p^{-s})$
converges absolutely on the open half-plane $\mathrm{Re}(s) > \theta + 1$. -/
theorem spinorLogTerm_summable_norm (bad : Finset ℕ) (A : ℕ → SatakeQuadruple ℂ) {θ : ℝ}
    (hbd : ∀ p : ℕ, p.Prime → p ∉ bad → ∀ i : Fin 4,
      ‖(A p).spinorParam i‖ ≤ (p : ℝ) ^ θ)
    {s : ℂ} (hs : θ + 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖spinorLogTerm bad A s n‖) := by
  have hp_gt1 : 1 < s.re - θ := by linarith
  have hmaj : Summable (fun n : ℕ ↦ (6 : ℝ) * (((n : ℝ) ^ (s.re - θ))⁻¹)) :=
    (Real.summable_nat_rpow_inv.mpr hp_gt1).mul_left 6
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
  by_cases hn : n.Prime ∧ n ∉ bad
  · have hcond : (n.Prime ∧ n ∉ bad) ↔ True := iff_true_intro hn
    simp only [spinorLogTerm, hcond, ↓reduceIte]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.two_le
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hhalf : ((n : ℝ) ^ (s.re - θ))⁻¹ ≤ 1 / 2 := by
      have hge2 : (2 : ℝ) ≤ (n : ℝ) ^ (s.re - θ) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hn2 (by norm_num)
          _ ≤ (n : ℝ) ^ (s.re - θ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hp_gt1.le
      rw [one_div]; exact inv_anti₀ (by norm_num) hge2
    have hterm : ∀ i : Fin 4,
        ‖-Complex.log (1 - (A n).spinorParam i * ((n : ℝ) : ℂ) ^ (-s))‖ ≤
          (3 / 2 : ℝ) * ((n : ℝ) ^ (s.re - θ))⁻¹ := fun i ↦ by
      set z : ℂ := -((A n).spinorParam i * ((n : ℝ) : ℂ) ^ (-s))
      have hz_norm : ‖z‖ ≤ ((n : ℝ) ^ (s.re - θ))⁻¹ := by
        rw [norm_neg, norm_mul, norm_cpow_neg_eq hn0]
        calc ‖(A n).spinorParam i‖ * (n : ℝ) ^ (-s.re)
            ≤ (n : ℝ) ^ θ * (n : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_right (hbd n hn.1 hn.2 i) (Real.rpow_nonneg hn0.le _)
          _ = (n : ℝ) ^ (θ + -s.re) := (Real.rpow_add hn0 _ _).symm
          _ = (n : ℝ) ^ (-(s.re - θ)) := by congr 1; ring
          _ = ((n : ℝ) ^ (s.re - θ))⁻¹ := Real.rpow_neg hn0.le _
      have hz_half : ‖z‖ ≤ 1 / 2 := le_trans hz_norm hhalf
      have hsub : 1 - (A n).spinorParam i * ((n : ℝ) : ℂ) ^ (-s) = 1 + z := by
        simp [z, sub_eq_add_neg]
      rw [norm_neg, hsub]
      exact le_trans (Complex.norm_log_one_add_half_le_self hz_half)
        (mul_le_mul_of_nonneg_left hz_norm (by norm_num))
    calc ‖∑ i : Fin 4, -Complex.log (1 - (A n).spinorParam i * ((n : ℝ) : ℂ) ^ (-s))‖
        ≤ ∑ i : Fin 4,
            ‖-Complex.log (1 - (A n).spinorParam i * ((n : ℝ) : ℂ) ^ (-s))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i : Fin 4, (3 / 2 : ℝ) * ((n : ℝ) ^ (s.re - θ))⁻¹ :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 6 * ((n : ℝ) ^ (s.re - θ))⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  · simp only [spinorLogTerm, hn, ↓reduceIte, norm_zero]
    positivity

/-- **Infinite Spinor Euler Product Convergence and Non-Vanishing Theorem**: on the open
convergence half-plane $\mathrm{Re}(s) > \theta + 1$ (in particular $\mathrm{Re}(s) > 1$ when
$\pi$ is tempered, $\theta = 0$), the infinite Euler product
$L^{S_{\mathrm{bad}}}(s, A, \mathrm{spin}) = \prod_{p \notin S_{\mathrm{bad}}}
\det(I_4 - p^{-s} A_p)^{-1}$ converges via `HasProd` to
$\exp(\sum_p \sum_i -\log(1 - \alpha_{p, i} p^{-s}))$ and is strictly nonzero. -/
theorem spinorEulerProduct_hasProd_and_ne_zero (bad : Finset ℕ) (A : ℕ → SatakeQuadruple ℂ)
    {θ : ℝ}
    (hbd : ∀ p : ℕ, p.Prime → p ∉ bad → ∀ i : Fin 4,
      ‖(A p).spinorParam i‖ ≤ (p : ℝ) ^ θ)
    {s : ℂ} (hs : θ + 1 < s.re) :
    HasProd (spinorEulerTerm bad A s)
        (Complex.exp (∑' n : ℕ, spinorLogTerm bad A s n)) ∧
      (∏' n : ℕ, spinorEulerTerm bad A s n) =
        Complex.exp (∑' n : ℕ, spinorLogTerm bad A s n) ∧
      (∏' n : ℕ, spinorEulerTerm bad A s n) ≠ 0 := by
  have hsum : HasSum (spinorLogTerm bad A s) (∑' n : ℕ, spinorLogTerm bad A s n) :=
    (spinorLogTerm_summable_norm bad A hbd hs).of_norm.hasSum
  have hcexp : ∀ n : ℕ, Complex.exp (spinorLogTerm bad A s n) = spinorEulerTerm bad A s n :=
    cexp_spinorLogTerm bad A hbd (by linarith)
  have hprod : HasProd (spinorEulerTerm bad A s)
      (Complex.exp (∑' n : ℕ, spinorLogTerm bad A s n)) := by
    have htend := (Complex.continuous_exp.tendsto _).comp hsum
    refine htend.congr fun F ↦ ?_
    simp only [Function.comp_apply, Complex.exp_sum, hcexp]
  exact ⟨hprod, hprod.tprod_eq, hprod.tprod_eq.symm ▸ Complex.exp_ne_zero _⟩

/-- **Critical-Strip Zero Confinement**: if a dual pair $(\Lambda, \Lambda^\vee)$ satisfies the
functional equation $s \leftrightarrow 1 - s$ and both are non-vanishing on
$\{\mathrm{Re}(s) > \theta + 1\}$, then every zero of $\Lambda$ lies in the critical strip
$-\theta \le \mathrm{Re}(s) \le \theta + 1$ (and in $0 \le \mathrm{Re}(s) \le 1$ when tempered,
$\theta = 0$). -/
theorem spinorFuncEq_zeros_in_critical_strip {Λ Λdual : ℂ → ℂ} {epsHalf : ℂ} {N θ : ℝ}
    (heps : epsHalf ≠ 0) (hN : 0 < N) (hfe : HasSpinorFuncEq Λ Λdual epsHalf N)
    (hnv : ∀ s : ℂ, θ + 1 < s.re → Λ s ≠ 0)
    (hnvd : ∀ s : ℂ, θ + 1 < s.re → Λdual s ≠ 0)
    {s : ℂ} (hz : Λ s = 0) : -θ ≤ s.re ∧ s.re ≤ θ + 1 := by
  constructor
  · by_contra hlt; push Not at hlt
    have hre : θ + 1 < (1 - s).re := by simp; linarith
    exact spinorFuncEq_nonvanishing_reflection heps hN hfe (hnvd (1 - s) hre) hz
  · by_contra hgt; push Not at hgt
    exact hnv s hgt hz

/-- **Uniqueness of Analytic Continuation**: if two holomorphic functions $F_1, F_2$ on an open
preconnected domain $U \subseteq \mathbb{C}$ agree on the convergence half-plane
$U \cap \{\mathrm{Re}(s) > \sigma_0\}$, and $U$ contains at least one point $z_0$ with
$\mathrm{Re}(z_0) > \sigma_0$, then $F_1(s) = F_2(s)$ for all $s \in U$. -/
theorem spinorL_analyticContinuation_unique {U : Set ℂ} (hU_open : IsOpen U)
    (hU_conn : IsPreconnected U) {F₁ F₂ : ℂ → ℂ}
    (hF₁ : AnalyticOnNhd ℂ F₁ U) (hF₂ : AnalyticOnNhd ℂ F₂ U)
    {σ₀ : ℝ} {z₀ : ℂ} (hz₀U : z₀ ∈ U) (hz₀ : σ₀ < z₀.re)
    (hagree : ∀ s ∈ U, σ₀ < s.re → F₁ s = F₂ s) : Set.EqOn F₁ F₂ U := by
  have hopen_inter : IsOpen (U ∩ {s : ℂ | σ₀ < s.re}) :=
    hU_open.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hnhds : U ∩ {s : ℂ | σ₀ < s.re} ∈ nhds z₀ :=
    hopen_inter.mem_nhds ⟨hz₀U, hz₀⟩
  have hfreq : ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, F₁ z = F₂ z := by
    have hev : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, F₁ z = F₂ z :=
      Filter.Eventually.mono (nhdsWithin_le_nhds hnhds) fun z hz ↦ hagree z hz.1 hz.2
    have hne : (nhdsWithin z₀ ({z₀}ᶜ : Set ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      exact dense_compl_singleton z₀ z₀
    exact hev.frequently
  exact hF₁.eqOn_of_preconnected_of_frequently_eq hF₂ hU_conn hz₀U hfreq

end GlobalEulerProductAndContinuation

/-! ### 6. Ground Realizations and Sharpness Checks -/

section GroundRealizations

/-- Ground check: for the trivial tempered Satake parameter $A = (1, 1, 1)$ at $q = 2$ and
$s = 2$, Novodvorsky's local zeta integral converges to $(1 - 1/4)^{-4} = 256 / 81$. -/
theorem novodvorsky_ground_tempered_q2_s2 :
    novodvorskyLocalZeta 2 (⟨1, 1, 1⟩ : SatakeQuadruple ℂ) 2 = 256 / 81 := by
  have hbd : ∀ i : Fin 4,
      ‖(⟨1, 1, 1⟩ : SatakeQuadruple ℂ).spinorParam i‖ ≤ (2 : ℝ) ^ (0 : ℝ) := by
    intro i; simp
  have h := novodvorskyLocalZeta_eq_localSpinorL (q := 2) (θ := 0) (by norm_num) hbd (s := 2)
    (by simp)
  rw [h, ← spinorEulerPoly, spinorEulerPoly_eq_prod, Fin.prod_univ_four]
  have h2 : ((2 : ℝ) : ℂ) ^ (-(2 : ℂ)) = (1 : ℂ) / 4 := by
    rw [show (-(2 : ℂ)) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
    norm_num
  simp only [SatakeQuadruple.spinorParam_trivial, one_mul, h2]
  norm_num

/-- Ground check: the infinite unramified spinor Euler product of the trivial tempered family
$A_p = (1, 1, 1)$ at $s = 2$ is strictly nonzero. -/
theorem novodvorsky_ground_global_euler_ne_zero :
    (∏' n : ℕ, spinorEulerTerm ∅ (fun _ ↦ ⟨1, 1, 1⟩) 2 n) ≠ 0 := by
  have hbd : ∀ p : ℕ, p.Prime → p ∉ (∅ : Finset ℕ) → ∀ i : Fin 4,
      ‖(⟨1, 1, 1⟩ : SatakeQuadruple ℂ).spinorParam i‖ ≤ (p : ℝ) ^ (0 : ℝ) := by
    intro _ _ _ _; simp
  exact (spinorEulerProduct_hasProd_and_ne_zero ∅ (fun _ ↦ ⟨1, 1, 1⟩) (θ := 0) hbd (s := 2)
    (by simp)).2.2

/-- Sharpness check: odd central root number $\varepsilon_{1/2} = -1$ forces $\Lambda(1/2) = 0$,
whereas even root number $\varepsilon_{1/2} = +1$ allows $\Lambda \equiv 1$ with
$\Lambda(1/2) = 1 \neq 0$. -/
theorem novodvorsky_sharpness_root_number_sign :
    HasSpinorFuncEq (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) 1 1 ∧
      ∀ Λ : ℂ → ℂ, HasSpinorFuncEq Λ Λ (-1) 1 → Λ (1 / 2) = 0 :=
  ⟨fun s ↦ by simp [spinorEpsilon],
    fun _ hfe ↦ spinorFuncEq_central_vanishing_of_neg_one hfe⟩

end GroundRealizations

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
