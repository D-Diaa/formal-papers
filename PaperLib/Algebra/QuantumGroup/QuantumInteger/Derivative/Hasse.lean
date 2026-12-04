/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.QuantumInteger.Derivative.Basic
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Basic.Complex.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial

import PaperLib.Algebra.QuantumGroup.QuantumInteger.Catalan
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Vandermonde
import TauCeti.QuantumGroups.QuantumInteger.Lucas

/-!
# Symmetric Quantum Hasse Derivatives, Symmetric Gauss Polynomials, and Quantum Frobenius

This module develops the denominator-free higher-order symmetric divided-power quantum calculus on
univariate polynomial algebras over arbitrary commutative rings under standard Lean axioms,
together with Lusztig's quantum Frobenius nilpotence and classical Hasse divided-power
intertwining at roots of unity over fields. Because `Polynomial.symQuantumHasseDeriv` is defined by
specializing Laurent Gaussian binomials `TauCeti.laurentQuantumBinomial` in
$\mathbb{Z}[v, v^{-1}]$ without dividing by quantum factorials, it remains valid at $u = \pm 1$
and at roots of unity where `[k]_u! = 0`.

## Main declarations

* `Polynomial.symQuantumHasseDeriv`: the $k$-th symmetric quantum Hasse divided-power derivative
  $\partial_u^{[k]} : R[X] \to_R R[X]$ sending $a X^n \mapsto \begin{bmatrix} n \\ k \end{bmatrix}_u
  a X^{n - k}$, satisfying $[k]_u! \, \partial_u^{[k]} = (\partial_{u + u^{-1}})^k$
  (`Polynomial.iterate_symQuantumDeriv_eq_smul_symQuantumHasseDeriv`), divided-power composition
  (`Polynomial.symQuantumHasseDeriv_comp`), the braided Leibniz coproduct rule
  (`Polynomial.symQuantumHasseDeriv_mul`), and Maclaurin coefficient reconstruction
  (`Polynomial.eval_zero_symQuantumHasseDeriv`,
  `Polynomial.eq_sum_support_symQuantumHasseDeriv_eval_zero`,
  `Polynomial.eq_iff_forall_eval_zero_symQuantumHasseDeriv`).
* `Polynomial.symGaussPoly`: the $n$-th symmetric Gauss shifted polynomial
  $G_{u, n}(X, a) = \prod_{j = 0}^{n - 1} (X + u^{n - 1 - 2 j} a) \in R[X]$, its Gaussian binomial
  expansion (`Polynomial.symGaussPoly_eq_sum`), and its shift behavior under
  `Polynomial.symQuantumHasseDeriv` (`Polynomial.symQuantumHasseDeriv_symGaussPoly_of_le`,
  `Polynomial.symQuantumHasseDeriv_symGaussPoly_of_lt`).
* `Polynomial.iterate_symQuantumDeriv_eq_zero_of_isPrimitiveRoot`,
  `Polynomial.symQuantumHasseDeriv_comp_X_pow_eq_zero_of_not_dvd`,
  `Polynomial.symQuantumHasseDeriv_mul_comp_X_pow_eq_hasseDeriv_comp`: quantum Frobenius nilpotence
  $(\partial_{u + u^{-1}})^l = 0$ for $l \ge 2$, off-multiple vanishing on $K[X^l]$, and classical
  Hasse intertwining $\partial_u^{[k l]}(f(X^l)) = (D^{(k)}(f))(X^l)$ when $u^2$ is a primitive
  $l$-th root of unity over a field, together with concrete witnesses over `ℂ` and `ℚ`.
-/

@[expose] public section

namespace Polynomial

open LaurentPolynomial TauCeti

/-! ### 3. Symmetric quantum Hasse derivatives and symmetric Gauss polynomials -/

section SymQuantumHasseDeriv

variable {R : Type*} [CommRing R]

/-- The $k$-th symmetric quantum Hasse derivative $\partial_u^{[k]} : R[X] \to_R R[X]$ over a
commutative ring `R` at a unit $u \in R^\times$, sending
$a X^n \mapsto \begin{bmatrix} n \\ k \end{bmatrix}_u a X^{n - k}$ for all $n \in \mathbb{N}$ and
$a \in R$ (where $\begin{bmatrix} n \\ k \end{bmatrix}_u =
\mathrm{ev}_u(\begin{bmatrix} n \\ k \end{bmatrix}_v)$ vanishes whenever $n < k$, annihilating
lower-degree monomials regardless of truncated subtraction $n - k = 0$). -/
noncomputable def symQuantumHasseDeriv (u : Rˣ) (k : ℕ) : R[X] →ₗ[R] R[X] where
  toFun f := f.sum fun n a ↦
    monomial (n - k) (TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial n k) * a)
  map_add' f g := by
    rw [Polynomial.sum_add_index] <;>
      simp only [mul_add, forall_const, map_add, mul_zero, map_zero]
  map_smul' r f := by
    dsimp
    rw [Polynomial.sum_smul_index]
    · simp only [Polynomial.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Polynomial.smul_monomial, smul_eq_mul, mul_left_comm]
    · intro n
      simp

/-- Explicit sum formula for `Polynomial.symQuantumHasseDeriv`. -/
theorem symQuantumHasseDeriv_def (u : Rˣ) (k : ℕ) (f : R[X]) :
    symQuantumHasseDeriv u k f =
      f.sum (fun n a ↦
        monomial (n - k) (TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial n k) * a)) := rfl

/-- Action of `Polynomial.symQuantumHasseDeriv` on a monomial:
$\partial_u^{[k]}(a X^n) = \begin{bmatrix} n \\ k \end{bmatrix}_u a X^{n - k}$. -/
@[simp, grind =]
theorem symQuantumHasseDeriv_monomial (u : Rˣ) (k n : ℕ) (a : R) :
    symQuantumHasseDeriv u k (monomial n a) =
      monomial (n - k) (TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial n k) * a) := by
  rw [symQuantumHasseDeriv_def, Polynomial.sum_monomial_index]
  simp

/-- Power rule for `Polynomial.symQuantumHasseDeriv`:
$\partial_u^{[k]}(X^n) = \begin{bmatrix} n \\ k \end{bmatrix}_u X^{n - k}$. -/
@[simp, grind =]
theorem symQuantumHasseDeriv_X_pow (u : Rˣ) (k n : ℕ) :
    symQuantumHasseDeriv u k ((X : R[X]) ^ n) =
      C (TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial n k)) * X ^ (n - k) := by
  rw [← monomial_one_right_eq_X_pow, symQuantumHasseDeriv_monomial, mul_one,
    C_mul_X_pow_eq_monomial]

/-- Every positive-order symmetric quantum Hasse derivative annihilates constant polynomials. -/
theorem symQuantumHasseDeriv_C_of_pos (u : Rˣ) {k : ℕ} (hk : 0 < k) (a : R) :
    symQuantumHasseDeriv u k (C a) = 0 := by
  rw [← monomial_zero_left, symQuantumHasseDeriv_monomial,
    TauCeti.laurentQuantumBinomial_eq_zero_of_lt hk, map_zero, zero_mul, monomial_zero_right]

/-- Coefficient formula for `Polynomial.symQuantumHasseDeriv`: the $n$-th coefficient of
$\partial_u^{[k]}(f)$ is $\begin{bmatrix} n + k \\ k \end{bmatrix}_u$ times the
$(n + k)$-th coefficient of $f$. -/
@[simp, grind =]
theorem coeff_symQuantumHasseDeriv (u : Rˣ) (k : ℕ) (f : R[X]) (n : ℕ) :
    (symQuantumHasseDeriv u k f).coeff n =
      TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial (n + k) k) * f.coeff (n + k) := by
  induction f using Polynomial.induction_on' with
  | add g h ihg ihh =>
    rw [map_add, coeff_add, coeff_add, ihg, ihh, mul_add]
  | monomial m a =>
    rw [symQuantumHasseDeriv_monomial, coeff_monomial, coeff_monomial,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases hmk : m = n + k
    · subst hmk
      simp
    · rw [ite_eq_right hmk, mul_zero]
      by_cases hle : k ≤ m
      · have hne : m - k ≠ n := fun h ↦ hmk (by omega)
        rw [ite_eq_right hne]
      · rw [TauCeti.laurentQuantumBinomial_eq_zero_of_lt (by omega : m < k), map_zero, zero_mul,
          ite_self]

/-- Invariance of `Polynomial.symQuantumHasseDeriv` under inverting the unit parameter
$u \mapsto u^{-1}$. -/
@[simp, grind =]
theorem symQuantumHasseDeriv_inv_left (u : Rˣ) (k : ℕ) :
    symQuantumHasseDeriv u⁻¹ k = symQuantumHasseDeriv u k := by
  refine LinearMap.ext fun f ↦ ?_
  ext n
  rw [coeff_symQuantumHasseDeriv, coeff_symQuantumHasseDeriv,
    ← TauCeti.laurentEval_invert, TauCeti.invert_laurentQuantumBinomial]

/-- The $0$-th symmetric quantum Hasse derivative is the identity linear map on $R[X]$. -/
@[simp, grind =]
theorem symQuantumHasseDeriv_zero (u : Rˣ) : symQuantumHasseDeriv u 0 = LinearMap.id := by
  refine LinearMap.ext fun f ↦ ?_
  ext n
  simp

/-- The $1$-st symmetric quantum Hasse derivative at $u \in R^\times$ equals the symmetric quantum
derivative $\partial_{u + u^{-1}}$. -/
@[simp low, grind =]
theorem symQuantumHasseDeriv_one (u : Rˣ) :
    symQuantumHasseDeriv u 1 = symQuantumDeriv ((u : R) + ↑u⁻¹) := by
  refine LinearMap.ext fun f ↦ ?_
  ext n
  rw [coeff_symQuantumHasseDeriv, coeff_symQuantumDeriv,
    TauCeti.laurentQuantumBinomial_one_right, ← TauCeti.qInt_add_inv_eq_laurentEval, mul_comm]

/-- At $u = 1 \in R^\times$, `Polynomial.symQuantumHasseDeriv` coincides with the classical $k$-th
Hasse derivative `Polynomial.hasseDeriv k`. -/
@[simp, grind =]
theorem symQuantumHasseDeriv_one_unit (k : ℕ) :
    symQuantumHasseDeriv (1 : Rˣ) k = Polynomial.hasseDeriv k := by
  refine LinearMap.ext fun f ↦ ?_
  ext n
  rw [coeff_symQuantumHasseDeriv, hasseDeriv_coeff,
    TauCeti.laurentEval_one_laurentQuantumBinomial]

/-- Denominator-free factorial relation between iterated symmetric quantum derivatives and
symmetric quantum Hasse derivatives:
$(\partial_{u + u^{-1}})^k(f) = [k]_u! \, \partial_u^{[k]}(f)$ for every $k \in \mathbb{N}$ and
$f \in R[X]$. -/
theorem iterate_symQuantumDeriv_eq_smul_symQuantumHasseDeriv (u : Rˣ) (k : ℕ) (f : R[X]) :
    (symQuantumDeriv ((u : R) + ↑u⁻¹))^[k] f =
      TauCeti.laurentEval u (TauCeti.laurentQuantumFactorial k) • symQuantumHasseDeriv u k f := by
  induction k generalizing f with
  | zero => simp
  | succ m ihm =>
    rw [Function.iterate_succ_apply, ihm]
    induction f using Polynomial.induction_on' with
    | add g h ihg ihh =>
      rw [map_add, map_add, smul_add, ihg, ihh, map_add, smul_add]
    | monomial n a =>
      rw [symQuantumDeriv_monomial, symQuantumHasseDeriv_monomial, symQuantumHasseDeriv_monomial,
        Polynomial.smul_monomial, Polynomial.smul_monomial, smul_eq_mul, smul_eq_mul,
        Nat.sub_sub, add_comm 1 m]
      congr 1
      by_cases hn : n = 0
      · subst hn
        simp
      · have hpos : 1 ≤ n := by omega
        rw [TauCeti.qInt_add_inv_eq_laurentEval]
        have hlhs : TauCeti.laurentEval u (laurentQuantumFactorial m) *
            (TauCeti.laurentEval u (laurentQuantumBinomial (n - 1) m) *
              (a * TauCeti.laurentEval u (laurentQuantumInteger n))) =
            TauCeti.laurentEval u
              (laurentQuantumBinomial (n - 1) m * laurentQuantumFactorial m *
                laurentQuantumInteger n) * a := by
          simp only [map_mul]
          ring
        have hrhs : TauCeti.laurentEval u (laurentQuantumFactorial (m + 1)) *
            (TauCeti.laurentEval u (laurentQuantumBinomial n (m + 1)) * a) =
            TauCeti.laurentEval u
              (laurentQuantumBinomial n (m + 1) * laurentQuantumFactorial (m + 1)) * a := by
          simp only [map_mul]
          ring
        rw [hlhs, hrhs]
        congr 2
        have h1 := TauCeti.signedLaurentQuantumBinomial_mul_laurentQuantumFactorial
          ((n : ℤ) - 1) m
        have h2 := TauCeti.signedLaurentQuantumBinomial_mul_laurentQuantumFactorial (n : ℤ) (m + 1)
        have hexp : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
        rw [hexp, TauCeti.signedLaurentQuantumBinomial_natCast, ← hexp] at h1
        rw [TauCeti.signedLaurentQuantumBinomial_natCast, Finset.prod_range_succ',
          Nat.cast_zero, sub_zero] at h2
        have hprod : (∏ j ∈ Finset.range m, laurentQuantumInteger ((n : ℤ) - ((j + 1 : ℕ) : ℤ))) =
            ∏ j ∈ Finset.range m, laurentQuantumInteger ((n : ℤ) - 1 - (j : ℤ)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          congr 1
          omega
        rw [hprod, ← h1] at h2
        exact h2.symm

/-- Divided-power composition law for symmetric quantum Hasse derivatives:
$\partial_u^{[j]} \circ \partial_u^{[k]} = \begin{bmatrix} j + k \\ j \end{bmatrix}_u
\partial_u^{[j + k]}$. -/
theorem symQuantumHasseDeriv_comp (u : Rˣ) (j k : ℕ) :
    (symQuantumHasseDeriv u j).comp (symQuantumHasseDeriv u k) =
      TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial (j + k) j) •
        symQuantumHasseDeriv u (j + k) := by
  refine LinearMap.ext fun f ↦ ?_
  induction f using Polynomial.induction_on' with
  | add g h ihg ihh =>
    rw [map_add, ihg, ihh, map_add]
  | monomial n a =>
    rw [LinearMap.comp_apply, LinearMap.smul_apply, symQuantumHasseDeriv_monomial,
      symQuantumHasseDeriv_monomial, symQuantumHasseDeriv_monomial, Polynomial.smul_monomial,
      smul_eq_mul, Nat.sub_sub, add_comm k j]
    congr 1
    by_cases hle : j + k ≤ n
    · have hk : k ≤ j + k := Nat.le_add_left k j
      have htri0 := laurentQuantumBinomial_mul_laurentQuantumBinomial hk hle
      have hsymm : laurentQuantumBinomial (j + k) j = laurentQuantumBinomial (j + k) k := by
        simpa only [Nat.add_sub_cancel_left] using
          (laurentQuantumBinomial_symm (Nat.le_add_right j k)).symm
      rw [Nat.add_sub_cancel j k, ← hsymm] at htri0
      have htri := congrArg (TauCeti.laurentEval u) htri0
      simp only [map_mul] at htri
      linear_combination a * htri.symm
    · have hlt : n < j + k := by omega
      rw [TauCeti.laurentQuantumBinomial_eq_zero_of_lt hlt, map_zero, zero_mul, mul_zero]
      by_cases hnk : n < k
      · rw [TauCeti.laurentQuantumBinomial_eq_zero_of_lt hnk, map_zero, zero_mul, mul_zero]
      · have hsub : n - k < j := by omega
        rw [TauCeti.laurentQuantumBinomial_eq_zero_of_lt hsub, map_zero, zero_mul]

/-- Pointwise divided-power composition law:
$\partial_u^{[j]}(\partial_u^{[k]}(f)) = \begin{bmatrix} j + k \\ j \end{bmatrix}_u
\partial_u^{[j + k]}(f)$. -/
theorem symQuantumHasseDeriv_comp_apply (u : Rˣ) (j k : ℕ) (f : R[X]) :
    symQuantumHasseDeriv u j (symQuantumHasseDeriv u k f) =
      TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial (j + k) j) •
        symQuantumHasseDeriv u (j + k) f := by
  simpa using LinearMap.congr_fun (symQuantumHasseDeriv_comp u j k) f

/-- Braided Leibniz coproduct rule for `Polynomial.symQuantumHasseDeriv`:
$\partial_u^{[k]}(f g) = \sum_{i + j = k} \sigma_{u^{-j}}(\partial_u^{[i]}(f)) \,
\sigma_{u^i}(\partial_u^{[j]}(g))$. -/
theorem symQuantumHasseDeriv_mul (u : Rˣ) (k : ℕ) (f g : R[X]) :
    symQuantumHasseDeriv u k (f * g) =
      ∑ ij ∈ Finset.antidiagonal k,
        scaleEquiv (u ^ (-(ij.2 : ℤ))) (symQuantumHasseDeriv u ij.1 f) *
          scaleEquiv (u ^ (ij.1 : ℤ)) (symQuantumHasseDeriv u ij.2 g) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [add_mul, map_add, ih₁, ih₂, ← Finset.sum_add_distrib]
  | monomial m a =>
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ jh₁ jh₂ =>
      simp only [mul_add, map_add, jh₁, jh₂, ← Finset.sum_add_distrib]
    | monomial n b =>
      rw [monomial_mul_monomial, symQuantumHasseDeriv_monomial]
      have hvand := congrArg (TauCeti.laurentEval u)
        (TauCeti.signedLaurentQuantumBinomial_add_left_eq m n k)
      have hmn : ((m : ℤ) + (n : ℤ)) = ((m + n : ℕ) : ℤ) := by omega
      rw [hmn, TauCeti.signedLaurentQuantumBinomial_natCast, map_sum] at hvand
      rw [hvand, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      subst hij
      simp only [TauCeti.signedLaurentQuantumBinomial_natCast, map_mul, TauCeti.laurentEval_T,
        symQuantumHasseDeriv_monomial, scaleEquiv_monomial, monomial_mul_monomial]
      by_cases hm : m < ij.1
      · simp [TauCeti.laurentQuantumBinomial_eq_zero_of_lt hm]
      · by_cases hn : n < ij.2
        · simp [TauCeti.laurentQuantumBinomial_eq_zero_of_lt hn]
        · have hle1 : ij.1 ≤ m := by omega
          have hle2 : ij.2 ≤ n := by omega
          have hdeg : m + n - (ij.1 + ij.2) = m - ij.1 + (n - ij.2) := by omega
          rw [hdeg]
          congr 1
          have hexp : ((n : ℤ) * ij.1 - (m : ℤ) * ij.2) =
              (-(ij.2 : ℤ)) * ((m - ij.1 : ℕ) : ℤ) + (ij.1 : ℤ) * ((n - ij.2 : ℕ) : ℤ) := by
            rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
            ring
          have hu1 : ((u ^ (-(ij.2 : ℤ)) : Rˣ) : R) ^ (m - ij.1) =
              ((u ^ (-(ij.2 : ℤ) * ((m - ij.1 : ℕ) : ℤ)) : Rˣ) : R) := by
            rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
          have hu2 : ((u ^ (ij.1 : ℤ) : Rˣ) : R) ^ (n - ij.2) =
              ((u ^ ((ij.1 : ℤ) * ((n - ij.2 : ℕ) : ℤ)) : Rˣ) : R) := by
            rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
          rw [hu1, hu2, hexp, zpow_add, Units.val_mul]
          ring

/-- Evaluating the $k$-th symmetric quantum Hasse derivative $\partial_u^{[k]}(f)$ at $0$ recovers
the $k$-th coefficient of $f$. -/
@[simp, grind =]
theorem eval_zero_symQuantumHasseDeriv (u : Rˣ) (k : ℕ) (f : R[X]) :
    (symQuantumHasseDeriv u k f).eval 0 = f.coeff k := by
  rw [← coeff_zero_eq_eval_zero, coeff_symQuantumHasseDeriv, zero_add,
    TauCeti.laurentQuantumBinomial_self, map_one, one_mul]

/-- Support-indexed Maclaurin reconstruction of any polynomial $f \in R[X]$ from its symmetric
quantum Hasse derivatives at $0$:
$f = \sum_{k \in \mathrm{supp}(f)} (\partial_u^{[k]}(f))(0) \, X^k$. -/
theorem eq_sum_support_symQuantumHasseDeriv_eval_zero (u : Rˣ) (f : R[X]) :
    f = ∑ k ∈ f.support, C ((symQuantumHasseDeriv u k f).eval 0) * X ^ k := by
  simpa only [eval_zero_symQuantumHasseDeriv] using f.as_sum_support_C_mul_X_pow

/-- Identity principle for symmetric quantum Hasse derivatives: two polynomials in $R[X]$ are
equal if and only if all of their symmetric quantum Hasse derivatives take the same values at $0$.
-/
theorem eq_iff_forall_eval_zero_symQuantumHasseDeriv (u : Rˣ) (f g : R[X]) :
    f = g ↔ ∀ k : ℕ, (symQuantumHasseDeriv u k f).eval 0 = (symQuantumHasseDeriv u k g).eval 0 := by
  simp only [eval_zero_symQuantumHasseDeriv, AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]

/-- The $n$-th symmetric Gauss polynomial
$G_{u, n}(X, a) = \prod_{j = 0}^{n - 1} (X + u^{n - 1 - 2 j} a) \in R[X]$ over a commutative ring
`R` for a unit $u \in R^\times$ and scalar $a \in R$. -/
noncomputable def symGaussPoly (u : Rˣ) (a : R) (n : ℕ) : R[X] :=
  ∏ j ∈ Finset.range n, (X + C (((u ^ ((n : ℤ) - 1 - 2 * (j : ℤ)) : Rˣ) : R) * a))

/-- Explicit product formula for `Polynomial.symGaussPoly`. -/
theorem symGaussPoly_def (u : Rˣ) (a : R) (n : ℕ) :
    symGaussPoly u a n =
      ∏ j ∈ Finset.range n, (X + C (((u ^ ((n : ℤ) - 1 - 2 * (j : ℤ)) : Rˣ) : R) * a)) := rfl

/-- The $0$-th symmetric Gauss polynomial is the constant polynomial $1$. -/
@[simp, grind =]
theorem symGaussPoly_zero (u : Rˣ) (a : R) : symGaussPoly u a 0 = 1 := by
  simp [symGaussPoly_def]

/-- The $1$-st symmetric Gauss polynomial is the linear factor $X + a$. -/
@[simp, grind =]
theorem symGaussPoly_one (u : Rˣ) (a : R) : symGaussPoly u a 1 = X + C a := by
  simp [symGaussPoly_def]

/-- Explicit degree-two factorization $G_{u, 2}(X, a) = (X + u a)(X + u^{-1} a)$. -/
theorem symGaussPoly_two (u : Rˣ) (a : R) :
    symGaussPoly u a 2 = (X + C ((u : R) * a)) * (X + C ((↑u⁻¹ : R) * a)) := by
  rw [symGaussPoly_def, Finset.prod_range_succ, Finset.prod_range_one]
  congr 2
  · simp
  · have hexp : ((2 : ℕ) : ℤ) - 1 - 2 * ((1 : ℕ) : ℤ) = -1 := by omega
    rw [hexp, zpow_neg_one]

/-- Symmetric Gaussian binomial expansion of `Polynomial.symGaussPoly`:
$G_{u, n}(X, a) = \sum_{k = 0}^n \begin{bmatrix} n \\ k \end{bmatrix}_u a^{n - k} X^k$. -/
theorem symGaussPoly_eq_sum (u : Rˣ) (a : R) (n : ℕ) :
    symGaussPoly u a n =
      ∑ k ∈ Finset.range (n + 1),
        C (TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial n k) * a ^ (n - k)) * X ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : symGaussPoly u a (n + 1) =
        (X + C (((u ^ (n : ℤ) : Rˣ) : R) * a)) *
          (C ((u ^ (-(n : ℤ)) : Rˣ) : R) * scaleEquiv u (symGaussPoly u a n)) := by
      rw [symGaussPoly_def, Finset.prod_range_succ', symGaussPoly_def, map_prod]
      have hz : ((n + 1 : ℕ) : ℤ) - 1 - 2 * ((0 : ℕ) : ℤ) = (n : ℤ) := by omega
      rw [hz, mul_comm _ (X + C (((u ^ (n : ℤ) : Rˣ) : R) * a))]
      congr 1
      have hpow : C ((u ^ (-(n : ℤ)) : Rˣ) : R) =
          ∏ _j ∈ Finset.range n, C ((u⁻¹ : Rˣ) : R) := by
        rw [Finset.prod_const, Finset.card_range, ← map_pow, ← Units.val_pow_eq_pow_val,
          inv_pow, ← zpow_natCast, zpow_neg]
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_add, scaleEquiv_X, scaleEquiv_C, mul_add, ← mul_assoc (C ((u⁻¹ : Rˣ) : R)),
        ← C_mul, Units.inv_mul, C_1, one_mul, ← C_mul, ← mul_assoc]
      congr 3
      have hexp : ((n + 1 : ℕ) : ℤ) - 1 - 2 * ((j + 1 : ℕ) : ℤ) =
          -1 + ((n : ℤ) - 1 - 2 * (j : ℤ)) := by omega
      rw [hexp, zpow_add, zpow_neg_one, Units.val_mul]
    rw [hstep, ih, map_sum, Finset.mul_sum]
    have hinner : ∑ i ∈ Finset.range (n + 1),
        C ((u ^ (-(n : ℤ)) : Rˣ) : R) *
          scaleEquiv u (C (TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial n i) *
            a ^ (n - i)) * X ^ i) =
        ∑ i ∈ Finset.range (n + 1),
          C (((u ^ ((i : ℤ) - n) : Rˣ) : R) *
            TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial n i) * a ^ (n - i)) * X ^ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [C_mul_X_pow_eq_monomial, scaleEquiv_monomial, ← C_mul_X_pow_eq_monomial,
        ← mul_assoc, ← C_mul]
      congr 2
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast]
      have hu : ((u ^ (-(n : ℤ)) : Rˣ) : R) * ((u ^ (i : ℤ) : Rˣ) : R) =
          ((u ^ ((i : ℤ) - n) : Rˣ) : R) := by rw [← Units.val_mul, ← zpow_add, neg_add_eq_sub]
      linear_combination TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial n i) *
        a ^ (n - i) * hu
    rw [hinner, add_mul, Finset.mul_sum, Finset.mul_sum]
    have hsum1 : ∑ i ∈ Finset.range (n + 1),
        X * (C (((u ^ ((i : ℤ) - n) : Rˣ) : R) *
          TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial n i) * a ^ (n - i)) * X ^ i) =
        ∑ i ∈ Finset.range (n + 1),
          C (((u ^ ((i : ℤ) - n) : Rˣ) : R) *
            TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial n i) * a ^ (n - i)) *
            X ^ (i + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring
    have hsum2 : ∑ i ∈ Finset.range (n + 1),
        C (((u ^ (n : ℤ) : Rˣ) : R) * a) *
          (C (((u ^ ((i : ℤ) - n) : Rˣ) : R) *
            TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial n i) * a ^ (n - i)) * X ^ i) =
        ∑ i ∈ Finset.range (n + 1),
          C (((u ^ (i : ℤ) : Rˣ) : R) *
            TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial n i) * a ^ (n + 1 - i)) *
            X ^ i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hsub : n + 1 - i = (n - i) + 1 := by
        have := Finset.mem_range.mp hi; omega
      have hu : ((u ^ (n : ℤ) : Rˣ) : R) * ((u ^ ((i : ℤ) - n) : Rˣ) : R) =
          ((u ^ (i : ℤ) : Rˣ) : R) := by rw [← Units.val_mul, ← zpow_add, add_sub_cancel]
      rw [← mul_assoc, ← C_mul, hsub, pow_succ a]
      congr 2
      linear_combination TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial n i) *
        (a ^ (n - i) * a) * hu
    rw [hsum1, hsum2]
    rw [Finset.sum_range_succ (fun i ↦
      C (((u ^ ((i : ℤ) - n) : Rˣ) : R) *
        TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial n i) * a ^ (n - i)) * X ^ (i + 1)) n]
    rw [Finset.sum_range_succ' (fun i ↦
      C (((u ^ (i : ℤ) : Rˣ) : R) *
        TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial n i) * a ^ (n + 1 - i)) * X ^ i) n]
    rw [Finset.sum_range_succ' (fun k ↦
      C (TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial (n + 1) k) *
        a ^ (n + 1 - k)) * X ^ k) (n + 1)]
    rw [Finset.sum_range_succ (fun k ↦
      C (TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial (n + 1) (k + 1)) *
        a ^ (n + 1 - (k + 1))) * X ^ (k + 1)) n]
    simp only [sub_self, zpow_zero, Units.val_one, one_mul, TauCeti.laurentQuantumBinomial_self,
      map_one, Nat.sub_self, pow_zero, mul_one, Nat.cast_zero,
      TauCeti.laurentQuantumBinomial_zero_right, Nat.sub_zero, Nat.add_sub_add_right]
    have hmid :
        ∑ i ∈ Finset.range n,
          C (((u ^ ((i : ℤ) - n) : Rˣ) : R) *
            TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial n i) * a ^ (n - i)) *
            X ^ (i + 1) +
        ∑ i ∈ Finset.range n,
          C (((u ^ ((i + 1 : ℕ) : ℤ) : Rˣ) : R) *
            TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial n (i + 1)) * a ^ (n - i)) *
            X ^ (i + 1) =
        ∑ k ∈ Finset.range n,
          C (TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial (n + 1) (k + 1)) *
            a ^ (n - k)) * X ^ (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_mul, ← map_add]
      congr 2
      have hpasc := congrArg (TauCeti.laurentEval u)
        (TauCeti.laurentQuantumBinomial_succ_succ' n k)
      simp only [map_add, map_mul, TauCeti.laurentEval_T] at hpasc
      have hexp1 : -((n : ℤ) - k) = (k : ℤ) - n := by omega
      have hexp2 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by omega
      rw [hexp1, hexp2] at hpasc
      rw [hpasc, add_mul]
    linear_combination hmid

/-- Action of `Polynomial.symQuantumHasseDeriv` on `Polynomial.symGaussPoly` for $k \le n$:
$\partial_u^{[k]}(G_{u, n}(X, a)) = \begin{bmatrix} n \\ k \end{bmatrix}_u G_{u, n - k}(X, a)$. -/
theorem symQuantumHasseDeriv_symGaussPoly_of_le (u : Rˣ) (a : R) {n k : ℕ} (hk : k ≤ n) :
    symQuantumHasseDeriv u k (symGaussPoly u a n) =
      TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial n k) • symGaussPoly u a (n - k) := by
  rw [symGaussPoly_eq_sum, symGaussPoly_eq_sum, map_sum, Finset.smul_sum]
  have hsplit : n + 1 = k + (n - k + 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hzero : ∑ m ∈ Finset.range k,
      symQuantumHasseDeriv u k
        (C (TauCeti.laurentEval u (TauCeti.laurentQuantumBinomial n m) * a ^ (n - m)) * X ^ m) =
        0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmk : m < k := Finset.mem_range.mp hm
    rw [C_mul_X_pow_eq_monomial, symQuantumHasseDeriv_monomial,
      TauCeti.laurentQuantumBinomial_eq_zero_of_lt hmk, map_zero, zero_mul, monomial_zero_right]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [C_mul_X_pow_eq_monomial, symQuantumHasseDeriv_monomial, Nat.add_sub_cancel_left,
    C_mul_X_pow_eq_monomial, Polynomial.smul_monomial, smul_eq_mul]
  congr 1
  by_cases hkj : k + j ≤ n
  · have h1 : k ≤ k + j := Nat.le_add_right k j
    have htri := congrArg (TauCeti.laurentEval u)
      (laurentQuantumBinomial_mul_laurentQuantumBinomial h1 hkj)
    simp only [map_mul, Nat.add_sub_cancel_left] at htri
    have hsub : n - (k + j) = n - k - j := by omega
    rw [hsub]
    linear_combination a ^ (n - k - j) * htri
  · have hlt1 : n < k + j := by omega
    have hlt2 : n - k < j := by omega
    simp [TauCeti.laurentQuantumBinomial_eq_zero_of_lt hlt1,
      TauCeti.laurentQuantumBinomial_eq_zero_of_lt hlt2]

/-- Vanishing of `Polynomial.symQuantumHasseDeriv` on `Polynomial.symGaussPoly` above degree $n$:
$\partial_u^{[k]}(G_{u, n}(X, a)) = 0$ whenever $n < k$. -/
theorem symQuantumHasseDeriv_symGaussPoly_of_lt (u : Rˣ) (a : R) {n k : ℕ} (hk : n < k) :
    symQuantumHasseDeriv u k (symGaussPoly u a n) = 0 := by
  rw [symGaussPoly_eq_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmk : m < k := (Finset.mem_range.mp hm).trans_le hk
  rw [C_mul_X_pow_eq_monomial, symQuantumHasseDeriv_monomial,
    TauCeti.laurentQuantumBinomial_eq_zero_of_lt hmk, map_zero, zero_mul, monomial_zero_right]

end SymQuantumHasseDeriv

/-! ### 4. Quantum Frobenius nilpotence and divided-power intertwining at roots of unity -/

section QuantumFrobenius

/-- Diagonal divided-power normalization: $\partial_u^{[l]}(X^l) = 1$ over any commutative ring `R`
and any unit $u \in R^\times$. -/
theorem symQuantumHasseDeriv_X_pow_self {R : Type*} [CommRing R] (u : Rˣ) (l : ℕ) :
    symQuantumHasseDeriv u l ((X : R[X]) ^ l) = 1 := by
  rw [symQuantumHasseDeriv_X_pow, TauCeti.laurentQuantumBinomial_self, map_one, C_1,
    Nat.sub_self, pow_zero, mul_one]

/-- Quantum Frobenius nilpotence: if $u^2$ is a primitive $l$-th root of unity in a field `K` with
$2 \le l$, then the $l$-fold iterate of $\partial_{u + u^{-1}}$ vanishes identically on $K[X]$. -/
theorem iterate_symQuantumDeriv_eq_zero_of_isPrimitiveRoot {K : Type*} [Field K] {u : Kˣ} {l : ℕ}
    (hu : IsPrimitiveRoot ((u : K) ^ 2) l) (hl : 2 ≤ l) (f : K[X]) :
    (symQuantumDeriv ((u : K) + ↑u⁻¹))^[l] f = 0 := by
  have hu2 : (u : K) ^ 2 ≠ 1 := hu.ne_one hl
  have hsub : (u : K) - (u : K)⁻¹ ≠ 0 := by
    intro h
    apply hu2
    have h1 : (u : K) = (u : K)⁻¹ := sub_eq_zero.mp h
    calc
      (u : K) ^ 2 = (u : K) * (u : K) := sq (u : K)
      _ = (u : K)⁻¹ * (u : K) := by rw [← h1]
      _ = 1 := inv_mul_cancel₀ u.ne_zero
  rw [iterate_symQuantumDeriv_eq_smul_symQuantumHasseDeriv,
    TauCeti.laurentEval_laurentQuantumFactorial hsub]
  have hzero : TauCeti.quantumFactorial (u : K) l = 0 := by
    by_contra hnz
    exact absurd ((TauCeti.quantumFactorial_ne_zero_iff_lt hu (by omega)).mp hnz) (by omega)
  rw [hzero, zero_smul]

/-- Off-multiple vanishing on the Frobenius image: if $u^2$ is a primitive $l$-th root of unity in a
field `K` and $l \nmid r$, then $\partial_u^{[r]}(f(X^l)) = 0$ for every $f \in K[X]$. -/
theorem symQuantumHasseDeriv_comp_X_pow_eq_zero_of_not_dvd {K : Type*} [Field K] {u : Kˣ} {l : ℕ}
    (hu : IsPrimitiveRoot ((u : K) ^ 2) l) {r : ℕ} (hr : ¬ l ∣ r) (f : K[X]) :
    symQuantumHasseDeriv u r (f.comp (X ^ l)) = 0 := by
  induction f using Polynomial.induction_on' with
  | add g h ihg ihh =>
    rw [add_comp, map_add, ihg, ihh, add_zero]
  | monomial n a =>
    rw [monomial_comp, ← pow_mul, mul_comm l n, C_mul_X_pow_eq_monomial,
      symQuantumHasseDeriv_monomial, TauCeti.laurentEval_laurentQuantumBinomial,
      TauCeti.quantumBinomial_eq_zero_of_dvd_of_not_dvd hu (dvd_mul_left l n) hr,
      zero_mul, monomial_zero_right]

/-- Quantum Frobenius divided-power intertwining: if $u^2$ is a primitive $l$-th root of unity in a
field `K` with $0 < l$ and $u^l = 1$, then $\partial_u^{[k l]}(f(X^l)) = (D^{(k)}(f))(X^l)$ for
every $k \in \mathbb{N}$ and $f \in K[X]$. -/
theorem symQuantumHasseDeriv_mul_comp_X_pow_eq_hasseDeriv_comp {K : Type*} [Field K] {u : Kˣ}
    {l : ℕ} (hu : IsPrimitiveRoot ((u : K) ^ 2) l) (hl : 0 < l) (hul : (u : K) ^ l = 1) (k : ℕ)
    (f : K[X]) :
    symQuantumHasseDeriv u (k * l) (f.comp (X ^ l)) = (Polynomial.hasseDeriv k f).comp (X ^ l) := by
  induction f using Polynomial.induction_on' with
  | add g h ihg ihh =>
    rw [add_comp, map_add, map_add, add_comp, ihg, ihh]
  | monomial n a =>
    rw [monomial_comp, ← pow_mul, mul_comm l n, C_mul_X_pow_eq_monomial,
      symQuantumHasseDeriv_monomial, hasseDeriv_monomial, monomial_comp, ← pow_mul,
      mul_comm l (n - k), C_mul_X_pow_eq_monomial, ← Nat.sub_mul,
      TauCeti.laurentEval_laurentQuantumBinomial]
    congr 1
    have hlucas := TauCeti.quantumBinomial_mul_add_mul_add hu n k hl hl
    simp only [add_zero, Nat.cast_zero, mul_zero, sub_self, zero_add,
      TauCeti.quantumBinomial_zero_right, mul_one] at hlucas
    have hexp : (u : K) ^ (((n : ℤ) + 1) * (k : ℤ) * (l : ℤ) ^ 2) = 1 := by
      have hrewrite : ((n : ℤ) + 1) * (k : ℤ) * (l : ℤ) ^ 2 =
          (l : ℤ) * (((n : ℤ) + 1) * (k : ℤ) * (l : ℤ)) := by ring
      rw [hrewrite, zpow_mul, zpow_natCast, hul, one_zpow]
    rw [hlucas, hexp, one_mul]

/-- Concrete root-of-unity nilpotence witness over `ℂ` at $u = i$ ($l = 2$, $u^2 = -1$):
the second iterate $(\partial_{i + i^{-1}})^2(X^2)$ vanishes identically. -/
theorem iterate_two_symQuantumDeriv_complexI_X_sq :
    (symQuantumDeriv ((Complex.I : ℂ) + (Complex.I : ℂ)⁻¹))^[2] ((X : ℂ[X]) ^ 2) = 0 := by
  let u : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hu : IsPrimitiveRoot ((u : ℂ) ^ 2) 2 := by
    simpa [u, Complex.I_sq] using IsPrimitiveRoot.neg_one (R := ℂ) 0 (by norm_num)
  have h := iterate_symQuantumDeriv_eq_zero_of_isPrimitiveRoot hu (by decide) ((X : ℂ[X]) ^ 2)
  simpa only [u, Units.val_mk0, Units.val_inv_eq_inv_val] using h

/-- Concrete root-of-unity divided-power survival witness over `ℂ` at $u = i$ ($l = 2$):
while $(\partial_{i + i^{-1}})^2(X^2) = 0$, the divided-power operator satisfies
$\partial_i^{[2]}(X^2) = 1$. -/
theorem symQuantumHasseDeriv_complexI_two_X_sq :
    symQuantumHasseDeriv (Units.mk0 Complex.I Complex.I_ne_zero) 2 ((X : ℂ[X]) ^ 2) = 1 :=
  symQuantumHasseDeriv_X_pow_self (Units.mk0 Complex.I Complex.I_ne_zero) 2

/-- Concrete generic-parameter non-vanishing witness over `ℚ` at $u = 2$:
$(\partial_{2 + 2^{-1}})^2(X^2) \ne 0$. -/
theorem iterate_two_symQuantumDeriv_rat_two_X_sq_ne_zero :
    (symQuantumDeriv (((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ) : ℚ) +
      ↑(Units.mk0 (2 : ℚ) (by norm_num))⁻¹))^[2] ((X : ℚ[X]) ^ 2) ≠ 0 := by
  let δ : ℚ := ((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ) : ℚ) +
    ↑(Units.mk0 (2 : ℚ) (by norm_num))⁻¹
  intro h
  have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 0) h
  change (symQuantumDeriv δ (symQuantumDeriv δ ((X : ℚ[X]) ^ 2))).coeff 0 = (0 : ℚ[X]).coeff 0 at hc
  rw [coeff_symQuantumDeriv, coeff_symQuantumDeriv, coeff_X_pow_self, TauCeti.qInt_one,
    TauCeti.qInt_two, coeff_zero] at hc
  simp only [δ, Units.val_inv_eq_inv_val, Units.val_mk0] at hc
  norm_num at hc

end QuantumFrobenius

end Polynomial
