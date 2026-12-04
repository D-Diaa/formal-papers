/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.HabiroRing.QFallingFactorial
public import TauCeti.QuantumGroups.QuantumInteger.Chebyshev

import PaperLib.Algebra.TemperleyLieb.Basic
import PaperLib.Algebra.QuantumGroup.QuantumInteger.Binomial

/-!
# Unit Scaling Automorphisms and Symmetric Quantum Derivatives

This module develops unit scaling automorphisms and denominator-free first-order symmetric quantum
derivatives on univariate polynomial algebras over arbitrary commutative semirings and commutative
rings under standard Lean axioms, extending the asymmetric Jackson $q$-derivative
`QAnalogue.polyQDeriv` to symmetric Chebyshev loop parameters $\delta \in R$. Because
$\partial_\delta$ is defined directly via `TauCeti.qInt R δ n` without dividing by $u - u^{-1}$,
it specializes seamlessly at $\delta = \pm 2$ and at root-of-unity loop values.

## Main declarations

* `Polynomial.scaleEquiv`, `Polynomial.scaleEquivHom`: the unit scaling $R$-algebra automorphism
  $\sigma_u : R[X] \simeq_{\mathrm{Alg}} R[X]$ sending $X \mapsto u X$ (with inverse
  $\sigma_{u^{-1}}$), assembled into a multiplicative group homomorphism
  $R^\times \to (R[X] \simeq_{\mathrm{Alg}} R[X])$.
* `Polynomial.symQuantumDeriv`: the symmetric quantum derivative $\partial_\delta : R[X] \to_R R[X]$
  at a loop parameter $\delta \in R$, sending $a X^n \mapsto a [n]_\delta X^{n - 1}$.
* `Polynomial.symQuantumDeriv_two`, `Polynomial.symQuantumDeriv_neg_X_pow`: classical specialization
  $\partial_2 = \frac{d}{dX}$ and loop-negation parity on monomials.
* `Polynomial.sub_inv_mul_X_mul_symQuantumDeriv`,
  `Polynomial.symQuantumDeriv_add_inv_eq_scaleEquiv_polyQDeriv`: the fundamental symmetric
  difference equation $(u - u^{-1}) X \, \partial_{u + u^{-1}}(f) = \sigma_u(f) -
  \sigma_{u^{-1}}(f)$ and the exact bridge $\partial_{u + u^{-1}}(f) = \sigma_{u^{-1}}(D_{u^2}(f))$
  to `QAnalogue.polyQDeriv`.
* `Polynomial.symQuantumDeriv_mul`, `Polynomial.symQuantumDeriv_mul'`: the dual symmetric twisted
  Leibniz rules for $\partial_{u + u^{-1}}(f g)$.
-/

@[expose] public section

namespace Polynomial

open LaurentPolynomial TauCeti

/-! ### 1. Unit scaling automorphisms of univariate polynomial algebras -/

section ScaleEquiv

variable {R : Type*} [CommSemiring R]

private lemma polyQScale_comp_polyQScale (a b : R) (f : R[X]) :
    QAnalogue.polyQScale a (QAnalogue.polyQScale b f) = QAnalogue.polyQScale (a * b) f :=
  AlgHom.congr_fun
    (Polynomial.algHom_ext (f := (QAnalogue.polyQScale a).comp (QAnalogue.polyQScale b))
      (g := QAnalogue.polyQScale (a * b)) <| by
      rw [AlgHom.comp_apply, QAnalogue.polyQScale_X, map_mul, QAnalogue.polyQScale_C,
        QAnalogue.polyQScale_X, QAnalogue.polyQScale_X, ← mul_assoc, ← C_mul, mul_comm b a]) f

private lemma polyQScale_one_apply (f : R[X]) : QAnalogue.polyQScale (1 : R) f = f :=
  AlgHom.congr_fun
    (Polynomial.algHom_ext (f := QAnalogue.polyQScale (1 : R)) (g := AlgHom.id R R[X]) <| by
      simp) f

/-- The unit scaling $R$-algebra automorphism $\sigma_u : R[X] \simeq_{\mathrm{Alg}} R[X]$ over a
commutative semiring `R` sending $X \mapsto u X$, with explicit inverse $\sigma_{u^{-1}}$. -/
noncomputable def scaleEquiv (u : Rˣ) : R[X] ≃ₐ[R] R[X] :=
  AlgEquiv.ofAlgHom (QAnalogue.polyQScale (u : R)) (QAnalogue.polyQScale ((u⁻¹ : Rˣ) : R))
    (AlgHom.ext fun f ↦ by
      rw [AlgHom.comp_apply, polyQScale_comp_polyQScale, u.mul_inv, polyQScale_one_apply,
        AlgHom.id_apply])
    (AlgHom.ext fun f ↦ by
      rw [AlgHom.comp_apply, polyQScale_comp_polyQScale, u.inv_mul, polyQScale_one_apply,
        AlgHom.id_apply])

/-- Defining equation of `Polynomial.scaleEquiv` via `QAnalogue.polyQScale`. -/
theorem scaleEquiv_def (u : Rˣ) (f : R[X]) : scaleEquiv u f = QAnalogue.polyQScale (u : R) f := rfl

/-- The inverse of the unit scaling automorphism $\sigma_u$ is $\sigma_{u^{-1}}$. -/
@[simp, grind =]
theorem scaleEquiv_symm (u : Rˣ) : (scaleEquiv u).symm = scaleEquiv u⁻¹ := rfl

/-- Action of `Polynomial.scaleEquiv u` on the indeterminate $X$: $\sigma_u(X) = u X$. -/
@[simp, grind =]
theorem scaleEquiv_X (u : Rˣ) : scaleEquiv u (X : R[X]) = C (u : R) * X :=
  QAnalogue.polyQScale_X (u : R)

/-- The unit scaling automorphism `Polynomial.scaleEquiv u` fixes constant polynomials. -/
@[simp, grind =]
theorem scaleEquiv_C (u : Rˣ) (a : R) : scaleEquiv u (C a) = C a :=
  QAnalogue.polyQScale_C (u : R) a

/-- Action of `Polynomial.scaleEquiv u` on monomials: $\sigma_u(a X^n) = (a u^n) X^n$. -/
@[simp, grind =]
theorem scaleEquiv_monomial (u : Rˣ) (n : ℕ) (a : R) :
    scaleEquiv u (monomial n a) = monomial n (a * (u : R) ^ n) :=
  QAnalogue.polyQScale_monomial (u : R) n a

/-- Evaluating $\sigma_u(f)$ at $x \in R$ equals evaluating $f$ at $u x$. -/
@[simp, grind =]
theorem eval_scaleEquiv (u : Rˣ) (x : R) (f : R[X]) :
    (scaleEquiv u f).eval x = f.eval ((u : R) * x) :=
  QAnalogue.eval_polyQScale (u : R) x f

/-- The $n$-th coefficient of $\sigma_u(f)$ is $u^n$ times the $n$-th coefficient of $f$. -/
@[simp, grind =]
theorem coeff_scaleEquiv (u : Rˣ) (f : R[X]) (n : ℕ) :
    (scaleEquiv u f).coeff n = f.coeff n * (u : R) ^ n := by
  induction f using Polynomial.induction_on' with
  | add g h ihg ihh => simp [ihg, ihh, add_mul]
  | monomial m a =>
    by_cases h : m = n
    · subst h; simp
    · simp [h]

/-- Scaling by the unit $1 \in R^\times$ is the identity algebra automorphism on $R[X]$. -/
@[simp, grind =]
theorem scaleEquiv_one : scaleEquiv (1 : Rˣ) = AlgEquiv.refl := by
  ext f n; simp

/-- Multiplicativity of unit scaling: $\sigma_{u v}(f) = \sigma_u(\sigma_v(f))$. -/
@[simp, grind =]
theorem scaleEquiv_mul_apply (u v : Rˣ) (f : R[X]) :
    scaleEquiv (u * v) f = scaleEquiv u (scaleEquiv v f) := by
  rw [scaleEquiv_def, scaleEquiv_def, scaleEquiv_def, polyQScale_comp_polyQScale, Units.val_mul]

/-- Left cancellation of inverse unit scalings: $\sigma_u(\sigma_{u^{-1}}(f)) = f$. -/
@[simp, grind =]
theorem scaleEquiv_inv_apply (u : Rˣ) (f : R[X]) : scaleEquiv u (scaleEquiv u⁻¹ f) = f :=
  (scaleEquiv u).apply_symm_apply f

/-- Right cancellation of inverse unit scalings: $\sigma_{u^{-1}}(\sigma_u(f)) = f$. -/
@[simp, grind =]
theorem scaleEquiv_apply_inv (u : Rˣ) (f : R[X]) : scaleEquiv u⁻¹ (scaleEquiv u f) = f :=
  (scaleEquiv u).symm_apply_apply f

/-- The multiplicative group homomorphism $R^\times \to (R[X] \simeq_{\mathrm{Alg}} R[X])$ sending
each unit $u \in R^\times$ to the scaling automorphism `Polynomial.scaleEquiv u`. -/
noncomputable def scaleEquivHom : Rˣ →* (R[X] ≃ₐ[R] R[X]) where
  toFun := scaleEquiv
  map_one' := scaleEquiv_one
  map_mul' u v := AlgEquiv.ext (scaleEquiv_mul_apply u v)

/-- Evaluation of `Polynomial.scaleEquivHom` at a unit $u \in R^\times$. -/
@[simp, grind =]
theorem scaleEquivHom_apply (u : Rˣ) : scaleEquivHom u = scaleEquiv u := rfl

end ScaleEquiv

/-! ### 2. Symmetric quantum derivatives, difference equation, and twisted Leibniz rules -/

section SymQuantumDeriv

variable {R : Type*} [CommRing R]

/-- The symmetric quantum derivative $\partial_\delta : R[X] \to_R R[X]$ over a commutative ring
`R` at a loop parameter $\delta \in R$, sending $a X^n \mapsto a [n]_\delta X^{n - 1}$ for all
$n \in \mathbb{N}$ and $a \in R$ (with $[0]_\delta = 0$ annihilating constant terms regardless of
truncated natural-number subtraction $0 - 1 = 0$). -/
noncomputable def symQuantumDeriv (δ : R) : R[X] →ₗ[R] R[X] where
  toFun f := f.sum fun n a ↦ monomial (n - 1) (a * TauCeti.qInt R δ n)
  map_add' f g := by
    rw [Polynomial.sum_add_index] <;>
      simp only [add_mul, forall_const, map_add, zero_mul, map_zero]
  map_smul' r f := by
    dsimp
    rw [Polynomial.sum_smul_index]
    · simp only [Polynomial.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Polynomial.smul_monomial, smul_eq_mul, mul_assoc]
    · intro n
      simp

/-- Explicit sum formula for `Polynomial.symQuantumDeriv`. -/
theorem symQuantumDeriv_def (δ : R) (f : R[X]) :
    symQuantumDeriv δ f = f.sum (fun n a ↦ monomial (n - 1) (a * TauCeti.qInt R δ n)) := rfl

/-- Action of `Polynomial.symQuantumDeriv` on a monomial:
$\partial_\delta(a X^n) = a [n]_\delta X^{n - 1}$. -/
@[simp, grind =]
theorem symQuantumDeriv_monomial (δ : R) (n : ℕ) (a : R) :
    symQuantumDeriv δ (monomial n a) = monomial (n - 1) (a * TauCeti.qInt R δ n) := by
  rw [symQuantumDeriv_def, Polynomial.sum_monomial_index]
  simp

/-- The symmetric quantum derivative annihilates every constant polynomial. -/
@[simp, grind =]
theorem symQuantumDeriv_C (δ a : R) : symQuantumDeriv δ (C a) = 0 := by
  rw [← monomial_zero_left, symQuantumDeriv_monomial, TauCeti.qInt_zero, mul_zero,
    monomial_zero_right]

/-- The symmetric quantum derivative annihilates the constant polynomial $1$. -/
@[simp, grind =]
theorem symQuantumDeriv_one (δ : R) : symQuantumDeriv δ (1 : R[X]) = 0 := by
  simpa using symQuantumDeriv_C δ (1 : R)

/-- The symmetric quantum derivative of the indeterminate $X$ is $1$. -/
@[simp, grind =]
theorem symQuantumDeriv_X (δ : R) : symQuantumDeriv δ (X : R[X]) = 1 := by
  rw [← monomial_one_one_eq_X, symQuantumDeriv_monomial, TauCeti.qInt_one, mul_one,
    Nat.sub_self, monomial_zero_left, map_one]

/-- Power rule for `Polynomial.symQuantumDeriv`:
$\partial_\delta(X^n) = [n]_\delta X^{n - 1}$. -/
@[simp, grind =]
theorem symQuantumDeriv_X_pow (δ : R) (n : ℕ) :
    symQuantumDeriv δ ((X : R[X]) ^ n) = C (TauCeti.qInt R δ n) * X ^ (n - 1) := by
  rw [← monomial_one_right_eq_X_pow, symQuantumDeriv_monomial, one_mul, C_mul_X_pow_eq_monomial]

/-- Coefficient formula for `Polynomial.symQuantumDeriv`: the $n$-th coefficient of
$\partial_\delta(f)$ is $[n + 1]_\delta$ times the $(n + 1)$-th coefficient of $f$. -/
@[simp, grind =]
theorem coeff_symQuantumDeriv (δ : R) (f : R[X]) (n : ℕ) :
    (symQuantumDeriv δ f).coeff n = f.coeff (n + 1) * TauCeti.qInt R δ (n + 1) := by
  induction f using Polynomial.induction_on' with
  | add g h ihg ihh =>
    rw [map_add, coeff_add, coeff_add, ihg, ihh, add_mul]
  | monomial m a =>
    cases m with
    | zero => simp
    | succ m =>
      by_cases h : m = n
      · subst h; simp
      · simp [h]

/-- At loop parameter $\delta = 2$, the symmetric quantum derivative `Polynomial.symQuantumDeriv`
coincides with the classical formal derivative `Polynomial.derivative`. -/
@[simp, grind =]
theorem symQuantumDeriv_two : symQuantumDeriv (2 : R) = Polynomial.derivative := by
  refine LinearMap.ext fun f ↦ ?_
  ext n
  rw [coeff_symQuantumDeriv, coeff_derivative, TauCeti.qInt_two_left, Nat.cast_add, Nat.cast_one]

/-- Pointwise evaluation of `Polynomial.symQuantumDeriv` at $\delta = 2$. -/
theorem symQuantumDeriv_two_apply (f : R[X]) :
    symQuantumDeriv (2 : R) f = Polynomial.derivative f := by rw [symQuantumDeriv_two]

/-- Action of `Polynomial.symQuantumDeriv` at the negated loop parameter $-\delta$ on $X^n$:
$\partial_{-\delta}(X^n) = (-1)^{n + 1} [n]_\delta X^{n - 1}$. -/
theorem symQuantumDeriv_neg_X_pow (δ : R) (n : ℕ) :
    symQuantumDeriv (-δ) ((X : R[X]) ^ n) =
      C ((-1 : R) ^ (n + 1) * TauCeti.qInt R δ n) * X ^ (n - 1) := by
  rw [symQuantumDeriv_X_pow, TauCeti.qInt_neg_left]

/-- Fundamental symmetric difference relation over a commutative ring `R`: for any unit
$u \in R^\times$ and polynomial $f \in R[X]$,
$(u - u^{-1}) X \, \partial_{u + u^{-1}}(f) = \sigma_u(f) - \sigma_{u^{-1}}(f)$. -/
theorem sub_inv_mul_X_mul_symQuantumDeriv (u : Rˣ) (f : R[X]) :
    C ((u : R) - ↑u⁻¹) * X * symQuantumDeriv ((u : R) + ↑u⁻¹) f =
      scaleEquiv u f - scaleEquiv u⁻¹ f := by
  induction f using Polynomial.induction_on' with
  | add g h ihg ihh =>
    rw [map_add, map_add, map_add, mul_add, ihg, ihh]
    ring
  | monomial n a =>
    cases n with
    | zero => simp
    | succ n =>
      rw [symQuantumDeriv_monomial, scaleEquiv_monomial, scaleEquiv_monomial, Nat.add_sub_cancel,
        ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
      calc
        C ((u : R) - ↑u⁻¹) * X * (C (a * TauCeti.qInt R ((u : R) + ↑u⁻¹) (n + 1)) * X ^ n)
          = (C ((u : R) - ↑u⁻¹) * C (a * TauCeti.qInt R ((u : R) + ↑u⁻¹) (n + 1))) *
              (X ^ n * X) := by ring
        _ = C (a * (((u : R) - ↑u⁻¹) * TauCeti.qInt R ((u : R) + ↑u⁻¹) (n + 1))) *
              X ^ (n + 1) := by
            rw [← C_mul, ← pow_succ]
            congr 2
            ring
        _ = C (a * ((u : R) ^ (n + 1) - (↑u⁻¹ : R) ^ (n + 1))) * X ^ (n + 1) := by
            rw [TauCeti.sub_inv_mul_qInt_add_inv]
        _ = C (a * (u : R) ^ (n + 1)) * X ^ (n + 1) -
              C (a * (↑u⁻¹ : R) ^ (n + 1)) * X ^ (n + 1) := by
            rw [mul_sub, map_sub, sub_mul]

private lemma pow_mul_qInt_add_inv_eq_polyQInt (u : Rˣ) (n : ℕ) :
    (u : R) ^ (n - 1) * TauCeti.qInt R ((u : R) + ↑u⁻¹) n =
      QAnalogue.qInt ((u : R) ^ 2) n := by
  cases n with
  | zero => simp
  | succ n =>
    have hev := congrArg (laurentEval u)
      (T_mul_laurentQuantumInteger_eq_toLaurent_polyQInt (n + 1))
    rw [map_mul, laurentEval_T, ← TauCeti.qInt_add_inv_eq_laurentEval, Nat.cast_add_one,
      add_sub_cancel_right, zpow_natCast, Units.val_pow_eq_pow_val, laurentEval_eq_eval₂,
      LaurentPolynomial.eval₂_toLaurent, ← Polynomial.aeval_def, Polynomial.aeval_comp, map_pow,
      Polynomial.aeval_X, QAnalogue.aeval_polyQInt] at hev
    simpa only [Nat.add_sub_cancel] using hev

/-- Bridge between the symmetric quantum derivative at $u + u^{-1}$ and the asymmetric Jackson
$u^2$-derivative `QAnalogue.polyQDeriv`:
$\partial_{u + u^{-1}}(f) = \sigma_{u^{-1}}(D_{u^2}(f))$. -/
theorem symQuantumDeriv_add_inv_eq_scaleEquiv_polyQDeriv (u : Rˣ) (f : R[X]) :
    symQuantumDeriv ((u : R) + ↑u⁻¹) f = scaleEquiv u⁻¹ (QAnalogue.polyQDeriv ((u : R) ^ 2) f) := by
  induction f using Polynomial.induction_on' with
  | add g h ihg ihh => simp [ihg, ihh]
  | monomial n a =>
    rw [symQuantumDeriv_monomial, QAnalogue.polyQDeriv_monomial, scaleEquiv_monomial,
      ← pow_mul_qInt_add_inv_eq_polyQInt]
    congr 1
    have hinv : (u : R) ^ (n - 1) * (↑u⁻¹ : R) ^ (n - 1) = 1 := by
      rw [← mul_pow, u.mul_inv, one_pow]
    calc
      a * TauCeti.qInt R ((u : R) + ↑u⁻¹) n
        = a * TauCeti.qInt R ((u : R) + ↑u⁻¹) n * 1 := (mul_one _).symm
      _ = a * TauCeti.qInt R ((u : R) + ↑u⁻¹) n *
            ((u : R) ^ (n - 1) * (↑u⁻¹ : R) ^ (n - 1)) := by rw [hinv]
      _ = a * ((u : R) ^ (n - 1) * TauCeti.qInt R ((u : R) + ↑u⁻¹) n) *
            (↑u⁻¹ : R) ^ (n - 1) := by ring

/-- First symmetric twisted Leibniz rule over a commutative ring `R`:
$\partial_{u + u^{-1}}(f g) = \partial_{u + u^{-1}}(f)\, \sigma_u(g) +
\sigma_{u^{-1}}(f)\, \partial_{u + u^{-1}}(g)$. -/
theorem symQuantumDeriv_mul (u : Rˣ) (f g : R[X]) :
    symQuantumDeriv ((u : R) + ↑u⁻¹) (f * g) =
      symQuantumDeriv ((u : R) + ↑u⁻¹) f * scaleEquiv u g +
        scaleEquiv u⁻¹ f * symQuantumDeriv ((u : R) + ↑u⁻¹) g := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, map_add, map_add, map_add, ih₁, ih₂]
    ring
  | monomial m a =>
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ jh₁ jh₂ =>
      rw [mul_add, map_add, map_add, map_add, jh₁, jh₂]
      ring
    | monomial n b =>
      rw [monomial_mul_monomial, symQuantumDeriv_monomial, symQuantumDeriv_monomial,
        scaleEquiv_monomial, scaleEquiv_monomial, symQuantumDeriv_monomial,
        monomial_mul_monomial, monomial_mul_monomial]
      cases m with
      | zero => simp [mul_assoc]
      | succ m =>
        cases n with
        | zero => simp [mul_right_comm]
        | succ n =>
          have hsub1 : m + 1 + (n + 1) - 1 = m + (n + 1) := by omega
          have hsub2 : m + 1 + n = m + (n + 1) := by omega
          rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hsub1, hsub2,
            ← map_add (monomial (m + (n + 1)))]
          congr 1
          have hadd := congrArg (laurentEval u)
            (laurentQuantumInteger_add (n + 1 : ℕ) (m + 1 : ℕ))
          simp only [map_add, map_mul, laurentEval_T] at hadd
          have h1 : (((n + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ)) =
              ((m + 1 + (n + 1) : ℕ) : ℤ) := by omega
          have h2 : ((u ^ (((n + 1 : ℕ) : ℤ)) : Rˣ) : R) = (u : R) ^ (n + 1) := by
            rw [zpow_natCast, Units.val_pow_eq_pow_val]
          have h3 : ((u ^ (-(((m + 1 : ℕ) : ℤ))) : Rˣ) : R) = (↑u⁻¹ : R) ^ (m + 1) := by
            rw [← inv_zpow', zpow_natCast, Units.val_pow_eq_pow_val]
          rw [h1, h2, h3] at hadd
          rw [TauCeti.qInt_add_inv_eq_laurentEval, TauCeti.qInt_add_inv_eq_laurentEval,
            TauCeti.qInt_add_inv_eq_laurentEval, hadd]
          ring

/-- Dual symmetric twisted Leibniz rule over a commutative ring `R`, obtained by $u \mapsto u^{-1}$
invariance:
$\partial_{u + u^{-1}}(f g) = \sigma_u(f)\, \partial_{u + u^{-1}}(g) +
\partial_{u + u^{-1}}(f)\, \sigma_{u^{-1}}(g)$. -/
theorem symQuantumDeriv_mul' (u : Rˣ) (f g : R[X]) :
    symQuantumDeriv ((u : R) + ↑u⁻¹) (f * g) =
      scaleEquiv u f * symQuantumDeriv ((u : R) + ↑u⁻¹) g +
        symQuantumDeriv ((u : R) + ↑u⁻¹) f * scaleEquiv u⁻¹ g := by
  have hinv : ((u⁻¹ : Rˣ) : R) + ↑(u⁻¹)⁻¹ = (u : R) + ↑u⁻¹ := by
    rw [inv_inv, add_comm]
  have h := symQuantumDeriv_mul u⁻¹ f g
  rw [hinv, inv_inv] at h
  rw [h, add_comm]

end SymQuantumDeriv

end Polynomial
